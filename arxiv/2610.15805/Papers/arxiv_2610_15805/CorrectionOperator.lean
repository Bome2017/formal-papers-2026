module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingying Cai, Cole Jeznach, Xavier Tolsa,
   "Failure of dimension drop for harmonic measure on Ahlfors regular flat boundaries",
   arXiv:2610.15805, https://arxiv.org/abs/2610.15805. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15805.ChebyshevNodes

import Mathlib.LinearAlgebra.Lagrange

/-!
# Polynomial Correction Operator and Explicit Low-Degree Profiles

This module develops the polynomial norms `polyCoeffNorm` and `polyC1IccNorm`, the Chebyshev
mean-zero projection `polyMeanZero`, and the linearized sibling-interaction correction operator
`chebCorrOp` on `ℝ[X]`. It establishes the explicit quadratic and cubic correction identities
and proves the isomorphism and quantitative `C^1([-1, 1])` inverse estimate for `chebCorrOp`
on bounded-degree polynomials.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2610.15805»`:
* `polyCoeffNorm`, `polyCoeffNorm_def`, `polyCoeffNorm_nonneg`, `abs_coeff_le_polyCoeffNorm`,
  `polyCoeffNorm_le_of_forall`, `polyCoeffNorm_C_mul`, `polyCoeffNorm_add_le`,
  `polyCoeffNorm_zero`: `ℓ^∞` coefficient norm on `ℝ[X]`.
* `polyC1IccNorm`, `polyC1IccNorm_def`, `polyC1IccNorm_nonneg`, `abs_eval_le_polyC1IccNorm`,
  `abs_deriv_eval_le_polyC1IccNorm`, `polyC1IccNorm_le_of_forall`, `polyC1IccNorm_add_le`,
  `polyC1IccNorm_smul`, `polyC1IccNorm_le_mul_polyCoeffNorm`,
  `exists_coeff_bound_of_eval_Icc`: `C^1([-1, 1])` norm on `ℝ[X]` and equivalence bounds via
  Chebyshev-node Lagrange interpolation.
* `polyMeanZero`, `polyMeanZero_def`, `sum_eval_polyMeanZero_eq_zero`,
  `natDegree_polyMeanZero_le`, `polyC1IccNorm_polyMeanZero_le`: centering a polynomial to have
  zero mean on the `N` Chebyshev nodes.
* `chebPowerSum`, `chebPowerSum_def`, `abs_chebPowerSum_le`, `chebPowerSum_zero`,
  `chebPowerSum_one`, `chebPowerSum_two`: Chebyshev node power sums `S_ν`.
* `chebCorrOp`, `chebCorrOp_def`, `chebCorrOp_C`, `chebCorrOp_X_pow`, `eval_chebCorrOp_eq_sum`,
  `natDegree_chebCorrOp_le`, `chebCorrOp_add_C`: polynomial correction operator `L` and its
  triangular monomial action.
* `quadCorrPoly`, `sum_eval_quadCorrPoly_eq_zero`, `chebCorrOp_quadCorrPoly`, `cubicCorrPoly`,
  `sum_eval_cubicCorrPoly_eq_zero`, `chebCorrOp_cubicCorrPoly`: explicit quadratic and cubic
  correction polynomials.
* `chebCorrInvRaw`, `chebCorrInv`, `natDegree_chebCorrInv_le`, `sum_eval_chebCorrInv_eq_zero`,
  `chebCorrOp_chebCorrInv`, `chebCorrOpQuotientEquiv`, `polyC1IccNorm_chebCorrInv_le`,
  `polyC1IccNorm_polyMeanZero_le_of_chebCorrOp`: canonical upper-triangular right inverse,
  quotient isomorphism, and `C^1([-1, 1])` estimates.

## Source correspondence

* `nodrop12d.tex` (inside `namespace Papers.«arxiv-2610.15805»`):
  - Section 4 (lines 1275--1346, 1545--1580): `quadCorrPoly`, `sum_eval_quadCorrPoly_eq_zero`,
    `chebCorrOp_quadCorrPoly`, `cubicCorrPoly`, `sum_eval_cubicCorrPoly_eq_zero`,
    `chebCorrOp_cubicCorrPoly`.
  - Section 5.1 (`\eqref{eq:def-L}`, `\eqref{eq:L-triangular}`, `\eqref{eq:L-inverse}`,
    `\label{lem:L_prop}`, lines 1685--1823): `chebPowerSum`, `chebCorrOp`,
    `eval_chebCorrOp_eq_sum`, `chebCorrOp_X_pow`, `chebCorrInvRaw`, `chebCorrInv`,
    `chebCorrOp_chebCorrInv`, `chebCorrOpQuotientEquiv`, `polyC1IccNorm_chebCorrInv_le`,
    `polyC1IccNorm_polyMeanZero_le_of_chebCorrOp`.
-/

@[expose] public section

namespace Papers.arxiv_2610_15805

open Polynomial Real

section PolynomialNorms

/-- The `ℓ^∞` coefficient norm `sup_{i ≤ natDegree P} |P.coeff i|` on `ℝ[X]`. -/
noncomputable def polyCoeffNorm (P : ℝ[X]) : ℝ :=
  (Finset.range (P.natDegree + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ fun i ↦ |P.coeff i|

/-- Definitional formula for `Papers.«arxiv-2610.15805».polyCoeffNorm`. -/
theorem polyCoeffNorm_def (P : ℝ[X]) :
    polyCoeffNorm P =
      (Finset.range (P.natDegree + 1)).sup'
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ fun i ↦ |P.coeff i| := rfl

/-- `polyCoeffNorm P` is nonnegative for every `P : ℝ[X]`. -/
theorem polyCoeffNorm_nonneg (P : ℝ[X]) : 0 ≤ polyCoeffNorm P :=
  (abs_nonneg (P.coeff 0)).trans
    (Finset.le_sup' (fun i ↦ |P.coeff i|) (Finset.mem_range.mpr (Nat.zero_lt_succ _)))

/-- Every coefficient `|P.coeff i|` is bounded by `polyCoeffNorm P`. -/
theorem abs_coeff_le_polyCoeffNorm (P : ℝ[X]) (i : ℕ) : |P.coeff i| ≤ polyCoeffNorm P := by
  rcases le_or_gt i P.natDegree with hi | hi
  · exact Finset.le_sup' (fun j ↦ |P.coeff j|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, abs_zero]
    exact polyCoeffNorm_nonneg P

/-- If `|P.coeff i| ≤ B` for all `i ≤ P.natDegree`, then `polyCoeffNorm P ≤ B`. -/
theorem polyCoeffNorm_le_of_forall {P : ℝ[X]} {B : ℝ}
    (h : ∀ i ≤ P.natDegree, |P.coeff i| ≤ B) : polyCoeffNorm P ≤ B :=
  Finset.sup'_le _ _ fun i hi ↦ h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-- Coefficient norm of the zero polynomial is `0`. -/
@[simp]
theorem polyCoeffNorm_zero : polyCoeffNorm 0 = 0 := by simp [polyCoeffNorm_def]

/-- Coefficient norm of a constant polynomial `C c` is `|c|`. -/
@[simp]
theorem polyCoeffNorm_C (c : ℝ) : polyCoeffNorm (Polynomial.C c) = |c| := by
  simp [polyCoeffNorm_def]

/-- Scaling by a constant polynomial multiplies `polyCoeffNorm` by `|c|`. -/
theorem polyCoeffNorm_C_mul (c : ℝ) (P : ℝ[X]) :
    polyCoeffNorm (Polynomial.C c * P) = |c| * polyCoeffNorm P := by
  by_cases hc : c = 0
  · simp [hc]
  · have hcpos : 0 < |c| := abs_pos.mpr hc
    refine le_antisymm ?_ ?_
    · refine polyCoeffNorm_le_of_forall fun i _ ↦ ?_
      rw [Polynomial.coeff_C_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_coeff_le_polyCoeffNorm P i) (abs_nonneg c)
    · rw [← le_div_iff₀' hcpos]
      refine polyCoeffNorm_le_of_forall fun i _ ↦ ?_
      rw [le_div_iff₀' hcpos, ← abs_mul, ← Polynomial.coeff_C_mul]
      exact abs_coeff_le_polyCoeffNorm (Polynomial.C c * P) i

/-- Scalar multiplication scales `polyCoeffNorm` by `|c|`. -/
theorem polyCoeffNorm_smul (c : ℝ) (P : ℝ[X]) :
    polyCoeffNorm (c • P) = |c| * polyCoeffNorm P := by
  rw [Polynomial.smul_eq_C_mul, polyCoeffNorm_C_mul]

/-- Triangle inequality for `polyCoeffNorm`. -/
theorem polyCoeffNorm_add_le (P Q : ℝ[X]) :
    polyCoeffNorm (P + Q) ≤ polyCoeffNorm P + polyCoeffNorm Q :=
  polyCoeffNorm_le_of_forall fun i _ ↦ by
    rw [Polynomial.coeff_add]
    exact (abs_add_le _ _).trans
      (add_le_add (abs_coeff_le_polyCoeffNorm P i) (abs_coeff_le_polyCoeffNorm Q i))

/-- Negation invariance of `polyCoeffNorm`. -/
@[simp]
theorem polyCoeffNorm_neg (P : ℝ[X]) : polyCoeffNorm (-P) = polyCoeffNorm P := by
  simpa using polyCoeffNorm_smul (-1 : ℝ) P

/-- Subtraction triangle inequality for `polyCoeffNorm`. -/
theorem polyCoeffNorm_sub_le (P Q : ℝ[X]) :
    polyCoeffNorm (P - Q) ≤ polyCoeffNorm P + polyCoeffNorm Q := by
  rw [sub_eq_add_neg]
  exact (polyCoeffNorm_add_le P (-Q)).trans_eq (by rw [polyCoeffNorm_neg])

/-- The `C^1([-1, 1])` norm `max (sup_{[-1, 1]} |P|) (sup_{[-1, 1]} |P'|)` on `ℝ[X]`. -/
noncomputable def polyC1IccNorm (P : ℝ[X]) : ℝ :=
  max (sSup ((fun t ↦ |P.eval t|) '' Set.Icc (-1 : ℝ) 1))
    (sSup ((fun t ↦ |P.derivative.eval t|) '' Set.Icc (-1 : ℝ) 1))

/-- Definitional formula for `Papers.«arxiv-2610.15805».polyC1IccNorm`. -/
theorem polyC1IccNorm_def (P : ℝ[X]) :
    polyC1IccNorm P =
      max (sSup ((fun t ↦ |P.eval t|) '' Set.Icc (-1 : ℝ) 1))
        (sSup ((fun t ↦ |P.derivative.eval t|) '' Set.Icc (-1 : ℝ) 1)) := rfl

private lemma eval_Icc_nonempty (Q : ℝ[X]) :
    ((fun t ↦ |Q.eval t|) '' Set.Icc (-1 : ℝ) 1).Nonempty :=
  ⟨|Q.eval 0|, 0, ⟨by norm_num, by norm_num⟩, rfl⟩

private lemma abs_eval_Icc_le (Q : ℝ[X]) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |Q.eval t| ≤ ((Q.natDegree : ℝ) + 1) * polyCoeffNorm Q := by
  have ht1 : |t| ≤ 1 := abs_le.mpr ht
  rw [Polynomial.eval_eq_sum_range]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ i ∈ Finset.range (Q.natDegree + 1), |Q.coeff i * t ^ i|
        ≤ ∑ _i ∈ Finset.range (Q.natDegree + 1), polyCoeffNorm Q * 1 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [abs_mul, abs_pow]
      exact mul_le_mul (abs_coeff_le_polyCoeffNorm Q i) (pow_le_one₀ (abs_nonneg t) ht1)
        (pow_nonneg (abs_nonneg t) i) (polyCoeffNorm_nonneg Q)
    _ = ((Q.natDegree : ℝ) + 1) * polyCoeffNorm Q := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma eval_Icc_bddAbove (Q : ℝ[X]) :
    BddAbove ((fun t ↦ |Q.eval t|) '' Set.Icc (-1 : ℝ) 1) :=
  ⟨((Q.natDegree : ℝ) + 1) * polyCoeffNorm Q, by rintro _ ⟨t, ht, rfl⟩; exact abs_eval_Icc_le Q ht⟩

/-- `polyC1IccNorm P` is nonnegative for every `P : ℝ[X]`. -/
theorem polyC1IccNorm_nonneg (P : ℝ[X]) : 0 ≤ polyC1IccNorm P :=
  le_max_of_le_left ((abs_nonneg (P.eval 0)).trans
    (le_csSup (eval_Icc_bddAbove P) ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩))

/-- For `t ∈ [-1, 1]`, `|P.eval t| ≤ polyC1IccNorm P`. -/
theorem abs_eval_le_polyC1IccNorm {P : ℝ[X]} {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |P.eval t| ≤ polyC1IccNorm P :=
  le_max_of_le_left (le_csSup (eval_Icc_bddAbove P) ⟨t, ht, rfl⟩)

/-- For `t ∈ [-1, 1]`, `|P.derivative.eval t| ≤ polyC1IccNorm P`. -/
theorem abs_deriv_eval_le_polyC1IccNorm {P : ℝ[X]} {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |P.derivative.eval t| ≤ polyC1IccNorm P :=
  le_max_of_le_right (le_csSup (eval_Icc_bddAbove P.derivative) ⟨t, ht, rfl⟩)

/-- If `|P.eval t| ≤ B` and `|P.derivative.eval t| ≤ B` on `[-1, 1]`, then `polyC1IccNorm P ≤ B`. -/
theorem polyC1IccNorm_le_of_forall {P : ℝ[X]} {B : ℝ}
    (h1 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P.eval t| ≤ B)
    (h2 : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |P.derivative.eval t| ≤ B) :
    polyC1IccNorm P ≤ B :=
  max_le (csSup_le (eval_Icc_nonempty P) (by rintro _ ⟨t, ht, rfl⟩; exact h1 t ht))
    (csSup_le (eval_Icc_nonempty P.derivative) (by rintro _ ⟨t, ht, rfl⟩; exact h2 t ht))

/-- `C^1([-1, 1])` norm of the zero polynomial is `0`. -/
@[simp]
theorem polyC1IccNorm_zero : polyC1IccNorm 0 = 0 :=
  le_antisymm (polyC1IccNorm_le_of_forall (by simp) (by simp)) (polyC1IccNorm_nonneg 0)

/-- `C^1([-1, 1])` norm of a constant polynomial `C c` is `|c|`. -/
@[simp]
theorem polyC1IccNorm_C (c : ℝ) : polyC1IccNorm (Polynomial.C c) = |c| := by
  refine le_antisymm (polyC1IccNorm_le_of_forall (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)) ?_
  simpa using abs_eval_le_polyC1IccNorm (P := Polynomial.C c) (t := 0) ⟨by norm_num, by norm_num⟩

/-- Triangle inequality for `polyC1IccNorm`. -/
theorem polyC1IccNorm_add_le (P Q : ℝ[X]) :
    polyC1IccNorm (P + Q) ≤ polyC1IccNorm P + polyC1IccNorm Q :=
  polyC1IccNorm_le_of_forall
    (fun _ ht ↦ by
      rw [Polynomial.eval_add]
      exact (abs_add_le _ _).trans
        (add_le_add (abs_eval_le_polyC1IccNorm ht) (abs_eval_le_polyC1IccNorm ht)))
    (fun _ ht ↦ by
      rw [Polynomial.derivative_add, Polynomial.eval_add]
      exact (abs_add_le _ _).trans
        (add_le_add (abs_deriv_eval_le_polyC1IccNorm ht) (abs_deriv_eval_le_polyC1IccNorm ht)))

/-- Scalar multiplication scales `polyC1IccNorm` by `|c|`. -/
theorem polyC1IccNorm_smul (c : ℝ) (P : ℝ[X]) :
    polyC1IccNorm (c • P) = |c| * polyC1IccNorm P := by
  by_cases hc : c = 0
  · simp [hc]
  · have hcpos : 0 < |c| := abs_pos.mpr hc
    have hle : ∀ (a : ℝ) (Q : ℝ[X]), polyC1IccNorm (a • Q) ≤ |a| * polyC1IccNorm Q := fun a Q ↦
      polyC1IccNorm_le_of_forall
        (fun _ ht ↦ by
          rw [Polynomial.eval_smul, smul_eq_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_eval_le_polyC1IccNorm ht) (abs_nonneg a))
        (fun _ ht ↦ by
          rw [Polynomial.derivative_smul, Polynomial.eval_smul, smul_eq_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_deriv_eval_le_polyC1IccNorm ht) (abs_nonneg a))
    refine le_antisymm (hle c P) ?_
    have hback := hle c⁻¹ (c • P)
    rw [inv_smul_smul₀ hc, abs_inv] at hback
    exact (le_inv_mul_iff₀ hcpos).mp hback

/-- For `P.natDegree ≤ d`, `polyC1IccNorm P ≤ (d + 1)^2 * polyCoeffNorm P`. -/
theorem polyC1IccNorm_le_mul_polyCoeffNorm {P : ℝ[X]} {d : ℕ} (hd : P.natDegree ≤ d) :
    polyC1IccNorm P ≤ ((d : ℝ) + 1) ^ 2 * polyCoeffNorm P := by
  have hd_cast : (P.natDegree : ℝ) ≤ d := Nat.cast_le.mpr hd
  have hnorm : 0 ≤ polyCoeffNorm P := polyCoeffNorm_nonneg P
  have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ d from Nat.cast_nonneg d]
  refine polyC1IccNorm_le_of_forall (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · have h1 := abs_eval_Icc_le P ht
    have h2 : ((P.natDegree : ℝ) + 1) * polyCoeffNorm P ≤ ((d : ℝ) + 1) * polyCoeffNorm P := by
      gcongr
    have hmul_nn : 0 ≤ ((d : ℝ) + 1) * polyCoeffNorm P := by positivity
    rw [sq, mul_assoc]
    exact h1.trans (h2.trans (le_mul_of_one_le_left hmul_nn hd1))
  · have hder_deg : P.derivative.natDegree ≤ d :=
      (Polynomial.natDegree_derivative_le P).trans ((Nat.sub_le _ _).trans hd)
    have hder_cast : (P.derivative.natDegree : ℝ) ≤ d := Nat.cast_le.mpr hder_deg
    have hstep : polyCoeffNorm P.derivative ≤ ((d : ℝ) + 1) * polyCoeffNorm P := by
      refine polyCoeffNorm_le_of_forall fun i hi ↦ ?_
      have hi_le : (i : ℝ) ≤ d := by exact_mod_cast hi.trans hder_deg
      rw [Polynomial.coeff_derivative, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ i + 1),
        mul_comm]
      exact mul_le_mul (by linarith) (abs_coeff_le_polyCoeffNorm P (i + 1)) (abs_nonneg _)
        (by positivity)
    calc
      |P.derivative.eval t|
          ≤ ((P.derivative.natDegree : ℝ) + 1) * polyCoeffNorm P.derivative :=
        abs_eval_Icc_le P.derivative ht
      _ ≤ ((d : ℝ) + 1) * (((d : ℝ) + 1) * polyCoeffNorm P) :=
        mul_le_mul (by linarith) hstep (polyCoeffNorm_nonneg _) (by positivity)
      _ = ((d : ℝ) + 1) ^ 2 * polyCoeffNorm P := by ring

/-- Equivalence of `polyCoeffNorm` and uniform norm on `[-1, 1]` for polynomials of degree `≤ d`. -/
theorem exists_coeff_bound_of_eval_Icc (d : ℕ) :
    ∃ C > 0, ∀ P : ℝ[X], P.natDegree ≤ d → ∀ B ≥ 0,
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, |P.eval t| ≤ B) → polyCoeffNorm P ≤ C * B := by
  let s : Finset (Fin (d + 1)) := Finset.univ
  let v : Fin (d + 1) → ℝ := chebNode (d + 1)
  have hvs : Set.InjOn v s := (chebNode_inj (Nat.succ_pos d)).injOn
  refine ⟨∑ k : Fin (d + 1), polyCoeffNorm (Lagrange.basis s v k) + 1, ?_, ?_⟩
  · linarith [Finset.sum_nonneg fun k (_ : k ∈ s) ↦ polyCoeffNorm_nonneg (Lagrange.basis s v k)]
  · intro P hP B hB hEval
    have hdeg : P.degree < (s.card : WithBot ℕ) := by
      rw [show s.card = d + 1 by simp [s]]
      exact (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hP)).trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d))
    have hInterp := Lagrange.eq_interpolate hvs hdeg
    rw [Lagrange.interpolate_apply] at hInterp
    refine polyCoeffNorm_le_of_forall fun i _ ↦ ?_
    rw [hInterp, Polynomial.finsetSum_coeff]
    calc
      |∑ k ∈ s, (Polynomial.C (P.eval (v k)) * Lagrange.basis s v k).coeff i|
          ≤ ∑ k ∈ s, |(Polynomial.C (P.eval (v k)) * Lagrange.basis s v k).coeff i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ s, B * polyCoeffNorm (Lagrange.basis s v k) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [Polynomial.coeff_C_mul, abs_mul]
        exact mul_le_mul (hEval (v k) (chebNode_mem_Icc k))
          (abs_coeff_le_polyCoeffNorm _ i) (abs_nonneg _) hB
      _ = (∑ k : Fin (d + 1), polyCoeffNorm (Lagrange.basis s v k)) * B := by
        simp_rw [mul_comm B]; rw [← Finset.sum_mul]
      _ ≤ (∑ k : Fin (d + 1), polyCoeffNorm (Lagrange.basis s v k) + 1) * B := by
        gcongr; linarith

/-- Centering a polynomial `P` so its average over the `N` Chebyshev nodes vanishes. -/
noncomputable def polyMeanZero (N : ℕ) (P : ℝ[X]) : ℝ[X] :=
  P - Polynomial.C ((N : ℝ)⁻¹ * ∑ k : Fin N, P.eval (chebNode N k))

/-- Definitional formula for `Papers.«arxiv-2610.15805».polyMeanZero`. -/
theorem polyMeanZero_def (N : ℕ) (P : ℝ[X]) :
    polyMeanZero N P = P - Polynomial.C ((N : ℝ)⁻¹ * ∑ k : Fin N, P.eval (chebNode N k)) := rfl

/-- For `1 ≤ N`, `polyMeanZero N P` has zero sum over the `N` Chebyshev nodes. -/
theorem sum_eval_polyMeanZero_eq_zero {N : ℕ} (hN : 1 ≤ N) (P : ℝ[X]) :
    ∑ k : Fin N, (polyMeanZero N P).eval (chebNode N k) = 0 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [polyMeanZero_def, Polynomial.eval_sub, Polynomial.eval_C, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hNne]
  ring

/-- `polyMeanZero N P` does not increase `natDegree`. -/
theorem natDegree_polyMeanZero_le (N : ℕ) (P : ℝ[X]) :
    (polyMeanZero N P).natDegree ≤ P.natDegree := by
  rw [polyMeanZero_def]
  exact (Polynomial.natDegree_sub_le _ _).trans (by rw [Polynomial.natDegree_C, Nat.max_zero])

/-- `polyC1IccNorm (polyMeanZero N P) ≤ 2 * polyC1IccNorm P`. -/
theorem polyC1IccNorm_polyMeanZero_le (N : ℕ) (P : ℝ[X]) :
    polyC1IccNorm (polyMeanZero N P) ≤ 2 * polyC1IccNorm P := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [polyMeanZero_def, Nat.cast_zero, inv_zero, zero_mul, map_zero, sub_zero]
    linarith [polyC1IccNorm_nonneg P]
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    set c : ℝ := (N : ℝ)⁻¹ * ∑ k : Fin N, P.eval (chebNode N k)
    have hc : |c| ≤ polyC1IccNorm P := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
      calc
        (N : ℝ)⁻¹ * |∑ k : Fin N, P.eval (chebNode N k)|
            ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, polyC1IccNorm P := by
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ ↦ abs_eval_le_polyC1IccNorm (chebNode_mem_Icc k))
        _ = polyC1IccNorm P := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hNpos.ne']
    refine polyC1IccNorm_le_of_forall (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [polyMeanZero_def, Polynomial.eval_sub, Polynomial.eval_C]
      exact (abs_sub _ _).trans (by linarith [abs_eval_le_polyC1IccNorm (P := P) ht])
    · rw [polyMeanZero_def, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero]
      linarith [abs_deriv_eval_le_polyC1IccNorm (P := P) ht, polyC1IccNorm_nonneg P]

/-- Shifting `P` by a constant does not change `polyMeanZero N P` when `1 ≤ N`. -/
theorem polyMeanZero_add_C {N : ℕ} (hN : 1 ≤ N) (P : ℝ[X]) (c : ℝ) :
    polyMeanZero N (P + Polynomial.C c) = polyMeanZero N P := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [polyMeanZero_def, Polynomial.eval_add, Polynomial.eval_C, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hconst : (N : ℝ)⁻¹ * (∑ k : Fin N, P.eval (chebNode N k) + (N : ℝ) * c) =
      (N : ℝ)⁻¹ * ∑ k : Fin N, P.eval (chebNode N k) + c := by field_simp [hNne]
  rw [hconst, Polynomial.C_add]
  ring

/-- `polyMeanZero N` is idempotent when `1 ≤ N`. -/
theorem polyMeanZero_idem {N : ℕ} (hN : 1 ≤ N) (P : ℝ[X]) :
    polyMeanZero N (polyMeanZero N P) = polyMeanZero N P := by
  nth_rw 1 [polyMeanZero_def]
  rw [sum_eval_polyMeanZero_eq_zero hN P, mul_zero, map_zero, sub_zero]

end PolynomialNorms

section CorrectionOperator

/-- Power sum `S_ν = ∑_{ℓ=1}^N q_ℓ^ν` of the `N` Chebyshev nodes. -/
noncomputable def chebPowerSum (N ν : ℕ) : ℝ :=
  ∑ ℓ : Fin N, chebNode N ℓ ^ ν

/-- Definitional formula for `Papers.«arxiv-2610.15805».chebPowerSum`. -/
theorem chebPowerSum_def (N ν : ℕ) :
    chebPowerSum N ν = ∑ ℓ : Fin N, chebNode N ℓ ^ ν := rfl

/-- Every Chebyshev power sum satisfies `|S_ν| ≤ N`. -/
theorem abs_chebPowerSum_le (N ν : ℕ) : |chebPowerSum N ν| ≤ N := by
  rw [chebPowerSum_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ ℓ : Fin N, |chebNode N ℓ ^ ν|
        ≤ ∑ _ℓ : Fin N, (1 : ℝ) := Finset.sum_le_sum fun ℓ _ ↦ by
          rw [abs_pow]
          exact pow_le_one₀ (abs_nonneg _) (abs_chebNode_le_one ℓ)
    _ = N := by simp

/-- Zeroth Chebyshev power sum `S_0 = N`. -/
@[simp]
theorem chebPowerSum_zero (N : ℕ) : chebPowerSum N 0 = N := by simp [chebPowerSum_def]

/-- First Chebyshev power sum `S_1 = 0` for `1 ≤ N`. -/
theorem chebPowerSum_one {N : ℕ} (hN : 1 ≤ N) : chebPowerSum N 1 = 0 := by
  simpa [chebPowerSum_def] using sum_chebNode_eq_zero hN

/-- Second Chebyshev power sum `S_2 = N / 2` for `2 ≤ N`. -/
theorem chebPowerSum_two {N : ℕ} (hN : 2 ≤ N) : chebPowerSum N 2 = (N : ℝ) / 2 := by
  simpa [chebPowerSum_def] using sum_chebNode_sq hN

/-- Third Chebyshev power sum `S_3 = 0` for `1 ≤ N`. -/
theorem chebPowerSum_three {N : ℕ} (hN : 1 ≤ N) : chebPowerSum N 3 = 0 := by
  simpa [chebPowerSum_def] using sum_chebNode_pow_three_eq_zero hN

/-- The polynomial correction operator `L : ℝ[X] →ₗ[ℝ] ℝ[X]` defined on monomials `X^d` by
`0 ↦ 0` and `d ≥ 1 ↦ (N - d) X^(d - 1) + ∑_{ν=1}^{d-1} S_ν X^(d - 1 - ν)`. -/
noncomputable def chebCorrOp (N : ℕ) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  Polynomial.lsum fun d ↦
    if d = 0 then 0
    else LinearMap.toSpanSingleton ℝ ℝ[X]
      (Polynomial.C ((N : ℝ) - d) * Polynomial.X ^ (d - 1) +
        ∑ ν ∈ Finset.Ico 1 d, Polynomial.C (chebPowerSum N ν) * Polynomial.X ^ (d - 1 - ν))

/-- Explicit monomial-expansion formula for `Papers.«arxiv-2610.15805».chebCorrOp`. -/
theorem chebCorrOp_def (N : ℕ) (P : ℝ[X]) :
    chebCorrOp N P =
      ∑ d ∈ Finset.Ico 1 (P.natDegree + 1),
        Polynomial.C (P.coeff d) *
          (Polynomial.C ((N : ℝ) - d) * Polynomial.X ^ (d - 1) +
            ∑ ν ∈ Finset.Ico 1 d,
              Polynomial.C (chebPowerSum N ν) * Polynomial.X ^ (d - 1 - ν)) := by
  change P.sum _ = _
  rw [Polynomial.sum_over_range P (fun _ ↦ by simp), Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos P.natDegree)]
  simp only [ite_true, LinearMap.zero_apply, zero_add]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd0 : d ≠ 0 := by rw [Finset.mem_Ico] at hd; omega
  rw [ite_eq_right hd0]
  simp [Polynomial.smul_eq_C_mul, mul_add]

/-- `chebCorrOp N` annihilates constant polynomials. -/
@[simp]
theorem chebCorrOp_C (N : ℕ) (c : ℝ) : chebCorrOp N (Polynomial.C c) = 0 := by
  rw [chebCorrOp_def, Polynomial.natDegree_C]
  simp

/-- Action of `chebCorrOp N` on monomials `X^d` for `d ≥ 1`. -/
theorem chebCorrOp_X_pow (N d : ℕ) (hd : 1 ≤ d) :
    chebCorrOp N (Polynomial.X ^ d) =
      Polynomial.C ((N : ℝ) - d) * Polynomial.X ^ (d - 1) +
        ∑ ν ∈ Finset.Ico 1 d, Polynomial.C (chebPowerSum N ν) * Polynomial.X ^ (d - 1 - ν) := by
  rw [chebCorrOp_def, Polynomial.natDegree_X_pow, Finset.sum_eq_single d]
  · simp
  · intro j _ hne
    rw [Polynomial.coeff_X_pow, ite_eq_right hne, map_zero, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_Ico.mpr ⟨hd, Nat.lt_succ_self d⟩))

private lemma coeff_chebCorrOp_X_pow (N d : ℕ) (hd : 1 ≤ d) (i : ℕ) :
    (chebCorrOp N (Polynomial.X ^ d)).coeff i =
      if i = d - 1 then (N : ℝ) - d
      else if i < d - 1 then chebPowerSum N (d - 1 - i)
      else 0 := by
  rw [chebCorrOp_X_pow N d hd, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i = d - 1
  · subst hi
    rw [ite_eq_left rfl, ite_eq_left rfl]
    have hsum0 : ∑ ν ∈ Finset.Ico 1 d,
        (if d - 1 = d - 1 - ν then chebPowerSum N ν else 0) = 0 :=
      Finset.sum_eq_zero fun ν hν ↦ ite_eq_right (by rw [Finset.mem_Ico] at hν; omega)
    rw [hsum0, add_zero]
  · rw [ite_eq_right hi, ite_eq_right hi, zero_add]
    by_cases hlt : i < d - 1
    · rw [ite_eq_left hlt, Finset.sum_eq_single (d - 1 - i)]
      · exact ite_eq_left (by omega)
      · intro ν hν _; rw [Finset.mem_Ico] at hν; exact ite_eq_right (by omega)
      · intro hmem; exact False.elim (hmem (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
    · rw [ite_eq_right hlt]
      exact Finset.sum_eq_zero fun ν hν ↦ ite_eq_right (by rw [Finset.mem_Ico] at hν; omega)

private lemma eval_chebCorrOp_X_pow_eq_sum {N : ℕ} (hN : 2 ≤ N) (d : ℕ) (k : Fin N) :
    (chebCorrOp N (Polynomial.X ^ d)).eval (chebNode N k) =
      ∑ ℓ ∈ Finset.univ.erase k,
        (chebNode N k ^ d - chebNode N ℓ ^ d) / (chebNode N k - chebNode N ℓ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [pow_zero, ← Polynomial.C_1, chebCorrOp_C, Polynomial.eval_zero]; simp
  · have hN1 : 1 ≤ N := by omega
    have hgeom : ∀ ℓ ∈ Finset.univ.erase k,
        (chebNode N k ^ d - chebNode N ℓ ^ d) / (chebNode N k - chebNode N ℓ) =
          ∑ ν ∈ Finset.range d, chebNode N k ^ (d - 1 - ν) * chebNode N ℓ ^ ν := by
      intro ℓ hℓ
      have hne : chebNode N ℓ ≠ chebNode N k := (chebNode_inj hN1).ne (Finset.mem_erase.mp hℓ).1
      have hdiv : (chebNode N k ^ d - chebNode N ℓ ^ d) / (chebNode N k - chebNode N ℓ) =
          (chebNode N ℓ ^ d - chebNode N k ^ d) / (chebNode N ℓ - chebNode N k) := by
        field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr hne.symm]; ring
      rw [hdiv, ← geom₂_sum hne d]
      exact Finset.sum_congr rfl fun ν _ ↦ mul_comm _ _
    rw [Finset.sum_congr rfl hgeom, Finset.sum_comm]
    have hinner : ∀ ν ∈ Finset.range d,
        ∑ ℓ ∈ Finset.univ.erase k, chebNode N k ^ (d - 1 - ν) * chebNode N ℓ ^ ν =
          chebNode N k ^ (d - 1 - ν) * (chebPowerSum N ν - chebNode N k ^ ν) := fun ν _ ↦ by
      rw [← Finset.mul_sum, chebPowerSum_def,
        ← Finset.add_sum_erase Finset.univ (fun ℓ ↦ chebNode N ℓ ^ ν) (Finset.mem_univ k)]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot hd, chebPowerSum_zero]
    have hsplit : ∑ ν ∈ Finset.Ico 1 d,
        chebNode N k ^ (d - 1 - ν) * (chebPowerSum N ν - chebNode N k ^ ν) =
          (∑ ν ∈ Finset.Ico 1 d, chebPowerSum N ν * chebNode N k ^ (d - 1 - ν)) -
            ∑ _ν ∈ Finset.Ico 1 d, chebNode N k ^ (d - 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ν hν ↦ ?_
      rw [Finset.mem_Ico] at hν
      have hpow : chebNode N k ^ (d - 1 - ν) * chebNode N k ^ ν = chebNode N k ^ (d - 1) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      linear_combination -hpow
    rw [hsplit, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one,
      chebCorrOp_X_pow N d hd, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Nat.sub_zero]
    ring

/-- Evaluation of `chebCorrOp N P` at Chebyshev node `q_k` matches `\eqref{eq:def-L}`. -/
theorem eval_chebCorrOp_eq_sum {N : ℕ} (hN : 2 ≤ N) (P : ℝ[X]) (k : Fin N) :
    (chebCorrOp N P).eval (chebNode N k) =
      ∑ ℓ ∈ Finset.univ.erase k,
        (P.eval (chebNode N k) - P.eval (chebNode N ℓ)) / (chebNode N k - chebNode N ℓ) := by
  have hP := P.as_sum_range_C_mul_X_pow
  conv_lhs => rw [hP, map_sum, Polynomial.eval_finsetSum]
  have hlhs : ∑ d ∈ Finset.range (P.natDegree + 1),
      (chebCorrOp N (Polynomial.C (P.coeff d) * Polynomial.X ^ d)).eval (chebNode N k) =
        ∑ d ∈ Finset.range (P.natDegree + 1),
          P.coeff d * (chebCorrOp N (Polynomial.X ^ d)).eval (chebNode N k) :=
    Finset.sum_congr rfl fun d _ ↦ by
      rw [← Polynomial.smul_eq_C_mul, map_smul, Polynomial.eval_smul, smul_eq_mul]
  rw [hlhs]
  simp_rw [eval_chebCorrOp_X_pow_eq_sum hN _ k, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp_rw [div_eq_mul_inv, ← mul_assoc]
  rw [← Finset.sum_mul]
  refine congrArg (· * _) ?_
  conv_rhs => rw [hP, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- `chebCorrOp N` lowers `natDegree` by at least one. -/
theorem natDegree_chebCorrOp_le (N : ℕ) (P : ℝ[X]) :
    (chebCorrOp N P).natDegree ≤ P.natDegree - 1 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
  rw [chebCorrOp_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  rw [Finset.mem_Ico] at hd
  rw [← Polynomial.smul_eq_C_mul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
    (chebCorrOp_X_pow N d hd.1).symm, coeff_chebCorrOp_X_pow N d hd.1 i,
    ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]

/-- Adding a constant polynomial does not change `chebCorrOp N P`. -/
theorem chebCorrOp_add_C (N : ℕ) (P : ℝ[X]) (c : ℝ) :
    chebCorrOp N (P + Polynomial.C c) = chebCorrOp N P := by
  rw [map_add, chebCorrOp_C, add_zero]

end CorrectionOperator

section ExplicitCorrections

/-- Centered quadratic deformation polynomial `ϕ(t) = t^2 - 1/2`. -/
noncomputable def quadCorrPoly : ℝ[X] :=
  Polynomial.X ^ 2 - Polynomial.C (1 / 2 : ℝ)

/-- Definitional formula for `Papers.«arxiv-2610.15805».quadCorrPoly`. -/
theorem quadCorrPoly_def :
    quadCorrPoly = Polynomial.X ^ 2 - Polynomial.C (1 / 2 : ℝ) := rfl

/-- For `2 ≤ N`, `quadCorrPoly` has zero sum over the `N` Chebyshev nodes. -/
theorem sum_eval_quadCorrPoly_eq_zero {N : ℕ} (hN : 2 ≤ N) :
    ∑ k : Fin N, quadCorrPoly.eval (chebNode N k) = 0 := by
  simp only [quadCorrPoly_def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sum_chebNode_sq hN]
  ring

/-- `chebCorrOp N quadCorrPoly = C (N - 2) * X` for `2 ≤ N`. -/
theorem chebCorrOp_quadCorrPoly {N : ℕ} (hN : 2 ≤ N) :
    chebCorrOp N quadCorrPoly = Polynomial.C ((N : ℝ) - 2) * Polynomial.X := by
  rw [quadCorrPoly_def, map_sub, chebCorrOp_C, sub_zero, chebCorrOp_X_pow N 2 (by omega),
    show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, chebPowerSum_one (by omega)]
  simp

/-- Centered cubic deformation polynomial `ψ(t) = t^3 - ((2N - 3) / (2(N - 1))) t`. -/
noncomputable def cubicCorrPoly (N : ℕ) : ℝ[X] :=
  Polynomial.X ^ 3 - Polynomial.C ((2 * (N : ℝ) - 3) / (2 * ((N : ℝ) - 1))) * Polynomial.X

/-- Definitional formula for `Papers.«arxiv-2610.15805».cubicCorrPoly`. -/
theorem cubicCorrPoly_def (N : ℕ) :
    cubicCorrPoly N =
      Polynomial.X ^ 3 -
        Polynomial.C ((2 * (N : ℝ) - 3) / (2 * ((N : ℝ) - 1))) * Polynomial.X := rfl

/-- For `2 ≤ N`, `cubicCorrPoly N` has zero sum over the `N` Chebyshev nodes. -/
theorem sum_eval_cubicCorrPoly_eq_zero {N : ℕ} (hN : 2 ≤ N) :
    ∑ k : Fin N, (cubicCorrPoly N).eval (chebNode N k) = 0 := by
  have hN1 : 1 ≤ N := by omega
  simp only [cubicCorrPoly_def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_chebNode_pow_three_eq_zero hN1, sum_chebNode_eq_zero hN1, mul_zero, sub_zero]

/-- `chebCorrOp N (cubicCorrPoly N) = C (N - 3) * quadCorrPoly` for `2 ≤ N`. -/
theorem chebCorrOp_cubicCorrPoly {N : ℕ} (hN : 2 ≤ N) :
    chebCorrOp N (cubicCorrPoly N) = Polynomial.C ((N : ℝ) - 3) * quadCorrPoly := by
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [cubicCorrPoly_def, map_sub, ← Polynomial.smul_eq_C_mul, map_smul,
    chebCorrOp_X_pow N 3 (by omega), show (Polynomial.X : ℝ[X]) = Polynomial.X ^ 1 by simp,
    chebCorrOp_X_pow N 1 le_rfl, show Finset.Ico 1 3 = {1, 2} by decide,
    Finset.sum_pair (by omega), chebPowerSum_one (by omega), chebPowerSum_two hN,
    Finset.Ico_self, Finset.sum_empty, add_zero, quadCorrPoly_def]
  simp only [Nat.cast_ofNat, Nat.cast_one, pow_one, map_zero, zero_mul, zero_add,
    Polynomial.smul_eq_C_mul]
  rw [show (3 - 1 : ℕ) = 2 by rfl, pow_zero, mul_one, mul_one, mul_sub, add_sub_assoc,
    ← Polynomial.C_mul, ← Polynomial.C_sub]
  have hconst : (N : ℝ) / 2 - (2 * (N : ℝ) - 3) / (2 * (N : ℝ) - 2 * 1) * ((N : ℝ) - 1) =
      -(((N : ℝ) - 3) * (1 / 2 : ℝ)) := by
    field_simp [hN1]
    ring
  rw [hconst, map_neg, Polynomial.C_mul]
  ring

end ExplicitCorrections

section RightInverseAndBounds

/-- Canonical upper-triangular right inverse of `chebCorrOp N` on degree-`≤ m` polynomials,
having zero constant term and degree `≤ m + 1`. -/
noncomputable def chebCorrInvRaw (N : ℕ) : ℕ → ℝ[X] → ℝ[X]
  | 0, R => Polynomial.C (R.coeff 0 / ((N : ℝ) - 1)) * Polynomial.X
  | m + 1, R =>
    let top := Polynomial.C (R.coeff (m + 1) / ((N : ℝ) - ((m : ℝ) + 2))) *
      Polynomial.X ^ (m + 2)
    top + chebCorrInvRaw N m (R - chebCorrOp N top)

/-- Base case `m = 0` for `Papers.«arxiv-2610.15805».chebCorrInvRaw`. -/
theorem chebCorrInvRaw_zero (N : ℕ) (R : ℝ[X]) :
    chebCorrInvRaw N 0 R = Polynomial.C (R.coeff 0 / ((N : ℝ) - 1)) * Polynomial.X := rfl

/-- Recursive step `m + 1` for `Papers.«arxiv-2610.15805».chebCorrInvRaw`. -/
theorem chebCorrInvRaw_succ (N m : ℕ) (R : ℝ[X]) :
    chebCorrInvRaw N (m + 1) R =
      Polynomial.C (R.coeff (m + 1) / ((N : ℝ) - ((m : ℝ) + 2))) * Polynomial.X ^ (m + 2) +
        chebCorrInvRaw N m (R - chebCorrOp N
          (Polynomial.C (R.coeff (m + 1) / ((N : ℝ) - ((m : ℝ) + 2))) *
            Polynomial.X ^ (m + 2))) := rfl

/-- Centered right inverse `polyMeanZero N (chebCorrInvRaw N m R)` with zero Chebyshev mean. -/
noncomputable def chebCorrInv (N m : ℕ) (R : ℝ[X]) : ℝ[X] :=
  polyMeanZero N (chebCorrInvRaw N m R)

/-- Definitional formula for `Papers.«arxiv-2610.15805».chebCorrInv`. -/
theorem chebCorrInv_def (N m : ℕ) (R : ℝ[X]) :
    chebCorrInv N m R = polyMeanZero N (chebCorrInvRaw N m R) := rfl

private lemma natDegree_chebCorrInvRaw_le (N : ℕ) :
    ∀ m : ℕ, ∀ R : ℝ[X], (chebCorrInvRaw N m R).natDegree ≤ m + 1
  | 0, R => by rw [chebCorrInvRaw_zero]; exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  | m + 1, R => by
    rw [chebCorrInvRaw_succ]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
      ((natDegree_chebCorrInvRaw_le N m _).trans (by omega)))

/-- `chebCorrInv N m R` has `natDegree ≤ m + 1`. -/
theorem natDegree_chebCorrInv_le (N m : ℕ) (R : ℝ[X]) :
    (chebCorrInv N m R).natDegree ≤ m + 1 :=
  (natDegree_polyMeanZero_le N _).trans (natDegree_chebCorrInvRaw_le N m R)

/-- For `1 ≤ N`, `chebCorrInv N m R` has zero sum on the `N` Chebyshev nodes. -/
theorem sum_eval_chebCorrInv_eq_zero {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (R : ℝ[X]) :
    ∑ k : Fin N, (chebCorrInv N m R).eval (chebNode N k) = 0 :=
  sum_eval_polyMeanZero_eq_zero hN (chebCorrInvRaw N m R)

private lemma three_mul_sub_ge {M N k : ℕ} (hN2 : 2 ≤ N) (hN : 2 * M + 1 ≤ N) (hk : k ≤ M) :
    (N : ℝ) ≤ 3 * ((N : ℝ) - ((k : ℝ) + 1)) := by
  have h1 : (N : ℝ) ≥ 2 := by exact_mod_cast hN2
  have h2 : (2 * M + 1 : ℝ) ≤ N := by exact_mod_cast hN
  have h3 : (k : ℝ) ≤ M := by exact_mod_cast hk
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [Nat.cast_zero] at h3; linarith
  · have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith

private lemma sub_nat_cast_ne_zero {M N k : ℕ} (hN2 : 2 ≤ N) (hN : 2 * M + 1 ≤ N) (hk : k ≤ M) :
    (N : ℝ) - ((k : ℝ) + 1) ≠ 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hle := three_mul_sub_ge hN2 hN hk
  linarith

private lemma inv_sub_nat_cast_le {M N k : ℕ} (hN2 : 2 ≤ N) (hN : 2 * M + 1 ≤ N) (hk : k ≤ M) :
    0 < (N : ℝ) - ((k : ℝ) + 1) ∧ ((N : ℝ) - ((k : ℝ) + 1))⁻¹ ≤ 3 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h3 := three_mul_sub_ge hN2 hN hk
  have hden : 0 < (N : ℝ) - ((k : ℝ) + 1) := by linarith
  refine ⟨hden, ?_⟩
  rw [le_div_iff₀ hNpos, inv_mul_eq_div, div_le_iff₀ hden]
  exact h3

private lemma peel_top_degree_le {N m : ℕ} (hne : (N : ℝ) - ((m : ℝ) + 2) ≠ 0)
    {R : ℝ[X]} (hR : R.natDegree ≤ m + 1) :
    (R - chebCorrOp N (Polynomial.C (R.coeff (m + 1) / ((N : ℝ) - ((m : ℝ) + 2))) *
      Polynomial.X ^ (m + 2))).natDegree ≤ m := by
  set c : ℝ := R.coeff (m + 1) / ((N : ℝ) - ((m : ℝ) + 2))
  set top : ℝ[X] := Polynomial.C c * Polynomial.X ^ (m + 2)
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_
  rw [Polynomial.coeff_sub]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with rfl | him
  · have htop : (chebCorrOp N top).coeff (m + 1) = R.coeff (m + 1) := by
      dsimp only [top]
      rw [← Polynomial.smul_eq_C_mul, map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
        coeff_chebCorrOp_X_pow N (m + 2) (by omega) (m + 1), ite_eq_left (by omega)]
      push_cast; dsimp only [c]; rw [div_mul_cancel₀ _ hne]
    rw [htop, sub_self]
  · have hR0 : R.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hR.trans_lt him)
    have htop0 : (chebCorrOp N top).coeff i = 0 := by
      dsimp only [top]
      rw [← Polynomial.smul_eq_C_mul, map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
        coeff_chebCorrOp_X_pow N (m + 2) (by omega) i, ite_eq_right (by omega),
        ite_eq_right (by omega), mul_zero]
    rw [hR0, htop0, sub_zero]

private lemma chebCorrOp_chebCorrInvRaw {M N : ℕ} (hN2 : 2 ≤ N) (hN : 2 * M + 1 ≤ N) :
    ∀ {m : ℕ}, m ≤ M → ∀ {R : ℝ[X]}, R.natDegree ≤ m →
      chebCorrOp N (chebCorrInvRaw N m R) = R
  | 0, hm, R, hR => by
    have hne := sub_nat_cast_ne_zero hN2 hN hm
    rw [chebCorrInvRaw_zero, ← Polynomial.smul_eq_C_mul, map_smul,
      show (Polynomial.X : ℝ[X]) = Polynomial.X ^ 1 by simp,
      chebCorrOp_X_pow N 1 le_rfl, Finset.Ico_self, Finset.sum_empty, add_zero,
      Nat.cast_one, show (1 - 1 : ℕ) = 0 by rfl, pow_zero, mul_one,
      Polynomial.smul_eq_C_mul, ← Polynomial.C_mul, Nat.cast_zero, zero_add] at *
    rw [div_mul_cancel₀ _ hne]
    exact (Polynomial.eq_C_of_natDegree_le_zero hR).symm
  | m + 1, hm, R, hR => by
    have hne : (N : ℝ) - ((m : ℝ) + 2) ≠ 0 := by
      have hne' := sub_nat_cast_ne_zero hN2 hN hm; push_cast at hne'
      intro h; apply hne'; linarith
    have ih := chebCorrOp_chebCorrInvRaw hN2 hN (Nat.le_of_succ_le hm) (peel_top_degree_le hne hR)
    rw [chebCorrInvRaw_succ, map_add, ih]
    ring

/-- Right-inverse identity `chebCorrOp N (chebCorrInv N m R) = R` for `2 ≤ N`, `2M + 1 ≤ N`,
`m ≤ M`, and `R.natDegree ≤ m`. -/
theorem chebCorrOp_chebCorrInv {M N m : ℕ} (hN2 : 2 ≤ N) (hN : 2 * M + 1 ≤ N) (hm : m ≤ M)
    {R : ℝ[X]} (hR : R.natDegree ≤ m) :
    chebCorrOp N (chebCorrInv N m R) = R := by
  rw [chebCorrInv_def, polyMeanZero_def, map_sub, chebCorrOp_C, sub_zero]
  exact chebCorrOp_chebCorrInvRaw hN2 hN hm hR

private lemma eq_C_of_chebCorrOp_eq_zero {M N m : ℕ} (hN2 : 2 ≤ N) (hN : 2 * M + 1 ≤ N)
    (hm : m ≤ M) {Q : ℝ[X]} (hQ : Q.natDegree ≤ m + 1) (hLQ : chebCorrOp N Q = 0) :
    ∃ c : ℝ, Q = Polynomial.C c := by
  by_cases hdeg : Q.natDegree = 0
  · exact ⟨Q.coeff 0, Polynomial.eq_C_of_natDegree_le_zero hdeg.le⟩
  · exfalso
    have hpos : 1 ≤ Q.natDegree := Nat.pos_of_ne_zero hdeg
    have hlead : Q.coeff Q.natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr fun h ↦ by simp [h] at hdeg
    have hcoeff_zero : (chebCorrOp N Q).coeff (Q.natDegree - 1) = 0 := by
      rw [hLQ, Polynomial.coeff_zero]
    rw [chebCorrOp_def, Polynomial.finsetSum_coeff] at hcoeff_zero
    have hsingle : ∑ d ∈ Finset.Ico 1 (Q.natDegree + 1),
        (Polynomial.C (Q.coeff d) *
          (Polynomial.C ((N : ℝ) - d) * Polynomial.X ^ (d - 1) +
            ∑ ν ∈ Finset.Ico 1 d,
              Polynomial.C (chebPowerSum N ν) * Polynomial.X ^ (d - 1 - ν))).coeff
          (Q.natDegree - 1) = Q.coeff Q.natDegree * ((N : ℝ) - Q.natDegree) := by
      rw [Finset.sum_eq_single Q.natDegree]
      · rw [← Polynomial.smul_eq_C_mul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
          (chebCorrOp_X_pow N Q.natDegree hpos).symm,
          coeff_chebCorrOp_X_pow N Q.natDegree hpos (Q.natDegree - 1), ite_eq_left rfl]
      · intro d hd hne
        rw [Finset.mem_Ico] at hd
        rw [← Polynomial.smul_eq_C_mul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
          (chebCorrOp_X_pow N d hd.1).symm, coeff_chebCorrOp_X_pow N d hd.1 (Q.natDegree - 1),
          ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]
      · intro hmem; exact False.elim (hmem (Finset.mem_Ico.mpr ⟨hpos, Nat.lt_succ_self _⟩))
    rw [hsingle, mul_eq_zero] at hcoeff_zero
    rcases hcoeff_zero with h0 | hN0
    · exact hlead h0
    · have hne := sub_nat_cast_ne_zero hN2 hN (show Q.natDegree - 1 ≤ M by omega)
      have hcast : (Q.natDegree : ℝ) = ((Q.natDegree - 1 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub hpos, Nat.cast_one]; ring
      rw [hcast] at hN0
      exact hne hN0

/-- For `2 ≤ N`, `2M + 1 ≤ N`, and `m ≤ M`, `chebCorrOp N` induces a linear isomorphism
`𝒫_{m+1} / ℝ ≃ₗ[ℝ] 𝒫_m`. -/
noncomputable def chebCorrOpQuotientEquiv {M N m : ℕ} (hN2 : 2 ≤ N) (hN : 2 * M + 1 ≤ N)
    (hm : m ≤ M) :
    ((Polynomial.degreeLE ℝ (m + 1)) ⧸
      (Submodule.comap (Polynomial.degreeLE ℝ (m + 1)).subtype
        (LinearMap.range (Algebra.linearMap ℝ ℝ[X])))) ≃ₗ[ℝ]
      (Polynomial.degreeLE ℝ m) :=
  let dom := Polynomial.degreeLE ℝ (m + 1)
  let cod := Polynomial.degreeLE ℝ m
  let constSub : Submodule ℝ dom :=
    Submodule.comap dom.subtype (LinearMap.range (Algebra.linearMap ℝ ℝ[X]))
  let toCod : dom →ₗ[ℝ] cod :=
    { toFun := fun P ↦ ⟨chebCorrOp N P.1, by
        rw [Polynomial.mem_degreeLE]
        have hPdeg : P.1.natDegree ≤ m + 1 :=
          Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp P.2)
        exact Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr
          ((natDegree_chebCorrOp_le N P.1).trans (Nat.sub_le_of_le_add (by omega))))⟩
      map_add' := fun P Q ↦ Subtype.ext (map_add (chebCorrOp N) P.1 Q.1)
      map_smul' := fun c P ↦ Subtype.ext (map_smul (chebCorrOp N) c P.1) }
  let hker : constSub ≤ LinearMap.ker toCod := by
    rintro ⟨P, hP⟩ hmem
    rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range] at hmem
    rcases hmem with ⟨c, hc⟩
    refine LinearMap.mem_ker.mpr (Subtype.ext ?_)
    have hc' : Polynomial.C c = P := hc
    change chebCorrOp N P = 0
    rw [← hc']; exact chebCorrOp_C N c
  let fwd : (dom ⧸ constSub) →ₗ[ℝ] cod := Submodule.liftQ constSub toCod hker
  { toFun := fwd
    map_add' := fwd.map_add
    map_smul' := fwd.map_smul
    invFun := fun R ↦ Submodule.Quotient.mk ⟨chebCorrInv N m R.1, by
      rw [Polynomial.mem_degreeLE]
      exact Polynomial.degree_le_natDegree.trans
        (WithBot.coe_le_coe.mpr (natDegree_chebCorrInv_le N m R.1))⟩
    left_inv := fun x ↦ by
      refine Submodule.Quotient.induction_on _ x fun ⟨P, hP⟩ ↦ ?_
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
      have hPdeg : P.natDegree ≤ m + 1 :=
        Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hP)
      have hLPdeg : (chebCorrOp N P).natDegree ≤ m :=
        (natDegree_chebCorrOp_le N P).trans (Nat.sub_le_of_le_add (by omega))
      have hQdeg : (chebCorrInv N m (chebCorrOp N P) - P).natDegree ≤ m + 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (natDegree_chebCorrInv_le N m _) hPdeg)
      have hLQ : chebCorrOp N (chebCorrInv N m (chebCorrOp N P) - P) = 0 := by
        rw [map_sub, chebCorrOp_chebCorrInv hN2 hN hm hLPdeg, sub_self]
      rcases eq_C_of_chebCorrOp_eq_zero hN2 hN hm hQdeg hLQ with ⟨c, hc⟩
      exact ⟨c, hc.symm⟩
    right_inv := fun ⟨R, hR⟩ ↦ Subtype.ext (chebCorrOp_chebCorrInv hN2 hN hm
      (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hR))) }

/-- Evaluation of `chebCorrOpQuotientEquiv` on a quotient class `Submodule.Quotient.mk P`. -/
@[simp]
theorem chebCorrOpQuotientEquiv_apply {M N m : ℕ} (hN2 : 2 ≤ N) (hN : 2 * M + 1 ≤ N)
    (hm : m ≤ M) (P : Polynomial.degreeLE ℝ (m + 1)) :
    ((chebCorrOpQuotientEquiv hN2 hN hm (Submodule.Quotient.mk P) :
      Polynomial.degreeLE ℝ m) : ℝ[X]) = chebCorrOp N P.1 := rfl

/-- Evaluation of `(chebCorrOpQuotientEquiv).symm` on `R : Polynomial.degreeLE ℝ m`. -/
@[simp]
theorem chebCorrOpQuotientEquiv_symm_apply {M N m : ℕ} (hN2 : 2 ≤ N) (hN : 2 * M + 1 ≤ N)
    (hm : m ≤ M) (R : Polynomial.degreeLE ℝ m) :
    ((chebCorrOpQuotientEquiv hN2 hN hm).symm R) =
      Submodule.Quotient.mk ⟨chebCorrInv N m R.1, by
        rw [Polynomial.mem_degreeLE]
        exact Polynomial.degree_le_natDegree.trans
          (WithBot.coe_le_coe.mpr (natDegree_chebCorrInv_le N m R.1))⟩ := rfl

private lemma polyCoeffNorm_chebCorrInvRaw_le {M N : ℕ} (hN2 : 2 ≤ N) (hN : 2 * M + 1 ≤ N) :
    ∀ {m : ℕ}, m ≤ M → ∀ {R : ℝ[X]}, R.natDegree ≤ m →
      polyCoeffNorm (chebCorrInvRaw N m R) ≤ (((4 : ℝ) ^ (m + 1) - 1) / N) * polyCoeffNorm R
  | 0, hm, R, _ => by
    obtain ⟨hden_pos, hinv⟩ := inv_sub_nat_cast_le hN2 hN hm
    simp only [Nat.cast_zero, zero_add] at hden_pos hinv
    have hc : |R.coeff 0 / ((N : ℝ) - 1)| ≤ (3 / (N : ℝ)) * polyCoeffNorm R := by
      rw [abs_div, abs_of_pos hden_pos, div_eq_inv_mul]
      exact mul_le_mul hinv (abs_coeff_le_polyCoeffNorm R 0) (abs_nonneg _) (by positivity)
    have hX : polyCoeffNorm Polynomial.X = 1 := by simp [polyCoeffNorm_def, Finset.range_add_one]
    rw [chebCorrInvRaw_zero, polyCoeffNorm_C_mul, hX, mul_one,
      show (4 : ℝ) ^ (0 + 1) - 1 = 3 by norm_num]
    exact hc
  | m + 1, hm, R, hR => by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hR_nn : 0 ≤ polyCoeffNorm R := polyCoeffNorm_nonneg R
    obtain ⟨hden_pos, hinv⟩ := inv_sub_nat_cast_le hN2 hN hm
    push_cast at hden_pos hinv
    have hden' : 0 < (N : ℝ) - ((m : ℝ) + 2) := by linarith
    have hinv' : ((N : ℝ) - ((m : ℝ) + 2))⁻¹ ≤ 3 / (N : ℝ) := by convert hinv using 2; ring
    set c : ℝ := R.coeff (m + 1) / ((N : ℝ) - ((m : ℝ) + 2))
    set top : ℝ[X] := Polynomial.C c * Polynomial.X ^ (m + 2)
    set R' : ℝ[X] := R - chebCorrOp N top
    have hc : |c| ≤ (3 / (N : ℝ)) * polyCoeffNorm R := by
      dsimp only [c]; rw [abs_div, abs_of_pos hden', div_eq_inv_mul]
      exact mul_le_mul hinv' (abs_coeff_le_polyCoeffNorm R (m + 1)) (abs_nonneg _) (by positivity)
    have htop_norm : polyCoeffNorm top ≤ (3 / (N : ℝ)) * polyCoeffNorm R := by
      dsimp only [top]; rw [polyCoeffNorm_C_mul]
      have hXp : polyCoeffNorm (Polynomial.X ^ (m + 2)) = 1 :=
        le_antisymm (polyCoeffNorm_le_of_forall fun i _ ↦ by
          rw [Polynomial.coeff_X_pow]; split_ifs <;> norm_num)
          (by simpa using abs_coeff_le_polyCoeffNorm (Polynomial.X ^ (m + 2)) (m + 2))
      rw [hXp, mul_one]; exact hc
    have hR'_deg : R'.natDegree ≤ m := peel_top_degree_le hden'.ne' hR
    have hR'_norm : polyCoeffNorm R' ≤ 4 * polyCoeffNorm R := by
      refine polyCoeffNorm_le_of_forall fun i hi ↦ ?_
      have him : i ≤ m := hi.trans hR'_deg
      rw [show R' = R - chebCorrOp N top from rfl, Polynomial.coeff_sub]
      have htop_i : (chebCorrOp N top).coeff i = c * chebPowerSum N (m + 1 - i) := by
        dsimp only [top]
        rw [← Polynomial.smul_eq_C_mul, map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
          coeff_chebCorrOp_X_pow N (m + 2) (by omega) i, ite_eq_right (by omega),
          ite_eq_left (by omega), show m + 2 - 1 - i = m + 1 - i by omega]
      have hprod : |c * chebPowerSum N (m + 1 - i)| ≤ 3 * polyCoeffNorm R := by
        rw [abs_mul]
        calc
          |c| * |chebPowerSum N (m + 1 - i)|
              ≤ ((3 / (N : ℝ)) * polyCoeffNorm R) * (N : ℝ) :=
            mul_le_mul hc (abs_chebPowerSum_le N (m + 1 - i)) (abs_nonneg _) (by positivity)
          _ = 3 * polyCoeffNorm R := by field_simp [hNpos.ne']
      rw [htop_i]
      exact (abs_sub _ _).trans (by linarith [abs_coeff_le_polyCoeffNorm R i])
    have ih := polyCoeffNorm_chebCorrInvRaw_le hN2 hN (Nat.le_of_succ_le hm) hR'_deg
    rw [chebCorrInvRaw_succ]
    change polyCoeffNorm (top + chebCorrInvRaw N m R') ≤ _
    have h4pow : 0 ≤ ((4 : ℝ) ^ (m + 1) - 1) / (N : ℝ) := by
      have : (1 : ℝ) ≤ (4 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num); positivity
    calc
      polyCoeffNorm (top + chebCorrInvRaw N m R')
          ≤ polyCoeffNorm top + polyCoeffNorm (chebCorrInvRaw N m R') := polyCoeffNorm_add_le _ _
      _ ≤ (3 / (N : ℝ)) * polyCoeffNorm R +
            (((4 : ℝ) ^ (m + 1) - 1) / (N : ℝ)) * polyCoeffNorm R' := add_le_add htop_norm ih
      _ ≤ (3 / (N : ℝ)) * polyCoeffNorm R +
            (((4 : ℝ) ^ (m + 1) - 1) / (N : ℝ)) * (4 * polyCoeffNorm R) := by gcongr
      _ = (((4 : ℝ) ^ (m + 1 + 1) - 1) / (N : ℝ)) * polyCoeffNorm R := by rw [pow_succ]; ring

/-- Quantitative `C^1([-1, 1])` inverse estimate for `chebCorrInv`: for `2 ≤ N`, `2M + 1 ≤ N`,
`m ≤ M`, and `R.natDegree ≤ m`, `polyC1IccNorm (chebCorrInv N m R) ≤ (C / N) * polyCoeffNorm R`. -/
theorem polyC1IccNorm_chebCorrInv_le (M : ℕ) :
    ∃ C > 0, ∀ {N m : ℕ}, 2 ≤ N → 2 * M + 1 ≤ N → m ≤ M →
      ∀ R : ℝ[X], R.natDegree ≤ m →
        polyC1IccNorm (chebCorrInv N m R) ≤ (C / N) * polyCoeffNorm R := by
  refine ⟨2 * (((M : ℝ) + 2) ^ 2 * (4 : ℝ) ^ (M + 1)), by positivity,
    fun {N m} hN2 hN hm R hR ↦ ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hR_norm : 0 ≤ polyCoeffNorm R := polyCoeffNorm_nonneg R
  have hdeg : (chebCorrInvRaw N m R).natDegree ≤ M + 1 :=
    (natDegree_chebCorrInvRaw_le N m R).trans (Nat.add_le_add_right hm 1)
  have hC1_raw : polyC1IccNorm (chebCorrInvRaw N m R) ≤
      (((M + 1 : ℕ) : ℝ) + 1) ^ 2 * polyCoeffNorm (chebCorrInvRaw N m R) :=
    polyC1IccNorm_le_mul_polyCoeffNorm hdeg
  have hpow : (4 : ℝ) ^ (m + 1) - 1 ≤ (4 : ℝ) ^ (M + 1) := by
    have hmono : (4 : ℝ) ^ (m + 1) ≤ (4 : ℝ) ^ (M + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hm 1)
    linarith
  have hcoeff : polyCoeffNorm (chebCorrInvRaw N m R) ≤ ((4 : ℝ) ^ (M + 1) / N) * polyCoeffNorm R :=
    (polyCoeffNorm_chebCorrInvRaw_le hN2 hN hm hR).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow hNpos.le) hR_norm)
  calc
    polyC1IccNorm (chebCorrInv N m R)
        ≤ 2 * polyC1IccNorm (chebCorrInvRaw N m R) := polyC1IccNorm_polyMeanZero_le N _
    _ ≤ 2 * ((((M + 1 : ℕ) : ℝ) + 1) ^ 2 * (((4 : ℝ) ^ (M + 1) / N) * polyCoeffNorm R)) := by
      gcongr
      exact hC1_raw.trans (by gcongr)
    _ = (2 * (((M : ℝ) + 2) ^ 2 * (4 : ℝ) ^ (M + 1)) / N) * polyCoeffNorm R := by
      push_cast; ring

/-- Centered `C^1([-1, 1])` bound for any solution `P` of `chebCorrOp N P = R`:
`polyC1IccNorm (polyMeanZero N P) ≤ (C / N) * polyCoeffNorm R`. -/
theorem polyC1IccNorm_polyMeanZero_le_of_chebCorrOp (M : ℕ) :
    ∃ C > 0, ∀ {N m : ℕ}, 2 ≤ N → 2 * M + 1 ≤ N → m ≤ M →
      ∀ P R : ℝ[X], P.natDegree ≤ m + 1 → chebCorrOp N P = R → R.natDegree ≤ m →
        polyC1IccNorm (polyMeanZero N P) ≤ (C / N) * polyCoeffNorm R := by
  obtain ⟨C, hCpos, hbound⟩ := polyC1IccNorm_chebCorrInv_le M
  refine ⟨C, hCpos, fun {N m} hN2 hN hm P R hP hLP hR ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hQdeg : (P - chebCorrInv N m R).natDegree ≤ m + 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hP (natDegree_chebCorrInv_le N m R))
  have hLQ : chebCorrOp N (P - chebCorrInv N m R) = 0 := by
    rw [map_sub, hLP, chebCorrOp_chebCorrInv hN2 hN hm hR, sub_self]
  rcases eq_C_of_chebCorrOp_eq_zero hN2 hN hm hQdeg hLQ with ⟨c, hc⟩
  have hPeq : P = chebCorrInv N m R + Polynomial.C c := by linear_combination hc
  rw [hPeq, polyMeanZero_add_C hN1, chebCorrInv_def, polyMeanZero_idem hN1]
  exact hbound hN2 hN hm R hR

end RightInverseAndBounds

end Papers.arxiv_2610_15805
