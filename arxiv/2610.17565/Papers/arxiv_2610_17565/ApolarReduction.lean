module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hua-Lin Huang, Yiming Liu, Yilun Tang, "On
   the Real Waring Rank of a Biharmonic Form", arXiv:2610.17565,
   https://arxiv.org/abs/2610.17565. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17565.BiharmonicForms
public import Papers.arxiv_2610_17565.CycloidRegions

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FinCases

/-!
# Apolarity Reduction and Cycloidal Rank Criteria for Biharmonic Forms

Formalizes Section 3.1 of *On the Real Waring Rank of a Biharmonic Form* (`arXiv:2610.17565`,
`documents/section-03.tex`) under standard Lean axioms: the dual
complex differential coordinates `(Z, Z̄)`, the Vieta factorization correspondence for real-rooted
and square-free real-rooted binary forms, explicit apolarity reductions in degrees `r = d - 2` and
`r + 1 = d - 1`, independence of the `r`-th root choice, and the cycloidal rank and border rank
criteria (`Theorem 3.4`).

## Main declarations

- `Papers.«arxiv-2610.17565».dualZVar`, `Papers.«arxiv-2610.17565».dualZBarVar`,
  `Papers.«arxiv-2610.17565».diffOp_dualZVar_pow_mul_dualZBarVar_pow_zVar_pow_mul_zBarVar_pow`.
- `Papers.«arxiv-2610.17565».map_linearForm_eq_dualZVar_add`,
  `Papers.«arxiv-2610.17565».areNonProportional_iff_phase_ne`,
  `Papers.«arxiv-2610.17565».dualZVar_add_mul_dualZBarVar_eq_linearForm`,
  `Papers.«arxiv-2610.17565».isRealRooted_iff_exists_prod_dualZVar`,
  `Papers.«arxiv-2610.17565».isSquarefreeRealRooted_iff_exists_prod_dualZVar`.
- `Papers.«arxiv-2610.17565».biharmonic_laplacian_eq_zero_iff`,
  `Papers.«arxiv-2610.17565».exists_isRealRooted_mem_apolar_r_iff`,
  `Papers.«arxiv-2610.17565».exists_isSquarefreeRealRooted_mem_apolar_r_iff`,
  `Papers.«arxiv-2610.17565».exists_isRealRooted_mem_apolar_r_succ_iff`,
  `Papers.«arxiv-2610.17565».exists_isSquarefreeRealRooted_mem_apolar_r_succ_iff`,
  `Papers.«arxiv-2610.17565».exists_isRealRooted_mem_apolar_r_iff_mem_regionH`,
  `Papers.«arxiv-2610.17565».exists_isSquarefreeRealRooted_mem_apolar_r_iff_mem_regionHDist`,
  `Papers.«arxiv-2610.17565».exists_isRealRooted_mem_apolar_r_succ_iff_mem_regionE`,
  `Papers.«arxiv-2610.17565».exists_isSquarefreeRealRooted_mem_apolar_r_succ_iff_mem_regionEDist`.
- `Papers.«arxiv-2610.17565».biharmonicRootEta`, `Papers.«arxiv-2610.17565».biharmonicParamT`,
  `Papers.«arxiv-2610.17565».biharmonicRootEta_pow`,
  `Papers.«arxiv-2610.17565».biharmonicParamT_mem_regionE_iff_of_pow_eq`,
  `Papers.«arxiv-2610.17565».biharmonicParamT_mem_regionH_iff_of_pow_eq`,
  `Papers.«arxiv-2610.17565».biharmonicParamT_mem_regionEDist_iff_of_pow_eq`,
  `Papers.«arxiv-2610.17565».biharmonicParamT_mem_regionHDist_iff_of_pow_eq`,
  `Papers.«arxiv-2610.17565».biharmonic_ranks_eq_deg_of_coeffB_eq_zero`,
  `Papers.«arxiv-2610.17565».waringRank_eq_sub_two_iff_of_biharmonic`,
  `Papers.«arxiv-2610.17565».waringRank_eq_sub_one_iff_of_biharmonic`,
  `Papers.«arxiv-2610.17565».waringRank_eq_deg_iff_of_biharmonic`,
  `Papers.«arxiv-2610.17565».borderRank_eq_sub_two_iff_of_biharmonic`,
  `Papers.«arxiv-2610.17565».borderRank_eq_sub_one_iff_of_biharmonic`,
  `Papers.«arxiv-2610.17565».borderRank_eq_deg_iff_of_biharmonic`,
  `Papers.«arxiv-2610.17565».waringRank_eq_of_biharmonic`,
  `Papers.«arxiv-2610.17565».borderRank_eq_of_biharmonic`.

## Source correspondence

`documents/section-03.tex`:
- Section 3.1 differential calculus (`Z = (X - iY)/2`, `Z̄ = (X + iY)/2`): `dualZVar`,
  `dualZBarVar`, `diffOp_dualZVar_pow_mul_dualZBarVar_pow_zVar_pow_mul_zBarVar_pow`.
- Section 3.1 real-rootedness and Vieta apolarity reductions (`(f^⊥)_r`, `(f^⊥)_{r+1}`):
  `isRealRooted_iff_exists_prod_dualZVar`, `isSquarefreeRealRooted_iff_exists_prod_dualZVar`,
  `exists_isRealRooted_mem_apolar_r_iff`, `exists_isSquarefreeRealRooted_mem_apolar_r_iff`,
  `exists_isRealRooted_mem_apolar_r_succ_iff`,
  `exists_isSquarefreeRealRooted_mem_apolar_r_succ_iff`, and the `region*` equivalents.
- `\label{theorem:region-crit}`: `biharmonic_ranks_eq_deg_of_coeffB_eq_zero`,
  `waringRank_eq_of_biharmonic`, `borderRank_eq_of_biharmonic`, and the individual rank `iff`
  lemmas.
- Remark after `\label{theorem:region-crit}`: `biharmonicParamT_mem_regionE_iff_of_pow_eq`,
  `biharmonicParamT_mem_regionH_iff_of_pow_eq`,
  `biharmonicParamT_mem_regionEDist_iff_of_pow_eq`,
  `biharmonicParamT_mem_regionHDist_iff_of_pow_eq`.
-/

public section

namespace Papers.arxiv_2610_17565

open MvPolynomial
open scoped Function

/-! ### 1. Dual Complex Differential Coordinates `(Z, Z̄)` -/

section DualCoordinates

/-- Dual complex coordinate `Z = (X 0 - i X 1) / 2` in `MvPolynomial (Fin 2) ℂ`. -/
noncomputable def dualZVar : MvPolynomial (Fin 2) ℂ :=
  C (1 / 2 : ℂ) * X 0 - C (Complex.I / 2) * X 1

/-- Conjugate dual complex coordinate `Z̄ = (X 0 + i X 1) / 2` in `MvPolynomial (Fin 2) ℂ`. -/
noncomputable def dualZBarVar : MvPolynomial (Fin 2) ℂ :=
  C (1 / 2 : ℂ) * X 0 + C (Complex.I / 2) * X 1

/-- Definitional expansion of `dualZVar`. -/
theorem dualZVar_def : dualZVar = C (1 / 2 : ℂ) * X 0 - C (Complex.I / 2) * X 1 := by
  rw [dualZVar]

/-- Definitional expansion of `dualZBarVar`. -/
theorem dualZBarVar_def : dualZBarVar = C (1 / 2 : ℂ) * X 0 + C (Complex.I / 2) * X 1 := by
  rw [dualZBarVar]

/-- Evaluation of `dualZVar` at `x : Fin 2 → ℂ`. -/
@[simp, grind =]
theorem eval_dualZVar (x : Fin 2 → ℂ) :
    eval x dualZVar = (1 / 2 : ℂ) * x 0 - (Complex.I / 2) * x 1 := by
  simp [dualZVar_def]

/-- Evaluation of `dualZBarVar` at `x : Fin 2 → ℂ`. -/
@[simp, grind =]
theorem eval_dualZBarVar (x : Fin 2 → ℂ) :
    eval x dualZBarVar = (1 / 2 : ℂ) * x 0 + (Complex.I / 2) * x 1 := by
  simp [dualZBarVar_def]

/-- `dualZVar` is homogeneous of degree `1`. -/
theorem isHomogeneous_dualZVar : dualZVar.IsHomogeneous 1 := by
  rw [dualZVar_def]
  exact (isHomogeneous_C_mul_X (1 / 2 : ℂ) 0).sub (isHomogeneous_C_mul_X (Complex.I / 2) 1)

/-- `dualZBarVar` is homogeneous of degree `1`. -/
theorem isHomogeneous_dualZBarVar : dualZBarVar.IsHomogeneous 1 := by
  rw [dualZBarVar_def]
  exact (isHomogeneous_C_mul_X (1 / 2 : ℂ) 0).add (isHomogeneous_C_mul_X (Complex.I / 2) 1)

private lemma diffOp_C_mul {R : Type*} {σ : Type*} [CommRing R] (a : R)
    (p q : MvPolynomial σ R) : diffOp (C a * p) q = C a * diffOp p q := by
  rw [diffOp_mul, mul_apply_eq_comp, diffOp_C, LinearMap.smul_apply, smul_eq_C_mul]; rfl

private lemma diffOp_apply_C_mul {R : Type*} {σ : Type*} [CommRing R] (a : R)
    (p q : MvPolynomial σ R) : diffOp p (C a * q) = C a * diffOp p q := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

private lemma diffOp_dualZVar_apply (p : MvPolynomial (Fin 2) ℂ) :
    diffOp dualZVar p = C (1 / 2 : ℂ) * pderiv 0 p - C (Complex.I / 2) * pderiv 1 p := by
  rw [dualZVar_def, map_sub, LinearMap.sub_apply, diffOp_C_mul, diffOp_C_mul, diffOp_X, diffOp_X]
  rfl

private lemma diffOp_dualZBarVar_apply (p : MvPolynomial (Fin 2) ℂ) :
    diffOp dualZBarVar p = C (1 / 2 : ℂ) * pderiv 0 p + C (Complex.I / 2) * pderiv 1 p := by
  rw [dualZBarVar_def, map_add, LinearMap.add_apply, diffOp_C_mul, diffOp_C_mul, diffOp_X,
    diffOp_X]
  rfl

/-- `diffOp dualZVar` satisfies the Leibniz product rule. -/
theorem diffOp_dualZVar_mul (p q : MvPolynomial (Fin 2) ℂ) :
    diffOp dualZVar (p * q) = diffOp dualZVar p * q + p * diffOp dualZVar q := by
  simp only [diffOp_dualZVar_apply, pderiv_mul]; ring

/-- `diffOp dualZBarVar` satisfies the Leibniz product rule. -/
theorem diffOp_dualZBarVar_mul (p q : MvPolynomial (Fin 2) ℂ) :
    diffOp dualZBarVar (p * q) = diffOp dualZBarVar p * q + p * diffOp dualZBarVar q := by
  simp only [diffOp_dualZBarVar_apply, pderiv_mul]; ring

/-- `diffOp dualZVar` annihilates constants. -/
@[simp, grind =]
theorem diffOp_dualZVar_C (a : ℂ) : diffOp dualZVar (C a) = 0 := by
  simp [diffOp_dualZVar_apply]

/-- `diffOp dualZBarVar` annihilates constants. -/
@[simp, grind =]
theorem diffOp_dualZBarVar_C (a : ℂ) : diffOp dualZBarVar (C a) = 0 := by
  simp [diffOp_dualZBarVar_apply]

/-- `∂_Z z = 1`. -/
@[simp, grind =]
theorem diffOp_dualZVar_zVar : diffOp dualZVar zVar = 1 := by
  rw [diffOp_dualZVar_apply, pderiv_zVar_zero, pderiv_zVar_one, mul_one, ← map_mul, ← map_sub,
    show (1 / 2 : ℂ) - Complex.I / 2 * Complex.I = 1 by
      linear_combination -(1 / 2 : ℂ) * Complex.I_sq, map_one]

/-- `∂_Z z̄ = 0`. -/
@[simp, grind =]
theorem diffOp_dualZVar_zBarVar : diffOp dualZVar zBarVar = 0 := by
  rw [diffOp_dualZVar_apply, pderiv_zBarVar_zero, pderiv_zBarVar_one, mul_one, ← map_neg,
    ← map_mul, ← map_sub, show (1 / 2 : ℂ) - Complex.I / 2 * (-Complex.I) = 0 by
      linear_combination (1 / 2 : ℂ) * Complex.I_sq, map_zero]

/-- `∂_{Z̄} z = 0`. -/
@[simp, grind =]
theorem diffOp_dualZBarVar_zVar : diffOp dualZBarVar zVar = 0 := by
  rw [diffOp_dualZBarVar_apply, pderiv_zVar_zero, pderiv_zVar_one, mul_one, ← map_mul, ← map_add,
    show (1 / 2 : ℂ) + Complex.I / 2 * Complex.I = 0 by
      linear_combination (1 / 2 : ℂ) * Complex.I_sq, map_zero]

/-- `∂_{Z̄} z̄ = 1`. -/
@[simp, grind =]
theorem diffOp_dualZBarVar_zBarVar : diffOp dualZBarVar zBarVar = 1 := by
  rw [diffOp_dualZBarVar_apply, pderiv_zBarVar_zero, pderiv_zBarVar_one, mul_one, ← map_neg,
    ← map_mul, ← map_add, show (1 / 2 : ℂ) + Complex.I / 2 * (-Complex.I) = 1 by
      linear_combination -(1 / 2 : ℂ) * Complex.I_sq, map_one]

private lemma deriv_pow_eq (D : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] MvPolynomial (Fin 2) ℂ)
    (hmul : ∀ p q, D (p * q) = D p * q + p * D q) (h1 : D 1 = 0) {x : MvPolynomial (Fin 2) ℂ}
    (hx : D x = 1) (j : ℕ) : D (x ^ j) = C (j : ℂ) * x ^ (j - 1) := by
  induction j with
  | zero => simp [h1]
  | succ j ih =>
    rw [pow_succ, hmul, ih, hx, mul_one]
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, mul_assoc, ← pow_succ]
      calc C ((j + 1 : ℕ) : ℂ) * x ^ (j + 1) + x ^ (j + 1)
          = (C ((j + 1 : ℕ) : ℂ) + C 1) * x ^ (j + 1) := by rw [map_one]; ring
        _ = C ((j + 1 + 1 : ℕ) : ℂ) * x ^ (j + 1) := by rw [← map_add]; push_cast; rfl

private lemma deriv_pow_zero (D : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] MvPolynomial (Fin 2) ℂ)
    (hmul : ∀ p q, D (p * q) = D p * q + p * D q) (h1 : D 1 = 0) {x : MvPolynomial (Fin 2) ℂ}
    (hx : D x = 0) (k : ℕ) : D (x ^ k) = 0 := by
  induction k with
  | zero => simp [h1]
  | succ k ih => rw [pow_succ, hmul, ih, hx, zero_mul, mul_zero, add_zero]

private lemma diffOp_dualZVar_pow_zVar_pow_mul_zBarVar_pow (a j k : ℕ) :
    diffOp (dualZVar ^ a) (zVar ^ j * zBarVar ^ k) =
      C ((j.descFactorial a : ℕ) : ℂ) * zVar ^ (j - a) * zBarVar ^ k := by
  have h1 : diffOp dualZVar 1 = 0 := by rw [← map_one C, diffOp_dualZVar_C]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', diffOp_mul, mul_apply_eq_comp, ih, mul_assoc, diffOp_apply_C_mul,
      diffOp_dualZVar_mul, deriv_pow_eq _ diffOp_dualZVar_mul h1 diffOp_dualZVar_zVar,
      deriv_pow_zero _ diffOp_dualZVar_mul h1 diffOp_dualZVar_zBarVar, mul_zero, add_zero,
      show j - a - 1 = j - (a + 1) by omega, Nat.descFactorial_succ]
    push_cast; rw [map_mul]; ring

private lemma diffOp_dualZBarVar_pow_zVar_pow_mul_zBarVar_pow (b j k : ℕ) :
    diffOp (dualZBarVar ^ b) (zVar ^ j * zBarVar ^ k) =
      C ((k.descFactorial b : ℕ) : ℂ) * zVar ^ j * zBarVar ^ (k - b) := by
  have h1 : diffOp dualZBarVar 1 = 0 := by rw [← map_one C, diffOp_dualZBarVar_C]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ', diffOp_mul, mul_apply_eq_comp, ih, mul_assoc, diffOp_apply_C_mul,
      diffOp_dualZBarVar_mul, deriv_pow_zero _ diffOp_dualZBarVar_mul h1 diffOp_dualZBarVar_zVar,
      deriv_pow_eq _ diffOp_dualZBarVar_mul h1 diffOp_dualZBarVar_zBarVar, zero_mul, zero_add,
      show k - b - 1 = k - (b + 1) by omega, Nat.descFactorial_succ]
    push_cast; rw [map_mul]; ring

/-- Action of the mixed complex differential monomial `∂_Z^a ∂_{Z̄}^b` on `z^j z̄^k`. -/
theorem diffOp_dualZVar_pow_mul_dualZBarVar_pow_zVar_pow_mul_zBarVar_pow (a b j k : ℕ) :
    diffOp (dualZVar ^ a * dualZBarVar ^ b) (zVar ^ j * zBarVar ^ k) =
      C (((j.descFactorial a : ℕ) : ℂ) * ((k.descFactorial b : ℕ) : ℂ)) *
        zVar ^ (j - a) * zBarVar ^ (k - b) := by
  rw [diffOp_mul, mul_apply_eq_comp, diffOp_dualZBarVar_pow_zVar_pow_mul_zBarVar_pow,
    mul_assoc, diffOp_apply_C_mul, diffOp_dualZVar_pow_zVar_pow_mul_zBarVar_pow, map_mul]
  ring

end DualCoordinates

/-! ### 2. Real Linear Forms and Real-Rootedness in `(Z, Z̄)` Coordinates -/

section RealRootedComplex

private lemma dualZVar_add_dualZBarVar : dualZVar + dualZBarVar = X 0 := by
  rw [dualZVar_def, dualZBarVar_def]
  have h : (C (1 / 2 : ℂ) + C (1 / 2 : ℂ) : MvPolynomial (Fin 2) ℂ) = 1 := by
    rw [← map_add]; norm_num
  linear_combination (X 0 : MvPolynomial (Fin 2) ℂ) * h

private lemma I_mul_dualZVar_sub_dualZBarVar :
    C Complex.I * (dualZVar - dualZBarVar) = X 1 := by
  rw [dualZVar_def, dualZBarVar_def]
  have hc : Complex.I * (-(Complex.I / 2) - Complex.I / 2) = 1 := by
    linear_combination -Complex.I_sq
  have h : (C Complex.I * (-C (Complex.I / 2) - C (Complex.I / 2)) :
      MvPolynomial (Fin 2) ℂ) = 1 := by
    rw [← map_neg, ← map_sub, ← map_mul, hc, map_one]
  linear_combination (X 1 : MvPolynomial (Fin 2) ℂ) * h

/-- Complexification of a nonzero real linear form as `u * (Z + ζ Z̄)` with `|ζ| = 1`. -/
theorem map_linearForm_eq_dualZVar_add {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    let u : ℂ := (v 0 : ℂ) + Complex.I * (v 1 : ℂ)
    let ζ : ℂ := ((v 0 : ℂ) - Complex.I * (v 1 : ℂ)) / u
    u ≠ 0 ∧ ‖ζ‖ = 1 ∧
      (linearForm v).map (algebraMap ℝ ℂ) = C u * (dualZVar + C ζ * dualZBarVar) := by
  intro u ζ
  have hu0 : u ≠ 0 := fun hu ↦ hv (funext fun i ↦ by
    have hre : v 0 = 0 := by
      simpa [u, Complex.add_re, Complex.mul_re] using congrArg Complex.re hu
    have him : v 1 = 0 := by
      simpa [u, Complex.add_im, Complex.mul_im] using congrArg Complex.im hu
    fin_cases i <;> simp [hre, him])
  have hnum : (v 0 : ℂ) - Complex.I * (v 1 : ℂ) = star u := by
    simp [u, Complex.conj_ofReal, sub_eq_add_neg]
  have hnorm : ‖ζ‖ = 1 := by
    rw [show ζ = star u / u from hnum ▸ rfl, norm_div, norm_star,
      div_self (norm_ne_zero_iff.mpr hu0)]
  refine ⟨hu0, hnorm, ?_⟩
  rw [linearForm_def, Fin.sum_univ_two, map_add, map_mul, map_mul, map_C, map_C, map_X, map_X,
    Complex.coe_algebraMap, ← dualZVar_add_dualZBarVar, ← I_mul_dualZVar_sub_dualZBarVar]
  have hC : (C u * C ζ : MvPolynomial (Fin 2) ℂ) = C ((v 0 : ℂ) - Complex.I * (v 1 : ℂ)) := by
    rw [← map_mul, mul_div_cancel₀ _ hu0]
  calc C (v 0 : ℂ) * (dualZVar + dualZBarVar) +
        C (v 1 : ℂ) * (C Complex.I * (dualZVar - dualZBarVar))
      = C u * dualZVar + (C u * C ζ) * dualZBarVar := by
        rw [hC]; dsimp only [u]; simp only [map_add, map_sub, map_mul]; ring
    _ = C u * (dualZVar + C ζ * dualZBarVar) := by ring

/-- Two nonzero real vectors `u, v : Fin 2 → ℝ` are non-proportional iff their associated unit
complex numbers `((u 0 - i u 1) / (u 0 + i u 1))` and `((v 0 - i v 1) / (v 0 + i v 1))` are
distinct. -/
theorem areNonProportional_iff_phase_ne {u v : Fin 2 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) :
    AreNonProportional u v ↔
      ((u 0 : ℂ) - Complex.I * (u 1 : ℂ)) / ((u 0 : ℂ) + Complex.I * (u 1 : ℂ)) ≠
        ((v 0 : ℂ) - Complex.I * (v 1 : ℂ)) / ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) := by
  have hu0 : (u 0 : ℂ) + Complex.I * (u 1 : ℂ) ≠ 0 := (map_linearForm_eq_dualZVar_add hu).1
  have hv0 : (v 0 : ℂ) + Complex.I * (v 1 : ℂ) ≠ 0 := (map_linearForm_eq_dualZVar_add hv).1
  rw [areNonProportional_iff, ne_eq, ne_eq, not_iff_not, div_eq_div_iff hu0 hv0]
  have hdiff : ((u 0 : ℂ) - Complex.I * (u 1 : ℂ)) * ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) -
      ((v 0 : ℂ) - Complex.I * (v 1 : ℂ)) * ((u 0 : ℂ) + Complex.I * (u 1 : ℂ)) =
      2 * Complex.I * ((u 0 * v 1 - u 1 * v 0 : ℝ) : ℂ) := by
    push_cast; ring
  constructor
  · intro h; apply sub_eq_zero.mp; rw [hdiff, h, Complex.ofReal_zero, mul_zero]
  · intro h
    have hz : (2 * Complex.I) * ((u 0 * v 1 - u 1 * v 0 : ℝ) : ℂ) = 0 := by
      rw [← hdiff, sub_eq_zero.mpr h]
    exact Complex.ofReal_eq_zero.mp
      ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero))

private lemma exp_I_arg_eq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (Complex.I * Complex.arg z) = z := by
  let c : Circle := ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
  simpa [c, Circle.coe_exp, mul_comm] using congrArg Subtype.val (Circle.exp_arg c)

/-- Every unit-modulus factor `Z + ζ Z̄` (`‖ζ‖ = 1`) is a nonzero complex scalar multiple of the
complexification of a nonzero real linear form. -/
theorem dualZVar_add_mul_dualZBarVar_eq_linearForm {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    let θ : ℝ := Complex.arg ζ / 2
    let γ : ℂ := Complex.exp (Complex.I * θ)
    let v : Fin 2 → ℝ := ![Real.cos θ, -Real.sin θ]
    v ≠ 0 ∧ γ ≠ 0 ∧ γ ^ 2 = ζ ∧
      ((v 0 : ℂ) - Complex.I * (v 1 : ℂ)) / ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) = ζ ∧
      dualZVar + C ζ * dualZBarVar = C γ * (linearForm v).map (algebraMap ℝ ℂ) := by
  intro θ γ v
  have hv0 : v ≠ 0 := fun h ↦ by
    have hsq := Real.sin_sq_add_cos_sq θ
    have h0 : Real.cos θ = 0 := congrFun h 0
    have h1 : Real.sin θ = 0 := neg_eq_zero.mp (congrFun h 1)
    rw [h0, h1] at hsq; norm_num at hsq
  have hγ0 : γ ≠ 0 := Complex.exp_ne_zero _
  have hγ2 : γ ^ 2 = ζ := by
    dsimp only [γ, θ]
    rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (Complex.I * ↑(Complex.arg ζ / 2)) =
      Complex.I * Complex.arg ζ by push_cast; ring, exp_I_arg_eq_of_norm_eq_one hζ]
  have hplus : (v 0 : ℂ) + Complex.I * (v 1 : ℂ) = γ⁻¹ := by
    dsimp only [v, γ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_neg, ← Complex.exp_neg]
    rw [show -(Complex.I * ↑θ) = ↑(-θ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hminus : (v 0 : ℂ) - Complex.I * (v 1 : ℂ) = γ := by
    dsimp only [v, γ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_neg]
    rw [mul_comm Complex.I ↑θ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hphase :
      ((v 0 : ℂ) - Complex.I * (v 1 : ℂ)) / ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) = ζ := by
    rw [hminus, hplus, div_inv_eq_mul, ← sq, hγ2]
  refine ⟨hv0, hγ0, hγ2, hphase, ?_⟩
  obtain ⟨_, _, hlin⟩ := map_linearForm_eq_dualZVar_add hv0
  rw [hlin, hphase, hplus, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hγ0, map_one, one_mul]

private lemma prod_dualZVar_eq_mul_prod_linearForm {s : ℕ} {ζ : Fin s → ℂ}
    (hζ : ∀ j, ‖ζ j‖ = 1) :
    ∃ (γ : Fin s → ℂ) (v : Fin s → (Fin 2 → ℝ)),
      (∀ j, γ j ≠ 0) ∧ (∀ j, v j ≠ 0) ∧
        (∀ j, ((v j 0 : ℂ) - Complex.I * (v j 1 : ℂ)) /
          ((v j 0 : ℂ) + Complex.I * (v j 1 : ℂ)) = ζ j) ∧
        ∏ j : Fin s, (dualZVar + C (ζ j) * dualZBarVar) =
          C (∏ j : Fin s, γ j) * (∏ j : Fin s, linearForm (v j)).map (algebraMap ℝ ℂ) := by
  let θ : Fin s → ℝ := fun j ↦ Complex.arg (ζ j) / 2
  let γ : Fin s → ℂ := fun j ↦ Complex.exp (Complex.I * θ j)
  let v : Fin s → (Fin 2 → ℝ) := fun j ↦ ![Real.cos (θ j), -Real.sin (θ j)]
  have hlin := fun j ↦ dualZVar_add_mul_dualZBarVar_eq_linearForm (hζ j)
  refine ⟨γ, v, fun j ↦ (hlin j).2.1, fun j ↦ (hlin j).1, fun j ↦ (hlin j).2.2.2.1, ?_⟩
  simp_rw [fun j ↦ (hlin j).2.2.2.2, Finset.prod_mul_distrib, ← map_prod]
  rfl

private lemma real_factorization_of_prod_dualZVar {φ : MvPolynomial (Fin 2) ℝ} {s : ℕ}
    {c₀ : ℂ} {ζ : Fin s → ℂ} (hc₀ : c₀ ≠ 0) (hζ : ∀ j, ‖ζ j‖ = 1)
    (hφ_eq : φ.map (algebraMap ℝ ℂ) = C c₀ * ∏ j : Fin s, (dualZVar + C (ζ j) * dualZBarVar)) :
    ∃ (c : ℝ) (v : Fin s → (Fin 2 → ℝ)),
      c ≠ 0 ∧ (∀ j, v j ≠ 0) ∧
        (∀ j, ((v j 0 : ℂ) - Complex.I * (v j 1 : ℂ)) /
          ((v j 0 : ℂ) + Complex.I * (v j 1 : ℂ)) = ζ j) ∧
        φ = C c * ∏ j : Fin s, linearForm (v j) := by
  obtain ⟨γ, v, hγ0, hv0, hphase, hprod⟩ := prod_dualZVar_eq_mul_prod_linearForm hζ
  let ψ : MvPolynomial (Fin 2) ℝ := ∏ j : Fin s, linearForm (v j)
  have hψ_ne : ψ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ mt linearForm_eq_zero_iff.mp (hv0 j)
  let c₁ : ℂ := c₀ * ∏ j : Fin s, γ j
  have hc₁ : c₁ ≠ 0 := mul_ne_zero hc₀ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hγ0 j)
  have hφ_c₁ : φ.map (algebraMap ℝ ℂ) = C c₁ * ψ.map (algebraMap ℝ ℂ) := by
    rw [hφ_eq, hprod, ← mul_assoc, ← map_mul]
  obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hψ_ne
  have hψα : ψ.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
  let c : ℝ := φ.coeff α / ψ.coeff α
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) ℂ ↦ p.coeff α) hφ_c₁
  simp only [coeff_map, Complex.coe_algebraMap, coeff_C_mul] at hcoeff
  have hc_ne : c ≠ 0 := fun hcz ↦ by
    have hφα : φ.coeff α = 0 := by simpa [c, hψα] using hcz
    rw [hφα, Complex.ofReal_zero] at hcoeff
    exact (mul_eq_zero.mp hcoeff.symm).elim hc₁ (fun h ↦ hψα (Complex.ofReal_eq_zero.mp h))
  have hc_eq : (c : ℂ) = c₁ := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hψα) <| by
    calc (c : ℂ) * (ψ.coeff α : ℂ) = ((c * ψ.coeff α : ℝ) : ℂ) := by push_cast; rfl
      _ = (φ.coeff α : ℂ) := by rw [div_mul_cancel₀ _ hψα]
      _ = c₁ * (ψ.coeff α : ℂ) := hcoeff
  refine ⟨c, v, hc_ne, hv0, hphase, MvPolynomial.map_injective (algebraMap ℝ ℂ)
    Complex.ofReal_injective ?_⟩
  rw [hφ_c₁, ← hc_eq, map_mul, map_C, Complex.coe_algebraMap]

private lemma prod_dualZVar_of_linearForms {s : ℕ} {c : ℝ} {v : Fin s → (Fin 2 → ℝ)}
    (hc : c ≠ 0) (hv0 : ∀ j, v j ≠ 0) :
    let u : Fin s → ℂ := fun j ↦ (v j 0 : ℂ) + Complex.I * (v j 1 : ℂ)
    let ζ : Fin s → ℂ := fun j ↦ ((v j 0 : ℂ) - Complex.I * (v j 1 : ℂ)) / u j
    ((c : ℂ) * ∏ j : Fin s, u j) ≠ 0 ∧ (∀ j, ‖ζ j‖ = 1) ∧
      (C c * ∏ j : Fin s, linearForm (v j)).map (algebraMap ℝ ℂ) =
        C ((c : ℂ) * ∏ j : Fin s, u j) * ∏ j : Fin s, (dualZVar + C (ζ j) * dualZBarVar) := by
  intro u ζ
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hc) (Finset.prod_ne_zero_iff.mpr fun j _ ↦
      (map_linearForm_eq_dualZVar_add (hv0 j)).1),
    fun j ↦ (map_linearForm_eq_dualZVar_add (hv0 j)).2.1, ?_⟩
  rw [map_mul, map_C, Complex.coe_algebraMap, map_prod]
  simp_rw [fun j ↦ (map_linearForm_eq_dualZVar_add (hv0 j)).2.2, Finset.prod_mul_distrib,
    ← map_prod, ← mul_assoc, ← map_mul]
  rfl

private lemma isRealRooted_of_linearForms {s : ℕ} {c : ℝ} {v : Fin s → (Fin 2 → ℝ)}
    (hc : c ≠ 0) (hv0 : ∀ j, v j ≠ 0) :
    IsRealRooted (C c * ∏ j : Fin s, linearForm (v j)) s := by
  have hψ_hom : (∏ j : Fin s, linearForm (v j)).IsHomogeneous s := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      using IsHomogeneous.prod Finset.univ (fun j ↦ linearForm (v j)) (fun _ ↦ 1)
        fun j _ ↦ isHomogeneous_linearForm (v j)
  have hψ_ne : (∏ j : Fin s, linearForm (v j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ mt linearForm_eq_zero_iff.mp (hv0 j)
  refine ⟨mul_ne_zero (mt C_eq_zero.mp hc) hψ_ne, ?_, c, v, hc, hv0, rfl⟩
  simpa only [zero_add] using (isHomogeneous_C (Fin 2) c).mul hψ_hom

/-- Characterization of `IsRealRooted φ s` as `φ = c₀ ∏ (Z + ζ_j Z̄)` with `c₀ ≠ 0` and
`‖ζ_j‖ = 1`. -/
theorem isRealRooted_iff_exists_prod_dualZVar {φ : MvPolynomial (Fin 2) ℝ} {s : ℕ} :
    IsRealRooted φ s ↔
      ∃ (c₀ : ℂ) (ζ : Fin s → ℂ),
        c₀ ≠ 0 ∧ (∀ j, ‖ζ j‖ = 1) ∧
          φ.map (algebraMap ℝ ℂ) = C c₀ * ∏ j : Fin s, (dualZVar + C (ζ j) * dualZBarVar) := by
  constructor
  · rintro ⟨_, _, c, v, hc, hv0, rfl⟩
    obtain ⟨hc₀, hζ, heq⟩ := prod_dualZVar_of_linearForms hc hv0
    exact ⟨_, _, hc₀, hζ, heq⟩
  · rintro ⟨c₀, ζ, hc₀, hζ, hφ_eq⟩
    obtain ⟨c, v, hc, hv0, _, rfl⟩ := real_factorization_of_prod_dualZVar hc₀ hζ hφ_eq
    exact isRealRooted_of_linearForms hc hv0

/-- Characterization of `IsSquarefreeRealRooted φ s` as `φ = c₀ ∏ (Z + ζ_j Z̄)` with `c₀ ≠ 0`,
`‖ζ_j‖ = 1`, and `ζ` injective. -/
theorem isSquarefreeRealRooted_iff_exists_prod_dualZVar {φ : MvPolynomial (Fin 2) ℝ} {s : ℕ} :
    IsSquarefreeRealRooted φ s ↔
      ∃ (c₀ : ℂ) (ζ : Fin s → ℂ),
        c₀ ≠ 0 ∧ (∀ j, ‖ζ j‖ = 1) ∧ Function.Injective ζ ∧
          φ.map (algebraMap ℝ ℂ) = C c₀ * ∏ j : Fin s, (dualZVar + C (ζ j) * dualZBarVar) := by
  constructor
  · rintro ⟨_, _, c, v, hc, hv0, hv_pair, rfl⟩
    obtain ⟨hc₀, hζ, heq⟩ := prod_dualZVar_of_linearForms hc hv0
    refine ⟨_, _, hc₀, hζ, fun i j hij ↦ by
      by_contra hne
      exact (areNonProportional_iff_phase_ne (hv0 i) (hv0 j)).mp (hv_pair hne) hij, heq⟩
  · rintro ⟨c₀, ζ, hc₀, hζ, hinj, hφ_eq⟩
    obtain ⟨c, v, hc, hv0, hphase, rfl⟩ := real_factorization_of_prod_dualZVar hc₀ hζ hφ_eq
    obtain ⟨hne, hhom, _⟩ := isRealRooted_of_linearForms hc hv0
    exact ⟨hne, hhom, c, v, hc, hv0, fun i j hij ↦
      (areNonProportional_iff_phase_ne (hv0 i) (hv0 j)).mpr
        (by rw [hphase i, hphase j]; exact hinj.ne hij), rfl⟩

end RealRootedComplex

/-! ### 3. Explicit Apolarity Reduction for `(f^⊥)_r` and `(f^⊥)_{r+1}` -/

section VietaReduction

private lemma map_diffOp {R S σ : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p q : MvPolynomial σ R) :
    (diffOp p q).map φ = diffOp (p.map φ) (q.map φ) := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C a =>
    rw [diffOp_C, map_C, diffOp_C, LinearMap.smul_apply, LinearMap.smul_apply]
    change (a • q).map φ = (φ a) • q.map φ
    rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add diffOp, LinearMap.add_apply, map_add, hp₁, hp₂, map_add, map_add diffOp,
      LinearMap.add_apply]
  | mul_X p i hp =>
    simp only [mul_apply_eq_comp, diffOp_X, hp, map_mul, map_X]
    change (diffOp (p.map φ)) ((pderiv i q).map φ) = (diffOp (p.map φ)) (pderiv i (q.map φ))
    rw [MvPolynomial.pderiv_map]

private lemma map_laplacian_real_complex (p : MvPolynomial (Fin 2) ℝ) :
    (laplacian p).map (algebraMap ℝ ℂ) = laplacian (p.map (algebraMap ℝ ℂ)) := by
  simp only [laplacian_apply, map_sum, pderiv_map]

/-- For a biharmonic form `f` of degree `d ≥ 3`, `f` is harmonic iff
`biharmonicCoeffB d f = 0`. -/
theorem biharmonic_laplacian_eq_zero_iff {f : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hd : 3 ≤ d)
    (hf : f.IsHomogeneous d) (hb : IsBiharmonic f) :
    laplacian f = 0 ↔ biharmonicCoeffB d f = 0 := by
  rw [← biharmonicComplexForm_laplacian_eq_zero_iff hd (biharmonicCoeffA d f),
    ← eq_biharmonicComplexForm hd hf hb, ← map_laplacian_real_complex]
  exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦
    MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (by rw [h, map_zero])⟩

private lemma succ_mul_descFactorial (n k : ℕ) :
    (n + 1) * n.descFactorial k = (n + 1).descFactorial (k + 1) := by
  induction k with
  | zero => simp [Nat.descFactorial_succ]
  | succ k ih =>
    rw [Nat.descFactorial_succ, ← mul_assoc, mul_comm (n + 1), mul_assoc, ih,
      Nat.descFactorial_succ]
    congr 1; omega

private lemma descFactorial_succ_self (n : ℕ) :
    (n + 1).descFactorial n = (n + 1).factorial := by
  have h := Nat.descFactorial_succ (n + 1) n
  rw [Nat.add_sub_cancel_left, Nat.descFactorial_self] at h
  omega

private lemma descFactorial_pos_of_le {n k : ℕ} (hk : k ≤ n) : 0 < n.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ]
    exact Nat.mul_pos (Nat.sub_pos_of_lt (by omega)) (ih (by omega))

private lemma prod_dualZVar_add_eq_sum {s : ℕ} (ζ : Fin s → ℂ) :
    (∏ j : Fin s, (dualZVar + C (ζ j) * dualZBarVar)) =
      ∑ S : Finset (Fin s),
        C (∏ j ∈ S, ζ j) * dualZVar ^ (s - S.card) * dualZBarVar ^ S.card := by
  simp_rw [add_comm dualZVar]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hcompl : (Finset.univ \ S).card = s - S.card := by
    rw [Finset.sdiff_eq_inter_compl, Finset.univ_inter, Finset.card_compl, Fintype.card_fin]
  rw [Finset.prod_const, hcompl, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod]
  ring

private lemma zVar_eval_one_zero : eval ![1, 0] zVar = 1 := by simp
private lemma zBarVar_eval_one_zero : eval ![1, 0] zBarVar = 1 := by simp

private lemma zVar_eval_half_neg_I : eval ![1 / 2, -Complex.I / 2] zVar = 1 := by
  simp only [eval_zVar, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination -(1 / 2 : ℂ) * Complex.I_sq

private lemma zBarVar_eval_half_neg_I : eval ![1 / 2, -Complex.I / 2] zBarVar = 0 := by
  simp only [eval_zBarVar, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (1 / 2 : ℂ) * Complex.I_sq

private lemma sum_finset_card_le_one {α : Type*} [Fintype α] {M : Type*} [AddCommMonoid M]
    (g : Finset α → M) (hg : ∀ S : Finset α, 2 ≤ S.card → g S = 0) :
    ∑ S : Finset α, g S = g ∅ + ∑ j : α, g {j} := by
  classical
  let T : Finset (Finset α) := insert ∅ (Finset.univ.image fun j : α ↦ ({j} : Finset α))
  rw [← Finset.sum_subset (Finset.subset_univ T) fun S _ hST ↦ by
    apply hg S; by_contra hlt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : S.card ≤ 1) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0] at hST; exact hST (Finset.mem_insert_self _ _)
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp h1
      exact hST (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))]
  rw [Finset.sum_insert (by simp),
    Finset.sum_image fun a _ b _ hab ↦ Finset.singleton_injective hab]

private lemma sum_finset_compl_card_le_one {α : Type*} [Fintype α] [DecidableEq α]
    {M : Type*} [AddCommMonoid M] (g : Finset α → M)
    (hg : ∀ S : Finset α, 2 ≤ Fintype.card α - S.card → g S = 0) :
    ∑ S : Finset α, g S = g Finset.univ + ∑ j : α, g (Finset.univ.erase j) := by
  have hcomp : ∑ S : Finset α, g S = ∑ S : Finset α, g Sᶜ :=
    (Finset.sum_bijective (compl : Finset α → Finset α)
      ⟨fun x y h ↦ by simpa using congrArg compl h, fun y ↦ ⟨yᶜ, compl_compl y⟩⟩
      (by simp) (fun _ _ ↦ rfl)).symm
  rw [hcomp, sum_finset_card_le_one (fun S ↦ g Sᶜ) fun S hS ↦ hg Sᶜ (by
    rw [Finset.card_compl, Nat.sub_sub_self (Finset.card_le_univ S)]; exact hS),
    Finset.compl_empty]
  simp_rw [Finset.compl_singleton]

private lemma finset_prod_erase_of_norm_eq_one {s : ℕ} {ζ : Fin s → ℂ} (hζ : ∀ j, ‖ζ j‖ = 1)
    (j : Fin s) : ∏ i ∈ Finset.univ.erase j, ζ i = (∏ i : Fin s, ζ i) * star (ζ j) := by
  have hj_mul : ζ j * star (ζ j) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ j, one_pow,
      Complex.ofReal_one]
  calc ∏ i ∈ Finset.univ.erase j, ζ i
      = (∏ i ∈ Finset.univ.erase j, ζ i) * (ζ j * star (ζ j)) := by rw [hj_mul, mul_one]
    _ = (ζ j * ∏ i ∈ Finset.univ.erase j, ζ i) * star (ζ j) := by ring
    _ = (∏ i : Fin s, ζ i) * star (ζ j) := by
        rw [Finset.mul_prod_erase Finset.univ ζ (Finset.mem_univ j)]

private lemma diffOp_prod_dualZVar_monomial (s j k : ℕ) (ζ : Fin s → ℂ) :
    diffOp (∏ i : Fin s, (dualZVar + C (ζ i) * dualZBarVar)) (zVar ^ j * zBarVar ^ k) =
      ∑ S : Finset (Fin s),
        C (∏ i ∈ S, ζ i) * (C (((j.descFactorial (s - S.card) : ℕ) : ℂ) *
          ((k.descFactorial S.card : ℕ) : ℂ)) *
            zVar ^ (j - (s - S.card)) * zBarVar ^ (k - S.card)) := by
  rw [prod_dualZVar_add_eq_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [mul_assoc, diffOp_C_mul, diffOp_dualZVar_pow_mul_dualZBarVar_pow_zVar_pow_mul_zBarVar_pow]

private lemma diffOp_prod_dualZVar_zVar_pow (s d : ℕ) (ζ : Fin s → ℂ) :
    diffOp (∏ j : Fin s, (dualZVar + C (ζ j) * dualZBarVar)) (zVar ^ d) =
      C ((d.descFactorial s : ℕ) : ℂ) * zVar ^ (d - s) := by
  rw [← mul_one (zVar ^ d), ← pow_zero zBarVar, diffOp_prod_dualZVar_monomial]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS
    simp [Nat.descFactorial_of_lt (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS))]
  · simp

private lemma diffOp_prod_dualZVar_zBarVar_pow (s d : ℕ) (ζ : Fin s → ℂ) :
    diffOp (∏ j : Fin s, (dualZVar + C (ζ j) * dualZBarVar)) (zBarVar ^ d) =
      C (((d.descFactorial s : ℕ) : ℂ) * ∏ j, ζ j) * zBarVar ^ (d - s) := by
  rw [← one_mul (zBarVar ^ d), ← pow_zero zVar, diffOp_prod_dualZVar_monomial]
  rw [Finset.sum_eq_single Finset.univ]
  · simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, Nat.descFactorial_zero,
      Nat.cast_one, one_mul, pow_zero, mul_one, ← mul_assoc, ← map_mul, mul_comm (∏ j, ζ j)]
  · intro S _ hS
    have hle : S.card ≤ s := by simpa using Finset.card_le_univ S
    have hlt : S.card < s := lt_of_le_of_ne hle fun hc ↦ hS (Finset.eq_univ_of_card S (by simpa))
    simp [Nat.descFactorial_of_lt (show 0 < s - S.card by omega)]
  · simp

private lemma diffOp_prod_dualZVar_zVar_pow_mul_zBarVar (s m : ℕ) (ζ : Fin s → ℂ) :
    diffOp (∏ j : Fin s, (dualZVar + C (ζ j) * dualZBarVar)) (zVar ^ m * zBarVar) =
      C ((m.descFactorial s : ℕ) : ℂ) * zVar ^ (m - s) * zBarVar +
        C (((m.descFactorial (s - 1) : ℕ) : ℂ) * ∑ j, ζ j) * zVar ^ (m - (s - 1)) := by
  rw [← pow_one zBarVar, diffOp_prod_dualZVar_monomial, pow_one,
    sum_finset_card_le_one _ fun S hS ↦ by simp [Nat.descFactorial_of_lt (by omega : 1 < S.card)]]
  simp only [Finset.prod_empty, map_one, one_mul, Finset.card_empty, Nat.sub_zero,
    Nat.descFactorial_zero, Nat.cast_one, mul_one, pow_one, Finset.prod_singleton,
    Finset.card_singleton, Nat.descFactorial_self, Nat.factorial_one, Nat.sub_self, pow_zero]
  congr 1
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← map_sum, ← map_mul, mul_comm (∑ j, ζ j)]

private lemma diffOp_prod_dualZVar_zVar_mul_zBarVar_pow {s : ℕ} (hs : 1 ≤ s) (m : ℕ)
    (ζ : Fin s → ℂ) (hζ : ∀ j, ‖ζ j‖ = 1) :
    diffOp (∏ j : Fin s, (dualZVar + C (ζ j) * dualZBarVar)) (zVar * zBarVar ^ m) =
      C (((m.descFactorial s : ℕ) : ℂ) * ∏ j, ζ j) * zVar * zBarVar ^ (m - s) +
        C (((m.descFactorial (s - 1) : ℕ) : ℂ) * ((∏ j, ζ j) * star (∑ j, ζ j))) *
          zBarVar ^ (m - (s - 1)) := by
  rw [← pow_one zVar, diffOp_prod_dualZVar_monomial, pow_one,
    sum_finset_compl_card_le_one _ fun S hS ↦ by
      rw [Fintype.card_fin] at hS; simp [Nat.descFactorial_of_lt (by omega : 1 < s - S.card)]]
  have herase_card : ∀ j : Fin s, (Finset.univ.erase j).card = s - 1 := fun j ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have hsub : s - (s - 1) = 1 := by omega
  simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, Nat.descFactorial_zero,
    Nat.cast_one, one_mul, Nat.sub_zero, pow_one, herase_card, hsub, Nat.descFactorial_self,
    Nat.factorial_one, pow_zero, mul_one]
  congr 1
  · simp only [map_mul]; ring
  · simp_rw [finset_prod_erase_of_norm_eq_one hζ, map_mul, ← mul_assoc]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, ← star_sum]
    ring

private lemma diffOp_prod_dualZVar_biharmonic_r {r : ℕ} (hr : 2 ≤ r) (a b : ℂ) (ζ : Fin r → ℂ)
    (hζ : ∀ j, ‖ζ j‖ = 1) :
    diffOp (∏ j : Fin r, (dualZVar + C (ζ j) * dualZBarVar))
      (biharmonicComplexForm (r + 2) a b) =
      C ((((r + 2).descFactorial r : ℕ) : ℂ) * (a + b * ∑ j, ζ j)) * zVar ^ 2 +
        C (((r + 2).factorial : ℂ) * (b + star b * ∏ j, ζ j)) * zVar * zBarVar +
        C ((((r + 2).descFactorial r : ℕ) : ℂ) *
          ((∏ j, ζ j) * star (a + b * ∑ j, ζ j))) * zBarVar ^ 2 := by
  have hd_fac : (r + 2) * (r + 1).descFactorial (r - 1) = (r + 2).descFactorial r := by
    rw [succ_mul_descFactorial (r + 1) (r - 1), show r - 1 + 1 = r by omega]
  have hd_fac_r : (r + 2) * (r + 1).descFactorial r = (r + 2).factorial := by
    rw [descFactorial_succ_self, ← Nat.factorial_succ (r + 1)]
  rw [biharmonicComplexForm_def, map_add, map_add, map_add, diffOp_apply_C_mul,
    diffOp_apply_C_mul, mul_assoc, diffOp_apply_C_mul, mul_assoc, diffOp_apply_C_mul,
    diffOp_prod_dualZVar_zVar_pow, diffOp_prod_dualZVar_zBarVar_pow,
    show r + 2 - 1 = r + 1 by omega, diffOp_prod_dualZVar_zVar_pow_mul_zBarVar,
    diffOp_prod_dualZVar_zVar_mul_zBarVar_pow (by omega : 1 ≤ r) _ _ hζ,
    show r + 2 - r = 2 by omega, show r + 1 - r = 1 by omega,
    show r + 1 - (r - 1) = 2 by omega, pow_one, ← hd_fac, ← hd_fac_r, star_add, star_mul']
  simp only [Nat.cast_mul, map_add, map_mul]
  ring

private lemma diffOp_prod_dualZVar_biharmonic_r_succ {r : ℕ} (a b : ℂ)
    (ζ : Fin (r + 1) → ℂ) (hζ : ∀ j, ‖ζ j‖ = 1) :
    diffOp (∏ j : Fin (r + 1), (dualZVar + C (ζ j) * dualZBarVar))
      (biharmonicComplexForm (r + 2) a b) =
      C (((r + 2).factorial : ℂ) * (a + b * ∑ j, ζ j + star b * ∏ j, ζ j)) * zVar +
        C (((r + 2).factorial : ℂ) *
          ((∏ j, ζ j) * star (a + b * ∑ j, ζ j + star b * ∏ j, ζ j))) * zBarVar := by
  have hd_fac_s : (r + 2).descFactorial (r + 1) = (r + 2).factorial :=
    descFactorial_succ_self (r + 1)
  have hprod_conj : (∏ j : Fin (r + 1), ζ j) * star (∏ j : Fin (r + 1), ζ j) = 1 := by
    rw [Complex.star_def, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ j, one_pow, Complex.ofReal_one]
  have hstar : (∏ j : Fin (r + 1), ζ j) * star (a + b * ∑ j, ζ j + star b * ∏ j, ζ j) =
      star a * ∏ j, ζ j + b + star b * ((∏ j, ζ j) * star (∑ j, ζ j)) := by
    rw [star_add, star_add, star_mul', star_mul', star_star]
    linear_combination b * hprod_conj
  rw [biharmonicComplexForm_def, map_add, map_add, map_add, diffOp_apply_C_mul,
    diffOp_apply_C_mul, mul_assoc, diffOp_apply_C_mul, mul_assoc, diffOp_apply_C_mul,
    diffOp_prod_dualZVar_zVar_pow, diffOp_prod_dualZVar_zBarVar_pow,
    show r + 2 - 1 = r + 1 by omega, diffOp_prod_dualZVar_zVar_pow_mul_zBarVar,
    diffOp_prod_dualZVar_zVar_mul_zBarVar_pow (by omega : 1 ≤ r + 1) _ _ hζ,
    hd_fac_s, show r + 2 - (r + 1) = 1 by omega, show r + 1 - (r + 1) = 0 by omega,
    show r + 1 - (r + 1 - 1) = 1 by omega, show r + 1 - 1 = r by omega,
    Nat.descFactorial_self, descFactorial_succ_self, Nat.factorial_succ (r + 1), hstar]
  simp only [Nat.cast_mul, map_add, map_mul, pow_one, pow_zero, mul_one]
  ring

private lemma diffOp_prod_dualZVar_biharmonic_r_eq_zero_iff {r : ℕ} (hr : 2 ≤ r) {a b : ℂ}
    (hb0 : b ≠ 0) {ζ : Fin r → ℂ} (hζ : ∀ j, ‖ζ j‖ = 1) :
    diffOp (∏ j : Fin r, (dualZVar + C (ζ j) * dualZBarVar))
        (biharmonicComplexForm (r + 2) a b) = 0 ↔
      ∑ j, ζ j = -a / b ∧ ∏ j, ζ j = -b / star b := by
  rw [diffOp_prod_dualZVar_biharmonic_r hr a b ζ hζ]
  have hdesc0 : (((r + 2).descFactorial r : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (descFactorial_pos_of_le (by omega)).ne'
  have hfac0 : ((r + 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsb0 : star b ≠ 0 := star_ne_zero.mpr hb0
  constructor
  · intro h
    have hev1 := congrArg (eval ![1 / 2, -Complex.I / 2]) h
    have hev2 := congrArg (eval ![1, 0]) h
    simp only [map_add, map_mul, map_pow, eval_C, zVar_eval_half_neg_I, zBarVar_eval_half_neg_I,
      one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, map_zero] at hev1
    simp only [map_add, map_mul, map_pow, eval_C, zVar_eval_one_zero, zBarVar_eval_one_zero,
      one_pow, mul_one, map_zero] at hev2
    have h1 : a + b * ∑ j, ζ j = 0 := (mul_eq_zero.mp hev1).resolve_left hdesc0
    have h2 : b + star b * ∏ j, ζ j = 0 := by
      rw [h1, mul_zero, star_zero, mul_zero, mul_zero, zero_add, add_zero] at hev2
      exact (mul_eq_zero.mp hev2).resolve_left hfac0
    refine ⟨eq_div_of_mul_eq hb0 (by linear_combination h1),
      eq_div_of_mul_eq hsb0 (by linear_combination h2)⟩
  · rintro ⟨hsum, hprod⟩
    have h1 : a + b * ∑ j, ζ j = 0 := by rw [hsum, mul_div_cancel₀ _ hb0]; ring
    have h2 : b + star b * ∏ j, ζ j = 0 := by rw [hprod, mul_div_cancel₀ _ hsb0]; ring
    simp only [h1, h2, star_zero, mul_zero, map_zero, zero_mul, add_zero]

private lemma diffOp_prod_dualZVar_biharmonic_r_succ_eq_zero_iff {r : ℕ} (a b : ℂ)
    {ζ : Fin (r + 1) → ℂ} (hζ : ∀ j, ‖ζ j‖ = 1) :
    diffOp (∏ j : Fin (r + 1), (dualZVar + C (ζ j) * dualZBarVar))
        (biharmonicComplexForm (r + 2) a b) = 0 ↔
      a + b * ∑ j, ζ j + star b * ∏ j, ζ j = 0 := by
  rw [diffOp_prod_dualZVar_biharmonic_r_succ a b ζ hζ]
  have hfac0 : ((r + 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  constructor
  · intro h
    have hev := congrArg (eval ![1 / 2, -Complex.I / 2]) h
    simp only [map_add, map_mul, eval_C, zVar_eval_half_neg_I, zBarVar_eval_half_neg_I,
      mul_one, mul_zero, add_zero, map_zero] at hev
    exact (mul_eq_zero.mp hev).resolve_left hfac0
  · intro h
    simp only [h, star_zero, mul_zero, map_zero, zero_mul, add_zero]

private lemma mem_apolarAnnihilator_iff_diffOp_map_eq_zero {f φ : MvPolynomial (Fin 2) ℝ} :
    φ ∈ apolarAnnihilator f ↔
      diffOp (φ.map (algebraMap ℝ ℂ)) (f.map (algebraMap ℝ ℂ)) = 0 := by
  rw [mem_apolarAnnihilator_iff]
  refine ⟨fun h ↦ by rw [← map_diffOp, h, map_zero], fun h ↦ ?_⟩
  rw [← map_diffOp] at h
  exact MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
    (by rw [h, map_zero])

private lemma exists_real_prod_dualZVar {s : ℕ} {ζ : Fin s → ℂ} (hζ : ∀ j, ‖ζ j‖ = 1) :
    ∃ (φ : MvPolynomial (Fin 2) ℝ) (c₀ : ℂ), c₀ ≠ 0 ∧
      φ.map (algebraMap ℝ ℂ) = C c₀ * ∏ j : Fin s, (dualZVar + C (ζ j) * dualZBarVar) := by
  obtain ⟨γ, v, hγ0, _, _, hprod⟩ := prod_dualZVar_eq_mul_prod_linearForm hζ
  have hprod0 : ∏ j : Fin s, γ j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hγ0 j
  refine ⟨∏ j : Fin s, linearForm (v j), (∏ j : Fin s, γ j)⁻¹, inv_ne_zero hprod0, ?_⟩
  rw [hprod, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hprod0, map_one, one_mul]

private lemma exists_mem_apolar_prod_dualZVar_iff {f : MvPolynomial (Fin 2) ℝ} {d s : ℕ}
    (hd : 3 ≤ d) (hf : f.IsHomogeneous d) (hb : IsBiharmonic f)
    (R : MvPolynomial (Fin 2) ℝ → Prop) (P Q : (Fin s → ℂ) → Prop)
    (hR : ∀ φ, R φ ↔ ∃ (c₀ : ℂ) (ζ : Fin s → ℂ), c₀ ≠ 0 ∧ (∀ j, ‖ζ j‖ = 1) ∧ P ζ ∧
      φ.map (algebraMap ℝ ℂ) = C c₀ * ∏ j : Fin s, (dualZVar + C (ζ j) * dualZBarVar))
    (hQ : ∀ ζ : Fin s → ℂ, (∀ j, ‖ζ j‖ = 1) →
      (diffOp (∏ j : Fin s, (dualZVar + C (ζ j) * dualZBarVar))
        (biharmonicComplexForm d (biharmonicCoeffA d f) (biharmonicCoeffB d f)) = 0 ↔
          Q ζ)) :
    (∃ φ ∈ apolarAnnihilator f, R φ) ↔ ∃ ζ : Fin s → ℂ, (∀ j, ‖ζ j‖ = 1) ∧ P ζ ∧ Q ζ := by
  have hfc := eq_biharmonicComplexForm hd hf hb
  constructor
  · rintro ⟨φ, hφ_mem, hφ_R⟩
    obtain ⟨c₀, ζ, hc₀, hζ, hP, hφ_eq⟩ := (hR φ).mp hφ_R
    rw [mem_apolarAnnihilator_iff_diffOp_map_eq_zero, hφ_eq, hfc, diffOp_C_mul, mul_eq_zero,
      C_eq_zero] at hφ_mem
    exact ⟨ζ, hζ, hP, (hQ ζ hζ).mp (hφ_mem.resolve_left hc₀)⟩
  · rintro ⟨ζ, hζ, hP, hQζ⟩
    obtain ⟨φ, c₀, hc₀, hφ_eq⟩ := exists_real_prod_dualZVar hζ
    refine ⟨φ, ?_, (hR φ).mpr ⟨c₀, ζ, hc₀, hζ, hP, hφ_eq⟩⟩
    rw [mem_apolarAnnihilator_iff_diffOp_map_eq_zero, hφ_eq, hfc, diffOp_C_mul,
      (hQ ζ hζ).mpr hQζ, mul_zero]

/-- Apolarity reduction in degree `r = d - 2`: `(f^⊥)_r` contains a real-rooted form iff there
exist unit-modulus `ζ_1, ..., ζ_r` with `∑ ζ_j = -a / b` and `∏ ζ_j = -b / star b`. -/
theorem exists_isRealRooted_mem_apolar_r_iff {f : MvPolynomial (Fin 2) ℝ} {d r : ℕ}
    (hr : 2 ≤ r) (hd : d = r + 2) (hf : f.IsHomogeneous d) (hb : IsBiharmonic f)
    (hb0 : biharmonicCoeffB d f ≠ 0) :
    (∃ φ ∈ apolarAnnihilator f, IsRealRooted φ r) ↔
      ∃ ζ : Fin r → ℂ,
        (∀ j, ‖ζ j‖ = 1) ∧
          ∑ j, ζ j = -biharmonicCoeffA d f / biharmonicCoeffB d f ∧
          ∏ j, ζ j = -biharmonicCoeffB d f / star (biharmonicCoeffB d f) := by
  subst hd
  simpa only [true_and] using exists_mem_apolar_prod_dualZVar_iff (by omega) hf hb
    (IsRealRooted · r) (fun _ ↦ True)
    (fun ζ ↦ ∑ j, ζ j = -biharmonicCoeffA (r + 2) f / biharmonicCoeffB (r + 2) f ∧
      ∏ j, ζ j = -biharmonicCoeffB (r + 2) f / star (biharmonicCoeffB (r + 2) f))
    (fun φ ↦ by rw [isRealRooted_iff_exists_prod_dualZVar]; simp only [true_and])
    fun ζ hζ ↦ diffOp_prod_dualZVar_biharmonic_r_eq_zero_iff hr hb0 hζ

/-- Square-free apolarity reduction in degree `r = d - 2`. -/
theorem exists_isSquarefreeRealRooted_mem_apolar_r_iff {f : MvPolynomial (Fin 2) ℝ} {d r : ℕ}
    (hr : 2 ≤ r) (hd : d = r + 2) (hf : f.IsHomogeneous d) (hb : IsBiharmonic f)
    (hb0 : biharmonicCoeffB d f ≠ 0) :
    (∃ φ ∈ apolarAnnihilator f, IsSquarefreeRealRooted φ r) ↔
      ∃ ζ : Fin r → ℂ,
        (∀ j, ‖ζ j‖ = 1) ∧ Function.Injective ζ ∧
          ∑ j, ζ j = -biharmonicCoeffA d f / biharmonicCoeffB d f ∧
          ∏ j, ζ j = -biharmonicCoeffB d f / star (biharmonicCoeffB d f) := by
  subst hd
  exact exists_mem_apolar_prod_dualZVar_iff (by omega) hf hb (IsSquarefreeRealRooted · r)
    Function.Injective
    (fun ζ ↦ ∑ j, ζ j = -biharmonicCoeffA (r + 2) f / biharmonicCoeffB (r + 2) f ∧
      ∏ j, ζ j = -biharmonicCoeffB (r + 2) f / star (biharmonicCoeffB (r + 2) f))
    (fun _ ↦ isSquarefreeRealRooted_iff_exists_prod_dualZVar)
    fun ζ hζ ↦ diffOp_prod_dualZVar_biharmonic_r_eq_zero_iff hr hb0 hζ

/-- Apolarity reduction in degree `r + 1 = d - 1`: `(f^⊥)_{r+1}` contains a real-rooted form iff
there exist unit-modulus `ζ_1, ..., ζ_{r+1}` with `a + b ∑ ζ_j + star b ∏ ζ_j = 0`. -/
theorem exists_isRealRooted_mem_apolar_r_succ_iff {f : MvPolynomial (Fin 2) ℝ} {d r : ℕ}
    (hr : 1 ≤ r) (hd : d = r + 2) (hf : f.IsHomogeneous d) (hb : IsBiharmonic f) :
    (∃ φ ∈ apolarAnnihilator f, IsRealRooted φ (r + 1)) ↔
      ∃ ζ : Fin (r + 1) → ℂ,
        (∀ j, ‖ζ j‖ = 1) ∧
          biharmonicCoeffA d f + biharmonicCoeffB d f * ∑ j, ζ j +
            star (biharmonicCoeffB d f) * ∏ j, ζ j = 0 := by
  subst hd
  simpa only [true_and] using exists_mem_apolar_prod_dualZVar_iff (by omega) hf hb
    (IsRealRooted · (r + 1)) (fun _ ↦ True)
    (fun ζ ↦ biharmonicCoeffA (r + 2) f + biharmonicCoeffB (r + 2) f * ∑ j, ζ j +
      star (biharmonicCoeffB (r + 2) f) * ∏ j, ζ j = 0)
    (fun φ ↦ by rw [isRealRooted_iff_exists_prod_dualZVar]; simp only [true_and])
    fun ζ hζ ↦ diffOp_prod_dualZVar_biharmonic_r_succ_eq_zero_iff _ _ hζ

/-- Square-free apolarity reduction in degree `r + 1 = d - 1`. -/
theorem exists_isSquarefreeRealRooted_mem_apolar_r_succ_iff {f : MvPolynomial (Fin 2) ℝ} {d r : ℕ}
    (hr : 1 ≤ r) (hd : d = r + 2) (hf : f.IsHomogeneous d) (hb : IsBiharmonic f) :
    (∃ φ ∈ apolarAnnihilator f, IsSquarefreeRealRooted φ (r + 1)) ↔
      ∃ ζ : Fin (r + 1) → ℂ,
        (∀ j, ‖ζ j‖ = 1) ∧ Function.Injective ζ ∧
          biharmonicCoeffA d f + biharmonicCoeffB d f * ∑ j, ζ j +
            star (biharmonicCoeffB d f) * ∏ j, ζ j = 0 := by
  subst hd
  exact exists_mem_apolar_prod_dualZVar_iff (by omega) hf hb
    (IsSquarefreeRealRooted · (r + 1)) Function.Injective
    (fun ζ ↦ biharmonicCoeffA (r + 2) f + biharmonicCoeffB (r + 2) f * ∑ j, ζ j +
      star (biharmonicCoeffB (r + 2) f) * ∏ j, ζ j = 0)
    (fun _ ↦ isSquarefreeRealRooted_iff_exists_prod_dualZVar)
    fun ζ hζ ↦ diffOp_prod_dualZVar_biharmonic_r_succ_eq_zero_iff _ _ hζ

end VietaReduction

/-! ### 4. Canonical Parameter `T_f`, Root-Choice Independence, and Theorem 3.4 -/

section RegionCriteria

/-- Canonical `r`-th root of `-b / star b` via principal argument `exp (i arg(-b / b̄) / r)`. -/
noncomputable def biharmonicRootEta (r : ℕ) (b : ℂ) : ℂ :=
  Complex.exp (Complex.I * (Complex.arg (-b / star b) / (r : ℝ)))

/-- Definitional expansion of `biharmonicRootEta`. -/
theorem biharmonicRootEta_def (r : ℕ) (b : ℂ) :
    biharmonicRootEta r b = Complex.exp (Complex.I * (Complex.arg (-b / star b) / (r : ℝ))) := by
  rw [biharmonicRootEta]

/-- The cycloidal criterion parameter `T = -a / (b * η)`. -/
noncomputable def biharmonicParamT (a b η : ℂ) : ℂ :=
  -a / (b * η)

/-- Definitional expansion of `biharmonicParamT`. -/
theorem biharmonicParamT_def :
    biharmonicParamT = fun a b η : ℂ ↦ -a / (b * η) := by rfl

/-- Evaluation of `biharmonicParamT`. -/
@[simp, grind =]
theorem biharmonicParamT_apply (a b η : ℂ) : biharmonicParamT a b η = -a / (b * η) := by rfl

/-- `biharmonicRootEta r b ^ r = -b / star b` whenever `1 ≤ r` and `b ≠ 0`. -/
theorem biharmonicRootEta_pow {r : ℕ} (hr : 1 ≤ r) {b : ℂ} (hb0 : b ≠ 0) :
    biharmonicRootEta r b ^ r = -b / star b := by
  have hnorm : ‖-b / star b‖ = 1 := by
    rw [norm_div, norm_neg, norm_star, div_self (norm_ne_zero_iff.mpr hb0)]
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [biharmonicRootEta_def, ← Complex.exp_nat_mul]
  conv_rhs => rw [← exp_I_arg_eq_of_norm_eq_one hnorm]
  congr 1
  push_cast
  field_simp

private lemma norm_eq_one_and_ne_zero_of_pow_eq {r : ℕ} (hr : 1 ≤ r) {b η : ℂ} (hb0 : b ≠ 0)
    (hη : η ^ r = -b / star b) : ‖η‖ = 1 ∧ η ≠ 0 := by
  have hn : ‖η‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg η) (by omega : r ≠ 0)).mp
    (by rw [← norm_pow, hη, norm_div, norm_neg, norm_star, div_self (norm_ne_zero_iff.mpr hb0)])
  exact ⟨hn, norm_ne_zero_iff.mp (by simp [hn])⟩

private lemma biharmonicParamT_rotation_eq {r : ℕ} (hr : 1 ≤ r) {a b η₁ η₂ : ℂ} (hb0 : b ≠ 0)
    (hη₁ : η₁ ^ r = -b / star b) (hη₂ : η₂ ^ r = -b / star b) :
    (η₂ / η₁) ^ r = 1 ∧ biharmonicParamT a b η₁ = (η₂ / η₁) * biharmonicParamT a b η₂ := by
  obtain ⟨_, h10⟩ := norm_eq_one_and_ne_zero_of_pow_eq hr hb0 hη₁
  obtain ⟨_, h20⟩ := norm_eq_one_and_ne_zero_of_pow_eq hr hb0 hη₂
  refine ⟨by rw [div_pow, hη₁, hη₂, div_self (div_ne_zero (neg_ne_zero.mpr hb0)
    (star_ne_zero.mpr hb0))], ?_⟩
  simp only [biharmonicParamT_apply]; field_simp

/-- Remark 3.5 (after Theorem 3.4): membership of `T_f` in `regionE r` is independent of the choice
of `r`-th root `η` of `-b / star b`. -/
theorem biharmonicParamT_mem_regionE_iff_of_pow_eq {r : ℕ} (hr : 1 ≤ r) {a b η₁ η₂ : ℂ}
    (hb0 : b ≠ 0) (hη₁ : η₁ ^ r = -b / star b) (hη₂ : η₂ ^ r = -b / star b) :
    biharmonicParamT a b η₁ ∈ regionE r ↔ biharmonicParamT a b η₂ ∈ regionE r :=
  let ⟨hζ, hT⟩ := biharmonicParamT_rotation_eq hr hb0 hη₁ hη₂; hT ▸ mul_mem_regionE_iff hr hζ

/-- Remark 3.5 (after Theorem 3.4): membership of `T_f` in `regionH r` is independent of the choice
of `r`-th root `η` of `-b / star b`. -/
theorem biharmonicParamT_mem_regionH_iff_of_pow_eq {r : ℕ} (hr : 1 ≤ r) {a b η₁ η₂ : ℂ}
    (hb0 : b ≠ 0) (hη₁ : η₁ ^ r = -b / star b) (hη₂ : η₂ ^ r = -b / star b) :
    biharmonicParamT a b η₁ ∈ regionH r ↔ biharmonicParamT a b η₂ ∈ regionH r :=
  let ⟨hζ, hT⟩ := biharmonicParamT_rotation_eq hr hb0 hη₁ hη₂; hT ▸ mul_mem_regionH_iff hr hζ

/-- Remark 3.5 (after Theorem 3.4): membership of `T_f` in `regionEDist r` is independent of the
choice of `r`-th root `η` of `-b / star b`. -/
theorem biharmonicParamT_mem_regionEDist_iff_of_pow_eq {r : ℕ} (hr : 1 ≤ r) {a b η₁ η₂ : ℂ}
    (hb0 : b ≠ 0) (hη₁ : η₁ ^ r = -b / star b) (hη₂ : η₂ ^ r = -b / star b) :
    biharmonicParamT a b η₁ ∈ regionEDist r ↔ biharmonicParamT a b η₂ ∈ regionEDist r :=
  let ⟨hζ, hT⟩ := biharmonicParamT_rotation_eq hr hb0 hη₁ hη₂
  hT ▸ mul_mem_regionEDist_iff hr hζ

/-- Remark 3.5 (after Theorem 3.4): membership of `T_f` in `regionHDist r` is independent of the
choice of `r`-th root `η` of `-b / star b`. -/
theorem biharmonicParamT_mem_regionHDist_iff_of_pow_eq {r : ℕ} (hr : 1 ≤ r) {a b η₁ η₂ : ℂ}
    (hb0 : b ≠ 0) (hη₁ : η₁ ^ r = -b / star b) (hη₂ : η₂ ^ r = -b / star b) :
    biharmonicParamT a b η₁ ∈ regionHDist r ↔ biharmonicParamT a b η₂ ∈ regionHDist r :=
  let ⟨hζ, hT⟩ := biharmonicParamT_rotation_eq hr hb0 hη₁ hη₂
  hT ▸ mul_mem_regionHDist_iff hr hζ

private lemma scale_paramN_iff {r : ℕ} (hr : 1 ≤ r) {a b η : ℂ} (hb0 : b ≠ 0)
    (hη : η ^ r = -b / star b) (P : (Fin r → ℂ) → Prop)
    (hP : ∀ c : ℂ, c ≠ 0 → ∀ x : Fin r → ℂ, P (fun j ↦ c * x j) ↔ P x) :
    (∃ ζ : Fin r → ℂ, (∀ j, ‖ζ j‖ = 1) ∧ P ζ ∧
        ∑ j, ζ j = -a / b ∧ ∏ j, ζ j = -b / star b) ↔
      ∃ ω : Fin r → ℂ, ((∀ j, ‖ω j‖ = 1) ∧ ∏ j, ω j = 1) ∧ P ω ∧
        ∑ j, ω j = biharmonicParamT a b η := by
  obtain ⟨hη_norm, hη0⟩ := norm_eq_one_and_ne_zero_of_pow_eq hr hb0 hη
  constructor
  · rintro ⟨ζ, hζ, hPζ, hsum, hprod⟩
    refine ⟨fun j ↦ η⁻¹ * ζ j, ⟨fun j ↦ by simp [hζ j, hη_norm], ?_⟩,
      (hP η⁻¹ (inv_ne_zero hη0) ζ).mpr hPζ, ?_⟩
    · simp_rw [← div_eq_inv_mul]
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        hprod, hη, div_self (div_ne_zero (neg_ne_zero.mpr hb0) (star_ne_zero.mpr hb0))]
    · simp_rw [← div_eq_inv_mul]; rw [← Finset.sum_div, hsum, biharmonicParamT_apply]; ring
  · rintro ⟨ω, ⟨hω, hprod⟩, hPω, hsum⟩
    refine ⟨fun j ↦ η * ω j, fun j ↦ by simp [hη_norm, hω j], (hP η hη0 ω).mpr hPω, ?_, ?_⟩
    · rw [← Finset.mul_sum, hsum, biharmonicParamT_apply]; field_simp
    · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        hη, hprod, mul_one]

private lemma scale_paramM_iff {r : ℕ} (hr : 1 ≤ r) {a b η : ℂ} (hb0 : b ≠ 0)
    (hη : η ^ r = -b / star b) (P : (Fin (r + 1) → ℂ) → Prop)
    (hP : ∀ c : ℂ, c ≠ 0 → ∀ x : Fin (r + 1) → ℂ, P (fun j ↦ c * x j) ↔ P x) :
    (∃ ζ : Fin (r + 1) → ℂ, (∀ j, ‖ζ j‖ = 1) ∧ P ζ ∧
        a + b * ∑ j, ζ j + star b * ∏ j, ζ j = 0) ↔
      ∃ ω : Fin (r + 1) → ℂ, (∀ j, ‖ω j‖ = 1) ∧ P ω ∧
        ∑ j, ω j - ∏ j, ω j = biharmonicParamT a b η := by
  obtain ⟨hη_norm, hη0⟩ := norm_eq_one_and_ne_zero_of_pow_eq hr hb0 hη
  have hsb0 : star b ≠ 0 := star_ne_zero.mpr hb0
  constructor
  · rintro ⟨ζ, hζ, hPζ, hzero⟩
    refine ⟨fun j ↦ η⁻¹ * ζ j, fun j ↦ by simp [hζ j, hη_norm],
      (hP η⁻¹ (inv_ne_zero hη0) ζ).mpr hPζ, ?_⟩
    simp_rw [← div_eq_inv_mul]
    rw [← Finset.sum_div, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, pow_succ, hη, biharmonicParamT_apply]
    field_simp; linear_combination hzero
  · rintro ⟨ω, hω, hPω, hzero⟩
    refine ⟨fun j ↦ η * ω j, fun j ↦ by simp [hη_norm, hω j], (hP η hη0 ω).mpr hPω, ?_⟩
    rw [← Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, pow_succ, hη]
    have hsum_eq : ∑ j, ω j = ∏ j, ω j + biharmonicParamT a b η := by linear_combination hzero
    rw [hsum_eq, biharmonicParamT_apply]; field_simp; ring

private lemma injective_mul_left_iff {α : Type*} (c : ℂ) (hc : c ≠ 0) (x : α → ℂ) :
    Function.Injective (fun j ↦ c * x j) ↔ Function.Injective x :=
  ⟨fun h i j hij ↦ h (by simpa [hc] using hij), fun h i j hij ↦ h (mul_left_cancel₀ hc hij)⟩

/-- Equivalence between real-rooted apolar annihilators of degree `r = d - 2` and
`T_f ∈ regionH r`. -/
theorem exists_isRealRooted_mem_apolar_r_iff_mem_regionH {f : MvPolynomial (Fin 2) ℝ} {d r : ℕ}
    (hr : 2 ≤ r) (hd : d = r + 2) (hf : f.IsHomogeneous d) (hb : IsBiharmonic f)
    (hb0 : biharmonicCoeffB d f ≠ 0) {η : ℂ}
    (hη : η ^ r = -biharmonicCoeffB d f / star (biharmonicCoeffB d f)) :
    (∃ φ ∈ apolarAnnihilator f, IsRealRooted φ r) ↔
      biharmonicParamT (biharmonicCoeffA d f) (biharmonicCoeffB d f) η ∈ regionH r := by
  rw [exists_isRealRooted_mem_apolar_r_iff hr hd hf hb hb0, mem_regionH_iff]
  simpa only [true_and] using
    scale_paramN_iff (by omega) hb0 hη (fun _ ↦ True) (fun _ _ _ ↦ Iff.rfl)
      (a := biharmonicCoeffA d f)

/-- Equivalence between square-free real-rooted apolar annihilators of degree `r = d - 2` and
`T_f ∈ regionHDist r`. -/
theorem exists_isSquarefreeRealRooted_mem_apolar_r_iff_mem_regionHDist
    {f : MvPolynomial (Fin 2) ℝ} {d r : ℕ} (hr : 2 ≤ r) (hd : d = r + 2)
    (hf : f.IsHomogeneous d) (hb : IsBiharmonic f) (hb0 : biharmonicCoeffB d f ≠ 0) {η : ℂ}
    (hη : η ^ r = -biharmonicCoeffB d f / star (biharmonicCoeffB d f)) :
    (∃ φ ∈ apolarAnnihilator f, IsSquarefreeRealRooted φ r) ↔
      biharmonicParamT (biharmonicCoeffA d f) (biharmonicCoeffB d f) η ∈ regionHDist r := by
  rw [exists_isSquarefreeRealRooted_mem_apolar_r_iff hr hd hf hb hb0, mem_regionHDist_iff]
  simpa only [← and_assoc] using
    scale_paramN_iff (by omega) hb0 hη Function.Injective injective_mul_left_iff
      (a := biharmonicCoeffA d f)

/-- Equivalence between real-rooted apolar annihilators of degree `r + 1 = d - 1` and
`T_f ∈ regionE r`. -/
theorem exists_isRealRooted_mem_apolar_r_succ_iff_mem_regionE {f : MvPolynomial (Fin 2) ℝ}
    {d r : ℕ} (hr : 1 ≤ r) (hd : d = r + 2) (hf : f.IsHomogeneous d) (hb : IsBiharmonic f)
    (hb0 : biharmonicCoeffB d f ≠ 0) {η : ℂ}
    (hη : η ^ r = -biharmonicCoeffB d f / star (biharmonicCoeffB d f)) :
    (∃ φ ∈ apolarAnnihilator f, IsRealRooted φ (r + 1)) ↔
      biharmonicParamT (biharmonicCoeffA d f) (biharmonicCoeffB d f) η ∈ regionE r := by
  rw [exists_isRealRooted_mem_apolar_r_succ_iff hr hd hf hb, mem_regionE_iff]
  simpa only [true_and] using
    scale_paramM_iff hr hb0 hη (fun _ ↦ True) (fun _ _ _ ↦ Iff.rfl) (a := biharmonicCoeffA d f)

/-- Equivalence between square-free real-rooted apolar annihilators of degree `r + 1 = d - 1` and
`T_f ∈ regionEDist r`. -/
theorem exists_isSquarefreeRealRooted_mem_apolar_r_succ_iff_mem_regionEDist
    {f : MvPolynomial (Fin 2) ℝ} {d r : ℕ} (hr : 1 ≤ r) (hd : d = r + 2)
    (hf : f.IsHomogeneous d) (hb : IsBiharmonic f) (hb0 : biharmonicCoeffB d f ≠ 0) {η : ℂ}
    (hη : η ^ r = -biharmonicCoeffB d f / star (biharmonicCoeffB d f)) :
    (∃ φ ∈ apolarAnnihilator f, IsSquarefreeRealRooted φ (r + 1)) ↔
      biharmonicParamT (biharmonicCoeffA d f) (biharmonicCoeffB d f) η ∈ regionEDist r := by
  rw [exists_isSquarefreeRealRooted_mem_apolar_r_succ_iff hr hd hf hb, mem_regionEDist_iff]
  simpa only [← and_assoc] using
    scale_paramM_iff hr hb0 hη Function.Injective injective_mul_left_iff
      (a := biharmonicCoeffA d f)

private lemma rank_trichotomy_iff {rk d : ℕ} (hd : 4 ≤ d)
    (hmem : rk ∈ ({d - 2, d - 1, d} : Set ℕ)) :
    (rk = d - 2 ↔ rk ≤ d - 2) ∧ (rk = d - 1 ↔ rk ≤ d - 1 ∧ ¬ rk ≤ d - 2) ∧
      (rk = d ↔ ¬ rk ≤ d - 1) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with rfl | rfl | rfl <;>
    exact ⟨⟨fun _ ↦ by omega, fun _ ↦ by omega⟩, ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩,
      ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩⟩

/-- Theorem 3.4 (harmonic subcase `b = 0`): if `f` is a nonzero biharmonic form of degree `d ≥ 3`
with `biharmonicCoeffB d f = 0`, then `waringRank f d = d` and `borderRank f d = d`. -/
theorem biharmonic_ranks_eq_deg_of_coeffB_eq_zero {f : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hd : 3 ≤ d) (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hb : IsBiharmonic f)
    (hb0 : biharmonicCoeffB d f = 0) :
    waringRank f d = d ∧ borderRank f d = d := by
  have hΔ : laplacian f = 0 := (biharmonic_laplacian_eq_zero_iff hd hf hb).mpr hb0
  exact ⟨harmonic_waringRank_eq_deg (by omega) hf hf0 hΔ,
    harmonic_borderRank_eq_deg (by omega) hf hf0 hΔ⟩

/-- Characterization of `waringRank f d = d - 2` in Theorem 3.4 (`4 ≤ d`, `b ≠ 0`). -/
theorem waringRank_eq_sub_two_iff_of_biharmonic {f : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hd : 4 ≤ d)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hb : IsBiharmonic f)
    (hb0 : biharmonicCoeffB d f ≠ 0) {η : ℂ}
    (hη : η ^ (d - 2) = -biharmonicCoeffB d f / star (biharmonicCoeffB d f)) :
    waringRank f d = d - 2 ↔
      biharmonicParamT (biharmonicCoeffA d f) (biharmonicCoeffB d f) η ∈ regionHDist (d - 2) := by
  rw [(rank_trichotomy_iff hd (biharmonic_waringRank_mem hd hf hf0 hb)).1,
    waringRank_le_iff_exists_isSquarefreeRealRooted hf]
  exact exists_isSquarefreeRealRooted_mem_apolar_r_iff_mem_regionHDist (by omega) (by omega)
    hf hb hb0 hη

/-- Characterization of `waringRank f d = d - 1` in Theorem 3.4 (`4 ≤ d`, `b ≠ 0`). -/
theorem waringRank_eq_sub_one_iff_of_biharmonic {f : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hd : 4 ≤ d)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hb : IsBiharmonic f)
    (hb0 : biharmonicCoeffB d f ≠ 0) {η : ℂ}
    (hη : η ^ (d - 2) = -biharmonicCoeffB d f / star (biharmonicCoeffB d f)) :
    waringRank f d = d - 1 ↔
      biharmonicParamT (biharmonicCoeffA d f) (biharmonicCoeffB d f) η ∈
        regionEDist (d - 2) \ regionHDist (d - 2) := by
  rw [(rank_trichotomy_iff hd (biharmonic_waringRank_mem hd hf hf0 hb)).2.1,
    show d - 1 = (d - 2) + 1 by omega, waringRank_le_iff_exists_isSquarefreeRealRooted hf,
    waringRank_le_iff_exists_isSquarefreeRealRooted hf,
    exists_isSquarefreeRealRooted_mem_apolar_r_succ_iff_mem_regionEDist
      (by omega : 1 ≤ d - 2) (by omega : d = d - 2 + 2) hf hb hb0 hη,
    exists_isSquarefreeRealRooted_mem_apolar_r_iff_mem_regionHDist
      (by omega : 2 ≤ d - 2) (by omega : d = d - 2 + 2) hf hb hb0 hη]
  rfl

/-- Characterization of `waringRank f d = d` in Theorem 3.4 (`4 ≤ d`, `b ≠ 0`). -/
theorem waringRank_eq_deg_iff_of_biharmonic {f : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hd : 4 ≤ d)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hb : IsBiharmonic f)
    (hb0 : biharmonicCoeffB d f ≠ 0) {η : ℂ}
    (hη : η ^ (d - 2) = -biharmonicCoeffB d f / star (biharmonicCoeffB d f)) :
    waringRank f d = d ↔
      biharmonicParamT (biharmonicCoeffA d f) (biharmonicCoeffB d f) η ∉ regionEDist (d - 2) := by
  rw [(rank_trichotomy_iff hd (biharmonic_waringRank_mem hd hf hf0 hb)).2.2,
    show d - 1 = (d - 2) + 1 by omega, waringRank_le_iff_exists_isSquarefreeRealRooted hf,
    exists_isSquarefreeRealRooted_mem_apolar_r_succ_iff_mem_regionEDist
      (by omega : 1 ≤ d - 2) (by omega : d = d - 2 + 2) hf hb hb0 hη]

/-- Characterization of `borderRank f d = d - 2` in Theorem 3.4 (`4 ≤ d`, `b ≠ 0`). -/
theorem borderRank_eq_sub_two_iff_of_biharmonic {f : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hd : 4 ≤ d)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hb : IsBiharmonic f)
    (hb0 : biharmonicCoeffB d f ≠ 0) {η : ℂ}
    (hη : η ^ (d - 2) = -biharmonicCoeffB d f / star (biharmonicCoeffB d f)) :
    borderRank f d = d - 2 ↔
      biharmonicParamT (biharmonicCoeffA d f) (biharmonicCoeffB d f) η ∈ regionH (d - 2) := by
  rw [(rank_trichotomy_iff hd (biharmonic_borderRank_mem hd hf hf0 hb)).1,
    borderRank_le_iff_exists_isRealRooted hf]
  exact exists_isRealRooted_mem_apolar_r_iff_mem_regionH (by omega) (by omega) hf hb hb0 hη

/-- Characterization of `borderRank f d = d - 1` in Theorem 3.4 (`4 ≤ d`, `b ≠ 0`). -/
theorem borderRank_eq_sub_one_iff_of_biharmonic {f : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hd : 4 ≤ d)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hb : IsBiharmonic f)
    (hb0 : biharmonicCoeffB d f ≠ 0) {η : ℂ}
    (hη : η ^ (d - 2) = -biharmonicCoeffB d f / star (biharmonicCoeffB d f)) :
    borderRank f d = d - 1 ↔
      biharmonicParamT (biharmonicCoeffA d f) (biharmonicCoeffB d f) η ∈
        regionE (d - 2) \ regionH (d - 2) := by
  rw [(rank_trichotomy_iff hd (biharmonic_borderRank_mem hd hf hf0 hb)).2.1,
    show d - 1 = (d - 2) + 1 by omega, borderRank_le_iff_exists_isRealRooted hf,
    borderRank_le_iff_exists_isRealRooted hf,
    exists_isRealRooted_mem_apolar_r_succ_iff_mem_regionE
      (by omega : 1 ≤ d - 2) (by omega : d = d - 2 + 2) hf hb hb0 hη,
    exists_isRealRooted_mem_apolar_r_iff_mem_regionH
      (by omega : 2 ≤ d - 2) (by omega : d = d - 2 + 2) hf hb hb0 hη]
  rfl

/-- Characterization of `borderRank f d = d` in Theorem 3.4 (`4 ≤ d`, `b ≠ 0`). -/
theorem borderRank_eq_deg_iff_of_biharmonic {f : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hd : 4 ≤ d)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hb : IsBiharmonic f)
    (hb0 : biharmonicCoeffB d f ≠ 0) {η : ℂ}
    (hη : η ^ (d - 2) = -biharmonicCoeffB d f / star (biharmonicCoeffB d f)) :
    borderRank f d = d ↔
      biharmonicParamT (biharmonicCoeffA d f) (biharmonicCoeffB d f) η ∉ regionE (d - 2) := by
  rw [(rank_trichotomy_iff hd (biharmonic_borderRank_mem hd hf hf0 hb)).2.2,
    show d - 1 = (d - 2) + 1 by omega, borderRank_le_iff_exists_isRealRooted hf,
    exists_isRealRooted_mem_apolar_r_succ_iff_mem_regionE
      (by omega : 1 ≤ d - 2) (by omega : d = d - 2 + 2) hf hb hb0 hη]

/-- **Theorem 3.4 (`waringRank`)**: exact real Waring rank formula for a nonzero biharmonic form
of degree `d ≥ 4` with `biharmonicCoeffB d f ≠ 0`. -/
theorem waringRank_eq_of_biharmonic {f : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hd : 4 ≤ d)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hb : IsBiharmonic f)
    (hb0 : biharmonicCoeffB d f ≠ 0) {η : ℂ}
    (hη : η ^ (d - 2) = -biharmonicCoeffB d f / star (biharmonicCoeffB d f)) :
    let T := biharmonicParamT (biharmonicCoeffA d f) (biharmonicCoeffB d f) η
    (T ∈ regionHDist (d - 2) → waringRank f d = d - 2) ∧
      (T ∈ regionEDist (d - 2) \ regionHDist (d - 2) → waringRank f d = d - 1) ∧
      (T ∉ regionEDist (d - 2) → waringRank f d = d) := by
  intro T
  exact ⟨(waringRank_eq_sub_two_iff_of_biharmonic hd hf hf0 hb hb0 hη).mpr,
    (waringRank_eq_sub_one_iff_of_biharmonic hd hf hf0 hb hb0 hη).mpr,
    (waringRank_eq_deg_iff_of_biharmonic hd hf hf0 hb hb0 hη).mpr⟩

/-- **Theorem 3.4 (`borderRank`)**: exact real border rank formula for a nonzero biharmonic form
of degree `d ≥ 4` with `biharmonicCoeffB d f ≠ 0`. -/
theorem borderRank_eq_of_biharmonic {f : MvPolynomial (Fin 2) ℝ} {d : ℕ} (hd : 4 ≤ d)
    (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) (hb : IsBiharmonic f)
    (hb0 : biharmonicCoeffB d f ≠ 0) {η : ℂ}
    (hη : η ^ (d - 2) = -biharmonicCoeffB d f / star (biharmonicCoeffB d f)) :
    let T := biharmonicParamT (biharmonicCoeffA d f) (biharmonicCoeffB d f) η
    (T ∈ regionH (d - 2) → borderRank f d = d - 2) ∧
      (T ∈ regionE (d - 2) \ regionH (d - 2) → borderRank f d = d - 1) ∧
      (T ∉ regionE (d - 2) → borderRank f d = d) := by
  intro T
  exact ⟨(borderRank_eq_sub_two_iff_of_biharmonic hd hf hf0 hb hb0 hη).mpr,
    (borderRank_eq_sub_one_iff_of_biharmonic hd hf hf0 hb hb0 hη).mpr,
    (borderRank_eq_deg_iff_of_biharmonic hd hf hf0 hb hb0 hη).mpr⟩

end RegionCriteria

end Papers.arxiv_2610_17565
