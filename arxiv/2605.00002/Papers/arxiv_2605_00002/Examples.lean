module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Vajahat Karim Khan, Vijendra Kumar Varshney, and Md. Kalimuddin
Ahmad, "Fixed-Time Convergence of Time-Varying Neurodynamic Systems for Mixed
Variational Inequalities", arXiv:2605.00002 (v1),
https://arxiv.org/abs/2605.00002. Original paper copyright (c) 2026 Vajahat Karim
Khan, Vijendra Kumar Varshney, and Md. Kalimuddin Ahmad, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Papers.arxiv_2605_00002.TVPNM

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Numerical Example: 5-Dimensional Nonlinear Complementarity Problem (Section 5)

Complete formalization of the 5-dimensional Nonlinear Complementarity Problem (NCP) in
`arXiv:2605.00002v1` (Section 5, Example 1) on `EuclideanSpace ℝ (Fin 5)` with nonnegative
orthant constraint `Ω₅ = {w | ∀ i, 0 ≤ w i}` and operator `Υ(w) = arctan(w) + B w + p`:

1. **Problem data and matrix representation**: `Papers.arxiv_2605_00002.ex1Constraint`,
   `Papers.arxiv_2605_00002.ex1Matrix`, `Papers.arxiv_2605_00002.ex1Adj`,
   `Papers.arxiv_2605_00002.ex1B`,
   `Papers.arxiv_2605_00002.ex1ArctanVec`, `Papers.arxiv_2605_00002.ex1WStar`,
   `Papers.arxiv_2605_00002.ex1P`,
   `Papers.arxiv_2605_00002.ex1Upsilon`, and the five benchmark initial conditions
   `Papers.arxiv_2605_00002.ex1Init1`–
   `Papers.arxiv_2605_00002.ex1Init5`.
2. **Exact spectral and monotonicity verification**: an integer sum-of-squares identity
   `2 * (3 * ‖u‖^2 - ‖ex1Adj u‖^2) = (2 u₀ - u₂)^2 + 2 (u₁ - u₃)^2 + (u₂ - 2 u₄)^2` proving
   `‖ex1Adj u‖ ≤ √3 * ‖u‖`, `‖B u‖ ≤ (3 + √3) * ‖u‖`, and `⟪B u, u⟫ ≥ (3 - √3) * ‖u‖^2`.
   Combined with monotonicity and `1`-Lipschitz continuity of `Real.arctan`, `ex1Upsilon`
   satisfies `(1)` / `(A1)` with modulus `ζ = 3 - √3` and global `(A2)` with constant
   `L = 4 + √3`.
3. **NCP optimality and repaired fixed-time convergence**: verification that `ex1WStar` uniquely
   solves `VI(ex1Constraint, ex1Upsilon)` (and the equivalent NCP condition), verification of
   `(A3)` (`μ * L^2 < 2 * ζ`) at repaired step size `μ = 1 / 15` (`1 / 15 * (4 + √3)^2 <
   2 * (3 - √3)`), and specialization of `Papers.arxiv_2605_00002.fxtPdm_fixedTime_convergence` at
   `ρ₁ = 1 / 2`, `ρ₂ = 8 / 5`, `β₁ = β₂ = 50`, `β₃ = 20`, `μ = 1 / 15` across all five initial
   conditions.

## Main declarations

* `Papers.arxiv_2605_00002.ex1Constraint`, `Papers.arxiv_2605_00002.ex1Matrix`,
  `Papers.arxiv_2605_00002.ex1Adj`,
  `Papers.arxiv_2605_00002.ex1B`, `Papers.arxiv_2605_00002.ex1ArctanVec`,
  `Papers.arxiv_2605_00002.ex1WStar`, `Papers.arxiv_2605_00002.ex1P`,
  `Papers.arxiv_2605_00002.ex1Upsilon`.
* `Papers.arxiv_2605_00002.ex1Constraint_nonempty`,
  `Papers.arxiv_2605_00002.ex1Constraint_isClosed`,
  `Papers.arxiv_2605_00002.ex1Constraint_convex`, `Papers.arxiv_2605_00002.ex1B_eq_mulVec`.
* `Papers.arxiv_2605_00002.norm_ex1Adj_le`, `Papers.arxiv_2605_00002.norm_ex1B_sub_le`,
  `Papers.arxiv_2605_00002.inner_ex1B_sub_ge`,
  `Papers.arxiv_2605_00002.ex1Upsilon_isStronglyMonotone`,
  `Papers.arxiv_2605_00002.ex1Upsilon_A1`, `Papers.arxiv_2605_00002.ex1Upsilon_A2`,
  `Papers.arxiv_2605_00002.ex1Upsilon_A3_repaired`.
* `Papers.arxiv_2605_00002.ex1WStar_sol`, `Papers.arxiv_2605_00002.ex1Init1`,
  `Papers.arxiv_2605_00002.ex1Init2`,
  `Papers.arxiv_2605_00002.ex1Init3`, `Papers.arxiv_2605_00002.ex1Init4`,
  `Papers.arxiv_2605_00002.ex1Init5`,
  `Papers.arxiv_2605_00002.ex1_fxtPdm_convergence`,
  `Papers.arxiv_2605_00002.ex1_fxtPdm_initial_states_converge`.

## Source correspondence

* `main.tex` (`arXiv:2605.00002v1`, Section 5, Example 1):
  - Operator `Υ`, matrix `B`, equilibrium `w*`, and `p`: `Papers.arxiv_2605_00002.ex1Upsilon`,
    `Papers.arxiv_2605_00002.ex1Matrix`, `Papers.arxiv_2605_00002.ex1B`,
    `Papers.arxiv_2605_00002.ex1WStar`, `Papers.arxiv_2605_00002.ex1P`.
  - Assumptions `(A1)–(A3)` (repaired `μ = 1 / 15`): `Papers.arxiv_2605_00002.ex1Upsilon_A1`,
    `Papers.arxiv_2605_00002.ex1Upsilon_A2`, `Papers.arxiv_2605_00002.ex1Upsilon_A3_repaired`.
  - Five initial points `x⁽¹⁾(0)–x⁽⁵⁾(0)` and `FXT-PDM` convergence:
    `Papers.arxiv_2605_00002.ex1Init1`–`Papers.arxiv_2605_00002.ex1Init5`,
    `Papers.arxiv_2605_00002.ex1_fxtPdm_convergence`,
    `Papers.arxiv_2605_00002.ex1_fxtPdm_initial_states_converge`.

## Formalization Notes

* In `arXiv:2605.00002v1` (Section 5, Example 1), the parameter choice `μ = 0.5` violates `(A3)`
  (`μ * L^2 < 2 * ζ`) for every valid strong pseudomonotonicity modulus `ζ` and Lipschitz constant
  `L` on `ex1Constraint`; this module proves `(A3)` at the repaired step size `μ = 1 / 15`, while
  the formal disproof for `μ = 0.5` appears in `ErrataCounterexamples.lean`.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_00002

/-! ### 1. Problem Data on `EuclideanSpace ℝ (Fin 5)` -/

section Ex1Defs

/-- Nonnegative orthant constraint `Ω₅ = {w ∈ ℝ⁵ | ∀ i, 0 ≤ wᵢ}` for the Section 5 NCP. -/
def ex1Constraint : Set (EuclideanSpace ℝ (Fin 5)) :=
  {w | ∀ i, 0 ≤ w i}

/-- Definitional unfolding of `Papers.arxiv_2605_00002.ex1Constraint`. -/
lemma ex1Constraint_def :
    ex1Constraint = {w : EuclideanSpace ℝ (Fin 5) | ∀ i, 0 ≤ w i} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2605_00002.ex1Constraint`. -/
@[simp, grind =]
theorem mem_ex1Constraint_iff {w : EuclideanSpace ℝ (Fin 5)} :
    w ∈ ex1Constraint ↔ ∀ i, 0 ≤ w i :=
  Iff.rfl

/-- Tridiagonal `5 × 5` matrix `B` with diagonal `3` and off-diagonal `-1` from Section 5. -/
def ex1Matrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of
    ![![ 3, -1,  0,  0,  0],
      ![-1,  3, -1,  0,  0],
      ![ 0, -1,  3, -1,  0],
      ![ 0,  0, -1,  3, -1],
      ![ 0,  0,  0, -1,  3]]

/-- Definitional unfolding of `Papers.arxiv_2605_00002.ex1Matrix`. -/
lemma ex1Matrix_def :
    ex1Matrix = Matrix.of
      ![![ 3, -1,  0,  0,  0],
        ![-1,  3, -1,  0,  0],
        ![ 0, -1,  3, -1,  0],
        ![ 0,  0, -1,  3, -1],
        ![ 0,  0,  0, -1,  3]] :=
  rfl

/-- Path-graph adjacency operator on `EuclideanSpace ℝ (Fin 5)`:
`ex1Adj u = (u₁, u₀ + u₂, u₁ + u₃, u₂ + u₄, u₃)`. -/
def ex1Adj (u : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![u 1, u 0 + u 2, u 1 + u 3, u 2 + u 4, u 3]

/-- Definitional unfolding of `Papers.arxiv_2605_00002.ex1Adj`. -/
lemma ex1Adj_def (u : EuclideanSpace ℝ (Fin 5)) :
    ex1Adj u = WithLp.toLp 2 ![u 1, u 0 + u 2, u 1 + u 3, u 2 + u 4, u 3] :=
  rfl

/-- Linear operator `u ↦ 3 • u - ex1Adj u` representing multiplication by
`Papers.arxiv_2605_00002.ex1Matrix`.
-/
def ex1B (u : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  3 • u - ex1Adj u

/-- Definitional unfolding of `Papers.arxiv_2605_00002.ex1B`. -/
lemma ex1B_def (u : EuclideanSpace ℝ (Fin 5)) :
    ex1B u = 3 • u - ex1Adj u :=
  rfl

/-- Componentwise `arctan` map `w ↦ (arctan (w₀), ..., arctan (w₄))` on `EuclideanSpace ℝ (Fin 5)`.
-/
noncomputable def ex1ArctanVec (w : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 (fun i ↦ Real.arctan (w i))

/-- Definitional unfolding of `Papers.arxiv_2605_00002.ex1ArctanVec`. -/
lemma ex1ArctanVec_def (w : EuclideanSpace ℝ (Fin 5)) :
    ex1ArctanVec w = WithLp.toLp 2 (fun i ↦ Real.arctan (w i)) :=
  rfl

/-- Target equilibrium point `w* = (1, 2.8, 0.5, 0, 1.5)` of Section 5, Example 1. -/
noncomputable def ex1WStar : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![1, 14 / 5, 1 / 2, 0, 3 / 2]

/-- Definitional unfolding of `Papers.arxiv_2605_00002.ex1WStar`. -/
lemma ex1WStar_def :
    ex1WStar = WithLp.toLp 2 ![1, 14 / 5, 1 / 2, 0, 3 / 2] :=
  rfl

/-- Exact offset vector `p = -arctan(w*) - B w*` making `w*` an equilibrium of `ex1Upsilon`. -/
noncomputable def ex1P : EuclideanSpace ℝ (Fin 5) :=
  -ex1ArctanVec ex1WStar - ex1B ex1WStar

/-- Definitional unfolding of `Papers.arxiv_2605_00002.ex1P`. -/
lemma ex1P_def :
    ex1P = -ex1ArctanVec ex1WStar - ex1B ex1WStar :=
  rfl

/-- Nonlinear complementarity operator `Υ(w) = ex1ArctanVec w + ex1B w + ex1P` of Example 1. -/
noncomputable def ex1Upsilon (w : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  ex1ArctanVec w + ex1B w + ex1P

/-- Definitional unfolding of `Papers.arxiv_2605_00002.ex1Upsilon`. -/
lemma ex1Upsilon_def (w : EuclideanSpace ℝ (Fin 5)) :
    ex1Upsilon w = ex1ArctanVec w + ex1B w + ex1P :=
  rfl

/-- First benchmark initial condition `(5, 1, 2, 4, -2.5)` of Example 1. -/
noncomputable def ex1Init1 : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![5, 1, 2, 4, -5 / 2]

/-- Second benchmark initial condition `(-4, 2.5, 2, 3, 1)` of Example 1. -/
noncomputable def ex1Init2 : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![-4, 5 / 2, 2, 3, 1]

/-- Third benchmark initial condition `(3.5, -3, 4, 2, 2.5)` of Example 1. -/
noncomputable def ex1Init3 : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![7 / 2, -3, 4, 2, 5 / 2]

/-- Fourth benchmark initial condition `(2, 4, 3, -1, 3.5)` of Example 1. -/
noncomputable def ex1Init4 : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![2, 4, 3, -1, 7 / 2]

/-- Fifth benchmark initial condition `(1.5, 5, -0.5, 0.2, 4)` of Example 1. -/
noncomputable def ex1Init5 : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![3 / 2, 5, -1 / 2, 1 / 5, 4]

end Ex1Defs

/-! ### 2. Constraint Geometry, Matrix Identity, and Assumptions `(A1)–(A3)` -/

section Ex1Estimates

theorem ex1Constraint_nonempty : ex1Constraint.Nonempty :=
  ⟨0, fun _ ↦ le_rfl⟩

theorem ex1Constraint_isClosed : IsClosed ex1Constraint := by
  have heq : ex1Constraint = ⋂ i : Fin 5, {w : EuclideanSpace ℝ (Fin 5) | 0 ≤ w i} := by
    ext w
    simp [ex1Constraint_def]
  rw [heq]
  refine isClosed_iInter fun i ↦ ?_
  have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin 5) ↦ w i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 5 ↦ ℝ) i)
  exact isClosed_Ici.preimage hcont

theorem ex1Constraint_convex : Convex ℝ ex1Constraint := by
  intro x hx y hy a b ha hb _ i
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- Exact identification of `Papers.arxiv_2605_00002.ex1B u` with `ex1Matrix.mulVec u`. -/
theorem ex1B_eq_mulVec (u : EuclideanSpace ℝ (Fin 5)) :
    ex1B u = WithLp.toLp 2 (ex1Matrix.mulVec u) := by
  ext i
  rw [ex1B_def, ex1Adj_def, ex1Matrix_def]
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> ring

private lemma ex1Adj_sub (x y : EuclideanSpace ℝ (Fin 5)) :
    ex1Adj x - ex1Adj y = ex1Adj (x - y) := by
  ext i
  rw [ex1Adj_def]
  fin_cases i <;> simp [ex1Adj_def] <;> ring

private lemma ex1B_sub (x y : EuclideanSpace ℝ (Fin 5)) :
    ex1B x - ex1B y = ex1B (x - y) := by
  rw [ex1B_def, ex1B_def, ex1B_def]
  have hid := ex1Adj_sub x y
  ext i
  fin_cases i <;> simp [ex1Adj_def] <;> ring

/-- Exact integer sum-of-squares identity `‖ex1Adj u‖^2 ≤ 3 * ‖u‖^2`. -/
theorem norm_ex1Adj_sq_le (u : EuclideanSpace ℝ (Fin 5)) :
    ‖ex1Adj u‖ ^ 2 ≤ 3 * ‖u‖ ^ 2 := by
  have hu : ‖u‖ ^ 2 = ∑ i : Fin 5, (u i) ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq u
  have hadj : ‖ex1Adj u‖ ^ 2 =
      (u 1) ^ 2 + (u 0 + u 2) ^ 2 + (u 1 + u 3) ^ 2 + (u 2 + u 4) ^ 2 + (u 3) ^ 2 := by
    simpa [ex1Adj_def, Real.norm_eq_abs, sq_abs, Fin.sum_univ_five] using
      EuclideanSpace.norm_sq_eq (ex1Adj u)
  rw [hu, hadj, Fin.sum_univ_five]
  have hid :
      2 * (3 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2) -
        (u 1 ^ 2 + (u 0 + u 2) ^ 2 + (u 1 + u 3) ^ 2 + (u 2 + u 4) ^ 2 + u 3 ^ 2)) =
      (2 * u 0 - u 2) ^ 2 + 2 * (u 1 - u 3) ^ 2 + (u 2 - 2 * u 4) ^ 2 := by
    ring
  nlinarith [sq_nonneg (2 * u 0 - u 2), sq_nonneg (u 1 - u 3), sq_nonneg (u 2 - 2 * u 4)]

/-- Spectral norm bound `‖ex1Adj u‖ ≤ √3 * ‖u‖`. -/
theorem norm_ex1Adj_le (u : EuclideanSpace ℝ (Fin 5)) :
    ‖ex1Adj u‖ ≤ Real.sqrt 3 * ‖u‖ := by
  have hsq : ‖ex1Adj u‖ ^ 2 ≤ (Real.sqrt 3 * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    exact norm_ex1Adj_sq_le u
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).2

/-- Operator norm bound `‖ex1B x - ex1B y‖ ≤ (3 + √3) * ‖x - y‖`. -/
theorem norm_ex1B_sub_le (x y : EuclideanSpace ℝ (Fin 5)) :
    ‖ex1B x - ex1B y‖ ≤ (3 + Real.sqrt 3) * ‖x - y‖ := by
  rw [ex1B_sub, ex1B_def]
  have h3 : (3 : ℕ) • (x - y) = (3 : ℝ) • (x - y) := by rw [← Nat.cast_smul_eq_nsmul ℝ 3]; norm_cast
  calc ‖(3 : ℕ) • (x - y) - ex1Adj (x - y)‖
      ≤ ‖(3 : ℝ) • (x - y)‖ + ‖ex1Adj (x - y)‖ := by rw [h3]; exact norm_sub_le _ _
    _ = 3 * ‖x - y‖ + ‖ex1Adj (x - y)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    _ ≤ 3 * ‖x - y‖ + Real.sqrt 3 * ‖x - y‖ := by gcongr; exact norm_ex1Adj_le _
    _ = (3 + Real.sqrt 3) * ‖x - y‖ := by ring

/-- Strong monotonicity lower bound `(3 - √3) * ‖x - y‖^2 ≤ ⟪ex1B x - ex1B y, x - y⟫`. -/
theorem inner_ex1B_sub_ge (x y : EuclideanSpace ℝ (Fin 5)) :
    (3 - Real.sqrt 3) * ‖x - y‖ ^ 2 ≤ ⟪ex1B x - ex1B y, x - y⟫ := by
  have h3 : (3 : ℕ) • (x - y) = (3 : ℝ) • (x - y) := by rw [← Nat.cast_smul_eq_nsmul ℝ 3]; norm_cast
  rw [ex1B_sub, ex1B_def, h3, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hcs : ⟪ex1Adj (x - y), x - y⟫ ≤ Real.sqrt 3 * ‖x - y‖ ^ 2 := by
    calc ⟪ex1Adj (x - y), x - y⟫
        ≤ ‖ex1Adj (x - y)‖ * ‖x - y‖ := real_inner_le_norm _ _
      _ ≤ (Real.sqrt 3 * ‖x - y‖) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (norm_ex1Adj_le _) (norm_nonneg _)
      _ = Real.sqrt 3 * ‖x - y‖ ^ 2 := by ring
  linarith

private lemma abs_arctan_sub_le (a b : ℝ) : |Real.arctan a - Real.arctan b| ≤ |a - b| := by
  have hlip : LipschitzWith 1 Real.arctan := by
    refine lipschitzWith_of_nnNorm_deriv_le Real.differentiable_arctan fun x ↦ ?_
    rw [Real.deriv_arctan, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by linarith [sq_nonneg x]) (by positivity)
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using hlip.dist_le_mul a b

private lemma norm_ex1ArctanVec_sub_le (x y : EuclideanSpace ℝ (Fin 5)) :
    ‖ex1ArctanVec x - ex1ArctanVec y‖ ≤ ‖x - y‖ := by
  have h1 : ‖ex1ArctanVec x - ex1ArctanVec y‖ ^ 2 =
      ∑ i : Fin 5, (Real.arctan (x i) - Real.arctan (y i)) ^ 2 := by
    simpa [ex1ArctanVec_def, Real.norm_eq_abs, sq_abs] using
      EuclideanSpace.norm_sq_eq (ex1ArctanVec x - ex1ArctanVec y)
  have h2 : ‖x - y‖ ^ 2 = ∑ i : Fin 5, (x i - y i) ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using EuclideanSpace.norm_sq_eq (x - y)
  have hsq : ‖ex1ArctanVec x - ex1ArctanVec y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [h1, h2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle := abs_arctan_sub_le (x i) (y i)
    rw [← sq_abs (Real.arctan (x i) - Real.arctan (y i)), ← sq_abs (x i - y i)]
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

private lemma inner_ex1ArctanVec_sub_nonneg (x y : EuclideanSpace ℝ (Fin 5)) :
    0 ≤ ⟪ex1ArctanVec x - ex1ArctanVec y, x - y⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, PiLp.sub_apply, ex1ArctanVec_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rcases le_total (x i) (y i) with hxy | hxy
  · have harc := Real.arctan_mono hxy
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy) (sub_nonpos.mpr harc)
  · have harc := Real.arctan_mono hxy
    exact mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr harc)

/-- Strong monotonicity `(1)` of `Papers.arxiv_2605_00002.ex1Upsilon` on `Set.univ` with modulus
`3 - √3`.
-/
theorem ex1Upsilon_isStronglyMonotone :
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ (3 - Real.sqrt 3) ex1Upsilon := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
  intro x _ y _
  have hdiff : ex1Upsilon x - ex1Upsilon y =
      (ex1ArctanVec x - ex1ArctanVec y) + (ex1B x - ex1B y) := by
    rw [ex1Upsilon_def, ex1Upsilon_def]
    abel
  rw [hdiff, inner_add_left]
  have h1 := inner_ex1ArctanVec_sub_nonneg x y
  have h2 := inner_ex1B_sub_ge x y
  linarith

/-- Assumption `(A1)` for `Papers.arxiv_2605_00002.ex1Upsilon` on
`Papers.arxiv_2605_00002.ex1Constraint` with
`ζ = 3 - √3` (by Remark 1). -/
theorem ex1Upsilon_A1 :
    IsPsiStronglyPseudomonotoneOn ex1Constraint (3 - Real.sqrt 3) ex1Upsilon
      (0 : EuclideanSpace ℝ (Fin 5) → EReal) :=
  isPsiStronglyPseudomonotoneOn_of_isStronglyMonotoneOperatorOn (fun _ ↦ EReal.zero_ne_bot)
    (GameTheory.isStronglyMonotoneOperatorOn_iff.mpr fun x _ y _ ↦
      (GameTheory.isStronglyMonotoneOperatorOn_iff.mp ex1Upsilon_isStronglyMonotone)
        x (mem_univ x) y (mem_univ y))

/-- Global Lipschitz continuity `(A2)` for `Papers.arxiv_2605_00002.ex1Upsilon` with `L = 4 + √3`.
-/
theorem ex1Upsilon_A2 (x y : EuclideanSpace ℝ (Fin 5)) :
    ‖ex1Upsilon x - ex1Upsilon y‖ ≤ (4 + Real.sqrt 3) * ‖x - y‖ := by
  have hdiff : ex1Upsilon x - ex1Upsilon y =
      (ex1ArctanVec x - ex1ArctanVec y) + (ex1B x - ex1B y) := by
    rw [ex1Upsilon_def, ex1Upsilon_def]
    abel
  rw [hdiff]
  calc ‖(ex1ArctanVec x - ex1ArctanVec y) + (ex1B x - ex1B y)‖
      ≤ ‖ex1ArctanVec x - ex1ArctanVec y‖ + ‖ex1B x - ex1B y‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ + (3 + Real.sqrt 3) * ‖x - y‖ :=
        add_le_add (norm_ex1ArctanVec_sub_le x y) (norm_ex1B_sub_le x y)
    _ = (4 + Real.sqrt 3) * ‖x - y‖ := by ring

/-- Verification of `(A3)` (`μ * L^2 < 2 * ζ`) at the repaired step size `μ = 1 / 15` with
`ζ = 3 - √3` and `L = 4 + √3`. -/
theorem ex1Upsilon_A3_repaired :
    (1 / 15 : ℝ) * (4 + Real.sqrt 3) ^ 2 < 2 * (3 - Real.sqrt 3) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hle : 38 * Real.sqrt 3 < 71 := by
    nlinarith [Real.sqrt_nonneg 3]
  nlinarith

/-- Positivity of `ζ = 3 - √3`. -/
theorem ex1_zeta_pos : 0 < 3 - Real.sqrt 3 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

end Ex1Estimates

/-! ### 3. NCP Optimality and Fixed-Time Convergence of `FXT-PDM` -/

section Ex1Convergence

theorem ex1WStar_mem : ex1WStar ∈ ex1Constraint := by
  intro i
  rw [ex1WStar_def]
  fin_cases i <;> norm_num

@[simp]
theorem ex1Upsilon_wStar_eq_zero : ex1Upsilon ex1WStar = 0 := by
  rw [ex1Upsilon_def, ex1P_def]
  abel

/-- `Papers.arxiv_2605_00002.ex1WStar` satisfies the NCP and variational inequality
`VI(ex1Constraint,
ex1Upsilon)`. -/
theorem ex1WStar_sol :
    GameTheory.IsVariationalInequalitySol ex1Constraint ex1Upsilon ex1WStar := by
  rw [GameTheory.isVariationalInequalitySol_iff]
  refine ⟨ex1WStar_mem, fun y _ ↦ ?_⟩
  rw [ex1Upsilon_wStar_eq_zero, inner_zero_left]

/-- NCP complementarity characterization for `Papers.arxiv_2605_00002.ex1WStar`. -/
theorem ex1WStar_ncp :
    ex1WStar ∈ ex1Constraint ∧ (∀ y ∈ ex1Constraint, 0 ≤ ⟪ex1Upsilon ex1WStar, y⟫) ∧
      ⟪ex1Upsilon ex1WStar, ex1WStar⟫ = 0 := by
  refine ⟨ex1WStar_mem, fun y _ ↦ ?_, ?_⟩ <;> simp [ex1Upsilon_wStar_eq_zero]

/-- **Fixed-time convergence of `FXT-PDM` for Example 1** at the repaired step size `μ = 1 / 15`
with `ρ₁ = 1 / 2`, `ρ₂ = 8 / 5`, `β₁ = 50`, `β₂ = 50`, `β₃ = 20`: every trajectory converges to
`Papers.arxiv_2605_00002.ex1WStar` before a uniform fixed-time upper bound independent of `w(t₀)`.
-/
theorem ex1_fxtPdm_convergence
    {t₀ : ℝ} {w : ℝ → EuclideanSpace ℝ (Fin 5)}
    (hw_cont : ContinuousOn w (Ici t₀))
    (hw_ode : ∀ t ∈ Ici t₀, w t ≠ ex1WStar →
      HasDerivWithinAt w
        (fxtPdmField ex1Constraint ex1Constraint_nonempty ex1Constraint_isClosed.isComplete
          ex1Constraint_convex ex1Upsilon (1 / 15) (1 / 2) (8 / 5) 50 50 20 (w t)) (Ici t) t) :
    AntitoneOn (fun t ↦ ‖w t - ex1WStar‖) (Ici t₀) ∧
      ∀ t, t₀ + 1 / (((2 : ℝ) ^ ((1 + (1 / 2 : ℝ)) / 2) * 50 *
              (1 - xiModulus (1 / 15) (3 - Real.sqrt 3) (4 + Real.sqrt 3)) *
              ((4 * (3 - Real.sqrt 3) - (1 / 15) * (4 + Real.sqrt 3) ^ 2) /
                (4 * (3 - Real.sqrt 3))) ^ (1 - (1 / 2 : ℝ))) *
              (1 - (1 + (1 / 2 : ℝ)) / 2)) +
            1 / (((2 : ℝ) ^ ((1 + (8 / 5 : ℝ)) / 2) *
              (1 - xiModulus (1 / 15) (3 - Real.sqrt 3) (4 + Real.sqrt 3)) ^ (8 / 5 : ℝ) * 50) *
              ((1 + (8 / 5 : ℝ)) / 2 - 1)) ≤ t →
        w t = ex1WStar :=
  fxtPdm_fixedTime_convergence ex1Constraint_nonempty ex1Constraint_isClosed ex1Constraint_convex
    (by norm_num) ex1_zeta_pos (by positivity) ex1Upsilon_A1 ex1Upsilon_A2
    ex1Upsilon_A3_repaired ex1WStar_sol (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hw_cont hw_ode

/-- Uniform settling across all five initial states `ex1Init1`–`ex1Init5` (`Section 5`, Example 1)
to `Papers.arxiv_2605_00002.ex1WStar`. -/
theorem ex1_fxtPdm_initial_states_converge
    {w : EuclideanSpace ℝ (Fin 5) → ℝ → EuclideanSpace ℝ (Fin 5)}
    (hw_init : ∀ x₀, w x₀ 0 = x₀)
    (hw_cont : ∀ x₀ ∈ ({ex1Init1, ex1Init2, ex1Init3, ex1Init4, ex1Init5} :
        Set (EuclideanSpace ℝ (Fin 5))), ContinuousOn (w x₀) (Ici 0))
    (hw_ode : ∀ x₀ ∈ ({ex1Init1, ex1Init2, ex1Init3, ex1Init4, ex1Init5} :
        Set (EuclideanSpace ℝ (Fin 5))),
      ∀ t ∈ Ici (0 : ℝ), w x₀ t ≠ ex1WStar →
        HasDerivWithinAt (w x₀)
          (fxtPdmField ex1Constraint ex1Constraint_nonempty ex1Constraint_isClosed.isComplete
            ex1Constraint_convex ex1Upsilon (1 / 15) (1 / 2) (8 / 5) 50 50 20 (w x₀ t))
          (Ici t) t) :
    ∀ x₀ ∈ ({ex1Init1, ex1Init2, ex1Init3, ex1Init4, ex1Init5} :
        Set (EuclideanSpace ℝ (Fin 5))),
      w x₀ 0 = x₀ ∧
        ∀ t, 1 / (((2 : ℝ) ^ ((1 + (1 / 2 : ℝ)) / 2) * 50 *
              (1 - xiModulus (1 / 15) (3 - Real.sqrt 3) (4 + Real.sqrt 3)) *
              ((4 * (3 - Real.sqrt 3) - (1 / 15) * (4 + Real.sqrt 3) ^ 2) /
                (4 * (3 - Real.sqrt 3))) ^ (1 - (1 / 2 : ℝ))) *
              (1 - (1 + (1 / 2 : ℝ)) / 2)) +
            1 / (((2 : ℝ) ^ ((1 + (8 / 5 : ℝ)) / 2) *
              (1 - xiModulus (1 / 15) (3 - Real.sqrt 3) (4 + Real.sqrt 3)) ^ (8 / 5 : ℝ) * 50) *
              ((1 + (8 / 5 : ℝ)) / 2 - 1)) ≤ t →
          w x₀ t = ex1WStar := by
  intro x₀ hx₀
  refine ⟨hw_init x₀, fun t ht ↦ ?_⟩
  have hconv := (ex1_fxtPdm_convergence (hw_cont x₀ hx₀) (hw_ode x₀ hx₀)).2 t
  rw [zero_add] at hconv
  exact hconv ht

end Ex1Convergence

end Papers.arxiv_2605_00002
