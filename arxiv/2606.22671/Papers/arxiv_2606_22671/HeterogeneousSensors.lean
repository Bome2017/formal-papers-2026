module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronick Arutyunov, Nikolay Korgin,
   "Interpolations: a linear algebra approach", arXiv:2606.22671,
   https://arxiv.org/abs/2606.22671. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22671.DualScheme

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.ComputeDegree

/-!
# Interpolation from Heterogeneous Asynchronous Sensors

Formalization of Section 6.2 (`\label{sec-diffdatchyk}`, lines 1432–1609 of `splines-eng.tex`) of
Arutyunov and Korgin (`arXiv:2606.22671`) under standard Lean axioms, covering cubic polynomial
and zero-mean second-order trigonometric interpolation when position, velocity, and acceleration
are sampled at asynchronous timestamps $t_1, t_2, t_3, t_4$.

## Main declarations

* `sensorPolyScheme`, `sensorPolyFunctional`, `sensorPolyMatrix`, `dualEvalMatrix_sensorPoly`,
  `sensorPolyQuadFactor`, `det_sensorPolyMatrix`: the scheme $\{t_1, t_2 \mid t_3 \mid t_4 \mid
  \mathbb{R}_3[t]\}$, its functional tuple $\langle \delta^0_{t_1}, \delta^0_{t_2};
  \delta^1_{t_3}, \delta^2_{t_4} \rangle$, the $4 \times 4$ evaluation matrix $\mathbf{A}_p$, and
  its exact determinant factorization.
* `sensorPolyDetPaper`, `sensorPolyPaperDet_counterexample`: compiled-source determinant expression
  and concrete counterexample at pairwise distinct timestamps $(0, 3, 1, 2)$ demonstrating both
  failure of uniqueness and failure of existence.
* `sensorBasis₁`, `sensorBasis₂`, `sensorBasis₃`, `sensorBasis₄`, `sensorBasisTuple`,
  `sensorPolyFunctional_sensorBasisTuple`, `coeff_sensorBasisTuple_eq_inv_col`,
  `existsUnique_sensorPoly`, `existsUnique_sensorPolyScheme`, `det_sensorPolyMatrix_ne_zero_iff`:
  explicit dual-basis cubic polynomials $g_1, g_2, g_3, g_4$, their $16$ biorthogonality
  identities, inverse-matrix column coefficient matching, and unique cubic solvability.
* `sensorPolyScheme_witness_strictGrid`, `sensorPolyScheme_piecewise_not_differentiable`:
  non-degenerate witness on strictly ordered nodes $(0, 1, 2, 3)$ with $t_3, t_4 \notin [t_1, t_2]$
  and a continuous two-panel piecewise-cubic interpolant on $[0, 2]$ that is not differentiable at
  the interior node $t = 1$.
* `sensorTrigScheme`, `sensorTrigMatrix`, `dualEvalMatrix_sensorTrigScheme`,
  `sensorTrigMatrixPaper`, `sensorTrigMatrixPaper_discrepancy`,
  `det_sensorTrigMatrix_ne_zero_iff`, `existsUnique_sensorTrigScheme`,
  `sensorTrigScheme_witness_strictGrid`: trigonometric scheme $\{t_1, t_2 \mid t_3 \mid t_4 \mid
  \mathbb{T}_2[t]\}$, true vs. printed evaluation matrix $\mathbf{A}_t$, solvability equivalence,
  and non-degenerate strictly ordered witness $(0, \pi/4, \pi/2, \pi)$.

## Source correspondence

* Section 6.2 (`\label{sec-diffdatchyk}`, lines 1432–1589): functional tuple (line 1440,
  `sensorPolyFunctional`), matrix $\mathbf{A}_p$ (lines 1446–1452, `sensorPolyMatrix`,
  `dualEvalMatrix_sensorPoly`), determinant `\label{eq-detAp}` (line 1457, `det_sensorPolyMatrix`),
  basis polynomials $g_1, g_2, g_3, g_4$ (lines 1463–1559, `sensorBasis₁`–`sensorBasis₄`),
  `\label{prop-datchiki}` (lines 1564–1584, `existsUnique_sensorPoly`,
  `existsUnique_sensorPolyScheme`), continuity/non-smoothness and exterior-node remarks
  (lines 1586–1589, `sensorPolyScheme_piecewise_not_differentiable`,
  `sensorPolyScheme_witness_strictGrid`).
* Section 6.2 trigonometric scheme (lines 1592–1609): scheme $\{t_1, t_2 \mid t_3 \mid t_4 \mid
  \mathbb{T}_2[t]\}$ (`sensorTrigScheme`), matrix $\mathbf{A}_t$ (`sensorTrigMatrix`,
  `dualEvalMatrix_sensorTrigScheme`), and dual-basis solvability
  (`det_sensorTrigMatrix_ne_zero_iff`, `existsUnique_sensorTrigScheme`).

## Formalization Notes

* Equation `\eqref{eq-detAp}` and Proposition `\ref{prop-datchiki}` (`splines-eng.tex`, lines 1457,
  1478, 1499, 1521, 1541–1556, and 1571) print $+2 t_3$ instead of $-2 t_3$ inside
  $t_1^2 + t_1 t_2 + t_2^2 - 3 t_4 (t_1 + t_2 - 2 t_3) - 3 t_3^2$. At pairwise distinct nodes
  $(t_1, t_2, t_3, t_4) = (0, 3, 1, 2)$, the printed formula equals $-144 \neq 0$, whereas
  $\det(\mathbf{A}_p) = 0$, $t(t - 3)^2 \neq 0$ lies in the kernel of all four functionals, and
  data $(0, 0, 0, 1)$ admits no cubic solution (`sensorPolyPaperDet_counterexample`).
* Lines 1600–1605 print $\mathbf{A}_t$ with entry $(3, 4)$ ($0$-indexed $(2, 3)$) equal to
  $-2 \cos(2 t_3)$ instead of $\frac{\mathrm{d}}{\mathrm{d}t}\cos(2 t)\big|_{t_3} = -2 \sin(2 t_3)$
  and entries $(4, 2), (4, 4)$ ($0$-indexed $(3, 1), (3, 3)$) equal to $-2 \cos(2 t_4)$ instead of
  $-4 \sin(2 t_4)$ and $-4 \cos(2 t_4)$. At $(0, \pi/2, \pi/4, \pi/2)$ (and at pairwise distinct
  $(0, \pi/2, \pi/4, \pi)$), the printed matrix is nonsingular while $\sin(2 t) \neq 0$ lies in the
  kernel of all four functionals (`sensorTrigMatrixPaper_discrepancy`).
-/

@[expose] public section

namespace Papers.arxiv_2606_22671

open scoped Polynomial Matrix
open Polynomial

/-! ### Private algebraic and analytic helpers -/

private lemma det_fin_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 *
        (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2
          - A 1 2 * A 2 1 * A 3 3 + A 1 2 * A 2 3 * A 3 1
          + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) -
      A 0 1 *
        (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2
          - A 1 2 * A 2 0 * A 3 3 + A 1 2 * A 2 3 * A 3 0
          + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
      A 0 2 *
        (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1
          - A 1 1 * A 2 0 * A 3 3 + A 1 1 * A 2 3 * A 3 0
          + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) -
      A 0 3 *
        (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1
          - A 1 1 * A 2 0 * A 3 2 + A 1 1 * A 2 2 * A 3 0
          + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, Fin.zero_succAbove,
    show (2 : Fin 3).succ = (3 : Fin 4) from rfl,
    show (1 : Fin 4).succAbove 0 = 0 from rfl, show (1 : Fin 4).succAbove 1 = 2 from rfl,
    show (1 : Fin 4).succAbove 2 = 3 from rfl, show (2 : Fin 4).succAbove 0 = 0 from rfl,
    show (2 : Fin 4).succAbove 1 = 1 from rfl, show (2 : Fin 4).succAbove 2 = 3 from rfl,
    show (3 : Fin 4).succAbove 0 = 0 from rfl, show (3 : Fin 4).succAbove 1 = 1 from rfl,
    show (3 : Fin 4).succAbove 2 = 2 from rfl]
  ring

private lemma cubic_mem_polySpace (s c₀ c₁ c₂ c₃ : ℝ) :
    C s * (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3) ∈ polySpace 3 := by
  rw [mem_polySpace_iff_natDegree]
  compute_degree!

private lemma cubic_eval (s c₀ c₁ c₂ c₃ x : ℝ) :
    (C s * (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3)).eval x =
      s * (c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3) := by
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]

private lemma cubic_deriv_eval (s c₀ c₁ c₂ c₃ x : ℝ) :
    (C s * (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3)).derivative.eval x =
      s * (c₁ + 2 * c₂ * x + 3 * c₃ * x ^ 2) := by
  simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_C,
    Polynomial.derivative_X, Polynomial.derivative_pow, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero,
    Polynomial.eval_one, Nat.cast_ofNat]
  ring

private lemma cubic_deriv2_eval (s c₀ c₁ c₂ c₃ x : ℝ) :
    (Polynomial.derivative^[2]
      (C s * (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3))).eval x =
      s * (2 * c₂ + 6 * c₃ * x) := by
  change (Polynomial.derivative (Polynomial.derivative
    (C s * (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3)))).eval x = s * (2 * c₂ + 6 * c₃ * x)
  simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_C,
    Polynomial.derivative_X, Polynomial.derivative_pow, Polynomial.derivative_zero,
    Polynomial.derivative_one, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Polynomial.eval_one,
    Nat.cast_ofNat]
  ring

private lemma det_dualEvalMatrix_ne_zero_of_unique_zero {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℝ V] (v : Module.Basis (Fin n) ℝ V)
    (ε : Fin n → Module.Dual ℝ V)
    (huniq : ∀ x : V, (∀ i : Fin n, ε i x = 0) → x = 0) :
    (dualEvalMatrix ε v).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc_ne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hx : ∑ j : Fin n, c j • v j = 0 := huniq (∑ j : Fin n, c j • v j) fun i ↦ by
    have hrow := congr_fun hmul i
    simp only [Matrix.mulVec, dotProduct, dualEvalMatrix_apply, Pi.zero_apply] at hrow
    rw [map_sum]
    simpa [map_smul, smul_eq_mul, mul_comm] using hrow
  exact hc_ne (funext (Fintype.linearIndependent_iff.mp v.linearIndependent c hx))

private lemma deriv_sin_two_mul :
    deriv (fun t : ℝ ↦ Real.sin (2 * t)) = fun t ↦ 2 * Real.cos (2 * t) := by
  ext t
  have h : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * x)) (Real.cos (2 * t) * 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sin
  rw [h.deriv]; ring

private lemma deriv_cos_two_mul :
    deriv (fun t : ℝ ↦ Real.cos (2 * t)) = fun t ↦ -2 * Real.sin (2 * t) := by
  ext t
  have h : HasDerivAt (fun x : ℝ ↦ Real.cos (2 * x)) (-Real.sin (2 * t) * 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).cos
  rw [h.deriv]; ring

private lemma iteratedDeriv_two_sin (t : ℝ) :
    iteratedDeriv 2 Real.sin t = -Real.sin t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin]
  exact (Real.hasDerivAt_cos t).deriv

private lemma iteratedDeriv_two_cos (t : ℝ) :
    iteratedDeriv 2 Real.cos t = -Real.cos t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hc : deriv Real.cos = fun x ↦ -Real.sin x := by
    ext x; exact (Real.hasDerivAt_cos x).deriv
  rw [hc]
  exact (Real.hasDerivAt_sin t).neg.deriv

private lemma iteratedDeriv_two_sin_two_mul (t : ℝ) :
    iteratedDeriv 2 (fun x : ℝ ↦ Real.sin (2 * x)) t = -4 * Real.sin (2 * t) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_sin_two_mul]
  have h : HasDerivAt (fun x : ℝ ↦ 2 * Real.cos (2 * x)) (2 * (-Real.sin (2 * t) * 2)) t := by
    simpa using (((hasDerivAt_id t).const_mul (2 : ℝ)).cos).const_mul (2 : ℝ)
  rw [h.deriv]; ring

private lemma iteratedDeriv_two_cos_two_mul (t : ℝ) :
    iteratedDeriv 2 (fun x : ℝ ↦ Real.cos (2 * x)) t = -4 * Real.cos (2 * t) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_cos_two_mul]
  have h : HasDerivAt (fun x : ℝ ↦ -2 * Real.sin (2 * x)) (-2 * (Real.cos (2 * t) * 2)) t := by
    simpa using (((hasDerivAt_id t).const_mul (2 : ℝ)).sin).const_mul (-2 : ℝ)
  rw [h.deriv]; ring

/-! ### Polynomial scheme $\{t_1, t_2 \mid t_3 \mid t_4 \mid \mathbb{R}_3[t]\}$ -/

/-- Pointwise interpolation scheme $\{t_1, t_2 \mid t_3 \mid t_4 \mid \mathbb{R}_3[t]\}$ sampling
values at $t_1, t_2$, first derivative at $t_3$, and second derivative at $t_4$ on cubic
polynomials. -/
noncomputable abbrev sensorPolyScheme (t₁ t₂ t₃ t₄ : ℝ) : PointwiseInterpScheme where
  order := 2
  numConstraints := 4
  nodes := ![t₁, t₂, t₃, t₄]
  cutoffs := ![2, 3]
  cutoffs_mono := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  cutoffs_le := by intro r; fin_cases r <;> decide
  space := polyFuncSpace 3
  smooth _ hf := contDiff_of_mem_polyFuncSpace hf

theorem sensorPolyScheme_order (t₁ t₂ t₃ t₄ : ℝ) :
    (sensorPolyScheme t₁ t₂ t₃ t₄).order = 2 := rfl

theorem sensorPolyScheme_numConstraints (t₁ t₂ t₃ t₄ : ℝ) :
    (sensorPolyScheme t₁ t₂ t₃ t₄).numConstraints = 4 := rfl

theorem sensorPolyScheme_nodes (t₁ t₂ t₃ t₄ : ℝ) :
    (sensorPolyScheme t₁ t₂ t₃ t₄).nodes = ![t₁, t₂, t₃, t₄] := rfl

theorem sensorPolyScheme_cutoffs (t₁ t₂ t₃ t₄ : ℝ) :
    (sensorPolyScheme t₁ t₂ t₃ t₄).cutoffs = ![2, 3] := rfl

theorem sensorPolyScheme_space (t₁ t₂ t₃ t₄ : ℝ) :
    (sensorPolyScheme t₁ t₂ t₃ t₄).space = polyFuncSpace 3 := rfl

@[simp, grind =]
theorem sensorPolyScheme_derivOrder_zero (t₁ t₂ t₃ t₄ : ℝ) :
    (sensorPolyScheme t₁ t₂ t₃ t₄).derivOrder 0 = 0 := by
  rw [PointwiseInterpScheme.derivOrder_def]
  change (Finset.univ.filter fun r : Fin 2 ↦ (![2, 3] : Fin 2 → ℕ) r ≤ 0).card = 0
  decide

@[simp, grind =]
theorem sensorPolyScheme_derivOrder_one (t₁ t₂ t₃ t₄ : ℝ) :
    (sensorPolyScheme t₁ t₂ t₃ t₄).derivOrder 1 = 0 := by
  rw [PointwiseInterpScheme.derivOrder_def]
  change (Finset.univ.filter fun r : Fin 2 ↦ (![2, 3] : Fin 2 → ℕ) r ≤ 1).card = 0
  decide

@[simp, grind =]
theorem sensorPolyScheme_derivOrder_two (t₁ t₂ t₃ t₄ : ℝ) :
    (sensorPolyScheme t₁ t₂ t₃ t₄).derivOrder 2 = 1 := by
  rw [PointwiseInterpScheme.derivOrder_def]
  change (Finset.univ.filter fun r : Fin 2 ↦ (![2, 3] : Fin 2 → ℕ) r ≤ 2).card = 1
  decide

@[simp, grind =]
theorem sensorPolyScheme_derivOrder_three (t₁ t₂ t₃ t₄ : ℝ) :
    (sensorPolyScheme t₁ t₂ t₃ t₄).derivOrder 3 = 2 := by
  rw [PointwiseInterpScheme.derivOrder_def]
  change (Finset.univ.filter fun r : Fin 2 ↦ (![2, 3] : Fin 2 → ℕ) r ≤ 3).card = 2
  decide

/-- The four derivative orders of `sensorPolyScheme t₁ t₂ t₃ t₄` are `![0, 0, 1, 2]`. -/
theorem sensorPolyScheme_derivOrder_eq (t₁ t₂ t₃ t₄ : ℝ) :
    (sensorPolyScheme t₁ t₂ t₃ t₄).derivOrder = ![0, 0, 1, 2] := by
  ext i; fin_cases i <;> simp

/-- Functional tuple
$\langle \delta^0_{t_1}, \delta^0_{t_2}; \delta^1_{t_3}, \delta^2_{t_4} \rangle$ on the cubic
polynomial space $\mathbb{R}_3[t]$. -/
noncomputable def sensorPolyFunctional (t₁ t₂ t₃ t₄ : ℝ) :
    Fin 4 → Module.Dual ℝ (polySpace 3) :=
  ![polySpaceDerivEval 3 0 t₁, polySpaceDerivEval 3 0 t₂,
    polySpaceDerivEval 3 1 t₃, polySpaceDerivEval 3 2 t₄]

theorem sensorPolyFunctional_def (t₁ t₂ t₃ t₄ : ℝ) :
    sensorPolyFunctional t₁ t₂ t₃ t₄ =
      ![polySpaceDerivEval 3 0 t₁, polySpaceDerivEval 3 0 t₂,
        polySpaceDerivEval 3 1 t₃, polySpaceDerivEval 3 2 t₄] := rfl

@[simp, grind =]
theorem sensorPolyFunctional_zero (t₁ t₂ t₃ t₄ : ℝ) :
    sensorPolyFunctional t₁ t₂ t₃ t₄ 0 = polySpaceDerivEval 3 0 t₁ := rfl

@[simp, grind =]
theorem sensorPolyFunctional_one (t₁ t₂ t₃ t₄ : ℝ) :
    sensorPolyFunctional t₁ t₂ t₃ t₄ 1 = polySpaceDerivEval 3 0 t₂ := rfl

@[simp, grind =]
theorem sensorPolyFunctional_two (t₁ t₂ t₃ t₄ : ℝ) :
    sensorPolyFunctional t₁ t₂ t₃ t₄ 2 = polySpaceDerivEval 3 1 t₃ := rfl

@[simp, grind =]
theorem sensorPolyFunctional_three (t₁ t₂ t₃ t₄ : ℝ) :
    sensorPolyFunctional t₁ t₂ t₃ t₄ 3 = polySpaceDerivEval 3 2 t₄ := rfl

/-- Compatibility between `sensorPolyScheme.evalFunctional` on `polyFuncSpace 3` and
`sensorPolyFunctional` on `polySpace 3` across `polySpaceEquivFuncSpace 3`. -/
theorem sensorPolyScheme_evalFunctional_equiv (t₁ t₂ t₃ t₄ : ℝ) (i : Fin 4) (p : polySpace 3) :
    (sensorPolyScheme t₁ t₂ t₃ t₄).evalFunctional i (polySpaceEquivFuncSpace 3 p) =
      sensorPolyFunctional t₁ t₂ t₃ t₄ i p := by
  rw [PointwiseInterpScheme.evalFunctional_apply, coe_polySpaceEquivFuncSpace_apply,
    iteratedDeriv_eval_eq_polyDerivEval]
  fin_cases i <;> simp

/-- Explicit $4 \times 4$ evaluation matrix $\mathbf{A}_p$ of `sensorPolyFunctional` with respect
to the monomial basis $\langle 1, t, t^2, t^3 \rangle$. -/
def sensorPolyMatrix (t₁ t₂ t₃ t₄ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, t₁, t₁ ^ 2, t₁ ^ 3],
              ![1, t₂, t₂ ^ 2, t₂ ^ 3],
              ![0, 1, 2 * t₃, 3 * t₃ ^ 2],
              ![0, 0, 2, 6 * t₄]]

theorem sensorPolyMatrix_def (t₁ t₂ t₃ t₄ : ℝ) :
    sensorPolyMatrix t₁ t₂ t₃ t₄ =
      Matrix.of ![![1, t₁, t₁ ^ 2, t₁ ^ 3],
                  ![1, t₂, t₂ ^ 2, t₂ ^ 3],
                  ![0, 1, 2 * t₃, 3 * t₃ ^ 2],
                  ![0, 0, 2, 6 * t₄]] := rfl

/-- Evaluating `sensorPolyFunctional t₁ t₂ t₃ t₄` on `monomialBasis 3` produces
`sensorPolyMatrix t₁ t₂ t₃ t₄`. -/
theorem dualEvalMatrix_sensorPoly (t₁ t₂ t₃ t₄ : ℝ) :
    dualEvalMatrix (sensorPolyFunctional t₁ t₂ t₃ t₄) (monomialBasis 3) =
      sensorPolyMatrix t₁ t₂ t₃ t₄ := by
  ext i j
  rw [dualEvalMatrix_apply]
  fin_cases i <;> fin_cases j <;>
    simp [sensorPolyMatrix, coe_monomialBasis, Function.iterate_succ_apply',
      Polynomial.derivative_pow]; ring

/-- Evaluating `(sensorPolyScheme t₁ t₂ t₃ t₄).evalFunctional` on the mapped monomial basis of
`polyFuncSpace 3` also yields `sensorPolyMatrix t₁ t₂ t₃ t₄`. -/
theorem dualEvalMatrix_sensorPolyScheme (t₁ t₂ t₃ t₄ : ℝ) :
    dualEvalMatrix (sensorPolyScheme t₁ t₂ t₃ t₄).evalFunctional
        ((monomialBasis 3).map (polySpaceEquivFuncSpace 3)) =
      sensorPolyMatrix t₁ t₂ t₃ t₄ := by
  rw [← dualEvalMatrix_sensorPoly]
  ext i j
  rw [dualEvalMatrix_apply, dualEvalMatrix_apply, Module.Basis.map_apply,
    sensorPolyScheme_evalFunctional_equiv]

/-- Quadratic factor $t_1^2 + t_1 t_2 + t_2^2 - 3 t_4 (t_1 + t_2 - 2 t_3) - 3 t_3^2$ appearing in
$\det(\mathbf{A}_p)$. -/
def sensorPolyQuadFactor (t₁ t₂ t₃ t₄ : ℝ) : ℝ :=
  t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 - 3 * t₄ * (t₁ + t₂ - 2 * t₃) - 3 * t₃ ^ 2

theorem sensorPolyQuadFactor_def (t₁ t₂ t₃ t₄ : ℝ) :
    sensorPolyQuadFactor t₁ t₂ t₃ t₄ =
      t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 - 3 * t₄ * (t₁ + t₂ - 2 * t₃) - 3 * t₃ ^ 2 := rfl

/-- Exact determinant factorization of the polynomial sensor matrix $\mathbf{A}_p$:
$\det(\mathbf{A}_p) = -2 (t_1 - t_2) (t_1^2 + t_1 t_2 + t_2^2 - 3 t_4 (t_1 + t_2 - 2 t_3) -
3 t_3^2)$. -/
theorem det_sensorPolyMatrix (t₁ t₂ t₃ t₄ : ℝ) :
    (sensorPolyMatrix t₁ t₂ t₃ t₄).det =
      -2 * (t₁ - t₂) * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 - 3 * t₄ * (t₁ + t₂ - 2 * t₃) - 3 * t₃ ^ 2) := by
  rw [det_fin_four]
  simp only [sensorPolyMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- Factorization of `(sensorPolyMatrix t₁ t₂ t₃ t₄).det` via `sensorPolyQuadFactor`. -/
theorem det_sensorPolyMatrix_eq_mul_quadFactor (t₁ t₂ t₃ t₄ : ℝ) :
    (sensorPolyMatrix t₁ t₂ t₃ t₄).det =
      -2 * (t₁ - t₂) * sensorPolyQuadFactor t₁ t₂ t₃ t₄ := by
  rw [det_sensorPolyMatrix, sensorPolyQuadFactor_def]

/-! ### Source determinant discrepancy and counterexample at $(0, 3, 1, 2)$ -/

/-- The determinant expression printed in the source text with $+2 t_3$ in place of $-2 t_3$. -/
def sensorPolyDetPaper (t₁ t₂ t₃ t₄ : ℝ) : ℝ :=
  -2 * (t₁ - t₂) * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 - 3 * t₄ * (t₁ + t₂ + 2 * t₃) - 3 * t₃ ^ 2)

theorem sensorPolyDetPaper_def (t₁ t₂ t₃ t₄ : ℝ) :
    sensorPolyDetPaper t₁ t₂ t₃ t₄ =
      -2 * (t₁ - t₂) * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 - 3 * t₄ * (t₁ + t₂ + 2 * t₃) - 3 * t₃ ^ 2) :=
  rfl

/-- At pairwise distinct timestamps $(t_1, t_2, t_3, t_4) = (0, 3, 1, 2)$, `sensorPolyDetPaper`
evaluates to $-144 \neq 0$, whereas $\det(\mathbf{A}_p) = 0$, the nonzero cubic polynomial
$X (X - 3)^2 \in \mathbb{R}_3[t]$ lies in the kernel of all four sensor functionals (violating
uniqueness), and sensor data $(0, 0, 0, 1)$ admits no solution in $\mathbb{R}_3[t]$ (violating
existence). -/
theorem sensorPolyPaperDet_counterexample :
    Function.Injective (![(0 : ℝ), 3, 1, 2]) ∧
      sensorPolyDetPaper 0 3 1 2 = -144 ∧
      sensorPolyDetPaper 0 3 1 2 ≠ 0 ∧
      (sensorPolyMatrix 0 3 1 2).det = 0 ∧
      ((X * (X - C 3) ^ 2 : ℝ[X]) ∈ polySpace 3 ∧
        (X * (X - C 3) ^ 2 : ℝ[X]) ≠ 0 ∧
        (X * (X - C 3) ^ 2 : ℝ[X]).eval 0 = 0 ∧
        (X * (X - C 3) ^ 2 : ℝ[X]).eval 3 = 0 ∧
        (X * (X - C 3) ^ 2 : ℝ[X]).derivative.eval 1 = 0 ∧
        (Polynomial.derivative^[2] (X * (X - C 3) ^ 2 : ℝ[X])).eval 2 = 0) ∧
      ¬ ∃ p ∈ polySpace 3,
          p.eval 0 = 0 ∧ p.eval 3 = 0 ∧ p.derivative.eval 1 = 0 ∧
            (Polynomial.derivative^[2] p).eval 2 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · norm_num [sensorPolyDetPaper]
  · norm_num [sensorPolyDetPaper]
  · rw [det_sensorPolyMatrix]; norm_num
  · have hq_eq : (X * (X - C 3) ^ 2 : ℝ[X]) =
        C 1 * (C 0 + C 9 * X + C (-6) * X ^ 2 + C 1 * X ^ 3) := by
      simp only [C_0, C_1, map_neg, map_ofNat]; ring
    refine ⟨hq_eq ▸ cubic_mem_polySpace 1 0 9 (-6) 1, ?_, ?_, ?_, ?_, ?_⟩
    · intro h0
      have heval : (X * (X - C 3) ^ 2 : ℝ[X]).eval 1 = 0 := by rw [h0, Polynomial.eval_zero]
      norm_num at heval
    · rw [hq_eq, cubic_eval]; norm_num
    · rw [hq_eq, cubic_eval]; norm_num
    · rw [hq_eq, cubic_deriv_eval]; norm_num
    · rw [hq_eq, cubic_deriv2_eval]; norm_num
  · rintro ⟨p, hp, h0, h3, hd1, hdd2⟩
    have htaylor := taylor_polySpace_eq_sum 0 hp
    rw [Fin.sum_univ_four] at htaylor
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
      map_zero, sub_zero, pow_zero, mul_one, pow_one, Nat.factorial] at htaylor
    set a₀ := polyDerivEval 0 0 p
    set a₁ := polyDerivEval 1 0 p
    set a₂ := polyDerivEval 2 0 p / 2
    set a₃ := polyDerivEval 3 0 p / 6
    have hp_eq : p = C 1 * (C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3) := by
      rw [htaylor]; simp [a₀, a₁, a₂, a₃]
    have he0 : a₀ = 0 := by
      have h := cubic_eval 1 a₀ a₁ a₂ a₃ 0; rw [← hp_eq, h0] at h; linarith
    have he3 : a₀ + 3 * a₁ + 9 * a₂ + 27 * a₃ = 0 := by
      have h := cubic_eval 1 a₀ a₁ a₂ a₃ 3; rw [← hp_eq, h3] at h; linarith
    have hed1 : a₁ + 2 * a₂ + 3 * a₃ = 0 := by
      have h := cubic_deriv_eval 1 a₀ a₁ a₂ a₃ 1; rw [← hp_eq, hd1] at h; linarith
    have hedd2 : 2 * a₂ + 12 * a₃ = 1 := by
      have h := cubic_deriv2_eval 1 a₀ a₁ a₂ a₃ 2; rw [← hp_eq, hdd2] at h; linarith
    linarith

/-! ### Explicit cubic basis polynomials $g_1, g_2, g_3, g_4$ and biorthogonality -/

/-- First cubic dual-basis polynomial $g_1(t)$ for $\{t_1, t_2 \mid t_3 \mid t_4 \mid
\mathbb{R}_3[t]\}$, dual to point evaluation $\delta^0_{t_1}$. -/
noncomputable def sensorBasis₁ (t₁ t₂ t₃ t₄ : ℝ) : ℝ[X] :=
  C ((-2 * (t₁ - t₂) * sensorPolyQuadFactor t₁ t₂ t₃ t₄)⁻¹) *
    (C (2 * t₂ * (t₂ ^ 2 - 3 * t₂ * t₄ - 3 * t₃ ^ 2 + 6 * t₃ * t₄)) +
      C (6 * t₃ * (t₃ - 2 * t₄)) * X + C (6 * t₄) * X ^ 2 + C (-2) * X ^ 3)

/-- Second cubic dual-basis polynomial $g_2(t)$ for $\{t_1, t_2 \mid t_3 \mid t_4 \mid
\mathbb{R}_3[t]\}$, dual to point evaluation $\delta^0_{t_2}$. -/
noncomputable def sensorBasis₂ (t₁ t₂ t₃ t₄ : ℝ) : ℝ[X] :=
  C ((-2 * (t₁ - t₂) * sensorPolyQuadFactor t₁ t₂ t₃ t₄)⁻¹) *
    (C (-2 * t₁ * (t₁ ^ 2 - 3 * t₁ * t₄ - 3 * t₃ ^ 2 + 6 * t₃ * t₄)) +
      C (-6 * t₃ * (t₃ - 2 * t₄)) * X + C (-6 * t₄) * X ^ 2 + C 2 * X ^ 3)

/-- Third cubic dual-basis polynomial $g_3(t)$ for $\{t_1, t_2 \mid t_3 \mid t_4 \mid
\mathbb{R}_3[t]\}$, dual to velocity evaluation $\delta^1_{t_3}$. -/
noncomputable def sensorBasis₃ (t₁ t₂ t₃ t₄ : ℝ) : ℝ[X] :=
  C (-(sensorPolyQuadFactor t₁ t₂ t₃ t₄)⁻¹) *
    (C (t₁ * t₂ * (t₁ + t₂ - 3 * t₄)) +
      C (-(t₁ ^ 2 + t₁ * t₂ - 3 * t₁ * t₄ + t₂ ^ 2 - 3 * t₂ * t₄)) * X +
      C (-3 * t₄) * X ^ 2 + C 1 * X ^ 3)

/-- Fourth cubic dual-basis polynomial $g_4(t)$ for $\{t_1, t_2 \mid t_3 \mid t_4 \mid
\mathbb{R}_3[t]\}$, dual to acceleration evaluation $\delta^2_{t_4}$. -/
noncomputable def sensorBasis₄ (t₁ t₂ t₃ t₄ : ℝ) : ℝ[X] :=
  C ((2 * sensorPolyQuadFactor t₁ t₂ t₃ t₄)⁻¹) *
    (C (-t₁ * t₂ * (t₁ * t₂ - 2 * t₁ * t₃ - 2 * t₂ * t₃ + 3 * t₃ ^ 2)) +
      C (-t₃ * (2 * t₁ ^ 2 + 2 * t₁ * t₂ - 3 * t₁ * t₃ + 2 * t₂ ^ 2 - 3 * t₂ * t₃)) * X +
      C (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 - 3 * t₃ ^ 2) * X ^ 2 +
      C (-(t₁ + t₂ - 2 * t₃)) * X ^ 3)

/-- Explicit rational evaluation formula for $g_1(t)$. -/
theorem sensorBasis₁_eval (t₁ t₂ t₃ t₄ t : ℝ) :
    (sensorBasis₁ t₁ t₂ t₃ t₄).eval t =
      (2 * t₂ * (t₂ ^ 2 - 3 * t₂ * t₄ - 3 * t₃ ^ 2 + 6 * t₃ * t₄) +
        6 * t₃ * (t₃ - 2 * t₄) * t + 6 * t₄ * t ^ 2 - 2 * t ^ 3) /
        (-2 * (t₁ - t₂) * sensorPolyQuadFactor t₁ t₂ t₃ t₄) := by
  rw [sensorBasis₁, cubic_eval, div_eq_inv_mul]; ring

/-- Explicit rational evaluation formula for $g_2(t)$. -/
theorem sensorBasis₂_eval (t₁ t₂ t₃ t₄ t : ℝ) :
    (sensorBasis₂ t₁ t₂ t₃ t₄).eval t =
      (-2 * t₁ * (t₁ ^ 2 - 3 * t₁ * t₄ - 3 * t₃ ^ 2 + 6 * t₃ * t₄) -
        6 * t₃ * (t₃ - 2 * t₄) * t - 6 * t₄ * t ^ 2 + 2 * t ^ 3) /
        (-2 * (t₁ - t₂) * sensorPolyQuadFactor t₁ t₂ t₃ t₄) := by
  rw [sensorBasis₂, cubic_eval, div_eq_inv_mul]; ring

/-- Explicit rational evaluation formula for $g_3(t)$. -/
theorem sensorBasis₃_eval (t₁ t₂ t₃ t₄ t : ℝ) :
    (sensorBasis₃ t₁ t₂ t₃ t₄).eval t =
      -(t₁ * t₂ * (t₁ + t₂ - 3 * t₄) -
        (t₁ ^ 2 + t₁ * t₂ - 3 * t₁ * t₄ + t₂ ^ 2 - 3 * t₂ * t₄) * t -
        3 * t₄ * t ^ 2 + t ^ 3) / sensorPolyQuadFactor t₁ t₂ t₃ t₄ := by
  rw [sensorBasis₃, cubic_eval, neg_div, div_eq_inv_mul]; ring

/-- Explicit rational evaluation formula for $g_4(t)$. -/
theorem sensorBasis₄_eval (t₁ t₂ t₃ t₄ t : ℝ) :
    (sensorBasis₄ t₁ t₂ t₃ t₄).eval t =
      (-t₁ * t₂ * (t₁ * t₂ - 2 * t₁ * t₃ - 2 * t₂ * t₃ + 3 * t₃ ^ 2) -
        t₃ * (2 * t₁ ^ 2 + 2 * t₁ * t₂ - 3 * t₁ * t₃ + 2 * t₂ ^ 2 - 3 * t₂ * t₃) * t +
        (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 - 3 * t₃ ^ 2) * t ^ 2 -
        (t₁ + t₂ - 2 * t₃) * t ^ 3) / (2 * sensorPolyQuadFactor t₁ t₂ t₃ t₄) := by
  rw [sensorBasis₄, cubic_eval, div_eq_inv_mul]; ring

/-- `sensorBasis₁ t₁ t₂ t₃ t₄` has degree at most $3$. -/
theorem sensorBasis₁_mem_polySpace (t₁ t₂ t₃ t₄ : ℝ) :
    sensorBasis₁ t₁ t₂ t₃ t₄ ∈ polySpace 3 := cubic_mem_polySpace _ _ _ _ _

/-- `sensorBasis₂ t₁ t₂ t₃ t₄` has degree at most $3$. -/
theorem sensorBasis₂_mem_polySpace (t₁ t₂ t₃ t₄ : ℝ) :
    sensorBasis₂ t₁ t₂ t₃ t₄ ∈ polySpace 3 := cubic_mem_polySpace _ _ _ _ _

/-- `sensorBasis₃ t₁ t₂ t₃ t₄` has degree at most $3$. -/
theorem sensorBasis₃_mem_polySpace (t₁ t₂ t₃ t₄ : ℝ) :
    sensorBasis₃ t₁ t₂ t₃ t₄ ∈ polySpace 3 := cubic_mem_polySpace _ _ _ _ _

/-- `sensorBasis₄ t₁ t₂ t₃ t₄` has degree at most $3$. -/
theorem sensorBasis₄_mem_polySpace (t₁ t₂ t₃ t₄ : ℝ) :
    sensorBasis₄ t₁ t₂ t₃ t₄ ∈ polySpace 3 := cubic_mem_polySpace _ _ _ _ _

private lemma quadFactor_ne_zero_of_det {t₁ t₂ t₃ t₄ : ℝ}
    (hdet : -2 * (t₁ - t₂) *
      (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 - 3 * t₄ * (t₁ + t₂ - 2 * t₃) - 3 * t₃ ^ 2) ≠ 0) :
    sensorPolyQuadFactor t₁ t₂ t₃ t₄ ≠ 0 :=
  fun h ↦ hdet (by rw [← sensorPolyQuadFactor_def, h, mul_zero])

/-- Biorthogonality of $g_1$: $g_1(t_1) = 1$, $g_1(t_2) = 0$, $g_1'(t_3) = 0$, $g_1''(t_4) = 0$. -/
theorem sensorBasis₁_biorthogonal {t₁ t₂ t₃ t₄ : ℝ}
    (hdet : -2 * (t₁ - t₂) *
      (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 - 3 * t₄ * (t₁ + t₂ - 2 * t₃) - 3 * t₃ ^ 2) ≠ 0) :
    (sensorBasis₁ t₁ t₂ t₃ t₄).eval t₁ = 1 ∧
      (sensorBasis₁ t₁ t₂ t₃ t₄).eval t₂ = 0 ∧
      (sensorBasis₁ t₁ t₂ t₃ t₄).derivative.eval t₃ = 0 ∧
      (Polynomial.derivative^[2] (sensorBasis₁ t₁ t₂ t₃ t₄)).eval t₄ = 0 := by
  have hd : -2 * (t₁ - t₂) * sensorPolyQuadFactor t₁ t₂ t₃ t₄ ≠ 0 := by
    rwa [sensorPolyQuadFactor_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sensorBasis₁, cubic_eval]
    have hnum : 2 * t₂ * (t₂ ^ 2 - 3 * t₂ * t₄ - 3 * t₃ ^ 2 + 6 * t₃ * t₄) +
        6 * t₃ * (t₃ - 2 * t₄) * t₁ + 6 * t₄ * t₁ ^ 2 + -2 * t₁ ^ 3 =
        -2 * (t₁ - t₂) * sensorPolyQuadFactor t₁ t₂ t₃ t₄ := by
      rw [sensorPolyQuadFactor_def]; ring
    rw [hnum, inv_mul_cancel₀ hd]
  · rw [sensorBasis₁, cubic_eval]; ring
  · rw [sensorBasis₁, cubic_deriv_eval]; ring
  · rw [sensorBasis₁, cubic_deriv2_eval]; ring

/-- Biorthogonality of $g_2$: $g_2(t_1) = 0$, $g_2(t_2) = 1$, $g_2'(t_3) = 0$, $g_2''(t_4) = 0$. -/
theorem sensorBasis₂_biorthogonal {t₁ t₂ t₃ t₄ : ℝ}
    (hdet : -2 * (t₁ - t₂) *
      (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 - 3 * t₄ * (t₁ + t₂ - 2 * t₃) - 3 * t₃ ^ 2) ≠ 0) :
    (sensorBasis₂ t₁ t₂ t₃ t₄).eval t₁ = 0 ∧
      (sensorBasis₂ t₁ t₂ t₃ t₄).eval t₂ = 1 ∧
      (sensorBasis₂ t₁ t₂ t₃ t₄).derivative.eval t₃ = 0 ∧
      (Polynomial.derivative^[2] (sensorBasis₂ t₁ t₂ t₃ t₄)).eval t₄ = 0 := by
  have hd : -2 * (t₁ - t₂) * sensorPolyQuadFactor t₁ t₂ t₃ t₄ ≠ 0 := by
    rwa [sensorPolyQuadFactor_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sensorBasis₂, cubic_eval]; ring
  · rw [sensorBasis₂, cubic_eval]
    have hnum : -2 * t₁ * (t₁ ^ 2 - 3 * t₁ * t₄ - 3 * t₃ ^ 2 + 6 * t₃ * t₄) +
        -6 * t₃ * (t₃ - 2 * t₄) * t₂ + -6 * t₄ * t₂ ^ 2 + 2 * t₂ ^ 3 =
        -2 * (t₁ - t₂) * sensorPolyQuadFactor t₁ t₂ t₃ t₄ := by
      rw [sensorPolyQuadFactor_def]; ring
    rw [hnum, inv_mul_cancel₀ hd]
  · rw [sensorBasis₂, cubic_deriv_eval]; ring
  · rw [sensorBasis₂, cubic_deriv2_eval]; ring

/-- Biorthogonality of $g_3$: $g_3(t_1) = 0$, $g_3(t_2) = 0$, $g_3'(t_3) = 1$, $g_3''(t_4) = 0$. -/
theorem sensorBasis₃_biorthogonal {t₁ t₂ t₃ t₄ : ℝ}
    (hdet : -2 * (t₁ - t₂) *
      (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 - 3 * t₄ * (t₁ + t₂ - 2 * t₃) - 3 * t₃ ^ 2) ≠ 0) :
    (sensorBasis₃ t₁ t₂ t₃ t₄).eval t₁ = 0 ∧
      (sensorBasis₃ t₁ t₂ t₃ t₄).eval t₂ = 0 ∧
      (sensorBasis₃ t₁ t₂ t₃ t₄).derivative.eval t₃ = 1 ∧
      (Polynomial.derivative^[2] (sensorBasis₃ t₁ t₂ t₃ t₄)).eval t₄ = 0 := by
  have hq : sensorPolyQuadFactor t₁ t₂ t₃ t₄ ≠ 0 := quadFactor_ne_zero_of_det hdet
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sensorBasis₃, cubic_eval]; ring
  · rw [sensorBasis₃, cubic_eval]; ring
  · rw [sensorBasis₃, cubic_deriv_eval]
    have hnum : -(t₁ ^ 2 + t₁ * t₂ - 3 * t₁ * t₄ + t₂ ^ 2 - 3 * t₂ * t₄) +
        2 * (-3 * t₄) * t₃ + 3 * 1 * t₃ ^ 2 = -sensorPolyQuadFactor t₁ t₂ t₃ t₄ := by
      rw [sensorPolyQuadFactor_def]; ring
    rw [hnum, neg_mul_neg, inv_mul_cancel₀ hq]
  · rw [sensorBasis₃, cubic_deriv2_eval]; ring

/-- Biorthogonality of $g_4$: $g_4(t_1) = 0$, $g_4(t_2) = 0$, $g_4'(t_3) = 0$, $g_4''(t_4) = 1$. -/
theorem sensorBasis₄_biorthogonal {t₁ t₂ t₃ t₄ : ℝ}
    (hdet : -2 * (t₁ - t₂) *
      (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 - 3 * t₄ * (t₁ + t₂ - 2 * t₃) - 3 * t₃ ^ 2) ≠ 0) :
    (sensorBasis₄ t₁ t₂ t₃ t₄).eval t₁ = 0 ∧
      (sensorBasis₄ t₁ t₂ t₃ t₄).eval t₂ = 0 ∧
      (sensorBasis₄ t₁ t₂ t₃ t₄).derivative.eval t₃ = 0 ∧
      (Polynomial.derivative^[2] (sensorBasis₄ t₁ t₂ t₃ t₄)).eval t₄ = 1 := by
  have h2q : 2 * sensorPolyQuadFactor t₁ t₂ t₃ t₄ ≠ 0 :=
    mul_ne_zero two_ne_zero (quadFactor_ne_zero_of_det hdet)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sensorBasis₄, cubic_eval]; ring
  · rw [sensorBasis₄, cubic_eval]; ring
  · rw [sensorBasis₄, cubic_deriv_eval]; ring
  · rw [sensorBasis₄, cubic_deriv2_eval]
    have hnum : 2 * (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 - 3 * t₃ ^ 2) +
        6 * -(t₁ + t₂ - 2 * t₃) * t₄ = 2 * sensorPolyQuadFactor t₁ t₂ t₃ t₄ := by
      rw [sensorPolyQuadFactor_def]; ring
    rw [hnum, inv_mul_cancel₀ h2q]

/-- Tuple $(g_1, g_2, g_3, g_4)$ packaged in the cubic polynomial space $\mathbb{R}_3[t]$. -/
noncomputable def sensorBasisTuple (t₁ t₂ t₃ t₄ : ℝ) : Fin 4 → polySpace 3 :=
  ![⟨sensorBasis₁ t₁ t₂ t₃ t₄, sensorBasis₁_mem_polySpace t₁ t₂ t₃ t₄⟩,
    ⟨sensorBasis₂ t₁ t₂ t₃ t₄, sensorBasis₂_mem_polySpace t₁ t₂ t₃ t₄⟩,
    ⟨sensorBasis₃ t₁ t₂ t₃ t₄, sensorBasis₃_mem_polySpace t₁ t₂ t₃ t₄⟩,
    ⟨sensorBasis₄ t₁ t₂ t₃ t₄, sensorBasis₄_mem_polySpace t₁ t₂ t₃ t₄⟩]

theorem sensorBasisTuple_def (t₁ t₂ t₃ t₄ : ℝ) :
    sensorBasisTuple t₁ t₂ t₃ t₄ =
      ![⟨sensorBasis₁ t₁ t₂ t₃ t₄, sensorBasis₁_mem_polySpace t₁ t₂ t₃ t₄⟩,
        ⟨sensorBasis₂ t₁ t₂ t₃ t₄, sensorBasis₂_mem_polySpace t₁ t₂ t₃ t₄⟩,
        ⟨sensorBasis₃ t₁ t₂ t₃ t₄, sensorBasis₃_mem_polySpace t₁ t₂ t₃ t₄⟩,
        ⟨sensorBasis₄ t₁ t₂ t₃ t₄, sensorBasis₄_mem_polySpace t₁ t₂ t₃ t₄⟩] := rfl

/-- Unified $4 \times 4$ biorthogonality identity $\varepsilon_i(g_j) = \delta_{i, j}$ for
`sensorPolyFunctional` and `sensorBasisTuple`. -/
theorem sensorPolyFunctional_sensorBasisTuple {t₁ t₂ t₃ t₄ : ℝ}
    (hdet : -2 * (t₁ - t₂) *
      (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 - 3 * t₄ * (t₁ + t₂ - 2 * t₃) - 3 * t₃ ^ 2) ≠ 0)
    (i j : Fin 4) :
    sensorPolyFunctional t₁ t₂ t₃ t₄ i (sensorBasisTuple t₁ t₂ t₃ t₄ j) =
      if i = j then 1 else 0 := by
  obtain ⟨h10, h11, h12, h13⟩ := sensorBasis₁_biorthogonal hdet
  obtain ⟨h20, h21, h22, h23⟩ := sensorBasis₂_biorthogonal hdet
  obtain ⟨h30, h31, h32, h33⟩ := sensorBasis₃_biorthogonal hdet
  obtain ⟨h40, h41, h42, h43⟩ := sensorBasis₄_biorthogonal hdet
  fin_cases i <;> fin_cases j
  · simpa [sensorBasisTuple] using h10
  · simpa [sensorBasisTuple] using h20
  · simpa [sensorBasisTuple] using h30
  · simpa [sensorBasisTuple] using h40
  · simpa [sensorBasisTuple] using h11
  · simpa [sensorBasisTuple] using h21
  · simpa [sensorBasisTuple] using h31
  · simpa [sensorBasisTuple] using h41
  · simpa [sensorBasisTuple] using h12
  · simpa [sensorBasisTuple] using h22
  · simpa [sensorBasisTuple] using h32
  · simpa [sensorBasisTuple] using h42
  · exact h13
  · exact h23
  · exact h33
  · exact h43

/-- Identification of the explicit polynomials `sensorBasisTuple t₁ t₂ t₃ t₄` with the abstract
inverse-matrix primal basis `primalBasisOfDetNeZero (monomialBasis 3)`. -/
theorem sensorBasisTuple_eq_primalBasisOfDetNeZero {t₁ t₂ t₃ t₄ : ℝ}
    (hdet : (dualEvalMatrix (sensorPolyFunctional t₁ t₂ t₃ t₄) (monomialBasis 3)).det ≠ 0)
    (j : Fin 4) :
    sensorBasisTuple t₁ t₂ t₃ t₄ j =
      primalBasisOfDetNeZero (monomialBasis 3) hdet j := by
  have hdet' : -2 * (t₁ - t₂) *
      (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 - 3 * t₄ * (t₁ + t₂ - 2 * t₃) - 3 * t₃ ^ 2) ≠ 0 := by
    rwa [dualEvalMatrix_sensorPoly, det_sensorPolyMatrix] at hdet
  obtain ⟨_, _, huniq⟩ := basis_of_det_dualEvalMatrix_ne_zero (monomialBasis 3) hdet
  exact (huniq (fun i ↦ if i = j then 1 else 0)).unique
    (fun i ↦ sensorPolyFunctional_sensorBasisTuple hdet' i j)
    (fun i ↦ eval_primalBasisOfDetNeZero (monomialBasis 3) hdet i j)

/-- Each explicit cubic basis polynomial $g_j$ has monomial coefficients equal to column $j$ of
$(\mathbf{A}_p)^{-1}$. -/
theorem coeff_sensorBasisTuple_eq_inv_col {t₁ t₂ t₃ t₄ : ℝ}
    (hdet : -2 * (t₁ - t₂) *
      (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 - 3 * t₄ * (t₁ + t₂ - 2 * t₃) - 3 * t₃ ^ 2) ≠ 0)
    (j k : Fin 4) :
    (sensorBasisTuple t₁ t₂ t₃ t₄ j : ℝ[X]).coeff (k : ℕ) =
      (sensorPolyMatrix t₁ t₂ t₃ t₄)⁻¹ k j := by
  have hdetM : (dualEvalMatrix (sensorPolyFunctional t₁ t₂ t₃ t₄) (monomialBasis 3)).det ≠ 0 := by
    rwa [dualEvalMatrix_sensorPoly, det_sensorPolyMatrix]
  rw [← monomialBasis_repr_apply, sensorBasisTuple_eq_primalBasisOfDetNeZero hdetM j,
    repr_primalBasisOfDetNeZero, dualEvalMatrix_sensorPoly]

/-! ### Repaired cubic sensor interpolation theorem and solvability equivalence -/

/-- When $-2(t_1 - t_2)(t_1^2 + t_1 t_2 + t_2^2 - 3 t_4(t_1 + t_2 - 2 t_3) - 3 t_3^2) \neq 0$,
for every $(\alpha_1, \alpha_2, \alpha_3, \alpha_4) \in \mathbb{R}^4$ there exists a unique cubic
polynomial $p_* \in \mathbb{R}_3[t]$ satisfying $p_*(t_1) = \alpha_1$, $p_*(t_2) = \alpha_2$,
$p_*'(t_3) = \alpha_3$, and $p_*''(t_4) = \alpha_4$, given explicitly by
$\alpha_1 g_1 + \alpha_2 g_2 + \alpha_3 g_3 + \alpha_4 g_4$. -/
theorem existsUnique_sensorPoly {t₁ t₂ t₃ t₄ : ℝ}
    (hdet : -2 * (t₁ - t₂) *
      (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 - 3 * t₄ * (t₁ + t₂ - 2 * t₃) - 3 * t₃ ^ 2) ≠ 0)
    (α₁ α₂ α₃ α₄ : ℝ) :
    (∃! p : polySpace 3,
      p.1.eval t₁ = α₁ ∧ p.1.eval t₂ = α₂ ∧
        p.1.derivative.eval t₃ = α₃ ∧ (Polynomial.derivative^[2] p.1).eval t₄ = α₄) ∧
    ∀ p : polySpace 3,
      (p.1.eval t₁ = α₁ ∧ p.1.eval t₂ = α₂ ∧
        p.1.derivative.eval t₃ = α₃ ∧ (Polynomial.derivative^[2] p.1).eval t₄ = α₄) ↔
      p.1 = C α₁ * sensorBasis₁ t₁ t₂ t₃ t₄ + C α₂ * sensorBasis₂ t₁ t₂ t₃ t₄ +
              C α₃ * sensorBasis₃ t₁ t₂ t₃ t₄ + C α₄ * sensorBasis₄ t₁ t₂ t₃ t₄ := by
  have hdetM : (dualEvalMatrix (sensorPolyFunctional t₁ t₂ t₃ t₄) (monomialBasis 3)).det ≠ 0 := by
    rwa [dualEvalMatrix_sensorPoly, det_sensorPolyMatrix]
  let α : Fin 4 → ℝ := ![α₁, α₂, α₃, α₄]
  have hcond : ∀ p : polySpace 3,
      (p.1.eval t₁ = α₁ ∧ p.1.eval t₂ = α₂ ∧
        p.1.derivative.eval t₃ = α₃ ∧ (Polynomial.derivative^[2] p.1).eval t₄ = α₄) ↔
      ∀ i : Fin 4, sensorPolyFunctional t₁ t₂ t₃ t₄ i p = α i := by
    intro p
    refine ⟨fun ⟨h0, h1, h2, h3⟩ i ↦ ?_, fun hi ↦ ?_⟩
    · fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    · exact ⟨hi 0, hi 1, hi 2, hi 3⟩
  let q : polySpace 3 := ∑ j : Fin 4, α j • sensorBasisTuple t₁ t₂ t₃ t₄ j
  have hq_val : q.1 = C α₁ * sensorBasis₁ t₁ t₂ t₃ t₄ + C α₂ * sensorBasis₂ t₁ t₂ t₃ t₄ +
      C α₃ * sensorBasis₃ t₁ t₂ t₃ t₄ + C α₄ * sensorBasis₄ t₁ t₂ t₃ t₄ := by
    simp [q, Fin.sum_univ_four, α, sensorBasisTuple, Polynomial.smul_eq_C_mul, add_assoc]
  have hq_eval : ∀ i : Fin 4, sensorPolyFunctional t₁ t₂ t₃ t₄ i q = α i := fun i ↦ by
    simp [q, map_sum, map_smul, sensorPolyFunctional_sensorBasisTuple hdet, smul_eq_mul]
  obtain ⟨_, _, huniqAll⟩ := basis_of_det_dualEvalMatrix_ne_zero (monomialBasis 3) hdetM
  obtain ⟨p₀, _, hp₀_uniq⟩ := huniqAll α
  have hqp₀ : q = p₀ := hp₀_uniq q hq_eval
  refine ⟨⟨q, (hcond q).mpr hq_eval, fun p hp ↦ (hp₀_uniq p ((hcond p).mp hp)).trans hqp₀.symm⟩,
    fun p ↦ ⟨fun hp ↦ ?_, fun hp_eq ↦ ?_⟩⟩
  · have hpq : p = q := (hp₀_uniq p ((hcond p).mp hp)).trans hqp₀.symm
    exact congr_arg Subtype.val hpq |>.trans hq_val
  · have hpq : p = q := Subtype.ext (hp_eq.trans hq_val.symm)
    exact hpq ▸ (hcond q).mpr hq_eval

/-- Function-space `IsInterpolant` formulation of unique cubic solvability for `sensorPolyScheme`,
expanding the unique interpolant in `sensorBasis₁`–`sensorBasis₄`. -/
theorem existsUnique_sensorPolyScheme {t₁ t₂ t₃ t₄ : ℝ}
    (hdet : -2 * (t₁ - t₂) *
      (t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 - 3 * t₄ * (t₁ + t₂ - 2 * t₃) - 3 * t₃ ^ 2) ≠ 0)
    (α : Fin 4 → ℝ) :
    (∃! f : ℝ → ℝ, (sensorPolyScheme t₁ t₂ t₃ t₄).IsInterpolant α f) ∧
    (sensorPolyScheme t₁ t₂ t₃ t₄).IsInterpolant α
      (fun t ↦ (C (α 0) * sensorBasis₁ t₁ t₂ t₃ t₄ + C (α 1) * sensorBasis₂ t₁ t₂ t₃ t₄ +
        C (α 2) * sensorBasis₃ t₁ t₂ t₃ t₄ + C (α 3) * sensorBasis₄ t₁ t₂ t₃ t₄).eval t) := by
  have hdetM : (dualEvalMatrix (sensorPolyScheme t₁ t₂ t₃ t₄).evalFunctional
      ((monomialBasis 3).map (polySpaceEquivFuncSpace 3))).det ≠ 0 := by
    rwa [dualEvalMatrix_sensorPolyScheme, det_sensorPolyMatrix]
  obtain ⟨heu, _⟩ := (sensorPolyScheme t₁ t₂ t₃ t₄).existsUnique_of_det_dualEvalMatrix_ne_zero
    ((monomialBasis 3).map (polySpaceEquivFuncSpace 3)) hdetM α
  refine ⟨heu, ?_⟩
  let qPoly : ℝ[X] := C (α 0) * sensorBasis₁ t₁ t₂ t₃ t₄ + C (α 1) * sensorBasis₂ t₁ t₂ t₃ t₄ +
    C (α 2) * sensorBasis₃ t₁ t₂ t₃ t₄ + C (α 3) * sensorBasis₄ t₁ t₂ t₃ t₄
  have hqMem : qPoly ∈ polySpace 3 :=
    Submodule.add_mem _
      (Submodule.add_mem _
        (Submodule.add_mem _
          (Polynomial.smul_eq_C_mul (α 0) ▸
            Submodule.smul_mem _ (α 0) (sensorBasis₁_mem_polySpace t₁ t₂ t₃ t₄))
          (Polynomial.smul_eq_C_mul (α 1) ▸
            Submodule.smul_mem _ (α 1) (sensorBasis₂_mem_polySpace t₁ t₂ t₃ t₄)))
        (Polynomial.smul_eq_C_mul (α 2) ▸
          Submodule.smul_mem _ (α 2) (sensorBasis₃_mem_polySpace t₁ t₂ t₃ t₄)))
      (Polynomial.smul_eq_C_mul (α 3) ▸
        Submodule.smul_mem _ (α 3) (sensorBasis₄_mem_polySpace t₁ t₂ t₃ t₄))
  obtain ⟨_, hiff⟩ := existsUnique_sensorPoly hdet (α 0) (α 1) (α 2) (α 3)
  obtain ⟨h0, h1, h2, h3⟩ := (hiff ⟨qPoly, hqMem⟩).mpr rfl
  change (sensorPolyScheme t₁ t₂ t₃ t₄).IsInterpolant α (polySpaceEquivFuncSpace 3 ⟨qPoly, hqMem⟩).1
  rw [(sensorPolyScheme t₁ t₂ t₃ t₄).isInterpolant_coe_iff]
  intro i
  rw [sensorPolyScheme_evalFunctional_equiv]
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Necessary and sufficient determinant criterion for universal unique solvability of
`sensorPolyScheme t₁ t₂ t₃ t₄`. -/
theorem det_sensorPolyMatrix_ne_zero_iff (t₁ t₂ t₃ t₄ : ℝ) :
    (sensorPolyMatrix t₁ t₂ t₃ t₄).det ≠ 0 ↔
      ∀ α : Fin 4 → ℝ, ∃! f : ℝ → ℝ, (sensorPolyScheme t₁ t₂ t₃ t₄).IsInterpolant α f := by
  refine ⟨fun hdet α ↦ ?_, fun hall ↦ ?_⟩
  · rw [det_sensorPolyMatrix] at hdet
    exact (existsUnique_sensorPolyScheme hdet α).1
  · rw [← dualEvalMatrix_sensorPolyScheme]
    refine det_dualEvalMatrix_ne_zero_of_unique_zero
      ((monomialBasis 3).map (polySpaceEquivFuncSpace 3))
      (sensorPolyScheme t₁ t₂ t₃ t₄).evalFunctional fun g hg ↦ ?_
    have hgI : (sensorPolyScheme t₁ t₂ t₃ t₄).IsInterpolant 0 g.1 :=
      ((sensorPolyScheme t₁ t₂ t₃ t₄).isInterpolant_coe_iff 0 g).mpr hg
    have h0I :
        (sensorPolyScheme t₁ t₂ t₃ t₄).IsInterpolant 0
          (0 : (sensorPolyScheme t₁ t₂ t₃ t₄).space).1 :=
      ((sensorPolyScheme t₁ t₂ t₃ t₄).isInterpolant_coe_iff 0 0).mpr fun _ ↦ map_zero _
    exact Subtype.ext ((hall 0).unique hgI h0I)

/-! ### Intended-domain non-vacuity and non-smoothness of panelwise sensor splines -/

/-- Non-degenerate witness on strictly ordered timestamps $(t_1, t_2, t_3, t_4) = (0, 1, 2, 3)$,
where both derivative nodes $t_3 = 2$ and $t_4 = 3$ lie outside $[t_1, t_2] = [0, 1]$ and
$\det(\mathbf{A}_p) = 32 \neq 0$. -/
theorem sensorPolyScheme_witness_strictGrid :
    IsGrid ![(0 : ℝ), 1, 2, 3] ∧
      (2 : ℝ) ∉ Set.Icc (0 : ℝ) 1 ∧
      (3 : ℝ) ∉ Set.Icc (0 : ℝ) 1 ∧
      (sensorPolyMatrix 0 1 2 3).det = 32 ∧
      (sensorPolyMatrix 0 1 2 3).det ≠ 0 ∧
      ∀ α : Fin 4 → ℝ, ∃! f : ℝ → ℝ, (sensorPolyScheme 0 1 2 3).IsInterpolant α f := by
  have hdet : (sensorPolyMatrix 0 1 2 3).det = 32 := by
    rw [det_sensorPolyMatrix]; norm_num
  refine ⟨?_, ?_, ?_, hdet, by linarith,
    (det_sensorPolyMatrix_ne_zero_iff 0 1 2 3).mp (by linarith)⟩
  · rw [isGrid_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all; norm_num
  · simp [Set.mem_Icc]
  · simp [Set.mem_Icc]

/-- Two-panel piecewise-cubic witness on $[0, 1]$ and $[1, 2]$: on each panel, the curve restricts
to the unique solution of a non-degenerate `sensorPolyScheme` with four pairwise distinct panel
nodes, agrees continuously across the shared node $t = 1$ (so `Continuous f` and
`ContinuousOn f (Set.Icc 0 2)`), yet fails to be differentiable at $t = 1$. -/
theorem sensorPolyScheme_piecewise_not_differentiable :
    ∃ (f f₁ f₂ : ℝ → ℝ) (α₁ α₂ : Fin 4 → ℝ),
      let S₁ := sensorPolyScheme 0 1 (1 / 4) (3 / 4)
      let S₂ := sensorPolyScheme 1 2 (5 / 4) (7 / 4)
      (sensorPolyMatrix 0 1 (1 / 4) (3 / 4)).det ≠ 0 ∧
        (sensorPolyMatrix 1 2 (5 / 4) (7 / 4)).det ≠ 0 ∧
        S₁.IsInterpolant α₁ f₁ ∧
        S₂.IsInterpolant α₂ f₂ ∧
        Set.EqOn f f₁ (Set.Icc 0 1) ∧
        Set.EqOn f f₂ (Set.Icc 1 2) ∧
        Continuous f ∧
        ContinuousOn f (Set.Icc 0 2) ∧
        ¬ DifferentiableAt ℝ f 1 := by
  let f₁ : ℝ → ℝ := fun t ↦ t ^ 3 - t
  let f₂ : ℝ → ℝ := fun t ↦ (t - 1) ^ 3
  let f : ℝ → ℝ := fun t ↦ if t ≤ 1 then f₁ t else f₂ t
  let α₁ : Fin 4 → ℝ := ![0, 0, -13 / 16, 9 / 2]
  let α₂ : Fin 4 → ℝ := ![0, 1, 3 / 16, 9 / 2]
  let p₁ : ℝ[X] := C 1 * (C 0 + C (-1) * X + C 0 * X ^ 2 + C 1 * X ^ 3)
  let p₂ : ℝ[X] := C 1 * (C (-1) + C 3 * X + C (-3) * X ^ 2 + C 1 * X ^ 3)
  refine ⟨f, f₁, f₂, α₁, α₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [det_sensorPolyMatrix]; norm_num
  · rw [det_sensorPolyMatrix]; norm_num
  · rw [PointwiseInterpScheme.isInterpolant_iff, sensorPolyScheme_space, mem_polyFuncSpace_iff]
    have hp₁ : p₁ ∈ polySpace 3 := cubic_mem_polySpace 1 0 (-1) 0 1
    have hf₁_eq : (fun t ↦ p₁.eval t) = f₁ := by
      ext t; rw [cubic_eval]; simp only [f₁]; ring
    refine ⟨⟨p₁, hp₁, hf₁_eq⟩, fun i ↦ ?_⟩
    rw [← hf₁_eq, iteratedDeriv_eval_eq_polyDerivEval]
    fin_cases i
    · change p₁.eval 0 = α₁ 0; rw [cubic_eval]; norm_num [α₁]
    · change p₁.eval 1 = α₁ 1; rw [cubic_eval]; norm_num [α₁]
    · change p₁.derivative.eval (1 / 4) = α₁ 2; rw [cubic_deriv_eval]; norm_num [α₁]
    · change (Polynomial.derivative^[2] p₁).eval (3 / 4) = α₁ 3
      rw [cubic_deriv2_eval]; norm_num [α₁]
  · rw [PointwiseInterpScheme.isInterpolant_iff, sensorPolyScheme_space, mem_polyFuncSpace_iff]
    have hp₂ : p₂ ∈ polySpace 3 := cubic_mem_polySpace 1 (-1) 3 (-3) 1
    have hf₂_eq : (fun t ↦ p₂.eval t) = f₂ := by
      ext t; rw [cubic_eval]; simp only [f₂]; ring
    refine ⟨⟨p₂, hp₂, hf₂_eq⟩, fun i ↦ ?_⟩
    rw [← hf₂_eq, iteratedDeriv_eval_eq_polyDerivEval]
    fin_cases i
    · change p₂.eval 1 = α₂ 0; rw [cubic_eval]; norm_num [α₂]
    · change p₂.eval 2 = α₂ 1; rw [cubic_eval]; norm_num [α₂]
    · change p₂.derivative.eval (5 / 4) = α₂ 2; rw [cubic_deriv_eval]; norm_num [α₂]
    · change (Polynomial.derivative^[2] p₂).eval (7 / 4) = α₂ 3
      rw [cubic_deriv2_eval]; norm_num [α₂]
  · intro t ht; simp [f, ht.2]
  · intro t ht
    simp only [f]
    split_ifs with hle
    · have ht1 : t = 1 := le_antisymm hle ht.1
      subst ht1; norm_num [f₁, f₂]
    · rfl
  · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun t ht ↦ ?_
    subst ht; norm_num [f₁, f₂]
  · exact (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun t ht ↦ by
      subst ht; norm_num [f₁, f₂]).continuousOn
  · intro hdiff
    have hf₁_deriv : HasDerivAt f₁ ((3 : ℕ) * (1 : ℝ) ^ (3 - 1) - 1) 1 :=
      (hasDerivAt_pow 3 (1 : ℝ)).sub (hasDerivAt_id (1 : ℝ))
    norm_num at hf₁_deriv
    have hf₂_deriv : HasDerivAt f₂ ((3 : ℕ) * ((1 : ℝ) - 1) ^ (3 - 1) * 1) 1 :=
      ((hasDerivAt_id (1 : ℝ)).sub_const (1 : ℝ)).pow 3
    norm_num at hf₂_deriv
    have hleft : HasDerivWithinAt f 2 (Set.Iic 1) 1 :=
      hf₁_deriv.hasDerivWithinAt.congr (fun t ht ↦ by simp [f, Set.mem_Iic.mp ht]) (by simp [f])
    have hright : HasDerivWithinAt f 0 (Set.Ici 1) 1 :=
      hf₂_deriv.hasDerivWithinAt.congr
        (fun t ht ↦ by
          simp only [f]
          split_ifs with hle
          · have ht1 : t = 1 := le_antisymm hle (Set.mem_Ici.mp ht)
            subst ht1; norm_num [f₁, f₂]
          · rfl)
        (by norm_num [f, f₁, f₂])
    have hd_left : deriv f 1 = 2 :=
      UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Iic (1 : ℝ))
        hdiff.hasDerivAt.hasDerivWithinAt hleft
    have hd_right : deriv f 1 = 0 :=
      UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici (1 : ℝ))
        hdiff.hasDerivAt.hasDerivWithinAt hright
    linarith

/-! ### Trigonometric scheme $\{t_1, t_2 \mid t_3 \mid t_4 \mid \mathbb{T}_2[t]\}$ -/

/-- Pointwise interpolation scheme $\{t_1, t_2 \mid t_3 \mid t_4 \mid \mathbb{T}_2[t]\}$ sampling
values at $t_1, t_2$, first derivative at $t_3$, and second derivative at $t_4$ on
$\mathbb{T}_2[t] = \langle \sin t, \sin 2t, \cos t, \cos 2t \rangle$. -/
noncomputable abbrev sensorTrigScheme (t₁ t₂ t₃ t₄ : ℝ) : PointwiseInterpScheme where
  order := 2
  numConstraints := 4
  nodes := ![t₁, t₂, t₃, t₄]
  cutoffs := ![2, 3]
  cutoffs_mono := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  cutoffs_le := by intro r; fin_cases r <;> decide
  space := trigTwoSpace
  smooth _ hf := contDiff_of_mem_trigTwoSpace hf

theorem sensorTrigScheme_order (t₁ t₂ t₃ t₄ : ℝ) :
    (sensorTrigScheme t₁ t₂ t₃ t₄).order = 2 := rfl

theorem sensorTrigScheme_numConstraints (t₁ t₂ t₃ t₄ : ℝ) :
    (sensorTrigScheme t₁ t₂ t₃ t₄).numConstraints = 4 := rfl

theorem sensorTrigScheme_nodes (t₁ t₂ t₃ t₄ : ℝ) :
    (sensorTrigScheme t₁ t₂ t₃ t₄).nodes = ![t₁, t₂, t₃, t₄] := rfl

theorem sensorTrigScheme_cutoffs (t₁ t₂ t₃ t₄ : ℝ) :
    (sensorTrigScheme t₁ t₂ t₃ t₄).cutoffs = ![2, 3] := rfl

theorem sensorTrigScheme_space (t₁ t₂ t₃ t₄ : ℝ) :
    (sensorTrigScheme t₁ t₂ t₃ t₄).space = trigTwoSpace := rfl

@[simp, grind =]
theorem sensorTrigScheme_derivOrder_zero (t₁ t₂ t₃ t₄ : ℝ) :
    (sensorTrigScheme t₁ t₂ t₃ t₄).derivOrder 0 = 0 := by
  rw [PointwiseInterpScheme.derivOrder_def]
  change (Finset.univ.filter fun r : Fin 2 ↦ (![2, 3] : Fin 2 → ℕ) r ≤ 0).card = 0
  decide

@[simp, grind =]
theorem sensorTrigScheme_derivOrder_one (t₁ t₂ t₃ t₄ : ℝ) :
    (sensorTrigScheme t₁ t₂ t₃ t₄).derivOrder 1 = 0 := by
  rw [PointwiseInterpScheme.derivOrder_def]
  change (Finset.univ.filter fun r : Fin 2 ↦ (![2, 3] : Fin 2 → ℕ) r ≤ 1).card = 0
  decide

@[simp, grind =]
theorem sensorTrigScheme_derivOrder_two (t₁ t₂ t₃ t₄ : ℝ) :
    (sensorTrigScheme t₁ t₂ t₃ t₄).derivOrder 2 = 1 := by
  rw [PointwiseInterpScheme.derivOrder_def]
  change (Finset.univ.filter fun r : Fin 2 ↦ (![2, 3] : Fin 2 → ℕ) r ≤ 2).card = 1
  decide

@[simp, grind =]
theorem sensorTrigScheme_derivOrder_three (t₁ t₂ t₃ t₄ : ℝ) :
    (sensorTrigScheme t₁ t₂ t₃ t₄).derivOrder 3 = 2 := by
  rw [PointwiseInterpScheme.derivOrder_def]
  change (Finset.univ.filter fun r : Fin 2 ↦ (![2, 3] : Fin 2 → ℕ) r ≤ 3).card = 2
  decide

/-- True $4 \times 4$ evaluation matrix $\mathbf{A}_t$ of `sensorTrigScheme` with respect to
`trigTwoBasis` $(\sin t, \sin 2t, \cos t, \cos 2t)$. -/
noncomputable def sensorTrigMatrix (t₁ t₂ t₃ t₄ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![Real.sin t₁, Real.sin (2 * t₁), Real.cos t₁, Real.cos (2 * t₁)],
              ![Real.sin t₂, Real.sin (2 * t₂), Real.cos t₂, Real.cos (2 * t₂)],
              ![Real.cos t₃, 2 * Real.cos (2 * t₃), -Real.sin t₃, -2 * Real.sin (2 * t₃)],
              ![-Real.sin t₄, -4 * Real.sin (2 * t₄), -Real.cos t₄, -4 * Real.cos (2 * t₄)]]

theorem sensorTrigMatrix_def (t₁ t₂ t₃ t₄ : ℝ) :
    sensorTrigMatrix t₁ t₂ t₃ t₄ =
      Matrix.of ![![Real.sin t₁, Real.sin (2 * t₁), Real.cos t₁, Real.cos (2 * t₁)],
                  ![Real.sin t₂, Real.sin (2 * t₂), Real.cos t₂, Real.cos (2 * t₂)],
                  ![Real.cos t₃, 2 * Real.cos (2 * t₃), -Real.sin t₃, -2 * Real.sin (2 * t₃)],
                  ![-Real.sin t₄, -4 * Real.sin (2 * t₄), -Real.cos t₄, -4 * Real.cos (2 * t₄)]] :=
  rfl

/-- Evaluating `(sensorTrigScheme t₁ t₂ t₃ t₄).evalFunctional` on `trigTwoBasis` yields
`sensorTrigMatrix t₁ t₂ t₃ t₄`. -/
theorem dualEvalMatrix_sensorTrigScheme (t₁ t₂ t₃ t₄ : ℝ) :
    dualEvalMatrix (sensorTrigScheme t₁ t₂ t₃ t₄).evalFunctional trigTwoBasis =
      sensorTrigMatrix t₁ t₂ t₃ t₄ := by
  have hb0 : trigTwoBasisFun 0 = Real.sin := funext trigTwoBasisFun_zero
  have hb1 : trigTwoBasisFun 1 = fun t ↦ Real.sin (2 * t) := funext trigTwoBasisFun_one
  have hb2 : trigTwoBasisFun 2 = Real.cos := funext trigTwoBasisFun_two
  have hb3 : trigTwoBasisFun 3 = fun t ↦ Real.cos (2 * t) := funext trigTwoBasisFun_three
  have hd_cos : deriv Real.cos = fun t ↦ -Real.sin t := funext fun t ↦ (Real.hasDerivAt_cos t).deriv
  ext i j
  rw [dualEvalMatrix_apply, PointwiseInterpScheme.evalFunctional_apply, coe_trigTwoBasis]
  fin_cases i <;> fin_cases j <;>
    simp [sensorTrigMatrix, hb0, hb1, hb2, hb3, iteratedDeriv_one, Real.deriv_sin, hd_cos,
      deriv_sin_two_mul, deriv_cos_two_mul, iteratedDeriv_two_sin, iteratedDeriv_two_cos,
      iteratedDeriv_two_sin_two_mul, iteratedDeriv_two_cos_two_mul]

/-- The trigonometric evaluation matrix printed in the source text, where entry $(2, 3)$ is
$-2 \cos(2 t_3)$ and entries $(3, 1), (3, 3)$ are $-2 \cos(2 t_4)$. -/
noncomputable def sensorTrigMatrixPaper (t₁ t₂ t₃ t₄ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![Real.sin t₁, Real.sin (2 * t₁), Real.cos t₁, Real.cos (2 * t₁)],
              ![Real.sin t₂, Real.sin (2 * t₂), Real.cos t₂, Real.cos (2 * t₂)],
              ![Real.cos t₃, 2 * Real.cos (2 * t₃), -Real.sin t₃, -2 * Real.cos (2 * t₃)],
              ![-Real.sin t₄, -2 * Real.cos (2 * t₄), -Real.cos t₄, -2 * Real.cos (2 * t₄)]]

theorem sensorTrigMatrixPaper_def (t₁ t₂ t₃ t₄ : ℝ) :
    sensorTrigMatrixPaper t₁ t₂ t₃ t₄ =
      Matrix.of ![![Real.sin t₁, Real.sin (2 * t₁), Real.cos t₁, Real.cos (2 * t₁)],
                  ![Real.sin t₂, Real.sin (2 * t₂), Real.cos t₂, Real.cos (2 * t₂)],
                  ![Real.cos t₃, 2 * Real.cos (2 * t₃), -Real.sin t₃, -2 * Real.cos (2 * t₃)],
                  ![-Real.sin t₄, -2 * Real.cos (2 * t₄), -Real.cos t₄, -2 * Real.cos (2 * t₄)]] :=
  rfl

/-- Discrepancy between `sensorTrigMatrixPaper` and `sensorTrigMatrix` at
$(0, \pi/2, \pi/4, \pi/2)$: the printed matrix has determinant $-2\sqrt{2} \neq 0$, whereas the
true evaluation matrix has determinant $0$ because the nonzero function $\sin(2 t) \in
\mathbb{T}_2[t]$ vanishes under all four functionals $(\delta^0_0, \delta^0_{\pi/2},
\delta^1_{\pi/4}, \delta^2_{\pi/2})$. -/
theorem sensorTrigMatrixPaper_discrepancy :
    (sensorTrigMatrixPaper 0 (Real.pi / 2) (Real.pi / 4) (Real.pi / 2)).det =
        -2 * Real.sqrt 2 ∧
      (sensorTrigMatrixPaper 0 (Real.pi / 2) (Real.pi / 4) (Real.pi / 2)).det ≠ 0 ∧
      (sensorTrigMatrix 0 (Real.pi / 2) (Real.pi / 4) (Real.pi / 2)).det = 0 ∧
      (fun t : ℝ ↦ Real.sin (2 * t)) ∈ trigTwoSpace ∧
      (fun t : ℝ ↦ Real.sin (2 * t)) ≠ 0 ∧
      (sensorTrigScheme 0 (Real.pi / 2) (Real.pi / 4) (Real.pi / 2)).IsInterpolant 0
        (fun t : ℝ ↦ Real.sin (2 * t)) := by
  have htwo_pi2 : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
  have htwo_pi4 : (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 := by ring
  have hdetPaper : (sensorTrigMatrixPaper 0 (Real.pi / 2) (Real.pi / 4) (Real.pi / 2)).det =
      -2 * Real.sqrt 2 := by
    rw [det_fin_four]
    simp only [sensorTrigMatrixPaper, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, htwo_pi2, htwo_pi4, Real.sin_zero, Real.cos_zero,
      Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_four,
      Real.cos_pi_div_four]
    ring
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hf_eq : (fun t : ℝ ↦ Real.sin (2 * t)) = (trigTwoBasis 1 : ℝ → ℝ) := by
    ext t; rw [coe_trigTwoBasis, trigTwoBasisFun_one]
  have hmem : (fun t : ℝ ↦ Real.sin (2 * t)) ∈ trigTwoSpace := by
    rw [hf_eq]; exact (trigTwoBasis 1).2
  refine ⟨hdetPaper, hdetPaper ▸ mul_ne_zero (by norm_num) hsqrt, ?_, hmem, ?_, ?_⟩
  · rw [det_fin_four]
    simp only [sensorTrigMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, htwo_pi2, htwo_pi4, Real.sin_zero, Real.cos_zero,
      Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_four,
      Real.cos_pi_div_four]
    ring
  · intro h0
    have hev : Real.sin (2 * (Real.pi / 4)) = 0 := congr_fun h0 (Real.pi / 4)
    rw [htwo_pi4, Real.sin_pi_div_two] at hev
    norm_num at hev
  · rw [PointwiseInterpScheme.isInterpolant_iff]
    refine ⟨hmem, fun i ↦ ?_⟩
    fin_cases i
    · simp
    · simp [htwo_pi2]
    · simp [iteratedDeriv_one, deriv_sin_two_mul, htwo_pi4]
    · simp [iteratedDeriv_two_sin_two_mul, htwo_pi2]

/-- Pairwise-distinct-node companion to `sensorTrigMatrixPaper_discrepancy` at
$(0, \pi/2, \pi/4, \pi)$: all four timestamps are distinct, the printed matrix has determinant
$2\sqrt{2} \neq 0$, yet $\det(\mathbf{A}_t) = 0$ and $\sin(2 t) \neq 0$ lies in the kernel. -/
theorem sensorTrigMatrixPaper_discrepancy_distinct :
    Function.Injective (![(0 : ℝ), Real.pi / 2, Real.pi / 4, Real.pi]) ∧
      (sensorTrigMatrixPaper 0 (Real.pi / 2) (Real.pi / 4) Real.pi).det = 2 * Real.sqrt 2 ∧
      (sensorTrigMatrixPaper 0 (Real.pi / 2) (Real.pi / 4) Real.pi).det ≠ 0 ∧
      (sensorTrigMatrix 0 (Real.pi / 2) (Real.pi / 4) Real.pi).det = 0 ∧
      (sensorTrigScheme 0 (Real.pi / 2) (Real.pi / 4) Real.pi).IsInterpolant 0
        (fun t : ℝ ↦ Real.sin (2 * t)) := by
  have htwo_pi2 : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
  have htwo_pi4 : (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 := by ring
  have hdetPaper : (sensorTrigMatrixPaper 0 (Real.pi / 2) (Real.pi / 4) Real.pi).det =
      2 * Real.sqrt 2 := by
    rw [det_fin_four]
    simp only [sensorTrigMatrixPaper, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, htwo_pi2, htwo_pi4, Real.sin_zero, Real.cos_zero,
      Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi, Real.cos_pi,
      Real.cos_two_pi, Real.sin_pi_div_four, Real.cos_pi_div_four]
    ring
  have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  refine ⟨?_, hdetPaper, hdetPaper ▸ mul_ne_zero two_ne_zero hsqrt, ?_, ?_⟩
  · let u : Fin 4 → ℝ := ![0, 1 / 2, 1 / 4, 1]
    have hu : Function.Injective u := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [u]
    have heq : (![(0 : ℝ), Real.pi / 2, Real.pi / 4, Real.pi]) = fun i ↦ Real.pi * u i := by
      ext i; fin_cases i <;> simp [u] <;> ring
    rw [heq]
    exact (mul_right_injective₀ Real.pi_ne_zero).comp hu
  · rw [det_fin_four]
    simp only [sensorTrigMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, htwo_pi2, htwo_pi4, Real.sin_zero, Real.cos_zero,
      Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi, Real.cos_pi, Real.sin_two_pi,
      Real.cos_two_pi, Real.sin_pi_div_four, Real.cos_pi_div_four]
    ring
  · rw [PointwiseInterpScheme.isInterpolant_iff]
    have hf_eq : (fun t : ℝ ↦ Real.sin (2 * t)) = (trigTwoBasis 1 : ℝ → ℝ) := by
      ext t; rw [coe_trigTwoBasis, trigTwoBasisFun_one]
    have hmem : (fun t : ℝ ↦ Real.sin (2 * t)) ∈ trigTwoSpace := by
      rw [hf_eq]; exact (trigTwoBasis 1).2
    refine ⟨hmem, fun i ↦ ?_⟩
    fin_cases i
    · simp
    · simp [htwo_pi2]
    · simp [iteratedDeriv_one, deriv_sin_two_mul, htwo_pi4]
    · simp [iteratedDeriv_two_sin_two_mul, Real.sin_two_pi]

/-- When $\det(\mathbf{A}_t) \neq 0$, `sensorTrigScheme t₁ t₂ t₃ t₄` admits a unique interpolant in
$\mathbb{T}_2[t]$ for every $\alpha \in \mathbb{R}^4$, given explicitly via the columns of
$(\mathbf{A}_t)^{-1}$ along $(\sin t, \sin 2t, \cos t, \cos 2t)$. -/
theorem existsUnique_sensorTrigScheme {t₁ t₂ t₃ t₄ : ℝ}
    (hdet : (sensorTrigMatrix t₁ t₂ t₃ t₄).det ≠ 0) (α : Fin 4 → ℝ) :
    (∃! f : ℝ → ℝ, (sensorTrigScheme t₁ t₂ t₃ t₄).IsInterpolant α f) ∧
    (sensorTrigScheme t₁ t₂ t₃ t₄).IsInterpolant α
      (fun t ↦ ∑ i : Fin 4, α i *
        ∑ j : Fin 4, (sensorTrigMatrix t₁ t₂ t₃ t₄)⁻¹ j i * trigTwoBasisFun j t) := by
  have hdetM :
      (dualEvalMatrix (sensorTrigScheme t₁ t₂ t₃ t₄).evalFunctional trigTwoBasis).det ≠ 0 := by
    rwa [dualEvalMatrix_sensorTrigScheme]
  obtain ⟨heu, hsol⟩ := (sensorTrigScheme t₁ t₂ t₃ t₄).existsUnique_of_det_dualEvalMatrix_ne_zero
    trigTwoBasis hdetM α
  refine ⟨heu, ?_⟩
  have hfun :
      ((∑ i : Fin 4, α i • primalBasisOfDetNeZero trigTwoBasis hdetM i : trigTwoSpace) : ℝ → ℝ) =
        fun t ↦ ∑ i : Fin 4, α i *
          ∑ j : Fin 4, (sensorTrigMatrix t₁ t₂ t₃ t₄)⁻¹ j i * trigTwoBasisFun j t := by
    ext t
    have hsum := fun i ↦ primalBasisOfDetNeZero_eq_sum trigTwoBasis hdetM i
    simp only [hsum, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, coe_trigTwoBasis]
    rw [dualEvalMatrix_sensorTrigScheme]
  rwa [hfun] at hsol

/-- Necessary and sufficient determinant criterion for universal unique solvability of
`sensorTrigScheme t₁ t₂ t₃ t₄`. -/
theorem det_sensorTrigMatrix_ne_zero_iff (t₁ t₂ t₃ t₄ : ℝ) :
    (sensorTrigMatrix t₁ t₂ t₃ t₄).det ≠ 0 ↔
      ∀ α : Fin 4 → ℝ, ∃! f : ℝ → ℝ, (sensorTrigScheme t₁ t₂ t₃ t₄).IsInterpolant α f := by
  refine ⟨fun hdet α ↦ (existsUnique_sensorTrigScheme hdet α).1, fun hall ↦ ?_⟩
  rw [← dualEvalMatrix_sensorTrigScheme]
  refine det_dualEvalMatrix_ne_zero_of_unique_zero trigTwoBasis
    (sensorTrigScheme t₁ t₂ t₃ t₄).evalFunctional fun g hg ↦ ?_
  have hgI : (sensorTrigScheme t₁ t₂ t₃ t₄).IsInterpolant 0 g.1 :=
    ((sensorTrigScheme t₁ t₂ t₃ t₄).isInterpolant_coe_iff 0 g).mpr hg
  have h0I :
      (sensorTrigScheme t₁ t₂ t₃ t₄).IsInterpolant 0
        (0 : (sensorTrigScheme t₁ t₂ t₃ t₄).space).1 :=
    ((sensorTrigScheme t₁ t₂ t₃ t₄).isInterpolant_coe_iff 0 0).mpr fun _ ↦ map_zero _
  exact Subtype.ext ((hall 0).unique hgI h0I)

/-- Non-degenerate intended-domain witness for `sensorTrigScheme` on strictly ordered timestamps
$(0, \pi/4, \pi/2, \pi)$, where $\det(\mathbf{A}_t) = 5\sqrt{2} \neq 0$. -/
theorem sensorTrigScheme_witness_strictGrid :
    IsGrid ![(0 : ℝ), Real.pi / 4, Real.pi / 2, Real.pi] ∧
      Real.pi / 2 ∉ Set.Icc (0 : ℝ) (Real.pi / 4) ∧
      Real.pi ∉ Set.Icc (0 : ℝ) (Real.pi / 4) ∧
      (sensorTrigMatrix 0 (Real.pi / 4) (Real.pi / 2) Real.pi).det = 5 * Real.sqrt 2 ∧
      (sensorTrigMatrix 0 (Real.pi / 4) (Real.pi / 2) Real.pi).det ≠ 0 ∧
      ∀ α : Fin 4 → ℝ,
        ∃! f : ℝ → ℝ,
          (sensorTrigScheme 0 (Real.pi / 4) (Real.pi / 2) Real.pi).IsInterpolant α f := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have htwo_pi4 : (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 := by ring
  have htwo_pi2 : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
  have hdet : (sensorTrigMatrix 0 (Real.pi / 4) (Real.pi / 2) Real.pi).det = 5 * Real.sqrt 2 := by
    rw [det_fin_four]
    simp only [sensorTrigMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, htwo_pi4, htwo_pi2, Real.sin_zero, Real.cos_zero,
      Real.sin_pi_div_four, Real.cos_pi_div_four, Real.sin_pi_div_two, Real.cos_pi_div_two,
      Real.sin_pi, Real.cos_pi, Real.sin_two_pi, Real.cos_two_pi]
    ring
  have hdet_ne : (sensorTrigMatrix 0 (Real.pi / 4) (Real.pi / 2) Real.pi).det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num))
  refine ⟨?_, ?_, ?_, hdet, hdet_ne,
    (det_sensorTrigMatrix_ne_zero_iff 0 (Real.pi / 4) (Real.pi / 2) Real.pi).mp hdet_ne⟩
  · rw [isGrid_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> linarith
  · simp only [Set.mem_Icc]; intro h; linarith [h.2]
  · simp only [Set.mem_Icc]; intro h; linarith [h.2]

end Papers.arxiv_2606_22671
