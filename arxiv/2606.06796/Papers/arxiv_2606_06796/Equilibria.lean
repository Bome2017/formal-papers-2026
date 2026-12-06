module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Ichida, Kyoichi Kakuno, Daisuke Yamane,
   "Dynamics and structure of pull-in and touchdown behavior in parallel-plate electrostatic
   MEMS actuators via geometric approaches", arXiv:2606.06796, https://arxiv.org/abs/2606.06796.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Equilibria and Local Stability for Electrostatic MEMS Actuators

This module formalizes the finite-equilibrium existence, classification, localization bounds,
linearized Jacobian spectra, and non-hyperbolic normal-form coefficient positivity from
Section 3 of `arXiv:2606.06796` under standard Lean axioms.

## Main declarations

- `pullbackPolyF`, `pullbackPolyG`, `pullbackPolyGTilde`, `pullbackPolyH`:
  the fifth- and third-degree polynomials governing finite equilibria, their extrema, and
  center-manifold reduction coefficients.
- `desingJacobian`, `desingJacobianCLM`:
  the $2 \times 2$ Jacobian matrix (and continuous linear map) of the desingularized MEMS system at
  $(\phi, 0)$, together with Fréchet-derivative verification (`hasFDerivAt_desingVecField_at_equil`)
  and general degenerate/saddle/stable spectral criteria (`spectrum_desingJacobian_of_G_eq_zero`,
  `desingJacobian_saddle_spectrum`, `desingJacobian_stable_spectrum`).
- `linearEquil_no_roots`, `linearEquil_unique_root`, `linearEquil_two_roots`,
  `linearEquil_crit_spectrum`, `linearEquil_left_saddle`, `linearEquil_right_stable`:
  classification and local stability of finite equilibria for a linear spring ($b = 0$).
- `hardCriticalPhi`, `existsUnique_root_pullbackPolyG`, `hardCriticalPhi_bounds`,
  `hardEquil_no_roots`, `hardEquil_unique_root`, `hardEquil_two_roots`:
  hard-spring ($b > 0$) critical root localization and finite-equilibrium classification.
- `softCriticalPhi`, `existsUnique_root_pullbackPolyGTilde_Ioo_two_thirds`,
  `existsUnique_root_pullbackPolyGTilde_of_le`, `pullbackPolyGTilde_two_roots_of_lt`,
  `pullbackPolyGTilde_counterexample`, `softCriticalPhi_eq_of_k_eq`,
  `softEquil_no_roots`, `softEquil_unique_root`, `softEquil_two_roots`:
  soft-spring ($b = -\beta < 0$) critical root uniqueness on $(2g/3, g)$, counterexample for
  $0 < k < \beta g^2$ on $(0, g)$, and full equilibrium classification.
- `hardEquil_crit_spectrum`, `hardEquil_left_saddle`, `hardEquil_right_stable`,
  `softEquil_crit_spectrum`, `softEquil_left_saddle`, `softEquil_right_stable`,
  `pullbackPolyH_hardCriticalPhi_pos`, `pullbackPolyH_softCriticalPhi_pos`:
  spectral classification and positivity of $H(\varphi^*)$ for $b \neq 0$.

## Source correspondence

- Equations `(3.3)`, `(3.12)`–`(3.14)`, `(3.15)`–`(3.20)`, `(3.26)`, and `(3.29)`
  (`IchidaKakunoYamane-arxiv.tex:411-1099`): `pullbackPolyF`, `pullbackPolyG`,
  `pullbackPolyGTilde`, `pullbackPolyH`, and algebraic/derivative identities.
- Subsection 3.1 (`IchidaKakunoYamane-arxiv.tex:422`): `linearEquil_*` theorems.
- Propositions 3.1 and 3.2 (`IchidaKakunoYamane-arxiv.tex:605, 653`): `hardCriticalPhi`,
  `existsUnique_root_pullbackPolyG`, and `hardEquil_*` theorems.
- Propositions 3.3 and 3.4 (`IchidaKakunoYamane-arxiv.tex:744, 794`): `softCriticalPhi`,
  `existsUnique_root_pullbackPolyGTilde_Ioo_two_thirds`, and `softEquil_*` theorems.
- Propositions 3.5 and 3.6 (`IchidaKakunoYamane-arxiv.tex:885, 1081`): `hardEquil_*_spectrum`,
  `hardEquil_*`, `softEquil_*`, and `pullbackPolyH_*_pos` theorems.

## Formalization Notes

In `arXiv:2606.06796`, Proposition 3.4(ii) (`IchidaKakunoYamane-arxiv.tex:801`) and
Proposition 3.3(ii) (`IchidaKakunoYamane-arxiv.tex:751-755`) claim that for $\beta > 0$
($b = -\beta$), $\tilde{G}(\phi) = 0$ has a unique real root in $(0, g)$. Whenever
$0 < k < \beta g^2$, however, $\tilde{G}(0) < 0$, $\tilde{G}(2g/3) > 0$, and $\tilde{G}(g) < 0$, so
$\tilde{G}$ has two distinct roots in $(0, g)$ (formalized in
`pullbackPolyGTilde_two_roots_of_lt` and `pullbackPolyGTilde_counterexample`). The statement is
repaired by restricting uniqueness to $(2g/3, g)$ (or imposing $\beta g^2 \le k$ on $(0, g)$),
which preserves the equilibrium classification of $F$ because $F$ is strictly increasing on
$[0, p_1]$ and stays strictly positive there.
-/

namespace Papers.arxiv_2606_06796

public section

/-! ### 1. Canonical polynomials and algebraic/derivative identities -/

/-- Fifth-degree equilibrium polynomial $F(\phi)$ from the desingularized MEMS ODE:
$F(\phi) = b\phi^5 - 3bg\phi^4 + (k + 3bg^2)\phi^3 - (kg + bg^3)\phi^2
  + \frac{1}{2}\varepsilon_0 S V^2$. -/
noncomputable def pullbackPolyF (b k g ε₀ S V φ : ℝ) : ℝ :=
  b * φ ^ 5 - 3 * b * g * φ ^ 4 + (k + 3 * b * g ^ 2) * φ ^ 3 -
    (k * g + b * g ^ 3) * φ ^ 2 + (1 / 2) * ε₀ * S * V ^ 2

/-- Definition unfolding lemma for `pullbackPolyF`. -/
lemma pullbackPolyF_def (b k g ε₀ S V φ : ℝ) :
    pullbackPolyF b k g ε₀ S V φ = b * φ ^ 5 - 3 * b * g * φ ^ 4 + (k + 3 * b * g ^ 2) * φ ^ 3 -
      (k * g + b * g ^ 3) * φ ^ 2 + (1 / 2) * ε₀ * S * V ^ 2 := by rfl

/-- Cubic derivative factor $G(\phi)$ satisfying $F'(\phi) = \phi G(\phi)$:
$G(\phi) = 5b\phi^3 - 12bg\phi^2 + 3(k + 3bg^2)\phi - 2(kg + bg^3)$. -/
def pullbackPolyG (b k g φ : ℝ) : ℝ :=
  5 * b * φ ^ 3 - 12 * b * g * φ ^ 2 + 3 * (k + 3 * b * g ^ 2) * φ - 2 * (k * g + b * g ^ 3)

/-- Definition unfolding lemma for `pullbackPolyG`. -/
lemma pullbackPolyG_def (b k g φ : ℝ) :
    pullbackPolyG b k g φ = 5 * b * φ ^ 3 - 12 * b * g * φ ^ 2 + 3 * (k + 3 * b * g ^ 2) * φ -
      2 * (k * g + b * g ^ 3) := by rfl

/-- Soft-spring cubic factor $\tilde{G}(\phi) = -G(-\beta, k, g, \phi)$ for $\beta = -b > 0$:
$\tilde{G}(\phi) = 5\beta\phi^3 - 12\beta g\phi^2 - 3(k - 3\beta g^2)\phi + 2(kg - \beta g^3)$. -/
def pullbackPolyGTilde (β k g φ : ℝ) : ℝ :=
  5 * β * φ ^ 3 - 12 * β * g * φ ^ 2 - 3 * (k - 3 * β * g ^ 2) * φ + 2 * (k * g - β * g ^ 3)

/-- Definition unfolding lemma for `pullbackPolyGTilde`. -/
lemma pullbackPolyGTilde_def (β k g φ : ℝ) :
    pullbackPolyGTilde β k g φ = 5 * β * φ ^ 3 - 12 * β * g * φ ^ 2 -
      3 * (k - 3 * β * g ^ 2) * φ + 2 * (k * g - β * g ^ 3) := by rfl

/-- Cubic coefficient polynomial $H(\phi)$ appearing in the center-manifold quadratic coefficient
at a degenerate equilibrium:
$H(\phi) = 10b\phi^3 - 18bg\phi^2 + (9bg^2 + 3k)\phi - bg^3 - kg$. -/
def pullbackPolyH (b k g φ : ℝ) : ℝ :=
  10 * b * φ ^ 3 - 18 * b * g * φ ^ 2 + (9 * b * g ^ 2 + 3 * k) * φ - b * g ^ 3 - k * g

/-- Definition unfolding lemma for `pullbackPolyH`. -/
lemma pullbackPolyH_def (b k g φ : ℝ) :
    pullbackPolyH b k g φ = 10 * b * φ ^ 3 - 18 * b * g * φ ^ 2 +
      (9 * b * g ^ 2 + 3 * k) * φ - b * g ^ 3 - k * g := by rfl

/-- Relating the soft-spring cubic $\tilde{G}(\beta, k, g, \phi)$ to $-G(-\beta, k, g, \phi)$. -/
@[simp] lemma pullbackPolyGTilde_eq_neg_pullbackPolyG (β k g φ : ℝ) :
    pullbackPolyGTilde β k g φ = -pullbackPolyG (-β) k g φ := by
  rw [pullbackPolyGTilde_def, pullbackPolyG_def]; ring

/-- Factored form of $F(\phi)$ about $\phi = 0$ and $\phi = g$. -/
lemma pullbackPolyF_eq_factor (b k g ε₀ S V φ : ℝ) :
    pullbackPolyF b k g ε₀ S V φ =
      φ ^ 2 * (φ - g) * (k + b * (φ - g) ^ 2) + (1 / 2) * ε₀ * S * V ^ 2 := by
  rw [pullbackPolyF_def]; ring

@[simp] lemma pullbackPolyF_zero (b k g ε₀ S V : ℝ) :
    pullbackPolyF b k g ε₀ S V 0 = (1 / 2) * ε₀ * S * V ^ 2 := by
  rw [pullbackPolyF_eq_factor]; ring

@[simp] lemma pullbackPolyF_self (b k g ε₀ S V : ℝ) :
    pullbackPolyF b k g ε₀ S V g = (1 / 2) * ε₀ * S * V ^ 2 := by
  rw [pullbackPolyF_eq_factor]; ring

/-- Evaluation of $F(\phi)$ for $b = 0$ at $\phi = 2g/3$. -/
lemma pullbackPolyF_two_thirds_linear (k g ε₀ S V : ℝ) :
    pullbackPolyF 0 k g ε₀ S V (2 * g / 3) = (1 / 2) * ε₀ * S * V ^ 2 - (4 / 27) * k * g ^ 3 := by
  rw [pullbackPolyF_def]; ring

/-- Exact shift identity for $F(\phi)$ when $b = 0$ around $\phi = 2g/3$. -/
lemma pullbackPolyF_linear_eq_add_sq (k g ε₀ S V φ : ℝ) :
    pullbackPolyF 0 k g ε₀ S V φ =
      pullbackPolyF 0 k g ε₀ S V (2 * g / 3) + k * (φ - 2 * g / 3) ^ 2 * (φ + g / 3) := by
  simp only [pullbackPolyF_def]; ring

/-- Factored form of $G(\phi)$ around $\phi = g$ and $\phi = 2g/3$. -/
lemma pullbackPolyG_eq_factor (b k g φ : ℝ) :
    pullbackPolyG b k g φ = b * (φ - g) ^ 2 * (5 * φ - 2 * g) + k * (3 * φ - 2 * g) := by
  rw [pullbackPolyG_def]; ring

/-- Factored form of $\tilde{G}(\phi)$ around $\phi = g$ and $\phi = 2g/3$. -/
lemma pullbackPolyGTilde_eq_factor (β k g φ : ℝ) :
    pullbackPolyGTilde β k g φ = β * (φ - g) ^ 2 * (5 * φ - 2 * g) - k * (3 * φ - 2 * g) := by
  rw [pullbackPolyGTilde_def]; ring

@[simp] lemma pullbackPolyG_zero (b k g : ℝ) :
    pullbackPolyG b k g 0 = -2 * (k * g + b * g ^ 3) := by rw [pullbackPolyG_def]; ring

lemma pullbackPolyG_two_thirds (b k g : ℝ) :
    pullbackPolyG b k g (2 * g / 3) = 4 * b * g ^ 3 / 27 := by rw [pullbackPolyG_def]; ring

lemma pullbackPolyG_four_fifths (b k g : ℝ) :
    pullbackPolyG b k g (4 * g / 5) = 2 * b * g ^ 3 / 25 + 2 * k * g / 5 := by
  rw [pullbackPolyG_def]; ring

lemma pullbackPolyG_two_fifths (b k g : ℝ) :
    pullbackPolyG b k g (2 * g / 5) = -(4 / 5) * k * g := by rw [pullbackPolyG_eq_factor]; ring

lemma pullbackPolyG_ten_twenty_sevenths (b k g : ℝ) :
    pullbackPolyG b k g (10 * g / 27) = -(1156 / 19683) * b * g ^ 3 - (8 / 9) * k * g := by
  rw [pullbackPolyG_def]; ring

@[simp] lemma pullbackPolyG_self (b k g : ℝ) :
    pullbackPolyG b k g g = k * g := by rw [pullbackPolyG_def]; ring

lemma pullbackPolyGTilde_zero (β k g : ℝ) :
    pullbackPolyGTilde β k g 0 = 2 * (k * g - β * g ^ 3) := by rw [pullbackPolyGTilde_def]; ring

lemma pullbackPolyGTilde_two_thirds (β k g : ℝ) :
    pullbackPolyGTilde β k g (2 * g / 3) = 4 * β * g ^ 3 / 27 := by
  rw [pullbackPolyGTilde_def]; ring

lemma pullbackPolyGTilde_self (β k g : ℝ) :
    pullbackPolyGTilde β k g g = -k * g := by rw [pullbackPolyGTilde_def]; ring

/-- Derivative of $F(\phi)$ with respect to $\phi$ is $\phi G(\phi)$. -/
lemma hasDerivAt_pullbackPolyF (b k g ε₀ S V φ : ℝ) :
    HasDerivAt (fun x ↦ pullbackPolyF b k g ε₀ S V x) (φ * pullbackPolyG b k g φ) φ := by
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 φ := hasDerivAt_id φ
  have h := ((((hid.pow 5).const_mul b).sub ((hid.pow 4).const_mul (3 * b * g))).add
    ((hid.pow 3).const_mul (k + 3 * b * g ^ 2))).sub
    ((hid.pow 2).const_mul (k * g + b * g ^ 3)) |>.add
    (hasDerivAt_const φ ((1 / 2) * ε₀ * S * V ^ 2))
  refine h.congr_of_eventuallyEq (.of_forall fun x ↦ ?_) |>.congr_deriv ?_
  · simp [pullbackPolyF_def]
  · rw [pullbackPolyG_def]; ring

/-- Derivative of $G(\phi)$ with respect to $\phi$. -/
lemma hasDerivAt_pullbackPolyG (b k g φ : ℝ) :
    HasDerivAt (fun x ↦ pullbackPolyG b k g x)
      (15 * b * φ ^ 2 - 24 * b * g * φ + 3 * (k + 3 * b * g ^ 2)) φ := by
  have hid : HasDerivAt (fun x : ℝ ↦ x) 1 φ := hasDerivAt_id φ
  have h := (((hid.pow 3).const_mul (5 * b)).sub ((hid.pow 2).const_mul (12 * b * g))).add
    (hid.const_mul (3 * (k + 3 * b * g ^ 2))) |>.sub
    (hasDerivAt_const φ (2 * (k * g + b * g ^ 3)))
  refine h.congr_of_eventuallyEq (.of_forall fun x ↦ ?_) |>.congr_deriv ?_
  · simp [pullbackPolyG_def]
  · ring

/-- Derivative of $\tilde{G}(\phi)$ with respect to $\phi$. -/
lemma hasDerivAt_pullbackPolyGTilde (β k g φ : ℝ) :
    HasDerivAt (fun x ↦ pullbackPolyGTilde β k g x)
      (15 * β * φ ^ 2 - 24 * β * g * φ - 3 * (k - 3 * β * g ^ 2)) φ := by
  have h := (hasDerivAt_pullbackPolyG (-β) k g φ).neg
  refine h.congr_of_eventuallyEq (.of_forall fun x ↦ ?_) |>.congr_deriv ?_
  · simp [pullbackPolyGTilde_eq_neg_pullbackPolyG]
  · ring

/-- Exact elimination of $k$ relating $(3\phi - 2g)H(\phi)$ and $G(\phi)$. -/
lemma pullbackPolyH_mul_sub (b k g φ : ℝ) :
    (3 * φ - 2 * g) * pullbackPolyH b k g φ =
      (3 * φ - g) * pullbackPolyG b k g φ +
        3 * b * φ * (φ - g) * (5 * φ ^ 2 - 6 * g * φ + 2 * g ^ 2) := by
  rw [pullbackPolyH_def, pullbackPolyG_def]; ring

/-- When $G(\phi) = 0$, $(3\phi - 2g)H(\phi)$ simplifies to a product with positive quadratic
factor $5\phi^2 - 6g\phi + 2g^2 = (\phi - g)^2 + (2\phi - g)^2$. -/
lemma pullbackPolyH_mul_sub_of_pullbackPolyG_eq_zero {b k g φ : ℝ}
    (hG : pullbackPolyG b k g φ = 0) :
    (3 * φ - 2 * g) * pullbackPolyH b k g φ =
      3 * b * φ * (φ - g) * (5 * φ ^ 2 - 6 * g * φ + 2 * g ^ 2) := by
  rw [pullbackPolyH_mul_sub, hG, mul_zero, zero_add]

/-- Polynomial identity connecting $\phi^2 H(\phi)$ with $F(\phi)$ and $G(\phi)$. -/
lemma pullbackPolyH_eq_sp6_identity (b k g ε₀ S V φ : ℝ) :
    φ ^ 2 * pullbackPolyH b k g φ + 3 * pullbackPolyF b k g ε₀ S V φ -
        2 * φ ^ 2 * pullbackPolyG b k g φ =
      3 * b * φ ^ 5 - 3 * b * g * φ ^ 4 + (3 / 2) * ε₀ * S * V ^ 2 := by
  rw [pullbackPolyH_def, pullbackPolyF_def, pullbackPolyG_def]; ring

/-- Normal-form coefficient identity at a critical equilibrium $F(\phi) = G(\phi) = 0$. -/
lemma pullbackPolyH_eq_sp6 {b k g ε₀ S V φ : ℝ}
    (hF : pullbackPolyF b k g ε₀ S V φ = 0) (hG : pullbackPolyG b k g φ = 0) :
    φ ^ 2 * pullbackPolyH b k g φ =
      3 * b * φ ^ 5 - 3 * b * g * φ ^ 4 + (3 / 2) * ε₀ * S * V ^ 2 := by
  have h := pullbackPolyH_eq_sp6_identity b k g ε₀ S V φ
  rw [hF, hG] at h; linarith

/-- Identity $2H(\phi) - \phi G'(\phi) = G(\phi)$, so $F''(\phi) = 2H(\phi)$. -/
lemma two_mul_pullbackPolyH_sub (b k g φ : ℝ) :
    2 * pullbackPolyH b k g φ -
        φ * (15 * b * φ ^ 2 - 24 * b * g * φ + 3 * (k + 3 * b * g ^ 2)) =
      pullbackPolyG b k g φ := by
  rw [pullbackPolyH_def, pullbackPolyG_def]; ring

/-! ### 2. Desingularized Jacobian matrix and spectral stability criteria -/

/-- Jacobian matrix of the desingularized MEMS planar vector field at $(\phi, 0)$:
$\begin{pmatrix} 0 & \phi^2 \\ -\phi G(\phi)/m & -c\phi^2/m \end{pmatrix}$. -/
noncomputable def desingJacobian (m c k b g φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => φ ^ 2
    | 1, 0 => -φ * pullbackPolyG b k g φ / m
    | 1, 1 => -c * φ ^ 2 / m

lemma desingJacobian_def (m c k b g φ : ℝ) :
    desingJacobian m c k b g φ = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 0
      | 0, 1 => φ ^ 2
      | 1, 0 => -φ * pullbackPolyG b k g φ / m
      | 1, 1 => -c * φ ^ 2 / m := by rfl

@[simp] lemma desingJacobian_00 (m c k b g φ : ℝ) : desingJacobian m c k b g φ 0 0 = 0 := by rfl
@[simp] lemma desingJacobian_01 (m c k b g φ : ℝ) : desingJacobian m c k b g φ 0 1 = φ ^ 2 := by rfl
@[simp] lemma desingJacobian_10 (m c k b g φ : ℝ) :
    desingJacobian m c k b g φ 1 0 = -φ * pullbackPolyG b k g φ / m := by rfl
@[simp] lemma desingJacobian_11 (m c k b g φ : ℝ) :
    desingJacobian m c k b g φ 1 1 = -c * φ ^ 2 / m := by rfl

/-- Trace of `desingJacobian` at $(\phi, 0)$. -/
@[simp] lemma trace_desingJacobian (m c k b g φ : ℝ) :
    (desingJacobian m c k b g φ).trace = -c * φ ^ 2 / m := by rw [Matrix.trace_fin_two]; simp

/-- Determinant of `desingJacobian` at $(\phi, 0)$. -/
@[simp] lemma det_desingJacobian (m c k b g φ : ℝ) :
    (desingJacobian m c k b g φ).det = φ ^ 3 * pullbackPolyG b k g φ / m := by
  rw [Matrix.det_fin_two]
  simp only [desingJacobian_00, desingJacobian_01, desingJacobian_10, desingJacobian_11]; ring

/-- Characteristic polynomial of `desingJacobian` at $(\phi, 0)$. -/
lemma charpoly_desingJacobian (m c k b g φ : ℝ) :
    (desingJacobian m c k b g φ).charpoly =
      Polynomial.X ^ 2 + Polynomial.C (c * φ ^ 2 / m) * Polynomial.X +
        Polynomial.C (φ ^ 3 * pullbackPolyG b k g φ / m) := by
  rw [Matrix.charpoly_fin_two, trace_desingJacobian, det_desingJacobian,
    sub_eq_add_neg, ← neg_mul, ← Polynomial.C_neg, show -(-c * φ ^ 2 / m) = c * φ ^ 2 / m by ring]

/-- Continuous linear map on `Fin 2 → ℝ` representing `desingJacobian m c k b g φ`. -/
noncomputable def desingJacobianCLM (m c k b g φ : ℝ) : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi
    ![φ ^ 2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1,
      (-φ * pullbackPolyG b k g φ / m) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
      (-c * φ ^ 2 / m) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1]

lemma desingJacobianCLM_def (m c k b g φ : ℝ) :
    desingJacobianCLM m c k b g φ = ContinuousLinearMap.pi
      ![φ ^ 2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1,
        (-φ * pullbackPolyG b k g φ / m) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        (-c * φ ^ 2 / m) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1] := by rfl

/-- Action of `desingJacobian` on a column vector via `Matrix.mulVec`. -/
lemma desingJacobian_mulVec_eq (m c k b g φ : ℝ) (v : Fin 2 → ℝ) :
    Matrix.mulVec (desingJacobian m c k b g φ) v =
      ![φ ^ 2 * v 1, (-φ * pullbackPolyG b k g φ / m) * v 0 + (-c * φ ^ 2 / m) * v 1] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp] lemma desingJacobianCLM_apply (m c k b g φ : ℝ) (v : Fin 2 → ℝ) :
    desingJacobianCLM m c k b g φ v = Matrix.mulVec (desingJacobian m c k b g φ) v := by
  rw [desingJacobian_mulVec_eq]; ext i; fin_cases i <;> simp [desingJacobianCLM, smul_eq_mul]

/-- The matrix `desingJacobian m c k b g φ` gives the Fréchet derivative of the desingularized
MEMS vector field at $(\phi, 0)$. -/
theorem hasFDerivAt_desingVecField_at_equil (m c k b g ε₀ S V φ : ℝ) :
    HasFDerivAt
      (fun v : Fin 2 → ℝ ↦
        ![v 0 ^ 2 * v 1, -(c / m) * v 0 ^ 2 * v 1 - pullbackPolyF b k g ε₀ S V (v 0) / m])
      (desingJacobianCLM m c k b g φ) ![φ, 0] := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have h0 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 0) p0 ![φ, 0] := hasFDerivAt_apply 0 ![φ, 0]
  have h1 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 1) p1 ![φ, 0] := hasFDerivAt_apply 1 ![φ, 0]
  have hsq : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 0 ^ 2) ((2 * φ) • p0) ![φ, 0] := by
    refine ((hasDerivAt_pow 2 φ).comp_hasFDerivAt ![φ, 0] h0).congr_fderiv ?_
    ext v; simp [smul_eq_mul]
  have hcomp0 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 0 ^ 2 * v 1) (φ ^ 2 • p1) ![φ, 0] := by
    refine (hsq.fun_mul h1).congr_fderiv ?_; ext v; simp [smul_eq_mul]
  have hF : HasFDerivAt (fun v : Fin 2 → ℝ ↦ pullbackPolyF b k g ε₀ S V (v 0) / m)
      ((φ * pullbackPolyG b k g φ / m) • p0) ![φ, 0] := by
    have hc := (hasDerivAt_pullbackPolyF b k g ε₀ S V φ).comp_hasFDerivAt ![φ, 0] h0
    refine ((hc.const_smul m⁻¹).congr_of_eventuallyEq (.of_forall fun v ↦ ?_)).congr_fderiv ?_
    · simp [div_eq_mul_inv, mul_comm]
    · ext v; simp [smul_eq_mul]; ring
  have hcomp1 : HasFDerivAt
      (fun v : Fin 2 → ℝ ↦ -(c / m) * v 0 ^ 2 * v 1 - pullbackPolyF b k g ε₀ S V (v 0) / m)
      ((-φ * pullbackPolyG b k g φ / m) • p0 + (-c * φ ^ 2 / m) • p1) ![φ, 0] := by
    have hsub := (hcomp0.const_smul (-(c / m))).fun_sub hF
    refine (hsub.congr_of_eventuallyEq (.of_forall fun v ↦ ?_)).congr_fderiv ?_
    · simp only [Pi.smul_apply, smul_eq_mul]; ring
    · ext v; simp [smul_eq_mul]; ring
  rw [desingJacobianCLM_def]
  refine hasFDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i <;> [simpa [p0, p1] using hcomp0; simpa [p0, p1] using hcomp1]

private lemma smul_vec_two (r a b : ℝ) : r • ![a, b] = ![r * a, r * b] := by
  ext i; fin_cases i <;> simp [smul_eq_mul]

/-- At a root of $G(\phi) = 0$, the characteristic polynomial factors as
$X (X + c\phi^2/m)$. -/
lemma charpoly_desingJacobian_of_G_eq_zero {m c k b g φ : ℝ}
    (hG : pullbackPolyG b k g φ = 0) :
    (desingJacobian m c k b g φ).charpoly =
      Polynomial.X * (Polynomial.X + Polynomial.C (c * φ ^ 2 / m)) := by
  rw [charpoly_desingJacobian, hG]; simp [pow_two]; ring

/-- Eigenvalues of `desingJacobian` at a critical point $G(\phi) = 0$ are $0$ and $-c\phi^2/m$. -/
theorem spectrum_desingJacobian_of_G_eq_zero {m c k b g φ μ : ℝ}
    (hG : pullbackPolyG b k g φ = 0) :
    μ ∈ spectrum ℝ (desingJacobian m c k b g φ) ↔ μ = 0 ∨ μ = -c * φ ^ 2 / m := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot,
    charpoly_desingJacobian_of_G_eq_zero hG]
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_C,
    mul_eq_zero]
  exact ⟨fun h ↦ h.elim Or.inl fun h1 ↦ Or.inr (by rw [eq_neg_of_add_eq_zero_left h1]; ring),
    fun h ↦ h.elim (fun h1 ↦ Or.inl h1) fun h1 ↦ Or.inr (by rw [h1]; ring)⟩

/-- First eigenvector $(1, 0)^T$ for eigenvalue $0$ at a critical point $G(\phi) = 0$. -/
lemma desingJacobian_mulVec_crit_eigenvector_zero {m c k b g φ : ℝ}
    (hG : pullbackPolyG b k g φ = 0) :
    Matrix.mulVec (desingJacobian m c k b g φ) ![1, 0] = (0 : ℝ) • ![1, 0] := by
  rw [desingJacobian_mulVec_eq, hG, smul_vec_two]
  refine congrArg₂ Matrix.vecCons (by simp) (congrArg₂ Matrix.vecCons (by simp) rfl)

/-- Second eigenvector $(1, -c/m)^T$ for eigenvalue $-c\phi^2/m$ at $G(\phi) = 0$. -/
lemma desingJacobian_mulVec_crit_eigenvector_neg {m c k b g φ : ℝ}
    (hm : m ≠ 0) (hG : pullbackPolyG b k g φ = 0) :
    Matrix.mulVec (desingJacobian m c k b g φ) ![1, -c / m] =
      (-c * φ ^ 2 / m) • ![1, -c / m] := by
  rw [desingJacobian_mulVec_eq, hG, smul_vec_two]
  refine congrArg₂ Matrix.vecCons ?_ (congrArg₂ Matrix.vecCons ?_ rfl) <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> [ring; (field_simp; ring)]

/-- Explicit second eigenvector $(4g^2/9, -4cg^2/(9m))^T$ for $b = 0$ at $\phi = 2g/3$. -/
lemma desingJacobian_linear_crit_mulVec_neg {m c k g : ℝ} (hm : m ≠ 0) :
    Matrix.mulVec (desingJacobian m c k 0 g (2 * g / 3))
        ![4 * g ^ 2 / 9, -4 * c * g ^ 2 / (9 * m)] =
      (-4 * c * g ^ 2 / (9 * m)) • ![4 * g ^ 2 / 9, -4 * c * g ^ 2 / (9 * m)] := by
  have hG : pullbackPolyG 0 k g (2 * g / 3) = 0 := by rw [pullbackPolyG_two_thirds]; ring
  rw [desingJacobian_mulVec_eq, hG, smul_vec_two]
  refine congrArg₂ Matrix.vecCons ?_ (congrArg₂ Matrix.vecCons ?_ rfl) <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> [ring; (field_simp; ring)]

private lemma charpoly_complex_isRoot_iff (m c k b g φ : ℝ) (z : ℂ) :
    Polynomial.IsRoot
        ((desingJacobian m c k b g φ).map Complex.ofRealHom).charpoly z ↔
      z ^ 2 + ((c * φ ^ 2 / m : ℝ) : ℂ) * z +
        ((φ ^ 3 * pullbackPolyG b k g φ / m : ℝ) : ℂ) = 0 := by
  rw [Matrix.charpoly_map, charpoly_desingJacobian, Polynomial.IsRoot]; simp

private lemma charpoly_real_isRoot_iff (m c k b g φ μ : ℝ) :
    Polynomial.IsRoot (desingJacobian m c k b g φ).charpoly μ ↔
      μ ^ 2 + (c * φ ^ 2 / m) * μ + (φ ^ 3 * pullbackPolyG b k g φ / m) = 0 := by
  rw [charpoly_desingJacobian, Polynomial.IsRoot]; simp

/-- Negative determinant criterion: when $G(\phi) < 0$ (and $m, \phi > 0$), `desingJacobian`
has one strictly negative real eigenvalue and one strictly positive real eigenvalue (saddle),
and no other complex eigenvalues. -/
theorem desingJacobian_saddle_spectrum {m c k b g φ : ℝ}
    (hm : 0 < m) (hφ : 0 < φ) (hG : pullbackPolyG b k g φ < 0) :
    ∃ μ₁ μ₂ : ℝ, μ₁ < 0 ∧ 0 < μ₂ ∧
      μ₁ ∈ spectrum ℝ (desingJacobian m c k b g φ) ∧
      μ₂ ∈ spectrum ℝ (desingJacobian m c k b g φ) ∧
      ∀ z : ℂ, z ∈ spectrum ℂ ((desingJacobian m c k b g φ).map Complex.ofRealHom) →
        z = (μ₁ : ℂ) ∨ z = (μ₂ : ℂ) := by
  set T : ℝ := c * φ ^ 2 / m
  set D : ℝ := φ ^ 3 * pullbackPolyG b k g φ / m
  have hD : D < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos hφ 3) hG) hm
  set Δ : ℝ := T ^ 2 - 4 * D
  have hΔ : T ^ 2 < Δ := by linarith
  set s : ℝ := Real.sqrt Δ
  have hs2 : s ^ 2 = Δ := Real.sq_sqrt (lt_of_le_of_lt (sq_nonneg T) hΔ).le
  have hs_gt_abs : |T| < s := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg T) hΔ
  have hs_gt_T : T < s := lt_of_le_of_lt (le_abs_self T) hs_gt_abs
  have hs_gt_negT : -T < s := lt_of_le_of_lt (neg_le_abs T) hs_gt_abs
  refine ⟨(-T - s) / 2, (-T + s) / 2, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_real_isRoot_iff,
      show ((-T - s) / 2) ^ 2 + T * ((-T - s) / 2) + D = (s ^ 2 - Δ) / 4 by dsimp [Δ]; ring,
      hs2, sub_self, zero_div]
  · rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_real_isRoot_iff,
      show ((-T + s) / 2) ^ 2 + T * ((-T + s) / 2) + D = (s ^ 2 - Δ) / 4 by dsimp [Δ]; ring,
      hs2, sub_self, zero_div]
  · intro z hz
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_complex_isRoot_iff] at hz
    have hfac :
        (z - (((-T - s) / 2 : ℝ) : ℂ)) * (z - (((-T + s) / 2 : ℝ) : ℂ)) =
          z ^ 2 + (T : ℂ) * z + (D : ℂ) := by
      have hs2C : (s : ℂ) ^ 2 = (T : ℂ) ^ 2 - 4 * (D : ℂ) := by
        exact_mod_cast (by linarith [hs2] : s ^ 2 = T ^ 2 - 4 * D)
      calc
        (z - (((-T - s) / 2 : ℝ) : ℂ)) * (z - (((-T + s) / 2 : ℝ) : ℂ))
          = z ^ 2 + (T : ℂ) * z + (((T : ℂ) ^ 2 - (s : ℂ) ^ 2) / 4) := by push_cast; ring
        _ = z ^ 2 + (T : ℂ) * z + (D : ℂ) := by rw [hs2C]; ring_nf
    rw [← hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hz; exact hz

/-- Trace/determinant stability criterion: when $G(\phi) > 0$ (and $m, c, \phi > 0$),
every complex eigenvalue of `desingJacobian` has strictly negative real part. -/
theorem desingJacobian_stable_spectrum {m c k b g φ : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hφ : 0 < φ) (hG : 0 < pullbackPolyG b k g φ) :
    ∀ z : ℂ, z ∈ spectrum ℂ ((desingJacobian m c k b g φ).map Complex.ofRealHom) → z.re < 0 := by
  intro z hz
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_complex_isRoot_iff] at hz
  set T : ℝ := c * φ ^ 2 / m
  set D : ℝ := φ ^ 3 * pullbackPolyG b k g φ / m
  have hT : 0 < T := div_pos (mul_pos hc (sq_pos_of_pos hφ)) hm
  have hD : 0 < D := div_pos (mul_pos (pow_pos hφ 3) hG) hm
  have hre : z.re ^ 2 - z.im ^ 2 + T * z.re + D = 0 := by
    have h0 := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, zero_mul, sub_zero, sq] at h0; linarith
  have him : (2 * z.re + T) * z.im = 0 := by
    have h0 := congrArg Complex.im hz
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im, zero_mul, add_zero, sq] at h0; linarith
  rcases mul_eq_zero.mp him with h2 | hy
  · linarith
  · have hre0 : z.re ^ 2 + T * z.re + D = 0 := by rw [hy] at hre; linarith
    by_contra hge; push Not at hge
    have : 0 < z.re ^ 2 + T * z.re + D := by nlinarith
    linarith

/-- Real-eigenvalue corollary of `desingJacobian_stable_spectrum`. -/
theorem desingJacobian_stable_real_spectrum {m c k b g φ : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hφ : 0 < φ) (hG : 0 < pullbackPolyG b k g φ) :
    ∀ μ : ℝ, μ ∈ spectrum ℝ (desingJacobian m c k b g φ) → μ < 0 := by
  intro μ hμ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_real_isRoot_iff] at hμ
  have hC : (μ : ℂ) ∈ spectrum ℂ ((desingJacobian m c k b g φ).map Complex.ofRealHom) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_complex_isRoot_iff]
    exact_mod_cast hμ
  simpa using desingJacobian_stable_spectrum hm hc hφ hG (μ : ℂ) hC

/-! ### 3. Private calculus & profile helpers -/

private lemma strictMonoOn_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ Set.Ioo a b, 0 < f' x) :
    StrictMonoOn f (Set.Icc a b) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b)
    (continuous_iff_continuousAt.mpr fun x ↦ (hf x).continuousAt).continuousOn
    (fun x _ ↦ (hf x).hasDerivWithinAt) fun x hx ↦ by rw [interior_Icc] at hx; exact hpos x hx

private lemma strictAntiOn_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hneg : ∀ x ∈ Set.Ioo a b, f' x < 0) :
    StrictAntiOn f (Set.Icc a b) :=
  strictAntiOn_of_deriv_neg (convex_Icc a b)
    (continuous_iff_continuousAt.mpr fun x ↦ (hf x).continuousAt).continuousOn
    fun x hx ↦ by rw [interior_Icc] at hx; rw [(hf x).deriv]; exact hneg x hx

private lemma existsUnique_root_of_strictMonoOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Set.Icc a b)) (hm : StrictMonoOn f (Set.Icc a b))
    (ha : f a < 0) (hb : 0 < f b) : ∃! r ∈ Set.Ioo a b, f r = 0 := by
  obtain ⟨r, hr_icc, hr_eq⟩ := intermediate_value_Icc hab hc ⟨ha.le, hb.le⟩
  refine ⟨r, ⟨⟨lt_of_le_of_ne hr_icc.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hr_icc.2 (by rintro rfl; linarith)⟩, hr_eq⟩, fun y ⟨hy_ioo, hy_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy y r with hlt | rfl | hgt
  · linarith [hm ⟨hy_ioo.1.le, hy_ioo.2.le⟩ hr_icc hlt]
  · rfl
  · linarith [hm hr_icc ⟨hy_ioo.1.le, hy_ioo.2.le⟩ hgt]

private lemma existsUnique_root_of_strictAntiOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Set.Icc a b)) (hm : StrictAntiOn f (Set.Icc a b))
    (ha : 0 < f a) (hb : f b < 0) : ∃! r ∈ Set.Ioo a b, f r = 0 := by
  obtain ⟨r, hr, huniq⟩ := existsUnique_root_of_strictMonoOn hab hc.neg
    (fun x hx y hy hxy ↦ neg_lt_neg (hm hx hy hxy)) (neg_lt_zero.mpr ha) (neg_pos.mpr hb)
  exact ⟨r, ⟨hr.1, neg_eq_zero.mp hr.2⟩, fun y hy ↦ huniq y ⟨hy.1, neg_eq_zero.mpr hy.2⟩⟩

private lemma neg_pos_of_unique_root_Ioo {f : ℝ → ℝ} {a b r : ℝ}
    (hc : ContinuousOn f (Set.Icc a b)) (hr : r ∈ Set.Ioo a b)
    (huniq : ∀ x ∈ Set.Ioo a b, f x = 0 → x = r) (ha : f a < 0) (hb : 0 < f b) :
    (∀ x ∈ Set.Ico a r, f x < 0) ∧ (∀ x ∈ Set.Ioc r b, 0 < f x) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · by_contra hge; push Not at hge
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hx.1
      (hc.mono (Set.Icc_subset_Icc_right (hx.2.le.trans hr.2.le))) ⟨ha.le, hge⟩
    linarith [hy.2, hx.2, huniq y ⟨lt_of_le_of_ne hy.1 (by rintro rfl; linarith),
      hy.2.trans_lt (hx.2.trans hr.2)⟩ hy0]
  · by_contra hle; push Not at hle
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hx.2
      (hc.mono (Set.Icc_subset_Icc_left (hr.1.le.trans hx.1.le))) ⟨hle, hb.le⟩
    linarith [hy.1, hx.1, huniq y ⟨(hr.1.trans hx.1).trans_le hy.1,
      lt_of_le_of_ne hy.2 (by rintro rfl; linarith)⟩ hy0]

private lemma eq_zero_iff_of_Ioo_unique {f : ℝ → ℝ} {a b r : ℝ} (hr : r ∈ Set.Ioo a b)
    (hr0 : f r = 0) (huniq : ∀ x ∈ Set.Ioo a b, f x = 0 → x = r) (ha : f a ≠ 0) (hb : f b ≠ 0) :
    ∀ x ∈ Set.Icc a b, f x = 0 ↔ x = r := fun x hx ↦
  ⟨fun hx0 ↦ huniq x ⟨lt_of_le_of_ne hx.1 (by rintro rfl; exact ha hx0),
    lt_of_le_of_ne hx.2 (by rintro rfl; exact hb hx0)⟩ hx0, by rintro rfl; exact hr0⟩

private lemma no_roots_of_profile {f : ℝ → ℝ} {p₁ c g : ℝ}
    (hp₁ : p₁ ≤ c) (hcg : c ≤ g) (hleft : ∀ φ ∈ Set.Icc 0 p₁, 0 < f φ)
    (hanti : StrictAntiOn f (Set.Icc p₁ c)) (hmono : StrictMonoOn f (Set.Icc c g))
    (hc_pos : 0 < f c) : ∀ φ ∈ Set.Icc 0 g, 0 < f φ := fun φ hφ ↦ by
  rcases le_or_gt φ p₁ with h1 | h1
  · exact hleft φ ⟨hφ.1, h1⟩
  · rcases le_or_gt φ c with h2 | h2
    · linarith [hanti.antitoneOn ⟨h1.le, h2⟩ ⟨hp₁, le_rfl⟩ h2]
    · linarith [hmono.monotoneOn ⟨le_rfl, hcg⟩ ⟨h2.le, hφ.2⟩ h2.le]

private lemma unique_root_of_profile {f : ℝ → ℝ} {p₁ c g : ℝ}
    (hp₁ : p₁ < c) (hc_ioo : c ∈ Set.Ioo 0 g) (hleft : ∀ φ ∈ Set.Icc 0 p₁, 0 < f φ)
    (hanti : StrictAntiOn f (Set.Icc p₁ c)) (hmono : StrictMonoOn f (Set.Icc c g))
    (hc0 : f c = 0) :
    (∃! φ ∈ Set.Ioo 0 g, f φ = 0) ∧ (∀ φ ∈ Set.Icc 0 g, f φ = 0 ↔ φ = c) := by
  have hiff : ∀ φ ∈ Set.Icc 0 g, f φ = 0 ↔ φ = c := fun φ hφ ↦
    ⟨fun h0 ↦ by
      rcases le_or_gt φ p₁ with h1 | h1
      · linarith [hleft φ ⟨hφ.1, h1⟩]
      · rcases lt_trichotomy φ c with hlt | rfl | hgt
        · linarith [hanti ⟨h1.le, hlt.le⟩ ⟨hp₁.le, le_rfl⟩ hlt]
        · rfl
        · linarith [hmono ⟨le_rfl, hc_ioo.2.le⟩ ⟨hgt.le, hφ.2⟩ hgt], by rintro rfl; exact hc0⟩
  exact ⟨⟨c, ⟨hc_ioo, hc0⟩, fun φ ⟨hφ, h0⟩ ↦ (hiff φ ⟨hφ.1.le, hφ.2.le⟩).mp h0⟩, hiff⟩

private lemma two_roots_of_profile {f : ℝ → ℝ} {p₁ c g : ℝ}
    (hp₁0 : 0 ≤ p₁) (hp₁ : p₁ < c) (hcg : c < g) (hc_cont : Continuous f)
    (hleft : ∀ φ ∈ Set.Icc 0 p₁, 0 < f φ)
    (hanti : StrictAntiOn f (Set.Icc p₁ c)) (hmono : StrictMonoOn f (Set.Icc c g))
    (hfc : f c < 0) (hfg : 0 < f g) :
    ∃ φ₁ φ₂ : ℝ, φ₁ ∈ Set.Ioo 0 c ∧ φ₂ ∈ Set.Ioo c g ∧ f φ₁ = 0 ∧ f φ₂ = 0 ∧
      (∀ φ ∈ Set.Icc 0 c, f φ = 0 ↔ φ = φ₁) ∧
      (∀ φ ∈ Set.Icc c g, f φ = 0 ↔ φ = φ₂) := by
  obtain ⟨φ₁, ⟨hφ₁_mem, hφ₁_eq⟩, hφ₁_uniq⟩ := existsUnique_root_of_strictAntiOn hp₁.le
    hc_cont.continuousOn hanti (hleft p₁ ⟨hp₁0, le_rfl⟩) hfc
  obtain ⟨φ₂, ⟨hφ₂_mem, hφ₂_eq⟩, hφ₂_uniq⟩ := existsUnique_root_of_strictMonoOn hcg.le
    hc_cont.continuousOn hmono hfc hfg
  refine ⟨φ₁, φ₂, ⟨hp₁0.trans_lt hφ₁_mem.1, hφ₁_mem.2⟩, hφ₂_mem, hφ₁_eq, hφ₂_eq, ?_, ?_⟩
  · intro φ hφ
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · rcases le_or_gt φ p₁ with h1 | h1
      · linarith [hleft φ ⟨hφ.1, h1⟩]
      · exact hφ₁_uniq φ ⟨⟨h1, lt_of_le_of_ne hφ.2 (by rintro rfl; linarith)⟩, h0⟩
    · rintro rfl; exact hφ₁_eq
  · exact eq_zero_iff_of_Ioo_unique hφ₂_mem hφ₂_eq (fun x hx hx0 ↦ hφ₂_uniq x ⟨hx, hx0⟩)
      hfc.ne hfg.ne'

private lemma signs_of_two_roots_profile {f : ℝ → ℝ} {p₁ c g φ₁ φ₂ : ℝ}
    (hp₁ : p₁ < φ₁) (hφ₁c : φ₁ < c) (hcφ₂ : c < φ₂) (hφ₂g : φ₂ < g)
    (hleft : ∀ φ ∈ Set.Icc 0 p₁, 0 < f φ)
    (hanti : StrictAntiOn f (Set.Icc p₁ c)) (hmono : StrictMonoOn f (Set.Icc c g))
    (hF₁ : f φ₁ = 0) (hF₂ : f φ₂ = 0) :
    (∀ φ ∈ Set.Ico 0 φ₁, 0 < f φ) ∧ (∀ φ ∈ Set.Ioo φ₁ φ₂, f φ < 0) ∧
      (∀ φ ∈ Set.Ioc φ₂ g, 0 < f φ) := by
  refine ⟨fun φ hφ ↦ ?_, fun φ hφ ↦ ?_, fun φ hφ ↦ ?_⟩
  · rcases le_or_gt φ p₁ with h1 | h1
    · exact hleft φ ⟨hφ.1, h1⟩
    · linarith [hanti ⟨h1.le, (hφ.2.trans hφ₁c).le⟩ ⟨hp₁.le, hφ₁c.le⟩ hφ.2]
  · rcases le_or_gt φ c with hle | hgt
    · linarith [hanti ⟨hp₁.le, hφ₁c.le⟩ ⟨(hp₁.trans hφ.1).le, hle⟩ hφ.1]
    · linarith [hmono ⟨hgt.le, (hφ.2.trans hφ₂g).le⟩ ⟨hcφ₂.le, hφ₂g.le⟩ hφ.2]
  · linarith [hmono ⟨hcφ₂.le, hφ₂g.le⟩ ⟨(hcφ₂.trans hφ.1).le, hφ.2⟩ hφ.1]

/-! ### 4. Subsection 3.1: Linear spring (`b = 0`) equilibria and stability -/

private lemma linearPolyF_anti_mono {k g ε₀ S V : ℝ} (hk : 0 < k) (hg : 0 < g) :
    StrictAntiOn (fun t ↦ pullbackPolyF 0 k g ε₀ S V t) (Set.Icc 0 (2 * g / 3)) ∧
      StrictMonoOn (fun t ↦ pullbackPolyF 0 k g ε₀ S V t) (Set.Icc (2 * g / 3) g) := by
  have hd : ∀ x, HasDerivAt (fun t ↦ pullbackPolyF 0 k g ε₀ S V t)
      (x * pullbackPolyG 0 k g x) x := fun x ↦ hasDerivAt_pullbackPolyF 0 k g ε₀ S V x
  refine ⟨strictAntiOn_Icc_of_hasDerivAt hd fun x hx ↦ ?_,
    strictMonoOn_Icc_of_hasDerivAt hd fun x hx ↦ ?_⟩
  · rw [pullbackPolyG_eq_factor]; simp only [zero_mul, zero_add]
    exact mul_neg_of_pos_of_neg hx.1 (mul_neg_of_pos_of_neg hk (by linarith [hx.2]))
  · rw [pullbackPolyG_eq_factor]; simp only [zero_mul, zero_add]
    exact mul_pos (by linarith [hx.1]) (mul_pos hk (by linarith [hx.1]))

/-- When $b = 0$ and $F(2g/3) > 0$, $F(\phi)$ has no roots in $[0, g]$. -/
theorem linearEquil_no_roots {k g ε₀ S V : ℝ} (hk : 0 < k) (hg : 0 < g)
    (hK : 0 < pullbackPolyF 0 k g ε₀ S V (2 * g / 3)) :
    ∀ φ ∈ Set.Icc 0 g, 0 < pullbackPolyF 0 k g ε₀ S V φ := by
  intro φ hφ
  rw [pullbackPolyF_linear_eq_add_sq]
  have h1 : 0 ≤ k * (φ - 2 * g / 3) ^ 2 * (φ + g / 3) := by
    have : 0 < φ + g / 3 := by linarith [hφ.1]
    positivity
  linarith

/-- When $b = 0$ and $F(2g/3) = 0$, $\phi = 2g/3$ is the unique root of $F(\phi) = 0$ in
$(0, g)$ (and on $[0, g]$). -/
theorem linearEquil_unique_root {k g ε₀ S V : ℝ} (hk : 0 < k) (hg : 0 < g)
    (hK : pullbackPolyF 0 k g ε₀ S V (2 * g / 3) = 0) :
    (∃! φ ∈ Set.Ioo 0 g, pullbackPolyF 0 k g ε₀ S V φ = 0) ∧
      2 * g / 3 ∈ Set.Ioo 0 g ∧
      (∀ φ ∈ Set.Icc 0 g, pullbackPolyF 0 k g ε₀ S V φ = 0 ↔ φ = 2 * g / 3) := by
  have hmem : 2 * g / 3 ∈ Set.Ioo 0 g := ⟨by linarith, by linarith⟩
  have hiff : ∀ φ ∈ Set.Icc 0 g, pullbackPolyF 0 k g ε₀ S V φ = 0 ↔ φ = 2 * g / 3 := by
    intro φ hφ
    rw [pullbackPolyF_linear_eq_add_sq, hK, zero_add]
    have hpos : 0 < φ + g / 3 := by linarith [hφ.1]
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h1 | h2
      · rcases mul_eq_zero.mp h1 with rfl | hsq
        · exact absurd rfl hk.ne'
        · linarith [sq_eq_zero_iff.mp hsq]
      · linarith
    · rintro rfl; ring
  exact ⟨⟨2 * g / 3, ⟨hmem, hK⟩, fun φ ⟨hφ, hF⟩ ↦ (hiff φ ⟨hφ.1.le, hφ.2.le⟩).mp hF⟩, hmem, hiff⟩

/-- When $b = 0$ and $F(2g/3) < 0$, $F(\phi) = 0$ has exactly two roots $\phi_1 \in (0, 2g/3)$
and $\phi_2 \in (2g/3, g)$. -/
theorem linearEquil_two_roots {k g ε₀ S V : ℝ}
    (hk : 0 < k) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hK : pullbackPolyF 0 k g ε₀ S V (2 * g / 3) < 0) :
    ∃ φ₁ φ₂ : ℝ, φ₁ ∈ Set.Ioo 0 (2 * g / 3) ∧ φ₂ ∈ Set.Ioo (2 * g / 3) g ∧
      pullbackPolyF 0 k g ε₀ S V φ₁ = 0 ∧ pullbackPolyF 0 k g ε₀ S V φ₂ = 0 ∧
      (∀ φ ∈ Set.Icc 0 (2 * g / 3), pullbackPolyF 0 k g ε₀ S V φ = 0 ↔ φ = φ₁) ∧
      (∀ φ ∈ Set.Icc (2 * g / 3) g, pullbackPolyF 0 k g ε₀ S V φ = 0 ↔ φ = φ₂) := by
  obtain ⟨hanti, hmono⟩ := linearPolyF_anti_mono (ε₀ := ε₀) (S := S) (V := V) (g := g) hk hg
  have hc : Continuous (fun t ↦ pullbackPolyF 0 k g ε₀ S V t) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_pullbackPolyF 0 k g ε₀ S V x).continuousAt
  exact two_roots_of_profile le_rfl (by linarith) (by linarith) hc
    (fun φ hφ ↦ by rw [le_antisymm hφ.2 hφ.1, pullbackPolyF_zero]; positivity)
    hanti hmono hK (by rw [pullbackPolyF_self]; positivity)

/-- Sign of $F(\phi)$ in the two-root linear-spring case. -/
theorem linearEquil_sign_of_two_roots {k g ε₀ S V φ₁ φ₂ : ℝ} (hk : 0 < k)
    (hφ₁ : φ₁ ∈ Set.Ioo 0 (2 * g / 3)) (hφ₂ : φ₂ ∈ Set.Ioo (2 * g / 3) g)
    (hF₁ : pullbackPolyF 0 k g ε₀ S V φ₁ = 0) (hF₂ : pullbackPolyF 0 k g ε₀ S V φ₂ = 0) :
    (∀ φ ∈ Set.Ico 0 φ₁, 0 < pullbackPolyF 0 k g ε₀ S V φ) ∧
      (∀ φ ∈ Set.Ioo φ₁ φ₂, pullbackPolyF 0 k g ε₀ S V φ < 0) ∧
      (∀ φ ∈ Set.Ioc φ₂ g, 0 < pullbackPolyF 0 k g ε₀ S V φ) := by
  have hg : 0 < g := by linarith [hφ₁.1, hφ₁.2]
  obtain ⟨hanti, hmono⟩ := linearPolyF_anti_mono (ε₀ := ε₀) (S := S) (V := V) (g := g) hk hg
  have hF0 : 0 < pullbackPolyF 0 k g ε₀ S V 0 := by
    have := hanti ⟨le_rfl, (hφ₁.1.trans hφ₁.2).le⟩ ⟨hφ₁.1.le, hφ₁.2.le⟩ hφ₁.1
    linarith
  exact signs_of_two_roots_profile hφ₁.1 hφ₁.2 hφ₂.1 hφ₂.2
    (fun φ hφ ↦ by rwa [le_antisymm hφ.2 hφ.1]) hanti hmono hF₁ hF₂

/-- Spectral and eigenvector characterization of the critical equilibrium $E_0 = (2g/3, 0)$ for
a linear spring ($b = 0$). -/
theorem linearEquil_crit_spectrum {m c k g : ℝ} (hm : 0 < m) (hc : 0 < c) (hg : 0 < g) :
    (∀ μ : ℝ, μ ∈ spectrum ℝ (desingJacobian m c k 0 g (2 * g / 3)) ↔
      μ = 0 ∨ μ = -4 * c * g ^ 2 / (9 * m)) ∧
      -4 * c * g ^ 2 / (9 * m) < 0 ∧
      Matrix.mulVec (desingJacobian m c k 0 g (2 * g / 3)) ![1, 0] = (0 : ℝ) • ![1, 0] ∧
      Matrix.mulVec (desingJacobian m c k 0 g (2 * g / 3))
          ![4 * g ^ 2 / 9, -4 * c * g ^ 2 / (9 * m)] =
        (-4 * c * g ^ 2 / (9 * m)) • ![4 * g ^ 2 / 9, -4 * c * g ^ 2 / (9 * m)] := by
  have hG : pullbackPolyG 0 k g (2 * g / 3) = 0 := by rw [pullbackPolyG_two_thirds]; ring
  refine ⟨fun μ ↦ ?_, ?_, desingJacobian_mulVec_crit_eigenvector_zero hG,
    desingJacobian_linear_crit_mulVec_neg hm.ne'⟩
  · rw [spectrum_desingJacobian_of_G_eq_zero hG]
    rw [show -c * (2 * g / 3) ^ 2 / m = -4 * c * g ^ 2 / (9 * m) by ring]
  · exact div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hg]) (by linarith)

/-- Saddle stability at the left equilibrium $(\phi_1, 0)$ ($0 < \phi_1 < 2g/3$) for $b = 0$. -/
theorem linearEquil_left_saddle {m c k g φ₁ : ℝ} (hm : 0 < m) (hk : 0 < k)
    (hφ₁ : φ₁ ∈ Set.Ioo 0 (2 * g / 3)) :
    pullbackPolyG 0 k g φ₁ < 0 ∧
      ∃ μ₁ μ₂ : ℝ, μ₁ < 0 ∧ 0 < μ₂ ∧
        μ₁ ∈ spectrum ℝ (desingJacobian m c k 0 g φ₁) ∧
        μ₂ ∈ spectrum ℝ (desingJacobian m c k 0 g φ₁) ∧
        ∀ z : ℂ, z ∈ spectrum ℂ ((desingJacobian m c k 0 g φ₁).map Complex.ofRealHom) →
          z = (μ₁ : ℂ) ∨ z = (μ₂ : ℂ) := by
  have hG : pullbackPolyG 0 k g φ₁ < 0 := by
    rw [pullbackPolyG_eq_factor]; simp only [zero_mul, zero_add]
    exact mul_neg_of_pos_of_neg hk (by linarith [hφ₁.2])
  exact ⟨hG, desingJacobian_saddle_spectrum hm hφ₁.1 hG⟩

/-- Local asymptotic stability at the right equilibrium $(\phi_2, 0)$ ($2g/3 < \phi_2 < g$)
for $b = 0$. -/
theorem linearEquil_right_stable {m c k g φ₂ : ℝ} (hm : 0 < m) (hc : 0 < c) (hk : 0 < k)
    (hg : 0 < g) (hφ₂ : φ₂ ∈ Set.Ioo (2 * g / 3) g) :
    0 < pullbackPolyG 0 k g φ₂ ∧
      ∀ z : ℂ, z ∈ spectrum ℂ ((desingJacobian m c k 0 g φ₂).map Complex.ofRealHom) →
        z.re < 0 := by
  have hG : 0 < pullbackPolyG 0 k g φ₂ := by
    rw [pullbackPolyG_eq_factor]; simp only [zero_mul, zero_add]
    exact mul_pos hk (by linarith [hφ₂.1])
  exact ⟨hG, desingJacobian_stable_spectrum hm hc (by linarith [hφ₂.1]) hG⟩

/-! ### 5. Subsection 3.2: Hard spring (`b > 0`) critical root and equilibria -/

lemma pullbackPolyG_neg_at_zero {b k g : ℝ} (hb : 0 < b) (hk : 0 < k) (hg : 0 < g) :
    pullbackPolyG b k g 0 < 0 := by
  rw [pullbackPolyG_zero]; nlinarith [pow_pos hg 3]

lemma pullbackPolyG_pos_at_four_fifths {b k g : ℝ} (hb : 0 < b) (hk : 0 < k) (hg : 0 < g) :
    0 < pullbackPolyG b k g (4 * g / 5) := by
  rw [pullbackPolyG_four_fifths]
  have h1 : 0 < b * g ^ 3 := mul_pos hb (pow_pos hg 3)
  have h2 : 0 < k * g := mul_pos hk hg
  linarith

lemma pullbackPolyG_pos_at_self {b k g : ℝ} (hk : 0 < k) (hg : 0 < g) :
    0 < pullbackPolyG b k g g := by
  rw [pullbackPolyG_self]; exact mul_pos hk hg

/-- Existence and uniqueness of the root $\phi^* \in (0, g)$ of $G(\phi) = 0$ for $b > 0$. -/
theorem existsUnique_root_pullbackPolyG {b k g : ℝ} (hb : 0 < b) (hk : 0 < k) (hg : 0 < g) :
    ∃! φ ∈ Set.Ioo 0 g, pullbackPolyG b k g φ = 0 := by
  set G := fun x ↦ pullbackPolyG b k g x
  set G' := fun x ↦ 15 * b * x ^ 2 - 24 * b * g * x + 3 * (k + 3 * b * g ^ 2)
  have hd : ∀ x, HasDerivAt G (G' x) x := fun x ↦ hasDerivAt_pullbackPolyG b k g x
  have hc : Continuous G := continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
  have hG'_eq : ∀ x, G' x = 15 * b * (x - 4 * g / 5) ^ 2 + 3 * (k - b * g ^ 2 / 5) := fun x ↦ by
    dsimp [G']; ring
  have hG0 := pullbackPolyG_neg_at_zero hb hk hg
  have hG45 := pullbackPolyG_pos_at_four_fifths hb hk hg
  by_cases hcase : b * g ^ 2 ≤ 5 * k
  · have hG'_pos : ∀ x, x ≠ 4 * g / 5 → 0 < G' x := fun x hx ↦ by
      rw [hG'_eq]
      have : 0 < 15 * b * (x - 4 * g / 5) ^ 2 :=
        mul_pos (by linarith) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))
      linarith
    have hm1 := strictMonoOn_Icc_of_hasDerivAt hd (a := 0) (b := 4 * g / 5)
      fun x hx ↦ hG'_pos x hx.2.ne
    have hm2 := strictMonoOn_Icc_of_hasDerivAt hd (a := 4 * g / 5) (b := g)
      fun x hx ↦ hG'_pos x hx.1.ne'
    obtain ⟨r, hr_ioo, hr_uniq⟩ := existsUnique_root_of_strictMonoOn
      (by linarith : (0 : ℝ) ≤ 4 * g / 5) hc.continuousOn hm1 hG0 hG45
    refine ⟨r, ⟨⟨hr_ioo.1.1, by linarith [hr_ioo.1.2]⟩, hr_ioo.2⟩, fun y ⟨hy_ioo, hy_eq⟩ ↦ ?_⟩
    rcases lt_trichotomy y (4 * g / 5) with hlt | rfl | hgt
    · exact hr_uniq y ⟨⟨hy_ioo.1, hlt⟩, hy_eq⟩
    · linarith
    · linarith [hm2.monotoneOn ⟨le_rfl, by linarith⟩ ⟨hgt.le, hy_ioo.2.le⟩ hgt.le]
  · push Not at hcase
    set s : ℝ := Real.sqrt (g ^ 2 - 5 * k / b)
    have hs_in : 0 < g ^ 2 - 5 * k / b := by
      have : 5 * k / b < g ^ 2 := (div_lt_iff₀ hb).mpr (by linarith); linarith
    have hs2_eq : s ^ 2 = g ^ 2 - 5 * k / b := Real.sq_sqrt hs_in.le
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hs_in
    have hsg : s < g := by
      have : s ^ 2 < g ^ 2 := by linarith [div_pos (by linarith : 0 < 5 * k) hb]
      nlinarith
    have hk_eq : k = b * (g ^ 2 - s ^ 2) / 5 := by
      have := hs2_eq; field_simp at this ⊢; linarith
    set φm : ℝ := (4 * g - s) / 5
    set φp : ℝ := (4 * g + s) / 5
    have hφmp : φm < φp := by dsimp [φm, φp]; linarith
    have hG'_fac : ∀ x, G' x = 15 * b * (x - φm) * (x - φp) := fun x ↦ by
      rw [hG'_eq, hk_eq]; dsimp [φm, φp]; ring
    have hm_left := strictMonoOn_Icc_of_hasDerivAt hd (a := 0) (b := φm) fun x hx ↦ by
      rw [hG'_fac]; exact mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hx.2)) (sub_neg.mpr (hx.2.trans hφmp))
    have ha_mid := strictAntiOn_Icc_of_hasDerivAt hd (a := φm) (b := φp) fun x hx ↦ by
      rw [hG'_fac]
      exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (sub_pos.mpr hx.1)) (sub_neg.mpr hx.2)
    have hm_right := strictMonoOn_Icc_of_hasDerivAt hd (a := φp) (b := g) fun x hx ↦ by
      rw [hG'_fac]
      exact mul_pos (mul_pos (by linarith) (sub_pos.mpr (hφmp.trans hx.1))) (sub_pos.mpr hx.1)
    have hGφp : 0 < G φp := by
      have hid : G φp = (2 * b / 25) * (g - s) * (2 * g ^ 2 + 2 * g * s + s ^ 2) := by
        dsimp [G, φp]; rw [pullbackPolyG_eq_factor, hk_eq]; ring
      rw [hid]
      have h1 : 0 < g - s := sub_pos.mpr hsg
      have h2 : 0 < 2 * g ^ 2 + 2 * g * s + s ^ 2 := by positivity
      positivity
    have hGφm : 0 < G φm := by linarith [ha_mid ⟨le_rfl, hφmp.le⟩ ⟨hφmp.le, le_rfl⟩ hφmp]
    obtain ⟨r, hr_ioo, hr_uniq⟩ :=
      existsUnique_root_of_strictMonoOn (by dsimp [φm]; linarith) hc.continuousOn hm_left hG0 hGφm
    refine ⟨r, ⟨⟨hr_ioo.1.1, hr_ioo.1.2.trans (hφmp.trans (by dsimp [φp]; linarith))⟩,
      hr_ioo.2⟩, fun y ⟨hy_ioo, hy_eq⟩ ↦ ?_⟩
    rcases lt_trichotomy y φm with hy1 | rfl | hy1
    · exact hr_uniq y ⟨⟨hy_ioo.1, hy1⟩, hy_eq⟩
    · linarith
    · rcases le_or_gt y φp with hy2 | hy2
      · linarith [ha_mid.antitoneOn ⟨hy1.le, hy2⟩ ⟨hφmp.le, le_rfl⟩ hy2]
      · linarith [hm_right.monotoneOn ⟨le_rfl, by dsimp [φp]; linarith⟩
          ⟨hy2.le, hy_ioo.2.le⟩ hy2.le]

/-- The unique critical root $\phi^* \in (0, g)$ of $G(\phi) = 0$ when $b, k, g > 0$ (and $0$
outside the positive parameter domain). -/
noncomputable def hardCriticalPhi (b k g : ℝ) : ℝ := by
  classical
  exact if h : 0 < b ∧ 0 < k ∧ 0 < g then (existsUnique_root_pullbackPolyG h.1 h.2.1 h.2.2).choose
  else 0

lemma hardCriticalPhi_mem_Ioo {b k g : ℝ} (hb : 0 < b) (hk : 0 < k) (hg : 0 < g) :
    hardCriticalPhi b k g ∈ Set.Ioo 0 g := by
  classical
  have h : 0 < b ∧ 0 < k ∧ 0 < g := ⟨hb, hk, hg⟩
  simpa [hardCriticalPhi, h] using (existsUnique_root_pullbackPolyG hb hk hg).choose_spec.1.1

lemma pullbackPolyG_hardCriticalPhi {b k g : ℝ} (hb : 0 < b) (hk : 0 < k) (hg : 0 < g) :
    pullbackPolyG b k g (hardCriticalPhi b k g) = 0 := by
  classical
  have h : 0 < b ∧ 0 < k ∧ 0 < g := ⟨hb, hk, hg⟩
  simpa [hardCriticalPhi, h] using (existsUnique_root_pullbackPolyG hb hk hg).choose_spec.1.2

lemma hardCriticalPhi_eq_of_mem_Ioo {b k g φ : ℝ} (hb : 0 < b) (hk : 0 < k) (hg : 0 < g)
    (hmem : φ ∈ Set.Ioo 0 g) (hG : pullbackPolyG b k g φ = 0) :
    φ = hardCriticalPhi b k g := by
  classical
  have h : 0 < b ∧ 0 < k ∧ 0 < g := ⟨hb, hk, hg⟩
  simpa [hardCriticalPhi, h] using
    (existsUnique_root_pullbackPolyG hb hk hg).choose_spec.2 φ ⟨hmem, hG⟩

/-- Sign of $G(\phi)$ away from `hardCriticalPhi` on $[0, g]$. -/
lemma pullbackPolyG_sign_around_hardCriticalPhi {b k g : ℝ}
    (hb : 0 < b) (hk : 0 < k) (hg : 0 < g) :
    (∀ φ ∈ Set.Ico 0 (hardCriticalPhi b k g), pullbackPolyG b k g φ < 0) ∧
      (∀ φ ∈ Set.Ioc (hardCriticalPhi b k g) g, 0 < pullbackPolyG b k g φ) := by
  have hc : Continuous (fun x ↦ pullbackPolyG b k g x) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_pullbackPolyG b k g x).continuousAt
  exact neg_pos_of_unique_root_Ioo hc.continuousOn (hardCriticalPhi_mem_Ioo hb hk hg)
    (fun x hx hx0 ↦ hardCriticalPhi_eq_of_mem_Ioo hb hk hg hx hx0)
    (pullbackPolyG_neg_at_zero hb hk hg) (pullbackPolyG_pos_at_self hk hg)

/-- Localization bounds for the hard-spring critical root:
$0 < g/3 < 10g/27 < 2g/5 < \phi^* < 2g/3 < g$. -/
theorem hardCriticalPhi_bounds {b k g : ℝ} (hb : 0 < b) (hk : 0 < k) (hg : 0 < g) :
    0 < g / 3 ∧ g / 3 < 10 * g / 27 ∧ 10 * g / 27 < 2 * g / 5 ∧
      2 * g / 5 < hardCriticalPhi b k g ∧ hardCriticalPhi b k g < 2 * g / 3 ∧
      2 * g / 3 < g := by
  have ⟨hneg, hpos⟩ := pullbackPolyG_sign_around_hardCriticalPhi hb hk hg
  have h25_lt : 2 * g / 5 < hardCriticalPhi b k g := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have h0 : pullbackPolyG b k g (2 * g / 5) = 0 := by
        rw [← heq]; exact pullbackPolyG_hardCriticalPhi hb hk hg
      rw [pullbackPolyG_two_fifths] at h0; nlinarith
    · have := hpos (2 * g / 5) ⟨hlt, by linarith⟩
      rw [pullbackPolyG_two_fifths] at this; nlinarith
  have hlt_23 : hardCriticalPhi b k g < 2 * g / 3 := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have h0 : pullbackPolyG b k g (2 * g / 3) = 0 := by
        rw [heq]; exact pullbackPolyG_hardCriticalPhi hb hk hg
      rw [pullbackPolyG_two_thirds] at h0
      linarith [mul_pos hb (pow_pos hg 3)]
    · have := hneg (2 * g / 3) ⟨by linarith, hlt⟩
      rw [pullbackPolyG_two_thirds] at this
      linarith [mul_pos hb (pow_pos hg 3)]
  exact ⟨by linarith, by linarith, by linarith, h25_lt, hlt_23, by linarith⟩

private lemma hardPolyF_strictAnti_strictMono {b k g ε₀ S V : ℝ}
    (hb : 0 < b) (hk : 0 < k) (hg : 0 < g) :
    StrictAntiOn (fun x ↦ pullbackPolyF b k g ε₀ S V x)
        (Set.Icc 0 (hardCriticalPhi b k g)) ∧
      StrictMonoOn (fun x ↦ pullbackPolyF b k g ε₀ S V x)
        (Set.Icc (hardCriticalPhi b k g) g) := by
  have hd : ∀ x, HasDerivAt (fun t ↦ pullbackPolyF b k g ε₀ S V t)
      (x * pullbackPolyG b k g x) x := fun x ↦ hasDerivAt_pullbackPolyF b k g ε₀ S V x
  have ⟨hneg, hpos⟩ := pullbackPolyG_sign_around_hardCriticalPhi hb hk hg
  have hmem := hardCriticalPhi_mem_Ioo hb hk hg
  exact ⟨strictAntiOn_Icc_of_hasDerivAt hd
      fun x hx ↦ mul_neg_of_pos_of_neg hx.1 (hneg x ⟨hx.1.le, hx.2⟩),
    strictMonoOn_Icc_of_hasDerivAt hd
      fun x hx ↦ mul_pos (hmem.1.trans hx.1) (hpos x ⟨hx.1, hx.2.le⟩)⟩

/-- Hard-spring no-root regime: if $F(\phi^*) > 0$, then $F(\phi) > 0$ on $[0, g]$. -/
theorem hardEquil_no_roots {b k g ε₀ S V : ℝ} (hb : 0 < b) (hk : 0 < k) (hg : 0 < g)
    (hF : 0 < pullbackPolyF b k g ε₀ S V (hardCriticalPhi b k g)) :
    ∀ φ ∈ Set.Icc 0 g, 0 < pullbackPolyF b k g ε₀ S V φ := by
  obtain ⟨hanti, hmono⟩ := hardPolyF_strictAnti_strictMono (ε₀ := ε₀) (S := S) (V := V) hb hk hg
  have hmem := hardCriticalPhi_mem_Ioo hb hk hg
  exact no_roots_of_profile hmem.1.le hmem.2.le
    (fun φ hφ ↦ by
      rcases le_antisymm hφ.2 hφ.1 with rfl
      linarith [hanti.antitoneOn ⟨le_rfl, hmem.1.le⟩ ⟨hmem.1.le, le_rfl⟩ hmem.1.le])
    hanti hmono hF

/-- Hard-spring degenerate critical regime: if $F(\phi^*) = 0$, then $\phi^*$ is the unique root
of $F(\phi) = 0$ in $(0, g)$ (and on $[0, g]$). -/
theorem hardEquil_unique_root {b k g ε₀ S V : ℝ} (hb : 0 < b) (hk : 0 < k) (hg : 0 < g)
    (hF : pullbackPolyF b k g ε₀ S V (hardCriticalPhi b k g) = 0) :
    (∃! φ ∈ Set.Ioo 0 g, pullbackPolyF b k g ε₀ S V φ = 0) ∧
      (∀ φ ∈ Set.Icc 0 g, pullbackPolyF b k g ε₀ S V φ = 0 ↔ φ = hardCriticalPhi b k g) := by
  obtain ⟨hanti, hmono⟩ := hardPolyF_strictAnti_strictMono (ε₀ := ε₀) (S := S) (V := V) hb hk hg
  have hmem := hardCriticalPhi_mem_Ioo hb hk hg
  exact unique_root_of_profile hmem.1 hmem
    (fun φ hφ ↦ by
      rcases le_antisymm hφ.2 hφ.1 with rfl
      linarith [hanti ⟨le_rfl, hmem.1.le⟩ ⟨hmem.1.le, le_rfl⟩ hmem.1])
    hanti hmono hF

/-- Hard-spring two-root regime: if $F(\phi^*) < 0$, then $F(\phi) = 0$ has exactly two roots
$\phi_1 \in (0, \phi^*)$ and $\phi_2 \in (\phi^*, g)$ on $[0, g]$. -/
theorem hardEquil_two_roots {b k g ε₀ S V : ℝ}
    (hb : 0 < b) (hk : 0 < k) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hF : pullbackPolyF b k g ε₀ S V (hardCriticalPhi b k g) < 0) :
    ∃ φ₁ φ₂ : ℝ,
      φ₁ ∈ Set.Ioo 0 (hardCriticalPhi b k g) ∧ φ₂ ∈ Set.Ioo (hardCriticalPhi b k g) g ∧
      pullbackPolyF b k g ε₀ S V φ₁ = 0 ∧ pullbackPolyF b k g ε₀ S V φ₂ = 0 ∧
      (∀ φ ∈ Set.Icc 0 (hardCriticalPhi b k g),
        pullbackPolyF b k g ε₀ S V φ = 0 ↔ φ = φ₁) ∧
      (∀ φ ∈ Set.Icc (hardCriticalPhi b k g) g,
        pullbackPolyF b k g ε₀ S V φ = 0 ↔ φ = φ₂) := by
  obtain ⟨hanti, hmono⟩ := hardPolyF_strictAnti_strictMono (ε₀ := ε₀) (S := S) (V := V) hb hk hg
  have hmem := hardCriticalPhi_mem_Ioo hb hk hg
  have hc : Continuous (fun t ↦ pullbackPolyF b k g ε₀ S V t) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_pullbackPolyF b k g ε₀ S V x).continuousAt
  exact two_roots_of_profile le_rfl hmem.1 hmem.2 hc
    (fun φ hφ ↦ by rw [le_antisymm hφ.2 hφ.1, pullbackPolyF_zero]; positivity)
    hanti hmono hF (by rw [pullbackPolyF_self]; positivity)

/-- Sign of $F(\phi)$ in the two-root hard-spring case. -/
theorem hardEquil_sign_of_two_roots {b k g ε₀ S V φ₁ φ₂ : ℝ}
    (hb : 0 < b) (hk : 0 < k) (hg : 0 < g)
    (hφ₁ : φ₁ ∈ Set.Ioo 0 (hardCriticalPhi b k g))
    (hφ₂ : φ₂ ∈ Set.Ioo (hardCriticalPhi b k g) g)
    (hF₁ : pullbackPolyF b k g ε₀ S V φ₁ = 0)
    (hF₂ : pullbackPolyF b k g ε₀ S V φ₂ = 0) :
    (∀ φ ∈ Set.Ico 0 φ₁, 0 < pullbackPolyF b k g ε₀ S V φ) ∧
      (∀ φ ∈ Set.Ioo φ₁ φ₂, pullbackPolyF b k g ε₀ S V φ < 0) ∧
      (∀ φ ∈ Set.Ioc φ₂ g, 0 < pullbackPolyF b k g ε₀ S V φ) := by
  obtain ⟨hanti, hmono⟩ := hardPolyF_strictAnti_strictMono (ε₀ := ε₀) (S := S) (V := V) hb hk hg
  have hF0 : 0 < pullbackPolyF b k g ε₀ S V 0 := by
    linarith [hanti ⟨le_rfl, (hφ₁.1.trans hφ₁.2).le⟩ ⟨hφ₁.1.le, hφ₁.2.le⟩ hφ₁.1]
  exact signs_of_two_roots_profile hφ₁.1 hφ₁.2 hφ₂.1 hφ₂.2
    (fun φ hφ ↦ by rwa [le_antisymm hφ.2 hφ.1]) hanti hmono hF₁ hF₂

/-! ### 6. Subsection 3.3: Soft spring (`b = -β < 0`) critical root discrepancy and equilibria -/

lemma pullbackPolyGTilde_pos_at_two_thirds {β k g : ℝ} (hβ : 0 < β) (hg : 0 < g) :
    0 < pullbackPolyGTilde β k g (2 * g / 3) := by
  rw [pullbackPolyGTilde_two_thirds]; linarith [mul_pos hβ (pow_pos hg 3)]

lemma pullbackPolyGTilde_neg_at_self {β k g : ℝ} (hk : 0 < k) (hg : 0 < g) :
    pullbackPolyGTilde β k g g < 0 := by
  rw [pullbackPolyGTilde_self]; nlinarith

private lemma pullbackPolyGTilde_strictAntiOn_Icc {β k g : ℝ} (hβ : 0 < β) (hk : 0 < k) :
    StrictAntiOn (fun x ↦ pullbackPolyGTilde β k g x) (Set.Icc (2 * g / 3) g) := by
  apply strictAntiOn_Icc_of_hasDerivAt (hasDerivAt_pullbackPolyGTilde β k g)
  intro x hx
  have hg : 0 < g := by linarith [hx.1, hx.2]
  have hfac :
      15 * β * x ^ 2 - 24 * β * g * x - 3 * (k - 3 * β * g ^ 2) =
        3 * (β * (x - g) * (5 * x - 3 * g) - k) := by ring
  rw [hfac]
  have hprod : β * (x - g) * (5 * x - 3 * g) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hβ (sub_neg.mpr hx.2)) (by linarith [hx.1])
  linarith

/-- Repaired uniqueness of the soft-spring critical root: for all $\beta, k, g > 0$,
$\tilde{G}(\phi) = 0$ has a unique real root $\phi_*$ in $(2g/3, g)$. -/
theorem existsUnique_root_pullbackPolyGTilde_Ioo_two_thirds {β k g : ℝ}
    (hβ : 0 < β) (hk : 0 < k) (hg : 0 < g) :
    ∃! φ ∈ Set.Ioo (2 * g / 3) g, pullbackPolyGTilde β k g φ = 0 := by
  have hc : Continuous (fun x ↦ pullbackPolyGTilde β k g x) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_pullbackPolyGTilde β k g x).continuousAt
  exact existsUnique_root_of_strictAntiOn (by linarith : 2 * g / 3 ≤ g) hc.continuousOn
    (pullbackPolyGTilde_strictAntiOn_Icc hβ hk)
    (pullbackPolyGTilde_pos_at_two_thirds hβ hg) (pullbackPolyGTilde_neg_at_self hk hg)

private lemma pullbackPolyGTilde_pos_on_Ioc_two_thirds_of_le {β k g φ : ℝ}
    (hβ : 0 < β) (hle : β * g ^ 2 ≤ k) (hφ0 : 0 < φ) (hφ23 : φ ≤ 2 * g / 3) :
    0 < pullbackPolyGTilde β k g φ := by
  have hid : pullbackPolyGTilde β k g φ =
      (k - β * g ^ 2) * (2 * g - 3 * φ) +
        β * φ * ((2 * g / 3 - φ) * (26 * g / 3 - 5 * φ) + 2 * g ^ 2 / 9) := by
    rw [pullbackPolyGTilde_def]; ring
  rw [hid]
  have hg : 0 < g := by linarith
  have h1 : 0 ≤ (k - β * g ^ 2) * (2 * g - 3 * φ) :=
    mul_nonneg (sub_nonneg.mpr hle) (by linarith)
  have h2 : 0 < 2 * g ^ 2 / 9 := by positivity
  have h3 : 0 ≤ (2 * g / 3 - φ) * (26 * g / 3 - 5 * φ) :=
    mul_nonneg (by linarith) (by linarith)
  have h4 : 0 < β * φ * ((2 * g / 3 - φ) * (26 * g / 3 - 5 * φ) + 2 * g ^ 2 / 9) :=
    mul_pos (mul_pos hβ hφ0) (by linarith)
  linarith

/-- When $\beta g^2 \le k$, $\tilde{G}(\phi) = 0$ has a unique real root on the full interval
$(0, g)$. -/
theorem existsUnique_root_pullbackPolyGTilde_of_le {β k g : ℝ}
    (hβ : 0 < β) (hk : 0 < k) (hg : 0 < g) (hle : β * g ^ 2 ≤ k) :
    ∃! φ ∈ Set.Ioo 0 g, pullbackPolyGTilde β k g φ = 0 := by
  obtain ⟨r, ⟨hr_mem, hr_eq⟩, hr_uniq⟩ :=
    existsUnique_root_pullbackPolyGTilde_Ioo_two_thirds hβ hk hg
  refine ⟨r, ⟨⟨by linarith [hr_mem.1], hr_mem.2⟩, hr_eq⟩, fun y ⟨hy_mem, hy_eq⟩ ↦ ?_⟩
  rcases le_or_gt y (2 * g / 3) with hy23 | hy23
  · linarith [pullbackPolyGTilde_pos_on_Ioc_two_thirds_of_le hβ hle hy_mem.1 hy23]
  · exact hr_uniq y ⟨⟨hy23, hy_mem.2⟩, hy_eq⟩

/-- Counterexample theorem for the full $(0, g)$ uniqueness claim: whenever $0 < k < \beta g^2$,
$\tilde{G}(\phi) = 0$ admits two distinct roots in $(0, g)$, one in $(0, 2g/3)$ and one in
$(2g/3, g)$. -/
theorem pullbackPolyGTilde_two_roots_of_lt {β k g : ℝ}
    (hβ : 0 < β) (hk : 0 < k) (hg : 0 < g) (hlt : k < β * g ^ 2) :
    ∃ φ₁ φ₂ : ℝ, φ₁ ∈ Set.Ioo 0 (2 * g / 3) ∧ φ₂ ∈ Set.Ioo (2 * g / 3) g ∧ φ₁ ≠ φ₂ ∧
      pullbackPolyGTilde β k g φ₁ = 0 ∧ pullbackPolyGTilde β k g φ₂ = 0 := by
  have hc : Continuous (fun x ↦ pullbackPolyGTilde β k g x) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_pullbackPolyGTilde β k g x).continuousAt
  have h0 : pullbackPolyGTilde β k g 0 < 0 := by rw [pullbackPolyGTilde_zero]; nlinarith
  have h23 : 0 < pullbackPolyGTilde β k g (2 * g / 3) :=
    pullbackPolyGTilde_pos_at_two_thirds hβ hg
  have hg_neg : pullbackPolyGTilde β k g g < 0 := pullbackPolyGTilde_neg_at_self hk hg
  obtain ⟨φ₁, hφ₁_icc, hφ₁_eq⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ 2 * g / 3)
    hc.continuousOn ⟨h0.le, h23.le⟩
  obtain ⟨φ₂, hφ₂_icc, hφ₂_eq⟩ := intermediate_value_Icc' (by linarith : 2 * g / 3 ≤ g)
    hc.continuousOn ⟨hg_neg.le, h23.le⟩
  have hφ₁_ioo : φ₁ ∈ Set.Ioo 0 (2 * g / 3) :=
    ⟨lt_of_le_of_ne hφ₁_icc.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hφ₁_icc.2 (by rintro rfl; linarith)⟩
  have hφ₂_ioo : φ₂ ∈ Set.Ioo (2 * g / 3) g :=
    ⟨lt_of_le_of_ne hφ₂_icc.1 (by rintro rfl; linarith),
      lt_of_le_of_ne hφ₂_icc.2 (by rintro rfl; linarith)⟩
  exact ⟨φ₁, φ₂, hφ₁_ioo, hφ₂_ioo, (hφ₁_ioo.2.trans hφ₂_ioo.1).ne, hφ₁_eq, hφ₂_eq⟩

/-- Concrete parameter counterexample $(\beta, k, g) = (1, 1/2, 1)$ showing two distinct roots
of $\tilde{G}(\phi) = 0$ in $(0, 1)$. -/
theorem pullbackPolyGTilde_counterexample :
    ∃ φ₁ φ₂ : ℝ, φ₁ ∈ Set.Ioo 0 1 ∧ φ₂ ∈ Set.Ioo 0 1 ∧ φ₁ ≠ φ₂ ∧
      pullbackPolyGTilde 1 (1 / 2) 1 φ₁ = 0 ∧ pullbackPolyGTilde 1 (1 / 2) 1 φ₂ = 0 := by
  obtain ⟨φ₁, φ₂, h1, h2, hne, e1, e2⟩ :=
    pullbackPolyGTilde_two_roots_of_lt (β := 1) (k := 1 / 2) (g := 1)
      one_pos (by norm_num) one_pos (by norm_num)
  exact ⟨φ₁, φ₂, ⟨h1.1, by linarith [h1.2]⟩, ⟨by linarith [h2.1], h2.2⟩, hne, e1, e2⟩

/-- The unique critical root $\phi_* \in (2g/3, g)$ of $\tilde{G}(\phi) = 0$ when $\beta, k, g > 0$
(and $0$ outside the positive parameter domain). -/
noncomputable def softCriticalPhi (β k g : ℝ) : ℝ :=
  by
    classical
    exact if h : 0 < β ∧ 0 < k ∧ 0 < g then
      (existsUnique_root_pullbackPolyGTilde_Ioo_two_thirds h.1 h.2.1 h.2.2).choose
    else 0

lemma softCriticalPhi_mem_Ioo {β k g : ℝ} (hβ : 0 < β) (hk : 0 < k) (hg : 0 < g) :
    softCriticalPhi β k g ∈ Set.Ioo (2 * g / 3) g := by
  classical
  have h : 0 < β ∧ 0 < k ∧ 0 < g := ⟨hβ, hk, hg⟩
  simpa [softCriticalPhi, h] using
    (existsUnique_root_pullbackPolyGTilde_Ioo_two_thirds hβ hk hg).choose_spec.1.1

lemma pullbackPolyGTilde_softCriticalPhi {β k g : ℝ} (hβ : 0 < β) (hk : 0 < k) (hg : 0 < g) :
    pullbackPolyGTilde β k g (softCriticalPhi β k g) = 0 := by
  classical
  have h : 0 < β ∧ 0 < k ∧ 0 < g := ⟨hβ, hk, hg⟩
  simpa [softCriticalPhi, h] using
    (existsUnique_root_pullbackPolyGTilde_Ioo_two_thirds hβ hk hg).choose_spec.1.2

lemma pullbackPolyG_softCriticalPhi {β k g : ℝ} (hβ : 0 < β) (hk : 0 < k) (hg : 0 < g) :
    pullbackPolyG (-β) k g (softCriticalPhi β k g) = 0 := by
  have h := pullbackPolyGTilde_softCriticalPhi hβ hk hg
  rw [pullbackPolyGTilde_eq_neg_pullbackPolyG] at h; linarith

lemma softCriticalPhi_eq_of_mem_Ioo {β k g φ : ℝ} (hβ : 0 < β) (hk : 0 < k) (hg : 0 < g)
    (hmem : φ ∈ Set.Ioo (2 * g / 3) g) (hG : pullbackPolyGTilde β k g φ = 0) :
    φ = softCriticalPhi β k g := by
  classical
  have h : 0 < β ∧ 0 < k ∧ 0 < g := ⟨hβ, hk, hg⟩
  simpa [softCriticalPhi, h] using
    (existsUnique_root_pullbackPolyGTilde_Ioo_two_thirds hβ hk hg).choose_spec.2 φ ⟨hmem, hG⟩

/-- Bounds $2g/3 < \phi_* < g$ for the soft-spring critical root. -/
theorem softCriticalPhi_bounds {β k g : ℝ} (hβ : 0 < β) (hk : 0 < k) (hg : 0 < g) :
    2 * g / 3 < softCriticalPhi β k g ∧ softCriticalPhi β k g < g :=
  softCriticalPhi_mem_Ioo hβ hk hg

/-- Exact closed form $\phi_* = \frac{6 - \sqrt{6}}{5} g$ when $k = \beta g^2$. -/
theorem softCriticalPhi_eq_of_k_eq {β k g : ℝ} (hβ : 0 < β) (hg : 0 < g) (hk : k = β * g ^ 2) :
    softCriticalPhi β k g = (6 - Real.sqrt 6) / 5 * g := by
  subst hk
  have hs6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs6_gt : 1 < Real.sqrt 6 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs6_lt : Real.sqrt 6 < 8 / 3 := by
    rw [show (8 / 3 : ℝ) = Real.sqrt (64 / 9) by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8 / 3)]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hmem : (6 - Real.sqrt 6) / 5 * g ∈ Set.Ioo (2 * g / 3) g := ⟨by nlinarith, by nlinarith⟩
  have hzero : pullbackPolyGTilde β (β * g ^ 2) g ((6 - Real.sqrt 6) / 5 * g) = 0 := by
    rw [pullbackPolyGTilde_def]
    have hfac :
        5 * β * ((6 - Real.sqrt 6) / 5 * g) ^ 3 - 12 * β * g * ((6 - Real.sqrt 6) / 5 * g) ^ 2 -
            3 * (β * g ^ 2 - 3 * β * g ^ 2) * ((6 - Real.sqrt 6) / 5 * g) +
            2 * (β * g ^ 2 * g - β * g ^ 3) =
          β * g ^ 3 * (6 - Real.sqrt 6) * (Real.sqrt 6 ^ 2 - 6) / 25 := by ring
    rw [hfac, hs6_sq]; ring
  exact (softCriticalPhi_eq_of_mem_Ioo hβ (mul_pos hβ (sq_pos_of_pos hg)) hg hmem hzero).symm

/-- Structural derivative decomposition of $F(\phi)$ for $b = -\beta < 0$. -/
private lemma softPolyF_profile {β k g ε₀ S V : ℝ}
    (hβ : 0 < β) (hk : 0 < k) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V) :
    ∃ p₁ : ℝ, 0 ≤ p₁ ∧ p₁ < 2 * g / 3 ∧
      (∀ φ ∈ Set.Icc 0 p₁, 0 < pullbackPolyF (-β) k g ε₀ S V φ) ∧
      StrictAntiOn (fun x ↦ pullbackPolyF (-β) k g ε₀ S V x)
        (Set.Icc p₁ (softCriticalPhi β k g)) ∧
      StrictMonoOn (fun x ↦ pullbackPolyF (-β) k g ε₀ S V x)
        (Set.Icc (softCriticalPhi β k g) g) ∧
      (∀ φ ∈ Set.Ioo p₁ (softCriticalPhi β k g), 0 < pullbackPolyGTilde β k g φ) := by
  set φs := softCriticalPhi β k g
  have hmem := softCriticalPhi_mem_Ioo hβ hk hg
  have hGT_anti := pullbackPolyGTilde_strictAntiOn_Icc hβ hk (g := g)
  have hGT_right : ∀ φ ∈ Set.Ioc φs g, pullbackPolyGTilde β k g φ < 0 := fun φ hφ ↦ by
    have h0 := pullbackPolyGTilde_softCriticalPhi hβ hk hg
    linarith [hGT_anti ⟨hmem.1.le, hmem.2.le⟩ ⟨hmem.1.le.trans hφ.1.le, hφ.2⟩ hφ.1]
  have hdF : ∀ x, HasDerivAt (fun t ↦ pullbackPolyF (-β) k g ε₀ S V t)
      (-x * pullbackPolyGTilde β k g x) x := fun x ↦ by
    simpa [pullbackPolyGTilde_eq_neg_pullbackPolyG, neg_mul, mul_neg] using
      hasDerivAt_pullbackPolyF (-β) k g ε₀ S V x
  have hF_mono_right := strictMonoOn_Icc_of_hasDerivAt hdF (a := φs) (b := g) fun x hx ↦
    mul_pos_of_neg_of_neg (neg_neg_of_pos (by linarith [hmem.1, hx.1]))
      (hGT_right x ⟨hx.1, hx.2.le⟩)
  by_cases hle : β * g ^ 2 ≤ k
  · have hGT_left : ∀ φ ∈ Set.Ioo 0 φs, 0 < pullbackPolyGTilde β k g φ := fun φ hφ ↦ by
      rcases le_or_gt φ (2 * g / 3) with h23 | h23
      · exact pullbackPolyGTilde_pos_on_Ioc_two_thirds_of_le hβ hle hφ.1 h23
      · have h0 := pullbackPolyGTilde_softCriticalPhi hβ hk hg
        linarith [hGT_anti ⟨h23.le, hφ.2.le.trans hmem.2.le⟩ ⟨hmem.1.le, hmem.2.le⟩ hφ.2]
    have hF_anti := strictAntiOn_Icc_of_hasDerivAt hdF (a := 0) (b := φs) fun x hx ↦
      mul_neg_of_neg_of_pos (neg_neg_of_pos hx.1) (hGT_left x hx)
    refine ⟨0, le_rfl, by linarith, fun φ hφ ↦ ?_, hF_anti, hF_mono_right, hGT_left⟩
    rw [le_antisymm hφ.2 hφ.1, pullbackPolyF_zero]; positivity
  · push Not at hle
    set G := fun x ↦ pullbackPolyGTilde β k g x
    set G' := fun x ↦ 15 * β * x ^ 2 - 24 * β * g * x - 3 * (k - 3 * β * g ^ 2)
    have hdG : ∀ x, HasDerivAt G (G' x) x := fun x ↦ hasDerivAt_pullbackPolyGTilde β k g x
    have hcG : Continuous G := continuous_iff_continuousAt.mpr fun x ↦ (hdG x).continuousAt
    set s : ℝ := Real.sqrt (g ^ 2 + 5 * k / β)
    have hs2 : s ^ 2 = g ^ 2 + 5 * k / β := Real.sq_sqrt (by positivity)
    have hgs : g < s := by
      have : g ^ 2 < s ^ 2 := by linarith [div_pos (by linarith : 0 < 5 * k) hβ]
      nlinarith [Real.sqrt_nonneg (g ^ 2 + 5 * k / β)]
    have hs4g : s < 4 * g := by
      have : s ^ 2 < (4 * g) ^ 2 := by
        have : 5 * k / β < 5 * g ^ 2 := (div_lt_iff₀ hβ).mpr (by linarith)
        nlinarith
      nlinarith [Real.sqrt_nonneg (g ^ 2 + 5 * k / β)]
    have hk_eq : k = β * (s ^ 2 - g ^ 2) / 5 := by
      have := hs2; field_simp at this ⊢; linarith
    set φm : ℝ := (4 * g - s) / 5
    set φp : ℝ := (4 * g + s) / 5
    have hφm_lt_23 : φm < 2 * g / 3 := by dsimp [φm]; linarith
    have hφp_gt_g : g < φp := by dsimp [φp]; linarith
    have hG'_fac : ∀ x, G' x = 15 * β * (x - φm) * (x - φp) := fun x ↦ by
      dsimp [G', φm, φp]; rw [hk_eq]; ring
    have hG_mono := strictMonoOn_Icc_of_hasDerivAt hdG (a := 0) (b := φm) fun x hx ↦ by
      rw [hG'_fac]
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr hx.2))
        (sub_neg.mpr (hx.2.trans (hφm_lt_23.trans (by linarith))))
    have hG_anti := strictAntiOn_Icc_of_hasDerivAt hdG (a := φm) (b := g) fun x hx ↦ by
      rw [hG'_fac]
      exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (sub_pos.mpr hx.1))
        (sub_neg.mpr (hx.2.trans hφp_gt_g))
    have hG0 : G 0 < 0 := by dsimp [G]; rw [pullbackPolyGTilde_zero]; nlinarith
    have hGφm : 0 < G φm := by
      have h23 := pullbackPolyGTilde_pos_at_two_thirds (k := k) hβ hg
      linarith [hG_anti ⟨le_rfl, hφm_lt_23.le.trans (by linarith)⟩ ⟨hφm_lt_23.le, by linarith⟩
        hφm_lt_23]
    obtain ⟨p₁, ⟨hp₁_mem, _⟩, _⟩ :=
      existsUnique_root_of_strictMonoOn (by dsimp [φm]; linarith) hcG.continuousOn hG_mono hG0 hGφm
    have hGT_neg_left : ∀ φ ∈ Set.Ioo 0 p₁, G φ < 0 := fun φ hφ ↦ by
      linarith [hG_mono ⟨hφ.1.le, (hφ.2.trans hp₁_mem.2).le⟩ ⟨hp₁_mem.1.le, hp₁_mem.2.le⟩ hφ.2]
    have hGT_pos_mid : ∀ φ ∈ Set.Ioo p₁ φs, 0 < G φ := fun φ hφ ↦ by
      rcases le_or_gt φ φm with h1 | h1
      · linarith [hG_mono ⟨hp₁_mem.1.le, hp₁_mem.2.le⟩ ⟨(hp₁_mem.1.trans hφ.1).le, h1⟩ hφ.1]
      · have h0 := pullbackPolyGTilde_softCriticalPhi hβ hk hg
        linarith [hG_anti ⟨h1.le, hφ.2.le.trans hmem.2.le⟩
          ⟨hφm_lt_23.le.trans hmem.1.le, hmem.2.le⟩ hφ.2]
    have hF_mono_left := strictMonoOn_Icc_of_hasDerivAt hdF (a := 0) (b := p₁) fun x hx ↦
      mul_pos_of_neg_of_neg (neg_neg_of_pos hx.1) (hGT_neg_left x hx)
    have hF_anti_mid := strictAntiOn_Icc_of_hasDerivAt hdF (a := p₁) (b := φs) fun x hx ↦
      mul_neg_of_neg_of_pos (neg_neg_of_pos (hp₁_mem.1.trans hx.1)) (hGT_pos_mid x hx)
    refine ⟨p₁, hp₁_mem.1.le, hp₁_mem.2.trans hφm_lt_23, fun φ hφ ↦ ?_,
      hF_anti_mid, hF_mono_right, hGT_pos_mid⟩
    have hF0 : 0 < pullbackPolyF (-β) k g ε₀ S V 0 := by rw [pullbackPolyF_zero]; positivity
    linarith [hF_mono_left.monotoneOn ⟨le_rfl, hp₁_mem.1.le⟩ hφ hφ.1]

/-- Soft-spring no-root regime: if $F(\phi_*) > 0$, then $F(\phi) > 0$ on $[0, g]$. -/
theorem softEquil_no_roots {β k g ε₀ S V : ℝ}
    (hβ : 0 < β) (hk : 0 < k) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hF : 0 < pullbackPolyF (-β) k g ε₀ S V (softCriticalPhi β k g)) :
    ∀ φ ∈ Set.Icc 0 g, 0 < pullbackPolyF (-β) k g ε₀ S V φ := by
  obtain ⟨p₁, _, hp₁_lt23, hF_left, hF_mid, hF_right, _⟩ :=
    softPolyF_profile (ε₀ := ε₀) (S := S) (V := V) hβ hk hg hε₀ hS hV
  have hmem := softCriticalPhi_mem_Ioo hβ hk hg
  exact no_roots_of_profile (hp₁_lt23.trans hmem.1).le hmem.2.le hF_left hF_mid hF_right hF

/-- Soft-spring degenerate critical regime: if $F(\phi_*) = 0$, then $\phi_*$ is the unique root
of $F(\phi) = 0$ in $(0, g)$ (and on $[0, g]$). -/
theorem softEquil_unique_root {β k g ε₀ S V : ℝ}
    (hβ : 0 < β) (hk : 0 < k) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hF : pullbackPolyF (-β) k g ε₀ S V (softCriticalPhi β k g) = 0) :
    (∃! φ ∈ Set.Ioo 0 g, pullbackPolyF (-β) k g ε₀ S V φ = 0) ∧
      (∀ φ ∈ Set.Icc 0 g, pullbackPolyF (-β) k g ε₀ S V φ = 0 ↔ φ = softCriticalPhi β k g) := by
  obtain ⟨p₁, _, hp₁_lt23, hF_left, hF_mid, hF_right, _⟩ :=
    softPolyF_profile (ε₀ := ε₀) (S := S) (V := V) hβ hk hg hε₀ hS hV
  have hmem := softCriticalPhi_mem_Ioo hβ hk hg
  exact unique_root_of_profile (hp₁_lt23.trans hmem.1) ⟨by linarith [hmem.1], hmem.2⟩
    hF_left hF_mid hF_right hF

/-- Soft-spring two-root regime: if $F(\phi_*) < 0$, then $F(\phi) = 0$ has exactly two roots
$\tilde{\phi}_1 \in (0, \phi_*)$ and $\tilde{\phi}_2 \in (\phi_*, g)$ on $[0, g]$. -/
theorem softEquil_two_roots {β k g ε₀ S V : ℝ}
    (hβ : 0 < β) (hk : 0 < k) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hF : pullbackPolyF (-β) k g ε₀ S V (softCriticalPhi β k g) < 0) :
    ∃ φ₁ φ₂ : ℝ,
      φ₁ ∈ Set.Ioo 0 (softCriticalPhi β k g) ∧ φ₂ ∈ Set.Ioo (softCriticalPhi β k g) g ∧
      pullbackPolyF (-β) k g ε₀ S V φ₁ = 0 ∧ pullbackPolyF (-β) k g ε₀ S V φ₂ = 0 ∧
      (∀ φ ∈ Set.Icc 0 (softCriticalPhi β k g),
        pullbackPolyF (-β) k g ε₀ S V φ = 0 ↔ φ = φ₁) ∧
      (∀ φ ∈ Set.Icc (softCriticalPhi β k g) g,
        pullbackPolyF (-β) k g ε₀ S V φ = 0 ↔ φ = φ₂) := by
  obtain ⟨p₁, hp₁_nonneg, hp₁_lt23, hF_left, hF_mid, hF_right, _⟩ :=
    softPolyF_profile (ε₀ := ε₀) (S := S) (V := V) hβ hk hg hε₀ hS hV
  have hmem := softCriticalPhi_mem_Ioo hβ hk hg
  have hc : Continuous (fun t ↦ pullbackPolyF (-β) k g ε₀ S V t) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_pullbackPolyF (-β) k g ε₀ S V x).continuousAt
  exact two_roots_of_profile hp₁_nonneg (hp₁_lt23.trans hmem.1) hmem.2 hc hF_left hF_mid hF_right
    hF (by rw [pullbackPolyF_self]; positivity)

/-- Sign of $F(\phi)$ in the two-root soft-spring case. -/
theorem softEquil_sign_of_two_roots {β k g ε₀ S V φ₁ φ₂ : ℝ}
    (hβ : 0 < β) (hk : 0 < k) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hφ₁ : φ₁ ∈ Set.Ioo 0 (softCriticalPhi β k g))
    (hφ₂ : φ₂ ∈ Set.Ioo (softCriticalPhi β k g) g)
    (hF₁ : pullbackPolyF (-β) k g ε₀ S V φ₁ = 0)
    (hF₂ : pullbackPolyF (-β) k g ε₀ S V φ₂ = 0) :
    (∀ φ ∈ Set.Ico 0 φ₁, 0 < pullbackPolyF (-β) k g ε₀ S V φ) ∧
      (∀ φ ∈ Set.Ioo φ₁ φ₂, pullbackPolyF (-β) k g ε₀ S V φ < 0) ∧
      (∀ φ ∈ Set.Ioc φ₂ g, 0 < pullbackPolyF (-β) k g ε₀ S V φ) := by
  obtain ⟨p₁, _, _, hF_left, hF_mid, hF_right, _⟩ :=
    softPolyF_profile (ε₀ := ε₀) (S := S) (V := V) hβ hk hg hε₀ hS hV
  have hp₁_lt_φ₁ : p₁ < φ₁ := by
    by_contra hle; push Not at hle
    linarith [hF_left φ₁ ⟨hφ₁.1.le, hle⟩]
  exact signs_of_two_roots_profile hp₁_lt_φ₁ hφ₁.2 hφ₂.1 hφ₂.2 hF_left hF_mid hF_right hF₁ hF₂

/-- For any root $\tilde{\phi}_1 \in (0, \phi_*)$ of $F(\phi) = 0$ when $b = -\beta < 0$,
$G(-\beta, k, g, \tilde{\phi}_1) < 0$. -/
lemma pullbackPolyG_soft_left_neg {β k g ε₀ S V φ₁ : ℝ}
    (hβ : 0 < β) (hk : 0 < k) (hg : 0 < g) (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hφ₁ : φ₁ ∈ Set.Ioo 0 (softCriticalPhi β k g))
    (hF₁ : pullbackPolyF (-β) k g ε₀ S V φ₁ = 0) :
    pullbackPolyG (-β) k g φ₁ < 0 := by
  obtain ⟨p₁, _, _, hF_left, _, _, hGT_pos⟩ :=
    softPolyF_profile (ε₀ := ε₀) (S := S) (V := V) hβ hk hg hε₀ hS hV
  have hp₁_lt : p₁ < φ₁ := by
    by_contra hle; push Not at hle
    linarith [hF_left φ₁ ⟨hφ₁.1.le, hle⟩]
  have hGT := hGT_pos φ₁ ⟨hp₁_lt, hφ₁.2⟩
  rw [pullbackPolyGTilde_eq_neg_pullbackPolyG] at hGT
  linarith

/-- For any root $\tilde{\phi}_2 \in (\phi_*, g)$ of $F(\phi) = 0$ when $b = -\beta < 0$,
$G(-\beta, k, g, \tilde{\phi}_2) > 0$. -/
lemma pullbackPolyG_soft_right_pos {β k g : ℝ} (hβ : 0 < β) (hk : 0 < k) (hg : 0 < g)
    {φ₂ : ℝ} (hφ₂ : φ₂ ∈ Set.Ioo (softCriticalPhi β k g) g) :
    0 < pullbackPolyG (-β) k g φ₂ := by
  have hmem := softCriticalPhi_mem_Ioo hβ hk hg
  have hGT_anti := pullbackPolyGTilde_strictAntiOn_Icc hβ hk (g := g)
  have h0 := pullbackPolyGTilde_softCriticalPhi hβ hk hg
  have hlt := hGT_anti ⟨hmem.1.le, hmem.2.le⟩ ⟨hmem.1.le.trans hφ₂.1.le, hφ₂.2.le⟩ hφ₂.1
  dsimp only at hlt
  simp only [pullbackPolyGTilde_eq_neg_pullbackPolyG] at hlt h0
  linarith

/-! ### 7. Subsection 3.4: Local stability for $b \neq 0$ and positivity of $H(\varphi^*)$ -/

/-- Non-hyperbolicity and spectrum at $(\phi^*, 0)$ for a hard spring ($b > 0$). -/
theorem hardEquil_crit_spectrum {m c k b g : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hb : 0 < b) (hk : 0 < k) (hg : 0 < g) :
    (∀ μ : ℝ, μ ∈ spectrum ℝ (desingJacobian m c k b g (hardCriticalPhi b k g)) ↔
      μ = 0 ∨ μ = -c * hardCriticalPhi b k g ^ 2 / m) ∧
      -c * hardCriticalPhi b k g ^ 2 / m < 0 ∧
      Matrix.mulVec (desingJacobian m c k b g (hardCriticalPhi b k g)) ![1, 0] =
        (0 : ℝ) • ![1, 0] ∧
      Matrix.mulVec (desingJacobian m c k b g (hardCriticalPhi b k g)) ![1, -c / m] =
        (-c * hardCriticalPhi b k g ^ 2 / m) • ![1, -c / m] := by
  have hG := pullbackPolyG_hardCriticalPhi hb hk hg
  have hφ : 0 < hardCriticalPhi b k g := (hardCriticalPhi_mem_Ioo hb hk hg).1
  refine ⟨fun μ ↦ spectrum_desingJacobian_of_G_eq_zero hG,
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (sq_pos_of_pos hφ)) hm,
    desingJacobian_mulVec_crit_eigenvector_zero hG,
    desingJacobian_mulVec_crit_eigenvector_neg hm.ne' hG⟩

/-- Saddle spectrum at the left hard-spring equilibrium $(\phi_1, 0)$ ($0 < \phi_1 < \phi^*$). -/
theorem hardEquil_left_saddle {m c k b g φ₁ : ℝ}
    (hm : 0 < m) (hb : 0 < b) (hk : 0 < k) (hg : 0 < g)
    (hφ₁ : φ₁ ∈ Set.Ioo 0 (hardCriticalPhi b k g)) :
    pullbackPolyG b k g φ₁ < 0 ∧
      ∃ μ₁ μ₂ : ℝ, μ₁ < 0 ∧ 0 < μ₂ ∧
        μ₁ ∈ spectrum ℝ (desingJacobian m c k b g φ₁) ∧
        μ₂ ∈ spectrum ℝ (desingJacobian m c k b g φ₁) ∧
        ∀ z : ℂ, z ∈ spectrum ℂ ((desingJacobian m c k b g φ₁).map Complex.ofRealHom) →
          z = (μ₁ : ℂ) ∨ z = (μ₂ : ℂ) := by
  have hG := (pullbackPolyG_sign_around_hardCriticalPhi hb hk hg).1 φ₁ ⟨hφ₁.1.le, hφ₁.2⟩
  exact ⟨hG, desingJacobian_saddle_spectrum hm hφ₁.1 hG⟩

/-- Local asymptotic stability spectrum at the right hard-spring equilibrium $(\phi_2, 0)$
($\phi^* < \phi_2 < g$). -/
theorem hardEquil_right_stable {m c k b g φ₂ : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hb : 0 < b) (hk : 0 < k) (hg : 0 < g)
    (hφ₂ : φ₂ ∈ Set.Ioo (hardCriticalPhi b k g) g) :
    0 < pullbackPolyG b k g φ₂ ∧
      ∀ z : ℂ, z ∈ spectrum ℂ ((desingJacobian m c k b g φ₂).map Complex.ofRealHom) →
        z.re < 0 := by
  have hG := (pullbackPolyG_sign_around_hardCriticalPhi hb hk hg).2 φ₂ ⟨hφ₂.1, hφ₂.2.le⟩
  exact ⟨hG, desingJacobian_stable_spectrum hm hc
    ((hardCriticalPhi_mem_Ioo hb hk hg).1.trans hφ₂.1) hG⟩

/-- Non-hyperbolicity and spectrum at $(\phi_*, 0)$ for a soft spring ($b = -\beta < 0$). -/
theorem softEquil_crit_spectrum {m c k β g : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hβ : 0 < β) (hk : 0 < k) (hg : 0 < g) :
    (∀ μ : ℝ, μ ∈ spectrum ℝ (desingJacobian m c k (-β) g (softCriticalPhi β k g)) ↔
      μ = 0 ∨ μ = -c * softCriticalPhi β k g ^ 2 / m) ∧
      -c * softCriticalPhi β k g ^ 2 / m < 0 ∧
      Matrix.mulVec (desingJacobian m c k (-β) g (softCriticalPhi β k g)) ![1, 0] =
        (0 : ℝ) • ![1, 0] ∧
      Matrix.mulVec (desingJacobian m c k (-β) g (softCriticalPhi β k g)) ![1, -c / m] =
        (-c * softCriticalPhi β k g ^ 2 / m) • ![1, -c / m] := by
  have hG := pullbackPolyG_softCriticalPhi hβ hk hg
  have hφ : 0 < softCriticalPhi β k g := by linarith [(softCriticalPhi_mem_Ioo hβ hk hg).1]
  refine ⟨fun μ ↦ spectrum_desingJacobian_of_G_eq_zero hG,
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (sq_pos_of_pos hφ)) hm,
    desingJacobian_mulVec_crit_eigenvector_zero hG,
    desingJacobian_mulVec_crit_eigenvector_neg hm.ne' hG⟩

/-- Saddle spectrum at the left soft-spring equilibrium $(\tilde{\phi}_1, 0)$
($0 < \tilde{\phi}_1 < \phi_*$, $F(\tilde{\phi}_1) = 0$). -/
theorem softEquil_left_saddle {m c k β g ε₀ S V φ₁ : ℝ}
    (hm : 0 < m) (hβ : 0 < β) (hk : 0 < k) (hg : 0 < g)
    (hε₀ : 0 < ε₀) (hS : 0 < S) (hV : 0 < V)
    (hφ₁ : φ₁ ∈ Set.Ioo 0 (softCriticalPhi β k g))
    (hF₁ : pullbackPolyF (-β) k g ε₀ S V φ₁ = 0) :
    pullbackPolyG (-β) k g φ₁ < 0 ∧
      ∃ μ₁ μ₂ : ℝ, μ₁ < 0 ∧ 0 < μ₂ ∧
        μ₁ ∈ spectrum ℝ (desingJacobian m c k (-β) g φ₁) ∧
        μ₂ ∈ spectrum ℝ (desingJacobian m c k (-β) g φ₁) ∧
        ∀ z : ℂ, z ∈ spectrum ℂ ((desingJacobian m c k (-β) g φ₁).map Complex.ofRealHom) →
          z = (μ₁ : ℂ) ∨ z = (μ₂ : ℂ) := by
  have hG := pullbackPolyG_soft_left_neg hβ hk hg hε₀ hS hV hφ₁ hF₁
  exact ⟨hG, desingJacobian_saddle_spectrum hm hφ₁.1 hG⟩

/-- Local asymptotic stability spectrum at the right soft-spring equilibrium $(\tilde{\phi}_2, 0)$
($\phi_* < \tilde{\phi}_2 < g$). -/
theorem softEquil_right_stable {m c k β g φ₂ : ℝ}
    (hm : 0 < m) (hc : 0 < c) (hβ : 0 < β) (hk : 0 < k) (hg : 0 < g)
    (hφ₂ : φ₂ ∈ Set.Ioo (softCriticalPhi β k g) g) :
    0 < pullbackPolyG (-β) k g φ₂ ∧
      ∀ z : ℂ, z ∈ spectrum ℂ ((desingJacobian m c k (-β) g φ₂).map Complex.ofRealHom) →
        z.re < 0 := by
  have hG := pullbackPolyG_soft_right_pos hβ hk hg hφ₂
  exact ⟨hG, desingJacobian_stable_spectrum hm hc
    (by linarith [(softCriticalPhi_mem_Ioo hβ hk hg).1, hφ₂.1]) hG⟩

private lemma quadratic_sum_sq_pos (φ g : ℝ) (hfg : φ < g) :
    0 < 5 * φ ^ 2 - 6 * g * φ + 2 * g ^ 2 := by
  rw [show 5 * φ ^ 2 - 6 * g * φ + 2 * g ^ 2 = (φ - g) ^ 2 + (2 * φ - g) ^ 2 by ring]
  have hsq : 0 < (φ - g) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hfg.ne)
  linarith [sq_nonneg (2 * φ - g)]

/-- Positivity of $H(\phi)$ for any hard-spring critical root $\phi \in (0, 2g/3)$ of $G(\phi) = 0$.
In particular, this holds unconditionally at $\phi = \phi^* \in (10g/27, 2g/3)$. -/
theorem pullbackPolyH_pos_of_hard_root {b k g φ : ℝ} (hb : 0 < b)
    (hφ_pos : 0 < φ) (hφ_lt : φ < 2 * g / 3) (hG : pullbackPolyG b k g φ = 0) :
    0 < pullbackPolyH b k g φ := by
  have hg : 0 < g := by linarith
  have hprod : (3 * φ - 2 * g) * pullbackPolyH b k g φ < 0 := by
    rw [pullbackPolyH_mul_sub_of_pullbackPolyG_eq_zero hG]
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith))
      (quadratic_sum_sq_pos φ g (by linarith))
  have hlin : 3 * φ - 2 * g < 0 := by linarith
  by_contra hle; push Not at hle; nlinarith

/-- Positivity of $H(\phi^*)$ for a hard spring ($b > 0$). -/
theorem pullbackPolyH_hardCriticalPhi_pos {b k g : ℝ} (hb : 0 < b) (hk : 0 < k) (hg : 0 < g) :
    0 < pullbackPolyH b k g (hardCriticalPhi b k g) :=
  pullbackPolyH_pos_of_hard_root hb (hardCriticalPhi_mem_Ioo hb hk hg).1
    (hardCriticalPhi_bounds hb hk hg).2.2.2.2.1 (pullbackPolyG_hardCriticalPhi hb hk hg)

/-- Positivity of $H(\phi)$ for any soft-spring critical root $\phi \in (2g/3, g)$ of
$\tilde{G}(\phi) = 0$. -/
theorem pullbackPolyH_pos_of_soft_root {β k g φ : ℝ} (hβ : 0 < β)
    (hφ_gt : 2 * g / 3 < φ) (hφ_lt : φ < g) (hGT : pullbackPolyGTilde β k g φ = 0) :
    0 < pullbackPolyH (-β) k g φ := by
  have hg : 0 < g := by linarith
  have hG : pullbackPolyG (-β) k g φ = 0 := by
    rw [pullbackPolyGTilde_eq_neg_pullbackPolyG] at hGT; linarith
  have hprod : 0 < (3 * φ - 2 * g) * pullbackPolyH (-β) k g φ := by
    rw [pullbackPolyH_mul_sub_of_pullbackPolyG_eq_zero hG]
    exact mul_pos (mul_pos_of_neg_of_neg (by nlinarith) (by linarith))
      (quadratic_sum_sq_pos φ g hφ_lt)
  have hlin : 0 < 3 * φ - 2 * g := by linarith
  by_contra hle; push Not at hle; nlinarith

/-- Positivity of $H(\phi_*)$ for a soft spring ($b = -\beta < 0$). -/
theorem pullbackPolyH_softCriticalPhi_pos {β k g : ℝ} (hβ : 0 < β) (hk : 0 < k) (hg : 0 < g) :
    0 < pullbackPolyH (-β) k g (softCriticalPhi β k g) :=
  pullbackPolyH_pos_of_soft_root hβ (softCriticalPhi_mem_Ioo hβ hk hg).1
    (softCriticalPhi_mem_Ioo hβ hk hg).2 (pullbackPolyGTilde_softCriticalPhi hβ hk hg)

attribute [nolint defsWithUnderscore] pullbackPolyF pullbackPolyG pullbackPolyGTilde
attribute [nolint defsWithUnderscore] pullbackPolyH desingJacobian desingJacobianCLM
attribute [nolint defsWithUnderscore] hardCriticalPhi softCriticalPhi

end

end Papers.arxiv_2606_06796
