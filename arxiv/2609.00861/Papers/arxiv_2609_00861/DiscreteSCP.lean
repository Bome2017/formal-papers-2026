module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carmine Giordano, "Low-Thrust Trajectory
   Optimization with Quantum Computing and Sequential Convex Programming", arXiv:2609.00861,
   https://arxiv.org/abs/2609.00861v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00861.Defs
public import Papers.arxiv_2609_00861.Dynamics

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First-Order Hold Discretization and Discrete Sequential Convex Programming (Problem 1)

Formalization of Section 2.1 Eqs. (4e)–(13) and Problem 1 of Carmine Giordano,
*Low-Thrust Trajectory Optimization with Quantum Computing and Sequential Convex Programming*
(`arXiv:2609.00861v1`): continuous $\ell_1$ trust-region bounds, first-order hold (FOH) basis
functions, exact variation-of-constants integration of the linearized LTV dynamics via the state
transition matrix $\Phi(t_k, t)$, discrete SOCP/SCP Problem 1 feasibility and objective, stopping
criteria, merit ratio $r$, and trust-region radius update rules.

## Main declarations

- **Continuous trust region (Eq. 4e)**: `continuousTrustRegionHolds`,
  `continuousTrustRegionHolds_self`, `continuousTrustRegionHolds_l2_ball`.
- **First-order hold (FOH) interpolation & transition integration (Eqs. 5–10)**:
  `fohWeightMinus`, `fohWeightPlus`, `fohControl`, `fohWeightMinus_add_fohWeightPlus`,
  `fohControl_left`, `fohControl_right`, `fohMatricesOfTransition`,
  `fohDefect_eq_zero_of_hasDerivAt`, `fohMatricesOfTransition_zero_drift`.
- **Discrete SCP Problem 1 (Eqs. 11a–13)**: `discreteSCPCost`, `discreteSCPCost_zero_virtual`,
  `neg_wN_le_discreteSCPCost`, `IsDiscreteSCPFeasible`, `exists_isDiscreteSCPFeasible_reference`,
  `scpSuccessCriterion`, `scpUnsuccessfulCriterion`, `meritRatio`, `isSCPStepAccepted`,
  `updateTrustRegionRadius`, `updateTrustRegionRadius_pos`,
  `updateTrustRegionRadius_lt_of_lt_r1`, `updateTrustRegionRadius_eq_of_mem_Ico`,
  `lt_updateTrustRegionRadius_of_ge_r2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.00861v1`), Section 2.1:
- `\label{eq:linear_cons}`: `continuousTrustRegionHolds`, `continuousTrustRegionHolds_l2_ball`.
- `\label{eq:FOH_dyn}`--`\label{eq:linMatrices_end}`: `fohWeightMinus`, `fohWeightPlus`,
  `fohControl`, `fohMatricesOfTransition`, `fohDefect_eq_zero_of_hasDerivAt`,
  `fohMatricesOfTransition_zero_drift`.
- `\label{prob:1}`, `\label{eq:JJ}`--`\label{eq:RR}`: `discreteSCPCost`,
  `IsDiscreteSCPFeasible`, `exists_isDiscreteSCPFeasible_reference`.
- Line 177, `\label{eq:R}`: `scpSuccessCriterion`, `scpUnsuccessfulCriterion`,
  `meritRatio`, `isSCPStepAccepted`, `updateTrustRegionRadius`, `updateTrustRegionRadius_pos`.

## Formalization Notes

None. Routine formalization notes: in `\label{eq:JJ}`--\label{eq:defects}`, the summation upper
limit is indexed over all $N+1$ grid nodes $k \in \{0, \dots, N\}$ and $N$ segments
$k \in \{0, \dots, N-1\}$; and `\label{eq:R}` uses $r_0 \le r < r_1$ for acceptance (matching
Algorithm 1 line 474, whereas line 192 prose writes $r \le r_0$).
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2609_00861

/-! ### 1. Continuous $\ell_1$ trust-region constraint (Section 2.1, Eq. 4e) -/

section ContinuousTrustRegion

/-- Pointwise continuous $\ell_1$ trust-region constraint
$\|\mathbf{x} - \bar{\mathbf{x}}\|_1 + \tau \|\mathbf{u} - \bar{\mathbf{u}}\|_1 \le R$
from Eq. (4e). -/
noncomputable def continuousTrustRegionHolds (tau R : ℝ) (xBar x : Fin 5 → ℝ)
    (uBar u : Fin 2 → ℝ) : Prop :=
  l1Norm (x - xBar) + tau * l1Norm (u - uBar) ≤ R

lemma continuousTrustRegionHolds_def (tau R : ℝ) (xBar x : Fin 5 → ℝ) (uBar u : Fin 2 → ℝ) :
    continuousTrustRegionHolds tau R xBar x uBar u =
      (l1Norm (x - xBar) + tau * l1Norm (u - uBar) ≤ R) := rfl

@[simp, grind =] lemma continuousTrustRegionHolds_iff (tau R : ℝ) (xBar x : Fin 5 → ℝ)
    (uBar u : Fin 2 → ℝ) :
    continuousTrustRegionHolds tau R xBar x uBar u ↔
      l1Norm (x - xBar) + tau * l1Norm (u - uBar) ≤ R := Iff.rfl

/-- Any reference pair `(xBar, uBar)` satisfies `continuousTrustRegionHolds` when `0 ≤ R`. -/
theorem continuousTrustRegionHolds_self (tau : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (xBar : Fin 5 → ℝ) (uBar : Fin 2 → ℝ) :
    continuousTrustRegionHolds tau R xBar xBar uBar uBar := by
  simp [continuousTrustRegionHolds_iff, hR]

/-- For `0 ≤ tau`, the $\ell_1$ trust-region bound implies the corresponding $\ell_2$ bound. -/
theorem continuousTrustRegionHolds_l2_ball {tau R : ℝ} (htau : 0 ≤ tau)
    {xBar x : Fin 5 → ℝ} {uBar u : Fin 2 → ℝ}
    (h : continuousTrustRegionHolds tau R xBar x uBar u) :
    l2Norm (x - xBar) + tau * l2Norm (u - uBar) ≤ R := by
  rw [continuousTrustRegionHolds_iff] at h
  have hx := l2Norm_le_l1Norm (x - xBar)
  have hu := mul_le_mul_of_nonneg_left (l2Norm_le_l1Norm (u - uBar)) htau
  linarith

end ContinuousTrustRegion

/-! ### 2. First-order hold (FOH) interpolation and state transition integration (Eqs. 5–10) -/

section FOHIntegration

/-- Left FOH affine basis function $\lambda^-(t) = (t_{k+1} - t) / (t_{k+1} - t_k)$. -/
noncomputable def fohWeightMinus (tk tk1 t : ℝ) : ℝ := (tk1 - t) / (tk1 - tk)
lemma fohWeightMinus_def (tk tk1 t : ℝ) :
    fohWeightMinus tk tk1 t = (tk1 - t) / (tk1 - tk) := rfl
@[simp, grind =] lemma fohWeightMinus_apply (tk tk1 t : ℝ) :
    fohWeightMinus tk tk1 t = (tk1 - t) / (tk1 - tk) := rfl

/-- Right FOH affine basis function $\lambda^+(t) = (t - t_k) / (t_{k+1} - t_k)$. -/
noncomputable def fohWeightPlus (tk tk1 t : ℝ) : ℝ := (t - tk) / (tk1 - tk)
lemma fohWeightPlus_def (tk tk1 t : ℝ) :
    fohWeightPlus tk tk1 t = (t - tk) / (tk1 - tk) := rfl
@[simp, grind =] lemma fohWeightPlus_apply (tk tk1 t : ℝ) :
    fohWeightPlus tk tk1 t = (t - tk) / (tk1 - tk) := rfl

/-- Partition-of-unity identity $\lambda^-(t) + \lambda^+(t) = 1$ for $t_k \ne t_{k+1}$. -/
theorem fohWeightMinus_add_fohWeightPlus {tk tk1 : ℝ} (hne : tk ≠ tk1) (t : ℝ) :
    fohWeightMinus tk tk1 t + fohWeightPlus tk tk1 t = 1 := by
  have hden : tk1 - tk ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  rw [fohWeightMinus_apply, fohWeightPlus_apply, ← add_div, sub_add_sub_cancel, div_self hden]

/-- Boundary evaluations of $\lambda^-$ and $\lambda^+$ at $t_k$ and $t_{k+1}$. -/
theorem fohWeightMinus_left {tk tk1 : ℝ} (hne : tk ≠ tk1) :
    fohWeightMinus tk tk1 tk = 1 :=
  div_self (sub_ne_zero.mpr (Ne.symm hne))

theorem fohWeightPlus_left (tk tk1 : ℝ) : fohWeightPlus tk tk1 tk = 0 := by
  simp [fohWeightPlus_apply]

theorem fohWeightMinus_right (tk tk1 : ℝ) : fohWeightMinus tk tk1 tk1 = 0 := by
  simp [fohWeightMinus_apply]

theorem fohWeightPlus_right {tk tk1 : ℝ} (hne : tk ≠ tk1) :
    fohWeightPlus tk tk1 tk1 = 1 :=
  div_self (sub_ne_zero.mpr (Ne.symm hne))

/-- Nonnegativity and unit-interval bounds on $\lambda^-(t), \lambda^+(t)$ for
$t \in [t_k, t_{k+1}]$. -/
theorem fohWeightMinus_mem_Icc {tk tk1 t : ℝ} (hlt : tk < tk1) (ht : t ∈ Set.Icc tk tk1) :
    fohWeightMinus tk tk1 t ∈ Set.Icc (0 : ℝ) 1 := by
  have hden : 0 < tk1 - tk := sub_pos.mpr hlt
  exact ⟨div_nonneg (sub_nonneg.mpr ht.2) hden.le, (div_le_one hden).mpr (by linarith [ht.1])⟩

theorem fohWeightPlus_mem_Icc {tk tk1 t : ℝ} (hlt : tk < tk1) (ht : t ∈ Set.Icc tk tk1) :
    fohWeightPlus tk tk1 t ∈ Set.Icc (0 : ℝ) 1 := by
  have hden : 0 < tk1 - tk := sub_pos.mpr hlt
  exact ⟨div_nonneg (sub_nonneg.mpr ht.1) hden.le, (div_le_one hden).mpr (by linarith [ht.2])⟩

/-- First-order hold (FOH) piecewise-affine control interpolation
$\mathbf{u}(t) = \lambda^-(t)\mathbf{u}_k + \lambda^+(t)\mathbf{u}_{k+1}$ from Eq. (5). -/
noncomputable def fohControl (tk tk1 : ℝ) (uk uk1 : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  fohWeightMinus tk tk1 t • uk + fohWeightPlus tk tk1 t • uk1
lemma fohControl_def (tk tk1 : ℝ) (uk uk1 : Fin 2 → ℝ) (t : ℝ) :
    fohControl tk tk1 uk uk1 t =
      fohWeightMinus tk tk1 t • uk + fohWeightPlus tk tk1 t • uk1 := rfl
@[simp, grind =] lemma fohControl_apply (tk tk1 : ℝ) (uk uk1 : Fin 2 → ℝ) (t : ℝ) (j : Fin 2) :
    fohControl tk tk1 uk uk1 t j =
      fohWeightMinus tk tk1 t * uk j + fohWeightPlus tk tk1 t * uk1 j := rfl

/-- Endpoint interpolation `fohControl tk tk1 uk uk1 tk = uk` for `tk ≠ tk1`. -/
theorem fohControl_left {tk tk1 : ℝ} (hne : tk ≠ tk1) (uk uk1 : Fin 2 → ℝ) :
    fohControl tk tk1 uk uk1 tk = uk := by
  rw [fohControl_def, fohWeightMinus_left hne, fohWeightPlus_left, one_smul, zero_smul, add_zero]

/-- Endpoint interpolation `fohControl tk tk1 uk uk1 tk1 = uk1` for `tk ≠ tk1`. -/
theorem fohControl_right {tk tk1 : ℝ} (hne : tk ≠ tk1) (uk uk1 : Fin 2 → ℝ) :
    fohControl tk tk1 uk uk1 tk1 = uk1 := by
  rw [fohControl_def, fohWeightMinus_right, fohWeightPlus_right hne, zero_smul, one_smul, zero_add]

/-- Constant control nodes yield a constant FOH control on $[t_k, t_{k+1}]$. -/
theorem fohControl_const {tk tk1 : ℝ} (hne : tk ≠ tk1) (u : Fin 2 → ℝ) (t : ℝ) :
    fohControl tk tk1 u u t = u := by
  rw [fohControl_def, ← add_smul, fohWeightMinus_add_fohWeightPlus hne t, one_smul]

/-- Discrete-time FOH matrices $(\hat{A}_k, \hat{B}_k^-, \hat{B}_k^+, \mathbf{q}_k)$ defined by
the state-transition integrals in Eqs. (7)–(10)
(`\label{eq:linMatrices_0}`--`\label{eq:linMatrices_end}`). -/
noncomputable def fohMatricesOfTransition (tk tk1 : ℝ)
    (Phi Psi : ℝ → Matrix (Fin 5) (Fin 5) ℝ)
    (B : ℝ → Matrix (Fin 5) (Fin 2) ℝ) (c : ℝ → Fin 5 → ℝ) : FOHMatrices where
  Ahat := Phi tk1
  BhatMinus := Phi tk1 * Matrix.of fun i j ↦
    ∫ t in tk..tk1, (Psi t * B t) i j * fohWeightMinus tk tk1 t
  BhatPlus := Phi tk1 * Matrix.of fun i j ↦
    ∫ t in tk..tk1, (Psi t * B t) i j * fohWeightPlus tk tk1 t
  qVec := Phi tk1 *ᵥ fun i ↦ ∫ t in tk..tk1, (Psi t *ᵥ c t) i

private lemma hasDerivAt_psi_mulVec {tk tk1 : ℝ}
    {Psi : ℝ → Matrix (Fin 5) (Fin 5) ℝ} {A : ℝ → Matrix (Fin 5) (Fin 5) ℝ}
    {B : ℝ → Matrix (Fin 5) (Fin 2) ℝ} {c x : ℝ → Fin 5 → ℝ}
    {uk uk1 : Fin 2 → ℝ} {t : ℝ}
    (hPsi : HasDerivAt Psi (-Psi t * A t) t)
    (hx : HasDerivAt x (A t *ᵥ x t + B t *ᵥ fohControl tk tk1 uk uk1 t + c t) t)
    (i : Fin 5) :
    HasDerivAt (fun s ↦ (Psi s *ᵥ x s) i)
      ((∑ j : Fin 2, (Psi t * B t) i j * fohWeightMinus tk tk1 t * uk j) +
        (∑ j : Fin 2, (Psi t * B t) i j * fohWeightPlus tk tk1 t * uk1 j) +
        (Psi t *ᵥ c t) i) t := by
  have hcoord : ∀ l : Fin 5,
      HasDerivAt (fun s ↦ Psi s i l * x s l)
        ((-Psi t * A t) i l * x t l +
          Psi t i l * (A t *ᵥ x t + B t *ᵥ fohControl tk tk1 uk uk1 t + c t) l) t := fun l ↦
    HasDerivAt.mul (hasDerivAt_pi.mp (hasDerivAt_pi.mp hPsi i) l) (hasDerivAt_pi.mp hx l)
  have hsum : HasDerivAt (fun s ↦ ∑ l : Fin 5, Psi s i l * x s l)
      (∑ l : Fin 5, ((-Psi t * A t) i l * x t l +
        Psi t i l * (A t *ᵥ x t + B t *ᵥ fohControl tk tk1 uk uk1 t + c t) l)) t :=
    HasDerivAt.fun_sum fun l _ ↦ hcoord l
  refine hsum.congr_deriv ?_
  have hcancel : (∑ l : Fin 5, (-Psi t * A t) i l * x t l) +
      (∑ l : Fin 5, Psi t i l * (A t *ᵥ x t) l) = 0 := by
    simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Finset.sum_mul, Finset.mul_sum, neg_mul, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    exact neg_add_eq_zero.mpr
      (Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring)
  have hB : (∑ l : Fin 5, Psi t i l * (B t *ᵥ fohControl tk tk1 uk uk1 t) l) =
      (∑ j : Fin 2, (Psi t * B t) i j * fohWeightMinus tk tk1 t * uk j) +
        (∑ j : Fin 2, (Psi t * B t) i j * fohWeightPlus tk tk1 t * uk1 j) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, fohControl_apply,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hc : (∑ l : Fin 5, Psi t i l * c t l) = (Psi t *ᵥ c t) i := rfl
  have hsplit : (∑ l : Fin 5, ((-Psi t * A t) i l * x t l +
      Psi t i l * (A t *ᵥ x t + B t *ᵥ fohControl tk tk1 uk uk1 t + c t) l)) =
      ((∑ l : Fin 5, (-Psi t * A t) i l * x t l) + (∑ l : Fin 5, Psi t i l * (A t *ᵥ x t) l)) +
        (∑ l : Fin 5, Psi t i l * (B t *ᵥ fohControl tk tk1 uk uk1 t) l) +
        (∑ l : Fin 5, Psi t i l * c t l) := by
    simp only [Pi.add_apply, mul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hsplit, hcancel, zero_add, hB, hc]

/-- **Exact Variation-of-Constants FOH Integration Theorem (Section 2.1, Eqs. 5–10)**:
if $\Psi(t) = \Phi(t_k, t)^{-1}$ solves $\dot{\Psi}(t) = -\Psi(t) A(t)$ with $\Psi(t_k) = I_5$
and $\Phi(t_{k+1})\Psi(t_{k+1}) = I_5$, then every trajectory $\mathbf{x}(t)$ solving the
linearized FOH ODE (Eq. 5) on $[t_k, t_{k+1}]$ satisfies the exact discrete-time defect equation
`fohDefect (fohMatricesOfTransition tk tk1 Phi Psi B c) (x tk) (x tk1) uk uk1 0 = 0` (Eq. 6). -/
theorem fohDefect_eq_zero_of_hasDerivAt {tk tk1 : ℝ} (htk : tk ≤ tk1)
    {Phi Psi : ℝ → Matrix (Fin 5) (Fin 5) ℝ} {A : ℝ → Matrix (Fin 5) (Fin 5) ℝ}
    {B : ℝ → Matrix (Fin 5) (Fin 2) ℝ} {c x : ℝ → Fin 5 → ℝ} {uk uk1 : Fin 2 → ℝ}
    (hPsi_init : Psi tk = 1) (hPhi_inv : Phi tk1 * Psi tk1 = 1)
    (hPsi_deriv : ∀ t ∈ Set.Icc tk tk1, HasDerivAt Psi (-Psi t * A t) t)
    (hx_deriv : ∀ t ∈ Set.Icc tk tk1,
      HasDerivAt x (A t *ᵥ x t + B t *ᵥ fohControl tk tk1 uk uk1 t + c t) t)
    (hIntMinus : ∀ i j, IntervalIntegrable
      (fun t ↦ (Psi t * B t) i j * fohWeightMinus tk tk1 t) MeasureTheory.volume tk tk1)
    (hIntPlus : ∀ i j, IntervalIntegrable
      (fun t ↦ (Psi t * B t) i j * fohWeightPlus tk tk1 t) MeasureTheory.volume tk tk1)
    (hIntC : ∀ i, IntervalIntegrable (fun t ↦ (Psi t *ᵥ c t) i) MeasureTheory.volume tk tk1) :
    fohDefect (fohMatricesOfTransition tk tk1 Phi Psi B c) (x tk) (x tk1) uk uk1 0 = 0 := by
  have hPsi_eq : ∀ i : Fin 5,
      (Psi tk1 *ᵥ x tk1) i - (Psi tk *ᵥ x tk) i =
        (∑ j : Fin 2, (∫ t in tk..tk1, (Psi t * B t) i j * fohWeightMinus tk tk1 t) * uk j) +
        (∑ j : Fin 2, (∫ t in tk..tk1, (Psi t * B t) i j * fohWeightPlus tk tk1 t) * uk1 j) +
        (∫ t in tk..tk1, (Psi t *ᵥ c t) i) := by
    intro i
    have hint1 : IntervalIntegrable
        (fun t ↦ ∑ j : Fin 2, (Psi t * B t) i j * fohWeightMinus tk tk1 t * uk j)
        MeasureTheory.volume tk tk1 :=
      IntervalIntegrable.sum Finset.univ fun j _ ↦ (hIntMinus i j).mul_const (uk j)
    have hint2 : IntervalIntegrable
        (fun t ↦ ∑ j : Fin 2, (Psi t * B t) i j * fohWeightPlus tk tk1 t * uk1 j)
        MeasureTheory.volume tk tk1 :=
      IntervalIntegrable.sum Finset.univ fun j _ ↦ (hIntPlus i j).mul_const (uk1 j)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hasDerivAt_psi_mulVec (hPsi_deriv t (Set.uIcc_of_le htk ▸ ht))
        (hx_deriv t (Set.uIcc_of_le htk ▸ ht)) i)
      ((hint1.add hint2).add (hIntC i))
    have hlin1 : (∫ t in tk..tk1, ∑ j : Fin 2,
        (Psi t * B t) i j * fohWeightMinus tk tk1 t * uk j) =
        ∑ j : Fin 2, (∫ t in tk..tk1, (Psi t * B t) i j * fohWeightMinus tk tk1 t) * uk j := by
      simp only [Fin.sum_univ_two]
      rw [intervalIntegral.integral_add ((hIntMinus i 0).mul_const _) ((hIntMinus i 1).mul_const _),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    have hlin2 : (∫ t in tk..tk1, ∑ j : Fin 2,
        (Psi t * B t) i j * fohWeightPlus tk tk1 t * uk1 j) =
        ∑ j : Fin 2, (∫ t in tk..tk1, (Psi t * B t) i j * fohWeightPlus tk tk1 t) * uk1 j := by
      simp only [Fin.sum_univ_two]
      rw [intervalIntegral.integral_add ((hIntPlus i 0).mul_const _) ((hIntPlus i 1).mul_const _),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    rw [intervalIntegral.integral_add (hint1.add hint2) (hIntC i),
      intervalIntegral.integral_add hint1 hint2, hlin1, hlin2] at hftc
    exact hftc.symm
  have hPsi_vec : Psi tk1 *ᵥ x tk1 = x tk +
      (Matrix.of fun i j ↦ ∫ t in tk..tk1, (Psi t * B t) i j * fohWeightMinus tk tk1 t) *ᵥ uk +
      (Matrix.of fun i j ↦ ∫ t in tk..tk1, (Psi t * B t) i j * fohWeightPlus tk tk1 t) *ᵥ uk1 +
      fun i ↦ ∫ t in tk..tk1, (Psi t *ᵥ c t) i := by
    ext i
    have hi := hPsi_eq i
    rw [hPsi_init, Matrix.one_mulVec] at hi
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply] at hi ⊢
    linarith
  rw [fohDefect_eq_zero_iff]
  calc
    x tk1 = (1 : Matrix (Fin 5) (Fin 5) ℝ) *ᵥ x tk1 := (Matrix.one_mulVec _).symm
    _ = (Phi tk1 * Psi tk1) *ᵥ x tk1 := by rw [hPhi_inv]
    _ = Phi tk1 *ᵥ (Psi tk1 *ᵥ x tk1) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = (fohMatricesOfTransition tk tk1 Phi Psi B c).Ahat *ᵥ x tk +
          (fohMatricesOfTransition tk tk1 Phi Psi B c).BhatMinus *ᵥ uk +
          (fohMatricesOfTransition tk tk1 Phi Psi B c).BhatPlus *ᵥ uk1 +
          (fohMatricesOfTransition tk tk1 Phi Psi B c).qVec + 0 := by
      rw [hPsi_vec]
      simp only [fohMatricesOfTransition, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_zero]

/-- Closed-form trapezoidal FOH matrices for zero drift (`A = 0`) and constant `(B, c)`. -/
theorem fohMatricesOfTransition_zero_drift {tk tk1 : ℝ} (hne : tk ≠ tk1)
    (B : Matrix (Fin 5) (Fin 2) ℝ) (c : Fin 5 → ℝ) :
    fohMatricesOfTransition tk tk1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ B) (fun _ ↦ c) =
      { Ahat := 1
        BhatMinus := ((tk1 - tk) / 2) • B
        BhatPlus := ((tk1 - tk) / 2) • B
        qVec := (tk1 - tk) • c } := by
  have hden : tk1 - tk ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hint_m : ∫ t in tk..tk1, fohWeightMinus tk tk1 t = (tk1 - tk) / 2 := by
    have hd : ∀ t ∈ Set.uIcc tk tk1,
        HasDerivAt (fun s ↦ -((tk1 - s) ^ 2 / (2 * (tk1 - tk)))) (fohWeightMinus tk tk1 t) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ tk1 - s) (-1) t :=
        ((hasDerivAt_const t tk1).sub (hasDerivAt_id t)).congr_deriv (by ring)
      have h2 := ((HasDerivAt.pow h1 2).div_const (2 * (tk1 - tk))).neg
      refine h2.congr_deriv ?_
      rw [fohWeightMinus_apply]
      field_simp [hden]; ring
    have hcont : Continuous (fohWeightMinus tk tk1) := by
      unfold fohWeightMinus; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable tk tk1)]
    field_simp [hden]; ring
  have hint_p : ∫ t in tk..tk1, fohWeightPlus tk tk1 t = (tk1 - tk) / 2 := by
    have hd : ∀ t ∈ Set.uIcc tk tk1,
        HasDerivAt (fun s ↦ (s - tk) ^ 2 / (2 * (tk1 - tk))) (fohWeightPlus tk tk1 t) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ s - tk) 1 t :=
        ((hasDerivAt_id t).sub (hasDerivAt_const t tk)).congr_deriv (by ring)
      have h2 := (HasDerivAt.pow h1 2).div_const (2 * (tk1 - tk))
      refine h2.congr_deriv ?_
      rw [fohWeightPlus_apply]
      field_simp [hden]; ring
    have hcont : Continuous (fohWeightPlus tk tk1) := by
      unfold fohWeightPlus; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable tk tk1)]
    field_simp [hden]; ring
  ext <;> simp only [fohMatricesOfTransition, Matrix.of_apply, Matrix.one_mul, Matrix.one_mulVec,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, hint_m, hint_p,
    Matrix.smul_apply, Pi.smul_apply, smul_eq_mul] <;> ring

end FOHIntegration

/-! ### 3. Discrete SCP Problem 1, stopping criteria, and trust-region update (Eqs. 11a–13) -/

section DiscreteSCPProblem1

/-- Discrete SCP Problem 1 objective functional from Eq. (11a):
$-w_N + \sum_{k=0}^N \kappa \|\boldsymbol{\nu}_k\|_1 + \sum_{k=0}^N \theta \max(0, \eta_k)$. -/
noncomputable def discreteSCPCost (kappa theta : ℝ) {N : ℕ}
    (x : Fin (N + 1) → Fin 5 → ℝ) (nu : Fin (N + 1) → Fin 5 → ℝ)
    (eta : Fin (N + 1) → ℝ) : ℝ :=
  -vecLogMass (x (Fin.last N)) +
    (∑ k : Fin (N + 1), kappa * l1Norm (nu k)) +
    (∑ k : Fin (N + 1), theta * max 0 (eta k))

lemma discreteSCPCost_def (kappa theta : ℝ) {N : ℕ}
    (x : Fin (N + 1) → Fin 5 → ℝ) (nu : Fin (N + 1) → Fin 5 → ℝ)
    (eta : Fin (N + 1) → ℝ) :
    discreteSCPCost kappa theta x nu eta =
      -vecLogMass (x (Fin.last N)) +
        (∑ k : Fin (N + 1), kappa * l1Norm (nu k)) +
        (∑ k : Fin (N + 1), theta * max 0 (eta k)) := rfl

/-- When virtual controls vanish (`nu = 0` and `eta ≤ 0`), `discreteSCPCost` equals `-w_N`. -/
theorem discreteSCPCost_zero_virtual (kappa theta : ℝ) {N : ℕ}
    (x : Fin (N + 1) → Fin 5 → ℝ) {eta : Fin (N + 1) → ℝ} (heta : ∀ k, eta k ≤ 0) :
    discreteSCPCost kappa theta x 0 eta = -vecLogMass (x (Fin.last N)) := by
  rw [discreteSCPCost_def]
  have h1 : (∑ k : Fin (N + 1), kappa * l1Norm ((0 : Fin (N + 1) → Fin 5 → ℝ) k)) = 0 := by simp
  have h2 : (∑ k : Fin (N + 1), theta * max 0 (eta k)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [max_eq_left (heta k)]
  rw [h1, h2, add_zero, add_zero]

/-- For `0 ≤ kappa` and `0 ≤ theta`, `-w_N ≤ discreteSCPCost kappa theta x nu eta`. -/
theorem neg_wN_le_discreteSCPCost {kappa theta : ℝ} (hkappa : 0 ≤ kappa) (htheta : 0 ≤ theta)
    {N : ℕ} (x : Fin (N + 1) → Fin 5 → ℝ) (nu : Fin (N + 1) → Fin 5 → ℝ)
    (eta : Fin (N + 1) → ℝ) :
    -vecLogMass (x (Fin.last N)) ≤ discreteSCPCost kappa theta x nu eta := by
  rw [discreteSCPCost_def]
  have h1 : 0 ≤ ∑ k : Fin (N + 1), kappa * l1Norm (nu k) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg hkappa (l1Norm_nonneg _)
  have h2 : 0 ≤ ∑ k : Fin (N + 1), theta * max 0 (eta k) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg htheta (le_max_left 0 _)
  linarith

/-- Discrete SCP Problem 1 feasibility predicate (`\label{prob:1}`, Eqs. 11b–11d):
prescribed initial state $\mathbf{x}_0$ and terminal boundary $(\mathbf{r}_f, \mathbf{v}_f)$,
zero FOH defects $\Delta_k = \mathbf{0}$, linearized thrust limits with relaxation $\eta_k$, and
discrete $\ell_1$ trust-region constraint with radius $R$. -/
structure IsDiscreteSCPFeasible (spec : TransferSpec) (trSpec : TrustRegionSpec) {N : ℕ}
    (M : Fin N → FOHMatrices) (xBar : Fin (N + 1) → Fin 5 → ℝ)
    (uBar : Fin (N + 1) → Fin 2 → ℝ) (R : ℝ)
    (x : Fin (N + 1) → Fin 5 → ℝ) (u : Fin (N + 1) → Fin 2 → ℝ)
    (nu : Fin (N + 1) → Fin 5 → ℝ) (eta : Fin (N + 1) → ℝ) : Prop where
  /-- Initial state boundary condition $\mathbf{x}_0 = \mathbf{x}(t_0)$. -/
  init_state : x 0 = initState spec
  /-- Terminal position boundary condition $\mathbf{r}_N = \mathbf{r}_f$. -/
  final_pos : vecPos (x (Fin.last N)) = spec.rf
  /-- Terminal velocity boundary condition $\mathbf{v}_N = \mathbf{v}_f$. -/
  final_vel : vecVel (x (Fin.last N)) = spec.vf
  /-- Discrete FOH dynamical defect equations $\Delta_k = \mathbf{0}$ (Eq. 11b). -/
  defect_eq_zero : ∀ k : Fin N,
    fohDefect (M k) (x k.castSucc) (x k.succ) (u k.castSucc) (u k.succ) (nu k.castSucc) = 0
  /-- Nonnegativity of scaled thrust $\Gamma_k \ge 0$ (Eq. 11c). -/
  thrust_nonneg : ∀ k : Fin (N + 1), 0 ≤ controlGamma (u k)
  /-- Relaxed linearized thrust upper bound (Eq. 11c). -/
  thrust_le_lin : ∀ k : Fin (N + 1),
    controlGamma (u k) ≤
      linearizedThrustUpper spec.tMax (vecLogMass (xBar k)) (vecLogMass (x k)) + eta k
  /-- Discrete $\ell_1$ trust-region constraint (Eq. 11d). -/
  trust_region :
    (∑ k : Fin (N + 1), l1Norm (x k - xBar k)) +
      trSpec.tau * (∑ k : Fin (N + 1), l1Norm (u k - uBar k)) ≤ R

/-- **Artificial Infeasibility Recovery Theorem**: any reference trajectory `(xBar, uBar)`
matching the boundary conditions with `0 ≤ controlGamma (uBar k)` and `0 ≤ R` can be extended by
virtual controls `(nu, eta)` to satisfy `IsDiscreteSCPFeasible` (Section 2.1, line 139). -/
theorem exists_isDiscreteSCPFeasible_reference (spec : TransferSpec) (trSpec : TrustRegionSpec)
    {N : ℕ} (M : Fin N → FOHMatrices) {xBar : Fin (N + 1) → Fin 5 → ℝ}
    {uBar : Fin (N + 1) → Fin 2 → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hinit : xBar 0 = initState spec)
    (hrf : vecPos (xBar (Fin.last N)) = spec.rf)
    (hvf : vecVel (xBar (Fin.last N)) = spec.vf)
    (hGamma : ∀ k : Fin (N + 1), 0 ≤ controlGamma (uBar k)) :
    ∃ (nu : Fin (N + 1) → Fin 5 → ℝ) (eta : Fin (N + 1) → ℝ),
      IsDiscreteSCPFeasible spec trSpec M xBar uBar R xBar uBar nu eta := by
  let nu : Fin (N + 1) → Fin 5 → ℝ := Fin.lastCases 0 fun k ↦
    fohDefect (M k) (xBar k.castSucc) (xBar k.succ) (uBar k.castSucc) (uBar k.succ) 0
  let eta : Fin (N + 1) → ℝ := fun k ↦
    max 0 (controlGamma (uBar k) - logMassThrustBound spec.tMax (vecLogMass (xBar k)))
  refine ⟨nu, eta, hinit, hrf, hvf, fun k ↦ ?_, hGamma, fun k ↦ ?_, by simp [hR]⟩
  · have hnu_k : nu k.castSucc =
        fohDefect (M k) (xBar k.castSucc) (xBar k.succ) (uBar k.castSucc) (uBar k.succ) 0 :=
      Fin.lastCases_castSucc k
    rw [hnu_k, ← fohDefect_sub_nuk, sub_self]
  · rw [linearizedThrustUpper_self]
    linarith [le_max_right (0 : ℝ)
      (controlGamma (uBar k) - logMassThrustBound spec.tMax (vecLogMass (xBar k)))]

/-- Successful SCP termination criterion from Section 2.1 (line 177):
$\|\mathbf{c}(\mathbf{x}, \mathbf{u})\|_\infty \le \varepsilon_c$ and
$\bar{w}_N - w_N \le \varepsilon_w$. -/
def scpSuccessCriterion (trSpec : TrustRegionSpec) (violInf wBarN wN : ℝ) : Prop :=
  violInf ≤ trSpec.epsC ∧ wBarN - wN ≤ trSpec.epsW

/-- Unsuccessful SCP termination criterion from Section 2.1 (line 177):
$\|\bar{\mathbf{x}} - \mathbf{x}\|_1 \le \varepsilon_x$ or $R \le \varepsilon_R$. -/
noncomputable def scpUnsuccessfulCriterion (trSpec : TrustRegionSpec) {N : ℕ}
    (xBar x : Fin (N + 1) → Fin 5 → ℝ) (R : ℝ) : Prop :=
  (∑ k : Fin (N + 1), l1Norm (xBar k - x k)) ≤ trSpec.epsX ∨ R ≤ trSpec.epsR

/-- Actual-to-predicted cost reduction ratio $r = (\bar{\phi} - \phi) / (\bar{\phi} - \varphi)$
from Eq. (12). -/
noncomputable def meritRatio (phiBar phi varphi : ℝ) : ℝ :=
  (phiBar - phi) / (phiBar - varphi)
lemma meritRatio_def (phiBar phi varphi : ℝ) :
    meritRatio phiBar phi varphi = (phiBar - phi) / (phiBar - varphi) := rfl
@[simp, grind =] lemma meritRatio_apply (phiBar phi varphi : ℝ) :
    meritRatio phiBar phi varphi = (phiBar - phi) / (phiBar - varphi) := rfl

/-- SCP step-acceptance predicate $r_0 \le r$ matching Eq. (13) and
Algorithm 1 (line 474). -/
def isSCPStepAccepted (trSpec : TrustRegionSpec) (r : ℝ) : Prop := trSpec.r0 ≤ r
lemma isSCPStepAccepted_def (trSpec : TrustRegionSpec) (r : ℝ) :
    isSCPStepAccepted trSpec r = (trSpec.r0 ≤ r) := rfl
@[simp, grind =] lemma isSCPStepAccepted_iff (trSpec : TrustRegionSpec) (r : ℝ) :
    isSCPStepAccepted trSpec r ↔ trSpec.r0 ≤ r := Iff.rfl

/-- Trust-region radius update rule from Eq. (13):
contracts by $1/a$ when $r < r_1$, stays unchanged when $r_1 \le r < r_2$, and expands by $b$
when $r \ge r_2$. -/
noncomputable def updateTrustRegionRadius (trSpec : TrustRegionSpec) (R r : ℝ) : ℝ :=
  if r < trSpec.r1 then R / trSpec.a
  else if r < trSpec.r2 then R
  else trSpec.b * R

lemma updateTrustRegionRadius_def (trSpec : TrustRegionSpec) (R r : ℝ) :
    updateTrustRegionRadius trSpec R r =
      if r < trSpec.r1 then R / trSpec.a else if r < trSpec.r2 then R else trSpec.b * R := rfl

/-- Strict positivity of $R$ is preserved by `updateTrustRegionRadius` for every ratio
$r \in \mathbb{R}$ under any admissible `TrustRegionSpec`. -/
theorem updateTrustRegionRadius_pos {trSpec : TrustRegionSpec}
    (hadm : IsAdmissibleTrustRegionSpec trSpec) {R : ℝ} (hR : 0 < R) (r : ℝ) :
    0 < updateTrustRegionRadius trSpec R r := by
  rw [updateTrustRegionRadius_def]
  split_ifs
  · exact div_pos hR hadm.a_pos
  · exact hR
  · exact mul_pos hadm.b_pos hR

/-- When $r < r_1$ and $0 < R$, `updateTrustRegionRadius` strictly contracts $R$. -/
theorem updateTrustRegionRadius_lt_of_lt_r1 {trSpec : TrustRegionSpec}
    (hadm : IsAdmissibleTrustRegionSpec trSpec) {R r : ℝ} (hR : 0 < R) (hr : r < trSpec.r1) :
    updateTrustRegionRadius trSpec R r < R := by
  rw [updateTrustRegionRadius_def]
  split_ifs
  exact div_lt_self hR hadm.one_lt_a

/-- When $r_1 \le r < r_2$, `updateTrustRegionRadius` leaves $R$ unchanged. -/
theorem updateTrustRegionRadius_eq_of_mem_Ico {trSpec : TrustRegionSpec} (R : ℝ) {r : ℝ}
    (hr1 : trSpec.r1 ≤ r) (hr2 : r < trSpec.r2) :
    updateTrustRegionRadius trSpec R r = R := by
  rw [updateTrustRegionRadius_def]
  split_ifs <;> linarith

/-- When $r_2 \le r$ and $0 < R$, `updateTrustRegionRadius` strictly expands $R$. -/
theorem lt_updateTrustRegionRadius_of_ge_r2 {trSpec : TrustRegionSpec}
    (hadm : IsAdmissibleTrustRegionSpec trSpec) {R r : ℝ} (hR : 0 < R) (hr : trSpec.r2 ≤ r) :
    R < updateTrustRegionRadius trSpec R r := by
  have hr1 : ¬ r < trSpec.r1 := not_lt.mpr (hadm.r1_lt_r2.le.trans hr)
  rw [updateTrustRegionRadius_def]
  split_ifs with h1
  · linarith
  · exact lt_mul_of_one_lt_left hR hadm.one_lt_b

end DiscreteSCPProblem1

end Papers.arxiv_2609_00861
