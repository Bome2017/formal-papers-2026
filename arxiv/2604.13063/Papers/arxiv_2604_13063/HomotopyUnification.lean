module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hang Xu, "From Weak Nonlinear Perturbation
   to the Homotopy Analysis Method: A Rigorous Derivation and Theoretical Unification",
   arXiv:2604.13063 (v1), https://arxiv.org/abs/2604.13063. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13063.PerturbationFormulation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Homotopy Unification: HPM as a Special Case of HAM

This module formalizes Section 5 ("Proof of HPM as a Special Case of HAM") of `arXiv:2604.13063v1`
under standard Lean axioms. We define the canonical HAM zeroth-order deformation operator
`hamZerothOrder`, prove its endpoint equivalence at `p = 1` (both for unit auxiliary multipliers
and for real-analytic multipliers on preconnected open domains via the identity theorem) and linear
reference recovery at `p = 0`, formalize He's Homotopy Perturbation Method (HPM) operator
`hpmHomotopy`, verify every intermediate step of the parameter specialization `L_opt = L`,
`hbar = -1`, `H = 1`, derive both the HAM `k`-th order deformation equations and the HPM `k`-th
order recursive equations for every `k ≥ 1`, establish exact equivalence of the higher-order
equations and Taylor solution expansions for all `k ≥ 1` under injectivity of `L` alone, and prove
degrees-of-freedom strictness showing that HAM strictly enlarges the HPM deformation family.

## Main declarations

* `Papers.arxiv_2604_13063.hamZerothOrder`,
  `Papers.arxiv_2604_13063.hamZerothOrder_eq_homotopyOp`,
  `Papers.arxiv_2604_13063.hamZerothOrder_eq_zero_iff`: canonical HAM zeroth-order deformation
  operator and its identification with `homotopyOp` under `h = -hbar`.
* `Papers.arxiv_2604_13063.hamZerothOrder_one_eq_zero_iff`,
  `Papers.arxiv_2604_13063.hamZerothOrder_one_eq_zero_iff_of_analyticOnNhd`,
  `Papers.arxiv_2604_13063.hamZerothOrder_zero_eq_zero_iff`,
  `Papers.arxiv_2604_13063.hamZerothOrder_zero_eq_zero_iff_of_injective`: endpoint equivalence
  preservation at `p = 1` and solvable linear core at `p = 0`.
* `Papers.arxiv_2604_13063.hpmHomotopy`,
  `Papers.arxiv_2604_13063.hamZerothOrder_hpm_params_step1`,
  `Papers.arxiv_2604_13063.hamZerothOrder_hpm_params_step2`,
  `Papers.arxiv_2604_13063.hamZerothOrder_hpm_params_step3`,
  `Papers.arxiv_2604_13063.hamZerothOrder_specializes_to_hpm`,
  `Papers.arxiv_2604_13063.hpmHomotopy_zero_eq_hamZerothOrder_zero`,
  `Papers.arxiv_2604_13063.hpmHomotopy_zero_eq_zero_iff`: HPM operator, intermediate algebraic
  reductions, zeroth-order specialization of HAM to HPM, and coincidence of initial guesses at
  `p = 0`.
* `Papers.arxiv_2604_13063.taylorCoeff`, `Papers.arxiv_2604_13063.taylorPartialSum`,
  `Papers.arxiv_2604_13063.hamChi`, `Papers.arxiv_2604_13063.hamDeformationResidual`,
  `Papers.arxiv_2604_13063.ham_higher_order_deformation`: Liao's `k`-th order HAM deformation
  equation for all `k ≥ 1`.
* `Papers.arxiv_2604_13063.hpmRecursiveResidual`,
  `Papers.arxiv_2604_13063.hpm_higher_order_recursion`,
  `Papers.arxiv_2604_13063.ham_hpm_higher_order_residual_eq`,
  `Papers.arxiv_2604_13063.ham_hpm_higher_order_eq_iff`: He's `k`-th order HPM recursive equation
  and exact equivalence with HAM's `k`-th order deformation equation for every `k ≥ 1`.
* `Papers.arxiv_2604_13063.taylorCoeff_eq_of_hpm`,
  `Papers.arxiv_2604_13063.taylorCoeff_eq_of_ham_hpm`,
  `Papers.arxiv_2604_13063.taylorPartialSum_eq_of_ham_hpm`: equivalence of Taylor coefficients and
  partial-sum expansions for all `k ≥ 1` under injectivity of `L`.
* `Papers.arxiv_2604_13063.hamZerothOrder_ne_hpmHomotopy_of_hbar_ne`,
  `Papers.arxiv_2604_13063.exists_ham_zero_not_hpm_zero`,
  `Papers.arxiv_2604_13063.exists_ham_zero_not_hpm_zero_of_aux`,
  `Papers.arxiv_2604_13063.exists_ham_zero_not_hpm_zero_of_linear`: degrees-of-freedom strictness
  separating HAM (`hbar`, `H`, `L_opt`) from fixed HPM.

## Source correspondence

* Section 5, `eq:sec2_9`–`eq:sec2_10` and properties (1)–(2): `hamZerothOrder`,
  `hamZerothOrder_eq_homotopyOp`, `hamZerothOrder_one_eq_zero_iff`,
  `hamZerothOrder_one_eq_zero_iff_of_analyticOnNhd`, `hamZerothOrder_zero_eq_zero_iff`,
  `hamZerothOrder_zero_eq_zero_iff_of_injective` (`arXiv:2604.13063v1`).
* Section 5, `thm:app_hpm-ham-special` and `eq:app_sec4_1`–`eq:app_sec4_6`: `hpmHomotopy`,
  `hamZerothOrder_hpm_params_step1`, `hamZerothOrder_hpm_params_step2`,
  `hamZerothOrder_hpm_params_step3`, `hamZerothOrder_specializes_to_hpm`,
  `hpmHomotopy_zero_eq_hamZerothOrder_zero`, `hpmHomotopy_zero_eq_zero_iff` (`arXiv:2604.13063v1`).
* Section 5, lines 315–316 (higher-order deformation equations and series expansions for `k ≥ 1`):
  `ham_higher_order_deformation`, `hpm_higher_order_recursion`, `ham_hpm_higher_order_eq_iff`,
  `taylorCoeff_eq_of_ham_hpm`, `taylorPartialSum_eq_of_ham_hpm` (`arXiv:2604.13063v1`).
* Section 5, Table 1 (`tab:app_comparison`): `hamZerothOrder_ne_hpmHomotopy_of_hbar_ne`,
  `exists_ham_zero_not_hpm_zero`, `exists_ham_zero_not_hpm_zero_of_aux`,
  `exists_ham_zero_not_hpm_zero_of_linear` (`arXiv:2604.13063v1`).
-/

public section

open Filter Asymptotics
open scoped Topology BoundedContinuousFunction ContDiff

namespace Papers.arxiv_2604_13063

/-! ### Canonical HAM Zeroth-Order Deformation Operator and Endpoints -/

section HAMZerothOrder

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Module (↥Ω →ᵇ ℝ) Y]

/-- Canonical HAM zeroth-order deformation residual
`(1 - p) • L_opt (φ - u₀) - (p * hbar) • (H • F φ)`. -/
def hamZerothOrder (L_opt : X →L[ℝ] Y) (hbar : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y) (u₀ : X)
    (p : ℝ) (φ : X) : Y :=
  (1 - p) • L_opt (φ - u₀) - (p * hbar) • (H • F φ)

/-- Functional characterization of `hamZerothOrder`. -/
theorem hamZerothOrder_def (L_opt : X →L[ℝ] Y) (hbar : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y) (u₀ : X) :
    hamZerothOrder L_opt hbar H F u₀ =
      fun p φ ↦ (1 - p) • L_opt (φ - u₀) - (p * hbar) • (H • F φ) := by rfl

@[simp, grind =]
theorem hamZerothOrder_apply (L_opt : X →L[ℝ] Y) (hbar : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y) (u₀ : X)
    (p : ℝ) (φ : X) :
    hamZerothOrder L_opt hbar H F u₀ p φ =
      (1 - p) • L_opt (φ - u₀) - (p * hbar) • (H • F φ) := by rfl

/-- Under `h = -hbar`, `hamZerothOrder` coincides with `homotopyOp`. -/
theorem hamZerothOrder_eq_homotopyOp (L_opt : X →L[ℝ] Y) (hbar : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y)
    (u₀ : X) (p : ℝ) (φ : X) :
    hamZerothOrder L_opt hbar H F u₀ p φ = homotopyOp L_opt (-hbar) H F u₀ (p, φ) := by
  rw [hamZerothOrder_apply, homotopyOp_apply, mul_neg, neg_smul, sub_eq_add_neg]

/-- Vanishing of `hamZerothOrder` is equivalent to the balanced zeroth-order deformation equation
`(1 - p) • L_opt (φ - u₀) = (p * hbar) • (H • F φ)`. -/
theorem hamZerothOrder_eq_zero_iff (L_opt : X →L[ℝ] Y) (hbar : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y)
    (u₀ : X) (p : ℝ) (φ : X) :
    hamZerothOrder L_opt hbar H F u₀ p φ = 0 ↔
      (1 - p) • L_opt (φ - u₀) = (p * hbar) • (H • F φ) := by
  rw [hamZerothOrder_apply, sub_eq_zero]

/-- At `p = 1`, when `hbar ≠ 0` and `H : ↥Ω →ᵇ ℝ` is a unit, the HAM zeroth-order deformation
equation is equivalent to the original nonlinear equation `F φ = 0`. -/
theorem hamZerothOrder_one_eq_zero_iff [IsBoundedSMul (↥Ω →ᵇ ℝ) Y]
    [SMulCommClass ℝ (↥Ω →ᵇ ℝ) Y] (L_opt : X →L[ℝ] Y) {hbar : ℝ} (hhbar : hbar ≠ 0)
    {H : ↥Ω →ᵇ ℝ} (hH : IsUnit H) (F : X → Y) (u₀ φ : X) :
    hamZerothOrder L_opt hbar H F u₀ 1 φ = 0 ↔ F φ = 0 := by
  rw [hamZerothOrder_apply, sub_self, zero_smul, zero_sub, neg_eq_zero, one_mul]
  exact scaled_eq_zero_iff hhbar hH (F φ)

/-- Pointwise real-analytic endpoint equivalence at `p = 1` in `Y = ↥Ω →ᵇ ℝ`: on a preconnected
open domain `Ω`, if `hbar ≠ 0` and `H` agrees on `Ω` with a real-analytic function `H_fn` not
identically zero on `Ω`, then `hamZerothOrder L_opt hbar H F u₀ 1 φ = 0` iff `F φ = 0`. -/
theorem hamZerothOrder_one_eq_zero_iff_of_analyticOnNhd
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (L_opt : X →L[ℝ] (↥Ω →ᵇ ℝ)) {hbar : ℝ} (hhbar : hbar ≠ 0)
    {H : ↥Ω →ᵇ ℝ} {H_fn : EuclideanSpace ℝ (Fin n) → ℝ} (hH_ana : AnalyticOnNhd ℝ H_fn Ω)
    (hH_ne : ∃ r ∈ Ω, H_fn r ≠ 0) (hH_eq : ∀ r : ↥Ω, H r = H_fn r.1)
    (F : X → ↥Ω →ᵇ ℝ) (u₀ φ : X) :
    hamZerothOrder L_opt hbar H F u₀ 1 φ = 0 ↔ F φ = 0 := by
  rw [hamZerothOrder_apply, sub_self, zero_smul, zero_sub, neg_eq_zero, one_mul]
  have hpoint : hbar • (H • F φ) = 0 ↔ ∀ r : ↥Ω, hbar * H_fn r.1 * F φ r = 0 := by
    rw [BoundedContinuousFunction.ext_iff]
    refine forall_congr' fun r ↦ ?_
    change hbar * (H r * F φ r) = 0 ↔ hbar * H_fn r.1 * F φ r = 0
    rw [hH_eq r, mul_assoc]
  exact hpoint.trans (bcf_scaled_eq_zero_iff_of_analyticOnNhd hΩ_open hΩ_conn hhbar hH_ana hH_ne _)

/-- At `p = 0`, the HAM zeroth-order deformation equation reduces to the linear core
`L_opt (φ - u₀) = 0`. -/
theorem hamZerothOrder_zero_eq_zero_iff (L_opt : X →L[ℝ] Y) (hbar : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y)
    (u₀ φ : X) :
    hamZerothOrder L_opt hbar H F u₀ 0 φ = 0 ↔ L_opt (φ - u₀) = 0 := by
  rw [hamZerothOrder_apply, sub_zero, one_smul, zero_mul, zero_smul, sub_zero]

/-- When `L_opt` is injective, the unique solution of the HAM zeroth-order deformation equation at
`p = 0` is the initial guess `φ = u₀`. -/
theorem hamZerothOrder_zero_eq_zero_iff_of_injective {L_opt : X →L[ℝ] Y}
    (hL : Function.Injective L_opt) (hbar : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y) (u₀ φ : X) :
    hamZerothOrder L_opt hbar H F u₀ 0 φ = 0 ↔ φ = u₀ := by
  rw [hamZerothOrder_zero_eq_zero_iff, map_eq_zero_iff L_opt hL, sub_eq_zero]

end HAMZerothOrder

/-! ### He's HPM Operator and Zeroth-Order Reduction -/

section HPMReduction

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- He's Homotopy Perturbation Method (HPM) homotopy operator
`L w - L u₀ + p • L u₀ + p • (N w - s)`. -/
def hpmHomotopy (L : X →L[ℝ] Y) (N : X → Y) (s : Y) (u₀ : X) (p : ℝ) (w : X) : Y :=
  L w - L u₀ + p • L u₀ + p • (N w - s)

/-- Functional characterization of `hpmHomotopy`. -/
theorem hpmHomotopy_def (L : X →L[ℝ] Y) (N : X → Y) (s : Y) (u₀ : X) :
    hpmHomotopy L N s u₀ = fun p w ↦ L w - L u₀ + p • L u₀ + p • (N w - s) := by rfl

@[simp, grind =]
theorem hpmHomotopy_apply (L : X →L[ℝ] Y) (N : X → Y) (s : Y) (u₀ : X) (p : ℝ) (w : X) :
    hpmHomotopy L N s u₀ p w = L w - L u₀ + p • L u₀ + p • (N w - s) := by rfl

/-- At `p = 0`, `hpmHomotopy` vanishes iff `L (w - u₀) = 0`. -/
theorem hpmHomotopy_zero_eq_zero_iff (L : X →L[ℝ] Y) (N : X → Y) (s : Y) (u₀ w : X) :
    hpmHomotopy L N s u₀ 0 w = 0 ↔ L (w - u₀) = 0 := by
  rw [hpmHomotopy_apply, zero_smul, zero_smul, add_zero, add_zero, map_sub]

/-- When `L` is injective, the unique solution of `hpmHomotopy = 0` at `p = 0` is `w = u₀`. -/
theorem hpmHomotopy_zero_eq_zero_iff_of_injective {L : X →L[ℝ] Y} (hL : Function.Injective L)
    (N : X → Y) (s : Y) (u₀ w : X) :
    hpmHomotopy L N s u₀ 0 w = 0 ↔ w = u₀ := by
  rw [hpmHomotopy_zero_eq_zero_iff, map_eq_zero_iff L hL, sub_eq_zero]

/-- At `p = 1`, `hpmHomotopy` recovers the decomposed nonlinear operator `nonlinearOp L N s`. -/
theorem hpmHomotopy_one (L : X →L[ℝ] Y) (N : X → Y) (s : Y) (u₀ w : X) :
    hpmHomotopy L N s u₀ 1 w = nonlinearOp L N s w := by
  rw [hpmHomotopy_apply, nonlinearOp_apply, one_smul, one_smul, sub_add_cancel]
  abel

section HPMFromHAM

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} [Module (↥Ω →ᵇ ℝ) Y]

/-- Step 1 of the HAM-to-HPM reduction: substituting `L_opt = L`, `hbar = -1`, and `H = 1` turns
`hamZerothOrder` into `(1 - p) • L (φ - u₀) + p • F φ`. -/
theorem hamZerothOrder_hpm_params_step1 (L : X →L[ℝ] Y) (F : X → Y) (u₀ : X) (p : ℝ) (φ : X) :
    hamZerothOrder L (-1) (1 : ↥Ω →ᵇ ℝ) F u₀ p φ = (1 - p) • L (φ - u₀) + p • F φ := by
  rw [hamZerothOrder_apply, one_smul, mul_neg_one, neg_smul, sub_neg_eq_add]

/-- Step 2 of the HAM-to-HPM reduction: expanding `L (φ - u₀)` and `nonlinearOp L N s φ` yields
`(1 - p) • L φ - (1 - p) • L u₀ - (-(p • L φ) - p • N φ + p • s)`. -/
theorem hamZerothOrder_hpm_params_step2 (L : X →L[ℝ] Y) (N : X → Y) (s : Y) (u₀ : X)
    (p : ℝ) (φ : X) :
    hamZerothOrder L (-1) (1 : ↥Ω →ᵇ ℝ) (nonlinearOp L N s) u₀ p φ =
      (1 - p) • L φ - (1 - p) • L u₀ - (-(p • L φ) - p • N φ + p • s) := by
  rw [hamZerothOrder_hpm_params_step1, nonlinearOp_apply, map_sub, smul_sub, smul_sub, smul_add]
  abel

/-- Step 3 of the HAM-to-HPM reduction: combining `(1 - p) • L φ + p • L φ = L φ` gives
`L φ - (1 - p) • L u₀ + p • N φ - p • s`. -/
theorem hamZerothOrder_hpm_params_step3 (L : X →L[ℝ] Y) (N : X → Y) (s : Y) (u₀ : X)
    (p : ℝ) (φ : X) :
    hamZerothOrder L (-1) (1 : ↥Ω →ᵇ ℝ) (nonlinearOp L N s) u₀ p φ =
      L φ - (1 - p) • L u₀ + p • N φ - p • s := by
  rw [hamZerothOrder_hpm_params_step2]
  have hcomb : (1 - p) • L φ + p • L φ = L φ := by
    rw [← add_smul, sub_add_cancel, one_smul]
  calc
    (1 - p) • L φ - (1 - p) • L u₀ - (-(p • L φ) - p • N φ + p • s)
        = ((1 - p) • L φ + p • L φ) - (1 - p) • L u₀ + p • N φ - p • s := by abel
    _ = L φ - (1 - p) • L u₀ + p • N φ - p • s := by rw [hcomb]

/-- **Main zeroth-order specialization (HAM to HPM).** Under `L_opt = L`, `hbar = -1`, and `H = 1`,
the canonical HAM zeroth-order deformation operator for `nonlinearOp L N s` equals `hpmHomotopy`
identically for all `p : ℝ` and `w : X`. -/
theorem hamZerothOrder_specializes_to_hpm (L : X →L[ℝ] Y) (N : X → Y) (s : Y) (u₀ : X)
    (p : ℝ) (w : X) :
    hamZerothOrder L (-1) (1 : ↥Ω →ᵇ ℝ) (nonlinearOp L N s) u₀ p w =
      hpmHomotopy L N s u₀ p w := by
  rw [hamZerothOrder_hpm_params_step3, hpmHomotopy_apply, sub_smul, one_smul, smul_sub]
  abel

/-- Zero-set equivalence between the specialized HAM zeroth-order deformation equation and
He's HPM homotopy equation. -/
theorem hamZerothOrder_specializes_to_hpm_eq_zero_iff (L : X →L[ℝ] Y) (N : X → Y) (s : Y)
    (u₀ : X) (p : ℝ) (w : X) :
    hamZerothOrder L (-1) (1 : ↥Ω →ᵇ ℝ) (nonlinearOp L N s) u₀ p w = 0 ↔
      hpmHomotopy L N s u₀ p w = 0 := by
  rw [hamZerothOrder_specializes_to_hpm]

/-- Initial-guess coincidence at `p = 0`: `hpmHomotopy` and `hamZerothOrder` agree identically at
`p = 0` for arbitrary `hbar`, `H`, and `F` whenever `L_opt = L`. -/
theorem hpmHomotopy_zero_eq_hamZerothOrder_zero (L : X →L[ℝ] Y) (hbar : ℝ) (H : ↥Ω →ᵇ ℝ)
    (F : X → Y) (N : X → Y) (s : Y) (u₀ w : X) :
    hpmHomotopy L N s u₀ 0 w = hamZerothOrder L hbar H F u₀ 0 w := by
  rw [hpmHomotopy_apply, hamZerothOrder_apply, zero_smul, zero_smul, add_zero, add_zero,
    sub_zero, one_smul, zero_mul, zero_smul, sub_zero, map_sub]

end HPMFromHAM

end HPMReduction

/-! ### Higher-Order Deformation Hierarchy and Equivalence of Series Expansions -/

section HigherOrderDeformation

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The `k`-th Taylor series coefficient `(k!)⁻¹ • φ^(k)(0)` of a curve `φ : ℝ → X` around `0`. -/
noncomputable def taylorCoeff (φ : ℝ → X) (k : ℕ) : X :=
  (k.factorial : ℝ)⁻¹ • iteratedDeriv k φ 0

/-- Characterization of `taylorCoeff`. -/
theorem taylorCoeff_def (φ : ℝ → X) (k : ℕ) :
    taylorCoeff φ k = (k.factorial : ℝ)⁻¹ • iteratedDeriv k φ 0 := by rfl

@[simp]
theorem taylorCoeff_zero (φ : ℝ → X) : taylorCoeff φ 0 = φ 0 := by
  rw [taylorCoeff_def, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, iteratedDeriv_zero]

/-- The first-order Taylor coefficient equals the first derivative at `0`. -/
theorem taylorCoeff_one (φ : ℝ → X) : taylorCoeff φ 1 = deriv φ 0 := by
  rw [taylorCoeff_def, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, iteratedDeriv_one]

/-- The `m`-th partial sum `∑ k ≤ m, p ^ k • taylorCoeff φ k` of the Taylor series of `φ` at `0`. -/
noncomputable def taylorPartialSum (φ : ℝ → X) (m : ℕ) (p : ℝ) : X :=
  ∑ k ∈ Finset.range (m + 1), p ^ k • taylorCoeff φ k

/-- Functional characterization of `taylorPartialSum`. -/
theorem taylorPartialSum_def (φ : ℝ → X) (m : ℕ) :
    taylorPartialSum φ m = fun p ↦ ∑ k ∈ Finset.range (m + 1), p ^ k • taylorCoeff φ k := by rfl

@[simp]
theorem taylorPartialSum_apply (φ : ℝ → X) (m : ℕ) (p : ℝ) :
    taylorPartialSum φ m p = ∑ k ∈ Finset.range (m + 1), p ^ k • taylorCoeff φ k := by rfl

/-- Liao's switching coefficient `χ_k`: `0` for `k ≤ 1` and `1` for `k ≥ 2`. -/
def hamChi (k : ℕ) : ℝ :=
  if k ≤ 1 then 0 else 1

/-- Characterization of `hamChi`. -/
theorem hamChi_def (k : ℕ) : hamChi k = if k ≤ 1 then 0 else 1 := by rfl

/-- `hamChi 0 = 0`. -/
theorem hamChi_zero : hamChi 0 = 0 := ite_eq_left (Nat.zero_le 1)

/-- `hamChi 1 = 0`. -/
theorem hamChi_one : hamChi 1 = 0 := ite_eq_left le_rfl

/-- `hamChi k = 1` for all `k ≥ 2`. -/
theorem hamChi_of_two_le {k : ℕ} (hk : 2 ≤ k) : hamChi k = 1 :=
  ite_eq_right (by omega)

section Residual

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- The `k`-th order HAM deformation residual `((k - 1)!)⁻¹ • D^(k-1)(F ∘ φ)(0)` for `k ≥ 1`. -/
noncomputable def hamDeformationResidual (F : X → Y) (φ : ℝ → X) (k : ℕ) : Y :=
  ((k - 1).factorial : ℝ)⁻¹ • iteratedDeriv (k - 1) (F ∘ φ) 0

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- Characterization of `hamDeformationResidual`. -/
theorem hamDeformationResidual_def (F : X → Y) (φ : ℝ → X) (k : ℕ) :
    hamDeformationResidual F φ k =
      ((k - 1).factorial : ℝ)⁻¹ • iteratedDeriv (k - 1) (F ∘ φ) 0 := by rfl

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- At `k = 1`, `hamDeformationResidual` evaluates to `F (φ 0)`. -/
theorem hamDeformationResidual_one (F : X → Y) (φ : ℝ → X) :
    hamDeformationResidual F φ 1 = F (φ 0) := by
  rw [hamDeformationResidual_def, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_smul, iteratedDeriv_zero, Function.comp_apply]

end Residual

/-- The `k`-th order HPM recursive equation residual for a curve `φ : ℝ → X`. -/
noncomputable def hpmRecursiveResidual (L : X →L[ℝ] Y) (N : X → Y) (s : Y) (u₀ : X)
    (φ : ℝ → X) (k : ℕ) : Y :=
  if k = 1 then L (taylorCoeff φ 1) + L u₀ + N u₀ - s
  else L (taylorCoeff φ k) + ((k - 1).factorial : ℝ)⁻¹ • iteratedDeriv (k - 1) (N ∘ φ) 0

/-- Characterization of `hpmRecursiveResidual`. -/
theorem hpmRecursiveResidual_def (L : X →L[ℝ] Y) (N : X → Y) (s : Y) (u₀ : X)
    (φ : ℝ → X) (k : ℕ) :
    hpmRecursiveResidual L N s u₀ φ k =
      if k = 1 then L (taylorCoeff φ 1) + L u₀ + N u₀ - s
      else L (taylorCoeff φ k) + ((k - 1).factorial : ℝ)⁻¹ • iteratedDeriv (k - 1) (N ∘ φ) 0 := by
  rfl

/-- At `k = 1`, `hpmRecursiveResidual` evaluates to `L (taylorCoeff φ 1) + L u₀ + N u₀ - s`. -/
theorem hpmRecursiveResidual_one (L : X →L[ℝ] Y) (N : X → Y) (s : Y) (u₀ : X) (φ : ℝ → X) :
    hpmRecursiveResidual L N s u₀ φ 1 = L (taylorCoeff φ 1) + L u₀ + N u₀ - s :=
  ite_eq_left rfl

/-- For `k ≥ 2`, `hpmRecursiveResidual` evaluates to
`L (taylorCoeff φ k) + ((k - 1)!)⁻¹ • iteratedDeriv (k - 1) (N ∘ φ) 0`. -/
theorem hpmRecursiveResidual_of_two_le (L : X →L[ℝ] Y) (N : X → Y) (s : Y) (u₀ : X)
    (φ : ℝ → X) {k : ℕ} (hk : 2 ≤ k) :
    hpmRecursiveResidual L N s u₀ φ k =
      L (taylorCoeff φ k) + ((k - 1).factorial : ℝ)⁻¹ • iteratedDeriv (k - 1) (N ∘ φ) 0 :=
  ite_eq_right (by omega)

private theorem iteratedDeriv_sub_const_of_pos {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {g : ℝ → Z} {j : ℕ} (hj : 1 ≤ j) (hg : ContDiffAt ℝ j g 0) (c : Z) :
    iteratedDeriv j (fun p ↦ g p - c) 0 = iteratedDeriv j g 0 := by
  have hc : iteratedDeriv j (fun _ : ℝ ↦ c) 0 = 0 := by
    rw [iteratedDeriv_const, ite_eq_right (by omega)]
  have hsub : (fun p ↦ g p - c) = g - fun _ ↦ c := rfl
  rw [hsub, iteratedDeriv_sub hg contDiffAt_const, hc, sub_zero]

private lemma coe_nat_le_infty (k : ℕ) : (k : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

private lemma add_coe_nat_le_infty (a b : ℕ) : (a : ℕ∞ω) + (b : ℕ∞ω) ≤ ∞ := by
  rw [← Nat.cast_add]
  exact coe_nat_le_infty _

private theorem inv_factorial_smul_iteratedDeriv_mul_id {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {h : ℝ → Z} {k : ℕ} (hk : 1 ≤ k) (hh : ContDiffAt ℝ ∞ h 0) :
    (k.factorial : ℝ)⁻¹ • iteratedDeriv k (fun p ↦ p • h p) 0 =
      ((k - 1).factorial : ℝ)⁻¹ • iteratedDeriv (k - 1) h 0 := by
  have hpow : (fun p : ℝ ↦ p • h p) = fun p : ℝ ↦ (p - 0) ^ 1 • h p := by
    ext p; simp
  have hle : k = 1 + (k - 1) := by omega
  rw [hpow]
  nth_rw 1 2 [hle]
  exact TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul 1 (k - 1)
    (hh.of_le (add_coe_nat_le_infty 1 (k - 1)))

private theorem taylorCoeff_hamZerothOrder_comp
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    [Module (↥Ω →ᵇ ℝ) Y] [IsBoundedSMul (↥Ω →ᵇ ℝ) Y] [SMulCommClass ℝ (↥Ω →ᵇ ℝ) Y]
    (L_opt : X →L[ℝ] Y) (hbar : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y) (u₀ : X)
    {φ : ℝ → X} (hφ : ContDiffAt ℝ ∞ φ 0) (hF : ContDiffAt ℝ ∞ F (φ 0))
    (hφ0 : φ 0 = u₀) {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ)⁻¹ •
        iteratedDeriv k (fun p ↦ hamZerothOrder L_opt hbar H F u₀ p (φ p)) 0 =
      L_opt (taylorCoeff φ k - hamChi k • taylorCoeff φ (k - 1)) -
        hbar • (H • hamDeformationResidual F φ k) := by
  let f₁ : ℝ → Y := fun p ↦ L_opt (φ p - u₀)
  let f₂ : ℝ → Y := fun p ↦ hbar • (H • F (φ p))
  have hf₁ : ContDiffAt ℝ ∞ f₁ 0 := L_opt.contDiff.contDiffAt.comp 0 (hφ.sub contDiffAt_const)
  have hFφ : ContDiffAt ℝ ∞ (F ∘ φ) 0 := hF.comp 0 hφ
  have hf₂_eq : f₂ = (hbar • auxMulCLM (Y := Y) H) ∘ (F ∘ φ) := by
    ext p; simp [f₂]
  have hf₂ : ContDiffAt ℝ ∞ f₂ 0 := by
    rw [hf₂_eq]
    exact (hbar • auxMulCLM (Y := Y) H).contDiff.contDiffAt.comp 0 hFφ
  have hp1 : ContDiffAt ℝ ∞ (fun p : ℝ ↦ p • f₁ p) 0 := contDiffAt_id.smul hf₁
  have hp2 : ContDiffAt ℝ ∞ (fun p : ℝ ↦ p • f₂ p) 0 := contDiffAt_id.smul hf₂
  have hsplit : (fun p ↦ hamZerothOrder L_opt hbar H F u₀ p (φ p)) =
      fun p ↦ f₁ p - p • f₁ p - p • f₂ p := by
    ext p
    simp only [hamZerothOrder_apply, sub_smul, one_smul, mul_smul, f₁, f₂]
  have hd_sub : iteratedDeriv k (fun p ↦ f₁ p - p • f₁ p - p • f₂ p) 0 =
      iteratedDeriv k f₁ 0 - iteratedDeriv k (fun p ↦ p • f₁ p) 0 -
        iteratedDeriv k (fun p ↦ p • f₂ p) 0 := by
    have h12 : (fun p ↦ f₁ p - p • f₁ p) = f₁ - fun p ↦ p • f₁ p := rfl
    have h123 : (fun p ↦ f₁ p - p • f₁ p - p • f₂ p) =
        (fun p ↦ f₁ p - p • f₁ p) - fun p ↦ p • f₂ p := rfl
    rw [h123, iteratedDeriv_sub ((hf₁.sub hp1).of_le (coe_nat_le_infty k))
        (hp2.of_le (coe_nat_le_infty k)),
      h12, iteratedDeriv_sub (hf₁.of_le (coe_nat_le_infty k))
        (hp1.of_le (coe_nat_le_infty k))]
  have term1 : (k.factorial : ℝ)⁻¹ • iteratedDeriv k f₁ 0 = L_opt (taylorCoeff φ k) := by
    have hf₁_comp : f₁ = L_opt ∘ (fun p ↦ φ p - u₀) := rfl
    rw [hf₁_comp, L_opt.iteratedDeriv_comp_left (hφ.sub contDiffAt_const) (coe_nat_le_infty k),
      iteratedDeriv_sub_const_of_pos hk (hφ.of_le (coe_nat_le_infty k)) u₀,
      ← map_smul, taylorCoeff_def]
  have term2 : (k.factorial : ℝ)⁻¹ • iteratedDeriv k (fun p ↦ p • f₁ p) 0 =
      L_opt (hamChi k • taylorCoeff φ (k - 1)) := by
    rw [inv_factorial_smul_iteratedDeriv_mul_id hk hf₁]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp [f₁, hφ0, hamChi_one]
    · have hk1 : 1 ≤ k - 1 := by omega
      have hk2' : 2 ≤ k := by omega
      have hf₁_comp : f₁ = L_opt ∘ (fun p ↦ φ p - u₀) := rfl
      rw [hamChi_of_two_le hk2', one_smul, hf₁_comp,
        L_opt.iteratedDeriv_comp_left (hφ.sub contDiffAt_const) (coe_nat_le_infty (k - 1)),
        iteratedDeriv_sub_const_of_pos hk1 (hφ.of_le (coe_nat_le_infty (k - 1))) u₀,
        ← map_smul, taylorCoeff_def]
  have term3 : (k.factorial : ℝ)⁻¹ • iteratedDeriv k (fun p ↦ p • f₂ p) 0 =
      hbar • (H • hamDeformationResidual F φ k) := by
    rw [inv_factorial_smul_iteratedDeriv_mul_id hk hf₂, hf₂_eq,
      (hbar • auxMulCLM (Y := Y) H).iteratedDeriv_comp_left hFφ (coe_nat_le_infty (k - 1))]
    simp only [smul_apply, auxMulCLM_apply, hamDeformationResidual_def]
    rw [smul_comm ((k - 1).factorial : ℝ)⁻¹ hbar, smul_comm ((k - 1).factorial : ℝ)⁻¹ H]
  rw [hsplit, hd_sub, smul_sub, smul_sub, term1, term2, term3, ← map_sub]

/-- **Liao's `k`-th order HAM deformation theorem**: if a smooth curve `φ` with `φ 0 = u₀`
satisfies `hamZerothOrder L_opt hbar H F u₀ p (φ p) = 0` in a neighborhood of `p = 0`, then its
Taylor coefficients satisfy the `k`-th order HAM deformation equation for every `k ≥ 1`. -/
theorem ham_higher_order_deformation
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    [Module (↥Ω →ᵇ ℝ) Y] [IsBoundedSMul (↥Ω →ᵇ ℝ) Y] [SMulCommClass ℝ (↥Ω →ᵇ ℝ) Y]
    (L_opt : X →L[ℝ] Y) (hbar : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y) (u₀ : X)
    {φ : ℝ → X} (hφ : ContDiffAt ℝ ∞ φ 0) (hF : ContDiffAt ℝ ∞ F (φ 0))
    (hφ0 : φ 0 = u₀) {k : ℕ} (hk : 1 ≤ k)
    (heq : ∀ᶠ p in 𝓝 (0 : ℝ), hamZerothOrder L_opt hbar H F u₀ p (φ p) = 0) :
    L_opt (taylorCoeff φ k - hamChi k • taylorCoeff φ (k - 1)) =
      hbar • (H • hamDeformationResidual F φ k) := by
  have hd0 : iteratedDeriv k (fun p ↦ hamZerothOrder L_opt hbar H F u₀ p (φ p)) 0 = 0 := by
    rw [Filter.EventuallyEq.iteratedDeriv_eq k heq]
    exact iteratedDeriv_const_zero
  have hres := taylorCoeff_hamZerothOrder_comp L_opt hbar H F u₀ hφ hF hφ0 hk
  rw [hd0, smul_zero] at hres
  exact sub_eq_zero.mp hres.symm

private theorem taylorCoeff_hpmHomotopy_comp
    (L : X →L[ℝ] Y) (N : X → Y) (s : Y) (u₀ : X)
    {φ : ℝ → X} (hφ : ContDiffAt ℝ ∞ φ 0) (hN : ContDiffAt ℝ ∞ N (φ 0))
    (hφ0 : φ 0 = u₀) {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ)⁻¹ • iteratedDeriv k (fun p ↦ hpmHomotopy L N s u₀ p (φ p)) 0 =
      hpmRecursiveResidual L N s u₀ φ k := by
  let g₁ : ℝ → Y := fun p ↦ L (φ p) - L u₀
  let g₂ : ℝ → Y := fun _ ↦ L u₀
  let g₃ : ℝ → Y := fun p ↦ N (φ p) - s
  have hg₁ : ContDiffAt ℝ ∞ g₁ 0 := (L.contDiff.contDiffAt.comp 0 hφ).sub contDiffAt_const
  have hg₂ : ContDiffAt ℝ ∞ g₂ 0 := contDiffAt_const
  have hNφ : ContDiffAt ℝ ∞ (N ∘ φ) 0 := hN.comp 0 hφ
  have hg₃ : ContDiffAt ℝ ∞ g₃ 0 := hNφ.sub contDiffAt_const
  have hp2 : ContDiffAt ℝ ∞ (fun p : ℝ ↦ p • g₂ p) 0 := contDiffAt_id.smul hg₂
  have hp3 : ContDiffAt ℝ ∞ (fun p : ℝ ↦ p • g₃ p) 0 := contDiffAt_id.smul hg₃
  have hsplit : (fun p ↦ hpmHomotopy L N s u₀ p (φ p)) =
      fun p ↦ g₁ p + p • g₂ p + p • g₃ p := by
    ext p; simp [hpmHomotopy_apply, g₁, g₂, g₃]
  have hd_add : iteratedDeriv k (fun p ↦ g₁ p + p • g₂ p + p • g₃ p) 0 =
      iteratedDeriv k g₁ 0 + iteratedDeriv k (fun p ↦ p • g₂ p) 0 +
        iteratedDeriv k (fun p ↦ p • g₃ p) 0 := by
    have h12 : (fun p ↦ g₁ p + p • g₂ p) = g₁ + fun p ↦ p • g₂ p := rfl
    have h123 : (fun p ↦ g₁ p + p • g₂ p + p • g₃ p) =
        (fun p ↦ g₁ p + p • g₂ p) + fun p ↦ p • g₃ p := rfl
    rw [h123, iteratedDeriv_add ((hg₁.add hp2).of_le (coe_nat_le_infty k))
        (hp3.of_le (coe_nat_le_infty k)),
      h12, iteratedDeriv_add (hg₁.of_le (coe_nat_le_infty k))
        (hp2.of_le (coe_nat_le_infty k))]
  have term1 : (k.factorial : ℝ)⁻¹ • iteratedDeriv k g₁ 0 = L (taylorCoeff φ k) := by
    have hg₁_eq : g₁ = fun p ↦ (L ∘ φ) p - L u₀ := rfl
    rw [hg₁_eq,
      iteratedDeriv_sub_const_of_pos hk
        ((L.contDiff.contDiffAt.comp 0 hφ).of_le (coe_nat_le_infty k)) (L u₀),
      L.iteratedDeriv_comp_left hφ (coe_nat_le_infty k), ← map_smul, taylorCoeff_def]
  have term2 : (k.factorial : ℝ)⁻¹ • iteratedDeriv k (fun p ↦ p • g₂ p) 0 =
      if k = 1 then L u₀ else 0 := by
    rw [inv_factorial_smul_iteratedDeriv_mul_id hk hg₂]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp [g₂]
    · rw [ite_eq_right (by omega), show iteratedDeriv (k - 1) g₂ 0 = 0 from by
        rw [iteratedDeriv_const, ite_eq_right (by omega)], smul_zero]
  have term3 : (k.factorial : ℝ)⁻¹ • iteratedDeriv k (fun p ↦ p • g₃ p) 0 =
      if k = 1 then N u₀ - s
      else ((k - 1).factorial : ℝ)⁻¹ • iteratedDeriv (k - 1) (N ∘ φ) 0 := by
    rw [inv_factorial_smul_iteratedDeriv_mul_id hk hg₃]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp [g₃, hφ0]
    · have hk1 : 1 ≤ k - 1 := by omega
      rw [ite_eq_right (by omega), show g₃ = fun p ↦ (N ∘ φ) p - s from rfl,
        iteratedDeriv_sub_const_of_pos hk1 (hNφ.of_le (coe_nat_le_infty (k - 1))) s]
  rw [hsplit, hd_add, smul_add, smul_add, term1, term2, term3]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [ite_eq_left rfl, ite_eq_left rfl, hpmRecursiveResidual_one]
    abel
  · rw [ite_eq_right (by omega), ite_eq_right (by omega),
      hpmRecursiveResidual_of_two_le L N s u₀ φ hk2, add_zero]

/-- **He's `k`-th order HPM recursive equation**: if a smooth curve `φ` with `φ 0 = u₀` solves
`hpmHomotopy L N s u₀ p (φ p) = 0` near `p = 0`, then `hpmRecursiveResidual L N s u₀ φ k = 0`
for every `k ≥ 1`. -/
theorem hpm_higher_order_recursion
    (L : X →L[ℝ] Y) (N : X → Y) (s : Y) (u₀ : X)
    {φ : ℝ → X} (hφ : ContDiffAt ℝ ∞ φ 0) (hN : ContDiffAt ℝ ∞ N (φ 0))
    (hφ0 : φ 0 = u₀) {k : ℕ} (hk : 1 ≤ k)
    (heq : ∀ᶠ p in 𝓝 (0 : ℝ), hpmHomotopy L N s u₀ p (φ p) = 0) :
    hpmRecursiveResidual L N s u₀ φ k = 0 := by
  have hd0 : iteratedDeriv k (fun p ↦ hpmHomotopy L N s u₀ p (φ p)) 0 = 0 := by
    rw [Filter.EventuallyEq.iteratedDeriv_eq k heq]
    exact iteratedDeriv_const_zero
  have hres := taylorCoeff_hpmHomotopy_comp L N s u₀ hφ hN hφ0 hk
  rw [hd0, smul_zero] at hres
  exact hres.symm

/-- Exact residual identity between HAM's `k`-th order deformation equation (under `L_opt = L`,
`hbar = -1`, `H = 1`) and HPM's `k`-th order recursive residual for every `k ≥ 1`. -/
theorem ham_hpm_higher_order_residual_eq
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} [Module (↥Ω →ᵇ ℝ) Y]
    (L : X →L[ℝ] Y) (N : X → Y) (s : Y) (u₀ : X)
    {φ : ℝ → X} (hφ : ContDiffAt ℝ ∞ φ 0) (hN : ContDiffAt ℝ ∞ N (φ 0))
    (hφ0 : φ 0 = u₀) {k : ℕ} (hk : 1 ≤ k) :
    L (taylorCoeff φ k - hamChi k • taylorCoeff φ (k - 1)) -
        (-1 : ℝ) • ((1 : ↥Ω →ᵇ ℝ) • hamDeformationResidual (nonlinearOp L N s) φ k) =
      hpmRecursiveResidual L N s u₀ φ k := by
  rw [one_smul, neg_one_smul, sub_neg_eq_add]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [hamChi_one, zero_smul, sub_zero, hamDeformationResidual_one, nonlinearOp_apply, hφ0,
      hpmRecursiveResidual_one]
    abel
  · have hk1 : 1 ≤ k - 1 := by omega
    have hLφ : ContDiffAt ℝ ∞ (L ∘ φ) 0 := L.contDiff.contDiffAt.comp 0 hφ
    have hNφ : ContDiffAt ℝ ∞ (N ∘ φ) 0 := hN.comp 0 hφ
    have hLN : ContDiffAt ℝ (k - 1) (L ∘ φ + N ∘ φ) 0 :=
      (hLφ.add hNφ).of_le (coe_nat_le_infty (k - 1))
    have hcomp : (nonlinearOp L N s ∘ φ) = fun p ↦ (L ∘ φ + N ∘ φ) p - s := by
      ext p; simp
    have hderiv : iteratedDeriv (k - 1) (nonlinearOp L N s ∘ φ) 0 =
        L (iteratedDeriv (k - 1) φ 0) + iteratedDeriv (k - 1) (N ∘ φ) 0 := by
      rw [hcomp, iteratedDeriv_sub_const_of_pos hk1 hLN s,
        iteratedDeriv_add (hLφ.of_le (coe_nat_le_infty (k - 1)))
          (hNφ.of_le (coe_nat_le_infty (k - 1))),
        L.iteratedDeriv_comp_left hφ (coe_nat_le_infty (k - 1))]
    rw [hamChi_of_two_le hk2, one_smul, map_sub, hamDeformationResidual_def, hderiv, smul_add,
      ← map_smul, ← taylorCoeff_def, hpmRecursiveResidual_of_two_le L N s u₀ φ hk2]
    abel

/-- Exact equivalence of the `k`-th order HAM deformation equation (under `L_opt = L`, `hbar = -1`,
`H = 1`) and the `k`-th order HPM recursive equation for every `k ≥ 1`. -/
theorem ham_hpm_higher_order_eq_iff
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} [Module (↥Ω →ᵇ ℝ) Y]
    (L : X →L[ℝ] Y) (N : X → Y) (s : Y) (u₀ : X)
    {φ : ℝ → X} (hφ : ContDiffAt ℝ ∞ φ 0) (hN : ContDiffAt ℝ ∞ N (φ 0))
    (hφ0 : φ 0 = u₀) {k : ℕ} (hk : 1 ≤ k) :
    L (taylorCoeff φ k - hamChi k • taylorCoeff φ (k - 1)) =
        (-1 : ℝ) • ((1 : ↥Ω →ᵇ ℝ) • hamDeformationResidual (nonlinearOp L N s) φ k) ↔
      hpmRecursiveResidual L N s u₀ φ k = 0 := by
  rw [← sub_eq_zero, ham_hpm_higher_order_residual_eq L N s u₀ hφ hN hφ0 hk]

private theorem poly_taylor_coeff_eq_zero_of_isLittleO
    {m : ℕ} {c : ℕ → Y}
    (hP : (fun p : ℝ ↦ ∑ j ∈ Finset.range (m + 1), p ^ j • c j) =o[𝓝 (0 : ℝ)]
      fun p ↦ p ^ m) :
    ∀ j ≤ m, c j = 0 := by
  let f : ℝ → Y := fun p ↦ ∑ i ∈ Finset.range (m + 1), p ^ i • c i
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have hmj : (fun p : ℝ ↦ p ^ m) =O[𝓝 (0 : ℝ)] fun p ↦ p ^ j := by
      rcases eq_or_lt_of_le hj with rfl | hjm
      · exact isBigO_refl _ _
      · exact (isLittleO_pow_pow hjm).isBigO
    have hfj : f =o[𝓝[≠] (0 : ℝ)] fun p ↦ p ^ j :=
      (hP.trans_isBigO hmj).mono nhdsWithin_le_nhds
    have hdiv : Tendsto (fun p : ℝ ↦ ‖f p‖ / ‖p ^ j‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      refine (isLittleO_iff_tendsto' ?_).mp (hfj.norm_left.norm_right)
      filter_upwards [self_mem_nhdsWithin] with p hp hpow
      exact absurd (norm_eq_zero.mp hpow) (pow_ne_zero j hp)
    have hlim1 : Tendsto (fun p : ℝ ↦ (p ^ j)⁻¹ • f p) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine hdiv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with p _
      simp [norm_smul, div_eq_inv_mul]
    let g : ℝ → Y := fun p ↦
      ∑ i ∈ Finset.range (m + 1),
        if i = j then c j else if j < i then p ^ (i - j) • c i else 0
    have hfg : (fun p : ℝ ↦ (p ^ j)⁻¹ • f p) =ᶠ[𝓝[≠] (0 : ℝ)] g := by
      filter_upwards [self_mem_nhdsWithin] with p hp
      have hp_ne : p ≠ 0 := hp
      have hpj : p ^ j ≠ 0 := pow_ne_zero j hp_ne
      simp only [f, g, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rcases lt_trichotomy i j with hij | rfl | hji
      · rw [ite_eq_right hij.ne, ite_eq_right (not_lt_of_gt hij), ih i hij him, smul_zero,
          smul_zero]
      · rw [ite_eq_left rfl, smul_smul, inv_mul_cancel₀ hpj, one_smul]
      · rw [ite_eq_right hji.ne', ite_eq_left hji, smul_smul]
        have hi_split : p ^ i = p ^ j * p ^ (i - j) := by
          rw [← pow_add, Nat.add_sub_cancel' hji.le]
        rw [hi_split, inv_mul_cancel_left₀ hpj]
    have hlim_term : ∀ i ∈ Finset.range (m + 1),
        Tendsto (fun p : ℝ ↦ if i = j then c j else if j < i then p ^ (i - j) • c i else 0)
          (𝓝[≠] (0 : ℝ)) (𝓝 (if i = j then c j else 0)) := by
      intro i _
      split_ifs with hij hji
      · exact tendsto_const_nhds
      · have hsub : 1 ≤ i - j := Nat.sub_pos_of_lt hji
        have hp_lim : Tendsto (fun p : ℝ ↦ p ^ (i - j) • c i) (𝓝 (0 : ℝ))
            (𝓝 ((0 : ℝ) ^ (i - j) • c i)) :=
          ((continuous_pow (i - j)).continuousAt.smul continuousAt_const).tendsto
        rw [zero_pow (by omega), zero_smul] at hp_lim
        exact hp_lim.mono_left nhdsWithin_le_nhds
      · exact tendsto_const_nhds
    have hlim2 : Tendsto g (𝓝[≠] (0 : ℝ)) (𝓝 (c j)) := by
      have hsum := tendsto_finsetSum (Finset.range (m + 1)) hlim_term
      have hsum_eq : (∑ i ∈ Finset.range (m + 1), if i = j then c j else 0) = c j := by
        rw [Finset.sum_eq_single j (fun i _ hi ↦ ite_eq_right hi)
          (fun hjmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hjmem),
          ite_eq_left rfl]
      simpa only [hsum_eq] using hsum
    exact tendsto_nhds_unique (hlim2.congr' hfg.symm) hlim1

private theorem iteratedDeriv_eq_zero_of_isLittleO
    {g : ℝ → Y} {m : ℕ} (hg : ContDiffAt ℝ m g 0)
    (hg_o : g =o[𝓝 (0 : ℝ)] fun p ↦ p ^ m) :
    ∀ j ≤ m, iteratedDeriv j g 0 = 0 := by
  obtain ⟨u, hu, hgu⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hu
  let s : Set ℝ := Metric.ball 0 r
  have h0s : (0 : ℝ) ∈ s := Metric.mem_ball_self hr_pos
  have hs_open : IsOpen s := Metric.isOpen_ball
  have htay : (fun p ↦ g p - taylorWithinEval g m s 0 p) =o[𝓝 (0 : ℝ)] fun p ↦ p ^ m := by
    have h := taylor_isLittleO (convex_ball 0 r) h0s (hgu.mono hr_sub)
    rwa [hs_open.nhdsWithin_eq h0s, show (fun p : ℝ ↦ (p - 0) ^ m) = fun p ↦ p ^ m by
      ext p; simp] at h
  have hpoly : (fun p ↦ taylorWithinEval g m s 0 p) =o[𝓝 (0 : ℝ)] fun p ↦ p ^ m := by
    simpa only [sub_sub_cancel] using hg_o.sub htay
  have hpoly_eq : ∀ p : ℝ, taylorWithinEval g m s 0 p =
      ∑ j ∈ Finset.range (m + 1), p ^ j • ((j.factorial : ℝ)⁻¹ • iteratedDeriv j g 0) := by
    intro p
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_zero, mul_comm, mul_smul, iteratedDerivWithin_of_isOpen hs_open h0s]
  have hP := hpoly.congr' (.of_forall hpoly_eq) EventuallyEq.rfl
  intro j hj
  have hcj := poly_taylor_coeff_eq_zero_of_isLittleO hP j hj
  exact (smul_eq_zero.mp hcj).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr j.factorial_ne_zero))

private theorem isBigO_pow_succ_of_iteratedDeriv_eq_zero
    {d : ℝ → X} {m : ℕ} (hd : ContDiffAt ℝ (m + 1) d 0)
    (hderiv : ∀ j ≤ m, iteratedDeriv j d 0 = 0) :
    d =O[𝓝 (0 : ℝ)] fun p ↦ p ^ (m + 1) := by
  obtain ⟨u, hu, hdu⟩ := hd.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hu
  let s : Set ℝ := Metric.ball 0 r
  have h0s : (0 : ℝ) ∈ s := Metric.mem_ball_self hr_pos
  have hs_open : IsOpen s := Metric.isOpen_ball
  have htay : (fun p ↦ d p - taylorWithinEval d (m + 1) s 0 p) =O[𝓝 (0 : ℝ)]
      fun p ↦ p ^ (m + 1) := by
    have h := (taylor_isLittleO (convex_ball 0 r) h0s (hdu.mono hr_sub)).isBigO
    rwa [hs_open.nhdsWithin_eq h0s, show (fun p : ℝ ↦ (p - 0) ^ (m + 1)) = fun p ↦ p ^ (m + 1) by
      ext p; simp] at h
  have hT_eq : ∀ p : ℝ, taylorWithinEval d (m + 1) s 0 p =
      p ^ (m + 1) • (((m + 1).factorial : ℝ)⁻¹ • iteratedDeriv (m + 1) d 0) := by
    intro p
    rw [taylor_within_apply, Finset.sum_range_succ]
    have hsum0 : ∑ j ∈ Finset.range (m + 1),
        ((j.factorial : ℝ)⁻¹ * (p - 0) ^ j) • iteratedDerivWithin j d s 0 = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [iteratedDerivWithin_of_isOpen hs_open h0s,
        hderiv j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), smul_zero]
    rw [hsum0, zero_add, sub_zero, mul_comm, mul_smul, iteratedDerivWithin_of_isOpen hs_open h0s]
  have hT_bigO : (fun p ↦ taylorWithinEval d (m + 1) s 0 p) =O[𝓝 (0 : ℝ)]
      fun p ↦ p ^ (m + 1) := by
    have hsmul : (fun p : ℝ ↦
        p ^ (m + 1) • (((m + 1).factorial : ℝ)⁻¹ • iteratedDeriv (m + 1) d 0)) =O[𝓝 (0 : ℝ)]
        fun p ↦ p ^ (m + 1) := by
      refine isBigO_iff.mpr ⟨‖((m + 1).factorial : ℝ)⁻¹ • iteratedDeriv (m + 1) d 0‖, ?_⟩
      refine .of_forall fun p ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact hsmul.congr' (.of_forall fun p ↦ (hT_eq p).symm) EventuallyEq.rfl
  simpa only [sub_add_cancel] using htay.add hT_bigO

private theorem iteratedDeriv_comp_eq_of_iteratedDeriv_eq
    {N : X → Y} {φ₁ φ₂ : ℝ → X} {m : ℕ}
    (hφ₁ : ContDiffAt ℝ ∞ φ₁ 0) (hφ₂ : ContDiffAt ℝ ∞ φ₂ 0)
    (h₀ : φ₁ 0 = φ₂ 0) (hN : ContDiffAt ℝ ∞ N (φ₁ 0))
    (hderiv : ∀ j ≤ m, iteratedDeriv j φ₁ 0 = iteratedDeriv j φ₂ 0) :
    iteratedDeriv m (N ∘ φ₁) 0 = iteratedDeriv m (N ∘ φ₂) 0 := by
  let d : ℝ → X := φ₁ - φ₂
  have hd : ContDiffAt ℝ (m + 1) d 0 :=
    (hφ₁.of_le (add_coe_nat_le_infty m 1)).sub (hφ₂.of_le (add_coe_nat_le_infty m 1))
  have hd_deriv : ∀ j ≤ m, iteratedDeriv j d 0 = 0 := by
    intro j hj
    rw [show d = φ₁ - φ₂ from rfl,
      iteratedDeriv_sub (hφ₁.of_le (coe_nat_le_infty j))
        (hφ₂.of_le (coe_nat_le_infty j)), hderiv j hj, sub_self]
  have hdO : d =O[𝓝 (0 : ℝ)] fun p ↦ p ^ (m + 1) :=
    isBigO_pow_succ_of_iteratedDeriv_eq_zero hd hd_deriv
  obtain ⟨K, t, ht, hLip⟩ := (hN.of_le (by simp)).exists_lipschitzOnWith
  have ht1 : ∀ᶠ p in 𝓝 (0 : ℝ), φ₁ p ∈ t := hφ₁.continuousAt.eventually_mem ht
  have ht2 : ∀ᶠ p in 𝓝 (0 : ℝ), φ₂ p ∈ t := by
    rw [h₀] at ht
    exact hφ₂.continuousAt.eventually_mem ht
  have hNO : (fun p ↦ N (φ₁ p) - N (φ₂ p)) =O[𝓝 (0 : ℝ)] d := by
    refine isBigO_iff.mpr ⟨K, ?_⟩
    filter_upwards [ht1, ht2] with p hp1 hp2
    simpa only [d, Pi.sub_apply, dist_eq_norm] using hLip.norm_sub_le hp1 hp2
  have hg_o : (N ∘ φ₁ - N ∘ φ₂) =o[𝓝 (0 : ℝ)] fun p ↦ p ^ m :=
    (hNO.trans hdO).trans_isLittleO (isLittleO_pow_pow (Nat.lt_succ_self m))
  have hg_smooth : ContDiffAt ℝ m (N ∘ φ₁ - N ∘ φ₂) 0 :=
    ((hN.comp 0 hφ₁).of_le (coe_nat_le_infty m)).sub
      (((h₀ ▸ hN).comp 0 hφ₂).of_le (coe_nat_le_infty m))
  have hzero := iteratedDeriv_eq_zero_of_isLittleO hg_smooth hg_o m le_rfl
  rw [iteratedDeriv_sub ((hN.comp 0 hφ₁).of_le (coe_nat_le_infty m))
    (((h₀ ▸ hN).comp 0 hφ₂).of_le (coe_nat_le_infty m)), sub_eq_zero] at hzero
  exact hzero

/-- An injective linear operator forces any curve solving the HAM zeroth-order equation near `0`
to start at `φ 0 = u₀`. -/
theorem hamZerothOrder_eval_zero_eq_of_eventuallyEq
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} [Module (↥Ω →ᵇ ℝ) Y]
    {L_opt : X →L[ℝ] Y} (hL : Function.Injective L_opt)
    (hbar : ℝ) (H : ↥Ω →ᵇ ℝ) (F : X → Y) (u₀ : X) {φ : ℝ → X}
    (heq : ∀ᶠ p in 𝓝 (0 : ℝ), hamZerothOrder L_opt hbar H F u₀ p (φ p) = 0) :
    φ 0 = u₀ :=
  (hamZerothOrder_zero_eq_zero_iff_of_injective hL hbar H F u₀ (φ 0)).mp heq.self_of_nhds

/-- An injective linear operator `L` forces any curve solving `hpmHomotopy = 0` near `0` to start
at `φ 0 = u₀`. -/
theorem hpmHomotopy_eval_zero_eq_of_eventuallyEq
    {L : X →L[ℝ] Y} (hL : Function.Injective L)
    (N : X → Y) (s : Y) (u₀ : X) {φ : ℝ → X}
    (heq : ∀ᶠ p in 𝓝 (0 : ℝ), hpmHomotopy L N s u₀ p (φ p) = 0) :
    φ 0 = u₀ :=
  (hpmHomotopy_zero_eq_zero_iff_of_injective hL N s u₀ (φ 0)).mp heq.self_of_nhds

/-- Uniqueness of Taylor coefficients for smooth solutions of He's HPM homotopy equation when `L`
is injective. -/
theorem taylorCoeff_eq_of_hpm
    {L : X →L[ℝ] Y} (hL : Function.Injective L)
    (N : X → Y) (s : Y) (u₀ : X) {φ₁ φ₂ : ℝ → X}
    (hφ₁ : ContDiffAt ℝ ∞ φ₁ 0) (hφ₂ : ContDiffAt ℝ ∞ φ₂ 0)
    (hN : ContDiffAt ℝ ∞ N u₀)
    (hsol₁ : ∀ᶠ p in 𝓝 (0 : ℝ), hpmHomotopy L N s u₀ p (φ₁ p) = 0)
    (hsol₂ : ∀ᶠ p in 𝓝 (0 : ℝ), hpmHomotopy L N s u₀ p (φ₂ p) = 0) :
    ∀ k : ℕ, taylorCoeff φ₁ k = taylorCoeff φ₂ k := by
  have hφ₁0 : φ₁ 0 = u₀ := hpmHomotopy_eval_zero_eq_of_eventuallyEq hL N s u₀ hsol₁
  have hφ₂0 : φ₂ 0 = u₀ := hpmHomotopy_eval_zero_eq_of_eventuallyEq hL N s u₀ hsol₂
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | m
    · simp [hφ₁0, hφ₂0]
    · have hk : 1 ≤ m + 1 := Nat.succ_pos m
      have hrec₁ := hpm_higher_order_recursion L N s u₀ hφ₁ (hφ₁0 ▸ hN) hφ₁0 hk hsol₁
      have hrec₂ := hpm_higher_order_recursion L N s u₀ hφ₂ (hφ₂0 ▸ hN) hφ₂0 hk hsol₂
      rcases eq_or_ne m 0 with rfl | hm_ne
      · rw [hpmRecursiveResidual_one] at hrec₁ hrec₂
        have hLeq : L (taylorCoeff φ₁ 1) = L (taylorCoeff φ₂ 1) := by
          have h1 : L (taylorCoeff φ₁ 1) = -(L u₀ + N u₀ - s) := by
            rw [← sub_eq_zero, sub_neg_eq_add, ← hrec₁]
            abel
          have h2 : L (taylorCoeff φ₂ 1) = -(L u₀ + N u₀ - s) := by
            rw [← sub_eq_zero, sub_neg_eq_add, ← hrec₂]
            abel
          exact h1.trans h2.symm
        exact hL hLeq
      · have hm2 : 2 ≤ m + 1 := by omega
        rw [hpmRecursiveResidual_of_two_le L N s u₀ φ₁ hm2] at hrec₁
        rw [hpmRecursiveResidual_of_two_le L N s u₀ φ₂ hm2] at hrec₂
        have hderiv : ∀ j ≤ m, iteratedDeriv j φ₁ 0 = iteratedDeriv j φ₂ 0 := by
          intro j hj
          have hj_lt : j < m + 1 := Nat.lt_succ_of_le hj
          have htc := ih j hj_lt
          simp only [taylorCoeff_def] at htc
          have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
          have := congrArg (fun x : X ↦ (j.factorial : ℝ) • x) htc
          simpa only [smul_smul, mul_inv_cancel₀ hfac, one_smul] using this
        have hN_eq : iteratedDeriv m (N ∘ φ₁) 0 = iteratedDeriv m (N ∘ φ₂) 0 :=
          iteratedDeriv_comp_eq_of_iteratedDeriv_eq hφ₁ hφ₂ (hφ₁0.trans hφ₂0.symm)
            (hφ₁0 ▸ hN) hderiv
        simp only [Nat.add_sub_cancel] at hrec₁ hrec₂
        have hLeq : L (taylorCoeff φ₁ (m + 1)) = L (taylorCoeff φ₂ (m + 1)) := by
          have h1 : L (taylorCoeff φ₁ (m + 1)) =
              -((m.factorial : ℝ)⁻¹ • iteratedDeriv m (N ∘ φ₁) 0) :=
            eq_neg_of_add_eq_zero_left hrec₁
          have h2 : L (taylorCoeff φ₂ (m + 1)) =
              -((m.factorial : ℝ)⁻¹ • iteratedDeriv m (N ∘ φ₂) 0) :=
            eq_neg_of_add_eq_zero_left hrec₂
          rw [h1, h2, hN_eq]
        exact hL hLeq

/-- **Equivalence of Taylor coefficients for HAM and HPM**: if `φ₁` solves the specialized HAM
zeroth-order equation and `φ₂` solves He's HPM equation near `p = 0`, and `L` is injective, then
`φ₁` and `φ₂` have identical Taylor series coefficients at every order `k : ℕ`. -/
theorem taylorCoeff_eq_of_ham_hpm
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} [Module (↥Ω →ᵇ ℝ) Y]
    {L : X →L[ℝ] Y} (hL : Function.Injective L)
    (N : X → Y) (s : Y) (u₀ : X) {φ₁ φ₂ : ℝ → X}
    (hφ₁ : ContDiffAt ℝ ∞ φ₁ 0) (hφ₂ : ContDiffAt ℝ ∞ φ₂ 0)
    (hN : ContDiffAt ℝ ∞ N u₀)
    (hsol₁ : ∀ᶠ p in 𝓝 (0 : ℝ),
      hamZerothOrder L (-1) (1 : ↥Ω →ᵇ ℝ) (nonlinearOp L N s) u₀ p (φ₁ p) = 0)
    (hsol₂ : ∀ᶠ p in 𝓝 (0 : ℝ), hpmHomotopy L N s u₀ p (φ₂ p) = 0) :
    ∀ k : ℕ, taylorCoeff φ₁ k = taylorCoeff φ₂ k := by
  have hsol₁' : ∀ᶠ p in 𝓝 (0 : ℝ), hpmHomotopy L N s u₀ p (φ₁ p) = 0 := by
    filter_upwards [hsol₁] with p hp
    rwa [← hamZerothOrder_specializes_to_hpm_eq_zero_iff (Ω := Ω) L N s u₀ p (φ₁ p)]
  exact taylorCoeff_eq_of_hpm hL N s u₀ hφ₁ hφ₂ hN hsol₁' hsol₂

/-- **Equivalence of solution series partial sums for HAM and HPM for all `k ≥ 1`**. -/
theorem taylorPartialSum_eq_of_ham_hpm
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} [Module (↥Ω →ᵇ ℝ) Y]
    {L : X →L[ℝ] Y} (hL : Function.Injective L)
    (N : X → Y) (s : Y) (u₀ : X) {φ₁ φ₂ : ℝ → X}
    (hφ₁ : ContDiffAt ℝ ∞ φ₁ 0) (hφ₂ : ContDiffAt ℝ ∞ φ₂ 0)
    (hN : ContDiffAt ℝ ∞ N u₀)
    (hsol₁ : ∀ᶠ p in 𝓝 (0 : ℝ),
      hamZerothOrder L (-1) (1 : ↥Ω →ᵇ ℝ) (nonlinearOp L N s) u₀ p (φ₁ p) = 0)
    (hsol₂ : ∀ᶠ p in 𝓝 (0 : ℝ), hpmHomotopy L N s u₀ p (φ₂ p) = 0)
    (k : ℕ) (_hk : 1 ≤ k) (p : ℝ) :
    taylorPartialSum φ₁ k p = taylorPartialSum φ₂ k p := by
  have hcoeff := taylorCoeff_eq_of_ham_hpm hL N s u₀ hφ₁ hφ₂ hN hsol₁ hsol₂
  simp only [taylorPartialSum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hcoeff j]

end HigherOrderDeformation

/-! ### Degrees-of-Freedom Strictness -/

section DegreesOfFreedom

/-- Whenever `p ≠ 0`, `hbar ≠ -1`, and `nonlinearOp L N s w ≠ 0`, the HAM operator with
convergence-control parameter `hbar` differs strictly from He's HPM operator. -/
theorem hamZerothOrder_ne_hpmHomotopy_of_hbar_ne
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Module (↥Ω →ᵇ ℝ) Y]
    (L : X →L[ℝ] Y) (N : X → Y) (s : Y) (u₀ : X) {hbar p : ℝ} {w : X}
    (hp : p ≠ 0) (hhbar : hbar ≠ -1) (hF : nonlinearOp L N s w ≠ 0) :
    hamZerothOrder L hbar (1 : ↥Ω →ᵇ ℝ) (nonlinearOp L N s) u₀ p w ≠
      hpmHomotopy L N s u₀ p w := by
  intro heq
  rw [← hamZerothOrder_specializes_to_hpm (Ω := Ω) L N s u₀ p w] at heq
  have hdiff : hamZerothOrder L hbar (1 : ↥Ω →ᵇ ℝ) (nonlinearOp L N s) u₀ p w -
      hamZerothOrder L (-1) (1 : ↥Ω →ᵇ ℝ) (nonlinearOp L N s) u₀ p w = 0 := sub_eq_zero.mpr heq
  have hcalc : (-(p * (hbar + 1))) • nonlinearOp L N s w = 0 := by
    rw [hamZerothOrder_apply, hamZerothOrder_apply, one_smul] at hdiff
    rw [← hdiff, sub_sub_sub_cancel_left, ← sub_smul,
      show -(p * (hbar + 1)) = p * -1 - p * hbar by ring]
  rcases smul_eq_zero.mp hcalc with hscalar | hvec
  · have hmul : p * (hbar + 1) = 0 := neg_eq_zero.mp hscalar
    rcases mul_eq_zero.mp hmul with rfl | h1
    · exact hp rfl
    · exact hhbar (eq_neg_of_add_eq_zero_left h1)
  · exact hF hvec

/-- Degrees-of-freedom separation via `hbar`: for every nonempty domain `Ω`, there exist an
injective linear operator `L` with `L u₀ = 0`, a smooth nonlinearity `N`, a parameter
`p ∈ Set.Ioo 0 1`, a state `w` with `F w ≠ 0` and `L w ≠ -F w`, and a convergence-control
parameter `hbar ∉ {0, -1}` that annihilates `hamZerothOrder` while `hpmHomotopy ≠ 0`. -/
theorem exists_ham_zero_not_hpm_zero {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Ω.Nonempty) :
    ∃ (L L_opt : (↥Ω →ᵇ ℝ) →L[ℝ] (↥Ω →ᵇ ℝ)) (N : (↥Ω →ᵇ ℝ) → (↥Ω →ᵇ ℝ))
      (s u₀ w : ↥Ω →ᵇ ℝ) (hbar : ℝ) (H : ↥Ω →ᵇ ℝ) (p : ℝ),
      p ∈ Set.Ioo (0 : ℝ) 1 ∧ hbar ≠ 0 ∧ hbar ≠ -1 ∧ IsUnit H ∧
      L u₀ = 0 ∧ L_opt u₀ = 0 ∧ Function.Injective L ∧ Function.Injective L_opt ∧
      nonlinearOp L N s w ≠ 0 ∧ L w ≠ -nonlinearOp L N s w ∧
      hamZerothOrder L_opt hbar H (nonlinearOp L N s) u₀ p w = 0 ∧
      hpmHomotopy L N s u₀ p w ≠ 0 := by
  let L : (↥Ω →ᵇ ℝ) →L[ℝ] (↥Ω →ᵇ ℝ) := ContinuousLinearMap.id ℝ (↥Ω →ᵇ ℝ)
  let N : (↥Ω →ᵇ ℝ) → (↥Ω →ᵇ ℝ) := fun u ↦ u * u
  refine ⟨L, L, N, 0, 0, 1, 1 / 2, 1, 1 / 2, ?_⟩
  obtain ⟨r₀, hr₀⟩ := hΩ
  have h1_ne : (1 : ↥Ω →ᵇ ℝ) ≠ 0 := by
    intro h
    have hev := congrArg (fun f : ↥Ω →ᵇ ℝ ↦ f ⟨r₀, hr₀⟩) h
    simp at hev
  have h2_eq : nonlinearOp L N (0 : ↥Ω →ᵇ ℝ) 1 = (2 : ℝ) • (1 : ↥Ω →ᵇ ℝ) := by
    ext r
    simp [L, N, two_smul]
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, isUnit_one, rfl, rfl,
    Function.injective_id, Function.injective_id, ?_, ?_, ?_, ?_⟩
  · rw [h2_eq]
    exact smul_ne_zero (by norm_num) h1_ne
  · intro h
    have hev := congrArg (fun f : ↥Ω →ᵇ ℝ ↦ f ⟨r₀, hr₀⟩) h
    simp [L, N] at hev
    norm_num at hev
  · rw [hamZerothOrder_apply, sub_zero, one_smul, h2_eq, smul_smul]
    ext r
    simp [L]
    norm_num
  · intro h
    have hev := congrArg (fun f : ↥Ω →ᵇ ℝ ↦ f ⟨r₀, hr₀⟩) h
    simp [hpmHomotopy_apply, L, N] at hev
    norm_num at hev

/-- Degrees-of-freedom separation via the auxiliary function `H` (keeping `L_opt = L` and
`hbar = -1`): there exists a unit auxiliary function `H ≠ 1` annihilating `hamZerothOrder` at a
point where `hpmHomotopy ≠ 0`. -/
theorem exists_ham_zero_not_hpm_zero_of_aux {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Ω.Nonempty) :
    ∃ (L : (↥Ω →ᵇ ℝ) →L[ℝ] (↥Ω →ᵇ ℝ)) (N : (↥Ω →ᵇ ℝ) → (↥Ω →ᵇ ℝ))
      (s u₀ w : ↥Ω →ᵇ ℝ) (H : ↥Ω →ᵇ ℝ) (p : ℝ),
      p ∈ Set.Ioo (0 : ℝ) 1 ∧ IsUnit H ∧ H ≠ 1 ∧
      L u₀ = 0 ∧ Function.Injective L ∧
      hamZerothOrder L (-1) H (nonlinearOp L N s) u₀ p w = 0 ∧
      hpmHomotopy L N s u₀ p w ≠ 0 := by
  let L : (↥Ω →ᵇ ℝ) →L[ℝ] (↥Ω →ᵇ ℝ) := ContinuousLinearMap.id ℝ (↥Ω →ᵇ ℝ)
  let N : (↥Ω →ᵇ ℝ) → (↥Ω →ᵇ ℝ) := fun u ↦ u * u
  let H : ↥Ω →ᵇ ℝ := -(1 / 2 : ℝ) • (1 : ↥Ω →ᵇ ℝ)
  refine ⟨L, N, 0, 0, 1, H, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_, ?_, rfl,
    Function.injective_id, ?_, ?_⟩
  · refine isUnit_iff_exists_inv.mpr ⟨-(2 : ℝ) • (1 : ↥Ω →ᵇ ℝ), ?_⟩
    ext r
    simp [H]
  · obtain ⟨r₀, hr₀⟩ := hΩ
    intro h
    have hev := congrArg (fun f : ↥Ω →ᵇ ℝ ↦ f ⟨r₀, hr₀⟩) h
    simp [H] at hev
    norm_num at hev
  · ext r
    simp [hamZerothOrder_apply, L, N, H]
    norm_num
  · obtain ⟨r₀, hr₀⟩ := hΩ
    intro h
    have hev := congrArg (fun f : ↥Ω →ᵇ ℝ ↦ f ⟨r₀, hr₀⟩) h
    simp [hpmHomotopy_apply, L, N] at hev
    norm_num at hev

/-- Degrees-of-freedom separation via the optimal auxiliary linear operator `L_opt` (keeping
`hbar = -1` and `H = 1`): there exists an injective `L_opt ≠ L` annihilating `hamZerothOrder` at a
point where `hpmHomotopy ≠ 0`. -/
theorem exists_ham_zero_not_hpm_zero_of_linear {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Ω.Nonempty) :
    ∃ (L L_opt : (↥Ω →ᵇ ℝ) →L[ℝ] (↥Ω →ᵇ ℝ)) (N : (↥Ω →ᵇ ℝ) → (↥Ω →ᵇ ℝ))
      (s u₀ w : ↥Ω →ᵇ ℝ) (p : ℝ),
      p ∈ Set.Ioo (0 : ℝ) 1 ∧ L_opt ≠ L ∧
      L u₀ = 0 ∧ L_opt u₀ = 0 ∧ Function.Injective L ∧ Function.Injective L_opt ∧
      hamZerothOrder L_opt (-1) (1 : ↥Ω →ᵇ ℝ) (nonlinearOp L N s) u₀ p w = 0 ∧
      hpmHomotopy L N s u₀ p w ≠ 0 := by
  let L : (↥Ω →ᵇ ℝ) →L[ℝ] (↥Ω →ᵇ ℝ) := ContinuousLinearMap.id ℝ (↥Ω →ᵇ ℝ)
  let L_opt : (↥Ω →ᵇ ℝ) →L[ℝ] (↥Ω →ᵇ ℝ) := -(2 : ℝ) • L
  let N : (↥Ω →ᵇ ℝ) → (↥Ω →ᵇ ℝ) := fun u ↦ u * u
  refine ⟨L, L_opt, N, 0, 0, 1, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_, rfl, L_opt.map_zero,
    Function.injective_id, ?_, ?_, ?_⟩
  · obtain ⟨r₀, hr₀⟩ := hΩ
    intro h
    have hev := congrArg (fun T : (↥Ω →ᵇ ℝ) →L[ℝ] (↥Ω →ᵇ ℝ) ↦ T 1 ⟨r₀, hr₀⟩) h
    simp [L, L_opt] at hev
    norm_num at hev
  · intro x y hxy
    have hxy' : (-(2 : ℝ)) • x = (-(2 : ℝ)) • y := by simpa [L_opt, L] using hxy
    exact smul_right_injective (↥Ω →ᵇ ℝ) (by norm_num : (-(2 : ℝ)) ≠ 0) hxy'
  · ext r
    simp [hamZerothOrder_apply, L, L_opt, N]
    norm_num
  · obtain ⟨r₀, hr₀⟩ := hΩ
    intro h
    have hev := congrArg (fun f : ↥Ω →ᵇ ℝ ↦ f ⟨r₀, hr₀⟩) h
    simp [hpmHomotopy_apply, L, N] at hev
    norm_num at hev

end DegreesOfFreedom

end Papers.arxiv_2604_13063
