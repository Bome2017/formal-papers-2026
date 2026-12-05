module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshuai Chu, Pingyao Feng, Vadim A.
   Kolotilov, Alexander Kurganov, Vladimir V. Ostapenko, "Novel Adaptive Methods for Hyperbolic
   Conservation Laws Based on New Quasi-Linear Seventh- and Ninth-Order Schemes",
   arXiv:2607.16918, https://arxiv.org/abs/2607.16918v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16918.QuasiLinear1DFlux
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Quasi-Linear Schemes: Literal Viscosity Disproof and Time-Step Scaling

This module formalizes the counterexample to the literal line-327 general viscosity numerical flux
formula, exact algebraic operator expansion on linear advection, fixed-Courant and power-law
time-step PDE truncation error bounds, and the exact counterexamples and CFL-scaled repair for
Remark 2.1 of Chu, Feng, Kolotilov, Kurganov, and Ostapenko (`arXiv:2607.16918v1`), all proved
under standard Lean axioms.

## Main declarations

* **Literal viscosity-flux disproof**: `qlViscosityFlux1DPaperLiteral`, `qlFluxStep1DPaperLiteral`,
  `qlCentralFluxDeriv_nyquist_eq_zero`, `qlStep1D_four_nyquist_eq_zero`,
  `qlFluxStep1D_four_nyquist_eq_zero`, `qlFluxStep1DPaperLiteral_four_nyquist_eq_two`.
* **Time-step scaling and Remark 2.1 counterexamples/repair**: `qlStep1D_linear_advection_expand`,
  `qlStep1D_advection_fixed_courant_pde_error_isBigO`,
  `not_qlStep1D_four_cos_unscaled_dt_pde_error_isBigO`,
  `not_qlStep1D_five_cos_unscaled_dt_pde_error_isBigO`,
  `qlStep1D_cfl_scaled_viscosity_pde_error_isBigO`.

## Source correspondence

`Chu_Feng_Kolotilov_Kurganov_Ostapenko.tex`:
* Line 327 and lines 513–517 (Remark 2.1): `qlViscosityFlux1DPaperLiteral`,
  `qlFluxStep1DPaperLiteral_four_nyquist_eq_two`,
  `not_qlStep1D_four_cos_unscaled_dt_pde_error_isBigO`,
  `not_qlStep1D_five_cos_unscaled_dt_pde_error_isBigO`,
  `qlStep1D_cfl_scaled_viscosity_pde_error_isBigO`.

## Formalization Notes

1. **Line 327 general viscosity numerical flux formula (`arXiv:2607.16918v1`, `\S 2.1`)**:
   Line 327 prints $\bm\omega_{j+1/2}^n := \frac{3B}{2\lambda^n}\sum_{i=1-\ell}^\ell (-1)^{i+\ell}
   \binom{2\ell-1}{i+\ell-1}\mF(\mU_{j+i})$, which applies the physical flux $\mF$ instead of the
   conserved state $\mU^n$ and uses the sign $(-1)^{i+\ell}$ instead of $(-1)^{i+1}$ (as already
   reflected in the explicit $\ell=4,5$ formulas `(2.1bb1)` and `(2.1bb2)`). Even on scalar linear
   advection $\mF = \mathrm{id}$ ($\ell = 4$, $B = 1/256$, $\Delta t = 1/2$, $\Delta x = 1$,
   Nyquist mode $U_j = (-1)^j$), the literal line-327 scheme evaluates to $2 \neq 0$, whereas
   `(2.1a)` and repaired `qlFluxStep1D` both evaluate to $0$.
2. **Lines 513–517 time-step scaling remark (`arXiv:2607.16918v1`, `\S 2.4`, Remark 2.1)**:
   In `(2.1a)`, the viscosity term contributes $(-1)^\ell \frac{3(\Delta x)^{2\ell}}{2\Delta t} B
   (D_x^{2\ell}\mU)_j^n$ to the PDE operator, scaling as $\Theta((\Delta x)^{2\ell}/\Delta t)$.
   When $\Delta t = (\Delta x)^{7/3}$ ($\ell = 4$, $B = 1/256$) or $\Delta t = (\Delta x)^3$
   ($\ell = 5$, $B = 1/1024$) with fixed $B > 0$, this term is $\Theta((\Delta x)^{17/3})$ or
   $\Theta((\Delta x)^7)$, preventing $\mathcal{O}((\Delta x)^7)$ or $\mathcal{O}((\Delta x)^9)$
   PDE local truncation accuracy on $\psi(x,t) = \cos(x - t)$ at $(0,0)$. Scaling $B_{\mathrm{eff}}
   = B (\Delta t / \Delta x)$ restores full $(2\ell - 1)$-st order accuracy.
-/

@[expose] public section

open Filter Set Polynomial
open scoped Asymptotics Topology

namespace Papers.arxiv_2607_16918

/-! ### 5. Literal Viscosity-Flux Disproof and Time-Step Scaling Accuracy Analysis -/

section ErrataAndTimeStepScaling1D

section PaperLiteralFlux

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Unamended literal viscosity numerical flux printed in the general formula of the source paper,
carrying the sign $(-1)^{q + 1}$ (corresponding to $(-1)^{i + \ell}$) and evaluating the physical
flux $F(U_{j + q + 1 - \ell})$. -/
noncomputable def qlViscosityFlux1DPaperLiteral (ℓ : ℕ) (B lam : ℝ) (F : V → V) (U : ℤ → V)
    (j : ℤ) : V :=
  ((3 * B) / (2 * lam)) • ∑ q ∈ Finset.range (2 * ℓ),
    ((-1 : ℝ) ^ (q + 1) * (Nat.choose (2 * ℓ - 1) q : ℝ)) • F (U (j + (q : ℤ) + 1 - (ℓ : ℤ)))

/-- Full one-step update using `qlViscosityFlux1DPaperLiteral` in Stage II's numerical flux. -/
noncomputable def qlFluxStep1DPaperLiteral (ℓ : ℕ) (B lam : ℝ) (F : V → V) (U : ℤ → V)
    (j : ℤ) : V :=
  let FII : ℤ → V := fun m ↦ qlNumFluxL1D ℓ F (qlFluxStageII1D ℓ lam F U) m -
    qlViscosityFlux1DPaperLiteral ℓ B lam F U m
  (1 / 3 : ℝ) • U j + (2 / 3 : ℝ) • (qlFluxStageII1D ℓ lam F U j - lam • (FII j - FII (j - 1)))

end PaperLiteralFlux

private lemma neg_one_zpow_add_nat (j : ℤ) (i : ℕ) :
    (-1 : ℝ) ^ (j + (i : ℤ)) = (-1 : ℝ) ^ j * (-1 : ℝ) ^ i := by
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast]

private lemma neg_one_zpow_sub_nat (j : ℤ) (i : ℕ) :
    (-1 : ℝ) ^ (j - (i : ℤ)) = (-1 : ℝ) ^ j * (-1 : ℝ) ^ i := by
  rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_neg, zpow_natCast]
  have hinv : ((-1 : ℝ) ^ i)⁻¹ = (-1 : ℝ) ^ i := by
    rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, pow_mul]; norm_num
    · rw [pow_add, pow_mul]; norm_num
  rw [hinv]

/-- On the Nyquist grid mode $U_j = (-1)^j$ for unit-speed linear advection ($F = \mathrm{id}$),
the central-difference flux derivative vanishes identically at every grid node. -/
theorem qlCentralFluxDeriv_nyquist_eq_zero (ℓ : ℕ) (dx : ℝ) (j : ℤ) :
    qlCentralFluxDeriv ℓ dx id (fun m : ℤ ↦ (-1 : ℝ) ^ m) j = 0 := by
  simp only [qlCentralFluxDeriv_def, id_eq, neg_one_zpow_add_nat, neg_one_zpow_sub_nat, sub_self,
    smul_zero, Finset.sum_const_zero]

/-- On scalar linear advection ($F = \mathrm{id}$, $\ell = 4$, $B = 1/256$, $\Delta t = 1/2$,
$\Delta x = 1$), the central-difference QL scheme annihilates the Nyquist mode $U_j = (-1)^j$ at
$j = 0$, matching $g(1/2, 1/256, \pi) = 0$. -/
theorem qlStep1D_four_nyquist_eq_zero :
    qlStep1D 4 (1 / 2) 1 (1 / 256) id (fun m : ℤ ↦ (-1 : ℝ) ^ m) 0 = 0 := by
  have hI : qlStageI1D 4 (1 / 2) 1 id (fun m : ℤ ↦ (-1 : ℝ) ^ m) =
      fun m : ℤ ↦ (-1 : ℝ) ^ m := by
    ext m; simp [qlStageI1D_def, qlCentralFluxDeriv_nyquist_eq_zero]
  have hII : qlStageII1D 4 (1 / 2) 1 id (fun m : ℤ ↦ (-1 : ℝ) ^ m) =
      fun m : ℤ ↦ (-1 : ℝ) ^ m := by
    ext m; rw [qlStageII1D_def, hI]; simp only [qlCentralFluxDeriv_nyquist_eq_zero, smul_eq_mul,
      mul_zero, sub_zero]; ring
  rw [qlStep1D_def, hII, qlCentralFluxDeriv_nyquist_eq_zero, zero_add]
  simp only [qlViscosityDiff_def, show 2 * 4 = 8 by norm_num, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add, smul_eq_mul]
  norm_num [Nat.choose]

/-- The repaired conservative flux-difference scheme `qlFluxStep1D` likewise annihilates the
Nyquist mode at $j = 0$ ($\ell = 4$, $B = 1/256$, $\lambda = 1/2$). -/
theorem qlFluxStep1D_four_nyquist_eq_zero :
    qlFluxStep1D 4 (1 / 256) (1 / 2) id (fun m : ℤ ↦ (-1 : ℝ) ^ m) 0 = 0 := by
  have heq := congrFun
    (qlFluxStep1D_eq_qlStep1D (ℓ := 4) (dt := 1 / 2) (dx := 1) (by omega) (by norm_num)
      one_ne_zero (1 / 256) id (fun m : ℤ ↦ (-1 : ℝ) ^ m)) 0
  simpa [div_one] using heq.trans qlStep1D_four_nyquist_eq_zero

/-- Disproof of the literal viscosity-flux formula: on scalar linear advection ($F = \mathrm{id}$,
$\ell = 4$, $B = 1/256$, $\lambda = 1/2$, Nyquist mode $U_j = (-1)^j$),
`qlFluxStep1DPaperLiteral` evaluates to $2 \neq 0$, violating both equivalence with `qlStep1D` and
unit-disk von Neumann stability ($|2| > 1$). -/
theorem qlFluxStep1DPaperLiteral_four_nyquist_eq_two :
    qlFluxStep1DPaperLiteral 4 (1 / 256) (1 / 2) id (fun m : ℤ ↦ (-1 : ℝ) ^ m) 0 = 2 ∧
      qlFluxStep1DPaperLiteral 4 (1 / 256) (1 / 2) id (fun m : ℤ ↦ (-1 : ℝ) ^ m) 0 ≠
        qlStep1D 4 (1 / 2) 1 (1 / 256) id (fun m : ℤ ↦ (-1 : ℝ) ^ m) 0 := by
  have hflux_zero : ∀ j : ℤ,
      qlNumFluxL1D 4 id (fun m : ℤ ↦ (-1 : ℝ) ^ m) j -
        qlNumFluxL1D 4 id (fun m : ℤ ↦ (-1 : ℝ) ^ m) (j - 1) = 0 := fun j ↦ by
    have h := qlCentralFluxDeriv_nyquist_eq_zero 4 1 j
    rw [qlCentralFluxDeriv_def, inv_one, one_smul] at h
    rw [qlNumFluxL1D_sub_prev (by omega : 1 ≤ 4), h]
  have hI : qlFluxStageI1D 4 (1 / 2) id (fun m : ℤ ↦ (-1 : ℝ) ^ m) =
      fun m : ℤ ↦ (-1 : ℝ) ^ m := by
    ext j; rw [qlFluxStageI1D_def, hflux_zero, smul_zero, sub_zero]
  have hII : qlFluxStageII1D 4 (1 / 2) id (fun m : ℤ ↦ (-1 : ℝ) ^ m) =
      fun m : ℤ ↦ (-1 : ℝ) ^ m := by
    ext j; rw [qlFluxStageII1D_def, hI, hflux_zero, smul_zero, sub_zero, smul_eq_mul, smul_eq_mul]
    ring
  have hval : qlFluxStep1DPaperLiteral 4 (1 / 256) (1 / 2) id (fun m : ℤ ↦ (-1 : ℝ) ^ m) 0 = 2 := by
    simp only [qlFluxStep1DPaperLiteral, hII]
    have hsplit : (qlNumFluxL1D 4 id (fun m : ℤ ↦ (-1 : ℝ) ^ m) 0 -
          qlViscosityFlux1DPaperLiteral 4 (1 / 256) (1 / 2) id (fun m : ℤ ↦ (-1 : ℝ) ^ m) 0) -
        (qlNumFluxL1D 4 id (fun m : ℤ ↦ (-1 : ℝ) ^ m) (0 - 1) -
          qlViscosityFlux1DPaperLiteral 4 (1 / 256) (1 / 2) id (fun m : ℤ ↦ (-1 : ℝ) ^ m)
            (0 - 1)) =
        (qlNumFluxL1D 4 id (fun m : ℤ ↦ (-1 : ℝ) ^ m) 0 -
          qlNumFluxL1D 4 id (fun m : ℤ ↦ (-1 : ℝ) ^ m) (0 - 1)) -
        (qlViscosityFlux1DPaperLiteral 4 (1 / 256) (1 / 2) id (fun m : ℤ ↦ (-1 : ℝ) ^ m) 0 -
          qlViscosityFlux1DPaperLiteral 4 (1 / 256) (1 / 2) id (fun m : ℤ ↦ (-1 : ℝ) ^ m)
            (0 - 1)) := by ring
    rw [hsplit, hflux_zero 0, zero_sub]
    simp only [qlViscosityFlux1DPaperLiteral, id_eq, show 2 * 4 = 8 by norm_num,
      show 8 - 1 = 7 by norm_num, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, smul_eq_mul]
    norm_num [Nat.choose]
  exact ⟨hval, by rw [hval, qlStep1D_four_nyquist_eq_zero]; norm_num⟩

private lemma qlCentralFluxDeriv_linear_shift (ℓ : ℕ) (dx : ℝ) (U : ℤ → ℝ) (j k : ℤ) :
    qlCentralFluxDeriv ℓ dx id (fun m ↦ U (m + k)) j =
      qlCentralFluxDeriv ℓ dx id U (j + k) := by
  simp only [qlCentralFluxDeriv_def, id_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show j + (i : ℤ) + k = j + k + (i : ℤ) by ring,
    show j - (i : ℤ) + k = j + k - (i : ℤ) by ring]

private lemma qlCentralFluxDeriv_linear_add (ℓ : ℕ) (dx : ℝ) (U W : ℤ → ℝ) (j : ℤ) :
    qlCentralFluxDeriv ℓ dx id (fun m ↦ U m + W m) j =
      qlCentralFluxDeriv ℓ dx id U j + qlCentralFluxDeriv ℓ dx id W j := by
  simp only [qlCentralFluxDeriv_def, id_eq, smul_eq_mul, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma qlCentralFluxDeriv_linear_sub (ℓ : ℕ) (dx : ℝ) (U W : ℤ → ℝ) (j : ℤ) :
    qlCentralFluxDeriv ℓ dx id (fun m ↦ U m - W m) j =
      qlCentralFluxDeriv ℓ dx id U j - qlCentralFluxDeriv ℓ dx id W j := by
  simp only [qlCentralFluxDeriv_def, id_eq, smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma qlCentralFluxDeriv_linear_smul (ℓ : ℕ) (dx c : ℝ) (U : ℤ → ℝ) (j : ℤ) :
    qlCentralFluxDeriv ℓ dx id (fun m ↦ c * U m) j =
      c * qlCentralFluxDeriv ℓ dx id U j := by
  simp only [qlCentralFluxDeriv_def, id_eq, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact algebraic operator expansion of `qlStep1D` on scalar linear advection ($F = \mathrm{id}$):
$U^{n+1} = U - \Delta t D_1 U + \frac{1}{2}(\Delta t)^2 D_1^2 U - \frac{1}{6}(\Delta t)^3 D_1^3 U
- (-1)^\ell (\Delta x)^{2\ell} B (D_x^{2\ell} U)$. -/
theorem qlStep1D_linear_advection_expand (ℓ : ℕ) (dt dx B : ℝ) (hdt : dt ≠ 0)
    (U : ℤ → ℝ) (j : ℤ) :
    let D1 : (ℤ → ℝ) → ℤ → ℝ := qlCentralFluxDeriv ℓ dx id
    qlStep1D ℓ dt dx B id U j =
      U j - dt * D1 U j + (dt ^ 2 / 2) * D1 (D1 U) j - (dt ^ 3 / 6) * D1 (D1 (D1 U)) j -
        (-1 : ℝ) ^ ℓ * dx ^ (2 * ℓ) * B * qlViscosityDiff ℓ dx U j := by
  intro D1
  have hI : qlStageI1D ℓ dt dx id U = fun m ↦ U m - dt * D1 U m := by
    ext m; simp [qlStageI1D_def, D1]
  have hD1_I : D1 (qlStageI1D ℓ dt dx id U) = fun m ↦ D1 U m - dt * D1 (D1 U) m := by
    ext m; rw [hI]; exact (qlCentralFluxDeriv_linear_sub ℓ dx _ _ m).trans
      (by rw [qlCentralFluxDeriv_linear_smul])
  have hII : qlStageII1D ℓ dt dx id U =
      fun m ↦ U m - (dt / 2) * D1 U m + (dt ^ 2 / 4) * D1 (D1 U) m := by
    ext m; rw [qlStageII1D_def, hI, show qlCentralFluxDeriv ℓ dx id (fun m ↦ U m - dt * D1 U m) m =
      D1 (fun m ↦ U m - dt * D1 U m) m from rfl, ← hI, hD1_I]
    simp only [hI, smul_eq_mul]; ring
  have hD1_II : D1 (qlStageII1D ℓ dt dx id U) j =
      D1 U j - (dt / 2) * D1 (D1 U) j + (dt ^ 2 / 4) * D1 (D1 (D1 U)) j := by
    rw [hII]
    exact (qlCentralFluxDeriv_linear_add ℓ dx _ _ j).trans <|
      by rw [qlCentralFluxDeriv_linear_sub, qlCentralFluxDeriv_linear_smul,
        qlCentralFluxDeriv_linear_smul]
  rw [qlStep1D_def, show qlCentralFluxDeriv ℓ dx id (qlStageII1D ℓ dt dx id U) j =
    D1 (qlStageII1D ℓ dt dx id U) j from rfl, hD1_II, hII]
  simp only [smul_eq_mul]; field_simp [hdt]; ring

private noncomputable def qlDiffPoly (ℓ : ℕ) (dx : ℝ) (p : ℝ[X]) : ℝ[X] :=
  C dx⁻¹ * ∑ i ∈ Finset.Icc 1 ℓ,
    C (qlDiffWeight ℓ i) * (p.comp (X + C ((i : ℝ) * dx)) - p.comp (X - C ((i : ℝ) * dx)))

private lemma qlDiffPoly_add (ℓ : ℕ) (dx : ℝ) (p q : ℝ[X]) :
    qlDiffPoly ℓ dx (p + q) = qlDiffPoly ℓ dx p + qlDiffPoly ℓ dx q := by
  simp only [qlDiffPoly, Polynomial.add_comp]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma qlDiffPoly_smul (ℓ : ℕ) (dx c : ℝ) (p : ℝ[X]) :
    qlDiffPoly ℓ dx (C c * p) = C c * qlDiffPoly ℓ dx p := by
  simp only [qlDiffPoly, Polynomial.mul_comp, Polynomial.C_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_sub, mul_sub]
  ring

private lemma qlDiffPoly_eval (ℓ : ℕ) (dx : ℝ) (p : ℝ[X]) (y : ℝ) :
    (qlDiffPoly ℓ dx p).eval y =
      qlCentralFluxDeriv ℓ dx id (fun j : ℤ ↦ p.eval (y + (j : ℝ) * dx)) 0 := by
  simp only [qlDiffPoly, qlCentralFluxDeriv_def, id_eq, zero_add, zero_sub, Int.cast_neg,
    Int.cast_natCast, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show y - (i : ℝ) * dx = y + -(i : ℝ) * dx by ring]

private lemma qlDiffPoly_iter_eval :
    ∀ (m : ℕ) (ℓ : ℕ) (dx : ℝ) (p : ℝ[X]) (x : ℝ) (j : ℤ),
      ((qlDiffPoly ℓ dx)^[m] p).eval (x + (j : ℝ) * dx) =
        (qlCentralFluxDeriv ℓ dx id)^[m] (fun k : ℤ ↦ p.eval (x + (k : ℝ) * dx)) j
  | 0, _, _, _, _, _ => rfl
  | m + 1, ℓ, dx, p, x, j => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hfun : (fun k : ℤ ↦ (qlDiffPoly ℓ dx p).eval (x + (k : ℝ) * dx)) =
        qlCentralFluxDeriv ℓ dx id (fun k : ℤ ↦ p.eval (x + (k : ℝ) * dx)) := by
      ext k
      rw [qlDiffPoly_eval]
      simp only [qlCentralFluxDeriv_def, id_eq, zero_add, zero_sub, Int.cast_neg, Int.cast_natCast,
        smul_eq_mul]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; congr 1
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    rw [← hfun]
    exact qlDiffPoly_iter_eval m ℓ dx (qlDiffPoly ℓ dx p) x j

private lemma qlDiffPoly_X_pow_sub_deriv_deg {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {dx : ℝ} (hdx : dx ≠ 0)
    (r m : ℕ) (hr : r ≤ 2 * ℓ + m) :
    ((qlDiffPoly ℓ dx (X ^ r) - (X ^ r : ℝ[X]).derivative).degree) < (m : WithBot ℕ) := by
  have hexpand' : ∀ a : ℝ, (X + C a) ^ r - (X - C a) ^ r =
      ∑ k ∈ Finset.range (r + 1),
        C ((Nat.choose r k : ℝ) * (a ^ (r - k) - (-a) ^ (r - k))) * X ^ k := fun a ↦ by
    rw [add_pow, show X - C a = X + C (-a) by rw [C_neg, sub_eq_add_neg], add_pow,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← C_pow, ← C_pow, ← C_eq_natCast, C_mul, C_sub]
    ring
  have hdiff_poly : qlDiffPoly ℓ dx (X ^ r) =
      ∑ k ∈ Finset.range (r + 1),
        C (dx⁻¹ * (Nat.choose r k : ℝ) * ∑ i ∈ Finset.Icc 1 ℓ,
          qlDiffWeight ℓ i * (((i : ℝ) * dx) ^ (r - k) - (-((i : ℝ) * dx)) ^ (r - k))) *
          X ^ k := by
    simp only [qlDiffPoly]
    have hterm_id : ∀ i ∈ Finset.Icc 1 ℓ,
        C (qlDiffWeight ℓ i) *
            ((X ^ r : ℝ[X]).comp (X + C ((i : ℝ) * dx)) -
              (X ^ r : ℝ[X]).comp (X - C ((i : ℝ) * dx))) =
          ∑ k ∈ Finset.range (r + 1),
            C (qlDiffWeight ℓ i * ((Nat.choose r k : ℝ) *
              (((i : ℝ) * dx) ^ (r - k) - (-((i : ℝ) * dx)) ^ (r - k)))) * X ^ k :=
      fun i _ ↦ by
        rw [Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.X_comp,
          hexpand', Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_assoc, ← C_mul]
    rw [Finset.sum_congr rfl hterm_id, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_mul, ← map_sum, ← mul_assoc, ← C_mul]
    congr 1; congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hcoeff_small : ∀ k ∈ Finset.range (r + 1), r - k ≤ 2 * ℓ →
      dx⁻¹ * (Nat.choose r k : ℝ) * ∑ i ∈ Finset.Icc 1 ℓ,
        qlDiffWeight ℓ i * (((i : ℝ) * dx) ^ (r - k) - (-((i : ℝ) * dx)) ^ (r - k)) =
      if k + 1 = r then (r : ℝ) else 0 := fun k hk hle ↦ by
    rw [Finset.mem_range] at hk
    rcases eq_or_ne (r - k) 0 with h0 | hpos
    · have : k = r := by omega
      subst this; simp
    · have hex := qlCentralFluxDeriv_poly_exact hℓ one_ne_zero (X ^ (r - k))
        (by rw [Polynomial.degree_X_pow]; exact WithBot.coe_le_coe.mpr hle) 0
      simp only [qlCentralFluxDeriv_def, id_eq, inv_one, zero_add, zero_sub, mul_one,
        Int.cast_neg, Int.cast_natCast, smul_eq_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.derivative_X_pow, Polynomial.eval_mul] at hex
      have hfactor : ∑ i ∈ Finset.Icc 1 ℓ,
          qlDiffWeight ℓ i * (((i : ℝ) * dx) ^ (r - k) - (-((i : ℝ) * dx)) ^ (r - k)) =
          dx ^ (r - k) * ∑ i ∈ Finset.Icc 1 ℓ,
            qlDiffWeight ℓ i * ((i : ℝ) ^ (r - k) - (-(i : ℝ)) ^ (r - k)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show -(i * dx) = -(i : ℝ) * dx by ring, mul_pow, mul_pow]; ring
      rw [hfactor]
      have hex1 : ∑ x ∈ Finset.Icc 1 ℓ,
          qlDiffWeight ℓ x * ((x : ℝ) ^ (r - k) - (-(x : ℝ)) ^ (r - k)) =
          ((r - k : ℕ) : ℝ) * (0 : ℝ) ^ (r - k - 1) := by
        simpa using hex
      rw [hex1]
      rcases eq_or_ne (r - k) 1 with h1 | hgt1
      · have hkr : k + 1 = r := by omega
        subst hkr
        rw [ite_eq_left rfl, show (k + 1) - k = 1 by omega, pow_one, Nat.sub_self, pow_zero,
          mul_one, Nat.cast_one, Nat.choose_succ_self_right]
        field_simp [hdx]
      · have hk1 : k + 1 ≠ r := by omega
        rw [ite_eq_right (fun h ↦ hk1 h), zero_pow (by omega : r - k - 1 ≠ 0), mul_zero,
          mul_zero, mul_zero]
  have hderiv_sum : (X ^ r : ℝ[X]).derivative =
      ∑ k ∈ Finset.range (r + 1),
        C (if k + 1 = r then (r : ℝ) else 0) * X ^ k := by
    rw [Polynomial.derivative_X_pow]
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    · rw [Finset.sum_eq_single (r - 1)
        (fun k _ hk ↦ by rw [ite_eq_right (fun h ↦ hk (by omega)), map_zero, zero_mul])
        (fun hnot ↦ (hnot (Finset.mem_range.mpr (by omega : r - 1 < r + 1))).elim),
        ite_eq_left (by omega), map_natCast]
  rw [hdiff_poly, hderiv_sum, ← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  exact (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun k hk ↦ by
    by_cases hle : r - k ≤ 2 * ℓ
    · have hzero : (C (if k + 1 = r then (r : ℝ) else 0) * X ^ k -
          C (if k + 1 = r then (r : ℝ) else 0) * X ^ k) = 0 := sub_self _
      rw [hcoeff_small k hk hle, hzero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe m
    · have hkm : k < m := by omega
      rw [← sub_mul, ← map_sub]
      refine lt_of_le_of_lt ((Polynomial.degree_mul_le _ _).trans ?_)
        (WithBot.coe_lt_coe.mpr hkm)
      calc (C _).degree + (X ^ k : ℝ[X]).degree
          ≤ 0 + (X ^ k : ℝ[X]).degree := add_le_add Polynomial.degree_C_le le_rfl
        _ = (k : WithBot ℕ) := by rw [zero_add, Polynomial.degree_X_pow]

private lemma qlDiffPoly_sub_deriv_deg_lt {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {dx : ℝ} (hdx : dx ≠ 0) :
    ∀ (m : ℕ) (p : ℝ[X]), p.degree ≤ (2 * ℓ + m : ℕ) →
      (qlDiffPoly ℓ dx p - p.derivative).degree < (m : WithBot ℕ) := fun m p hp ↦ by
  have hp_repr : p = ∑ r ∈ p.support, C (p.coeff r) * X ^ r := by
    rw [← Polynomial.as_sum_support_C_mul_X_pow p]
  have hdeg_supp : ∀ r ∈ p.support, r ≤ 2 * ℓ + m := fun r hr ↦ by
    have hle := Polynomial.le_degree_of_mem_supp r hr
    exact WithBot.coe_le_coe.mp (hle.trans hp)
  have hQ_sum : qlDiffPoly ℓ dx p - p.derivative =
      ∑ r ∈ p.support, C (p.coeff r) * (qlDiffPoly ℓ dx (X ^ r) - (X ^ r : ℝ[X]).derivative) := by
    have hlin1 : qlDiffPoly ℓ dx p =
        ∑ r ∈ p.support, C (p.coeff r) * qlDiffPoly ℓ dx (X ^ r) := by
      conv_lhs => rw [hp_repr]
      clear hp hp_repr hdeg_supp
      induction p.support using Finset.induction with
      | empty => simp [qlDiffPoly]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, qlDiffPoly_add, qlDiffPoly_smul, ih, Finset.sum_insert ha]
    have hlin2 : p.derivative =
        ∑ r ∈ p.support, C (p.coeff r) * (X ^ r : ℝ[X]).derivative := by
      conv_lhs => rw [hp_repr, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
    rw [hlin1, hlin2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_sub]
  rw [hQ_sum]
  refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
  exact (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun r hr ↦ by
    refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
    have hd1 : (C (p.coeff r)).degree ≤ 0 := Polynomial.degree_C_le
    have hd2 := qlDiffPoly_X_pow_sub_deriv_deg hℓ hdx r m (hdeg_supp r hr)
    calc (C (p.coeff r)).degree + (qlDiffPoly ℓ dx (X ^ r) - (X ^ r : ℝ[X]).derivative).degree
        ≤ 0 + (qlDiffPoly ℓ dx (X ^ r) - (X ^ r : ℝ[X]).derivative).degree :=
          add_le_add hd1 le_rfl
      _ = (qlDiffPoly ℓ dx (X ^ r) - (X ^ r : ℝ[X]).derivative).degree := zero_add _
      _ < (m : WithBot ℕ) := hd2

private lemma qlDiffPoly_iter_eq_deriv_iter {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {dx : ℝ} (hdx : dx ≠ 0) :
    ∀ (m : ℕ) (p : ℝ[X]), p.degree ≤ (2 * ℓ + m - 1 : ℕ) →
      (qlDiffPoly ℓ dx)^[m] p = Polynomial.derivative^[m] p
  | 0, _, _ => rfl
  | 1, p, hp => by
    have hlt := qlDiffPoly_sub_deriv_deg_lt hℓ hdx 0 p (by simpa using hp)
    have hzero : qlDiffPoly ℓ dx p - p.derivative = 0 := by
      by_contra hne
      rw [Polynomial.degree_eq_natDegree hne] at hlt
      exact absurd hlt (not_lt_of_ge (WithBot.coe_le_coe.mpr (Nat.zero_le _)))
    simpa using sub_eq_zero.mp hzero
  | m + 2, p, hp => by
    have hadd : qlDiffPoly ℓ dx p = p.derivative + (qlDiffPoly ℓ dx p - p.derivative) := by abel
    have hlin_iter : ∀ (k : ℕ) (a b : ℝ[X]),
        (qlDiffPoly ℓ dx)^[k] (a + b) = (qlDiffPoly ℓ dx)^[k] a + (qlDiffPoly ℓ dx)^[k] b :=
      fun k ↦ by
        induction k with
        | zero => intro a b; rfl
        | succ k ih =>
          intro a b; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            Function.iterate_succ_apply', ih, qlDiffPoly_add]
    have hp_m1 : p.derivative.degree ≤ (2 * ℓ + (m + 1) - 1 : ℕ) := by
      rcases eq_or_ne p 0 with rfl | hp0
      · simp
      · have hlt := lt_of_lt_of_le (Polynomial.degree_derivative_lt hp0) hp
        rcases eq_or_ne p.derivative 0 with hd0 | hd0
        · simp [hd0]
        · rw [Polynomial.degree_eq_natDegree hd0] at hlt ⊢
          have hlt' : p.derivative.natDegree < 2 * ℓ + (m + 2) - 1 := WithBot.coe_lt_coe.mp hlt
          exact WithBot.coe_le_coe.mpr (Nat.le_pred_of_lt hlt')
    have hQ_lt : (qlDiffPoly ℓ dx p - p.derivative).degree < ((m + 1 : ℕ) : WithBot ℕ) :=
      qlDiffPoly_sub_deriv_deg_lt hℓ hdx (m + 1) p
        (by rw [show 2 * ℓ + (m + 1) = 2 * ℓ + (m + 2) - 1 by omega]; exact hp)
    have hQ_le : (qlDiffPoly ℓ dx p - p.derivative).degree ≤ (2 * ℓ + (m + 1) - 1 : ℕ) := by
      have hℓ1 : 1 ≤ ℓ := hℓ
      have h_nat : m + 1 ≤ 2 * ℓ + (m + 1) - 1 := by omega
      exact le_trans hQ_lt.le (WithBot.coe_le_coe.mpr h_nat)
    have hQ_deriv0 : Polynomial.derivative^[m + 1] (qlDiffPoly ℓ dx p - p.derivative) = 0 := by
      have hiter_zero : ∀ k : ℕ, ∀ q : ℝ[X], q.degree < (k : WithBot ℕ) →
          Polynomial.derivative^[k] q = 0 := fun k ↦ by
        induction k with
        | zero =>
          intro q hq
          by_contra hq0
          change q ≠ 0 at hq0
          rw [Polynomial.degree_eq_natDegree hq0] at hq
          exact absurd hq (not_lt_of_ge (WithBot.coe_le_coe.mpr (Nat.zero_le _)))
        | succ k ih =>
          intro q hq
          rw [Function.iterate_succ_apply]
          refine ih q.derivative ?_
          rcases eq_or_ne q 0 with rfl | hq0
          · simp
          · rw [Polynomial.degree_eq_natDegree hq0] at hq
            have hq_nat : q.natDegree ≤ k := Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp hq)
            exact lt_of_lt_of_le (Polynomial.degree_derivative_lt hq0)
              (by rw [Polynomial.degree_eq_natDegree hq0]; exact WithBot.coe_le_coe.mpr hq_nat)
      exact hiter_zero (m + 1) _ hQ_lt
    rw [Function.iterate_succ_apply, hadd, hlin_iter,
      qlDiffPoly_iter_eq_deriv_iter hℓ hdx (m + 1) p.derivative hp_m1,
      qlDiffPoly_iter_eq_deriv_iter hℓ hdx (m + 1) (qlDiffPoly ℓ dx p - p.derivative) hQ_le,
      hQ_deriv0, add_zero, ← Function.iterate_succ_apply]

private lemma qlCentralFluxDeriv_iter_poly_exact (m : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {dx : ℝ} (hdx : dx ≠ 0) (p : ℝ[X]) (hp : p.degree ≤ (2 * ℓ + m - 1 : ℕ)) (x : ℝ) :
    (qlCentralFluxDeriv ℓ dx id)^[m] (fun j : ℤ ↦ p.eval (x + (j : ℝ) * dx)) =
      fun j : ℤ ↦ (Polynomial.derivative^[m] p).eval (x + (j : ℝ) * dx) := by
  ext j
  rw [← qlDiffPoly_iter_eval m ℓ dx p x j, qlDiffPoly_iter_eq_deriv_iter hℓ hdx m p hp]

private lemma qlCentralFluxDeriv_iter_zero_of_ball_zero (k ℓ0 : ℕ) (dx0 : ℝ) :
    ∀ (V : ℤ → ℝ), (∀ j : ℤ, |(j : ℝ)| ≤ (k * ℓ0 : ℕ) → V j = 0) →
      (qlCentralFluxDeriv ℓ0 dx0 id)^[k] V 0 = 0 := by
  induction k with
  | zero => intro V hV; exact hV 0 (by simp)
  | succ k ihk =>
    intro V hV; rw [Function.iterate_succ_apply]
    refine ihk _ fun j hj ↦ ?_
    simp only [qlCentralFluxDeriv_def, id_eq, smul_eq_mul]
    rw [Finset.sum_eq_zero fun i hi ↦ ?_, mul_zero]
    rw [Finset.mem_Icc] at hi
    have hi_le : |(i : ℝ)| ≤ (ℓ0 : ℝ) := by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast hi.2
    have hk_cast : (((k + 1) * ℓ0 : ℕ) : ℝ) = (k * ℓ0 : ℕ) + (ℓ0 : ℝ) := by
      rw [Nat.add_mul, one_mul]; push_cast; ring
    have h1 : |((j + (i : ℤ) : ℤ) : ℝ)| ≤ ((k + 1) * ℓ0 : ℕ) := by
      rw [Int.cast_add, Int.cast_natCast, hk_cast]
      linarith [abs_add_le (j : ℝ) (i : ℝ), hj, hi_le]
    have h2 : |((j - (i : ℤ) : ℤ) : ℝ)| ≤ ((k + 1) * ℓ0 : ℕ) := by
      rw [Int.cast_sub, Int.cast_natCast, hk_cast]
      linarith [abs_sub (j : ℝ) (i : ℝ), hj, hi_le]
    rw [hV _ h1, hV _ h2, sub_self, mul_zero]

private lemma qlCentralFluxDeriv_iter_smul (ℓ : ℕ) (dx c : ℝ) (k : ℕ) (V : ℤ → ℝ) :
    (qlCentralFluxDeriv ℓ dx id)^[k] (fun j ↦ c * V j) =
      fun j ↦ c * (qlCentralFluxDeriv ℓ dx id)^[k] V j := by
  induction k generalizing V with
  | zero => rfl
  | succ k ihk =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk]
    ext j; exact qlCentralFluxDeriv_linear_smul ℓ dx c _ j

private lemma qlCentralFluxDeriv_iter_bound :
    ∀ (m ℓ : ℕ), ∃ K : ℝ, 0 ≤ K ∧ ∀ {dx : ℝ} (W : ℤ → ℝ),
      (∀ j : ℤ, |(j : ℝ)| ≤ (m * ℓ : ℕ) → |W j| ≤ 1) →
      |(qlCentralFluxDeriv ℓ dx id)^[m] W 0| ≤ K * |dx⁻¹| ^ m
  | 0, _ => ⟨1, zero_le_one, fun _ hW ↦ by simpa using hW 0 (by simp)⟩
  | m + 1, ℓ => by
    obtain ⟨K, hK0, ih⟩ := qlCentralFluxDeriv_iter_bound m ℓ
    let S : ℝ := 2 * ∑ i ∈ Finset.Icc 1 ℓ, |qlDiffWeight ℓ i|
    refine ⟨S * K, mul_nonneg (by positivity) hK0, fun {dx} W hW ↦ ?_⟩
    rw [Function.iterate_succ_apply]
    by_cases hM0 : (∀ j : ℤ, |(j : ℝ)| ≤ (m * ℓ : ℕ) → qlCentralFluxDeriv ℓ dx id W j = 0)
    · rw [qlCentralFluxDeriv_iter_zero_of_ball_zero m ℓ dx _ hM0, abs_zero]; positivity
    · have hstep : ∀ j : ℤ, |(j : ℝ)| ≤ (m * ℓ : ℕ) →
          |qlCentralFluxDeriv ℓ dx id W j| ≤ S * |dx⁻¹| := fun j hj ↦ by
        simp only [qlCentralFluxDeriv_def, id_eq, smul_eq_mul, abs_mul]
        rw [mul_comm S |dx⁻¹|]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
        rw [show S = ∑ i ∈ Finset.Icc 1 ℓ, |qlDiffWeight ℓ i| * 2 by
          dsimp [S]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi; rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hi_le : |(i : ℝ)| ≤ (ℓ : ℝ) := by
          rw [abs_of_nonneg (by positivity)]; exact_mod_cast hi.2
        have hm_cast : (((m + 1) * ℓ : ℕ) : ℝ) = (m * ℓ : ℕ) + (ℓ : ℝ) := by
          rw [Nat.add_mul, one_mul]; push_cast; ring
        have h1 : |((j + (i : ℤ) : ℤ) : ℝ)| ≤ ((m + 1) * ℓ : ℕ) := by
          rw [Int.cast_add, Int.cast_natCast, hm_cast]
          linarith [abs_add_le (j : ℝ) (i : ℝ), hj, hi_le]
        have h2 : |((j - (i : ℤ) : ℤ) : ℝ)| ≤ ((m + 1) * ℓ : ℕ) := by
          rw [Int.cast_sub, Int.cast_natCast, hm_cast]
          linarith [abs_sub (j : ℝ) (i : ℝ), hj, hi_le]
        linarith [abs_sub (W (j + (i : ℤ))) (W (j - (i : ℤ))), hW _ h1, hW _ h2]
      have hpos : 0 < S * |dx⁻¹| := by
        by_contra hle; push Not at hle; apply hM0; intro j hj
        exact abs_eq_zero.mp (le_antisymm ((hstep j hj).trans hle) (abs_nonneg _))
      have hscaled := ih (dx := dx) (fun j ↦ (S * |dx⁻¹|)⁻¹ * qlCentralFluxDeriv ℓ dx id W j)
        fun j hj ↦ by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
          exact (inv_mul_le_iff₀ hpos).mpr (by simpa using hstep j hj)
      rw [qlCentralFluxDeriv_iter_smul, abs_mul, abs_of_pos (inv_pos.mpr hpos)] at hscaled
      calc |(qlCentralFluxDeriv ℓ dx id)^[m] (qlCentralFluxDeriv ℓ dx id W) 0|
          ≤ S * |dx⁻¹| * (K * |dx⁻¹| ^ m) := (inv_mul_le_iff₀ hpos).mp hscaled
        _ = S * K * |dx⁻¹| ^ (m + 1) := by rw [pow_succ]; ring

private lemma qlCentralFluxDeriv_iter_sub_iteratedDeriv_isBigO {m ℓ : ℕ} (hm : 1 ≤ m)
    (hℓ : 1 ≤ ℓ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ (2 * ℓ + m) φ) (x : ℝ) :
    (fun dx : ℝ ↦
      (qlCentralFluxDeriv ℓ dx id)^[m] (fun j ↦ φ (x + (j : ℝ) * dx)) 0 -
        iteratedDeriv m φ x) =O[𝓝[≠] 0] (fun dx : ℝ ↦ dx ^ (2 * ℓ)) := by
  let N : ℕ := 2 * ℓ + m - 1
  have hφN : ContDiff ℝ (N + 1) φ := by
    convert hφ using 1; exact_mod_cast (by omega : N + 1 = 2 * ℓ + m)
  let P : ℝ[X] := ∑ r ∈ Finset.range (N + 1),
    C ((r.factorial : ℝ)⁻¹ * iteratedDeriv r φ x) * (X - C x) ^ r
  have hP_deg : P.degree ≤ (N : ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le_iff.mpr fun r hr ↦ ?_)
    refine (Polynomial.degree_mul_le _ _).trans ?_
    have hd1 : (C ((r.factorial : ℝ)⁻¹ * iteratedDeriv r φ x)).degree ≤ 0 :=
      Polynomial.degree_C_le
    have hd2 : ((X - C x) ^ r).degree ≤ (r : WithBot ℕ) := by
      rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C, nsmul_eq_mul, mul_one]
    exact (add_le_add hd1 hd2).trans (by norm_cast; have := Finset.mem_range.mp hr; omega)
  have hP_eval : ∀ y : ℝ, P.eval y =
      ∑ r ∈ Finset.range (N + 1),
        ((r.factorial : ℝ)⁻¹ * iteratedDeriv r φ x) * (y - x) ^ r := fun y ↦ by
    simp [P, Polynomial.eval_finsetSum]
  have hP_deriv_m : (Polynomial.derivative^[m] P).eval x = iteratedDeriv m φ x := by
    have hlin_iter : ∀ (k : ℕ) (s : Finset ℕ) (g : ℕ → ℝ[X]),
        Polynomial.derivative^[k] (∑ r ∈ s, g r) =
          ∑ r ∈ s, Polynomial.derivative^[k] (g r) := fun k s g ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ (Function.iterate_succ_apply' _ k (g r)).symm
    have hterm_iter : ∀ (k r : ℕ) (c : ℝ),
        Polynomial.derivative^[k] (C c * (X - C x) ^ r) =
          C (c * (Nat.descFactorial r k : ℝ)) * (X - C x) ^ (r - k) := fun k ↦ by
      induction k with
      | zero => intro r c; simp
      | succ k ih =>
        intro r c; rw [Function.iterate_succ_apply', ih]
        rcases lt_or_ge r (k + 1) with hlt | hge
        · rw [show r - k = 0 by omega, pow_zero, mul_one, Polynomial.derivative_C,
            Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, mul_zero, map_zero, zero_mul]
        · have hsub_succ : r - k = (r - (k + 1)) + 1 := by omega
          rw [hsub_succ, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
            Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
            Polynomial.derivative_C, sub_zero, mul_one]
          have hadd_sub : r - (k + 1) + 1 - 1 = r - (k + 1) := by omega
          have hdesc : (Nat.descFactorial r (k + 1) : ℝ) =
              (Nat.descFactorial r k : ℝ) * ((r - (k + 1) + 1 : ℕ) : ℝ) := by
            rw [Nat.descFactorial_succ, ← hsub_succ]; push_cast; ring
          rw [hadd_sub, hdesc, ← mul_assoc, ← C_mul]
          congr 1; congr 1; ring
    rw [hlin_iter, Polynomial.eval_finsetSum]
    have hsingle : ∀ r ∈ Finset.range (N + 1), r ≠ m →
        (Polynomial.derivative^[m]
          (C ((r.factorial : ℝ)⁻¹ * iteratedDeriv r φ x) * (X - C x) ^ r)).eval x = 0 :=
      fun r _ hrm ↦ by
        rw [hterm_iter, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
        rcases lt_or_gt_of_ne hrm with hlt | hgt
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, mul_zero, zero_mul]
        · rw [zero_pow (by omega : r - m ≠ 0), mul_zero]
    rw [Finset.sum_eq_single m hsingle
      (fun hnot ↦ (hnot (Finset.mem_range.mpr (by omega : m < N + 1))).elim),
      hterm_iter, Nat.sub_self, pow_zero, mul_one, Polynomial.eval_C, Nat.descFactorial_self,
      mul_comm ((m.factorial : ℝ)⁻¹) (iteratedDeriv m φ x), mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), mul_one]
  obtain ⟨K, hK0, hK_bound⟩ := qlCentralFluxDeriv_iter_bound m ℓ
  let Jset : Finset ℤ := Finset.Icc (-((m * ℓ : ℕ) : ℤ)) ((m * ℓ : ℕ) : ℤ)
  have hrem_O : ∀ j ∈ Jset,
      (fun dx : ℝ ↦ φ (x + (j : ℝ) * dx) - P.eval (x + (j : ℝ) * dx))
        =O[𝓝 0] (fun dx : ℝ ↦ dx ^ (N + 1)) := fun j _ ↦ by
    refine (eval_add_mul_taylor_isBigO hφN x (j : ℝ)).congr_left fun dx ↦ ?_
    rw [hP_eval]; congr 1; exact Finset.sum_congr rfl fun r _ ↦ by rw [add_sub_cancel_left]
  obtain ⟨C, _, hC_bound⟩ :=
    (isBigO_fun_sum fun j hj ↦ (hrem_O j hj).norm_left).exists_nonneg
  rw [Asymptotics.isBigOWith_iff] at hC_bound
  refine Asymptotics.IsBigO.of_bound (K * C) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hC_bound] with dx (hdx : dx ≠ 0) hdx_b
  let R : ℤ → ℝ := fun j ↦ φ (x + (j : ℝ) * dx) - P.eval (x + (j : ℝ) * dx)
  have hlin_sub : ∀ (k : ℕ) (U V : ℤ → ℝ),
      (qlCentralFluxDeriv ℓ dx id)^[k] (fun j ↦ U j - V j) =
        fun j ↦ (qlCentralFluxDeriv ℓ dx id)^[k] U j - (qlCentralFluxDeriv ℓ dx id)^[k] V j :=
    fun k ↦ by
      induction k with
      | zero => intro U V; rfl
      | succ k ih =>
        intro U V; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih]
        ext j; exact qlCentralFluxDeriv_linear_sub ℓ dx _ _ j
  have hdecomp : (qlCentralFluxDeriv ℓ dx id)^[m] (fun j : ℤ ↦ φ (x + (j : ℝ) * dx)) 0 -
        iteratedDeriv m φ x =
      (qlCentralFluxDeriv ℓ dx id)^[m] R 0 := by
    have hsub_eq := congrFun (hlin_sub m (fun j : ℤ ↦ φ (x + (j : ℝ) * dx))
      (fun j : ℤ ↦ P.eval (x + (j : ℝ) * dx))) 0
    have hP_exact := congrFun (qlCentralFluxDeriv_iter_poly_exact m hℓ hdx P hP_deg x) 0
    simp only [Int.cast_zero, zero_mul, add_zero] at hP_exact
    rw [show (fun j : ℤ ↦ φ (x + (j : ℝ) * dx) - P.eval (x + (j : ℝ) * dx)) = R from rfl] at hsub_eq
    rw [hsub_eq, hP_exact, hP_deriv_m]
  rw [hdecomp, Real.norm_eq_abs, Real.norm_eq_abs]
  set M : ℝ := ∑ j ∈ Jset, |R j|
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hRj_le : ∀ j : ℤ, |(j : ℝ)| ≤ (m * ℓ : ℕ) → |R j| ≤ M := fun j hj ↦ by
    have h1 := abs_le.mp hj
    exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (R k))
      (Finset.mem_Icc.mpr ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩)
  have hM_bound : |(qlCentralFluxDeriv ℓ dx id)^[m] R 0| ≤ K * M * |dx⁻¹| ^ m := by
    rcases hM_nonneg.eq_or_lt with hM0 | hM_pos
    · have hR0 : ∀ j : ℤ, |(j : ℝ)| ≤ (m * ℓ : ℕ) → R j = 0 := fun j hj ↦
        abs_eq_zero.mp (le_antisymm ((hRj_le j hj).trans hM0.symm.le) (abs_nonneg _))
      rw [qlCentralFluxDeriv_iter_zero_of_ball_zero m ℓ dx R hR0, abs_zero, ← hM0, mul_zero,
        zero_mul]
    · have hsc := hK_bound (dx := dx) (fun j ↦ M⁻¹ * R j) fun j hj ↦ by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
        exact (inv_mul_le_iff₀ hM_pos).mpr (by simpa using hRj_le j hj)
      rw [qlCentralFluxDeriv_iter_smul, abs_mul, abs_of_pos (inv_pos.mpr hM_pos)] at hsc
      calc |(qlCentralFluxDeriv ℓ dx id)^[m] R 0|
          ≤ M * (K * |dx⁻¹| ^ m) := (inv_mul_le_iff₀ hM_pos).mp hsc
        _ = K * M * |dx⁻¹| ^ m := by ring
  have hM_le : M ≤ C * |dx ^ (N + 1)| := by
    simpa [M, R, Real.norm_eq_abs, abs_of_nonneg hM_nonneg] using hdx_b
  have hpow_cancel : |dx ^ (N + 1)| * |dx⁻¹| ^ m = |dx ^ (2 * ℓ)| := by
    rw [show N + 1 = 2 * ℓ + m by omega, abs_pow, abs_pow, abs_inv, pow_add, inv_pow,
      mul_inv_cancel_right₀ (pow_ne_zero m (abs_ne_zero.mpr hdx))]
  calc |(qlCentralFluxDeriv ℓ dx id)^[m] R 0|
      ≤ K * M * |dx⁻¹| ^ m := hM_bound
    _ ≤ K * (C * |dx ^ (N + 1)|) * |dx⁻¹| ^ m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le hK0) (by positivity)
    _ = K * C * |dx ^ (2 * ℓ)| := by rw [← hpow_cancel]; ring

/-- Spatiotemporal PDE truncation error bound under fixed Courant number $\Delta t = \lambda \Delta
x$ ($\lambda \neq 0$, $\ell \ge 2$): on any $C^{2\ell + 3}$ traveling-wave solution $\psi(x, t) =
\varphi(x - t)$ of scalar linear advection, the PDE truncation error of `qlStep1D` is
$\mathcal{O}((\Delta x)^3)$ as $\Delta x \to 0$ ($\Delta x \neq 0$), limited by the third-order SSP
Runge–Kutta time discretization. -/
theorem qlStep1D_advection_fixed_courant_pde_error_isBigO {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {lam : ℝ} (hlam : lam ≠ 0) (B : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ (2 * ℓ + 3) φ) (x : ℝ) :
    (fun dx : ℝ ↦
      (qlStep1D ℓ (lam * dx) dx B id (fun j ↦ φ (x + (j : ℝ) * dx)) 0 - φ (x - lam * dx)) /
        (lam * dx)) =O[𝓝[≠] 0] (fun dx : ℝ ↦ dx ^ 3) := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hφ1 : ContDiff ℝ (2 * ℓ + 1) φ := hφ.of_le (by norm_cast; omega)
  have hφ2 : ContDiff ℝ (2 * ℓ + 2) φ := hφ.of_le (by norm_cast; omega)
  have hφ4 : ContDiff ℝ ((3 : ℕ) + 1) φ := hφ.of_le (by norm_cast; omega)
  have hD1 := qlCentralFluxDeriv_iter_sub_iteratedDeriv_isBigO (m := 1) le_rfl hℓ1 hφ1 x
  have hD2 := qlCentralFluxDeriv_iter_sub_iteratedDeriv_isBigO (m := 2) (by omega) hℓ1 hφ2 x
  have hD3 := qlCentralFluxDeriv_iter_sub_iteratedDeriv_isBigO (m := 3) (by omega) hℓ1 hφ x
  have hpow2ℓ_le_3 : (fun dx : ℝ ↦ dx ^ (2 * ℓ)) =O[𝓝[≠] 0] (fun dx : ℝ ↦ dx ^ 3) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds 0 zero_lt_one)] with dx hdx
    simp only [Metric.mem_closedBall, dist_zero_right] at hdx
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow,
      show 2 * ℓ = 3 + (2 * ℓ - 3) by omega, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg dx) hdx)
  have hpow2ℓm1_le_3 : (fun dx : ℝ ↦ dx ^ (2 * ℓ - 1)) =O[𝓝[≠] 0] (fun dx : ℝ ↦ dx ^ 3) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds 0 zero_lt_one)] with dx hdx
    simp only [Metric.mem_closedBall, dist_zero_right] at hdx
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow,
      show 2 * ℓ - 1 = 3 + (2 * ℓ - 4) by omega, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg dx) hdx)
  have hdx_O1 : (fun dx : ℝ ↦ dx) =O[𝓝[≠] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds 0 zero_lt_one)] with dx hdx
    simpa [Metric.mem_closedBall, dist_zero_right] using hdx
  have hdx2_O1 : (fun dx : ℝ ↦ dx ^ 2) =O[𝓝[≠] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    simpa [sq, one_mul] using hdx_O1.mul hdx_O1
  have hvisc_bdd : (fun dx : ℝ ↦ qlViscosityDiff ℓ dx (fun j ↦ φ (x + (j : ℝ) * dx)) 0)
      =O[𝓝[≠] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hv := (qlViscosityDiff_sub_iteratedDeriv_isBigO hφ2 x).trans hdx2_O1
    simpa using hv.add (Asymptotics.isBigO_const_const (iteratedDeriv (2 * ℓ) φ x) one_ne_zero _)
  have htime_O : (fun dx : ℝ ↦
        (φ x - (lam * dx) * iteratedDeriv 1 φ x +
          ((lam * dx) ^ 2 / 2) * iteratedDeriv 2 φ x -
          ((lam * dx) ^ 3 / 6) * iteratedDeriv 3 φ x - φ (x - lam * dx)) / (lam * dx))
      =O[𝓝[≠] 0] (fun dx : ℝ ↦ dx ^ 3) := by
    have htay : (fun dx : ℝ ↦ lam⁻¹ * -(φ (x + -lam * dx) - ∑ r ∈ Finset.range (3 + 1),
        ((r.factorial : ℝ)⁻¹ * iteratedDeriv r φ x) * (-lam * dx) ^ r))
        =O[𝓝[≠] 0] (fun dx : ℝ ↦ dx ^ (3 + 1)) :=
      ((eval_add_mul_taylor_isBigO hφ4 x (-lam)).mono nhdsWithin_le_nhds).neg_left.const_mul_left
        lam⁻¹
    refine ((Asymptotics.isBigO_refl (fun dx : ℝ ↦ dx⁻¹) (𝓝[≠] 0)).mul htay).congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with dx (hdx : dx ≠ 0)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, pow_zero, mul_one, iteratedDeriv_zero]
      rw [show x + -lam * dx = x - lam * dx by ring]; field_simp [hlam, hdx]; ring
    · filter_upwards [self_mem_nhdsWithin] with dx (hdx : dx ≠ 0); field_simp [hdx]
  have h1_O := hD1.neg_left.trans hpow2ℓ_le_3
  have h2_O : (fun dx : ℝ ↦
      (lam * dx / 2) * ((qlCentralFluxDeriv ℓ dx id)^[2] (fun j ↦ φ (x + (j : ℝ) * dx)) 0 -
        iteratedDeriv 2 φ x)) =O[𝓝[≠] 0] (fun dx : ℝ ↦ dx ^ 3) :=
    ((hdx_O1.const_mul_left (lam / 2)).mul (hD2.trans hpow2ℓ_le_3)).congr'
      (Eventually.of_forall fun dx ↦ by ring) (Eventually.of_forall fun dx ↦ by ring)
  have h3_O : (fun dx : ℝ ↦
      -(lam ^ 2 * dx ^ 2 / 6) * ((qlCentralFluxDeriv ℓ dx id)^[3] (fun j ↦ φ (x + (j : ℝ) * dx)) 0 -
        iteratedDeriv 3 φ x)) =O[𝓝[≠] 0] (fun dx : ℝ ↦ dx ^ 3) :=
    ((hdx2_O1.const_mul_left (-(lam ^ 2 / 6))).mul (hD3.trans hpow2ℓ_le_3)).congr'
      (Eventually.of_forall fun dx ↦ by ring) (Eventually.of_forall fun dx ↦ by ring)
  have hv_O : (fun dx : ℝ ↦
      -((-1 : ℝ) ^ ℓ * B * lam⁻¹) * dx ^ (2 * ℓ - 1) *
        qlViscosityDiff ℓ dx (fun j ↦ φ (x + (j : ℝ) * dx)) 0)
      =O[𝓝[≠] 0] (fun dx : ℝ ↦ dx ^ 3) :=
    ((hpow2ℓm1_le_3.const_mul_left (-((-1 : ℝ) ^ ℓ * B * lam⁻¹))).mul hvisc_bdd).congr'
      (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun dx ↦ by ring)
  refine (((htime_O.add h1_O).add h2_O).add (h3_O.add hv_O)).congr' ?_
    (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with dx (hdx : dx ≠ 0)
  have hexp := qlStep1D_linear_advection_expand ℓ (lam * dx) dx B (mul_ne_zero hlam hdx)
    (fun j ↦ φ (x + (j : ℝ) * dx)) 0
  dsimp only at hexp; rw [hexp]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Int.cast_zero, zero_mul,
    add_zero]
  have hpow_split : dx ^ (2 * ℓ) = dx ^ (2 * ℓ - 1) * dx := by
    conv_lhs => rw [show 2 * ℓ = (2 * ℓ - 1) + 1 by omega, pow_succ]
  rw [hpow_split]; field_simp [hlam, hdx]; ring

private lemma qlStep1D_advection_rpow_dt_nonvisc_error_isBigO {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {α : ℝ} (hα : (2 * (ℓ : ℝ) - 1) / 3 ≤ α) (B : ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (2 * ℓ + 3) φ) (x : ℝ) :
    (fun dx : ℝ ↦
      ((qlStep1D ℓ (dx ^ α) dx B id (fun j ↦ φ (x + (j : ℝ) * dx)) 0 - φ (x - dx ^ α)) /
          (dx ^ α)) +
        (-1 : ℝ) ^ ℓ * B * dx ^ ((2 * (ℓ : ℝ)) - α) *
          qlViscosityDiff ℓ dx (fun j ↦ φ (x + (j : ℝ) * dx)) 0)
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ (2 * ℓ - 1)) := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hα_pos : 0 < α := by
    have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hφ1 : ContDiff ℝ (2 * ℓ + 1) φ := hφ.of_le (by norm_cast; omega)
  have hφ2 : ContDiff ℝ (2 * ℓ + 2) φ := hφ.of_le (by norm_cast; omega)
  have hφ4 : ContDiff ℝ ((3 : ℕ) + 1) φ := hφ.of_le (by norm_cast; omega)
  have hsub_nhds : (𝓝[>] (0 : ℝ)) ≤ (𝓝[≠] (0 : ℝ)) :=
    nhdsWithin_mono 0 fun y (hy : 0 < y) ↦ hy.ne'
  have hD1 := (qlCentralFluxDeriv_iter_sub_iteratedDeriv_isBigO (m := 1) le_rfl hℓ1 hφ1 x).mono
    hsub_nhds
  have hD2 := (qlCentralFluxDeriv_iter_sub_iteratedDeriv_isBigO (m := 2) (by omega) hℓ1 hφ2 x).mono
    hsub_nhds
  have hD3 := (qlCentralFluxDeriv_iter_sub_iteratedDeriv_isBigO (m := 3) (by omega) hℓ1 hφ x).mono
    hsub_nhds
  have hrpow_bdd : ∀ β : ℝ, 0 ≤ β →
      (fun dx : ℝ ↦ dx ^ β) =O[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) := fun β hβ ↦ by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with dx hdx
    rw [one_mul, Real.norm_eq_abs, norm_one, abs_of_nonneg (Real.rpow_nonneg hdx.1.le β)]
    exact Real.rpow_le_one hdx.1.le hdx.2.le hβ
  have hpow2ℓ_le : (fun dx : ℝ ↦ dx ^ (2 * ℓ)) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ (2 * ℓ - 1)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with dx hdx
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hdx.1 _),
      abs_of_pos (pow_pos hdx.1 _), show 2 * ℓ = (2 * ℓ - 1) + 1 by omega, pow_succ]
    exact mul_le_of_le_one_right (pow_pos hdx.1 _).le hdx.2.le
  have htime_O : (fun dx : ℝ ↦
        (φ x - (dx ^ α) * iteratedDeriv 1 φ x +
          ((dx ^ α) ^ 2 / 2) * iteratedDeriv 2 φ x -
          ((dx ^ α) ^ 3 / 6) * iteratedDeriv 3 φ x - φ (x - dx ^ α)) / (dx ^ α))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ (2 * ℓ - 1)) := by
    have htend_dt : Tendsto (fun dx : ℝ ↦ dx ^ α) (𝓝[>] 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun dx : ℝ ↦ dx ^ α) 0 :=
        Real.continuousAt_rpow_const 0 α (Or.inr hα_pos.le)
      simpa [Real.zero_rpow hα_pos.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have htay := ((eval_add_mul_taylor_isBigO hφ4 x (-1)).neg_left).comp_tendsto htend_dt
    have hdiv : (fun dx : ℝ ↦ (dx ^ α)⁻¹ * (dx ^ α) ^ 4)
        =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ (2 * ℓ - 1)) := by
      refine ((hrpow_bdd (3 * α - (2 * (ℓ : ℝ) - 1)) (by linarith)).mul
        (Asymptotics.isBigO_refl (fun dx : ℝ ↦ dx ^ (2 * ℓ - 1)) (𝓝[>] 0))).congr' ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx)
        have hdt_ne : dx ^ α ≠ 0 := (Real.rpow_pos_of_pos hdx α).ne'
        have h3 : (dx ^ α)⁻¹ * (dx ^ α) ^ 4 = (dx ^ α) ^ (3 : ℕ) := by field_simp [hdt_ne]
        rw [h3, ← Real.rpow_natCast (dx ^ α) 3, ← Real.rpow_mul hdx.le,
          ← Real.rpow_natCast dx (2 * ℓ - 1), ← Real.rpow_add hdx]
        congr 1
        have hcast : ((2 * ℓ - 1 : ℕ) : ℝ) = 2 * (ℓ : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * ℓ)]; push_cast; ring
        rw [hcast]; push_cast; ring
      · exact Eventually.of_forall fun _ ↦ one_mul _
    refine (((Asymptotics.isBigO_refl (fun dx : ℝ ↦ (dx ^ α)⁻¹) (𝓝[>] 0)).mul htay).trans
      hdiv).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx)
    have hdt_ne : dx ^ α ≠ 0 := (Real.rpow_pos_of_pos hdx α).ne'
    simp only [Function.comp_apply, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, Nat.factorial, pow_zero, mul_one, iteratedDeriv_zero]
    rw [show x + -1 * dx ^ α = x - dx ^ α by ring]; field_simp [hdt_ne]; ring
  have h1_O := hD1.neg_left.trans hpow2ℓ_le
  have h2_O : (fun dx : ℝ ↦
      (dx ^ α / 2) * ((qlCentralFluxDeriv ℓ dx id)^[2] (fun j ↦ φ (x + (j : ℝ) * dx)) 0 -
        iteratedDeriv 2 φ x)) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ (2 * ℓ - 1)) :=
    (((hrpow_bdd α hα_pos.le).const_mul_left (1 / 2 : ℝ)).mul (hD2.trans hpow2ℓ_le)).congr'
      (Eventually.of_forall fun dx ↦ by ring) (Eventually.of_forall fun dx ↦ by ring)
  have h3_O : (fun dx : ℝ ↦
      -((dx ^ α) ^ 2 / 6) * ((qlCentralFluxDeriv ℓ dx id)^[3] (fun j ↦ φ (x + (j : ℝ) * dx)) 0 -
        iteratedDeriv 3 φ x)) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ (2 * ℓ - 1)) := by
    have hm2 : (fun dx : ℝ ↦ (dx ^ α) ^ 2) =O[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
      simpa [sq, one_mul] using (hrpow_bdd α hα_pos.le).mul (hrpow_bdd α hα_pos.le)
    exact ((hm2.const_mul_left (-1 / 6 : ℝ)).mul (hD3.trans hpow2ℓ_le)).congr'
      (Eventually.of_forall fun dx ↦ by ring) (Eventually.of_forall fun dx ↦ by ring)
  refine (((htime_O.add h1_O).add h2_O).add h3_O).congr' ?_
    (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx)
  have hdt_ne : dx ^ α ≠ 0 := (Real.rpow_pos_of_pos hdx α).ne'
  have hexp := qlStep1D_linear_advection_expand ℓ (dx ^ α) dx B hdt_ne
    (fun j ↦ φ (x + (j : ℝ) * dx)) 0
  dsimp only at hexp; rw [hexp]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, Int.cast_zero, zero_mul,
    add_zero]
  have hrpow_div : dx ^ (2 * ℓ) / dx ^ α = dx ^ ((2 * (ℓ : ℝ)) - α) := by
    rw [← Real.rpow_natCast dx (2 * ℓ), Real.rpow_sub hdx]; push_cast; rfl
  have hadd_comm : ∀ j : ℤ, x + (j : ℝ) * dx = x + dx * (j : ℝ) := fun j ↦ by ring
  simp_rw [hadd_comm]
  rw [← hrpow_div]; field_simp [hdt_ne]; ring

private lemma not_rpow_isBigO_of_lt {β γ : ℝ} (hβγ : β < γ) :
    ¬ ((fun dx : ℝ ↦ dx ^ β) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ γ)) := by
  intro hO
  obtain ⟨C, hC_bound⟩ := hO.bound
  have hlim : Tendsto (fun dx : ℝ ↦ dx ^ (β - γ)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hβγ)
  obtain ⟨dx, hgt, hle, hdx_pos⟩ :=
    ((hlim.eventually_gt_atTop (max C 0)).and (hC_bound.and self_mem_nhdsWithin)).exists
  change 0 < dx at hdx_pos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hdx_pos β),
    abs_of_pos (Real.rpow_pos_of_pos hdx_pos γ)] at hle
  have hdiv : dx ^ (β - γ) ≤ C := by
    rw [Real.rpow_sub hdx_pos]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hdx_pos γ)).mpr hle
  linarith [le_max_left C 0]

/-- Counterexample to the unscaled time-step accuracy remark at $\ell = 4$: on the smooth periodic
linear-advection solution $\psi(x, t) = \cos(x - t)$ at $(0, 0)$ with optimal parameter
$B = 1/256$ and $\Delta t = (\Delta x)^{7/3}$ ($\Delta x > 0$), the PDE local truncation error of
`qlStep1D` is **not** $\mathcal{O}((\Delta x)^7)$ as $\Delta x \to 0^+$ (it scales as
$\Theta((\Delta x)^{17/3})$). -/
theorem not_qlStep1D_four_cos_unscaled_dt_pde_error_isBigO :
    ¬ ((fun dx : ℝ ↦
        (qlStep1D 4 (dx ^ ((7 : ℝ) / 3)) dx (1 / 256) id
          (fun j ↦ Real.cos ((j : ℝ) * dx)) 0 - Real.cos (-(dx ^ ((7 : ℝ) / 3)))) /
          (dx ^ ((7 : ℝ) / 3))) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 7)) := by
  intro hO
  have hnonvisc := qlStep1D_advection_rpow_dt_nonvisc_error_isBigO (ℓ := 4) (by omega)
    (α := (7 : ℝ) / 3) (by norm_num) (1 / 256) (Real.contDiff_cos.of_le le_top) 0
  simp only [zero_add, zero_sub, show 2 * 4 - 1 = 7 by norm_num,
    show (2 * ((4 : ℕ) : ℝ)) - (7 : ℝ) / 3 = (17 : ℝ) / 3 by norm_num] at hnonvisc
  have hvisc_term : (fun dx : ℝ ↦
      (-1 : ℝ) ^ 4 * (1 / 256 : ℝ) * dx ^ ((17 : ℝ) / 3) *
        qlViscosityDiff 4 dx (fun j ↦ Real.cos ((j : ℝ) * dx)) 0)
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 7) := (hnonvisc.sub hO).congr_left fun dx ↦ by ring
  have hderiv8 : iteratedDeriv 8 Real.cos 0 = 1 := by
    simp
  have hv_conv : (fun dx : ℝ ↦
      qlViscosityDiff 4 dx (fun j ↦ Real.cos ((j : ℝ) * dx)) 0 - 1)
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 2) := by
    have hsub : (𝓝[>] (0 : ℝ)) ≤ (𝓝[≠] (0 : ℝ)) :=
      nhdsWithin_mono 0 fun y (hy : 0 < y) ↦ hy.ne'
    have h := (qlViscosityDiff_sub_iteratedDeriv_isBigO (ℓ := 4)
      (Real.contDiff_cos.of_le le_top) 0).mono hsub
    simpa [zero_add, show 2 * 4 = 8 by norm_num, hderiv8] using h
  have hrem_7 : (fun dx : ℝ ↦
      (1 / 256 : ℝ) * dx ^ ((17 : ℝ) / 3) *
        (qlViscosityDiff 4 dx (fun j ↦ Real.cos ((j : ℝ) * dx)) 0 - 1))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 7) := by
    have hm := ((Asymptotics.isBigO_refl (fun dx : ℝ ↦ dx ^ ((17 : ℝ) / 3)) (𝓝[>] 0)).const_mul_left
      (1 / 256 : ℝ)).mul hv_conv
    have h23_le_7 : (fun dx : ℝ ↦ dx ^ ((17 : ℝ) / 3) * dx ^ 2)
        =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 7) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with dx hdx
      rw [show dx ^ ((17 : ℝ) / 3) * dx ^ 2 = dx ^ ((23 : ℝ) / 3) by
          rw [← Real.rpow_natCast dx 2, ← Real.rpow_add hdx.1]; norm_num,
        one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hdx.1 _), abs_of_pos (pow_pos hdx.1 7),
        ← Real.rpow_natCast dx 7]
      exact Real.rpow_le_rpow_of_exponent_ge hdx.1 hdx.2.le (by norm_num)
    exact (hm.congr_left fun dx ↦ by ring).trans h23_le_7
  have hpure : (fun dx : ℝ ↦ (1 / 256 : ℝ) * dx ^ ((17 : ℝ) / 3))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ (7 : ℝ)) :=
    (hvisc_term.sub hrem_7).congr' (Eventually.of_forall fun dx ↦ by norm_num; ring)
      (by filter_upwards [self_mem_nhdsWithin] with dx _; exact (Real.rpow_natCast dx 7).symm)
  exact not_rpow_isBigO_of_lt (by norm_num : (17 : ℝ) / 3 < 7)
    (by simpa using hpure.const_mul_left 256)

/-- Counterexample to the unscaled time-step accuracy remark at $\ell = 5$: on the smooth periodic
linear-advection solution $\psi(x, t) = \cos(x - t)$ at $(0, 0)$ with optimal parameter
$B = 1/1024$ and $\Delta t = (\Delta x)^3$ ($\Delta x > 0$), the PDE local truncation error of
`qlStep1D` is **not** $\mathcal{O}((\Delta x)^9)$ as $\Delta x \to 0^+$ (it scales as
$\Theta((\Delta x)^7)$). -/
theorem not_qlStep1D_five_cos_unscaled_dt_pde_error_isBigO :
    ¬ ((fun dx : ℝ ↦
        (qlStep1D 5 (dx ^ 3) dx (1 / 1024) id
          (fun j ↦ Real.cos ((j : ℝ) * dx)) 0 - Real.cos (-(dx ^ 3))) /
          (dx ^ 3)) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 9)) := by
  intro hO
  have hO_rpow : (fun dx : ℝ ↦
      (qlStep1D 5 (dx ^ (3 : ℝ)) dx (1 / 1024) id
        (fun j ↦ Real.cos ((j : ℝ) * dx)) 0 - Real.cos (-(dx ^ (3 : ℝ)))) /
        (dx ^ (3 : ℝ))) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 9) :=
    hO.congr' (by filter_upwards [self_mem_nhdsWithin] with dx _; rw [Real.rpow_ofNat])
      (Eventually.of_forall fun _ ↦ rfl)
  have hnonvisc := qlStep1D_advection_rpow_dt_nonvisc_error_isBigO (ℓ := 5) (by omega)
    (α := (3 : ℝ)) (by norm_num) (1 / 1024) (Real.contDiff_cos.of_le le_top) 0
  simp only [zero_add, zero_sub, show 2 * 5 - 1 = 9 by norm_num,
    show (2 * ((5 : ℕ) : ℝ)) - (3 : ℝ) = (7 : ℝ) by norm_num] at hnonvisc
  have hvisc_term : (fun dx : ℝ ↦
      (-1 : ℝ) ^ 5 * (1 / 1024 : ℝ) * dx ^ (7 : ℝ) *
        qlViscosityDiff 5 dx (fun j ↦ Real.cos ((j : ℝ) * dx)) 0)
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 9) := (hnonvisc.sub hO_rpow).congr_left fun dx ↦ by ring
  have hderiv10 : iteratedDeriv 10 Real.cos 0 = -1 := by
    simp [show (10 : ℕ) = 2 * 5 by norm_num]
  have hv_conv : (fun dx : ℝ ↦
      qlViscosityDiff 5 dx (fun j ↦ Real.cos ((j : ℝ) * dx)) 0 - (-1))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 2) := by
    have hsub : (𝓝[>] (0 : ℝ)) ≤ (𝓝[≠] (0 : ℝ)) :=
      nhdsWithin_mono 0 fun y (hy : 0 < y) ↦ hy.ne'
    have h := (qlViscosityDiff_sub_iteratedDeriv_isBigO (ℓ := 5)
      (Real.contDiff_cos.of_le le_top) 0).mono hsub
    simpa [zero_add, show 2 * 5 = 10 by norm_num, hderiv10] using h
  have hrem_9 : (fun dx : ℝ ↦
      (-1 / 1024 : ℝ) * dx ^ (7 : ℝ) *
        (qlViscosityDiff 5 dx (fun j ↦ Real.cos ((j : ℝ) * dx)) 0 - (-1)))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 9) := by
    have hm := ((Asymptotics.isBigO_refl (fun dx : ℝ ↦ dx ^ (7 : ℝ)) (𝓝[>] 0)).const_mul_left
      (-1 / 1024 : ℝ)).mul hv_conv
    have h9_eq : (fun dx : ℝ ↦ dx ^ (7 : ℝ) * dx ^ 2) =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ 9) :=
      (Asymptotics.isBigO_refl (fun dx : ℝ ↦ dx ^ 9) (𝓝[>] 0)).congr'
        (by filter_upwards [self_mem_nhdsWithin] with dx _; rw [Real.rpow_ofNat]; ring)
        (Eventually.of_forall fun _ ↦ rfl)
    exact (hm.congr_left fun dx ↦ by ring).trans h9_eq
  have hpure : (fun dx : ℝ ↦ (1 / 1024 : ℝ) * dx ^ (7 : ℝ))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ (9 : ℝ)) :=
    (hvisc_term.sub hrem_9).congr' (Eventually.of_forall fun dx ↦ by norm_num; ring)
      (by filter_upwards [self_mem_nhdsWithin] with dx _; exact (Real.rpow_natCast dx 9).symm)
  exact not_rpow_isBigO_of_lt (by norm_num : (7 : ℝ) < 9)
    (by simpa using hpure.const_mul_left 1024)

/-- Repaired full $(2\ell - 1)$-st order spatiotemporal PDE accuracy theorem: when the time step
scales as $\Delta t = (\Delta x)^\alpha$ with $\alpha \ge (2\ell - 1)/3$ ($\ell \ge 2$) and the
viscosity coefficient is CFL-scaled as $B_{\mathrm{eff}} = B (\Delta t / \Delta x)$, the PDE local
truncation error of `qlStep1D` on any $C^{2\ell + 3}$ traveling-wave solution $\psi(x, t) =
\varphi(x - t)$ of scalar linear advection achieves the full $\mathcal{O}((\Delta x)^{2\ell - 1})$
design rate as $\Delta x \to 0^+$. -/
theorem qlStep1D_cfl_scaled_viscosity_pde_error_isBigO {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    {α : ℝ} (hα : (2 * (ℓ : ℝ) - 1) / 3 ≤ α) (B : ℝ)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (2 * ℓ + 3) φ) (x : ℝ) :
    (fun dx : ℝ ↦
      (qlStep1D ℓ (dx ^ α) dx (B * (dx ^ α / dx)) id (fun j ↦ φ (x + (j : ℝ) * dx)) 0 -
        φ (x - dx ^ α)) / (dx ^ α))
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ (2 * ℓ - 1)) := by
  have hnonvisc := qlStep1D_advection_rpow_dt_nonvisc_error_isBigO hℓ hα 0 hφ x
  simp only [mul_zero, zero_mul, add_zero] at hnonvisc
  have hφ2 : ContDiff ℝ (2 * ℓ + 2) φ := hφ.of_le (by norm_cast; omega)
  have hvisc_bdd : (fun dx : ℝ ↦ qlViscosityDiff ℓ dx (fun j ↦ φ (x + (j : ℝ) * dx)) 0)
      =O[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hsub : (𝓝[>] (0 : ℝ)) ≤ (𝓝[≠] (0 : ℝ)) :=
      nhdsWithin_mono 0 fun y (hy : 0 < y) ↦ hy.ne'
    have hv := (qlViscosityDiff_sub_iteratedDeriv_isBigO hφ2 x).mono hsub
    have hdx2_O1 : (fun dx : ℝ ↦ dx ^ 2) =O[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with dx hdx
      rw [one_mul, Real.norm_eq_abs, norm_one, abs_of_pos (pow_pos hdx.1 2)]
      exact pow_le_one₀ hdx.1.le hdx.2.le
    simpa using (hv.trans hdx2_O1).add
      (Asymptotics.isBigO_const_const (iteratedDeriv (2 * ℓ) φ x) one_ne_zero _)
  have hv_term : (fun dx : ℝ ↦
      -((-1 : ℝ) ^ ℓ * B) * dx ^ (2 * ℓ - 1) *
        qlViscosityDiff ℓ dx (fun j ↦ φ (x + (j : ℝ) * dx)) 0)
      =O[𝓝[>] 0] (fun dx : ℝ ↦ dx ^ (2 * ℓ - 1)) :=
    (((Asymptotics.isBigO_refl (fun dx : ℝ ↦ dx ^ (2 * ℓ - 1)) (𝓝[>] 0)).const_mul_left
      (-((-1 : ℝ) ^ ℓ * B))).mul hvisc_bdd).congr'
      (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun dx ↦ by ring)
  refine (hnonvisc.add hv_term).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx)
  have hdt_ne : dx ^ α ≠ 0 := (Real.rpow_pos_of_pos hdx α).ne'
  have hdx_ne : dx ≠ 0 := hdx.ne'
  have hexp0 := qlStep1D_linear_advection_expand ℓ (dx ^ α) dx 0 hdt_ne
    (fun j ↦ φ (x + (j : ℝ) * dx)) 0
  have hexpB := qlStep1D_linear_advection_expand ℓ (dx ^ α) dx (B * (dx ^ α / dx)) hdt_ne
    (fun j ↦ φ (x + (j : ℝ) * dx)) 0
  dsimp only at hexp0 hexpB; rw [hexp0, hexpB]
  have hpow_split : dx ^ (2 * ℓ) = dx ^ (2 * ℓ - 1) * dx := by
    conv_lhs => rw [show 2 * ℓ = (2 * ℓ - 1) + 1 by omega, pow_succ]
  rw [hpow_split]; field_simp [hdt_ne, hdx_ne]; ring

end ErrataAndTimeStepScaling1D

end Papers.arxiv_2607_16918
