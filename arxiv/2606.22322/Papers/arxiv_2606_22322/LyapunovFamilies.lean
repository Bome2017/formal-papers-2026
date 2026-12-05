/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian M. Escobar Ruiz, Miguel E. Gómez
   Quintanar, Lidia Jiménez-Lara, Jaume Llibre, "Singular barriers and quartic integrability
   breaking in the TTW system", arXiv:2606.22322 (v2), https://arxiv.org/abs/2606.22322v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22322.EquilibriumOrbits
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Hessian Calculus and Unconditional Lyapunov-Center Families (Appendix C)

This companion module completes the Appendix C analysis of Escobar Ruiz, Gómez Quintanar,
Jiménez-Lara, and Llibre (`arXiv:2606.22322v2`):

1. **Analytic Hessian $D^2 V(X_e, Y_e)$**:
   Proves via `HasDerivAt` and `HasFDerivAt` that the entries of `potentialHessianMatrix` are the
   exact second partial derivatives $\partial_{XX} V, \partial_{XY} V, \partial_{YX} V,
   \partial_{YY} V$ of `potential γ κ` at every equilibrium $(X_e, Y_e)$, and that the full
   gradient map $(X, Y) \mapsto (\partial_X V, \partial_Y V)$ has Fréchet derivative matching
   `potentialHessianMatrix`.
2. **Rotated first-quadrant initial coordinates along $e_+$**:
   Verifies $u(0;\rho) = \sqrt{2z_e} + \rho$, $v(0;\rho) = 0$, $P_u(0;\rho) = P_v(0;\rho) = 0$
   in diagonal coordinates `(u, v, P_u, P_v)`.
3. **Unconditional Lyapunov-center families**:
   Removes the explicit nonresonance assumption in both the saddle-center regime
   ($\Omega_+^2 < 0 < \Omega_-^2$) and the weak-coupling regime ($|\kappa| \ll 1$),
   proving automatic nonresonance and existence of the equilibrium and $e_\pm$ periodic orbit
   families.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_22322.potentialPartialX`,
  `Papers.arxiv_2606_22322.potentialPartialY`: first partial derivatives of `potential`.
* `Papers.arxiv_2606_22322.hasDerivAt_potential_X`,
  `Papers.arxiv_2606_22322.hasDerivAt_potential_Y`,
  `Papers.arxiv_2606_22322.hasFDerivAt_potential`,
  `Papers.arxiv_2606_22322.secondDeriv_potential_at_eqPoint`,
  `Papers.arxiv_2606_22322.hasFDerivAt_potentialGrad_at_eqPoint`: analytic first and second
  partial derivatives of `potential` matching `potentialHessianMatrix`.
* `Papers.arxiv_2606_22322.diagRotation_diagBranchLift_first_quadrant`,
  `Papers.arxiv_2606_22322.exists_lyapunov_plus_first_quadrant_rotated`: rotated diagonal
  initial-condition characterization along $e_+$.
* `Papers.arxiv_2606_22322.normalFreqSq_saddleCenter_nonresonance`,
  `Papers.arxiv_2606_22322.exists_lyapunov_minus_saddleCenter`: unconditional $e_-$
  Lyapunov-center family at saddle-center equilibria.
* `Papers.arxiv_2606_22322.normalFreqSq_small_kappa_nonresonance`,
  `Papers.arxiv_2606_22322.exists_equilibriumRadius_small_kappa`,
  `Papers.arxiv_2606_22322.exists_lyapunov_families_small_kappa`: unconditional existence of
  the equilibrium and both $e_\pm$ Lyapunov-center families for $|\kappa| \ll 1$.

## Source correspondence

* Equilibria, Hessian $D^2 V$, normal modes, and rotated Lyapunov-center initial conditions:
  `main_JBC_.tex`, Appendix C (lines 1765–1987).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_22322

open TauCeti ContinuousLinearMap Filter Topology

/-! ### 1. Analytic first and second partial derivatives and Hessian of `potential` -/

/-- First partial derivative $\partial_X V(X, Y) = 2X - 2\gamma/X^3 + 2\kappa X Y^2$ of
`potential γ κ` with respect to $X$. -/
def potentialPartialX (γ κ X Y : ℝ) : ℝ :=
  2 * X - 2 * γ / X ^ 3 + 2 * κ * X * Y ^ 2

/-- First partial derivative $\partial_Y V(X, Y) = 2Y - 2\gamma/Y^3 + 2\kappa X^2 Y$ of
`potential γ κ` with respect to $Y$. -/
def potentialPartialY (γ κ X Y : ℝ) : ℝ :=
  2 * Y - 2 * γ / Y ^ 3 + 2 * κ * X ^ 2 * Y

lemma potentialPartialX_def (γ κ X Y : ℝ) :
    potentialPartialX γ κ X Y = 2 * X - 2 * γ / X ^ 3 + 2 * κ * X * Y ^ 2 := rfl

lemma potentialPartialY_def (γ κ X Y : ℝ) :
    potentialPartialY γ κ X Y = 2 * Y - 2 * γ / Y ^ 3 + 2 * κ * X ^ 2 * Y := rfl

private lemma hasDerivAt_inv_sq {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-2 / x ^ 3) x := by
  have h := (hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx)
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [hx]

private lemma hasDerivAt_inv_cube {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (t ^ 3)⁻¹) (-3 / x ^ 4) x := by
  have h := (hasDerivAt_pow 3 x).inv (pow_ne_zero 3 hx)
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  field_simp [hx]

/-- Partial derivative of `potential γ κ` with respect to $X$ at $X \neq 0$. -/
theorem hasDerivAt_potential_X (γ κ : ℝ) {X : ℝ} (hX : X ≠ 0) (Y : ℝ) :
    HasDerivAt (fun x ↦ potential γ κ x Y) (potentialPartialX γ κ X Y) X := by
  have heq : (fun x ↦ potential γ κ x Y) =
      fun x ↦ (x ^ 2 + Y ^ 2 + γ * (x ^ 2)⁻¹ + γ / Y ^ 2) + κ * Y ^ 2 * x ^ 2 := by
    ext x; simp only [potential_def, div_eq_mul_inv]; ring
  rw [heq]
  have hx2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * X) X := by
    simpa using hasDerivAt_pow 2 X
  have h1 := ((hx2.add (hasDerivAt_const X (Y ^ 2))).add
    ((hasDerivAt_inv_sq hX).const_mul γ)).add (hasDerivAt_const X (γ / Y ^ 2))
  have h2 := hx2.const_mul (κ * Y ^ 2)
  refine (h1.add h2).congr_deriv ?_
  simp only [potentialPartialX_def]
  ring

/-- Partial derivative of `potential γ κ` with respect to $Y$ at $Y \neq 0$. -/
theorem hasDerivAt_potential_Y (γ κ X : ℝ) {Y : ℝ} (hY : Y ≠ 0) :
    HasDerivAt (fun y ↦ potential γ κ X y) (potentialPartialY γ κ X Y) Y := by
  have heq : (fun y ↦ potential γ κ X y) =
      fun y ↦ (X ^ 2 + y ^ 2 + γ / X ^ 2 + γ * (y ^ 2)⁻¹) + κ * X ^ 2 * y ^ 2 := by
    ext y; simp only [potential_def, div_eq_mul_inv]
  rw [heq]
  have hy2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * Y) Y := by
    simpa using hasDerivAt_pow 2 Y
  have h1 := (((hasDerivAt_const Y (X ^ 2)).add hy2).add
    (hasDerivAt_const Y (γ / X ^ 2))).add ((hasDerivAt_inv_sq hY).const_mul γ)
  have h2 := hy2.const_mul (κ * X ^ 2)
  refine (h1.add h2).congr_deriv ?_
  simp only [potentialPartialY_def]
  ring

/-- Total Fréchet derivative of `(X, Y) ↦ potential γ κ X Y` away from the singular axes
$X = 0$ and $Y = 0$. -/
theorem hasFDerivAt_potential (γ κ : ℝ) {X Y : ℝ} (hX : X ≠ 0) (hY : Y ≠ 0) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ potential γ κ p.1 p.2)
      (potentialPartialX γ κ X Y • fst ℝ ℝ ℝ +
        potentialPartialY γ κ X Y • snd ℝ ℝ ℝ) (X, Y) := by
  have heq : (fun p : ℝ × ℝ ↦ potential γ κ p.1 p.2) =
      fun p ↦ p.1 ^ 2 + p.2 ^ 2 + γ * (p.1 ^ 2)⁻¹ + γ * (p.2 ^ 2)⁻¹ +
        κ * p.1 ^ 2 * p.2 ^ 2 := by
    ext p; simp only [potential_def, div_eq_mul_inv]
  rw [heq]
  have hfx : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (fst ℝ ℝ ℝ) (X, Y) := (fst ℝ ℝ ℝ).hasFDerivAt
  have hfy : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (snd ℝ ℝ ℝ) (X, Y) := (snd ℝ ℝ ℝ).hasFDerivAt
  have hfx2 := hfx.pow 2
  have hfy2 := hfy.pow 2
  have hinvX := ((hasDerivAt_inv_sq hX).comp_hasFDerivAt (X, Y) hfx).const_mul γ
  have hinvY := ((hasDerivAt_inv_sq hY).comp_hasFDerivAt (X, Y) hfy).const_mul γ
  have hq := (hfx2.const_mul κ).mul hfy2
  refine ((((hfx2.add hfy2).add hinvX).add hinvY).add hq).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [add_apply, smul_apply, coe_fst', coe_snd', smul_eq_mul,
    Nat.add_one_sub_one, pow_one, potentialPartialX_def, potentialPartialY_def]
  ring

/-- Second partial derivative $\partial_{XX} V(X, Y) = 2 + 6\gamma/X^4 + 2\kappa Y^2$
at $X \neq 0$. -/
theorem hasDerivAt_potentialPartialX_X (γ κ : ℝ) {X : ℝ} (hX : X ≠ 0) (Y : ℝ) :
    HasDerivAt (fun x ↦ potentialPartialX γ κ x Y) (2 + 6 * γ / X ^ 4 + 2 * κ * Y ^ 2) X := by
  have heq : (fun x ↦ potentialPartialX γ κ x Y) =
      fun x ↦ 2 * x - 2 * γ * (x ^ 3)⁻¹ + 2 * κ * Y ^ 2 * x := by
    ext x; simp only [potentialPartialX_def, div_eq_mul_inv]; ring
  rw [heq]
  have h1 := ((hasDerivAt_id X).const_mul 2).sub ((hasDerivAt_inv_cube hX).const_mul (2 * γ))
  have h2 := (hasDerivAt_id X).const_mul (2 * κ * Y ^ 2)
  refine (h1.add h2).congr_deriv ?_
  ring

/-- Mixed second partial derivative $\partial_{YX} V(X, Y) = 4\kappa X Y$. -/
theorem hasDerivAt_potentialPartialX_Y (γ κ X Y : ℝ) :
    HasDerivAt (fun y ↦ potentialPartialX γ κ X y) (4 * κ * X * Y) Y := by
  have heq : (fun y ↦ potentialPartialX γ κ X y) =
      fun y ↦ (2 * X - 2 * γ / X ^ 3) + 2 * κ * X * y ^ 2 := by
    ext y; simp only [potentialPartialX_def]
  rw [heq]
  have hy2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * Y) Y := by
    simpa using hasDerivAt_pow 2 Y
  refine ((hasDerivAt_const Y (2 * X - 2 * γ / X ^ 3)).add
    (hy2.const_mul (2 * κ * X))).congr_deriv ?_
  ring

/-- Mixed second partial derivative $\partial_{XY} V(X, Y) = 4\kappa X Y$. -/
theorem hasDerivAt_potentialPartialY_X (γ κ X Y : ℝ) :
    HasDerivAt (fun x ↦ potentialPartialY γ κ x Y) (4 * κ * X * Y) X := by
  have heq : (fun x ↦ potentialPartialY γ κ x Y) =
      fun x ↦ (2 * Y - 2 * γ / Y ^ 3) + 2 * κ * Y * x ^ 2 := by
    ext x; simp only [potentialPartialY_def]; ring
  rw [heq]
  have hx2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * X) X := by
    simpa using hasDerivAt_pow 2 X
  refine ((hasDerivAt_const X (2 * Y - 2 * γ / Y ^ 3)).add
    (hx2.const_mul (2 * κ * Y))).congr_deriv ?_
  ring

/-- Second partial derivative $\partial_{YY} V(X, Y) = 2 + 6\gamma/Y^4 + 2\kappa X^2$
at $Y \neq 0$. -/
theorem hasDerivAt_potentialPartialY_Y (γ κ X : ℝ) {Y : ℝ} (hY : Y ≠ 0) :
    HasDerivAt (fun y ↦ potentialPartialY γ κ X y) (2 + 6 * γ / Y ^ 4 + 2 * κ * X ^ 2) Y := by
  have heq : (fun y ↦ potentialPartialY γ κ X y) =
      fun y ↦ 2 * y - 2 * γ * (y ^ 3)⁻¹ + 2 * κ * X ^ 2 * y := by
    ext y; simp only [potentialPartialY_def, div_eq_mul_inv]
  rw [heq]
  have h1 := ((hasDerivAt_id Y).const_mul 2).sub ((hasDerivAt_inv_cube hY).const_mul (2 * γ))
  have h2 := (hasDerivAt_id Y).const_mul (2 * κ * X ^ 2)
  refine (h1.add h2).congr_deriv ?_
  ring

/-- Analytic second partial derivatives of `potential γ κ` at every equilibrium point
$(X_e, Y_e) = (\sigma_1\sqrt{z_e}, \sigma_2\sqrt{z_e})$ match the entries of
`potentialHessianMatrix κ (σ₁ * σ₂) ze`. -/
theorem secondDeriv_potential_at_eqPoint {γ κ σ₁ σ₂ ze : ℝ}
    (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) (heq : IsEquilibriumRadius γ κ ze) :
    let Xe := σ₁ * Real.sqrt ze
    let Ye := σ₂ * Real.sqrt ze
    HasDerivAt (fun x ↦ potentialPartialX γ κ x Ye)
      (potentialHessianMatrix κ (σ₁ * σ₂) ze 0 0) Xe ∧
    HasDerivAt (fun y ↦ potentialPartialX γ κ Xe y)
      (potentialHessianMatrix κ (σ₁ * σ₂) ze 0 1) Ye ∧
    HasDerivAt (fun x ↦ potentialPartialY γ κ x Ye)
      (potentialHessianMatrix κ (σ₁ * σ₂) ze 1 0) Xe ∧
    HasDerivAt (fun y ↦ potentialPartialY γ κ Xe y)
      (potentialHessianMatrix κ (σ₁ * σ₂) ze 1 1) Ye := by
  intro Xe Ye
  have hXe : Xe ≠ 0 :=
    mul_ne_zero (by rintro rfl; norm_num at hσ₁) (Real.sqrt_ne_zero'.mpr heq.1)
  have hYe : Ye ≠ 0 :=
    mul_ne_zero (by rintro rfl; norm_num at hσ₂) (Real.sqrt_ne_zero'.mpr heq.1)
  obtain ⟨h00, h01, h10, h11⟩ := potential_hessian_entries_at_eq hσ₁ hσ₂ heq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h00]; exact hasDerivAt_potentialPartialX_X γ κ hXe Ye
  · rw [← h01]; exact hasDerivAt_potentialPartialX_Y γ κ Xe Ye
  · rw [← h10]; exact hasDerivAt_potentialPartialY_X γ κ Xe Ye
  · rw [← h11]; exact hasDerivAt_potentialPartialY_Y γ κ Xe hYe

/-- Full 2D Fréchet derivative of the potential gradient
$(X, Y) \mapsto (\partial_X V, \partial_Y V)$ at an equilibrium
$(X_e, Y_e) = (\sigma_1\sqrt{z_e}, \sigma_2\sqrt{z_e})$ equals the linear map
induced by `potentialHessianMatrix κ (σ₁ * σ₂) ze`. -/
theorem hasFDerivAt_potentialGrad_at_eqPoint {γ κ σ₁ σ₂ ze : ℝ}
    (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) (heq : IsEquilibriumRadius γ κ ze) :
    let Xe := σ₁ * Real.sqrt ze
    let Ye := σ₂ * Real.sqrt ze
    let H := potentialHessianMatrix κ (σ₁ * σ₂) ze
    HasFDerivAt (fun p : ℝ × ℝ ↦ (potentialPartialX γ κ p.1 p.2, potentialPartialY γ κ p.1 p.2))
      ((H 0 0 • fst ℝ ℝ ℝ + H 0 1 • snd ℝ ℝ ℝ).prod
        (H 1 0 • fst ℝ ℝ ℝ + H 1 1 • snd ℝ ℝ ℝ)) (Xe, Ye) := by
  intro Xe Ye H
  have hXe : Xe ≠ 0 :=
    mul_ne_zero (by rintro rfl; norm_num at hσ₁) (Real.sqrt_ne_zero'.mpr heq.1)
  have hYe : Ye ≠ 0 :=
    mul_ne_zero (by rintro rfl; norm_num at hσ₂) (Real.sqrt_ne_zero'.mpr heq.1)
  obtain ⟨h00, h01, h10, h11⟩ := potential_hessian_entries_at_eq hσ₁ hσ₂ heq
  have hfx : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (fst ℝ ℝ ℝ) (Xe, Ye) :=
    (fst ℝ ℝ ℝ).hasFDerivAt
  have hfy : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (snd ℝ ℝ ℝ) (Xe, Ye) :=
    (snd ℝ ℝ ℝ).hasFDerivAt
  have hdPX : HasFDerivAt (fun p : ℝ × ℝ ↦ potentialPartialX γ κ p.1 p.2)
      (H 0 0 • fst ℝ ℝ ℝ + H 0 1 • snd ℝ ℝ ℝ) (Xe, Ye) := by
    have heqX : (fun p : ℝ × ℝ ↦ potentialPartialX γ κ p.1 p.2) =
        fun p ↦ 2 * p.1 - 2 * γ * (p.1 ^ 3)⁻¹ + 2 * κ * p.1 * p.2 ^ 2 := by
      ext p; simp only [potentialPartialX_def, div_eq_mul_inv]
    rw [heqX]
    have ht1 := (hfx.const_mul 2).sub
      (((hasDerivAt_inv_cube hXe).comp_hasFDerivAt (Xe, Ye) hfx).const_mul (2 * γ))
    have ht2 := (hfx.const_mul (2 * κ)).mul (hfy.pow 2)
    refine (ht1.add ht2).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, sub_apply, smul_apply, coe_fst', coe_snd', smul_eq_mul,
      Nat.add_one_sub_one, pow_one]
    dsimp only [H, Xe, Ye]
    rw [← h00, ← h01]; ring
  have hdPY : HasFDerivAt (fun p : ℝ × ℝ ↦ potentialPartialY γ κ p.1 p.2)
      (H 1 0 • fst ℝ ℝ ℝ + H 1 1 • snd ℝ ℝ ℝ) (Xe, Ye) := by
    have heqY : (fun p : ℝ × ℝ ↦ potentialPartialY γ κ p.1 p.2) =
        fun p ↦ 2 * p.2 - 2 * γ * (p.2 ^ 3)⁻¹ + 2 * κ * p.1 ^ 2 * p.2 := by
      ext p; simp only [potentialPartialY_def, div_eq_mul_inv]
    rw [heqY]
    have ht1 := (hfy.const_mul 2).sub
      (((hasDerivAt_inv_cube hYe).comp_hasFDerivAt (Xe, Ye) hfy).const_mul (2 * γ))
    have ht2 := ((hfx.pow 2).const_mul (2 * κ)).mul hfy
    refine (ht1.add ht2).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, sub_apply, smul_apply, coe_fst', coe_snd', smul_eq_mul,
      Nat.add_one_sub_one, pow_one]
    dsimp only [H, Xe, Ye]
    rw [← h10, ← h11]; ring
  exact hdPX.prodMk hdPY

/-! ### 2. First-quadrant rotated coordinates along $e_+$ -/

private lemma posX_diagBranchLift (σ₁ σ₂ ze ξ pξ : ℝ) :
    posX (diagBranchLift σ₁ σ₂ ze ξ pξ) = σ₁ * Real.sqrt ze + ξ / Real.sqrt 2 := posX_mkPhase ..

private lemma posY_diagBranchLift (σ₁ σ₂ ze ξ pξ : ℝ) :
    posY (diagBranchLift σ₁ σ₂ ze ξ pξ) =
      σ₂ * Real.sqrt ze + (σ₁ * σ₂) * ξ / Real.sqrt 2 := posY_mkPhase ..

private lemma momX_diagBranchLift (σ₁ σ₂ ze ξ pξ : ℝ) :
    momX (diagBranchLift σ₁ σ₂ ze ξ pξ) = pξ / Real.sqrt 2 := momX_mkPhase ..

private lemma momY_diagBranchLift (σ₁ σ₂ ze ξ pξ : ℝ) :
    momY (diagBranchLift σ₁ σ₂ ze ξ pξ) = (σ₁ * σ₂) * pξ / Real.sqrt 2 := momY_mkPhase ..

/-- In the first quadrant ($\sigma_1 = \sigma_2 = 1$), the turning-point initial condition
`diagBranchLift 1 1 ze ρ 0` along $e_+$ has exact rotated diagonal coordinates
$(u, v, P_u, P_v) = (\sqrt{2 z_e} + \rho, 0, 0, 0)$. -/
theorem diagRotation_diagBranchLift_first_quadrant (ze ρ : ℝ) :
    diagRotation (diagBranchLift 1 1 ze ρ 0) = mkPhase (Real.sqrt (2 * ze) + ρ) 0 0 0 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  apply phaseSpace_ext <;>
    simp only [posX_diagRotation, posY_diagRotation, momX_diagRotation, momY_diagRotation,
      posX_diagBranchLift, posY_diagBranchLift, momX_diagBranchLift, momY_diagBranchLift,
      posX_mkPhase, posY_mkPhase, momX_mkPhase, momY_mkPhase,
      one_mul, zero_div, add_zero, sub_zero]
  · rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp [hne]; rw [h2]; ring
  · ring

/-- First-quadrant ($\sigma_1 = \sigma_2 = 1$) $e_+$ Lyapunov-center periodic orbit family
expressed directly in rotated diagonal coordinates `(u, v, P_u, P_v)` at $t = 0$:
$u(0;\rho) = \sqrt{2 z_e} + \rho$ and $v(0;\rho) = P_u(0;\rho) = P_v(0;\rho) = 0$. -/
theorem exists_lyapunov_plus_first_quadrant_rotated {γ κ ze : ℝ} (hγ : 0 < γ)
    (heq : IsEquilibriumRadius γ κ ze) (hΩ : 0 < normalFreqSqPlus κ ze) :
    let Ωplus := Real.sqrt (normalFreqSqPlus κ ze)
    ∃ (ρ₀ : ℝ) (Tplus : ℝ → ℝ) (γfamily : ℝ → ℝ → PhaseSpace),
      0 < ρ₀ ∧
      (∀ ρ, |ρ| < ρ₀ → 0 < Tplus ρ) ∧
      (∀ ρ, |ρ| < ρ₀ → ∀ t, γfamily ρ t ∈ quadrant 1 1) ∧
      (∀ ρ, |ρ| < ρ₀ →
        diagRotation (γfamily ρ 0) = mkPhase (Real.sqrt (2 * ze) + ρ) 0 0 0) ∧
      (∀ ρ, |ρ| < ρ₀ → ∀ t,
        HasDerivAt (γfamily ρ)
          (symplecticForm.hamiltonianVectorField (ttwHamiltonian γ κ) (γfamily ρ t)) t) ∧
      (∀ ρ, |ρ| < ρ₀ → Function.Periodic (γfamily ρ) (Tplus ρ)) ∧
      (∃ C > 0, ∀ ρ, |ρ| < ρ₀ → |Tplus ρ - 2 * Real.pi / Ωplus| ≤ C * ρ ^ 2) ∧
      (∃ C > 0, ∀ ρ, |ρ| < ρ₀ →
        |ttwHamiltonian γ κ (γfamily ρ 0) - equilibriumEnergy γ κ ze| ≤ C * ρ ^ 2) ∧
      Tendsto (fun ρ ↦ γfamily ρ 0) (nhds 0) (nhds (eqPoint 1 1 ze)) ∧
      Tendsto (fun ρ ↦ diagRotation (γfamily ρ 0)) (nhds 0)
        (nhds (mkPhase (Real.sqrt (2 * ze)) 0 0 0)) := by
  intro Ωplus
  obtain ⟨ρ₀, Tplus, γfamily, hρ₀, hTpos, hquad, hinit, hode, hper, hTbound, hEbound, htend⟩ :=
    exists_lyapunov_plus_family hγ (by norm_num : (1 : ℝ) ^ 2 = 1) (by norm_num : (1 : ℝ) ^ 2 = 1)
      heq hΩ
  refine ⟨ρ₀, Tplus, γfamily, hρ₀, hTpos, hquad, ?_, hode, hper, hTbound, hEbound, htend, ?_⟩
  · intro ρ hρ
    rw [hinit ρ hρ, diagRotation_diagBranchLift_first_quadrant]
  · have hlim := continuous_diagRotation.continuousAt.tendsto.comp htend
    rwa [diagRotation_eqPoint_first_quadrant] at hlim

/-! ### 3. Unconditional saddle-center $e_-$ Lyapunov-center family -/

/-- At any saddle-center equilibrium ($\Omega_+^2 < 0 < \Omega_-^2$), the Lyapunov-center
nonresonance condition $\Omega_+^2 \neq 4 m^2 \Omega_-^2$ holds automatically for every
$m \in \mathbb{N}$ (as well as $n^2 \Omega_-^2 \neq \Omega_+^2$ for all $n \ge 1$). -/
theorem normalFreqSq_saddleCenter_nonresonance {κ ze : ℝ}
    (hΩp : normalFreqSqPlus κ ze < 0) (hΩm : 0 < normalFreqSqMinus κ ze) :
    (∀ m : ℕ, normalFreqSqPlus κ ze ≠ 4 * (m : ℝ) ^ 2 * normalFreqSqMinus κ ze) ∧
    (∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 2 * normalFreqSqMinus κ ze ≠ normalFreqSqPlus κ ze) := by
  refine ⟨fun m hEq ↦ ?_, fun n _ hEq ↦ ?_⟩
  · have hnonneg : 0 ≤ 4 * (m : ℝ) ^ 2 * normalFreqSqMinus κ ze := by positivity
    linarith
  · have hnonneg : 0 ≤ (n : ℝ) ^ 2 * normalFreqSqMinus κ ze := by positivity
    linarith

/-- **Unconditional saddle-center $e_-$ Lyapunov-center family**:
whenever $\gamma > 0$, $\sigma_1^2 = \sigma_2^2 = 1$, `IsEquilibriumRadius γ κ ze`,
$\Omega_+^2 < 0$, and $\Omega_-^2 > 0$, the full $e_-$ Lyapunov-center periodic orbit family
exists without any nonresonance hypothesis. -/
theorem exists_lyapunov_minus_saddleCenter {γ κ σ₁ σ₂ ze : ℝ} (hγ : 0 < γ)
    (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) (heq : IsEquilibriumRadius γ κ ze)
    (hΩp : normalFreqSqPlus κ ze < 0) (hΩm : 0 < normalFreqSqMinus κ ze) :
    let Ωminus := Real.sqrt (normalFreqSqMinus κ ze)
    ∃ (ρ₀ : ℝ) (Tminus : ℝ → ℝ) (γfamily : ℝ → ℝ → PhaseSpace),
      0 < ρ₀ ∧
      (∀ ρ, |ρ| < ρ₀ → 0 < Tminus ρ) ∧
      (∀ ρ, |ρ| < ρ₀ → ∀ t, γfamily ρ t ∈ quadrant σ₁ σ₂) ∧
      (∀ ρ, |ρ| < ρ₀ → momX (γfamily ρ 0) = 0 ∧ momY (γfamily ρ 0) = 0) ∧
      (∃ C > 0, ∀ ρ, |ρ| < ρ₀ →
        |posX (γfamily ρ 0) - (σ₁ * Real.sqrt ze + ρ / Real.sqrt 2)| ≤ C * ρ ^ 2 ∧
        |posY (γfamily ρ 0) - (σ₂ * Real.sqrt ze - (σ₁ * σ₂) * ρ / Real.sqrt 2)| ≤ C * ρ ^ 2) ∧
      (σ₁ = 1 → σ₂ = 1 →
        ∃ C > 0, ∀ ρ, |ρ| < ρ₀ →
          let w := diagRotation (γfamily ρ (3 * Tminus ρ / 4))
          |posX w - Real.sqrt (2 * ze)| ≤ C * ρ ^ 2 ∧
          posY w = 0 ∧ momX w = 0 ∧
          |momY w - Ωminus * ρ| ≤ C * ρ ^ 2) ∧
      (∀ ρ, |ρ| < ρ₀ → ∀ t,
        HasDerivAt (γfamily ρ)
          (symplecticForm.hamiltonianVectorField (ttwHamiltonian γ κ) (γfamily ρ t)) t) ∧
      (∀ ρ, |ρ| < ρ₀ → Function.Periodic (γfamily ρ) (Tminus ρ)) ∧
      (∃ C > 0, ∀ ρ, |ρ| < ρ₀ → |Tminus ρ - 2 * Real.pi / Ωminus| ≤ C * ρ ^ 2) ∧
      (∃ C > 0, ∀ ρ, |ρ| < ρ₀ →
        |ttwHamiltonian γ κ (γfamily ρ 0) - equilibriumEnergy γ κ ze| ≤ C * ρ ^ 2) ∧
      Tendsto (fun ρ ↦ γfamily ρ 0) (nhds 0) (nhds (eqPoint σ₁ σ₂ ze)) :=
  exists_lyapunov_minus_family hγ hσ₁ hσ₂ heq hΩm
    (normalFreqSq_saddleCenter_nonresonance hΩp hΩm).1

/-! ### 4. Unconditional weak-coupling ($|\kappa| \ll 1$) equilibria and both families -/

/-- Whenever $z_e > 0$ and $|\kappa z_e| < 1/12$, the normal frequencies satisfy
$\Omega_+^2 \in (7, 9)$ and $\Omega_-^2 \in (23/3, 25/3)$, so both are strictly positive,
$\Omega_+^2 \neq 4 m^2 \Omega_-^2$ holds for all $m \in \mathbb{N}$, and for $\kappa \neq 0$
all Lyapunov-center nonresonance conditions $n^2 \Omega_\pm^2 \neq \Omega_\mp^2$ ($n \ge 1$) hold
automatically. -/
theorem normalFreqSq_small_kappa_nonresonance {κ ze : ℝ} (hze : 0 < ze)
    (hκze : |κ * ze| < 1 / 12) :
    0 < normalFreqSqPlus κ ze ∧
    0 < normalFreqSqMinus κ ze ∧
    (∀ m : ℕ, normalFreqSqPlus κ ze ≠ 4 * (m : ℝ) ^ 2 * normalFreqSqMinus κ ze) ∧
    (κ ≠ 0 →
      (∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 2 * normalFreqSqPlus κ ze ≠ normalFreqSqMinus κ ze) ∧
      (∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 2 * normalFreqSqMinus κ ze ≠ normalFreqSqPlus κ ze)) := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hκze
  have hΩp_eq : normalFreqSqPlus κ ze = 8 + 12 * κ * ze := rfl
  have hΩm_eq : normalFreqSqMinus κ ze = 8 + 4 * κ * ze := rfl
  have hΩp_lo : 7 < normalFreqSqPlus κ ze := by rw [hΩp_eq]; linarith
  have hΩp_hi : normalFreqSqPlus κ ze < 9 := by rw [hΩp_eq]; linarith
  have hΩm_lo : 23 / 3 < normalFreqSqMinus κ ze := by rw [hΩm_eq]; linarith
  have hΩm_hi : normalFreqSqMinus κ ze < 25 / 3 := by rw [hΩm_eq]; linarith
  refine ⟨by linarith, by linarith, fun m hEq ↦ ?_, fun hκ ↦ ⟨fun n hn hEq ↦ ?_, fun n hn hEq ↦ ?_⟩⟩
  · rcases eq_or_ne m 0 with rfl | hm
    · simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_mul] at hEq
      linarith
    · have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hm)
      nlinarith
  · have hκze_ne : κ * ze ≠ 0 := mul_ne_zero hκ hze.ne'
    rcases eq_or_lt_of_le hn with rfl | hgt
    · rw [Nat.cast_one, one_pow, one_mul, hΩp_eq, hΩm_eq] at hEq
      apply hκze_ne; linarith
    · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hgt
      nlinarith
  · have hκze_ne : κ * ze ≠ 0 := mul_ne_zero hκ hze.ne'
    rcases eq_or_lt_of_le hn with rfl | hgt
    · rw [Nat.cast_one, one_pow, one_mul, hΩp_eq, hΩm_eq] at hEq
      apply hκze_ne; linarith
    · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hgt
      nlinarith

/-- For $\gamma > 0$ and $|\kappa| < 1 / (24\sqrt{\gamma})$, there exists an equilibrium radius
$z_e \in (\sqrt{\gamma}/2, 2\sqrt{\gamma})$ satisfying `IsEquilibriumRadius γ κ ze` and
$|\kappa z_e| < 1/12$, which is the unique equilibrium radius satisfying $|\kappa z| < 1/6$
(and the unique positive equilibrium radius when $\kappa \ge 0$). -/
theorem exists_equilibriumRadius_small_kappa {γ : ℝ} (hγ : 0 < γ) :
    let κ₀ := 1 / (24 * Real.sqrt γ)
    0 < κ₀ ∧ ∀ κ, |κ| < κ₀ →
      ∃ ze : ℝ,
        IsEquilibriumRadius γ κ ze ∧
        ze ∈ Set.Ioo (Real.sqrt γ / 2) (2 * Real.sqrt γ) ∧
        |κ * ze| < 1 / 12 ∧
        (∀ z : ℝ, IsEquilibriumRadius γ κ z → |κ * z| < 1 / 6 → z = ze) ∧
        (0 ≤ κ → ∀ z : ℝ, IsEquilibriumRadius γ κ z → z = ze) := by
  intro κ₀
  set s := Real.sqrt γ
  have hs : 0 < s := Real.sqrt_pos.mpr hγ
  have hs2 : s ^ 2 = γ := Real.sq_sqrt hγ.le
  have hκ₀ : 0 < κ₀ := by dsimp [κ₀]; positivity
  refine ⟨hκ₀, fun κ hκ ↦ ?_⟩
  obtain ⟨hκ_lo, hκ_hi⟩ := abs_lt.mp hκ
  let f : ℝ → ℝ := fun z ↦ κ * z ^ 3 + z ^ 2 - γ
  have hf_cont : Continuous f := by fun_prop
  have hf_lo : f (s / 2) < 0 := by
    have hmul : κ * (s / 2) ^ 3 < s ^ 2 / 192 := by
      have hk := mul_lt_mul_of_pos_right hκ_hi (by positivity : 0 < (s / 2) ^ 3)
      have hcalc : κ₀ * (s / 2) ^ 3 = s ^ 2 / 192 := by
        dsimp [κ₀]; field_simp [hs.ne']; ring
      linarith
    dsimp [f]; linarith [hs2]
  have hf_hi : 0 < f (2 * s) := by
    have hmul : -(s ^ 2 / 3) < κ * (2 * s) ^ 3 := by
      have hk := mul_lt_mul_of_pos_right hκ_lo (by positivity : 0 < (2 * s) ^ 3)
      have hcalc : -κ₀ * (2 * s) ^ 3 = -(s ^ 2 / 3) := by
        dsimp [κ₀]; field_simp [hs.ne']; ring
      linarith
    dsimp [f]; linarith [hs2]
  obtain ⟨ze, hze_mem, hze_root⟩ := intermediate_value_Icc (by linarith : s / 2 ≤ 2 * s)
    hf_cont.continuousOn ⟨hf_lo.le, hf_hi.le⟩
  have hze_Ioo : ze ∈ Set.Ioo (s / 2) (2 * s) := by
    refine ⟨lt_of_le_of_ne hze_mem.1 ?_, lt_of_le_of_ne hze_mem.2 ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  have hze_pos : 0 < ze := lt_trans (by positivity) hze_Ioo.1
  have hκze : |κ * ze| < 1 / 12 := by
    rw [abs_mul, abs_of_pos hze_pos]
    have hm : |κ| * ze < κ₀ * (2 * s) :=
      mul_lt_mul'' hκ hze_Ioo.2 (abs_nonneg κ) hze_pos.le
    have hcalc : κ₀ * (2 * s) = 1 / 12 := by dsimp [κ₀, s]; field_simp [hs.ne']; ring
    linarith
  refine ⟨ze, ⟨hze_pos, hze_root⟩, hze_Ioo, hκze, fun z hz hκz ↦ ?_, fun hκnn z hz ↦ ?_⟩
  · by_contra hne
    have hdiff : (z - ze) * (κ * (z ^ 2 + z * ze + ze ^ 2) + (z + ze)) = 0 := by
      have h1 : κ * z ^ 3 + z ^ 2 - γ = 0 := hz.2
      have h2 : κ * ze ^ 3 + ze ^ 2 - γ = 0 := hze_root
      linear_combination h1 - h2
    have hfac := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
    have hsum_pos : 0 < z + ze := add_pos hz.1 hze_pos
    have hsq_le : z ^ 2 + z * ze + ze ^ 2 ≤ (z + ze) ^ 2 := by nlinarith [hz.1, hze_pos]
    have hz_sum_pos : 0 < z ^ 2 + z * ze + ze ^ 2 := by nlinarith [hz.1, hze_pos]
    have hbound : |κ * (z ^ 2 + z * ze + ze ^ 2)| < z + ze := by
      rw [abs_mul, abs_of_pos hz_sum_pos]
      calc |κ| * (z ^ 2 + z * ze + ze ^ 2)
          ≤ |κ| * (z + ze) ^ 2 := mul_le_mul_of_nonneg_left hsq_le (abs_nonneg κ)
        _ = (|κ * z| + |κ * ze|) * (z + ze) := by
            rw [abs_mul, abs_mul, abs_of_pos hz.1, abs_of_pos hze_pos]; ring
        _ < (1 / 6 + 1 / 12) * (z + ze) :=
            mul_lt_mul_of_pos_right (add_lt_add hκz hκze) hsum_pos
        _ < z + ze := by linarith
    linarith [(abs_lt.mp hbound).1]
  · by_contra hne
    have hdiff : (z - ze) * (κ * (z ^ 2 + z * ze + ze ^ 2) + (z + ze)) = 0 := by
      have h1 : κ * z ^ 3 + z ^ 2 - γ = 0 := hz.2
      have h2 : κ * ze ^ 3 + ze ^ 2 - γ = 0 := hze_root
      linear_combination h1 - h2
    have hfac := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
    have hpos : 0 < κ * (z ^ 2 + z * ze + ze ^ 2) + (z + ze) := by
      have hz1 : 0 < z := hz.1
      positivity
    linarith

/-- **Unconditional small-$|\kappa|$ existence of equilibria and both $e_\pm$ Lyapunov-center
families**:
for any $\gamma > 0$ and $\sigma_1^2 = \sigma_2^2 = 1$, there exists $\kappa_0 > 0$ such that for
every $\kappa$ with $|\kappa| < \kappa_0$:
* there exists an equilibrium radius $z_e \in (\sqrt{\gamma}/2, 2\sqrt{\gamma})$ (unique under
  $|\kappa z| < 1/6$, and globally unique on $(0, \infty)$ when $\kappa \ge 0$);
* both squared normal frequencies $\Omega_+^2, \Omega_-^2$ are strictly positive;
* all Lyapunov-center nonresonance conditions hold automatically for $0 < |\kappa| < \kappa_0$
  (and $\Omega_+^2 \neq 4 m^2 \Omega_-^2$ holds for all $|\kappa| < \kappa_0$, including
  $\kappa = 0$);
* both the $e_+$ and $e_-$ Lyapunov-center periodic orbit families exist around `eqPoint σ₁ σ₂ ze`
  with zero nonresonance hypotheses. -/
theorem exists_lyapunov_families_small_kappa {γ σ₁ σ₂ : ℝ} (hγ : 0 < γ)
    (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) :
    ∃ κ₀ > 0, ∀ κ, |κ| < κ₀ →
      ∃ ze : ℝ,
        IsEquilibriumRadius γ κ ze ∧
        ze ∈ Set.Ioo (Real.sqrt γ / 2) (2 * Real.sqrt γ) ∧
        (∀ z : ℝ, IsEquilibriumRadius γ κ z → |κ * z| < 1 / 6 → z = ze) ∧
        (0 ≤ κ → ∀ z : ℝ, IsEquilibriumRadius γ κ z → z = ze) ∧
        0 < normalFreqSqPlus κ ze ∧
        0 < normalFreqSqMinus κ ze ∧
        (∀ m : ℕ, normalFreqSqPlus κ ze ≠ 4 * (m : ℝ) ^ 2 * normalFreqSqMinus κ ze) ∧
        (κ ≠ 0 →
          (∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 2 * normalFreqSqPlus κ ze ≠ normalFreqSqMinus κ ze) ∧
          (∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 2 * normalFreqSqMinus κ ze ≠ normalFreqSqPlus κ ze)) ∧
        (∃ (ρ₀ : ℝ) (Tplus Tminus : ℝ → ℝ) (γplus γminus : ℝ → ℝ → PhaseSpace),
          0 < ρ₀ ∧
          (∀ ρ, |ρ| < ρ₀ → 0 < Tplus ρ ∧ 0 < Tminus ρ) ∧
          (∀ ρ, |ρ| < ρ₀ → ∀ t, γplus ρ t ∈ quadrant σ₁ σ₂ ∧ γminus ρ t ∈ quadrant σ₁ σ₂) ∧
          (∀ ρ, |ρ| < ρ₀ → γplus ρ 0 = diagBranchLift σ₁ σ₂ ze ρ 0) ∧
          (∀ ρ, |ρ| < ρ₀ → momX (γminus ρ 0) = 0 ∧ momY (γminus ρ 0) = 0) ∧
          (∃ C > 0, ∀ ρ, |ρ| < ρ₀ →
            |posX (γminus ρ 0) - (σ₁ * Real.sqrt ze + ρ / Real.sqrt 2)| ≤ C * ρ ^ 2 ∧
            |posY (γminus ρ 0) - (σ₂ * Real.sqrt ze - (σ₁ * σ₂) * ρ / Real.sqrt 2)| ≤
              C * ρ ^ 2) ∧
          (σ₁ = 1 → σ₂ = 1 →
            ∃ C > 0, ∀ ρ, |ρ| < ρ₀ →
              let w := diagRotation (γminus ρ (3 * Tminus ρ / 4))
              |posX w - Real.sqrt (2 * ze)| ≤ C * ρ ^ 2 ∧
              posY w = 0 ∧ momX w = 0 ∧
              |momY w - Real.sqrt (normalFreqSqMinus κ ze) * ρ| ≤ C * ρ ^ 2) ∧
          (∀ ρ, |ρ| < ρ₀ → ∀ t,
            HasDerivAt (γplus ρ)
              (symplecticForm.hamiltonianVectorField (ttwHamiltonian γ κ) (γplus ρ t)) t ∧
            HasDerivAt (γminus ρ)
              (symplecticForm.hamiltonianVectorField (ttwHamiltonian γ κ) (γminus ρ t)) t) ∧
          (∀ ρ, |ρ| < ρ₀ →
            Function.Periodic (γplus ρ) (Tplus ρ) ∧
            Function.Periodic (γminus ρ) (Tminus ρ)) ∧
          (∃ C > 0, ∀ ρ, |ρ| < ρ₀ →
            |Tplus ρ - 2 * Real.pi / Real.sqrt (normalFreqSqPlus κ ze)| ≤ C * ρ ^ 2 ∧
            |Tminus ρ - 2 * Real.pi / Real.sqrt (normalFreqSqMinus κ ze)| ≤ C * ρ ^ 2) ∧
          (∃ C > 0, ∀ ρ, |ρ| < ρ₀ →
            |ttwHamiltonian γ κ (γplus ρ 0) - equilibriumEnergy γ κ ze| ≤ C * ρ ^ 2 ∧
            |ttwHamiltonian γ κ (γminus ρ 0) - equilibriumEnergy γ κ ze| ≤ C * ρ ^ 2) ∧
          Tendsto (fun ρ ↦ γplus ρ 0) (nhds 0) (nhds (eqPoint σ₁ σ₂ ze)) ∧
          Tendsto (fun ρ ↦ γminus ρ 0) (nhds 0) (nhds (eqPoint σ₁ σ₂ ze))) := by
  let κ₀ := 1 / (24 * Real.sqrt γ)
  obtain ⟨hκ₀, hκ_eq⟩ := exists_equilibriumRadius_small_kappa hγ
  refine ⟨κ₀, hκ₀, fun κ hκ ↦ ?_⟩
  obtain ⟨ze, heq, hIoo, hκze, huniq_loc, huniq_pos⟩ := hκ_eq κ hκ
  obtain ⟨hΩp, hΩm, hnr_m, hnr_nz⟩ := normalFreqSq_small_kappa_nonresonance heq.1 hκze
  obtain ⟨ρ₁, Tplus, γplus, hρ₁, hTp, hqp, hinit_p, hode_p, hper_p, ⟨CTp, hCTp, hTb_p⟩,
    ⟨CEp, hCEp, hEb_p⟩, htend_p⟩ :=
    exists_lyapunov_plus_family hγ hσ₁ hσ₂ heq hΩp
  obtain ⟨ρ₂, Tminus, γminus, hρ₂, hTm, hqm, hmom_m, ⟨Cm, hCm, hturn_m⟩, hsec_m, hode_m,
    hper_m, ⟨CTm, hCTm, hTb_m⟩, ⟨CEm, hCEm, hEb_m⟩, htend_m⟩ :=
    exists_lyapunov_minus_family hγ hσ₁ hσ₂ heq hΩm hnr_m
  let ρ₀ := min ρ₁ ρ₂
  have hρ₀ : 0 < ρ₀ := lt_min hρ₁ hρ₂
  have h1 : ∀ {ρ : ℝ}, |ρ| < ρ₀ → |ρ| < ρ₁ := fun h ↦ h.trans_le (min_le_left _ _)
  have h2 : ∀ {ρ : ℝ}, |ρ| < ρ₀ → |ρ| < ρ₂ := fun h ↦ h.trans_le (min_le_right _ _)
  refine ⟨ze, heq, hIoo, huniq_loc, huniq_pos, hΩp, hΩm, hnr_m, hnr_nz,
    ρ₀, Tplus, Tminus, γplus, γminus, hρ₀,
    fun ρ hρ ↦ ⟨hTp ρ (h1 hρ), hTm ρ (h2 hρ)⟩,
    fun ρ hρ t ↦ ⟨hqp ρ (h1 hρ) t, hqm ρ (h2 hρ) t⟩,
    fun ρ hρ ↦ hinit_p ρ (h1 hρ),
    fun ρ hρ ↦ hmom_m ρ (h2 hρ),
    ⟨Cm, hCm, fun ρ hρ ↦ hturn_m ρ (h2 hρ)⟩,
    ?_,
    fun ρ hρ t ↦ ⟨hode_p ρ (h1 hρ) t, hode_m ρ (h2 hρ) t⟩,
    fun ρ hρ ↦ ⟨hper_p ρ (h1 hρ), hper_m ρ (h2 hρ)⟩,
    ⟨max CTp CTm, lt_max_iff.mpr (Or.inl hCTp), fun ρ hρ ↦
      ⟨(hTb_p ρ (h1 hρ)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ρ)),
       (hTb_m ρ (h2 hρ)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ρ))⟩⟩,
    ⟨max CEp CEm, lt_max_iff.mpr (Or.inl hCEp), fun ρ hρ ↦
      ⟨(hEb_p ρ (h1 hρ)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ρ)),
       (hEb_m ρ (h2 hρ)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ρ))⟩⟩,
    htend_p, htend_m⟩
  intro h11 h22
  obtain ⟨Csec, hCsec, hsec_bound⟩ := hsec_m h11 h22
  exact ⟨Csec, hCsec, fun ρ hρ ↦ hsec_bound ρ (h2 hρ)⟩

end Papers.arxiv_2606_22322
