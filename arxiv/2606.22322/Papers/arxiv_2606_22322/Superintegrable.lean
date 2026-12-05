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

public import Papers.arxiv_2606_22322.Hamiltonian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Maximal Superintegrability and Isochronous Solutions for $\kappa = 0$

For $\kappa = 0$, the dimensionless $k = 1$ TTW (Smorodinsky--Winternitz) Hamiltonian
$$\mathcal{H}_0 = H_X + H_Y = \left(\frac{1}{2}P_X^2 + X^2 + \frac{\gamma}{X^2}\right)
  + \left(\frac{1}{2}P_Y^2 + Y^2 + \frac{\gamma}{Y^2}\right)$$
separates in Cartesian coordinates and admits a third quadratic first integral associated with
polar separability,
$$I = L^2 + 2\gamma\left(\frac{Y^2}{X^2} + \frac{X^2}{Y^2}\right),
  \qquad L = X P_Y - Y P_X.$$
This module proves the explicit canonical Poisson bracket formula, individual conservation
$\{H_X, \mathcal{H}_0\} = \{H_Y, \mathcal{H}_0\} = \{H_X, H_Y\} = 0$ and $\{I, \mathcal{H}_0\} = 0$
on `barrierFreeDomain`, establishes functional independence of $(\mathcal{H}_0, H_X, I)$ on a
dense open subset of `barrierFreeDomain` (and of `PhaseSpace`), constructs the explicit
classical periodic solutions with energy-independent frequency $\omega_{\mathrm{eff}} = 2\sqrt{2}$,
squared-coordinate ODEs $\dot{s}^2 = 8 E s - 8 s^2 - 8\gamma$ and $\ddot{s} + 8 s = 4 E$,
cosine sign phase shift, threshold equilibrium $X^2 = \sqrt{\gamma}$ at $E = 2\sqrt{\gamma}$,
and attained turning points $X_\pm^2 = E_X / 2 \pm A_X$, $Y_\pm^2 = E_Y / 2 \pm A_Y$, and proves
by ODE uniqueness that every global $\kappa = 0$ Hamiltonian trajectory in `barrierFreeDomain`
coincides with an explicit solution and is `unpertPeriod`-periodic.

## Main declarations

* `Papers.arxiv_2606_22322.unpertHamiltonian`: unperturbed Hamiltonian $\mathcal{H}_0$.
* `Papers.arxiv_2606_22322.energyX`, `Papers.arxiv_2606_22322.energyY`: separated energies.
* `Papers.arxiv_2606_22322.two_mul_sqrt_le_energyX`,
  `Papers.arxiv_2606_22322.two_mul_sqrt_le_energyY`,
  `Papers.arxiv_2606_22322.four_mul_sqrt_le_unpertHamiltonian`,
  `Papers.arxiv_2606_22322.unpertHamiltonian_eq_four_mul_sqrt_iff`: lower bounds
  $H_X \ge 2\sqrt{\gamma}$, $H_Y \ge 2\sqrt{\gamma}$, and $\mathcal{H}_0 \ge 4\sqrt{\gamma}$ on
  `barrierFreeDomain`, with equality iff $P_X = P_Y = 0$ and $X^2 = Y^2 = \sqrt{\gamma}$.
* `Papers.arxiv_2606_22322.hiddenIntegral`: third quadratic integral $I$.
* `Papers.arxiv_2606_22322.symplecticForm_poissonBracket_eq`: explicit Cartesian formula for
  `symplecticForm.poissonBracket`.
* `Papers.arxiv_2606_22322.poissonBracket_energyX_energyY`,
  `Papers.arxiv_2606_22322.poissonBracket_energyX_unpertHamiltonian`,
  `Papers.arxiv_2606_22322.poissonBracket_energyY_unpertHamiltonian`: $\{H_X, H_Y\} = 0$ and
  individual conservation $\{H_X, \mathcal{H}_0\} = \{H_Y, \mathcal{H}_0\} = 0$.
* `Papers.arxiv_2606_22322.poissonBracket_hiddenIntegral_unpertHamiltonian`:
  $\{I, \mathcal{H}_0\} = 0$.
* `Papers.arxiv_2606_22322.integrals_linearIndependent_fderiv`,
  `Papers.arxiv_2606_22322.integralsIndependentSet`,
  `Papers.arxiv_2606_22322.isOpen_integralsIndependentSet`,
  `Papers.arxiv_2606_22322.dense_integralsIndependentSet`,
  `Papers.arxiv_2606_22322.dense_integralsIndependentSet_in_barrierFree`: functional
  independence of $(\mathcal{H}_0, H_X, I)$ on a dense open subset of `barrierFreeDomain` and
  of `PhaseSpace`.
* `Papers.arxiv_2606_22322.explicitCoordSq_deriv_sq`,
  `Papers.arxiv_2606_22322.explicitCoordSq_second_deriv`,
  `Papers.arxiv_2606_22322.explicitCoordSq_phase_shift`,
  `Papers.arxiv_2606_22322.explicitCoord1D_threshold_eq_sqrt`,
  `Papers.arxiv_2606_22322.coordSq_second_deriv_of_hamilton`,
  `Papers.arxiv_2606_22322.const_hamilton1D_eq_threshold`,
  `Papers.arxiv_2606_22322.explicitCoord1D_attains_turning_points`,
  `Papers.arxiv_2606_22322.explicitSol_is_periodic_hamiltonian_orbit`,
  `Papers.arxiv_2606_22322.hamiltonian_orbit_eq_explicitSol_and_periodic`: explicit classical
  trajectories for $\kappa = 0$, squared-coordinate first- and second-order ODEs, turning-point
  attainment, threshold equilibrium, and global uniqueness and isochronous periodicity of all
  $\kappa = 0$ orbits in `barrierFreeDomain`.

## Source correspondence

* Cartesian separation, canonical Poisson bracket, Liouville integrability, quadratic integral
  $I$, squared-coordinate ODEs ($\dot{s}_X^2 = 8E_X s_X - 8s_X^2 - 8\gamma$,
  $\ddot{s}_X + 8s_X = 4E_X$), explicit periodic solutions, and threshold equilibria
  ($X^2 = Y^2 = \sqrt{\gamma}$): `main_JBC_.tex`
  (`arXiv:2606.22322v2`), Section 3 (`\label{eq:H0}` at line 231, Poisson bracket at lines
  243–256, `\label{eq:hidden}` at line 269, ODEs and solutions at lines 280–323).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_22322

open TauCeti ContinuousLinearMap
open scoped InnerProductSpace

/-! ### Unperturbed Hamiltonian and conserved quantities -/

/-- Unperturbed ($\kappa = 0$) $k = 1$ TTW / Smorodinsky--Winternitz Hamiltonian
$\mathcal{H}_0 = \frac{1}{2}(P_X^2 + P_Y^2) + X^2 + Y^2 + \gamma / X^2 + \gamma / Y^2$. -/
def unpertHamiltonian (γ : ℝ) (z : PhaseSpace) : ℝ :=
  ttwHamiltonian γ 0 z

/-- Separated $X$-degree-of-freedom energy $H_X = \frac{1}{2}P_X^2 + X^2 + \gamma / X^2$. -/
def energyX (γ : ℝ) (z : PhaseSpace) : ℝ :=
  momX z ^ 2 / 2 + posX z ^ 2 + γ / posX z ^ 2

/-- Separated $Y$-degree-of-freedom energy $H_Y = \frac{1}{2}P_Y^2 + Y^2 + \gamma / Y^2$. -/
def energyY (γ : ℝ) (z : PhaseSpace) : ℝ :=
  momY z ^ 2 / 2 + posY z ^ 2 + γ / posY z ^ 2

/-- Planar angular momentum $L = X P_Y - Y P_X$. -/
def angularMomentum (z : PhaseSpace) : ℝ :=
  posX z * momY z - posY z * momX z

/-- Third quadratic first integral for $\kappa = 0$:
$$I = L^2 + 2\gamma\left(\frac{Y^2}{X^2} + \frac{X^2}{Y^2}\right).$$ -/
def hiddenIntegral (γ : ℝ) (z : PhaseSpace) : ℝ :=
  angularMomentum z ^ 2 + 2 * γ * (posY z ^ 2 / posX z ^ 2 + posX z ^ 2 / posY z ^ 2)

lemma unpertHamiltonian_eq_energyX_add_energyY (γ : ℝ) (z : PhaseSpace) :
    unpertHamiltonian γ z = energyX γ z + energyY γ z := by
  simp only [unpertHamiltonian, ttwHamiltonian_def, energyX, energyY, zero_mul]
  ring

private lemma energy1D_sub_two_mul_sqrt {γ q p : ℝ} (hγ : 0 ≤ γ) (hq : q ≠ 0) :
    p ^ 2 / 2 + q ^ 2 + γ / q ^ 2 - 2 * Real.sqrt γ =
      p ^ 2 / 2 + (q ^ 2 - Real.sqrt γ) ^ 2 / q ^ 2 := by
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hexp : (q ^ 2 - Real.sqrt γ) ^ 2 = q ^ 4 - 2 * Real.sqrt γ * q ^ 2 + γ := by
    linear_combination Real.sq_sqrt hγ
  rw [hexp]
  field_simp [hq2]
  ring

/-- Lower bound $H_X \ge 2\sqrt{\gamma}$ for the separated $X$-energy on `barrierFreeDomain`
when $\gamma \ge 0$. -/
theorem two_mul_sqrt_le_energyX {γ : ℝ} (hγ : 0 ≤ γ) {z : PhaseSpace}
    (hz : z ∈ barrierFreeDomain) :
    2 * Real.sqrt γ ≤ energyX γ z := by
  rw [← sub_nonneg, energyX, energy1D_sub_two_mul_sqrt hγ hz.1]
  positivity

/-- Lower bound $H_Y \ge 2\sqrt{\gamma}$ for the separated $Y$-energy on `barrierFreeDomain`
when $\gamma \ge 0$. -/
theorem two_mul_sqrt_le_energyY {γ : ℝ} (hγ : 0 ≤ γ) {z : PhaseSpace}
    (hz : z ∈ barrierFreeDomain) :
    2 * Real.sqrt γ ≤ energyY γ z := by
  rw [← sub_nonneg, energyY, energy1D_sub_two_mul_sqrt hγ hz.2]
  positivity

/-- Global lower bound $\mathcal{H}_0 \ge 4\sqrt{\gamma}$ for the unperturbed TTW Hamiltonian on
`barrierFreeDomain` when $\gamma \ge 0$. -/
theorem four_mul_sqrt_le_unpertHamiltonian {γ : ℝ} (hγ : 0 ≤ γ) {z : PhaseSpace}
    (hz : z ∈ barrierFreeDomain) :
    4 * Real.sqrt γ ≤ unpertHamiltonian γ z := by
  rw [unpertHamiltonian_eq_energyX_add_energyY]
  linarith [two_mul_sqrt_le_energyX hγ hz, two_mul_sqrt_le_energyY hγ hz]

/-- For $\gamma > 0$ and $z \in \mathrm{barrierFreeDomain}$, the unperturbed Hamiltonian attains
its minimum $\mathcal{H}_0(z) = 4\sqrt{\gamma}$ if and only if $P_X = P_Y = 0$ and
$X^2 = Y^2 = \sqrt{\gamma}$. -/
theorem unpertHamiltonian_eq_four_mul_sqrt_iff {γ : ℝ} (hγ : 0 < γ) {z : PhaseSpace}
    (hz : z ∈ barrierFreeDomain) :
    unpertHamiltonian γ z = 4 * Real.sqrt γ ↔
      momX z = 0 ∧ momY z = 0 ∧ posX z ^ 2 = Real.sqrt γ ∧ posY z ^ 2 = Real.sqrt γ := by
  have hx2 : 0 < posX z ^ 2 := sq_pos_of_ne_zero hz.1
  have hy2 : 0 < posY z ^ 2 := sq_pos_of_ne_zero hz.2
  have hsum : unpertHamiltonian γ z - 4 * Real.sqrt γ =
      momX z ^ 2 / 2 + momY z ^ 2 / 2 +
        (posX z ^ 2 - Real.sqrt γ) ^ 2 / posX z ^ 2 +
        (posY z ^ 2 - Real.sqrt γ) ^ 2 / posY z ^ 2 := by
    rw [unpertHamiltonian_eq_energyX_add_energyY]
    have hX := energy1D_sub_two_mul_sqrt hγ.le hz.1 (p := momX z)
    have hY := energy1D_sub_two_mul_sqrt hγ.le hz.2 (p := momY z)
    simp only [energyX, energyY]
    linarith
  constructor
  · intro heq
    have h0 : momX z ^ 2 / 2 + momY z ^ 2 / 2 +
        (posX z ^ 2 - Real.sqrt γ) ^ 2 / posX z ^ 2 +
        (posY z ^ 2 - Real.sqrt γ) ^ 2 / posY z ^ 2 = 0 := by linarith
    have t1 : 0 ≤ momX z ^ 2 / 2 := by positivity
    have t2 : 0 ≤ momY z ^ 2 / 2 := by positivity
    have t3 : 0 ≤ (posX z ^ 2 - Real.sqrt γ) ^ 2 / posX z ^ 2 := by positivity
    have t4 : 0 ≤ (posY z ^ 2 - Real.sqrt γ) ^ 2 / posY z ^ 2 := by positivity
    have hpX : momX z = 0 := sq_eq_zero_iff.mp (by linarith)
    have hpY : momY z = 0 := sq_eq_zero_iff.mp (by linarith)
    have hqX : (posX z ^ 2 - Real.sqrt γ) ^ 2 / posX z ^ 2 = 0 := by linarith
    have hqY : (posY z ^ 2 - Real.sqrt γ) ^ 2 / posY z ^ 2 = 0 := by linarith
    have hdX : posX z ^ 2 = Real.sqrt γ :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hqX).resolve_right hx2.ne'))
    have hdY : posY z ^ 2 = Real.sqrt γ :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hqY).resolve_right hy2.ne'))
    exact ⟨hpX, hpY, hdX, hdY⟩
  · rintro ⟨hpX, hpY, hdX, hdY⟩
    have hrt_ne : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
    rw [unpertHamiltonian_eq_energyX_add_energyY]
    simp only [energyX, energyY, hpX, hpY, hdX, hdY]
    field_simp [hrt_ne]
    linarith [Real.sq_sqrt hγ.le]

private lemma hasDerivAt_inv_sq' {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-2 / x ^ 3) x := by
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have h := (hasDerivAt_pow 2 x).inv hx2
  convert h using 1
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp

private def projPosX' : PhaseSpace →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (fst ℝ _ _)

private def projPosY' : PhaseSpace →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (fst ℝ _ _)

private def projMomX' : PhaseSpace →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (snd ℝ _ _)

private def projMomY' : PhaseSpace →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (snd ℝ _ _)

private lemma hasFDerivAt_posX' (z : PhaseSpace) : HasFDerivAt posX projPosX' z :=
  projPosX'.hasFDerivAt

private lemma hasFDerivAt_posY' (z : PhaseSpace) : HasFDerivAt posY projPosY' z :=
  projPosY'.hasFDerivAt

private lemma hasFDerivAt_momX' (z : PhaseSpace) : HasFDerivAt momX projMomX' z :=
  projMomX'.hasFDerivAt

private lemma hasFDerivAt_momY' (z : PhaseSpace) : HasFDerivAt momY projMomY' z :=
  projMomY'.hasFDerivAt

private lemma hasFDerivAt_energyX (γ : ℝ) {z : PhaseSpace} (hz : z ∈ barrierFreeDomain) :
    HasFDerivAt (energyX γ)
      ((innerSL ℝ (!₂[2 * posX z - 2 * γ / posX z ^ 3, 0] : EuclideanSpace ℝ (Fin 2))).coprod
        (innerSL ℝ (!₂[momX z, 0] : EuclideanSpace ℝ (Fin 2)))) z := by
  have hdX := hasFDerivAt_posX' z
  have hdPX := hasFDerivAt_momX' z
  have heq : energyX γ = fun w ↦ momX w ^ 2 * (2 : ℝ)⁻¹ + posX w ^ 2 + γ * (posX w ^ 2)⁻¹ := by
    ext w
    simp [energyX, div_eq_mul_inv]
  rw [heq]
  refine ((((hdPX.pow 2).mul_const (2 : ℝ)⁻¹).add (hdX.pow 2)).add
    (((hasDerivAt_inv_sq' hz.1).comp_hasFDerivAt z hdX).const_mul γ)).congr_fderiv ?_
  refine ContinuousLinearMap.prod_ext ?_ ?_ <;>
  · ext w
    simp only [add_apply, comp_apply, smul_apply, coprod_apply, projPosX', projMomX',
      EuclideanSpace.proj, PiLp.proj_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, smul_eq_mul,
      Nat.add_one_sub_one, pow_one]
    ring

private lemma hasFDerivAt_energyY (γ : ℝ) {z : PhaseSpace} (hz : z ∈ barrierFreeDomain) :
    HasFDerivAt (energyY γ)
      ((innerSL ℝ (!₂[0, 2 * posY z - 2 * γ / posY z ^ 3] : EuclideanSpace ℝ (Fin 2))).coprod
        (innerSL ℝ (!₂[0, momY z] : EuclideanSpace ℝ (Fin 2)))) z := by
  have hdY := hasFDerivAt_posY' z
  have hdPY := hasFDerivAt_momY' z
  have heq : energyY γ = fun w ↦ momY w ^ 2 * (2 : ℝ)⁻¹ + posY w ^ 2 + γ * (posY w ^ 2)⁻¹ := by
    ext w
    simp [energyY, div_eq_mul_inv]
  rw [heq]
  refine ((((hdPY.pow 2).mul_const (2 : ℝ)⁻¹).add (hdY.pow 2)).add
    (((hasDerivAt_inv_sq' hz.2).comp_hasFDerivAt z hdY).const_mul γ)).congr_fderiv ?_
  refine ContinuousLinearMap.prod_ext ?_ ?_ <;>
  · ext w
    simp only [add_apply, comp_apply, smul_apply, coprod_apply, projPosY', projMomY',
      EuclideanSpace.proj, PiLp.proj_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, smul_eq_mul,
      Nat.add_one_sub_one, pow_one]
    ring

private lemma hasFDerivAt_angularMomentum (z : PhaseSpace) :
    HasFDerivAt angularMomentum
      ((innerSL ℝ (!₂[momY z, -momX z] : EuclideanSpace ℝ (Fin 2))).coprod
        (innerSL ℝ (!₂[-posY z, posX z] : EuclideanSpace ℝ (Fin 2)))) z := by
  have hdX := hasFDerivAt_posX' z
  have hdY := hasFDerivAt_posY' z
  have hdPX := hasFDerivAt_momX' z
  have hdPY := hasFDerivAt_momY' z
  refine ((hdX.mul hdPY).fun_sub (hdY.mul hdPX)).congr_fderiv ?_
  refine ContinuousLinearMap.prod_ext ?_ ?_ <;>
  · ext w
    simp only [add_apply, sub_apply, comp_apply, smul_apply, coprod_apply, projPosX',
      projPosY', projMomX', projMomY', EuclideanSpace.proj, PiLp.proj_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, smul_eq_mul]
    ring

private lemma hasFDerivAt_angularMomentum_sq (z : PhaseSpace) :
    HasFDerivAt (fun w ↦ angularMomentum w ^ 2)
      ((innerSL ℝ (!₂[2 * angularMomentum z * momY z, -2 * angularMomentum z * momX z] :
          EuclideanSpace ℝ (Fin 2))).coprod
        (innerSL ℝ (!₂[-2 * angularMomentum z * posY z, 2 * angularMomentum z * posX z] :
          EuclideanSpace ℝ (Fin 2)))) z := by
  have hdL := hasFDerivAt_angularMomentum z
  have heq : (fun w ↦ angularMomentum w ^ 2) = fun w ↦ angularMomentum w * angularMomentum w := by
    ext w; ring
  rw [heq]
  refine (hdL.mul hdL).congr_fderiv ?_
  refine ContinuousLinearMap.prod_ext ?_ ?_ <;>
  · ext w
    simp only [add_apply, comp_apply, smul_apply, coprod_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, smul_eq_mul]
    ring

private lemma hasFDerivAt_ratioSum (γ : ℝ) {z : PhaseSpace} (hz : z ∈ barrierFreeDomain) :
    HasFDerivAt (fun w ↦ 2 * γ * (posY w ^ 2 / posX w ^ 2 + posX w ^ 2 / posY w ^ 2))
      ((innerSL ℝ (!₂[
          4 * γ * (posX z / posY z ^ 2 - posY z ^ 2 / posX z ^ 3),
          4 * γ * (posY z / posX z ^ 2 - posX z ^ 2 / posY z ^ 3)] :
          EuclideanSpace ℝ (Fin 2))).coprod 0) z := by
  have hdX := hasFDerivAt_posX' z
  have hdY := hasFDerivAt_posY' z
  have hdX2 := hdX.pow 2
  have hdY2 := hdY.pow 2
  have hdXinv := (hasDerivAt_inv_sq' hz.1).comp_hasFDerivAt z hdX
  have hdYinv := (hasDerivAt_inv_sq' hz.2).comp_hasFDerivAt z hdY
  have heq : (fun w ↦ 2 * γ * (posY w ^ 2 / posX w ^ 2 + posX w ^ 2 / posY w ^ 2)) =
      fun w ↦ 2 * γ * (posY w ^ 2 * (posX w ^ 2)⁻¹ + posX w ^ 2 * (posY w ^ 2)⁻¹) := by
    ext w
    simp [div_eq_mul_inv]
  rw [heq]
  refine (((hdY2.mul hdXinv).add (hdX2.mul hdYinv)).const_mul (2 * γ)).congr_fderiv ?_
  have hx0 : posX z ≠ 0 := hz.1
  have hy0 : posY z ≠ 0 := hz.2
  refine ContinuousLinearMap.prod_ext ?_ ?_ <;>
  · ext w
    simp only [add_apply, comp_apply, Function.comp_apply, smul_apply, coprod_apply, zero_apply,
      projPosX', projPosY', EuclideanSpace.proj, PiLp.proj_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, smul_eq_mul,
      Nat.add_one_sub_one, pow_one]
    field_simp
    ring

private lemma hasFDerivAt_hiddenIntegral (γ : ℝ) {z : PhaseSpace} (hz : z ∈ barrierFreeDomain) :
    HasFDerivAt (hiddenIntegral γ)
      ((innerSL ℝ (!₂[
          2 * angularMomentum z * momY z +
            4 * γ * (posX z / posY z ^ 2 - posY z ^ 2 / posX z ^ 3),
          -2 * angularMomentum z * momX z +
            4 * γ * (posY z / posX z ^ 2 - posX z ^ 2 / posY z ^ 3)] :
          EuclideanSpace ℝ (Fin 2))).coprod
        (innerSL ℝ (!₂[-2 * angularMomentum z * posY z, 2 * angularMomentum z * posX z] :
          EuclideanSpace ℝ (Fin 2)))) z := by
  refine ((hasFDerivAt_angularMomentum_sq z).add (hasFDerivAt_ratioSum γ hz)).congr_fderiv ?_
  refine ContinuousLinearMap.prod_ext ?_ ?_ <;>
  · ext w
    simp only [add_apply, comp_apply, coprod_apply, zero_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
    ring

/-! ### Liouville integrability and maximal superintegrability -/

private lemma phaseSpace_decomp_local (w : PhaseSpace) :
    w = posX w • mkPhase 1 0 0 0 + posY w • mkPhase 0 1 0 0 +
      momX w • mkPhase 0 0 1 0 + momY w • mkPhase 0 0 0 1 := by
  conv_lhs => rw [← mkPhase_coords w]
  simp only [mkPhase_def]
  ext i <;> fin_cases i <;> simp

/-- Explicit Cartesian formula for the canonical Poisson bracket on `PhaseSpace` (Section 3):
$$\{F, G\} = \frac{\partial F}{\partial X}\frac{\partial G}{\partial P_X}
  - \frac{\partial F}{\partial P_X}\frac{\partial G}{\partial X}
  + \frac{\partial F}{\partial Y}\frac{\partial G}{\partial P_Y}
  - \frac{\partial F}{\partial P_Y}\frac{\partial G}{\partial Y}.$$ -/
theorem symplecticForm_poissonBracket_eq (F G : PhaseSpace → ℝ) (z : PhaseSpace) :
    symplecticForm.poissonBracket F G z =
      fderiv ℝ F z (mkPhase 1 0 0 0) * fderiv ℝ G z (mkPhase 0 0 1 0) -
        fderiv ℝ F z (mkPhase 0 0 1 0) * fderiv ℝ G z (mkPhase 1 0 0 0) +
      fderiv ℝ F z (mkPhase 0 1 0 0) * fderiv ℝ G z (mkPhase 0 0 0 1) -
        fderiv ℝ F z (mkPhase 0 0 0 1) * fderiv ℝ G z (mkPhase 0 1 0 0) := by
  set u := symplecticForm.hamiltonianVectorField G z
  have hu (v : PhaseSpace) : symplecticForm u v = fderiv ℝ G z v :=
    symplecticForm.apply_hamiltonianVectorField G z v
  have hx : posX u = fderiv ℝ G z (mkPhase 0 0 1 0) := by
    simpa [symplecticForm_apply_coords] using hu (mkPhase 0 0 1 0)
  have hy : posY u = fderiv ℝ G z (mkPhase 0 0 0 1) := by
    simpa [symplecticForm_apply_coords] using hu (mkPhase 0 0 0 1)
  have hpx : momX u = -fderiv ℝ G z (mkPhase 1 0 0 0) := by
    have h := hu (mkPhase 1 0 0 0)
    simp only [symplecticForm_apply_coords, posX_mkPhase, posY_mkPhase, momX_mkPhase,
      momY_mkPhase] at h
    linarith
  have hpy : momY u = -fderiv ℝ G z (mkPhase 0 1 0 0) := by
    have h := hu (mkPhase 0 1 0 0)
    simp only [symplecticForm_apply_coords, posX_mkPhase, posY_mkPhase, momX_mkPhase,
      momY_mkPhase] at h
    linarith
  rw [symplecticForm.poissonBracket_eq_fderiv]
  conv_lhs =>
    change fderiv ℝ F z u
    rw [phaseSpace_decomp_local u]
  simp only [map_add, map_smul, smul_eq_mul, hx, hy, hpx, hpy]
  ring

/-- Cartesian energies commute in Poisson bracket: $\{H_X, H_Y\} = 0$ on
`barrierFreeDomain`. -/
theorem poissonBracket_energyX_energyY (γ : ℝ) {z : PhaseSpace} (hz : z ∈ barrierFreeDomain) :
    symplecticForm.poissonBracket (energyX γ) (energyY γ) z = 0 := by
  rw [symplecticForm_def, stdSymplecticForm_poissonBracket (hasFDerivAt_energyX γ hz)
    (hasFDerivAt_energyY γ hz)]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]

/-- The separated $X$-energy is conserved by the unperturbed flow: $\{H_X, \mathcal{H}_0\} = 0$
on `barrierFreeDomain`. -/
theorem poissonBracket_energyX_unpertHamiltonian (γ : ℝ) {z : PhaseSpace}
    (hz : z ∈ barrierFreeDomain) :
    symplecticForm.poissonBracket (energyX γ) (unpertHamiltonian γ) z = 0 := by
  have hU : unpertHamiltonian γ = energyX γ + energyY γ :=
    funext (unpertHamiltonian_eq_energyX_add_energyY γ)
  rw [symplecticForm.poissonBracket_eq_neg_fderiv, hU,
    fderiv_add (hasFDerivAt_energyX γ hz).differentiableAt
      (hasFDerivAt_energyY γ hz).differentiableAt,
    add_apply, neg_add, ← symplecticForm.poissonBracket_eq_neg_fderiv,
    ← symplecticForm.poissonBracket_eq_neg_fderiv, symplecticForm.poissonBracket_self,
    poissonBracket_energyX_energyY γ hz, zero_add]

/-- The separated $Y$-energy is conserved by the unperturbed flow: $\{H_Y, \mathcal{H}_0\} = 0$
on `barrierFreeDomain`. -/
theorem poissonBracket_energyY_unpertHamiltonian (γ : ℝ) {z : PhaseSpace}
    (hz : z ∈ barrierFreeDomain) :
    symplecticForm.poissonBracket (energyY γ) (unpertHamiltonian γ) z = 0 := by
  have hYX : symplecticForm.poissonBracket (energyY γ) (energyX γ) z = 0 := by
    rw [← symplecticForm.neg_poissonBracket, poissonBracket_energyX_energyY γ hz, neg_zero]
  have hU : unpertHamiltonian γ = energyX γ + energyY γ :=
    funext (unpertHamiltonian_eq_energyX_add_energyY γ)
  rw [symplecticForm.poissonBracket_eq_neg_fderiv, hU,
    fderiv_add (hasFDerivAt_energyX γ hz).differentiableAt
      (hasFDerivAt_energyY γ hz).differentiableAt,
    add_apply, neg_add, ← symplecticForm.poissonBracket_eq_neg_fderiv,
    ← symplecticForm.poissonBracket_eq_neg_fderiv, hYX, symplecticForm.poissonBracket_self,
    add_zero]

/-- The quadratic integral $I$ Poisson-commutes with the unperturbed TTW Hamiltonian:
$\{I, \mathcal{H}_0\} = 0$ on `barrierFreeDomain`. -/
theorem poissonBracket_hiddenIntegral_unpertHamiltonian (γ : ℝ) {z : PhaseSpace}
    (hz : z ∈ barrierFreeDomain) :
    symplecticForm.poissonBracket (hiddenIntegral γ) (unpertHamiltonian γ) z = 0 := by
  have heq : unpertHamiltonian γ = energyX γ + energyY γ :=
    funext (unpertHamiltonian_eq_energyX_add_energyY γ)
  have hH0 : HasFDerivAt (unpertHamiltonian γ)
      ((innerSL ℝ (!₂[2 * posX z - 2 * γ / posX z ^ 3,
          2 * posY z - 2 * γ / posY z ^ 3] : EuclideanSpace ℝ (Fin 2))).coprod
        (innerSL ℝ (!₂[momX z, momY z] : EuclideanSpace ℝ (Fin 2)))) z := by
    rw [heq]
    refine ((hasFDerivAt_energyX γ hz).add (hasFDerivAt_energyY γ hz)).congr_fderiv ?_
    refine ContinuousLinearMap.prod_ext ?_ ?_ <;>
    · ext w
      simp only [add_apply, comp_apply, coprod_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearMap.inr_apply, innerSL_apply_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
      ring
  rw [symplecticForm_def, stdSymplecticForm_poissonBracket (hasFDerivAt_hiddenIntegral γ hz) hH0]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
  have hx0 : posX z ≠ 0 := hz.1
  have hy0 : posY z ≠ 0 := hz.2
  simp only [angularMomentum]
  field_simp
  ring

/-- **Functional independence of $(\mathcal{H}_0, H_X, I)$**: at every point $z$ in
`barrierFreeDomain` where $P_X \neq 0$, $P_Y \neq 0$, and
$2\gamma(Y^3 P_Y - X^3 P_X) - X^2 Y^2 (2 X Y + P_X P_Y) L \neq 0$, the differentials
$d\mathcal{H}_0(z)$, $dH_X(z)$, and $dI(z)$ are linearly independent. -/
theorem integrals_linearIndependent_fderiv {γ : ℝ} {z : PhaseSpace}
    (hz : z ∈ barrierFreeDomain) (hPX : momX z ≠ 0) (hPY : momY z ≠ 0)
    (hreg : 2 * γ * (posY z ^ 3 * momY z - posX z ^ 3 * momX z) -
      posX z ^ 2 * posY z ^ 2 * (2 * posX z * posY z + momX z * momY z) *
        angularMomentum z ≠ 0) :
    LinearIndependent ℝ ![fderiv ℝ (unpertHamiltonian γ) z, fderiv ℝ (energyX γ) z,
      fderiv ℝ (hiddenIntegral γ) z] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have heq : unpertHamiltonian γ = energyX γ + energyY γ :=
    funext (unpertHamiltonian_eq_energyX_add_energyY γ)
  have hdHX := (hasFDerivAt_energyX γ hz).fderiv
  have hdHY := (hasFDerivAt_energyY γ hz).fderiv
  have hdI := (hasFDerivAt_hiddenIntegral γ hz).fderiv
  have hdH0 : fderiv ℝ (unpertHamiltonian γ) z =
      fderiv ℝ (energyX γ) z + fderiv ℝ (energyY γ) z := by
    rw [heq, fderiv_add ((hasFDerivAt_energyX γ hz).differentiableAt)
      ((hasFDerivAt_energyY γ hz).differentiableAt)]
  have hc' : c 0 • fderiv ℝ (unpertHamiltonian γ) z + c 1 • fderiv ℝ (energyX γ) z +
      c 2 • fderiv ℝ (hiddenIntegral γ) z = 0 := by
    simpa [Fin.sum_univ_three] using hc
  rw [hdH0, hdHX, hdHY, hdI] at hc'
  have h1 := DFunLike.congr_fun hc' (mkPhase 0 0 1 0)
  have h2 := DFunLike.congr_fun hc' (mkPhase 0 0 0 1)
  have h4 := DFunLike.congr_fun hc' (mkPhase 0 1 0 0)
  simp only [add_apply, smul_apply, coprod_apply, zero_apply, innerSL_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mkPhase_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, smul_eq_mul, mul_zero,
    add_zero, zero_add] at h1 h2 h4
  have hc2 : c 2 = 0 := by
    by_contra hne
    have hx0 := hz.1; have hy0 := hz.2
    have h4m : (c 0 * (2 * posY z - 2 * γ / posY z ^ 3) +
        c 2 * (-2 * angularMomentum z * momX z +
          4 * γ * (posY z / posX z ^ 2 - posX z ^ 2 / posY z ^ 3))) * momY z = 0 := by
      linear_combination momY z * h4
    have hc0 : c 0 * momY z = -2 * c 2 * posX z * angularMomentum z := by linarith
    have h4_sub : (-2 * c 2 * posX z * angularMomentum z) * (2 * posY z - 2 * γ / posY z ^ 3) +
        c 2 * (-2 * angularMomentum z * momX z +
          4 * γ * (posY z / posX z ^ 2 - posX z ^ 2 / posY z ^ 3)) * momY z = 0 := by
      linear_combination h4m - (2 * posY z - 2 * γ / posY z ^ 3) * hc0
    have h_alg : 2 * c 2 * posY z *
        (2 * γ * (posY z ^ 3 * momY z - posX z ^ 3 * momX z) -
          posX z ^ 2 * posY z ^ 2 * (2 * posX z * posY z + momX z * momY z) *
            angularMomentum z) = 0 := by
      have hdiv : 2 * c 2 * posY z *
          (2 * γ * (posY z ^ 3 * momY z - posX z ^ 3 * momX z) -
            posX z ^ 2 * posY z ^ 2 * (2 * posX z * posY z + momX z * momY z) *
              angularMomentum z) / (posX z ^ 2 * posY z ^ 3) = 0 := by
        convert h4_sub using 1
        simp only [angularMomentum]
        field_simp
        ring
      exact (div_eq_zero_iff.mp hdiv).resolve_right
        (mul_ne_zero (pow_ne_zero 2 hx0) (pow_ne_zero 3 hy0))
    have h1' := (mul_eq_zero.mp h_alg).resolve_right hreg
    have h2' := (mul_eq_zero.mp h1').resolve_right hy0
    exact hne ((mul_eq_zero.mp h2').resolve_left two_ne_zero)
  have hc0 : c 0 = 0 := by
    have : c 0 * momY z = 0 := by linear_combination h2 - 2 * posX z * angularMomentum z * hc2
    exact (mul_eq_zero.mp this).resolve_right hPY
  have hc1 : c 1 = 0 := by
    have : (c 0 + c 1) * momX z = 0 := by
      linear_combination h1 + 2 * posY z * angularMomentum z * hc2
    have h01 : c 0 + c 1 = 0 := (mul_eq_zero.mp this).resolve_right hPX
    linarith
  intro i
  fin_cases i <;> assumption

/-- For any $\gamma > 0$, there exists an explicit phase-space point in `quadrant 1 1` where
$(d\mathcal{H}_0, dH_X, dI)$ are linearly independent. -/
theorem exists_integrals_linearIndependent_fderiv {γ : ℝ} (hγ : 0 < γ) :
    ∃ z ∈ quadrant 1 1,
      LinearIndependent ℝ ![fderiv ℝ (unpertHamiltonian γ) z, fderiv ℝ (energyX γ) z,
        fderiv ℝ (hiddenIntegral γ) z] := by
  let z := mkPhase 1 2 1 1
  refine ⟨z, by simp [z, mem_quadrant], ?_⟩
  refine integrals_linearIndependent_fderiv ?_ ?_ ?_ ?_
  · simp [z, mem_barrierFreeDomain]
  · simp [z]
  · simp [z]
  · simp [z, angularMomentum]; linarith

/-- The locus in `barrierFreeDomain` where the differentials $(d\mathcal{H}_0, dH_X, dI)$ are
linearly independent. -/
def integralsIndependentSet (γ : ℝ) : Set PhaseSpace :=
  {z ∈ barrierFreeDomain |
    LinearIndependent ℝ ![fderiv ℝ (unpertHamiltonian γ) z, fderiv ℝ (energyX γ) z,
      fderiv ℝ (hiddenIntegral γ) z]}

private abbrev CoordQuad : Type := ℝ × ℝ × ℝ × ℝ

private def gradCoords (L : PhaseSpace →L[ℝ] ℝ) : CoordQuad :=
  (L (mkPhase 1 0 0 0), L (mkPhase 0 1 0 0), L (mkPhase 0 0 1 0), L (mkPhase 0 0 0 1))

private lemma clm_eq_zero_iff_gradCoords (L : PhaseSpace →L[ℝ] ℝ) :
    L = 0 ↔ gradCoords L = (0, 0, 0, 0) := by
  constructor
  · intro h
    simp [gradCoords, h]
  · intro h
    have h1 : L (mkPhase 1 0 0 0) = 0 := by simpa [gradCoords] using congrArg Prod.fst h
    have h2 : L (mkPhase 0 1 0 0) = 0 := by
      simpa [gradCoords] using congrArg (fun p : CoordQuad ↦ p.2.1) h
    have h3 : L (mkPhase 0 0 1 0) = 0 := by
      simpa [gradCoords] using congrArg (fun p : CoordQuad ↦ p.2.2.1) h
    have h4 : L (mkPhase 0 0 0 1) = 0 := by
      simpa [gradCoords] using congrArg (fun p : CoordQuad ↦ p.2.2.2) h
    refine ContinuousLinearMap.ext fun w ↦ ?_
    rw [phaseSpace_decomp_local w]
    simp [h1, h2, h3, h4]

private def tripleGradToCLM (g : CoordQuad × CoordQuad × CoordQuad) :
    (Fin 3 → ℝ) →L[ℝ] CoordQuad :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦
        (c 0 * g.1.1 + c 1 * g.2.1.1 + c 2 * g.2.2.1,
         c 0 * g.1.2.1 + c 1 * g.2.1.2.1 + c 2 * g.2.2.2.1,
         c 0 * g.1.2.2.1 + c 1 * g.2.1.2.2.1 + c 2 * g.2.2.2.2.1,
         c 0 * g.1.2.2.2 + c 1 * g.2.1.2.2.2 + c 2 * g.2.2.2.2.2)
      map_add' := fun c d ↦ by
        simp only [Pi.add_apply, Prod.mk_add_mk]
        ext <;> ring
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_mk]
        ext <;> ring }

private def tripleGradLinearMap :
    (CoordQuad × CoordQuad × CoordQuad) →ₗ[ℝ] ((Fin 3 → ℝ) →L[ℝ] CoordQuad) where
  toFun := tripleGradToCLM
  map_add' g₁ g₂ := by
    ext c <;>
    · simp only [tripleGradToCLM, add_apply,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        Prod.fst_add, Prod.snd_add]
      ring
  map_smul' r g := by
    ext c <;>
    · simp only [tripleGradToCLM, smul_apply, RingHom.id_apply,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring

private lemma linearIndependent_three_iff_injective (L₀ L₁ L₂ : PhaseSpace →L[ℝ] ℝ) :
    LinearIndependent ℝ ![L₀, L₁, L₂] ↔
      Function.Injective (tripleGradToCLM (gradCoords L₀, gradCoords L₁, gradCoords L₂)) := by
  rw [Fintype.linearIndependent_iff,
    injective_iff_map_eq_zero (tripleGradToCLM (gradCoords L₀, gradCoords L₁, gradCoords L₂))]
  constructor
  · intro h c hc
    have hsum : ∑ i : Fin 3, c i • ![L₀, L₁, L₂] i = 0 := by
      rw [clm_eq_zero_iff_gradCoords]
      simpa [Fin.sum_univ_three, gradCoords, tripleGradToCLM] using hc
    funext i
    exact h c hsum i
  · intro h c hc i
    have h0 : tripleGradToCLM (gradCoords L₀, gradCoords L₁, gradCoords L₂) c = 0 := by
      have hgrad := (clm_eq_zero_iff_gradCoords _).mp hc
      simpa [Fin.sum_univ_three, gradCoords, tripleGradToCLM] using hgrad
    exact congrFun (h c h0) i

private lemma gradCoords_coprod_innerSL (a b c d : ℝ) :
    gradCoords
      ((innerSL ℝ (!₂[a, b] : EuclideanSpace ℝ (Fin 2))).coprod
        (innerSL ℝ (!₂[c, d] : EuclideanSpace ℝ (Fin 2)))) = (a, b, c, d) := by
  simp [gradCoords, mkPhase_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]

private def gradH0Expr (γ : ℝ) (z : PhaseSpace) : CoordQuad :=
  (2 * posX z - 2 * γ / posX z ^ 3, 2 * posY z - 2 * γ / posY z ^ 3, momX z, momY z)

private def gradHXExpr (γ : ℝ) (z : PhaseSpace) : CoordQuad :=
  (2 * posX z - 2 * γ / posX z ^ 3, 0, momX z, 0)

private def gradIExpr (γ : ℝ) (z : PhaseSpace) : CoordQuad :=
  (2 * angularMomentum z * momY z +
      4 * γ * (posX z / posY z ^ 2 - posY z ^ 2 / posX z ^ 3),
   -2 * angularMomentum z * momX z +
      4 * γ * (posY z / posX z ^ 2 - posX z ^ 2 / posY z ^ 3),
   -2 * angularMomentum z * posY z,
   2 * angularMomentum z * posX z)

private lemma continuousOn_gradTriple (γ : ℝ) :
    ContinuousOn (fun z ↦ (gradH0Expr γ z, gradHXExpr γ z, gradIExpr γ z)) barrierFreeDomain := by
  have hX : ContinuousOn posX barrierFreeDomain := projPosX'.continuous.continuousOn
  have hY : ContinuousOn posY barrierFreeDomain := projPosY'.continuous.continuousOn
  have hPX : ContinuousOn momX barrierFreeDomain := projMomX'.continuous.continuousOn
  have hPY : ContinuousOn momY barrierFreeDomain := projMomY'.continuous.continuousOn
  have hL : ContinuousOn angularMomentum barrierFreeDomain := (hX.mul hPY).sub (hY.mul hPX)
  have hX2 : ∀ z ∈ barrierFreeDomain, posX z ^ 2 ≠ 0 := fun _ hz ↦ pow_ne_zero 2 hz.1
  have hY2 : ∀ z ∈ barrierFreeDomain, posY z ^ 2 ≠ 0 := fun _ hz ↦ pow_ne_zero 2 hz.2
  have hX3 : ∀ z ∈ barrierFreeDomain, posX z ^ 3 ≠ 0 := fun _ hz ↦ pow_ne_zero 3 hz.1
  have hY3 : ∀ z ∈ barrierFreeDomain, posY z ^ 3 ≠ 0 := fun _ hz ↦ pow_ne_zero 3 hz.2
  have hgH0 : ContinuousOn (gradH0Expr γ) barrierFreeDomain := by
    refine (((continuousOn_const.mul hX).sub (continuousOn_const.div (hX.pow 3) hX3)).prodMk
      (((continuousOn_const.mul hY).sub (continuousOn_const.div (hY.pow 3) hY3)).prodMk
        (hPX.prodMk hPY)))
  have hgHX : ContinuousOn (gradHXExpr γ) barrierFreeDomain := by
    refine (((continuousOn_const.mul hX).sub (continuousOn_const.div (hX.pow 3) hX3)).prodMk
      (continuousOn_const.prodMk (hPX.prodMk continuousOn_const)))
  have hgI : ContinuousOn (gradIExpr γ) barrierFreeDomain := by
    have hI1 : ContinuousOn (fun z ↦ 2 * angularMomentum z * momY z +
        4 * γ * (posX z / posY z ^ 2 - posY z ^ 2 / posX z ^ 3)) barrierFreeDomain :=
      ((continuousOn_const.mul hL).mul hPY).add
        (continuousOn_const.mul ((hX.div (hY.pow 2) hY2).sub ((hY.pow 2).div (hX.pow 3) hX3)))
    have hI2 : ContinuousOn (fun z ↦ -2 * angularMomentum z * momX z +
        4 * γ * (posY z / posX z ^ 2 - posX z ^ 2 / posY z ^ 3)) barrierFreeDomain :=
      ((continuousOn_const.mul hL).mul hPX).add
        (continuousOn_const.mul ((hY.div (hX.pow 2) hX2).sub ((hX.pow 2).div (hY.pow 3) hY3)))
    have hI3 : ContinuousOn (fun z ↦ -2 * angularMomentum z * posY z) barrierFreeDomain :=
      (continuousOn_const.mul hL).mul hY
    have hI4 : ContinuousOn (fun z ↦ 2 * angularMomentum z * posX z) barrierFreeDomain :=
      (continuousOn_const.mul hL).mul hX
    exact hI1.prodMk (hI2.prodMk (hI3.prodMk hI4))
  exact hgH0.prodMk (hgHX.prodMk hgI)

/-- The functional independence locus `integralsIndependentSet γ` of
$(d\mathcal{H}_0, dH_X, dI)$ is open in `PhaseSpace`. -/
theorem isOpen_integralsIndependentSet (γ : ℝ) : IsOpen (integralsIndependentSet γ) := by
  let Φ : PhaseSpace → ((Fin 3 → ℝ) →L[ℝ] CoordQuad) :=
    fun z ↦ tripleGradToCLM (gradH0Expr γ z, gradHXExpr γ z, gradIExpr γ z)
  have hΦ_cont : ContinuousOn Φ barrierFreeDomain :=
    tripleGradLinearMap.continuous_of_finiteDimensional.comp_continuousOn
      (continuousOn_gradTriple γ)
  have hset : integralsIndependentSet γ =
      barrierFreeDomain ∩ Φ ⁻¹' {L : (Fin 3 → ℝ) →L[ℝ] CoordQuad | Function.Injective L} := by
    ext z
    simp only [integralsIndependentSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
    refine and_congr_right fun hz ↦ ?_
    rw [linearIndependent_three_iff_injective]
    have heq : unpertHamiltonian γ = energyX γ + energyY γ :=
      funext (unpertHamiltonian_eq_energyX_add_energyY γ)
    have hdHX := (hasFDerivAt_energyX γ hz).fderiv
    have hdHY := (hasFDerivAt_energyY γ hz).fderiv
    have hdI := (hasFDerivAt_hiddenIntegral γ hz).fderiv
    have hdH0 : fderiv ℝ (unpertHamiltonian γ) z =
        fderiv ℝ (energyX γ) z + fderiv ℝ (energyY γ) z := by
      rw [heq, fderiv_add (hasFDerivAt_energyX γ hz).differentiableAt
        (hasFDerivAt_energyY γ hz).differentiableAt]
    have hgHX : gradCoords (fderiv ℝ (energyX γ) z) = gradHXExpr γ z := by
      rw [hdHX, gradCoords_coprod_innerSL]; rfl
    have hgH0 : gradCoords (fderiv ℝ (unpertHamiltonian γ) z) = gradH0Expr γ z := by
      rw [hdH0]
      have hadd : gradCoords (fderiv ℝ (energyX γ) z + fderiv ℝ (energyY γ) z) =
          ((gradCoords (fderiv ℝ (energyX γ) z)).1 + (gradCoords (fderiv ℝ (energyY γ) z)).1,
           (gradCoords (fderiv ℝ (energyX γ) z)).2.1 + (gradCoords (fderiv ℝ (energyY γ) z)).2.1,
           (gradCoords (fderiv ℝ (energyX γ) z)).2.2.1 +
             (gradCoords (fderiv ℝ (energyY γ) z)).2.2.1,
           (gradCoords (fderiv ℝ (energyX γ) z)).2.2.2 +
             (gradCoords (fderiv ℝ (energyY γ) z)).2.2.2) := by
        simp [gradCoords]
      rw [hadd, hdHX, hdHY, gradCoords_coprod_innerSL, gradCoords_coprod_innerSL]
      simp [gradH0Expr]
    have hgI : gradCoords (fderiv ℝ (hiddenIntegral γ) z) = gradIExpr γ z := by
      rw [hdI, gradCoords_coprod_innerSL]; rfl
    rw [hgH0, hgHX, hgI]
  rw [hset]
  rw [isOpen_iff_mem_nhds]
  intro z ⟨hz_bf, hz_inj⟩
  have hΦ_at : ContinuousAt Φ z := hΦ_cont.continuousAt (isOpen_barrierFreeDomain.mem_nhds hz_bf)
  have hopen_inj : IsOpen {L : (Fin 3 → ℝ) →L[ℝ] CoordQuad | Function.Injective L} :=
    ContinuousLinearMap.isOpen_injective
  exact Filter.inter_mem (isOpen_barrierFreeDomain.mem_nhds hz_bf)
    (hΦ_at.preimage_mem_nhds (hopen_inj.mem_nhds hz_inj))

private lemma dist_eucl2_le_abs_add (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v ≤ |u 0 - v 0| + |u 1 - v 1| := by
  rw [dist_eq_norm]
  have hsq : ‖u - v‖ ^ 2 ≤ (|u 0 - v 0| + |u 1 - v 1|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs]
    nlinarith [abs_nonneg (u 0 - v 0), abs_nonneg (u 1 - v 1)]
  nlinarith [norm_nonneg (u - v), abs_nonneg (u 0 - v 0), abs_nonneg (u 1 - v 1)]

/-- The functional independence locus `integralsIndependentSet γ` of
$(d\mathcal{H}_0, dH_X, dI)$ is dense in `PhaseSpace`. -/
theorem dense_integralsIndependentSet (γ : ℝ) : Dense (integralsIndependentSet γ) := by
  rw [Metric.dense_iff]
  intro z₀ ε hε
  set δ := ε / 8 with hδ_def
  have hδ : 0 < δ := by positivity
  let X : ℝ := if posX z₀ = 0 then δ else posX z₀
  let Y : ℝ := if posY z₀ = 0 then δ else posY z₀
  let PX : ℝ := if momX z₀ = 0 then δ else momX z₀
  have hX_ne : X ≠ 0 := by
    dsimp only [X]; split_ifs with h <;> [exact hδ.ne'; exact h]
  have hY_ne : Y ≠ 0 := by
    dsimp only [Y]; split_ifs with h <;> [exact hδ.ne'; exact h]
  have hPX_ne : PX ≠ 0 := by
    dsimp only [PX]; split_ifs with h <;> [exact hδ.ne'; exact h]
  have hX_dist : |X - posX z₀| ≤ δ := by
    dsimp only [X]; split_ifs with h
    · simp [h, abs_of_pos hδ]
    · simp [hδ.le]
  have hY_dist : |Y - posY z₀| ≤ δ := by
    dsimp only [Y]; split_ifs with h
    · simp [h, abs_of_pos hδ]
    · simp [hδ.le]
  have hPX_dist : |PX - momX z₀| ≤ δ := by
    dsimp only [PX]; split_ifs with h
    · simp [h, abs_of_pos hδ]
    · simp [hδ.le]
  let s : ℝ := if 0 ≤ momY z₀ then δ else -δ
  have hs_ne : s ≠ 0 := by
    dsimp only [s]; split_ifs <;> [exact hδ.ne'; exact neg_ne_zero.mpr hδ.ne']
  have hs_abs : |s| = δ := by
    dsimp only [s]; split_ifs <;> simp [abs_of_pos hδ]
  let P : ℝ → ℝ := fun p ↦
    2 * γ * (Y ^ 3 * p - X ^ 3 * PX) -
      X ^ 2 * Y ^ 2 * (2 * X * Y + PX * p) * (X * p - Y * PX)
  have hdiff2 : P (momY z₀ + 3 * s) - 2 * P (momY z₀ + 2 * s) + P (momY z₀ + s) =
      -2 * X ^ 3 * Y ^ 2 * PX * s ^ 2 := by
    dsimp only [P]
    ring
  have hdiff2_ne : P (momY z₀ + 3 * s) - 2 * P (momY z₀ + 2 * s) + P (momY z₀ + s) ≠ 0 := by
    rw [hdiff2]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_
    · norm_num
    · exact pow_ne_zero 3 hX_ne
    · exact pow_ne_zero 2 hY_ne
    · exact hPX_ne
    · exact pow_ne_zero 2 hs_ne
  have hex_k : ∃ k : ℝ, (k = 1 ∨ k = 2 ∨ k = 3) ∧ P (momY z₀ + k * s) ≠ 0 := by
    by_contra! hall
    have h1 : P (momY z₀ + s) = 0 := by simpa using hall 1 (Or.inl rfl)
    have h2 : P (momY z₀ + 2 * s) = 0 := hall 2 (Or.inr (Or.inl rfl))
    have h3 : P (momY z₀ + 3 * s) = 0 := hall 3 (Or.inr (Or.inr rfl))
    exact hdiff2_ne (by linarith)
  rcases hex_k with ⟨k, hk, hP_ne⟩
  have hk_pos : 0 < k := by rcases hk with rfl | rfl | rfl <;> norm_num
  have hk_le : k ≤ 3 := by rcases hk with rfl | rfl | rfl <;> norm_num
  let PY : ℝ := momY z₀ + k * s
  have hPY_ne : PY ≠ 0 := by
    dsimp only [PY, s]
    split_ifs with h
    · have : 0 < momY z₀ + k * δ := by nlinarith
      exact this.ne'
    · have : momY z₀ + k * (-δ) < 0 := by nlinarith
      exact this.ne
  have hPY_dist : |PY - momY z₀| ≤ 3 * δ := by
    have heq : PY - momY z₀ = k * s := by dsimp only [PY]; ring
    rw [heq, abs_mul, abs_of_pos hk_pos, hs_abs]
    nlinarith
  let z := mkPhase X Y PX PY
  refine ⟨z, ?_, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · calc dist z.1 z₀.1 ≤ |z.1 0 - z₀.1 0| + |z.1 1 - z₀.1 1| := dist_eucl2_le_abs_add _ _
        _ = |X - posX z₀| + |Y - posY z₀| := by rfl
        _ ≤ δ + δ := add_le_add hX_dist hY_dist
        _ < ε := by linarith
    · calc dist z.2 z₀.2 ≤ |z.2 0 - z₀.2 0| + |z.2 1 - z₀.2 1| := dist_eucl2_le_abs_add _ _
        _ = |PX - momX z₀| + |PY - momY z₀| := by rfl
        _ ≤ δ + 3 * δ := add_le_add hPX_dist hPY_dist
        _ < ε := by linarith
  · refine ⟨⟨hX_ne, hY_ne⟩, integrals_linearIndependent_fderiv ⟨hX_ne, hY_ne⟩ hPX_ne hPY_ne ?_⟩
    simpa [z, P, angularMomentum] using hP_ne

/-- Every point of `barrierFreeDomain` lies in the closure of `integralsIndependentSet γ`. -/
theorem dense_integralsIndependentSet_in_barrierFree (γ : ℝ) :
    ∀ z ∈ barrierFreeDomain, z ∈ closure (integralsIndependentSet γ) :=
  fun z _ ↦ dense_integralsIndependentSet γ z

/-! ### Explicit classical periodic solutions for $\kappa = 0$ -/

/-- Effective angular frequency $\omega_{\mathrm{eff}} = 2\sqrt{2}$ of the unperturbed
$k = 1$ TTW oscillator. -/
def effectiveFreq : ℝ := 2 * Real.sqrt 2

/-- Unperturbed period $T_0 = \frac{2\pi}{2\sqrt{2}} = \frac{\pi}{\sqrt{2}}$. -/
def unpertPeriod : ℝ := Real.pi / Real.sqrt 2

lemma effectiveFreq_mul_unpertPeriod :
    effectiveFreq * unpertPeriod = 2 * Real.pi := by
  simp only [effectiveFreq, unpertPeriod]
  field_simp

/-- Oscillation amplitude $A(E) = \frac{1}{2}\sqrt{E^2 - 4\gamma}$ for a 1D singular
oscillator at energy $E$ with $E^2 \ge 4\gamma$. -/
def oscAmplitude (γ E : ℝ) : ℝ :=
  Real.sqrt (E ^ 2 - 4 * γ) / 2

/-- Squared coordinate trajectory $s(t) = \frac{E}{2} + A(E)\cos(2\sqrt{2}(t - t_0))$. -/
def explicitCoordSq (γ E t₀ t : ℝ) : ℝ :=
  E / 2 + oscAmplitude γ E * Real.cos (effectiveFreq * (t - t₀))

/-- Explicit 1D coordinate $q(t) = \sigma \sqrt{s(t)}$ for $\sigma \in \{+1, -1\}$. -/
def explicitCoord1D (γ E t₀ σ t : ℝ) : ℝ :=
  σ * Real.sqrt (explicitCoordSq γ E t₀ t)

/-- Explicit 1D momentum $p(t) = \dot{q}(t) =
-\frac{\sqrt{2} \sigma A(E) \sin(2\sqrt{2}(t - t_0))}{\sqrt{s(t)}}$. -/
def explicitMom1D (γ E t₀ σ t : ℝ) : ℝ :=
  -(Real.sqrt 2 * σ * oscAmplitude γ E * Real.sin (effectiveFreq * (t - t₀))) /
    Real.sqrt (explicitCoordSq γ E t₀ t)

/-- Explicit 2D classical trajectory $(X(t), Y(t), P_X(t), P_Y(t))$ of the unperturbed
($\kappa = 0$) TTW system in quadrant $(\sigma_1, \sigma_2)$. -/
def explicitSol (γ EX EY t₀X t₀Y σ₁ σ₂ t : ℝ) : PhaseSpace :=
  mkPhase (explicitCoord1D γ EX t₀X σ₁ t) (explicitCoord1D γ EY t₀Y σ₂ t)
    (explicitMom1D γ EX t₀X σ₁ t) (explicitMom1D γ EY t₀Y σ₂ t)

/-- Strictly positive lower bound on `explicitCoordSq` for $\gamma > 0$, $E > 0$, and
$E^2 \ge 4\gamma$. -/
lemma explicitCoordSq_pos {γ E : ℝ} (hγ : 0 < γ) (hEpos : 0 < E) (hE : 4 * γ ≤ E ^ 2) (t₀ t : ℝ) :
    0 < explicitCoordSq γ E t₀ t := by
  have hA_nonneg : 0 ≤ oscAmplitude γ E := by
    simp only [oscAmplitude]
    positivity
  have hA_sq : (2 * oscAmplitude γ E) ^ 2 = E ^ 2 - 4 * γ := by
    simp only [oscAmplitude]
    rw [mul_div_cancel₀ _ two_ne_zero, Real.sq_sqrt (by linarith)]
  have hlt : 2 * oscAmplitude γ E < E := by
    nlinarith
  have hcos : -1 ≤ Real.cos (effectiveFreq * (t - t₀)) := Real.neg_one_le_cos _
  simp only [explicitCoordSq]
  nlinarith

/-- Turning-point bounds $q_-^2 \le q(t)^2 \le q_+^2$ where $q_\pm^2 = \frac{E}{2} \pm A(E)$. -/
theorem explicitCoord1D_sq_mem_Icc {γ E : ℝ} (hγ : 0 < γ) (hEpos : 0 < E) (hE : 4 * γ ≤ E ^ 2)
    {σ : ℝ} (hσ : σ ^ 2 = 1) (t₀ t : ℝ) :
    explicitCoord1D γ E t₀ σ t ^ 2 ∈
      Set.Icc (E / 2 - oscAmplitude γ E) (E / 2 + oscAmplitude γ E) := by
  have hspos := explicitCoordSq_pos hγ hEpos hE t₀ t
  have hsq : explicitCoord1D γ E t₀ σ t ^ 2 = explicitCoordSq γ E t₀ t := by
    simp only [explicitCoord1D, mul_pow, hσ, one_mul, Real.sq_sqrt hspos.le]
  rw [hsq]
  have hA : 0 ≤ oscAmplitude γ E := by simp only [oscAmplitude]; positivity
  have hc1 : -1 ≤ Real.cos (effectiveFreq * (t - t₀)) := Real.neg_one_le_cos _
  have hc2 : Real.cos (effectiveFreq * (t - t₀)) ≤ 1 := Real.cos_le_one _
  simp only [explicitCoordSq, Set.mem_Icc]
  constructor <;> nlinarith

/-- Energy conservation $H_q(q(t), p(t)) = E$ along the explicit 1D solution. -/
theorem energy1D_explicitSol {γ E : ℝ} (hγ : 0 < γ) (hEpos : 0 < E) (hE : 4 * γ ≤ E ^ 2)
    {σ : ℝ} (hσ : σ ^ 2 = 1) (t₀ t : ℝ) :
    explicitMom1D γ E t₀ σ t ^ 2 / 2 + explicitCoord1D γ E t₀ σ t ^ 2 +
      γ / explicitCoord1D γ E t₀ σ t ^ 2 = E := by
  have hspos := explicitCoordSq_pos hγ hEpos hE t₀ t
  have hsqrt_ne : Real.sqrt (explicitCoordSq γ E t₀ t) ≠ 0 := (Real.sqrt_pos.2 hspos).ne'
  have hq2 : explicitCoord1D γ E t₀ σ t ^ 2 = explicitCoordSq γ E t₀ t := by
    simp only [explicitCoord1D, mul_pow, hσ, one_mul, Real.sq_sqrt hspos.le]
  have hp2 : explicitMom1D γ E t₀ σ t ^ 2 =
      2 * oscAmplitude γ E ^ 2 * Real.sin (effectiveFreq * (t - t₀)) ^ 2 /
        explicitCoordSq γ E t₀ t := by
    simp only [explicitMom1D, div_pow, mul_pow, neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt hspos.le, hσ]
    ring
  have hsubE : 0 ≤ E ^ 2 - 4 * γ := by linarith
  have hA2 : oscAmplitude γ E ^ 2 = (E ^ 2 - 4 * γ) / 4 := by
    rw [oscAmplitude, div_pow, Real.sq_sqrt hsubE]; ring
  rw [hq2, hp2]
  have hsne : explicitCoordSq γ E t₀ t ≠ 0 := hspos.ne'
  field_simp
  simp only [explicitCoordSq]
  have hsc : Real.sin (effectiveFreq * (t - t₀)) ^ 2 +
      Real.cos (effectiveFreq * (t - t₀)) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  linear_combination (oscAmplitude γ E ^ 2) * hsc + hA2

/-- Differential equations $\dot{q} = p$ and $\dot{p} = -2q + 2\gamma / q^3$ for the 1D
explicit solution. -/
lemma hasDerivAt_explicit1D {γ E : ℝ} (hγ : 0 < γ) (hEpos : 0 < E) (hE : 4 * γ ≤ E ^ 2)
    {σ : ℝ} (hσ : σ ^ 2 = 1) (t₀ t : ℝ) :
    HasDerivAt (explicitCoord1D γ E t₀ σ) (explicitMom1D γ E t₀ σ t) t ∧
      HasDerivAt (explicitMom1D γ E t₀ σ)
        (-2 * explicitCoord1D γ E t₀ σ t + 2 * γ / explicitCoord1D γ E t₀ σ t ^ 3) t := by
  have hspos := explicitCoordSq_pos hγ hEpos hE t₀ t
  have hsqrt_pos : 0 < Real.sqrt (explicitCoordSq γ E t₀ t) := Real.sqrt_pos.2 hspos
  have hsqrt_ne : Real.sqrt (explicitCoordSq γ E t₀ t) ≠ 0 := hsqrt_pos.ne'
  have hθ : HasDerivAt (fun τ ↦ effectiveFreq * (τ - t₀)) effectiveFreq t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul effectiveFreq
  have hs_deriv : HasDerivAt (explicitCoordSq γ E t₀)
      (-(oscAmplitude γ E * effectiveFreq * Real.sin (effectiveFreq * (t - t₀)))) t := by
    have hc := (Real.hasDerivAt_cos (effectiveFreq * (t - t₀))).comp t hθ
    refine ((hc.const_mul (oscAmplitude γ E)).const_add (E / 2)).congr_deriv ?_
    ring
  have hsqrt_deriv := (Real.hasDerivAt_sqrt hspos.ne').comp t hs_deriv
  have hq_deriv : HasDerivAt (explicitCoord1D γ E t₀ σ) (explicitMom1D γ E t₀ σ t) t := by
    refine (hsqrt_deriv.const_mul σ).congr_deriv ?_
    simp only [explicitMom1D, effectiveFreq]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
  refine ⟨hq_deriv, ?_⟩
  have hsin_deriv : HasDerivAt
      (fun τ ↦ -(Real.sqrt 2 * σ * oscAmplitude γ E * Real.sin (effectiveFreq * (τ - t₀))))
      (-(Real.sqrt 2 * σ * oscAmplitude γ E * effectiveFreq *
        Real.cos (effectiveFreq * (t - t₀)))) t := by
    have hs1 := (Real.hasDerivAt_sin (effectiveFreq * (t - t₀))).comp t hθ
    exact (hs1.const_mul (Real.sqrt 2 * σ * oscAmplitude γ E)).neg.congr_deriv (by ring)
  refine (hsin_deriv.div hsqrt_deriv hsqrt_ne).congr_deriv ?_
  have hq_ne : explicitCoord1D γ E t₀ σ t ≠ 0 := by
    simp only [explicitCoord1D]
    exact mul_ne_zero (by rintro rfl; norm_num at hσ) hsqrt_ne
  have hsub : 0 ≤ E ^ 2 - 4 * γ := by linarith
  have hA2 : oscAmplitude γ E ^ 2 = (E ^ 2 - 4 * γ) / 4 := by
    rw [oscAmplitude, div_pow, Real.sq_sqrt hsub]; ring
  have hrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq_s : Real.sqrt (explicitCoordSq γ E t₀ t) ^ 2 = explicitCoordSq γ E t₀ t :=
    Real.sq_sqrt hspos.le
  have hsq_s4 : Real.sqrt (explicitCoordSq γ E t₀ t) ^ 4 = explicitCoordSq γ E t₀ t ^ 2 := by
    linear_combination (Real.sqrt (explicitCoordSq γ E t₀ t) ^ 2 + explicitCoordSq γ E t₀ t) * hsq_s
  have hσ_ne : σ ≠ 0 := by rintro rfl; norm_num at hσ
  have hσ4 : σ ^ 4 = 1 := by linear_combination (σ ^ 2 + 1) * hσ
  have hsc : Real.sin (effectiveFreq * (t - t₀)) ^ 2 +
      Real.cos (effectiveFreq * (t - t₀)) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  simp only [explicitCoord1D, Function.comp_apply]
  field_simp [hσ_ne]
  rw [hsq_s4, hsq_s, hσ4]
  simp only [explicitCoordSq, effectiveFreq] at hsc ⊢
  linear_combination
    (2 * oscAmplitude γ E *
      (-(Real.cos (2 * Real.sqrt 2 * (t - t₀)) *
          (E / 2 + oscAmplitude γ E * Real.cos (2 * Real.sqrt 2 * (t - t₀))) * 2) -
        oscAmplitude γ E * Real.sin (2 * Real.sqrt 2 * (t - t₀)) ^ 2)) * hrt2 +
    (-4 * oscAmplitude γ E ^ 2) * hsc +
    (-4 : ℝ) * hA2

private def pairToEucl : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toLinearMap :=
    { toFun := fun p ↦ !₂[p.1, p.2]
      map_add' := fun p q ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun c p ↦ by ext i; fin_cases i <;> rfl }
  cont := by fun_prop

private lemma hasDerivAt_mkPhase {fX fY fPX fPY : ℝ → ℝ} {dX dY dPX dPY t : ℝ}
    (hX : HasDerivAt fX dX t) (hY : HasDerivAt fY dY t)
    (hPX : HasDerivAt fPX dPX t) (hPY : HasDerivAt fPY dPY t) :
    HasDerivAt (fun τ ↦ mkPhase (fX τ) (fY τ) (fPX τ) (fPY τ))
      (mkPhase dX dY dPX dPY) t :=
  (pairToEucl.hasFDerivAt.comp_hasDerivAt t (hX.prodMk hY)).prodMk
    (pairToEucl.hasFDerivAt.comp_hasDerivAt t (hPX.prodMk hPY))

/-- **Explicit periodic solutions for $\kappa = 0$**: for $\gamma > 0$, $E_X > 0$, $E_Y > 0$,
$E_X^2 \ge 4\gamma$, $E_Y^2 \ge 4\gamma$, and $\sigma_1^2 = \sigma_2^2 = 1$, `explicitSol` lies in
`quadrant σ₁ σ₂`, solves Hamilton's equations for `unpertHamiltonian γ`, conserves
$H_X = E_X$ and $H_Y = E_Y$, and is periodic with period $T_0 = \pi / \sqrt{2}$. -/
theorem explicitSol_is_periodic_hamiltonian_orbit {γ EX EY : ℝ} (hγ : 0 < γ)
    (hEXpos : 0 < EX) (hEYpos : 0 < EY)
    (hEX : 4 * γ ≤ EX ^ 2) (hEY : 4 * γ ≤ EY ^ 2)
    {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) (t₀X t₀Y : ℝ) :
    (∀ t, explicitSol γ EX EY t₀X t₀Y σ₁ σ₂ t ∈ quadrant σ₁ σ₂) ∧
      (∀ t, energyX γ (explicitSol γ EX EY t₀X t₀Y σ₁ σ₂ t) = EX) ∧
      (∀ t, energyY γ (explicitSol γ EX EY t₀X t₀Y σ₁ σ₂ t) = EY) ∧
      (∀ t, HasDerivAt (explicitSol γ EX EY t₀X t₀Y σ₁ σ₂)
        (symplecticForm.hamiltonianVectorField (unpertHamiltonian γ)
          (explicitSol γ EX EY t₀X t₀Y σ₁ σ₂ t)) t) ∧
      Function.Periodic (explicitSol γ EX EY t₀X t₀Y σ₁ σ₂) unpertPeriod := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hsX := explicitCoordSq_pos hγ hEXpos hEX t₀X t
    have hsY := explicitCoordSq_pos hγ hEYpos hEY t₀Y t
    simp only [mem_quadrant, explicitSol, posX_mkPhase, posY_mkPhase, explicitCoord1D]
    refine ⟨?_, ?_⟩
    · have : σ₁ * (σ₁ * Real.sqrt (explicitCoordSq γ EX t₀X t)) =
          σ₁ ^ 2 * Real.sqrt (explicitCoordSq γ EX t₀X t) := by ring
      rw [this, hσ₁, one_mul]
      exact Real.sqrt_pos.2 hsX
    · have : σ₂ * (σ₂ * Real.sqrt (explicitCoordSq γ EY t₀Y t)) =
          σ₂ ^ 2 * Real.sqrt (explicitCoordSq γ EY t₀Y t) := by ring
      rw [this, hσ₂, one_mul]
      exact Real.sqrt_pos.2 hsY
  · simpa [energyX, explicitSol] using energy1D_explicitSol hγ hEXpos hEX hσ₁ t₀X t
  · simpa [energyY, explicitSol] using energy1D_explicitSol hγ hEYpos hEY hσ₂ t₀Y t
  · have hbf : explicitSol γ EX EY t₀X t₀Y σ₁ σ₂ t ∈ barrierFreeDomain := by
      have hsX := explicitCoordSq_pos hγ hEXpos hEX t₀X t
      have hsY := explicitCoordSq_pos hγ hEYpos hEY t₀Y t
      simp only [mem_barrierFreeDomain, explicitSol, posX_mkPhase, posY_mkPhase, explicitCoord1D]
      exact ⟨mul_ne_zero (by rintro rfl; norm_num at hσ₁) (Real.sqrt_pos.2 hsX).ne',
        mul_ne_zero (by rintro rfl; norm_num at hσ₂) (Real.sqrt_pos.2 hsY).ne'⟩
    have hx := hasDerivAt_explicit1D hγ hEXpos hEX hσ₁ t₀X t
    have hy := hasDerivAt_explicit1D hγ hEYpos hEY hσ₂ t₀Y t
    have hvec := symplecticForm_hamiltonianVectorField_ttwHamiltonian γ 0 hbf
    unfold unpertHamiltonian
    rw [hvec]
    refine (hasDerivAt_mkPhase hx.1 hy.1 hx.2 hy.2).congr_deriv ?_
    simp [explicitSol]
  · simp only [explicitSol, explicitCoord1D, explicitMom1D, explicitCoordSq]
    have harg (t₀ : ℝ) : effectiveFreq * (t + unpertPeriod - t₀) =
        effectiveFreq * (t - t₀) + 2 * Real.pi := by
      have := effectiveFreq_mul_unpertPeriod
      linear_combination this
    simp [harg, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma hasDerivAt_explicitCoordSq (γ E t₀ t : ℝ) :
    HasDerivAt (explicitCoordSq γ E t₀)
      (-(oscAmplitude γ E * effectiveFreq * Real.sin (effectiveFreq * (t - t₀)))) t := by
  have hθ : HasDerivAt (fun τ ↦ effectiveFreq * (τ - t₀)) effectiveFreq t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul effectiveFreq
  have hc := (Real.hasDerivAt_cos (effectiveFreq * (t - t₀))).comp t hθ
  refine ((hc.const_mul (oscAmplitude γ E)).const_add (E / 2)).congr_deriv ?_
  ring

/-- Squared-coordinate differential equation $\dot{s}^2 = 8 E s - 8 s^2 - 8\gamma$ satisfied by
$s(t) = \frac{E}{2} + A(E)\cos(2\sqrt{2}(t - t_0))$ whenever $E^2 \ge 4\gamma$. -/
theorem explicitCoordSq_deriv_sq {γ E : ℝ} (hE : 4 * γ ≤ E ^ 2) (t₀ t : ℝ) :
    deriv (explicitCoordSq γ E t₀) t ^ 2 =
      8 * E * explicitCoordSq γ E t₀ t - 8 * explicitCoordSq γ E t₀ t ^ 2 - 8 * γ := by
  have hsub : 0 ≤ E ^ 2 - 4 * γ := by linarith
  have hA2 : oscAmplitude γ E ^ 2 = (E ^ 2 - 4 * γ) / 4 := by
    rw [oscAmplitude, div_pow, Real.sq_sqrt hsub]; ring
  have hω2 : effectiveFreq ^ 2 = 8 := by
    rw [effectiveFreq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hsc : Real.sin (effectiveFreq * (t - t₀)) ^ 2 +
      Real.cos (effectiveFreq * (t - t₀)) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  rw [(hasDerivAt_explicitCoordSq γ E t₀ t).deriv]
  simp only [explicitCoordSq]
  linear_combination
    (oscAmplitude γ E ^ 2 * Real.sin (effectiveFreq * (t - t₀)) ^ 2) * hω2 +
    (8 * oscAmplitude γ E ^ 2) * hsc +
    (8 : ℝ) * hA2

/-- Second-order linear ODE $\ddot{s} + 8 s = 4 E$ satisfied by
$s(t) = \frac{E}{2} + A(E)\cos(2\sqrt{2}(t - t_0))$ (Section 3). -/
theorem explicitCoordSq_second_deriv (γ E t₀ t : ℝ) :
    HasDerivAt (fun τ ↦ deriv (explicitCoordSq γ E t₀) τ)
      (-8 * explicitCoordSq γ E t₀ t + 4 * E) t := by
  have heq : (fun τ ↦ deriv (explicitCoordSq γ E t₀) τ) =
      fun τ ↦ -(oscAmplitude γ E * effectiveFreq * Real.sin (effectiveFreq * (τ - t₀))) :=
    funext fun τ ↦ (hasDerivAt_explicitCoordSq γ E t₀ τ).deriv
  rw [heq]
  have hθ : HasDerivAt (fun τ ↦ effectiveFreq * (τ - t₀)) effectiveFreq t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul effectiveFreq
  have hs := (Real.hasDerivAt_sin (effectiveFreq * (t - t₀))).comp t hθ
  refine ((hs.const_mul (oscAmplitude γ E * effectiveFreq)).neg).congr_deriv ?_
  have hω2 : effectiveFreq ^ 2 = 8 := by
    rw [effectiveFreq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  dsimp only [explicitCoordSq]
  linear_combination -(oscAmplitude γ E * Real.cos (effectiveFreq * (t - t₀))) * hω2

/-- Shifting the reference time $t_0 \mapsto t_0 + \pi / (2\sqrt{2})$ flips the sign of
the cosine term in `explicitCoordSq` (Section 3). -/
theorem explicitCoordSq_phase_shift (γ E t₀ t : ℝ) :
    explicitCoordSq γ E (t₀ + Real.pi / effectiveFreq) t =
      E / 2 - oscAmplitude γ E * Real.cos (effectiveFreq * (t - t₀)) := by
  have hω : effectiveFreq ≠ 0 := by simp only [effectiveFreq]; positivity
  have harg : effectiveFreq * (t - (t₀ + Real.pi / effectiveFreq)) =
      effectiveFreq * (t - t₀) - Real.pi := by
    field_simp [hω]; ring
  rw [explicitCoordSq, harg]
  simp only [sub_eq_add_neg, Real.cos_add, Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]
  ring

/-- At the threshold energy $E = 2\sqrt{\gamma}$ ($\gamma > 0$), the oscillation amplitude
vanishes and the explicit solution reduces to the constant equilibrium $q(t)^2 = \sqrt{\gamma}$,
$p(t) = 0$ (Section 3). -/
theorem explicitCoord1D_threshold_eq_sqrt {γ : ℝ} (hγ : 0 < γ) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (t₀ t : ℝ) :
    oscAmplitude γ (2 * Real.sqrt γ) = 0 ∧
      explicitCoordSq γ (2 * Real.sqrt γ) t₀ t = Real.sqrt γ ∧
      explicitCoord1D γ (2 * Real.sqrt γ) t₀ σ t ^ 2 = Real.sqrt γ ∧
      explicitMom1D γ (2 * Real.sqrt γ) t₀ σ t = 0 := by
  have hA : oscAmplitude γ (2 * Real.sqrt γ) = 0 := by
    have hsq : (2 * Real.sqrt γ) ^ 2 - 4 * γ = 0 := by
      rw [mul_pow, Real.sq_sqrt hγ.le]; ring
    simp [oscAmplitude, hsq]
  have hs : explicitCoordSq γ (2 * Real.sqrt γ) t₀ t = Real.sqrt γ := by
    simp [explicitCoordSq, hA]
  refine ⟨hA, hs, ?_, ?_⟩
  · simp [explicitCoord1D, mul_pow, hσ, hs, Real.sq_sqrt (Real.sqrt_nonneg γ)]
  · simp [explicitMom1D, hA]

/-- Along any 1D singular-oscillator Hamilton trajectory $(q, p)$ in $\{q \neq 0\}$, the
energy $E = \frac{1}{2} p(0)^2 + q(0)^2 + \gamma / q(0)^2$ is conserved, and $s(t) = q(t)^2$
satisfies $\dot{s}^2 = 8 E s - 8 s^2 - 8\gamma$ and $\ddot{s} + 8 s = 4 E$ (Section 3). -/
theorem coordSq_second_deriv_of_hamilton {γ : ℝ} {q p : ℝ → ℝ}
    (hq_ne : ∀ t, q t ≠ 0) (hq : ∀ t, HasDerivAt q (p t) t)
    (hp : ∀ t, HasDerivAt p (-2 * q t + 2 * γ / q t ^ 3) t) :
    let E := p 0 ^ 2 / 2 + q 0 ^ 2 + γ / q 0 ^ 2
    (∀ t, p t ^ 2 / 2 + q t ^ 2 + γ / q t ^ 2 = E) ∧
    (∀ t, HasDerivAt (fun τ ↦ q τ ^ 2) (2 * q t * p t) t) ∧
    (∀ t, HasDerivAt (fun τ ↦ 2 * q τ * p τ) (4 * E - 8 * q t ^ 2) t) ∧
    (∀ t, deriv (fun τ ↦ q τ ^ 2) t ^ 2 =
      8 * E * q t ^ 2 - 8 * (q t ^ 2) ^ 2 - 8 * γ) ∧
    (∀ t, HasDerivAt (fun τ ↦ deriv (fun u ↦ q u ^ 2) τ)
      (-8 * q t ^ 2 + 4 * E) t) := by
  let H : ℝ → ℝ := fun t ↦ p t ^ 2 / 2 + q t ^ 2 + γ / q t ^ 2
  have hH_deriv : ∀ t, HasDerivAt H 0 t := by
    intro t
    have hH_eq : H = fun τ ↦ p τ ^ 2 * (2 : ℝ)⁻¹ + q τ ^ 2 + γ * (q τ ^ 2)⁻¹ := by
      ext τ; simp [H, div_eq_mul_inv]
    rw [hH_eq]
    have h1 := ((hp t).pow 2).mul_const (2 : ℝ)⁻¹
    have h2 := (hq t).pow 2
    have h3 := ((hasDerivAt_inv_sq' (hq_ne t)).comp t (hq t)).const_mul γ
    refine ((h1.add h2).add h3).congr_deriv ?_
    have hqt : q t ≠ 0 := hq_ne t
    field_simp
    ring
  set E := H 0
  have hE_const : ∀ t, p t ^ 2 / 2 + q t ^ 2 + γ / q t ^ 2 = E := fun t ↦
    is_const_of_deriv_eq_zero (fun τ ↦ (hH_deriv τ).differentiableAt)
      (fun τ ↦ (hH_deriv τ).deriv) t 0
  have hs_deriv : ∀ t, HasDerivAt (fun τ ↦ q τ ^ 2) (2 * q t * p t) t := fun t ↦
    ((hq t).pow 2).congr_deriv (by ring)
  have hs'_deriv : ∀ t, HasDerivAt (fun τ ↦ 2 * q τ * p τ) (4 * E - 8 * q t ^ 2) t := fun t ↦ by
    refine (((hq t).const_mul (2 : ℝ)).mul (hp t)).congr_deriv ?_
    have hEt : p t ^ 2 / 2 + q t ^ 2 + γ / q t ^ 2 = E := hE_const t
    have hqt : q t ≠ 0 := hq_ne t
    have hmul : 2 * p t ^ 2 - 4 * q t ^ 2 + 4 * γ / q t ^ 2 = 4 * E - 8 * q t ^ 2 := by
      linear_combination 4 * hEt
    field_simp [hqt] at hmul ⊢
    linarith
  have hds_eq : (fun τ ↦ deriv (fun u ↦ q u ^ 2) τ) = fun τ ↦ 2 * q τ * p τ :=
    funext fun τ ↦ (hs_deriv τ).deriv
  refine ⟨hE_const, hs_deriv, hs'_deriv, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [(hs_deriv t).deriv]
    have hEt := hE_const t
    have hqt : q t ≠ 0 := hq_ne t
    calc (2 * q t * p t) ^ 2
        = 8 * (p t ^ 2 / 2 + q t ^ 2 + γ / q t ^ 2) * q t ^ 2 - 8 * (q t ^ 2) ^ 2 - 8 * γ := by
          field_simp [hqt]; ring
      _ = 8 * E * q t ^ 2 - 8 * (q t ^ 2) ^ 2 - 8 * γ := by rw [hEt]
  · rw [hds_eq]
    exact (hs'_deriv t).congr_deriv (by ring)

/-- For $\gamma > 0$, a constant curve $(q_0, p_0)$ with $q_0 \neq 0$ solves the 1D Hamilton
equations if and only if $p_0 = 0$ and $q_0^2 = \sqrt{\gamma}$ (at the threshold energy
$E = 2\sqrt{\gamma}$, Section 3). -/
theorem const_hamilton1D_eq_threshold {γ q₀ p₀ : ℝ} (hγ : 0 < γ) (hq₀ : q₀ ≠ 0) :
    (HasDerivAt (fun _ : ℝ ↦ q₀) p₀ 0 ∧
      HasDerivAt (fun _ : ℝ ↦ p₀) (-2 * q₀ + 2 * γ / q₀ ^ 3) 0) ↔
      p₀ = 0 ∧ q₀ ^ 2 = Real.sqrt γ := by
  constructor
  · rintro ⟨hq, hp⟩
    have hp0 : p₀ = 0 := hq.unique (hasDerivAt_const 0 q₀)
    have hrhs : -2 * q₀ + 2 * γ / q₀ ^ 3 = 0 := hp.unique (hasDerivAt_const 0 p₀)
    have hq4 : (q₀ ^ 2) ^ 2 = Real.sqrt γ ^ 2 := by
      rw [Real.sq_sqrt hγ.le]
      have h2 : -2 * q₀ ^ 4 + 2 * γ = 0 := by
        calc -2 * q₀ ^ 4 + 2 * γ = q₀ ^ 3 * (-2 * q₀ + 2 * γ / q₀ ^ 3) := by
              field_simp [hq₀]
          _ = 0 := by rw [hrhs, mul_zero]
      linarith
    exact ⟨hp0, (sq_eq_sq₀ (sq_nonneg q₀) (Real.sqrt_nonneg γ)).mp hq4⟩
  · rintro ⟨rfl, hq2⟩
    have hq4 : q₀ ^ 4 = γ := by
      linear_combination (q₀ ^ 2 + Real.sqrt γ) * hq2 + Real.sq_sqrt hγ.le
    have h0 : -2 * q₀ + 2 * γ / q₀ ^ 3 = 0 := by
      calc -2 * q₀ + 2 * γ / q₀ ^ 3 = (-2 * q₀ ^ 4 + 2 * γ) / q₀ ^ 3 := by
            field_simp [hq₀]
        _ = 0 := by rw [hq4]; ring
    rw [h0]
    exact ⟨hasDerivAt_const 0 q₀, hasDerivAt_const 0 0⟩

/-- Turning-point attainment for the explicit 1D solution: for $\gamma > 0$, $E > 0$,
$E^2 \ge 4\gamma$, and $\sigma^2 = 1$, the squared coordinate $q(t)^2$ attains its upper
turning point $q_+^2 = E / 2 + A(E)$ at $t = t_0$ and its lower turning point
$q_-^2 = E / 2 - A(E)$ at the half-period $t = t_0 + \pi / \omega_{\mathrm{eff}}$. -/
theorem explicitCoord1D_attains_turning_points {γ E : ℝ} (hγ : 0 < γ) (hEpos : 0 < E)
    (hE : 4 * γ ≤ E ^ 2) {σ : ℝ} (hσ : σ ^ 2 = 1) (t₀ : ℝ) :
    explicitCoord1D γ E t₀ σ t₀ ^ 2 = E / 2 + oscAmplitude γ E ∧
      explicitCoord1D γ E t₀ σ (t₀ + Real.pi / effectiveFreq) ^ 2 =
        E / 2 - oscAmplitude γ E := by
  have hs0 := explicitCoordSq_pos hγ hEpos hE t₀ t₀
  have hs1 := explicitCoordSq_pos hγ hEpos hE t₀ (t₀ + Real.pi / effectiveFreq)
  have hω_ne : effectiveFreq ≠ 0 := by simp only [effectiveFreq]; positivity
  have harg : effectiveFreq * (t₀ + Real.pi / effectiveFreq - t₀) = Real.pi := by
    field_simp [hω_ne]; ring
  constructor
  · simp only [explicitCoord1D, mul_pow, hσ, one_mul, Real.sq_sqrt hs0.le]
    simp only [explicitCoordSq, sub_self, mul_zero, Real.cos_zero, mul_one]
  · simp only [explicitCoord1D, mul_pow, hσ, one_mul, Real.sq_sqrt hs1.le]
    simp only [explicitCoordSq, harg, Real.cos_pi]
    ring

/-! ### Global uniqueness and isochronous periodicity of all $\kappa = 0$ orbits -/

private lemma exists_angle_of_sq_add_sq_eq {A u v : ℝ} (hA : 0 ≤ A)
    (huv : u ^ 2 + v ^ 2 = A ^ 2) :
    ∃ θ : ℝ, A * Real.cos θ = u ∧ A * Real.sin θ = v := by
  rcases eq_or_lt_of_le hA with rfl | hApos
  · have hu : u = 0 := by nlinarith
    have hv : v = 0 := by nlinarith
    exact ⟨0, by simp [hu], by simp [hv]⟩
  · have hAne : A ≠ 0 := hApos.ne'
    have hdiv_sq : (u / A) ^ 2 + (v / A) ^ 2 = 1 := by
      field_simp [hAne]
      exact huv
    have hu_le : -1 ≤ u / A ∧ u / A ≤ 1 := by
      have : (u / A) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (v / A)]
      exact abs_le.mp (sq_le_one_iff_abs_le_one _ |>.mp this)
    let φ := Real.arccos (u / A)
    have hcos : Real.cos φ = u / A := Real.cos_arccos hu_le.1 hu_le.2
    have hsin : Real.sin φ = |v / A| := by
      rw [Real.sin_arccos]
      have h1 : 1 - (u / A) ^ 2 = (v / A) ^ 2 := by linarith
      rw [h1, Real.sqrt_sq_eq_abs]
    by_cases hv : 0 ≤ v
    · refine ⟨φ, ?_, ?_⟩
      · rw [hcos]; field_simp [hAne]
      · rw [hsin, abs_of_nonneg (div_nonneg hv hApos.le)]; field_simp [hAne]
    · push Not at hv
      refine ⟨-φ, ?_, ?_⟩
      · rw [Real.cos_neg, hcos]; field_simp [hAne]
      · rw [Real.sin_neg, hsin, abs_of_neg (div_neg_of_neg_of_pos hv hApos)]
        field_simp [hAne]

private lemma harmonic_oscillator_uniqueness {w w' : ℝ → ℝ}
    (hw : ∀ t, HasDerivAt w (w' t) t) (hw' : ∀ t, HasDerivAt w' (-8 * w t) t)
    (h0 : w 0 = 0) (h0' : w' 0 = 0) :
    ∀ t, w t = 0 ∧ w' t = 0 := by
  let V : ℝ → ℝ := fun t ↦ 8 * w t ^ 2 + w' t ^ 2
  have hV_deriv : ∀ t, HasDerivAt V 0 t := by
    intro t
    have h1 := ((hw t).pow 2).const_mul (8 : ℝ)
    have h2 := (hw' t).pow 2
    refine (h1.add h2).congr_deriv ?_
    ring
  have hV_const : ∀ t, V t = V 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun τ ↦ (hV_deriv τ).differentiableAt)
      (fun τ ↦ (hV_deriv τ).deriv) t 0
  intro t
  have hVt : 8 * w t ^ 2 + w' t ^ 2 = 0 := by
    simpa [V, h0, h0'] using hV_const t
  exact ⟨by nlinarith [sq_nonneg (w t), sq_nonneg (w' t)],
    by nlinarith [sq_nonneg (w t), sq_nonneg (w' t)]⟩

private lemma coord1D_eq_explicit1D {γ : ℝ} (hγ : 0 < γ) {q p : ℝ → ℝ}
    (hq_ne : ∀ t, q t ≠ 0) (hq : ∀ t, HasDerivAt q (p t) t)
    (hp : ∀ t, HasDerivAt p (-2 * q t + 2 * γ / q t ^ 3) t) :
    ∃ E t₀ σ : ℝ,
      0 < E ∧ 4 * γ ≤ E ^ 2 ∧ σ ^ 2 = 1 ∧
      (∀ t, q t = explicitCoord1D γ E t₀ σ t) ∧
      (∀ t, p t = explicitMom1D γ E t₀ σ t) := by
  set E := p 0 ^ 2 / 2 + q 0 ^ 2 + γ / q 0 ^ 2
  obtain ⟨hE_const, hs_deriv, hs'_deriv, -, -⟩ :=
    coordSq_second_deriv_of_hamilton hq_ne hq hp
  have hE_ge : 2 * Real.sqrt γ ≤ E := by
    rw [← sub_nonneg]
    have hsub := energy1D_sub_two_mul_sqrt hγ.le (hq_ne 0) (p := p 0)
    change p 0 ^ 2 / 2 + q 0 ^ 2 + γ / q 0 ^ 2 - 2 * Real.sqrt γ ≥ 0
    rw [hsub]
    positivity
  have hEpos : 0 < E := lt_of_lt_of_le (by positivity) hE_ge
  have hE_sq : 4 * γ ≤ E ^ 2 := by
    have hrt : (2 * Real.sqrt γ) ^ 2 = 4 * γ := by
      rw [mul_pow, Real.sq_sqrt hγ.le]; norm_num
    nlinarith [Real.sqrt_nonneg γ]
  let σ : ℝ := if 0 < q 0 then 1 else -1
  have hσ : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσ_ne : σ ≠ 0 := by rintro h; rw [h] at hσ; norm_num at hσ
  have hσq0 : 0 < σ * q 0 := by
    dsimp only [σ]
    split_ifs with h
    · linarith
    · have : q 0 < 0 := lt_of_le_of_ne (not_lt.mp h) (hq_ne 0)
      nlinarith
  have hσq_pos : ∀ t, 0 < σ * q t := by
    intro t
    by_contra hle
    push Not at hle
    have hcont : Continuous (fun τ ↦ σ * q τ) :=
      continuous_const.mul (continuous_iff_continuousAt.mpr fun τ ↦ (hq τ).continuousAt)
    have hmem : (0 : ℝ) ∈ Set.Icc (σ * q t) (σ * q 0) := ⟨hle, hσq0.le⟩
    rcases intermediate_value_univ t 0 hcont hmem with ⟨τ, hτ⟩
    exact mul_ne_zero hσ_ne (hq_ne τ) hτ
  let u₀ : ℝ := q 0 ^ 2 - E / 2
  let v₀ : ℝ := q 0 * p 0 / Real.sqrt 2
  have hA_nonneg : 0 ≤ oscAmplitude γ E := by simp only [oscAmplitude]; positivity
  have hA_sq : oscAmplitude γ E ^ 2 = (E ^ 2 - 4 * γ) / 4 := by
    rw [oscAmplitude, div_pow, Real.sq_sqrt (by linarith)]; ring
  have huv : u₀ ^ 2 + v₀ ^ 2 = oscAmplitude γ E ^ 2 := by
    have hE0 : p 0 ^ 2 / 2 + q 0 ^ 2 + γ / q 0 ^ 2 = E := hE_const 0
    have hq0 : q 0 ≠ 0 := hq_ne 0
    have hrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [hA_sq]
    dsimp only [u₀, v₀]
    rw [div_pow, hrt2]
    have hmul : q 0 ^ 2 * p 0 ^ 2 / 2 = E * q 0 ^ 2 - q 0 ^ 4 - γ := by
      have h1 : q 0 ^ 2 * (p 0 ^ 2 / 2 + q 0 ^ 2 + γ / q 0 ^ 2) = q 0 ^ 2 * E :=
        congrArg (q 0 ^ 2 * ·) hE0
      field_simp [hq0] at h1 ⊢
      linarith
    linear_combination hmul
  rcases exists_angle_of_sq_add_sq_eq hA_nonneg huv with ⟨θ, hcosθ, hsinθ⟩
  let t₀ : ℝ := θ / effectiveFreq
  have hω_ne : effectiveFreq ≠ 0 := by simp only [effectiveFreq]; positivity
  have hωt₀ : effectiveFreq * t₀ = θ := mul_div_cancel₀ θ hω_ne
  let s : ℝ → ℝ := fun t ↦ q t ^ 2
  let s' : ℝ → ℝ := fun t ↦ 2 * q t * p t
  let s₀ : ℝ → ℝ := explicitCoordSq γ E t₀
  let s₀' : ℝ → ℝ := deriv (explicitCoordSq γ E t₀)
  have hs₀_deriv : ∀ t, HasDerivAt s₀ (s₀' t) t := fun t ↦ by
    have hd := hasDerivAt_explicitCoordSq γ E t₀ t
    exact hd.congr_deriv hd.deriv.symm
  have hs₀'_deriv : ∀ t, HasDerivAt s₀' (4 * E - 8 * s₀ t) t := fun t ↦
    (explicitCoordSq_second_deriv γ E t₀ t).congr_deriv (by ring)
  have hw0 : s 0 - s₀ 0 = 0 := by
    have harg0 : effectiveFreq * (0 - t₀) = -θ := by linear_combination -hωt₀
    dsimp only [s, s₀, explicitCoordSq]
    rw [harg0, Real.cos_neg, hcosθ]
    dsimp only [u₀]; ring
  have hw'0 : s' 0 - s₀' 0 = 0 := by
    have harg0 : effectiveFreq * (0 - t₀) = -θ := by linear_combination -hωt₀
    have hd0 : s₀' 0 = -(oscAmplitude γ E * effectiveFreq * Real.sin (effectiveFreq * (0 - t₀))) :=
      (hasDerivAt_explicitCoordSq γ E t₀ 0).deriv
    rw [hd0, harg0, Real.sin_neg]
    have hrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
    have hsin_eq : oscAmplitude γ E * effectiveFreq * Real.sin θ = 2 * q 0 * p 0 := by
      have : oscAmplitude γ E * effectiveFreq * Real.sin θ =
          effectiveFreq * (oscAmplitude γ E * Real.sin θ) := by ring
      rw [this, hsinθ]
      dsimp only [effectiveFreq, v₀]
      field_simp [hrt2_ne]
    dsimp only [s']; linarith
  have huniq := harmonic_oscillator_uniqueness
    (w := fun t ↦ s t - s₀ t) (w' := fun t ↦ s' t - s₀' t)
    (fun t ↦ (hs_deriv t).sub (hs₀_deriv t))
    (fun t ↦ ((hs'_deriv t).sub (hs₀'_deriv t)).congr_deriv (by ring))
    hw0 hw'0
  have hq_eq : ∀ t, q t = explicitCoord1D γ E t₀ σ t := fun t ↦ by
    have hst : q t ^ 2 = explicitCoordSq γ E t₀ t := sub_eq_zero.mp (huniq t).1
    have hsq : (σ * q t) ^ 2 = explicitCoordSq γ E t₀ t := by
      rw [mul_pow, hσ, one_mul, hst]
    have hrt : σ * q t = Real.sqrt (explicitCoordSq γ E t₀ t) := by
      rw [← hsq, Real.sqrt_sq (hσq_pos t).le]
    calc q t = σ ^ 2 * q t := by rw [hσ, one_mul]
      _ = σ * (σ * q t) := by ring
      _ = σ * Real.sqrt (explicitCoordSq γ E t₀ t) := by rw [hrt]
  have hp_eq : ∀ t, p t = explicitMom1D γ E t₀ σ t := fun t ↦ by
    have hs't : 2 * q t * p t = s₀' t := sub_eq_zero.mp (huniq t).2
    have hdt : s₀' t = -(oscAmplitude γ E * effectiveFreq * Real.sin (effectiveFreq * (t - t₀))) :=
      (hasDerivAt_explicitCoordSq γ E t₀ t).deriv
    have hspos := explicitCoordSq_pos hγ hEpos hE_sq t₀ t
    have hsqrt_ne : Real.sqrt (explicitCoordSq γ E t₀ t) ≠ 0 := (Real.sqrt_pos.2 hspos).ne'
    rw [hq_eq t, hdt] at hs't
    dsimp only [explicitCoord1D, explicitMom1D, effectiveFreq] at hs't ⊢
    rw [eq_div_iff hsqrt_ne]
    have hmul : σ * (2 * (σ * Real.sqrt (explicitCoordSq γ E t₀ t)) * p t) =
        σ * -(oscAmplitude γ E * (2 * Real.sqrt 2) * Real.sin (2 * Real.sqrt 2 * (t - t₀))) :=
      congrArg (σ * ·) hs't
    have hcancel : 2 * Real.sqrt (explicitCoordSq γ E t₀ t) * p t =
        -(2 * Real.sqrt 2 * σ * oscAmplitude γ E * Real.sin (2 * Real.sqrt 2 * (t - t₀))) := by
      linear_combination hmul - (2 * Real.sqrt (explicitCoordSq γ E t₀ t) * p t) * hσ
    linarith
  exact ⟨E, t₀, σ, hEpos, hE_sq, hσ, hq_eq, hp_eq⟩

/-- **Global uniqueness and isochronous periodicity of all $\kappa = 0$ trajectories**: for
$\gamma > 0$, every global solution $z : \mathbb{R} \to \text{PhaseSpace}$ in
`barrierFreeDomain` of Hamilton's equations for `unpertHamiltonian γ` coincides with
`explicitSol` for suitable energies $E_X, E_Y > 0$ ($E_X^2, E_Y^2 \ge 4\gamma$), phases
$t_{0X}, t_{0Y}$, and quadrant signs $\sigma_1, \sigma_2 \in \{\pm 1\}$, and is therefore
periodic with the energy-independent period $T_0 = \pi / \sqrt{2}$. -/
theorem hamiltonian_orbit_eq_explicitSol_and_periodic {γ : ℝ} (hγ : 0 < γ)
    {z : ℝ → PhaseSpace} (hbf : ∀ t, z t ∈ barrierFreeDomain)
    (hode : ∀ t, HasDerivAt z
      (symplecticForm.hamiltonianVectorField (unpertHamiltonian γ) (z t)) t) :
    ∃ (EX EY t₀X t₀Y σ₁ σ₂ : ℝ),
      0 < EX ∧ 0 < EY ∧ 4 * γ ≤ EX ^ 2 ∧ 4 * γ ≤ EY ^ 2 ∧
      σ₁ ^ 2 = 1 ∧ σ₂ ^ 2 = 1 ∧
      (∀ t, z t = explicitSol γ EX EY t₀X t₀Y σ₁ σ₂ t) ∧
      Function.Periodic z unpertPeriod := by
  have hvec : ∀ t, symplecticForm.hamiltonianVectorField (unpertHamiltonian γ) (z t) =
      mkPhase (momX (z t)) (momY (z t))
        (-2 * posX (z t) + 2 * γ / posX (z t) ^ 3)
        (-2 * posY (z t) + 2 * γ / posY (z t) ^ 3) := by
    intro t
    have h := symplecticForm_hamiltonianVectorField_ttwHamiltonian γ 0 (hbf t)
    unfold unpertHamiltonian
    simpa using h
  have hX_deriv : ∀ t, HasDerivAt (fun τ ↦ posX (z τ)) (momX (z t)) t := fun t ↦ by
    refine (projPosX'.hasFDerivAt.comp_hasDerivAt t (hode t)).congr_deriv ?_
    rw [hvec t]; simp [projPosX', mkPhase_def]
  have hY_deriv : ∀ t, HasDerivAt (fun τ ↦ posY (z τ)) (momY (z t)) t := fun t ↦ by
    refine (projPosY'.hasFDerivAt.comp_hasDerivAt t (hode t)).congr_deriv ?_
    rw [hvec t]; simp [projPosY', mkPhase_def]
  have hPX_deriv : ∀ t, HasDerivAt (fun τ ↦ momX (z τ))
      (-2 * posX (z t) + 2 * γ / posX (z t) ^ 3) t := fun t ↦ by
    refine (projMomX'.hasFDerivAt.comp_hasDerivAt t (hode t)).congr_deriv ?_
    rw [hvec t]; simp [projMomX', mkPhase_def]
  have hPY_deriv : ∀ t, HasDerivAt (fun τ ↦ momY (z τ))
      (-2 * posY (z t) + 2 * γ / posY (z t) ^ 3) t := fun t ↦ by
    refine (projMomY'.hasFDerivAt.comp_hasDerivAt t (hode t)).congr_deriv ?_
    rw [hvec t]; simp [projMomY', mkPhase_def]
  rcases coord1D_eq_explicit1D hγ (fun t ↦ (hbf t).1) hX_deriv hPX_deriv with
    ⟨EX, t₀X, σ₁, hEXpos, hEX, hσ₁, hX_eq, hPX_eq⟩
  rcases coord1D_eq_explicit1D hγ (fun t ↦ (hbf t).2) hY_deriv hPY_deriv with
    ⟨EY, t₀Y, σ₂, hEYpos, hEY, hσ₂, hY_eq, hPY_eq⟩
  have hz_eq : ∀ t, z t = explicitSol γ EX EY t₀X t₀Y σ₁ σ₂ t := fun t ↦ by
    apply phaseSpace_ext
    · simpa [explicitSol] using hX_eq t
    · simpa [explicitSol] using hY_eq t
    · simpa [explicitSol] using hPX_eq t
    · simpa [explicitSol] using hPY_eq t
  have hper : Function.Periodic z unpertPeriod := by
    have hex := (explicitSol_is_periodic_hamiltonian_orbit hγ hEXpos hEYpos hEX hEY
      hσ₁ hσ₂ t₀X t₀Y).2.2.2.2
    intro t
    rw [hz_eq (t + unpertPeriod), hz_eq t]
    exact hex t
  exact ⟨EX, EY, t₀X, t₀Y, σ₁, σ₂, hEXpos, hEYpos, hEX, hEY, hσ₁, hσ₂, hz_eq, hper⟩

end Papers.arxiv_2606_22322
