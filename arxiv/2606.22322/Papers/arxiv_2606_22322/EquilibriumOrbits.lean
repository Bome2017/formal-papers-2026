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

public import Papers.arxiv_2606_22322.DiagonalAndCritical
public import Papers.arxiv_2606_22322.LyapunovCenter
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Equilibria, Normal Frequencies, and Lyapunov-Center Periodic Families (Appendix C)

This module formalizes Appendix C of Escobar Ruiz, Gómez Quintanar, Jiménez-Lara, and Llibre
(`arXiv:2606.22322v2`), characterizing the stationary points of the quartically deformed $k = 1$
TTW potential for $\gamma > 0$ and the small-amplitude Lyapunov-center periodic orbit families
emanating from them:

1. **Equilibria in invariant quadrants**:
   In each quadrant $(\sigma_1, \sigma_2) \in \{\pm 1\}^2$, equilibria of $\mathcal{H}$ have
   $P_{X,e} = P_{Y,e} = 0$ and $X_e^2 = Y_e^2 = z_e > 0$ solving
   $\kappa z_e^3 + z_e^2 - \gamma = 0$, with energy $E_e = 2 z_e + 2\gamma / z_e + \kappa z_e^2$.
2. **Hessian $D^2 V(X_e, Y_e)$ and normal frequencies**:
   With $\chi = \sigma_1 \sigma_2 \in \{\pm 1\}$,
   $$D^2 V(X_e, Y_e) = \begin{pmatrix} 8 + 8\kappa z_e & 4\kappa \chi z_e \\
     4\kappa \chi z_e & 8 + 8\kappa z_e \end{pmatrix},$$
   with squared normal frequencies $\Omega_+^2 = 8 + 12\kappa z_e$ along
   $e_+ = \frac{1}{\sqrt{2}}(1, \chi)$ and $\Omega_-^2 = 8 + 4\kappa z_e$ along
   $e_- = \frac{1}{\sqrt{2}}(1, -\chi)$, classifying elliptic ($\kappa z_e > -2/3$) and
   saddle-center ($-2 < \kappa z_e < -2/3$) equilibria.
3. **Lyapunov-center periodic orbit families**:
   Via time-reversible shooting and the Implicit Function Theorem on the Hamiltonian flow, we
   construct the small-amplitude periodic families tangent to $e_+$ and $e_-$ with turning points
   $(X(0;\rho), Y(0;\rho)) = (\sigma_1\sqrt{z_e} + \rho/\sqrt{2} + O(\rho^2),\,
   \sigma_2\sqrt{z_e} \pm \chi\rho/\sqrt{2} + O(\rho^2))$, periods
   $T_\pm(\rho) = 2\pi/\Omega_\pm + O(\rho^2)$, energies $H(\rho) = E_e + O(\rho^2)$, and the
   Poincaré-section representation $(u(0;\rho), v(0;\rho), P_u(0;\rho), P_v(0;\rho)) =
   (\sqrt{2 z_e} + O(\rho^2), 0, 0, \Omega_-\rho + O(\rho^2))$ on $v = 0, P_v > 0$.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_22322.IsEquilibriumRadius`, `Papers.arxiv_2606_22322.eqPoint`,
  `Papers.arxiv_2606_22322.equilibriumEnergy`,
  `Papers.arxiv_2606_22322.hamiltonianVectorField_eq_zero_iff`: equilibrium points and exact
  stationary-point characterization in `barrierFreeDomain`.
* `Papers.arxiv_2606_22322.potentialHessianMatrix`,
  `Papers.arxiv_2606_22322.normalFreqSqPlus`, `Papers.arxiv_2606_22322.normalFreqSqMinus`,
  `Papers.arxiv_2606_22322.potentialHessianMatrix_eigen`,
  `Papers.arxiv_2606_22322.equilibrium_stability_classification`: Hessian matrix $D^2 V$,
  normal frequencies $\Omega_\pm^2$, orthonormal eigenmodes $e_\pm$, and elliptic / saddle-center
  stability criteria.
* `Papers.arxiv_2606_22322.exists_lyapunov_plus_family`,
  `Papers.arxiv_2606_22322.exists_lyapunov_minus_family`: small-amplitude Lyapunov-center
  periodic orbit families along $e_+$ and $e_-$.
* `Papers.arxiv_2606_22322.exists_lyapunov_families_elliptic_example`,
  `Papers.arxiv_2606_22322.exists_lyapunov_minus_saddleCenter_example`: joint non-vacuity
  witnesses in both elliptic and saddle-center regimes.

## Source correspondence

* Equilibria, Hessian, normal frequencies, and Lyapunov-center families:
  `main_JBC_.tex`, Appendix C (lines 1713–2007).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_22322

open TauCeti ContinuousLinearMap Filter Topology
open scoped InnerProductSpace

/-! ### 1. Equilibrium points and equilibrium energy -/

/-- Effective potential $V(X, Y) = X^2 + Y^2 + \gamma/X^2 + \gamma/Y^2 + \kappa X^2 Y^2$ in
Cartesian coordinates. -/
def potential (γ κ X Y : ℝ) : ℝ :=
  X ^ 2 + Y ^ 2 + γ / X ^ 2 + γ / Y ^ 2 + κ * X ^ 2 * Y ^ 2

lemma potential_def (γ κ X Y : ℝ) :
    potential γ κ X Y = X ^ 2 + Y ^ 2 + γ / X ^ 2 + γ / Y ^ 2 + κ * X ^ 2 * Y ^ 2 := rfl

lemma ttwHamiltonian_eq_kinetic_add_potential (γ κ : ℝ) (z : PhaseSpace) :
    ttwHamiltonian γ κ z = (momX z ^ 2 + momY z ^ 2) / 2 + potential γ κ (posX z) (posY z) := by
  simp only [ttwHamiltonian_def, potential_def]; ring

/-- Equilibrium radius condition $\kappa z_e^3 + z_e^2 - \gamma = 0$ with $z_e > 0$. -/
def IsEquilibriumRadius (γ κ ze : ℝ) : Prop :=
  0 < ze ∧ κ * ze ^ 3 + ze ^ 2 - γ = 0

/-- Equilibrium phase-space point $(\sigma_1\sqrt{z_e}, \sigma_2\sqrt{z_e}, 0, 0)$. -/
def eqPoint (σ₁ σ₂ ze : ℝ) : PhaseSpace :=
  mkPhase (σ₁ * Real.sqrt ze) (σ₂ * Real.sqrt ze) 0 0

/-- Equilibrium energy $E_e = 2 z_e + 2\gamma / z_e + \kappa z_e^2$. -/
def equilibriumEnergy (γ κ ze : ℝ) : ℝ :=
  2 * ze + 2 * γ / ze + κ * ze ^ 2

lemma eqPoint_mem_quadrant {σ₁ σ₂ ze : ℝ} (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1)
    (hze : 0 < ze) : eqPoint σ₁ σ₂ ze ∈ quadrant σ₁ σ₂ := by
  simp only [mem_quadrant, eqPoint, posX_mkPhase, posY_mkPhase]
  refine ⟨?_, ?_⟩
  · have : σ₁ * (σ₁ * Real.sqrt ze) = σ₁ ^ 2 * Real.sqrt ze := by ring
    rw [this, hσ₁, one_mul]; exact Real.sqrt_pos.2 hze
  · have : σ₂ * (σ₂ * Real.sqrt ze) = σ₂ ^ 2 * Real.sqrt ze := by ring
    rw [this, hσ₂, one_mul]; exact Real.sqrt_pos.2 hze

lemma ttwHamiltonian_eqPoint {γ κ σ₁ σ₂ ze : ℝ} (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1)
    (hze : 0 < ze) :
    ttwHamiltonian γ κ (eqPoint σ₁ σ₂ ze) = equilibriumEnergy γ κ ze := by
  have hsq : Real.sqrt ze ^ 2 = ze := Real.sq_sqrt hze.le
  simp only [ttwHamiltonian_def, equilibriumEnergy, eqPoint, posX_mkPhase, posY_mkPhase,
    momX_mkPhase, momY_mkPhase, mul_pow, hσ₁, hσ₂, hsq]
  ring

/-- `eqPoint σ₁ σ₂ ze` is an exact equilibrium of `ttwHamiltonian γ κ` whenever
`IsEquilibriumRadius γ κ ze` and $\sigma_1^2 = \sigma_2^2 = 1$. -/
theorem hamiltonianVectorField_eqPoint_eq_zero {γ κ σ₁ σ₂ ze : ℝ}
    (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) (heq : IsEquilibriumRadius γ κ ze) :
    symplecticForm.hamiltonianVectorField (ttwHamiltonian γ κ) (eqPoint σ₁ σ₂ ze) = 0 := by
  have hmem := eqPoint_mem_quadrant hσ₁ hσ₂ heq.1
  rw [symplecticForm_hamiltonianVectorField_ttwHamiltonian γ κ
    (quadrant_subset_barrierFreeDomain hmem)]
  have hsq : Real.sqrt ze ^ 2 = ze := Real.sq_sqrt heq.1.le
  have hX_ne : σ₁ * Real.sqrt ze ≠ 0 := by
    simpa [eqPoint] using (quadrant_subset_barrierFreeDomain hmem).1
  have hY_ne : σ₂ * Real.sqrt ze ≠ 0 := by
    simpa [eqPoint] using (quadrant_subset_barrierFreeDomain hmem).2
  apply phaseSpace_ext <;>
    simp only [eqPoint, posX_mkPhase, posY_mkPhase, momX_mkPhase, momY_mkPhase,
      posX_zero, posY_zero, momX_zero, momY_zero]
  · field_simp [hX_ne]; refine div_eq_zero_iff.mpr (Or.inl ?_)
    calc
      2 * (-(σ₁ ^ 4 * Real.sqrt ze ^ 4) + γ - σ₁ ^ 4 * Real.sqrt ze ^ 6 * κ * σ₂ ^ 2) =
        -2 * (κ * (σ₁ ^ 2) ^ 2 * σ₂ ^ 2 * (Real.sqrt ze ^ 2) ^ 3 +
          (σ₁ ^ 2) ^ 2 * (Real.sqrt ze ^ 2) ^ 2 - γ) := by ring
      _ = -2 * (κ * ze ^ 3 + ze ^ 2 - γ) := by rw [hσ₁, hσ₂, hsq]; ring
      _ = 0 := by rw [heq.2]; ring
  · field_simp [hY_ne]; refine div_eq_zero_iff.mpr (Or.inl ?_)
    calc
      2 * (-(σ₂ ^ 4 * Real.sqrt ze ^ 4) + γ - σ₂ ^ 4 * Real.sqrt ze ^ 6 * κ * σ₁ ^ 2) =
        -2 * (κ * σ₁ ^ 2 * (σ₂ ^ 2) ^ 2 * (Real.sqrt ze ^ 2) ^ 3 +
          (σ₂ ^ 2) ^ 2 * (Real.sqrt ze ^ 2) ^ 2 - γ) := by ring
      _ = -2 * (κ * ze ^ 3 + ze ^ 2 - γ) := by rw [hσ₁, hσ₂, hsq]; ring
      _ = 0 := by rw [heq.2]; ring

/-- Equilibria in `barrierFreeDomain` for $\gamma > 0$ are precisely the points
`eqPoint σ₁ σ₂ ze` with $\sigma_1^2 = \sigma_2^2 = 1$ and `IsEquilibriumRadius γ κ ze`. -/
theorem hamiltonianVectorField_eq_zero_iff {γ κ : ℝ} (hγ : 0 < γ) {z : PhaseSpace}
    (hz : z ∈ barrierFreeDomain) :
    symplecticForm.hamiltonianVectorField (ttwHamiltonian γ κ) z = 0 ↔
      ∃ σ₁ σ₂ ze : ℝ, σ₁ ^ 2 = 1 ∧ σ₂ ^ 2 = 1 ∧ IsEquilibriumRadius γ κ ze ∧
        z = eqPoint σ₁ σ₂ ze := by
  constructor
  · intro h0
    rw [symplecticForm_hamiltonianVectorField_ttwHamiltonian γ κ hz] at h0
    have hPX : momX z = 0 := by simpa using congrArg posX h0
    have hPY : momY z = 0 := by simpa using congrArg posY h0
    have hFX : -2 * posX z + 2 * γ / posX z ^ 3 - 2 * κ * posX z * posY z ^ 2 = 0 := by
      simpa using congrArg momX h0
    have hFY : -2 * posY z + 2 * γ / posY z ^ 3 - 2 * κ * posX z ^ 2 * posY z = 0 := by
      simpa using congrArg momY h0
    set a := posX z ^ 2; set b := posY z ^ 2
    have ha : 0 < a := sq_pos_of_ne_zero hz.1; have hb : 0 < b := sq_pos_of_ne_zero hz.2
    have eq1 : 1 - γ / a ^ 2 + κ * b = 0 := by
      have hFX' := hFX; field_simp [hz.1] at hFX'
      have hdiv : (-2 * posX z) * (1 - γ / a ^ 2 + κ * b) = 0 := by
        dsimp [a, b]; field_simp [hz.1]; linarith
      exact (mul_eq_zero.mp hdiv).resolve_left (mul_ne_zero (by norm_num) hz.1)
    have eq2 : 1 - γ / b ^ 2 + κ * a = 0 := by
      have hFY' := hFY; field_simp [hz.2] at hFY'
      have hdiv : (-2 * posY z) * (1 - γ / b ^ 2 + κ * a) = 0 := by
        dsimp [a, b]; field_simp [hz.2]; linarith
      exact (mul_eq_zero.mp hdiv).resolve_left (mul_ne_zero (by norm_num) hz.2)
    have hab : a = b := by
      by_contra hne
      have hdiff : (a - b) * (κ - γ * (a + b) / (a ^ 2 * b ^ 2)) = 0 := by
        have hsub : (1 - γ / b ^ 2 + κ * a) - (1 - γ / a ^ 2 + κ * b) = 0 := by linarith
        field_simp [ha.ne', hb.ne'] at hsub ⊢; linear_combination hsub
      have hκ : κ = γ * (a + b) / (a ^ 2 * b ^ 2) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne))
      rw [hκ] at eq1
      have hpos_contr : a ^ 2 * b + γ * a = 0 := by field_simp [ha.ne', hb.ne'] at eq1; linarith
      nlinarith
    refine ⟨if 0 < posX z then 1 else -1, if 0 < posY z then 1 else -1, a,
      by split_ifs <;> norm_num, by split_ifs <;> norm_num, ⟨ha, ?_⟩, ?_⟩
    · have eq1' := eq1; rw [← hab] at eq1'; field_simp [ha.ne'] at eq1'; linarith
    · apply phaseSpace_ext
      · simp only [eqPoint, posX_mkPhase, a, Real.sqrt_sq_eq_abs]
        split_ifs with hp
        · rw [one_mul, abs_of_pos hp]
        · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hz.1)]; ring
      · simp only [eqPoint, posY_mkPhase, a, hab, b, Real.sqrt_sq_eq_abs]
        split_ifs with hp
        · rw [one_mul, abs_of_pos hp]
        · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hz.2)]; ring
      · simpa [eqPoint] using hPX
      · simpa [eqPoint] using hPY
  · rintro ⟨σ₁, σ₂, ze, hσ₁, hσ₂, heq, rfl⟩
    exact hamiltonianVectorField_eqPoint_eq_zero hσ₁ hσ₂ heq

/-- Diagonal rotated coordinates $(u_e, v_e, P_{u,e}, P_{v,e})$ of `eqPoint σ₁ σ₂ ze`,
reducing to $(\sqrt{2 z_e}, 0, 0, 0)$ in the first quadrant $\sigma_1 = \sigma_2 = 1$. -/
theorem diagRotation_eqPoint (σ₁ σ₂ ze : ℝ) :
    diagRotation (eqPoint σ₁ σ₂ ze) =
      mkPhase ((σ₁ + σ₂) / Real.sqrt 2 * Real.sqrt ze)
        ((σ₁ - σ₂) / Real.sqrt 2 * Real.sqrt ze) 0 0 := by
  apply phaseSpace_ext <;>
    simp only [posX_diagRotation, posY_diagRotation, momX_diagRotation, momY_diagRotation,
      eqPoint, posX_mkPhase, posY_mkPhase, momX_mkPhase, momY_mkPhase] <;>
    ring

/-- First-quadrant ($\sigma_1 = \sigma_2 = 1$) equilibrium in diagonal coordinates is
$(\sqrt{2 z_e}, 0, 0, 0)$. -/
theorem diagRotation_eqPoint_first_quadrant (ze : ℝ) :
    diagRotation (eqPoint 1 1 ze) = mkPhase (Real.sqrt (2 * ze)) 0 0 0 := by
  rw [diagRotation_eqPoint]
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply phaseSpace_ext <;>
    simp only [posX_mkPhase, posY_mkPhase, momX_mkPhase, momY_mkPhase]
  · rw [Real.sqrt_mul (by norm_num)]
    field_simp [h2]; rw [hsq]; ring
  · ring

/-! ### 2. Hessian matrix $D^2 V(X_e, Y_e)$ and normal frequencies -/

/-- Exact $2 \times 2$ Hessian matrix
$$D^2 V(X_e, Y_e) = \begin{pmatrix} 8 + 8\kappa z_e & 4\kappa \chi z_e \\
  4\kappa \chi z_e & 8 + 8\kappa z_e \end{pmatrix}$$
at an equilibrium $(X_e, Y_e) = (\sigma_1\sqrt{z_e}, \sigma_2\sqrt{z_e})$ with
$\chi = \sigma_1 \sigma_2$. -/
def potentialHessianMatrix (κ χ ze : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![8 + 8 * κ * ze, 4 * κ * χ * ze], ![4 * κ * χ * ze, 8 + 8 * κ * ze]]
/-- Squared normal frequency $\Omega_+^2 = 8 + 12\kappa z_e$ along $e_+$. -/
def normalFreqSqPlus (κ ze : ℝ) : ℝ := 8 + 12 * κ * ze
/-- Squared normal frequency $\Omega_-^2 = 8 + 4\kappa z_e$ along $e_-$. -/
def normalFreqSqMinus (κ ze : ℝ) : ℝ := 8 + 4 * κ * ze
/-- Normalized configuration-space eigenvector $e_+ = \frac{1}{\sqrt{2}}(1, \chi)$. -/
def normalModeVecPlus (χ : ℝ) : Fin 2 → ℝ := ![1 / Real.sqrt 2, χ / Real.sqrt 2]
/-- Normalized configuration-space eigenvector $e_- = \frac{1}{\sqrt{2}}(1, -\chi)$. -/
def normalModeVecMinus (χ : ℝ) : Fin 2 → ℝ := ![1 / Real.sqrt 2, -χ / Real.sqrt 2]

/-- Second partial derivatives of `potential` coincide with `potentialHessianMatrix` at every
equilibrium $(X_e, Y_e) = (\sigma_1\sqrt{z_e}, \sigma_2\sqrt{z_e})$. -/
theorem potential_hessian_entries_at_eq {γ κ σ₁ σ₂ ze : ℝ}
    (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) (heq : IsEquilibriumRadius γ κ ze) :
    let Xe := σ₁ * Real.sqrt ze
    let Ye := σ₂ * Real.sqrt ze
    let χ := σ₁ * σ₂
    (2 + 6 * γ / Xe ^ 4 + 2 * κ * Ye ^ 2 = potentialHessianMatrix κ χ ze 0 0) ∧
    (4 * κ * Xe * Ye = potentialHessianMatrix κ χ ze 0 1) ∧
    (4 * κ * Xe * Ye = potentialHessianMatrix κ χ ze 1 0) ∧
    (2 + 6 * γ / Ye ^ 4 + 2 * κ * Xe ^ 2 = potentialHessianMatrix κ χ ze 1 1) := by
  intro Xe Ye χ
  have hsq : Real.sqrt ze ^ 2 = ze := Real.sq_sqrt heq.1.le
  have hze_ne : ze ≠ 0 := heq.1.ne'
  have hXe2 : Xe ^ 2 = ze := by dsimp [Xe]; rw [mul_pow, hσ₁, one_mul, hsq]
  have hYe2 : Ye ^ 2 = ze := by dsimp [Ye]; rw [mul_pow, hσ₂, one_mul, hsq]
  have hXe4 : Xe ^ 4 = ze ^ 2 := by linear_combination (Xe ^ 2 + ze) * hXe2
  have hYe4 : Ye ^ 4 = ze ^ 2 := by linear_combination (Ye ^ 2 + ze) * hYe2
  have hγ_eq : γ = κ * ze ^ 3 + ze ^ 2 := by linarith [heq.2]
  simp only [potentialHessianMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hXe4, hYe2, hγ_eq]; field_simp [hze_ne]; ring
  · dsimp [Xe, Ye, χ]; linear_combination 4 * κ * σ₁ * σ₂ * hsq
  · dsimp [Xe, Ye, χ]; linear_combination 4 * κ * σ₁ * σ₂ * hsq
  · rw [hYe4, hXe2, hγ_eq]; field_simp [hze_ne]; ring

/-- Eigenvalue and orthonormality identities for $(e_+, \Omega_+^2)$ and $(e_-, \Omega_-^2)$
when $\chi^2 = 1$. -/
theorem potentialHessianMatrix_eigen {κ χ ze : ℝ} (hχ : χ ^ 2 = 1) :
    (potentialHessianMatrix κ χ ze).mulVec (normalModeVecPlus χ) =
      normalFreqSqPlus κ ze • normalModeVecPlus χ ∧
    (potentialHessianMatrix κ χ ze).mulVec (normalModeVecMinus χ) =
      normalFreqSqMinus κ ze • normalModeVecMinus χ ∧
    dotProduct (normalModeVecPlus χ) (normalModeVecPlus χ) = 1 ∧
    dotProduct (normalModeVecMinus χ) (normalModeVecMinus χ) = 1 ∧
    dotProduct (normalModeVecPlus χ) (normalModeVecMinus χ) = 0 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [potentialHessianMatrix, normalModeVecPlus, normalFreqSqPlus, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]
    · field_simp [hne]; linear_combination 4 * κ * ze * hχ
    · field_simp [hne]; ring
  · ext i; fin_cases i <;>
      simp [potentialHessianMatrix, normalModeVecMinus, normalFreqSqMinus, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]
    · field_simp [hne]; linear_combination -4 * κ * ze * hχ
    · field_simp [hne]; ring
  · simp [normalModeVecPlus, dotProduct, Fin.sum_univ_two]; field_simp [hne]; rw [h2, hχ]; ring
  · simp [normalModeVecMinus, dotProduct, Fin.sum_univ_two]; field_simp [hne]; rw [h2, hχ]; ring
  · simp [normalModeVecPlus, normalModeVecMinus, dotProduct, Fin.sum_univ_two]
    linear_combination -(Real.sqrt 2)⁻¹ ^ 2 * hχ

/-- Linear stability classification of equilibria in terms of $\kappa z_e$:
elliptic ($\Omega_+^2 > 0, \Omega_-^2 > 0$) iff $\kappa z_e > -2/3$, and saddle-center
($\Omega_+^2 < 0 < \Omega_-^2$) iff $-2 < \kappa z_e < -2/3$. -/
theorem equilibrium_stability_classification (κ ze : ℝ) :
    ((0 < normalFreqSqPlus κ ze ∧ 0 < normalFreqSqMinus κ ze) ↔ -(2 / 3 : ℝ) < κ * ze) ∧
    ((normalFreqSqPlus κ ze < 0 ∧ 0 < normalFreqSqMinus κ ze) ↔
      -2 < κ * ze ∧ κ * ze < -(2 / 3 : ℝ)) := by
  simp only [normalFreqSqPlus, normalFreqSqMinus]
  refine ⟨⟨fun h ↦ by linarith [h.1, h.2], fun h ↦ ⟨by linarith, by linarith⟩⟩,
    ⟨fun h ↦ ⟨by linarith [h.1], by linarith [h.1, h.2]⟩,
      fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩⟩

/-! ### 3. Time-reversible Lyapunov-center families along $e_+$ and $e_-$ -/

/-- Exact diagonal invariant-manifold reduction for the $e_+ = \frac{1}{\sqrt{2}}(1, \chi)$
branch: any 1D trajectory $(\xi(t), p_\xi(t))$ of the reduced diagonal oscillator
$\ddot{\xi} = -W_+'(\xi)$ with $W_+(\xi) = \frac{1}{2} V(\sigma_1\sqrt{z_e} + \xi/\sqrt{2},
\sigma_2\sqrt{z_e} + \chi\xi/\sqrt{2})$ lifts to an exact solution of the full 2D Hamiltonian
flow on the invariant diagonal plane $Y = \chi X, P_Y = \chi P_X$. -/
def diagBranchLift (σ₁ σ₂ ze ξ pξ : ℝ) : PhaseSpace :=
  mkPhase (σ₁ * Real.sqrt ze + ξ / Real.sqrt 2) (σ₂ * Real.sqrt ze + (σ₁ * σ₂) * ξ / Real.sqrt 2)
    (pξ / Real.sqrt 2) ((σ₁ * σ₂) * pξ / Real.sqrt 2)

@[simp] lemma diagBranchLift_zero (σ₁ σ₂ ze : ℝ) :
    diagBranchLift σ₁ σ₂ ze 0 0 = eqPoint σ₁ σ₂ ze := by
  apply phaseSpace_ext <;>
    simp only [diagBranchLift, eqPoint, posX_mkPhase, posY_mkPhase, momX_mkPhase, momY_mkPhase] <;>
    ring

/-- Lifting a 1D reduced diagonal oscillator trajectory along `diagBranchLift` yields a solution
of Hamilton's equations for `ttwHamiltonian γ κ`. -/
theorem diagBranchLift_is_hamiltonian_orbit {γ κ σ₁ σ₂ ze : ℝ}
    (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) {ξ pξ : ℝ → ℝ}
    (hmem : ∀ t, diagBranchLift σ₁ σ₂ ze (ξ t) (pξ t) ∈ barrierFreeDomain)
    (hdξ : ∀ t, HasDerivAt ξ (pξ t) t)
    (hdpξ : ∀ t, HasDerivAt pξ
      (let X := σ₁ * Real.sqrt ze + ξ t / Real.sqrt 2
       Real.sqrt 2 * (-2 * X + 2 * γ / X ^ 3 - 2 * κ * X ^ 3)) t) :
    ∀ t, HasDerivAt (fun τ ↦ diagBranchLift σ₁ σ₂ ze (ξ τ) (pξ τ))
      (symplecticForm.hamiltonianVectorField (ttwHamiltonian γ κ)
        (diagBranchLift σ₁ σ₂ ze (ξ t) (pξ t))) t := by
  intro t
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [symplecticForm_hamiltonianVectorField_ttwHamiltonian γ κ (hmem t)]
  set X := σ₁ * Real.sqrt ze + ξ t / Real.sqrt 2
  set Y := σ₂ * Real.sqrt ze + (σ₁ * σ₂) * ξ t / Real.sqrt 2
  have hYX : Y = (σ₁ * σ₂) * X := by dsimp [X, Y]; linear_combination -σ₂ * Real.sqrt ze * hσ₁
  have hY2 : Y ^ 2 = X ^ 2 := by
    rw [hYX, mul_pow]; linear_combination (X ^ 2 * σ₂ ^ 2) * hσ₁ + (X ^ 2) * hσ₂
  have hdX : HasDerivAt (fun τ ↦ posX (diagBranchLift σ₁ σ₂ ze (ξ τ) (pξ τ)))
      (pξ t / Real.sqrt 2) t := by
    simpa [diagBranchLift] using ((hdξ t).div_const (Real.sqrt 2)).const_add (σ₁ * Real.sqrt ze)
  have hdY : HasDerivAt (fun τ ↦ posY (diagBranchLift σ₁ σ₂ ze (ξ τ) (pξ τ)))
      ((σ₁ * σ₂) * pξ t / Real.sqrt 2) t :=
    (((hdξ t).const_mul (σ₁ * σ₂)).div_const (Real.sqrt 2)).const_add (σ₂ * Real.sqrt ze)
      |>.congr_deriv (by ring)
  have hdPX : HasDerivAt (fun τ ↦ momX (diagBranchLift σ₁ σ₂ ze (ξ τ) (pξ τ)))
      (-2 * X + 2 * γ / X ^ 3 - 2 * κ * X * Y ^ 2) t := by
    refine ((hdpξ t).div_const (Real.sqrt 2)).congr_deriv ?_
    rw [hY2]; dsimp only; rw [mul_div_cancel_left₀ _ hne]; ring
  have hdPY : HasDerivAt (fun τ ↦ momY (diagBranchLift σ₁ σ₂ ze (ξ τ) (pξ τ)))
      (-2 * Y + 2 * γ / Y ^ 3 - 2 * κ * X ^ 2 * Y) t := by
    refine (((hdpξ t).const_mul (σ₁ * σ₂)).div_const (Real.sqrt 2)).congr_deriv ?_
    have hχ2 : (σ₁ * σ₂) ^ 2 = 1 := by linear_combination σ₂ ^ 2 * hσ₁ + hσ₂
    have hχ3 : (σ₁ * σ₂) ^ 3 = σ₁ * σ₂ := by linear_combination (σ₁ * σ₂) * hχ2
    have hχ_inv : (σ₁ * σ₂)⁻¹ = σ₁ * σ₂ :=
      inv_eq_of_mul_eq_one_right (by simpa [sq] using hχ2)
    rw [hYX]; dsimp only
    rw [mul_div_assoc (σ₁ * σ₂), mul_div_cancel_left₀ _ hne,
      show (σ₁ * σ₂ * X) ^ 3 = (σ₁ * σ₂) * X ^ 3 by rw [mul_pow, hχ3],
      div_mul_eq_div_div, div_div, mul_comm (σ₁ * σ₂) (X ^ 3), ← div_div,
      div_eq_mul_inv (2 * γ / X ^ 3) (σ₁ * σ₂), hχ_inv]
    ring
  let e : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
  have heq : (fun τ ↦ diagBranchLift σ₁ σ₂ ze (ξ τ) (pξ τ)) =
      fun τ ↦ (e ![posX (diagBranchLift σ₁ σ₂ ze (ξ τ) (pξ τ)),
          posY (diagBranchLift σ₁ σ₂ ze (ξ τ) (pξ τ))],
        e ![momX (diagBranchLift σ₁ σ₂ ze (ξ τ) (pξ τ)),
          momY (diagBranchLift σ₁ σ₂ ze (ξ τ) (pξ τ))]) := by
    funext τ; apply phaseSpace_ext <;>
      simp only [e, diagBranchLift, posX_mkPhase, posY_mkPhase, momX_mkPhase, momY_mkPhase] <;>
      rfl
  rw [heq]
  have hq_pi : HasDerivAt (fun τ ↦ ![posX (diagBranchLift σ₁ σ₂ ze (ξ τ) (pξ τ)),
      posY (diagBranchLift σ₁ σ₂ ze (ξ τ) (pξ τ))])
      ![pξ t / Real.sqrt 2, (σ₁ * σ₂) * pξ t / Real.sqrt 2] t :=
    hasDerivAt_pi.2 fun i ↦ by fin_cases i <;> assumption
  have hp_pi : HasDerivAt (fun τ ↦ ![momX (diagBranchLift σ₁ σ₂ ze (ξ τ) (pξ τ)),
      momY (diagBranchLift σ₁ σ₂ ze (ξ τ) (pξ τ))])
      ![-2 * X + 2 * γ / X ^ 3 - 2 * κ * X * Y ^ 2,
        -2 * Y + 2 * γ / Y ^ 3 - 2 * κ * X ^ 2 * Y] t :=
    hasDerivAt_pi.2 fun i ↦ by fin_cases i <;> assumption
  refine ((e.hasFDerivAt.comp_hasDerivAt t hq_pi).prodMk
    (e.hasFDerivAt.comp_hasDerivAt t hp_pi)).congr_deriv ?_
  have hmk : (e ![pξ t / Real.sqrt 2, (σ₁ * σ₂) * pξ t / Real.sqrt 2],
      e ![-2 * X + 2 * γ / X ^ 3 - 2 * κ * X * Y ^ 2,
        -2 * Y + 2 * γ / Y ^ 3 - 2 * κ * X ^ 2 * Y]) =
      mkPhase (pξ t / Real.sqrt 2) ((σ₁ * σ₂) * pξ t / Real.sqrt 2)
        (-2 * X + 2 * γ / X ^ 3 - 2 * κ * X * Y ^ 2)
        (-2 * Y + 2 * γ / Y ^ 3 - 2 * κ * X ^ 2 * Y) := by apply phaseSpace_ext <;> rfl
  rw [hmk]; dsimp only [X, Y]
  apply phaseSpace_ext <;>
    simp only [diagBranchLift, posX_mkPhase, posY_mkPhase, momX_mkPhase, momY_mkPhase,
      mul_div_assoc]

/-- Time-reversal involution $R_0(X, Y, P_X, P_Y) = (X, Y, -P_X, -P_Y)$ anti-commuting with
the Hamiltonian vector field of `ttwHamiltonian γ κ`. -/
def timeReversal (z : PhaseSpace) : PhaseSpace :=
  mkPhase (posX z) (posY z) (-momX z) (-momY z)

@[simp] lemma timeReversal_timeReversal (z : PhaseSpace) : timeReversal (timeReversal z) = z := by
  apply phaseSpace_ext <;> simp [timeReversal]

private lemma posX_neg (z : PhaseSpace) : posX (-z) = -posX z := rfl
private lemma posY_neg (z : PhaseSpace) : posY (-z) = -posY z := rfl
private lemma momX_neg (z : PhaseSpace) : momX (-z) = -momX z := rfl
private lemma momY_neg (z : PhaseSpace) : momY (-z) = -momY z := rfl

/-- `timeReversal` anti-commutes with the Hamiltonian vector field of `ttwHamiltonian γ κ`. -/
theorem hamiltonianVectorField_timeReversal (γ κ : ℝ) {z : PhaseSpace}
    (hz : z ∈ barrierFreeDomain) :
    symplecticForm.hamiltonianVectorField (ttwHamiltonian γ κ) (timeReversal z) =
      -timeReversal (symplecticForm.hamiltonianVectorField (ttwHamiltonian γ κ) z) := by
  have hz' : timeReversal z ∈ barrierFreeDomain := by simpa [timeReversal] using hz
  rw [symplecticForm_hamiltonianVectorField_ttwHamiltonian γ κ hz',
    symplecticForm_hamiltonianVectorField_ttwHamiltonian γ κ hz]
  apply phaseSpace_ext <;>
    simp only [timeReversal, posX_neg, posY_neg, momX_neg, momY_neg,
      posX_mkPhase, posY_mkPhase, momX_mkPhase, momY_mkPhase] <;>
    ring

/-- Anti-diagonal reflection-reversal involution
$S_-(u, v, P_u, P_v) = (u, -v, -P_u, P_v)$ in rotated coordinates $(u, v, P_u, P_v)$,
anti-commuting with the Hamiltonian vector field of `diagHamiltonian γ κ` and fixing the
Poincaré-section line $\{v = 0, P_u = 0\}$. -/
def antiDiagReversal (w : PhaseSpace) : PhaseSpace :=
  mkPhase (posX w) (-posY w) (-momX w) (momY w)

@[simp] lemma posX_antiDiagReversal (w : PhaseSpace) :
    posX (antiDiagReversal w) = posX w := posX_mkPhase ..
@[simp] lemma posY_antiDiagReversal (w : PhaseSpace) :
    posY (antiDiagReversal w) = -posY w := posY_mkPhase ..
@[simp] lemma momX_antiDiagReversal (w : PhaseSpace) :
    momX (antiDiagReversal w) = -momX w := momX_mkPhase ..
@[simp] lemma momY_antiDiagReversal (w : PhaseSpace) :
    momY (antiDiagReversal w) = momY w := momY_mkPhase ..
@[simp] lemma antiDiagReversal_antiDiagReversal (w : PhaseSpace) :
    antiDiagReversal (antiDiagReversal w) = w := by
  apply phaseSpace_ext <;> simp [antiDiagReversal]

private lemma posX_add (z₁ z₂ : PhaseSpace) : posX (z₁ + z₂) = posX z₁ + posX z₂ := rfl
private lemma posY_add (z₁ z₂ : PhaseSpace) : posY (z₁ + z₂) = posY z₁ + posY z₂ := rfl
private lemma momX_add (z₁ z₂ : PhaseSpace) : momX (z₁ + z₂) = momX z₁ + momX z₂ := rfl
private lemma momY_add (z₁ z₂ : PhaseSpace) : momY (z₁ + z₂) = momY z₁ + momY z₂ := rfl

private lemma posX_smul (r : ℝ) (z : PhaseSpace) : posX (r • z) = r * posX z := rfl
private lemma posY_smul (r : ℝ) (z : PhaseSpace) : posY (r • z) = r * posY z := rfl
private lemma momX_smul (r : ℝ) (z : PhaseSpace) : momX (r • z) = r * momX z := rfl
private lemma momY_smul (r : ℝ) (z : PhaseSpace) : momY (r • z) = r * momY z := rfl

/-- `antiDiagReversal` anti-commutes with the Hamiltonian vector field of `diagHamiltonian γ κ`. -/
theorem diagVectorField_antiDiagReversal (γ κ : ℝ) {w : PhaseSpace}
    (hw : posX w ^ 2 ≠ posY w ^ 2) :
    symplecticForm.hamiltonianVectorField (diagHamiltonian γ κ) (antiDiagReversal w) =
      -antiDiagReversal (symplecticForm.hamiltonianVectorField (diagHamiltonian γ κ) w) := by
  have hw' : posX (antiDiagReversal w) ^ 2 ≠ posY (antiDiagReversal w) ^ 2 := by
    simpa [antiDiagReversal] using hw
  rw [symplecticForm_hamiltonianVectorField_diagHamiltonian γ κ hw',
    symplecticForm_hamiltonianVectorField_diagHamiltonian γ κ hw]
  apply phaseSpace_ext <;>
    simp only [posX_neg, posY_neg, momX_neg, momY_neg,
      posX_antiDiagReversal, posY_antiDiagReversal, momX_antiDiagReversal, momY_antiDiagReversal,
      posX_mkPhase, posY_mkPhase, momX_mkPhase, momY_mkPhase] <;>
    ring

private lemma potential_sub_equilibriumEnergy_le {γ κ σ₁ σ₂ ze X Y C₁ : ℝ}
    (hγ : 0 < γ) (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1)
    (heq : IsEquilibriumRadius γ κ ze) (hC₁ : 0 ≤ C₁)
    {ρ : ℝ} (hX_bound : |X - σ₁ * Real.sqrt ze| ≤ C₁ * |ρ|)
    (hY_bound : |Y - σ₂ * Real.sqrt ze| ≤ C₁ * |ρ|)
    (hX_half : |X - σ₁ * Real.sqrt ze| ≤ Real.sqrt ze / 2)
    (hY_half : |Y - σ₂ * Real.sqrt ze| ≤ Real.sqrt ze / 2) :
    |potential γ κ X Y - equilibriumEnergy γ κ ze| ≤
      ((|κ| + 32 * γ / ze ^ 3) * (3 * Real.sqrt ze * C₁) ^ 2) * ρ ^ 2 := by
  have hze : 0 < ze := heq.1
  have hze_ne : ze ≠ 0 := hze.ne'
  have hsqrt_pos : 0 < Real.sqrt ze := Real.sqrt_pos.mpr hze
  have hsq : Real.sqrt ze ^ 2 = ze := Real.sq_sqrt hze.le
  have hσ₁_abs : |σ₁| = 1 := by rcases sq_eq_one_iff.mp hσ₁ with rfl | rfl <;> simp
  have hσ₂_abs : |σ₂| = 1 := by rcases sq_eq_one_iff.mp hσ₂ with rfl | rfl <;> simp
  have hX₀_abs : |σ₁ * Real.sqrt ze| = Real.sqrt ze := by
    rw [abs_mul, hσ₁_abs, one_mul, abs_of_pos hsqrt_pos]
  have hY₀_abs : |σ₂ * Real.sqrt ze| = Real.sqrt ze := by
    rw [abs_mul, hσ₂_abs, one_mul, abs_of_pos hsqrt_pos]
  have hX_lo : Real.sqrt ze / 2 ≤ |X| := by
    have := abs_sub_abs_le_abs_sub (σ₁ * Real.sqrt ze) X
    rw [abs_sub_comm, hX₀_abs] at this; linarith
  have hY_lo : Real.sqrt ze / 2 ≤ |Y| := by
    have := abs_sub_abs_le_abs_sub (σ₂ * Real.sqrt ze) Y
    rw [abs_sub_comm, hY₀_abs] at this; linarith
  have hX_hi : |X| ≤ 3 * Real.sqrt ze / 2 := by
    have := abs_add_le (X - σ₁ * Real.sqrt ze) (σ₁ * Real.sqrt ze)
    rw [sub_add_cancel, hX₀_abs] at this; linarith
  have hY_hi : |Y| ≤ 3 * Real.sqrt ze / 2 := by
    have := abs_add_le (Y - σ₂ * Real.sqrt ze) (σ₂ * Real.sqrt ze)
    rw [sub_add_cancel, hY₀_abs] at this; linarith
  have hX2_lo : ze / 4 ≤ X ^ 2 := by
    calc ze / 4 = (Real.sqrt ze / 2) ^ 2 := by rw [div_pow, hsq]; norm_num
      _ ≤ |X| ^ 2 := pow_le_pow_left₀ (by positivity) hX_lo 2
      _ = X ^ 2 := sq_abs X
  have hY2_lo : ze / 4 ≤ Y ^ 2 := by
    calc ze / 4 = (Real.sqrt ze / 2) ^ 2 := by rw [div_pow, hsq]; norm_num
      _ ≤ |Y| ^ 2 := pow_le_pow_left₀ (by positivity) hY_lo 2
      _ = Y ^ 2 := sq_abs Y
  have hX_ne : X ≠ 0 := by intro h; rw [h] at hX2_lo; linarith
  have hY_ne : Y ≠ 0 := by intro h; rw [h] at hY2_lo; linarith
  have hX₀_sq : (σ₁ * Real.sqrt ze) ^ 2 = ze := by rw [mul_pow, hσ₁, one_mul, hsq]
  have hY₀_sq : (σ₂ * Real.sqrt ze) ^ 2 = ze := by rw [mul_pow, hσ₂, one_mul, hsq]
  have hdX : |X ^ 2 - ze| ≤ (3 * Real.sqrt ze * C₁) * |ρ| := by
    have hfac : X ^ 2 - ze = (X - σ₁ * Real.sqrt ze) * (X + σ₁ * Real.sqrt ze) := by
      linear_combination hX₀_sq
    have hsum : |X + σ₁ * Real.sqrt ze| ≤ 3 * Real.sqrt ze := by
      calc |X + σ₁ * Real.sqrt ze| ≤ |X| + |σ₁ * Real.sqrt ze| := abs_add_le _ _
        _ ≤ 3 * Real.sqrt ze / 2 + Real.sqrt ze := by linarith [hX_hi, hX₀_abs]
        _ ≤ 3 * Real.sqrt ze := by linarith
    rw [hfac, abs_mul]
    calc |X - σ₁ * Real.sqrt ze| * |X + σ₁ * Real.sqrt ze| ≤
          (C₁ * |ρ|) * (3 * Real.sqrt ze) :=
            mul_le_mul hX_bound hsum (abs_nonneg _) (by positivity)
      _ = (3 * Real.sqrt ze * C₁) * |ρ| := by ring
  have hdY : |Y ^ 2 - ze| ≤ (3 * Real.sqrt ze * C₁) * |ρ| := by
    have hfac : Y ^ 2 - ze = (Y - σ₂ * Real.sqrt ze) * (Y + σ₂ * Real.sqrt ze) := by
      linear_combination hY₀_sq
    have hsum : |Y + σ₂ * Real.sqrt ze| ≤ 3 * Real.sqrt ze := by
      calc |Y + σ₂ * Real.sqrt ze| ≤ |Y| + |σ₂ * Real.sqrt ze| := abs_add_le _ _
        _ ≤ 3 * Real.sqrt ze / 2 + Real.sqrt ze := by linarith [hY_hi, hY₀_abs]
        _ ≤ 3 * Real.sqrt ze := by linarith
    rw [hfac, abs_mul]
    calc |Y - σ₂ * Real.sqrt ze| * |Y + σ₂ * Real.sqrt ze| ≤
          (C₁ * |ρ|) * (3 * Real.sqrt ze) :=
            mul_le_mul hY_bound hsum (abs_nonneg _) (by positivity)
      _ = (3 * Real.sqrt ze * C₁) * |ρ| := by ring
  have hprod_sq : ((3 * Real.sqrt ze * C₁) * |ρ|) ^ 2 = (3 * Real.sqrt ze * C₁) ^ 2 * ρ ^ 2 := by
    rw [mul_pow, sq_abs]
  have hid : potential γ κ X Y - equilibriumEnergy γ κ ze =
      κ * (X ^ 2 - ze) * (Y ^ 2 - ze) +
      γ * (X ^ 2 - ze) ^ 2 / (ze ^ 2 * X ^ 2) +
      γ * (Y ^ 2 - ze) ^ 2 / (ze ^ 2 * Y ^ 2) := by
    have hγ_eq : γ = κ * ze ^ 3 + ze ^ 2 := by linarith [heq.2]
    simp only [potential_def, equilibriumEnergy]
    rw [hγ_eq]; field_simp [hze_ne, hX_ne, hY_ne]; ring
  have ht1 : |κ * (X ^ 2 - ze) * (Y ^ 2 - ze)| ≤ |κ| * ((3 * Real.sqrt ze * C₁) ^ 2 * ρ ^ 2) := by
    rw [abs_mul, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg κ)
    calc |X ^ 2 - ze| * |Y ^ 2 - ze| ≤
          ((3 * Real.sqrt ze * C₁) * |ρ|) * ((3 * Real.sqrt ze * C₁) * |ρ|) :=
            mul_le_mul hdX hdY (abs_nonneg _) (by positivity)
      _ = (3 * Real.sqrt ze * C₁) ^ 2 * ρ ^ 2 := by rw [← sq, hprod_sq]
  have hdenX : ze ^ 3 / 4 ≤ ze ^ 2 * X ^ 2 := by nlinarith [sq_pos_of_pos hze]
  have hdenY : ze ^ 3 / 4 ≤ ze ^ 2 * Y ^ 2 := by nlinarith [sq_pos_of_pos hze]
  have ht2 : |γ * (X ^ 2 - ze) ^ 2 / (ze ^ 2 * X ^ 2)| ≤
      (4 * γ / ze ^ 3) * ((3 * Real.sqrt ze * C₁) ^ 2 * ρ ^ 2) := by
    rw [abs_div, abs_mul, abs_of_pos hγ, abs_pow, abs_of_pos (by positivity : 0 < ze ^ 2 * X ^ 2)]
    calc γ * |X ^ 2 - ze| ^ 2 / (ze ^ 2 * X ^ 2) ≤
          γ * ((3 * Real.sqrt ze * C₁) ^ 2 * ρ ^ 2) / (ze ^ 3 / 4) := by
            refine div_le_div₀ (by positivity) ?_ (by positivity) hdenX
            refine mul_le_mul_of_nonneg_left ?_ hγ.le
            calc |X ^ 2 - ze| ^ 2 ≤ ((3 * Real.sqrt ze * C₁) * |ρ|) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) hdX 2
              _ = (3 * Real.sqrt ze * C₁) ^ 2 * ρ ^ 2 := hprod_sq
      _ = (4 * γ / ze ^ 3) * ((3 * Real.sqrt ze * C₁) ^ 2 * ρ ^ 2) := by field_simp
  have ht3 : |γ * (Y ^ 2 - ze) ^ 2 / (ze ^ 2 * Y ^ 2)| ≤
      (4 * γ / ze ^ 3) * ((3 * Real.sqrt ze * C₁) ^ 2 * ρ ^ 2) := by
    rw [abs_div, abs_mul, abs_of_pos hγ, abs_pow, abs_of_pos (by positivity : 0 < ze ^ 2 * Y ^ 2)]
    calc γ * |Y ^ 2 - ze| ^ 2 / (ze ^ 2 * Y ^ 2) ≤
          γ * ((3 * Real.sqrt ze * C₁) ^ 2 * ρ ^ 2) / (ze ^ 3 / 4) := by
            refine div_le_div₀ (by positivity) ?_ (by positivity) hdenY
            refine mul_le_mul_of_nonneg_left ?_ hγ.le
            calc |Y ^ 2 - ze| ^ 2 ≤ ((3 * Real.sqrt ze * C₁) * |ρ|) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) hdY 2
              _ = (3 * Real.sqrt ze * C₁) ^ 2 * ρ ^ 2 := hprod_sq
      _ = (4 * γ / ze ^ 3) * ((3 * Real.sqrt ze * C₁) ^ 2 * ρ ^ 2) := by field_simp
  rw [hid]
  have hsum_abs : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c ↦
    (abs_add_le (a + b) c).trans (add_le_add_left (abs_add_le a b) |c|)
  have hcoeff : 0 ≤ (γ / ze ^ 3) * ((3 * Real.sqrt ze * C₁) ^ 2 * ρ ^ 2) := by positivity
  have htri := (hsum_abs _ _ _).trans (add_le_add (add_le_add ht1 ht2) ht3)
  have hlin : |κ| * ((3 * Real.sqrt ze * C₁) ^ 2 * ρ ^ 2) +
      (4 * γ / ze ^ 3) * ((3 * Real.sqrt ze * C₁) ^ 2 * ρ ^ 2) +
      (4 * γ / ze ^ 3) * ((3 * Real.sqrt ze * C₁) ^ 2 * ρ ^ 2) +
      24 * ((γ / ze ^ 3) * ((3 * Real.sqrt ze * C₁) ^ 2 * ρ ^ 2)) =
      ((|κ| + 32 * γ / ze ^ 3) * (3 * Real.sqrt ze * C₁) ^ 2) * ρ ^ 2 := by ring
  linarith

private lemma diagBranchLift_mem_quadrant {σ₁ σ₂ ze ξ pξ : ℝ}
    (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) (hze : 0 < ze) (hξ : |ξ| < Real.sqrt ze / 2) :
    diagBranchLift σ₁ σ₂ ze ξ pξ ∈ quadrant σ₁ σ₂ := by
  have h2_gt1 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hdiv_le : |ξ / Real.sqrt 2| ≤ |ξ| := by
    rw [abs_div, abs_of_pos (zero_lt_one.trans h2_gt1)]
    exact div_le_self (abs_nonneg ξ) h2_gt1.le
  have hσ₁_abs : |σ₁| = 1 := by rcases sq_eq_one_iff.mp hσ₁ with rfl | rfl <;> simp
  have hσ₂_abs : |σ₂| = 1 := by rcases sq_eq_one_iff.mp hσ₂ with rfl | rfl <;> simp
  have hsqrt_pos : 0 < Real.sqrt ze := Real.sqrt_pos.mpr hze
  simp only [mem_quadrant, diagBranchLift, posX_mkPhase, posY_mkPhase]
  refine ⟨?_, ?_⟩
  · have h1 : σ₁ * (σ₁ * Real.sqrt ze + ξ / Real.sqrt 2) =
        Real.sqrt ze + σ₁ * (ξ / Real.sqrt 2) := by
      calc σ₁ * (σ₁ * Real.sqrt ze + ξ / Real.sqrt 2) =
          σ₁ ^ 2 * Real.sqrt ze + σ₁ * (ξ / Real.sqrt 2) := by ring
        _ = Real.sqrt ze + σ₁ * (ξ / Real.sqrt 2) := by rw [hσ₁, one_mul]
    have h2 : |σ₁ * (ξ / Real.sqrt 2)| < Real.sqrt ze / 2 := by
      rw [abs_mul, hσ₁_abs, one_mul]; exact hdiv_le.trans_lt hξ
    rw [h1]; linarith [(abs_lt.mp h2).1]
  · have h1 : σ₂ * (σ₂ * Real.sqrt ze + (σ₁ * σ₂) * ξ / Real.sqrt 2) =
        Real.sqrt ze + σ₁ * (ξ / Real.sqrt 2) := by
      calc σ₂ * (σ₂ * Real.sqrt ze + (σ₁ * σ₂) * ξ / Real.sqrt 2) =
          σ₂ ^ 2 * Real.sqrt ze + σ₂ ^ 2 * (σ₁ * (ξ / Real.sqrt 2)) := by
            simp only [div_eq_mul_inv]; ring
        _ = Real.sqrt ze + σ₁ * (ξ / Real.sqrt 2) := by rw [hσ₂, one_mul, one_mul]
    have h2 : |σ₁ * (ξ / Real.sqrt 2)| < Real.sqrt ze / 2 := by
      rw [abs_mul, hσ₁_abs, one_mul]; exact hdiv_le.trans_lt hξ
    rw [h1]; linarith [(abs_lt.mp h2).1]

/-- Reduced 1D diagonal force $g_+(\xi) = \sqrt{2}(-2 X + 2\gamma/X^3 - 2\kappa X^3)$ with
$X = \sigma_1\sqrt{z_e} + \xi/\sqrt{2}$. -/
def diagPlusForce (γ κ σ₁ ze ξ : ℝ) : ℝ :=
  let X := σ₁ * Real.sqrt ze + ξ / Real.sqrt 2
  Real.sqrt 2 * (-2 * X + 2 * γ / X ^ 3 - 2 * κ * X ^ 3)

private lemma diagPlus_pos_ne_zero {σ₁ ze ξ : ℝ} (hσ₁ : σ₁ ^ 2 = 1) (hze : 0 < ze)
    (hξ : |ξ| < Real.sqrt ze / 2) :
    σ₁ * Real.sqrt ze + ξ / Real.sqrt 2 ≠ 0 ∧
      0 < σ₁ * (σ₁ * Real.sqrt ze + ξ / Real.sqrt 2) := by
  have h2_gt1 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hdiv_le : |ξ / Real.sqrt 2| ≤ |ξ| := by
    rw [abs_div, abs_of_pos (zero_lt_one.trans h2_gt1)]
    exact div_le_self (abs_nonneg ξ) h2_gt1.le
  have hσ₁_abs : |σ₁| = 1 := by rcases sq_eq_one_iff.mp hσ₁ with rfl | rfl <;> simp
  have hprod_abs : |σ₁ * (ξ / Real.sqrt 2)| < Real.sqrt ze / 2 := by
    rw [abs_mul, hσ₁_abs, one_mul]; exact hdiv_le.trans_lt hξ
  have hpos : 0 < σ₁ * (σ₁ * Real.sqrt ze + ξ / Real.sqrt 2) := by
    have heq : σ₁ * (σ₁ * Real.sqrt ze + ξ / Real.sqrt 2) =
        Real.sqrt ze + σ₁ * (ξ / Real.sqrt 2) := by
      linear_combination Real.sqrt ze * hσ₁
    rw [heq]; linarith [(abs_lt.mp hprod_abs).1, Real.sqrt_pos.mpr hze]
  exact ⟨right_ne_zero_of_mul hpos.ne', hpos⟩

private lemma diagPlusForce_zero {γ κ σ₁ ze : ℝ} (hσ₁ : σ₁ ^ 2 = 1)
    (heq : 0 < ze ∧ κ * ze ^ 3 + ze ^ 2 - γ = 0) : diagPlusForce γ κ σ₁ ze 0 = 0 := by
  have hsq : Real.sqrt ze ^ 2 = ze := Real.sq_sqrt heq.1.le
  have hsq_ne : Real.sqrt ze ≠ 0 := Real.sqrt_ne_zero'.mpr heq.1
  rcases sq_eq_one_iff.mp hσ₁ with rfl | rfl
  · simp only [diagPlusForce, zero_div, add_zero, one_mul]; field_simp [hsq_ne]
    linear_combination -2 * Real.sqrt 2 * (Real.sqrt ze ^ 2 + ze) * hsq -
      2 * Real.sqrt 2 * κ * (Real.sqrt ze ^ 4 + ze * Real.sqrt ze ^ 2 + ze ^ 2) * hsq -
      2 * Real.sqrt 2 * heq.2
  · simp only [diagPlusForce, zero_div, add_zero, neg_one_mul]; field_simp [hsq_ne]
    linear_combination 2 * Real.sqrt 2 * (Real.sqrt ze ^ 2 + ze) * hsq +
      2 * Real.sqrt 2 * κ * (Real.sqrt ze ^ 4 + ze * Real.sqrt ze ^ 2 + ze ^ 2) * hsq +
      2 * Real.sqrt 2 * heq.2

private lemma hasDerivAt_diagPlusForce_zero {γ κ σ₁ ze : ℝ} (hσ₁ : σ₁ ^ 2 = 1)
    (heq : 0 < ze ∧ κ * ze ^ 3 + ze ^ 2 - γ = 0) :
    HasDerivAt (diagPlusForce γ κ σ₁ ze) (-(8 + 12 * κ * ze)) 0 := by
  let X₀ := σ₁ * Real.sqrt ze
  have hX₀_ne : X₀ ≠ 0 :=
    mul_ne_zero (by rintro rfl; norm_num at hσ₁) (Real.sqrt_ne_zero'.mpr heq.1)
  have h2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hX₀_sq : X₀ ^ 2 = ze := by dsimp [X₀]; rw [mul_pow, hσ₁, one_mul, Real.sq_sqrt heq.1.le]
  have hdX : HasDerivAt (fun ξ : ℝ ↦ σ₁ * Real.sqrt ze + ξ / Real.sqrt 2) (1 / Real.sqrt 2) 0 :=
    by simpa using ((hasDerivAt_id (0 : ℝ)).div_const (Real.sqrt 2)).const_add X₀
  have hdX3 : HasDerivAt (fun ξ : ℝ ↦ (σ₁ * Real.sqrt ze + ξ / Real.sqrt 2) ^ 3)
      (3 * X₀ ^ 2 * (1 / Real.sqrt 2)) 0 := by convert hdX.pow 3 using 1; ring
  have hdInv : HasDerivAt (fun ξ : ℝ ↦ ((σ₁ * Real.sqrt ze + ξ / Real.sqrt 2) ^ 3)⁻¹)
      (-(3 * X₀ ^ 2 * (1 / Real.sqrt 2)) / (X₀ ^ 3) ^ 2) 0 := by
    convert hdX3.inv (by simpa [X₀] using pow_ne_zero 3 hX₀_ne) using 1; simp [X₀]
  have hfun : diagPlusForce γ κ σ₁ ze = fun ξ ↦
      Real.sqrt 2 * (-2 * (σ₁ * Real.sqrt ze + ξ / Real.sqrt 2) +
        2 * γ * ((σ₁ * Real.sqrt ze + ξ / Real.sqrt 2) ^ 3)⁻¹ -
        2 * κ * (σ₁ * Real.sqrt ze + ξ / Real.sqrt 2) ^ 3) := by
    ext ξ; simp [diagPlusForce, div_eq_mul_inv]
  rw [hfun]
  refine ((((hdX.const_mul (-2)).add (hdInv.const_mul (2 * γ))).sub
    (hdX3.const_mul (2 * κ))).const_mul (Real.sqrt 2)).congr_deriv ?_
  have hγ_eq : γ = κ * ze ^ 3 + ze ^ 2 := by linarith [heq.2]
  field_simp [hX₀_ne, h2_ne]
  rw [hγ_eq, show X₀ ^ 4 = ze ^ 2 by linear_combination (X₀ ^ 2 + ze) * hX₀_sq,
    show X₀ ^ 6 = ze ^ 3 by linear_combination (X₀ ^ 4 + ze * X₀ ^ 2 + ze ^ 2) * hX₀_sq]
  ring

private lemma contDiffOn_diagPlusForce {γ κ σ₁ ze : ℝ} (hσ₁ : σ₁ ^ 2 = 1) (hze : 0 < ze) :
    ContDiffOn ℝ (⊤ : ℕ∞) (diagPlusForce γ κ σ₁ ze) (Metric.ball 0 (Real.sqrt ze / 2)) := by
  have hX : ContDiffOn ℝ (⊤ : ℕ∞) (fun ξ : ℝ ↦ σ₁ * Real.sqrt ze + ξ / Real.sqrt 2)
      (Metric.ball 0 (Real.sqrt ze / 2)) := contDiffOn_const.add (contDiffOn_id.div_const _)
  have hInv : ContDiffOn ℝ (⊤ : ℕ∞) (fun ξ : ℝ ↦ ((σ₁ * Real.sqrt ze + ξ / Real.sqrt 2) ^ 3)⁻¹)
      (Metric.ball 0 (Real.sqrt ze / 2)) :=
    (hX.pow 3).inv fun ξ hξ ↦ pow_ne_zero 3
      (diagPlus_pos_ne_zero hσ₁ hze (by simpa [Metric.mem_ball, Real.dist_eq] using hξ)).1
  have hfun : diagPlusForce γ κ σ₁ ze = fun ξ ↦
      Real.sqrt 2 * (-2 * (σ₁ * Real.sqrt ze + ξ / Real.sqrt 2) +
        2 * γ * ((σ₁ * Real.sqrt ze + ξ / Real.sqrt 2) ^ 3)⁻¹ -
        2 * κ * (σ₁ * Real.sqrt ze + ξ / Real.sqrt 2) ^ 3) := by
    ext ξ; simp [diagPlusForce, div_eq_mul_inv]
  rw [hfun]
  exact contDiffOn_const.mul
    (((contDiffOn_const.mul hX).add (contDiffOn_const.mul hInv)).sub
      (contDiffOn_const.mul (hX.pow 3)))

/-- Reduced 1D shooting and time-reversal construction for the $e_+$ diagonal branch. -/
theorem exists_lyapunov_plus_reduced_family {γ κ σ₁ ze : ℝ}
    (hσ₁ : σ₁ ^ 2 = 1) (heq : 0 < ze ∧ κ * ze ^ 3 + ze ^ 2 - γ = 0)
    (hΩ : 0 < 8 + 12 * κ * ze) :
    let Ωplus := Real.sqrt (8 + 12 * κ * ze)
    ∃ (ρ₀ : ℝ) (Tplus : ℝ → ℝ) (ξfam pξfam : ℝ → ℝ → ℝ),
      0 < ρ₀ ∧
      (∀ ρ, |ρ| < ρ₀ → 0 < Tplus ρ) ∧
      (∀ ρ, |ρ| < ρ₀ → ∀ t, |ξfam ρ t| < Real.sqrt ze / 2) ∧
      (∀ ρ, |ρ| < ρ₀ → ξfam ρ 0 = ρ ∧ pξfam ρ 0 = 0) ∧
      (∀ ρ, |ρ| < ρ₀ → ∀ t,
        HasDerivAt (ξfam ρ) (pξfam ρ t) t ∧
        HasDerivAt (pξfam ρ) (diagPlusForce γ κ σ₁ ze (ξfam ρ t)) t) ∧
      (∀ ρ, |ρ| < ρ₀ → Function.Periodic (ξfam ρ) (Tplus ρ) ∧
        Function.Periodic (pξfam ρ) (Tplus ρ)) ∧
      (∃ C > 0, ∀ ρ, |ρ| < ρ₀ → |Tplus ρ - 2 * Real.pi / Ωplus| ≤ C * ρ ^ 2) := by
  intro Ωplus
  have hΩ_pos : 0 < Ωplus := Real.sqrt_pos.mpr hΩ
  have hΩ_sq : Ωplus ^ 2 = 8 + 12 * κ * ze := Real.sq_sqrt hΩ.le
  have hze : 0 < ze := heq.1
  let r₁ : ℝ := Real.sqrt ze / 2
  have hr₁ : 0 < r₁ := by dsimp [r₁]; positivity
  let vPlus : ℝ × ℝ → ℝ × ℝ := fun x ↦ (x.2, diagPlusForce γ κ σ₁ ze x.1)
  have hvPlus_cd : ContDiffOn ℝ (⊤ : ℕ∞) vPlus (Metric.ball 0 r₁) := by
    refine contDiffOn_snd.prodMk ((contDiffOn_diagPlusForce hσ₁ heq.1).comp contDiffOn_fst ?_)
    intro x hx
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hx
    simp only [Real.norm_eq_abs] at hx
    have h1 : |x.1| ≤ max |x.1| |x.2| := le_max_left _ _
    dsimp [r₁] at hx ⊢; linarith
  obtain ⟨vCut, K, hvK, hvCut_smooth, hvCut_eq, hΦ_smooth⟩ :=
    exists_smooth_cutoff_flow hr₁ hvPlus_cd
  let Φ : ℝ → ℝ → ℝ × ℝ := fun ρ τ ↦ ODE.globalSolution vCut hvK (ρ, 0) τ
  have hΦ_uncurry : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry Φ) :=
    hΦ_smooth.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
  have hΦ0 : ∀ τ : ℝ, Φ 0 τ = (0, 0) := by
    have hvCut0 : vCut (0, 0) = 0 := by
      rw [hvCut_eq (0, 0) (Metric.mem_closedBall_self (div_nonneg hr₁.le (by norm_num)))]
      ext <;> simp [vPlus, diagPlusForce_zero hσ₁ heq]
    have hconst : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ ((0 : ℝ), (0 : ℝ)))
        (vCut ((fun _ : ℝ ↦ ((0 : ℝ), (0 : ℝ))) t)) t := fun t ↦ by
      rw [hvCut0]; exact hasDerivAt_const t (0, 0)
    intro τ; simpa [Φ] using (congrFun (ODE.eq_globalSolution vCut hvK hconst) τ).symm
  let τ₀ : ℝ := Real.pi / Ωplus
  have hτ₀_pos : 0 < τ₀ := div_pos Real.pi_pos hΩ_pos
  obtain ⟨ρ₁, hρ₁, htube⟩ := exists_abs_lt_forall_compact
    (s := Set.Icc (0 : ℝ) (τ₀ + 1)) isCompact_Icc
    (P := fun ρ t ↦ ‖Φ ρ t‖ < r₁ / 4)
    (isOpen_lt (hΦ_uncurry.continuous.norm) continuous_const)
    (fun t _ ↦ by simpa [hΦ0 t] using (div_pos hr₁ (by norm_num : (0 : ℝ) < 4)))
  have hlin_sol : ∀ τ : ℝ,
      deriv (fun ρ ↦ Φ ρ τ) 0 = (Real.cos (Ωplus * τ), -Ωplus * Real.sin (Ωplus * τ)) := by
    let w : ℝ → ℝ × ℝ := fun τ ↦ fderiv ℝ (TauCeti.flowOfLipschitz vCut hvK τ) (0, 0) (1, 0)
    have hfd_vCut : fderiv ℝ vCut (0, 0) =
        (ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((-Ωplus ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) := by
      have hev : vCut =ᶠ[nhds ((0 : ℝ), (0 : ℝ))] vPlus := by
        filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ × ℝ)
            (by dsimp [r₁]; positivity : 0 < r₁ / 4)] with x hx
        exact hvCut_eq x hx
      have hd2 : HasFDerivAt (fun x : ℝ × ℝ ↦ diagPlusForce γ κ σ₁ ze x.1)
          ((-Ωplus ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) := by
        have hf1 := hasDerivAt_diagPlusForce_zero hσ₁ heq
        rw [← hΩ_sq] at hf1
        refine (hf1.hasFDerivAt.comp (0, 0)
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).congr_fderiv ?_
        ext <;> simp [ContinuousLinearMap.toSpanSingleton_apply]
      rw [hev.fderiv_eq]
      exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.prodMk hd2).fderiv
    have hdw : ∀ τ : ℝ, HasDerivAt w ((w τ).2, -Ωplus ^ 2 * (w τ).1) τ := fun τ ↦ by
      have hvar := TauCeti.hasDerivAt_fderiv_flowOfLipschitz_apply hvK
        (hvCut_smooth.of_le (by simp)) (0, 0) (1, 0) τ
      have hflow0 : TauCeti.flowOfLipschitz vCut hvK τ (0, 0) = (0, 0) := by
        simpa [Φ, TauCeti.flowOfLipschitz_apply] using hΦ0 τ
      rw [hflow0, hfd_vCut] at hvar; simpa [w] using hvar
    have hw0 : w 0 = (1, 0) := by
      have hid : TauCeti.flowOfLipschitz vCut hvK 0 = id := by
        ext x <;> simp [TauCeti.flowOfLipschitz_apply]
      simp [w, hid]
    have hγ₀ : HasDerivAt (fun ρ : ℝ ↦ (ρ, (0 : ℝ))) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) 0)
    intro τ
    rw [deriv_globalSolution_comp_zero hvK hvCut_smooth hγ₀ τ,
      show fderiv ℝ (TauCeti.flowOfLipschitz vCut hvK τ) (0, 0) (1, 0) = w τ from rfl,
      linear_oscillator_elliptic_eq hw0 hdw τ]
    ext <;> ring
  let ξ : ℝ → ℝ → ℝ := fun ρ τ ↦ (Φ ρ τ).1
  let pξ : ℝ → ℝ → ℝ := fun ρ τ ↦ (Φ ρ τ).2
  obtain ⟨M, hM_smooth, hpξ_fac, hM0⟩ := hadamard_factor (f := pξ)
    (contDiff_snd.comp hΦ_uncurry) (fun τ ↦ by dsimp [pξ]; rw [hΦ0 τ])
  have hΦ_diff : Differentiable ℝ (Function.uncurry Φ) := hΦ_uncurry.differentiable (by simp)
  have hM0_eq : ∀ τ : ℝ, M 0 τ = -Ωplus * Real.sin (Ωplus * τ) := fun τ ↦ by
    rw [hM0 τ]
    have hd1 : HasDerivAt (Function.uncurry Φ ∘ fun ρ : ℝ ↦ (ρ, τ))
        (deriv (fun ρ ↦ Φ ρ τ) 0) 0 :=
      ((hΦ_diff.comp (differentiable_id.prodMk (differentiable_const τ))) 0).hasDerivAt
    exact (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd1).deriv).trans
      (congrArg (ContinuousLinearMap.snd ℝ ℝ ℝ) (hlin_sol τ))
  have hM_base : M 0 τ₀ = 0 := by
    rw [hM0_eq τ₀, show Ωplus * τ₀ = Real.pi from mul_div_cancel₀ Real.pi hΩ_pos.ne']; simp
  have hdM_τ₀ : HasDerivAt (fun τ : ℝ ↦ M 0 τ) (Ωplus ^ 2) τ₀ := by
    rw [show (fun τ : ℝ ↦ M 0 τ) = fun τ ↦ -Ωplus * Real.sin (Ωplus * τ) from funext hM0_eq]
    have h1 := (Real.hasDerivAt_sin (Ωplus * τ₀)).comp τ₀ ((hasDerivAt_id τ₀).const_mul Ωplus)
    refine (h1.const_mul (-Ωplus)).congr_deriv ?_
    rw [show Ωplus * τ₀ = Real.pi from mul_div_cancel₀ Real.pi hΩ_pos.ne', Real.cos_pi]; ring
  have hM_cd2 : ContDiffAt ℝ 2 (Function.uncurry M) (0, τ₀) :=
    (hM_smooth.contDiffAt).of_le (by decide)
  have hM_inv := isInvertible_fderiv_inr_of_deriv_ne_zero
    (hM_cd2.differentiableAt (by decide)) hdM_τ₀ (pow_ne_zero 2 hΩ_pos.ne')
  let τPlus : ℝ → ℝ := hM_cd2.implicitFunction (by decide) hM_inv
  have hτPlus0 : τPlus 0 = τ₀ := hM_cd2.implicitFunction_apply_self (by decide) hM_inv
  have hτPlus_cd2 : ContDiffAt ℝ 2 τPlus 0 := hM_cd2.contDiffAt_implicitFunction (by decide) hM_inv
  have hev_M : ∀ᶠ ρ in nhds (0 : ℝ), M ρ (τPlus ρ) = 0 := by
    simpa [hM_base] using hM_cd2.eventually_apply_implicitFunction (by decide) hM_inv
  have hev_iff : ∀ᶠ q in nhds ((0 : ℝ), τ₀), Function.uncurry M q = 0 ↔ τPlus q.1 = q.2 := by
    simpa [hM_base] using hM_cd2.eventually_apply_eq_iff_implicitFunction (by decide) hM_inv
  let R1D : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hR1D_inv : ∀ x : ℝ × ℝ, R1D (R1D x) = x := fun x ↦ by ext <;> simp [R1D]
  have hR1D_iso : ∀ x : ℝ × ℝ, ‖R1D x‖ = ‖x‖ := fun x ↦ by simp [R1D, Prod.norm_def]
  have hR1D_vf : ∀ y ∈ Metric.ball (0 : ℝ × ℝ) (r₁ / 4), vCut (R1D y) = -R1D (vCut y) := by
    intro y hy
    have hy' : R1D y ∈ Metric.ball (0 : ℝ × ℝ) (r₁ / 4) := by
      simpa [Metric.mem_ball, dist_zero_right, hR1D_iso] using hy
    rw [hvCut_eq (R1D y) (Metric.ball_subset_closedBall hy'),
      hvCut_eq y (Metric.ball_subset_closedBall hy)]
    ext <;> simp [vPlus, R1D]
  have hev_all : ∀ᶠ ρ in nhds (0 : ℝ),
      |ρ| < ρ₁ ∧ 0 < τPlus ρ ∧ τPlus ρ < τ₀ + 1 ∧ M ρ (τPlus ρ) = 0 := by
    have h1 : ∀ᶠ ρ in nhds (0 : ℝ), |ρ| < ρ₁ := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ₁] with ρ hρ
      simpa [Metric.mem_ball, Real.dist_eq] using hρ
    have h2 : ∀ᶠ ρ in nhds (0 : ℝ), τPlus ρ ∈ Set.Ioo 0 (τ₀ + 1) :=
      hτPlus_cd2.continuousAt.eventually (by rw [hτPlus0]; exact Ioo_mem_nhds hτ₀_pos (by linarith))
    filter_upwards [h1, h2, hev_M] with ρ hρ1 hρ2 hρ3
    exact ⟨hρ1, hρ2.1, hρ2.2, hρ3⟩
  let ξ₁ : ℝ → ℝ := fun ρ ↦ ξ ρ (τPlus ρ)
  have hξ₁0 : ξ₁ 0 = 0 := by dsimp [ξ₁, ξ]; rw [hτPlus0, hΦ0 τ₀]
  have hdξ₁_0 : HasDerivAt ξ₁ (-1) 0 := by
    have hξ_diff : Differentiable ℝ (Function.uncurry ξ) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).differentiable.comp hΦ_diff
    have hd_comp : HasDerivAt (Function.uncurry ξ ∘ fun ρ : ℝ ↦ (ρ, τPlus ρ))
        (fderiv ℝ (Function.uncurry ξ) (0, τPlus 0) (1, deriv τPlus 0)) 0 :=
      (hξ_diff (0, τPlus 0)).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_id (0 : ℝ)).prodMk (hτPlus_cd2.differentiableAt (by decide)).hasDerivAt)
    refine (show HasDerivAt ξ₁ _ 0 from hd_comp).congr_deriv ?_
    have h_decomp : ((1 : ℝ), deriv τPlus 0) =
        ((1 : ℝ), (0 : ℝ)) + deriv τPlus 0 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hτPlus0, h_decomp, map_add, map_smul, smul_eq_mul, partial_fst_zero_eq_deriv hξ_diff τ₀,
      partial_snd_zero_eq_zero hξ_diff (y₀ := τ₀) (v := 1) (c := 0) fun _ ↦ by simp [ξ, hΦ0 _]]
    have h1 : HasDerivAt (fun ρ ↦ ξ ρ τ₀) ((deriv (fun ρ ↦ Φ ρ τ₀) 0).1) 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0
        ((hΦ_diff.comp (differentiable_id.prodMk (differentiable_const τ₀))) 0).hasDerivAt
    rw [h1.deriv, hlin_sol τ₀, show Ωplus * τ₀ = Real.pi from mul_div_cancel₀ Real.pi hΩ_pos.ne']
    simp
  have hev_iff_comp : ∀ᶠ ρ in nhds (0 : ℝ), M (ξ₁ ρ) (τPlus ρ) = 0 ↔ τPlus (ξ₁ ρ) = τPlus ρ := by
    have h1 : Tendsto ξ₁ (nhds 0) (nhds 0) := by simpa [hξ₁0] using hdξ₁_0.continuousAt.tendsto
    have h2 : Tendsto τPlus (nhds 0) (nhds τ₀) := by
      simpa [hτPlus0] using hτPlus_cd2.continuousAt.tendsto
    exact (h1.prodMk_nhds h2).eventually hev_iff
  have hev_ne : ∀ᶠ ρ in nhds (0 : ℝ), ρ ≠ 0 → ξ₁ ρ ≠ 0 := by
    have hne : ∀ᶠ ρ in nhdsWithin (0 : ℝ) {0}ᶜ, slope ξ₁ 0 ρ ≠ 0 :=
      hdξ₁_0.tendsto_slope.eventually (isOpen_ne.mem_nhds (by norm_num))
    rw [eventually_nhdsWithin_iff] at hne
    filter_upwards [hne] with ρ hρ hρ0 h0
    apply hρ (Set.mem_compl_singleton_iff.mpr hρ0); simp [slope, h0, hξ₁0]
  have hhalf_props : ∀ ρ : ℝ,
      |ρ| < ρ₁ ∧ 0 < τPlus ρ ∧ τPlus ρ < τ₀ + 1 ∧ M ρ (τPlus ρ) = 0 →
      Function.Periodic (Φ ρ) (2 * τPlus ρ) ∧ ∀ t : ℝ, Φ ρ t ∈ Metric.ball 0 (r₁ / 4) := by
    intro ρ ⟨hρ1, hτpos, hτlt, hMρ⟩
    have hmid : R1D (Φ ρ (τPlus ρ)) = Φ ρ (τPlus ρ) := by
      have hp0 : pξ ρ (τPlus ρ) = 0 := by
        rw [show pξ ρ (τPlus ρ) = ρ * M ρ (τPlus ρ) from hpξ_fac ρ (τPlus ρ), hMρ, mul_zero]
      ext <;> simp [R1D, pξ, hp0]
    have hball_seg : ∀ s ∈ Set.Icc (0 : ℝ) (τPlus ρ),
        ODE.globalSolution vCut hvK (ρ, 0) s ∈ Metric.ball 0 (r₁ / 4) := fun s hs ↦ by
      rw [Metric.mem_ball, dist_zero_right]; exact htube ρ hρ1 s ⟨hs.1, hs.2.trans hτlt.le⟩
    have hrev := periodic_of_halfPeriod_reversal hvK R1D hR1D_inv hR1D_iso
      hτpos (by ext <;> simp [R1D]) (by ext <;> simp [R1D]) hball_seg hmid hR1D_vf
    exact ⟨hrev.1, hrev.2.1⟩
  have hev_even : ∀ᶠ ρ in nhds (0 : ℝ), τPlus (ξ₁ ρ) = τPlus ρ := by
    filter_upwards [hev_all, hev_iff_comp, hev_ne] with ρ hρ hiff hne0
    rw [← hiff]
    by_cases hρ0 : ρ = 0
    · subst hρ0; simp [hξ₁0, hτPlus0, hM_base]
    · have hpt : Φ ρ (τPlus ρ) = (ξ₁ ρ, 0) := by
        have hp0 : pξ ρ (τPlus ρ) = 0 := by
          rw [show pξ ρ (τPlus ρ) = ρ * M ρ (τPlus ρ) from hpξ_fac ρ (τPlus ρ), hρ.2.2.2, mul_zero]
        ext <;> simp [ξ₁, ξ, pξ, hp0]
      have hpξ_zero : pξ (ξ₁ ρ) (τPlus ρ) = 0 := by
        have hstep : Φ (ξ₁ ρ) (τPlus ρ) = Φ ρ (2 * τPlus ρ) := by
          calc Φ (ξ₁ ρ) (τPlus ρ) = ODE.globalSolution vCut hvK (Φ ρ (τPlus ρ)) (τPlus ρ) := by
                simp [Φ, hpt]
            _ = Φ ρ (τPlus ρ + τPlus ρ) := (ODE.globalSolution_add vCut hvK (ρ, 0) _ _).symm
            _ = Φ ρ (2 * τPlus ρ) := by ring_nf
        dsimp [pξ]; rw [hstep, show Φ ρ (2 * τPlus ρ) = Φ ρ 0 by simpa using (hhalf_props ρ hρ).1 0]
        simp [Φ]
      have hfac1 : pξ (ξ₁ ρ) (τPlus ρ) = ξ₁ ρ * M (ξ₁ ρ) (τPlus ρ) := hpξ_fac (ξ₁ ρ) (τPlus ρ)
      rw [hfac1] at hpξ_zero
      exact (mul_eq_zero.mp hpξ_zero).resolve_left (hne0 hρ0)
  have hdτ0 : deriv τPlus 0 = 0 := by
    have hdτ := (hτPlus_cd2.differentiableAt (by decide)).hasDerivAt
    have hdτ' : HasDerivAt τPlus (deriv τPlus 0) (ξ₁ 0) := by rwa [hξ₁0]
    linarith [((hdτ'.comp 0 hdξ₁_0).congr_of_eventuallyEq
      (hev_even.mono fun _ h ↦ h.symm)).unique hdτ]
  obtain ⟨r₂, hr₂, C₂, hC₂, hτ_quad⟩ := exists_quad_bound_of_contDiffAt hτPlus_cd2 hτPlus0 hdτ0
  obtain ⟨r₃, hr₃, hball3⟩ := Metric.eventually_nhds_iff_ball.mp hev_all
  let ρ₀ := min r₂ r₃
  have hmem3 : ∀ {ρ : ℝ}, |ρ| < ρ₀ → ρ ∈ Metric.ball (0 : ℝ) r₃ := fun hρ ↦ by
    simpa [Metric.mem_ball, Real.dist_eq] using hρ.trans_le (min_le_right _ _)
  refine ⟨ρ₀, fun ρ ↦ 2 * τPlus ρ, ξ, pξ, lt_min hr₂ hr₃, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ; linarith [(hball3 ρ (hmem3 hρ)).2.1]
  · intro ρ hρ t
    have hall := (hhalf_props ρ (hball3 ρ (hmem3 hρ))).2 t
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hall
    dsimp [ξ]; dsimp [r₁] at hall hr₁
    linarith [le_max_left |(Φ ρ t).1| |(Φ ρ t).2|]
  · intro ρ _; simp [ξ, pξ, Φ]
  · intro ρ hρ t
    have hall := (hhalf_props ρ (hball3 ρ (hmem3 hρ))).2 t
    have hsol := ODE.hasDerivAt_globalSolution vCut hvK (ρ, 0) t
    rw [hvCut_eq (Φ ρ t) (Metric.ball_subset_closedBall hall)] at hsol
    exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hsol,
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hsol⟩
  · intro ρ hρ
    have hper := (hhalf_props ρ (hball3 ρ (hmem3 hρ))).1
    exact ⟨fun t ↦ congrArg Prod.fst (hper t), fun t ↦ congrArg Prod.snd (hper t)⟩
  · refine ⟨2 * C₂, by positivity, fun ρ hρ ↦ ?_⟩
    have hb := hτ_quad ρ (hρ.trans_le (min_le_left _ _))
    simp only [zero_mul, add_zero] at hb
    calc |2 * τPlus ρ - 2 * Real.pi / Ωplus| = 2 * |τPlus ρ - τ₀| := by
          rw [show 2 * τPlus ρ - 2 * Real.pi / Ωplus = 2 * (τPlus ρ - τ₀) by dsimp [τ₀]; ring,
            abs_mul, abs_of_pos (by norm_num)]
      _ ≤ 2 * (C₂ * ρ ^ 2) := mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = (2 * C₂) * ρ ^ 2 := by ring

/-- **Lyapunov-center periodic orbit family along $e_+$**:
for $\gamma > 0$, $\sigma_1^2 = \sigma_2^2 = 1$, an equilibrium radius $z_e$ with
$\Omega_+^2 = 8 + 12\kappa z_e > 0$ ($\Omega_+ = \sqrt{\Omega_+^2} > 0$), there exist $\rho_0 > 0$,
a smooth family of turning-point initial conditions
$z_{0,+}(\rho) = (\sigma_1\sqrt{z_e} + \rho/\sqrt{2},\, \sigma_2\sqrt{z_e} + \chi\rho/\sqrt{2},
0, 0)$ (with $O(\rho^2)$ transverse component $0$), periods $T_+(\rho) > 0$, and trajectories
$\gamma_\rho(t)$ solving Hamilton's equations for `ttwHamiltonian γ κ` inside `quadrant σ₁ σ₂`
such that $\gamma_\rho(0) = z_{0,+}(\rho)$, $\gamma_\rho$ is $T_+(\rho)$-periodic,
$T_+(\rho) = 2\pi/\Omega_+ + O(\rho^2)$, $H(z_{0,+}(\rho)) = E_e + O(\rho^2)$, and
$z_{0,+}(\rho) \to z_{\mathrm{eq}}(\sigma_1, \sigma_2, z_e)$ as $\rho \to 0$. -/
theorem exists_lyapunov_plus_family {γ κ σ₁ σ₂ ze : ℝ} (hγ : 0 < γ)
    (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) (heq : IsEquilibriumRadius γ κ ze)
    (hΩ : 0 < normalFreqSqPlus κ ze) :
    let Ωplus := Real.sqrt (normalFreqSqPlus κ ze)
    ∃ (ρ₀ : ℝ) (Tplus : ℝ → ℝ) (γfamily : ℝ → ℝ → PhaseSpace),
      0 < ρ₀ ∧
      (∀ ρ, |ρ| < ρ₀ → 0 < Tplus ρ) ∧
      (∀ ρ, |ρ| < ρ₀ → ∀ t, γfamily ρ t ∈ quadrant σ₁ σ₂) ∧
      (∀ ρ, |ρ| < ρ₀ → γfamily ρ 0 = diagBranchLift σ₁ σ₂ ze ρ 0) ∧
      (∀ ρ, |ρ| < ρ₀ → ∀ t,
        HasDerivAt (γfamily ρ)
          (symplecticForm.hamiltonianVectorField (ttwHamiltonian γ κ) (γfamily ρ t)) t) ∧
      (∀ ρ, |ρ| < ρ₀ → Function.Periodic (γfamily ρ) (Tplus ρ)) ∧
      (∃ C > 0, ∀ ρ, |ρ| < ρ₀ → |Tplus ρ - 2 * Real.pi / Ωplus| ≤ C * ρ ^ 2) ∧
      (∃ C > 0, ∀ ρ, |ρ| < ρ₀ →
        |ttwHamiltonian γ κ (γfamily ρ 0) - equilibriumEnergy γ κ ze| ≤ C * ρ ^ 2) ∧
      Tendsto (fun ρ ↦ γfamily ρ 0) (nhds 0) (nhds (eqPoint σ₁ σ₂ ze)) := by
  intro Ωplus
  obtain ⟨ρ₀, Tplus, ξfam, pξfam, hρ₀, hTpos, hξball, hinit, hode, hper, hTbound⟩ :=
    exists_lyapunov_plus_reduced_family hσ₁ ⟨heq.1, heq.2⟩ hΩ
  let γfamily : ℝ → ℝ → PhaseSpace := fun ρ t ↦
    diagBranchLift σ₁ σ₂ ze (ξfam ρ t) (pξfam ρ t)
  refine ⟨ρ₀, Tplus, γfamily, hρ₀, hTpos, ?_, ?_, ?_, ?_, hTbound, ?_, ?_⟩
  · exact fun ρ hρ t ↦ diagBranchLift_mem_quadrant hσ₁ hσ₂ heq.1 (hξball ρ hρ t)
  · intro ρ hρ; obtain ⟨hξ0, hp0⟩ := hinit ρ hρ; simp [γfamily, hξ0, hp0]
  · intro ρ hρ t
    exact diagBranchLift_is_hamiltonian_orbit hσ₁ hσ₂
      (fun s ↦ quadrant_subset_barrierFreeDomain
        (diagBranchLift_mem_quadrant hσ₁ hσ₂ heq.1 (hξball ρ hρ s)))
      (fun s ↦ (hode ρ hρ s).1) (fun s ↦ (hode ρ hρ s).2) t
  · intro ρ hρ t; obtain ⟨hper1, hper2⟩ := hper ρ hρ; simp [γfamily, hper1 t, hper2 t]
  · have hze : 0 < ze := heq.1
    have h2_gt1 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hσ₁_abs : |σ₁| = 1 := by rcases sq_eq_one_iff.mp hσ₁ with rfl | rfl <;> simp
    have hσ₂_abs : |σ₂| = 1 := by rcases sq_eq_one_iff.mp hσ₂ with rfl | rfl <;> simp
    refine ⟨(|κ| + 32 * γ / ze ^ 3) * (3 * Real.sqrt ze * 1) ^ 2 + 1, by positivity, fun ρ hρ ↦ ?_⟩
    obtain ⟨hξ0, hp0⟩ := hinit ρ hρ
    have hρ_half : |ρ| < Real.sqrt ze / 2 := by
      simpa [hξ0] using hξball ρ hρ 0
    have hH_eq : ttwHamiltonian γ κ (γfamily ρ 0) =
        potential γ κ (posX (γfamily ρ 0)) (posY (γfamily ρ 0)) := by
      rw [ttwHamiltonian_eq_kinetic_add_potential]
      simp [γfamily, diagBranchLift, hp0]
    have hX_b : |posX (γfamily ρ 0) - σ₁ * Real.sqrt ze| ≤ 1 * |ρ| := by
      simp only [γfamily, hξ0, diagBranchLift, posX_mkPhase, add_sub_cancel_left, one_mul, abs_div,
        abs_of_pos (zero_lt_one.trans h2_gt1)]
      exact div_le_self (abs_nonneg ρ) h2_gt1.le
    have hY_b : |posY (γfamily ρ 0) - σ₂ * Real.sqrt ze| ≤ 1 * |ρ| := by
      simp only [γfamily, hξ0, diagBranchLift, posY_mkPhase, add_sub_cancel_left, one_mul, abs_div,
        abs_mul, hσ₁_abs, hσ₂_abs, abs_of_pos (zero_lt_one.trans h2_gt1)]
      exact div_le_self (abs_nonneg ρ) h2_gt1.le
    rw [hH_eq]
    exact (potential_sub_equilibriumEnergy_le hγ hσ₁ hσ₂ heq zero_le_one hX_b hY_b
      (hX_b.trans (by linarith)) (hY_b.trans (by linarith))).trans
      (by linarith [sq_nonneg ρ])
  · have hlim_lift : Tendsto (fun ρ : ℝ ↦ diagBranchLift σ₁ σ₂ ze ρ 0)
        (nhds 0) (nhds (eqPoint σ₁ σ₂ ze)) := by
      have heq_fun : (fun ρ : ℝ ↦ diagBranchLift σ₁ σ₂ ze ρ 0) =
          fun ρ ↦ (WithLp.toLp 2 ![σ₁ * Real.sqrt ze + ρ / Real.sqrt 2,
              σ₂ * Real.sqrt ze + (σ₁ * σ₂) * ρ / Real.sqrt 2],
            WithLp.toLp 2 ![(0 : ℝ), (0 : ℝ)]) := by
        funext ρ
        apply phaseSpace_ext <;>
          simp only [diagBranchLift, posX_mkPhase, posY_mkPhase, momX_mkPhase, momY_mkPhase,
            zero_div, mul_zero] <;>
          rfl
      have hcont : Continuous (fun ρ : ℝ ↦ diagBranchLift σ₁ σ₂ ze ρ 0) := by
        rw [heq_fun]
        have h1 : Continuous (fun ρ : ℝ ↦ ![σ₁ * Real.sqrt ze + ρ / Real.sqrt 2,
            σ₂ * Real.sqrt ze + (σ₁ * σ₂) * ρ / Real.sqrt 2]) :=
          continuous_pi fun i ↦ by fin_cases i <;> continuity
        exact ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
          h1).prodMk continuous_const
      simpa [diagBranchLift_zero] using hcont.tendsto (0 : ℝ)
    have hev_eq : (fun ρ ↦ γfamily ρ 0) =ᶠ[nhds (0 : ℝ)] fun ρ ↦ diagBranchLift σ₁ σ₂ ze ρ 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ₀] with ρ hρ
      have hρ' : |ρ| < ρ₀ := by simpa [Metric.mem_ball, Real.dist_eq] using hρ
      obtain ⟨hξ0, hp0⟩ := hinit ρ hρ'
      simp [γfamily, hξ0, hp0]
    exact hlim_lift.congr' hev_eq.symm

/-- Quadrant reflection
$(X, Y, P_X, P_Y) \mapsto (\sigma_1 X, \sigma_2 Y, \sigma_1 P_X, \sigma_2 P_Y)$ mapping the first
quadrant $(1, 1)$ onto `quadrant σ₁ σ₂` for $\sigma_1^2 = \sigma_2^2 = 1$. -/
def quadrantReflect (σ₁ σ₂ : ℝ) (z : PhaseSpace) : PhaseSpace :=
  mkPhase (σ₁ * posX z) (σ₂ * posY z) (σ₁ * momX z) (σ₂ * momY z)

@[simp] lemma posX_quadrantReflect (σ₁ σ₂ : ℝ) (z : PhaseSpace) :
    posX (quadrantReflect σ₁ σ₂ z) = σ₁ * posX z := posX_mkPhase ..
@[simp] lemma posY_quadrantReflect (σ₁ σ₂ : ℝ) (z : PhaseSpace) :
    posY (quadrantReflect σ₁ σ₂ z) = σ₂ * posY z := posY_mkPhase ..
@[simp] lemma momX_quadrantReflect (σ₁ σ₂ : ℝ) (z : PhaseSpace) :
    momX (quadrantReflect σ₁ σ₂ z) = σ₁ * momX z := momX_mkPhase ..
@[simp] lemma momY_quadrantReflect (σ₁ σ₂ : ℝ) (z : PhaseSpace) :
    momY (quadrantReflect σ₁ σ₂ z) = σ₂ * momY z := momY_mkPhase ..

private lemma quadrantReflect_mem_quadrant {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1)
    {z : PhaseSpace} (hz : z ∈ quadrant 1 1) :
    quadrantReflect σ₁ σ₂ z ∈ quadrant σ₁ σ₂ := by
  simp only [mem_quadrant, one_mul] at hz
  simp only [mem_quadrant, posX_quadrantReflect, posY_quadrantReflect]
  refine ⟨?_, ?_⟩
  · have : σ₁ * (σ₁ * posX z) = σ₁ ^ 2 * posX z := by ring
    rw [this, hσ₁, one_mul]; exact hz.1
  · have : σ₂ * (σ₂ * posY z) = σ₂ ^ 2 * posY z := by ring
    rw [this, hσ₂, one_mul]; exact hz.2

private def quadrantReflectCLM (σ₁ σ₂ : ℝ) : PhaseSpace →L[ℝ] PhaseSpace :=
  let lin : PhaseSpace →ₗ[ℝ] PhaseSpace :=
    { toFun := quadrantReflect σ₁ σ₂
      map_add' := fun a b ↦ by
        apply phaseSpace_ext <;>
          simp only [posX_quadrantReflect, posY_quadrantReflect, momX_quadrantReflect,
            momY_quadrantReflect, posX_add, posY_add, momX_add, momY_add] <;>
          ring
      map_smul' := fun r a ↦ by
        apply phaseSpace_ext <;>
          simp only [posX_quadrantReflect, posY_quadrantReflect, momX_quadrantReflect,
            momY_quadrantReflect, posX_smul, posY_smul, momX_smul, momY_smul,
            RingHom.id_apply] <;>
          ring }
  lin.toContinuousLinearMap

@[simp] private lemma posX_diagRotationInv (w : PhaseSpace) :
    posX (diagRotationInv w) = (posX w + posY w) / Real.sqrt 2 := posX_mkPhase ..
@[simp] private lemma posY_diagRotationInv (w : PhaseSpace) :
    posY (diagRotationInv w) = (posX w - posY w) / Real.sqrt 2 := posY_mkPhase ..
@[simp] private lemma momX_diagRotationInv (w : PhaseSpace) :
    momX (diagRotationInv w) = (momX w + momY w) / Real.sqrt 2 := momX_mkPhase ..
@[simp] private lemma momY_diagRotationInv (w : PhaseSpace) :
    momY (diagRotationInv w) = (momX w - momY w) / Real.sqrt 2 := momY_mkPhase ..

private def diagRotationInvCLM : PhaseSpace →L[ℝ] PhaseSpace :=
  let lin : PhaseSpace →ₗ[ℝ] PhaseSpace :=
    { toFun := diagRotationInv
      map_add' := fun a b ↦ by
        apply phaseSpace_ext <;>
          simp only [posX_diagRotationInv, posY_diagRotationInv, momX_diagRotationInv,
            momY_diagRotationInv, posX_add, posY_add, momX_add, momY_add] <;>
          ring
      map_smul' := fun r a ↦ by
        apply phaseSpace_ext <;>
          simp only [posX_diagRotationInv, posY_diagRotationInv, momX_diagRotationInv,
            momY_diagRotationInv, posX_smul, posY_smul, momX_smul, momY_smul,
            RingHom.id_apply] <;>
          ring }
  lin.toContinuousLinearMap

private lemma diagRotationInv_is_hamiltonian_orbit {γ κ : ℝ} {w : ℝ → PhaseSpace}
    (hw_mem : ∀ t, diagRotationInv (w t) ∈ barrierFreeDomain)
    (hdw : ∀ t, HasDerivAt w
      (symplecticForm.hamiltonianVectorField (diagHamiltonian γ κ) (w t)) t) :
    ∀ t, HasDerivAt (fun s ↦ diagRotationInv (w s))
      (symplecticForm.hamiltonianVectorField (ttwHamiltonian γ κ) (diagRotationInv (w t))) t := by
  intro t
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2_4 : Real.sqrt 2 ^ 4 = 4 := by linear_combination (Real.sqrt 2 ^ 2 + 2) * h2
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hw_sq : posX (w t) ^ 2 ≠ posY (w t) ^ 2 := by
    have hbf := hw_mem t
    simp only [mem_barrierFreeDomain, posX_diagRotationInv, posY_diagRotationInv, ne_eq,
      div_eq_zero_iff, hne, or_false] at hbf
    intro hsq
    rcases mul_eq_zero.mp (by linear_combination hsq :
        (posX (w t) + posY (w t)) * (posX (w t) - posY (w t)) = 0) with h1 | h2'
    · exact hbf.1 h1
    · exact hbf.2 h2'
  have hd_comp : HasDerivAt (fun s ↦ diagRotationInv (w s))
      (diagRotationInv (symplecticForm.hamiltonianVectorField (diagHamiltonian γ κ) (w t))) t :=
    diagRotationInvCLM.hasFDerivAt.comp_hasDerivAt t (hdw t)
  refine hd_comp.congr_deriv ?_
  rw [symplecticForm_hamiltonianVectorField_diagHamiltonian γ κ hw_sq,
    symplecticForm_hamiltonianVectorField_ttwHamiltonian γ κ (hw_mem t)]
  have hX_ne : posX (diagRotationInv (w t)) ≠ 0 := (hw_mem t).1
  have hY_ne : posY (diagRotationInv (w t)) ≠ 0 := (hw_mem t).2
  simp only [posX_diagRotationInv, posY_diagRotationInv] at hX_ne hY_ne
  have hsum_ne : posX (w t) + posY (w t) ≠ 0 := fun h0 ↦ hX_ne (by simp [h0])
  have hdiff_ne : posX (w t) - posY (w t) ≠ 0 := fun h0 ↦ hY_ne (by simp [h0])
  have hsub_ne : posX (w t) ^ 2 - posY (w t) ^ 2 ≠ 0 := sub_ne_zero.mpr hw_sq
  apply phaseSpace_ext <;>
    simp only [posX_diagRotationInv, posY_diagRotationInv, momX_diagRotationInv,
      momY_diagRotationInv, posX_mkPhase, posY_mkPhase, momX_mkPhase, momY_mkPhase] <;>
    · field_simp [hne, hsum_ne, hdiff_ne, hsub_ne]; rw [h2_4, h2]; ring

private lemma quadrantReflect_is_hamiltonian_orbit {γ κ σ₁ σ₂ : ℝ}
    (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) {z : ℝ → PhaseSpace}
    (hz_mem : ∀ t, z t ∈ barrierFreeDomain)
    (hdz : ∀ t, HasDerivAt z
      (symplecticForm.hamiltonianVectorField (ttwHamiltonian γ κ) (z t)) t) :
    ∀ t, HasDerivAt (fun s ↦ quadrantReflect σ₁ σ₂ (z s))
      (symplecticForm.hamiltonianVectorField (ttwHamiltonian γ κ)
        (quadrantReflect σ₁ σ₂ (z t))) t := by
  intro t
  have hσ₁_ne : σ₁ ≠ 0 := by rintro rfl; norm_num at hσ₁
  have hσ₂_ne : σ₂ ≠ 0 := by rintro rfl; norm_num at hσ₂
  have hz_mem' : quadrantReflect σ₁ σ₂ (z t) ∈ barrierFreeDomain :=
    ⟨mul_ne_zero hσ₁_ne (hz_mem t).1, mul_ne_zero hσ₂_ne (hz_mem t).2⟩
  have hd_comp : HasDerivAt (fun s ↦ quadrantReflect σ₁ σ₂ (z s))
       (quadrantReflect σ₁ σ₂
        (symplecticForm.hamiltonianVectorField (ttwHamiltonian γ κ) (z t))) t :=
    (quadrantReflectCLM σ₁ σ₂).hasFDerivAt.comp_hasDerivAt t (hdz t)
  refine hd_comp.congr_deriv ?_
  rw [symplecticForm_hamiltonianVectorField_ttwHamiltonian γ κ hz_mem',
    symplecticForm_hamiltonianVectorField_ttwHamiltonian γ κ (hz_mem t)]
  apply phaseSpace_ext <;>
    simp only [posX_quadrantReflect, posY_quadrantReflect, momX_quadrantReflect,
      momY_quadrantReflect, posX_mkPhase, posY_mkPhase, momX_mkPhase, momY_mkPhase]
  · rcases sq_eq_one_iff.mp hσ₁ with rfl | rfl <;> rcases sq_eq_one_iff.mp hσ₂ with rfl | rfl <;>
      field_simp [(hz_mem t).1] <;> ring
  · rcases sq_eq_one_iff.mp hσ₁ with rfl | rfl <;> rcases sq_eq_one_iff.mp hσ₂ with rfl | rfl <;>
      field_simp [(hz_mem t).2] <;> ring

/-- **Lyapunov-center periodic orbit family along $e_-$**:
for $\gamma > 0$, $\sigma_1^2 = \sigma_2^2 = 1$, an equilibrium radius $z_e$ with
$\Omega_-^2 = 8 + 4\kappa z_e > 0$ ($\Omega_- = \sqrt{\Omega_-^2} > 0$) satisfying the
Lyapunov-center nonresonance condition $\Omega_+^2 \neq 4 m^2 \Omega_-^2$ for all $m \in \mathbb{N}$
(automatically satisfied in both the nonresonant elliptic case and the saddle-center case
$\Omega_+^2 < 0$), there exist $\rho_0 > 0$, periods $T_-(\rho) > 0$, turning-point initial
conditions $z_{\mathrm{turn},-}(\rho)$, Poincaré-section crossings $z_{\mathrm{sec},-}(\rho)$,
and periodic Hamiltonian orbits $\gamma_\rho(t)$ of period $T_-(\rho)$ inside `quadrant σ₁ σ₂`
such that:
* $\gamma_\rho(0) = z_{\mathrm{turn},-}(\rho)$ has $P_X = P_Y = 0$,
  $X = \sigma_1\sqrt{z_e} + \rho/\sqrt{2} + O(\rho^2)$, and
  $Y = \sigma_2\sqrt{z_e} - \chi\rho/\sqrt{2} + O(\rho^2)$;
* $\gamma_\rho(3 T_-(\rho)/4) = z_{\mathrm{sec},-}(\rho)$ satisfies
  $u = \sqrt{2 z_e} + O(\rho^2)$, $v = 0$, $P_u = 0$, and $P_v = \Omega_-\rho + O(\rho^2)$
  when $\sigma_1 = \sigma_2 = 1$;
* $T_-(\rho) = 2\pi/\Omega_- + O(\rho^2)$ and $H(\gamma_\rho(0)) = E_e + O(\rho^2)$;
* $\gamma_\rho(0) \to z_{\mathrm{eq}}(\sigma_1, \sigma_2, z_e)$ as $\rho \to 0$. -/
theorem exists_lyapunov_minus_family {γ κ σ₁ σ₂ ze : ℝ} (hγ : 0 < γ)
    (hσ₁ : σ₁ ^ 2 = 1) (hσ₂ : σ₂ ^ 2 = 1) (heq : IsEquilibriumRadius γ κ ze)
    (hΩ : 0 < normalFreqSqMinus κ ze)
    (hnonres : ∀ m : ℕ, normalFreqSqPlus κ ze ≠ 4 * (m : ℝ) ^ 2 * normalFreqSqMinus κ ze) :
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
      Tendsto (fun ρ ↦ γfamily ρ 0) (nhds 0) (nhds (eqPoint σ₁ σ₂ ze)) := by
  intro Ωminus
  obtain ⟨ρ₁, T₁, wfamily, hρ₁, hTpos₁, hquad₁, hmom₁, ⟨C₁, hC₁, hturn₁⟩, hsec₁, hode₁, hper₁,
    ⟨CT, hCT, hTbound₁⟩, htend₁⟩ :=
    exists_lyapunov_minus_first_quadrant ⟨heq.1, heq.2⟩ hΩ hnonres
  have hσ₁_abs : |σ₁| = 1 := by rcases sq_eq_one_iff.mp hσ₁ with rfl | rfl <;> simp
  have hσ₂_abs : |σ₂| = 1 := by rcases sq_eq_one_iff.mp hσ₂ with rfl | rfl <;> simp
  have h2_gt1 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hze : 0 < ze := heq.1
  have hsqrt_ze : 0 < Real.sqrt ze := Real.sqrt_pos.mpr hze
  have hsqrt2ze : Real.sqrt (2 * ze) / Real.sqrt 2 = Real.sqrt ze := by
    rw [Real.sqrt_mul (by norm_num)]; field_simp [h2_ne]
  let C_init : ℝ := C₁ / Real.sqrt 2
  have hC_init : 0 < C_init := by dsimp [C_init]; positivity
  let C_lin : ℝ := C_init + 1
  let ρ₀ : ℝ := min (min ρ₁ 1) (Real.sqrt ze / (2 * C_lin))
  have hρ₀ : 0 < ρ₀ := lt_min (lt_min hρ₁ zero_lt_one) (by positivity)
  let Tminus : ℝ → ℝ := fun ρ ↦ T₁ (σ₁ * ρ)
  let γfamily : ℝ → ℝ → PhaseSpace := fun ρ t ↦
    quadrantReflect σ₁ σ₂ (diagRotationInv (wfamily (σ₁ * ρ) t))
  have hρ_map : ∀ {ρ : ℝ}, |ρ| < ρ₀ → |σ₁ * ρ| < ρ₁ := by
    intro ρ hρ; rw [abs_mul, hσ₁_abs, one_mul]
    exact hρ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hturn_xy : ∀ ρ, |ρ| < ρ₀ →
      |posX (γfamily ρ 0) - (σ₁ * Real.sqrt ze + ρ / Real.sqrt 2)| ≤ C_init * ρ ^ 2 ∧
      |posY (γfamily ρ 0) - (σ₂ * Real.sqrt ze - (σ₁ * σ₂) * ρ / Real.sqrt 2)| ≤
        C_init * ρ ^ 2 := by
    intro ρ hρ
    obtain ⟨hU, hV⟩ := hturn₁ (σ₁ * ρ) (hρ_map hρ)
    have hρ2 : (σ₁ * ρ) ^ 2 = ρ ^ 2 := by rw [mul_pow, hσ₁, one_mul]
    rw [hρ2] at hU
    refine ⟨?_, ?_⟩
    · have hX_eq : posX (γfamily ρ 0) - (σ₁ * Real.sqrt ze + ρ / Real.sqrt 2) =
          (σ₁ / Real.sqrt 2) * (posX (wfamily (σ₁ * ρ) 0) - Real.sqrt (2 * ze)) := by
        simp only [γfamily, posX_quadrantReflect, posX_diagRotationInv, hV]
        calc σ₁ * ((posX (wfamily (σ₁ * ρ) 0) + σ₁ * ρ) / Real.sqrt 2) -
              (σ₁ * Real.sqrt ze + ρ / Real.sqrt 2) =
            (σ₁ / Real.sqrt 2) * (posX (wfamily (σ₁ * ρ) 0) - Real.sqrt (2 * ze)) +
              (σ₁ * (Real.sqrt (2 * ze) / Real.sqrt 2) - σ₁ * Real.sqrt ze) +
              (σ₁ ^ 2 - 1) * (ρ / Real.sqrt 2) := by ring
          _ = (σ₁ / Real.sqrt 2) * (posX (wfamily (σ₁ * ρ) 0) - Real.sqrt (2 * ze)) := by
              rw [hsqrt2ze, hσ₁]; ring
      rw [hX_eq, abs_mul, abs_div, hσ₁_abs, abs_of_pos (zero_lt_one.trans h2_gt1)]
      calc 1 / Real.sqrt 2 * |posX (wfamily (σ₁ * ρ) 0) - Real.sqrt (2 * ze)| ≤
            1 / Real.sqrt 2 * (C₁ * ρ ^ 2) := mul_le_mul_of_nonneg_left hU (by positivity)
        _ = C_init * ρ ^ 2 := by dsimp [C_init]; ring
    · have hY_eq : posY (γfamily ρ 0) - (σ₂ * Real.sqrt ze - (σ₁ * σ₂) * ρ / Real.sqrt 2) =
          (σ₂ / Real.sqrt 2) * (posX (wfamily (σ₁ * ρ) 0) - Real.sqrt (2 * ze)) := by
        simp only [γfamily, posY_quadrantReflect, posY_diagRotationInv, hV]
        calc σ₂ * ((posX (wfamily (σ₁ * ρ) 0) - σ₁ * ρ) / Real.sqrt 2) -
              (σ₂ * Real.sqrt ze - (σ₁ * σ₂) * ρ / Real.sqrt 2) =
            (σ₂ / Real.sqrt 2) * (posX (wfamily (σ₁ * ρ) 0) - Real.sqrt (2 * ze)) +
              (σ₂ * (Real.sqrt (2 * ze) / Real.sqrt 2) - σ₂ * Real.sqrt ze) := by ring
          _ = (σ₂ / Real.sqrt 2) * (posX (wfamily (σ₁ * ρ) 0) - Real.sqrt (2 * ze)) := by
              rw [hsqrt2ze]; ring
      rw [hY_eq, abs_mul, abs_div, hσ₂_abs, abs_of_pos (zero_lt_one.trans h2_gt1)]
      calc 1 / Real.sqrt 2 * |posX (wfamily (σ₁ * ρ) 0) - Real.sqrt (2 * ze)| ≤
            1 / Real.sqrt 2 * (C₁ * ρ ^ 2) := mul_le_mul_of_nonneg_left hU (by positivity)
        _ = C_init * ρ ^ 2 := by dsimp [C_init]; ring
  refine ⟨ρ₀, Tminus, γfamily, hρ₀, fun ρ hρ ↦ hTpos₁ (σ₁ * ρ) (hρ_map hρ),
    fun ρ hρ t ↦ quadrantReflect_mem_quadrant hσ₁ hσ₂ (hquad₁ (σ₁ * ρ) (hρ_map hρ) t), ?_,
    ⟨C_init, hC_init, hturn_xy⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ; obtain ⟨hm1, hm2⟩ := hmom₁ (σ₁ * ρ) (hρ_map hρ); simp [γfamily, hm1, hm2]
  · rintro rfl rfl
    obtain ⟨C_sec, hC_sec, hsec_bound⟩ := hsec₁
    refine ⟨C_sec, hC_sec, fun ρ hρ ↦ ?_⟩
    have hρ' : |ρ| < ρ₁ := by simpa using hρ_map hρ
    have hw_eq : diagRotation (γfamily ρ (3 * Tminus ρ / 4)) = wfamily ρ (3 * T₁ ρ / 4) := by
      have hqr : quadrantReflect 1 1 (diagRotationInv (wfamily (1 * ρ) (3 * T₁ (1 * ρ) / 4))) =
          diagRotationInv (wfamily ρ (3 * T₁ ρ / 4)) := by
        apply phaseSpace_ext <;> simp [quadrantReflect]
      dsimp [γfamily, Tminus]; rw [hqr, diagRotation_diagRotationInv]
    dsimp only; rw [hw_eq]; exact hsec_bound ρ hρ'
  · intro ρ hρ t
    exact quadrantReflect_is_hamiltonian_orbit hσ₁ hσ₂
      (fun s ↦ quadrant_subset_barrierFreeDomain (hquad₁ (σ₁ * ρ) (hρ_map hρ) s))
      (diagRotationInv_is_hamiltonian_orbit
        (fun s ↦ quadrant_subset_barrierFreeDomain (hquad₁ (σ₁ * ρ) (hρ_map hρ) s))
        (hode₁ (σ₁ * ρ) (hρ_map hρ))) t
  · intro ρ hρ t; dsimp [γfamily, Tminus]; rw [hper₁ (σ₁ * ρ) (hρ_map hρ) t]
  · refine ⟨CT, hCT, fun ρ hρ ↦ ?_⟩
    have hρ2 : (σ₁ * ρ) ^ 2 = ρ ^ 2 := by rw [mul_pow, hσ₁, one_mul]
    have hb := hTbound₁ (σ₁ * ρ) (hρ_map hρ); rwa [hρ2] at hb
  · refine ⟨(|κ| + 32 * γ / ze ^ 3) * (3 * Real.sqrt ze * C_lin) ^ 2 + 1,
      by positivity, fun ρ hρ ↦ ?_⟩
    obtain ⟨hm1, hm2⟩ := hmom₁ (σ₁ * ρ) (hρ_map hρ)
    obtain ⟨hXb, hYb⟩ := hturn_xy ρ hρ
    have hρ_1 : |ρ| < 1 := hρ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hρ_half_b : |ρ| < Real.sqrt ze / (2 * C_lin) := hρ.trans_le (min_le_right _ _)
    have hdiv_le : |ρ / Real.sqrt 2| ≤ |ρ| := by
      rw [abs_div, abs_of_pos (zero_lt_one.trans h2_gt1)]
      exact div_le_self (abs_nonneg ρ) h2_gt1.le
    have hX_lin : |posX (γfamily ρ 0) - σ₁ * Real.sqrt ze| ≤ C_lin * |ρ| := by
      calc |posX (γfamily ρ 0) - σ₁ * Real.sqrt ze| =
            |(posX (γfamily ρ 0) - (σ₁ * Real.sqrt ze + ρ / Real.sqrt 2)) + ρ / Real.sqrt 2| := by
              ring_nf
        _ ≤ |posX (γfamily ρ 0) - (σ₁ * Real.sqrt ze + ρ / Real.sqrt 2)| + |ρ / Real.sqrt 2| :=
              abs_add_le _ _
        _ ≤ C_init * ρ ^ 2 + |ρ| := add_le_add hXb hdiv_le
        _ = C_init * |ρ| * |ρ| + |ρ| := by rw [mul_assoc, ← sq, sq_abs]
        _ ≤ C_init * 1 * |ρ| + |ρ| := by gcongr
        _ = C_lin * |ρ| := by dsimp [C_lin]; ring
    have hY_lin : |posY (γfamily ρ 0) - σ₂ * Real.sqrt ze| ≤ C_lin * |ρ| := by
      have hterm : |(σ₁ * σ₂) * ρ / Real.sqrt 2| ≤ |ρ| := by
        rw [abs_div, abs_mul, abs_mul, hσ₁_abs, hσ₂_abs, one_mul, one_mul,
          abs_of_pos (zero_lt_one.trans h2_gt1)]
        exact div_le_self (abs_nonneg ρ) h2_gt1.le
      calc |posY (γfamily ρ 0) - σ₂ * Real.sqrt ze| =
            |(posY (γfamily ρ 0) - (σ₂ * Real.sqrt ze - (σ₁ * σ₂) * ρ / Real.sqrt 2)) -
              (σ₁ * σ₂) * ρ / Real.sqrt 2| := by ring_nf
        _ ≤ |posY (γfamily ρ 0) - (σ₂ * Real.sqrt ze - (σ₁ * σ₂) * ρ / Real.sqrt 2)| +
              |(σ₁ * σ₂) * ρ / Real.sqrt 2| := abs_sub _ _
        _ ≤ C_init * ρ ^ 2 + |ρ| := add_le_add hYb hterm
        _ = C_init * |ρ| * |ρ| + |ρ| := by rw [mul_assoc, ← sq, sq_abs]
        _ ≤ C_init * 1 * |ρ| + |ρ| := by gcongr
        _ = C_lin * |ρ| := by dsimp [C_lin]; ring
    have hClin_le : C_lin * |ρ| ≤ Real.sqrt ze / 2 := by
      have hC_ne : C_lin ≠ 0 := by positivity
      calc C_lin * |ρ| ≤ C_lin * (Real.sqrt ze / (2 * C_lin)) :=
            mul_le_mul_of_nonneg_left hρ_half_b.le (by positivity)
        _ = Real.sqrt ze / 2 := by field_simp [hC_ne]
    have hH_eq : ttwHamiltonian γ κ (γfamily ρ 0) =
        potential γ κ (posX (γfamily ρ 0)) (posY (γfamily ρ 0)) := by
      rw [ttwHamiltonian_eq_kinetic_add_potential]; simp [γfamily, hm1, hm2]
    rw [hH_eq]
    exact (potential_sub_equilibriumEnergy_le hγ hσ₁ hσ₂ heq (by positivity) hX_lin hY_lin
      (hX_lin.trans hClin_le) (hY_lin.trans hClin_le)).trans (by linarith [sq_nonneg ρ])
  · have hlim_mul : Tendsto (fun ρ : ℝ ↦ σ₁ * ρ) (nhds 0) (nhds 0) := by
      simpa using (tendsto_const_nhds (x := σ₁)).mul (tendsto_id (x := nhds (0 : ℝ)))
    have hlim_q : Tendsto (fun ρ ↦ γfamily ρ 0) (nhds 0)
        (nhds (quadrantReflect σ₁ σ₂ (diagRotationInv (mkPhase (Real.sqrt (2 * ze)) 0 0 0)))) :=
      (quadrantReflectCLM σ₁ σ₂).continuous.continuousAt.tendsto.comp
        (diagRotationInvCLM.continuous.continuousAt.tendsto.comp (htend₁.comp hlim_mul))
    have heq_pt : quadrantReflect σ₁ σ₂ (diagRotationInv (mkPhase (Real.sqrt (2 * ze)) 0 0 0)) =
        eqPoint σ₁ σ₂ ze := by
      apply phaseSpace_ext <;> simp only [posX_quadrantReflect, posY_quadrantReflect,
        momX_quadrantReflect, momY_quadrantReflect, posX_diagRotationInv, posY_diagRotationInv,
        momX_diagRotationInv, momY_diagRotationInv, eqPoint, posX_mkPhase, posY_mkPhase,
        momX_mkPhase, momY_mkPhase, add_zero, sub_zero, zero_div, mul_zero, hsqrt2ze]
    rwa [heq_pt] at hlim_q

/-! ### 4. Joint non-vacuity witnesses in elliptic and saddle-center regimes -/

/-- Joint non-vacuity witness in the elliptic regime ($\gamma = 2, \kappa = 1, z_e = 1,
\sigma_1 = \sigma_2 = 1$): `IsEquilibriumRadius 2 1 1` holds with strictly positive nonresonant
squared normal frequencies $\Omega_+^2 = 20$ and $\Omega_-^2 = 12$ ($n^2 \Omega_+^2 \neq \Omega_-^2$
and $n^2 \Omega_-^2 \neq \Omega_+^2$ for all $n \ge 1$), so both `exists_lyapunov_plus_family`
and `exists_lyapunov_minus_family` apply simultaneously at `eqPoint 1 1 1`. -/
theorem exists_lyapunov_families_elliptic_example :
    IsEquilibriumRadius 2 1 1 ∧ normalFreqSqPlus 1 1 = 20 ∧ normalFreqSqMinus 1 1 = 12 ∧
    (∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 2 * normalFreqSqPlus 1 1 ≠ normalFreqSqMinus 1 1) ∧
    (∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 2 * normalFreqSqMinus 1 1 ≠ normalFreqSqPlus 1 1) ∧
    ∃ (ρ₀ : ℝ) (Tplus Tminus : ℝ → ℝ) (γplus γminus : ℝ → ℝ → PhaseSpace), 0 < ρ₀ ∧
      (∀ ρ, |ρ| < ρ₀ → 0 < Tplus ρ ∧ 0 < Tminus ρ ∧
        (∀ t, γplus ρ t ∈ quadrant 1 1 ∧ γminus ρ t ∈ quadrant 1 1) ∧
        (∀ t, HasDerivAt (γplus ρ)
          (symplecticForm.hamiltonianVectorField (ttwHamiltonian 2 1) (γplus ρ t)) t) ∧
        (∀ t, HasDerivAt (γminus ρ)
          (symplecticForm.hamiltonianVectorField (ttwHamiltonian 2 1) (γminus ρ t)) t) ∧
        Function.Periodic (γplus ρ) (Tplus ρ) ∧ Function.Periodic (γminus ρ) (Tminus ρ)) ∧
      Tendsto (fun ρ ↦ γplus ρ 0) (nhds 0) (nhds (eqPoint 1 1 1)) ∧
      Tendsto (fun ρ ↦ γminus ρ 0) (nhds 0) (nhds (eqPoint 1 1 1)) := by
  have heq : IsEquilibriumRadius 2 1 1 := ⟨by norm_num, by norm_num⟩
  have hΩp : normalFreqSqPlus 1 1 = 20 := by norm_num [normalFreqSqPlus]
  have hΩm : normalFreqSqMinus 1 1 = 12 := by norm_num [normalFreqSqMinus]
  have hnr1 : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 2 * normalFreqSqPlus 1 1 ≠ normalFreqSqMinus 1 1 := by
    intro n hn h0; rw [hΩp, hΩm] at h0; nlinarith [Nat.one_le_cast (α := ℝ) |>.mpr hn]
  have hnr2 : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 2 * normalFreqSqMinus 1 1 ≠ normalFreqSqPlus 1 1 := by
    intro n hn h0; rw [hΩm, hΩp] at h0
    rcases eq_or_lt_of_le hn with rfl | hgt
    · norm_num at h0
    · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hgt
      nlinarith
  have hnr_m : ∀ m : ℕ, normalFreqSqPlus 1 1 ≠ 4 * (m : ℝ) ^ 2 * normalFreqSqMinus 1 1 := by
    intro m h0; rcases eq_or_ne m 0 with rfl | hm0
    · rw [hΩp] at h0; norm_num at h0
    · have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hm0)
      rw [hΩp, hΩm] at h0; nlinarith
  obtain ⟨ρ₁, Tplus, γplus, hρ₁, hTp, hqp, _, hode_p, hper_p, _, _, htend_p⟩ :=
    exists_lyapunov_plus_family (σ₁ := 1) (σ₂ := 1)
      (by norm_num) (by norm_num) (by norm_num) heq (by linarith)
  obtain ⟨ρ₂, Tminus, γminus, hρ₂, hTm, hqm, _, _, _, hode_m, hper_m, _, _, htend_m⟩ :=
    exists_lyapunov_minus_family (σ₁ := 1) (σ₂ := 1)
      (by norm_num) (by norm_num) (by norm_num) heq (by linarith) hnr_m
  refine ⟨heq, hΩp, hΩm, hnr1, hnr2, min ρ₁ ρ₂, Tplus, Tminus, γplus, γminus, lt_min hρ₁ hρ₂,
    fun ρ hρ ↦ ?_, htend_p, htend_m⟩
  have h1 := hρ.trans_le (min_le_left _ _); have h2 := hρ.trans_le (min_le_right _ _)
  exact ⟨hTp ρ h1, hTm ρ h2, fun t ↦ ⟨hqp ρ h1 t, hqm ρ h2 t⟩,
    hode_p ρ h1, hode_m ρ h2, hper_p ρ h1, hper_m ρ h2⟩

/-- Joint non-vacuity witness in the saddle-center regime ($\gamma = 1, \kappa = -3/8, z_e = 2,
\sigma_1 = \sigma_2 = 1$): `IsEquilibriumRadius 1 (-3 / 8) 2` holds with $\Omega_+^2 = -1 < 0$
and $\Omega_-^2 = 5 > 0$, satisfying nonresonance $n^2 \Omega_-^2 \neq \Omega_+^2$ for all
$n \ge 1$, so `exists_lyapunov_minus_family` yields a small-amplitude periodic orbit family along
$e_-$ at the saddle-center equilibrium `eqPoint 1 1 2`. -/
theorem exists_lyapunov_minus_saddleCenter_example :
    IsEquilibriumRadius 1 (-3 / 8) 2 ∧ normalFreqSqPlus (-3 / 8) 2 = -1 ∧
    normalFreqSqMinus (-3 / 8) 2 = 5 ∧
    (∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 2 * normalFreqSqMinus (-3 / 8) 2 ≠
      normalFreqSqPlus (-3 / 8) 2) ∧
    ∃ (ρ₀ : ℝ) (Tminus : ℝ → ℝ) (γminus : ℝ → ℝ → PhaseSpace), 0 < ρ₀ ∧
      (∀ ρ, |ρ| < ρ₀ → 0 < Tminus ρ ∧ (∀ t, γminus ρ t ∈ quadrant 1 1) ∧
        (∀ t, HasDerivAt (γminus ρ)
          (symplecticForm.hamiltonianVectorField (ttwHamiltonian 1 (-3 / 8)) (γminus ρ t)) t) ∧
        Function.Periodic (γminus ρ) (Tminus ρ)) ∧
      Tendsto (fun ρ ↦ γminus ρ 0) (nhds 0) (nhds (eqPoint 1 1 2)) := by
  have heq : IsEquilibriumRadius 1 (-3 / 8) 2 := ⟨by norm_num, by norm_num⟩
  have hΩp : normalFreqSqPlus (-3 / 8) 2 = -1 := by norm_num [normalFreqSqPlus]
  have hΩm : normalFreqSqMinus (-3 / 8) 2 = 5 := by norm_num [normalFreqSqMinus]
  have hnr : ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) ^ 2 * normalFreqSqMinus (-3 / 8) 2 ≠ normalFreqSqPlus (-3 / 8) 2 := by
    intro n _ h0; rw [hΩm, hΩp] at h0; nlinarith [sq_nonneg (n : ℝ)]
  have hnr_m : ∀ m : ℕ,
      normalFreqSqPlus (-3 / 8) 2 ≠ 4 * (m : ℝ) ^ 2 * normalFreqSqMinus (-3 / 8) 2 := by
    intro m h0; rw [hΩp, hΩm] at h0; nlinarith [sq_nonneg (m : ℝ)]
  obtain ⟨ρ₀, Tminus, γminus, hρ₀, hTm, hqm, _, _, _, hode_m, hper_m, _, _, htend_m⟩ :=
    exists_lyapunov_minus_family (σ₁ := 1) (σ₂ := 1)
      (by norm_num) (by norm_num) (by norm_num) heq (by linarith) hnr_m
  exact ⟨heq, hΩp, hΩm, hnr, ρ₀, Tminus, γminus, hρ₀,
    fun ρ hρ ↦ ⟨hTm ρ hρ, hqm ρ hρ, hode_m ρ hρ, hper_m ρ hρ⟩, htend_m⟩

end Papers.arxiv_2606_22322
