module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jielin Yang, Guosheng Fu, "An
   entropy-stable oscillation-eliminating dgsem for the euler equations on curvilinear meshes",
   arXiv:2602.16732 (v1), https://arxiv.org/abs/2602.16732. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.EntropyPair
public import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ideal-Gas Entropy Structure of the 2D Compressible Euler Equations

Formalization of Section 2.1 of Jielin Yang and Guosheng Fu, *An Entropy-Stable
Oscillation-Eliminating DGSEM for the Euler Equations on Curvilinear Meshes*
(`arXiv:2602.16732v1`), bridged directly to the canonical multi-dimensional carriers
`CompressibleEuler.*` in `PaperLib.Analysis.CompressibleEuler.EntropyPair` and
`NumericalAnalysis.SummationByParts.fluxPotential`:

1. **2D conservative states, primitives, and fluxes**:
   `eulerAdmissible2D`, `eulerVelX`, `eulerVelY`, `eulerPressure2D`, `eulerInternalEnergy2D`,
   `eulerBeta2D`, `eulerSoundSpeedSq2D`, `eulerSoundSpeed2D`, `eulerFlux2DX`, `eulerFlux2DY`.
2. **Ideal-gas entropy pair, entropy variables, and potentials**:
   `specificEntropy2D`, `eulerEntropy2D`, `eulerEntropyFlux2DX`, `eulerEntropyFlux2DY`,
   `eulerEntropyVar2D`, `eulerEntropyPotential2DX`, `eulerEntropyPotential2DY`, strict convexity
   `strictConvexOn_eulerEntropy2D`, Fréchet derivative `hasFDerivAt_eulerEntropy2D`,
   entropy-flux compatibility `hasFDerivAt_eulerEntropyFlux2DX`/`2DY`, and potential identity
   `fluxPotential_euler2DX_eq`/`2DY_eq`.
3. **Source Erratum 1 (`main_V2.tex` `\eqref{entrx}`, L456–465)**:
   `printedEntropyVar2D` uses $c^2 = \gamma p / \rho$ instead of $p / \rho = c^2 / \gamma =
   1 / (2\beta)$, introducing a spurious factor of $1 / \gamma$ in every velocity and pressure
   entry. Refuted under all standing hypotheses (`1 < γ`, `U ∈ eulerAdmissible2D`) in
   `erratum1_printedEntropyVar_last_ne`, `erratum1_printedEntropyVar_ne_grad`, and the explicit
   air-state witness `erratum1_witness_air` using only standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_16732

/-! ### 1. 2D Conservative State Space, Primitives, and Fluxes -/

private lemma consToFin_eq_vec (W : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    CompressibleEuler.consToFin (d := 2) W = ![W.1, W.2.1 0, W.2.1 1, W.2.2] := by
  ext k; fin_cases k
  · exact CompressibleEuler.consToFin_zero_idx W
  · exact CompressibleEuler.consToFin_momentum_idx W 0
  · exact CompressibleEuler.consToFin_momentum_idx W 1
  · exact CompressibleEuler.consToFin_last_idx W

private lemma finToCons_mom0 (U : Fin 4 → ℝ) :
    (CompressibleEuler.finToCons (d := 2) U).2.1 0 = U 1 :=
  CompressibleEuler.finToCons_momentum_apply U 0

private lemma finToCons_mom1 (U : Fin 4 → ℝ) :
    (CompressibleEuler.finToCons (d := 2) U).2.1 1 = U 2 :=
  CompressibleEuler.finToCons_momentum_apply U 1

private lemma finToCons_energy2 (U : Fin 4 → ℝ) :
    (CompressibleEuler.finToCons (d := 2) U).2.2 = U 3 :=
  CompressibleEuler.finToCons_energy U

private lemma norm_sq_finToCons_mom (U : Fin 4 → ℝ) :
    ‖(CompressibleEuler.finToCons (d := 2) U).2.1‖ ^ 2 = U 1 ^ 2 + U 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, finToCons_mom0, finToCons_mom1]; ring

/-- Physically admissible conservative state space in 2D: $\rho > 0$ and
$E - (m_1^2 + m_2^2) / (2\rho) > 0$. -/
def eulerAdmissible2D : Set (Fin 4 → ℝ) :=
  {U | CompressibleEuler.finToCons (d := 2) U ∈ CompressibleEuler.eulerAdmissibleSet 2}

theorem eulerAdmissible2D_def :
    eulerAdmissible2D =
      {U | CompressibleEuler.finToCons (d := 2) U ∈ CompressibleEuler.eulerAdmissibleSet 2} := by
  rfl

theorem mem_eulerAdmissible2D_iff_finToCons {U : Fin 4 → ℝ} :
    U ∈ eulerAdmissible2D ↔
      CompressibleEuler.finToCons (d := 2) U ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  rfl

@[simp, grind =]
theorem mem_eulerAdmissible2D_iff {U : Fin 4 → ℝ} :
    U ∈ eulerAdmissible2D ↔ 0 < U 0 ∧ 0 < U 3 - (U 1 ^ 2 + U 2 ^ 2) / (2 * U 0) := by
  rw [mem_eulerAdmissible2D_iff_finToCons, CompressibleEuler.mem_eulerAdmissibleSet_iff,
    CompressibleEuler.finToCons_fst, finToCons_energy2, norm_sq_finToCons_mom]

theorem convex_eulerAdmissible2D : Convex ℝ eulerAdmissible2D :=
  (CompressibleEuler.convex_eulerAdmissibleSet 2).linear_preimage
    (CompressibleEuler.finToCons (d := 2)).toLinearMap

theorem isOpen_eulerAdmissible2D : IsOpen eulerAdmissible2D :=
  (CompressibleEuler.isOpen_eulerAdmissibleSet 2).preimage
    (CompressibleEuler.finToCons (d := 2)).toLinearMap.continuous_of_finiteDimensional

theorem eulerAdmissible2D_density_pos {U : Fin 4 → ℝ} (hU : U ∈ eulerAdmissible2D) : 0 < U 0 :=
  (mem_eulerAdmissible2D_iff.mp hU).1

/-- Horizontal velocity $u = U_1 / U_0$. -/
def eulerVelX (U : Fin 4 → ℝ) : ℝ :=
  CompressibleEuler.velocityOfCons (CompressibleEuler.finToCons (d := 2) U) 0

theorem eulerVelX_def :
    eulerVelX = fun U ↦
      CompressibleEuler.velocityOfCons (CompressibleEuler.finToCons (d := 2) U) 0 := by rfl

@[simp, grind =]
theorem eulerVelX_apply (U : Fin 4 → ℝ) : eulerVelX U = U 1 / U 0 := by
  rw [eulerVelX_def]; dsimp only
  rw [CompressibleEuler.velocityOfCons_apply, CompressibleEuler.finToCons_fst, finToCons_mom0]

/-- Vertical velocity $v = U_2 / U_0$. -/
def eulerVelY (U : Fin 4 → ℝ) : ℝ :=
  CompressibleEuler.velocityOfCons (CompressibleEuler.finToCons (d := 2) U) 1

theorem eulerVelY_def :
    eulerVelY = fun U ↦
      CompressibleEuler.velocityOfCons (CompressibleEuler.finToCons (d := 2) U) 1 := by rfl

@[simp, grind =]
theorem eulerVelY_apply (U : Fin 4 → ℝ) : eulerVelY U = U 2 / U 0 := by
  rw [eulerVelY_def]; dsimp only
  rw [CompressibleEuler.velocityOfCons_apply, CompressibleEuler.finToCons_fst, finToCons_mom1]

/-- Polytropic ideal-gas pressure $p = (\gamma - 1)(E - (m_1^2 + m_2^2)/(2\rho))$. -/
def eulerPressure2D (γ : ℝ) (U : Fin 4 → ℝ) : ℝ :=
  CompressibleEuler.eulerPressureOfCons γ (CompressibleEuler.finToCons (d := 2) U)

theorem eulerPressure2D_def (γ : ℝ) :
    eulerPressure2D γ = fun U ↦
      CompressibleEuler.eulerPressureOfCons γ (CompressibleEuler.finToCons (d := 2) U) := by rfl

theorem eulerPressure2D_eq (γ : ℝ) (U : Fin 4 → ℝ) :
    eulerPressure2D γ U = (γ - 1) * (U 3 - (U 1 ^ 2 + U 2 ^ 2) / (2 * U 0)) := by
  rw [eulerPressure2D_def]; dsimp only
  rw [CompressibleEuler.eulerPressureOfCons_def, finToCons_energy2,
    CompressibleEuler.finToCons_fst, norm_sq_finToCons_mom]

theorem eulerAdmissible2D_pressure_pos {γ : ℝ} {U : Fin 4 → ℝ} (hγ : 1 < γ)
    (hU : U ∈ eulerAdmissible2D) : 0 < eulerPressure2D γ U :=
  CompressibleEuler.eulerPressureOfCons_pos hγ (mem_eulerAdmissible2D_iff_finToCons.mp hU)

/-- Volumetric internal energy $\rho e = E - (m_1^2 + m_2^2)/(2\rho)$. -/
def eulerInternalEnergy2D (U : Fin 4 → ℝ) : ℝ :=
  CompressibleEuler.internalEnergyOfCons (CompressibleEuler.finToCons (d := 2) U)

theorem eulerInternalEnergy2D_def :
    eulerInternalEnergy2D = fun U ↦
      CompressibleEuler.internalEnergyOfCons (CompressibleEuler.finToCons (d := 2) U) := by rfl

@[simp, grind =]
theorem eulerInternalEnergy2D_apply (U : Fin 4 → ℝ) :
    eulerInternalEnergy2D U = U 3 - (U 1 ^ 2 + U 2 ^ 2) / (2 * U 0) := by
  rw [eulerInternalEnergy2D_def]; dsimp only
  rw [CompressibleEuler.internalEnergyOfCons_def, CompressibleEuler.kineticEnergyOfCons_def,
    finToCons_energy2, CompressibleEuler.finToCons_fst, norm_sq_finToCons_mom]

theorem eulerInternalEnergy2D_pos {U : Fin 4 → ℝ} (hU : U ∈ eulerAdmissible2D) :
    0 < eulerInternalEnergy2D U :=
  CompressibleEuler.internalEnergyOfCons_pos (mem_eulerAdmissible2D_iff_finToCons.mp hU)

theorem eulerPressure2D_eq_mul_internalEnergy (γ : ℝ) (U : Fin 4 → ℝ) :
    eulerPressure2D γ U = (γ - 1) * eulerInternalEnergy2D U := by
  rw [eulerPressure2D_eq, eulerInternalEnergy2D_apply]

theorem totalEnergy_eq_internal_add_kinetic_2D {U : Fin 4 → ℝ} (hρ : U 0 ≠ 0) :
    U 3 = eulerInternalEnergy2D U + (1 / 2) * U 0 * (eulerVelX U ^ 2 + eulerVelY U ^ 2) := by
  rw [eulerInternalEnergy2D_apply, eulerVelX_apply, eulerVelY_apply]; field_simp [hρ]; ring

/-- Inverse temperature parameter $\beta = \rho / (2p)$. -/
def eulerBeta2D (γ : ℝ) (U : Fin 4 → ℝ) : ℝ := U 0 / (2 * eulerPressure2D γ U)

theorem eulerBeta2D_def (γ : ℝ) :
    eulerBeta2D γ = fun U ↦ U 0 / (2 * eulerPressure2D γ U) := by rfl

theorem eulerBeta2D_eq (γ : ℝ) (U : Fin 4 → ℝ) :
    eulerBeta2D γ U = U 0 / (2 * eulerPressure2D γ U) := by rfl

theorem eulerBeta2D_pos {γ : ℝ} {U : Fin 4 → ℝ} (hγ : 1 < γ) (hU : U ∈ eulerAdmissible2D) :
    0 < eulerBeta2D γ U :=
  div_pos (eulerAdmissible2D_density_pos hU)
    (mul_pos two_pos (eulerAdmissible2D_pressure_pos hγ hU))

theorem two_mul_eulerBeta2D (γ : ℝ) (U : Fin 4 → ℝ) :
    2 * eulerBeta2D γ U = U 0 / eulerPressure2D γ U := by
  rw [eulerBeta2D_eq, ← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero]

/-- Squared local sound speed $c^2 = \gamma p / \rho$. -/
def eulerSoundSpeedSq2D (γ : ℝ) (U : Fin 4 → ℝ) : ℝ :=
  CompressibleEuler.polytropicSoundSpeedSq γ (U 0) (eulerPressure2D γ U)

theorem eulerSoundSpeedSq2D_def (γ : ℝ) :
    eulerSoundSpeedSq2D γ = fun U ↦
      CompressibleEuler.polytropicSoundSpeedSq γ (U 0) (eulerPressure2D γ U) := by rfl

theorem eulerSoundSpeedSq2D_eq (γ : ℝ) (U : Fin 4 → ℝ) :
    eulerSoundSpeedSq2D γ U = γ * eulerPressure2D γ U / U 0 := by rfl

theorem eulerSoundSpeedSq2D_pos {γ : ℝ} {U : Fin 4 → ℝ} (hγ : 1 < γ)
    (hU : U ∈ eulerAdmissible2D) : 0 < eulerSoundSpeedSq2D γ U := by
  rw [eulerSoundSpeedSq2D_eq]
  exact div_pos (mul_pos (by linarith) (eulerAdmissible2D_pressure_pos hγ hU))
    (eulerAdmissible2D_density_pos hU)

theorem eulerSoundSpeedSq2D_eq_div_two_mul_beta {γ : ℝ} {U : Fin 4 → ℝ}
    (hρ : U 0 ≠ 0) (hp : eulerPressure2D γ U ≠ 0) :
    eulerSoundSpeedSq2D γ U = γ / (2 * eulerBeta2D γ U) := by
  rw [eulerSoundSpeedSq2D_eq, two_mul_eulerBeta2D]; field_simp [hρ, hp]

/-- Local speed of sound $c = \sqrt{\gamma p / \rho}$. -/
def eulerSoundSpeed2D (γ : ℝ) (U : Fin 4 → ℝ) : ℝ := Real.sqrt (eulerSoundSpeedSq2D γ U)

theorem eulerSoundSpeed2D_def (γ : ℝ) :
    eulerSoundSpeed2D γ = fun U ↦ Real.sqrt (eulerSoundSpeedSq2D γ U) := by rfl

theorem eulerSoundSpeed2D_eq (γ : ℝ) (U : Fin 4 → ℝ) :
    eulerSoundSpeed2D γ U = Real.sqrt (eulerSoundSpeedSq2D γ U) := by rfl

theorem eulerSoundSpeed2D_sq {γ : ℝ} {U : Fin 4 → ℝ} (hγ : 1 < γ)
    (hU : U ∈ eulerAdmissible2D) : eulerSoundSpeed2D γ U ^ 2 = eulerSoundSpeedSq2D γ U :=
  Real.sq_sqrt (eulerSoundSpeedSq2D_pos hγ hU).le

/-- Inviscid $x$-direction Euler flux $\mathbf{f}(\mathbf{U})$. -/
def eulerFlux2DX (γ : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  CompressibleEuler.consToFin (CompressibleEuler.eulerFlux γ 0
    (CompressibleEuler.finToCons (d := 2) U))

theorem eulerFlux2DX_def (γ : ℝ) :
    eulerFlux2DX γ = fun U ↦
      CompressibleEuler.consToFin (CompressibleEuler.eulerFlux γ 0
        (CompressibleEuler.finToCons (d := 2) U)) := by rfl

@[simp, grind =]
theorem eulerFlux2DX_apply (γ : ℝ) (U : Fin 4 → ℝ) :
    eulerFlux2DX γ U =
      ![U 1, U 1 * (U 1 / U 0) + eulerPressure2D γ U, U 1 * (U 2 / U 0),
        (U 3 + eulerPressure2D γ U) * (U 1 / U 0)] := by
  rw [eulerFlux2DX_def]; dsimp only
  rw [consToFin_eq_vec, CompressibleEuler.eulerFlux_fst, CompressibleEuler.eulerFlux_momentum,
    CompressibleEuler.eulerFlux_energy]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
    CompressibleEuler.finToCons_fst, finToCons_mom0, finToCons_mom1, finToCons_energy2,
    eulerPressure2D_def]
  ext k; fin_cases k <;> simp <;> ring

theorem eulerFlux2DX_eq_primitive {γ : ℝ} {U : Fin 4 → ℝ} (hρ : U 0 ≠ 0) :
    eulerFlux2DX γ U =
      ![U 0 * eulerVelX U, U 0 * eulerVelX U ^ 2 + eulerPressure2D γ U,
        U 0 * eulerVelX U * eulerVelY U, (U 3 + eulerPressure2D γ U) * eulerVelX U] := by
  rw [eulerFlux2DX_apply, eulerVelX_apply, eulerVelY_apply]
  ext k; fin_cases k <;> dsimp <;> field_simp [hρ]

/-- Inviscid $y$-direction Euler flux $\mathbf{g}(\mathbf{U})$. -/
def eulerFlux2DY (γ : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  CompressibleEuler.consToFin (CompressibleEuler.eulerFlux γ 1
    (CompressibleEuler.finToCons (d := 2) U))

theorem eulerFlux2DY_def (γ : ℝ) :
    eulerFlux2DY γ = fun U ↦
      CompressibleEuler.consToFin (CompressibleEuler.eulerFlux γ 1
        (CompressibleEuler.finToCons (d := 2) U)) := by rfl

@[simp, grind =]
theorem eulerFlux2DY_apply (γ : ℝ) (U : Fin 4 → ℝ) :
    eulerFlux2DY γ U =
      ![U 2, U 2 * (U 1 / U 0), U 2 * (U 2 / U 0) + eulerPressure2D γ U,
        (U 3 + eulerPressure2D γ U) * (U 2 / U 0)] := by
  rw [eulerFlux2DY_def]; dsimp only
  rw [consToFin_eq_vec, CompressibleEuler.eulerFlux_fst, CompressibleEuler.eulerFlux_momentum,
    CompressibleEuler.eulerFlux_energy]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
    CompressibleEuler.finToCons_fst, finToCons_mom0, finToCons_mom1, finToCons_energy2,
    eulerPressure2D_def]
  ext k; fin_cases k <;> simp <;> ring

theorem eulerFlux2DY_eq_primitive {γ : ℝ} {U : Fin 4 → ℝ} (hρ : U 0 ≠ 0) :
    eulerFlux2DY γ U =
      ![U 0 * eulerVelY U, U 0 * eulerVelX U * eulerVelY U,
        U 0 * eulerVelY U ^ 2 + eulerPressure2D γ U,
        (U 3 + eulerPressure2D γ U) * eulerVelY U] := by
  rw [eulerFlux2DY_apply, eulerVelX_apply, eulerVelY_apply]
  ext k; fin_cases k <;> dsimp <;> field_simp [hρ]

/-! ### 2. Ideal-Gas Entropy Pair, Entropy Variables, and Potentials -/

/-- Physical specific entropy $s = \log p - \gamma \log \rho = \log(p \rho^{-\gamma})$. -/
def specificEntropy2D (γ : ℝ) (U : Fin 4 → ℝ) : ℝ :=
  CompressibleEuler.thermoEntropy γ 1 1 (U 0) (eulerPressure2D γ U)

theorem specificEntropy2D_def (γ : ℝ) :
    specificEntropy2D γ = fun U ↦
      CompressibleEuler.thermoEntropy γ 1 1 (U 0) (eulerPressure2D γ U) := by rfl

theorem specificEntropy2D_eq (γ : ℝ) (U : Fin 4 → ℝ) :
    specificEntropy2D γ U = Real.log (eulerPressure2D γ U) - γ * Real.log (U 0) := by
  rw [specificEntropy2D_def]; dsimp only
  rw [CompressibleEuler.thermoEntropy_def, div_one, div_one]

theorem specificEntropy2D_eq_log_rpow {γ : ℝ} {U : Fin 4 → ℝ}
    (hρ : 0 < U 0) (hp : 0 < eulerPressure2D γ U) :
    specificEntropy2D γ U = Real.log (eulerPressure2D γ U * U 0 ^ (-γ)) := by
  rw [specificEntropy2D_eq, Real.log_mul hp.ne' (Real.rpow_pos_of_pos hρ (-γ)).ne',
    Real.log_rpow hρ]; ring

theorem specificEntropy2D_eq_beta {γ : ℝ} {U : Fin 4 → ℝ}
    (hρ : 0 < U 0) (hp : 0 < eulerPressure2D γ U) :
    specificEntropy2D γ U =
      -Real.log 2 - Real.log (eulerBeta2D γ U) + (1 - γ) * Real.log (U 0) := by
  have hβ : 0 < eulerBeta2D γ U := div_pos hρ (mul_pos two_pos hp)
  have hp_eq : eulerPressure2D γ U = U 0 / (2 * eulerBeta2D γ U) := by
    rw [eulerBeta2D_eq]; field_simp [hρ.ne', hp.ne']
  rw [specificEntropy2D_eq, hp_eq, Real.log_div hρ.ne' (mul_pos two_pos hβ).ne',
    Real.log_mul two_ne_zero hβ.ne']; ring

/-- Volumetric mathematical entropy $\eta(\mathbf{U}) = -\rho s / (\gamma - 1)$. -/
def eulerEntropy2D (γ : ℝ) (U : Fin 4 → ℝ) : ℝ :=
  CompressibleEuler.tadmorEntropy γ 1 1 (CompressibleEuler.finToCons (d := 2) U)

theorem eulerEntropy2D_def (γ : ℝ) :
    eulerEntropy2D γ = fun U ↦
      CompressibleEuler.tadmorEntropy γ 1 1 (CompressibleEuler.finToCons (d := 2) U) := by rfl

theorem eulerEntropy2D_eq (γ : ℝ) (U : Fin 4 → ℝ) :
    eulerEntropy2D γ U = -U 0 * specificEntropy2D γ U / (γ - 1) := by
  rw [eulerEntropy2D_def]; dsimp only
  rw [CompressibleEuler.tadmorEntropy_def, CompressibleEuler.finToCons_fst,
    specificEntropy2D_def, eulerPressure2D_def]

/-- Entropy flux in the $x$-direction $q_x(\mathbf{U}) = \eta(\mathbf{U}) u$. -/
def eulerEntropyFlux2DX (γ : ℝ) (U : Fin 4 → ℝ) : ℝ :=
  CompressibleEuler.tadmorEntropyFlux γ 1 1 0 (CompressibleEuler.finToCons (d := 2) U)

theorem eulerEntropyFlux2DX_def (γ : ℝ) :
    eulerEntropyFlux2DX γ = fun U ↦
      CompressibleEuler.tadmorEntropyFlux γ 1 1 0 (CompressibleEuler.finToCons (d := 2) U) := by
  rfl

theorem eulerEntropyFlux2DX_eq (γ : ℝ) (U : Fin 4 → ℝ) :
    eulerEntropyFlux2DX γ U = eulerEntropy2D γ U * eulerVelX U := by
  rw [eulerEntropyFlux2DX_def]; dsimp only
  rw [CompressibleEuler.tadmorEntropyFlux_def, eulerEntropy2D_def, eulerVelX_def]

/-- Entropy flux in the $y$-direction $q_y(\mathbf{U}) = \eta(\mathbf{U}) v$. -/
def eulerEntropyFlux2DY (γ : ℝ) (U : Fin 4 → ℝ) : ℝ :=
  CompressibleEuler.tadmorEntropyFlux γ 1 1 1 (CompressibleEuler.finToCons (d := 2) U)

theorem eulerEntropyFlux2DY_def (γ : ℝ) :
    eulerEntropyFlux2DY γ = fun U ↦
      CompressibleEuler.tadmorEntropyFlux γ 1 1 1 (CompressibleEuler.finToCons (d := 2) U) := by
  rfl

theorem eulerEntropyFlux2DY_eq (γ : ℝ) (U : Fin 4 → ℝ) :
    eulerEntropyFlux2DY γ U = eulerEntropy2D γ U * eulerVelY U := by
  rw [eulerEntropyFlux2DY_def]; dsimp only
  rw [CompressibleEuler.tadmorEntropyFlux_def, eulerEntropy2D_def, eulerVelY_def]

private lemma norm_sq_velocityOfCons_2D (U : Fin 4 → ℝ) :
    ‖CompressibleEuler.velocityOfCons (CompressibleEuler.finToCons (d := 2) U)‖ ^ 2 =
      (U 1 / U 0) ^ 2 + (U 2 / U 0) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  have hv0 : CompressibleEuler.velocityOfCons (CompressibleEuler.finToCons (d := 2) U) 0 =
      U 1 / U 0 := by rw [← eulerVelX_apply, eulerVelX_def]
  have hv1 : CompressibleEuler.velocityOfCons (CompressibleEuler.finToCons (d := 2) U) 1 =
      U 2 / U 0 := by rw [← eulerVelY_apply, eulerVelY_def]
  simp only [RCLike.inner_apply, conj_trivial, hv0, hv1]; ring

/-- True mathematical entropy variables $\mathbf{V}(\mathbf{U}) = \partial \eta / \partial
\mathbf{U}$. -/
def eulerEntropyVar2D (γ : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  CompressibleEuler.consToFin
    (CompressibleEuler.tadmorEntropyVar γ 1 1 (CompressibleEuler.finToCons (d := 2) U))

theorem eulerEntropyVar2D_def (γ : ℝ) :
    eulerEntropyVar2D γ = fun U ↦
      CompressibleEuler.consToFin
        (CompressibleEuler.tadmorEntropyVar γ 1 1 (CompressibleEuler.finToCons (d := 2) U)) := by
  rfl

@[simp, grind =]
theorem eulerEntropyVar2D_apply (γ : ℝ) (U : Fin 4 → ℝ) :
    eulerEntropyVar2D γ U =
      ![(γ - specificEntropy2D γ U) / (γ - 1) -
            U 0 * ((U 1 / U 0) ^ 2 + (U 2 / U 0) ^ 2) / (2 * eulerPressure2D γ U),
        U 0 * (U 1 / U 0) / eulerPressure2D γ U,
        U 0 * (U 2 / U 0) / eulerPressure2D γ U,
        -(U 0 / eulerPressure2D γ U)] := by
  rw [eulerEntropyVar2D_def]; dsimp only
  rw [consToFin_eq_vec, CompressibleEuler.tadmorEntropyVar_fst,
    CompressibleEuler.tadmorEntropyVar_momentum, CompressibleEuler.tadmorEntropyVar_energy,
    CompressibleEuler.finToCons_fst, norm_sq_velocityOfCons_2D, specificEntropy2D_def,
    eulerPressure2D_def]
  have hv0 : CompressibleEuler.velocityOfCons (CompressibleEuler.finToCons (d := 2) U) 0 =
      U 1 / U 0 := by rw [← eulerVelX_apply, eulerVelX_def]
  have hv1 : CompressibleEuler.velocityOfCons (CompressibleEuler.finToCons (d := 2) U) 1 =
      U 2 / U 0 := by rw [← eulerVelY_apply, eulerVelY_def]
  simp only [PiLp.smul_apply, smul_eq_mul, hv0, hv1]
  ext k; fin_cases k <;> simp [div_eq_mul_inv] <;> ring

theorem eulerEntropyVar2D_eq_primitive (γ : ℝ) (U : Fin 4 → ℝ) :
    eulerEntropyVar2D γ U =
      ![(γ - specificEntropy2D γ U) / (γ - 1) -
            U 0 * (eulerVelX U ^ 2 + eulerVelY U ^ 2) / (2 * eulerPressure2D γ U),
        U 0 * eulerVelX U / eulerPressure2D γ U,
        U 0 * eulerVelY U / eulerPressure2D γ U,
        -(U 0 / eulerPressure2D γ U)] := by
  simp [eulerEntropyVar2D_apply]

theorem eulerEntropyVar2D_eq_rho_vel_div_p {γ : ℝ} {U : Fin 4 → ℝ} (hρ : U 0 ≠ 0) :
    eulerEntropyVar2D γ U =
      ![(γ - specificEntropy2D γ U) / (γ - 1) -
            U 0 * (eulerVelX U ^ 2 + eulerVelY U ^ 2) / (2 * eulerPressure2D γ U),
        U 1 / eulerPressure2D γ U, U 2 / eulerPressure2D γ U, -(U 0 / eulerPressure2D γ U)] := by
  rw [eulerEntropyVar2D_eq_primitive,
    show U 0 * eulerVelX U = U 1 from by rw [eulerVelX_apply, mul_div_cancel₀ _ hρ],
    show U 0 * eulerVelY U = U 2 from by rw [eulerVelY_apply, mul_div_cancel₀ _ hρ]]

theorem eulerEntropyVar2D_eq_beta (γ : ℝ) (U : Fin 4 → ℝ) :
    eulerEntropyVar2D γ U =
      ![(γ - specificEntropy2D γ U) / (γ - 1) -
            eulerBeta2D γ U * (eulerVelX U ^ 2 + eulerVelY U ^ 2),
        2 * eulerBeta2D γ U * eulerVelX U,
        2 * eulerBeta2D γ U * eulerVelY U,
        -(2 * eulerBeta2D γ U)] := by
  rw [eulerEntropyVar2D_eq_primitive, two_mul_eulerBeta2D]
  have h0 : eulerBeta2D γ U * (eulerVelX U ^ 2 + eulerVelY U ^ 2) =
      U 0 * (eulerVelX U ^ 2 + eulerVelY U ^ 2) / (2 * eulerPressure2D γ U) := by
    rw [eulerBeta2D_eq]; ring
  rw [h0]
  ext k; fin_cases k <;> simp <;> ring

/-- Entropy potential flux in the $x$-direction $\psi^f = \rho u = U_1$. -/
def eulerEntropyPotential2DX (U : Fin 4 → ℝ) : ℝ :=
  CompressibleEuler.tadmorEntropyPotential 0 (CompressibleEuler.finToCons (d := 2) U)

theorem eulerEntropyPotential2DX_def :
    eulerEntropyPotential2DX = fun U ↦
      CompressibleEuler.tadmorEntropyPotential 0 (CompressibleEuler.finToCons (d := 2) U) := by rfl

@[simp, grind =]
theorem eulerEntropyPotential2DX_apply (U : Fin 4 → ℝ) : eulerEntropyPotential2DX U = U 1 := by
  rw [eulerEntropyPotential2DX_def]; dsimp only
  rw [CompressibleEuler.tadmorEntropyPotential_def, finToCons_mom0]

theorem eulerEntropyPotential2DX_eq_rho_mul_velX {U : Fin 4 → ℝ} (hρ : U 0 ≠ 0) :
    eulerEntropyPotential2DX U = U 0 * eulerVelX U := by
  rw [eulerEntropyPotential2DX_apply, eulerVelX_apply, mul_div_cancel₀ _ hρ]

/-- Entropy potential flux in the $y$-direction $\psi^g = \rho v = U_2$. -/
def eulerEntropyPotential2DY (U : Fin 4 → ℝ) : ℝ :=
  CompressibleEuler.tadmorEntropyPotential 1 (CompressibleEuler.finToCons (d := 2) U)

theorem eulerEntropyPotential2DY_def :
    eulerEntropyPotential2DY = fun U ↦
      CompressibleEuler.tadmorEntropyPotential 1 (CompressibleEuler.finToCons (d := 2) U) := by rfl

@[simp, grind =]
theorem eulerEntropyPotential2DY_apply (U : Fin 4 → ℝ) : eulerEntropyPotential2DY U = U 2 := by
  rw [eulerEntropyPotential2DY_def]; dsimp only
  rw [CompressibleEuler.tadmorEntropyPotential_def, finToCons_mom1]

theorem eulerEntropyPotential2DY_eq_rho_mul_velY {U : Fin 4 → ℝ} (hρ : U 0 ≠ 0) :
    eulerEntropyPotential2DY U = U 0 * eulerVelY U := by
  rw [eulerEntropyPotential2DY_apply, eulerVelY_apply, mul_div_cancel₀ _ hρ]

/-! ### 3. Strict Convexity, Fréchet Compatibility, and Flux Potentials -/

/-- Strict convexity of `eulerEntropy2D γ` on `eulerAdmissible2D` for all $\gamma > 1$. -/
theorem strictConvexOn_eulerEntropy2D {γ : ℝ} (hγ : 1 < γ) :
    StrictConvexOn ℝ eulerAdmissible2D (eulerEntropy2D γ) := by
  refine ⟨convex_eulerAdmissible2D, fun U₁ hU₁ U₂ hU₂ hne a b ha hb hab ↦ ?_⟩
  have hsc := (CompressibleEuler.strictConvexOn_tadmorEntropy (d := 2) hγ zero_lt_one
    zero_lt_one).2 (mem_eulerAdmissible2D_iff_finToCons.mp hU₁)
    (mem_eulerAdmissible2D_iff_finToCons.mp hU₂)
    (fun h ↦ hne ((CompressibleEuler.finToCons (d := 2)).injective h)) ha hb hab
  simpa only [eulerEntropy2D_def, map_add, map_smul] using hsc

private def finToCons2CLM : (Fin 4 → ℝ) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :=
  (CompressibleEuler.finToCons (d := 2)).toLinearMap.toContinuousLinearMap

private def consToFin2CLM : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  (CompressibleEuler.consToFin (d := 2)).toLinearMap.toContinuousLinearMap

private def dotProduct4CLM (w : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ∑ k : Fin 4, w k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k

private lemma dotProduct4CLM_apply (w v : Fin 4 → ℝ) : dotProduct4CLM w v = w ⬝ᵥ v := by
  simp [dotProduct4CLM, dotProduct, smul_eq_mul]

/-- Fréchet differentiability of `eulerEntropy2D γ` on `eulerAdmissible2D` with gradient
`V ↦ eulerEntropyVar2D γ U ⬝ᵥ V`. -/
theorem hasFDerivAt_eulerEntropy2D {γ : ℝ} (hγ : 1 < γ) {U : Fin 4 → ℝ}
    (hU : U ∈ eulerAdmissible2D) :
    HasFDerivAt (eulerEntropy2D γ)
      (∑ k : Fin 4, eulerEntropyVar2D γ U k •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k) U := by
  have hfd := (CompressibleEuler.hasFDerivAt_tadmorEntropy hγ zero_lt_one zero_lt_one
    (mem_eulerAdmissible2D_iff_finToCons.mp hU)).comp U finToCons2CLM.hasFDerivAt
  rw [eulerEntropy2D_def]
  refine hfd.congr_fderiv (ContinuousLinearMap.ext fun V ↦ ?_)
  change CompressibleEuler.consInner
    (CompressibleEuler.tadmorEntropyVar γ 1 1 (CompressibleEuler.finToCons (d := 2) U))
    (CompressibleEuler.finToCons (d := 2) V) =
    (∑ k : Fin 4, eulerEntropyVar2D γ U k •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k) V
  rw [← CompressibleEuler.consToFin_dotProduct, CompressibleEuler.consToFin_finToCons,
    ← dotProduct4CLM_apply]
  congr 1

theorem differentiableAt_eulerEntropy2D {γ : ℝ} (hγ : 1 < γ) {U : Fin 4 → ℝ}
    (hU : U ∈ eulerAdmissible2D) : DifferentiableAt ℝ (eulerEntropy2D γ) U :=
  (hasFDerivAt_eulerEntropy2D hγ hU).differentiableAt

theorem fderiv_eulerEntropy2D_apply {γ : ℝ} (hγ : 1 < γ) {U : Fin 4 → ℝ}
    (hU : U ∈ eulerAdmissible2D) (V : Fin 4 → ℝ) :
    fderiv ℝ (eulerEntropy2D γ) U V = eulerEntropyVar2D γ U ⬝ᵥ V := by
  rw [(hasFDerivAt_eulerEntropy2D hγ hU).fderiv]
  exact dotProduct4CLM_apply (eulerEntropyVar2D γ U) V

theorem fderiv_eulerEntropy2D_single {γ : ℝ} (hγ : 1 < γ) {U : Fin 4 → ℝ}
    (hU : U ∈ eulerAdmissible2D) (k : Fin 4) :
    fderiv ℝ (eulerEntropy2D γ) U (Pi.single k 1) = eulerEntropyVar2D γ U k := by
  rw [fderiv_eulerEntropy2D_apply hγ hU, dotProduct_single, mul_one]

theorem hasDerivAt_eulerEntropy2D_comp {γ : ℝ} (hγ : 1 < γ) {q : ℝ → Fin 4 → ℝ}
    {q' : Fin 4 → ℝ} {t : ℝ} (hq : HasDerivAt q q' t) (hqt : q t ∈ eulerAdmissible2D) :
    HasDerivAt (fun s ↦ eulerEntropy2D γ (q s)) (eulerEntropyVar2D γ (q t) ⬝ᵥ q') t :=
  NumericalAnalysis.SummationByParts.hasDerivAt_comp_of_gradient hq
    (differentiableAt_eulerEntropy2D hγ hqt) (fderiv_eulerEntropy2D_apply hγ hqt)

/-- Fréchet derivative compatibility $\eta'(\mathbf{U}) \mathbf{f}'(\mathbf{U}) =
q_x'(\mathbf{U})$ on `eulerAdmissible2D`. -/
theorem hasFDerivAt_eulerEntropyFlux2DX {γ : ℝ} (hγ : 1 < γ) {U : Fin 4 → ℝ}
    (hU : U ∈ eulerAdmissible2D) :
    ∃ DF : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ),
      HasFDerivAt (eulerFlux2DX γ) DF U ∧
      HasFDerivAt (eulerEntropyFlux2DX γ) ((fderiv ℝ (eulerEntropy2D γ) U).comp DF) U := by
  rcases CompressibleEuler.hasFDerivAt_tadmorEntropyFlux hγ zero_lt_one zero_lt_one 0
    (mem_eulerAdmissible2D_iff_finToCons.mp hU) with ⟨DFc, hDFc, hFlux⟩
  refine ⟨consToFin2CLM.comp (DFc.comp finToCons2CLM), ?_, ?_⟩
  · rw [eulerFlux2DX_def]
    exact consToFin2CLM.hasFDerivAt.comp U (hDFc.comp U finToCons2CLM.hasFDerivAt)
  · rw [eulerEntropyFlux2DX_def]
    refine (hFlux.comp U finToCons2CLM.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun V ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, fderiv_eulerEntropy2D_apply hγ hU]
    change CompressibleEuler.consInner
      (CompressibleEuler.tadmorEntropyVar γ 1 1 (CompressibleEuler.finToCons (d := 2) U))
      (DFc (CompressibleEuler.finToCons (d := 2) V)) =
      eulerEntropyVar2D γ U ⬝ᵥ
        CompressibleEuler.consToFin (DFc (CompressibleEuler.finToCons (d := 2) V))
    rw [eulerEntropyVar2D_def]; dsimp only; rw [CompressibleEuler.consToFin_dotProduct]

theorem fderiv_eulerEntropyFlux2DX_eq {γ : ℝ} (hγ : 1 < γ) {U : Fin 4 → ℝ}
    (hU : U ∈ eulerAdmissible2D) :
    fderiv ℝ (eulerEntropyFlux2DX γ) U =
      (fderiv ℝ (eulerEntropy2D γ) U).comp (fderiv ℝ (eulerFlux2DX γ) U) := by
  rcases hasFDerivAt_eulerEntropyFlux2DX hγ hU with ⟨DF, hDF, hq⟩; rw [hq.fderiv, hDF.fderiv]

/-- Fréchet derivative compatibility $\eta'(\mathbf{U}) \mathbf{g}'(\mathbf{U}) =
q_y'(\mathbf{U})$ on `eulerAdmissible2D`. -/
theorem hasFDerivAt_eulerEntropyFlux2DY {γ : ℝ} (hγ : 1 < γ) {U : Fin 4 → ℝ}
    (hU : U ∈ eulerAdmissible2D) :
    ∃ DG : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ),
      HasFDerivAt (eulerFlux2DY γ) DG U ∧
      HasFDerivAt (eulerEntropyFlux2DY γ) ((fderiv ℝ (eulerEntropy2D γ) U).comp DG) U := by
  rcases CompressibleEuler.hasFDerivAt_tadmorEntropyFlux hγ zero_lt_one zero_lt_one 1
    (mem_eulerAdmissible2D_iff_finToCons.mp hU) with ⟨DGc, hDGc, hFlux⟩
  refine ⟨consToFin2CLM.comp (DGc.comp finToCons2CLM), ?_, ?_⟩
  · rw [eulerFlux2DY_def]
    exact consToFin2CLM.hasFDerivAt.comp U (hDGc.comp U finToCons2CLM.hasFDerivAt)
  · rw [eulerEntropyFlux2DY_def]
    refine (hFlux.comp U finToCons2CLM.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun V ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, fderiv_eulerEntropy2D_apply hγ hU]
    change CompressibleEuler.consInner
      (CompressibleEuler.tadmorEntropyVar γ 1 1 (CompressibleEuler.finToCons (d := 2) U))
      (DGc (CompressibleEuler.finToCons (d := 2) V)) =
      eulerEntropyVar2D γ U ⬝ᵥ
        CompressibleEuler.consToFin (DGc (CompressibleEuler.finToCons (d := 2) V))
    rw [eulerEntropyVar2D_def]; dsimp only; rw [CompressibleEuler.consToFin_dotProduct]

theorem fderiv_eulerEntropyFlux2DY_eq {γ : ℝ} (hγ : 1 < γ) {U : Fin 4 → ℝ}
    (hU : U ∈ eulerAdmissible2D) :
    fderiv ℝ (eulerEntropyFlux2DY γ) U =
      (fderiv ℝ (eulerEntropy2D γ) U).comp (fderiv ℝ (eulerFlux2DY γ) U) := by
  rcases hasFDerivAt_eulerEntropyFlux2DY hγ hU with ⟨DG, hDG, hq⟩; rw [hq.fderiv, hDG.fderiv]

/-- Tadmor potential identity for the $x$-flux via `NumericalAnalysis.SummationByParts`. -/
theorem fluxPotential_euler2DX_eq {γ : ℝ} (hγ : γ ≠ 1) {U : Fin 4 → ℝ}
    (hρ : U 0 ≠ 0) (hp : eulerPressure2D γ U ≠ 0) :
    NumericalAnalysis.SummationByParts.fluxPotential
        (eulerFlux2DX γ) (eulerEntropyFlux2DX γ) (eulerEntropyVar2D γ) U =
      eulerEntropyPotential2DX U := by
  rw [eulerFlux2DX_def, eulerEntropyFlux2DX_def, eulerEntropyVar2D_def,
    eulerEntropyPotential2DX_def]
  exact CompressibleEuler.fluxPotential_eulerFlux_eq_tadmorEntropyPotential hγ 0 hρ hp

/-- Tadmor potential identity for the $y$-flux via `NumericalAnalysis.SummationByParts`. -/
theorem fluxPotential_euler2DY_eq {γ : ℝ} (hγ : γ ≠ 1) {U : Fin 4 → ℝ}
    (hρ : U 0 ≠ 0) (hp : eulerPressure2D γ U ≠ 0) :
    NumericalAnalysis.SummationByParts.fluxPotential
        (eulerFlux2DY γ) (eulerEntropyFlux2DY γ) (eulerEntropyVar2D γ) U =
      eulerEntropyPotential2DY U := by
  rw [eulerFlux2DY_def, eulerEntropyFlux2DY_def, eulerEntropyVar2D_def,
    eulerEntropyPotential2DY_def]
  exact CompressibleEuler.fluxPotential_eulerFlux_eq_tadmorEntropyPotential hγ 1 hρ hp

/-! ### 4. Source Erratum 1 Disproof (Literal Printed Formula) -/

/-- Literal entropy-variable formula printed in `main_V2.tex` using
$c^2 = \gamma p / \rho$ in place of $p / \rho = c^2 / \gamma$. -/
def printedEntropyVar2D (γ : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(γ - specificEntropy2D γ U) / (γ - 1) -
        ((U 1 / U 0) ^ 2 + (U 2 / U 0) ^ 2) / (2 * eulerSoundSpeedSq2D γ U),
    (U 1 / U 0) / eulerSoundSpeedSq2D γ U,
    (U 2 / U 0) / eulerSoundSpeedSq2D γ U,
    -(1 / eulerSoundSpeedSq2D γ U)]

theorem printedEntropyVar2D_def (γ : ℝ) :
    printedEntropyVar2D γ = fun U ↦
      ![(γ - specificEntropy2D γ U) / (γ - 1) -
            ((U 1 / U 0) ^ 2 + (U 2 / U 0) ^ 2) / (2 * eulerSoundSpeedSq2D γ U),
        (U 1 / U 0) / eulerSoundSpeedSq2D γ U,
        (U 2 / U 0) / eulerSoundSpeedSq2D γ U,
        -(1 / eulerSoundSpeedSq2D γ U)] := by rfl

@[simp, grind =]
theorem printedEntropyVar2D_apply (γ : ℝ) (U : Fin 4 → ℝ) :
    printedEntropyVar2D γ U =
      ![(γ - specificEntropy2D γ U) / (γ - 1) -
            ((U 1 / U 0) ^ 2 + (U 2 / U 0) ^ 2) / (2 * eulerSoundSpeedSq2D γ U),
        (U 1 / U 0) / eulerSoundSpeedSq2D γ U,
        (U 2 / U 0) / eulerSoundSpeedSq2D γ U,
        -(1 / eulerSoundSpeedSq2D γ U)] := by rfl

theorem printedEntropyVar2D_eq_primitive (γ : ℝ) (U : Fin 4 → ℝ) :
    printedEntropyVar2D γ U =
      ![(γ - specificEntropy2D γ U) / (γ - 1) -
            (eulerVelX U ^ 2 + eulerVelY U ^ 2) / (2 * eulerSoundSpeedSq2D γ U),
        eulerVelX U / eulerSoundSpeedSq2D γ U,
        eulerVelY U / eulerSoundSpeedSq2D γ U,
        -(1 / eulerSoundSpeedSq2D γ U)] := by
  simp [printedEntropyVar2D_apply]

/-- For every $\gamma > 1$ and every admissible 2D state `U`, the fourth component of the literal
printed formula `printedEntropyVar2D γ U 3 = -1 / c^2` differs from the true entropy variable
`eulerEntropyVar2D γ U 3 = -ρ / p`. -/
theorem erratum1_printedEntropyVar_last_ne {γ : ℝ} {U : Fin 4 → ℝ}
    (hγ : 1 < γ) (hU : U ∈ eulerAdmissible2D) :
    printedEntropyVar2D γ U 3 ≠ eulerEntropyVar2D γ U 3 := by
  have hρ : 0 < U 0 := eulerAdmissible2D_density_pos hU
  have hp : 0 < eulerPressure2D γ U := eulerAdmissible2D_pressure_pos hγ hU
  have hγ0 : γ ≠ 0 := by linarith
  simp only [printedEntropyVar2D_apply, eulerEntropyVar2D_apply, Matrix.cons_val_three,
    eulerSoundSpeedSq2D_eq]
  intro heq
  have h1 : -(1 / (γ * eulerPressure2D γ U / U 0)) = -(U 0 / eulerPressure2D γ U) := heq
  have hpos : 0 < U 0 / eulerPressure2D γ U := div_pos hρ hp
  have h2 : γ * (U 0 / eulerPressure2D γ U) = U 0 / eulerPressure2D γ U := by
    field_simp [hρ.ne', hp.ne', hγ0] at h1 ⊢; nlinarith
  nlinarith

/-- For every $\gamma > 1$ and every admissible 2D state `U`, `printedEntropyVar2D γ U` differs
from the true gradient `k ↦ (fderiv ℝ (eulerEntropy2D γ) U) (Pi.single k 1)`. -/
theorem erratum1_printedEntropyVar_ne_grad {γ : ℝ} {U : Fin 4 → ℝ}
    (hγ : 1 < γ) (hU : U ∈ eulerAdmissible2D) :
    printedEntropyVar2D γ U ≠ fun k ↦ (fderiv ℝ (eulerEntropy2D γ) U) (Pi.single k 1) := by
  intro heq
  apply erratum1_printedEntropyVar_last_ne hγ hU
  have h3 := congrFun heq 3
  rwa [fderiv_eulerEntropy2D_single hγ hU 3] at h3

/-- Explicit admissible air witness ($\gamma = 7/5$, $\mathbf{U} = (1, 1, 0, 3)$) demonstrating
both that `printedEntropyVar2D` differs from `eulerEntropyVar2D` and that it violates Tadmor's
flux-potential identity. -/
theorem erratum1_witness_air :
    let U : Fin 4 → ℝ := ![1, 1, 0, 3]
    U ∈ eulerAdmissible2D ∧
      printedEntropyVar2D (7 / 5) U ≠ eulerEntropyVar2D (7 / 5) U ∧
      printedEntropyVar2D (7 / 5) U ⬝ᵥ eulerFlux2DX (7 / 5) U - eulerEntropyFlux2DX (7 / 5) U ≠
        eulerEntropyPotential2DX U := by
  intro U
  have hU : U ∈ eulerAdmissible2D := by rw [mem_eulerAdmissible2D_iff]; norm_num [U]
  refine ⟨hU, ?_, ?_⟩
  · intro heq
    exact erratum1_printedEntropyVar_last_ne (by norm_num : (1 : ℝ) < 7 / 5) hU (congrFun heq 3)
  · have hp : eulerPressure2D (7 / 5) U = 1 := by rw [eulerPressure2D_eq]; norm_num [U]
    have hc2 : eulerSoundSpeedSq2D (7 / 5) U = 7 / 5 := by
      rw [eulerSoundSpeedSq2D_eq, hp]; norm_num [U]
    have hs : specificEntropy2D (7 / 5) U = 0 := by rw [specificEntropy2D_eq, hp]; norm_num [U]
    have hq : eulerEntropyFlux2DX (7 / 5) U = 0 := by
      rw [eulerEntropyFlux2DX_eq, eulerEntropy2D_eq, hs]; norm_num [U]
    rw [hq, eulerEntropyPotential2DX_apply, dotProduct, Fin.sum_univ_four]
    simp [printedEntropyVar2D_apply, eulerFlux2DX_apply, hc2, hs, hp, U]
    norm_num

end Papers.arxiv_2602_16732
