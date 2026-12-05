module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael W. Brown, Jehanzeb Chaudhry, John
   N. Shadid, "A Weighted Upwind Vector Kinetic Lattice Boltzmann Method For Hyperbolic
   Conservation Laws", arXiv:2608.04283 (v1), https://arxiv.org/abs/2608.04283v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04283.KineticFramework
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Basic
public import PaperLib.LinearAlgebra.HomogeneousMap
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Eigenvalue Flux Splitting, Weighted Sigmoid Upwinding, Stability, and Boundary Conditions

Formalization of eigenvalue-based discontinuous and sigmoid-weighted flux vector splittings,
Steger--Warming equivalence for degree-1 homogeneous fluxes, scale invariance and asymptotic
limits, subcharacteristic, CFL, and relaxation stability constraints, and characteristic
nonreflecting and periodic boundary conditions for the weighted upwind VKLB scheme.

## Main declarations

* `rightEigenvector`, `expansionCoeff`, `sum_expansionCoeff_smul_rightEigenvector`,
  `mulVec_rightEigenvector_eq`: eigenbasis expansion and eigenvector identity.
* `discontinuousCoeffPos`, `discontinuousCoeffNeg`, `discontinuousFluxPos`,
  `discontinuousFluxNeg`, `isFluxSplitting_discontinuousFlux`,
  `IsHomogeneousMap.fderiv_apply_self`, `discontinuousFluxPos_eq_stegerWarming`,
  `discontinuousFluxNeg_eq_stegerWarming`: discontinuous splitting and Steger--Warming.
* `maxAbsEig`, `continuous_maxAbsEig`, `sigmoidWeight`, `weightedCoeffPos`, `weightedCoeffNeg`,
  `weightedFluxPos`, `weightedFluxNeg`, `isFluxSplitting_weightedFlux`,
  `tendsto_weightedFluxPos_nhds_zero`, `continuousAt_weightedFluxPos_maxAbsEig`,
  `tendsto_weightedCoeffPos_maxAbsEig_of_zero`, `tendsto_weightedFluxPos_nhds_zero_k`,
  `weightedFluxPos_maxAbsEig_eq_half_iff`, `tendsto_weightedFluxPos_atTop`,
  `tendsto_weightedFluxNeg_atTop`, `tendsto_weightedFluxPos_atTop_mulVec`,
  `weightedFluxPos_atTop_ne_discontinuous_maxAbsEig`: sigmoid weighted splitting and limits.
* `centeredD1Q3SecondMomentJacobian`, `subcharacteristic_centered_iff`,
  `isDiagonalizable_subcharacteristicMatrix`, `cflNumber`, `cflLatticeSpeed`,
  `cflNumber_eq_div`, `cflNumber_le_one_iff`, `cflLatticeSpeed_ge`, `IsRelaxationStable`:
  subcharacteristic, CFL, and Chapman--Enskog relaxation bounds.
* `charVars`, `nonreflectingCharFluxDeriv`, `nonreflectingBoundaryStateUpdate`,
  `nonreflectingBoundaryDist`, `charVars_quasilinear_decouple`, `periodicNextGridD1Q3`,
  `sum_periodicD1Q3_eq`: nonreflecting characteristic and periodic mass-conserving BCs.

## Source correspondence

* Sections `\label{ss: equilibrium_distribution_functions}` and `\label{ss: properties}`
  (`Rough_Draft_Weighted_Upwinding.tex`, `arXiv:2608.04283v1`): `\eqref{eq:
  eigenvalue_decomposition}`--`\eqref{eq: discontinuous_partial_fluxes}`, Steger--Warming (L379,
  L910--913), `\eqref{subcharacteristic_condition}`, `\eqref{eq: subcharacteristic_condition}`.
* Sections `\label{ss: weighted_upwinding_set}`, and
  `\label{ss:boundary_conditions}`: `\eqref{eq: eigenvalue-split-smooth}`--`\eqref{eq:
  parameterization-function}` (L485, L877), `\eqref{eq: CFL-Leveque}`,
  `\eqref{eq: lattice_velocity_CFL}`, `\eqref{eq: quasilinear_form}`--`\eqref{eq:
  periodic_boundary_conditions}` (Figures 3a, 3b).

## Formalization Notes

* Section `\label{ss: weighted_upwinding_set}` (L485, repeated at L877) states that under
  `\eqref{eq: parameterization-function}` (`lamMax = maxAbsEig d`), `\mathcal{F}^{(\pm)}(U) →
  (1 / 2) F(U)` as an eigenvalue `\lambda → 0` and `\mathcal{F}^{(\pm)}(U) → F^{(\pm)}(U)` as
  `k → ∞`. Under `lamMax = maxAbsEig d` (`k ≠ 0`), a single vanishing eigenvalue splits only its
  own mode as `1 / 2` (`tendsto_weightedCoeffPos_maxAbsEig_of_zero`) while nonzero modes retain
  weights `≠ 1 / 2` (`weightedFluxPos_maxAbsEig_eq_half_iff`,
  `weightedFluxPos_maxAbsEig_ne_half_at_transonic`), and uniform scaling `d = ![ε] → 0⁺` keeps
  `d / maxAbsEig d = 1` (`not_tendsto_weightedFluxPos_maxAbsEig_nhdsWithin_pos`); full `(1 / 2) F`
  holds as `k → 0` (`tendsto_weightedFluxPos_nhds_zero_k`) or for fixed `lamMax ≠ 0` as `d → 0`
  (`tendsto_weightedFluxPos_nhds_zero`). Likewise, as `k → ∞`, `\alpha(0; k) = 1 / 2` whereas
  `\eqref{eq: eigenvalue-split-discrete}` assigns `\lambda^j = 0` to `\phi^{j,+}`, so convergence
  requires `d j ≠ 0 ∨ expansionCoeff P F j = 0` (`tendsto_weightedFluxPos_atTop`, automatic for
  linear/homogeneous fluxes; refuted otherwise by `weightedFluxPos_atTop_ne_discontinuous_maxAbsEig`
  and `weightedFluxPos_atTop_ne_discontinuous_at_zero_eig`).
* Equation `\eqref{eq: periodic_boundary_conditions}` (L613) writes
  `f_1(x_L, t + Δt) = f_1^*(x_R - v_1 Δt, t)` and `f_3(x_R, t + Δt) = f_3^*(x_L - v_3 Δt, t)`;
  by Figure 3b and `\eqref{eq: streaming_operation}`, those shifted interior nodes violate periodic
  mass conservation (`periodic_misprinted_shift_not_conserving`), whereas periodic wrap sets
  `f_1(x_L, t + Δt) = f_1^*(x_R, t)` and `f_3(x_R, t + Δt) = f_3^*(x_L, t)`
  (`periodicNextGridD1Q3`, `sum_periodicD1Q3_eq`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_04283

open scoped Matrix

/-! ### Eigenvalue Decomposition and Eigenbasis Expansion -/

section EigenDecomposition
variable {p : ℕ} (P : (Matrix (Fin p) (Fin p) ℝ)ˣ)

/-- The `j`-th right eigenvector column $r^j$ of the invertible eigenvector matrix $P$. -/
@[expose] def rightEigenvector (j : Fin p) : Fin p → ℝ :=
  fun i ↦ (P : Matrix (Fin p) (Fin p) ℝ) i j
theorem rightEigenvector_def (j : Fin p) :
    rightEigenvector P j = fun i ↦ (P : Matrix (Fin p) (Fin p) ℝ) i j := rfl
@[simp] theorem rightEigenvector_apply (j i : Fin p) :
    rightEigenvector P j i = (P : Matrix (Fin p) (Fin p) ℝ) i j := rfl
theorem rightEigenvector_eq_mulVec_single (j : Fin p) :
    rightEigenvector P j = (P : Matrix (Fin p) (Fin p) ℝ) *ᵥ Pi.single j 1 := by
  ext i; rw [Matrix.mulVec_single_one]; rfl

/-- Expansion coefficients $\Phi = P^{-1} v$ of $v \in \mathbb{R}^p$ in the columns of $P$. -/
@[expose] def expansionCoeff (v : Fin p → ℝ) : Fin p → ℝ :=
  (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *ᵥ v
theorem expansionCoeff_def :
    expansionCoeff P = fun v ↦ (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *ᵥ v := rfl
@[simp] theorem expansionCoeff_apply (v : Fin p → ℝ) :
    expansionCoeff P v = (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *ᵥ v := rfl

private lemma sum_smul_rightEigenvector (c : Fin p → ℝ) :
    ∑ j : Fin p, c j • rightEigenvector P j = (P : Matrix (Fin p) (Fin p) ℝ) *ᵥ c := by
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rightEigenvector_apply, Matrix.mulVec,
    dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Reassembling a vector from its eigenbasis expansion: $v = \sum_{j=1}^p \phi^j r^j$. -/
theorem sum_expansionCoeff_smul_rightEigenvector (v : Fin p → ℝ) :
    ∑ j : Fin p, expansionCoeff P v j • rightEigenvector P j = v := by
  rw [sum_smul_rightEigenvector, expansionCoeff_apply, Matrix.mulVec_mulVec, Units.mul_inv P,
    Matrix.one_mulVec]

/-- Weighted eigenbasis reconstruction:
$\sum_{j=1}^p (w_j \phi^j) r^j = (P \mathrm{diag}(w) P^{-1}) v$. -/
theorem sum_mul_expansionCoeff_smul_rightEigenvector (w v : Fin p → ℝ) :
    ∑ j : Fin p, (w j * expansionCoeff P v j) • rightEigenvector P j =
      ((P : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal w *
        (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ)) *ᵥ v := by
  rw [sum_smul_rightEigenvector, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← expansionCoeff_apply]
  congr 1; ext j; rw [Matrix.mulVec_diagonal]

private lemma inv_mul_eq_diagonal_mul_inv_of_conj {J : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hdiag : (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * J * (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal d) :
    (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * J =
      Matrix.diagonal d * (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) := by
  rw [← hdiag, Matrix.mul_assoc, Units.mul_inv P, Matrix.mul_one]

/-- Expansion coefficients of `J *ᵥ U` scale each eigenmode by `d j` when
`P⁻¹ * J * P = Matrix.diagonal d`. -/
theorem expansionCoeff_mulVec_eq {J : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hdiag : (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * J * (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal d) (U : Fin p → ℝ) (j : Fin p) :
    expansionCoeff P (J *ᵥ U) j = d j * expansionCoeff P U j := by
  rw [expansionCoeff_apply, Matrix.mulVec_mulVec, inv_mul_eq_diagonal_mul_inv_of_conj P hdiag,
    ← Matrix.mulVec_mulVec, ← expansionCoeff_apply, Matrix.mulVec_diagonal]

/-- When `P⁻¹ * J * P = Matrix.diagonal d`, `rightEigenvector P j` is a right eigenvector of
`J` with eigenvalue `d j`. -/
theorem mulVec_rightEigenvector_eq {J : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hdiag : (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * J * (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal d) (j : Fin p) :
    J *ᵥ rightEigenvector P j = d j • rightEigenvector P j := by
  have hmul : J * (P : Matrix (Fin p) (Fin p) ℝ) =
      (P : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal d := by
    rw [← hdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv P, Matrix.one_mul]
  rw [rightEigenvector_eq_mulVec_single, Matrix.mulVec_mulVec, hmul, ← Matrix.mulVec_mulVec,
    show Matrix.diagonal d *ᵥ (Pi.single j (1 : ℝ)) = d j • Pi.single j 1 from funext fun i ↦ by
      by_cases hij : i = j <;> simp [Matrix.mulVec_diagonal, hij],
    Matrix.mulVec_smul]
end EigenDecomposition

/-! ### Discontinuous Eigenvalue Splitting and Steger--Warming Equivalence -/

section DiscontinuousSplitting

/-- Positive discontinuous eigenvalue splitting coefficient `\phi^{j,+}`: `φ` when `0 ≤ lam`,
else `0`. -/
@[expose] noncomputable def discontinuousCoeffPos (lam φ : ℝ) : ℝ :=
  if 0 ≤ lam then φ else 0
theorem discontinuousCoeffPos_def (lam φ : ℝ) :
    discontinuousCoeffPos lam φ = if 0 ≤ lam then φ else 0 := rfl
@[simp] theorem discontinuousCoeffPos_of_nonneg {lam : ℝ} (h : 0 ≤ lam) (φ : ℝ) :
    discontinuousCoeffPos lam φ = φ := by simp [discontinuousCoeffPos_def, h]
@[simp] theorem discontinuousCoeffPos_of_neg {lam : ℝ} (h : lam < 0) (φ : ℝ) :
    discontinuousCoeffPos lam φ = 0 := by simp [discontinuousCoeffPos_def, h.not_ge]

/-- Negative discontinuous eigenvalue splitting coefficient `\phi^{j,-}`: `0` when `0 ≤ lam`,
else `φ`. -/
@[expose] noncomputable def discontinuousCoeffNeg (lam φ : ℝ) : ℝ :=
  if 0 ≤ lam then 0 else φ
theorem discontinuousCoeffNeg_def (lam φ : ℝ) :
    discontinuousCoeffNeg lam φ = if 0 ≤ lam then 0 else φ := rfl
@[simp] theorem discontinuousCoeffNeg_of_nonneg {lam : ℝ} (h : 0 ≤ lam) (φ : ℝ) :
    discontinuousCoeffNeg lam φ = 0 := by simp [discontinuousCoeffNeg_def, h]
@[simp] theorem discontinuousCoeffNeg_of_neg {lam : ℝ} (h : lam < 0) (φ : ℝ) :
    discontinuousCoeffNeg lam φ = φ := by simp [discontinuousCoeffNeg_def, h.not_ge]
@[simp] theorem discontinuousCoeffPos_add_discontinuousCoeffNeg (lam φ : ℝ) :
    discontinuousCoeffPos lam φ + discontinuousCoeffNeg lam φ = φ := by
  rcases le_or_gt 0 lam with h | h <;> simp [h]
theorem discontinuousCoeffPos_self (lam : ℝ) : discontinuousCoeffPos lam lam = max lam 0 := by
  rcases le_or_gt 0 lam with h | h <;> simp [h, le_of_lt]
theorem discontinuousCoeffNeg_self (lam : ℝ) : discontinuousCoeffNeg lam lam = min lam 0 := by
  rcases le_or_gt 0 lam with h | h <;> simp [h, le_of_lt]

variable {p : ℕ}

section DiscontinuousFlux
variable (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) (d : Fin p → ℝ)

/-- Discontinuous positive partial flux $F^{(+)} = \sum_{j=1}^p \phi^{j,+} r^j$. -/
noncomputable def discontinuousFluxPos (v : Fin p → ℝ) : Fin p → ℝ :=
  ∑ j : Fin p, discontinuousCoeffPos (d j) (expansionCoeff P v j) • rightEigenvector P j
theorem discontinuousFluxPos_def : discontinuousFluxPos P d = fun v ↦
    ∑ j : Fin p, discontinuousCoeffPos (d j) (expansionCoeff P v j) • rightEigenvector P j := by
  rfl
theorem discontinuousFluxPos_apply (v : Fin p → ℝ) : discontinuousFluxPos P d v =
    ∑ j : Fin p, discontinuousCoeffPos (d j) (expansionCoeff P v j) • rightEigenvector P j := by
  rfl

/-- Discontinuous negative partial flux $F^{(-)} = \sum_{j=1}^p \phi^{j,-} r^j$. -/
noncomputable def discontinuousFluxNeg (v : Fin p → ℝ) : Fin p → ℝ :=
  ∑ j : Fin p, discontinuousCoeffNeg (d j) (expansionCoeff P v j) • rightEigenvector P j
theorem discontinuousFluxNeg_def : discontinuousFluxNeg P d = fun v ↦
    ∑ j : Fin p, discontinuousCoeffNeg (d j) (expansionCoeff P v j) • rightEigenvector P j := by
  rfl
theorem discontinuousFluxNeg_apply (v : Fin p → ℝ) : discontinuousFluxNeg P d v =
    ∑ j : Fin p, discontinuousCoeffNeg (d j) (expansionCoeff P v j) • rightEigenvector P j := by
  rfl

theorem discontinuousFluxPos_add_discontinuousFluxNeg (v : Fin p → ℝ) :
    discontinuousFluxPos P d v + discontinuousFluxNeg P d v = v := by
  rw [discontinuousFluxPos_apply, discontinuousFluxNeg_apply, ← Finset.sum_add_distrib]
  simp_rw [← add_smul, discontinuousCoeffPos_add_discontinuousCoeffNeg]
  exact sum_expansionCoeff_smul_rightEigenvector P v
end DiscontinuousFlux

/-- The discontinuous eigenvalue-based partial fluxes form a flux splitting of `F`. -/
theorem isFluxSplitting_discontinuousFlux (F : (Fin p → ℝ) → Fin p → ℝ)
    (P : (Fin p → ℝ) → (Matrix (Fin p) (Fin p) ℝ)ˣ) (d : (Fin p → ℝ) → Fin p → ℝ) :
    IsFluxSplitting F (fun U ↦ discontinuousFluxPos (P U) (d U) (F U))
      (fun U ↦ discontinuousFluxNeg (P U) (d U) (F U)) := by
  rw [isFluxSplitting_iff]
  exact fun U ↦ discontinuousFluxPos_add_discontinuousFluxNeg (P U) (d U) (F U)

/-- **Euler's homogeneous function theorem**: if `F : E → G` is homogeneous of degree `1` and
Fréchet differentiable at `U`, then `fderiv ℝ F U U = F U`. -/
theorem IsHomogeneousMap.fderiv_apply_self {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → G} {U : E}
    (hF : IsHomogeneousMap ℝ F) (hdiff : DifferentiableAt ℝ F U) : fderiv ℝ F U U = F U := by
  have hg : HasDerivAt (fun r : ℝ ↦ r • U) U 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const U
  have hcomp : HasDerivAt (fun r : ℝ ↦ F (r • U)) (fderiv ℝ F U U) 1 :=
    (by simpa using hdiff.hasFDerivAt :
      HasFDerivAt F (fderiv ℝ F U) ((1 : ℝ) • U)).comp_hasDerivAt 1 hg
  have hlin : HasDerivAt (fun r : ℝ ↦ r • F U) (F U) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const (F U)
  rw [show (fun r : ℝ ↦ F (r • U)) = fun r : ℝ ↦ r • F U from funext fun r ↦ hF r U] at hcomp
  exact hcomp.unique hlin

private lemma homogeneous_apply_eq_mulVec {F : (Fin p → ℝ) → Fin p → ℝ} {U : Fin p → ℝ}
    {J : Matrix (Fin p) (Fin p) ℝ} (hF : IsHomogeneousMap ℝ F) (hdiff : DifferentiableAt ℝ F U)
    (hJ : Matrix.mulVecLin J = (fderiv ℝ F U).toLinearMap) : F U = J *ᵥ U := by
  change _ = Matrix.mulVecLin J U
  rw [hJ]; exact (IsHomogeneousMap.fderiv_apply_self hF hdiff).symm

theorem discontinuousFluxPos_mulVec (P : (Matrix (Fin p) (Fin p) ℝ)ˣ)
    {J : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hdiag : (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * J * (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal d) (U : Fin p → ℝ) :
    discontinuousFluxPos P d (J *ᵥ U) = ((P : Matrix (Fin p) (Fin p) ℝ) *
      Matrix.diagonal (fun j ↦ max (d j) 0) * (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ)) *ᵥ U := by
  rw [discontinuousFluxPos_apply, ← sum_mul_expansionCoeff_smul_rightEigenvector P _ U]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [expansionCoeff_mulVec_eq P hdiag U j]
  rcases le_or_gt 0 (d j) with hj | hj
  · rw [discontinuousCoeffPos_of_nonneg hj, max_eq_left hj]
  · rw [discontinuousCoeffPos_of_neg hj, max_eq_right hj.le, zero_mul]

theorem discontinuousFluxNeg_mulVec (P : (Matrix (Fin p) (Fin p) ℝ)ˣ)
    {J : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hdiag : (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * J * (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal d) (U : Fin p → ℝ) :
    discontinuousFluxNeg P d (J *ᵥ U) = ((P : Matrix (Fin p) (Fin p) ℝ) *
      Matrix.diagonal (fun j ↦ min (d j) 0) * (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ)) *ᵥ U := by
  rw [discontinuousFluxNeg_apply, ← sum_mul_expansionCoeff_smul_rightEigenvector P _ U]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [expansionCoeff_mulVec_eq P hdiag U j]
  rcases le_or_gt 0 (d j) with hj | hj
  · rw [discontinuousCoeffNeg_of_nonneg hj, min_eq_right hj, zero_mul]
  · rw [discontinuousCoeffNeg_of_neg hj, min_eq_left hj.le]

/-- **Steger--Warming equivalence** (positive flux): if `F` is degree-1 homogeneous and
differentiable at `U` with Jacobian `J` diagonalized by `P`, then `discontinuousFluxPos P d (F U)
= (P * diag(max(d, 0)) * P⁻¹) *ᵥ U`. -/
theorem discontinuousFluxPos_eq_stegerWarming {F : (Fin p → ℝ) → Fin p → ℝ}
    {U : Fin p → ℝ} {J : Matrix (Fin p) (Fin p) ℝ} (P : (Matrix (Fin p) (Fin p) ℝ)ˣ)
    {d : Fin p → ℝ} (hF : IsHomogeneousMap ℝ F) (hdiff : DifferentiableAt ℝ F U)
    (hJ : Matrix.mulVecLin J = (fderiv ℝ F U).toLinearMap)
    (hdiag : (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * J * (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal d) :
    discontinuousFluxPos P d (F U) = ((P : Matrix (Fin p) (Fin p) ℝ) *
      Matrix.diagonal (fun j ↦ max (d j) 0) * (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ)) *ᵥ U := by
  rw [homogeneous_apply_eq_mulVec hF hdiff hJ]; exact discontinuousFluxPos_mulVec P hdiag U

/-- **Steger--Warming equivalence** (negative flux): if `F` is degree-1 homogeneous and
differentiable at `U` with Jacobian `J` diagonalized by `P`, then `discontinuousFluxNeg P d (F U)
= (P * diag(min(d, 0)) * P⁻¹) *ᵥ U`. -/
theorem discontinuousFluxNeg_eq_stegerWarming {F : (Fin p → ℝ) → Fin p → ℝ}
    {U : Fin p → ℝ} {J : Matrix (Fin p) (Fin p) ℝ} (P : (Matrix (Fin p) (Fin p) ℝ)ˣ)
    {d : Fin p → ℝ} (hF : IsHomogeneousMap ℝ F) (hdiff : DifferentiableAt ℝ F U)
    (hJ : Matrix.mulVecLin J = (fderiv ℝ F U).toLinearMap)
    (hdiag : (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * J * (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal d) :
    discontinuousFluxNeg P d (F U) = ((P : Matrix (Fin p) (Fin p) ℝ) *
      Matrix.diagonal (fun j ↦ min (d j) 0) * (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ)) *ᵥ U := by
  rw [homogeneous_apply_eq_mulVec hF hdiff hJ]; exact discontinuousFluxNeg_mulVec P hdiag U

end DiscontinuousSplitting

/-! ### Sigmoid Weighted Flux Splitting, Scale Invariance, and Asymptotics -/

section WeightedSplitting

/-- Maximum characteristic speed $\max_j |\lambda^j|$ for a nonempty spectrum `d : Fin p → ℝ`. -/
noncomputable def maxAbsEig {p : ℕ} [NeZero p] (d : Fin p → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |d j|)
theorem maxAbsEig_def {p : ℕ} [NeZero p] : (maxAbsEig : (Fin p → ℝ) → ℝ) =
    fun d ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |d j|) := by rfl
theorem maxAbsEig_apply {p : ℕ} [NeZero p] (d : Fin p → ℝ) :
    maxAbsEig d = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |d j|) := by rfl
theorem maxAbsEig_nonneg {p : ℕ} [NeZero p] (d : Fin p → ℝ) : 0 ≤ maxAbsEig d :=
  le_trans (abs_nonneg (d 0)) (Finset.le_sup' (fun j ↦ |d j|) (Finset.mem_univ (0 : Fin p)))
theorem abs_le_maxAbsEig {p : ℕ} [NeZero p] (d : Fin p → ℝ) (j : Fin p) :
    |d j| ≤ maxAbsEig d := Finset.le_sup' (fun k ↦ |d k|) (Finset.mem_univ j)
theorem maxAbsEig_pos_iff {p : ℕ} [NeZero p] (d : Fin p → ℝ) :
    0 < maxAbsEig d ↔ ∃ j : Fin p, d j ≠ 0 := by
  rw [maxAbsEig_apply, Finset.lt_sup'_iff]; simp only [Finset.mem_univ, true_and, abs_pos]

/-- Continuity of the maximum characteristic speed `maxAbsEig` on `Fin p → ℝ`. -/
theorem continuous_maxAbsEig {p : ℕ} [NeZero p] :
    Continuous (maxAbsEig : (Fin p → ℝ) → ℝ) := by
  have hsup : Continuous
      (Finset.univ.sup' Finset.univ_nonempty (fun j (d : Fin p → ℝ) ↦ |d j|)) :=
    Finset.sup'_induction (p := fun f : (Fin p → ℝ) → ℝ ↦ Continuous f)
      Finset.univ_nonempty (fun j (d : Fin p → ℝ) ↦ |d j|)
      (fun _ hf₁ _ hf₂ ↦ hf₁.sup hf₂)
      (fun j _ ↦ (continuous_apply j).abs)
  refine hsup.congr fun d ↦ ?_
  rw [maxAbsEig_apply, Finset.sup'_apply]

/-- Sigmoid weighting function
$\alpha(\lambda / |\lambda_{\max}|; k) = (1 + e^{-k \lambda / |\lambda_{\max}|})^{-1}$. -/
@[expose] noncomputable def sigmoidWeight (k lam lamMax : ℝ) : ℝ :=
  Real.sigmoid (k * (lam / lamMax))
theorem sigmoidWeight_def (k lam lamMax : ℝ) :
    sigmoidWeight k lam lamMax = Real.sigmoid (k * (lam / lamMax)) := rfl
theorem sigmoidWeight_eq (k lam lamMax : ℝ) :
    sigmoidWeight k lam lamMax = (1 + Real.exp (-(k * (lam / lamMax))))⁻¹ := by
  rw [sigmoidWeight_def, Real.sigmoid_def]
theorem sigmoidWeight_pos (k lam lamMax : ℝ) : 0 < sigmoidWeight k lam lamMax :=
  Real.sigmoid_pos _
theorem sigmoidWeight_lt_one (k lam lamMax : ℝ) : sigmoidWeight k lam lamMax < 1 :=
  Real.sigmoid_lt_one _
@[simp] theorem sigmoidWeight_zero (k lamMax : ℝ) : sigmoidWeight k 0 lamMax = 1 / 2 := by
  rw [sigmoidWeight_def, zero_div, mul_zero, Real.sigmoid_zero, one_div]
theorem sigmoidWeight_scale_invariant {a : ℝ} (ha : a ≠ 0) (k lam lamMax : ℝ) :
    sigmoidWeight k (a * lam) (a * lamMax) = sigmoidWeight k lam lamMax := by
  rw [sigmoidWeight_def, sigmoidWeight_def, mul_div_mul_left _ _ ha]

private lemma sigmoid_eq_half_iff (x : ℝ) : Real.sigmoid x = 1 / 2 ↔ x = 0 := by
  rw [Real.sigmoid_def, one_div, inv_inj]
  have h1 : 1 + Real.exp (-x) = 2 ↔ Real.exp (-x) = 1 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [h1, Real.exp_eq_one_iff, neg_eq_zero]

/-- For a nonzero normalization scale `lamMax ≠ 0`, `sigmoidWeight k lam lamMax = 1 / 2` holds if
and only if `k = 0` or `lam = 0`. -/
theorem sigmoidWeight_eq_half_iff {k lam lamMax : ℝ} (hmax : lamMax ≠ 0) :
    sigmoidWeight k lam lamMax = 1 / 2 ↔ k = 0 ∨ lam = 0 := by
  rw [sigmoidWeight_def, sigmoid_eq_half_iff, mul_eq_zero, div_eq_zero_iff]
  exact or_congr_right ⟨fun h ↦ h.resolve_right hmax, Or.inl⟩

/-- Weighted positive splitting coefficient $\psi^{j,+} = \alpha \phi^j$. -/
@[expose] noncomputable def weightedCoeffPos (k lam lamMax φ : ℝ) : ℝ :=
  sigmoidWeight k lam lamMax * φ
theorem weightedCoeffPos_def :
    weightedCoeffPos = fun k lam lamMax φ ↦ sigmoidWeight k lam lamMax * φ := rfl
@[simp] theorem weightedCoeffPos_apply (k lam lamMax φ : ℝ) :
    weightedCoeffPos k lam lamMax φ = sigmoidWeight k lam lamMax * φ := rfl

/-- Weighted negative splitting coefficient $\psi^{j,-} = (1 - \alpha) \phi^j$. -/
@[expose] noncomputable def weightedCoeffNeg (k lam lamMax φ : ℝ) : ℝ :=
  (1 - sigmoidWeight k lam lamMax) * φ
theorem weightedCoeffNeg_def :
    weightedCoeffNeg = fun k lam lamMax φ ↦ (1 - sigmoidWeight k lam lamMax) * φ := rfl
@[simp] theorem weightedCoeffNeg_apply (k lam lamMax φ : ℝ) :
    weightedCoeffNeg k lam lamMax φ = (1 - sigmoidWeight k lam lamMax) * φ := rfl
theorem weightedCoeffPos_add_weightedCoeffNeg (k lam lamMax φ : ℝ) :
    weightedCoeffPos k lam lamMax φ + weightedCoeffNeg k lam lamMax φ = φ := by
  rw [weightedCoeffPos_apply, weightedCoeffNeg_apply]; ring

variable {p : ℕ}

section WeightedFlux
variable (k lamMax : ℝ) (P : (Matrix (Fin p) (Fin p) ℝ)ˣ)

/-- Sigmoid-weighted positive partial flux $\mathcal{F}^{(+)} = \sum_{j=1}^p \psi^{j,+} r^j$. -/
noncomputable def weightedFluxPos (d v : Fin p → ℝ) : Fin p → ℝ :=
  ∑ j : Fin p, weightedCoeffPos k (d j) lamMax (expansionCoeff P v j) • rightEigenvector P j
theorem weightedFluxPos_def (d : Fin p → ℝ) : weightedFluxPos k lamMax P d = fun v ↦
    ∑ j : Fin p,
      weightedCoeffPos k (d j) lamMax (expansionCoeff P v j) • rightEigenvector P j := by rfl
theorem weightedFluxPos_apply (d v : Fin p → ℝ) : weightedFluxPos k lamMax P d v =
    ∑ j : Fin p,
      weightedCoeffPos k (d j) lamMax (expansionCoeff P v j) • rightEigenvector P j := by rfl

/-- Sigmoid-weighted negative partial flux $\mathcal{F}^{(-)} = \sum_{j=1}^p \psi^{j,-} r^j$. -/
noncomputable def weightedFluxNeg (d v : Fin p → ℝ) : Fin p → ℝ :=
  ∑ j : Fin p, weightedCoeffNeg k (d j) lamMax (expansionCoeff P v j) • rightEigenvector P j
theorem weightedFluxNeg_def (d : Fin p → ℝ) : weightedFluxNeg k lamMax P d = fun v ↦
    ∑ j : Fin p,
      weightedCoeffNeg k (d j) lamMax (expansionCoeff P v j) • rightEigenvector P j := by rfl
theorem weightedFluxNeg_apply (d v : Fin p → ℝ) : weightedFluxNeg k lamMax P d v =
    ∑ j : Fin p,
      weightedCoeffNeg k (d j) lamMax (expansionCoeff P v j) • rightEigenvector P j := by rfl

theorem weightedFluxPos_add_weightedFluxNeg (d v : Fin p → ℝ) :
    weightedFluxPos k lamMax P d v + weightedFluxNeg k lamMax P d v = v := by
  rw [weightedFluxPos_apply, weightedFluxNeg_apply, ← Finset.sum_add_distrib]
  simp_rw [← add_smul, weightedCoeffPos_add_weightedCoeffNeg]
  exact sum_expansionCoeff_smul_rightEigenvector P v

/-- When all eigenvalues vanish (`d = 0`), `weightedFluxPos` equals `(1 / 2) • v`. -/
theorem weightedFluxPos_at_zero_weights (v : Fin p → ℝ) :
    weightedFluxPos k lamMax P 0 v = (1 / 2 : ℝ) • v := by
  rw [weightedFluxPos_apply]
  simp only [Pi.zero_apply, weightedCoeffPos_apply, sigmoidWeight_zero, mul_smul]
  rw [← Finset.smul_sum, sum_expansionCoeff_smul_rightEigenvector]

/-- When all eigenvalues vanish (`d = 0`), `weightedFluxNeg` equals `(1 / 2) • v`. -/
theorem weightedFluxNeg_at_zero_weights (v : Fin p → ℝ) :
    weightedFluxNeg k lamMax P 0 v = (1 / 2 : ℝ) • v := by
  rw [eq_sub_of_add_eq' (weightedFluxPos_add_weightedFluxNeg k lamMax P 0 v),
    weightedFluxPos_at_zero_weights]
  module

end WeightedFlux

/-- For a fixed nonzero normalization scale `lamMax ≠ 0`, as all eigenvalues approach `0`,
`weightedFluxPos` tends continuously to `(1 / 2) • v`. -/
theorem tendsto_weightedFluxPos_nhds_zero (k : ℝ) {lamMax : ℝ} (hmax : lamMax ≠ 0)
    (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) (v : Fin p → ℝ) :
    Filter.Tendsto (fun d : Fin p → ℝ ↦ weightedFluxPos k lamMax P d v)
      (nhds 0) (nhds ((1 / 2 : ℝ) • v)) := by
  have hcont : ContinuousAt (fun d : Fin p → ℝ ↦ weightedFluxPos k lamMax P d v) 0 := by
    simp_rw [weightedFluxPos_apply, weightedCoeffPos_apply, sigmoidWeight_def]
    rw [ContinuousAt]
    refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    have hdiv : ContinuousAt (fun d : Fin p → ℝ ↦ d j / lamMax) 0 :=
      (continuous_apply j).continuousAt.div continuousAt_const hmax
    have hk : ContinuousAt (fun d : Fin p → ℝ ↦ k * (d j / lamMax)) 0 :=
      continuousAt_const.mul hdiv
    exact ((continuous_sigmoid.continuousAt.comp hk).mul continuousAt_const).smul
      continuousAt_const
  rw [← weightedFluxPos_at_zero_weights k lamMax P v]
  exact hcont.tendsto

/-- For a fixed nonzero normalization scale `lamMax ≠ 0`, as all eigenvalues approach `0`,
`weightedFluxNeg` tends continuously to `(1 / 2) • v`. -/
theorem tendsto_weightedFluxNeg_nhds_zero (k : ℝ) {lamMax : ℝ} (hmax : lamMax ≠ 0)
    (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) (v : Fin p → ℝ) :
    Filter.Tendsto (fun d : Fin p → ℝ ↦ weightedFluxNeg k lamMax P d v)
      (nhds 0) (nhds ((1 / 2 : ℝ) • v)) := by
  rw [show (fun d : Fin p → ℝ ↦ weightedFluxNeg k lamMax P d v) =
        fun d ↦ v - weightedFluxPos k lamMax P d v from
      funext fun d ↦ eq_sub_of_add_eq' (weightedFluxPos_add_weightedFluxNeg k lamMax P d v),
    show (1 / 2 : ℝ) • v = v - (1 / 2 : ℝ) • v by module]
  exact tendsto_const_nhds.sub (tendsto_weightedFluxPos_nhds_zero k hmax P v)

/-- Under the spectral-radius normalization `lamMax = maxAbsEig d`, `weightedFluxPos` is
continuous in the eigenvalue vector `d` at every state `d₀` with `0 < maxAbsEig d₀` (including
transonic states where an individual eigenvalue vanishes). -/
theorem continuousAt_weightedFluxPos_maxAbsEig [NeZero p] (k : ℝ)
    (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) (v : Fin p → ℝ) {d₀ : Fin p → ℝ}
    (hd₀ : 0 < maxAbsEig d₀) :
    ContinuousAt (fun d : Fin p → ℝ ↦ weightedFluxPos k (maxAbsEig d) P d v) d₀ := by
  simp_rw [weightedFluxPos_apply, weightedCoeffPos_apply, sigmoidWeight_def]
  rw [ContinuousAt]
  refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
  have hdiv : ContinuousAt (fun d : Fin p → ℝ ↦ d j / maxAbsEig d) d₀ :=
    (continuous_apply j).continuousAt.div continuous_maxAbsEig.continuousAt hd₀.ne'
  have hk : ContinuousAt (fun d : Fin p → ℝ ↦ k * (d j / maxAbsEig d)) d₀ :=
    continuousAt_const.mul hdiv
  exact ((continuous_sigmoid.continuousAt.comp hk).mul continuousAt_const).smul continuousAt_const

/-- Under the spectral-radius normalization `lamMax = maxAbsEig d`, `weightedFluxNeg` is
continuous in the eigenvalue vector `d` at every state `d₀` with `0 < maxAbsEig d₀`. -/
theorem continuousAt_weightedFluxNeg_maxAbsEig [NeZero p] (k : ℝ)
    (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) (v : Fin p → ℝ) {d₀ : Fin p → ℝ}
    (hd₀ : 0 < maxAbsEig d₀) :
    ContinuousAt (fun d : Fin p → ℝ ↦ weightedFluxNeg k (maxAbsEig d) P d v) d₀ := by
  have heq : (fun d : Fin p → ℝ ↦ weightedFluxNeg k (maxAbsEig d) P d v) =
      fun d ↦ v - weightedFluxPos k (maxAbsEig d) P d v :=
    funext fun d ↦ eq_sub_of_add_eq' (weightedFluxPos_add_weightedFluxNeg k (maxAbsEig d) P d v)
  rw [heq]
  exact continuousAt_const.sub (continuousAt_weightedFluxPos_maxAbsEig k P v hd₀)

/-- Mode-wise transonic continuity under `lamMax = maxAbsEig d`: if `0 < maxAbsEig d₀` and mode
`j₀` passes through sonic speed (`d₀ j₀ = 0`), its positive weighted coefficient converges to
`(1 / 2) * φ` as `d → d₀`. -/
theorem tendsto_weightedCoeffPos_maxAbsEig_of_zero [NeZero p] (k φ : ℝ) {d₀ : Fin p → ℝ}
    (hd₀ : 0 < maxAbsEig d₀) {j₀ : Fin p} (hj₀ : d₀ j₀ = 0) :
    Filter.Tendsto (fun d : Fin p → ℝ ↦ weightedCoeffPos k (d j₀) (maxAbsEig d) φ)
      (nhds d₀) (nhds ((1 / 2) * φ)) := by
  have hcont : ContinuousAt (fun d : Fin p → ℝ ↦ weightedCoeffPos k (d j₀) (maxAbsEig d) φ) d₀ := by
    simp_rw [weightedCoeffPos_apply, sigmoidWeight_def]
    have hdiv : ContinuousAt (fun d : Fin p → ℝ ↦ d j₀ / maxAbsEig d) d₀ :=
      (continuous_apply j₀).continuousAt.div continuous_maxAbsEig.continuousAt hd₀.ne'
    exact (continuous_sigmoid.continuousAt.comp (continuousAt_const.mul hdiv)).mul
      continuousAt_const
  have hval : weightedCoeffPos k (d₀ j₀) (maxAbsEig d₀) φ = (1 / 2) * φ := by
    rw [weightedCoeffPos_apply, hj₀, sigmoidWeight_zero]
  rw [← hval]
  exact hcont.tendsto

/-- As the steepness parameter `k → 0`, `weightedFluxPos k (maxAbsEig d) P d v` converges to the
centered split `(1 / 2) • v`. -/
theorem tendsto_weightedFluxPos_nhds_zero_k [NeZero p] (P : (Matrix (Fin p) (Fin p) ℝ)ˣ)
    (d v : Fin p → ℝ) :
    Filter.Tendsto (fun k : ℝ ↦ weightedFluxPos k (maxAbsEig d) P d v)
      (nhds 0) (nhds ((1 / 2 : ℝ) • v)) := by
  have hcont : Continuous (fun k : ℝ ↦ weightedFluxPos k (maxAbsEig d) P d v) := by
    simp_rw [weightedFluxPos_apply, weightedCoeffPos_apply, sigmoidWeight_def]
    refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
    exact ((continuous_sigmoid.comp (continuous_id.mul continuous_const)).mul
      continuous_const).smul continuous_const
  have h0 : weightedFluxPos 0 (maxAbsEig d) P d v = (1 / 2 : ℝ) • v := by
    rw [weightedFluxPos_apply]
    have hw : ∀ j : Fin p, sigmoidWeight 0 (d j) (maxAbsEig d) = 1 / 2 := fun j ↦ by
      rw [sigmoidWeight_def, zero_mul, Real.sigmoid_zero, one_div]
    simp only [weightedCoeffPos_apply, hw, mul_smul]
    rw [← Finset.smul_sum, sum_expansionCoeff_smul_rightEigenvector]
  rw [← h0]
  exact hcont.continuousAt.tendsto

/-- Sharp characterization under `lamMax = maxAbsEig d` (`0 < maxAbsEig d`): `weightedFluxPos`
equals `(1 / 2) • F` if and only if for every mode `j`, `k = 0`, `d j = 0`, or the eigenbasis
coefficient `expansionCoeff P F j` vanishes. -/
theorem weightedFluxPos_maxAbsEig_eq_half_iff [NeZero p] (k : ℝ)
    (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) {d : Fin p → ℝ} (hd : 0 < maxAbsEig d) (F : Fin p → ℝ) :
    weightedFluxPos k (maxAbsEig d) P d F = (1 / 2 : ℝ) • F ↔
      ∀ j : Fin p, k = 0 ∨ d j = 0 ∨ expansionCoeff P F j = 0 := by
  have hL : weightedFluxPos k (maxAbsEig d) P d F =
      (P : Matrix (Fin p) (Fin p) ℝ) *ᵥ
        fun j ↦ sigmoidWeight k (d j) (maxAbsEig d) * expansionCoeff P F j := by
    rw [weightedFluxPos_apply, ← sum_smul_rightEigenvector]; rfl
  have hR : (1 / 2 : ℝ) • F =
      (P : Matrix (Fin p) (Fin p) ℝ) *ᵥ fun j ↦ (1 / 2 : ℝ) * expansionCoeff P F j := by
    conv_lhs => rw [← sum_expansionCoeff_smul_rightEigenvector P F, sum_smul_rightEigenvector]
    rw [← Matrix.mulVec_smul]; rfl
  have hinj : ∀ u w : Fin p → ℝ,
      (P : Matrix (Fin p) (Fin p) ℝ) *ᵥ u = (P : Matrix (Fin p) (Fin p) ℝ) *ᵥ w ↔ u = w := by
    intro u w
    refine ⟨fun h ↦ ?_, congrArg _⟩
    have h' := congrArg ((↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *ᵥ ·) h
    simpa only [Matrix.mulVec_mulVec, Units.inv_mul P, Matrix.one_mulVec] using h'
  rw [hL, hR, hinj, funext_iff]
  refine forall_congr' fun j ↦ ?_
  have hmul : sigmoidWeight k (d j) (maxAbsEig d) * expansionCoeff P F j =
        (1 / 2 : ℝ) * expansionCoeff P F j ↔
      sigmoidWeight k (d j) (maxAbsEig d) = 1 / 2 ∨ expansionCoeff P F j = 0 := by
    constructor
    · intro h
      have hsub : (sigmoidWeight k (d j) (maxAbsEig d) - 1 / 2) * expansionCoeff P F j = 0 := by
        linarith
      exact (mul_eq_zero.mp hsub).imp sub_eq_zero.mp id
    · rintro (h | h) <;> simp [h]
  rw [hmul, sigmoidWeight_eq_half_iff hd.ne', or_assoc]

/-- Counterexample at a transonic state (`p = 2`, `P = 1`, `d = ![0, 2]`, `F = ![1, 2]`, `k = 2`)
showing that under `lamMax = maxAbsEig d`, vanishing of a single eigenvalue (`d 0 = 0`) does not
yield `weightedFluxPos = (1 / 2) • F` when a nonzero eigenvalue carries a nonzero flux component. -/
theorem weightedFluxPos_maxAbsEig_ne_half_at_transonic :
    let P : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := 1
    let d : Fin 2 → ℝ := ![0, 2]
    let F : Fin 2 → ℝ := ![1, 2]
    d 0 = 0 ∧ 0 < maxAbsEig d ∧
      weightedFluxPos 2 (maxAbsEig d) P d F ≠ (1 / 2 : ℝ) • F := by
  intro P d F
  have hmax : 0 < maxAbsEig d := (maxAbsEig_pos_iff d).mpr ⟨1, by norm_num [d]⟩
  refine ⟨rfl, hmax, fun heq ↦ ?_⟩
  have hj := ((weightedFluxPos_maxAbsEig_eq_half_iff 2 P hmax F).mp heq) 1
  simp [P, d, F, expansionCoeff_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hj

/-- Counterexample as `d = ![ε] → 0⁺` (`p = 1`, `P = 1`, `F = ![1]`, `k = 2`) showing that under
scale-invariant normalization `lamMax = maxAbsEig d`, `weightedFluxPos` stays constant at
`![Real.sigmoid 2]` for all `ε > 0` and does not converge to `(1 / 2) • F`. -/
theorem not_tendsto_weightedFluxPos_maxAbsEig_nhdsWithin_pos :
    let P : (Matrix (Fin 1) (Fin 1) ℝ)ˣ := 1
    let F : Fin 1 → ℝ := ![1]
    (∀ ε : ℝ, 0 < ε → 0 < maxAbsEig ![ε]) ∧
      ¬Filter.Tendsto
        (fun ε : ℝ ↦ weightedFluxPos 2 (maxAbsEig ![ε]) P ![ε] F)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ((1 / 2 : ℝ) • F)) := by
  intro P F
  have hpos : ∀ ε : ℝ, 0 < ε → 0 < maxAbsEig (![ε] : Fin 1 → ℝ) :=
    fun ε hε ↦ (maxAbsEig_pos_iff ![ε]).mpr ⟨0, hε.ne'⟩
  refine ⟨hpos, fun ht ↦ ?_⟩
  have hev : (fun ε : ℝ ↦ weightedFluxPos 2 (maxAbsEig ![ε]) P ![ε] F 0)
      =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)] fun _ ↦ Real.sigmoid 2 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hmax_eq : maxAbsEig (![ε] : Fin 1 → ℝ) = ε := by
      refine le_antisymm ?_ ?_
      · rw [maxAbsEig_apply]
        exact Finset.sup'_le _ _ fun j _ ↦ by fin_cases j; simp [abs_of_pos hε]
      · exact le_trans (by simp [abs_of_pos hε] : ε ≤ |![ε] (0 : Fin 1)|)
          (abs_le_maxAbsEig ![ε] 0)
    rw [weightedFluxPos_apply, Fin.sum_univ_one, hmax_eq]
    simp [P, F, weightedCoeffPos_apply, sigmoidWeight_def, div_self hε.ne', expansionCoeff_apply,
      rightEigenvector_apply]
  have ht0 : Filter.Tendsto (fun ε : ℝ ↦ weightedFluxPos 2 (maxAbsEig ![ε]) P ![ε] F 0)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (((1 / 2 : ℝ) • F) 0)) :=
    (continuous_apply (0 : Fin 1)).continuousAt.tendsto.comp ht
  have heq : Real.sigmoid 2 = (((1 / 2 : ℝ) • F) 0) :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) ht0
  have hhalf : Real.sigmoid 2 = 1 / 2 := by simpa [F] using heq
  have h20 : (2 : ℝ) = 0 := (sigmoid_eq_half_iff 2).mp hhalf
  norm_num at h20

/-- The sigmoid-weighted partial fluxes form a flux splitting of `F`. -/
theorem isFluxSplitting_weightedFlux (k : ℝ) (lamMax : (Fin p → ℝ) → ℝ)
    (F : (Fin p → ℝ) → Fin p → ℝ) (P : (Fin p → ℝ) → (Matrix (Fin p) (Fin p) ℝ)ˣ)
    (d : (Fin p → ℝ) → Fin p → ℝ) :
    IsFluxSplitting F (fun U ↦ weightedFluxPos k (lamMax U) (P U) (d U) (F U))
      (fun U ↦ weightedFluxNeg k (lamMax U) (P U) (d U) (F U)) := by
  rw [isFluxSplitting_iff]
  exact fun U ↦ weightedFluxPos_add_weightedFluxNeg k (lamMax U) (P U) (d U) (F U)

private lemma tendsto_sigmoidWeight_atTop_of_pos {lam lamMax : ℝ} (hlam : 0 < lam)
    (hmax : 0 < lamMax) :
    Filter.Tendsto (fun k : ℝ ↦ sigmoidWeight k lam lamMax) Filter.atTop (nhds 1) := by
  simp_rw [sigmoidWeight_def]
  exact Real.tendsto_sigmoid_atTop.comp (Filter.tendsto_id.atTop_mul_const (div_pos hlam hmax))

private lemma tendsto_sigmoidWeight_atTop_of_neg {lam lamMax : ℝ} (hlam : lam < 0)
    (hmax : 0 < lamMax) :
    Filter.Tendsto (fun k : ℝ ↦ sigmoidWeight k lam lamMax) Filter.atTop (nhds 0) := by
  simp_rw [sigmoidWeight_def]
  exact Real.tendsto_sigmoid_atBot.comp
    (Filter.tendsto_id.atTop_mul_const_of_neg (div_neg_of_neg_of_pos hlam hmax))

/-- Sharp `k → ∞` convergence of `weightedFluxPos` to `discontinuousFluxPos` under `0 < lamMax`
and vanishing zero-eigenvalue flux components. -/
theorem tendsto_weightedFluxPos_atTop {lamMax : ℝ} (hmax : 0 < lamMax)
    (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) {d F : Fin p → ℝ}
    (hzero : ∀ j : Fin p, d j ≠ 0 ∨ expansionCoeff P F j = 0) :
    Filter.Tendsto (fun k : ℝ ↦ weightedFluxPos k lamMax P d F)
      Filter.atTop (nhds (discontinuousFluxPos P d F)) := by
  simp_rw [weightedFluxPos_apply, discontinuousFluxPos_apply]
  refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
  rcases hzero j with hne | hcoeff
  · rcases lt_or_gt_of_ne hne with hneg | hpos
    · rw [discontinuousCoeffPos_of_neg hneg, zero_smul]
      simpa [weightedCoeffPos_apply] using
        ((tendsto_sigmoidWeight_atTop_of_neg hneg hmax).mul_const _).smul_const
          (rightEigenvector P j)
    · rw [discontinuousCoeffPos_of_nonneg hpos.le]
      simpa [weightedCoeffPos_apply] using
        ((tendsto_sigmoidWeight_atTop_of_pos hpos hmax).mul_const _).smul_const
          (rightEigenvector P j)
  · rcases le_or_gt 0 (d j) with h | h <;> simp [weightedCoeffPos_apply, hcoeff, h]

/-- Sharp `k → ∞` convergence of `weightedFluxNeg` to `discontinuousFluxNeg` under `0 < lamMax`
and vanishing zero-eigenvalue flux components. -/
theorem tendsto_weightedFluxNeg_atTop {lamMax : ℝ} (hmax : 0 < lamMax)
    (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) {d F : Fin p → ℝ}
    (hzero : ∀ j : Fin p, d j ≠ 0 ∨ expansionCoeff P F j = 0) :
    Filter.Tendsto (fun k : ℝ ↦ weightedFluxNeg k lamMax P d F)
      Filter.atTop (nhds (discontinuousFluxNeg P d F)) := by
  rw [show (fun k : ℝ ↦ weightedFluxNeg k lamMax P d F) =
        fun k ↦ F - weightedFluxPos k lamMax P d F from
      funext fun k ↦ eq_sub_of_add_eq' (weightedFluxPos_add_weightedFluxNeg k lamMax P d F),
    eq_sub_of_add_eq' (discontinuousFluxPos_add_discontinuousFluxNeg P d F)]
  exact tendsto_const_nhds.sub (tendsto_weightedFluxPos_atTop hmax P hzero)

/-- For linear fluxes `F = J *ᵥ U` diagonalized by `P`, `d j = 0` forces
`expansionCoeff P (J *ᵥ U) j = 0`, giving unconditional `k → ∞` convergence of
`weightedFluxPos` to `discontinuousFluxPos`. -/
theorem tendsto_weightedFluxPos_atTop_mulVec {lamMax : ℝ} (hmax : 0 < lamMax)
    (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) {J : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hdiag : (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * J * (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal d) (U : Fin p → ℝ) :
    Filter.Tendsto (fun k : ℝ ↦ weightedFluxPos k lamMax P d (J *ᵥ U))
      Filter.atTop (nhds (discontinuousFluxPos P d (J *ᵥ U))) :=
  tendsto_weightedFluxPos_atTop hmax P fun j ↦
    if hj : d j = 0 then Or.inr (by rw [expansionCoeff_mulVec_eq P hdiag U j, hj, zero_mul])
    else Or.inl hj

/-- For linear fluxes `F = J *ᵥ U` diagonalized by `P`, `weightedFluxNeg` converges
unconditionally to `discontinuousFluxNeg` as `k → ∞`. -/
theorem tendsto_weightedFluxNeg_atTop_mulVec {lamMax : ℝ} (hmax : 0 < lamMax)
    (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) {J : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hdiag : (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * J * (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal d) (U : Fin p → ℝ) :
    Filter.Tendsto (fun k : ℝ ↦ weightedFluxNeg k lamMax P d (J *ᵥ U))
      Filter.atTop (nhds (discontinuousFluxNeg P d (J *ᵥ U))) :=
  tendsto_weightedFluxNeg_atTop hmax P fun j ↦
    if hj : d j = 0 then Or.inr (by rw [expansionCoeff_mulVec_eq P hdiag U j, hj, zero_mul])
    else Or.inl hj

/-- For differentiable degree-1 homogeneous fluxes `F` with diagonalizable Jacobian at `U`,
`weightedFluxPos` converges to `discontinuousFluxPos` as `k → ∞`. -/
theorem tendsto_weightedFluxPos_atTop_of_isHomogeneous {lamMax : ℝ} (hmax : 0 < lamMax)
    {F : (Fin p → ℝ) → Fin p → ℝ} {U : Fin p → ℝ} {J : Matrix (Fin p) (Fin p) ℝ}
    (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) {d : Fin p → ℝ} (hF : IsHomogeneousMap ℝ F)
    (hdiff : DifferentiableAt ℝ F U) (hJ : Matrix.mulVecLin J = (fderiv ℝ F U).toLinearMap)
    (hdiag : (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * J * (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal d) :
    Filter.Tendsto (fun k : ℝ ↦ weightedFluxPos k lamMax P d (F U))
      Filter.atTop (nhds (discontinuousFluxPos P d (F U))) := by
  rw [homogeneous_apply_eq_mulVec hF hdiff hJ]
  exact tendsto_weightedFluxPos_atTop_mulVec hmax P hdiag U

/-- Counterexample showing that for non-homogeneous fluxes with a zero eigenvalue and nonzero
eigenbasis mode (`p = 1`, `P = 1`, `d = ![0]`, `F = ![1]`, `lamMax = 1`), `weightedFluxPos` equals
`![1 / 2]` for every `k` and does not converge to `discontinuousFluxPos = ![1]`. -/
theorem weightedFluxPos_atTop_ne_discontinuous_at_zero_eig :
    (∀ k : ℝ, weightedFluxPos k 1 (1 : (Matrix (Fin 1) (Fin 1) ℝ)ˣ) ![0] ![1] = ![1 / 2]) ∧
      discontinuousFluxPos (1 : (Matrix (Fin 1) (Fin 1) ℝ)ˣ) ![0] ![1] = ![1] ∧
      ¬Filter.Tendsto (fun k : ℝ ↦
          weightedFluxPos k 1 (1 : (Matrix (Fin 1) (Fin 1) ℝ)ˣ) ![0] ![1])
        Filter.atTop
        (nhds (discontinuousFluxPos (1 : (Matrix (Fin 1) (Fin 1) ℝ)ˣ) ![0] ![1])) := by
  have hweight : ∀ k : ℝ,
      weightedFluxPos k 1 (1 : (Matrix (Fin 1) (Fin 1) ℝ)ˣ) ![0] ![1] = ![1 / 2] := fun k ↦ by
    rw [show (![0] : Fin 1 → ℝ) = 0 from funext fun i ↦ by fin_cases i; rfl,
      weightedFluxPos_at_zero_weights]
    ext i; fin_cases i; simp
  have hdisc : discontinuousFluxPos (1 : (Matrix (Fin 1) (Fin 1) ℝ)ˣ) ![0] ![1] = ![1] := by
    rw [discontinuousFluxPos_apply, Fin.sum_univ_one]; ext i; fin_cases i
    simp [discontinuousCoeffPos_of_nonneg, expansionCoeff_apply, rightEigenvector_apply]
  refine ⟨hweight, hdisc, fun ht ↦ ?_⟩
  simp_rw [hweight, hdisc] at ht
  have hcoord := congrFun (tendsto_const_nhds_iff.mp ht) 0; norm_num at hcoord

/-- Counterexample with strictly positive spectral radius `maxAbsEig d = 2 > 0` (`p = 2`, `P = 1`,
`d = ![0, 2]`, `F = ![1, 2]`) showing that even under exact eigenvalue normalization
`lamMax = maxAbsEig d`, `weightedFluxPos` fails to converge to `discontinuousFluxPos` as `k → ∞`
when a zero eigenvalue carries a nonzero flux component. -/
theorem weightedFluxPos_atTop_ne_discontinuous_maxAbsEig :
    let P : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := 1
    let d : Fin 2 → ℝ := ![0, 2]
    let F : Fin 2 → ℝ := ![1, 2]
    0 < maxAbsEig d ∧
      ¬Filter.Tendsto (fun k : ℝ ↦ weightedFluxPos k (maxAbsEig d) P d F)
        Filter.atTop (nhds (discontinuousFluxPos P d F)) := by
  intro P d F
  have hmax : 0 < maxAbsEig d := (maxAbsEig_pos_iff d).mpr ⟨1, by norm_num [d]⟩
  refine ⟨hmax, fun ht ↦ ?_⟩
  have ht0 : Filter.Tendsto (fun k : ℝ ↦ weightedFluxPos k (maxAbsEig d) P d F 0)
      Filter.atTop (nhds (discontinuousFluxPos P d F 0)) :=
    (continuous_apply (0 : Fin 2)).continuousAt.tendsto.comp ht
  have hw0 : ∀ k : ℝ, weightedFluxPos k (maxAbsEig d) P d F 0 = 1 / 2 := fun k ↦ by
    rw [weightedFluxPos_apply, Fin.sum_univ_two]
    simp [P, d, F, weightedCoeffPos_apply, expansionCoeff_apply, rightEigenvector_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hd0 : discontinuousFluxPos P d F 0 = 1 := by
    rw [discontinuousFluxPos_apply, Fin.sum_univ_two]
    simp [P, d, F, discontinuousCoeffPos_of_nonneg, expansionCoeff_apply, rightEigenvector_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp_rw [hw0, hd0] at ht0
  have hne := tendsto_const_nhds_iff.mp ht0
  norm_num at hne

end WeightedSplitting

/-! ### Stability Constraints: Subcharacteristic, CFL, and Relaxation Bounds -/

section Stability

/-- Exact second-moment identity for the D1Q3 centered equilibrium set:
$\sum_{q=1}^3 v_q^2 f_q^{\mathrm{eq}}(U) = \frac{2}{3} \xi^2 U$. -/
theorem centeredD1Q3SecondMomentJacobian {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ξ : ℝ) (F : E → E) (U : E) :
    ∑ q : Fin 3, (d1q3Velocities ξ q) ^ 2 • centeredEq1D ξ F U q =
      ((2 / 3 : ℝ) * ξ ^ 2) • U := by
  rw [Fin.sum_univ_three]
  simp only [Fin.isValue, d1q3Velocities_zero, d1q3Velocities_one, d1q3Velocities_two,
    centeredEq1D_zero, centeredEq1D_one, centeredEq1D_two, smul_add, smul_sub, smul_smul]
  module

/-- Fréchet derivative of $\sum_{q=1}^3 v_q^2 f_q^{\mathrm{eq}}(U)$ for the D1Q3 centered
equilibrium set equals $\frac{2}{3} \xi^2 \mathrm{id}$. -/
theorem fderiv_centeredD1Q3SecondMoment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : ℝ) (F : E → E) (U : E) :
    fderiv ℝ (fun V ↦ ∑ q : Fin 3, (d1q3Velocities ξ q) ^ 2 • centeredEq1D ξ F V q) U =
      ((2 / 3 : ℝ) * ξ ^ 2) • ContinuousLinearMap.id ℝ E := by
  have hfun : (fun V ↦ ∑ q : Fin 3, (d1q3Velocities ξ q) ^ 2 • centeredEq1D ξ F V q) =
      (((2 / 3 : ℝ) * ξ ^ 2) • ContinuousLinearMap.id ℝ E) :=
    funext fun V ↦ centeredD1Q3SecondMomentJacobian ξ F V
  rw [hfun]; exact (((2 / 3 : ℝ) * ξ ^ 2) • ContinuousLinearMap.id ℝ E).hasFDerivAt.fderiv

/-- Conjugating `((2 / 3) * ξ ^ 2) • 1 - J ^ 2` by `P` diagonalizes it to
`Matrix.diagonal (fun j ↦ (2 / 3 : ℝ) * ξ ^ 2 - d j ^ 2)`. -/
theorem conj_subcharacteristicMatrix_eq_diagonal {p : ℕ} (ξ : ℝ)
    {P : (Matrix (Fin p) (Fin p) ℝ)ˣ} {J : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hdiag : (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * J * (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal d) :
    (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *
        (((2 / 3 : ℝ) * ξ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ) - J ^ 2) *
        (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal (fun j ↦ (2 / 3 : ℝ) * ξ ^ 2 - d j ^ 2) := by
  have h1 : (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *
      (((2 / 3 : ℝ) * ξ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)) *
      (P : Matrix (Fin p) (Fin p) ℝ) = Matrix.diagonal (fun _ ↦ (2 / 3 : ℝ) * ξ ^ 2) := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Matrix.mul_one, Units.inv_mul]
    ext i j; by_cases hij : i = j <;> simp [hij]
  have h2 : (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * J ^ 2 * (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal (fun j ↦ d j ^ 2) := by
    rw [show (fun j ↦ d j ^ 2) = d ^ 2 from rfl, ← Matrix.diagonal_pow, ← hdiag]
    simp only [sq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P : Matrix (Fin p) (Fin p) ℝ), Units.mul_inv P, Matrix.one_mul]
  rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2]
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- If `J` is diagonalizable, then `((2 / 3) * ξ ^ 2) • 1 - J ^ 2` is also diagonalizable. -/
theorem isDiagonalizable_subcharacteristicMatrix {p : ℕ} (ξ : ℝ)
    {J : Matrix (Fin p) (Fin p) ℝ} (hJ : J.IsDiagonalizable) :
    (((2 / 3 : ℝ) * ξ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ) - J ^ 2).IsDiagonalizable := by
  obtain ⟨P, d, hdiag⟩ := (PaperLib.Matrix.isDiagonalizable_iff J).mp hJ
  exact (PaperLib.Matrix.isDiagonalizable_iff _).mpr
    ⟨P, _, conj_subcharacteristicMatrix_eq_diagonal ξ hdiag⟩

/-- **Centered subcharacteristic criterion**: for `0 < ξ` and `P⁻¹ * J * P = Matrix.diagonal d`,
every eigenvalue of `((2 / 3) * ξ ^ 2) • 1 - J ^ 2` is strictly positive iff
$\sqrt{3/2}\,\max_j |\lambda^j| < \xi$ (equivalently
$\eta = \sqrt{3/2}\,(\max_j |\lambda^j| / \xi) < 1$). -/
theorem subcharacteristic_centered_iff {p : ℕ} [NeZero p] {ξ : ℝ} (hξ : 0 < ξ)
    {P : (Matrix (Fin p) (Fin p) ℝ)ˣ} {J : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hdiag : (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * J * (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal d) :
    (∀ j : Fin p, 0 < ((↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *
        (((2 / 3 : ℝ) * ξ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ) - J ^ 2) *
        (P : Matrix (Fin p) (Fin p) ℝ)) j j) ↔
      Real.sqrt (3 / 2) * maxAbsEig d < ξ ∧ Real.sqrt (3 / 2) * (maxAbsEig d / ξ) < 1 := by
  rw [conj_subcharacteristicMatrix_eq_diagonal ξ hdiag]
  have hsqrt_pos : 0 < Real.sqrt (3 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hentry :
      (∀ j : Fin p, 0 < (Matrix.diagonal fun k ↦ (2 / 3 : ℝ) * ξ ^ 2 - d k ^ 2) j j) ↔
        ∀ j : Fin p, Real.sqrt (3 / 2) * |d j| < ξ := by
    refine forall_congr' fun j ↦ ?_
    rw [Matrix.diagonal_apply_eq, sub_pos, show (d j ^ 2 < (2 / 3 : ℝ) * ξ ^ 2 ↔
        (Real.sqrt (3 / 2) * |d j|) ^ 2 < ξ ^ 2) by
      rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs]; constructor <;> intro h <;> linarith]
    rw [sq_lt_sq, abs_of_nonneg (mul_nonneg hsqrt_pos.le (abs_nonneg _)), abs_of_pos hξ]
  rw [hentry]
  refine ⟨fun h ↦ ?_, fun ⟨h1, _⟩ j ↦ ?_⟩
  · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ |d j|)
    have hmax : Real.sqrt (3 / 2) * maxAbsEig d < ξ := by rw [maxAbsEig_apply, hj₀]; exact h j₀
    exact ⟨hmax, by rwa [← mul_div_assoc, div_lt_one hξ]⟩
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_le_maxAbsEig d j) hsqrt_pos.le) h1

/-- Classical hyperbolic CFL number $\nu = (\Delta t / \Delta x) \max_j |\lambda^j|$. -/
@[expose] noncomputable def cflNumber (dt dx maxSpeed : ℝ) : ℝ := (dt / dx) * maxSpeed
theorem cflNumber_def : cflNumber = fun dt dx maxSpeed ↦ (dt / dx) * maxSpeed := rfl
@[simp] theorem cflNumber_apply (dt dx maxSpeed : ℝ) :
    cflNumber dt dx maxSpeed = (dt / dx) * maxSpeed := rfl

/-- Lattice streaming speed $\xi = \max_j |\lambda^j| / \nu$ from a prescribed CFL number $\nu$.
-/
@[expose] noncomputable def cflLatticeSpeed (maxSpeed nu : ℝ) : ℝ := maxSpeed / nu
theorem cflLatticeSpeed_def : cflLatticeSpeed = fun maxSpeed nu ↦ maxSpeed / nu := rfl
@[simp] theorem cflLatticeSpeed_apply (maxSpeed nu : ℝ) :
    cflLatticeSpeed maxSpeed nu = maxSpeed / nu := rfl

/-- Under $\Delta x = \xi \Delta t$ ($\Delta t \neq 0$, $\xi \neq 0$), `cflNumber` reduces to
`maxSpeed / ξ`. -/
theorem cflNumber_eq_div {dt dx maxSpeed ξ : ℝ} (hdt : dt ≠ 0) (hξ : ξ ≠ 0)
    (hdx : dx = ξ * dt) :
    cflNumber dt dx maxSpeed = maxSpeed / ξ := by
  have hne : ξ * dt ≠ 0 := mul_ne_zero hξ hdt
  rw [cflNumber_apply, hdx, div_mul_eq_mul_div, div_eq_iff hne]
  calc
    dt * maxSpeed = (maxSpeed / ξ) * ξ * dt := by rw [div_mul_cancel₀ _ hξ, mul_comm]
    _ = maxSpeed / ξ * (ξ * dt) := mul_assoc _ _ _

/-- CFL stability inequality $\nu \le 1$ rewritten as `maxSpeed ≤ dx / dt` (`0 < dt, dx`). -/
theorem cflNumber_le_one_iff {dt dx maxSpeed : ℝ} (hdt : 0 < dt) (hdx : 0 < dx) :
    cflNumber dt dx maxSpeed ≤ 1 ↔ maxSpeed ≤ dx / dt := by
  rw [cflNumber_apply, div_mul_eq_mul_div, div_le_one hdx, mul_comm, ← le_div_iff₀ hdt]

/-- Under $\Delta x = \xi \Delta t$ (`0 < dt`, `0 < ξ`), $\nu \le 1$ iff `maxSpeed ≤ ξ`. -/
theorem cflNumber_mul_le_one_iff {dt ξ maxSpeed : ℝ} (hdt : 0 < dt) (hξ : 0 < ξ) :
    cflNumber dt (ξ * dt) maxSpeed ≤ 1 ↔ maxSpeed ≤ ξ := by
  rw [cflNumber_le_one_iff hdt (mul_pos hξ hdt), mul_div_cancel_right₀ _ hdt.ne']

/-- For `0 ≤ maxSpeed` and `0 < nu ≤ 1`, `maxSpeed ≤ cflLatticeSpeed maxSpeed nu`. -/
theorem cflLatticeSpeed_ge {maxSpeed nu : ℝ} (hmax : 0 ≤ maxSpeed) (hnu_pos : 0 < nu)
    (hnu_le : nu ≤ 1) : maxSpeed ≤ cflLatticeSpeed maxSpeed nu := by
  rw [cflLatticeSpeed_apply, le_div_iff₀ hnu_pos]; exact mul_le_of_le_one_right hmax hnu_le

/-- Chapman--Enskog relaxation stability constraint $\omega \in (0, 2]$. -/
def IsRelaxationStable (ω : ℝ) : Prop := 0 < ω ∧ ω ≤ 2
theorem isRelaxationStable_def (ω : ℝ) : IsRelaxationStable ω ↔ 0 < ω ∧ ω ≤ 2 := Iff.rfl
@[simp] theorem isRelaxationStable_iff (ω : ℝ) : IsRelaxationStable ω ↔ 0 < ω ∧ ω ≤ 2 := Iff.rfl

/-- Equivalence between `0 < ω ∧ ω ≤ 2` and non-negativity of `1 / ω - 1 / 2`. -/
theorem isRelaxationStable_iff_sub_half_nonneg (ω : ℝ) :
    IsRelaxationStable ω ↔ 0 < ω ∧ 0 ≤ 1 / ω - 1 / 2 := by
  rw [isRelaxationStable_iff]; refine and_congr_right fun hω ↦ ?_
  rw [sub_nonneg, le_div_iff₀ hω]; constructor <;> intro h <;> linarith

end Stability

/-! ### Characteristic Nonreflecting and Periodic Boundary Conditions -/

section BoundaryConditions

variable {p : ℕ}

/-- Characteristic variables $W = P^{-1} U$ associated with the right-eigenvector matrix $P$. -/
@[expose] def charVars (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) (U : Fin p → ℝ) : Fin p → ℝ :=
  (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *ᵥ U
theorem charVars_def (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) :
    charVars P = fun U ↦ (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *ᵥ U := rfl
@[simp] theorem charVars_apply (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) (U : Fin p → ℝ) :
    charVars P U = (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) *ᵥ U := rfl

/-- Reconstruction $P W = U$ from characteristic variables $W = P^{-1} U$. -/
theorem mulVec_charVars_eq (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) (U : Fin p → ℝ) :
    (P : Matrix (Fin p) (Fin p) ℝ) *ᵥ charVars P U = U := by
  rw [charVars_apply, Matrix.mulVec_mulVec, Units.mul_inv P, Matrix.one_mulVec]

/-- Modified characteristic flux derivative $(\lambda^j \partial_x W^j)'$ at an outflow boundary,
retaining outgoing modes ($\lambda^j > 0$) and zeroing incoming modes ($\lambda^j \le 0$). -/
noncomputable def nonreflectingCharFluxDeriv (d dW : Fin p → ℝ) : Fin p → ℝ :=
  fun j ↦ if 0 < d j then d j * dW j else 0
theorem nonreflectingCharFluxDeriv_def (d dW : Fin p → ℝ) :
    nonreflectingCharFluxDeriv d dW = fun j ↦ if 0 < d j then d j * dW j else 0 := by rfl
@[simp] theorem nonreflectingCharFluxDeriv_of_pos (d dW : Fin p → ℝ) {j : Fin p} (h : 0 < d j) :
    nonreflectingCharFluxDeriv d dW j = d j * dW j := by simp [nonreflectingCharFluxDeriv_def, h]
@[simp] theorem nonreflectingCharFluxDeriv_of_nonpos (d dW : Fin p → ℝ) {j : Fin p}
    (h : d j ≤ 0) : nonreflectingCharFluxDeriv d dW j = 0 := by
  simp [nonreflectingCharFluxDeriv_def, not_lt.mpr h]
theorem nonreflectingCharFluxDeriv_eq_max_mul (d dW : Fin p → ℝ) (j : Fin p) :
    nonreflectingCharFluxDeriv d dW j = max (d j) 0 * dW j := by
  rcases lt_or_ge 0 (d j) with h | h
  · rw [nonreflectingCharFluxDeriv_of_pos d dW h, max_eq_left h.le]
  · rw [nonreflectingCharFluxDeriv_of_nonpos d dW h, max_eq_right h, zero_mul]

section NonreflectingState
variable (dt : ℝ) (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) (d U dW : Fin p → ℝ)

/-- First-order Euler characteristic boundary update
$U(x_b, t + \Delta t) = U(x_b, t) - \Delta t \, P (\Lambda \partial_x W)'(x_b, t)$. -/
noncomputable def nonreflectingBoundaryStateUpdate : Fin p → ℝ :=
  U - dt • ((P : Matrix (Fin p) (Fin p) ℝ) *ᵥ nonreflectingCharFluxDeriv d dW)
theorem nonreflectingBoundaryStateUpdate_def : nonreflectingBoundaryStateUpdate dt P d U dW =
    U - dt • ((P : Matrix (Fin p) (Fin p) ℝ) *ᵥ nonreflectingCharFluxDeriv d dW) := by rfl
@[simp] theorem nonreflectingBoundaryStateUpdate_apply :
    nonreflectingBoundaryStateUpdate dt P d U dW =
      U - dt • ((P : Matrix (Fin p) (Fin p) ℝ) *ᵥ nonreflectingCharFluxDeriv d dW) := by rfl

/-- In characteristic coordinates, `nonreflectingBoundaryStateUpdate` evolves only outgoing
modes ($\lambda^j > 0$) and leaves incoming/zero modes unchanged. -/
theorem charVars_nonreflectingBoundaryStateUpdate :
    charVars P (nonreflectingBoundaryStateUpdate dt P d U dW) =
      charVars P U - dt • nonreflectingCharFluxDeriv d dW := by
  rw [nonreflectingBoundaryStateUpdate_apply, charVars_apply, Matrix.mulVec_sub,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, Units.inv_mul P, Matrix.one_mulVec, charVars_apply]
end NonreflectingState

section NonreflectingDist
variable {Q : ℕ} (fEq : (Fin p → ℝ) → Fin Q → (Fin p → ℝ)) (dt : ℝ)
  (P : (Matrix (Fin p) (Fin p) ℝ)ˣ) (d U dW : Fin p → ℝ)

/-- Nonreflecting boundary equilibrium distributions
$f_q(x_b, t + \Delta t) = f_q^{\mathrm{eq}}(U(x_b, t + \Delta t))$. -/
noncomputable def nonreflectingBoundaryDist : Fin Q → (Fin p → ℝ) :=
  fEq (nonreflectingBoundaryStateUpdate dt P d U dW)
theorem nonreflectingBoundaryDist_def : nonreflectingBoundaryDist fEq dt P d U dW =
    fEq (nonreflectingBoundaryStateUpdate dt P d U dW) := by rfl
theorem nonreflectingBoundaryDist_apply (q : Fin Q) :
    nonreflectingBoundaryDist fEq dt P d U dW q =
      fEq (nonreflectingBoundaryStateUpdate dt P d U dW) q := by rfl
end NonreflectingDist

/-- First-moment recovery at the nonreflecting boundary node when `HasFirstMoment fEq`. -/
theorem sum_nonreflectingBoundaryDist_eq {Q : ℕ} {fEq : (Fin p → ℝ) → Fin Q → (Fin p → ℝ)}
    (hm1 : HasFirstMoment fEq) (dt : ℝ) (P : (Matrix (Fin p) (Fin p) ℝ)ˣ)
    (d U dW : Fin p → ℝ) :
    ∑ q : Fin Q, nonreflectingBoundaryDist fEq dt P d U dW q =
      nonreflectingBoundaryStateUpdate dt P d U dW := by
  simp only [nonreflectingBoundaryDist_apply]; rw [hasFirstMoment_iff] at hm1; exact hm1 _

/-- Chain-rule identity converting $\partial_x F(U(x, t))$ to $(\partial_U F)\,\partial_x U$. -/
theorem quasilinear_form_iff {F : (Fin p → ℝ) → Fin p → ℝ} {U : ℝ → ℝ → Fin p → ℝ}
    {J : Matrix (Fin p) (Fin p) ℝ} {x t : ℝ}
    (hF : DifferentiableAt ℝ F (U x t)) (hUx : DifferentiableAt ℝ (fun y ↦ U y t) x)
    (hJ : Matrix.mulVecLin J = (fderiv ℝ F (U x t)).toLinearMap) :
    deriv (U x) t + deriv (fun y ↦ F (U y t)) x = 0 ↔
      deriv (U x) t + J *ᵥ deriv (fun y ↦ U y t) x = 0 := by
  have hcomp : HasDerivAt (fun y ↦ F (U y t))
      ((fderiv ℝ F (U x t)) (deriv (fun y ↦ U y t) x)) x :=
    hF.hasFDerivAt.comp_hasDerivAt x hUx.hasDerivAt
  have hderiv : deriv (fun y ↦ F (U y t)) x = J *ᵥ deriv (fun y ↦ U y t) x := by
    rw [hcomp.deriv]
    change (fderiv ℝ F (U x t)).toLinearMap _ = Matrix.mulVecLin J _; rw [hJ]
  rw [hderiv]

/-- **Quasilinear characteristic decoupling**: for `P⁻¹ * J * P = Matrix.diagonal d`,
$\partial_t U + J \partial_x U = 0$ holds if and only if each characteristic component
$W^j = (P^{-1} U)^j$ satisfies $\partial_t W^j + \lambda^j \partial_x W^j = 0$. -/
theorem charVars_quasilinear_decouple (P : (Matrix (Fin p) (Fin p) ℝ)ˣ)
    {J : Matrix (Fin p) (Fin p) ℝ} {d : Fin p → ℝ}
    (hdiag : (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ) * J * (P : Matrix (Fin p) (Fin p) ℝ) =
      Matrix.diagonal d)
    {U : ℝ → ℝ → Fin p → ℝ} {x t : ℝ}
    (ht : DifferentiableAt ℝ (U x) t) (hx : DifferentiableAt ℝ (fun y ↦ U y t) x) :
    deriv (U x) t + J *ᵥ deriv (fun y ↦ U y t) x = 0 ↔ ∀ j : Fin p,
      deriv (fun τ ↦ charVars P (U x τ) j) t +
        d j * deriv (fun y ↦ charVars P (U y t) j) x = 0 := by
  let L : Fin p → (Fin p → ℝ) →L[ℝ] ℝ := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j).comp
      (↑P⁻¹ : Matrix (Fin p) (Fin p) ℝ).mulVecLin.toContinuousLinearMap
  have hch : ∀ (g : ℝ → Fin p → ℝ) (s : ℝ), DifferentiableAt ℝ g s → ∀ j,
      deriv (fun τ ↦ charVars P (g τ) j) s = charVars P (deriv g s) j :=
    fun g s hg j ↦ ((L j).hasFDerivAt.comp_hasDerivAt s hg.hasDerivAt).deriv
  have hdec : ∀ j : Fin p,
      charVars P (deriv (U x) t) j + d j * charVars P (deriv (fun y ↦ U y t) x) j =
        charVars P (deriv (U x) t + J *ᵥ deriv (fun y ↦ U y t) x) j := fun j ↦ by
    rw [charVars_apply, charVars_apply, charVars_apply, Matrix.mulVec_add, Pi.add_apply,
      Matrix.mulVec_mulVec, inv_mul_eq_diagonal_mul_inv_of_conj P hdiag,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  simp_rw [hch (U x) t ht, hch (fun y ↦ U y t) x hx, hdec]
  refine ⟨fun hz j ↦ by rw [hz, charVars_apply, Matrix.mulVec_zero, Pi.zero_apply], fun hc ↦ ?_⟩
  rw [← mulVec_charVars_eq P (deriv (U x) t + J *ᵥ deriv (fun y ↦ U y t) x),
    show charVars P (deriv (U x) t + J *ᵥ deriv (fun y ↦ U y t) x) = 0 from funext hc,
    Matrix.mulVec_zero]

section GridCollide
variable {N Q : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
  (ω : ℝ) (fEq : E → Fin Q → E) (f : Fin (N + 1) → Fin Q → E) (U : Fin (N + 1) → E)

/-- Local BGK collision on a discrete $(N + 1)$-node 1D lattice (`Fin (N + 1)`). -/
@[expose] def gridCollide (i : Fin (N + 1)) (q : Fin Q) : E :=
  f i q - ω • (f i q - fEq (U i) q)
theorem gridCollide_def : gridCollide ω fEq f U = fun i q ↦ f i q - ω • (f i q - fEq (U i) q) :=
  rfl
theorem gridCollide_apply (i : Fin (N + 1)) (q : Fin Q) :
    gridCollide ω fEq f U i q = f i q - ω • (f i q - fEq (U i) q) := rfl
end GridCollide

section PeriodicD1Q3
variable {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
  (ω : ℝ) (fEq : E → Fin 3 → E) (f : Fin (N + 1) → Fin 3 → E) (U : Fin (N + 1) → E)

/-- One-step D1Q3 collide-stream update on a periodic $(N + 1)$-node 1D lattice (`Fin (N + 1)`),
wrapping right-moving distributions ($q = 0$) from `Fin.last N` ($x_R$) to `0` ($x_L$) and
left-moving distributions ($q = 2$) from `0` ($x_L$) to `Fin.last N` ($x_R$). -/
def periodicNextGridD1Q3 (i : Fin (N + 1)) (q : Fin 3) : E :=
  ![gridCollide ω fEq f U (i - 1) 0, gridCollide ω fEq f U i 1,
    gridCollide ω fEq f U (i + 1) 2] q
theorem periodicNextGridD1Q3_def : periodicNextGridD1Q3 ω fEq f U = fun i q ↦
    ![gridCollide ω fEq f U (i - 1) 0, gridCollide ω fEq f U i 1,
      gridCollide ω fEq f U (i + 1) 2] q := by rfl
@[simp] theorem periodicNextGridD1Q3_zero (i : Fin (N + 1)) :
    periodicNextGridD1Q3 ω fEq f U i 0 = gridCollide ω fEq f U (i - 1) 0 := by rfl
@[simp] theorem periodicNextGridD1Q3_one (i : Fin (N + 1)) :
    periodicNextGridD1Q3 ω fEq f U i 1 = gridCollide ω fEq f U i 1 := by rfl
@[simp] theorem periodicNextGridD1Q3_two (i : Fin (N + 1)) :
    periodicNextGridD1Q3 ω fEq f U i 2 = gridCollide ω fEq f U (i + 1) 2 := by rfl

/-- Left periodic boundary identity: $f_1(x_L, t + \Delta t) = f_1^*(x_R, t)$. -/
theorem periodicNextGridD1Q3_left_zero :
    periodicNextGridD1Q3 ω fEq f U 0 0 = gridCollide ω fEq f U (Fin.last N) 0 := by
  rw [periodicNextGridD1Q3_zero, zero_sub]
  congr 1; cases N with | zero => rfl | succ n => ext; simp

/-- Right periodic boundary identity: $f_3(x_R, t + \Delta t) = f_3^*(x_L, t)$. -/
theorem periodicNextGridD1Q3_right_two :
    periodicNextGridD1Q3 ω fEq f U (Fin.last N) 2 = gridCollide ω fEq f U 0 2 := by
  rw [periodicNextGridD1Q3_two]; congr 1; ext; simp

/-- **Exact total mass conservation** on a periodic $(N + 1)$-node D1Q3 grid after collision and
periodic streaming: $\sum_{i=0}^N U^{\mathrm{next}}_i = \sum_{i=0}^N U_i$. -/
theorem sum_periodicD1Q3_eq (hf : ∀ i : Fin (N + 1), ∑ q : Fin 3, f i q = U i)
    (hm1 : HasFirstMoment fEq) :
    ∑ i : Fin (N + 1), ∑ q : Fin 3, periodicNextGridD1Q3 ω fEq f U i q =
      ∑ i : Fin (N + 1), U i := by
  rw [hasFirstMoment_iff] at hm1
  rw [Finset.sum_comm, Fin.sum_univ_three]
  simp only [Fin.isValue, periodicNextGridD1Q3_zero, periodicNextGridD1Q3_one,
    periodicNextGridD1Q3_two]
  have h0 : ∑ i : Fin (N + 1), gridCollide ω fEq f U (i - 1) 0 =
      ∑ i : Fin (N + 1), gridCollide ω fEq f U i 0 :=
    Equiv.sum_comp (Equiv.subRight (1 : Fin (N + 1))) (fun i ↦ gridCollide ω fEq f U i 0)
  have h2 : ∑ i : Fin (N + 1), gridCollide ω fEq f U (i + 1) 2 =
      ∑ i : Fin (N + 1), gridCollide ω fEq f U i 2 :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin (N + 1))) (fun i ↦ gridCollide ω fEq f U i 2)
  rw [h0, h2, ← Fin.sum_univ_three (fun q ↦ ∑ i : Fin (N + 1), gridCollide ω fEq f U i q),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [gridCollide_apply, Finset.sum_sub_distrib, ← Finset.smul_sum, hf i, hm1 (U i),
    sub_self, smul_zero, sub_zero]
/-- Counterexample on a 3-node periodic D1Q3 grid (`N = 2`, `ω = 1`, `fEq = centeredEq1D 1 0`)
showing that evaluating the incoming boundary populations at the shifted interior nodes
`x_R - v_1 Δt` (`Fin.last 2 - 1 = 1`) and `x_L - v_3 Δt` (`0 + 1 = 1`) rather than at the opposite
boundary nodes `x_R` and `x_L` violates total discrete mass conservation. -/
theorem periodic_misprinted_shift_not_conserving :
    let fEq : ℝ → Fin 3 → ℝ := centeredEq1D 1 0
    let U : Fin 3 → ℝ := ![3, 0, 0]
    let f : Fin 3 → Fin 3 → ℝ := fun i q ↦ fEq (U i) q
    let fNextMisprinted : Fin 3 → Fin 3 → ℝ := fun i q ↦
      ![if i = 0 then gridCollide 1 fEq f U (Fin.last 2 - 1) 0
          else gridCollide 1 fEq f U (i - 1) 0,
        gridCollide 1 fEq f U i 1,
        if i = Fin.last 2 then gridCollide 1 fEq f U (0 + 1) 2
          else gridCollide 1 fEq f U (i + 1) 2] q
    HasFirstMoment fEq ∧
      (∀ i : Fin 3, ∑ q : Fin 3, f i q = U i) ∧
      (∑ i : Fin 3, ∑ q : Fin 3, fNextMisprinted i q) ≠ ∑ i : Fin 3, U i := by
  intro fEq U f fNextMisprinted
  refine ⟨centeredEq1D_firstMoment 1 0,
    fun i ↦ (hasFirstMoment_iff _).mp (centeredEq1D_firstMoment 1 0) (U i), ?_⟩
  simp only [Fin.sum_univ_three, Fin.isValue, fNextMisprinted, gridCollide_apply, f, fEq, U]
  norm_num [Fin.last, centeredEq1D_zero, centeredEq1D_one, centeredEq1D_two]

end PeriodicD1Q3

end BoundaryConditions

end Papers.arxiv_2608_04283

end
