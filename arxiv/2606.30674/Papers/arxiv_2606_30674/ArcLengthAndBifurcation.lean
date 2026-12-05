module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaowei Liu, Long Jin, Andrew McBride,
   Weicheng Huang, Tiantang Yu, Peiliang Bian, Paul Steinmann, "Unveiling the Multiphysics
   Complexity: An Isogeometric Framework for Inducing Bifurcation and Tracing Post-Buckling
   Paths in Electroelastic Thin Shells", arXiv:2606.30674 (arXiv:2606.30674v1),
   https://arxiv.org/abs/2606.30674v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockBorder
public import Papers.arxiv_2606_30674.FiniteElementFormulation

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Staged Crisfield Arc-Length Continuation and Symmetry-Breaking Bifurcation

Formalizes Section 4 and Algorithm 1 of
`arXiv:2606.30674` (`arXiv:2606.30674v1`) under standard Lean axioms: load-multiplier
parameterisation, nonlinear equilibrium residual, Crisfield spherical arc-length constraint,
simultaneous linearisation into the extended Jacobian system, Schur-complement determinant and
tangent-predictor nonsingularity, simple limit-point (fold) nonsingularity when `K.det = 0`,
three-stage electromechanical continuation protocol, symmetry-group equivariance trapping of
extended Newton iterates, eigenmode-perturbation symmetry breaking, and a non-degenerate 2-DOF
electromechanical fold and pitchfork buckling witness.

## Main declarations

- `scaledExternalForce`, `pressureLoadParam`, `voltageLoadParam`, `arcLengthResidual`,
  `arcLengthResidual_feQuad`, `crisfieldConstraint`, `extendedArcLengthMatrix`,
  `extendedArcLengthMatrix_mulVec`, `extendedArcLengthMatrix_eq_blockBorder`,
  `det_extendedArcLengthMatrix`, `det_extendedArcLengthMatrix_predictor_ne_zero`.
- `augmentedResidual`, `extendedArcLengthCLM`, `hasFDerivAt_augmentedResidual`,
  `hasFDerivAt_augmentedResidual_feQuad`.
- `arcLengthIncrementUpdate`, `arcLengthIteratedIncrement`, `arcLengthTotalUpdate`,
  `arcLengthIteratedTotal_eq_sum`, `IsArcLengthNewtonConverged`,
  `isArcLengthNewtonConverged_feQuad_iff`, `isArcLengthNewtonConverged_of_exact_iterated`,
  `isArcLengthNewtonConverged_invariant_step`, `IsThreeStageBifurcationProtocol`,
  `isThreeStageBifurcationProtocol_breaks_symmetry`, `exists_threeStageBifurcationProtocol_witness`.
- `extendedArcLengthMatrix_mulVec_injective_at_simpleFold`,
  `det_extendedArcLengthMatrix_ne_zero_at_simpleFold`,
  `existsUnique_extendedArcLength_solve_at_simpleFold`.
- `equivariant_fderiv_comm_matrix`, `extendedArcLength_newtonStep_equivariant`,
  `extendedArcLength_iterates_invariant`, `eigenmodePerturbation_symmetry_defect`,
  `eigenmodePerturbation_breaks_symmetry_iff`, `exists_bifurcation_fold_and_pitchfork_witness`.

## Source correspondence

Corresponds to `dielectric_shells.tex`, Section 4
(`\label{sec:bifurcation}`, lines 1119–1298): Algorithm 1 (`\label{alg:bifurcation}`, lines
1123–1159), Sec. 4.1 (`Staged Arc-Length Procedure`, lines 1160–1291, Eqs. (1167), (1173),
(1177), (1182), (1193), (1209), (1233), (1249), (1264)), and Sec. 4.2 (`Mechanism of Inducing
Bifurcation`, lines 1292–1298).

## Formalization Notes

None in Section 4 (the typographical spelling `porcedure` in the caption of Algorithm 1 is
non-mathematical).
-/

public section

namespace Papers.arxiv_2606_30674

open Filter Matrix
open scoped Matrix Topology

noncomputable section

/-! ### Load parameterisation, equilibrium residual, and Crisfield constraint -/

section BasicDefs

variable {m : Type*}

/-- External loading vector `F^{ext}(ℒ) = ℒ · F̄` scaled by the scalar load multiplier `ℒ`. -/
def scaledExternalForce (L : ℝ) (Fbar : m → ℝ) : m → ℝ := L • Fbar

theorem scaledExternalForce_def (L : ℝ) (Fbar : m → ℝ) :
    scaledExternalForce L Fbar = L • Fbar := by rfl

@[simp, grind =] theorem scaledExternalForce_apply (L : ℝ) (Fbar : m → ℝ) (i : m) :
    scaledExternalForce L Fbar i = L * Fbar i := by rfl

@[simp] theorem scaledExternalForce_zero (Fbar : m → ℝ) :
    scaledExternalForce 0 Fbar = 0 := by ext i; simp

@[simp] theorem scaledExternalForce_add (L₁ L₂ : ℝ) (Fbar : m → ℝ) :
    scaledExternalForce (L₁ + L₂) Fbar =
      scaledExternalForce L₁ Fbar + scaledExternalForce L₂ Fbar := by
  ext i; simp [add_mul]

/-- Pressure load level `p = ℒ · p₀` induced by active multiplier `ℒ`. -/
def pressureLoadParam (L p0 : ℝ) : ℝ := L * p0

theorem pressureLoadParam_def (L p0 : ℝ) : pressureLoadParam L p0 = L * p0 := by rfl

@[simp, grind =] theorem pressureLoadParam_apply (L p0 : ℝ) :
    pressureLoadParam L p0 = L * p0 := by rfl

/-- Electric potential difference `ΔΦ = ℒ · ΔΦ₀` induced by active multiplier `ℒ`. -/
def voltageLoadParam (L dPhi0 : ℝ) : ℝ := L * dPhi0

theorem voltageLoadParam_def (L dPhi0 : ℝ) : voltageLoadParam L dPhi0 = L * dPhi0 := by rfl

@[simp, grind =] theorem voltageLoadParam_apply (L dPhi0 : ℝ) :
    voltageLoadParam L dPhi0 = L * dPhi0 := by rfl

/-- Nonlinear equilibrium residual `R(u, ℒ) = F^{int}(u) - ℒ F̄` of Eq. (1182). -/
def arcLengthResidual (Fint : (m → ℝ) → (m → ℝ)) (Fbar : m → ℝ) (u : m → ℝ) (L : ℝ) :
    m → ℝ :=
  Fint u - scaledExternalForce L Fbar

theorem arcLengthResidual_def (Fint : (m → ℝ) → (m → ℝ)) (Fbar : m → ℝ) :
    arcLengthResidual Fint Fbar = fun u L ↦ Fint u - scaledExternalForce L Fbar := by rfl

@[simp, grind =] theorem arcLengthResidual_apply (Fint : (m → ℝ) → (m → ℝ)) (Fbar : m → ℝ)
    (u : m → ℝ) (L : ℝ) (i : m) :
    arcLengthResidual Fint Fbar u L i = Fint u i - L * Fbar i := by rfl

/-- Bridge connecting `arcLengthResidual` with the quadrature residual `feResidualQuad`. -/
theorem arcLengthResidual_feQuad {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (qp : κ → EuclideanSpace ℝ (Fin 2)) (qw : κ → ℝ)
    (N : ι → EuclideanSpace ℝ (Fin 2) → ℝ) (Xbar : ι → EuclideanSpace ℝ (Fin 3))
    (n mF : (ι × Fin 3 → ℝ) → κ → Matrix (Fin 2) (Fin 2) ℝ)
    (Fbar : ι × Fin 3 → ℝ) (u : ι × Fin 3 → ℝ) (L : ℝ) :
    arcLengthResidual (fun v ↦ feInternalForceQuad qp qw N Xbar v (n v) (mF v)) Fbar u L =
      feResidualQuad qp qw N Xbar u (n u) (mF u) (scaledExternalForce L Fbar) := by
  ext i; simp [arcLengthResidual_apply, feResidualQuad_apply]

end BasicDefs

section MatrixDefs

variable {m : Type*}

/-- Extended arc-length tangent matrix
`[[K, -F̄], [2 Δuᵀ, 2 ψ² Δℒ]]` on `(m ⊕ Unit) × (m ⊕ Unit)` from Eq. (1209). -/
def extendedArcLengthMatrix (K : Matrix m m ℝ) (Fbar : m → ℝ) (ψ : ℝ)
    (Δu : m → ℝ) (ΔL : ℝ) : Matrix (m ⊕ Unit) (m ⊕ Unit) ℝ :=
  Matrix.fromBlocks K (Matrix.replicateCol Unit (-Fbar))
    (Matrix.replicateRow Unit ((2 : ℝ) • Δu)) (Matrix.of fun _ _ ↦ 2 * ψ ^ 2 * ΔL)

theorem extendedArcLengthMatrix_def (K : Matrix m m ℝ) (Fbar : m → ℝ) (ψ : ℝ)
    (Δu : m → ℝ) (ΔL : ℝ) :
    extendedArcLengthMatrix K Fbar ψ Δu ΔL =
      Matrix.fromBlocks K (Matrix.replicateCol Unit (-Fbar))
        (Matrix.replicateRow Unit ((2 : ℝ) • Δu))
        (Matrix.of fun _ _ ↦ 2 * ψ ^ 2 * ΔL) := by rfl

@[simp, grind =] theorem extendedArcLengthMatrix_apply_inl_inl (K : Matrix m m ℝ) (Fbar : m → ℝ)
    (ψ : ℝ) (Δu : m → ℝ) (ΔL : ℝ) (i j : m) :
    extendedArcLengthMatrix K Fbar ψ Δu ΔL (Sum.inl i) (Sum.inl j) = K i j := by rfl

@[simp, grind =] theorem extendedArcLengthMatrix_apply_inl_inr (K : Matrix m m ℝ) (Fbar : m → ℝ)
    (ψ : ℝ) (Δu : m → ℝ) (ΔL : ℝ) (i : m) (j : Unit) :
    extendedArcLengthMatrix K Fbar ψ Δu ΔL (Sum.inl i) (Sum.inr j) = -Fbar i := by rfl

@[simp, grind =] theorem extendedArcLengthMatrix_apply_inr_inl (K : Matrix m m ℝ) (Fbar : m → ℝ)
    (ψ : ℝ) (Δu : m → ℝ) (ΔL : ℝ) (i : Unit) (j : m) :
    extendedArcLengthMatrix K Fbar ψ Δu ΔL (Sum.inr i) (Sum.inl j) = 2 * Δu j := by rfl

@[simp, grind =] theorem extendedArcLengthMatrix_apply_inr_inr (K : Matrix m m ℝ) (Fbar : m → ℝ)
    (ψ : ℝ) (Δu : m → ℝ) (ΔL : ℝ) (i j : Unit) :
    extendedArcLengthMatrix K Fbar ψ Δu ΔL (Sum.inr i) (Sum.inr j) = 2 * ψ ^ 2 * ΔL := by rfl

/-- Identification with `Matrix.blockBorder` when the border vectors coincide (`-F̄ = 2 Δu`). -/
theorem extendedArcLengthMatrix_eq_blockBorder {K : Matrix m m ℝ} {Fbar : m → ℝ} {ψ : ℝ}
    {Δu : m → ℝ} {ΔL : ℝ} (hF : -Fbar = (2 : ℝ) • Δu) :
    extendedArcLengthMatrix K Fbar ψ Δu ΔL =
      Matrix.blockBorder K ((2 : ℝ) • Δu) (2 * ψ ^ 2 * ΔL) := by
  rw [extendedArcLengthMatrix_def, Matrix.blockBorder_def, hF]

/-- Symmetry criterion for `extendedArcLengthMatrix`. -/
theorem isSymm_extendedArcLengthMatrix_iff (K : Matrix m m ℝ) (Fbar : m → ℝ) (ψ : ℝ)
    (Δu : m → ℝ) (ΔL : ℝ) :
    (extendedArcLengthMatrix K Fbar ψ Δu ΔL).IsSymm ↔ K.IsSymm ∧ -Fbar = (2 : ℝ) • Δu := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i j
      exact congrArg (fun M : Matrix (m ⊕ Unit) (m ⊕ Unit) ℝ ↦ M (Sum.inl i) (Sum.inl j)) h
    · funext i
      have hi := congrArg (fun M : Matrix (m ⊕ Unit) (m ⊕ Unit) ℝ ↦
        M (Sum.inr ()) (Sum.inl i)) h
      simpa [extendedArcLengthMatrix_apply_inr_inl, extendedArcLengthMatrix_apply_inl_inr] using hi
  · rintro ⟨hK, hF⟩
    rw [extendedArcLengthMatrix_eq_blockBorder hF, Matrix.isSymm_blockBorder_iff]
    exact hK

end MatrixDefs

section ConstraintAndMatrix

variable {m : Type*} [Fintype m]

/-- Crisfield spherical arc-length constraint
`g(Δu, Δℒ) = Δuᵀ Δu + ψ² (Δℒ)² - (Δs)²` from Eqs. (1193) and (1233). -/
def crisfieldConstraint (ψ ds : ℝ) (Δu : m → ℝ) (ΔL : ℝ) : ℝ :=
  dotProduct Δu Δu + ψ ^ 2 * ΔL ^ 2 - ds ^ 2

theorem crisfieldConstraint_def (ψ ds : ℝ) :
    crisfieldConstraint (m := m) ψ ds =
      fun Δu ΔL ↦ dotProduct Δu Δu + ψ ^ 2 * ΔL ^ 2 - ds ^ 2 := by rfl

@[simp, grind =] theorem crisfieldConstraint_apply (ψ ds : ℝ) (Δu : m → ℝ) (ΔL : ℝ) :
    crisfieldConstraint ψ ds Δu ΔL = dotProduct Δu Δu + ψ ^ 2 * ΔL ^ 2 - ds ^ 2 := by rfl

theorem crisfieldConstraint_eq_zero_iff (ψ ds : ℝ) (Δu : m → ℝ) (ΔL : ℝ) :
    crisfieldConstraint ψ ds Δu ΔL = 0 ↔ dotProduct Δu Δu + ψ ^ 2 * ΔL ^ 2 = ds ^ 2 := by
  rw [crisfieldConstraint_apply, sub_eq_zero]

/-- Block matrix-vector action of `extendedArcLengthMatrix` on `(δu, δℒ)`. -/
theorem extendedArcLengthMatrix_mulVec (K : Matrix m m ℝ) (Fbar : m → ℝ) (ψ : ℝ)
    (Δu : m → ℝ) (ΔL : ℝ) (δu : m → ℝ) (δL : ℝ) :
    extendedArcLengthMatrix K Fbar ψ Δu ΔL *ᵥ Sum.elim δu (fun _ ↦ δL) =
      Sum.elim (K *ᵥ δu - δL • Fbar) (fun _ ↦ 2 * (Δu ⬝ᵥ δu) + 2 * ψ ^ 2 * ΔL * δL) := by
  ext (i | _)
  · simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, extendedArcLengthMatrix_apply_inl_inl,
      extendedArcLengthMatrix_apply_inl_inr, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton]
    ring
  · simp only [Sum.elim_inl, Sum.elim_inr, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      extendedArcLengthMatrix_apply_inr_inl, extendedArcLengthMatrix_apply_inr_inr,
      Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Finset.mul_sum]
    refine congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Schur-complement determinant formula for `extendedArcLengthMatrix` when `K.det ≠ 0`. -/
theorem det_extendedArcLengthMatrix [DecidableEq m] {K : Matrix m m ℝ} (hK : K.det ≠ 0)
    (Fbar : m → ℝ) (ψ : ℝ) (Δu : m → ℝ) (ΔL : ℝ) :
    (extendedArcLengthMatrix K Fbar ψ Δu ΔL).det =
      K.det * (2 * ψ ^ 2 * ΔL + 2 * (Δu ⬝ᵥ (K⁻¹ *ᵥ Fbar))) := by
  let _ : Invertible K := Matrix.invertibleOfIsUnitDet K (isUnit_iff_ne_zero.mpr hK)
  rw [extendedArcLengthMatrix_def, Matrix.det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  have hschur : (Matrix.of fun _ _ : Unit ↦ 2 * ψ ^ 2 * ΔL) -
      Matrix.replicateRow Unit ((2 : ℝ) • Δu) * K⁻¹ * Matrix.replicateCol Unit (-Fbar) =
      Matrix.of fun _ _ : Unit ↦ 2 * ψ ^ 2 * ΔL + 2 * (Δu ⬝ᵥ (K⁻¹ *ᵥ Fbar)) := by
    ext _ _
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.replicateRow_apply,
      Matrix.replicateCol_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Matrix.mulVec,
      dotProduct]
    rw [sub_eq_add_neg]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hschur, Matrix.det_unique (Matrix.of fun _ _ : Unit ↦
    2 * ψ ^ 2 * ΔL + 2 * (Δu ⬝ᵥ (K⁻¹ *ᵥ Fbar)))]
  rfl

/-- Along a regular tangent predictor `Δu = Δℒ • (K⁻¹ *ᵥ F̄)` with `Δℒ ≠ 0` and
`(ψ ≠ 0 ∨ K⁻¹ *ᵥ F̄ ≠ 0)`, the extended arc-length matrix is nonsingular without requiring
positive definiteness of `K`. -/
theorem det_extendedArcLengthMatrix_predictor_ne_zero [DecidableEq m] {K : Matrix m m ℝ}
    (hK : K.det ≠ 0) (Fbar : m → ℝ) {ψ ΔL : ℝ} (hΔL : ΔL ≠ 0)
    (hnz : ψ ≠ 0 ∨ K⁻¹ *ᵥ Fbar ≠ 0) :
    (extendedArcLengthMatrix K Fbar ψ (ΔL • (K⁻¹ *ᵥ Fbar)) ΔL).det ≠ 0 := by
  rw [det_extendedArcLengthMatrix hK]
  set w := K⁻¹ *ᵥ Fbar
  have hdot : (ΔL • w) ⬝ᵥ w = ΔL * (w ⬝ᵥ w) := by
    rw [smul_dotProduct, smul_eq_mul]
  have hpos : 0 < ψ ^ 2 + w ⬝ᵥ w := by
    have hww : 0 ≤ w ⬝ᵥ w :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
    rcases hnz with hψ | hw
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hψ) hww
    · have hw_pos : 0 < w ⬝ᵥ w := by
        obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := Function.ne_iff.mp hw
        exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (w j))
          ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
      exact add_pos_of_nonneg_of_pos (sq_nonneg ψ) hw_pos
  have hfac : 2 * ψ ^ 2 * ΔL + 2 * ((ΔL • w) ⬝ᵥ w) = 2 * ΔL * (ψ ^ 2 + w ⬝ᵥ w) := by
    rw [hdot]; ring
  rw [hfac]
  exact mul_ne_zero hK (mul_ne_zero (mul_ne_zero two_ne_zero hΔL) (ne_of_gt hpos))

end ConstraintAndMatrix

/-! ### Simultaneous Fréchet linearisation of the augmented residual system -/

section SimultaneousLinearisation

variable {m : Type*} [Fintype m]

/-- Augmented arc-length residual `(R(u, ℒ), g(u - u_n, ℒ - ℒ_n))` on `(m → ℝ) × ℝ`. -/
def augmentedResidual (Fint : (m → ℝ) → (m → ℝ)) (Fbar : m → ℝ) (ψ ds : ℝ)
    (u_n : m → ℝ) (L_n : ℝ) (p : (m → ℝ) × ℝ) : (m → ℝ) × ℝ :=
  (arcLengthResidual Fint Fbar p.1 p.2, crisfieldConstraint ψ ds (p.1 - u_n) (p.2 - L_n))

theorem augmentedResidual_def (Fint : (m → ℝ) → (m → ℝ)) (Fbar : m → ℝ) (ψ ds : ℝ)
    (u_n : m → ℝ) (L_n : ℝ) :
    augmentedResidual Fint Fbar ψ ds u_n L_n = fun p ↦
      (arcLengthResidual Fint Fbar p.1 p.2, crisfieldConstraint ψ ds (p.1 - u_n) (p.2 - L_n)) := by
  rfl

@[simp, grind =] theorem augmentedResidual_apply (Fint : (m → ℝ) → (m → ℝ)) (Fbar : m → ℝ)
    (ψ ds : ℝ) (u_n : m → ℝ) (L_n : ℝ) (u : m → ℝ) (L : ℝ) :
    augmentedResidual Fint Fbar ψ ds u_n L_n (u, L) =
      (arcLengthResidual Fint Fbar u L, crisfieldConstraint ψ ds (u - u_n) (L - L_n)) := by rfl

/-- Continuous linear map on `(m → ℝ) × ℝ` representing the extended Jacobian matrix of Eq. (1209).
-/
def extendedArcLengthCLM [DecidableEq m] (K : Matrix m m ℝ) (Fbar : m → ℝ) (ψ : ℝ)
    (Δu : m → ℝ) (ΔL : ℝ) : (m → ℝ) × ℝ →L[ℝ] (m → ℝ) × ℝ :=
  let top : (m → ℝ) × ℝ →L[ℝ] m → ℝ :=
    (Matrix.toLin' K).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ (m → ℝ) ℝ) -
      (ContinuousLinearMap.snd ℝ (m → ℝ) ℝ).smulRight Fbar
  let bot : (m → ℝ) × ℝ →L[ℝ] ℝ :=
    (∑ i : m, (2 * Δu i) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ ℝ) i)).comp
        (ContinuousLinearMap.fst ℝ (m → ℝ) ℝ) +
      (2 * ψ ^ 2 * ΔL) • (ContinuousLinearMap.snd ℝ (m → ℝ) ℝ)
  top.prod bot

theorem extendedArcLengthCLM_def [DecidableEq m] (K : Matrix m m ℝ) (Fbar : m → ℝ) (ψ : ℝ)
    (Δu : m → ℝ) (ΔL : ℝ) (δu : m → ℝ) (δL : ℝ) :
    extendedArcLengthCLM K Fbar ψ Δu ΔL (δu, δL) =
      (K *ᵥ δu - δL • Fbar, 2 * (Δu ⬝ᵥ δu) + 2 * ψ ^ 2 * ΔL * δL) := by
  refine Prod.ext ?_ ?_
  · ext i
    simp [extendedArcLengthCLM]
  · simp only [extendedArcLengthCLM, ContinuousLinearMap.prod_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      dotProduct, Finset.mul_sum]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Exact identification of `extendedArcLengthCLM` with `extendedArcLengthMatrix *ᵥ ·`. -/
theorem extendedArcLengthCLM_eq_mulVec [DecidableEq m] (K : Matrix m m ℝ) (Fbar : m → ℝ) (ψ : ℝ)
    (Δu : m → ℝ) (ΔL : ℝ) (δu : m → ℝ) (δL : ℝ) :
    Sum.elim (extendedArcLengthCLM K Fbar ψ Δu ΔL (δu, δL)).1
        (fun _ : Unit ↦ (extendedArcLengthCLM K Fbar ψ Δu ΔL (δu, δL)).2) =
      extendedArcLengthMatrix K Fbar ψ Δu ΔL *ᵥ Sum.elim δu (fun _ ↦ δL) := by
  rw [extendedArcLengthCLM_def, extendedArcLengthMatrix_mulVec]

/-- Exact Fréchet derivative of `arcLengthResidual Fint Fbar` with respect to `(u, ℒ)`. -/
theorem hasFDerivAt_arcLengthResidual [DecidableEq m] {Fint : (m → ℝ) → (m → ℝ)}
    {K : Matrix m m ℝ} {Fbar u₀ : m → ℝ} (L₀ : ℝ)
    (hFint : HasFDerivAt Fint (Matrix.toLin' K).toContinuousLinearMap u₀) :
    HasFDerivAt (fun p : (m → ℝ) × ℝ ↦ arcLengthResidual Fint Fbar p.1 p.2)
      ((Matrix.toLin' K).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ (m → ℝ) ℝ) -
        (ContinuousLinearMap.snd ℝ (m → ℝ) ℝ).smulRight Fbar) (u₀, L₀) := by
  have h1 := hFint.comp (u₀, L₀) (ContinuousLinearMap.fst ℝ (m → ℝ) ℝ).hasFDerivAt
  have h2 := ((ContinuousLinearMap.snd ℝ (m → ℝ) ℝ).hasFDerivAt (x := (u₀, L₀))).smul_const Fbar
  exact (h1.sub h2).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ rfl)

/-- Exact Fréchet derivative of `crisfieldConstraint ψ ds` with respect to `(Δu, Δℒ)`. -/
theorem hasFDerivAt_crisfieldConstraint (ψ ds : ℝ) (Δu₀ : m → ℝ) (ΔL₀ : ℝ) :
    HasFDerivAt (fun p : (m → ℝ) × ℝ ↦ crisfieldConstraint ψ ds p.1 p.2)
      ((∑ i : m, (2 * Δu₀ i) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ ℝ) i)).comp
          (ContinuousLinearMap.fst ℝ (m → ℝ) ℝ) +
        (2 * ψ ^ 2 * ΔL₀) • (ContinuousLinearMap.snd ℝ (m → ℝ) ℝ)) (Δu₀, ΔL₀) := by
  have hcoord : ∀ i : m, HasFDerivAt (fun v : m → ℝ ↦ v i * v i)
      ((2 * Δu₀ i) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ ℝ) i)) Δu₀ := by
    intro i
    have hi := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ ℝ) i).hasFDerivAt (x := Δu₀)
    refine (hi.mul hi).congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
    simp; ring
  have hdot : HasFDerivAt (fun v : m → ℝ ↦ dotProduct v v)
      (∑ i : m, (2 * Δu₀ i) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ ℝ) i))
      Δu₀ := by
    simpa only [dotProduct] using HasFDerivAt.fun_sum fun i _ ↦ hcoord i
  have h1 := hdot.comp (Δu₀, ΔL₀) (ContinuousLinearMap.fst ℝ (m → ℝ) ℝ).hasFDerivAt
  have hL : HasFDerivAt (fun t : ℝ ↦ ψ ^ 2 * (t * t))
      ((2 * ψ ^ 2 * ΔL₀) • ContinuousLinearMap.id ℝ ℝ) ΔL₀ := by
    have hid := (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt (x := ΔL₀)
    refine ((hid.mul hid).const_mul (ψ ^ 2)).congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
    simp; ring
  have h2 := hL.comp (Δu₀, ΔL₀) (ContinuousLinearMap.snd ℝ (m → ℝ) ℝ).hasFDerivAt
  have h2' : HasFDerivAt (fun p : (m → ℝ) × ℝ ↦ ψ ^ 2 * p.2 ^ 2)
      ((2 * ψ ^ 2 * ΔL₀) • (ContinuousLinearMap.snd ℝ (m → ℝ) ℝ)) (Δu₀, ΔL₀) := by
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by simp [sq])).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun p ↦ by simp [mul_assoc]
  exact ((h1.add h2').sub_const (ds ^ 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun p ↦ by simp [crisfieldConstraint, sq])

/-- Simultaneous Fréchet linearisation of the equilibrium residual and Crisfield arc-length
constraint (Eq. (1209)). -/
theorem hasFDerivAt_augmentedResidual [DecidableEq m] {Fint : (m → ℝ) → (m → ℝ)}
    {K : Matrix m m ℝ} {Fbar u_n u₀ : m → ℝ} {L_n L₀ ψ ds : ℝ}
    (hFint : HasFDerivAt Fint (Matrix.toLin' K).toContinuousLinearMap u₀) :
    HasFDerivAt (augmentedResidual Fint Fbar ψ ds u_n L_n)
      (extendedArcLengthCLM K Fbar ψ (u₀ - u_n) (L₀ - L_n)) (u₀, L₀) := by
  have htop := hasFDerivAt_arcLengthResidual (Fbar := Fbar) L₀ hFint
  have hshift : HasFDerivAt (fun p : (m → ℝ) × ℝ ↦ (p.1 - u_n, p.2 - L_n))
      (ContinuousLinearMap.id ℝ ((m → ℝ) × ℝ)) (u₀, L₀) := by
    refine ((ContinuousLinearMap.id ℝ ((m → ℝ) × ℝ)).hasFDerivAt.sub_const
      (u_n, L_n)).congr_of_eventuallyEq (Eventually.of_forall fun p ↦ Prod.ext rfl rfl)
  have hbot := (hasFDerivAt_crisfieldConstraint (m := m) ψ ds (u₀ - u_n) (L₀ - L_n)).comp
    (u₀, L₀) hshift
  have hbot' := hbot.congr_fderiv (ContinuousLinearMap.comp_id _).symm
  exact (htop.prodMk hbot').congr_of_eventuallyEq (Eventually.of_forall fun p ↦ Prod.ext rfl rfl)

/-- Quadrature FE specialisation of simultaneous arc-length Fréchet linearisation. -/
theorem hasFDerivAt_augmentedResidual_feQuad {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (qp : κ → EuclideanSpace ℝ (Fin 2)) (qw : κ → ℝ)
    {N : ι → EuclideanSpace ℝ (Fin 2) → ℝ} (hN : ∀ q, ∀ A, ContDiffAt ℝ 2 (N A) (qp q))
    (Xbar : ι → EuclideanSpace ℝ (Fin 3)) {u₀ : ι × Fin 3 → ℝ}
    (hJ : ∀ q, midSurfaceJacobian (discreteMidSurface N Xbar u₀) (qp q) ≠ 0)
    (A B D : κ → Elasticity.FourthOrderTensor (Fin 2))
    {n mF : (ι × Fin 3 → ℝ) → κ → Matrix (Fin 2) (Fin 2) ℝ}
    {Ln Lm : κ → (ι × Fin 3 → ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (hn : ∀ q, HasFDerivAt (fun u ↦ n u q) (Ln q) u₀)
    (hm : ∀ q, HasFDerivAt (fun u ↦ mF u q) (Lm q) u₀)
    (hLn : ∀ q j, Ln q (Pi.single j 1) = resultantMembraneIncrement (A q) (B q)
      (discreteMembraneStrainPartial N Xbar u₀ (qp q) j)
      (discreteBendingStrainPartial N Xbar u₀ (qp q) j))
    (hLm : ∀ q j, Lm q (Pi.single j 1) = resultantBendingIncrement (B q) (D q)
      (discreteMembraneStrainPartial N Xbar u₀ (qp q) j)
      (discreteBendingStrainPartial N Xbar u₀ (qp q) j))
    (Fbar u_n : ι × Fin 3 → ℝ) (L_n L₀ ψ ds : ℝ) :
    HasFDerivAt
      (augmentedResidual (fun u ↦ feInternalForceQuad qp qw N Xbar u (n u) (mF u))
        Fbar ψ ds u_n L_n)
      (extendedArcLengthCLM (feTangentStiffnessQuad qp qw N Xbar u₀ A B D (n u₀) (mF u₀))
        Fbar ψ (u₀ - u_n) (L₀ - L_n))
      (u₀, L₀) := by
  have hF0 := hasFDerivAt_feResidualQuad qp qw hN Xbar hJ A B D hn hm hLn hLm (0 : ι × Fin 3 → ℝ)
  have hFint : HasFDerivAt (fun u ↦ feInternalForceQuad qp qw N Xbar u (n u) (mF u))
      (Matrix.toLin' (feTangentStiffnessQuad qp qw N Xbar u₀ A B D (n u₀)
        (mF u₀))).toContinuousLinearMap u₀ := by
    refine hF0.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
    ext i; simp [feResidualQuad_apply]
  exact hasFDerivAt_augmentedResidual hFint

end SimultaneousLinearisation

/-! ### Newton updates, convergence tolerances, and three-stage protocol -/

section UpdatesAndProtocol

variable {m : Type*}

/-- Cumulative increment update `(Δu^{(k+1)}, Δℒ^{(k+1)}) = (Δu^{(k)} + δu, Δℒ^{(k)} + δℒ)`
from Eq. (1249). -/
def arcLengthIncrementUpdate (Δu : m → ℝ) (ΔL : ℝ) (δu : m → ℝ) (δL : ℝ) : (m → ℝ) × ℝ :=
  (newtonIncrementUpdate Δu δu, newtonIncrementUpdate ΔL δL)

theorem arcLengthIncrementUpdate_def (Δu : m → ℝ) (ΔL : ℝ) (δu : m → ℝ) (δL : ℝ) :
    arcLengthIncrementUpdate Δu ΔL δu δL = (Δu + δu, ΔL + δL) := by
  simp only [arcLengthIncrementUpdate, newtonIncrementUpdate_apply]

@[simp, grind =] theorem arcLengthIncrementUpdate_fst (Δu : m → ℝ) (ΔL : ℝ)
    (δu : m → ℝ) (δL : ℝ) :
    (arcLengthIncrementUpdate Δu ΔL δu δL).1 = Δu + δu := by
  simp only [arcLengthIncrementUpdate, newtonIncrementUpdate_apply]

@[simp, grind =] theorem arcLengthIncrementUpdate_snd (Δu : m → ℝ) (ΔL : ℝ)
    (δu : m → ℝ) (δL : ℝ) :
    (arcLengthIncrementUpdate Δu ΔL δu δL).2 = ΔL + δL := by
  simp only [arcLengthIncrementUpdate, newtonIncrementUpdate_apply]

/-- Iterated increment accumulation `(Δu^{(k)}, Δℒ^{(k)})` after `k` Newton steps. -/
def arcLengthIteratedIncrement (δu : ℕ → m → ℝ) (δL : ℕ → ℝ) : ℕ → (m → ℝ) × ℝ
  | 0 => (0, 0)
  | k + 1 =>
    let acc := arcLengthIteratedIncrement δu δL k
    arcLengthIncrementUpdate acc.1 acc.2 (δu k) (δL k)

@[simp] theorem arcLengthIteratedIncrement_zero (δu : ℕ → m → ℝ) (δL : ℕ → ℝ) :
    arcLengthIteratedIncrement δu δL 0 = (0, 0) := by rfl

@[simp] theorem arcLengthIteratedIncrement_succ (δu : ℕ → m → ℝ) (δL : ℕ → ℝ) (k : ℕ) :
    arcLengthIteratedIncrement δu δL (k + 1) =
      arcLengthIncrementUpdate (arcLengthIteratedIncrement δu δL k).1
        (arcLengthIteratedIncrement δu δL k).2 (δu k) (δL k) := by rfl

/-- Total solution update `(u^{(k+1)}, ℒ^{(k+1)}) = (u_n + Δu^{(k+1)}, ℒ_n + Δℒ^{(k+1)})`
from Eq. (1264). -/
def arcLengthTotalUpdate (u_n : m → ℝ) (L_n : ℝ) (Δu_next : m → ℝ) (ΔL_next : ℝ) :
    (m → ℝ) × ℝ :=
  (u_n + Δu_next, L_n + ΔL_next)

theorem arcLengthTotalUpdate_def (u_n : m → ℝ) (L_n : ℝ) (Δu_next : m → ℝ) (ΔL_next : ℝ) :
    arcLengthTotalUpdate u_n L_n Δu_next ΔL_next = (u_n + Δu_next, L_n + ΔL_next) := by rfl

@[simp, grind =] theorem arcLengthTotalUpdate_fst (u_n : m → ℝ) (L_n : ℝ)
    (Δu_next : m → ℝ) (ΔL_next : ℝ) :
    (arcLengthTotalUpdate u_n L_n Δu_next ΔL_next).1 = u_n + Δu_next := by rfl

@[simp, grind =] theorem arcLengthTotalUpdate_snd (u_n : m → ℝ) (L_n : ℝ)
    (Δu_next : m → ℝ) (ΔL_next : ℝ) :
    (arcLengthTotalUpdate u_n L_n Δu_next ΔL_next).2 = L_n + ΔL_next := by rfl

/-- Total displacement and load multiplier after `k` Newton iterations equal the converged base
state `(u_n, ℒ_n)` plus the finite sum of Newton corrections `δu_j, δℒ_j`. -/
theorem arcLengthIteratedTotal_eq_sum (u_n : m → ℝ) (L_n : ℝ) (δu : ℕ → m → ℝ) (δL : ℕ → ℝ)
    (k : ℕ) :
    let acc := arcLengthIteratedIncrement δu δL k
    arcLengthTotalUpdate u_n L_n acc.1 acc.2 =
      (u_n + ∑ j ∈ Finset.range k, δu j, L_n + ∑ j ∈ Finset.range k, δL j) := by
  have hacc : ∀ n, arcLengthIteratedIncrement δu δL n =
      (∑ j ∈ Finset.range n, δu j, ∑ j ∈ Finset.range n, δL j) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      simp [arcLengthIteratedIncrement_succ, arcLengthIncrementUpdate_def, ih,
        Finset.sum_range_succ]
  simp only [arcLengthTotalUpdate_def, hacc k]

/-- Newton convergence criterion requiring non-negative tolerances on equilibrium residual norm,
displacement increment norm, and Crisfield spherical arc-length constraint. -/
def IsArcLengthNewtonConverged [Fintype m]
    (Fint : (m → ℝ) → (m → ℝ)) (Fbar : m → ℝ) (ψ ds : ℝ) (u_n u_k : m → ℝ)
    (L_n L_k : ℝ) (δu : m → ℝ) (tolR tolU tolG : ℝ) : Prop :=
  0 ≤ tolR ∧ 0 ≤ tolU ∧ 0 ≤ tolG ∧
    ‖arcLengthResidual Fint Fbar u_k L_k‖ ≤ tolR ∧
    ‖δu‖ ≤ tolU ∧
    |crisfieldConstraint ψ ds (u_k - u_n) (L_k - L_n)| ≤ tolG

@[simp] theorem isArcLengthNewtonConverged_iff [Fintype m]
    (Fint : (m → ℝ) → (m → ℝ)) (Fbar : m → ℝ) (ψ ds : ℝ) (u_n u_k : m → ℝ)
    (L_n L_k : ℝ) (δu : m → ℝ) (tolR tolU tolG : ℝ) :
    IsArcLengthNewtonConverged Fint Fbar ψ ds u_n u_k L_n L_k δu tolR tolU tolG ↔
      0 ≤ tolR ∧ 0 ≤ tolU ∧ 0 ≤ tolG ∧
        ‖arcLengthResidual Fint Fbar u_k L_k‖ ≤ tolR ∧
        ‖δu‖ ≤ tolU ∧
        |crisfieldConstraint ψ ds (u_k - u_n) (L_k - L_n)| ≤ tolG := by rfl

/-- Quadrature FE characterization of `IsArcLengthNewtonConverged` via `feResidualQuad`. -/
theorem isArcLengthNewtonConverged_feQuad_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (qp : κ → EuclideanSpace ℝ (Fin 2)) (qw : κ → ℝ)
    (N : ι → EuclideanSpace ℝ (Fin 2) → ℝ) (Xbar : ι → EuclideanSpace ℝ (Fin 3))
    (n mF : (ι × Fin 3 → ℝ) → κ → Matrix (Fin 2) (Fin 2) ℝ)
    (Fbar : ι × Fin 3 → ℝ) (ψ ds : ℝ) (u_n u_k : ι × Fin 3 → ℝ) (L_n L_k : ℝ)
    (δu : ι × Fin 3 → ℝ) (tolR tolU tolG : ℝ) :
    IsArcLengthNewtonConverged (fun v ↦ feInternalForceQuad qp qw N Xbar v (n v) (mF v))
        Fbar ψ ds u_n u_k L_n L_k δu tolR tolU tolG ↔
      0 ≤ tolR ∧ 0 ≤ tolU ∧ 0 ≤ tolG ∧
        ‖feResidualQuad qp qw N Xbar u_k (n u_k) (mF u_k) (scaledExternalForce L_k Fbar)‖ ≤
          tolR ∧
        ‖δu‖ ≤ tolU ∧ |crisfieldConstraint ψ ds (u_k - u_n) (L_k - L_n)| ≤ tolG := by
  simp only [isArcLengthNewtonConverged_iff, arcLengthResidual_feQuad]

/-- Exact iterated arc-length total state satisfying zero residual, zero increment, and exact
Crisfield constraint satisfies `IsArcLengthNewtonConverged` for all non-negative tolerances. -/
theorem isArcLengthNewtonConverged_of_exact_iterated [Fintype m]
    {Fint : (m → ℝ) → (m → ℝ)} {Fbar u_n : m → ℝ} {L_n ψ ds : ℝ}
    {δu : ℕ → m → ℝ} {δL : ℕ → ℝ} (k : ℕ)
    (hres : arcLengthResidual Fint Fbar
      (u_n + ∑ j ∈ Finset.range k, δu j) (L_n + ∑ j ∈ Finset.range k, δL j) = 0)
    (hcon : crisfieldConstraint ψ ds
      (∑ j ∈ Finset.range k, δu j) (∑ j ∈ Finset.range k, δL j) = 0)
    (hstep : δu k = 0) {tolR tolU tolG : ℝ}
    (htolR : 0 ≤ tolR) (htolU : 0 ≤ tolU) (htolG : 0 ≤ tolG) :
    let acc := arcLengthIteratedIncrement δu δL k
    let tot := arcLengthTotalUpdate u_n L_n acc.1 acc.2
    IsArcLengthNewtonConverged Fint Fbar ψ ds u_n tot.1 L_n tot.2 (δu k) tolR tolU tolG := by
  intro acc tot
  have htot := arcLengthIteratedTotal_eq_sum u_n L_n δu δL k
  dsimp only [acc, tot] at htot ⊢
  rw [htot]
  refine ⟨htolR, htolU, htolG, ?_, ?_, ?_⟩
  · rw [hres]; simp [htolR]
  · rw [hstep]; simp [htolU]
  · rw [add_sub_cancel_left, add_sub_cancel_left, hcon, abs_zero]; exact htolG

/-- Three-stage staged arc-length continuation protocol with eigenmode perturbation from
Algorithm 1 and Section 4.1:
- Stage 0/1: pressure loading with `ΔΦ = 0` from `(0, 0)` to `(u_mid, L_mid_p)`;
- Stage 2: voltage loading at fixed `p_mid` reaching `(u_elec, L_elec)`, singular Fréchet
  tangent `K u_elec` (`HasFDerivAt`), nontrivial null eigenmode `ψ₁ ≠ 0`, and nonzero eigenmode
  perturbation `u_pert = u_elec + ε • ψ₁`;
- Stage 3: further pressure loading at fixed `dPhi_target` reaching `(u_final, L_final)`. -/
def IsThreeStageBifurcationProtocol [Fintype m] [DecidableEq m]
    (Fint : ℝ → (m → ℝ) → (m → ℝ)) (K : (m → ℝ) → Matrix m m ℝ)
    (Fbar_p Fbar_e : m → ℝ)
    (p0 dPhi0 p_mid dPhi_target p_target ε : ℝ)
    (u_mid : m → ℝ) (L_mid_p : ℝ) (u_elec : m → ℝ) (L_elec : ℝ)
    (ψ₁ u_pert u_final : m → ℝ) (L_final : ℝ) : Prop :=
  arcLengthResidual (Fint 0) Fbar_p (0 : m → ℝ) 0 = 0 ∧
  pressureLoadParam L_mid_p p0 = p_mid ∧
  arcLengthResidual (Fint 0) Fbar_p u_mid L_mid_p = 0 ∧
  voltageLoadParam L_elec dPhi0 = dPhi_target ∧
  arcLengthResidual (fun u ↦ Fint dPhi_target u - scaledExternalForce L_mid_p Fbar_p)
    Fbar_e u_elec L_elec = 0 ∧
  HasFDerivAt (Fint dPhi_target) (Matrix.toLin' (K u_elec)).toContinuousLinearMap u_elec ∧
  ψ₁ ≠ 0 ∧
  K u_elec *ᵥ ψ₁ = 0 ∧
  ε ≠ 0 ∧
  u_pert = u_elec + ε • ψ₁ ∧
  pressureLoadParam L_final p0 = p_target ∧
  arcLengthResidual (fun u ↦ Fint dPhi_target u - scaledExternalForce L_elec Fbar_e)
    Fbar_p u_final L_final = 0

@[simp] theorem isThreeStageBifurcationProtocol_iff [Fintype m] [DecidableEq m]
    (Fint : ℝ → (m → ℝ) → (m → ℝ)) (K : (m → ℝ) → Matrix m m ℝ)
    (Fbar_p Fbar_e : m → ℝ)
    (p0 dPhi0 p_mid dPhi_target p_target ε : ℝ)
    (u_mid : m → ℝ) (L_mid_p : ℝ) (u_elec : m → ℝ) (L_elec : ℝ)
    (ψ₁ u_pert u_final : m → ℝ) (L_final : ℝ) :
    IsThreeStageBifurcationProtocol Fint K Fbar_p Fbar_e p0 dPhi0 p_mid dPhi_target
        p_target ε u_mid L_mid_p u_elec L_elec ψ₁ u_pert u_final L_final ↔
      arcLengthResidual (Fint 0) Fbar_p (0 : m → ℝ) 0 = 0 ∧
      pressureLoadParam L_mid_p p0 = p_mid ∧
      arcLengthResidual (Fint 0) Fbar_p u_mid L_mid_p = 0 ∧
      voltageLoadParam L_elec dPhi0 = dPhi_target ∧
      arcLengthResidual (fun u ↦ Fint dPhi_target u - scaledExternalForce L_mid_p Fbar_p)
        Fbar_e u_elec L_elec = 0 ∧
      HasFDerivAt (Fint dPhi_target) (Matrix.toLin' (K u_elec)).toContinuousLinearMap u_elec ∧
      ψ₁ ≠ 0 ∧
      K u_elec *ᵥ ψ₁ = 0 ∧
      ε ≠ 0 ∧
      u_pert = u_elec + ε • ψ₁ ∧
      pressureLoadParam L_final p0 = p_target ∧
      arcLengthResidual (fun u ↦ Fint dPhi_target u - scaledExternalForce L_elec Fbar_e)
        Fbar_p u_final L_final = 0 := by rfl

end UpdatesAndProtocol

/-! ### Simple limit-point (fold) nonsingularity of the extended arc-length system -/

section SimpleFold

variable {m : Type*} [Fintype m]

/-- At a simple limit point where `K` is symmetric with a 1-dimensional kernel spanned by `φ ≠ 0`,
if `F̄ ∉ range K` (`φ ⬝ᵥ F̄ ≠ 0`) and `Δu ⬝ᵥ φ ≠ 0`, then `extendedArcLengthMatrix K F̄ ψ Δu Δℒ` has
trivial kernel even though `K` itself is singular. -/
theorem extendedArcLengthMatrix_mulVec_injective_at_simpleFold
    {K : Matrix m m ℝ} (hK : K.IsSymm) {φ Fbar Δu : m → ℝ}
    (hker : K *ᵥ φ = 0) (hker_dim : ∀ v : m → ℝ, K *ᵥ v = 0 → ∃ c : ℝ, v = c • φ)
    (hF : φ ⬝ᵥ Fbar ≠ 0) (hΔu : Δu ⬝ᵥ φ ≠ 0) (ψ ΔL : ℝ) :
    Function.Injective (extendedArcLengthMatrix K Fbar ψ Δu ΔL).mulVec := by
  intro x y hxy
  have hzero : extendedArcLengthMatrix K Fbar ψ Δu ΔL *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  let δu : m → ℝ := (x - y) ∘ Sum.inl
  let δL : ℝ := (x - y) (Sum.inr ())
  have hxy_elim : x - y = Sum.elim δu (fun _ ↦ δL) := by
    ext (i | _) <;> rfl
  rw [hxy_elim, extendedArcLengthMatrix_mulVec] at hzero
  have htop : K *ᵥ δu - δL • Fbar = 0 := funext fun i ↦ congr_fun hzero (Sum.inl i)
  have hbot : 2 * (Δu ⬝ᵥ δu) + 2 * ψ ^ 2 * ΔL * δL = 0 := congr_fun hzero (Sum.inr ())
  have hKδu : K *ᵥ δu = δL • Fbar := sub_eq_zero.mp htop
  have horth : φ ⬝ᵥ (K *ᵥ δu) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK.eq, hker, zero_dotProduct]
  have hδLF : δL * (φ ⬝ᵥ Fbar) = 0 := by
    simpa [hKδu, dotProduct_smul, smul_eq_mul] using horth.symm
  have hδL : δL = 0 := (mul_eq_zero.mp hδLF).resolve_right hF
  have hKδu0 : K *ᵥ δu = 0 := by rw [hKδu, hδL, zero_smul]
  obtain ⟨c, hc⟩ := hker_dim δu hKδu0
  have hbot' : 2 * c * (Δu ⬝ᵥ φ) = 0 := by
    have := hbot
    rw [hδL, mul_zero, add_zero, hc, dotProduct_smul, smul_eq_mul] at this
    linarith
  have hc0 : c = 0 := by
    rcases mul_eq_zero.mp hbot' with h2c | hdot
    · exact (mul_eq_zero.mp h2c).resolve_left two_ne_zero
    · exact absurd hdot hΔu
  have hδu : δu = 0 := by rw [hc, hc0, zero_smul]
  have hdiff0 : x - y = 0 := by rw [hxy_elim, hδu, hδL]; ext (i | _) <;> rfl
  exact sub_eq_zero.mp hdiff0

/-- Under the simple-fold hypotheses, `K.det = 0` while the extended arc-length tangent matrix
remains invertible (`det ≠ 0`). -/
theorem det_extendedArcLengthMatrix_ne_zero_at_simpleFold [DecidableEq m]
    {K : Matrix m m ℝ} (hK : K.IsSymm) {φ Fbar Δu : m → ℝ}
    (hφ : φ ≠ 0) (hker : K *ᵥ φ = 0)
    (hker_dim : ∀ v : m → ℝ, K *ᵥ v = 0 → ∃ c : ℝ, v = c • φ)
    (hF : φ ⬝ᵥ Fbar ≠ 0) (hΔu : Δu ⬝ᵥ φ ≠ 0) (ψ ΔL : ℝ) :
    K.det = 0 ∧ (extendedArcLengthMatrix K Fbar ψ Δu ΔL).det ≠ 0 := by
  refine ⟨Matrix.exists_mulVec_eq_zero_iff.mp ⟨φ, hφ, hker⟩, ?_⟩
  intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hinj := extendedArcLengthMatrix_mulVec_injective_at_simpleFold hK hker hker_dim hF hΔu ψ ΔL
  exact hv_ne (hinj (by rw [hv_zero, Matrix.mulVec_zero]))

/-- Unique solvability of the extended arc-length linear system Eq. (1209) at a simple limit point.
-/
theorem existsUnique_extendedArcLength_solve_at_simpleFold
    {K : Matrix m m ℝ} (hK : K.IsSymm) {φ Fbar Δu : m → ℝ}
    (hφ : φ ≠ 0) (hker : K *ᵥ φ = 0)
    (hker_dim : ∀ v : m → ℝ, K *ᵥ v = 0 → ∃ c : ℝ, v = c • φ)
    (hF : φ ⬝ᵥ Fbar ≠ 0) (hΔu : Δu ⬝ᵥ φ ≠ 0) (ψ ΔL : ℝ)
    (rhs : m ⊕ Unit → ℝ) :
    ∃! sol : m ⊕ Unit → ℝ, extendedArcLengthMatrix K Fbar ψ Δu ΔL *ᵥ sol = rhs := by
  classical
  have hdet := (det_extendedArcLengthMatrix_ne_zero_at_simpleFold hK hφ hker hker_dim hF hΔu ψ ΔL).2
  have hu : IsUnit (extendedArcLengthMatrix K Fbar ψ Δu ΔL).det := isUnit_iff_ne_zero.mpr hdet
  set M := extendedArcLengthMatrix K Fbar ψ Δu ΔL
  refine ⟨M⁻¹ *ᵥ rhs, ?_, ?_⟩
  · dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hu, Matrix.one_mulVec]
  · intro sol hsol
    calc sol = (M⁻¹ * M) *ᵥ sol := by rw [Matrix.nonsing_inv_mul M hu, Matrix.one_mulVec]
      _ = M⁻¹ *ᵥ (M *ᵥ sol) := by rw [Matrix.mulVec_mulVec]
      _ = M⁻¹ *ᵥ rhs := by rw [hsol]

end SimpleFold

/-! ### Symmetry-group equivariance trapping and eigenmode-perturbation escape -/

section SymmetryAndBifurcation

variable {m G : Type*} [Fintype m]

/-- Equivariance `Fint (P *ᵥ u) = P *ᵥ Fint u` around a fixed point `P *ᵥ u₀ = u₀` induces
commutation `P * K = K * P` of the tangent stiffness matrix `K`. -/
theorem equivariant_fderiv_comm_matrix [DecidableEq m] {Fint : (m → ℝ) → (m → ℝ)}
    {K P : Matrix m m ℝ} {u₀ : m → ℝ} (hu : P *ᵥ u₀ = u₀)
    (heq : ∀ᶠ u in 𝓝 u₀, Fint (P *ᵥ u) = P *ᵥ Fint u)
    (hF : HasFDerivAt Fint (Matrix.toLin' K).toContinuousLinearMap u₀) :
    P * K = K * P := by
  let PL : (m → ℝ) →L[ℝ] (m → ℝ) := (Matrix.toLin' P).toContinuousLinearMap
  have hcomp_lhs : HasFDerivAt (fun u ↦ Fint (P *ᵥ u))
      ((Matrix.toLin' K).toContinuousLinearMap.comp PL) u₀ := by
    have hF' : HasFDerivAt Fint (Matrix.toLin' K).toContinuousLinearMap (PL u₀) := by
      simpa only [PL, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, hu] using hF
    exact hF'.comp u₀ PL.hasFDerivAt
  have hcomp_rhs : HasFDerivAt (fun u ↦ P *ᵥ Fint u)
      (PL.comp (Matrix.toLin' K).toContinuousLinearMap) u₀ :=
    PL.hasFDerivAt.comp u₀ hF
  have hderiv_eq := (hcomp_lhs.congr_of_eventuallyEq (heq.mono fun _ h ↦ h.symm)).unique hcomp_rhs
  ext i j
  have hcol := congr_fun (ContinuousLinearMap.ext_iff.mp hderiv_eq (Pi.single j 1)) i
  have hlhs : ((Matrix.toLin' K).toContinuousLinearMap.comp PL) (Pi.single j 1) i =
      (K * P) i j := by
    simp [PL, Matrix.toLin'_apply, Matrix.mulVec_single, Matrix.mulVec, dotProduct,
      Matrix.mul_apply]
  have hrhs : (PL.comp (Matrix.toLin' K).toContinuousLinearMap) (Pi.single j 1) i =
      (P * K) i j := by
    simp [PL, Matrix.toLin'_apply, Matrix.mulVec_single, Matrix.mulVec, dotProduct,
      Matrix.mul_apply]
  rw [← hrhs, ← hlhs, hcol]

/-- Orthogonally equivariant extended arc-length Newton step: if `(P g)` is orthogonal, fixes
`F̄`, `u`, `Δu`, `Fint u`, commutes with `K`, and the extended Jacobian is invertible, then the
unique Newton displacement increment `δu` is strictly `G`-invariant (`∀ g, P g *ᵥ δu = δu`). -/
theorem extendedArcLength_newtonStep_equivariant [DecidableEq m]
    (P : G → Matrix m m ℝ) (K : Matrix m m ℝ) (Fint : (m → ℝ) → (m → ℝ))
    (Fbar u Δu : m → ℝ) (L ψ ΔL gRes : ℝ)
    (hdet : (extendedArcLengthMatrix K Fbar ψ Δu ΔL).det ≠ 0)
    (hO : ∀ g, (P g)ᵀ * P g = 1)
    (hPK : ∀ g, P g * K = K * P g)
    (hPF : ∀ g, P g *ᵥ Fbar = Fbar)
    (hPu : ∀ g, P g *ᵥ Fint u = Fint u)
    (hPΔ : ∀ g, P g *ᵥ Δu = Δu)
    {δu : m → ℝ} {δL : ℝ}
    (hsolve : extendedArcLengthMatrix K Fbar ψ Δu ΔL *ᵥ Sum.elim δu (fun _ ↦ δL) =
      -Sum.elim (arcLengthResidual Fint Fbar u L) (fun _ ↦ gRes)) :
    ∀ g : G, P g *ᵥ δu = δu := by
  intro g
  set M := extendedArcLengthMatrix K Fbar ψ Δu ΔL
  have htop : K *ᵥ δu - δL • Fbar = -arcLengthResidual Fint Fbar u L := funext fun i ↦ by
    have := congr_fun hsolve (Sum.inl i)
    simpa [M, extendedArcLengthMatrix_mulVec] using this
  have hbot : 2 * (Δu ⬝ᵥ δu) + 2 * ψ ^ 2 * ΔL * δL = -gRes := by
    have := congr_fun hsolve (Sum.inr ())
    simpa [M, extendedArcLengthMatrix_mulVec] using this
  have hsolve_g : M *ᵥ Sum.elim (P g *ᵥ δu) (fun _ ↦ δL) =
      -Sum.elim (arcLengthResidual Fint Fbar u L) (fun _ ↦ gRes) := by
    rw [extendedArcLengthMatrix_mulVec]
    have htop_g : K *ᵥ (P g *ᵥ δu) - δL • Fbar = -arcLengthResidual Fint Fbar u L := by
      calc K *ᵥ (P g *ᵥ δu) - δL • Fbar
          = (K * P g) *ᵥ δu - δL • (P g *ᵥ Fbar) := by
            rw [Matrix.mulVec_mulVec, hPF g]
        _ = (P g * K) *ᵥ δu - P g *ᵥ (δL • Fbar) := by
            rw [hPK g, Matrix.mulVec_smul]
        _ = P g *ᵥ (K *ᵥ δu - δL • Fbar) := by
            rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
        _ = P g *ᵥ (-arcLengthResidual Fint Fbar u L) := by rw [htop]
        _ = -(P g *ᵥ (Fint u - scaledExternalForce L Fbar)) := by
            rw [Matrix.mulVec_neg]; rfl
        _ = -(P g *ᵥ Fint u - L • (P g *ᵥ Fbar)) := by
            rw [Matrix.mulVec_sub, scaledExternalForce_def, Matrix.mulVec_smul]
        _ = -arcLengthResidual Fint Fbar u L := by
            rw [hPu g, hPF g]; rfl
    have hdot_g : Δu ⬝ᵥ (P g *ᵥ δu) = Δu ⬝ᵥ δu := by
      calc Δu ⬝ᵥ (P g *ᵥ δu)
          = (P g *ᵥ Δu) ⬝ᵥ (P g *ᵥ δu) := by rw [hPΔ g]
        _ = ((P g *ᵥ Δu) ᵥ* P g) ⬝ᵥ δu := Matrix.dotProduct_mulVec _ _ _
        _ = ((P g)ᵀ *ᵥ (P g *ᵥ Δu)) ⬝ᵥ δu := by rw [Matrix.mulVec_transpose]
        _ = (((P g)ᵀ * P g) *ᵥ Δu) ⬝ᵥ δu := by rw [Matrix.mulVec_mulVec]
        _ = Δu ⬝ᵥ δu := by rw [hO g, Matrix.one_mulVec]
    ext (i | _)
    · simpa using congr_fun htop_g i
    · simpa [hdot_g] using hbot
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have huniq : Sum.elim (P g *ᵥ δu) (fun _ : Unit ↦ δL) = Sum.elim δu (fun _ : Unit ↦ δL) := by
    have hs := congrArg (M⁻¹ *ᵥ ·) (hsolve_g.trans hsolve.symm)
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hu, Matrix.one_mulVec] using hs
  exact funext fun i ↦ congr_fun huniq (Sum.inl i)

/-- **Symmetry-trapping theorem**: starting from a `G`-invariant state `(u_n, Δu₀)` with a sequence
of `G`-invariant Newton corrections `δu k`, every extended Newton iterate stays trapped in the
`G`-symmetric equilibrium manifold `{u | ∀ g, P g *ᵥ u = u}`. -/
theorem extendedArcLength_iterates_invariant (P : G → Matrix m m ℝ)
    (u_n : m → ℝ) (L_n : ℝ) (δu : ℕ → m → ℝ) (δL : ℕ → ℝ)
    (hPu : ∀ g, P g *ᵥ u_n = u_n) (hPδ : ∀ k g, P g *ᵥ δu k = δu k) (k : ℕ) (g : G) :
    let acc := arcLengthIteratedIncrement δu δL k
    P g *ᵥ (arcLengthTotalUpdate u_n L_n acc.1 acc.2).1 =
      (arcLengthTotalUpdate u_n L_n acc.1 acc.2).1 := by
  intro acc
  have htot := congrArg Prod.fst (arcLengthIteratedTotal_eq_sum u_n L_n δu δL k)
  dsimp only [acc] at htot ⊢
  rw [htot, Matrix.mulVec_add, hPu g, Matrix.mulVec_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ hPδ j g

/-- Linear scaling of the symmetry defect under eigenmode perturbation `u₀ + ε · ψ₁` from a
`G`-invariant equilibrium `u₀`. -/
theorem eigenmodePerturbation_symmetry_defect (P : G → Matrix m m ℝ)
    {u₀ : m → ℝ} (hu₀ : ∀ g, P g *ᵥ u₀ = u₀) (ψ₁ : m → ℝ) (ε : ℝ) (g : G) :
    P g *ᵥ (u₀ + ε • ψ₁) - (u₀ + ε • ψ₁) = ε • (P g *ᵥ ψ₁ - ψ₁) := by
  rw [Matrix.mulVec_add, hu₀ g, Matrix.mulVec_smul]; ext i; simp; ring

/-- An eigenmode perturbation `u₀ + ε · ψ₁` breaks `G`-symmetry at a symmetric state iff `ε ≠ 0`
and `ψ₁` transforms nontrivially under some `g : G`; simultaneously, any null eigenmode
`K *ᵥ ψ₁ = 0` preserves the linearised tangent product `K *ᵥ (u₀ + ε · ψ₁) = K *ᵥ u₀`. -/
theorem eigenmodePerturbation_breaks_symmetry_iff (P : G → Matrix m m ℝ) (K : Matrix m m ℝ)
    {u₀ : m → ℝ} (hu₀ : ∀ g, P g *ᵥ u₀ = u₀) {ψ₁ : m → ℝ} (hker : K *ᵥ ψ₁ = 0)
    (ε : ℝ) :
    ((∃ g, P g *ᵥ (u₀ + ε • ψ₁) ≠ u₀ + ε • ψ₁) ↔ ε ≠ 0 ∧ ∃ g, P g *ᵥ ψ₁ ≠ ψ₁) ∧
      K *ᵥ (u₀ + ε • ψ₁) = K *ᵥ u₀ := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨g, hg⟩
    have hdef : ε • (P g *ᵥ ψ₁ - ψ₁) ≠ 0 := by
      rw [← eigenmodePerturbation_symmetry_defect P hu₀ ψ₁ ε g]
      exact sub_ne_zero.mpr hg
    rcases smul_ne_zero_iff.mp hdef with ⟨hε, hψ⟩
    exact ⟨hε, g, sub_ne_zero.mp hψ⟩
  · rintro ⟨hε, g, hg⟩
    refine ⟨g, fun heq ↦ ?_⟩
    have hdef : ε • (P g *ᵥ ψ₁ - ψ₁) = 0 := by
      rw [← eigenmodePerturbation_symmetry_defect P hu₀ ψ₁ ε g, heq, sub_self]
    exact absurd (smul_eq_zero.mp hdef) (not_or.mpr ⟨hε, sub_ne_zero.mpr hg⟩)
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hker, smul_zero, add_zero]

/-- Non-degenerate 2-DOF witness demonstrating both key Section 4 phenomena under genuine `Z₂`
reflection symmetry `P false = diag(1, -1)`:
1. A singular limit-point tangent stiffness `K_fold = diag(0, 1)` where `K_fold.det = 0` yet
   `extendedArcLengthMatrix K_fold F̄ ψ Δu Δℒ` is nonsingular (`det = 2 ≠ 0`) with unique Newton
   solvability;
2. A symmetric pitchfork potential `V(u₁, u₂; λ) = ½ (u₁² + (1 - λ) u₂²) + ¼ u₂⁴` where the
   symmetric equilibrium `u₀ = ![1, 0]` traps equivariant iterates on `u₂ = 0`, an asymmetric null
   eigenmode `ψ₁ = ![0, 1]` breaks symmetry for every `ε ≠ 0`, and for `λ > 1` the asymmetric
   post-buckling branch achieves strictly lower potential energy than the symmetric branch. -/
theorem exists_bifurcation_fold_and_pitchfork_witness :
    let K_fold : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    let φ_fold : Fin 2 → ℝ := ![1, 0]
    let Fbar : Fin 2 → ℝ := ![1, 0]
    let P : Bool → Matrix (Fin 2) (Fin 2) ℝ := fun b ↦
      if b then 1 else Matrix.diagonal ![1, -1]
    let V : ℝ → (Fin 2 → ℝ) → ℝ := fun lam u ↦
      (1 / 2 : ℝ) * (u 0 ^ 2 + (1 - lam) * u 1 ^ 2) + (1 / 4 : ℝ) * u 1 ^ 4
    let Fint : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun lam u ↦
      ![u 0, (1 - lam) * u 1 + u 1 ^ 3]
    let K_bif : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let u₀ : Fin 2 → ℝ := ![1, 0]
    let ψ₁ : Fin 2 → ℝ := ![0, 1]
    (K_fold.IsSymm ∧ K_fold.det = 0 ∧ K_fold *ᵥ φ_fold = 0 ∧
      (∀ v : Fin 2 → ℝ, K_fold *ᵥ v = 0 → ∃ c : ℝ, v = c • φ_fold) ∧
      φ_fold ⬝ᵥ Fbar ≠ 0 ∧ φ_fold ⬝ᵥ φ_fold ≠ 0 ∧
      (extendedArcLengthMatrix K_fold Fbar 1 φ_fold 0).det = 2 ∧
      (extendedArcLengthMatrix K_fold Fbar 1 φ_fold 0).det ≠ 0) ∧
    ((∀ b, (P b)ᵀ * P b = 1) ∧
      (∀ b lam u, Fint lam (P b *ᵥ u) = P b *ᵥ Fint lam u) ∧
      (∀ b, P b *ᵥ Fbar = Fbar) ∧ (∀ b, P b *ᵥ u₀ = u₀) ∧
      Fint 1 u₀ - scaledExternalForce 1 Fbar = 0 ∧
      K_bif.det = 0 ∧ K_bif *ᵥ ψ₁ = 0 ∧
      (∀ ε : ℝ, (∃ b, P b *ᵥ (u₀ + ε • ψ₁) ≠ u₀ + ε • ψ₁) ↔ ε ≠ 0) ∧
      (∀ lam, 1 < lam → ∀ s : ℝ, s ^ 2 = lam - 1 →
        Fint lam ![1, s] - scaledExternalForce 1 Fbar = 0 ∧
        V lam ![1, s] < V lam ![1, 0])) := by
  intro K_fold φ_fold Fbar P V Fint K_bif u₀ ψ₁
  have hKfold_symm : K_fold.IsSymm := Matrix.isSymm_diagonal _
  have hKfold_ker : K_fold *ᵥ φ_fold = 0 := by
    ext i; fin_cases i <;>
      simp [K_fold, φ_fold, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hKfold_dim : ∀ v : Fin 2 → ℝ, K_fold *ᵥ v = 0 → ∃ c : ℝ, v = c • φ_fold :=
    fun v hv ↦ ⟨v 0, by
      have hv1 : v 1 = 0 := by
        simpa [K_fold, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun hv 1
      ext i; fin_cases i <;> simp [φ_fold, hv1]⟩
  have hF_ne : φ_fold ⬝ᵥ Fbar ≠ 0 := by
    simp [φ_fold, Fbar, dotProduct, Fin.sum_univ_two]
  have hdot_ne : φ_fold ⬝ᵥ φ_fold ≠ 0 := by
    simp [φ_fold, dotProduct, Fin.sum_univ_two]
  have hfold_ext := det_extendedArcLengthMatrix_ne_zero_at_simpleFold hKfold_symm
    (fun h ↦ by have h0 := congr_fun h 0; simp [φ_fold] at h0) hKfold_ker hKfold_dim
    hF_ne hdot_ne 1 0
  have hdet_val : (extendedArcLengthMatrix K_fold Fbar 1 φ_fold 0).det = 2 := by
    have hM : extendedArcLengthMatrix K_fold Fbar 1 φ_fold 0 =
        Matrix.of fun (i j : Fin 2 ⊕ Unit) ↦ match i, j with
          | Sum.inl 0, Sum.inl 0 => 0 | Sum.inl 0, Sum.inl 1 => 0
          | Sum.inl 1, Sum.inl 0 => 0 | Sum.inl 1, Sum.inl 1 => 1
          | Sum.inl 0, Sum.inr _ => -1 | Sum.inl 1, Sum.inr _ => 0
          | Sum.inr _, Sum.inl 0 => 2 | Sum.inr _, Sum.inl 1 => 0
          | Sum.inr _, Sum.inr _ => 0 := by
      ext (i | _) (j | _)
      · fin_cases i <;> fin_cases j <;> simp [K_fold]
      · fin_cases i <;> simp [Fbar]
      · fin_cases j <;> simp [φ_fold]
      · simp
    let e : Fin 2 ⊕ Unit ≃ Fin 3 :=
      { toFun := fun x ↦ match x with | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inr _ => 2
        invFun := fun i ↦ match i with | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr ()
        left_inv := by rintro (i | _) <;> [fin_cases i; skip] <;> rfl
        right_inv := by intro i; fin_cases i <;> rfl }
    rw [← Matrix.det_reindex_self e (extendedArcLengthMatrix K_fold Fbar 1 φ_fold 0),
      Matrix.det_fin_three]
    simp [hM, e]
  refine ⟨⟨hKfold_symm, hfold_ext.1, hKfold_ker, hKfold_dim, hF_ne, hdot_ne, hdet_val,
      hfold_ext.2⟩, ?_⟩
  have hO : ∀ b, (P b)ᵀ * P b = 1 := fun b ↦ by
    cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [P]
  have hFeq : ∀ b lam u, Fint lam (P b *ᵥ u) = P b *ᵥ Fint lam u := fun b lam u ↦ by
    cases b <;> ext i <;> fin_cases i <;>
      simp [Fint, P, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hPFbar : ∀ b, P b *ᵥ Fbar = Fbar := fun b ↦ by
    cases b <;> ext i <;> fin_cases i <;>
      simp [P, Fbar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hPu0 : ∀ b, P b *ᵥ u₀ = u₀ := fun b ↦ by
    cases b <;> ext i <;> fin_cases i <;>
      simp [P, u₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hres0 : Fint 1 u₀ - scaledExternalForce 1 Fbar = 0 := by
    ext i; fin_cases i <;> simp [Fint, u₀, Fbar]
  have hKbif_det : K_bif.det = 0 := by simp [K_bif]
  have hKbif_ker : K_bif *ᵥ ψ₁ = 0 := by
    ext i; fin_cases i <;> simp [K_bif, ψ₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hsymm_iff := (eigenmodePerturbation_breaks_symmetry_iff P K_bif hPu0 hKbif_ker)
  have hψ_ne : ∃ b, P b *ᵥ ψ₁ ≠ ψ₁ := ⟨false, fun h ↦ by
    have h1 := congr_fun h 1
    simp [P, ψ₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
    norm_num at h1⟩
  refine ⟨hO, hFeq, hPFbar, hPu0, hres0, hKbif_det, hKbif_ker, fun ε ↦ ?_, fun lam hlam s hs ↦ ?_⟩
  · simpa [hψ_ne] using (hsymm_iff ε).1
  · refine ⟨?_, ?_⟩
    · ext i; fin_cases i
      · simp [Fint, Fbar]
      · have hcalc : (1 - lam) * s + s ^ 3 = 0 := by
          calc (1 - lam) * s + s ^ 3 = s * ((1 - lam) + s ^ 2) := by ring
            _ = 0 := by rw [hs]; ring
        simp [Fint, Fbar, hcalc]
    · simp only [V, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hs4 : s ^ 4 = (lam - 1) ^ 2 := by
        calc s ^ 4 = (s ^ 2) ^ 2 := by ring
          _ = (lam - 1) ^ 2 := by rw [hs]
      have hdiff : ((1 / 2 : ℝ) * (1 ^ 2 + (1 - lam) * s ^ 2) + (1 / 4 : ℝ) * s ^ 4) -
          ((1 / 2 : ℝ) * (1 ^ 2 + (1 - lam) * 0 ^ 2) + (1 / 4 : ℝ) * 0 ^ 4) =
          -(1 / 4 : ℝ) * (lam - 1) ^ 2 := by
        rw [hs, hs4]; ring
      have hneg : -(1 / 4 : ℝ) * (lam - 1) ^ 2 < 0 := by nlinarith
      linarith

end SymmetryAndBifurcation

section ProtocolSymmetry

variable {m : Type*}

/-- Coupled symmetry-trapping and convergence theorem: if the base state `(u_n, F̄)` is
`G`-invariant, `Fint` preserves `G`-invariance, and every Newton step `j < k` solves a nonsingular
`G`-equivariant extended arc-length system, then all Newton corrections `δu j` (`j < k`) and all
iterated total states up to `k` stay `G`-invariant, and under exact final residual, step, and
Crisfield constraint the final state satisfies `IsArcLengthNewtonConverged`. -/
theorem isArcLengthNewtonConverged_invariant_step {G : Type*} [Fintype m] [DecidableEq m]
    (P : G → Matrix m m ℝ) (Fint : (m → ℝ) → (m → ℝ)) (K : ℕ → Matrix m m ℝ)
    (Fbar u_n : m → ℝ) (L_n ψ ds : ℝ) (δu : ℕ → m → ℝ) (δL : ℕ → ℝ) (gRes : ℕ → ℝ) (k : ℕ)
    (hO : ∀ g, (P g)ᵀ * P g = 1)
    (hPF : ∀ g, P g *ᵥ Fbar = Fbar)
    (hPu : ∀ g, P g *ᵥ u_n = u_n)
    (hFint : ∀ u, (∀ g, P g *ᵥ u = u) → ∀ g, P g *ᵥ Fint u = Fint u)
    (hdet : ∀ j < k,
      (extendedArcLengthMatrix (K j) Fbar ψ
        (arcLengthIteratedIncrement δu δL j).1
        (arcLengthIteratedIncrement δu δL j).2).det ≠ 0)
    (hPK : ∀ j < k, ∀ g, P g * K j = K j * P g)
    (hsolve : ∀ j < k,
      let acc := arcLengthIteratedIncrement δu δL j
      let tot := arcLengthTotalUpdate u_n L_n acc.1 acc.2
      extendedArcLengthMatrix (K j) Fbar ψ acc.1 acc.2 *ᵥ Sum.elim (δu j) (fun _ ↦ δL j) =
        -Sum.elim (arcLengthResidual Fint Fbar tot.1 tot.2) (fun _ ↦ gRes j))
    (hres : arcLengthResidual Fint Fbar
      (u_n + ∑ j ∈ Finset.range k, δu j) (L_n + ∑ j ∈ Finset.range k, δL j) = 0)
    (hcon : crisfieldConstraint ψ ds
      (∑ j ∈ Finset.range k, δu j) (∑ j ∈ Finset.range k, δL j) = 0)
    (hstep : δu k = 0) {tolR tolU tolG : ℝ}
    (htolR : 0 ≤ tolR) (htolU : 0 ≤ tolU) (htolG : 0 ≤ tolG) :
    (∀ j < k, ∀ g, P g *ᵥ δu j = δu j) ∧
      (∀ j ≤ k, ∀ g,
        P g *ᵥ (arcLengthTotalUpdate u_n L_n
          (arcLengthIteratedIncrement δu δL j).1
          (arcLengthIteratedIncrement δu δL j).2).1 =
        (arcLengthTotalUpdate u_n L_n
          (arcLengthIteratedIncrement δu δL j).1
          (arcLengthIteratedIncrement δu δL j).2).1) ∧
      IsArcLengthNewtonConverged Fint Fbar ψ ds u_n
        (arcLengthTotalUpdate u_n L_n
          (arcLengthIteratedIncrement δu δL k).1
          (arcLengthIteratedIncrement δu δL k).2).1
        L_n
        (arcLengthTotalUpdate u_n L_n
          (arcLengthIteratedIncrement δu δL k).1
          (arcLengthIteratedIncrement δu δL k).2).2
        (δu k) tolR tolU tolG := by
  have hPδ : ∀ j < k, ∀ g, P g *ᵥ δu j = δu j := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj g
      have htot_j := arcLengthIteratedTotal_eq_sum u_n L_n δu δL j
      have hacc_eq : (arcLengthIteratedIncrement δu δL j).1 = ∑ i ∈ Finset.range j, δu i := by
        have hfst := congrArg Prod.fst htot_j
        rw [arcLengthTotalUpdate_fst] at hfst
        exact add_left_cancel hfst
      have hPacc : ∀ g', P g' *ᵥ (arcLengthIteratedIncrement δu δL j).1 =
          (arcLengthIteratedIncrement δu δL j).1 := fun g' ↦ by
        rw [hacc_eq, Matrix.mulVec_sum]
        exact Finset.sum_congr rfl fun i hi ↦
          ih i (Finset.mem_range.mp hi) (lt_trans (Finset.mem_range.mp hi) hj) g'
      have hPtot : ∀ g', P g' *ᵥ (arcLengthTotalUpdate u_n L_n
          (arcLengthIteratedIncrement δu δL j).1
          (arcLengthIteratedIncrement δu δL j).2).1 =
          (arcLengthTotalUpdate u_n L_n
            (arcLengthIteratedIncrement δu δL j).1
            (arcLengthIteratedIncrement δu δL j).2).1 := fun g' ↦ by
        rw [arcLengthTotalUpdate_fst, Matrix.mulVec_add, hPu g', hPacc g']
      exact extendedArcLength_newtonStep_equivariant P (K j) Fint Fbar
        (arcLengthTotalUpdate u_n L_n (arcLengthIteratedIncrement δu δL j).1
          (arcLengthIteratedIncrement δu δL j).2).1
        (arcLengthIteratedIncrement δu δL j).1
        (arcLengthTotalUpdate u_n L_n (arcLengthIteratedIncrement δu δL j).1
          (arcLengthIteratedIncrement δu δL j).2).2
        ψ (arcLengthIteratedIncrement δu δL j).2 (gRes j)
        (hdet j hj) hO (hPK j hj) hPF (hFint _ hPtot) hPacc (hsolve j hj) g
  let δu' : ℕ → m → ℝ := fun i ↦ if i < k then δu i else 0
  have heq_inc : ∀ n ≤ k, arcLengthIteratedIncrement δu' δL n =
      arcLengthIteratedIncrement δu δL n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      have hnk : n < k := hn
      have hite : δu' n = δu n := by simp [δu', hnk]
      simp only [arcLengthIteratedIncrement_succ, ih (Nat.le_of_succ_le hn), hite]
  have hPδ' : ∀ n g, P g *ᵥ δu' n = δu' n := fun n g ↦ by
    dsimp only [δu']
    split_ifs with hn
    · exact hPδ n hn g
    · simp
  refine ⟨hPδ, fun j hj g ↦ ?_,
    isArcLengthNewtonConverged_of_exact_iterated k hres hcon hstep htolR htolU htolG⟩
  simpa only [heq_inc j hj] using
    extendedArcLength_iterates_invariant P u_n L_n δu' δL hPu hPδ' j g

/-- Under the three-stage bifurcation protocol, if `u_elec` is `G`-symmetric and the null
eigenmode `ψ₁` transforms nontrivially under some `g : G`, then `K u_elec` is singular,
`u_pert` breaks `G`-symmetry while preserving linearised tangent equilibrium, and Stage 3 reaches
residual equilibrium at `(u_final, L_final)`. -/
theorem isThreeStageBifurcationProtocol_breaks_symmetry {G : Type*} [Fintype m] [DecidableEq m]
    {Fint : ℝ → (m → ℝ) → (m → ℝ)} {K : (m → ℝ) → Matrix m m ℝ}
    {Fbar_p Fbar_e : m → ℝ} {p0 dPhi0 p_mid dPhi_target p_target ε : ℝ}
    {u_mid : m → ℝ} {L_mid_p : ℝ} {u_elec : m → ℝ} {L_elec : ℝ}
    {ψ₁ u_pert u_final : m → ℝ} {L_final : ℝ}
    (hproto : IsThreeStageBifurcationProtocol Fint K Fbar_p Fbar_e p0 dPhi0 p_mid dPhi_target
      p_target ε u_mid L_mid_p u_elec L_elec ψ₁ u_pert u_final L_final)
    (P : G → Matrix m m ℝ) (hu_elec : ∀ g, P g *ᵥ u_elec = u_elec)
    (hψ_asym : ∃ g, P g *ᵥ ψ₁ ≠ ψ₁) :
    (K u_elec).det = 0 ∧
      K u_elec *ᵥ u_pert = K u_elec *ᵥ u_elec ∧
      (∃ g, P g *ᵥ u_pert ≠ u_pert) ∧
      arcLengthResidual (fun u ↦ Fint dPhi_target u - scaledExternalForce L_elec Fbar_e)
        Fbar_p u_final L_final = 0 := by
  rcases hproto with ⟨_, _, _, _, _, _, hψ_ne, hker, hε, hpert, _, hstage3⟩
  have hdet : (K u_elec).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨ψ₁, hψ_ne, hker⟩
  have hbrk := eigenmodePerturbation_breaks_symmetry_iff P (K u_elec) hu_elec hker ε
  refine ⟨hdet, ?_, ?_, hstage3⟩
  · simpa [hpert] using hbrk.2
  · rw [hpert]; exact hbrk.1.mpr ⟨hε, hψ_asym⟩

/-- Non-vacuity witness instantiating `IsThreeStageBifurcationProtocol`, symmetry breaking via
`isThreeStageBifurcationProtocol_breaks_symmetry`, `IsArcLengthNewtonConverged` on Stage 3, and
strictly lower potential energy on the symmetry-broken post-buckling branch. -/
theorem exists_threeStageBifurcationProtocol_witness :
    ∃ (P : Bool → Matrix (Fin 2) (Fin 2) ℝ) (V : ℝ → (Fin 2 → ℝ) → ℝ)
      (Fint : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)) (K : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (Fbar_p Fbar_e : Fin 2 → ℝ) (p0 dPhi0 p_mid dPhi_target p_target ε : ℝ)
      (u_mid : Fin 2 → ℝ) (L_mid_p : ℝ) (u_elec : Fin 2 → ℝ) (L_elec : ℝ)
      (ψ₁ u_pert u_final : Fin 2 → ℝ) (L_final : ℝ),
      IsThreeStageBifurcationProtocol Fint K Fbar_p Fbar_e p0 dPhi0 p_mid dPhi_target p_target ε
        u_mid L_mid_p u_elec L_elec ψ₁ u_pert u_final L_final ∧
      (K u_elec).det = 0 ∧
      K u_elec *ᵥ u_pert = K u_elec *ᵥ u_elec ∧
      (∃ b, P b *ᵥ u_pert ≠ u_pert) ∧
      IsArcLengthNewtonConverged
        (fun u ↦ Fint dPhi_target u - scaledExternalForce L_elec Fbar_e)
        Fbar_p 1 (3 / 2) u_elec u_final (1 / 2) L_final 0 0 0 0 ∧
      P false *ᵥ u_final ≠ u_final ∧
      V dPhi_target u_final - u_final ⬝ᵥ Fbar_p <
        V dPhi_target ![1, 0] - ![1, 0] ⬝ᵥ Fbar_p := by
  let P : Bool → Matrix (Fin 2) (Fin 2) ℝ := fun b ↦ if b then 1 else Matrix.diagonal ![1, -1]
  let V : ℝ → (Fin 2 → ℝ) → ℝ := fun dPhi u ↦
    1 / 2 * u 0 ^ 2 + 1 / 2 * (3 / 2 - u 0 - dPhi) * u 1 ^ 2 + 1 / 4 * u 1 ^ 4
  let Fint : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun dPhi u ↦
    ![u 0 - 1 / 2 * u 1 ^ 2, (3 / 2 - u 0 - dPhi) * u 1 + u 1 ^ 3]
  let K : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun u ↦
    Matrix.of ![![1, -u 1], ![-u 1, 1 / 2 - u 0 + 3 * u 1 ^ 2]]
  let Fbar_p : Fin 2 → ℝ := ![1, 0]
  let Fbar_e : Fin 2 → ℝ := 0
  let p0 : ℝ := 1
  let dPhi0 : ℝ := 1
  let p_mid : ℝ := 1 / 2
  let dPhi_target : ℝ := 1
  let p_target : ℝ := 1
  let ε : ℝ := 1 / 10
  let u_mid : Fin 2 → ℝ := ![1 / 2, 0]
  let L_mid_p : ℝ := 1 / 2
  let u_elec : Fin 2 → ℝ := ![1 / 2, 0]
  let L_elec : ℝ := 1
  let ψ₁ : Fin 2 → ℝ := ![0, 1]
  let u_pert : Fin 2 → ℝ := ![1 / 2, 1 / 10]
  let u_final : Fin 2 → ℝ := ![3 / 2, 1]
  let L_final : ℝ := 1
  refine ⟨P, V, Fint, K, Fbar_p, Fbar_e, p0, dPhi0, p_mid, dPhi_target, p_target, ε,
    u_mid, L_mid_p, u_elec, L_elec, ψ₁, u_pert, u_final, L_final, ?_⟩
  let p₀ := ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0
  let p₁ := ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1
  have hfd : HasFDerivAt (Fint dPhi_target) (Matrix.toLin' (K u_elec)).toContinuousLinearMap
      u_elec := by
    have h0 : HasFDerivAt (fun u : Fin 2 → ℝ ↦ Fint dPhi_target u 0) p₀ u_elec := by
      have hd := (p₀.hasFDerivAt (x := u_elec)).sub
        (((p₁.hasFDerivAt (x := u_elec)).pow 2).const_mul (1 / 2 : ℝ))
      refine hd.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
      simp [u_elec, p₁]
    have h1 : HasFDerivAt (fun u : Fin 2 → ℝ ↦ Fint dPhi_target u 1)
        ((0 : ℝ) • p₀) u_elec := by
      have hd := (((((hasFDerivAt_const (3 / 2 : ℝ) u_elec).sub p₀.hasFDerivAt).sub
        (hasFDerivAt_const dPhi_target u_elec)).mul p₁.hasFDerivAt).add
        (p₁.hasFDerivAt.pow 3))
      refine hd.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
      simp [u_elec, dPhi_target, p₀, p₁]; norm_num
    have hpi : HasFDerivAt (Fint dPhi_target)
        (ContinuousLinearMap.pi ![p₀, (0 : ℝ) • p₀]) u_elec := by
      refine hasFDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i
      · simpa [Fint] using h0
      · simpa [Fint] using h1
    refine hpi.congr_fderiv ?_
    ext h i
    fin_cases i <;>
      simp [ContinuousLinearMap.pi_apply, K, u_elec, p₀, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
  have hstage0 : arcLengthResidual (Fint 0) Fbar_p (0 : Fin 2 → ℝ) 0 = 0 := by
    ext i; fin_cases i <;> simp [Fint, Fbar_p]
  have hstage1 : arcLengthResidual (Fint 0) Fbar_p u_mid L_mid_p = 0 := by
    ext i; fin_cases i <;> simp [Fint, Fbar_p, u_mid, L_mid_p]
  have hstage2 : arcLengthResidual (fun u ↦ Fint dPhi_target u -
      scaledExternalForce L_mid_p Fbar_p) Fbar_e u_elec L_elec = 0 := by
    rw [scaledExternalForce_def]
    ext i; fin_cases i <;>
      simp [Fint, Fbar_p, Fbar_e, u_elec, dPhi_target, L_mid_p, L_elec]
  have hker : K u_elec *ᵥ ψ₁ = 0 := by
    ext i; fin_cases i <;>
      simp [K, u_elec, ψ₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hpert : u_pert = u_elec + ε • ψ₁ := by
    ext i; fin_cases i <;> norm_num [u_pert, u_elec, ε, ψ₁]
  have hstage3 : arcLengthResidual (fun u ↦ Fint dPhi_target u -
      scaledExternalForce L_elec Fbar_e) Fbar_p u_final L_final = 0 := by
    rw [scaledExternalForce_def]
    ext i; fin_cases i
    · simp [Fint, Fbar_p, Fbar_e, u_final, dPhi_target, L_elec, L_final]; norm_num
    · simp [Fint, Fbar_p, Fbar_e, u_final, dPhi_target, L_elec, L_final]
  have hproto : IsThreeStageBifurcationProtocol Fint K Fbar_p Fbar_e p0 dPhi0 p_mid dPhi_target
      p_target ε u_mid L_mid_p u_elec L_elec ψ₁ u_pert u_final L_final :=
    ⟨hstage0, by norm_num [pressureLoadParam, L_mid_p, p0, p_mid], hstage1,
      by norm_num [voltageLoadParam, L_elec, dPhi0, dPhi_target], hstage2, hfd,
      fun h ↦ by simpa [ψ₁] using congr_fun h 1, hker, by norm_num [ε], hpert,
      by norm_num [pressureLoadParam, L_final, p0, p_target], hstage3⟩
  have hu_elec : ∀ b, P b *ᵥ u_elec = u_elec := fun b ↦ by
    cases b <;> ext i <;> fin_cases i <;>
      simp [P, u_elec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hψ_asym : ∃ b, P b *ᵥ ψ₁ ≠ ψ₁ := ⟨false, fun h ↦ by
    have h1 := congr_fun h 1
    simp [P, ψ₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
    norm_num at h1⟩
  have hbrk := isThreeStageBifurcationProtocol_breaks_symmetry hproto P hu_elec hψ_asym
  have hcon3 : crisfieldConstraint 1 (3 / 2) (u_final - u_elec) (L_final - 1 / 2) = 0 := by
    simp only [crisfieldConstraint_apply, dotProduct, Fin.sum_univ_two, u_final, u_elec, L_final]
    norm_num
  have hconv : IsArcLengthNewtonConverged
      (fun u ↦ Fint dPhi_target u - scaledExternalForce L_elec Fbar_e)
      Fbar_p 1 (3 / 2) u_elec u_final (1 / 2) L_final 0 0 0 0 := by
    rw [isArcLengthNewtonConverged_iff]
    refine ⟨le_rfl, le_rfl, le_rfl, ?_, by simp, ?_⟩
    · rw [hstage3]; simp
    · rw [hcon3]; simp
  have hfinal_asym : P false *ᵥ u_final ≠ u_final := fun h ↦ by
    have h1 := congr_fun h 1
    simp [P, u_final, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
    norm_num at h1
  have henergy : V dPhi_target u_final - u_final ⬝ᵥ Fbar_p <
      V dPhi_target ![1, 0] - ![1, 0] ⬝ᵥ Fbar_p := by
    simp only [V, dPhi_target, u_final, Fbar_p, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  exact ⟨hproto, hbrk.1, hbrk.2.1, hbrk.2.2.1, hconv, hfinal_asym, henergy⟩

end ProtocolSymmetry

end

end Papers.arxiv_2606_30674

end
