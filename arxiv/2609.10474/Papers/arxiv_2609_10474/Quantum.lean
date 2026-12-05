module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "MaxCut for $\mathrm{MTP}_2$
   Covariances", arXiv:2609.10474, https://arxiv.org/abs/2609.10474. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2609_10474.MaxCut

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.QAOA

/-!
# Commuting Pauli-$Y$ Observables, Total Quantum Expectation, and Quantum MaxCut

Formalization of Section 2 (`Commuting Pauli observables`) of Gleb Smirnov,
*MaxCut for $\mathrm{MTP}_2$ Covariances* (`main.tex`,
lines 276–570), including:
1. The quantum law of total expectation for commuting observables under a complete family of
   self-adjoint projections on a general complex inner product space.
2. Simultaneous projective measurement of the commuting multi-qubit Pauli-$Y$ observables
   $Y_0, \dots, Y_{n-1}$ on `QuantumInformation.QubitSpace n` and the Born-rule joint spin
   correlation identity $\mathbb{E}[S_i S_j] = \langle \psi, Y_i Y_j \psi \rangle_{\mathbb{C}}$.
3. Positive log-supermodular states, computational-basis two-qubit face projections, nonnegativity
   of the two-qubit Pauli-$Y$ correlation matrix $L_{ij} = -\langle \psi, Y_i Y_j \psi \rangle$,
   and the weighted quantum MaxCut inequality (both with and without log-supermodularity).

## Main declarations

- **Quantum law of total expectation**:
  - `Papers.arxiv_2609_10474.projProb`, `Papers.arxiv_2609_10474.projProb_def`,
    `Papers.arxiv_2609_10474.projProb_apply`, `Papers.arxiv_2609_10474.condState`,
    `Papers.arxiv_2609_10474.condState_def`, `Papers.arxiv_2609_10474.condState_apply`.
  - `Papers.arxiv_2609_10474.inner_proj_self_eq_norm_sq`,
    `Papers.arxiv_2609_10474.projProb_eq_norm_sq`, `Papers.arxiv_2609_10474.projProb_nonneg`,
    `Papers.arxiv_2609_10474.projProb_pos_iff`, `Papers.arxiv_2609_10474.coe_projProb`,
    `Papers.arxiv_2609_10474.sqrt_projProb_smul_condState`,
    `Papers.arxiv_2609_10474.isNormalizedState_condState`,
    `Papers.arxiv_2609_10474.sum_projProb_eq_one`.
  - `Papers.arxiv_2609_10474.quantum_total_expectation`,
    `Papers.arxiv_2609_10474.quantum_total_expectation_of_isStarProjection`,
    `Papers.arxiv_2609_10474.expectationValue_eq_sum_condState`,
    `Papers.arxiv_2609_10474.expectationValue_eq_sum_univ_condState`.
- **Simultaneous Pauli-$Y$ projective measurement and joint spin correlations**:
  - `Papers.arxiv_2609_10474.pauliYEigenProjSingle`,
    `Papers.arxiv_2609_10474.pauliYEigenProjSingle_def`,
    `Papers.arxiv_2609_10474.pauliYJointProj`, `Papers.arxiv_2609_10474.pauliYJointProj_def`.
  - `Papers.arxiv_2609_10474.isSymmetric_pauliYJointProj`,
    `Papers.arxiv_2609_10474.pauliYJointProj_mul_self`,
    `Papers.arxiv_2609_10474.isStarProjection_pauliYJointProj`,
    `Papers.arxiv_2609_10474.pauliYJointProj_mul_eq_zero_of_ne`,
    `Papers.arxiv_2609_10474.sum_pauliYJointProj_eq_one`,
    `Papers.arxiv_2609_10474.isProjectiveMeasurement_pauliYJointProj`,
    `Papers.arxiv_2609_10474.pauliYOp_mul_pauliYJointProj`,
    `Papers.arxiv_2609_10474.pauliYOp_pauliYJointProj_apply`.
  - `Papers.arxiv_2609_10474.pauliYOutcomeMeasure`,
    `Papers.arxiv_2609_10474.pauliYOutcomeMeasure_def`,
    `Papers.arxiv_2609_10474.isProbabilityMeasure_pauliYOutcomeMeasure`,
    `Papers.arxiv_2609_10474.integral_pauliYOutcomeMeasure`,
    `Papers.arxiv_2609_10474.integral_bitSpin_mul_pauliYOutcomeMeasure`,
    `Papers.arxiv_2609_10474.coe_integral_bitSpin_mul_pauliYOutcomeMeasure`.
- **Positive log-supermodular states, face projections, and quantum MaxCut**:
  - `Papers.arxiv_2609_10474.IsPosLogSupermodular`,
    `Papers.arxiv_2609_10474.isPosLogSupermodular_def`,
    `Papers.arxiv_2609_10474.isPosLogSupermodular_iff`,
    `Papers.arxiv_2609_10474.IsPosLogSupermodular.im_eq_zero`,
    `Papers.arxiv_2609_10474.IsPosLogSupermodular.re_nonneg`,
    `Papers.arxiv_2609_10474.IsPosLogSupermodular.re_mul_le`,
    `Papers.arxiv_2609_10474.IsPosLogSupermodular.ofLp_eq_re`,
    `Papers.arxiv_2609_10474.isPosLogSupermodular_ket`.
  - `Papers.arxiv_2609_10474.pauliYCorrMatrix`, `Papers.arxiv_2609_10474.pauliYCorrMatrix_def`,
    `Papers.arxiv_2609_10474.pauliYCorrMatrix_diag`,
    `Papers.arxiv_2609_10474.pauliYCorrMatrix_of_ne`,
    `Papers.arxiv_2609_10474.coe_pauliYCorrMatrix_of_ne`,
    `Papers.arxiv_2609_10474.isSymm_pauliYCorrMatrix`.
  - `Papers.arxiv_2609_10474.facePoint`, `Papers.arxiv_2609_10474.facePoint_def`,
    `Papers.arxiv_2609_10474.facePoint_apply_left`,
    `Papers.arxiv_2609_10474.facePoint_apply_right`,
    `Papers.arxiv_2609_10474.facePoint_apply_compl`,
    `Papers.arxiv_2609_10474.facePoint_injective`,
    `Papers.arxiv_2609_10474.forall_compl_eq_iff_eq_facePoint`,
    `Papers.arxiv_2609_10474.restrict_compl_eq_iff_eq_facePoint`,
    `Papers.arxiv_2609_10474.facePoint_inf`, `Papers.arxiv_2609_10474.facePoint_sup`.
  - `Papers.arxiv_2609_10474.basisFaceProj`, `Papers.arxiv_2609_10474.basisFaceProj_def`,
    `Papers.arxiv_2609_10474.basisFaceProj_apply`,
    `Papers.arxiv_2609_10474.isSymmetric_basisFaceProj`,
    `Papers.arxiv_2609_10474.basisFaceProj_mul_self`,
    `Papers.arxiv_2609_10474.sum_basisFaceProj_eq_one`,
    `Papers.arxiv_2609_10474.commute_pauliYOp_comp_basisFaceProj`,
    `Papers.arxiv_2609_10474.projProb_basisFaceProj_eq_sum_bool`,
    `Papers.arxiv_2609_10474.projProb_basisFaceProj_eq_sum_four`,
    `Papers.arxiv_2609_10474.condState_basisFaceProj_ofLp_facePoint`,
    `Papers.arxiv_2609_10474.expectationValue_pauliYOp_comp_condState_basisFaceProj`.
  - `Papers.arxiv_2609_10474.pauliYCorrMatrix_nonneg`,
    `Papers.arxiv_2609_10474.sum_pauliYCorrMatrix_le_two_mul_maxCut_sub`,
    `Papers.arxiv_2609_10474.quantum_maxCut_inequality`.

## Source correspondence

- Section 2 (`\label{quantum}`, `main.tex`, lines 323–330):
  positive log-supermodular states (`IsPosLogSupermodular`).
- Lemma 2.1 (`\label{total}`, `main.tex`, lines 333–393):
  conditioned states $\psi_z = P_z \psi / \sqrt{p_z}$ and quantum law of total expectation
  (`projProb`, `condState`, `quantum_total_expectation`,
  `quantum_total_expectation_of_isStarProjection`, `expectationValue_eq_sum_condState`).
- Lemma 2.2 (`\label{joint}`, `main.tex`, lines 395–422):
  simultaneous measurement of commuting Pauli-$Y$ operators and $\mathbb{E}[S_i S_j] =
  \langle \psi, Y_i Y_j \psi \rangle$ (`pauliYJointProj`, `isProjectiveMeasurement_pauliYJointProj`,
  `pauliYOutcomeMeasure`, `isProbabilityMeasure_pauliYOutcomeMeasure`,
  `integral_bitSpin_mul_pauliYOutcomeMeasure`, `coe_integral_bitSpin_mul_pauliYOutcomeMeasure`).
- Theorem 2.3 (`\label{thm:quantum}`, `main.tex`, lines 425–565):
  two-qubit face projections (`facePoint`, `basisFaceProj`,
  `expectationValue_pauliYOp_comp_condState_basisFaceProj`), entrywise nonnegativity $L_{ij} \ge 0$
  (`pauliYCorrMatrix_nonneg`), and weighted quantum MaxCut inequality
  (`quantum_maxCut_inequality`).
- Remark 2.4 (`main.tex`, lines 566–569):
  weighted MaxCut inequality for arbitrary normalized states without log-supermodularity
  (`sum_pauliYCorrMatrix_le_two_mul_maxCut_sub`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2609_10474

/-! ### 1. Quantum Law of Total Expectation -/

section TotalExpectation

variable {H Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Outcome weight $p_z = \mathrm{Re}\langle \psi, P_z \psi \rangle_{\mathbb{C}}$ of a linear
operator family $P : Z \to (H \to_{\mathbb{C}} H)$ in state $\psi \in H$ at outcome $z \in Z$. -/
def projProb (P : Z → (H →ₗ[ℂ] H)) (ψ : H) (z : Z) : ℝ :=
  (⟪ψ, P z ψ⟫_ℂ).re

/-- Function-level formula for `projProb`. -/
theorem projProb_def (P : Z → (H →ₗ[ℂ] H)) (ψ : H) :
    projProb P ψ = fun z ↦ (⟪ψ, P z ψ⟫_ℂ).re :=
  rfl

@[simp, grind =]
theorem projProb_apply (P : Z → (H →ₗ[ℂ] H)) (ψ : H) (z : Z) :
    projProb P ψ z = (⟪ψ, P z ψ⟫_ℂ).re :=
  rfl

/-- Post-measurement state $\psi_z = (\sqrt{p_z})^{-1} P_z \psi \in H$ conditioned on outcome
$z \in Z$ (equal to $0$ when $p_z \le 0$). -/
def condState (P : Z → (H →ₗ[ℂ] H)) (ψ : H) (z : Z) : H :=
  (Real.sqrt (projProb P ψ z))⁻¹ • P z ψ

/-- Function-level formula for `condState`. -/
theorem condState_def (P : Z → (H →ₗ[ℂ] H)) (ψ : H) :
    condState P ψ = fun z ↦ (Real.sqrt (projProb P ψ z))⁻¹ • P z ψ :=
  rfl

@[simp, grind =]
theorem condState_apply (P : Z → (H →ₗ[ℂ] H)) (ψ : H) (z : Z) :
    condState P ψ z = (Real.sqrt (projProb P ψ z))⁻¹ • P z ψ :=
  rfl

/-- For a family of self-adjoint idempotent operators $P_z$, the inner product
$\langle \psi, P_z \psi \rangle_{\mathbb{C}}$ equals $(\|P_z \psi\| : \mathbb{C})^2$. -/
theorem inner_proj_self_eq_norm_sq {P : Z → (H →ₗ[ℂ] H)}
    (hP_symm : ∀ z, (P z).IsSymmetric) (hP_idem : ∀ z, P z * P z = P z) (ψ : H) (z : Z) :
    ⟪ψ, P z ψ⟫_ℂ = (‖P z ψ‖ : ℂ) ^ 2 := by
  calc
    ⟪ψ, P z ψ⟫_ℂ = ⟪ψ, (P z * P z) ψ⟫_ℂ := by rw [hP_idem z]
    _ = ⟪P z ψ, P z ψ⟫_ℂ := ((hP_symm z) ψ (P z ψ)).symm
    _ = (‖P z ψ‖ : ℂ) ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      rfl

/-- For self-adjoint idempotents $P_z$, the outcome probability $p_z$ equals $\|P_z \psi\|^2$. -/
theorem projProb_eq_norm_sq {P : Z → (H →ₗ[ℂ] H)}
    (hP_symm : ∀ z, (P z).IsSymmetric) (hP_idem : ∀ z, P z * P z = P z) (ψ : H) (z : Z) :
    projProb P ψ z = ‖P z ψ‖ ^ 2 := by
  rw [projProb_apply, inner_proj_self_eq_norm_sq hP_symm hP_idem, ← Complex.ofReal_pow,
    Complex.ofReal_re]

/-- For self-adjoint idempotents $P_z$, every outcome weight $p_z$ is nonnegative. -/
theorem projProb_nonneg {P : Z → (H →ₗ[ℂ] H)}
    (hP_symm : ∀ z, (P z).IsSymmetric) (hP_idem : ∀ z, P z * P z = P z) (ψ : H) (z : Z) :
    0 ≤ projProb P ψ z := by
  rw [projProb_eq_norm_sq hP_symm hP_idem]
  exact sq_nonneg _

/-- For self-adjoint idempotents $P_z$, $0 < p_z$ holds if and only if $P_z \psi \ne 0$. -/
theorem projProb_pos_iff {P : Z → (H →ₗ[ℂ] H)}
    (hP_symm : ∀ z, (P z).IsSymmetric) (hP_idem : ∀ z, P z * P z = P z) (ψ : H) (z : Z) :
    0 < projProb P ψ z ↔ P z ψ ≠ 0 := by
  rw [projProb_eq_norm_sq hP_symm hP_idem, sq_pos_iff, norm_ne_zero_iff]

/-- For self-adjoint idempotents $P_z$, $(p_z : \mathbb{C}) = \langle \psi, P_z \psi \rangle$. -/
theorem coe_projProb {P : Z → (H →ₗ[ℂ] H)}
    (hP_symm : ∀ z, (P z).IsSymmetric) (hP_idem : ∀ z, P z * P z = P z) (ψ : H) (z : Z) :
    (projProb P ψ z : ℂ) = ⟪ψ, P z ψ⟫_ℂ := by
  rw [projProb_eq_norm_sq hP_symm hP_idem, inner_proj_self_eq_norm_sq hP_symm hP_idem,
    Complex.ofReal_pow]

/-- Rescaling `condState P ψ z` by $\sqrt{p_z}$ recovers $P_z \psi$ for every outcome $z$ (both
when $p_z > 0$ and when $p_z = 0$). -/
theorem sqrt_projProb_smul_condState {P : Z → (H →ₗ[ℂ] H)}
    (hP_symm : ∀ z, (P z).IsSymmetric) (hP_idem : ∀ z, P z * P z = P z) (ψ : H) (z : Z) :
    (Real.sqrt (projProb P ψ z) : ℂ) • condState P ψ z = P z ψ := by
  by_cases hp : P z ψ = 0
  · simp [condState_apply, hp]
  · have hpos : 0 < projProb P ψ z := (projProb_pos_iff hP_symm hP_idem ψ z).mpr hp
    have hsqrt_ne : Real.sqrt (projProb P ψ z) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    rw [condState_apply, Complex.coe_smul, smul_smul, mul_inv_cancel₀ hsqrt_ne, one_smul]

/-- Whenever $p_z > 0$, the conditioned state $\psi_z = P_z \psi / \sqrt{p_z}$ has unit norm. -/
theorem isNormalizedState_condState {P : Z → (H →ₗ[ℂ] H)}
    (hP_symm : ∀ z, (P z).IsSymmetric) (hP_idem : ∀ z, P z * P z = P z) {ψ : H} {z : Z}
    (hp : 0 < projProb P ψ z) :
    QuantumInformation.IsNormalizedState (condState P ψ z) := by
  have hPz : P z ψ ≠ 0 := (projProb_pos_iff hP_symm hP_idem ψ z).mp hp
  have hsqrt : Real.sqrt (projProb P ψ z) = ‖P z ψ‖ := by
    rw [projProb_eq_norm_sq hP_symm hP_idem, Real.sqrt_sq (norm_nonneg _)]
  rw [condState_apply, hsqrt]
  exact QuantumInformation.isNormalizedState_smul_inv_norm hPz

/-- If $\sum_z P_z = 1$ on a finite outcome type $Z$ and $\psi \in H$ is a normalized state, then
$\sum_z p_z = 1$. -/
theorem sum_projProb_eq_one [Fintype Z] {P : Z → (H →ₗ[ℂ] H)}
    (hP_sum : ∑ z, P z = 1) {ψ : H} (hψ : QuantumInformation.IsNormalizedState ψ) :
    ∑ z, projProb P ψ z = 1 := by
  calc
    ∑ z, projProb P ψ z = (∑ z, ⟪ψ, P z ψ⟫_ℂ).re := by
      simp only [projProb_apply, Complex.re_sum]
    _ = (⟪ψ, (∑ z, P z) ψ⟫_ℂ).re := by
      rw [LinearMap.sum_apply, inner_sum]
    _ = (⟪ψ, ψ⟫_ℂ).re := by
      rw [hP_sum, one_apply_eq_self]
    _ = 1 := by simpa using hψ.re_inner_self_eq_one (𝕜 := ℂ)

private lemma projProb_mul_inner_condState {P : Z → (H →ₗ[ℂ] H)}
    (hP_symm : ∀ z, (P z).IsSymmetric) (hP_idem : ∀ z, P z * P z = P z)
    {A : H →ₗ[ℂ] H} (hcomm : ∀ z, Commute A (P z)) (ψ : H) (z : Z) :
    (projProb P ψ z : ℂ) * ⟪condState P ψ z, A (condState P ψ z)⟫_ℂ = ⟪ψ, P z (A ψ)⟫_ℂ := by
  have hp_nonneg : 0 ≤ projProb P ψ z := projProb_nonneg hP_symm hP_idem ψ z
  have hsq : ((Real.sqrt (projProb P ψ z) : ℂ) * (Real.sqrt (projProb P ψ z) : ℂ)) =
      (projProb P ψ z : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp_nonneg]
  have hAP : A (P z ψ) = P z (A ψ) := DFunLike.congr_fun (hcomm z).eq ψ
  calc
    (projProb P ψ z : ℂ) * ⟪condState P ψ z, A (condState P ψ z)⟫_ℂ
        = ⟪(Real.sqrt (projProb P ψ z) : ℂ) • condState P ψ z,
            A ((Real.sqrt (projProb P ψ z) : ℂ) • condState P ψ z)⟫_ℂ := by
          rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, hsq]
    _ = ⟪P z ψ, A (P z ψ)⟫_ℂ := by
          rw [sqrt_projProb_smul_condState hP_symm hP_idem]
    _ = ⟪ψ, P z (A (P z ψ))⟫_ℂ := (hP_symm z) ψ (A (P z ψ))
    _ = ⟪ψ, (P z * P z) (A ψ)⟫_ℂ := by rw [hAP, mul_apply_eq_comp]
    _ = ⟪ψ, P z (A ψ)⟫_ℂ := by rw [hP_idem z]

/-- **Quantum Law of Total Expectation**: for any finite complete family $(P_z)_{z \in Z}$ of
self-adjoint idempotent operators summing to $1$ and any linear operator $A$ commuting with every
$P_z$, $\langle \psi, A \psi \rangle_{\mathbb{C}} = \sum_{z : p_z > 0} p_z \langle \psi_z, A \psi_z
\rangle_{\mathbb{C}}$. -/
theorem quantum_total_expectation [Fintype Z] {P : Z → (H →ₗ[ℂ] H)}
    (hP_symm : ∀ z, (P z).IsSymmetric) (hP_idem : ∀ z, P z * P z = P z)
    (hP_sum : ∑ z, P z = 1) {A : H →ₗ[ℂ] H} (hcomm : ∀ z, Commute A (P z)) (ψ : H) :
    ⟪ψ, A ψ⟫_ℂ =
      ∑ z ∈ Finset.univ.filter (fun z ↦ 0 < projProb P ψ z),
        (projProb P ψ z : ℂ) * ⟪condState P ψ z, A (condState P ψ z)⟫_ℂ := by
  have huniv :
      ⟪ψ, A ψ⟫_ℂ =
        ∑ z : Z, (projProb P ψ z : ℂ) * ⟪condState P ψ z, A (condState P ψ z)⟫_ℂ := by
    calc
      ⟪ψ, A ψ⟫_ℂ = ⟪ψ, (∑ z : Z, P z) (A ψ)⟫_ℂ := by rw [hP_sum, one_apply_eq_self]
      _ = ∑ z : Z, ⟪ψ, P z (A ψ)⟫_ℂ := by rw [LinearMap.sum_apply, inner_sum]
      _ = ∑ z : Z, (projProb P ψ z : ℂ) * ⟪condState P ψ z, A (condState P ψ z)⟫_ℂ := by
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        exact (projProb_mul_inner_condState hP_symm hP_idem hcomm ψ z).symm
  rw [huniv, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs with hz
  · rfl
  · have hz0 : projProb P ψ z = 0 :=
      le_antisymm (not_lt.mp hz) (projProb_nonneg hP_symm hP_idem ψ z)
    rw [hz0]
    simp

/-- Finite-dimensional `IsStarProjection` specialization of `quantum_total_expectation`. -/
theorem quantum_total_expectation_of_isStarProjection [FiniteDimensional ℂ H] [Fintype Z]
    {P : Z → (H →ₗ[ℂ] H)} (hP : ∀ z, IsStarProjection (P z)) (hP_sum : ∑ z, P z = 1)
    {A : H →ₗ[ℂ] H} (hcomm : ∀ z, Commute A (P z)) (ψ : H) :
    ⟪ψ, A ψ⟫_ℂ =
      ∑ z ∈ Finset.univ.filter (fun z ↦ 0 < projProb P ψ z),
        (projProb P ψ z : ℂ) * ⟪condState P ψ z, A (condState P ψ z)⟫_ℂ :=
  quantum_total_expectation
    (fun z ↦
      (LinearMap.isStarProjection_iff_isSymmetricProjection.mp (hP z)).isPositive.isSymmetric)
    (fun z ↦ (hP z).isIdempotentElem.eq) hP_sum hcomm ψ

/-- Real `expectationValue` form of the quantum law of total expectation over outcomes with
$p_z > 0$. -/
theorem expectationValue_eq_sum_condState [Fintype Z] {P : Z → (H →ₗ[ℂ] H)}
    (hP_symm : ∀ z, (P z).IsSymmetric) (hP_idem : ∀ z, P z * P z = P z)
    (hP_sum : ∑ z, P z = 1) {A : H →ₗ[ℂ] H} (hcomm : ∀ z, Commute A (P z)) (ψ : H) :
    QuantumInformation.expectationValue A ψ =
      ∑ z ∈ Finset.univ.filter (fun z ↦ 0 < projProb P ψ z),
        projProb P ψ z * QuantumInformation.expectationValue A (condState P ψ z) := by
  rw [QuantumInformation.expectationValue_apply,
    quantum_total_expectation hP_symm hP_idem hP_sum hcomm ψ, Complex.re_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    QuantumInformation.expectationValue_apply]

/-- Unfiltered real `expectationValue` form of the quantum law of total expectation over all
outcomes $z \in Z$. -/
theorem expectationValue_eq_sum_univ_condState [Fintype Z] {P : Z → (H →ₗ[ℂ] H)}
    (hP_symm : ∀ z, (P z).IsSymmetric) (hP_idem : ∀ z, P z * P z = P z)
    (hP_sum : ∑ z, P z = 1) {A : H →ₗ[ℂ] H} (hcomm : ∀ z, Commute A (P z)) (ψ : H) :
    QuantumInformation.expectationValue A ψ =
      ∑ z : Z, projProb P ψ z * QuantumInformation.expectationValue A (condState P ψ z) := by
  rw [expectationValue_eq_sum_condState hP_symm hP_idem hP_sum hcomm ψ, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs with hz
  · rfl
  · have hz0 : projProb P ψ z = 0 :=
      le_antisymm (not_lt.mp hz) (projProb_nonneg hP_symm hP_idem ψ z)
    rw [hz0]
    simp

end TotalExpectation

/-! ### 2. Simultaneous Measurement of Commuting Pauli-$Y$ Observables -/

section SimultaneousPauliY

private lemma isSymmetric_mul_of_commute {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A B : H →ₗ[ℂ] H} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hcomm : Commute A B) :
    (A * B).IsSymmetric := by
  intro ψ φ
  calc
    ⟪(A * B) ψ, φ⟫_ℂ = ⟪B ψ, A φ⟫_ℂ := hA (B ψ) φ
    _ = ⟪ψ, B (A φ)⟫_ℂ := hB ψ (A φ)
    _ = ⟪ψ, (B * A) φ⟫_ℂ := rfl
    _ = ⟪ψ, (A * B) φ⟫_ℂ := by rw [hcomm.eq]

private lemma commute_pauliYOp {n : ℕ} (i j : Fin n) :
    Commute (QuantumInformation.pauliYOp i) (QuantumInformation.pauliYOp j) :=
  (QuantumInformation.commutatorOp_eq_zero_iff_commute _ _).mp
    (QuantumInformation.commutatorOp_pauliYOp i j)

private lemma isSymmetric_pauliYOp_comp {n : ℕ} (i j : Fin n) :
    (QuantumInformation.pauliYOp i ∘ₗ QuantumInformation.pauliYOp j).IsSymmetric :=
  isSymmetric_mul_of_commute (QuantumInformation.isSymmetric_pauliYOp i)
    (QuantumInformation.isSymmetric_pauliYOp j) (commute_pauliYOp i j)

/-- Single-qubit spectral projector $\Pi_{Y, k}^{(b)} = \frac{1}{2}(I + s(b)\,Y_k)$ onto the
$\mathrm{bitSpin}(b)$-eigenspace of `pauliYOp k` on `QubitSpace n`. -/
def pauliYEigenProjSingle {n : ℕ} (k : Fin n) (b : Bool) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n :=
  ((2 : ℂ)⁻¹) • (1 + (QuantumInformation.bitSpin b : ℂ) • QuantumInformation.pauliYOp k)

/-- Explicit operator formula for `pauliYEigenProjSingle`. -/
theorem pauliYEigenProjSingle_def {n : ℕ} (k : Fin n) (b : Bool) :
    pauliYEigenProjSingle k b =
      ((2 : ℂ)⁻¹) • (1 + (QuantumInformation.bitSpin b : ℂ) • QuantumInformation.pauliYOp k) :=
  rfl

private lemma isSymmetric_pauliYEigenProjSingle {n : ℕ} (k : Fin n) (b : Bool) :
    (pauliYEigenProjSingle k b).IsSymmetric := by
  rw [pauliYEigenProjSingle_def]
  have hhalf : starRingEnd ℂ (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [map_inv₀, map_ofNat]
  exact (LinearMap.IsSymmetric.id.add
    ((QuantumInformation.isSymmetric_pauliYOp k).smul (Complex.conj_ofReal _))).smul hhalf

private lemma pauliYOp_mul_pauliYEigenProjSingle {n : ℕ} (k : Fin n) (b : Bool) :
    QuantumInformation.pauliYOp k * pauliYEigenProjSingle k b =
      (QuantumInformation.bitSpin b : ℂ) • pauliYEigenProjSingle k b := by
  ext ψ x
  cases b with
  | false =>
    cases hx : x k <;>
      simp only [pauliYEigenProjSingle_def, mul_apply_eq_comp, LinearMap.smul_apply,
        LinearMap.add_apply, one_apply_eq_self, QuantumInformation.pauliYOp_apply,
        QuantumInformation.bitFlip_same, QuantumInformation.bitFlip_bitFlip, hx, Bool.not_false,
        Bool.not_true, QuantumInformation.bitSpin_false, QuantumInformation.bitSpin_true,
        Complex.ofReal_one, Complex.ofReal_neg, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      linear_combination (-(2 : ℂ)⁻¹ * ψ.ofLp x) * Complex.I_sq
  | true =>
    cases hx : x k <;>
      simp only [pauliYEigenProjSingle_def, mul_apply_eq_comp, LinearMap.smul_apply,
        LinearMap.add_apply, one_apply_eq_self, QuantumInformation.pauliYOp_apply,
        QuantumInformation.bitFlip_same, QuantumInformation.bitFlip_bitFlip, hx, Bool.not_false,
        Bool.not_true, QuantumInformation.bitSpin_false, QuantumInformation.bitSpin_true,
        Complex.ofReal_one, Complex.ofReal_neg, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      linear_combination ((2 : ℂ)⁻¹ * ψ.ofLp x) * Complex.I_sq

private lemma pauliYEigenProjSingle_mul_pauliYEigenProjSingle {n : ℕ} (k : Fin n) (b₁ b₂ : Bool) :
    pauliYEigenProjSingle k b₁ * pauliYEigenProjSingle k b₂ =
      ((2 : ℂ)⁻¹ * (1 + (QuantumInformation.bitSpin b₁ : ℂ) *
        (QuantumInformation.bitSpin b₂ : ℂ))) • pauliYEigenProjSingle k b₂ := by
  conv_lhs => rw [pauliYEigenProjSingle_def]
  rw [smul_mul_assoc, add_mul, one_mul, smul_mul_assoc, pauliYOp_mul_pauliYEigenProjSingle,
    smul_smul]
  have h1 :
      pauliYEigenProjSingle k b₂ +
        ((QuantumInformation.bitSpin b₁ : ℂ) * (QuantumInformation.bitSpin b₂ : ℂ)) •
          pauliYEigenProjSingle k b₂ =
        (1 + (QuantumInformation.bitSpin b₁ : ℂ) * (QuantumInformation.bitSpin b₂ : ℂ)) •
          pauliYEigenProjSingle k b₂ := by
    rw [add_smul, one_smul]
  rw [h1, smul_smul]

private lemma pauliYEigenProjSingle_mul_self {n : ℕ} (k : Fin n) (b : Bool) :
    pauliYEigenProjSingle k b * pauliYEigenProjSingle k b = pauliYEigenProjSingle k b := by
  rw [pauliYEigenProjSingle_mul_pauliYEigenProjSingle]
  cases b <;> norm_num

private lemma pauliYEigenProjSingle_mul_of_ne {n : ℕ} (k : Fin n) {b₁ b₂ : Bool} (hb : b₁ ≠ b₂) :
    pauliYEigenProjSingle k b₁ * pauliYEigenProjSingle k b₂ = 0 := by
  rw [pauliYEigenProjSingle_mul_pauliYEigenProjSingle]
  cases b₁ <;> cases b₂
  · exact absurd rfl hb
  · simp
  · simp
  · exact absurd rfl hb

private lemma pauliYEigenProjSingle_add_not {n : ℕ} (k : Fin n) (b : Bool) :
    pauliYEigenProjSingle k b + pauliYEigenProjSingle k (!b) = 1 := by
  rw [pauliYEigenProjSingle_def, pauliYEigenProjSingle_def, ← smul_add]
  have hcancel :
      (1 + (QuantumInformation.bitSpin b : ℂ) • QuantumInformation.pauliYOp k) +
        (1 + (QuantumInformation.bitSpin (!b) : ℂ) • QuantumInformation.pauliYOp k) =
          (2 : ℂ) •
            (1 : QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n) := by
    rw [QuantumInformation.bitSpin_not, Complex.ofReal_neg, neg_smul, two_smul]
    abel
  rw [hcancel, smul_smul]
  norm_num

private lemma commute_pauliYOp_pauliYEigenProjSingle {n : ℕ} (i k : Fin n) (b : Bool) :
    Commute (QuantumInformation.pauliYOp i) (pauliYEigenProjSingle k b) := by
  rw [pauliYEigenProjSingle_def]
  exact (Commute.one_right _ |>.add_right ((commute_pauliYOp i k).smul_right _)).smul_right _

private lemma commute_pauliYEigenProjSingle {n : ℕ} (i j : Fin n) (b₁ b₂ : Bool) :
    Commute (pauliYEigenProjSingle i b₁) (pauliYEigenProjSingle j b₂) := by
  conv_lhs => rw [pauliYEigenProjSingle_def]
  exact (Commute.one_left _ |>.add_left
    ((commute_pauliYOp_pauliYEigenProjSingle i j b₂).smul_left _)).smul_left _

private def pauliYListProj {n : ℕ} (l : List (Fin n)) (s : Fin n → Bool) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n :=
  (l.map (fun k ↦ pauliYEigenProjSingle k (s k))).prod

private lemma pauliYListProj_nil {n : ℕ} (s : Fin n → Bool) :
    pauliYListProj [] s = 1 :=
  rfl

private lemma pauliYListProj_cons {n : ℕ} (k : Fin n) (l : List (Fin n)) (s : Fin n → Bool) :
    pauliYListProj (k :: l) s = pauliYEigenProjSingle k (s k) * pauliYListProj l s :=
  rfl

private lemma commute_pauliYEigenProjSingle_pauliYListProj {n : ℕ} (i : Fin n) (b : Bool)
    (l : List (Fin n)) (s : Fin n → Bool) :
    Commute (pauliYEigenProjSingle i b) (pauliYListProj l s) := by
  refine Commute.list_prod_right _ _ fun P hP ↦ ?_
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hP
  exact commute_pauliYEigenProjSingle i k b (s k)

private lemma isSymmetric_pauliYListProj {n : ℕ} (l : List (Fin n)) (s : Fin n → Bool) :
    (pauliYListProj l s).IsSymmetric := by
  induction l with
  | nil => exact LinearMap.IsSymmetric.id
  | cons k l ih =>
    rw [pauliYListProj_cons]
    exact isSymmetric_mul_of_commute (isSymmetric_pauliYEigenProjSingle k (s k)) ih
      (commute_pauliYEigenProjSingle_pauliYListProj k (s k) l s)

private lemma pauliYListProj_mul_self {n : ℕ} (l : List (Fin n)) (s : Fin n → Bool) :
    pauliYListProj l s * pauliYListProj l s = pauliYListProj l s := by
  induction l with
  | nil => exact mul_one 1
  | cons k l ih =>
    rw [pauliYListProj_cons]
    calc
      (pauliYEigenProjSingle k (s k) * pauliYListProj l s) *
          (pauliYEigenProjSingle k (s k) * pauliYListProj l s)
          = pauliYEigenProjSingle k (s k) *
              (pauliYListProj l s * pauliYEigenProjSingle k (s k)) * pauliYListProj l s := by
            simp only [mul_assoc]
      _ = pauliYEigenProjSingle k (s k) *
            (pauliYEigenProjSingle k (s k) * pauliYListProj l s) * pauliYListProj l s := by
          rw [(commute_pauliYEigenProjSingle_pauliYListProj k (s k) l s).symm.eq]
      _ = (pauliYEigenProjSingle k (s k) * pauliYEigenProjSingle k (s k)) *
            (pauliYListProj l s * pauliYListProj l s) := by
          simp only [mul_assoc]
      _ = pauliYEigenProjSingle k (s k) * pauliYListProj l s := by
          rw [pauliYEigenProjSingle_mul_self, ih]

private lemma pauliYListProj_mul_eq_zero_of_mem {n : ℕ} {l : List (Fin n)} {i : Fin n}
    (hi : i ∈ l) {s₁ s₂ : Fin n → Bool} (hsi : s₁ i ≠ s₂ i) :
    pauliYListProj l s₁ * pauliYListProj l s₂ = 0 := by
  induction l with
  | nil => cases hi
  | cons k l ih =>
    rw [pauliYListProj_cons, pauliYListProj_cons]
    have hswap :
        (pauliYEigenProjSingle k (s₁ k) * pauliYListProj l s₁) *
          (pauliYEigenProjSingle k (s₂ k) * pauliYListProj l s₂) =
            (pauliYEigenProjSingle k (s₁ k) * pauliYEigenProjSingle k (s₂ k)) *
              (pauliYListProj l s₁ * pauliYListProj l s₂) := by
      calc
        (pauliYEigenProjSingle k (s₁ k) * pauliYListProj l s₁) *
            (pauliYEigenProjSingle k (s₂ k) * pauliYListProj l s₂)
            = pauliYEigenProjSingle k (s₁ k) *
                (pauliYListProj l s₁ * pauliYEigenProjSingle k (s₂ k)) * pauliYListProj l s₂ := by
              simp only [mul_assoc]
        _ = pauliYEigenProjSingle k (s₁ k) *
              (pauliYEigenProjSingle k (s₂ k) * pauliYListProj l s₁) * pauliYListProj l s₂ := by
            rw [(commute_pauliYEigenProjSingle_pauliYListProj k (s₂ k) l s₁).symm.eq]
        _ = (pauliYEigenProjSingle k (s₁ k) * pauliYEigenProjSingle k (s₂ k)) *
              (pauliYListProj l s₁ * pauliYListProj l s₂) := by
            simp only [mul_assoc]
    rw [hswap]
    rcases List.mem_cons.mp hi with rfl | hil
    · rw [pauliYEigenProjSingle_mul_of_ne i hsi, zero_mul]
    · rw [ih hil, mul_zero]

private lemma pauliYOp_mul_pauliYListProj {n : ℕ} {l : List (Fin n)} {i : Fin n} (hi : i ∈ l)
    (s : Fin n → Bool) :
    QuantumInformation.pauliYOp i * pauliYListProj l s =
      (QuantumInformation.bitSpin (s i) : ℂ) • pauliYListProj l s := by
  induction l with
  | nil => cases hi
  | cons k l ih =>
    rw [pauliYListProj_cons]
    rcases List.mem_cons.mp hi with rfl | hil
    · rw [← mul_assoc, pauliYOp_mul_pauliYEigenProjSingle, smul_mul_assoc]
    · calc
        QuantumInformation.pauliYOp i * (pauliYEigenProjSingle k (s k) * pauliYListProj l s)
            = (QuantumInformation.pauliYOp i * pauliYEigenProjSingle k (s k)) *
                pauliYListProj l s := (mul_assoc _ _ _).symm
        _ = (pauliYEigenProjSingle k (s k) * QuantumInformation.pauliYOp i) *
              pauliYListProj l s := by
            rw [(commute_pauliYOp_pauliYEigenProjSingle i k (s k)).eq]
        _ = pauliYEigenProjSingle k (s k) *
              (QuantumInformation.pauliYOp i * pauliYListProj l s) := mul_assoc _ _ _
        _ = (QuantumInformation.bitSpin (s i) : ℂ) •
              (pauliYEigenProjSingle k (s k) * pauliYListProj l s) := by
            rw [ih hil, mul_smul_comm]

private lemma pauliYListProj_bitFlip_of_notMem {n : ℕ} {l : List (Fin n)} {k : Fin n}
    (hk : k ∉ l) (s : Fin n → Bool) :
    pauliYListProj l (QuantumInformation.bitFlip k s) = pauliYListProj l s := by
  unfold pauliYListProj
  congr 1
  refine List.map_congr_left fun j hj ↦ ?_
  have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
  rw [QuantumInformation.bitFlip_ne s hjk]

private lemma two_pow_smul_sum_pauliYListProj {n : ℕ} {l : List (Fin n)} (hl : l.Nodup) :
    (2 : ℂ) ^ l.length • (∑ s : Fin n → Bool, pauliYListProj l s) =
      (2 : ℂ) ^ n •
        (1 : QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n) := by
  induction l with
  | nil =>
    simp only [List.length_nil, pow_zero, one_smul, pauliYListProj_nil, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    rw [← Nat.cast_smul_eq_nsmul ℂ]
    push_cast
    rfl
  | cons k l ih =>
    obtain ⟨hk, hl'⟩ := List.nodup_cons.mp hl
    have htwo :
        (2 : ℂ) • (∑ s : Fin n → Bool, pauliYListProj (k :: l) s) =
          ∑ s : Fin n → Bool, pauliYListProj l s := by
      have hflip :
          (∑ s : Fin n → Bool, pauliYListProj (k :: l) s) =
            ∑ s : Fin n → Bool, pauliYListProj (k :: l) (QuantumInformation.bitFlip k s) := by
        simpa only [QuantumInformation.bitFlipEquiv_apply] using
          (Equiv.sum_comp (QuantumInformation.bitFlipEquiv k)
            (fun s ↦ pauliYListProj (k :: l) s)).symm
      calc
        (2 : ℂ) • (∑ s : Fin n → Bool, pauliYListProj (k :: l) s)
            = (∑ s : Fin n → Bool, pauliYListProj (k :: l) s) +
                ∑ s : Fin n → Bool, pauliYListProj (k :: l) (QuantumInformation.bitFlip k s) := by
              rw [two_smul]
              exact congrArg (_ + ·) hflip
        _ = ∑ s : Fin n → Bool,
              (pauliYListProj (k :: l) s +
                pauliYListProj (k :: l) (QuantumInformation.bitFlip k s)) :=
              Finset.sum_add_distrib.symm
        _ = ∑ s : Fin n → Bool, pauliYListProj l s := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [pauliYListProj_cons, pauliYListProj_cons, QuantumInformation.bitFlip_same,
                pauliYListProj_bitFlip_of_notMem hk, ← add_mul, pauliYEigenProjSingle_add_not,
                one_mul]
    calc
      (2 : ℂ) ^ (k :: l).length • (∑ s : Fin n → Bool, pauliYListProj (k :: l) s)
          = (2 : ℂ) ^ l.length • ((2 : ℂ) • ∑ s : Fin n → Bool, pauliYListProj (k :: l) s) := by
            rw [List.length_cons, pow_succ, mul_smul]
      _ = (2 : ℂ) ^ l.length • (∑ s : Fin n → Bool, pauliYListProj l s) := by rw [htwo]
      _ = (2 : ℂ) ^ n • 1 := ih hl'

/-- Simultaneous joint spectral projector $\Pi_Y(s) = \prod_{k=0}^{n-1} \Pi_{Y, k}^{(s_k)}$ for
measuring the commuting Pauli-$Y$ observables with outcome $s \in \mathrm{Bool}^n$. -/
def pauliYJointProj {n : ℕ} (s : Fin n → Bool) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n :=
  ((List.finRange n).map (fun k ↦ pauliYEigenProjSingle k (s k))).prod

/-- Explicit product formula for `pauliYJointProj`. -/
theorem pauliYJointProj_def {n : ℕ} (s : Fin n → Bool) :
    pauliYJointProj s = ((List.finRange n).map (fun k ↦ pauliYEigenProjSingle k (s k))).prod :=
  rfl

/-- Every simultaneous Pauli-$Y$ spectral projector `pauliYJointProj s` is symmetric. -/
theorem isSymmetric_pauliYJointProj {n : ℕ} (s : Fin n → Bool) :
    (pauliYJointProj s).IsSymmetric :=
  isSymmetric_pauliYListProj (List.finRange n) s

/-- Every simultaneous Pauli-$Y$ spectral projector `pauliYJointProj s` is idempotent. -/
theorem pauliYJointProj_mul_self {n : ℕ} (s : Fin n → Bool) :
    pauliYJointProj s * pauliYJointProj s = pauliYJointProj s :=
  pauliYListProj_mul_self (List.finRange n) s

/-- Every simultaneous Pauli-$Y$ spectral projector `pauliYJointProj s` is a self-adjoint
projection (`IsStarProjection`). -/
theorem isStarProjection_pauliYJointProj {n : ℕ} (s : Fin n → Bool) :
    IsStarProjection (pauliYJointProj s) :=
  LinearMap.isStarProjection_iff_isSymmetricProjection.mpr
    ⟨pauliYJointProj_mul_self s, isSymmetric_pauliYJointProj s⟩

/-- Distinct joint Pauli-$Y$ outcome bitstrings $s_1 \ne s_2$ have orthogonal projectors. -/
theorem pauliYJointProj_mul_eq_zero_of_ne {n : ℕ} {s₁ s₂ : Fin n → Bool} (hs : s₁ ≠ s₂) :
    pauliYJointProj s₁ * pauliYJointProj s₂ = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hs
  exact pauliYListProj_mul_eq_zero_of_mem (List.mem_finRange i) hi

/-- The simultaneous Pauli-$Y$ projectors resolve the identity:
$\sum_{s \in \mathrm{Bool}^n} \Pi_Y(s) = 1$. -/
theorem sum_pauliYJointProj_eq_one {n : ℕ} :
    (∑ s : Fin n → Bool, pauliYJointProj s) = 1 := by
  have h := two_pow_smul_sum_pauliYListProj (List.nodup_finRange n)
  rw [List.length_finRange] at h
  change (2 : ℂ) ^ n • (∑ s : Fin n → Bool, pauliYJointProj s) = (2 : ℂ) ^ n • 1 at h
  have hne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hinv := congrArg (((2 : ℂ) ^ n)⁻¹ • ·) h
  simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul] using hinv

/-- The family `pauliYJointProj` bundled via `Finsupp.equivFunOnFinite.symm` forms a valid
projective measurement on `QubitSpace n`. -/
theorem isProjectiveMeasurement_pauliYJointProj {n : ℕ} :
    QuantumInformation.IsProjectiveMeasurement
      (Finsupp.equivFunOnFinite.symm (pauliYJointProj (n := n))) := by
  rw [QuantumInformation.isProjectiveMeasurement_iff]
  refine ⟨fun s ↦ ?_, fun s₁ s₂ hs ↦ ?_, ?_⟩
  · simpa using isStarProjection_pauliYJointProj s
  · simpa using pauliYJointProj_mul_eq_zero_of_ne hs
  · rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simpa using sum_pauliYJointProj_eq_one

/-- Operator eigenvalue equation $Y_i\,\Pi_Y(s) = \mathrm{bitSpin}(s_i)\,\Pi_Y(s)$. -/
theorem pauliYOp_mul_pauliYJointProj {n : ℕ} (i : Fin n) (s : Fin n → Bool) :
    QuantumInformation.pauliYOp i * pauliYJointProj s =
      (QuantumInformation.bitSpin (s i) : ℂ) • pauliYJointProj s :=
  pauliYOp_mul_pauliYListProj (List.mem_finRange i) s

/-- Vector eigenvalue equation $Y_i(\Pi_Y(s)\psi) = \mathrm{bitSpin}(s_i)\,\Pi_Y(s)\psi$. -/
theorem pauliYOp_pauliYJointProj_apply {n : ℕ} (i : Fin n) (s : Fin n → Bool)
    (ψ : QuantumInformation.QubitSpace n) :
    QuantumInformation.pauliYOp i (pauliYJointProj s ψ) =
      (QuantumInformation.bitSpin (s i) : ℂ) • pauliYJointProj s ψ :=
  DFunLike.congr_fun (pauliYOp_mul_pauliYJointProj i s) ψ

/-- Born-rule outcome measure on $\mathrm{Fin}\,n \to \mathrm{Bool}$ induced by simultaneously
measuring $Y_0, \dots, Y_{n-1}$ in state $\psi \in \mathrm{QubitSpace}(n)$. -/
def pauliYOutcomeMeasure {n : ℕ} (ψ : QuantumInformation.QubitSpace n) :
    MeasureTheory.Measure (Fin n → Bool) :=
  ∑ s : Fin n → Bool,
    ENNReal.ofReal (projProb pauliYJointProj ψ s) • MeasureTheory.Measure.dirac s

/-- Explicit finite Dirac-sum formula for `pauliYOutcomeMeasure`. -/
theorem pauliYOutcomeMeasure_def {n : ℕ} (ψ : QuantumInformation.QubitSpace n) :
    pauliYOutcomeMeasure ψ =
      ∑ s : Fin n → Bool,
        ENNReal.ofReal (projProb pauliYJointProj ψ s) • MeasureTheory.Measure.dirac s :=
  rfl

private lemma sum_smul_dirac_univ {α : Type*} [MeasurableSpace α] (S : Finset α)
    (c : α → ENNReal) :
    (∑ a ∈ S, c a • MeasureTheory.Measure.dirac a) Set.univ = ∑ a ∈ S, c a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert b S hb ih =>
    simp [Finset.sum_insert hb, MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ, ih]

/-- For a normalized state $\psi \in \mathrm{QubitSpace}(n)$, `pauliYOutcomeMeasure ψ` is a
probability measure. -/
theorem isProbabilityMeasure_pauliYOutcomeMeasure {n : ℕ} {ψ : QuantumInformation.QubitSpace n}
    (hψ : QuantumInformation.IsNormalizedState ψ) :
    MeasureTheory.IsProbabilityMeasure (pauliYOutcomeMeasure ψ) := by
  refine ⟨?_⟩
  rw [pauliYOutcomeMeasure_def, sum_smul_dirac_univ]
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦
    projProb_nonneg isSymmetric_pauliYJointProj pauliYJointProj_mul_self ψ s]
  rw [sum_projProb_eq_one sum_pauliYJointProj_eq_one hψ, ENNReal.ofReal_one]

private lemma isFiniteMeasure_sum_smul_dirac {α : Type*} [MeasurableSpace α]
    (S : Finset α) {c : α → ENNReal} (hc : ∀ a ∈ S, c a ≠ ⊤) :
    MeasureTheory.IsFiniteMeasure (∑ a ∈ S, c a • MeasureTheory.Measure.dirac a) := by
  refine ⟨?_⟩
  rw [sum_smul_dirac_univ]
  exact ENNReal.sum_lt_top.mpr fun a ha ↦ (hc a ha).lt_top

private lemma integral_sum_smul_dirac {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (S : Finset α) {c : α → ENNReal} (hc : ∀ a ∈ S, c a ≠ ⊤)
    (f : α → ℝ) :
    (∫ a, f a ∂∑ x ∈ S, c x • MeasureTheory.Measure.dirac x) =
      ∑ a ∈ S, (c a).toReal * f a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert b S hb ih =>
    have hcb : c b ≠ ⊤ := hc b (Finset.mem_insert_self b S)
    have hcS : ∀ a ∈ S, c a ≠ ⊤ := fun a ha ↦ hc a (Finset.mem_insert_of_mem ha)
    have hfin1 : MeasureTheory.IsFiniteMeasure (c b • MeasureTheory.Measure.dirac b) := by
      refine ⟨?_⟩
      simp [MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ, hcb.lt_top]
    have hfin2 : MeasureTheory.IsFiniteMeasure
        (∑ x ∈ S, c x • MeasureTheory.Measure.dirac x) :=
      isFiniteMeasure_sum_smul_dirac S hcS
    rw [Finset.sum_insert hb, Finset.sum_insert hb,
      MeasureTheory.integral_add_measure MeasureTheory.Integrable.of_finite
        MeasureTheory.Integrable.of_finite,
      MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac, smul_eq_mul, ih hcS]

/-- Integration against `pauliYOutcomeMeasure ψ` evaluates to the Born-weighted finite sum over
all outcomes $s \in \mathrm{Bool}^n$. -/
theorem integral_pauliYOutcomeMeasure {n : ℕ} (ψ : QuantumInformation.QubitSpace n)
    (f : (Fin n → Bool) → ℝ) :
    ∫ s, f s ∂pauliYOutcomeMeasure ψ =
      ∑ s : Fin n → Bool, projProb pauliYJointProj ψ s * f s := by
  rw [pauliYOutcomeMeasure_def,
    integral_sum_smul_dirac Finset.univ (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [ENNReal.toReal_ofReal
    (projProb_nonneg isSymmetric_pauliYJointProj pauliYJointProj_mul_self ψ s)]

/-- Complex joint Pauli-$Y$ spin correlation identity: under simultaneous measurement of
$Y_0, \dots, Y_{n-1}$, $(\mathbb{E}[S_i S_j] : \mathbb{C}) = \langle \psi, Y_i Y_j \psi
\rangle_{\mathbb{C}}$. -/
theorem coe_integral_bitSpin_mul_pauliYOutcomeMeasure {n : ℕ}
    (ψ : QuantumInformation.QubitSpace n) (i j : Fin n) :
    ((∫ s, QuantumInformation.bitSpin (s i) * QuantumInformation.bitSpin (s j)
        ∂pauliYOutcomeMeasure ψ : ℝ) : ℂ) =
      ⟪ψ, QuantumInformation.pauliYOp i (QuantumInformation.pauliYOp j ψ)⟫_ℂ := by
  rw [integral_pauliYOutcomeMeasure, Complex.ofReal_sum]
  calc
    (∑ s : Fin n → Bool,
        ((projProb pauliYJointProj ψ s *
          (QuantumInformation.bitSpin (s i) * QuantumInformation.bitSpin (s j)) : ℝ) : ℂ))
        = ∑ s : Fin n → Bool,
            ⟪ψ, ((QuantumInformation.bitSpin (s i) * QuantumInformation.bitSpin (s j) : ℝ) : ℂ) •
              pauliYJointProj s ψ⟫_ℂ := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [inner_smul_right,
            ← coe_projProb isSymmetric_pauliYJointProj pauliYJointProj_mul_self ψ s]
          push_cast
          ring
    _ = ∑ s : Fin n → Bool,
          ⟪ψ, QuantumInformation.pauliYOp i
            (QuantumInformation.pauliYOp j (pauliYJointProj s ψ))⟫_ℂ := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [pauliYOp_pauliYJointProj_apply, map_smul, pauliYOp_pauliYJointProj_apply, smul_smul,
            Complex.ofReal_mul, mul_comm (QuantumInformation.bitSpin (s j) : ℂ)]
    _ = ⟪ψ, QuantumInformation.pauliYOp i
          (QuantumInformation.pauliYOp j ((∑ s : Fin n → Bool, pauliYJointProj s) ψ))⟫_ℂ := by
          rw [LinearMap.sum_apply, map_sum, map_sum, inner_sum]
    _ = ⟪ψ, QuantumInformation.pauliYOp i (QuantumInformation.pauliYOp j ψ)⟫_ℂ := by
          rw [sum_pauliYJointProj_eq_one, one_apply_eq_self]

/-- Real joint Pauli-$Y$ spin correlation identity: under simultaneous measurement of
$Y_0, \dots, Y_{n-1}$, $\mathbb{E}[S_i S_j] = \langle Y_i \circ Y_j \rangle_\psi$. -/
theorem integral_bitSpin_mul_pauliYOutcomeMeasure {n : ℕ}
    (ψ : QuantumInformation.QubitSpace n) (i j : Fin n) :
    ∫ s, QuantumInformation.bitSpin (s i) * QuantumInformation.bitSpin (s j)
        ∂pauliYOutcomeMeasure ψ =
      QuantumInformation.expectationValue
        (QuantumInformation.pauliYOp i ∘ₗ QuantumInformation.pauliYOp j) ψ := by
  have h := congrArg Complex.re (coe_integral_bitSpin_mul_pauliYOutcomeMeasure ψ i j)
  simpa only [Complex.ofReal_re, QuantumInformation.expectationValue_apply,
    LinearMap.comp_apply] using h

end SimultaneousPauliY

/-! ### 3. Positive Log-Supermodular States, Face Projections, and Quantum MaxCut -/

section QuantumMaxCut

/-- A state $\psi \in \mathrm{QubitSpace}(n)$ is positive log-supermodular if every computational
basis amplitude $\psi(x)$ has zero imaginary part and nonnegative real part, and
$\psi(x)\,\psi(y) \le \psi(x \wedge y)\,\psi(x \vee y)$ for all $x, y \in \mathrm{Bool}^n$. -/
def IsPosLogSupermodular {n : ℕ} (ψ : QuantumInformation.QubitSpace n) : Prop :=
  (∀ x, (ψ.ofLp x).im = 0 ∧ 0 ≤ (ψ.ofLp x).re) ∧
    ∀ x y, (ψ.ofLp x).re * (ψ.ofLp y).re ≤ (ψ.ofLp (x ⊓ y)).re * (ψ.ofLp (x ⊔ y)).re

/-- Explicit conjunction formula for `IsPosLogSupermodular`. -/
theorem isPosLogSupermodular_def {n : ℕ} (ψ : QuantumInformation.QubitSpace n) :
    IsPosLogSupermodular ψ =
      ((∀ x, (ψ.ofLp x).im = 0 ∧ 0 ≤ (ψ.ofLp x).re) ∧
        ∀ x y, (ψ.ofLp x).re * (ψ.ofLp y).re ≤ (ψ.ofLp (x ⊓ y)).re * (ψ.ofLp (x ⊔ y)).re) :=
  rfl

@[simp, grind =]
theorem isPosLogSupermodular_iff {n : ℕ} (ψ : QuantumInformation.QubitSpace n) :
    IsPosLogSupermodular ψ ↔
      (∀ x, (ψ.ofLp x).im = 0 ∧ 0 ≤ (ψ.ofLp x).re) ∧
        ∀ x y, (ψ.ofLp x).re * (ψ.ofLp y).re ≤ (ψ.ofLp (x ⊓ y)).re * (ψ.ofLp (x ⊔ y)).re :=
  Iff.rfl

/-- Every computational-basis amplitude of a positive log-supermodular state has zero imaginary
part. -/
theorem IsPosLogSupermodular.im_eq_zero {n : ℕ} {ψ : QuantumInformation.QubitSpace n}
    (hψ : IsPosLogSupermodular ψ) (x : Fin n → Bool) :
    (ψ.ofLp x).im = 0 :=
  (hψ.1 x).1

/-- Every computational-basis amplitude of a positive log-supermodular state has nonnegative real
part. -/
theorem IsPosLogSupermodular.re_nonneg {n : ℕ} {ψ : QuantumInformation.QubitSpace n}
    (hψ : IsPosLogSupermodular ψ) (x : Fin n → Bool) :
    0 ≤ (ψ.ofLp x).re :=
  (hψ.1 x).2

/-- Lattice log-supermodularity inequality on real amplitudes of a positive log-supermodular
state. -/
theorem IsPosLogSupermodular.re_mul_le {n : ℕ} {ψ : QuantumInformation.QubitSpace n}
    (hψ : IsPosLogSupermodular ψ) (x y : Fin n → Bool) :
    (ψ.ofLp x).re * (ψ.ofLp y).re ≤ (ψ.ofLp (x ⊓ y)).re * (ψ.ofLp (x ⊔ y)).re :=
  hψ.2 x y

/-- Every computational-basis amplitude of a positive log-supermodular state equals the complex
coercion of its real part. -/
theorem IsPosLogSupermodular.ofLp_eq_re {n : ℕ} {ψ : QuantumInformation.QubitSpace n}
    (hψ : IsPosLogSupermodular ψ) (x : Fin n → Bool) :
    ψ.ofLp x = ((ψ.ofLp x).re : ℂ) := by
  simpa [hψ.im_eq_zero x] using (Complex.re_add_im (ψ.ofLp x)).symm

/-- Every computational-basis ket $|x\rangle \in \mathrm{QubitSpace}(n)$ is a positive
log-supermodular state. -/
theorem isPosLogSupermodular_ket {n : ℕ} (x : Fin n → Bool) :
    IsPosLogSupermodular (QuantumInformation.ket x) := by
  rw [isPosLogSupermodular_iff]
  refine ⟨fun y ↦ ?_, fun u v ↦ ?_⟩
  · rw [QuantumInformation.ket_apply]
    split_ifs <;> simp
  · simp only [QuantumInformation.ket_apply]
    by_cases hu : u = x
    · by_cases hv : v = x
      · subst hu
        subst hv
        simp
      · simp only [hu, hv, ↓reduceIte, Complex.zero_re, mul_zero]
        exact mul_nonneg (by split_ifs <;> simp) (by split_ifs <;> simp)
    · simp only [hu, ↓reduceIte, Complex.zero_re, zero_mul]
      exact mul_nonneg (by split_ifs <;> simp) (by split_ifs <;> simp)

/-- Two-qubit Pauli-$Y$ negative correlation matrix $L(\psi) \in \mathbb{R}^{n \times n}$, defined
by $L_{ii} = 0$ and $L_{ij} = -\langle Y_i \circ Y_j \rangle_\psi$ for $i \ne j$. -/
def pauliYCorrMatrix {n : ℕ} (ψ : QuantumInformation.QubitSpace n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦
    if i = j then 0
    else -QuantumInformation.expectationValue
      (QuantumInformation.pauliYOp i ∘ₗ QuantumInformation.pauliYOp j) ψ

/-- Explicit matrix formula for `pauliYCorrMatrix`. -/
theorem pauliYCorrMatrix_def {n : ℕ} (ψ : QuantumInformation.QubitSpace n) :
    pauliYCorrMatrix ψ =
      fun i j ↦
        if i = j then 0
        else -QuantumInformation.expectationValue
          (QuantumInformation.pauliYOp i ∘ₗ QuantumInformation.pauliYOp j) ψ :=
  rfl

@[simp, grind =]
theorem pauliYCorrMatrix_diag {n : ℕ} (ψ : QuantumInformation.QubitSpace n) (i : Fin n) :
    pauliYCorrMatrix ψ i i = 0 := by
  simp [pauliYCorrMatrix_def]

/-- Off-diagonal evaluation of `pauliYCorrMatrix`: for $i \ne j$,
$L_{ij} = -\langle Y_i \circ Y_j \rangle_\psi$. -/
theorem pauliYCorrMatrix_of_ne {n : ℕ} (ψ : QuantumInformation.QubitSpace n) {i j : Fin n}
    (hij : i ≠ j) :
    pauliYCorrMatrix ψ i j =
      -QuantumInformation.expectationValue
        (QuantumInformation.pauliYOp i ∘ₗ QuantumInformation.pauliYOp j) ψ := by
  simp [pauliYCorrMatrix_def, hij]

/-- Off-diagonal complex inner-product formula for `pauliYCorrMatrix`: for $i \ne j$,
$(L_{ij} : \mathbb{C}) = -\langle \psi, Y_i Y_j \psi \rangle_{\mathbb{C}}$. -/
theorem coe_pauliYCorrMatrix_of_ne {n : ℕ} (ψ : QuantumInformation.QubitSpace n) {i j : Fin n}
    (hij : i ≠ j) :
    (pauliYCorrMatrix ψ i j : ℂ) =
      -⟪ψ, QuantumInformation.pauliYOp i (QuantumInformation.pauliYOp j ψ)⟫_ℂ := by
  rw [pauliYCorrMatrix_of_ne ψ hij, Complex.ofReal_neg,
    QuantumInformation.coe_expectationValue_of_isSymmetric (isSymmetric_pauliYOp_comp i j) ψ,
    LinearMap.comp_apply]

/-- The two-qubit Pauli-$Y$ correlation matrix `pauliYCorrMatrix ψ` is symmetric. -/
theorem isSymm_pauliYCorrMatrix {n : ℕ} (ψ : QuantumInformation.QubitSpace n) :
    (pauliYCorrMatrix ψ).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    rfl
  · rw [pauliYCorrMatrix_of_ne ψ hij, pauliYCorrMatrix_of_ne ψ (Ne.symm hij)]
    have hcomm :
        QuantumInformation.pauliYOp j ∘ₗ QuantumInformation.pauliYOp i =
          QuantumInformation.pauliYOp i ∘ₗ QuantumInformation.pauliYOp j :=
      (QuantumInformation.commutatorOp_eq_zero_iff _ _).mp
        (QuantumInformation.commutatorOp_pauliYOp j i)
    rw [hcomm]

/-- Computational-basis bitstring $x_{abz} : \mathrm{Fin}\,n \to \mathrm{Bool}$ taking value $a$ at
coordinate $i$, value $b$ at coordinate $j$ (when $j \ne i$), and $z(k)$ at every $k \in
\{i, j\}^c$. -/
def facePoint {n : ℕ} (i j : Fin n) (z : ({i, j}ᶜ : Finset (Fin n)) → Bool) (a b : Bool) :
    Fin n → Bool :=
  fun k ↦
    if k = i then a
    else if k = j then b
    else if hk : k ∈ ({i, j}ᶜ : Finset (Fin n)) then z ⟨k, hk⟩
    else false

/-- Explicit coordinate formula for `facePoint`. -/
theorem facePoint_def {n : ℕ} (i j : Fin n) (z : ({i, j}ᶜ : Finset (Fin n)) → Bool) (a b : Bool) :
    facePoint i j z a b =
      fun k ↦
        if k = i then a
        else if k = j then b
        else if hk : k ∈ ({i, j}ᶜ : Finset (Fin n)) then z ⟨k, hk⟩
        else false :=
  rfl

@[simp, grind =]
theorem facePoint_apply_left {n : ℕ} (i j : Fin n) (z : ({i, j}ᶜ : Finset (Fin n)) → Bool)
    (a b : Bool) :
    facePoint i j z a b i = a := by
  simp [facePoint_def]

@[simp, grind =]
theorem facePoint_apply_right {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (z : ({i, j}ᶜ : Finset (Fin n)) → Bool) (a b : Bool) :
    facePoint i j z a b j = b := by
  simp [facePoint_def, hij.symm]

@[simp, grind =]
theorem facePoint_apply_compl {n : ℕ} (i j : Fin n) (z : ({i, j}ᶜ : Finset (Fin n)) → Bool)
    (a b : Bool) (k : ({i, j}ᶜ : Finset (Fin n))) :
    facePoint i j z a b k.1 = z k := by
  have hk_mem : k.1 ∈ ({i, j}ᶜ : Finset (Fin n)) := k.2
  have hki : k.1 ≠ i := by
    intro h
    exact (Finset.mem_compl.mp hk_mem) (by simp [h])
  have hkj : k.1 ≠ j := by
    intro h
    exact (Finset.mem_compl.mp hk_mem) (by simp [h])
  simp [facePoint_def, hki, hkj]

/-- When $i \ne j$, the four-point assignment $(a, b) \mapsto x_{abz}$ on $\mathrm{Bool} \times
\mathrm{Bool}$ is injective. -/
theorem facePoint_injective {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (z : ({i, j}ᶜ : Finset (Fin n)) → Bool) :
    Function.Injective (fun p : Bool × Bool ↦ facePoint i j z p.1 p.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have ha : a₁ = a₂ := by
    simpa only [facePoint_apply_left] using congrFun h i
  have hb : b₁ = b₂ := by
    simpa only [facePoint_apply_right hij] using congrFun h j
  exact Prod.ext ha hb

/-- For $i \ne j$, a bitstring $x$ agrees with $z$ outside $\{i, j\}$ if and only if
$x = \mathrm{facePoint}\,i\,j\,z\,(x_i)\,(x_j)$. -/
theorem forall_compl_eq_iff_eq_facePoint {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (z : ({i, j}ᶜ : Finset (Fin n)) → Bool) (x : Fin n → Bool) :
    (∀ k : ({i, j}ᶜ : Finset (Fin n)), x k = z k) ↔ x = facePoint i j z (x i) (x j) := by
  refine ⟨fun hx ↦ funext fun m ↦ ?_, fun hx k ↦ ?_⟩
  · by_cases hmi : m = i
    · rw [hmi]
      exact (facePoint_apply_left i j z (x i) (x j)).symm
    · by_cases hmj : m = j
      · rw [hmj]
        exact (facePoint_apply_right hij z (x i) (x j)).symm
      · have hm : m ∈ ({i, j}ᶜ : Finset (Fin n)) := by
          simp [hmi, hmj]
        rw [hx ⟨m, hm⟩]
        exact (facePoint_apply_compl i j z (x i) (x j) ⟨m, hm⟩).symm
  · conv_lhs => rw [hx]
    exact facePoint_apply_compl i j z (x i) (x j) k

/-- Function-restriction form of `forall_compl_eq_iff_eq_facePoint` for $i \ne j$. -/
theorem restrict_compl_eq_iff_eq_facePoint {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (z : ({i, j}ᶜ : Finset (Fin n)) → Bool) (x : Fin n → Bool) :
    (fun k : ({i, j}ᶜ : Finset (Fin n)) ↦ x k) = z ↔ x = facePoint i j z (x i) (x j) := by
  rw [funext_iff, forall_compl_eq_iff_eq_facePoint hij]

/-- Coordinatewise meet on a two-qubit face:
$x_{10z} \wedge x_{01z} = x_{00z}$. -/
theorem facePoint_inf {n : ℕ} (i j : Fin n) (z : ({i, j}ᶜ : Finset (Fin n)) → Bool) :
    facePoint i j z true false ⊓ facePoint i j z false true = facePoint i j z false false := by
  funext k
  simp only [Pi.inf_apply, facePoint_def]
  split_ifs <;> simp

/-- Coordinatewise join on a two-qubit face:
$x_{10z} \vee x_{01z} = x_{11z}$. -/
theorem facePoint_sup {n : ℕ} (i j : Fin n) (z : ({i, j}ᶜ : Finset (Fin n)) → Bool) :
    facePoint i j z true false ⊔ facePoint i j z false true = facePoint i j z true true := by
  funext k
  simp only [Pi.sup_apply, facePoint_def]
  split_ifs <;> simp

private lemma bitFlip_left_facePoint {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (z : ({i, j}ᶜ : Finset (Fin n)) → Bool) (a b : Bool) :
    QuantumInformation.bitFlip i (facePoint i j z a b) = facePoint i j z (!a) b := by
  funext k
  rw [QuantumInformation.bitFlip_eval]
  by_cases hki : k = i
  · subst hki
    simp
  · by_cases hkj : k = j
    · subst hkj
      simp [hki, facePoint_apply_right hij]
    · have hk : k ∈ ({i, j}ᶜ : Finset (Fin n)) := by simp [hki, hkj]
      simp [hki, facePoint_apply_compl i j z _ _ ⟨k, hk⟩]

private lemma bitFlip_right_facePoint {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (z : ({i, j}ᶜ : Finset (Fin n)) → Bool) (a b : Bool) :
    QuantumInformation.bitFlip j (facePoint i j z a b) = facePoint i j z a (!b) := by
  funext k
  rw [QuantumInformation.bitFlip_eval]
  by_cases hkj : k = j
  · subst hkj
    simp [facePoint_apply_right hij]
  · by_cases hki : k = i
    · subst hki
      simp [hkj]
    · have hk : k ∈ ({i, j}ᶜ : Finset (Fin n)) := by simp [hki, hkj]
      simp [hkj, facePoint_apply_compl i j z _ _ ⟨k, hk⟩]

private lemma sum_ite_restrict_compl_eq {n : ℕ} {M : Type*} [AddCommMonoid M] {i j : Fin n}
    (hij : i ≠ j) (z : ({i, j}ᶜ : Finset (Fin n)) → Bool) (F : (Fin n → Bool) → M) :
    (∑ x : Fin n → Bool,
        if (fun k : ({i, j}ᶜ : Finset (Fin n)) ↦ x k) = z then F x else 0) =
      ∑ a : Bool, ∑ b : Bool, F (facePoint i j z a b) := by
  classical
  let e : Bool × Bool ↪ (Fin n → Bool) :=
    ⟨fun p ↦ facePoint i j z p.1 p.2, facePoint_injective hij z⟩
  have hset :
      Finset.univ.filter (fun x : Fin n → Bool ↦
          (fun k : ({i, j}ᶜ : Finset (Fin n)) ↦ x k) = z) =
        (Finset.univ : Finset (Bool × Bool)).map e := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Prod.exists, e,
      Function.Embedding.coeFn_mk]
    refine ⟨fun hx ↦ ⟨x i, x j, ((restrict_compl_eq_iff_eq_facePoint hij z x).mp hx).symm⟩, ?_⟩
    rintro ⟨a, b, rfl⟩
    funext k
    exact facePoint_apply_compl i j z a b k
  rw [← Finset.sum_filter, hset, Finset.sum_map, Fintype.sum_prod_type]
  rfl

/-- Orthogonal projection $P_z$ onto the $4$-dimensional computational-basis face
$\mathrm{span}\{|x\rangle \mid x|_{\{i, j\}^c} = z\}$. -/
def basisFaceProj {n : ℕ} (i j : Fin n) (z : ({i, j}ᶜ : Finset (Fin n)) → Bool) :
    QuantumInformation.QubitSpace n →ₗ[ℂ] QuantumInformation.QubitSpace n :=
  QuantumInformation.diagBasisOp
    (fun x ↦ if (fun k : ({i, j}ᶜ : Finset (Fin n)) ↦ x k) = z then 1 else 0)

/-- Explicit `diagBasisOp` formula for `basisFaceProj`. -/
theorem basisFaceProj_def {n : ℕ} (i j : Fin n) (z : ({i, j}ᶜ : Finset (Fin n)) → Bool) :
    basisFaceProj i j z =
      QuantumInformation.diagBasisOp
        (fun x ↦ if (fun k : ({i, j}ᶜ : Finset (Fin n)) ↦ x k) = z then 1 else 0) :=
  rfl

@[simp, grind =]
theorem basisFaceProj_apply {n : ℕ} (i j : Fin n) (z : ({i, j}ᶜ : Finset (Fin n)) → Bool)
    (ψ : QuantumInformation.QubitSpace n) (x : Fin n → Bool) :
    (basisFaceProj i j z ψ).ofLp x =
      if (fun k : ({i, j}ᶜ : Finset (Fin n)) ↦ x k) = z then ψ.ofLp x else 0 := by
  rw [basisFaceProj_def, QuantumInformation.diagBasisOp_apply]
  split_ifs <;> simp

/-- Every computational-basis face projection `basisFaceProj i j z` is symmetric. -/
theorem isSymmetric_basisFaceProj {n : ℕ} (i j : Fin n)
    (z : ({i, j}ᶜ : Finset (Fin n)) → Bool) :
    (basisFaceProj i j z).IsSymmetric := by
  rw [basisFaceProj_def]
  exact QuantumInformation.isSymmetric_diagBasisOp _

/-- Every computational-basis face projection `basisFaceProj i j z` is idempotent. -/
theorem basisFaceProj_mul_self {n : ℕ} (i j : Fin n)
    (z : ({i, j}ᶜ : Finset (Fin n)) → Bool) :
    basisFaceProj i j z * basisFaceProj i j z = basisFaceProj i j z := by
  rw [basisFaceProj_def]
  change QuantumInformation.diagBasisOp _ ∘ₗ QuantumInformation.diagBasisOp _ = _
  rw [QuantumInformation.diagBasisOp_comp]
  congr 1
  funext x
  change (if (fun k : ({i, j}ᶜ : Finset (Fin n)) ↦ x k) = z then (1 : ℝ) else 0) *
      (if (fun k : ({i, j}ᶜ : Finset (Fin n)) ↦ x k) = z then 1 else 0) = _
  split_ifs <;> simp

/-- Summing `basisFaceProj i j z` over all $z : \{i, j\}^c \to \mathrm{Bool}$ yields the identity
operator on `QubitSpace n`. -/
theorem sum_basisFaceProj_eq_one {n : ℕ} (i j : Fin n) :
    (∑ z : ({i, j}ᶜ : Finset (Fin n)) → Bool, basisFaceProj i j z) = 1 := by
  simp only [basisFaceProj_def]
  rw [QuantumInformation.sum_diagBasisOp]
  have hind :
      (fun x : Fin n → Bool ↦
          ∑ z : ({i, j}ᶜ : Finset (Fin n)) → Bool,
            if (fun k : ({i, j}ᶜ : Finset (Fin n)) ↦ x k) = z then (1 : ℝ) else 0) =
        1 := by
    funext x
    simp
  rw [hind, QuantumInformation.diagBasisOp_one]
  rfl

private lemma commute_pauliYOp_basisFaceProj_of_mem {n : ℕ} {m i j : Fin n}
    (hm : m = i ∨ m = j) (z : ({i, j}ᶜ : Finset (Fin n)) → Bool) :
    Commute (QuantumInformation.pauliYOp m) (basisFaceProj i j z) := by
  rw [commute_iff_eq]
  ext ψ x
  have hrestrict :
      (fun k : ({i, j}ᶜ : Finset (Fin n)) ↦ QuantumInformation.bitFlip m x k) =
        fun k : ({i, j}ᶜ : Finset (Fin n)) ↦ x k := by
    funext k
    have hkm : k.1 ≠ m := by
      rcases hm with rfl | rfl <;>
        · intro h
          exact (Finset.mem_compl.mp k.2) (by simp [h])
    exact QuantumInformation.bitFlip_ne x hkm
  simp only [mul_apply_eq_comp, QuantumInformation.pauliYOp_apply, basisFaceProj_apply,
    hrestrict]
  split_ifs <;> simp

/-- The two-qubit operator $Y_i \circ Y_j$ commutes with every face projection
`basisFaceProj i j z`. -/
theorem commute_pauliYOp_comp_basisFaceProj {n : ℕ} (i j : Fin n)
    (z : ({i, j}ᶜ : Finset (Fin n)) → Bool) :
    Commute (QuantumInformation.pauliYOp i ∘ₗ QuantumInformation.pauliYOp j)
      (basisFaceProj i j z) :=
  (commute_pauliYOp_basisFaceProj_of_mem (Or.inl rfl) z).mul_left
    (commute_pauliYOp_basisFaceProj_of_mem (Or.inr rfl) z)

/-- For $i \ne j$, the face outcome weight $p_z = \langle \psi, P_z \psi \rangle$ equals the sum of
squared norms $\|\psi(x_{abz})\|^2$ over $(a, b) \in \mathrm{Bool}^2$. -/
theorem projProb_basisFaceProj_eq_sum_bool {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (z : ({i, j}ᶜ : Finset (Fin n)) → Bool) (ψ : QuantumInformation.QubitSpace n) :
    projProb (basisFaceProj i j) ψ z =
      ∑ a : Bool, ∑ b : Bool, ‖ψ.ofLp (facePoint i j z a b)‖ ^ 2 := by
  rw [projProb_eq_norm_sq (isSymmetric_basisFaceProj i j) (basisFaceProj_mul_self i j) ψ z,
    EuclideanSpace.norm_sq_eq]
  have hterm :
      (∑ x : Fin n → Bool, ‖(basisFaceProj i j z ψ).ofLp x‖ ^ 2) =
        ∑ x : Fin n → Bool,
          if (fun k : ({i, j}ᶜ : Finset (Fin n)) ↦ x k) = z then ‖ψ.ofLp x‖ ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [basisFaceProj_apply]
    split_ifs <;> simp
  rw [hterm, sum_ite_restrict_compl_eq hij z (fun x ↦ ‖ψ.ofLp x‖ ^ 2)]

/-- Four-term expansion of `projProb (basisFaceProj i j) ψ z` for $i \ne j$. -/
theorem projProb_basisFaceProj_eq_sum_four {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (z : ({i, j}ᶜ : Finset (Fin n)) → Bool) (ψ : QuantumInformation.QubitSpace n) :
    projProb (basisFaceProj i j) ψ z =
      ‖ψ.ofLp (facePoint i j z true true)‖ ^ 2 +
        ‖ψ.ofLp (facePoint i j z true false)‖ ^ 2 +
        ‖ψ.ofLp (facePoint i j z false true)‖ ^ 2 +
        ‖ψ.ofLp (facePoint i j z false false)‖ ^ 2 := by
  rw [projProb_basisFaceProj_eq_sum_bool hij z ψ, Fintype.sum_bool]
  simp only [Fintype.sum_bool]
  ring

/-- Coordinate amplitude of the conditioned state `condState (basisFaceProj i j) ψ z` at a face
point `facePoint i j z a b`. -/
theorem condState_basisFaceProj_ofLp_facePoint {n : ℕ} (i j : Fin n)
    (z : ({i, j}ᶜ : Finset (Fin n)) → Bool) (ψ : QuantumInformation.QubitSpace n) (a b : Bool) :
    (condState (basisFaceProj i j) ψ z).ofLp (facePoint i j z a b) =
      (((Real.sqrt (projProb (basisFaceProj i j) ψ z))⁻¹ : ℝ) : ℂ) *
        ψ.ofLp (facePoint i j z a b) := by
  simp [condState_apply, basisFaceProj_apply, Complex.real_smul]

private lemma pauliYOp_comp_ofLp_facePoint {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (z : ({i, j}ᶜ : Finset (Fin n)) → Bool) (φ : QuantumInformation.QubitSpace n) (a b : Bool) :
    ((QuantumInformation.pauliYOp i ∘ₗ QuantumInformation.pauliYOp j) φ).ofLp
        (facePoint i j z a b) =
      -((QuantumInformation.bitSpin a * QuantumInformation.bitSpin b : ℝ) : ℂ) *
        φ.ofLp (facePoint i j z (!a) (!b)) := by
  rw [LinearMap.comp_apply, QuantumInformation.pauliYOp_apply, facePoint_apply_left,
    bitFlip_left_facePoint hij, QuantumInformation.pauliYOp_apply, facePoint_apply_right hij,
    bitFlip_right_facePoint hij, Complex.ofReal_mul]
  linear_combination
    (QuantumInformation.bitSpin a : ℂ) * (QuantumInformation.bitSpin b : ℂ) *
      φ.ofLp (facePoint i j z (!a) (!b)) * Complex.I_sq

/-- On the two-qubit face conditioned on $z : \{i, j\}^c \to \mathrm{Bool}$ ($i \ne j$), for any
state $\psi$ with real computational-basis amplitudes, setting
$\varphi = \mathrm{condState}(\mathrm{basisFaceProj}\,i\,j)\,\psi\,z$ gives
$\langle Y_i \circ Y_j \rangle_\varphi = 2(\beta_z \gamma_z - \alpha_z \delta_z)$. -/
theorem expectationValue_pauliYOp_comp_condState_basisFaceProj {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (z : ({i, j}ᶜ : Finset (Fin n)) → Bool) {ψ : QuantumInformation.QubitSpace n}
    (hψ_im : ∀ x, (ψ.ofLp x).im = 0) :
    QuantumInformation.expectationValue
        (QuantumInformation.pauliYOp i ∘ₗ QuantumInformation.pauliYOp j)
        (condState (basisFaceProj i j) ψ z) =
      2 * (((condState (basisFaceProj i j) ψ z).ofLp (facePoint i j z true false)).re *
          ((condState (basisFaceProj i j) ψ z).ofLp (facePoint i j z false true)).re -
        ((condState (basisFaceProj i j) ψ z).ofLp (facePoint i j z true true)).re *
          ((condState (basisFaceProj i j) ψ z).ofLp (facePoint i j z false false)).re) := by
  set φ := condState (basisFaceProj i j) ψ z
  have hφ_im : ∀ x, (φ.ofLp x).im = 0 := by
    intro x
    simp only [φ, condState_apply, PiLp.smul_apply, Complex.real_smul, basisFaceProj_apply]
    split_ifs
    · simp [hψ_im x]
    · simp
  have hφ_real : ∀ x, φ.ofLp x = ((φ.ofLp x).re : ℂ) := fun x ↦ by
    simpa [hφ_im x] using (Complex.re_add_im (φ.ofLp x)).symm
  have hφ_supp :
      ∀ x : Fin n → Bool,
        (fun k : ({i, j}ᶜ : Finset (Fin n)) ↦ x k) ≠ z → φ.ofLp x = 0 := by
    intro x hx
    simp [φ, condState_apply, basisFaceProj_apply, hx]
  rw [QuantumInformation.expectationValue_apply, PiLp.inner_apply]
  have hsum :
      (∑ x : Fin n → Bool,
          ⟪φ.ofLp x,
            ((QuantumInformation.pauliYOp i ∘ₗ QuantumInformation.pauliYOp j) φ).ofLp x⟫_ℂ) =
        ∑ x : Fin n → Bool,
          if (fun k : ({i, j}ᶜ : Finset (Fin n)) ↦ x k) = z then
            ⟪φ.ofLp x,
              ((QuantumInformation.pauliYOp i ∘ₗ QuantumInformation.pauliYOp j) φ).ofLp x⟫_ℂ
          else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · rfl
    · simp [hφ_supp x hx]
  rw [hsum, sum_ite_restrict_compl_eq hij z]
  have hterm : ∀ a b : Bool,
      ⟪φ.ofLp (facePoint i j z a b),
          ((QuantumInformation.pauliYOp i ∘ₗ QuantumInformation.pauliYOp j) φ).ofLp
            (facePoint i j z a b)⟫_ℂ =
        ((-QuantumInformation.bitSpin a * QuantumInformation.bitSpin b *
          (φ.ofLp (facePoint i j z a b)).re *
          (φ.ofLp (facePoint i j z (!a) (!b))).re : ℝ) : ℂ) := by
    intro a b
    rw [pauliYOp_comp_ofLp_facePoint hij, RCLike.inner_apply]
    conv_lhs =>
      rw [hφ_real (facePoint i j z a b), hφ_real (facePoint i j z (!a) (!b))]
    rw [Complex.conj_ofReal]
    push_cast
    ring
  simp only [hterm, Fintype.sum_bool, Bool.not_true, Bool.not_false,
    QuantumInformation.bitSpin_true, QuantumInformation.bitSpin_false, ← Complex.ofReal_add,
    Complex.ofReal_re]
  ring

/-- Every entry of the two-qubit Pauli-$Y$ correlation matrix $L(\psi)$ of a positive
log-supermodular state $\psi$ is nonnegative. -/
theorem pauliYCorrMatrix_nonneg {n : ℕ} {ψ : QuantumInformation.QubitSpace n}
    (hψ : IsPosLogSupermodular ψ) (i j : Fin n) :
    0 ≤ pauliYCorrMatrix ψ i j := by
  by_cases hij : i = j
  · subst hij
    simp
  · rw [pauliYCorrMatrix_of_ne ψ hij, neg_nonneg,
      expectationValue_eq_sum_univ_condState (isSymmetric_basisFaceProj i j)
        (basisFaceProj_mul_self i j) (sum_basisFaceProj_eq_one i j)
        (commute_pauliYOp_comp_basisFaceProj i j) ψ]
    refine Finset.sum_nonpos fun z _ ↦ ?_
    have hp_nonneg : 0 ≤ projProb (basisFaceProj i j) ψ z :=
      projProb_nonneg (isSymmetric_basisFaceProj i j) (basisFaceProj_mul_self i j) ψ z
    refine mul_nonpos_of_nonneg_of_nonpos hp_nonneg ?_
    rw [expectationValue_pauliYOp_comp_condState_basisFaceProj hij z hψ.im_eq_zero]
    set r : ℝ := (Real.sqrt (projProb (basisFaceProj i j) ψ z))⁻¹
    have hre : ∀ a b : Bool,
        ((condState (basisFaceProj i j) ψ z).ofLp (facePoint i j z a b)).re =
          r * (ψ.ofLp (facePoint i j z a b)).re := by
      intro a b
      rw [condState_basisFaceProj_ofLp_facePoint, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre true false, hre false true, hre true true, hre false false]
    have hlsm := hψ.re_mul_le (facePoint i j z true false) (facePoint i j z false true)
    rw [facePoint_inf, facePoint_sup] at hlsm
    have hr_sq : 0 ≤ r ^ 2 := sq_nonneg r
    nlinarith

/-- For any normalized state $\psi \in \mathrm{QubitSpace}(n)$ and any symmetric edge-weight matrix
$w$, the weighted upper-triangular Pauli-$Y$ correlation sum satisfies
$\sum_{i < j} w_{ij} L_{ij} \le 2\,\mathrm{MaxCut}(G, w) - W$ without requiring
log-supermodularity. -/
theorem sum_pauliYCorrMatrix_le_two_mul_maxCut_sub {n : ℕ}
    {ψ : QuantumInformation.QubitSpace n} (hψ : QuantumInformation.IsNormalizedState ψ)
    {w : Matrix (Fin n) (Fin n) ℝ} (hw : w.IsSymm) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), w i j * pauliYCorrMatrix ψ i j) ≤
      2 * maxCut w - totalEdgeWeight w := by
  have hspin : ∀ (s : Fin n → Bool) (i : Fin n),
      QuantumInformation.bitSpin (s i) = 1 ∨ QuantumInformation.bitSpin (s i) = -1 := by
    intro s i
    cases s i
    · exact Or.inl QuantumInformation.bitSpin_false
    · exact Or.inr QuantumInformation.bitSpin_true
  have hrewrite :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), w i j * pauliYCorrMatrix ψ i j) =
        ∑ s : Fin n → Bool,
          projProb pauliYJointProj ψ s *
            (- ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
              w i j * (QuantumInformation.bitSpin (s i) * QuantumInformation.bitSpin (s j))) := by
    have hdist : ∀ s : Fin n → Bool,
        projProb pauliYJointProj ψ s *
          (- ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
            w i j * (QuantumInformation.bitSpin (s i) * QuantumInformation.bitSpin (s j))) =
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
            projProb pauliYJointProj ψ s *
              (-(w i j *
                (QuantumInformation.bitSpin (s i) * QuantumInformation.bitSpin (s j)))) := by
      intro s
      rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    symm
    simp_rw [hdist]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_filter.mp hj).2.ne
    rw [pauliYCorrMatrix_of_ne ψ hij, ← integral_bitSpin_mul_pauliYOutcomeMeasure ψ i j,
      integral_pauliYOutcomeMeasure, mul_neg,
      Finset.mul_sum (a := w i j), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hrewrite]
  calc
    (∑ s : Fin n → Bool,
        projProb pauliYJointProj ψ s *
          (- ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
            w i j * (QuantumInformation.bitSpin (s i) * QuantumInformation.bitSpin (s j))))
        ≤ ∑ s : Fin n → Bool,
            projProb pauliYJointProj ψ s * (2 * maxCut w - totalEdgeWeight w) := by
          refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
            (neg_sum_upper_mul_spin_le_two_mul_maxCut_sub hw (hspin s))
            (projProb_nonneg isSymmetric_pauliYJointProj pauliYJointProj_mul_self ψ s)
    _ = (∑ s : Fin n → Bool, projProb pauliYJointProj ψ s) *
          (2 * maxCut w - totalEdgeWeight w) := (Finset.sum_mul _ _ _).symm
    _ = 2 * maxCut w - totalEdgeWeight w := by
          rw [sum_projProb_eq_one sum_pauliYJointProj_eq_one hψ, one_mul]

/-- **Weighted Quantum MaxCut Inequality for Positive Log-Supermodular States**: for any normalized
positive log-supermodular state $\psi \in \mathrm{QubitSpace}(n)$ and any symmetric edge-weight
matrix $w$, every entry $L_{ij}$ of `pauliYCorrMatrix ψ` is nonnegative and
$\sum_{i < j} w_{ij} L_{ij} \le 2\,\mathrm{MaxCut}(G, w) - W$. -/
theorem quantum_maxCut_inequality {n : ℕ} {ψ : QuantumInformation.QubitSpace n}
    (hψ_norm : QuantumInformation.IsNormalizedState ψ) (hψ_lsm : IsPosLogSupermodular ψ)
    {w : Matrix (Fin n) (Fin n) ℝ} (hw : w.IsSymm) :
    (∀ i j, 0 ≤ pauliYCorrMatrix ψ i j) ∧
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), w i j * pauliYCorrMatrix ψ i j) ≤
        2 * maxCut w - totalEdgeWeight w :=
  ⟨pauliYCorrMatrix_nonneg hψ_lsm, sum_pauliYCorrMatrix_le_two_mul_maxCut_sub hψ_norm hw⟩

end QuantumMaxCut

end Papers.arxiv_2609_10474

end
