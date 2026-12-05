module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingcheng Hu, Zhaoxiang Li,
   "CARE-SAV: A Conditioning-Aware Random-Feature Framework for Energy-Stable Simulation of
   Gradient Flows", arXiv:2608.25300 (v1), https://arxiv.org/abs/2608.25300v1. Original paper
   Copyright © 2026 Bingcheng Hu, Zhaoxiang Li, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2608_25300.CAREBasis
public import Papers.arxiv_2608_25300.GaussianFeatures

/-!
# CARE Mass-Matrix Conditioning, Galerkin Projection, and Truncation Estimates

This module formalizes the exact and perturbed conditioning of the CARE discrete mass matrix,
the $Q$-orthonormal CARE Galerkin projection and its equivalence to the reduced coefficient ODE
system, and the CARE truncation and finite-dimensional sampling-lift error estimates.

## Main declarations

- `l2CondNumber_careMassMatrix`,
  `careMassMatrix_l2CondNumber_and_singularValues`,
  `isUnit_and_l2CondNumber_perturbed_careMassMatrix_le`: exact conditioning
  $\kappa_2(M_K^Q) = 1$ (with singular-value ratio characterization) and perturbed conditioning
  bound $\kappa_2(\widetilde{\Psi}^{\mathsf{T}} W \widetilde{\Psi}) \le (1 + \delta_Q) /
  (1 - \delta_Q)$ under orthogonality defect $\delta_Q < 1$.
- `IsQuadOrthonormal`, `careReconstruct`,
  `careCoeffVec`, `careProj`,
  `careReducedOpMatrix`, `careNonlinearVec`,
  `careGalerkin_iff_coeffODE`: $Q$-orthonormal Galerkin projection $P_K^Q$,
  Pythagorean and best-approximation optimality, reduced operator assembly, and exact equivalence
  between the variational CARE Galerkin system and the coefficient ODE system.
- `qrTailBound`, `quadNorm_sub_careProj_eq_qrTail`,
  `inf_quadNorm_sub_careSpace_le`,
  `IsNodalSamplingInjective`, `samplingLiftENNReal`,
  `samplingLift`, `careApproxBound`,
  `inf_norm_sub_careSpace_le_careApproxBound`,
  `counterexample_careTruncation_nonInjective`: computable QR tail bound
  $\varepsilon_{M,N,K}^{\mathrm{QR}}$, nodal truncation identity and spectral estimate,
  finite-dimensional boundedness of the sampling lift $\Lambda_M(X)$, the target-space CARE
  truncation bound $\mathfrak{a}_{M,N,K}^X(f)$, and a genuine Gaussian RBF counterexample when
  nodal sampling is non-injective on $V_M^{\mathrm{RF}}$.

## Source correspondence

- Section 3.3 (CARE Galerkin projection and coefficient ODE system, Eqs. (3.9)–(3.11)):
  `IsQuadOrthonormal`, `careReconstruct`,
  `careCoeffVec`, `careProj`,
  `quadNorm_careReconstruct`, `careCoeffVec_careReconstruct`,
  `quadInner_sub_careProj_eq_zero`,
  `quadNorm_sq_eq_add_sub_careProj`,
  `quadNorm_sub_careProj_le`, `careReducedOpMatrix`,
  `careNonlinearVec`, `careGalerkin_iff_coeffODE`.
- Proposition `\label{prop:Conditioning of the CARE-SAV formulation}` Parts 1–2
  (`\label{eq:main1_prop2}`, and
  Section `\label{sec:pf:prop:conditioning}`):
  `l2CondNumber_careMassMatrix`,
  `careMassMatrix_l2CondNumber_and_singularValues`,
  `isUnit_and_l2CondNumber_perturbed_careMassMatrix_le`.
- Lemma `\label{lem:CARE truncation estimate}` (`\label{eq:main1_lem1}`,
  and Section `\label{sec:pf:lem:CARE truncation estimate}`):
  `qrTailBound`, `quadNorm_sub_careProj_eq_qrTail`,
  `inf_quadNorm_sub_careSpace_eq_qrTail`,
  `inf_quadNorm_sub_careSpace_le`,
  `IsNodalSamplingInjective`, `samplingLiftENNReal`,
  `samplingLift`, `norm_map_le_samplingLift_mul_quadNorm`,
  `careApproxBound`,
  `inf_norm_sub_careSpace_le_careApproxBound`,
  `counterexample_careTruncation_nonInjective`.

## Formalization Notes

- Section 5.3, Lemma `\label{lem:CARE truncation estimate}`, Eq. `\label{eq:main2_lem1}`
  (`CARE-SAV0824.tex`, lines 758–776, `arXiv:2608.25300v1`): the paper explicitly defines
  $\Lambda_M(X) = \infty$ when nodal sampling is not injective on $V_M^{\mathrm{RF}}$, and states
  Eq. `\label{eq:main2_lem1}` without restricting to injective nodal sampling. When nodal sampling
  is non-injective and $\varepsilon_{M,N,K}^{\mathrm{QR}} = 0$, the product
  $\Lambda_M(X)\varepsilon_{M,N,K}^{\mathrm{QR}}\|\boldsymbol{a}\|_2$ takes the indeterminate form
  $\infty \cdot 0$ (equal to $0$ under standard extended-real arithmetic), making
  $\mathfrak{a}_{M,N,K}^X(f) = 0$ while $\inf_{v_K \in V_K^{\mathrm{CARE}}} \|f - v_K\|_X > 0$
  (`counterexample_careTruncation_nonInjective`); `inf_norm_sub_careSpace_le_careApproxBound`
  proves the sharp estimate under `IsNodalSamplingInjective Q φ ι`. See
  `README.md#formalization-notes`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2608_25300

/-! ### 3. Conditioning of the CARE mass matrix (exact and perturbed arithmetic) -/

section MassMatrixConditioning
open scoped Matrix.Norms.L2Operator
variable {X : Type*} {N K : ℕ}

/-- **Exact-arithmetic CARE mass-matrix conditioning**: for `[NeZero K]`, whenever
`careMassMatrix Q Ψ = 1` (in particular for `Ψ = careBasisMatrix (featureMatrix Q φ)
(careTransform P_K R_K)`), the spectral condition number satisfies
$\kappa_2(\boldsymbol{M}_K^Q) = 1$. -/
theorem l2CondNumber_careMassMatrix_of_eq_one [NeZero K] (Q : QuadratureRule X N)
    {Ψ : Matrix (Fin N) (Fin K) ℝ} (hmass : careMassMatrix Q Ψ = 1) :
    (careMassMatrix Q Ψ).l2CondNumber = 1 := by
  rw [hmass, Matrix.l2CondNumber_one]

/-- **Exact-arithmetic CARE mass-matrix conditioning (leading-factor form)**: for `[NeZero K]`,
if $W^{1/2} \Phi \mathsf{P}_K = Q_K \mathsf{R}_K$ with `Q_K.IsUnitaryCols` and `IsUnit R_K`, then
$\kappa_2(\boldsymbol{M}_K^Q) = 1$ for $\boldsymbol{M}_K^Q = \Psi^{\mathsf{T}} W \Psi$. -/
theorem l2CondNumber_careMassMatrix [NeZero K] (Q : QuadratureRule X N) {M : ℕ}
    (φ : Fin M → X → ℝ) {P_K : Matrix (Fin M) (Fin K) ℝ} {Q_K : Matrix (Fin N) (Fin K) ℝ}
    {R_K : Matrix (Fin K) (Fin K) ℝ}
    (hlead : sqrtWeightMatrix Q * featureMatrix Q φ * P_K = Q_K * R_K)
    (hQ_K : Q_K.IsUnitaryCols) (hR_K : IsUnit R_K) :
    (careMassMatrix Q
      (careBasisMatrix (featureMatrix Q φ) (careTransform P_K R_K))).l2CondNumber = 1 :=
  l2CondNumber_careMassMatrix_of_eq_one Q (careMassMatrix_eq_one Q φ hlead hQ_K hR_K)

/-- **Singular-value ratio bridge for exact CARE mass-matrix conditioning**: for `[NeZero K]` and
any `Ψ` satisfying `careMassMatrix Q Ψ = 1` (hence `IsUnit (careMassMatrix Q Ψ)`),
the ratio $\sigma_{\max}(\boldsymbol{M}_K^Q) / \sigma_{\min}(\boldsymbol{M}_K^Q)$ equals
$\kappa_2(\boldsymbol{M}_K^Q) = 1$. -/
theorem careMassMatrix_l2CondNumber_and_singularValues [NeZero K] (Q : QuadratureRule X N)
    {Ψ : Matrix (Fin N) (Fin K) ℝ} (hmass : careMassMatrix Q Ψ = 1) :
    IsUnit (careMassMatrix Q Ψ) ∧
      (careMassMatrix Q Ψ).l2CondNumber = 1 ∧
      (Matrix.toEuclideanLin (careMassMatrix Q Ψ)).singularValues 0 /
        (Matrix.toEuclideanLin (careMassMatrix Q Ψ)).singularValues (K - 1) = 1 := by
  have hunit : IsUnit (careMassMatrix Q Ψ) := by rw [hmass]; exact isUnit_one
  have hcond : (careMassMatrix Q Ψ).l2CondNumber = 1 :=
    l2CondNumber_careMassMatrix_of_eq_one Q hmass
  have hsv := Matrix.l2CondNumber_eq_div_singularValues hunit
  exact ⟨hunit, hcond, hsv.symm.trans hcond⟩

private lemma isUnit_and_l2CondNumber_one_add_le {K : ℕ} (E : Matrix (Fin K) (Fin K) ℝ)
    (hE : ‖E‖ < 1) :
    IsUnit ((1 : Matrix (Fin K) (Fin K) ℝ) + E) ∧
      ((1 : Matrix (Fin K) (Fin K) ℝ) + E).l2CondNumber ≤ (1 + ‖E‖) / (1 - ‖E‖) := by
  have hnorm_one_inv : ‖(1 : Matrix (Fin K) (Fin K) ℝ)⁻¹‖ ≤ 1 := by
    rw [inv_one]
    by_cases hK : Nonempty (Fin K)
    · rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]; simp
    · have : IsEmpty (Fin K) := not_nonempty_iff.mp hK
      have h0 : (1 : Matrix (Fin K) (Fin K) ℝ) = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero]; exact zero_le_one
  have hprod_lt : ‖(1 : Matrix (Fin K) (Fin K) ℝ)⁻¹‖ * ‖E‖ < 1 :=
    (mul_le_of_le_one_left (norm_nonneg E) hnorm_one_inv).trans_lt hE
  obtain ⟨hunit, hinv_le⟩ := Matrix.isUnit_add_and_l2_opNorm_inv_le (isUnit_one) hprod_lt
  have hinv_bound : ‖((1 : Matrix (Fin K) (Fin K) ℝ) + E)⁻¹‖ ≤ (1 - ‖E‖)⁻¹ := by
    have hden_pos : 0 < 1 - ‖E‖ := sub_pos.mpr hE
    have hden1_pos : 0 < 1 - ‖(1 : Matrix (Fin K) (Fin K) ℝ)⁻¹‖ * ‖E‖ := sub_pos.mpr hprod_lt
    have hmul_le : ‖(1 : Matrix (Fin K) (Fin K) ℝ)⁻¹‖ * ‖E‖ ≤ ‖E‖ :=
      mul_le_of_le_one_left (norm_nonneg E) hnorm_one_inv
    have hsub_le : 1 - ‖E‖ ≤ 1 - ‖(1 : Matrix (Fin K) (Fin K) ℝ)⁻¹‖ * ‖E‖ :=
      sub_le_sub_left hmul_le 1
    calc
      ‖((1 : Matrix (Fin K) (Fin K) ℝ) + E)⁻¹‖
        ≤ ‖(1 : Matrix (Fin K) (Fin K) ℝ)⁻¹‖ /
            (1 - ‖(1 : Matrix (Fin K) (Fin K) ℝ)⁻¹‖ * ‖E‖) := hinv_le
      _ ≤ 1 / (1 - ‖(1 : Matrix (Fin K) (Fin K) ℝ)⁻¹‖ * ‖E‖) :=
          div_le_div_of_nonneg_right hnorm_one_inv hden1_pos.le
      _ = (1 - ‖(1 : Matrix (Fin K) (Fin K) ℝ)⁻¹‖ * ‖E‖)⁻¹ := one_div _
      _ ≤ (1 - ‖E‖)⁻¹ := inv_anti₀ hden_pos hsub_le
  have hnorm_bound : ‖(1 : Matrix (Fin K) (Fin K) ℝ) + E‖ ≤ 1 + ‖E‖ := by
    have h1 : ‖(1 : Matrix (Fin K) (Fin K) ℝ)‖ ≤ 1 := by simpa using hnorm_one_inv
    exact (norm_add_le _ _).trans (add_le_add h1 le_rfl)
  refine ⟨hunit, ?_⟩
  rw [Matrix.l2CondNumber_def, div_eq_mul_inv]
  exact mul_le_mul hnorm_bound hinv_bound (norm_nonneg _)
    (add_nonneg zero_le_one (norm_nonneg E))

/-- **Perturbed CARE mass-matrix conditioning**: for any computed basis matrix
$\widetilde{\Psi} \in \mathbb{R}^{N \times K}$ with orthogonality defect
$\delta_Q := \|\widetilde{\Psi}^{\mathsf{T}} W \widetilde{\Psi} - I_K\|_2 < 1$, the perturbed
mass matrix $\widetilde{\boldsymbol{M}}_K^Q = \widetilde{\Psi}^{\mathsf{T}} W \widetilde{\Psi}$
is nonsingular and satisfies
$\kappa_2(\widetilde{\boldsymbol{M}}_K^Q) \le (1 + \delta_Q) / (1 - \delta_Q)$
(with singular-value ratio equality via `Matrix.l2CondNumber_eq_div_singularValues` when
`[NeZero K]`). -/
theorem isUnit_and_l2CondNumber_perturbed_careMassMatrix_le (Q : QuadratureRule X N)
    (Ψ_tilde : Matrix (Fin N) (Fin K) ℝ)
    (hδ : ‖Ψ_tildeᵀ * weightMatrix Q * Ψ_tilde - 1‖ < 1) :
    IsUnit (Ψ_tildeᵀ * weightMatrix Q * Ψ_tilde) ∧
      (Ψ_tildeᵀ * weightMatrix Q * Ψ_tilde).l2CondNumber ≤
        (1 + ‖Ψ_tildeᵀ * weightMatrix Q * Ψ_tilde - 1‖) /
          (1 - ‖Ψ_tildeᵀ * weightMatrix Q * Ψ_tilde - 1‖) := by
  have h := isUnit_and_l2CondNumber_one_add_le (Ψ_tildeᵀ * weightMatrix Q * Ψ_tilde - 1) hδ
  rwa [add_sub_cancel] at h

/-- `[NeZero K]` singular-value ratio refinement of
`isUnit_and_l2CondNumber_perturbed_careMassMatrix_le`: under `δ_Q < 1`, both `IsUnit` and
$\sigma_{\max}(\widetilde{\boldsymbol{M}}_K^Q) / \sigma_{\min}(\widetilde{\boldsymbol{M}}_K^Q)
\le (1 + \delta_Q) / (1 - \delta_Q)$ hold. -/
theorem singularValues_div_perturbed_careMassMatrix_le [NeZero K] (Q : QuadratureRule X N)
    (Ψ_tilde : Matrix (Fin N) (Fin K) ℝ)
    (hδ : ‖Ψ_tildeᵀ * weightMatrix Q * Ψ_tilde - 1‖ < 1) :
    let M_tilde := Ψ_tildeᵀ * weightMatrix Q * Ψ_tilde
    IsUnit M_tilde ∧
      (Matrix.toEuclideanLin M_tilde).singularValues 0 /
        (Matrix.toEuclideanLin M_tilde).singularValues (K - 1) ≤
          (1 + ‖M_tilde - 1‖) / (1 - ‖M_tilde - 1‖) := by
  dsimp only
  obtain ⟨hunit, hcond⟩ := isUnit_and_l2CondNumber_perturbed_careMassMatrix_le Q Ψ_tilde hδ
  rw [Matrix.l2CondNumber_eq_div_singularValues hunit] at hcond
  exact ⟨hunit, hcond⟩

end MassMatrixConditioning

/-! ### 4. CARE Galerkin projection and coefficient ODE equivalence -/

section CAREGalerkinProjection
variable {X : Type*} {N K : ℕ}

/-- Discrete $Q$-orthonormality of a basis family `ψ : Fin K → X → ℝ` with respect to
`Q : QuadratureRule X N`: $(\psi_j, \psi_i)_Q = \delta_{ij}$ for all `i, j : Fin K`. -/
def IsQuadOrthonormal (Q : QuadratureRule X N) (ψ : Fin K → X → ℝ) : Prop :=
  ∀ i j : Fin K, quadInner Q (ψ j) (ψ i) = if i = j then 1 else 0

/-- Definitional expansion of `IsQuadOrthonormal`. -/
theorem isQuadOrthonormal_def (Q : QuadratureRule X N) (ψ : Fin K → X → ℝ) :
    IsQuadOrthonormal Q ψ ↔ ∀ i j : Fin K, quadInner Q (ψ j) (ψ i) = if i = j then 1 else 0 :=
  Iff.rfl

/-- Diagonal normalization `(ψ i, ψ i)_Q = 1` under `IsQuadOrthonormal Q ψ`. -/
theorem IsQuadOrthonormal.quadInner_self {Q : QuadratureRule X N} {ψ : Fin K → X → ℝ}
    (hψ : IsQuadOrthonormal Q ψ) (i : Fin K) :
    quadInner Q (ψ i) (ψ i) = 1 := by
  simpa using hψ i i

/-- Off-diagonal orthogonality `(ψ j, ψ i)_Q = 0` (`i ≠ j`) under `IsQuadOrthonormal Q ψ`. -/
theorem IsQuadOrthonormal.quadInner_ne {Q : QuadratureRule X N} {ψ : Fin K → X → ℝ}
    (hψ : IsQuadOrthonormal Q ψ) {i j : Fin K} (hij : i ≠ j) :
    quadInner Q (ψ j) (ψ i) = 0 := by
  simpa [hij] using hψ i j

/-- Every CARE basis `careBasisFun φ T` with $W^{1/2} \Phi \mathsf{T} = Q_K$ (`Q_K.IsUnitaryCols`)
satisfies `IsQuadOrthonormal Q (careBasisFun φ T)`. -/
theorem isQuadOrthonormal_careBasisFun_of_sqrtWeight_mul_eq (Q : QuadratureRule X N) {M : ℕ}
    (φ : Fin M → X → ℝ) {T : Matrix (Fin M) (Fin K) ℝ} {Q_K : Matrix (Fin N) (Fin K) ℝ}
    (hT : sqrtWeightMatrix Q * featureMatrix Q φ * T = Q_K) (hQ_K : Q_K.IsUnitaryCols) :
    IsQuadOrthonormal Q (careBasisFun φ T) :=
  fun i j ↦ quadInner_careBasisFun_eq_ite_of_sqrtWeight_mul_eq Q φ hT hQ_K i j

/-- Every CARE basis constructed via $\mathsf{T} = \mathsf{P}_K \mathsf{R}_K^{-1}$ satisfies
`IsQuadOrthonormal Q (careBasisFun φ (careTransform P_K R_K))`. -/
theorem isQuadOrthonormal_careBasisFun (Q : QuadratureRule X N) {M : ℕ}
    (φ : Fin M → X → ℝ) {P_K : Matrix (Fin M) (Fin K) ℝ} {Q_K : Matrix (Fin N) (Fin K) ℝ}
    {R_K : Matrix (Fin K) (Fin K) ℝ}
    (hlead : sqrtWeightMatrix Q * featureMatrix Q φ * P_K = Q_K * R_K)
    (hQ_K : Q_K.IsUnitaryCols) (hR_K : IsUnit R_K) :
    IsQuadOrthonormal Q (careBasisFun φ (careTransform P_K R_K)) :=
  fun i j ↦ quadInner_careBasisFun_eq_ite Q φ hlead hQ_K hR_K i j

/-- Reconstruction map $\boldsymbol{c} \mapsto \sum_{j=1}^K c_j \psi_j$ from Euclidean
coefficient vectors `c : EuclideanSpace ℝ (Fin K)` to functions `X → ℝ`. -/
def careReconstruct (ψ : Fin K → X → ℝ) (c : EuclideanSpace ℝ (Fin K)) (x : X) : ℝ :=
  ∑ j : Fin K, c.ofLp j * ψ j x

/-- Definitional formula for `careReconstruct`. -/
theorem careReconstruct_def (ψ : Fin K → X → ℝ) (c : EuclideanSpace ℝ (Fin K)) :
    careReconstruct ψ c = fun x ↦ ∑ j : Fin K, c.ofLp j * ψ j x := rfl

@[simp, grind =]
theorem careReconstruct_apply (ψ : Fin K → X → ℝ) (c : EuclideanSpace ℝ (Fin K)) (x : X) :
    careReconstruct ψ c x = ∑ j : Fin K, c.ofLp j * ψ j x := rfl

@[simp, grind =]
theorem careReconstruct_zero (ψ : Fin K → X → ℝ) :
    careReconstruct ψ 0 = 0 := by
  ext x; simp

@[simp, grind =]
theorem careReconstruct_add (ψ : Fin K → X → ℝ) (c₁ c₂ : EuclideanSpace ℝ (Fin K)) :
    careReconstruct ψ (c₁ + c₂) = careReconstruct ψ c₁ + careReconstruct ψ c₂ := by
  ext x; simp [add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem careReconstruct_sub (ψ : Fin K → X → ℝ) (c₁ c₂ : EuclideanSpace ℝ (Fin K)) :
    careReconstruct ψ (c₁ - c₂) = careReconstruct ψ c₁ - careReconstruct ψ c₂ := by
  ext x; simp [sub_mul, Finset.sum_sub_distrib]

@[simp, grind =]
theorem careReconstruct_smul (ψ : Fin K → X → ℝ) (α : ℝ) (c : EuclideanSpace ℝ (Fin K)) :
    careReconstruct ψ (α • c) = α • careReconstruct ψ c := by
  ext x; simp [Finset.mul_sum, mul_assoc]

theorem careReconstruct_mem_span (ψ : Fin K → X → ℝ) (c : EuclideanSpace ℝ (Fin K)) :
    careReconstruct ψ c ∈ Submodule.span ℝ (Set.range ψ) := by
  have hfun : careReconstruct ψ c = ∑ j : Fin K, c.ofLp j • ψ j := by
    ext x; simp
  rw [hfun]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Every element of `Submodule.span ℝ (Set.range ψ)` admits a coefficient vector representation
`careReconstruct ψ c`. -/
theorem mem_span_iff_exists_careReconstruct (ψ : Fin K → X → ℝ) (v : X → ℝ) :
    v ∈ Submodule.span ℝ (Set.range ψ) ↔
      ∃ c : EuclideanSpace ℝ (Fin K), v = careReconstruct ψ c := by
  constructor
  · intro hv
    rw [Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨c, rfl⟩ := hv
    refine ⟨WithLp.toLp 2 c, ?_⟩
    ext x; simp [careReconstruct_apply]
  · rintro ⟨c, rfl⟩
    exact careReconstruct_mem_span ψ c

/-- Quadrature coefficient vector operator $J_K v = ((v, \psi_i)_Q)_{i=1}^K \in
\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,K)$. -/
noncomputable def careCoeffVec (Q : QuadratureRule X N) (ψ : Fin K → X → ℝ)
    (v : X → ℝ) : EuclideanSpace ℝ (Fin K) :=
  WithLp.toLp 2 fun i ↦ quadInner Q v (ψ i)

/-- Definitional formula for `careCoeffVec`. -/
theorem careCoeffVec_def (Q : QuadratureRule X N) (ψ : Fin K → X → ℝ) (v : X → ℝ) :
    careCoeffVec Q ψ v = WithLp.toLp 2 fun i ↦ quadInner Q v (ψ i) := rfl

@[simp, grind =]
theorem careCoeffVec_apply (Q : QuadratureRule X N) (ψ : Fin K → X → ℝ) (v : X → ℝ)
    (i : Fin K) :
    (careCoeffVec Q ψ v).ofLp i = quadInner Q v (ψ i) := rfl

@[simp, grind =]
theorem careCoeffVec_zero (Q : QuadratureRule X N) (ψ : Fin K → X → ℝ) :
    careCoeffVec Q ψ 0 = 0 := by
  ext i; simp

@[simp, grind =]
theorem careCoeffVec_add (Q : QuadratureRule X N) (ψ : Fin K → X → ℝ) (u v : X → ℝ) :
    careCoeffVec Q ψ (u + v) = careCoeffVec Q ψ u + careCoeffVec Q ψ v := by
  ext i; simp [quadInner_add_left]

@[simp, grind =]
theorem careCoeffVec_sub (Q : QuadratureRule X N) (ψ : Fin K → X → ℝ) (u v : X → ℝ) :
    careCoeffVec Q ψ (u - v) = careCoeffVec Q ψ u - careCoeffVec Q ψ v := by
  ext i; simp [quadInner_sub_left]

@[simp, grind =]
theorem careCoeffVec_smul (Q : QuadratureRule X N) (ψ : Fin K → X → ℝ) (α : ℝ) (v : X → ℝ) :
    careCoeffVec Q ψ (α • v) = α • careCoeffVec Q ψ v := by
  ext i; simp [quadInner_smul_left]

/-- Discrete quadrature-orthogonal projection
$P_K^Q v = \sum_{j=1}^K (v, \psi_j)_Q \psi_j$ onto $\mathrm{span}\{\psi_1, \dots, \psi_K\}$. -/
noncomputable def careProj (Q : QuadratureRule X N) (ψ : Fin K → X → ℝ) (v : X → ℝ) :
    X → ℝ :=
  careReconstruct ψ (careCoeffVec Q ψ v)

/-- Definitional formula for `careProj`. -/
theorem careProj_def (Q : QuadratureRule X N) (ψ : Fin K → X → ℝ) (v : X → ℝ) :
    careProj Q ψ v = careReconstruct ψ (careCoeffVec Q ψ v) := rfl

@[simp, grind =]
theorem careProj_apply (Q : QuadratureRule X N) (ψ : Fin K → X → ℝ) (v : X → ℝ) (x : X) :
    careProj Q ψ v x = ∑ j : Fin K, quadInner Q v (ψ j) * ψ j x := by
  rw [careProj_def, careReconstruct_apply]
  simp only [careCoeffVec_apply]

theorem careProj_mem_span (Q : QuadratureRule X N) (ψ : Fin K → X → ℝ) (v : X → ℝ) :
    careProj Q ψ v ∈ Submodule.span ℝ (Set.range ψ) :=
  careReconstruct_mem_span ψ (careCoeffVec Q ψ v)

/-- Under `IsQuadOrthonormal Q ψ`, `careCoeffVec Q ψ (careReconstruct ψ c) = c`
($J_K \boldsymbol{\psi}^{\mathsf{T}} \boldsymbol{c} = \boldsymbol{c}$). -/
@[simp, grind =]
theorem careCoeffVec_careReconstruct {Q : QuadratureRule X N} {ψ : Fin K → X → ℝ}
    (hψ : IsQuadOrthonormal Q ψ) (c : EuclideanSpace ℝ (Fin K)) :
    careCoeffVec Q ψ (careReconstruct ψ c) = c := by
  ext i
  rw [careCoeffVec_apply, careReconstruct_def, quadInner_sum_left]
  have hsum : (∑ j : Fin K, quadInner Q (fun x ↦ c.ofLp j * ψ j x) (ψ i)) =
      ∑ j : Fin K, c.ofLp j * (if i = j then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change quadInner Q (c.ofLp j • ψ j) (ψ i) = _
    rw [quadInner_smul_left, hψ i j]
  rw [hsum]
  simp

/-- Discrete quadrature-inner-product preservation under `careReconstruct`: for $Q$-orthonormal
`ψ`, $(\boldsymbol{\psi}^{\mathsf{T}} \boldsymbol{c}_1, \boldsymbol{\psi}^{\mathsf{T}}
\boldsymbol{c}_2)_Q = \langle \boldsymbol{c}_1, \boldsymbol{c}_2 \rangle_2$. -/
theorem quadInner_careReconstruct {Q : QuadratureRule X N} {ψ : Fin K → X → ℝ}
    (hψ : IsQuadOrthonormal Q ψ) (c₁ c₂ : EuclideanSpace ℝ (Fin K)) :
    quadInner Q (careReconstruct ψ c₁) (careReconstruct ψ c₂) = ⟪c₁, c₂⟫_ℝ := by
  rw [careReconstruct_def, quadInner_sum_left, PiLp.inner_apply]
  calc
    ∑ j : Fin K, quadInner Q (fun x ↦ c₁.ofLp j * ψ j x) (careReconstruct ψ c₂)
      = ∑ j : Fin K, c₁.ofLp j * quadInner Q (ψ j) (careReconstruct ψ c₂) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change quadInner Q (c₁.ofLp j • ψ j) _ = _
          rw [quadInner_smul_left]
    _ = ∑ j : Fin K, c₁.ofLp j * (careCoeffVec Q ψ (careReconstruct ψ c₂)).ofLp j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [careCoeffVec_apply, quadInner_comm]
    _ = ∑ j : Fin K, c₁.ofLp j * c₂.ofLp j := by
          simp_rw [careCoeffVec_careReconstruct hψ]
    _ = ∑ j : Fin K, ⟪c₁.ofLp j, c₂.ofLp j⟫_ℝ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [RCLike.inner_apply, mul_comm]

/-- Parseval isometry
$\|\boldsymbol{\psi}^{\mathsf{T}} \boldsymbol{c}\|_{Q,N} = \|\boldsymbol{c}\|_2$
for any $Q$-orthonormal family `ψ`. -/
@[simp, grind =]
theorem quadNorm_careReconstruct {Q : QuadratureRule X N} {ψ : Fin K → X → ℝ}
    (hψ : IsQuadOrthonormal Q ψ) (c : EuclideanSpace ℝ (Fin K)) :
    quadNorm Q (careReconstruct ψ c) = ‖c‖ := by
  rw [quadNorm_def, quadInner_careReconstruct hψ c c, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg c)]

/-- `careProj Q ψ` acts as the identity on `Submodule.span ℝ (Set.range ψ)`. -/
theorem careProj_eq_self_of_mem_span {Q : QuadratureRule X N} {ψ : Fin K → X → ℝ}
    (hψ : IsQuadOrthonormal Q ψ) {v : X → ℝ} (hv : v ∈ Submodule.span ℝ (Set.range ψ)) :
    careProj Q ψ v = v := by
  obtain ⟨c, rfl⟩ := (mem_span_iff_exists_careReconstruct ψ v).mp hv
  rw [careProj_def, careCoeffVec_careReconstruct hψ]

/-- Orthogonality of the projection residual `v - careProj Q ψ v` to every test function
`v_K ∈ Submodule.span ℝ (Set.range ψ)`. -/
theorem quadInner_sub_careProj_eq_zero {Q : QuadratureRule X N} {ψ : Fin K → X → ℝ}
    (hψ : IsQuadOrthonormal Q ψ) (v : X → ℝ) {v_K : X → ℝ}
    (hv_K : v_K ∈ Submodule.span ℝ (Set.range ψ)) :
    quadInner Q (v - careProj Q ψ v) v_K = 0 := by
  obtain ⟨c, rfl⟩ := (mem_span_iff_exists_careReconstruct ψ v_K).mp hv_K
  rw [quadInner_sub_left, careReconstruct_def, quadInner_sum_right, quadInner_sum_right]
  have hterm : ∀ j : Fin K, quadInner Q v (fun x ↦ c.ofLp j * ψ j x) =
      quadInner Q (careProj Q ψ v) (fun x ↦ c.ofLp j * ψ j x) := fun j ↦ by
    change quadInner Q v (c.ofLp j • ψ j) = quadInner Q (careProj Q ψ v) (c.ofLp j • ψ j)
    rw [quadInner_smul_right, quadInner_smul_right, careProj_def]
    have hcoeff : quadInner Q (careReconstruct ψ (careCoeffVec Q ψ v)) (ψ j) =
        quadInner Q v (ψ j) := by
      rw [← careCoeffVec_apply Q ψ, careCoeffVec_careReconstruct hψ, careCoeffVec_apply]
    rw [hcoeff]
  simp_rw [hterm, sub_self]

/-- Pythagorean identity for `careProj`:
$\|v - v_K\|_{Q,N}^2 = \|v - P_K^Q v\|_{Q,N}^2 + \|P_K^Q v - v_K\|_{Q,N}^2$ for all
`v_K ∈ Submodule.span ℝ (Set.range ψ)`. -/
theorem quadNorm_sq_eq_add_sub_careProj {Q : QuadratureRule X N} {ψ : Fin K → X → ℝ}
    (hψ : IsQuadOrthonormal Q ψ) (v : X → ℝ) {v_K : X → ℝ}
    (hv_K : v_K ∈ Submodule.span ℝ (Set.range ψ)) :
    quadNorm Q (v - v_K) ^ 2 =
      quadNorm Q (v - careProj Q ψ v) ^ 2 + quadNorm Q (careProj Q ψ v - v_K) ^ 2 := by
  have hdiff_mem : careProj Q ψ v - v_K ∈ Submodule.span ℝ (Set.range ψ) :=
    Submodule.sub_mem _ (careProj_mem_span Q ψ v) hv_K
  have horth := quadInner_sub_careProj_eq_zero hψ v hdiff_mem
  have hsplit : v - v_K = (v - careProj Q ψ v) + (careProj Q ψ v - v_K) := by abel
  rw [quadNorm_sq, hsplit, quadInner_add_left, quadInner_add_right, quadInner_add_right,
    horth, quadInner_comm Q (careProj Q ψ v - v_K) (v - careProj Q ψ v), horth,
    quadNorm_sq, quadNorm_sq]
  ring

/-- Best-approximation optimality of `careProj`:
$\|v - P_K^Q v\|_{Q,N} \le \|v - v_K\|_{Q,N}$ for all `v_K ∈ Submodule.span ℝ (Set.range ψ)`. -/
theorem quadNorm_sub_careProj_le {Q : QuadratureRule X N} {ψ : Fin K → X → ℝ}
    (hψ : IsQuadOrthonormal Q ψ) (v : X → ℝ) {v_K : X → ℝ}
    (hv_K : v_K ∈ Submodule.span ℝ (Set.range ψ)) :
    quadNorm Q (v - careProj Q ψ v) ≤ quadNorm Q (v - v_K) := by
  refine (sq_le_sq₀ (quadNorm_nonneg Q _) (quadNorm_nonneg Q _)).mp ?_
  rw [quadNorm_sq_eq_add_sub_careProj hψ v hv_K]
  linarith [sq_nonneg (quadNorm Q (careProj Q ψ v - v_K))]

/-- Reduced CARE Galerkin operator matrix $(\boldsymbol{D}_K)_{i,j} = (\mathcal{D}\psi_j, \psi_i)_Q$
(representing $\boldsymbol{G}_K$ and $\boldsymbol{L}_K$). -/
def careReducedOpMatrix (Q : QuadratureRule X N) (ψ : Fin K → X → ℝ)
    (D : (X → ℝ) → (X → ℝ)) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ quadInner Q (D (ψ j)) (ψ i)

/-- Definitional formula for `careReducedOpMatrix`. -/
theorem careReducedOpMatrix_def (Q : QuadratureRule X N) (ψ : Fin K → X → ℝ)
    (D : (X → ℝ) → (X → ℝ)) :
    careReducedOpMatrix Q ψ D = Matrix.of fun i j ↦ quadInner Q (D (ψ j)) (ψ i) := rfl

@[simp, grind =]
theorem careReducedOpMatrix_apply (Q : QuadratureRule X N) (ψ : Fin K → X → ℝ)
    (D : (X → ℝ) → (X → ℝ)) (i j : Fin K) :
    careReducedOpMatrix Q ψ D i j = quadInner Q (D (ψ j)) (ψ i) := rfl

/-- When `D` is `ℝ`-linear, `(careReducedOpMatrix Q ψ D).toEuclideanLin c` equals
`careCoeffVec Q ψ (D (careReconstruct ψ c))`. -/
theorem careReducedOpMatrix_toEuclideanLin (Q : QuadratureRule X N) (ψ : Fin K → X → ℝ)
    (D : (X → ℝ) →ₗ[ℝ] (X → ℝ)) (c : EuclideanSpace ℝ (Fin K)) :
    (careReducedOpMatrix Q ψ D).toEuclideanLin c =
      careCoeffVec Q ψ (D (careReconstruct ψ c)) := by
  ext i
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, careCoeffVec_apply]
  have hfun : careReconstruct ψ c = ∑ j : Fin K, c.ofLp j • ψ j := by
    ext x; simp [careReconstruct_apply]
  rw [hfun, map_sum, show (∑ j : Fin K, D (c.ofLp j • ψ j)) =
      fun x ↦ ∑ j : Fin K, (D (c.ofLp j • ψ j)) x from by ext x; simp, quadInner_sum_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, quadInner_smul_left, careReducedOpMatrix_apply, mul_comm]

/-- Reduced CARE nonlinear projection vector $[\boldsymbol{U}_K(\boldsymbol{c})]_i =
(\mathcal{U}(\boldsymbol{\psi}^{\mathsf{T}} \boldsymbol{c}), \psi_i)_Q$. -/
noncomputable def careNonlinearVec (Q : QuadratureRule X N) (ψ : Fin K → X → ℝ)
    (U : (X → ℝ) → (X → ℝ)) (c : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  careCoeffVec Q ψ (U (careReconstruct ψ c))

/-- Definitional formula for `careNonlinearVec`. -/
theorem careNonlinearVec_def (Q : QuadratureRule X N) (ψ : Fin K → X → ℝ)
    (U : (X → ℝ) → (X → ℝ)) (c : EuclideanSpace ℝ (Fin K)) :
    careNonlinearVec Q ψ U c = careCoeffVec Q ψ (U (careReconstruct ψ c)) := rfl

@[simp, grind =]
theorem careNonlinearVec_apply (Q : QuadratureRule X N) (ψ : Fin K → X → ℝ)
    (U : (X → ℝ) → (X → ℝ)) (c : EuclideanSpace ℝ (Fin K)) (i : Fin K) :
    (careNonlinearVec Q ψ U c).ofLp i = quadInner Q (U (careReconstruct ψ c)) (ψ i) := rfl

/-- **Exact equivalence between the variational CARE Galerkin formulation and the coefficient ODE
system**: for any $Q$-orthonormal basis `ψ` (`IsQuadOrthonormal Q ψ`), linear operators
`G, L : (X → ℝ) →ₗ[ℝ] (X → ℝ)`, nonlinear operator `U : (X → ℝ) → (X → ℝ)`, and trajectories
`c, c', d : ℝ → EuclideanSpace ℝ (Fin K)` representing
$\phi_K(\cdot, t) = \boldsymbol{\psi}^{\mathsf{T}} \boldsymbol{c}(t)$,
$\partial_t \phi_K(\cdot, t) = \boldsymbol{\psi}^{\mathsf{T}} \boldsymbol{c}'(t)$, and
$\mu_K(\cdot, t) = \boldsymbol{\psi}^{\mathsf{T}} \boldsymbol{d}(t)$, the variational equations
$(\partial_t \phi_K(\cdot, t), v_K)_Q = (\mathcal{G} \mu_K(\cdot, t), v_K)_Q$ and
$(\mu_K(\cdot, t), v_K)_Q = (\mathcal{L} \phi_K(\cdot, t), v_K)_Q +
(\mathcal{U}(\phi_K(\cdot, t)), v_K)_Q$
for all $v_K \in V_K^{\mathrm{CARE}}$ hold if and only if
$\boldsymbol{c}'(t) = \boldsymbol{G}_K \boldsymbol{d}(t)$ and
$\boldsymbol{d}(t) = \boldsymbol{L}_K \boldsymbol{c}(t) + \boldsymbol{U}_K(\boldsymbol{c}(t))$. -/
theorem careGalerkin_iff_coeffODE (Q : QuadratureRule X N) {ψ : Fin K → X → ℝ}
    (hψ : IsQuadOrthonormal Q ψ) (G L : (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (U : (X → ℝ) → (X → ℝ)) (c c' d : ℝ → EuclideanSpace ℝ (Fin K)) (t : ℝ) :
    (∀ v_K ∈ Submodule.span ℝ (Set.range ψ),
      quadInner Q (careReconstruct ψ (c' t)) v_K =
        quadInner Q (G (careReconstruct ψ (d t))) v_K ∧
      quadInner Q (careReconstruct ψ (d t)) v_K =
        quadInner Q (L (careReconstruct ψ (c t))) v_K +
          quadInner Q (U (careReconstruct ψ (c t))) v_K) ↔
    (c' t = (careReducedOpMatrix Q ψ G).toEuclideanLin (d t) ∧
      d t = (careReducedOpMatrix Q ψ L).toEuclideanLin (c t) +
        careNonlinearVec Q ψ U (c t)) := by
  constructor
  · intro hvar
    have hbasis : ∀ i : Fin K,
        quadInner Q (careReconstruct ψ (c' t)) (ψ i) =
          quadInner Q (G (careReconstruct ψ (d t))) (ψ i) ∧
        quadInner Q (careReconstruct ψ (d t)) (ψ i) =
          quadInner Q (L (careReconstruct ψ (c t))) (ψ i) +
            quadInner Q (U (careReconstruct ψ (c t))) (ψ i) :=
      fun i ↦ hvar (ψ i) (Submodule.subset_span ⟨i, rfl⟩)
    constructor
    · rw [careReducedOpMatrix_toEuclideanLin, ← careCoeffVec_careReconstruct hψ (c' t)]
      ext i
      exact (hbasis i).1
    · rw [careReducedOpMatrix_toEuclideanLin, careNonlinearVec_def,
        ← careCoeffVec_careReconstruct hψ (d t)]
      ext i
      exact (hbasis i).2
  · rintro ⟨hc', hd⟩ v_K hv_K
    obtain ⟨w, rfl⟩ := (mem_span_iff_exists_careReconstruct ψ v_K).mp hv_K
    have h1 : quadInner Q (careReconstruct ψ (c' t)) (careReconstruct ψ w) =
        quadInner Q (G (careReconstruct ψ (d t))) (careReconstruct ψ w) := by
      rw [hc', careReducedOpMatrix_toEuclideanLin]
      have hL : quadInner Q (careReconstruct ψ (careCoeffVec Q ψ (G (careReconstruct ψ (d t)))))
          (careReconstruct ψ w) =
          ∑ j : Fin K, w.ofLp j *
            quadInner Q (careReconstruct ψ (careCoeffVec Q ψ (G (careReconstruct ψ (d t)))))
              (ψ j) := by
        rw [careReconstruct_def]
        change quadInner Q _ (fun x ↦ ∑ j : Fin K, w.ofLp j * ψ j x) = _
        rw [quadInner_sum_right]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change quadInner Q _ (w.ofLp j • ψ j) = _
        rw [quadInner_smul_right]
      have hR : quadInner Q (G (careReconstruct ψ (d t))) (careReconstruct ψ w) =
          ∑ j : Fin K, w.ofLp j * quadInner Q (G (careReconstruct ψ (d t))) (ψ j) := by
        rw [careReconstruct_def]
        change quadInner Q _ (fun x ↦ ∑ j : Fin K, w.ofLp j * ψ j x) = _
        rw [quadInner_sum_right]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change quadInner Q _ (w.ofLp j • ψ j) = _
        rw [quadInner_smul_right]
      rw [hL, hR]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← careCoeffVec_apply Q ψ _ j, careCoeffVec_careReconstruct hψ, careCoeffVec_apply]
    have h2 : quadInner Q (careReconstruct ψ (d t)) (careReconstruct ψ w) =
        quadInner Q (L (careReconstruct ψ (c t))) (careReconstruct ψ w) +
          quadInner Q (U (careReconstruct ψ (c t))) (careReconstruct ψ w) := by
      rw [hd, careReducedOpMatrix_toEuclideanLin, careNonlinearVec_def,
        careReconstruct_add, quadInner_add_left]
      have hterm : ∀ f : X → ℝ,
          quadInner Q (careReconstruct ψ (careCoeffVec Q ψ f)) (careReconstruct ψ w) =
            quadInner Q f (careReconstruct ψ w) := fun f ↦ by
        rw [careReconstruct_def]
        change quadInner Q _ (fun x ↦ ∑ j : Fin K, w.ofLp j * ψ j x) =
          quadInner Q f (fun x ↦ ∑ j : Fin K, w.ofLp j * ψ j x)
        rw [quadInner_sum_right, quadInner_sum_right]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change quadInner Q _ (w.ofLp j • ψ j) = quadInner Q f (w.ofLp j • ψ j)
        rw [quadInner_smul_right, quadInner_smul_right]
        congr 1
        have hce := congrArg (fun u : EuclideanSpace ℝ (Fin K) ↦ u.ofLp j)
          (careCoeffVec_careReconstruct hψ (careCoeffVec Q ψ f))
        simpa only [careCoeffVec_apply, careReconstruct_def] using hce
      rw [hterm, hterm]
    exact ⟨h1, h2⟩

end CAREGalerkinProjection

/-! ### 5. CARE truncation estimate and finite-dimensional sampling lift -/

section CARETruncationEstimate
open scoped Matrix.Norms.L2Operator
variable {Y : Type*} {N M K : ℕ}

/-- Computable QR truncation tail bound
$\varepsilon_{M,N,K}^{\mathrm{QR}} := \|(I_N - Q_K Q_K^{\mathsf{T}}) A_{M,N}\|_2$. -/
noncomputable def qrTailBound (Q_K : Matrix (Fin N) (Fin K) ℝ)
    (A : Matrix (Fin N) (Fin M) ℝ) : ℝ :=
  ‖(1 - Q_K * Q_Kᵀ) * A‖

/-- Definitional formula for `qrTailBound`. -/
theorem qrTailBound_def (Q_K : Matrix (Fin N) (Fin K) ℝ) (A : Matrix (Fin N) (Fin M) ℝ) :
    qrTailBound Q_K A = ‖(1 - Q_K * Q_Kᵀ) * A‖ := rfl

/-- Nonnegativity of `qrTailBound`. -/
theorem qrTailBound_nonneg (Q_K : Matrix (Fin N) (Fin K) ℝ) (A : Matrix (Fin N) (Fin M) ℝ) :
    0 ≤ qrTailBound Q_K A :=
  norm_nonneg _

/-- Exact weighted-nodal identity for the CARE projection residual: whenever
`sqrtWeightMatrix Q * featureMatrix Q φ * T = Q_K`, for every
`a : EuclideanSpace ℝ (Fin M)` with $v_M = \sum_{j=1}^M a_j \varphi_j$,
`weightedEvalVec Q (v_M - careProj Q (careBasisFun φ T) v_M)` equals
`((1 - Q_K * Q_Kᵀ) * weightedFeatureMatrix Q φ).toEuclideanLin a`. -/
theorem weightedEvalVec_sub_careProj_eq (Q : QuadratureRule Y N) (φ : Fin M → Y → ℝ)
    {T : Matrix (Fin M) (Fin K) ℝ} {Q_K : Matrix (Fin N) (Fin K) ℝ}
    (hT : sqrtWeightMatrix Q * featureMatrix Q φ * T = Q_K)
    (a : EuclideanSpace ℝ (Fin M)) :
    let v_M : Y → ℝ := fun y ↦ ∑ j : Fin M, a.ofLp j * φ j y
    weightedEvalVec Q (v_M - careProj Q (careBasisFun φ T) v_M) =
      ((1 - Q_K * Q_Kᵀ) * weightedFeatureMatrix Q φ).toEuclideanLin a := by
  dsimp only
  set v_M : Y → ℝ := fun y ↦ ∑ j : Fin M, a.ofLp j * φ j y
  have hQK_col : ∀ k : Fin K, weightedEvalVec Q (careBasisFun φ T k) =
      WithLp.toLp 2 (fun q ↦ Q_K q k) := fun k ↦ by
    ext q
    rw [weightedEvalVec_apply]
    have hq := congrFun (congrFun hT q) k
    have hmul : (sqrtWeightMatrix Q * featureMatrix Q φ * T) q k =
        ∑ m : Fin M, Real.sqrt (Q.weights q) * φ m (Q.nodes q) * T m k := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [sqrtWeightMatrix_def, Matrix.diagonal_mul, featureMatrix_apply]
    rw [hmul] at hq
    calc
      Real.sqrt (Q.weights q) * careBasisFun φ T k (Q.nodes q)
        = ∑ m : Fin M, Real.sqrt (Q.weights q) * φ m (Q.nodes q) * T m k := by
            rw [careBasisFun_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ = Q_K q k := hq
  have hQKT_w : ∀ k : Fin K, (Q_Kᵀ.toEuclideanLin (weightedEvalVec Q v_M)).ofLp k =
      (careCoeffVec Q (careBasisFun φ T) v_M).ofLp k := fun k ↦ by
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, careCoeffVec_apply,
      ← inner_weightedEvalVec, hQK_col k, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp [Matrix.transpose_apply, RCLike.inner_apply]
  have hproj_w : weightedEvalVec Q (careProj Q (careBasisFun φ T) v_M) =
      (Q_K * Q_Kᵀ).toEuclideanLin (weightedEvalVec Q v_M) := by
    rw [careProj_def, careReconstruct_def]
    ext q
    rw [weightedEvalVec_apply, Finset.mul_sum]
    have hswap : (∑ k : Fin K, Real.sqrt (Q.weights q) *
        ((careCoeffVec Q (careBasisFun φ T) v_M).ofLp k * careBasisFun φ T k (Q.nodes q))) =
        ∑ k : Fin K, (Q_K q k * (Q_Kᵀ.toEuclideanLin (weightedEvalVec Q v_M)).ofLp k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hqk : Real.sqrt (Q.weights q) * careBasisFun φ T k (Q.nodes q) = Q_K q k := by
        simpa only [weightedEvalVec_apply, WithLp.ofLp_toLp] using
          congrArg (fun w : EuclideanSpace ℝ (Fin N) ↦ w.ofLp q) (hQK_col k)
      have hcoeff : (careCoeffVec Q (careBasisFun φ T) v_M).ofLp k =
          (Q_Kᵀ.toEuclideanLin (weightedEvalVec Q v_M)).ofLp k := (hQKT_w k).symm
      calc
        Real.sqrt (Q.weights q) *
            ((careCoeffVec Q (careBasisFun φ T) v_M).ofLp k * careBasisFun φ T k (Q.nodes q))
          = (Real.sqrt (Q.weights q) * careBasisFun φ T k (Q.nodes q)) *
              (careCoeffVec Q (careBasisFun φ T) v_M).ofLp k := by ring
        _ = Q_K q k * (Q_Kᵀ.toEuclideanLin (weightedEvalVec Q v_M)).ofLp k := by
              rw [hqk, hcoeff]
    rw [hswap]
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [weightedEvalVec_sub, hproj_w]
  have hsub_lin : ((1 - Q_K * Q_Kᵀ) * weightedFeatureMatrix Q φ).toEuclideanLin a =
      weightedEvalVec Q v_M - (Q_K * Q_Kᵀ).toEuclideanLin (weightedEvalVec Q v_M) := by
    calc
      ((1 - Q_K * Q_Kᵀ) * weightedFeatureMatrix Q φ).toEuclideanLin a
        = (1 - Q_K * Q_Kᵀ).toEuclideanLin ((weightedFeatureMatrix Q φ).toEuclideanLin a) := by
            ext p; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      _ = (1 - Q_K * Q_Kᵀ).toEuclideanLin (weightedEvalVec Q v_M) := by
            rw [weightedFeatureMatrix_toEuclideanLin]
      _ = weightedEvalVec Q v_M - (Q_K * Q_Kᵀ).toEuclideanLin (weightedEvalVec Q v_M) := by
            ext p; simp [Matrix.toLpLin_apply]
  rw [hsub_lin]

/-- **Exact nodal projection residual identity**: whenever
`sqrtWeightMatrix Q * featureMatrix Q φ * T = Q_K`, for every `a : EuclideanSpace ℝ (Fin M)` with
$v_M = \sum_{j=1}^M a_j \varphi_j$,
$\|v_M - P_K^Q v_M\|_{Q,N} = \|(I_N - Q_K Q_K^{\mathsf{T}}) A_{M,N} \boldsymbol{a}\|_2$. -/
theorem quadNorm_sub_careProj_eq_qrTail (Q : QuadratureRule Y N) (φ : Fin M → Y → ℝ)
    {T : Matrix (Fin M) (Fin K) ℝ} {Q_K : Matrix (Fin N) (Fin K) ℝ}
    (hT : sqrtWeightMatrix Q * featureMatrix Q φ * T = Q_K)
    (a : EuclideanSpace ℝ (Fin M)) :
    let v_M : Y → ℝ := fun y ↦ ∑ j : Fin M, a.ofLp j * φ j y
    quadNorm Q (v_M - careProj Q (careBasisFun φ T) v_M) =
      ‖((1 - Q_K * Q_Kᵀ) * weightedFeatureMatrix Q φ).toEuclideanLin a‖ := by
  dsimp only
  rw [← norm_weightedEvalVec, weightedEvalVec_sub_careProj_eq Q φ hT a]

/-- **Attainment of the CARE subspace infimum**: under
`sqrtWeightMatrix Q * featureMatrix Q φ * T = Q_K` and `Q_K.IsUnitaryCols`, the infimum
$\inf_{v_K \in V_K^{\mathrm{CARE}}} \|v_M - v_K\|_{Q,N}$ is attained at $P_K^Q v_M$ and equals
$\|(I_N - Q_K Q_K^{\mathsf{T}}) A_{M,N} \boldsymbol{a}\|_2$. -/
theorem inf_quadNorm_sub_careSpace_eq_qrTail (Q : QuadratureRule Y N) (φ : Fin M → Y → ℝ)
    {T : Matrix (Fin M) (Fin K) ℝ} {Q_K : Matrix (Fin N) (Fin K) ℝ}
    (hT : sqrtWeightMatrix Q * featureMatrix Q φ * T = Q_K) (hQ_K : Q_K.IsUnitaryCols)
    (a : EuclideanSpace ℝ (Fin M)) :
    let v_M : Y → ℝ := fun y ↦ ∑ j : Fin M, a.ofLp j * φ j y
    (⨅ v_K : careSpace φ T, quadNorm Q (v_M - v_K.1)) =
      ‖((1 - Q_K * Q_Kᵀ) * weightedFeatureMatrix Q φ).toEuclideanLin a‖ := by
  dsimp only
  set v_M : Y → ℝ := fun y ↦ ∑ j : Fin M, a.ofLp j * φ j y
  have hψ := isQuadOrthonormal_careBasisFun_of_sqrtWeight_mul_eq Q φ hT hQ_K
  have hproj_mem : careProj Q (careBasisFun φ T) v_M ∈ careSpace φ T :=
    careProj_mem_span Q (careBasisFun φ T) v_M
  have hle : (⨅ v_K : careSpace φ T, quadNorm Q (v_M - v_K.1)) ≤
      quadNorm Q (v_M - careProj Q (careBasisFun φ T) v_M) :=
    ciInf_le (f := fun v_K : careSpace φ T ↦ quadNorm Q (v_M - v_K.1))
      ⟨0, fun y hy ↦ by
        rcases hy with ⟨v_K, rfl⟩
        exact quadNorm_nonneg Q _⟩
      ⟨careProj Q (careBasisFun φ T) v_M, hproj_mem⟩
  have hge : quadNorm Q (v_M - careProj Q (careBasisFun φ T) v_M) ≤
      ⨅ v_K : careSpace φ T, quadNorm Q (v_M - v_K.1) :=
    le_ciInf fun v_K ↦ quadNorm_sub_careProj_le hψ v_M v_K.2
  exact (le_antisymm hle hge).trans (quadNorm_sub_careProj_eq_qrTail Q φ hT a)

/-- **CARE Truncation Estimate (quadrature norm)**: for every
$v_M = \boldsymbol{\varphi}^{\mathsf{T}} \boldsymbol{a} \in V_M^{\mathrm{RF}}$,
$\inf_{v_K \in V_K^{\mathrm{CARE}}} \|v_M - v_K\|_{Q,N} \le
\varepsilon_{M,N,K}^{\mathrm{QR}} \|\boldsymbol{a}\|_2$. -/
theorem inf_quadNorm_sub_careSpace_le (Q : QuadratureRule Y N) (φ : Fin M → Y → ℝ)
    {T : Matrix (Fin M) (Fin K) ℝ} {Q_K : Matrix (Fin N) (Fin K) ℝ}
    (hT : sqrtWeightMatrix Q * featureMatrix Q φ * T = Q_K) (hQ_K : Q_K.IsUnitaryCols)
    (a : EuclideanSpace ℝ (Fin M)) :
    let v_M : Y → ℝ := fun y ↦ ∑ j : Fin M, a.ofLp j * φ j y
    (⨅ v_K : careSpace φ T, quadNorm Q (v_M - v_K.1)) ≤
      qrTailBound Q_K (weightedFeatureMatrix Q φ) * ‖a‖ := by
  dsimp only
  rw [inf_quadNorm_sub_careSpace_eq_qrTail Q φ hT hQ_K a, qrTailBound_def]
  exact ((1 - Q_K * Q_Kᵀ) * weightedFeatureMatrix Q φ).l2_opNorm_mulVec a

/-- Leading-factor form of the quadrature-norm CARE truncation estimate for
`T = careTransform P_K R_K`. -/
theorem inf_quadNorm_sub_careSpace_careTransform_le (Q : QuadratureRule Y N) (φ : Fin M → Y → ℝ)
    {P_K : Matrix (Fin M) (Fin K) ℝ} {Q_K : Matrix (Fin N) (Fin K) ℝ}
    {R_K : Matrix (Fin K) (Fin K) ℝ}
    (hlead : sqrtWeightMatrix Q * featureMatrix Q φ * P_K = Q_K * R_K)
    (hQ_K : Q_K.IsUnitaryCols) (hR_K : IsUnit R_K) (a : EuclideanSpace ℝ (Fin M)) :
    let v_M : Y → ℝ := fun y ↦ ∑ j : Fin M, a.ofLp j * φ j y
    (⨅ v_K : careSpace φ (careTransform P_K R_K), quadNorm Q (v_M - v_K.1)) ≤
      qrTailBound Q_K (weightedFeatureMatrix Q φ) * ‖a‖ := by
  refine inf_quadNorm_sub_careSpace_le Q φ ?_ hQ_K a
  rw [Matrix.mul_assoc (sqrtWeightMatrix Q), ← careBasisMatrix_def]
  exact sqrtWeightMatrix_mul_careBasisMatrix Q φ hlead hR_K

section SamplingLift
variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Injectivity of nodal sampling on $V_M^{\mathrm{RF}} = \mathrm{span}\{\varphi_1, \dots,
\varphi_M\}$ with respect to the target seminorm via `ι : (Y → ℝ) →ₗ[ℝ] X`:
every $v \in V_M^{\mathrm{RF}}$ with $\|v\|_{Q,N} = 0$ satisfies $\|\iota v\|_X = 0$. -/
def IsNodalSamplingInjective (Q : QuadratureRule Y N) (φ : Fin M → Y → ℝ)
    (ι : (Y → ℝ) →ₗ[ℝ] X) : Prop :=
  ∀ v ∈ Submodule.span ℝ (Set.range φ), quadNorm Q v = 0 → ‖ι v‖ = 0

/-- Definitional expansion of `IsNodalSamplingInjective`. -/
theorem isNodalSamplingInjective_def (Q : QuadratureRule Y N) (φ : Fin M → Y → ℝ)
    (ι : (Y → ℝ) →ₗ[ℝ] X) :
    IsNodalSamplingInjective Q φ ι ↔
      ∀ v ∈ Submodule.span ℝ (Set.range φ), quadNorm Q v = 0 → ‖ι v‖ = 0 := Iff.rfl

/-- Extended-real sampling lift $\Lambda_M(X) \in [0, \infty]$:
equals $\sup_{v \in V_M^{\mathrm{RF}},\, \|v\|_{Q,N} \ne 0} \frac{\|\iota v\|_X}{\|v\|_{Q,N}}$
when nodal sampling is injective on $V_M^{\mathrm{RF}}$, and $\top$ ($\infty$) otherwise. -/
noncomputable def samplingLiftENNReal (Q : QuadratureRule Y N) (φ : Fin M → Y → ℝ)
    (ι : (Y → ℝ) →ₗ[ℝ] X) : ENNReal :=
  @ite ENNReal (IsNodalSamplingInjective Q φ ι) (Classical.propDecidable _)
    (⨆ (v : Submodule.span ℝ (Set.range φ)) (_ : quadNorm Q v.1 ≠ 0),
      ENNReal.ofReal ‖ι v.1‖ / ENNReal.ofReal (quadNorm Q v.1))
    ⊤

/-- Definitional expansion of `samplingLiftENNReal`. -/
theorem samplingLiftENNReal_def (Q : QuadratureRule Y N) (φ : Fin M → Y → ℝ)
    (ι : (Y → ℝ) →ₗ[ℝ] X) :
    samplingLiftENNReal Q φ ι =
      @ite ENNReal (IsNodalSamplingInjective Q φ ι) (Classical.propDecidable _)
        (⨆ (v : Submodule.span ℝ (Set.range φ)) (_ : quadNorm Q v.1 ≠ 0),
          ENNReal.ofReal ‖ι v.1‖ / ENNReal.ofReal (quadNorm Q v.1))
        ⊤ := rfl

/-- When nodal sampling is not injective on $V_M^{\mathrm{RF}}$, `samplingLiftENNReal Q φ ι = ⊤`. -/
theorem samplingLiftENNReal_eq_top_of_not_injective (Q : QuadratureRule Y N) (φ : Fin M → Y → ℝ)
    (ι : (Y → ℝ) →ₗ[ℝ] X) (hnot : ¬ IsNodalSamplingInjective Q φ ι) :
    samplingLiftENNReal Q φ ι = ⊤ := by
  classical
  rw [samplingLiftENNReal_def]
  exact (@ite_eq_right_iff ENNReal (IsNodalSamplingInjective Q φ ι)
    (Classical.propDecidable _) _ _).mpr fun h ↦ False.elim (hnot h)

/-- Real-valued sampling lift
$\Lambda_M(X) := \sup_{v \in V_M^{\mathrm{RF}}} \frac{\|\iota v\|_X}{\|v\|_{Q,N}}$ (with $0 / 0 = 0$
in `ℝ`, finite and nonnegative under `IsNodalSamplingInjective Q φ ι`). -/
noncomputable def samplingLift (Q : QuadratureRule Y N) (φ : Fin M → Y → ℝ)
    (ι : (Y → ℝ) →ₗ[ℝ] X) : ℝ :=
  ⨆ v : Submodule.span ℝ (Set.range φ), ‖ι v.1‖ / quadNorm Q v.1

/-- Definitional expansion of `samplingLift`. -/
theorem samplingLift_def (Q : QuadratureRule Y N) (φ : Fin M → Y → ℝ)
    (ι : (Y → ℝ) →ₗ[ℝ] X) :
    samplingLift Q φ ι = ⨆ v : Submodule.span ℝ (Set.range φ), ‖ι v.1‖ / quadNorm Q v.1 := rfl

/-- Nonnegativity of `samplingLift Q φ ι` when the quotient family is bounded above (in particular
under `IsNodalSamplingInjective`). -/
theorem samplingLift_nonneg (Q : QuadratureRule Y N) (φ : Fin M → Y → ℝ)
    (ι : (Y → ℝ) →ₗ[ℝ] X) :
    0 ≤ samplingLift Q φ ι :=
  Real.iSup_nonneg fun v ↦ div_nonneg (norm_nonneg _) (quadNorm_nonneg Q v.1)

/-- **Finite-dimensional boundedness of the sampling lift**: because
$V_M^{\mathrm{RF}} = \mathrm{span}\{\varphi_1, \dots, \varphi_M\}$ has finite dimension $\le M$,
under `IsNodalSamplingInjective Q φ ι` the ratio set
$\{\|\iota v\|_X / \|v\|_{Q,N} : v \in V_M^{\mathrm{RF}}\}$ is bounded above, `samplingLiftENNReal`
is finite (`< ⊤`), and every $v \in V_M^{\mathrm{RF}}$ satisfies
$\|\iota v\|_X \le \Lambda_M(X) \|v\|_{Q,N}$. -/
theorem bddAbove_samplingLift_and_norm_le (Q : QuadratureRule Y N) (φ : Fin M → Y → ℝ)
    (ι : (Y → ℝ) →ₗ[ℝ] X) (hinj : IsNodalSamplingInjective Q φ ι) :
    BddAbove (Set.range fun v : Submodule.span ℝ (Set.range φ) ↦ ‖ι v.1‖ / quadNorm Q v.1) ∧
      samplingLiftENNReal Q φ ι < ⊤ ∧
      ∀ v ∈ Submodule.span ℝ (Set.range φ), ‖ι v‖ ≤ samplingLift Q φ ι * quadNorm Q v := by
  let V := Submodule.span ℝ (Set.range φ)
  let evalW : V →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toFun := fun v ↦ weightedEvalVec Q v.1
      map_add' := fun u v ↦ weightedEvalVec_add Q u.1 v.1
      map_smul' := fun c v ↦ weightedEvalVec_smul Q c v.1 }
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := LinearMap.range evalW
  let sec : W → V := fun w ↦ w.2.choose
  have hsec_eq : ∀ w : W, evalW (sec w) = w.1 := fun w ↦ w.2.choose_spec
  have hnorm_sec_zero : ∀ {w : W} (hw : w = 0), ‖ι (sec w).1‖ = 0 := fun {w} hw ↦ by
    have hev : evalW (sec w) = 0 := by rw [hsec_eq, hw]; rfl
    have hq0 : quadNorm Q (sec w).1 = 0 := by
      rw [← norm_weightedEvalVec]; change ‖evalW (sec w)‖ = 0; rw [hev, norm_zero]
    exact hinj (sec w).1 (sec w).2 hq0
  have hι_eq_of_eval : ∀ u v : V, evalW u = evalW v → ‖ι (u - v).1‖ = 0 := fun u v huv ↦ by
    have hq0 : quadNorm Q (u - v).1 = 0 := by
      rw [← norm_weightedEvalVec]
      change ‖evalW (u - v)‖ = 0
      rw [map_sub, huv, sub_self, norm_zero]
    exact hinj (u - v).1 (u - v).2 hq0
  let B := Module.finBasis ℝ W
  let C : ℝ := ∑ k, ‖ι (sec (B k)).1‖ * ‖LinearMap.toContinuousLinearMap (B.coord k)‖
  have hC_nonneg : 0 ≤ C :=
    Finset.sum_nonneg fun k _ ↦
      mul_nonneg (norm_nonneg _) (norm_nonneg (LinearMap.toContinuousLinearMap (B.coord k)))
  have hbound_W : ∀ u : V, ‖ι u.1‖ ≤ C * ‖evalW u‖ := fun u ↦ by
    let w : W := ⟨evalW u, ⟨u, rfl⟩⟩
    have hw_rep : ∑ k, B.coord k w • B k = w := by
      simpa only [Module.Basis.coord_apply] using B.sum_repr w
    have hev_diff : evalW u = evalW (∑ k, B.coord k w • sec (B k)) := by
      rw [map_sum]
      simp_rw [map_smul, hsec_eq]
      have hval : (∑ k, B.coord k w • (B k).1) = w.1 := by
        have hsub : (∑ k, B.coord k w • B k).1 = w.1 := congrArg Subtype.val hw_rep
        simpa only [Submodule.coe_sum, SetLike.val_smul] using hsub
      exact hval.symm
    have hdiff_zero : ‖ι (u - ∑ k, B.coord k w • sec (B k)).1‖ = 0 :=
      hι_eq_of_eval u (∑ k, B.coord k w • sec (B k)) hev_diff
    have hnorm_eq : ‖ι u.1‖ = ‖ι (∑ k, B.coord k w • sec (B k)).1‖ := by
      have h1 : ‖ι u.1‖ ≤ ‖ι (∑ k, B.coord k w • sec (B k)).1‖ := by
        have hsplit : ι u.1 = ι (u - ∑ k, B.coord k w • sec (B k)).1 +
            ι (∑ k, B.coord k w • sec (B k)).1 := by
          rw [← map_add]; congr 1; simp
        calc
          ‖ι u.1‖ ≤ ‖ι (u - ∑ k, B.coord k w • sec (B k)).1‖ +
              ‖ι (∑ k, B.coord k w • sec (B k)).1‖ := by rw [hsplit]; exact norm_add_le _ _
          _ = ‖ι (∑ k, B.coord k w • sec (B k)).1‖ := by rw [hdiff_zero, zero_add]
      have h2 : ‖ι (∑ k, B.coord k w • sec (B k)).1‖ ≤ ‖ι u.1‖ := by
        have hsplit : ι (∑ k, B.coord k w • sec (B k)).1 =
            ι u.1 - ι (u - ∑ k, B.coord k w • sec (B k)).1 := by
          rw [← map_sub]; congr 1; simp
        calc
          ‖ι (∑ k, B.coord k w • sec (B k)).1‖
            ≤ ‖ι u.1‖ + ‖ι (u - ∑ k, B.coord k w • sec (B k)).1‖ := by
              rw [hsplit]; exact norm_sub_le _ _
          _ = ‖ι u.1‖ := by rw [hdiff_zero, add_zero]
      exact le_antisymm h1 h2
    rw [hnorm_eq]
    have hsum_val : (∑ k, B.coord k w • sec (B k)).1 = ∑ k, B.coord k w • (sec (B k)).1 := by
      simp
    rw [hsum_val, map_sum]
    calc
      ‖∑ k, ι (B.coord k w • (sec (B k)).1)‖
        ≤ ∑ k, ‖ι (B.coord k w • (sec (B k)).1)‖ := norm_sum_le _ _
      _ = ∑ k, |B.coord k w| * ‖ι (sec (B k)).1‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_smul, norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ k, (‖LinearMap.toContinuousLinearMap (B.coord k)‖ * ‖w‖) * ‖ι (sec (B k)).1‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact (LinearMap.toContinuousLinearMap (B.coord k)).le_opNorm w
      _ = C * ‖evalW u‖ := by
          have hw_norm : ‖w‖ = ‖evalW u‖ := rfl
          rw [hw_norm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
  have hbound_quad : ∀ v : V, ‖ι v.1‖ ≤ C * quadNorm Q v.1 := fun v ↦ by
    have h := hbound_W v
    change ‖ι v.1‖ ≤ C * ‖weightedEvalVec Q v.1‖ at h
    rwa [norm_weightedEvalVec] at h
  have hbdd : BddAbove (Set.range fun v : V ↦ ‖ι v.1‖ / quadNorm Q v.1) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨v, rfl⟩
    dsimp only
    by_cases hv0 : quadNorm Q v.1 = 0
    · rw [hv0, div_zero]; exact hC_nonneg
    · have hv_pos : 0 < quadNorm Q v.1 := lt_of_le_of_ne (quadNorm_nonneg Q v.1) (Ne.symm hv0)
      exact (div_le_iff₀ hv_pos).mpr (hbound_quad v)
  have henn : samplingLiftENNReal Q φ ι < ⊤ := by
    classical
    rw [samplingLiftENNReal_def]
    rw [@ite_eq_left_iff ENNReal (IsNodalSamplingInjective Q φ ι) (Classical.propDecidable _) _ _
      |>.mpr fun h ↦ False.elim (h hinj)]
    refine lt_of_le_of_lt (iSup₂_le fun v hv0 ↦ ?_) (ENNReal.ofReal_lt_top (r := C))
    have hv_pos : 0 < quadNorm Q v.1 := lt_of_le_of_ne (quadNorm_nonneg Q v.1) (Ne.symm hv0)
    rw [ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hv_pos))
      (Or.inl (ne_of_lt (ENNReal.ofReal_lt_top (r := quadNorm Q v.1)))),
      ← ENNReal.ofReal_mul hC_nonneg]
    exact ENNReal.ofReal_le_ofReal (hbound_quad v)
  refine ⟨hbdd, henn, fun v hv ↦ ?_⟩
  let vV : V := ⟨v, hv⟩
  by_cases hv0 : quadNorm Q v = 0
  · rw [hinj v hv hv0, hv0, mul_zero]
  · have hv_pos : 0 < quadNorm Q v := lt_of_le_of_ne (quadNorm_nonneg Q v) (Ne.symm hv0)
    rw [← div_le_iff₀ hv_pos]
    exact le_ciSup hbdd vV

/-- Target-space norm bound $\|\iota v\|_X \le \Lambda_M(X) \|v\|_{Q,N}$ for all
$v \in V_M^{\mathrm{RF}}$ under `IsNodalSamplingInjective Q φ ι`. -/
theorem norm_map_le_samplingLift_mul_quadNorm (Q : QuadratureRule Y N) (φ : Fin M → Y → ℝ)
    (ι : (Y → ℝ) →ₗ[ℝ] X) (hinj : IsNodalSamplingInjective Q φ ι)
    {v : Y → ℝ} (hv : v ∈ Submodule.span ℝ (Set.range φ)) :
    ‖ι v‖ ≤ samplingLift Q φ ι * quadNorm Q v :=
  (bddAbove_samplingLift_and_norm_le Q φ ι hinj).2.2 v hv

/-- CARE approximation bound
$\mathfrak{a}_{M,N,K}^X(f) := \inf_{\boldsymbol{a} \in \mathbb{R}^M} \bigl[
\|f - \iota(\boldsymbol{\varphi}^{\mathsf{T}} \boldsymbol{a})\|_X +
\Lambda_M(X)\,\varepsilon_{M,N,K}^{\mathrm{QR}}\,\|\boldsymbol{a}\|_2\bigr]$. -/
noncomputable def careApproxBound (Q : QuadratureRule Y N) (Q_K : Matrix (Fin N) (Fin K) ℝ)
    (φ : Fin M → Y → ℝ) (ι : (Y → ℝ) →ₗ[ℝ] X) (f : X) : ℝ :=
  ⨅ a : EuclideanSpace ℝ (Fin M),
    ‖f - ι (fun y ↦ ∑ j : Fin M, a.ofLp j * φ j y)‖ +
      samplingLift Q φ ι * qrTailBound Q_K (weightedFeatureMatrix Q φ) * ‖a‖

/-- Definitional expansion of `careApproxBound`. -/
theorem careApproxBound_def (Q : QuadratureRule Y N) (Q_K : Matrix (Fin N) (Fin K) ℝ)
    (φ : Fin M → Y → ℝ) (ι : (Y → ℝ) →ₗ[ℝ] X) (f : X) :
    careApproxBound Q Q_K φ ι f =
      ⨅ a : EuclideanSpace ℝ (Fin M),
        ‖f - ι (fun y ↦ ∑ j : Fin M, a.ofLp j * φ j y)‖ +
          samplingLift Q φ ι * qrTailBound Q_K (weightedFeatureMatrix Q φ) * ‖a‖ := rfl

/-- **CARE Truncation Estimate (target-space norm)**: under
`IsNodalSamplingInjective Q φ ι` and `sqrtWeightMatrix Q * featureMatrix Q φ * T = Q_K`,
every `f : X` satisfies
$\inf_{v_K \in V_K^{\mathrm{CARE}}} \|f - \iota v_K\|_X \le \mathfrak{a}_{M,N,K}^X(f)$. -/
theorem inf_norm_sub_careSpace_le_careApproxBound (Q : QuadratureRule Y N) (φ : Fin M → Y → ℝ)
    {T : Matrix (Fin M) (Fin K) ℝ} {Q_K : Matrix (Fin N) (Fin K) ℝ}
    (hT : sqrtWeightMatrix Q * featureMatrix Q φ * T = Q_K)
    (ι : (Y → ℝ) →ₗ[ℝ] X) (hinj : IsNodalSamplingInjective Q φ ι) (f : X) :
    (⨅ v_K : careSpace φ T, ‖f - ι v_K.1‖) ≤ careApproxBound Q Q_K φ ι f := by
  rw [careApproxBound_def]
  refine le_ciInf fun a ↦ ?_
  set v_M : Y → ℝ := fun y ↦ ∑ j : Fin M, a.ofLp j * φ j y
  have hv_M_span : v_M ∈ Submodule.span ℝ (Set.range φ) := by
    have hfun : v_M = ∑ j : Fin M, a.ofLp j • φ j := by ext y; simp [v_M]
    rw [hfun]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  set v_K : careSpace φ T :=
    ⟨careProj Q (careBasisFun φ T) v_M, careProj_mem_span Q (careBasisFun φ T) v_M⟩
  have hdiff_span : v_M - v_K.1 ∈ Submodule.span ℝ (Set.range φ) :=
    Submodule.sub_mem _ hv_M_span (careSpace_le_rfSpan φ T v_K.2)
  have hproj_norm : quadNorm Q (v_M - v_K.1) ≤
      qrTailBound Q_K (weightedFeatureMatrix Q φ) * ‖a‖ := by
    rw [quadNorm_sub_careProj_eq_qrTail Q φ hT a, qrTailBound_def]
    exact ((1 - Q_K * Q_Kᵀ) * weightedFeatureMatrix Q φ).l2_opNorm_mulVec a
  have htri : ‖f - ι v_K.1‖ ≤ ‖f - ι v_M‖ + ‖ι (v_M - v_K.1)‖ := by
    calc
      ‖f - ι v_K.1‖ = ‖(f - ι v_M) + (ι v_M - ι v_K.1)‖ := by
        congr 1; abel
      _ ≤ ‖f - ι v_M‖ + ‖ι v_M - ι v_K.1‖ := norm_add_le _ _
      _ = ‖f - ι v_M‖ + ‖ι (v_M - v_K.1)‖ := by rw [← map_sub]
  have hlift := norm_map_le_samplingLift_mul_quadNorm Q φ ι hinj hdiff_span
  have hinf_le : (⨅ w : careSpace φ T, ‖f - ι w.1‖) ≤ ‖f - ι v_K.1‖ :=
    ciInf_le ⟨0, fun _ ⟨_, hw⟩ ↦ hw ▸ norm_nonneg _⟩ v_K
  calc
    (⨅ w : careSpace φ T, ‖f - ι w.1‖) ≤ ‖f - ι v_K.1‖ := hinf_le
    _ ≤ ‖f - ι v_M‖ + ‖ι (v_M - v_K.1)‖ := htri
    _ ≤ ‖f - ι v_M‖ + samplingLift Q φ ι * quadNorm Q (v_M - v_K.1) :=
        add_le_add_right hlift _
    _ ≤ ‖f - ι v_M‖ + samplingLift Q φ ι * (qrTailBound Q_K (weightedFeatureMatrix Q φ) * ‖a‖) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hproj_norm (samplingLift_nonneg Q φ ι)) _
    _ = ‖f - ι v_M‖ + samplingLift Q φ ι * qrTailBound Q_K (weightedFeatureMatrix Q φ) * ‖a‖ := by
        ring

end SamplingLift

section NonInjectiveCounterexample

open MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

private lemma eq_zero_on_ball_of_ae_restrict_closedBall
    {h : EuclideanSpace ℝ (Fin 1) → ℝ} (hcont : Continuous h)
    (hae : h =ᵐ[volume.restrict (Metric.closedBall 0 1)] 0)
    {x₀ : EuclideanSpace ℝ (Fin 1)} (hx₀ : x₀ ∈ Metric.ball 0 1) :
    h x₀ = 0 := by
  by_contra hne
  let U : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1 ∩ {x | h x ≠ 0}
  have hU_open : IsOpen U :=
    Metric.isOpen_ball.inter (isOpen_ne_fun hcont continuous_const)
  have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨x₀, hx₀, hne⟩
  have hU_sub : U ⊆ Metric.closedBall 0 1 :=
    Set.inter_subset_left.trans Metric.ball_subset_closedBall
  have hU_zero : volume U = 0 := by
    have hres : volume.restrict (Metric.closedBall 0 1) U = volume U := by
      rw [Measure.restrict_apply hU_open.measurableSet, Set.inter_eq_self_of_subset_left hU_sub]
    rw [← hres]
    exact measure_mono_null Set.inter_subset_right (ae_iff.mp hae)
  exact hU_pos.ne' hU_zero

private lemma norm_sq_pt1 (r : ℝ) :
    ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ r) : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = r ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_pt1 (r : ℝ) :
    ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ r) : EuclideanSpace ℝ (Fin 1))‖ = |r| :=
  (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (by rw [norm_sq_pt1, sq_abs])

private lemma infDist_span_singleton_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₀ g₁ : E} (hne : ∀ c : ℝ, c • g₀ ≠ g₁) :
    0 < Metric.infDist g₁ (Submodule.span ℝ {g₀} : Set E) := by
  let S₀ : Submodule ℝ E := Submodule.span ℝ {g₀}
  have hclosed : IsClosed (S₀ : Set E) := Submodule.isClosed_of_finiteDimensional S₀
  refine lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm fun h0 ↦ ?_)
  have hmem : g₁ ∈ S₀ := by
    rw [← SetLike.mem_coe, ← hclosed.closure_eq]
    exact (Metric.mem_closure_iff_infDist_zero ⟨0, S₀.zero_mem⟩).mpr h0
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  exact hne c hc

private lemma inf_norm_sub_careSpace_pos_of_rank1 {Y E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Fin 2 → Y → ℝ} {T : Matrix (Fin 2) (Fin 1) ℝ} (hT10 : T 1 0 = 0)
    (ι : (Y → ℝ) →ₗ[ℝ] E) {g₀ g₁ : E} (hι0 : ι (φ 0) = g₀)
    (hne : ∀ c : ℝ, c • g₀ ≠ g₁) :
    0 < (⨅ v_K : careSpace φ T, ‖g₁ - ι v_K.1‖) := by
  have hpsi0 : careBasisFun φ T 0 = T 0 0 • φ 0 := by
    ext x; rw [careBasisFun_apply, Fin.sum_univ_two, hT10, mul_zero, add_zero]
    simp [mul_comm]
  have hmap_mem : ∀ v_K : careSpace φ T, ι v_K.1 ∈ (Submodule.span ℝ {g₀} : Set E) := fun v_K ↦ by
    refine Submodule.span_induction (p := fun w _ ↦ ι w ∈ Submodule.span ℝ {g₀}) ?_
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun u w _ _ hu hw ↦ by rw [map_add]; exact Submodule.add_mem _ hu hw)
      (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) v_K.2
    rintro _ ⟨j, rfl⟩
    rw [Subsingleton.elim j 0, hpsi0, map_smul, hι0]
    exact Submodule.smul_mem _ (T 0 0) (Submodule.subset_span rfl)
  refine (infDist_span_singleton_pos hne).trans_le (le_ciInf fun v_K ↦ ?_)
  rw [← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem (hmap_mem v_K)

/-- **Counterexample to Lemma 5.1 Eq. `\label{eq:main2_lem1}` without `IsNodalSamplingInjective`**:
on the compact interval domain $\Omega = \overline{B_1(0)} \subset \mathbb{R}^1$ (`[-1, 1]`) with
target Hilbert space $X = L^2(\Omega)$ (`Lp ℝ 2 (volume.restrict Ω)`), two distinct symmetric
quadrature nodes $x_0 = -1/2, x_1 = 1/2 \in \Omega$ with unit weights $w_0 = w_1 = 1$
($M = N = 2$), and Euclidean Gaussian RBFs $\varphi_0 = g_1(\cdot - 0)$,
$\varphi_1 = g_{1/2}(\cdot - 0)$:
1. `ι` is the canonical $L^2(\Omega)$ quotient map `lpLinearLift (volume.restrict Ω)` satisfying
   `(ι u : ℝ^1 → ℝ) =ᵐ[volume.restrict Ω] u` for every `MemLp u 2 (volume.restrict Ω)` function.
2. For every CPQR tolerance $\tau \in (0, 1]$, thin greedy CPQR (`IsThinCPQR`) selects adaptive
   effective dimension `cpqrEffectiveDim R τ = 1` with `sqrtWeightMatrix Q * featureMatrix Q φ * T
   = Q_K`, `careMassMatrix Q (careBasisMatrix (featureMatrix Q φ) T) = 1`, and zero QR tail
   `qrTailBound Q_K (weightedFeatureMatrix Q φ) = 0`.
3. Nodal sampling is **not** injective on $V_2^{\mathrm{RF}}$ (`¬ IsNodalSamplingInjective Q φ ι`),
   so `samplingLiftENNReal Q φ ι = ⊤`.
4. For $f = \iota(\varphi_1) \in L^2(\Omega)$, both `careApproxBound Q Q_K φ ι f = 0` and the
   extended-real $\mathbb{R}_{\ge 0}^\infty$ infimum vanish (`⊤ * 0 = 0` at
   $\boldsymbol{a} = (0, 1)^{\mathsf{T}}$), whereas
   $\inf_{v_K \in V_1^{\mathrm{CARE}}} \|f - \iota v_K\|_{L^2(\Omega)} > 0$. -/
theorem counterexample_careTruncation_nonInjective :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    ∃ (hΩ : IsCompact Ω)
      (Q : QuadratureRule (EuclideanSpace ℝ (Fin 1)) 2)
      (φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (ι : (EuclideanSpace ℝ (Fin 1) → ℝ) →ₗ[ℝ] Lp ℝ 2 (volume.restrict Ω))
      (Q_qr R : Matrix (Fin 2) (Fin 2) ℝ)
      (Q_K : Matrix (Fin 2) (Fin 1) ℝ)
      (T : Matrix (Fin 2) (Fin 1) ℝ)
      (f : Lp ℝ 2 (volume.restrict Ω)),
      φ = ![euclideanGaussianFeature 0 1, euclideanGaussianFeature 0 (1 / 2)] ∧
      f = euclideanGaussianLp Ω hΩ 0 (1 / 2) ∧
      (interior Ω).Nonempty ∧
      (∀ q : Fin 2, Q.nodes q ∈ Ω) ∧
      Function.Injective Q.nodes ∧
      (∀ u : EuclideanSpace ℝ (Fin 1) → ℝ, MemLp u 2 (volume.restrict Ω) →
        (ι u : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[volume.restrict Ω] u) ∧
      IsThinCPQR (weightedFeatureMatrix Q φ) 1 Q_qr R ∧
      (∀ {τ : ℝ}, 0 < τ → τ ≤ 1 → cpqrEffectiveDim R τ = 1) ∧
      sqrtWeightMatrix Q * featureMatrix Q φ * T = Q_K ∧
      careMassMatrix Q (careBasisMatrix (featureMatrix Q φ) T) = 1 ∧
      ¬ IsNodalSamplingInjective Q φ ι ∧
      samplingLiftENNReal Q φ ι = ⊤ ∧
      qrTailBound Q_K (weightedFeatureMatrix Q φ) = 0 ∧
      careApproxBound Q Q_K φ ι f = 0 ∧
      (⨅ a : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal ‖f - ι (fun y ↦ ∑ j : Fin 2, a.ofLp j * φ j y)‖ +
          samplingLiftENNReal Q φ ι *
            ENNReal.ofReal (qrTailBound Q_K (weightedFeatureMatrix Q φ)) *
            ENNReal.ofReal ‖a‖) = 0 ∧
      0 < (⨅ v_K : careSpace φ T, ‖f - ι v_K.1‖) := by
  intro Ω
  let hΩ : IsCompact Ω := ProperSpace.isCompact_closedBall 0 1
  let : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.measure_lt_top⟩
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 / 2 : ℝ))
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
  let Q : QuadratureRule (EuclideanSpace ℝ (Fin 1)) 2 :=
    ⟨fun q ↦ if q = 0 then x₀ else x₁, fun _ ↦ 1, fun _ ↦ one_pos⟩
  let φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    ![euclideanGaussianFeature 0 1, euclideanGaussianFeature 0 (1 / 2)]
  let α₀ : ℝ := Real.exp (-1 / 8)
  let α₁ : ℝ := Real.exp (-1 / 2)
  let g₀ : Lp ℝ 2 (volume.restrict Ω) := euclideanGaussianLp Ω hΩ 0 1
  let g₁ : Lp ℝ 2 (volume.restrict Ω) := euclideanGaussianLp Ω hΩ 0 (1 / 2)
  let ι := lpLinearLift (volume.restrict Ω)
  let Q_qr : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹
  let R : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then Real.sqrt 2 * α₀ else Real.sqrt 2 * α₁) else 0
  let P_K : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let Q_K : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (Real.sqrt 2)⁻¹
  let R_K : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ Real.sqrt 2 * α₀
  let T : Matrix (Fin 2) (Fin 1) ℝ := careTransform P_K R_K
  refine ⟨hΩ, Q, φ, ι, Q_qr, R, Q_K, T, g₁, rfl, rfl, ?_⟩
  have h0_ball : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.ball 0 1 :=
    Metric.mem_ball_self zero_lt_one
  have hx₀_norm : ‖x₀‖ = 1 / 2 := by rw [norm_pt1]; norm_num
  have hx₁_norm : ‖x₁‖ = 1 / 2 := by rw [norm_pt1]; norm_num
  have hx₁_ball : x₁ ∈ Metric.ball 0 1 := by
    rw [Metric.mem_ball, dist_zero_right, hx₁_norm]; norm_num
  have hΩ_int : (interior Ω).Nonempty :=
    ⟨0, mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall,
      Metric.isOpen_ball, h0_ball⟩⟩
  have hnodes_mem : ∀ q : Fin 2, Q.nodes q ∈ Ω :=
    Fin.forall_fin_two.mpr
      ⟨by dsimp [Q]; rw [Metric.mem_closedBall, dist_zero_right, hx₀_norm]; norm_num,
        by dsimp [Q]; rw [Metric.mem_closedBall, dist_zero_right, hx₁_norm]; norm_num⟩
  have hnodes_inj : Function.Injective Q.nodes := by
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ rfl, fun h ↦ ?_⟩,
      Fin.forall_fin_two.mpr ⟨fun h ↦ ?_, fun _ ↦ rfl⟩⟩
    · have h0 := congrFun (congrArg WithLp.ofLp h) 0
      dsimp [Q, x₀, x₁] at h0; norm_num at h0
    · have h0 := congrFun (congrArg WithLp.ofLp h) 0
      dsimp [Q, x₀, x₁] at h0; norm_num at h0
  have hα₁_pos : 0 < α₁ := Real.exp_pos _
  have hα₁_lt_α₀ : α₁ < α₀ := Real.exp_lt_exp.mpr (by norm_num)
  have hα₀_pos : 0 < α₀ := hα₁_pos.trans hα₁_lt_α₀
  have hα_sub_ne : α₀ - α₁ ≠ 0 := sub_ne_zero.mpr hα₁_lt_α₀.ne'
  have hφ0_0 : φ 0 0 = 1 := euclideanGaussianFeature_self 0 one_ne_zero
  have hφ1_0 : φ 1 0 = 1 := euclideanGaussianFeature_self 0 (by norm_num)
  have hφ0_x₀ : φ 0 x₀ = α₀ := by
    change Real.exp (-‖x₀ - 0‖ ^ 2 / (2 * 1 ^ 2)) = Real.exp (-1 / 8)
    rw [sub_zero, norm_sq_pt1]; congr 1; norm_num
  have hφ0_x₁ : φ 0 x₁ = α₀ := by
    change Real.exp (-‖x₁ - 0‖ ^ 2 / (2 * 1 ^ 2)) = Real.exp (-1 / 8)
    rw [sub_zero, norm_sq_pt1]; congr 1; norm_num
  have hφ1_x₀ : φ 1 x₀ = α₁ := by
    change Real.exp (-‖x₀ - 0‖ ^ 2 / (2 * (1 / 2) ^ 2)) = Real.exp (-1 / 2)
    rw [sub_zero, norm_sq_pt1]; congr 1; norm_num
  have hφ1_x₁ : φ 1 x₁ = α₁ := by
    change Real.exp (-‖x₁ - 0‖ ^ 2 / (2 * (1 / 2) ^ 2)) = Real.exp (-1 / 2)
    rw [sub_zero, norm_sq_pt1]; congr 1; norm_num
  have hι_φ0 : ι (φ 0) = g₀ :=
    lpLinearLift_of_memLp (volume.restrict Ω) (memLp_euclideanGaussianFeature 0 1)
  have hι_φ1 : ι (φ 1) = g₁ :=
    lpLinearLift_of_memLp (volume.restrict Ω) (memLp_euclideanGaussianFeature 0 (1 / 2))
  have hι_ae : ∀ u : EuclideanSpace ℝ (Fin 1) → ℝ, MemLp u 2 (volume.restrict Ω) →
      (ι u : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[volume.restrict Ω] u :=
    fun u hu ↦ coeFn_lpLinearLift (volume.restrict Ω) hu
  have hli_g : ∀ c₀ c₁ : ℝ, c₀ • g₀ + c₁ • g₁ = 0 → c₀ = 0 ∧ c₁ = 0 := fun c₀ c₁ hsum ↦ by
    let w : EuclideanSpace ℝ (Fin 1) → ℝ := c₀ • φ 0 + c₁ • φ 1
    have hcont : Continuous w :=
      (continuous_const.mul (continuous_euclideanGaussianFeature 0 1)).add
        (continuous_const.mul (continuous_euclideanGaussianFeature 0 (1 / 2)))
    have hw_memLp : MemLp w 2 (volume.restrict Ω) :=
      ((memLp_euclideanGaussianFeature 0 1).const_smul c₀).add
        ((memLp_euclideanGaussianFeature 0 (1 / 2)).const_smul c₁)
    have hιw : ι w = 0 := by
      dsimp only [w]
      rw [map_add, map_smul, map_smul, hι_φ0, hι_φ1, hsum]
    have hae : w =ᵐ[volume.restrict Ω] 0 :=
      (hι_ae w hw_memLp).symm.trans (by rw [hιw]; exact Lp.coeFn_zero ℝ 2 (volume.restrict Ω))
    have h_at_0 : c₀ * φ 0 0 + c₁ * φ 1 0 = 0 :=
      eq_zero_on_ball_of_ae_restrict_closedBall hcont hae h0_ball
    have h_at_x₁ : c₀ * φ 0 x₁ + c₁ * φ 1 x₁ = 0 :=
      eq_zero_on_ball_of_ae_restrict_closedBall hcont hae hx₁_ball
    rw [hφ0_0, hφ1_0, mul_one, mul_one] at h_at_0
    rw [hφ0_x₁, hφ1_x₁] at h_at_x₁
    have hc₁ : c₁ = -c₀ := eq_neg_of_add_eq_zero_right h_at_0
    have hc₀ : c₀ = 0 := by
      have hlin : c₀ * (α₀ - α₁) = 0 := by rw [hc₁] at h_at_x₁; linear_combination h_at_x₁
      exact (mul_eq_zero.mp hlin).resolve_right hα_sub_ne
    exact ⟨hc₀, by linarith⟩
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hinv_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt two_pos.le]; ring
  have hA00 : weightedFeatureMatrix Q φ 0 0 = α₀ := by
    rw [weightedFeatureMatrix_apply]; dsimp [Q]; rw [Real.sqrt_one, one_mul, hφ0_x₀]
  have hA01 : weightedFeatureMatrix Q φ 0 1 = α₁ := by
    rw [weightedFeatureMatrix_apply]; dsimp [Q]; rw [Real.sqrt_one, one_mul, hφ1_x₀]
  have hA10 : weightedFeatureMatrix Q φ 1 0 = α₀ := by
    rw [weightedFeatureMatrix_apply]; dsimp [Q]; rw [Real.sqrt_one, one_mul, hφ0_x₁]
  have hA11 : weightedFeatureMatrix Q φ 1 1 = α₁ := by
    rw [weightedFeatureMatrix_apply]; dsimp [Q]; rw [Real.sqrt_one, one_mul, hφ1_x₁]
  have hperm1 : (1 : Equiv.Perm (Fin 2)).permMatrix ℝ = 1 := by
    ext r s; simp [Equiv.Perm.permMatrix, Matrix.one_apply]
  have hcpqr : IsThinCPQR (weightedFeatureMatrix Q φ) 1 Q_qr R := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.isUnitaryCols_iff]
      refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
        Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩)
      · rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply, Fin.sum_univ_two]
        dsimp [Q_qr]; rw [hinv_sq]; norm_num
      · rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.one_apply_ne (by decide)]
        dsimp [Q_qr]; ring
      · rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.one_apply_ne (by decide)]
        dsimp [Q_qr]; ring
      · rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply, Fin.sum_univ_two]
        dsimp [Q_qr]; rw [neg_mul_neg, hinv_sq]; norm_num
    · refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
        Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;> intro hji <;> simp at hji ⊢
      dsimp [R]
    · exact Fin.forall_fin_two.mpr
        ⟨by dsimp [R]; exact mul_nonneg (Real.sqrt_nonneg 2) hα₀_pos.le, by dsimp [R]; norm_num⟩
    · refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
        Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;> intro hkj
      · rw [Fin.sum_univ_two]; dsimp [R]; norm_num
      · rw [Fin.sum_univ_two]; dsimp [R]
        simp only [zero_pow two_ne_zero, add_zero]
        exact sq_le_sq.mpr (by
          rw [abs_of_pos (mul_pos (Real.sqrt_pos.mpr two_pos) hα₁_pos),
            abs_of_pos (mul_pos (Real.sqrt_pos.mpr two_pos) hα₀_pos)]
          exact mul_le_mul_of_nonneg_left hα₁_lt_α₀.le (Real.sqrt_nonneg 2))
      · exact absurd hkj (by decide)
      · rw [Fin.sum_univ_two]; dsimp [R]; norm_num
    · refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
        Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
      · rw [hperm1, Matrix.mul_one, Matrix.mul_apply, Fin.sum_univ_two]
        dsimp [Q_qr, R]
        rw [mul_zero, add_zero, ← mul_assoc, inv_mul_cancel₀ hsqrt2_ne, one_mul]
        first | exact hA00 | exact hA01 | exact hA10 | exact hA11
  have hK_dim : ∀ {τ : ℝ}, 0 < τ → τ ≤ 1 → cpqrEffectiveDim R τ = 1 := fun {τ} hτ0 hτ1 ↦ by
    have hR00_pos : 0 < R 0 0 := by dsimp [R]; exact mul_pos (Real.sqrt_pos.mpr two_pos) hα₀_pos
    have h0_mem : (0 : Fin 2) ∈ cpqrThresholdSet R τ := zero_mem_cpqrThresholdSet hR00_pos.ne' hτ1
    have h1_not : (1 : Fin 2) ∉ cpqrThresholdSet R τ := by
      rw [mem_cpqrThresholdSet_iff]
      have hR11 : R 1 1 = 0 := rfl
      rw [hR11, abs_zero, zero_div]
      exact not_le.mpr hτ0
    have hset_eq : cpqrThresholdSet R τ = {0} := by
      ext k; rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
      · simp [h0_mem]
      · simp [h1_not]
    rw [cpqrEffectiveDim_eq_max_add_one hR00_pos.ne' hτ1]
    have hmax : (cpqrThresholdSet R τ).max' (cpqrThresholdSet_nonempty hR00_pos.ne' hτ1) = 0 := by
      have hm := Finset.max'_mem (cpqrThresholdSet R τ) (cpqrThresholdSet_nonempty hR00_pos.ne' hτ1)
      have hm0 : (cpqrThresholdSet R τ).max' (cpqrThresholdSet_nonempty hR00_pos.ne' hτ1) ∈
          ({0} : Finset (Fin 2)) := hset_eq ▸ hm
      exact Finset.mem_singleton.mp hm0
    rw [hmax]; rfl
  have hlead : sqrtWeightMatrix Q * featureMatrix Q φ * P_K = Q_K * R_K := by
    rw [← weightedFeatureMatrix_def]
    refine Matrix.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    · intro k; rw [Subsingleton.elim k 0]
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one]
      dsimp [P_K, Q_K, R_K]
      rw [mul_one, mul_zero, add_zero, ← mul_assoc, inv_mul_cancel₀ hsqrt2_ne, one_mul]
      first | exact hA00 | exact hA10
  have hR_K_unit : IsUnit R_K := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, isUnit_iff_ne_zero]
    exact mul_ne_zero hsqrt2_ne hα₀_pos.ne'
  have hT_eq : sqrtWeightMatrix Q * featureMatrix Q φ * T = Q_K := by
    simpa only [careBasisMatrix_def, Matrix.mul_assoc] using
      sqrtWeightMatrix_mul_careBasisMatrix Q φ hlead hR_K_unit
  have hQK_cols : Q_K.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_apply, Fin.sum_univ_two]
    dsimp [Q_K]
    rw [hinv_sq]; norm_num
  have hmass : careMassMatrix Q (careBasisMatrix (featureMatrix Q φ) T) = 1 := by
    have hmul : sqrtWeightMatrix Q * careBasisMatrix (featureMatrix Q φ) T = Q_K := by
      rw [careBasisMatrix_def, ← Matrix.mul_assoc, hT_eq]
    rw [careMassMatrix_eq_transpose_mul_self, hmul]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp hQK_cols
  have hnot_inj : ¬ IsNodalSamplingInjective Q φ ι := by
    intro hinj
    let v : EuclideanSpace ℝ (Fin 1) → ℝ := α₁ • φ 0 - α₀ • φ 1
    have hv_mem : v ∈ Submodule.span ℝ (Set.range φ) :=
      Submodule.sub_mem _ (Submodule.smul_mem _ α₁ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ α₀ (Submodule.subset_span ⟨1, rfl⟩))
    have hv_quad : quadNorm Q v = 0 := by
      rw [← norm_weightedEvalVec, norm_eq_zero]
      refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · rw [weightedEvalVec_apply]; dsimp [Q, v]; rw [Real.sqrt_one, hφ0_x₀, hφ1_x₀]; ring
      · rw [weightedEvalVec_apply]; dsimp [Q, v]; rw [Real.sqrt_one, hφ0_x₁, hφ1_x₁]; ring
    have hv_ι_zero : ‖ι v‖ = 0 := hinj v hv_mem hv_quad
    have hι_v : α₁ • g₀ + (-α₀) • g₁ = 0 := by
      have h0 : ι v = 0 := norm_eq_zero.mp hv_ι_zero
      dsimp only [v] at h0
      rw [map_sub, map_smul, map_smul, hι_φ0, hι_φ1] at h0
      rw [neg_smul, ← sub_eq_add_neg]
      exact h0
    exact hα₁_pos.ne' (hli_g α₁ (-α₀) hι_v).1
  have htop : samplingLiftENNReal Q φ ι = ⊤ :=
    samplingLiftENNReal_eq_top_of_not_injective Q φ ι hnot_inj
  have htail_mat : (1 - Q_K * Q_Kᵀ) * weightedFeatureMatrix Q φ = 0 := by
    let P_perp : Matrix (Fin 2) (Fin 2) ℝ := 1 - Q_K * Q_Kᵀ
    have h1sub : ∀ i j : Fin 2, P_perp i j = if i = j then (1 / 2 : ℝ) else -1 / 2 := by
      refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
        Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩ <;>
      · dsimp only [P_perp]
        rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one]; dsimp [Q_K]
        rw [hinv_sq]; norm_num
    change P_perp * weightedFeatureMatrix Q φ = 0
    refine Matrix.ext (Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩) <;>
    · rw [Matrix.mul_apply, Fin.sum_univ_two, h1sub, h1sub]
      simp only [↓reduceIte, Fin.isValue, one_ne_zero, zero_ne_one, hA00, hA01, hA10, hA11,
        Matrix.zero_apply]
      ring
  have htail : qrTailBound Q_K (weightedFeatureMatrix Q φ) = 0 := by
    rw [qrTailBound_def, htail_mat, norm_zero]
  let a₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have ha₁_fun : (fun y ↦ ∑ j : Fin 2, a₁.ofLp j * φ j y) = φ 1 := by
    ext y; rw [Fin.sum_univ_two]; simp [a₁]
  have happrox_zero : careApproxBound Q Q_K φ ι g₁ = 0 := by
    refine le_antisymm ?_ (Real.iInf_nonneg fun a ↦ add_nonneg (norm_nonneg _)
      (mul_nonneg (mul_nonneg (samplingLift_nonneg Q φ ι)
        (by rw [htail])) (norm_nonneg _)))
    rw [careApproxBound_def]
    refine (ciInf_le ⟨0, fun _ ⟨a, ha⟩ ↦ ha ▸ add_nonneg (norm_nonneg _)
      (mul_nonneg (mul_nonneg (samplingLift_nonneg Q φ ι)
        (by rw [htail])) (norm_nonneg _))⟩ a₁).trans_eq ?_
    rw [ha₁_fun, hι_φ1, sub_self, norm_zero, htail, mul_zero, zero_mul, add_zero]
  have henn_zero : (⨅ a : EuclideanSpace ℝ (Fin 2),
      ENNReal.ofReal ‖g₁ - ι (fun y ↦ ∑ j : Fin 2, a.ofLp j * φ j y)‖ +
        samplingLiftENNReal Q φ ι *
          ENNReal.ofReal (qrTailBound Q_K (weightedFeatureMatrix Q φ)) *
          ENNReal.ofReal ‖a‖) = 0 := by
    refine nonpos_iff_eq_zero.mp ((iInf_le _ a₁).trans_eq ?_)
    rw [ha₁_fun, hι_φ1, sub_self, norm_zero, htail, ENNReal.ofReal_zero, mul_zero, zero_mul,
      add_zero]
  have hT10 : T 1 0 = 0 := by
    dsimp only [T]
    rw [careTransform_def, Matrix.mul_apply, Fin.sum_univ_one]; dsimp [P_K]; ring
  have hg₁_ne : ∀ c : ℝ, c • g₀ ≠ g₁ := fun c hc ↦ by
    have heq : c • g₀ + (-1 : ℝ) • g₁ = 0 := by rw [hc, neg_one_smul, add_neg_cancel]
    exact neg_ne_zero.mpr one_ne_zero (hli_g c (-1) heq).2
  have hinf_pos : 0 < (⨅ v_K : careSpace φ T, ‖g₁ - ι v_K.1‖) :=
    inf_norm_sub_careSpace_pos_of_rank1 hT10 ι hι_φ0 hg₁_ne
  exact ⟨hΩ_int, hnodes_mem, hnodes_inj, hι_ae, hcpqr, hK_dim, hT_eq, hmass, hnot_inj, htop,
    htail, happrox_zero, henn_zero, hinf_pos⟩

end NonInjectiveCounterexample

end CARETruncationEstimate

end Papers.arxiv_2608_25300
