module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Lin, Laura P. Schaposnik, "TAPS:
   Target-Aware Permanent Sampling for Graph Diffusion", arXiv:2609.37247,
   https://arxiv.org/abs/2609.37247. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37247.GraphDiffusion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Target Recovery and Full-State Lower Bounds for TAPS

This module formalizes repeated-measurement observation blocks `R_v`, stacked observation matrices
`B_S`, the linear target functional `F_{τ,c}(x_0)` and retained target direction `g_{τ,c}`, exact
noiseless target recovery (Proposition 2.1), isotropic noisy worst-case mean squared error,
normalized target-span error `e_{\mathrm{tar}}(S)`, and eigenvalue-multiplicity and rank lower
bounds for full-state identification (Proposition 2.2).

## Main declarations

- **Observation blocks and stacked measurement matrices**:
  - `obsBlock`, `obsMatrix`, `transpose_obsMatrix_mul_self`,
    `obsBlock_mulVec_eq_diffuse`, `obsMatrix_mulVec_eq_diffuse`: repeated-observation blocks `R_v`
    and stacked measurement matrix `B_S` satisfying `B_S α = y` in the noiseless regime.
- **Target functional and retained target direction**:
  - `targetFunctional`, `targetDir`, `targetFunctional_mulVec_eq_dotProduct_targetDir`,
    `inv_card_le_norm_sq_targetDir`, `targetDir_ne_zero`,
    `inv_card_le_norm_sq_targetDir_retainedModes`, `targetDir_retainedModes_ne_zero`: future-time
    weighted target `F_{τ,c}(x_0) = cᵀ x(τ) = g_{τ,c}ᵀ α` and lower bound `‖g_{τ,c}‖_2^2 ≥ 1 / |V|`
    on connected networks.
- **Exact target recovery and worst-case noisy MSE (Proposition 2.1)**:
  - `linear_estimator_noiseless_error`, `exact_target_recovery_iff`,
    `exact_target_recovery_iff_exists_weights`, `noisy_linear_worst_case_mse`: exact recovery
    characterization `g_{τ,c} ∈ \mathrm{range}(B_Sᵀ)` and isotropic noisy worst-case MSE
    `‖B_Sᵀ w - g‖_2^2 + σ^2 ‖w‖_2^2`.
- **Normalized target-span error and full-state lower bounds (Proposition 2.2)**:
  - `targetSpanError`, `targetSpanError_nonneg`, `targetSpanError_eq_zero_of_mem_range`:
    normalized target-span residual `e_{\mathrm{tar}}(S)`.
  - `eigMultiplicity`, `maxEigMultiplicity`, `obsBlockEigSpace`, `obsMatrixEigSpace`,
    `obsBlockEigSpace_eq_vecMulVec`, `rank_obsBlockEigSpace_le_one`,
    `rank_obsMatrixEigSpace_le_card`, `card_ge_ceil_div_of_injective`,
    `card_ge_maxEigMultiplicity_of_injective`, `full_state_lower_bounds`: rank-one eigenspace
    block structure and full-state lower bound `|S| ≥ \max(\lceil K / r \rceil, \mu_{\max})`.

## Source correspondence

- Section 2.1 (`\label{sec:model}` of `arXiv:2609.37247`):
  - `\label{rv}` and `\label{bs}`: `obsBlock`, `obsMatrix`, `transpose_obsMatrix_mul_self`,
    `obsBlock_mulVec_eq_diffuse`, `obsMatrix_mulVec_eq_diffuse`.
- Section 2.2 (`\label{sec:target}` of `arXiv:2609.37247`):
  - `\label{gt}`: `targetFunctional`, `targetDir`,
    `targetFunctional_mulVec_eq_dotProduct_targetDir`.
  - Proposition 2.1: `linear_estimator_noiseless_error`,
    `exact_target_recovery_iff`, `exact_target_recovery_iff_exists_weights`.
  - `\label{etar}`: `targetSpanError`, `targetSpanError_nonneg`,
    `targetSpanError_eq_zero_of_mem_range`.
  - `\label{mumax}` and Proposition 2.2: `eigMultiplicity`,
    `maxEigMultiplicity`, `obsBlockEigSpace`, `obsMatrixEigSpace`,
    `obsBlockEigSpace_eq_vecMulVec`, `rank_obsBlockEigSpace_le_one`,
    `rank_obsMatrixEigSpace_le_card`, `card_ge_ceil_div_of_injective`,
    `card_ge_maxEigMultiplicity_of_injective`, `full_state_lower_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2609_37247

open ElectricalNetwork

/-! ### 1. Observation Blocks and Stacked Measurement Matrices -/

section ObservationBlocks

variable {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ) (lam : Fin K → ℝ) (𝒯 : Finset ℝ)

/-- Repeated-observation block `R_v ∈ ℝ^{|𝒯| × K}` contributed by a single permanent sensor
location `v` over observation times `𝒯`, with `(t, ℓ)`-entry `e^{-t λ_ℓ} U_K(v, ℓ)`. -/
noncomputable def obsBlock (v : V) : Matrix 𝒯 (Fin K) ℝ :=
  Matrix.of fun (t : 𝒯) ℓ ↦ Real.exp (-(t : ℝ) * lam ℓ) * U_K v ℓ

/-- Definitional expansion of `obsBlock`. -/
theorem obsBlock_def (v : V) :
    obsBlock U_K lam 𝒯 v = Matrix.of fun (t : 𝒯) ℓ ↦ Real.exp (-(t : ℝ) * lam ℓ) * U_K v ℓ := rfl

/-- Entry `(t, ℓ)` of the single-site observation block `obsBlock U_K lam 𝒯 v`. -/
@[simp, grind =]
theorem obsBlock_apply (v : V) (t : 𝒯) (ℓ : Fin K) :
    obsBlock U_K lam 𝒯 v t ℓ = Real.exp (-(t : ℝ) * lam ℓ) * U_K v ℓ := rfl

/-- Stacked observation matrix `B_S ∈ ℝ^{(|S| · |𝒯|) × K}` formed by stacking the single-site
blocks `obsBlock U_K lam 𝒯 v` for `v ∈ S`. -/
noncomputable def obsMatrix (S : Finset V) : Matrix (S × 𝒯) (Fin K) ℝ :=
  Matrix.of fun p ℓ ↦ obsBlock U_K lam 𝒯 p.1.1 p.2 ℓ

/-- Definitional expansion of `obsMatrix`. -/
theorem obsMatrix_def (S : Finset V) :
    obsMatrix U_K lam 𝒯 S = Matrix.of fun p ℓ ↦ obsBlock U_K lam 𝒯 p.1.1 p.2 ℓ := rfl

/-- Entry `((v, t), ℓ)` of the stacked observation matrix `obsMatrix U_K lam 𝒯 S`. -/
@[simp, grind =]
theorem obsMatrix_apply (S : Finset V) (p : S × 𝒯) (ℓ : Fin K) :
    obsMatrix U_K lam 𝒯 S p ℓ = obsBlock U_K lam 𝒯 p.1.1 p.2 ℓ := rfl

/-- Additive Gram decomposition `B_Sᵀ B_S = ∑_{v ∈ S} R_vᵀ R_v` across permanent locations. -/
theorem transpose_obsMatrix_mul_self (S : Finset V) :
    (obsMatrix U_K lam 𝒯 S)ᵀ * obsMatrix U_K lam 𝒯 S =
      ∑ v ∈ S, (obsBlock U_K lam 𝒯 v)ᵀ * obsBlock U_K lam 𝒯 v := by
  ext i j
  rw [← Finset.sum_coe_sort]
  simp [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

/-- On a retained eigenbasis `L U_K = U_K \mathrm{diag}(lam)`, multiplying `obsBlock U_K lam 𝒯 v`
by modal coordinates `α` reproduces the diffused state at vertex `v` across all times `t ∈ 𝒯`. -/
theorem obsBlock_mulVec_eq_diffuse [Fintype V] [DecidableEq V] {N : ResistorNetwork V}
    {U_K : Matrix V (Fin K) ℝ} {lam : Fin K → ℝ}
    (hLU : N.laplacianMatrix * U_K = U_K * Matrix.diagonal lam) (𝒯 : Finset ℝ) (v : V)
    (α : Fin K → ℝ) (t : 𝒯) :
    (obsBlock U_K lam 𝒯 v).mulVec α t = diffuse N (t : ℝ) (U_K.mulVec α) v := by
  rw [diffuse_mulVec_eq hLU]
  simp only [obsBlock_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun ℓ _ ↦ by ring

/-- On a retained eigenbasis `L U_K = U_K \mathrm{diag}(lam)`, the stacked noiseless measurement
vector `(obsMatrix U_K lam 𝒯 S).mulVec α` records `diffuse N t (U_K.mulVec α) v` at every
sensor-time pair `(v, t) ∈ S × 𝒯`. -/
theorem obsMatrix_mulVec_eq_diffuse [Fintype V] [DecidableEq V] {N : ResistorNetwork V}
    {U_K : Matrix V (Fin K) ℝ} {lam : Fin K → ℝ}
    (hLU : N.laplacianMatrix * U_K = U_K * Matrix.diagonal lam) (𝒯 : Finset ℝ) (S : Finset V)
    (α : Fin K → ℝ) (p : S × 𝒯) :
    (obsMatrix U_K lam 𝒯 S).mulVec α p = diffuse N (p.2 : ℝ) (U_K.mulVec α) p.1.1 := by
  simpa [Matrix.mulVec, dotProduct] using obsBlock_mulVec_eq_diffuse hLU 𝒯 p.1.1 α p.2

end ObservationBlocks

/-! ### 2. Target Functional and Retained Target Direction -/

section TargetDirection

variable {V : Type*} [Fintype V]

/-- Linear target functional `F_{τ,c}(x_0) = cᵀ x(τ)` evaluating a spatial weighting `c : V → ℝ`
against the diffused state `x(τ) = e^{-τ L_N} x_0` at horizon `τ`. -/
noncomputable def targetFunctional [DecidableEq V] (N : ResistorNetwork V) (τ : ℝ)
    (c x₀ : V → ℝ) : ℝ :=
  c ⬝ᵥ diffuse N τ x₀

/-- Definitional expansion of `targetFunctional`. -/
theorem targetFunctional_def [DecidableEq V] (N : ResistorNetwork V) (τ : ℝ) (c x₀ : V → ℝ) :
    targetFunctional N τ c x₀ = c ⬝ᵥ diffuse N τ x₀ := rfl

/-- Retained target direction `g_{τ,c} = e^{-τ Λ_K} U_Kᵀ c ∈ ℝ^K`. -/
noncomputable def targetDir {K : ℕ} (U_K : Matrix V (Fin K) ℝ) (lam : Fin K → ℝ) (τ : ℝ)
    (c : V → ℝ) : Fin K → ℝ :=
  (Matrix.diagonal fun ℓ ↦ Real.exp (-τ * lam ℓ)).mulVec (U_Kᵀ.mulVec c)

/-- Definitional expansion of `targetDir`. -/
theorem targetDir_def {K : ℕ} (U_K : Matrix V (Fin K) ℝ) (lam : Fin K → ℝ) (τ : ℝ)
    (c : V → ℝ) :
    targetDir U_K lam τ c =
      (Matrix.diagonal fun ℓ ↦ Real.exp (-τ * lam ℓ)).mulVec (U_Kᵀ.mulVec c) := rfl

/-- Coordinate `ℓ` of the retained target direction `targetDir U_K lam τ c`. -/
@[simp, grind =]
theorem targetDir_apply {K : ℕ} (U_K : Matrix V (Fin K) ℝ) (lam : Fin K → ℝ) (τ : ℝ)
    (c : V → ℝ) (ℓ : Fin K) :
    targetDir U_K lam τ c ℓ = Real.exp (-τ * lam ℓ) * (U_Kᵀ.mulVec c) ℓ := by
  simp [targetDir_def, Matrix.mulVec_diagonal]

/-- On a retained eigenbasis `L U_K = U_K \mathrm{diag}(lam)`, the target functional on a retained
state `x_0 = U_K α` equals the inner product `g_{τ,c}ᵀ α`. -/
theorem targetFunctional_mulVec_eq_dotProduct_targetDir [DecidableEq V] {N : ResistorNetwork V}
    {K : ℕ} {U_K : Matrix V (Fin K) ℝ} {lam : Fin K → ℝ}
    (hLU : N.laplacianMatrix * U_K = U_K * Matrix.diagonal lam) (τ : ℝ) (c : V → ℝ)
    (α : Fin K → ℝ) :
    targetFunctional N τ c (U_K.mulVec α) = targetDir U_K lam τ c ⬝ᵥ α := by
  rw [targetFunctional_def, diffuse_mulVec_eq hLU, Matrix.dotProduct_mulVec,
    Matrix.dotProduct_mulVec, targetDir_def, ← Matrix.mulVec_transpose,
    ← Matrix.mulVec_transpose, Matrix.diagonal_transpose]

private lemma col_unit_of_transpose_mul_self {K : ℕ} {U_K : Matrix V (Fin K) ℝ}
    (hU : U_Kᵀ * U_K = 1) (ℓ : Fin K) :
    (fun v ↦ U_K v ℓ) ⬝ᵥ (fun v ↦ U_K v ℓ) = 1 := by
  have h := congrFun (congrFun hU ℓ) ℓ
  simpa [Matrix.mul_apply, dotProduct] using h

private lemma laplacianMatrix_mulVec_col [DecidableEq V] {N : ResistorNetwork V} {K : ℕ}
    {U_K : Matrix V (Fin K) ℝ} {lam : Fin K → ℝ}
    (hLU : N.laplacianMatrix * U_K = U_K * Matrix.diagonal lam) (ℓ : Fin K) :
    N.laplacianMatrix.mulVec (fun v ↦ U_K v ℓ) = lam ℓ • fun v ↦ U_K v ℓ := by
  funext v
  have h := congrFun (congrFun hLU v) ℓ
  rw [Matrix.mul_diagonal] at h
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using h

/-- On a connected network, when `1 ≤ K`, `U_K` has orthonormal eigen-columns with `lam 0 = 0`,
and `∑ v, c v = 1`, the squared Euclidean norm of `g_{τ,c}` is at least `|V|⁻¹`. -/
theorem inv_card_le_norm_sq_targetDir [DecidableEq V] {N : ResistorNetwork V} (hN : N.Connected)
    {K : ℕ} (hK : 1 ≤ K) {U_K : Matrix V (Fin K) ℝ} {lam : Fin K → ℝ}
    (hU : U_Kᵀ * U_K = 1) (hLU : N.laplacianMatrix * U_K = U_K * Matrix.diagonal lam)
    (hlam0 : lam ⟨0, hK⟩ = 0) (τ : ℝ) {c : V → ℝ} (hc : ∑ v : V, c v = 1) :
    (Fintype.card V : ℝ)⁻¹ ≤ ‖WithLp.toLp 2 (targetDir U_K lam τ c)‖ ^ 2 := by
  let ℓ₀ : Fin K := ⟨0, hK⟩
  let φ₀ : V → ℝ := fun v ↦ U_K v ℓ₀
  have hunit : φ₀ ⬝ᵥ φ₀ = 1 := col_unit_of_transpose_mul_self hU ℓ₀
  have hLφ₀ : N.laplacianMatrix.mulVec φ₀ = 0 := by
    rw [laplacianMatrix_mulVec_col hLU ℓ₀, hlam0, zero_smul]
  have hsq : (φ₀ ⬝ᵥ c) ^ 2 = (Fintype.card V : ℝ)⁻¹ := by
    rw [sq_dotProduct_of_laplacianMatrix_mulVec_eq_zero hN hLφ₀ hunit c, hc, one_pow, one_div]
  have hg₀ : targetDir U_K lam τ c ℓ₀ = φ₀ ⬝ᵥ c := by
    simp [targetDir_apply, hlam0, ℓ₀, φ₀, Matrix.mulVec, dotProduct]
  calc (Fintype.card V : ℝ)⁻¹
      = (targetDir U_K lam τ c ℓ₀) ^ 2 := by rw [hg₀, hsq]
    _ ≤ ∑ ℓ : Fin K, (targetDir U_K lam τ c ℓ) ^ 2 :=
        Finset.single_le_sum (fun ℓ _ ↦ sq_nonneg _) (Finset.mem_univ ℓ₀)
    _ = ‖WithLp.toLp 2 (targetDir U_K lam τ c)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]

/-- Under the hypotheses of `inv_card_le_norm_sq_targetDir`, the retained target direction
`targetDir U_K lam τ c` is nonzero. -/
theorem targetDir_ne_zero [DecidableEq V] {N : ResistorNetwork V} (hN : N.Connected)
    {K : ℕ} (hK : 1 ≤ K) {U_K : Matrix V (Fin K) ℝ} {lam : Fin K → ℝ}
    (hU : U_Kᵀ * U_K = 1) (hLU : N.laplacianMatrix * U_K = U_K * Matrix.diagonal lam)
    (hlam0 : lam ⟨0, hK⟩ = 0) (τ : ℝ) {c : V → ℝ} (hc : ∑ v : V, c v = 1) :
    targetDir U_K lam τ c ≠ 0 := by
  intro hzero
  have hle := inv_card_le_norm_sq_targetDir hN hK hU hLU hlam0 τ hc
  rw [hzero, WithLp.toLp_zero, norm_zero, sq, mul_zero] at hle
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (card_pos_of_connected hN))
  linarith

/-- Specialization of `inv_card_le_norm_sq_targetDir` to the canonical `K`-mode truncation
`(retainedModes N K hK, retainedEigenvalues N K hK)`. -/
theorem inv_card_le_norm_sq_targetDir_retainedModes [DecidableEq V] {N : ResistorNetwork V}
    (hN : N.Connected) {K : ℕ} (hK_pos : 1 ≤ K) (hK : K ≤ Fintype.card V) (τ : ℝ)
    {c : V → ℝ} (hc : ∑ v : V, c v = 1) :
    (Fintype.card V : ℝ)⁻¹ ≤
      ‖WithLp.toLp 2 (targetDir (retainedModes N K hK) (retainedEigenvalues N K hK) τ c)‖ ^ 2 :=
  inv_card_le_norm_sq_targetDir hN hK_pos
    (isRetainedEigenbasis_retainedModes N hK).transpose_mul_self
    (isRetainedEigenbasis_retainedModes N hK).laplacianMatrix_mul
    (retainedEigenvalues_zero_of_connected hN hK_pos hK) τ hc

/-- On a connected network with `1 ≤ K ≤ |V|` and `∑ v, c v = 1`, the canonical retained target
direction `targetDir (retainedModes N K hK) (retainedEigenvalues N K hK) τ c` is nonzero. -/
theorem targetDir_retainedModes_ne_zero [DecidableEq V] {N : ResistorNetwork V}
    (hN : N.Connected) {K : ℕ} (hK_pos : 1 ≤ K) (hK : K ≤ Fintype.card V) (τ : ℝ)
    {c : V → ℝ} (hc : ∑ v : V, c v = 1) :
    targetDir (retainedModes N K hK) (retainedEigenvalues N K hK) τ c ≠ 0 :=
  targetDir_ne_zero hN hK_pos
    (isRetainedEigenbasis_retainedModes N hK).transpose_mul_self
    (isRetainedEigenbasis_retainedModes N hK).laplacianMatrix_mul
    (retainedEigenvalues_zero_of_connected hN hK_pos hK) τ hc

end TargetDirection

/-! ### 3. Exact Target Recovery (Proposition 2.1) and Noisy Linear MSE -/

section ExactRecovery

variable {V : Type*} {K : ℕ}

/-- Noiseless estimation error identity `wᵀ (B_S α) - g_{τ,c}ᵀ α = (B_Sᵀ w - g_{τ,c})ᵀ α`. -/
theorem linear_estimator_noiseless_error [Fintype V] (U_K : Matrix V (Fin K) ℝ) (lam : Fin K → ℝ)
    (𝒯 : Finset ℝ) (S : Finset V) (τ : ℝ) (c : V → ℝ) (w : S × 𝒯 → ℝ) (α : Fin K → ℝ) :
    w ⬝ᵥ (obsMatrix U_K lam 𝒯 S).mulVec α - targetDir U_K lam τ c ⬝ᵥ α =
      ((obsMatrix U_K lam 𝒯 S)ᵀ.mulVec w - targetDir U_K lam τ c) ⬝ᵥ α := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, ← sub_dotProduct]

/-- Proposition 2.1 (second equivalence): exact noiseless recovery holds for every `α ∈ ℝ^K` if
and only if there exist weights `w : S × 𝒯 → ℝ` with `B_Sᵀ w = g_{τ,c}`. -/
theorem exact_target_recovery_iff_exists_weights [Fintype V] (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (S : Finset V) (τ : ℝ) (c : V → ℝ) :
    (∃ w : S × 𝒯 → ℝ, ∀ α : Fin K → ℝ,
      w ⬝ᵥ (obsMatrix U_K lam 𝒯 S).mulVec α = targetDir U_K lam τ c ⬝ᵥ α) ↔
      ∃ w : S × 𝒯 → ℝ, (obsMatrix U_K lam 𝒯 S)ᵀ.mulVec w = targetDir U_K lam τ c := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    funext ℓ
    have hℓ := hw (Pi.single ℓ 1)
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at hℓ
    simpa [dotProduct_single] using hℓ
  · rintro ⟨w, hw⟩
    refine ⟨w, fun α ↦ ?_⟩
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hw]

/-- Proposition 2.1: in the noiseless setting, a linear estimator
`\widehat F = wᵀ y` recovers `F_{τ,c}(x_0)` for every `α ∈ ℝ^K` if and only if
`g_{τ,c} ∈ \mathrm{range}(B_Sᵀ)`. -/
theorem exact_target_recovery_iff [Fintype V] (U_K : Matrix V (Fin K) ℝ) (lam : Fin K → ℝ)
    (𝒯 : Finset ℝ) (S : Finset V) (τ : ℝ) (c : V → ℝ) :
    (∃ w : S × 𝒯 → ℝ, ∀ α : Fin K → ℝ,
      w ⬝ᵥ (obsMatrix U_K lam 𝒯 S).mulVec α = targetDir U_K lam τ c ⬝ᵥ α) ↔
      targetDir U_K lam τ c ∈ LinearMap.range (obsMatrix U_K lam 𝒯 S)ᵀ.mulVecLin := by
  rw [exact_target_recovery_iff_exists_weights, LinearMap.mem_range]
  rfl

/-- Under zero-mean isotropic measurement noise `\mathrm{Cov}(ε) = σ^2 I`, the worst-case mean
squared error of a linear estimator `w` over `‖α‖_2 ≤ 1` equals `‖B_Sᵀ w - g‖_2^2 + σ^2 ‖w‖_2^2`. -/
theorem noisy_linear_worst_case_mse (U_K : Matrix V (Fin K) ℝ) (lam : Fin K → ℝ)
    (𝒯 : Finset ℝ) (S : Finset V) (g : Fin K → ℝ) (w : S × 𝒯 → ℝ) (σ : ℝ) :
    sSup {((w ⬝ᵥ (obsMatrix U_K lam 𝒯 S).mulVec α - g ⬝ᵥ α) ^ 2 +
        σ ^ 2 * ‖WithLp.toLp 2 w‖ ^ 2) |
      (α : Fin K → ℝ) (_ : ‖WithLp.toLp 2 α‖ ≤ 1)} =
      ‖WithLp.toLp 2 ((obsMatrix U_K lam 𝒯 S)ᵀ.mulVec w - g)‖ ^ 2 +
        σ ^ 2 * ‖WithLp.toLp 2 w‖ ^ 2 := by
  set B := obsMatrix U_K lam 𝒯 S
  set r : Fin K → ℝ := Bᵀ.mulVec w - g
  set C : ℝ := σ ^ 2 * ‖WithLp.toLp 2 w‖ ^ 2
  set E : Set ℝ :=
    {((w ⬝ᵥ B.mulVec α - g ⬝ᵥ α) ^ 2 + C) | (α : Fin K → ℝ) (_ : ‖WithLp.toLp 2 α‖ ≤ 1)}
  have hdot : ∀ α : Fin K → ℝ, w ⬝ᵥ B.mulVec α - g ⬝ᵥ α =
      inner ℝ (WithLp.toLp 2 r) (WithLp.toLp 2 α) := by
    intro α
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← sub_dotProduct, PiLp.inner_apply]
    simp [r, dotProduct, mul_comm]
  have hne : E.Nonempty := by
    refine ⟨(w ⬝ᵥ B.mulVec 0 - g ⬝ᵥ 0) ^ 2 + C, 0, ?_, rfl⟩
    simp
  have hle_bound : ∀ y ∈ E, y ≤ ‖WithLp.toLp 2 r‖ ^ 2 + C := by
    rintro _ ⟨α, hα, rfl⟩
    rw [hdot α]
    have hcs : |inner ℝ (WithLp.toLp 2 r) (WithLp.toLp 2 α)| ≤
        ‖WithLp.toLp 2 r‖ * ‖WithLp.toLp 2 α‖ := abs_real_inner_le_norm _ _
    have hle : |inner ℝ (WithLp.toLp 2 r) (WithLp.toLp 2 α)| ≤ ‖WithLp.toLp 2 r‖ :=
      hcs.trans (mul_le_of_le_one_right (norm_nonneg _) hα)
    have hsq : inner ℝ (WithLp.toLp 2 r) (WithLp.toLp 2 α) ^ 2 ≤ ‖WithLp.toLp 2 r‖ ^ 2 := by
      nlinarith [abs_nonneg (inner ℝ (WithLp.toLp 2 r) (WithLp.toLp 2 α)),
        sq_abs (inner ℝ (WithLp.toLp 2 r) (WithLp.toLp 2 α))]
    linarith
  have hbdd : BddAbove E := ⟨‖WithLp.toLp 2 r‖ ^ 2 + C, hle_bound⟩
  apply le_antisymm (csSup_le hne hle_bound)
  refine le_csSup hbdd ?_
  by_cases hr : WithLp.toLp 2 r = 0
  · refine ⟨0, by simp, ?_⟩
    rw [hdot 0, hr, inner_zero_left, zero_pow two_ne_zero, norm_zero, zero_pow two_ne_zero]
  · set nr : ℝ := ‖WithLp.toLp 2 r‖
    have hnr : 0 < nr := norm_pos_iff.mpr hr
    set α₀ : Fin K → ℝ := nr⁻¹ • r
    have hα₀_lp : WithLp.toLp 2 α₀ = nr⁻¹ • WithLp.toLp 2 r := rfl
    have hα₀_norm : ‖WithLp.toLp 2 α₀‖ ≤ 1 := by
      rw [hα₀_lp, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnr.le), inv_mul_cancel₀ hnr.ne']
    refine ⟨α₀, hα₀_norm, ?_⟩
    rw [hdot α₀, hα₀_lp, inner_smul_right, real_inner_self_eq_norm_sq]
    change (nr⁻¹ * nr ^ 2) ^ 2 + C = nr ^ 2 + C
    have hcancel : nr⁻¹ * nr ^ 2 = nr := by
      rw [sq, ← mul_assoc, inv_mul_cancel₀ hnr.ne', one_mul]
    rw [hcancel]

end ExactRecovery

/-! ### 4. Normalized Target-Span Error -/

section TargetSpanError

variable {V : Type*} {K : ℕ}

/-- Normalized target-span residual `e_{\mathrm{tar}}(S) = (\inf_w ‖B_Sᵀ w - g‖_2) / ‖g‖_2`. -/
noncomputable def targetSpanError (U_K : Matrix V (Fin K) ℝ) (lam : Fin K → ℝ)
    (𝒯 : Finset ℝ) (S : Finset V) (g : Fin K → ℝ) : ℝ :=
  (⨅ w : S × 𝒯 → ℝ, ‖WithLp.toLp 2 ((obsMatrix U_K lam 𝒯 S)ᵀ.mulVec w - g)‖) /
    ‖WithLp.toLp 2 g‖

/-- Definitional expansion of `targetSpanError`. -/
theorem targetSpanError_def (U_K : Matrix V (Fin K) ℝ) (lam : Fin K → ℝ)
    (𝒯 : Finset ℝ) (S : Finset V) (g : Fin K → ℝ) :
    targetSpanError U_K lam 𝒯 S g =
      (⨅ w : S × 𝒯 → ℝ, ‖WithLp.toLp 2 ((obsMatrix U_K lam 𝒯 S)ᵀ.mulVec w - g)‖) /
        ‖WithLp.toLp 2 g‖ := rfl

/-- The normalized target-span error `targetSpanError U_K lam 𝒯 S g` is nonnegative. -/
theorem targetSpanError_nonneg (U_K : Matrix V (Fin K) ℝ) (lam : Fin K → ℝ)
    (𝒯 : Finset ℝ) (S : Finset V) (g : Fin K → ℝ) :
    0 ≤ targetSpanError U_K lam 𝒯 S g :=
  div_nonneg (Real.iInf_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg _)

/-- Whenever `g ∈ \mathrm{range}(B_Sᵀ)`, the normalized target-span error vanishes. -/
theorem targetSpanError_eq_zero_of_mem_range (U_K : Matrix V (Fin K) ℝ) (lam : Fin K → ℝ)
    (𝒯 : Finset ℝ) (S : Finset V) {g : Fin K → ℝ}
    (hg : g ∈ LinearMap.range (obsMatrix U_K lam 𝒯 S)ᵀ.mulVecLin) :
    targetSpanError U_K lam 𝒯 S g = 0 := by
  obtain ⟨w₀, hw₀⟩ := hg
  have hw₀' : (obsMatrix U_K lam 𝒯 S)ᵀ.mulVec w₀ = g := hw₀
  have hbdd : BddBelow
      (Set.range fun w : S × 𝒯 → ℝ ↦ ‖WithLp.toLp 2 ((obsMatrix U_K lam 𝒯 S)ᵀ.mulVec w - g)‖) :=
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
  have hle : (⨅ w : S × 𝒯 → ℝ, ‖WithLp.toLp 2 ((obsMatrix U_K lam 𝒯 S)ᵀ.mulVec w - g)‖) ≤ 0 := by
    calc (⨅ w : S × 𝒯 → ℝ, ‖WithLp.toLp 2 ((obsMatrix U_K lam 𝒯 S)ᵀ.mulVec w - g)‖)
        ≤ ‖WithLp.toLp 2 ((obsMatrix U_K lam 𝒯 S)ᵀ.mulVec w₀ - g)‖ := ciInf_le hbdd w₀
      _ = 0 := by rw [hw₀', sub_self, WithLp.toLp_zero, norm_zero]
  have hge : 0 ≤ ⨅ w : S × 𝒯 → ℝ, ‖WithLp.toLp 2 ((obsMatrix U_K lam 𝒯 S)ᵀ.mulVec w - g)‖ :=
    Real.iInf_nonneg fun _ ↦ norm_nonneg _
  rw [targetSpanError_def, le_antisymm hle hge, zero_div]

end TargetSpanError

/-! ### 5. Eigenvalue Multiplicity and Full-State Lower Bounds (Proposition 2.2) -/

section FullStateLowerBounds

/-- Multiplicity `μ_K(μ)` of an eigenvalue `μ` among the retained eigenvalues `lam : Fin K → ℝ`. -/
noncomputable def eigMultiplicity {K : ℕ} (lam : Fin K → ℝ) (μ : ℝ) : ℕ :=
  (Finset.univ.filter fun ℓ : Fin K ↦ lam ℓ = μ).card

/-- Maximum eigenvalue multiplicity `μ_{\max} = \max_\ell \mu_K(\lambda_\ell)` among the retained
eigenvalues `lam : Fin K → ℝ`. -/
noncomputable def maxEigMultiplicity {K : ℕ} (lam : Fin K → ℝ) : ℕ :=
  Finset.univ.sup fun ℓ : Fin K ↦ eigMultiplicity lam (lam ℓ)

/-- Restriction `R_v^{(μ)}` of the single-site observation block `obsBlock U_K lam 𝒯 v` to the
columns whose eigenvalue equals `μ`. -/
noncomputable def obsBlockEigSpace {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (v : V) (μ : ℝ) :
    Matrix 𝒯 {ℓ : Fin K // lam ℓ = μ} ℝ :=
  Matrix.of fun (t : 𝒯) (ℓ : {ℓ : Fin K // lam ℓ = μ}) ↦ obsBlock U_K lam 𝒯 v t ℓ.1

/-- Restriction `B_S^{(μ)}` of the stacked observation matrix `obsMatrix U_K lam 𝒯 S` to the
columns whose eigenvalue equals `μ`. -/
noncomputable def obsMatrixEigSpace {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (S : Finset V) (μ : ℝ) :
    Matrix (S × 𝒯) {ℓ : Fin K // lam ℓ = μ} ℝ :=
  Matrix.of fun (p : S × 𝒯) (ℓ : {ℓ : Fin K // lam ℓ = μ}) ↦ obsMatrix U_K lam 𝒯 S p ℓ.1

/-- Rank-one outer-product factorization
`R_v^{(μ)} = [e^{-t μ}]_{t ∈ 𝒯} [U_K(v, ℓ)]_{λ_ℓ = μ}ᵀ`. -/
theorem obsBlockEigSpace_eq_vecMulVec {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (v : V) (μ : ℝ) :
    obsBlockEigSpace U_K lam 𝒯 v μ =
      Matrix.vecMulVec (fun t : 𝒯 ↦ Real.exp (-(t : ℝ) * μ)) (fun ℓ ↦ U_K v ℓ.1) := by
  ext t ℓ
  simp [obsBlockEigSpace, Matrix.vecMulVec_apply, ℓ.2]

/-- Each single-site eigenspace observation block `R_v^{(μ)}` has rank at most `1`. -/
theorem rank_obsBlockEigSpace_le_one {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (v : V) (μ : ℝ) :
    (obsBlockEigSpace U_K lam 𝒯 v μ).rank ≤ 1 := by
  rw [obsBlockEigSpace_eq_vecMulVec]
  exact Matrix.rank_vecMulVec_le _ _

private lemma rank_add_le_aux {m n : Type*} [Fintype n] (A B : Matrix m n ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.rank, Matrix.mulVecLin_add]
  have h1 := Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  linarith

/-- Because each vertex contributes a rank-`≤ 1` block to `B_S^{(μ)}`, the stacked eigenspace
observation matrix `B_S^{(μ)}` has rank at most `|S|`. -/
theorem rank_obsMatrixEigSpace_le_card {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (S : Finset V) (μ : ℝ) :
    (obsMatrixEigSpace U_K lam 𝒯 S μ).rank ≤ S.card := by
  classical
  let block : S → Matrix (S × 𝒯) {ℓ : Fin K // lam ℓ = μ} ℝ := fun v ↦
    Matrix.vecMulVec (fun p : S × 𝒯 ↦ if p.1 = v then Real.exp (-(p.2 : ℝ) * μ) else 0)
      (fun ℓ ↦ U_K v.1 ℓ.1)
  have hsum : obsMatrixEigSpace U_K lam 𝒯 S μ = ∑ v : S, block v := by
    ext ⟨u, t⟩ ℓ
    simp [obsMatrixEigSpace, block, Matrix.sum_apply, Matrix.vecMulVec_apply, ℓ.2]
  have hrank_sum : ∀ s : Finset S, (∑ v ∈ s, block v).rank ≤ ∑ v ∈ s, (block v).rank := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (rank_add_le_aux _ _).trans (Nat.add_le_add_left ih _)
  rw [hsum]
  calc (∑ v : S, block v).rank
      ≤ ∑ v : S, (block v).rank := hrank_sum Finset.univ
    _ ≤ ∑ _v : S, 1 := Finset.sum_le_sum fun v _ ↦ Matrix.rank_vecMulVec_le _ _
    _ = S.card := by simp

/-- Dimensionality lower bound: if `(obsMatrix U_K lam 𝒯 S).mulVec` is injective, then
`\lceil K / |𝒯| \rceil ≤ |S|`. -/
theorem card_ge_ceil_div_of_injective {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (S : Finset V)
    (hinj : Function.Injective (obsMatrix U_K lam 𝒯 S).mulVec) :
    Nat.ceil ((K : ℝ) / (𝒯.card : ℝ)) ≤ S.card := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  rcases Finset.eq_empty_or_nonempty 𝒯 with rfl | h𝒯
  · exfalso
    have h01 : (0 : Fin K → ℝ) ≠ fun _ ↦ 1 := by
      intro h
      have := congrFun h ⟨0, hK⟩
      norm_num at this
    exact h01 (hinj (funext fun p ↦ False.elim (Finset.notMem_empty p.2.1 p.2.2)))
  have hfinrank : K ≤ Fintype.card (S × 𝒯) := by
    have hle := LinearMap.finrank_le_finrank_of_injective
      (show Function.Injective (obsMatrix U_K lam 𝒯 S).mulVecLin from hinj)
    simpa [Module.finrank_pi] using hle
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe] at hfinrank
  have hr_pos : (0 : ℝ) < (𝒯.card : ℝ) := Nat.cast_pos.mpr h𝒯.card_pos
  have hdiv : (K : ℝ) / (𝒯.card : ℝ) ≤ (S.card : ℝ) := by
    rw [div_le_iff₀ hr_pos]
    exact_mod_cast hfinrank
  exact Nat.ceil_le.mpr hdiv

/-- Eigenvalue-multiplicity lower bound: if `(obsMatrix U_K lam 𝒯 S).mulVec` is injective, then
`maxEigMultiplicity lam ≤ |S|`. -/
theorem card_ge_maxEigMultiplicity_of_injective {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (S : Finset V)
    (hinj : Function.Injective (obsMatrix U_K lam 𝒯 S).mulVec) :
    maxEigMultiplicity lam ≤ S.card := by
  rw [maxEigMultiplicity, Finset.sup_le_iff]
  intro ℓ₀ _
  set μ := lam ℓ₀
  have hinj_eig : Function.Injective (obsMatrixEigSpace U_K lam 𝒯 S μ).mulVec := by
    classical
    intro β₁ β₂ hβ
    let ext0 : ({ℓ : Fin K // lam ℓ = μ} → ℝ) → (Fin K → ℝ) := fun β ℓ ↦
      if h : lam ℓ = μ then β ⟨ℓ, h⟩ else 0
    have hext_mul : ∀ β, (obsMatrix U_K lam 𝒯 S).mulVec (ext0 β) =
        (obsMatrixEigSpace U_K lam 𝒯 S μ).mulVec β := by
      intro β
      funext p
      simp only [Matrix.mulVec, dotProduct, obsMatrixEigSpace, Matrix.of_apply, ext0]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ℓ : Fin K ↦ lam ℓ = μ)]
      have hzero : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin K ↦ ¬lam ℓ = μ),
          obsMatrix U_K lam 𝒯 S p ℓ * (if h : lam ℓ = μ then β ⟨ℓ, h⟩ else 0) = 0 := by
        refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
        have hne : ¬lam ℓ = μ := (Finset.mem_filter.mp hℓ).2
        simp [hne]
      rw [hzero, add_zero, Finset.sum_subtype (Finset.univ.filter fun ℓ : Fin K ↦ lam ℓ = μ)
        (p := fun ℓ : Fin K ↦ lam ℓ = μ) (fun ℓ ↦ by simp)]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      simp [ℓ.2]
    have hα : ext0 β₁ = ext0 β₂ := hinj (by rw [hext_mul, hext_mul, hβ])
    funext ⟨ℓ, h⟩
    have := congrFun hα ℓ
    simpa [ext0, h] using this
  have hcard : eigMultiplicity lam μ = Fintype.card {ℓ : Fin K // lam ℓ = μ} := by
    rw [eigMultiplicity, Fintype.card_subtype]
  have hfinrank : Fintype.card {ℓ : Fin K // lam ℓ = μ} =
      (obsMatrixEigSpace U_K lam 𝒯 S μ).rank := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj
      (show Function.Injective (obsMatrixEigSpace U_K lam 𝒯 S μ).mulVecLin from hinj_eig),
      Module.finrank_fintype_fun_eq_card]
  exact (hcard.trans hfinrank).le.trans (rank_obsMatrixEigSpace_le_card U_K lam 𝒯 S μ)

/-- Proposition 2.2: if the complete retained state `α ∈ ℝ^K` is
identifiable from `|𝒯|` observations at each permanent vertex in `S`, then
`|S| ≥ \max(\lceil K / |𝒯| \rceil, \mu_{\max})`. -/
theorem full_state_lower_bounds {V : Type*} {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) (𝒯 : Finset ℝ) (S : Finset V)
    (hinj : Function.Injective (obsMatrix U_K lam 𝒯 S).mulVec) :
    max (Nat.ceil ((K : ℝ) / (𝒯.card : ℝ))) (maxEigMultiplicity lam) ≤ S.card :=
  max_le (card_ge_ceil_div_of_injective U_K lam 𝒯 S hinj)
    (card_ge_maxEigMultiplicity_of_injective U_K lam 𝒯 S hinj)

end FullStateLowerBounds

end Papers.arxiv_2609_37247

end
