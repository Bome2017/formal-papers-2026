module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafid Umayer Murshed, Shahab Hamidi-Rad,
   Elahe Soltanaghai, Akshay Malhotra, "GCNO: Gramian Chebyshev Neural Operator for
   Physics-Based Compression of Wireless Channels", arXiv:2608.18522 (v1),
   https://arxiv.org/abs/2608.18522v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.OperatorTikhonov
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2608_18522.ChannelModel
public import Papers.arxiv_2608_18522.Defs
public import Papers.arxiv_2608_18522.TaylorRefinement

/-!
# Complex Ridge Least-Squares Gain Solver, Adaptive Admission, and Bit Accounting

Formalization of the complex ridge least-squares gain solver, channel-scale equivariance,
adaptive deployment candidate admission criterion, quantized packet bit accounting, single-stream
beamforming utility bounds, deterministic array-size transfer adapter, and an end-to-end ASU
$32 \times 32$ benchmark witness from `arXiv:2608.18522v1` under standard Lean axioms:

1. **Complex Matrix Vectorization and Multi-Atom Synthesis Operator**: isometric complex linear
   equivalence `complexMatVecEquiv` flattening $N_r \times N_t$ Frobenius-normed channel matrices
   onto $\mathbb{C}^{N_r \times N_t}$, multi-atom synthesis operator `atomSynthesisCLM`, matched
   filter adjoint identity `adjoint_atomSynthesisCLM_apply`, and normal-operator action
   `tikhonovNormalOp_atomSynthesisCLM_apply`.
2. **Complex Ridge Least-Squares Gain Solver and Channel-Scale Equivariance**: regularized gain
   solver `ridgeGainFit` via `ContinuousLinearMap.tikhonovOp`, hard and soft channel
   reconstructions `ridgeReconstructChannel` and `softReconstructChannel`, normal equations
   `ridgeGainFit_normal_eq` and `eq_ridgeGainFit_iff_normal_eq`, quadratic objective
   `ridgeObjective` with global variational optimality `isMinOn_ridgeGainFit` and uniqueness
   `existsUnique_isMinOn_ridgeGainFit`, and exact channel-scale equivariance
   `ridgeGainFit_normalizedChannel_equivariance` and
   `ridgeReconstructChannel_normalizedChannel_equivariance`.
3. **Adaptive Admission Reduction and Quantized Bit Accounting**: normalized residual improvement
   `admissionReduction` and `matrixAdmissionReduction`, dense storage cost `denseBitCost`,
   quantized packet bit length `packetBitLength`, bit-domain compression ratio
   `bitCompressionRatio`, and verification that all four reported ASU quantized profiles achieve
   compression ratios strictly exceeding $550\times$ (`asu_profile_compression_gt_550`).
4. **Single-Stream Beamforming Utility and Array-Size Transfer Adapter**: effective scalar channel
   amplitude `beamformingEffectiveGain`, Cauchy-Schwarz bound
   `beamformingEffectiveGain_le_channelScale`, reconstruction perturbation bound
   `abs_beamformingEffectiveGain_sub_le`, deterministic array-size adapter scale
   `adapterScaleFactor` with self-identity, round-trip reciprocity, and reference shape values,
   and a non-degenerate ASU $32 \times 32$ two-path pipeline witness `asu_pipeline_witness`.

## Main declarations

- `complexMatVecEquiv`, `atomSynthesisCLM`, `atomGramMatrix`, `atomCorrVec`,
  `trainingRidgeParam`, `deploymentRidgeParam`: complex matrix vectorization, multi-atom synthesis,
  and ridge regularization parameters.
- `ridgeGainFit`, `ridgeReconstructChannel`, `softReconstructChannel`, `ridgeGainFit_normal_eq`,
  `eq_ridgeGainFit_iff_normal_eq`, `ridgeObjective`, `isMinOn_ridgeGainFit`,
  `existsUnique_isMinOn_ridgeGainFit`, `ridgeGainFit_normalizedChannel_equivariance`,
  `ridgeReconstructChannel_normalizedChannel_equivariance`: complex ridge least-squares solver,
  optimality, uniqueness, and channel-scale equivariance.
- `admissionReduction`, `matrixAdmissionReduction`, `denseBitCost`, `packetBitLength`,
  `bitCompressionRatio`, `asu_profile_compression_gt_550`: greedy candidate admission criterion
  and quantized bit-domain compression accounting.
- `beamformingEffectiveGain`, `beamformingEffectiveGain_le_channelScale`,
  `abs_beamformingEffectiveGain_sub_le`, `adapterScaleFactor`, `adapterScaleFactor_self`,
  `adapterScaleFactor_mul_symm`, `adapterScaleFactor_asu_shapes`, `asu_pipeline_witness`:
  beamforming perturbation bounds, array-size transfer adapter, and ASU pipeline witness.

## Source correspondence

Formalizes Section 3.3 and Appendices B.6–B.8, C.3, C.5 of `arXiv:2608.18522v1`:

- `Sections/Methodology.tex` (Section 3.3, lines 179–198):
  `ridgeGainFit`, `ridgeReconstructChannel`.
- `Sections/Appendix_B.tex` (Appendices B.6–B.8, lines 968–997,
  1131–1342):
  `complexMatVecEquiv`, `atomSynthesisCLM`, `atomGramMatrix`, `atomCorrVec`,
  `trainingRidgeParam`, `deploymentRidgeParam`, `softReconstructChannel`,
  `ridgeGainFit_normal_eq`, `isMinOn_ridgeGainFit`, `existsUnique_isMinOn_ridgeGainFit`,
  `ridgeGainFit_normalizedChannel_equivariance`,
  `ridgeReconstructChannel_normalizedChannel_equivariance`, `admissionReduction`,
  `matrixAdmissionReduction`, `denseBitCost`, `packetBitLength`, `bitCompressionRatio`,
  `asu_profile_compression_gt_550`.
- `Sections/Appendix_C.tex` (Appendices C.3, C.5, lines 247–349,
  400–423):
  `adapterScaleFactor`, `adapterScaleFactor_self`, `adapterScaleFactor_mul_symm`,
  `adapterScaleFactor_asu_shapes`, `beamformingEffectiveGain`,
  `beamformingEffectiveGain_le_channelScale`, `abs_beamformingEffectiveGain_sub_le`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix InnerProductSpace ComplexConjugate Matrix.Norms.Frobenius

namespace Papers.arxiv_2608_18522

/-! ### 1. Complex Matrix Vectorization and Multi-Atom Synthesis Operator -/

section MatrixVectorization

/-- Complex linear isometric equivalence flattening `Matrix (Fin N_r) (Fin N_t) ℂ` (equipped
with the Frobenius norm) onto `EuclideanSpace ℂ (Fin N_r × Fin N_t)`. -/
noncomputable def complexMatVecEquiv (N_r N_t : ℕ) :
    Matrix (Fin N_r) (Fin N_t) ℂ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N_r × Fin N_t) where
  toFun A := WithLp.toLp 2 fun p : Fin N_r × Fin N_t ↦ A p.1 p.2
  invFun v := Matrix.of fun i j ↦ v (i, j)
  left_inv A := by ext i j; rfl
  right_inv v := by ext ⟨i, j⟩; rfl
  map_add' A B := by ext ⟨i, j⟩; rfl
  map_smul' c A := by ext ⟨i, j⟩; rfl
  norm_map' A := by
    rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, Fintype.sum_prod_type,
      Real.sqrt_eq_rpow]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    norm_cast

end MatrixVectorization

/-- Definitional equation for `complexMatVecEquiv` on matrices. -/
theorem complexMatVecEquiv_def (N_r N_t : ℕ) (A : Matrix (Fin N_r) (Fin N_t) ℂ) :
    complexMatVecEquiv N_r N_t A = WithLp.toLp 2 fun p : Fin N_r × Fin N_t ↦ A p.1 p.2 := by rfl

@[simp, grind =]
theorem complexMatVecEquiv_apply (N_r N_t : ℕ) (A : Matrix (Fin N_r) (Fin N_t) ℂ)
    (p : Fin N_r × Fin N_t) :
    complexMatVecEquiv N_r N_t A p = A p.1 p.2 := by rfl

@[simp, grind =]
theorem complexMatVecEquiv_symm_apply (N_r N_t : ℕ) (v : EuclideanSpace ℂ (Fin N_r × Fin N_t))
    (i : Fin N_r) (j : Fin N_t) :
    (complexMatVecEquiv N_r N_t).symm v i j = v (i, j) := by rfl

@[simp]
theorem complexMatVecEquiv_add (N_r N_t : ℕ) (A B : Matrix (Fin N_r) (Fin N_t) ℂ) :
    complexMatVecEquiv N_r N_t (A + B) =
      complexMatVecEquiv N_r N_t A + complexMatVecEquiv N_r N_t B := by rfl

@[simp]
theorem complexMatVecEquiv_sub (N_r N_t : ℕ) (A B : Matrix (Fin N_r) (Fin N_t) ℂ) :
    complexMatVecEquiv N_r N_t (A - B) =
      complexMatVecEquiv N_r N_t A - complexMatVecEquiv N_r N_t B := by rfl

@[simp]
theorem complexMatVecEquiv_smul (N_r N_t : ℕ) (c : ℂ) (A : Matrix (Fin N_r) (Fin N_t) ℂ) :
    complexMatVecEquiv N_r N_t (c • A) = c • complexMatVecEquiv N_r N_t A := by rfl

/-- Exact inner product preservation: the complex Hilbert inner product on `EuclideanSpace`
matches `frobeniusInner A B = tr(A^H B)`. -/
theorem inner_complexMatVecEquiv_eq_frobeniusInner (N_r N_t : ℕ)
    (A B : Matrix (Fin N_r) (Fin N_t) ℂ) :
    ⟪complexMatVecEquiv N_r N_t A, complexMatVecEquiv N_r N_t B⟫_ℂ = frobeniusInner A B := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type,
    frobeniusInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.star_apply, complexMatVecEquiv_apply, mul_comm]

/-- Exact squared norm preservation `‖complexMatVecEquiv N_r N_t A‖^2 = frobeniusNormSq A`. -/
theorem norm_sq_complexMatVecEquiv_eq_frobeniusNormSq (N_r N_t : ℕ)
    (A : Matrix (Fin N_r) (Fin N_t) ℂ) :
    ‖complexMatVecEquiv N_r N_t A‖ ^ 2 = frobeniusNormSq A := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, frobeniusNormSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [complexMatVecEquiv_apply, ← Complex.normSq_eq_norm_sq]

/-- Exact norm preservation `‖complexMatVecEquiv N_r N_t A‖ = channelScale A`. -/
theorem norm_complexMatVecEquiv_eq_channelScale (N_r N_t : ℕ)
    (A : Matrix (Fin N_r) (Fin N_t) ℂ) :
    ‖complexMatVecEquiv N_r N_t A‖ = channelScale A := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_complexMatVecEquiv_eq_frobeniusNormSq,
    channelScale_def]

/-- Multi-atom synthesis bounded linear operator
`g ↦ complexMatVecEquiv N_r N_t (∑ k, g k • A k)` mapping complex path gains
`g : EuclideanSpace ℂ (Fin K)` to flattened channel matrices in
`EuclideanSpace ℂ (Fin N_r × Fin N_t)`. -/
noncomputable def atomSynthesisCLM (N_r N_t K : ℕ)
    (A : Fin K → Matrix (Fin N_r) (Fin N_t) ℂ) :
    EuclideanSpace ℂ (Fin K) →L[ℂ] EuclideanSpace ℂ (Fin N_r × Fin N_t) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g ↦ complexMatVecEquiv N_r N_t (∑ k : Fin K, g k • A k)
      map_add' := fun g₁ g₂ ↦ by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib, complexMatVecEquiv_add]
      map_smul' := fun c g ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum,
          complexMatVecEquiv_smul, RingHom.id_apply] }

@[simp, grind =]
theorem atomSynthesisCLM_apply (N_r N_t K : ℕ)
    (A : Fin K → Matrix (Fin N_r) (Fin N_t) ℂ) (g : EuclideanSpace ℂ (Fin K)) :
    atomSynthesisCLM N_r N_t K A g = complexMatVecEquiv N_r N_t (∑ k : Fin K, g k • A k) := by
  rfl

/-- Action of `atomSynthesisCLM` on the `k`-th standard basis vector yields the `k`-th atom. -/
theorem atomSynthesisCLM_single (N_r N_t K : ℕ)
    (A : Fin K → Matrix (Fin N_r) (Fin N_t) ℂ) (k : Fin K) :
    atomSynthesisCLM N_r N_t K A (EuclideanSpace.single k (1 : ℂ)) =
      complexMatVecEquiv N_r N_t (A k) := by
  rw [atomSynthesisCLM_apply]
  apply congrArg (complexMatVecEquiv N_r N_t)
  rw [Finset.sum_eq_single k]
  · simp [EuclideanSpace.single]
  · intro k' _ hk'
    have hs : EuclideanSpace.single k (1 : ℂ) k' = 0 := by
      rw [EuclideanSpace.single, PiLp.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hk')]
    rw [hs, zero_smul]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Adjoint action of `atomSynthesisCLM` on `complexMatVecEquiv N_r N_t H`: its `k`-th coordinate
equals the matched-filter inner product `frobeniusInner (A k) H`. -/
@[simp]
theorem adjoint_atomSynthesisCLM_apply (N_r N_t K : ℕ)
    (A : Fin K → Matrix (Fin N_r) (Fin N_t) ℂ)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) (k : Fin K) :
    (atomSynthesisCLM N_r N_t K A).adjoint (complexMatVecEquiv N_r N_t H) k =
      frobeniusInner (A k) H := by
  have h1 :
      ⟪EuclideanSpace.single k (1 : ℂ),
          (atomSynthesisCLM N_r N_t K A).adjoint (complexMatVecEquiv N_r N_t H)⟫_ℂ =
        (atomSynthesisCLM N_r N_t K A).adjoint (complexMatVecEquiv N_r N_t H) k := by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [← h1, ContinuousLinearMap.adjoint_inner_right, atomSynthesisCLM_single,
    inner_complexMatVecEquiv_eq_frobeniusInner]

/-- Normal-operator coordinate action
`((Aᴴ A + η I) g)_k = ∑ k', ⟨A_k, A_{k'}⟩_F g_{k'} + η g_k`. -/
theorem tikhonovNormalOp_atomSynthesisCLM_apply (N_r N_t K : ℕ)
    (A : Fin K → Matrix (Fin N_r) (Fin N_t) ℂ) (η : ℝ)
    (g : EuclideanSpace ℂ (Fin K)) (k : Fin K) :
    (atomSynthesisCLM N_r N_t K A).tikhonovNormalOp η g k =
      (∑ k' : Fin K, frobeniusInner (A k) (A k') * g k') + (η : ℂ) * g k := by
  rw [ContinuousLinearMap.tikhonovNormalOp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    atomSynthesisCLM_apply, adjoint_atomSynthesisCLM_apply, frobeniusInner_sum_right]
  congr 1
  exact Finset.sum_congr rfl fun k' _ ↦ by rw [frobeniusInner_smul_right, mul_comm]

/-- Atom Gram matrix `(Aᴴ A)_{k₁, k₂} = ⟨A_{k₁}, A_{k₂}⟩_F`. -/
def atomGramMatrix {N_r N_t K : ℕ}
    (A : Fin K → Matrix (Fin N_r) (Fin N_t) ℂ) : Matrix (Fin K) (Fin K) ℂ :=
  fun k₁ k₂ ↦ frobeniusInner (A k₁) (A k₂)

/-- Definitional equation for `atomGramMatrix`. -/
theorem atomGramMatrix_def {N_r N_t K : ℕ}
    (A : Fin K → Matrix (Fin N_r) (Fin N_t) ℂ) :
    atomGramMatrix A = fun k₁ k₂ ↦ frobeniusInner (A k₁) (A k₂) := by rfl

@[simp, grind =]
theorem atomGramMatrix_apply {N_r N_t K : ℕ}
    (A : Fin K → Matrix (Fin N_r) (Fin N_t) ℂ) (k₁ k₂ : Fin K) :
    atomGramMatrix A k₁ k₂ = frobeniusInner (A k₁) (A k₂) := by rfl

/-- Atom correlation vector `(Aᴴ h)_k = ⟨A_k, H⟩_F`. -/
def atomCorrVec {N_r N_t K : ℕ}
    (A : Fin K → Matrix (Fin N_r) (Fin N_t) ℂ)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) : Fin K → ℂ :=
  fun k ↦ frobeniusInner (A k) H

/-- Definitional equation for `atomCorrVec`. -/
theorem atomCorrVec_def {N_r N_t K : ℕ}
    (A : Fin K → Matrix (Fin N_r) (Fin N_t) ℂ)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) :
    atomCorrVec A H = fun k ↦ frobeniusInner (A k) H := by rfl

@[simp, grind =]
theorem atomCorrVec_apply {N_r N_t K : ℕ}
    (A : Fin K → Matrix (Fin N_r) (Fin N_t) ℂ)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) (k : Fin K) :
    atomCorrVec A H k = frobeniusInner (A k) H := by rfl

/-! ### 2. Complex Ridge Least-Squares Gain Solver and Channel-Scale Equivariance -/

/-- Training-time Tikhonov ridge regularization weight `η_train = 10⁻⁴`. -/
noncomputable def trainingRidgeParam : ℝ := 1 / 10000

/-- Definitional equation for `trainingRidgeParam`. -/
theorem trainingRidgeParam_def : trainingRidgeParam = 1 / 10000 := by rfl

/-- Strict positivity of `trainingRidgeParam`. -/
theorem trainingRidgeParam_pos : 0 < trainingRidgeParam := by norm_num [trainingRidgeParam_def]

/-- Deployment-time Tikhonov ridge regularization weight `η_dep = 3 × 10⁻⁵`. -/
noncomputable def deploymentRidgeParam : ℝ := 3 / 100000

/-- Definitional equation for `deploymentRidgeParam`. -/
theorem deploymentRidgeParam_def : deploymentRidgeParam = 3 / 100000 := by rfl

/-- Strict positivity of `deploymentRidgeParam`. -/
theorem deploymentRidgeParam_pos : 0 < deploymentRidgeParam := by
  norm_num [deploymentRidgeParam_def]

/-- Complex ridge least-squares gain solver
`g_hat = (Aᴴ A + η I)⁻¹ Aᴴ vec(H)` implemented via `ContinuousLinearMap.tikhonovOp`. -/
noncomputable def ridgeGainFit {N_r N_t K : ℕ}
    (A : Fin K → Matrix (Fin N_r) (Fin N_t) ℂ) {η : ℝ} (hη : 0 < η)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) : EuclideanSpace ℂ (Fin K) :=
  (atomSynthesisCLM N_r N_t K A).tikhonovOp hη (complexMatVecEquiv N_r N_t H)

/-- Definitional equation for `ridgeGainFit`. -/
theorem ridgeGainFit_def {N_r N_t K : ℕ}
    (A : Fin K → Matrix (Fin N_r) (Fin N_t) ℂ) {η : ℝ} (hη : 0 < η)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) :
    ridgeGainFit A hη H =
      (atomSynthesisCLM N_r N_t K A).tikhonovOp hη (complexMatVecEquiv N_r N_t H) := by rfl

/-- Channel matrix reconstructed from ridge least-squares gains
`∑ k, (ridgeGainFit A hη H k) • A k`. -/
noncomputable def ridgeReconstructChannel {N_r N_t K : ℕ}
    (A : Fin K → Matrix (Fin N_r) (Fin N_t) ℂ) {η : ℝ} (hη : 0 < η)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) : Matrix (Fin N_r) (Fin N_t) ℂ :=
  ∑ k : Fin K, ridgeGainFit A hη H k • A k

/-- Definitional equation for `ridgeReconstructChannel`. -/
theorem ridgeReconstructChannel_def {N_r N_t K : ℕ}
    (A : Fin K → Matrix (Fin N_r) (Fin N_t) ℂ) {η : ℝ} (hη : 0 < η)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) :
    ridgeReconstructChannel A hη H = ∑ k : Fin K, ridgeGainFit A hη H k • A k := by rfl

/-- Soft training-time channel reconstruction `H_soft = ∑ k, (α_k * g_hat_k) • B_k`. -/
noncomputable def softReconstructChannel {N_r N_t K : ℕ}
    (B : Fin K → Matrix (Fin N_r) (Fin N_t) ℂ) {η : ℝ} (hη : 0 < η)
    (α : Fin K → ℝ) (H : Matrix (Fin N_r) (Fin N_t) ℂ) : Matrix (Fin N_r) (Fin N_t) ℂ :=
  ∑ k : Fin K, (((α k : ℝ) : ℂ) * ridgeGainFit B hη H k) • B k

/-- Definitional equation for `softReconstructChannel`. -/
theorem softReconstructChannel_def {N_r N_t K : ℕ}
    (B : Fin K → Matrix (Fin N_r) (Fin N_t) ℂ) {η : ℝ} (hη : 0 < η)
    (α : Fin K → ℝ) (H : Matrix (Fin N_r) (Fin N_t) ℂ) :
    softReconstructChannel B hη α H =
      ∑ k : Fin K, (((α k : ℝ) : ℂ) * ridgeGainFit B hη H k) • B k := by rfl

/-- Normal equations `(Aᴴ A + η I) g = Aᴴ h` satisfied by `ridgeGainFit A hη H` (both
coordinate-wise and as a `Matrix.mulVec` linear system). -/
theorem ridgeGainFit_normal_eq {N_r N_t K : ℕ}
    (A : Fin K → Matrix (Fin N_r) (Fin N_t) ℂ) {η : ℝ} (hη : 0 < η)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) :
    (∀ k : Fin K,
      (∑ k' : Fin K, frobeniusInner (A k) (A k') * ridgeGainFit A hη H k') +
        (η : ℂ) * ridgeGainFit A hη H k = frobeniusInner (A k) H) ∧
      (atomGramMatrix A + (η : ℂ) • (1 : Matrix (Fin K) (Fin K) ℂ)).mulVec
        (WithLp.ofLp (ridgeGainFit A hη H)) = atomCorrVec A H := by
  have hop := (atomSynthesisCLM N_r N_t K A).tikhonovNormalOp_tikhonovOp hη
    (complexMatVecEquiv N_r N_t H)
  have hcoord : ∀ k : Fin K,
      (∑ k' : Fin K, frobeniusInner (A k) (A k') * ridgeGainFit A hη H k') +
        (η : ℂ) * ridgeGainFit A hη H k = frobeniusInner (A k) H := fun k ↦ by
    have hk := congrArg (fun v : EuclideanSpace ℂ (Fin K) ↦ v k) hop
    rw [tikhonovNormalOp_atomSynthesisCLM_apply, adjoint_atomSynthesisCLM_apply,
      ← ridgeGainFit_def] at hk
    exact hk
  refine ⟨hcoord, ?_⟩
  ext k
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, atomGramMatrix_apply, atomCorrVec_apply]
  exact hcoord k

/-- Uniqueness characterization: `g` equals `ridgeGainFit A hη H` iff `g` solves
`(Aᴴ A + η I) g = Aᴴ h`. -/
theorem eq_ridgeGainFit_iff_normal_eq {N_r N_t K : ℕ}
    (A : Fin K → Matrix (Fin N_r) (Fin N_t) ℂ) {η : ℝ} (hη : 0 < η)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) (g : EuclideanSpace ℂ (Fin K)) :
    g = ridgeGainFit A hη H ↔
      ∀ k : Fin K,
        (∑ k' : Fin K, frobeniusInner (A k) (A k') * g k') + (η : ℂ) * g k =
          frobeniusInner (A k) H := by
  rw [ridgeGainFit_def, ContinuousLinearMap.eq_tikhonovOp_iff_normal_eq]
  constructor
  · intro h k
    have hk := congrArg (fun v : EuclideanSpace ℂ (Fin K) ↦ v k) h
    rwa [tikhonovNormalOp_atomSynthesisCLM_apply, adjoint_atomSynthesisCLM_apply] at hk
  · intro h; ext k
    rw [tikhonovNormalOp_atomSynthesisCLM_apply, adjoint_atomSynthesisCLM_apply]
    exact h k

/-- Matrix Frobenius ridge least-squares objective
`J_η(g) = ‖∑ k, g_k • A_k - H‖_F^2 + η ∑ k, |g_k|^2`. -/
noncomputable def ridgeObjective {N_r N_t K : ℕ}
    (A : Fin K → Matrix (Fin N_r) (Fin N_t) ℂ) (η : ℝ)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) (g : EuclideanSpace ℂ (Fin K)) : ℝ :=
  frobeniusNormSq (∑ k : Fin K, g k • A k - H) + η * ∑ k : Fin K, Complex.normSq (g k)

/-- Definitional equation for `ridgeObjective`. -/
theorem ridgeObjective_def {N_r N_t K : ℕ}
    (A : Fin K → Matrix (Fin N_r) (Fin N_t) ℂ) (η : ℝ)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) (g : EuclideanSpace ℂ (Fin K)) :
    ridgeObjective A η H g =
      frobeniusNormSq (∑ k : Fin K, g k • A k - H) +
        η * ∑ k : Fin K, Complex.normSq (g k) := by rfl

/-- Bridge identity equating `ridgeObjective A η H` with
`(atomSynthesisCLM N_r N_t K A).tikhonovQuadObjective η (complexMatVecEquiv N_r N_t H)`. -/
theorem ridgeObjective_eq_tikhonovQuadObjective {N_r N_t K : ℕ}
    (A : Fin K → Matrix (Fin N_r) (Fin N_t) ℂ) (η : ℝ)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) (g : EuclideanSpace ℂ (Fin K)) :
    ridgeObjective A η H g =
      (atomSynthesisCLM N_r N_t K A).tikhonovQuadObjective η (complexMatVecEquiv N_r N_t H) g := by
  rw [ridgeObjective_def, ContinuousLinearMap.tikhonovQuadObjective_def, atomSynthesisCLM_apply,
    ← complexMatVecEquiv_sub, norm_sq_complexMatVecEquiv_eq_frobeniusNormSq,
    EuclideanSpace.norm_sq_eq]
  congr 2
  exact Finset.sum_congr rfl fun k _ ↦ Complex.normSq_eq_norm_sq (g k)

/-- Global variational optimality: `ridgeGainFit A hη H` is a global minimizer of
`ridgeObjective A η H` over all `g : EuclideanSpace ℂ (Fin K)`. -/
theorem isMinOn_ridgeGainFit {N_r N_t K : ℕ}
    (A : Fin K → Matrix (Fin N_r) (Fin N_t) ℂ) {η : ℝ} (hη : 0 < η)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) :
    IsMinOn (ridgeObjective A η H) Set.univ (ridgeGainFit A hη H) := by
  have hfn : ridgeObjective A η H =
      (atomSynthesisCLM N_r N_t K A).tikhonovQuadObjective η (complexMatVecEquiv N_r N_t H) :=
    funext (ridgeObjective_eq_tikhonovQuadObjective A η H)
  rw [hfn, ridgeGainFit_def]
  exact (atomSynthesisCLM N_r N_t K A).isMinOn_tikhonovQuadObjective hη
    (complexMatVecEquiv N_r N_t H)

/-- Existence and uniqueness of the global minimizer of `ridgeObjective A η H`. -/
theorem existsUnique_isMinOn_ridgeGainFit {N_r N_t K : ℕ}
    (A : Fin K → Matrix (Fin N_r) (Fin N_t) ℂ) {η : ℝ} (hη : 0 < η)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) :
    ∃! g : EuclideanSpace ℂ (Fin K), IsMinOn (ridgeObjective A η H) Set.univ g := by
  have hfn : ridgeObjective A η H =
      (atomSynthesisCLM N_r N_t K A).tikhonovQuadObjective η (complexMatVecEquiv N_r N_t H) :=
    funext (ridgeObjective_eq_tikhonovQuadObjective A η H)
  rw [hfn]
  exact (atomSynthesisCLM N_r N_t K A).existsUnique_isMinOn_tikhonovQuadObjective hη
    (complexMatVecEquiv N_r N_t H)

/-- Complex scalar linearity of `ridgeGainFit` in the target channel `H`. -/
theorem ridgeGainFit_smul {N_r N_t K : ℕ}
    (A : Fin K → Matrix (Fin N_r) (Fin N_t) ℂ) {η : ℝ} (hη : 0 < η)
    (c : ℂ) (H : Matrix (Fin N_r) (Fin N_t) ℂ) :
    ridgeGainFit A hη (c • H) = c • ridgeGainFit A hη H := by
  rw [ridgeGainFit_def, complexMatVecEquiv_smul, map_smul, ridgeGainFit_def]

/-- Complex scalar linearity of `ridgeReconstructChannel` in the target channel `H`. -/
theorem ridgeReconstructChannel_smul {N_r N_t K : ℕ}
    (A : Fin K → Matrix (Fin N_r) (Fin N_t) ℂ) {η : ℝ} (hη : 0 < η)
    (c : ℂ) (H : Matrix (Fin N_r) (Fin N_t) ℂ) :
    ridgeReconstructChannel A hη (c • H) = c • ridgeReconstructChannel A hη H := by
  rw [ridgeReconstructChannel_def, ridgeGainFit_smul, ridgeReconstructChannel_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul, smul_smul]

/-- Exact channel-scale equivariance of ridge least-squares gains: fitting gains on
`normalizedChannel H` and multiplying by `channelScale H` recovers `ridgeGainFit A hη H`
identically for every `H` (including `H = 0`) and every `η > 0`. -/
theorem ridgeGainFit_normalizedChannel_equivariance {N_r N_t K : ℕ}
    (A : Fin K → Matrix (Fin N_r) (Fin N_t) ℂ) {η : ℝ} (hη : 0 < η)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) :
    ((channelScale H : ℝ) : ℂ) • ridgeGainFit A hη (normalizedChannel H) =
      ridgeGainFit A hη H := by
  rw [← ridgeGainFit_smul, channelScale_smul_normalizedChannel]

/-- Exact channel-scale equivariance of ridge least-squares channel reconstruction: reconstructing
from `normalizedChannel H` and multiplying by `channelScale H` recovers
`ridgeReconstructChannel A hη H` identically for every `H` and every `η > 0`. -/
theorem ridgeReconstructChannel_normalizedChannel_equivariance {N_r N_t K : ℕ}
    (A : Fin K → Matrix (Fin N_r) (Fin N_t) ℂ) {η : ℝ} (hη : 0 < η)
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) :
    ((channelScale H : ℝ) : ℂ) • ridgeReconstructChannel A hη (normalizedChannel H) =
      ridgeReconstructChannel A hη H := by
  rw [← ridgeReconstructChannel_smul, channelScale_smul_normalizedChannel]

/-! ### 3. Admission Reduction and Quantized Packet Bit Accounting -/

/-- Normalized residual improvement
`Δ(c | A) = (‖h - h_prev‖^2 - ‖h - h_next‖^2) / (‖h‖^2 + ε)` governing greedy path admission
during deployment. -/
noncomputable def admissionReduction {E : Type*} [SeminormedAddCommGroup E]
    (h h_prev h_next : E) (ε : ℝ) : ℝ :=
  (‖h - h_prev‖ ^ 2 - ‖h - h_next‖ ^ 2) / (‖h‖ ^ 2 + ε)

/-- Definitional equation for `admissionReduction`. -/
@[grind =]
theorem admissionReduction_def {E : Type*} [SeminormedAddCommGroup E]
    (h h_prev h_next : E) (ε : ℝ) :
    admissionReduction h h_prev h_next ε =
      (‖h - h_prev‖ ^ 2 - ‖h - h_next‖ ^ 2) / (‖h‖ ^ 2 + ε) := by rfl

/-- Nonnegativity `0 ≤ admissionReduction h h_prev h_next ε` whenever adding the candidate does
not increase the squared residual (`‖h - h_next‖^2 ≤ ‖h - h_prev‖^2`) and `0 < ε`. -/
theorem admissionReduction_nonneg {E : Type*} [SeminormedAddCommGroup E]
    {h h_prev h_next : E} {ε : ℝ}
    (hle : ‖h - h_next‖ ^ 2 ≤ ‖h - h_prev‖ ^ 2) (hε : 0 < ε) :
    0 ≤ admissionReduction h h_prev h_next ε := by
  rw [admissionReduction_def]
  exact div_nonneg (sub_nonneg.mpr hle) (by positivity)

@[simp]
theorem admissionReduction_self {E : Type*} [SeminormedAddCommGroup E]
    (h h_prev : E) (ε : ℝ) :
    admissionReduction h h_prev h_prev ε = 0 := by
  rw [admissionReduction_def, sub_self, zero_div]

/-- Matrix-domain normalized residual improvement
`(‖H - H_prev‖_F^2 - ‖H - H_next‖_F^2) / (‖H‖_F^2 + ε)`. -/
noncomputable def matrixAdmissionReduction {N_r N_t : ℕ}
    (H H_prev H_next : Matrix (Fin N_r) (Fin N_t) ℂ) (ε : ℝ) : ℝ :=
  (frobeniusNormSq (H - H_prev) - frobeniusNormSq (H - H_next)) / (frobeniusNormSq H + ε)

/-- Definitional equation for `matrixAdmissionReduction`. -/
theorem matrixAdmissionReduction_def {N_r N_t : ℕ}
    (H H_prev H_next : Matrix (Fin N_r) (Fin N_t) ℂ) (ε : ℝ) :
    matrixAdmissionReduction H H_prev H_next ε =
      (frobeniusNormSq (H - H_prev) - frobeniusNormSq (H - H_next)) / (frobeniusNormSq H + ε) := by
  rfl

/-- Exact NMSE difference identity
`matrixAdmissionReduction H H_prev H_next ε = channelNMSE H H_prev ε - channelNMSE H H_next ε`. -/
theorem matrixAdmissionReduction_eq_channelNMSE_sub {N_r N_t : ℕ}
    (H H_prev H_next : Matrix (Fin N_r) (Fin N_t) ℂ) (ε : ℝ) :
    matrixAdmissionReduction H H_prev H_next ε =
      channelNMSE H H_prev ε - channelNMSE H H_next ε := by
  rw [matrixAdmissionReduction_def, channelNMSE_def, channelNMSE_def, div_sub_div_same]

/-- Bridge between flattened `admissionReduction` and `matrixAdmissionReduction`. -/
theorem matrixAdmissionReduction_eq_admissionReduction {N_r N_t : ℕ}
    (H H_prev H_next : Matrix (Fin N_r) (Fin N_t) ℂ) (ε : ℝ) :
    matrixAdmissionReduction H H_prev H_next ε =
      admissionReduction (complexMatVecEquiv N_r N_t H)
        (complexMatVecEquiv N_r N_t H_prev) (complexMatVecEquiv N_r N_t H_next) ε := by
  rw [matrixAdmissionReduction_def, admissionReduction_def, ← complexMatVecEquiv_sub,
    ← complexMatVecEquiv_sub, norm_sq_complexMatVecEquiv_eq_frobeniusNormSq,
    norm_sq_complexMatVecEquiv_eq_frobeniusNormSq, norm_sq_complexMatVecEquiv_eq_frobeniusNormSq]

/-- Uncompressed dense complex channel storage cost `2 * N_r * N_t * b` bits for `b`-bit real and
imaginary scalar components. -/
def denseBitCost (N_r N_t b : ℕ) : ℕ := 2 * N_r * N_t * b

/-- Definitional equation for `denseBitCost`. -/
theorem denseBitCost_def (N_r N_t b : ℕ) : denseBitCost N_r N_t b = 2 * N_r * N_t * b := by rfl

/-- Reference ASU dense 32-bit storage cost `denseBitCost 32 32 32 = 65536` bits. -/
theorem denseBitCost_asu : denseBitCost 32 32 32 = 65536 := by norm_num [denseBitCost_def]

/-- Quantized GCNO packet bit length
`B_packet = 3 + ∑ k, (b_{re,k} + b_{im,k} + b_{rx,k} + b_{tx,k})`
with a fixed 3-bit path-count header. -/
def packetBitLength {K : ℕ} (b_re b_im b_rx b_tx : Fin K → ℕ) : ℕ :=
  3 + ∑ k : Fin K, (b_re k + b_im k + b_rx k + b_tx k)

/-- Definitional equation for `packetBitLength`. -/
theorem packetBitLength_def {K : ℕ} (b_re b_im b_rx b_tx : Fin K → ℕ) :
    packetBitLength b_re b_im b_rx b_tx =
      3 + ∑ k : Fin K, (b_re k + b_im k + b_rx k + b_tx k) := by rfl

/-- Closed-form packet bit length `3 + K * (b_re + b_im + b_rx + b_tx)` when all `K` paths use
uniform scalar bit widths `(b_re, b_im, b_rx, b_tx)`. -/
theorem packetBitLength_uniform (K b_re b_im b_rx b_tx : ℕ) :
    packetBitLength (fun _ : Fin K ↦ b_re) (fun _ : Fin K ↦ b_im)
      (fun _ : Fin K ↦ b_rx) (fun _ : Fin K ↦ b_tx) = 3 + K * (b_re + b_im + b_rx + b_tx) := by
  rw [packetBitLength_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Bit-domain compression ratio `CR_bits = denseBitCost N_r N_t b / meanPacketBits`. -/
noncomputable def bitCompressionRatio (N_r N_t b : ℕ) (meanPacketBits : ℝ) : ℝ :=
  (denseBitCost N_r N_t b : ℝ) / meanPacketBits

/-- Definitional equation for `bitCompressionRatio`. -/
theorem bitCompressionRatio_def (N_r N_t b : ℕ) (meanPacketBits : ℝ) :
    bitCompressionRatio N_r N_t b meanPacketBits =
      (denseBitCost N_r N_t b : ℝ) / meanPacketBits := by rfl

/-- Measured ASU mean transmitted packet length (`52.359` bits) for the 48-bit profile. -/
noncomputable def asuProfile48MeanBits : ℝ := 52359 / 1000
/-- Measured ASU mean transmitted packet length (`63.354` bits) for the 64-bit profile. -/
noncomputable def asuProfile64MeanBits : ℝ := 63354 / 1000
/-- Measured ASU mean transmitted packet length (`82.109` bits) for the 96-bit profile. -/
noncomputable def asuProfile96MeanBits : ℝ := 82109 / 1000
/-- Measured ASU mean transmitted packet length (`118.987` bits) for the 128-bit profile. -/
noncomputable def asuProfile128MeanBits : ℝ := 118987 / 1000

/-- All four reported quantized ASU profiles achieve bit compression ratios strictly exceeding
`550×` relative to dense `32 × 32` 32-bit complex CSI storage (`65,536` bits). -/
theorem asu_profile_compression_gt_550 :
    550 < bitCompressionRatio 32 32 32 asuProfile48MeanBits ∧
      550 < bitCompressionRatio 32 32 32 asuProfile64MeanBits ∧
      550 < bitCompressionRatio 32 32 32 asuProfile96MeanBits ∧
      550 < bitCompressionRatio 32 32 32 asuProfile128MeanBits := by
  norm_num [bitCompressionRatio_def, denseBitCost_asu, asuProfile48MeanBits,
    asuProfile64MeanBits, asuProfile96MeanBits, asuProfile128MeanBits]

/-! ### 4. Beamforming Utility Bounds and Deterministic Array-Size Adapter -/

/-- Effective scalar channel amplitude `‖H w‖_2 = √(∑ i, |∑ j, H_{ij} w_j|^2)` achieved by
a single-stream transmit precoder `w : EuclideanSpace ℂ (Fin N_t)` with optimal receive
maximum-ratio combining. -/
noncomputable def beamformingEffectiveGain {N_r N_t : ℕ}
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) (w : EuclideanSpace ℂ (Fin N_t)) : ℝ :=
  ‖WithLp.toLp 2 (H.mulVec (WithLp.ofLp w))‖

/-- Definitional equation for `beamformingEffectiveGain`. -/
theorem beamformingEffectiveGain_def {N_r N_t : ℕ}
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) (w : EuclideanSpace ℂ (Fin N_t)) :
    beamformingEffectiveGain H w = ‖WithLp.toLp 2 (H.mulVec (WithLp.ofLp w))‖ := by rfl

/-- Explicit coordinate-sum formula `‖H w‖_2 = √(∑ i, |∑ j, H_{ij} w_j|^2)`. -/
theorem beamformingEffectiveGain_eq_sqrt {N_r N_t : ℕ}
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) (w : EuclideanSpace ℂ (Fin N_t)) :
    beamformingEffectiveGain H w =
      Real.sqrt (∑ i : Fin N_r, Complex.normSq (∑ j : Fin N_t, H i j * w j)) := by
  rw [beamformingEffectiveGain_def, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [← Complex.normSq_eq_norm_sq, Matrix.mulVec, dotProduct]

/-- Cauchy-Schwarz upper bound `beamformingEffectiveGain H w ≤ channelScale H * ‖w‖`. -/
theorem beamformingEffectiveGain_le_channelScale_mul {N_r N_t : ℕ}
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) (w : EuclideanSpace ℂ (Fin N_t)) :
    beamformingEffectiveGain H w ≤ channelScale H * ‖w‖ := by
  rw [beamformingEffectiveGain_eq_sqrt, ← Real.sqrt_sq (norm_nonneg w), channelScale_def,
    ← Real.sqrt_mul (frobeniusNormSq_nonneg H)]
  refine Real.sqrt_le_sqrt ?_
  rw [frobeniusNormSq_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let rowVec : EuclideanSpace ℂ (Fin N_t) := WithLp.toLp 2 fun j ↦ star (H i j)
  have hinner : ⟪rowVec, w⟫_ℂ = ∑ j : Fin N_t, H i j * w j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [rowVec, Pi.star_apply, star_star, mul_comm]
  have hsq : ‖∑ j : Fin N_t, H i j * w j‖ ^ 2 ≤ (‖rowVec‖ * ‖w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hinner ▸ norm_inner_le_norm rowVec w) 2
  have hrow : ‖rowVec‖ ^ 2 = ∑ j : Fin N_t, Complex.normSq (H i j) := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.normSq_eq_norm_sq]
    simp [rowVec, Complex.normSq_eq_norm_sq]
  rw [Complex.normSq_eq_norm_sq]
  calc ‖∑ j : Fin N_t, H i j * w j‖ ^ 2 ≤ (‖rowVec‖ * ‖w‖) ^ 2 := hsq
    _ = (∑ j : Fin N_t, Complex.normSq (H i j)) * ‖w‖ ^ 2 := by rw [← hrow]; ring

/-- Cauchy-Schwarz upper bound `beamformingEffectiveGain H w ≤ channelScale H` for any precoder
with `‖w‖ ≤ 1`. -/
theorem beamformingEffectiveGain_le_channelScale {N_r N_t : ℕ}
    (H : Matrix (Fin N_r) (Fin N_t) ℂ) {w : EuclideanSpace ℂ (Fin N_t)} (hw : ‖w‖ ≤ 1) :
    beamformingEffectiveGain H w ≤ channelScale H := by
  exact (beamformingEffectiveGain_le_channelScale_mul H w).trans
    (mul_le_of_le_one_right (channelScale_nonneg H) hw)

/-- Reconstruction perturbation bound for single-stream beamforming:
`|beamformingEffectiveGain H₁ w - beamformingEffectiveGain H₂ w| ≤ channelScale (H₁ - H₂) * ‖w‖`. -/
theorem abs_beamformingEffectiveGain_sub_le {N_r N_t : ℕ}
    (H₁ H₂ : Matrix (Fin N_r) (Fin N_t) ℂ) (w : EuclideanSpace ℂ (Fin N_t)) :
    |beamformingEffectiveGain H₁ w - beamformingEffectiveGain H₂ w| ≤
      channelScale (H₁ - H₂) * ‖w‖ := by
  have hsub : WithLp.toLp 2 (H₁.mulVec (WithLp.ofLp w)) -
      WithLp.toLp 2 (H₂.mulVec (WithLp.ofLp w)) =
      WithLp.toLp 2 ((H₁ - H₂).mulVec (WithLp.ofLp w)) := by
    ext i; simp [Matrix.sub_mulVec]
  have htri : |beamformingEffectiveGain H₁ w - beamformingEffectiveGain H₂ w| ≤
      beamformingEffectiveGain (H₁ - H₂) w := by
    rw [beamformingEffectiveGain_def, beamformingEffectiveGain_def, beamformingEffectiveGain_def,
      ← hsub]
    exact abs_norm_sub_norm_le _ _
  exact htri.trans (beamformingEffectiveGain_le_channelScale_mul (H₁ - H₂) w)

/-- Deterministic array-size transfer adapter scale factor
`√((a_r * a_t) / (b_r * b_t))` mapping source shape `(a_r, a_t)` to destination shape
`(b_r, b_t)`. -/
noncomputable def adapterScaleFactor (a_r a_t b_r b_t : ℕ) : ℝ :=
  Real.sqrt ((a_r * a_t : ℝ) / (b_r * b_t : ℝ))

/-- Definitional equation for `adapterScaleFactor`. -/
theorem adapterScaleFactor_def (a_r a_t b_r b_t : ℕ) :
    adapterScaleFactor a_r a_t b_r b_t = Real.sqrt ((a_r * a_t : ℝ) / (b_r * b_t : ℝ)) := by rfl

/-- Self-inverse identity: adapting an array `(a_r, a_t)` to itself has scale factor `1` whenever
`0 < a_r` and `0 < a_t`. -/
theorem adapterScaleFactor_self {a_r a_t : ℕ} (hr : 0 < a_r) (ht : 0 < a_t) :
    adapterScaleFactor a_r a_t a_r a_t = 1 := by
  rw [adapterScaleFactor_def, div_self (by positivity), Real.sqrt_one]

/-- Round-trip cancellation identity: forward adaptation from `(a_r, a_t)` to `(b_r, b_t)`
composed with reverse adaptation from `(b_r, b_t)` to `(a_r, a_t)` has product `1`. -/
theorem adapterScaleFactor_mul_symm {a_r a_t b_r b_t : ℕ}
    (har : 0 < a_r) (hat : 0 < a_t) (hbr : 0 < b_r) (hbt : 0 < b_t) :
    adapterScaleFactor a_r a_t b_r b_t * adapterScaleFactor b_r b_t a_r a_t = 1 := by
  rw [adapterScaleFactor_def, adapterScaleFactor_def, ← Real.sqrt_mul (by positivity)]
  have ha : (a_r : ℝ) * (a_t : ℝ) ≠ 0 := by positivity
  have hb : (b_r : ℝ) * (b_t : ℝ) ≠ 0 := by positivity
  rw [show ((a_r * a_t : ℝ) / (b_r * b_t : ℝ)) * ((b_r * b_t : ℝ) / (a_r * a_t : ℝ)) = 1 by
    field_simp [ha, hb], Real.sqrt_one]

/-- Closed-form forward and reverse `adapterScaleFactor` values across the seven benchmarked ULA
array shapes relative to the `32 × 32` reference array. -/
theorem adapterScaleFactor_asu_shapes :
    adapterScaleFactor 16 16 32 32 = 1 / 2 ∧
      adapterScaleFactor 32 32 16 16 = 2 ∧
      adapterScaleFactor 16 32 32 32 = (Real.sqrt 2)⁻¹ ∧
      adapterScaleFactor 32 32 16 32 = Real.sqrt 2 ∧
      adapterScaleFactor 32 16 32 32 = (Real.sqrt 2)⁻¹ ∧
      adapterScaleFactor 32 32 32 16 = Real.sqrt 2 ∧
      adapterScaleFactor 24 24 32 32 = 3 / 4 ∧
      adapterScaleFactor 32 32 24 24 = 4 / 3 ∧
      adapterScaleFactor 32 32 32 32 = 1 ∧
      adapterScaleFactor 32 64 32 32 = Real.sqrt 2 ∧
      adapterScaleFactor 32 32 32 64 = (Real.sqrt 2)⁻¹ ∧
      adapterScaleFactor 48 48 32 32 = 3 / 2 ∧
      adapterScaleFactor 32 32 48 48 = 2 / 3 := by
  simp only [adapterScaleFactor_def]
  have h1 : Real.sqrt ((16 * 16 : ℝ) / (32 * 32 : ℝ)) = 1 / 2 := by
    rw [show ((16 * 16 : ℝ) / (32 * 32 : ℝ)) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt ((32 * 32 : ℝ) / (16 * 16 : ℝ)) = 2 := by
    rw [show ((32 * 32 : ℝ) / (16 * 16 : ℝ)) = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h3 : Real.sqrt ((16 * 32 : ℝ) / (32 * 32 : ℝ)) = (Real.sqrt 2)⁻¹ := by
    rw [show ((16 * 32 : ℝ) / (32 * 32 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, Real.sqrt_inv]
  have h4 : Real.sqrt ((32 * 32 : ℝ) / (16 * 32 : ℝ)) = Real.sqrt 2 := by norm_num
  have h5 : Real.sqrt ((32 * 16 : ℝ) / (32 * 32 : ℝ)) = (Real.sqrt 2)⁻¹ := by
    rw [show ((32 * 16 : ℝ) / (32 * 32 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, Real.sqrt_inv]
  have h6 : Real.sqrt ((32 * 32 : ℝ) / (32 * 16 : ℝ)) = Real.sqrt 2 := by norm_num
  have h7 : Real.sqrt ((24 * 24 : ℝ) / (32 * 32 : ℝ)) = 3 / 4 := by
    rw [show ((24 * 24 : ℝ) / (32 * 32 : ℝ)) = (3 / 4 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h8 : Real.sqrt ((32 * 32 : ℝ) / (24 * 24 : ℝ)) = 4 / 3 := by
    rw [show ((32 * 32 : ℝ) / (24 * 24 : ℝ)) = (4 / 3 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h9 : Real.sqrt ((32 * 32 : ℝ) / (32 * 32 : ℝ)) = 1 := by norm_num
  have h10 : Real.sqrt ((32 * 64 : ℝ) / (32 * 32 : ℝ)) = Real.sqrt 2 := by norm_num
  have h11 : Real.sqrt ((32 * 32 : ℝ) / (32 * 64 : ℝ)) = (Real.sqrt 2)⁻¹ := by
    rw [show ((32 * 32 : ℝ) / (32 * 64 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, Real.sqrt_inv]
  have h12 : Real.sqrt ((48 * 48 : ℝ) / (32 * 32 : ℝ)) = 3 / 2 := by
    rw [show ((48 * 48 : ℝ) / (32 * 32 : ℝ)) = (3 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h13 : Real.sqrt ((32 * 32 : ℝ) / (48 * 48 : ℝ)) = 2 / 3 := by
    rw [show ((32 * 32 : ℝ) / (48 * 48 : ℝ)) = (2 / 3 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-! ### 5. Non-Degenerate ASU `32 × 32` Pipeline Benchmark Witness -/

private lemma frobeniusInner_pathAtom_pathAtom {N_r N_t : ℕ} (hr : 1 ≤ N_r) (ht : 1 ≤ N_t)
    (u_r₁ u_t₁ u_r₂ u_t₂ : ℝ) :
    frobeniusInner (pathAtom N_r N_t u_r₁ u_t₁) (pathAtom N_r N_t u_r₂ u_t₂) =
      (dirichletKernel N_r (u_r₂ - u_r₁) : ℂ) * (dirichletKernel N_t (u_t₁ - u_t₂) : ℂ) := by
  rw [frobeniusInner_eq_sum]
  simp only [pathAtom_apply, star_mul', star_star]
  have h1 : (∑ i : Fin N_r, ∑ j : Fin N_t,
      star (steeringVector N_r u_r₁ i) * steeringVector N_t u_t₁ j *
        (steeringVector N_r u_r₂ i * star (steeringVector N_t u_t₂ j))) =
      (∑ i : Fin N_r, star (steeringVector N_r u_r₁ i) * steeringVector N_r u_r₂ i) *
        (∑ j : Fin N_t, star (steeringVector N_t u_t₂ j) * steeringVector N_t u_t₁ j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h1, sum_conj_steeringVector_mul hr u_r₁ u_r₂, sum_conj_steeringVector_mul ht u_t₂ u_t₁]

private lemma abs_dirichletKernel_32_neg_seven_twelfths_le :
    |dirichletKernel 32 (-7 / 12 : ℝ)| ≤ 1 / 16 := by
  have harg : Real.pi * (-7 / 12 : ℝ) / 2 = -(7 * Real.pi / 24) := by ring
  have hsin_ge : 1 / 2 ≤ Real.sin (7 * Real.pi / 24) := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hsin_ne : Real.sin (Real.pi * (-7 / 12 : ℝ) / 2) ≠ 0 := by
    rw [harg, Real.sin_neg]; linarith
  rw [dirichletKernel_of_sin_ne_zero hsin_ne, abs_div, abs_mul]
  simp only [Nat.cast_ofNat, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
  have hsin_abs : 1 / 2 ≤ |Real.sin (Real.pi * (-7 / 12 : ℝ) / 2)| := by
    rw [harg, Real.sin_neg, abs_neg, abs_of_pos (by linarith)]; exact hsin_ge
  have hden : 16 ≤ 32 * |Real.sin (Real.pi * (-7 / 12 : ℝ) / 2)| := by linarith
  calc |Real.sin (32 * Real.pi * (-7 / 12 : ℝ) / 2)| /
        (32 * |Real.sin (Real.pi * (-7 / 12 : ℝ) / 2)|)
      ≤ 1 / (32 * |Real.sin (Real.pi * (-7 / 12 : ℝ) / 2)|) :=
        div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
    _ ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) hden

/-- Non-degenerate ASU `32 × 32` benchmark witness exercising channel-scale equivariance of
`ridgeGainFit` and `ridgeReconstructChannel` on a two-path off-grid channel, variational
optimality of `ridgeGainFit`, bounded half-cell Taylor offsets, `gridProjectionError` and
first-order `taylorAtom` error bounds on `asuReferenceGrid`, packet bit accounting
`packetBitLength`, dense baseline bit storage `denseBitCost`, and bit-domain compression ratio
`bitCompressionRatio`. -/
theorem asu_pipeline_witness :
    let g : Fin 2 → ℂ := fun k ↦ if k.1 = 0 then (2 : ℂ) + Complex.I else (1 : ℂ) - Complex.I
    let u_r : Fin 2 → ℝ := fun k ↦ if k.1 = 0 then (1 / 4 : ℝ) else (-1 / 3 : ℝ)
    let u_t : Fin 2 → ℝ := fun k ↦ if k.1 = 0 then (-1 / 5 : ℝ) else (1 / 2 : ℝ)
    let H : Matrix (Fin 32) (Fin 32) ℂ := multipathChannel 32 32 2 g u_r u_t
    let A : Fin 2 → Matrix (Fin 32) (Fin 32) ℂ :=
      fun k ↦ exactDeploymentAtom 32 32 (u_r k) (u_t k)
    let δ_r : ℝ := boundedOffset asuGridSpacing 1
    let δ_t : ℝ := boundedOffset asuGridSpacing (-1)
    let b_alloc : Fin 2 → ℕ := fun _ ↦ 8
    0 < channelScale H ∧
      frobeniusNormSq (normalizedChannel H) = 1 ∧
      ((channelScale H : ℝ) : ℂ) • ridgeGainFit A deploymentRidgeParam_pos (normalizedChannel H) =
        ridgeGainFit A deploymentRidgeParam_pos H ∧
      ((channelScale H : ℝ) : ℂ) •
          ridgeReconstructChannel A deploymentRidgeParam_pos (normalizedChannel H) =
        ridgeReconstructChannel A deploymentRidgeParam_pos H ∧
      IsMinOn (ridgeObjective A deploymentRidgeParam H) Set.univ
        (ridgeGainFit A deploymentRidgeParam_pos H) ∧
      |δ_r| < asuGridSpacing / 2 ∧
      gridProjectionError 32 32 δ_r δ_t ∈ Set.Icc (0 : ℝ) 1 ∧
      channelScale
          (exactDeploymentAtom 32 32 (asuReferenceGrid.rxGrid 0 + δ_r)
              (asuReferenceGrid.txGrid 0 + δ_t) -
            taylorAtom 32 32 28 28 asuReferenceGrid 0 0 δ_r δ_t) ≤
        (Real.pi ^ 2 / 4) * (32 : ℝ) ^ 2 * (δ_r ^ 2 + δ_t ^ 2 + |δ_r * δ_t|) ∧
      packetBitLength b_alloc b_alloc b_alloc b_alloc = 67 ∧
      denseBitCost 32 32 32 = 65536 ∧
      978 < bitCompressionRatio 32 32 32 (packetBitLength b_alloc b_alloc b_alloc b_alloc) := by
  intro g u_r u_t H A δ_r δ_t b_alloc
  have hHne : H ≠ 0 := by
    intro h0
    have hinner : frobeniusInner (pathAtom 32 32 (u_r 0) (u_t 0)) H = 0 := by
      rw [h0, frobeniusInner_def, Matrix.mul_zero, Matrix.trace_zero]
    dsimp only [H] at hinner
    rw [multipathChannel_def, frobeniusInner_sum_right, Fin.sum_univ_two,
      frobeniusInner_smul_right, frobeniusInner_smul_right,
      frobeniusInner_pathAtom_pathAtom (by decide : 1 ≤ 32) (by decide : 1 ≤ 32),
      frobeniusInner_pathAtom_pathAtom (by decide : 1 ≤ 32) (by decide : 1 ≤ 32)] at hinner
    have hu1 : u_r 1 - u_r 0 = -7 / 12 := by simp [u_r]; norm_num
    have hre := congrArg Complex.re hinner
    rw [sub_self, sub_self, hu1, dirichletKernel_zero (by decide)] at hre
    change ((2 + Complex.I) * (↑(1 : ℝ) * ↑(1 : ℝ)) +
      (1 - Complex.I) * (↑(dirichletKernel 32 (-7 / 12)) *
        ↑(dirichletKernel 32 (u_t 0 - u_t 1)))).re = Complex.re 0 at hre
    simp only [Complex.ofReal_one, mul_one, ← Complex.ofReal_mul, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re, mul_zero, sub_zero, one_mul,
      Complex.zero_re, Complex.re_ofNat] at hre
    have hprod : |dirichletKernel 32 (-7 / 12) * dirichletKernel 32 (u_t 0 - u_t 1)| ≤ 1 / 16 := by
      rw [abs_mul]
      calc |dirichletKernel 32 (-7 / 12)| * |dirichletKernel 32 (u_t 0 - u_t 1)|
          ≤ (1 / 16) * 1 := mul_le_mul abs_dirichletKernel_32_neg_seven_twelfths_le
              (abs_dirichletKernel_le_one (by decide : 1 ≤ 32) _) (abs_nonneg _) (by norm_num)
        _ = 1 / 16 := mul_one _
    linarith [(abs_le.mp hprod).1]
  have htaylor :
      channelScale
          (exactDeploymentAtom 32 32 (asuReferenceGrid.rxGrid 0 + δ_r)
              (asuReferenceGrid.txGrid 0 + δ_t) -
            taylorAtom 32 32 28 28 asuReferenceGrid 0 0 δ_r δ_t) ≤
        (Real.pi ^ 2 / 4) * (32 : ℝ) ^ 2 * (δ_r ^ 2 + δ_t ^ 2 + |δ_r * δ_t|) := by
    simpa only [max_self, Nat.cast_ofNat] using
      channelScale_exactDeploymentAtom_sub_taylorAtom_le 32 32 28 28 asuReferenceGrid 0 0 δ_r δ_t
  refine ⟨channelScale_pos_of_ne_zero hHne, frobeniusNormSq_normalizedChannel hHne,
    ridgeGainFit_normalizedChannel_equivariance A deploymentRidgeParam_pos H,
    ridgeReconstructChannel_normalizedChannel_equivariance A deploymentRidgeParam_pos H,
    isMinOn_ridgeGainFit A deploymentRidgeParam_pos H,
    abs_boundedOffset_lt asuGridSpacing_pos 1,
    gridProjectionError_mem_Icc (by decide : 1 ≤ 32) (by decide : 1 ≤ 32) δ_r δ_t,
    htaylor, packetBitLength_uniform 2 8 8 8 8, denseBitCost_asu, ?_⟩
  rw [packetBitLength_uniform 2 8 8 8 8, bitCompressionRatio_def, denseBitCost_asu]
  norm_num

end Papers.arxiv_2608_18522
