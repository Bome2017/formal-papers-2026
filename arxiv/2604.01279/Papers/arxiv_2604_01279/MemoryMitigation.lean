module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Samuel Bright-Thonney, Thomas R. Harvey, Andre Lukas, and Jesse Thaler, "Sven: Singular Value
Descent as a Computationally Efficient Natural Gradient Method", arXiv:2604.01279 (v2),
https://arxiv.org/abs/2604.01279. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_01279.SvenUpdate
public import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank

import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Memory Mitigation in Sven: Micro-Batches and Batched Parameters

Formalization of Appendix C (`\label{app:lims}`: Decreasing Memory Requirements — Micro-Batches and
Batched Parameters) of Bright-Thonney, Harvey, Lukas, and Thaler,
*Sven: Singular Value Descent as a Computationally Efficient Natural Gradient Method*
(`iclr2027_conference.tex`, `arXiv:2604.01279v2`):

1. **Batch and micro-batch disjoint partitions**: `batchLoss`,
   `totalLoss_eq_sum_batches`, `microBatchLoss`, `batchLoss_eq_sum_microBatches`,
   and `microBatchJacobian_eq_sum` establishing additive decomposition of the loss and its
   per-component Jacobian over disjoint data batches and micro-batches.
2. **Micro-batch boundary regimes**:
   - Singleton micro-batches (`\mu B = 1`): `microBatchLoss_singleton`,
     `lossJacobian_microBatch_singleton`, and `svenStepVec_microBatch_singleton`,
     recovering the vanilla batch Sven update identically.
   - Single micro-batch (`\mu B = |B|`): `rowMatrix`, `pinv_rowMatrix_eq`,
     `singularValues_rowMatrix_zero`, and `svenStepVec_singleMicroBatch_eq_polyakSGD`,
     proving that coarsening to a single micro-batch yields an update parallel to SGD with Polyak
     step size $L_b / \|\nabla L_b\|_2^2$.
3. **Parameter batching and under-parametrized regime transition**: `embedParamStep`,
   `paramBatchMap`, `paramBatchMap_freeze`, `subJacobian`,
   `lossJacobian_paramBatchMap`, `subJacobian_equiv_of_card_eq`,
   `subJacobian_equiv_of_rank_le`, and `paramBatch_underParam_closedForm`, showing how
   restricting updates to $K \le |B|$ active parameters reduces a strictly over-parametrized
   network ($|B| < N$) with singular full metric $M^\top M$ to an invertible under-parametrized
   natural gradient update with closed-form pseudoinverse $(M_S^\top M_S)^{-1} M_S^\top$.
4. **Non-degenerate witness**: `memoryMitigation_witness` on a `4`-parameter network over a
   `2`-sample batch (`2 < 4`), separating singleton and single micro-batch updates and demonstrating
   `K = 2` parameter-batch reduction to the analytic under-parametrized natural gradient step.

## Main declarations

- `batchLoss`, `totalLoss_eq_sum_batches`, `microBatchLoss`,
  `batchLoss_eq_sum_microBatches`, `microBatchJacobian_eq_sum`
- `microBatchLoss_singleton`, `lossJacobian_microBatch_singleton`,
  `svenStepVec_microBatch_singleton`
- `rowMatrix`, `pinv_rowMatrix_eq`, `singularValues_rowMatrix_zero`,
  `svenStepVec_singleMicroBatch_eq_polyakSGD`
- `embedParamStep`, `paramBatchMap`, `paramBatchMap_freeze`, `subJacobian`,
  `lossJacobian_paramBatchMap`, `subJacobian_equiv_of_card_eq`,
  `subJacobian_equiv_of_rank_le`, `paramBatch_underParam_closedForm`
- `memoryMitigation_witness`

## Source correspondence

- `\label{app:lims}` (Appendix C.1, Eqs. 599–615): `batchLoss`,
  `totalLoss_eq_sum_batches`, `microBatchLoss`, `batchLoss_eq_sum_microBatches`,
  `microBatchJacobian_eq_sum`.
- Appendix C.1 & C.3 boundary regimes (lines 615 & 634): `microBatchLoss_singleton`,
  `lossJacobian_microBatch_singleton`, `svenStepVec_microBatch_singleton`,
  `rowMatrix`, `pinv_rowMatrix_eq`, `singularValues_rowMatrix_zero`,
  `svenStepVec_singleMicroBatch_eq_polyakSGD`.
- Appendix C.2 & `\label{eqn:MPUnder}` (lines 617–620): `embedParamStep`,
  `paramBatchMap`, `paramBatchMap_freeze`, `subJacobian`,
  `lossJacobian_paramBatchMap`, `subJacobian_equiv_of_card_eq`,
  `paramBatch_underParam_closedForm`, `memoryMitigation_witness`.
-/

@[expose] public section

open Function
open scoped Matrix InnerProductSpace ComplexOrder

namespace Papers.arxiv_2604_01279

/-! ### 1. Batch and micro-batch disjoint partitions -/

section BatchPartitions

/-- Batch loss `∑ α ∈ B, ℓ α θ` aggregated over a finite sample subset `B : Finset 𝒟`. -/
def batchLoss {𝒟 : Type*} {N : ℕ} (ℓ : 𝒟 → (Fin N → ℝ) → ℝ)
    (B : Finset 𝒟) (θ : Fin N → ℝ) : ℝ :=
  ∑ α ∈ B, ℓ α θ

/-- Definitional formula for `batchLoss`. -/
theorem batchLoss_def {𝒟 : Type*} {N : ℕ} (ℓ : 𝒟 → (Fin N → ℝ) → ℝ)
    (B : Finset 𝒟) (θ : Fin N → ℝ) :
    batchLoss ℓ B θ = ∑ α ∈ B, ℓ α θ := rfl

/-- Nonnegativity of `batchLoss` when every sample loss `ℓ α θ` in `B` is nonnegative. -/
theorem batchLoss_nonneg {𝒟 : Type*} {N : ℕ} {ℓ : 𝒟 → (Fin N → ℝ) → ℝ}
    {B : Finset 𝒟} {θ : Fin N → ℝ} (hℓ : ∀ α ∈ B, 0 ≤ ℓ α θ) :
    0 ≤ batchLoss ℓ B θ :=
  Finset.sum_nonneg hℓ

/-- Total loss equals the sum of batch losses over any pairwise disjoint cover `B` of `Finset.univ`.
-/
theorem totalLoss_eq_sum_batches {𝒟 ι_b : Type*} [Fintype 𝒟] [Fintype ι_b] [DecidableEq 𝒟]
    {N : ℕ} (ℓ : 𝒟 → (Fin N → ℝ) → ℝ) (B : ι_b → Finset 𝒟)
    (hdisj : Pairwise (Disjoint on B)) (hcover : Finset.univ.biUnion B = Finset.univ)
    (θ : Fin N → ℝ) :
    totalLoss ℓ θ = ∑ b, batchLoss ℓ (B b) θ := by
  rw [totalLoss_def, ← hcover, Finset.sum_biUnion fun a _ b _ hab ↦ hdisj hab]
  rfl

/-- Micro-batch loss `∑ α ∈ Δ A, ℓ α θ` aggregated over a micro-batch `Δ A : Finset Batch`. -/
def microBatchLoss {Batch ι_A : Type*} {N : ℕ} (ℓ : Batch → (Fin N → ℝ) → ℝ)
    (Δ : ι_A → Finset Batch) (A : ι_A) (θ : Fin N → ℝ) : ℝ :=
  ∑ α ∈ Δ A, ℓ α θ

/-- Definitional formula for `microBatchLoss`. -/
theorem microBatchLoss_def {Batch ι_A : Type*} {N : ℕ} (ℓ : Batch → (Fin N → ℝ) → ℝ)
    (Δ : ι_A → Finset Batch) (A : ι_A) (θ : Fin N → ℝ) :
    microBatchLoss ℓ Δ A θ = ∑ α ∈ Δ A, ℓ α θ := rfl

/-- Nonnegativity of `microBatchLoss` when every sample loss `ℓ α θ` in `Δ A` is
nonnegative. -/
theorem microBatchLoss_nonneg {Batch ι_A : Type*} {N : ℕ} {ℓ : Batch → (Fin N → ℝ) → ℝ}
    {Δ : ι_A → Finset Batch} {A : ι_A} {θ : Fin N → ℝ}
    (hℓ : ∀ α ∈ Δ A, 0 ≤ ℓ α θ) :
    0 ≤ microBatchLoss ℓ Δ A θ :=
  Finset.sum_nonneg hℓ

/-- Sum of micro-batch losses over a pairwise disjoint cover `Δ` of `Finset.univ` equals
`totalLoss ℓ θ`. -/
theorem batchLoss_eq_sum_microBatches {Batch ι_A : Type*} [Fintype Batch] [Fintype ι_A]
    [DecidableEq Batch] {N : ℕ} (ℓ : Batch → (Fin N → ℝ) → ℝ) (Δ : ι_A → Finset Batch)
    (hdisj : Pairwise (Disjoint on Δ)) (hcover : Finset.univ.biUnion Δ = Finset.univ)
    (θ : Fin N → ℝ) :
    ∑ A, microBatchLoss ℓ Δ A θ = totalLoss ℓ θ := by
  rw [totalLoss_def, ← hcover, Finset.sum_biUnion fun A _ B _ hAB ↦ hdisj hAB]
  rfl

/-- Sum of micro-batch losses over a pairwise disjoint partition `Δ` of a batch `B` equals
`batchLoss ℓ B θ`. -/
theorem sum_microBatchLoss_eq_batchLoss {Batch ι_A : Type*} [Fintype ι_A] [DecidableEq Batch]
    {N : ℕ} (ℓ : Batch → (Fin N → ℝ) → ℝ) (B : Finset Batch) (Δ : ι_A → Finset Batch)
    (hdisj : Pairwise (Disjoint on Δ)) (hcover : Finset.univ.biUnion Δ = B)
    (θ : Fin N → ℝ) :
    ∑ A, microBatchLoss ℓ Δ A θ = batchLoss ℓ B θ := by
  rw [batchLoss_def, ← hcover, Finset.sum_biUnion fun A _ B' _ hAB ↦ hdisj hAB]
  rfl

/-- Additivity of the micro-batch Jacobian: when every component loss `ℓ α` in `Δ A` is
differentiable at `θ₀`, row `A` of the micro-batch Jacobian equals the sum of the component
Jacobian rows over `α ∈ Δ A`. -/
theorem microBatchJacobian_eq_sum {Batch ι_A : Type*} {N : ℕ}
    {ℓ : Batch → (Fin N → ℝ) → ℝ} {Δ : ι_A → Finset Batch} {A : ι_A} {θ₀ : Fin N → ℝ}
    (hℓ : ∀ α ∈ Δ A, DifferentiableAt ℝ (fun θ ↦ ℓ α θ) θ₀) (i : Fin N) :
    lossJacobian (fun θ A ↦ microBatchLoss ℓ Δ A θ) θ₀ A i =
      ∑ α ∈ Δ A, lossJacobian (fun θ α ↦ ℓ α θ) θ₀ α i := by
  simp only [lossJacobian_apply, microBatchLoss_def]
  have hfderiv : HasFDerivAt (fun θ ↦ ∑ α ∈ Δ A, ℓ α θ)
      (∑ α ∈ Δ A, fderiv ℝ (fun θ ↦ ℓ α θ) θ₀) θ₀ :=
    HasFDerivAt.fun_sum fun α hα ↦ (hℓ α hα).hasFDerivAt
  rw [hfderiv.fderiv, sum_apply]

end BatchPartitions

/-! ### 2. Micro-batch boundary regimes: singleton and single micro-batch -/

section MicroBatchRegimes

/-- Singleton micro-batch loss `microBatchLoss ℓ (fun β ↦ {β}) α θ` reduces to `ℓ α θ`. -/
@[simp, grind =]
theorem microBatchLoss_singleton {Batch : Type*} {N : ℕ} (ℓ : Batch → (Fin N → ℝ) → ℝ)
    (α : Batch) (θ : Fin N → ℝ) :
    microBatchLoss ℓ (fun β ↦ {β}) α θ = ℓ α θ := by
  rw [microBatchLoss_def, Finset.sum_singleton]

/-- Singleton micro-batch Jacobian coincides identically with the per-sample loss Jacobian. -/
theorem lossJacobian_microBatch_singleton {Batch : Type*} {N : ℕ}
    (ℓ : Batch → (Fin N → ℝ) → ℝ) (θ₀ : Fin N → ℝ) :
    lossJacobian (fun θ α ↦ microBatchLoss ℓ (fun β ↦ {β}) α θ) θ₀ =
      lossJacobian (fun θ α ↦ ℓ α θ) θ₀ := by
  simp only [microBatchLoss_singleton]

/-- Sven update step with singleton micro-batches coincides identically with the vanilla batch
Sven update step. -/
theorem svenStepVec_microBatch_singleton {Batch : Type*} [Fintype Batch] {N : ℕ}
    (ℓ : Batch → (Fin N → ℝ) → ℝ) (θ₀ : Fin N → ℝ) (k : ℕ) (rtol η : ℝ) :
    svenStepVec (lossJacobian (fun θ α ↦ microBatchLoss ℓ (fun β ↦ {β}) α θ) θ₀)
        (fun α ↦ microBatchLoss ℓ (fun β ↦ {β}) α θ₀) k rtol η =
      svenStepVec (lossJacobian (fun θ α ↦ ℓ α θ) θ₀) (fun α ↦ ℓ α θ₀) k rtol η := by
  simp only [microBatchLoss_singleton]

/-- Row matrix `Matrix Unit (Fin N) ℝ` whose unique row is `g : Fin N → ℝ`. -/
def rowMatrix {N : ℕ} (g : Fin N → ℝ) : Matrix Unit (Fin N) ℝ :=
  Matrix.of fun _ i ↦ g i

/-- Definitional formula for `rowMatrix`. -/
theorem rowMatrix_def {N : ℕ} (g : Fin N → ℝ) :
    rowMatrix g = Matrix.of fun _ i ↦ g i := rfl

/-- Entrywise evaluation of `rowMatrix`. -/
@[simp, grind =]
theorem rowMatrix_apply {N : ℕ} (g : Fin N → ℝ) (u : Unit) (i : Fin N) :
    rowMatrix g u i = g i := rfl

/-- Closed-form Moore–Penrose pseudoinverse of a `1 × N` row matrix:
`(rowMatrix g).pinv = Matrix.of fun i _ ↦ (g ⬝ᵥ g)⁻¹ * g i`. -/
theorem pinv_rowMatrix_eq {N : ℕ} (g : Fin N → ℝ) :
    (rowMatrix g).pinv = Matrix.of fun i _ ↦ (g ⬝ᵥ g)⁻¹ * g i := by
  symm
  refine Matrix.IsMoorePenroseInverse.eq_pinv ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  let A : Matrix Unit (Fin N) ℝ := rowMatrix g
  let G : Matrix (Fin N) Unit ℝ := Matrix.of fun i _ ↦ (g ⬝ᵥ g)⁻¹ * g i
  have hGA_herm : (G * A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton,
      G, A, Matrix.of_apply, rowMatrix_apply]
    ring
  rcases eq_or_ne (g ⬝ᵥ g) 0 with h0 | hne
  · have hg : ∀ i : Fin N, g i = 0 := fun i ↦ by
      have hsum : ∑ j : Fin N, g j * g j = 0 := h0
      rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (g j)] at hsum
      exact mul_self_eq_zero.mp (hsum i (Finset.mem_univ i))
    have hA0 : A = 0 := by ext _ i; simp [A, hg i]
    have hG0 : G = 0 := by ext i _; simp [G, hg i]
    change (A * G) * A = A ∧ (G * A) * G = G ∧ (A * G).IsHermitian ∧ (G * A).IsHermitian
    rw [hA0, hG0]
    simp
  · have hAG : A * G = 1 := by
      ext u v
      have huv : u = v := Subsingleton.elim u v
      subst huv
      simp only [Matrix.mul_apply, Matrix.one_apply_eq, A, G, rowMatrix_apply, Matrix.of_apply]
      calc ∑ i : Fin N, g i * ((g ⬝ᵥ g)⁻¹ * g i)
          = (g ⬝ᵥ g)⁻¹ * ∑ i : Fin N, g i * g i := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (g ⬝ᵥ g)⁻¹ * (g ⬝ᵥ g) := rfl
        _ = 1 := inv_mul_cancel₀ hne
    refine ⟨?_, ?_, hAG ▸ Matrix.isHermitian_one, hGA_herm⟩
    · rw [hAG, Matrix.one_mul]
    · rw [Matrix.mul_assoc, hAG, Matrix.mul_one]

/-- Leading singular value of `rowMatrix g` equals the Euclidean norm `√(g ⬝ᵥ g)`. -/
theorem singularValues_rowMatrix_zero {N : ℕ} (g : Fin N → ℝ) :
    (Matrix.toEuclideanLin (rowMatrix g)).singularValues 0 = √(g ⬝ᵥ g) := by
  let T := Matrix.toEuclideanLin (rowMatrix g)
  have hadj : T.singularValues = (LinearMap.adjoint T).singularValues :=
    (LinearMap.singularValues_adjoint T).symm
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ Unit) = 1 := by
    rw [finrank_euclideanSpace, Fintype.card_unique]
  let x : EuclideanSpace ℝ Unit := EuclideanSpace.single () (1 : ℝ)
  have hx : ‖x‖ = 1 := by simp [x, PiLp.norm_single]
  have hsingle := LinearMap.singularValues_eq_single_of_finrank_eq_one (A := LinearMap.adjoint T)
    hfin hx
  rw [hadj, hsingle, Finsupp.single_eq_same]
  have hadj_eq : LinearMap.adjoint T = Matrix.toEuclideanLin (rowMatrix g)ᴴ :=
    (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (rowMatrix g)).symm
  have hnorm_sq : ‖(LinearMap.adjoint T) x‖ ^ 2 = g ⬝ᵥ g := by
    rw [hadj_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [x, Matrix.toLpLin_apply, rowMatrix_apply, sq]
  rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- **Single micro-batch collapse to Polyak-scaled SGD.** When coarsening to a single micro-batch
covering the entire batch (`ι_A = Unit`), for `k ≥ 1`, `rtol ≤ 1`, differentiable sample losses
`ℓ α` at `θ₀`, and nonzero batch gradient `g := fun i ↦ fderiv ℝ (totalLoss ℓ) θ₀ (Pi.single i 1)`,
the Sven update step equals `-(η * totalLoss ℓ θ₀ / (g ⬝ᵥ g)) • g`. -/
theorem svenStepVec_singleMicroBatch_eq_polyakSGD {Batch : Type*} [Fintype Batch] {N : ℕ}
    {ℓ : Batch → (Fin N → ℝ) → ℝ} {θ₀ : Fin N → ℝ}
    (hℓ : ∀ α, DifferentiableAt ℝ (fun θ ↦ ℓ α θ) θ₀)
    {k : ℕ} (hk : 1 ≤ k) {rtol : ℝ} (hrtol : rtol ≤ 1) (η : ℝ)
    (hg : (fun i ↦ fderiv ℝ (totalLoss ℓ) θ₀ (Pi.single i 1)) ⬝ᵥ
      (fun i ↦ fderiv ℝ (totalLoss ℓ) θ₀ (Pi.single i 1)) ≠ 0) :
    let g : Fin N → ℝ := fun i ↦ fderiv ℝ (totalLoss ℓ) θ₀ (Pi.single i 1)
    svenStepVec (lossJacobian (fun θ (_ : Unit) ↦ totalLoss ℓ θ) θ₀)
        (fun _ ↦ totalLoss ℓ θ₀) k rtol η =
      -(η * totalLoss ℓ θ₀ / (g ⬝ᵥ g)) • g := by
  intro g
  let M : Matrix Unit (Fin N) ℝ := lossJacobian (fun θ (_ : Unit) ↦ totalLoss ℓ θ) θ₀
  have hgrad_sum : ∀ i : Fin N,
      g i = ∑ α, lossJacobian (fun θ α ↦ ℓ α θ) θ₀ α i := fun i ↦ by
    have hfn : totalLoss ℓ = fun θ ↦ ∑ α, ℓ α θ := funext fun θ ↦ totalLoss_def ℓ θ
    have hfderiv : HasFDerivAt (fun θ ↦ ∑ α, ℓ α θ)
        (∑ α, fderiv ℝ (fun θ ↦ ℓ α θ) θ₀) θ₀ :=
      HasFDerivAt.fun_sum fun α _ ↦ (hℓ α).hasFDerivAt
    simp only [g, hfn, hfderiv.fderiv, sum_apply, lossJacobian_apply]
  have hM_eq : M = rowMatrix g := by
    ext _ i
    change lossJacobian (fun θ (_ : Unit) ↦ totalLoss ℓ θ) θ₀ _ i = rowMatrix g _ i
    rw [lossJacobian_apply, rowMatrix_apply, hgrad_sum i]
    exact hgrad_sum i
  have hdot_pos : 0 < g ⬝ᵥ g :=
    lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (g j)) hg.symm
  have hsv0_pos : 0 < (Matrix.toEuclideanLin M).singularValues 0 := by
    rw [hM_eq, singularValues_rowMatrix_zero]
    exact Real.sqrt_pos.mpr hdot_pos
  have hrank : M.rank ≤ k :=
    (M.rank_le_card_height).trans (by simpa using hk)
  have hrtol_set : ∀ s ∈ M.posSingularValueSet,
      rtol * (Matrix.toEuclideanLin M).singularValues 0 ≤ s := by
    intro s hs
    rw [Matrix.mem_posSingularValueSet_iff] at hs
    rcases hs with ⟨hs_pos, i, rfl⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · exact (mul_le_mul_of_nonneg_right hrtol hsv0_pos.le).trans_eq (one_mul _)
    · have hfin : Module.finrank ℝ (EuclideanSpace ℝ Unit) ≤ i := by
        rw [finrank_euclideanSpace, Fintype.card_unique]
        exact hi_pos
      have hzero : (Matrix.toEuclideanLin M).singularValues i = 0 :=
        (Matrix.toEuclideanLin M).singularValues_of_finrank_le_right hfin
      exact absurd hzero hs_pos.ne'
  rw [svenStepVec_def, svenTruncPinv_eq_pinv_of_rank_le hrank hrtol_set, hM_eq,
    pinv_rowMatrix_eq]
  ext i
  simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton,
    Matrix.of_apply, smul_eq_mul, div_eq_mul_inv]
  ring

end MicroBatchRegimes

/-! ### 3. Parameter batching and under-parametrized natural gradient transition -/

section ParameterBatching

/-- Parameter-space lift embedding a restricted parameter step `δθ_S : Fin K → ℝ` into
`Fin N → ℝ` along `ι_S : Fin K ↪ Fin N`, setting coordinates outside `Set.range ι_S` to `0`. -/
def embedParamStep {K N : ℕ} (ι_S : Fin K ↪ Fin N) (δθ_S : Fin K → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin K, if ι_S j = i then δθ_S j else 0

/-- Definitional formula for `embedParamStep`. -/
theorem embedParamStep_def {K N : ℕ} (ι_S : Fin K ↪ Fin N) (δθ_S : Fin K → ℝ) (i : Fin N) :
    embedParamStep ι_S δθ_S i = ∑ j : Fin K, if ι_S j = i then δθ_S j else 0 := rfl

/-- Evaluation of `embedParamStep` at an active parameter index `ι_S j`. -/
@[simp, grind =]
theorem embedParamStep_apply_eq {K N : ℕ} (ι_S : Fin K ↪ Fin N)
    (δθ_S : Fin K → ℝ) (j : Fin K) :
    embedParamStep ι_S δθ_S (ι_S j) = δθ_S j := by
  simp [embedParamStep, ι_S.injective.eq_iff]

/-- Evaluation of `embedParamStep` at a frozen parameter index `i ∉ Set.range ι_S`. -/
@[simp]
theorem embedParamStep_apply_of_notMem {K N : ℕ} (ι_S : Fin K ↪ Fin N)
    (δθ_S : Fin K → ℝ) {i : Fin N} (hi : i ∉ Set.range ι_S) :
    embedParamStep ι_S δθ_S i = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨j, h⟩ hi

/-- Lifting the zero parameter step yields the zero vector. -/
@[simp]
theorem embedParamStep_zero {K N : ℕ} (ι_S : Fin K ↪ Fin N) :
    embedParamStep ι_S 0 = 0 := by
  ext i
  simp [embedParamStep]

/-- Restricted parameter map `θ_base + embedParamStep ι_S φ` updating only the active coordinates
in the range of `ι_S : Fin K ↪ Fin N`. -/
def paramBatchMap {K N : ℕ} (ι_S : Fin K ↪ Fin N) (θ_base : Fin N → ℝ)
    (φ : Fin K → ℝ) : Fin N → ℝ :=
  θ_base + embedParamStep ι_S φ

/-- Definitional formula for `paramBatchMap`. -/
theorem paramBatchMap_def {K N : ℕ} (ι_S : Fin K ↪ Fin N) (θ_base : Fin N → ℝ)
    (φ : Fin K → ℝ) :
    paramBatchMap ι_S θ_base φ = θ_base + embedParamStep ι_S φ := rfl

/-- Evaluating `paramBatchMap` at `0` recovers `θ_base`. -/
@[simp]
theorem paramBatchMap_zero {K N : ℕ} (ι_S : Fin K ↪ Fin N) (θ_base : Fin N → ℝ) :
    paramBatchMap ι_S θ_base 0 = θ_base := by
  rw [paramBatchMap_def, embedParamStep_zero, add_zero]

/-- Evaluation of `paramBatchMap` at an active coordinate `ι_S j`. -/
@[simp, grind =]
theorem paramBatchMap_active {K N : ℕ} (ι_S : Fin K ↪ Fin N) (θ_base : Fin N → ℝ)
    (φ : Fin K → ℝ) (j : Fin K) :
    paramBatchMap ι_S θ_base φ (ι_S j) = θ_base (ι_S j) + φ j := by
  rw [paramBatchMap_def, Pi.add_apply, embedParamStep_apply_eq]

/-- Parameter freezing: coordinates outside `Set.range ι_S` remain equal to `θ_base i` under
`paramBatchMap`. -/
theorem paramBatchMap_freeze {K N : ℕ} (ι_S : Fin K ↪ Fin N) (θ_base : Fin N → ℝ)
    (φ : Fin K → ℝ) {i : Fin N} (hi : i ∉ Set.range ι_S) :
    paramBatchMap ι_S θ_base φ i = θ_base i := by
  rw [paramBatchMap_def, Pi.add_apply, embedParamStep_apply_of_notMem ι_S φ hi, add_zero]

/-- Column-restricted sub-Jacobian `M.submatrix id ι_S` selecting the active parameter columns
indexed by `ι_S : Fin K ↪ Fin N`. -/
def subJacobian {Batch : Type*} {N K : ℕ} (M : Matrix Batch (Fin N) ℝ)
    (ι_S : Fin K ↪ Fin N) : Matrix Batch (Fin K) ℝ :=
  M.submatrix id ι_S

/-- Definitional formula for `subJacobian`. -/
theorem subJacobian_def {Batch : Type*} {N K : ℕ} (M : Matrix Batch (Fin N) ℝ)
    (ι_S : Fin K ↪ Fin N) :
    subJacobian M ι_S = M.submatrix id ι_S := rfl

/-- Entrywise evaluation of `subJacobian`. -/
@[simp, grind =]
theorem subJacobian_apply {Batch : Type*} {N K : ℕ} (M : Matrix Batch (Fin N) ℝ)
    (ι_S : Fin K ↪ Fin N) (α : Batch) (j : Fin K) :
    subJacobian M ι_S α j = M α (ι_S j) := rfl

private def colSelectMatrix {K N : ℕ} (ι_S : Fin K ↪ Fin N) : Matrix (Fin N) (Fin K) ℝ :=
  Matrix.of fun i j ↦ if i = ι_S j then 1 else 0

private lemma subJacobian_eq_mul_colSelect {Batch : Type*} {N K : ℕ}
    (M : Matrix Batch (Fin N) ℝ) (ι_S : Fin K ↪ Fin N) :
    subJacobian M ι_S = M * colSelectMatrix ι_S := by
  ext α j
  simp [subJacobian_apply, Matrix.mul_apply, colSelectMatrix]

private lemma colSelectMatrix_mul_transpose_of_equiv {K N : ℕ} (ι_S : Fin K ≃ Fin N) :
    colSelectMatrix ι_S.toEmbedding * (colSelectMatrix ι_S.toEmbedding)ᵀ = 1 := by
  ext i₁ i₂
  simp only [colSelectMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (ι_S.symm i₂)
    (fun j _ hj ↦ by
      have hij : i₂ ≠ ι_S j := fun h ↦ hj ((Equiv.symm_apply_eq ι_S).mpr h).symm
      simp [hij])
    (by simp)]
  simp

/-- Rank of `subJacobian M ι_S` is bounded above by the rank of `M`. -/
theorem rank_subJacobian_le {Batch : Type*} {N K : ℕ}
    (M : Matrix Batch (Fin N) ℝ) (ι_S : Fin K ↪ Fin N) :
    (subJacobian M ι_S).rank ≤ M.rank := by
  rw [subJacobian_eq_mul_colSelect]
  exact Matrix.rank_mul_le_left M (colSelectMatrix ι_S)

/-- Jacobian of the parameter-batched residual `φ ↦ R (paramBatchMap ι_S θ₀ φ) α` at `0`
coincides with the column-restricted sub-Jacobian `subJacobian (lossJacobian R θ₀) ι_S`. -/
theorem lossJacobian_paramBatchMap {Batch : Type*} {N K : ℕ}
    {R : (Fin N → ℝ) → Batch → ℝ} {θ₀ : Fin N → ℝ} (ι_S : Fin K ↪ Fin N)
    (hR : ∀ α, DifferentiableAt ℝ (fun θ ↦ R θ α) θ₀) :
    lossJacobian (fun φ α ↦ R (paramBatchMap ι_S θ₀ φ) α) 0 =
      subJacobian (lossJacobian R θ₀) ι_S := by
  let L : (Fin K → ℝ) →L[ℝ] (Fin N → ℝ) :=
    ∑ j : Fin K, (ContinuousLinearMap.proj j : (Fin K → ℝ) →L[ℝ] ℝ).smulRight
      (Pi.single (ι_S j) (1 : ℝ))
  have hL_eq : ∀ φ : Fin K → ℝ, L φ = embedParamStep ι_S φ := fun φ ↦ by
    ext i
    simp only [L, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, embedParamStep_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : ι_S j = i
    · simp [h]
    · simp [h, Ne.symm h]
  have hparam : HasFDerivAt (paramBatchMap ι_S θ₀) L 0 := by
    have hfun : paramBatchMap ι_S θ₀ = fun φ ↦ θ₀ + L φ := by
      ext φ i
      simp only [paramBatchMap_def, Pi.add_apply, hL_eq]
    rw [hfun]
    simpa using (hasFDerivAt_const θ₀ (0 : Fin K → ℝ)).add (L.hasFDerivAt (x := 0))
  ext α j
  have hR0 : DifferentiableAt ℝ (fun θ ↦ R θ α) (paramBatchMap ι_S θ₀ 0) := by
    simpa only [paramBatchMap_zero] using hR α
  have hcomp : HasFDerivAt (fun φ ↦ R (paramBatchMap ι_S θ₀ φ) α)
      ((fderiv ℝ (fun θ ↦ R θ α) (paramBatchMap ι_S θ₀ 0)).comp L) 0 :=
    hR0.hasFDerivAt.comp 0 hparam
  rw [lossJacobian_apply, subJacobian_apply, lossJacobian_apply, hcomp.fderiv,
    paramBatchMap_zero, ContinuousLinearMap.comp_apply, hL_eq]
  have hsingle : embedParamStep ι_S (Pi.single j (1 : ℝ)) = Pi.single (ι_S j) (1 : ℝ) := by
    ext i
    rw [embedParamStep_def, Finset.sum_eq_single j
      (fun x _ hx ↦ by simp [hx]) (by simp)]
    simp [Pi.single_apply, eq_comm]
  rw [hsingle]

/-- Full-parameter permutation equivalence for `pinv`: when `ι_S : Fin K ≃ Fin N` is a bijection
between active and full parameters, `(subJacobian M ι_S.toEmbedding).pinv` equals
`(M.pinv).submatrix ι_S id`. -/
theorem subJacobian_pinv_equiv {Batch : Type*} [Fintype Batch] {K N : ℕ}
    (M : Matrix Batch (Fin N) ℝ) (ι_S : Fin K ≃ Fin N) :
    (subJacobian M ι_S.toEmbedding).pinv = (M.pinv).submatrix ι_S id := by
  let P := colSelectMatrix ι_S.toEmbedding
  have hPPt : P * Pᵀ = 1 := colSelectMatrix_mul_transpose_of_equiv ι_S
  have hsub_pinv : (M.pinv).submatrix ι_S id = Pᵀ * M.pinv := by
    ext j α
    simp [P, colSelectMatrix, Matrix.mul_apply]
  rw [subJacobian_eq_mul_colSelect, hsub_pinv]
  symm
  refine Matrix.IsMoorePenroseInverse.eq_pinv ?_
  rw [Matrix.isMoorePenroseInverse_iff]
  have h1 : (M * P) * (Pᵀ * M.pinv) = M * M.pinv := by
    calc (M * P) * (Pᵀ * M.pinv)
        = M * (P * Pᵀ) * M.pinv := by simp only [Matrix.mul_assoc]
      _ = M * M.pinv := by rw [hPPt, Matrix.mul_one]
  have h2 : ((Pᵀ * M.pinv) * (M * P)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hm : (M.pinv * M)ᵀ = M.pinv * M := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.isHermitian_pinv_mul M).eq
    calc ((Pᵀ * M.pinv) * (M * P))ᵀ
        = Pᵀ * (M.pinv * M)ᵀ * P := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (Pᵀ * M.pinv) * (M * P) := by rw [hm]; simp only [Matrix.mul_assoc]
  refine ⟨?_, ?_, h1 ▸ Matrix.isHermitian_mul_pinv M, h2⟩
  · rw [h1]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_pinv_mul_self]
  · calc (Pᵀ * M.pinv) * (M * P) * (Pᵀ * M.pinv)
        = Pᵀ * M.pinv * (M * (P * Pᵀ)) * M.pinv := by simp only [Matrix.mul_assoc]
      _ = Pᵀ * (M.pinv * M * M.pinv) := by rw [hPPt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Pᵀ * M.pinv := by rw [Matrix.pinv_mul_self_mul_pinv]

/-- **Full-parameter equivalence under permutation.** When `ι_S : Fin K ≃ Fin N` is a bijection
between active and full parameters (`K = N`), `(subJacobian M ι_S.toEmbedding).pinv` equals
`(M.pinv).submatrix ι_S id`, and under the spectral-gap / cutoff condition at rank `k`, lifting
the restricted Sven update via `embedParamStep` recovers `svenStepVec M r k rtol η` identically. -/
theorem subJacobian_equiv_of_card_eq {Batch : Type*} [Fintype Batch] {K N : ℕ}
    (M : Matrix Batch (Fin N) ℝ) (ι_S : Fin K ≃ Fin N) (r : Batch → ℝ)
    (k : ℕ) (rtol η : ℝ)
    (hgap : (Matrix.toEuclideanLin M).singularValues k = 0 ∨
      (Matrix.toEuclideanLin M).singularValues k <
        rtol * (Matrix.toEuclideanLin M).singularValues 0 ∨
      ∀ i : ℕ, i < k →
        (Matrix.toEuclideanLin M).singularValues k <
          (Matrix.toEuclideanLin M).singularValues i) :
    (subJacobian M ι_S.toEmbedding).pinv = (M.pinv).submatrix ι_S id ∧
      embedParamStep ι_S.toEmbedding
          (svenStepVec (subJacobian M ι_S.toEmbedding) r k rtol η) =
        svenStepVec M r k rtol η := by
  refine ⟨subJacobian_pinv_equiv M ι_S, ?_⟩
  obtain rfl : K = N := by simpa using Fintype.card_congr ι_S
  let P := colSelectMatrix ι_S.toEmbedding
  have hPPt : P * Pᵀ = 1 := colSelectMatrix_mul_transpose_of_equiv ι_S
  let eP : EuclideanSpace ℝ (Fin K) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin K) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ x (ι_S.symm i))
      invFun := fun y ↦ WithLp.toLp 2 (fun j ↦ y (ι_S j))
      left_inv := fun x ↦ by ext j; simp
      right_inv := fun y ↦ by ext i; simp
      map_add' := fun x₁ x₂ ↦ by ext i; rfl
      map_smul' := fun c x ↦ by ext i; rfl
      norm_map' := fun x ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        simpa [EuclideanSpace.real_norm_sq_eq] using
          Equiv.sum_comp ι_S.symm (fun j ↦ x.ofLp j ^ 2) }
  have hlin_eq : Matrix.toEuclideanLin (subJacobian M ι_S.toEmbedding) =
      Matrix.toEuclideanLin M ∘ₗ
        (eP : EuclideanSpace ℝ (Fin K) →ₗ[ℝ] EuclideanSpace ℝ (Fin K)) := by
    ext x α
    simp only [LinearMap.comp_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      subJacobian_apply]
    change ∑ j : Fin K, M α (ι_S j) * x.ofLp j = ∑ i : Fin K, M α i * x.ofLp (ι_S.symm i)
    simpa using Equiv.sum_comp ι_S (fun i ↦ M α i * x.ofLp (ι_S.symm i))
  have hsv : (Matrix.toEuclideanLin (subJacobian M ι_S.toEmbedding)).singularValues =
      (Matrix.toEuclideanLin M).singularValues := by
    rw [hlin_eq]
    exact LinearMap.singularValues_comp_linearIsometryEquiv (Matrix.toEuclideanLin M) eP
  obtain ⟨U, V, σ, hU, hV, hσ, hanti, _, hM, _, hsvenM⟩ :=
    exists_compact_ordered_svd_svenTrunc M k rtol
  let V' : Matrix (Fin K) (Fin (min (Fintype.card Batch) (Fintype.card (Fin K)))) ℝ := Pᵀ * V
  have hV' : V'ᵀ * V' = 1 := by
    calc (Pᵀ * V)ᵀ * (Pᵀ * V)
        = Vᵀ * (P * Pᵀ) * V := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Vᵀ * V := by rw [hPPt, Matrix.mul_one]
      _ = 1 := hV
  have hsubM : subJacobian M ι_S.toEmbedding = U * Matrix.diagonal σ * V'ᵀ := by
    rw [subJacobian_eq_mul_colSelect]
    change M * P = U * Matrix.diagonal σ * V'ᵀ
    rw [hM]
    simp only [V', Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hgap' : (Matrix.toEuclideanLin (subJacobian M ι_S.toEmbedding)).singularValues k = 0 ∨
      (Matrix.toEuclideanLin (subJacobian M ι_S.toEmbedding)).singularValues k <
        rtol * (Matrix.toEuclideanLin (subJacobian M ι_S.toEmbedding)).singularValues 0 ∨
      ∀ i : ℕ, i < k →
        (Matrix.toEuclideanLin (subJacobian M ι_S.toEmbedding)).singularValues k <
          (Matrix.toEuclideanLin (subJacobian M ι_S.toEmbedding)).singularValues i := by
    simpa only [hsv] using hgap
  have hsven_sub := svenTruncPinv_eq_of_ordered_svd hsubM hU hV' hσ hanti k rtol hgap'
  have hsven_eq : svenTruncPinv (subJacobian M ι_S.toEmbedding) k rtol =
      Pᵀ * svenTruncPinv M k rtol := by
    rw [hsven_sub, hsvenM]
    simp only [V', hsv, Matrix.mul_assoc]
  ext i
  have hi_eq : i = ι_S.toEmbedding (ι_S.symm i) := (ι_S.apply_symm_apply i).symm
  conv_lhs => rw [hi_eq]
  rw [embedParamStep_apply_eq, svenStepVec_def, svenStepVec_def, hsven_eq]
  simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    P, colSelectMatrix, Matrix.of_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_eq_single i (fun l _ hl ↦ by simp [hl]) (by simp)]
  simp [← hi_eq]

/-- Full-parameter equivalence under permutation in the un-truncated regime `M.rank ≤ k`. -/
theorem subJacobian_equiv_of_rank_le {Batch : Type*} [Fintype Batch] {K N : ℕ}
    (M : Matrix Batch (Fin N) ℝ) (ι_S : Fin K ≃ Fin N) (r : Batch → ℝ)
    {k : ℕ} (hk : M.rank ≤ k) (rtol η : ℝ) :
    (subJacobian M ι_S.toEmbedding).pinv = (M.pinv).submatrix ι_S id ∧
      embedParamStep ι_S.toEmbedding
          (svenStepVec (subJacobian M ι_S.toEmbedding) r k rtol η) =
        svenStepVec M r k rtol η := by
  refine subJacobian_equiv_of_card_eq M ι_S r k rtol η (Or.inl ?_)
  rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin]
  exact hk

/-- **Under-parametrized regime transition via parameter batching.** Even when the full network is
strictly over-parametrized (`Fintype.card Batch < N`), so that the full natural gradient metric
`Mᵀ * M` is singular, restricting updates to an active parameter batch `ι_S : Fin K ↪ Fin N` whose
sub-Jacobian `M_S := subJacobian M ι_S` has injective column action `Function.Injective M_S.mulVec`
forces `K ≤ Fintype.card Batch`, renders `M_Sᵀ * M_S` invertible, and reduces the parameter-batched
Sven update (for `(subJacobian M ι_S).rank ≤ k` and `rtol ≤ 0`) to the analytic under-parametrized
natural gradient update `-η • (((M_Sᵀ * M_S)⁻¹ * M_Sᵀ) *ᵥ r)`. -/
theorem paramBatch_underParam_closedForm {Batch : Type*} [Fintype Batch] {N K : ℕ}
    (M : Matrix Batch (Fin N) ℝ) (ι_S : Fin K ↪ Fin N) (r : Batch → ℝ)
    {k : ℕ} {rtol : ℝ} (η : ℝ)
    (hover : Fintype.card Batch < N)
    (hinj : Function.Injective (subJacobian M ι_S).mulVec)
    (hk : (subJacobian M ι_S).rank ≤ k) (hrtol : rtol ≤ 0) :
    ¬ IsUnit (Mᵀ * M) ∧
      K ≤ Fintype.card Batch ∧
      IsUnit ((subJacobian M ι_S)ᵀ * subJacobian M ι_S) ∧
      svenStepVec (subJacobian M ι_S) r k rtol η =
        -η • ((((subJacobian M ι_S)ᵀ * subJacobian M ι_S)⁻¹ *
          (subJacobian M ι_S)ᵀ) *ᵥ r) := by
  have hM_not_unit : ¬ IsUnit (Mᵀ * M) := by
    intro hu
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card, Fintype.card_fin] at hu
    have hle : M.rank ≤ Fintype.card Batch := M.rank_le_card_height
    omega
  have hunit_conj : IsUnit ((subJacobian M ι_S)ᴴ * subJacobian M ι_S) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective (subJacobian M ι_S)).mpr hinj
  have hK_le : K ≤ Fintype.card Batch := by
    have hrank_eq : (subJacobian M ι_S).rank = K := by
      simpa using (Matrix.isUnit_conjTranspose_mul_self_iff_rank_eq_card
        (subJacobian M ι_S)).mp hunit_conj
    exact hrank_eq ▸ (subJacobian M ι_S).rank_le_card_height
  have hunit : IsUnit ((subJacobian M ι_S)ᵀ * subJacobian M ι_S) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hunit_conj
  have hpinv : (subJacobian M ι_S).pinv =
      ((subJacobian M ι_S)ᵀ * subJacobian M ι_S)⁻¹ * (subJacobian M ι_S)ᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_mulVec_injective hinj
  refine ⟨hM_not_unit, hK_le, hunit, ?_⟩
  rw [svenStepVec_def, svenTruncPinv_eq_pinv_of_rank_le_of_nonpos hk hrtol, hpinv]

/-- Under-parametrized regime transition corollary assuming `M.rank ≤ k` directly. -/
theorem paramBatch_underParam_closedForm_of_rank_le {Batch : Type*} [Fintype Batch] {N K : ℕ}
    (M : Matrix Batch (Fin N) ℝ) (ι_S : Fin K ↪ Fin N) (r : Batch → ℝ)
    {k : ℕ} {rtol : ℝ} (η : ℝ)
    (hover : Fintype.card Batch < N)
    (hinj : Function.Injective (subJacobian M ι_S).mulVec)
    (hk : M.rank ≤ k) (hrtol : rtol ≤ 0) :
    ¬ IsUnit (Mᵀ * M) ∧
      K ≤ Fintype.card Batch ∧
      IsUnit ((subJacobian M ι_S)ᵀ * subJacobian M ι_S) ∧
      svenStepVec (subJacobian M ι_S) r k rtol η =
        -η • ((((subJacobian M ι_S)ᵀ * subJacobian M ι_S)⁻¹ *
          (subJacobian M ι_S)ᵀ) *ᵥ r) :=
  paramBatch_underParam_closedForm M ι_S r η hover hinj
    ((rank_subJacobian_le M ι_S).trans hk) hrtol

end ParameterBatching

/-! ### 4. Non-degenerate witness (`N = 4` parameters on `|B| = 2` samples) -/

section MemoryMitigationWitness

/-- Non-degenerate witness on a `4`-parameter network (`N = 4`) and `2`-sample batch
(`|B| = 2 < 4`, strictly over-parametrized), demonstrating (a) singleton micro-batch Sven vs
single micro-batch Polyak-scaled SGD updates, and (b) `K = 2` parameter-batch restriction reducing
the singular `2 < 4` over-parametrized system to the invertible `2 ≤ 2` under-parametrized
analytic natural gradient closed form while freezing inactive parameters. -/
theorem memoryMitigation_witness :
    let R : (Fin 4 → ℝ) → Fin 2 → ℝ :=
      fun θ α ↦ if α = 0 then 2 * θ 0 + θ 2 - 1 else θ 1 + 3 * θ 3 - 2
    let ℓ : Fin 2 → (Fin 4 → ℝ) → ℝ := fun α θ ↦ (R θ α) ^ 2
    let θ₀ : Fin 4 → ℝ := ![1, 1, 0, 0]
    let M : Matrix (Fin 2) (Fin 4) ℝ := lossJacobian R θ₀
    let ι_S : Fin 2 ↪ Fin 4 :=
      ⟨![0, 1], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩
    let g : Fin 4 → ℝ := fun i ↦ fderiv ℝ (totalLoss ℓ) θ₀ (Pi.single i 1)
    Fintype.card (Fin 2) < 4 ∧
      ¬ IsUnit (Mᵀ * M) ∧
      svenStepVec (lossJacobian (fun θ α ↦ microBatchLoss ℓ (fun β ↦ {β}) α θ) θ₀)
          (fun α ↦ microBatchLoss ℓ (fun β ↦ {β}) α θ₀) 2 0 1 =
        ![-(1 / 5 : ℝ), 1 / 20, -(1 / 10), 3 / 20] ∧
      svenStepVec (lossJacobian (fun θ (_ : Unit) ↦ totalLoss ℓ θ) θ₀)
          (fun _ ↦ totalLoss ℓ θ₀) 1 0 1 =
        -(1 * totalLoss ℓ θ₀ / (g ⬝ᵥ g)) • g ∧
      -(1 * totalLoss ℓ θ₀ / (g ⬝ᵥ g)) • g =
        ![-(2 / 15 : ℝ), 1 / 15, -(1 / 15), 1 / 5] ∧
      svenStepVec (lossJacobian (fun θ α ↦ microBatchLoss ℓ (fun β ↦ {β}) α θ) θ₀)
          (fun α ↦ microBatchLoss ℓ (fun β ↦ {β}) α θ₀) 2 0 1 ≠
        svenStepVec (lossJacobian (fun θ (_ : Unit) ↦ totalLoss ℓ θ) θ₀)
          (fun _ ↦ totalLoss ℓ θ₀) 1 0 1 ∧
      IsUnit ((subJacobian M ι_S)ᵀ * subJacobian M ι_S) ∧
      svenStepVec (subJacobian M ι_S) (R θ₀) 2 0 1 = ![-(1 / 2 : ℝ), 1] ∧
      svenStepVec (subJacobian M ι_S) (R θ₀) 2 0 1 =
        -(1 : ℝ) • ((((subJacobian M ι_S)ᵀ * subJacobian M ι_S)⁻¹ *
          (subJacobian M ι_S)ᵀ) *ᵥ R θ₀) ∧
      (∀ i ∉ Set.range ι_S,
        paramBatchMap ι_S θ₀ (svenStepVec (subJacobian M ι_S) (R θ₀) 2 0 1) i = θ₀ i) ∧
      totalLoss ℓ (paramBatchMap ι_S θ₀ (svenStepVec (subJacobian M ι_S) (R θ₀) 2 0 1)) = 0 := by
  intro R ℓ θ₀ M ι_S g
  let p : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ := fun i ↦ ContinuousLinearMap.proj i
  have hR0_deriv : HasFDerivAt (fun θ ↦ R θ 0) ((2 : ℝ) • p 0 + p 2) θ₀ := by
    have h0 : (fun θ : Fin 4 → ℝ ↦ R θ 0) = fun θ ↦ 2 * p 0 θ + p 2 θ - 1 := by
      ext θ
      simp [R, p]
    rw [h0]
    simpa using (((p 0).hasFDerivAt.const_mul (2 : ℝ)).add (p 2).hasFDerivAt).sub_const (1 : ℝ)
  have hR1_deriv : HasFDerivAt (fun θ ↦ R θ 1) (p 1 + (3 : ℝ) • p 3) θ₀ := by
    have h1 : (fun θ : Fin 4 → ℝ ↦ R θ 1) = fun θ ↦ p 1 θ + 3 * p 3 θ - 2 := by
      ext θ
      simp [R, p]
    rw [h1]
    simpa using ((p 1).hasFDerivAt.add ((p 3).hasFDerivAt.const_mul (3 : ℝ))).sub_const (2 : ℝ)
  have hR_diff : ∀ α : Fin 2, DifferentiableAt ℝ (fun θ ↦ R θ α) θ₀ := fun α ↦ by
    fin_cases α
    · exact hR0_deriv.differentiableAt
    · exact hR1_deriv.differentiableAt
  have hℓ_diff : ∀ α : Fin 2, DifferentiableAt ℝ (fun θ ↦ ℓ α θ) θ₀ := fun α ↦
    (hR_diff α).pow 2
  have hR0_val : R θ₀ 0 = 1 := by simp [R, θ₀]; norm_num
  have hR1_val : R θ₀ 1 = -1 := by simp [R, θ₀]; norm_num
  have hM_val : M = Matrix.of ![![(2 : ℝ), 0, 1, 0], ![0, 1, 0, 3]] := by
    ext α i
    fin_cases α <;> fin_cases i <;>
      simp [M, lossJacobian_apply, hR0_deriv.fderiv, hR1_deriv.fderiv, p]
  have hℓ0_deriv : HasFDerivAt (fun θ ↦ ℓ 0 θ)
      ((2 * R θ₀ 0) • ((2 : ℝ) • p 0 + p 2)) θ₀ := by
    simpa using hR0_deriv.pow 2
  have hℓ1_deriv : HasFDerivAt (fun θ ↦ ℓ 1 θ)
      ((2 * R θ₀ 1) • (p 1 + (3 : ℝ) • p 3)) θ₀ := by
    simpa using hR1_deriv.pow 2
  let M_ℓ : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![4, 0, 2, 0], ![0, -2, 0, -6]]
  have hjac_ℓ : lossJacobian (fun θ α ↦ ℓ α θ) θ₀ = M_ℓ := by
    ext α i
    fin_cases α <;> fin_cases i <;>
      simp [M_ℓ, lossJacobian_apply, hℓ0_deriv.fderiv, hℓ1_deriv.fderiv, hR0_val, hR1_val, p] <;>
      norm_num
  let G_ℓ : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of ![![1 / 5, 0], ![0, -(1 / 20)], ![1 / 10, 0], ![0, -(3 / 20)]]
  have hMℓ_pinv : M_ℓ.pinv = G_ℓ := by
    symm
    refine Matrix.IsMoorePenroseInverse.eq_pinv ?_
    rw [Matrix.isMoorePenroseInverse_iff]
    have hMG : M_ℓ * G_ℓ = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [M_ℓ, G_ℓ, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
    have hGM_herm : (G_ℓ * M_ℓ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M_ℓ, G_ℓ, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    refine ⟨?_, ?_, hMG ▸ Matrix.isHermitian_one, hGM_herm⟩
    · rw [hMG, Matrix.one_mul]
    · rw [Matrix.mul_assoc, hMG, Matrix.mul_one]
  have hsingleton_val :
      svenStepVec (lossJacobian (fun θ α ↦ microBatchLoss ℓ (fun β ↦ {β}) α θ) θ₀)
          (fun α ↦ microBatchLoss ℓ (fun β ↦ {β}) α θ₀) 2 0 1 =
        ![-(1 / 5 : ℝ), 1 / 20, -(1 / 10), 3 / 20] := by
    rw [svenStepVec_microBatch_singleton, svenStepVec_def, hjac_ℓ,
      svenTruncPinv_eq_pinv_of_rank_le_of_nonpos
        (by simpa using M_ℓ.rank_le_card_height) (le_refl 0),
      hMℓ_pinv]
    ext i
    fin_cases i <;>
      simp [ℓ, hR0_val, hR1_val, G_ℓ, dotProduct, Fin.sum_univ_two]
  have htotal_val : totalLoss ℓ θ₀ = 2 := by
    rw [totalLoss_def, Fin.sum_univ_two]
    simp only [ℓ, Fin.isValue, hR0_val, one_pow, hR1_val]
    norm_num
  have hg_val : g = ![4, -2, 2, -6] := by
    have hsum : HasFDerivAt (totalLoss ℓ)
        (((2 * R θ₀ 0) • ((2 : ℝ) • p 0 + p 2)) +
          ((2 * R θ₀ 1) • (p 1 + (3 : ℝ) • p 3))) θ₀ := by
      have hfn : totalLoss ℓ = fun θ ↦ ℓ 0 θ + ℓ 1 θ := by
        ext θ
        rw [totalLoss_def, Fin.sum_univ_two]
      rw [hfn]
      exact hℓ0_deriv.add hℓ1_deriv
    ext i
    fin_cases i <;>
      simp [g, hsum.fderiv, hR0_val, hR1_val, p] <;> norm_num
  have hg_dot : g ⬝ᵥ g = 60 := by
    rw [hg_val, dotProduct, Fin.sum_univ_four]
    norm_num
  have hg_ne : g ⬝ᵥ g ≠ 0 := by rw [hg_dot]; norm_num
  have hsingle_eq :
      svenStepVec (lossJacobian (fun θ (_ : Unit) ↦ totalLoss ℓ θ) θ₀)
          (fun _ ↦ totalLoss ℓ θ₀) 1 0 1 =
        -(1 * totalLoss ℓ θ₀ / (g ⬝ᵥ g)) • g :=
    svenStepVec_singleMicroBatch_eq_polyakSGD hℓ_diff (le_refl 1) (by norm_num) 1 hg_ne
  have hpolyak_val :
      -(1 * totalLoss ℓ θ₀ / (g ⬝ᵥ g)) • g =
        ![-(2 / 15 : ℝ), 1 / 15, -(1 / 15), 1 / 5] := by
    rw [htotal_val, hg_dot, hg_val]
    ext i
    fin_cases i <;> simp <;> norm_num
  have hdiff_steps :
      svenStepVec (lossJacobian (fun θ α ↦ microBatchLoss ℓ (fun β ↦ {β}) α θ) θ₀)
          (fun α ↦ microBatchLoss ℓ (fun β ↦ {β}) α θ₀) 2 0 1 ≠
        svenStepVec (lossJacobian (fun θ (_ : Unit) ↦ totalLoss ℓ θ) θ₀)
          (fun _ ↦ totalLoss ℓ θ₀) 1 0 1 := by
    rw [hsingleton_val, hsingle_eq, hpolyak_val]
    intro h
    have h0 := congr_fun h 0
    norm_num at h0
  have hi0 : ι_S 0 = 0 := rfl
  have hi1 : ι_S 1 = 1 := rfl
  have hinj_sub : Function.Injective (subJacobian M ι_S).mulVec := by
    intro v₁ v₂ hv
    have hv0 := congr_fun hv 0
    have hv1 := congr_fun hv 1
    simp only [Matrix.mulVec, dotProduct, subJacobian_apply, hM_val, hi0, hi1, Fin.sum_univ_two,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hv0 hv1
    ext j
    fin_cases j <;> simp <;> linarith
  have hunder := paramBatch_underParam_closedForm M ι_S (R θ₀) 1
    (by decide : Fintype.card (Fin 2) < 4) hinj_sub
    (by simpa using (subJacobian M ι_S).rank_le_card_width) (le_refl 0)
  obtain ⟨hM_not_unit, _, hsub_unit, hsub_closed⟩ := hunder
  have hgram_eq : (subJacobian M ι_S)ᵀ * subJacobian M ι_S =
      Matrix.of ![![(4 : ℝ), 0], ![0, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [subJacobian_apply, hM_val, hi0, hi1, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hgram_inv : ((subJacobian M ι_S)ᵀ * subJacobian M ι_S)⁻¹ =
      Matrix.of ![![(1 / 4 : ℝ), 0], ![0, 1]] := by
    rw [hgram_eq]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hsub_val : svenStepVec (subJacobian M ι_S) (R θ₀) 2 0 1 = ![-(1 / 2 : ℝ), 1] := by
    rw [hsub_closed, hgram_inv]
    ext j
    fin_cases j <;>
      simp [subJacobian_apply, hM_val, hi0, hi1, hR0_val, hR1_val, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two]
    norm_num
  have hfreeze : ∀ i ∉ Set.range ι_S,
      paramBatchMap ι_S θ₀ (svenStepVec (subJacobian M ι_S) (R θ₀) 2 0 1) i = θ₀ i :=
    fun i hi ↦ paramBatchMap_freeze ι_S θ₀ _ hi
  have hzero_loss :
      totalLoss ℓ (paramBatchMap ι_S θ₀ (svenStepVec (subJacobian M ι_S) (R θ₀) 2 0 1)) = 0 := by
    rw [hsub_val, totalLoss_def, Fin.sum_univ_two]
    have hp0 : paramBatchMap ι_S θ₀ ![-(1 / 2 : ℝ), 1] 0 = 1 / 2 := by
      have h0 : (0 : Fin 4) = ι_S 0 := rfl
      rw [h0, paramBatchMap_active, ← h0]
      simp [θ₀]
      norm_num
    have hp1 : paramBatchMap ι_S θ₀ ![-(1 / 2 : ℝ), 1] 1 = 2 := by
      have h1 : (1 : Fin 4) = ι_S 1 := rfl
      rw [h1, paramBatchMap_active, ← h1]
      simp [θ₀]
      norm_num
    have hp2 : paramBatchMap ι_S θ₀ ![-(1 / 2 : ℝ), 1] 2 = 0 := by
      have h2 : (2 : Fin 4) ∉ Set.range ι_S := by
        rintro ⟨j, hj⟩
        fin_cases j
        · exact absurd hj (by decide)
        · exact absurd hj (by decide)
      rw [paramBatchMap_freeze ι_S θ₀ _ h2]
      simp [θ₀]
    have hp3 : paramBatchMap ι_S θ₀ ![-(1 / 2 : ℝ), 1] 3 = 0 := by
      have h3 : (3 : Fin 4) ∉ Set.range ι_S := by
        rintro ⟨j, hj⟩
        fin_cases j
        · exact absurd hj (by decide)
        · exact absurd hj (by decide)
      rw [paramBatchMap_freeze ι_S θ₀ _ h3]
      simp [θ₀]
    simp only [ℓ, R, Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [hp0, hp1, hp2, hp3]
    norm_num
  exact ⟨by decide, hM_not_unit, hsingleton_val, hsingle_eq, hpolyak_val, hdiff_steps,
    hsub_unit, hsub_val, hsub_closed, hfreeze, hzero_loss⟩

end MemoryMitigationWitness

end Papers.arxiv_2604_01279
