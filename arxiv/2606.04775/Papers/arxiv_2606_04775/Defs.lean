module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihoon Hong, Alice Chan, Qiyue Dai, Julian
   Skifstad, Glen Chou, "Activation Steering of Video Generation Models via Reduced-Order Linear
   Optimal Control", arXiv:2606.04775 (v1), https://arxiv.org/abs/2606.04775. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Mul

/-!
# Core Definitions for Reduced-Order Optimal Control of Activation Steering

Core definitions and immediate algebraic/evaluation APIs for reduced-order linear-quadratic
activation steering of Diffusion Transformer video generation models (`arXiv:2606.04775v1`):

1. **Flattened layer-timestep indexing**: zero-indexed (`flattenStepLayer`, `unflattenStep`,
   `unflattenLayer`, `stepLayerEquiv`) and one-indexed (`flattenOneIndexed`) grid bijections
   mapping diffusion pass and layer indices to sequential trajectory steps.
2. **Contrastive activation geometry and row-orthonormal projections**: contrastive difference
   matrices (`contrastiveMatrix`), mean raw contrastive vectors (`meanContrastiveVector`),
   row-orthonormal projection predicates (`IsRowOrthonormal`), retained/null orthogonal projectors
   (`retainedProjector`, `nullProjector`), latent projections and orthogonal decompositions
   (`latentActivation`, `retainedComponent`, `nullComponent`), unit normalization
   (`unitDirection`), captured mean-contrast energy (`capturedMeanEnergy`), and matrix Frobenius
   energy and normalized Jacobian distances (`capturedMatrixEnergy`, `normalizedFrobeniusDist`) on
   Mathlib's canonical `Matrix.Norms.Frobenius` norm.
3. **Projected dynamics and reduced-order Jacobians**: lifted latent step maps
   (`projectedStepMap`), unmodeled null-space discrepancy (`projectedNullDiscrepancy`), and
   reduced-order state and control Jacobians (`projectedStateJacobian`, `projectedInputJacobian`).
4. **Latent Linear Feature Setpoints (LLFS) and LA-LQR feedback**: projected contrastive means
   (`latentContrastiveMean`), linear feature strengths (`featureStrength`), LLFS setpoints and
   hyperplane projections (`llfsSetpoint`, `llfsTrackingError`, `llfsTargetState`,
   `llfsStateDeviation`), the online LA-LQR feedback law (`laLqrControl`), projection retention
   factors and calibrated raw-to-latent setpoints (`projectionRetentionFactor`,
   `projectedFeatureDirection`, `nullFeatureLoss`, `calibratedLatentSetpoint`,
   `rawTrackingError`, `empiricalNullCalibration`).

## Main declarations

- `Papers.arxiv_2606_04775.flattenStepLayer`, `Papers.arxiv_2606_04775.unflattenStep`,
  `Papers.arxiv_2606_04775.unflattenLayer`, `Papers.arxiv_2606_04775.stepLayerEquiv`,
  `Papers.arxiv_2606_04775.flattenOneIndexed`.
- `Papers.arxiv_2606_04775.IsRowOrthonormal`, `Papers.arxiv_2606_04775.retainedProjector`,
  `Papers.arxiv_2606_04775.nullProjector`, `Papers.arxiv_2606_04775.latentActivation`,
  `Papers.arxiv_2606_04775.retainedComponent`, `Papers.arxiv_2606_04775.nullComponent`.
- `Papers.arxiv_2606_04775.contrastiveMatrix`,
  `Papers.arxiv_2606_04775.meanContrastiveVector`, `Papers.arxiv_2606_04775.unitDirection`,
  `Papers.arxiv_2606_04775.capturedMeanEnergy`,
  `Papers.arxiv_2606_04775.capturedMatrixEnergy`,
  `Papers.arxiv_2606_04775.normalizedFrobeniusDist`.
- `Papers.arxiv_2606_04775.projectedStepMap`,
  `Papers.arxiv_2606_04775.projectedNullDiscrepancy`,
  `Papers.arxiv_2606_04775.projectedStateJacobian`,
  `Papers.arxiv_2606_04775.projectedInputJacobian`.
- `Papers.arxiv_2606_04775.latentContrastiveMean`, `Papers.arxiv_2606_04775.featureStrength`,
  `Papers.arxiv_2606_04775.llfsSetpoint`, `Papers.arxiv_2606_04775.llfsTrackingError`,
  `Papers.arxiv_2606_04775.llfsTargetState`, `Papers.arxiv_2606_04775.llfsStateDeviation`,
  `Papers.arxiv_2606_04775.laLqrControl`.
- `Papers.arxiv_2606_04775.projectionRetentionFactor`,
  `Papers.arxiv_2606_04775.projectedFeatureDirection`,
  `Papers.arxiv_2606_04775.nullFeatureLoss`,
  `Papers.arxiv_2606_04775.calibratedLatentSetpoint`,
  `Papers.arxiv_2606_04775.rawTrackingError`,
  `Papers.arxiv_2606_04775.empiricalNullCalibration`.

## Source correspondence

Compiled `arxiv.tex` (`arXiv:2606.04775v1`):
- Section 4.1 (L258--295): `flattenStepLayer`, `unflattenStep`,
  `unflattenLayer`, `stepLayerEquiv`, `flattenOneIndexed`.
- Section 4.2, Eqs. (13), (14), (16) (L366--436): `contrastiveMatrix`, `meanContrastiveVector`,
  `IsRowOrthonormal`, `retainedProjector`, `nullProjector`, `latentActivation`,
  `retainedComponent`, `nullComponent`, `capturedMeanEnergy`, `projectedStateJacobian`,
  `projectedInputJacobian`.
- Section 4.3, Eqs. (17), (18) (L440--459): `latentContrastiveMean`, `unitDirection`,
  `featureStrength`, `llfsSetpoint`.
- Section 4.4, Eqs. (19), (20) (L461--508): `llfsTrackingError`, `llfsTargetState`,
  `llfsStateDeviation`, `laLqrControl`.
- Section 4.5, Eqs. (21), (22) (L509--601): `projectionRetentionFactor`,
  `projectedFeatureDirection`, `nullFeatureLoss`, `calibratedLatentSetpoint`,
  `empiricalNullCalibration`, `projectedStepMap`, `projectedNullDiscrepancy`, `rawTrackingError`.
- Section 5, Fig. 2 (L796--809): `capturedMatrixEnergy`, `normalizedFrobeniusDist`.
-/

public section

namespace Papers.arxiv_2606_04775

open scoped Matrix

/-! ### Flattened Layer-Timestep Grid Indexing -/

section GridIndexing

/-- Zero-indexed flattened trajectory index `step * (L + 1) + layer` for a diffusion pass `step`
and block/boundary index `layer` in an `L`-block denoising architecture. -/
@[nolint defsWithUnderscore]
def flattenStepLayer (L step layer : ℕ) : ℕ :=
  step * (L + 1) + layer

lemma flattenStepLayer_def (L : ℕ) :
    flattenStepLayer L = fun step layer ↦ step * (L + 1) + layer := by rfl

@[simp, grind =]
lemma flattenStepLayer_apply (L step layer : ℕ) :
    flattenStepLayer L step layer = step * (L + 1) + layer := by rfl

/-- Diffusion pass index `s / (L + 1)` recovered from flattened trajectory index `s`. -/
@[nolint defsWithUnderscore]
def unflattenStep (L s : ℕ) : ℕ :=
  s / (L + 1)

lemma unflattenStep_def (L : ℕ) : unflattenStep L = fun s ↦ s / (L + 1) := by rfl

@[simp, grind =]
lemma unflattenStep_apply (L s : ℕ) : unflattenStep L s = s / (L + 1) := by rfl

/-- Within-pass block/boundary index `s % (L + 1)` recovered from flattened trajectory index `s`. -/
@[nolint defsWithUnderscore]
def unflattenLayer (L s : ℕ) : ℕ :=
  s % (L + 1)

lemma unflattenLayer_def (L : ℕ) : unflattenLayer L = fun s ↦ s % (L + 1) := by rfl

@[simp, grind =]
lemma unflattenLayer_apply (L s : ℕ) : unflattenLayer L s = s % (L + 1) := by rfl

/-- Every recovered block/boundary index `unflattenLayer L s` lies strictly below `L + 1`. -/
theorem unflattenLayer_lt (L s : ℕ) : unflattenLayer L s < L + 1 :=
  Nat.mod_lt s (Nat.succ_pos L)

/-- Re-flattening the recovered `(unflattenStep L s, unflattenLayer L s)` pair equals `s`. -/
theorem flattenStepLayer_unflatten (L s : ℕ) :
    flattenStepLayer L (unflattenStep L s) (unflattenLayer L s) = s := by
  simp only [flattenStepLayer_apply, unflattenStep_apply, unflattenLayer_apply]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod s (L + 1)

/-- Recovering the pass index from `flattenStepLayer L step layer` (`layer < L + 1`) yields
`step`. -/
theorem unflattenStep_flattenStepLayer (L step : ℕ) {layer : ℕ} (hl : layer < L + 1) :
    unflattenStep L (flattenStepLayer L step layer) = step := by
  simp only [unflattenStep_apply, flattenStepLayer_apply]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos L), Nat.div_eq_of_lt hl, zero_add]

/-- Recovering the block/boundary index from `flattenStepLayer L step layer` (`layer < L + 1`)
yields `layer`. -/
theorem unflattenLayer_flattenStepLayer (L step : ℕ) {layer : ℕ} (hl : layer < L + 1) :
    unflattenLayer L (flattenStepLayer L step layer) = layer := by
  simp only [unflattenLayer_apply, flattenStepLayer_apply]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]

/-- One-indexed flattened grid formula `(t - 1) * (L + 1) + l` for pass `t ≥ 1` and layer `l ≥ 1`,
shifted by `1` relative to zero-indexed `(t - 1, l - 1)`. -/
@[nolint defsWithUnderscore]
def flattenOneIndexed (L t l : ℕ) : ℕ :=
  (t - 1) * (L + 1) + l

lemma flattenOneIndexed_def (L : ℕ) :
    flattenOneIndexed L = fun t l ↦ (t - 1) * (L + 1) + l := by rfl

@[simp, grind =]
lemma flattenOneIndexed_apply (L t l : ℕ) :
    flattenOneIndexed L t l = (t - 1) * (L + 1) + l := by rfl

/-- Relation between one-indexed `(t, l)` (`1 ≤ l`) and zero-indexed `flattenStepLayer`. -/
theorem flattenOneIndexed_eq_succ_flattenStepLayer (L t : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    flattenOneIndexed L t l = flattenStepLayer L (t - 1) (l - 1) + 1 := by
  simp only [flattenOneIndexed_apply, flattenStepLayer_apply]
  omega

/-- Canonical equivalence between the two-dimensional denoising pass-layer grid
`Fin T × Fin (L + 1)` and the flattened horizon `Fin (T * (L + 1))`. -/
@[nolint defsWithUnderscore]
def stepLayerEquiv (T L : ℕ) : Fin T × Fin (L + 1) ≃ Fin (T * (L + 1)) :=
  finProdFinEquiv

@[simp, grind =]
lemma stepLayerEquiv_val (T L : ℕ) (p : Fin T × Fin (L + 1)) :
    (stepLayerEquiv T L p).val = flattenStepLayer L p.1.val p.2.val := by
  simp [stepLayerEquiv, finProdFinEquiv, flattenStepLayer_apply, Nat.add_comm, Nat.mul_comm]

@[simp, grind =]
lemma stepLayerEquiv_symm_fst_val (T L : ℕ) (s : Fin (T * (L + 1))) :
    ((stepLayerEquiv T L).symm s).1.val = unflattenStep L s.val := by
  simp [stepLayerEquiv, finProdFinEquiv]

@[simp, grind =]
lemma stepLayerEquiv_symm_snd_val (T L : ℕ) (s : Fin (T * (L + 1))) :
    ((stepLayerEquiv T L).symm s).2.val = unflattenLayer L s.val := by
  simp [stepLayerEquiv, finProdFinEquiv]

end GridIndexing

/-! ### Row-Orthonormal Projections and Contrastive Feature Geometry -/

/-- A projection matrix `P : Matrix dLat dAct ℝ` is row-orthonormal (`P Pᵀ = I`), i.e. `P = Vᵀ`
for a matrix `V` with orthonormal columns (`Vᵀ V = I`). -/
@[nolint defsWithUnderscore]
def IsRowOrthonormal {dLat dAct : Type*} [Fintype dAct] [DecidableEq dLat]
    (P : Matrix dLat dAct ℝ) : Prop :=
  P * Pᵀ = 1

lemma isRowOrthonormal_def {dLat dAct : Type*} [Fintype dAct] [DecidableEq dLat]
    (P : Matrix dLat dAct ℝ) : IsRowOrthonormal P = (P * Pᵀ = 1) := by rfl

@[simp, grind =]
lemma isRowOrthonormal_iff {dLat dAct : Type*} [Fintype dAct] [DecidableEq dLat]
    (P : Matrix dLat dAct ℝ) : IsRowOrthonormal P ↔ P * Pᵀ = 1 := by rfl

/-- Orthogonal projector `Π = Pᵀ P` onto the row space of `P` in raw activation space. -/
@[nolint defsWithUnderscore]
def retainedProjector {dLat dAct : Type*} [Fintype dLat]
    (P : Matrix dLat dAct ℝ) : Matrix dAct dAct ℝ :=
  Pᵀ * P

lemma retainedProjector_def {dLat dAct : Type*} [Fintype dLat]
    (P : Matrix dLat dAct ℝ) : retainedProjector P = Pᵀ * P := by rfl

@[simp, grind =]
lemma retainedProjector_mulVec {dLat dAct : Type*} [Fintype dLat] [Fintype dAct]
    (P : Matrix dLat dAct ℝ) (x : dAct → ℝ) :
    retainedProjector P *ᵥ x = Pᵀ *ᵥ (P *ᵥ x) := by
  rw [retainedProjector_def, Matrix.mulVec_mulVec]

/-- Complementary null-space projector `I - Π = I - Pᵀ P` in raw activation space. -/
@[nolint defsWithUnderscore]
def nullProjector {dLat dAct : Type*} [Fintype dLat] [DecidableEq dAct]
    (P : Matrix dLat dAct ℝ) : Matrix dAct dAct ℝ :=
  1 - retainedProjector P

lemma nullProjector_def {dLat dAct : Type*} [Fintype dLat] [DecidableEq dAct]
    (P : Matrix dLat dAct ℝ) : nullProjector P = 1 - retainedProjector P := by rfl

@[simp, grind =]
lemma nullProjector_mulVec {dLat dAct : Type*} [Fintype dLat] [Fintype dAct] [DecidableEq dAct]
    (P : Matrix dLat dAct ℝ) (x : dAct → ℝ) :
    nullProjector P *ᵥ x = x - Pᵀ *ᵥ (P *ᵥ x) := by
  rw [nullProjector_def, Matrix.sub_mulVec, Matrix.one_mulVec, retainedProjector_mulVec]

/-- Reduced-order latent activation `z = P x`. -/
@[nolint defsWithUnderscore]
def latentActivation {dLat dAct : Type*} [Fintype dAct]
    (P : Matrix dLat dAct ℝ) (x : dAct → ℝ) : dLat → ℝ :=
  P *ᵥ x

lemma latentActivation_def {dLat dAct : Type*} [Fintype dAct]
    (P : Matrix dLat dAct ℝ) : latentActivation P = (P *ᵥ ·) := by rfl

@[simp, grind =]
lemma latentActivation_apply {dLat dAct : Type*} [Fintype dAct]
    (P : Matrix dLat dAct ℝ) (x : dAct → ℝ) (i : dLat) :
    latentActivation P x i = (P *ᵥ x) i := by rfl

lemma latentActivation_eq_mulVec {dLat dAct : Type*} [Fintype dAct]
    (P : Matrix dLat dAct ℝ) (x : dAct → ℝ) :
    latentActivation P x = P *ᵥ x := by rfl

/-- Retained raw-space component `Pᵀ z = Pᵀ (P x) = Π x` lying in the row space of `P`. -/
@[nolint defsWithUnderscore]
def retainedComponent {dLat dAct : Type*} [Fintype dLat] [Fintype dAct]
    (P : Matrix dLat dAct ℝ) (x : dAct → ℝ) : dAct → ℝ :=
  Pᵀ *ᵥ (P *ᵥ x)

lemma retainedComponent_def {dLat dAct : Type*} [Fintype dLat] [Fintype dAct]
    (P : Matrix dLat dAct ℝ) : retainedComponent P = fun x ↦ Pᵀ *ᵥ (P *ᵥ x) := by rfl

@[simp, grind =]
lemma retainedComponent_apply {dLat dAct : Type*} [Fintype dLat] [Fintype dAct]
    (P : Matrix dLat dAct ℝ) (x : dAct → ℝ) (j : dAct) :
    retainedComponent P x j = (Pᵀ *ᵥ (P *ᵥ x)) j := by rfl

lemma retainedComponent_eq_mulVec {dLat dAct : Type*} [Fintype dLat] [Fintype dAct]
    (P : Matrix dLat dAct ℝ) (x : dAct → ℝ) :
    retainedComponent P x = retainedProjector P *ᵥ x :=
  (retainedProjector_mulVec P x).symm

/-- Orthogonal null-space component `x^⊥ = (I - Π) x = x - Pᵀ (P x)` discarded by `P`. -/
@[nolint defsWithUnderscore]
def nullComponent {dLat dAct : Type*} [Fintype dLat] [Fintype dAct] [DecidableEq dAct]
    (P : Matrix dLat dAct ℝ) (x : dAct → ℝ) : dAct → ℝ :=
  nullProjector P *ᵥ x

lemma nullComponent_def {dLat dAct : Type*} [Fintype dLat] [Fintype dAct] [DecidableEq dAct]
    (P : Matrix dLat dAct ℝ) (x : dAct → ℝ) :
    nullComponent P x = nullProjector P *ᵥ x := by rfl

@[simp, grind =]
lemma nullComponent_apply {dLat dAct : Type*} [Fintype dLat] [Fintype dAct] [DecidableEq dAct]
    (P : Matrix dLat dAct ℝ) (x : dAct → ℝ) (j : dAct) :
    nullComponent P x j = (x - Pᵀ *ᵥ (P *ᵥ x)) j := by
  rw [nullComponent_def, nullProjector_mulVec]

lemma nullComponent_eq_sub {dLat dAct : Type*} [Fintype dLat] [Fintype dAct] [DecidableEq dAct]
    (P : Matrix dLat dAct ℝ) (x : dAct → ℝ) :
    nullComponent P x = x - retainedComponent P x :=
  nullProjector_mulVec P x

/-- Contrastive activation matrix `C ∈ ℝ^{N × D_act}` whose `n`-th row is `xPos n - xNeg n`. -/
@[nolint defsWithUnderscore]
def contrastiveMatrix {dAct : Type*} {N : ℕ} (xPos xNeg : Fin N → dAct → ℝ) :
    Matrix (Fin N) dAct ℝ :=
  Matrix.of fun n j ↦ xPos n j - xNeg n j

lemma contrastiveMatrix_def {dAct : Type*} {N : ℕ} (xPos xNeg : Fin N → dAct → ℝ) :
    contrastiveMatrix xPos xNeg = Matrix.of fun n j ↦ xPos n j - xNeg n j := by rfl

@[simp, grind =]
lemma contrastiveMatrix_apply {dAct : Type*} {N : ℕ} (xPos xNeg : Fin N → dAct → ℝ)
    (n : Fin N) (j : dAct) :
    contrastiveMatrix xPos xNeg n j = xPos n j - xNeg n j := by rfl

/-- Mean raw contrastive activation vector `μ = (1 / N) ∑_{n=1}^N (xPos n - xNeg n)`. -/
@[nolint defsWithUnderscore]
noncomputable def meanContrastiveVector {dAct : Type*} {N : ℕ}
    (xPos xNeg : Fin N → dAct → ℝ) : dAct → ℝ :=
  (N : ℝ)⁻¹ • ∑ n : Fin N, (xPos n - xNeg n)

lemma meanContrastiveVector_def {dAct : Type*} {N : ℕ} (xPos xNeg : Fin N → dAct → ℝ) :
    meanContrastiveVector xPos xNeg = (N : ℝ)⁻¹ • ∑ n : Fin N, (xPos n - xNeg n) := by rfl

@[simp, grind =]
lemma meanContrastiveVector_apply {dAct : Type*} {N : ℕ} (xPos xNeg : Fin N → dAct → ℝ)
    (j : dAct) :
    meanContrastiveVector xPos xNeg j =
      (N : ℝ)⁻¹ * ∑ n : Fin N, (xPos n j - xNeg n j) := by
  simp [meanContrastiveVector_def, Finset.sum_apply]

/-- Euclidean unit-direction normalization `v / ‖v‖₂`. -/
@[nolint defsWithUnderscore]
noncomputable def unitDirection {α : Type*} [Fintype α] (v : α → ℝ) : α → ℝ :=
  (‖WithLp.toLp 2 v‖)⁻¹ • v

lemma unitDirection_def {α : Type*} [Fintype α] (v : α → ℝ) :
    unitDirection v = (‖WithLp.toLp 2 v‖)⁻¹ • v := by rfl

@[simp, grind =]
lemma unitDirection_apply {α : Type*} [Fintype α] (v : α → ℝ) (i : α) :
    unitDirection v i = (‖WithLp.toLp 2 v‖)⁻¹ * v i := by rfl

/-- Captured mean-contrast energy fraction `ρ = ‖P μ‖₂² / ‖μ‖₂²`. -/
@[nolint defsWithUnderscore]
noncomputable def capturedMeanEnergy {dLat dAct : Type*} [Fintype dLat] [Fintype dAct]
    (P : Matrix dLat dAct ℝ) (μ : dAct → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (P *ᵥ μ)‖ ^ 2 / ‖WithLp.toLp 2 μ‖ ^ 2

lemma capturedMeanEnergy_def {dLat dAct : Type*} [Fintype dLat] [Fintype dAct]
    (P : Matrix dLat dAct ℝ) (μ : dAct → ℝ) :
    capturedMeanEnergy P μ = ‖WithLp.toLp 2 (P *ᵥ μ)‖ ^ 2 / ‖WithLp.toLp 2 μ‖ ^ 2 := by rfl

section MatrixFrobenius
open scoped Matrix.Norms.Frobenius

/-- Proportion of Frobenius energy of a contrastive matrix `C` captured in the right subspace
spanned by columns of `V` (`‖C * V‖ ^ 2 / ‖C‖ ^ 2` under `Matrix.Norms.Frobenius`). -/
@[nolint defsWithUnderscore]
noncomputable def capturedMatrixEnergy {r dAct dLat : Type*} [Fintype r] [Fintype dAct]
    [Fintype dLat] (C : Matrix r dAct ℝ) (V : Matrix dAct dLat ℝ) : ℝ :=
  ‖C * V‖ ^ 2 / ‖C‖ ^ 2

lemma capturedMatrixEnergy_def {r dAct dLat : Type*} [Fintype r] [Fintype dAct] [Fintype dLat]
    (C : Matrix r dAct ℝ) (V : Matrix dAct dLat ℝ) :
    capturedMatrixEnergy C V = ‖C * V‖ ^ 2 / ‖C‖ ^ 2 := by rfl

/-- Normalized pairwise Frobenius distance between Jacobians `A i` and `A j` across a family of
`M` prompts: `‖A i - A j‖ / ((1 / M) ∑_k ‖A k‖)` under `Matrix.Norms.Frobenius`. -/
@[nolint defsWithUnderscore]
noncomputable def normalizedFrobeniusDist {m n : Type*} [Fintype m] [Fintype n] {M : ℕ}
    (A : Fin M → Matrix m n ℝ) (i j : Fin M) : ℝ :=
  ‖A i - A j‖ / ((M : ℝ)⁻¹ * ∑ k : Fin M, ‖A k‖)

lemma normalizedFrobeniusDist_def {m n : Type*} [Fintype m] [Fintype n] {M : ℕ}
    (A : Fin M → Matrix m n ℝ) (i j : Fin M) :
    normalizedFrobeniusDist A i j =
      ‖A i - A j‖ / ((M : ℝ)⁻¹ * ∑ k : Fin M, ‖A k‖) := by rfl

end MatrixFrobenius

/-! ### Projected Dynamics and Reduced-Order Linearization -/

/-- Lifted latent transition map `g_s(z, u) = P_{s+1} f_s(P_sᵀ z + n̄_s, u)` using a nominal
null-space component `nBar`. -/
@[nolint defsWithUnderscore]
def projectedStepMap {dAct dLat dCtrl : Type*} [Fintype dAct] [Fintype dLat]
    (PNext PCurr : Matrix dLat dAct ℝ)
    (f : (dAct → ℝ) → (dCtrl → ℝ) → (dAct → ℝ)) (nBar : dAct → ℝ)
    (z : dLat → ℝ) (u : dCtrl → ℝ) : dLat → ℝ :=
  PNext *ᵥ f (PCurrᵀ *ᵥ z + nBar) u

lemma projectedStepMap_def {dAct dLat dCtrl : Type*} [Fintype dAct] [Fintype dLat]
    (PNext PCurr : Matrix dLat dAct ℝ)
    (f : (dAct → ℝ) → (dCtrl → ℝ) → (dAct → ℝ)) (nBar : dAct → ℝ) :
    projectedStepMap PNext PCurr f nBar = fun z u ↦ PNext *ᵥ f (PCurrᵀ *ᵥ z + nBar) u := by rfl

@[simp, grind =]
lemma projectedStepMap_apply {dAct dLat dCtrl : Type*} [Fintype dAct] [Fintype dLat]
    (PNext PCurr : Matrix dLat dAct ℝ)
    (f : (dAct → ℝ) → (dCtrl → ℝ) → (dAct → ℝ)) (nBar : dAct → ℝ)
    (z : dLat → ℝ) (u : dCtrl → ℝ) (i : dLat) :
    projectedStepMap PNext PCurr f nBar z u i =
      (PNext *ᵥ f (PCurrᵀ *ᵥ z + nBar) u) i := by rfl

/-- Unmodeled null-space discrepancy `ω_s(x, u) = P_{s+1} f_s(x, u) - g_s(P_s x, u)` between the
projected raw transition and the nominal-null-space lifted latent model. -/
@[nolint defsWithUnderscore]
def projectedNullDiscrepancy {dAct dLat dCtrl : Type*} [Fintype dAct] [Fintype dLat]
    (PNext PCurr : Matrix dLat dAct ℝ)
    (f : (dAct → ℝ) → (dCtrl → ℝ) → (dAct → ℝ)) (nBar : dAct → ℝ)
    (x : dAct → ℝ) (u : dCtrl → ℝ) : dLat → ℝ :=
  PNext *ᵥ f x u - projectedStepMap PNext PCurr f nBar (PCurr *ᵥ x) u

lemma projectedNullDiscrepancy_def {dAct dLat dCtrl : Type*} [Fintype dAct] [Fintype dLat]
    (PNext PCurr : Matrix dLat dAct ℝ)
    (f : (dAct → ℝ) → (dCtrl → ℝ) → (dAct → ℝ)) (nBar : dAct → ℝ) :
    projectedNullDiscrepancy PNext PCurr f nBar =
      fun x u ↦ PNext *ᵥ f x u - projectedStepMap PNext PCurr f nBar (PCurr *ᵥ x) u := by rfl

@[simp, grind =]
lemma projectedNullDiscrepancy_apply {dAct dLat dCtrl : Type*} [Fintype dAct] [Fintype dLat]
    (PNext PCurr : Matrix dLat dAct ℝ)
    (f : (dAct → ℝ) → (dCtrl → ℝ) → (dAct → ℝ)) (nBar : dAct → ℝ)
    (x : dAct → ℝ) (u : dCtrl → ℝ) (i : dLat) :
    projectedNullDiscrepancy PNext PCurr f nBar x u i =
      (PNext *ᵥ f x u) i - projectedStepMap PNext PCurr f nBar (PCurr *ᵥ x) u i := by rfl

/-- Reduced-order latent state Jacobian `Ã_s = P_{s+1} A_s P_sᵀ ∈ ℝ^{D_lat × D_lat}`. -/
@[nolint defsWithUnderscore]
def projectedStateJacobian {dAct dLat : Type*} [Fintype dAct]
    (PNext PCurr : Matrix dLat dAct ℝ) (A : Matrix dAct dAct ℝ) : Matrix dLat dLat ℝ :=
  PNext * A * PCurrᵀ

lemma projectedStateJacobian_def {dAct dLat : Type*} [Fintype dAct]
    (PNext PCurr : Matrix dLat dAct ℝ) (A : Matrix dAct dAct ℝ) :
    projectedStateJacobian PNext PCurr A = PNext * A * PCurrᵀ := by rfl

@[simp, grind =]
lemma projectedStateJacobian_mulVec {dAct dLat : Type*} [Fintype dAct] [Fintype dLat]
    (PNext PCurr : Matrix dLat dAct ℝ) (A : Matrix dAct dAct ℝ) (dz : dLat → ℝ) :
    projectedStateJacobian PNext PCurr A *ᵥ dz = PNext *ᵥ (A *ᵥ (PCurrᵀ *ᵥ dz)) := by
  rw [projectedStateJacobian_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Reduced-order latent control Jacobian `B̃_s = P_{s+1} B_s ∈ ℝ^{D_lat × D_ctrl}`. -/
@[nolint defsWithUnderscore]
def projectedInputJacobian {dAct dLat dCtrl : Type*} [Fintype dAct]
    (PNext : Matrix dLat dAct ℝ) (B : Matrix dAct dCtrl ℝ) : Matrix dLat dCtrl ℝ :=
  PNext * B

lemma projectedInputJacobian_def {dAct dLat dCtrl : Type*} [Fintype dAct]
    (PNext : Matrix dLat dAct ℝ) (B : Matrix dAct dCtrl ℝ) :
    projectedInputJacobian PNext B = PNext * B := by rfl

@[simp, grind =]
lemma projectedInputJacobian_mulVec {dAct dLat dCtrl : Type*} [Fintype dAct] [Fintype dCtrl]
    (PNext : Matrix dLat dAct ℝ) (B : Matrix dAct dCtrl ℝ) (du : dCtrl → ℝ) :
    projectedInputJacobian PNext B *ᵥ du = PNext *ᵥ (B *ᵥ du) := by
  rw [projectedInputJacobian_def, Matrix.mulVec_mulVec]

/-! ### Latent Linear Feature Setpoints (LLFS) and LA-LQR Feedback -/

/-- Latent contrastive mean vector `e_s^z = (1 / N) ∑_{n=1}^N P_s (xPos n - xNeg n)`. -/
@[nolint defsWithUnderscore]
noncomputable def latentContrastiveMean {dAct dLat : Type*} [Fintype dAct] {N : ℕ}
    (P : Matrix dLat dAct ℝ) (xPos xNeg : Fin N → dAct → ℝ) : dLat → ℝ :=
  (N : ℝ)⁻¹ • ∑ n : Fin N, P *ᵥ (xPos n - xNeg n)

lemma latentContrastiveMean_def {dAct dLat : Type*} [Fintype dAct] {N : ℕ}
    (P : Matrix dLat dAct ℝ) (xPos xNeg : Fin N → dAct → ℝ) :
    latentContrastiveMean P xPos xNeg =
      (N : ℝ)⁻¹ • ∑ n : Fin N, P *ᵥ (xPos n - xNeg n) := by rfl

@[simp, grind =]
lemma latentContrastiveMean_apply {dAct dLat : Type*} [Fintype dAct] {N : ℕ}
    (P : Matrix dLat dAct ℝ) (xPos xNeg : Fin N → dAct → ℝ) (i : dLat) :
    latentContrastiveMean P xPos xNeg i =
      (N : ℝ)⁻¹ * ∑ n : Fin N, (P *ᵥ (xPos n - xNeg n)) i := by
  simp [latentContrastiveMean_def, Finset.sum_apply]

/-- Linear feature strength `β = vᵀ w = v ⬝ᵥ w` along a feature direction `v`. -/
@[nolint defsWithUnderscore]
def featureStrength {α : Type*} [Fintype α] (v w : α → ℝ) : ℝ :=
  v ⬝ᵥ w

lemma featureStrength_def {α : Type*} [Fintype α] (v : α → ℝ) :
    featureStrength v = (v ⬝ᵥ ·) := by rfl

@[simp, grind =]
lemma featureStrength_apply {α : Type*} [Fintype α] (v w : α → ℝ) :
    featureStrength v w = v ⬝ᵥ w := by rfl

/-- Latent linear feature setpoint `β_s^{z,*} = λ ‖e_s^z‖₂` scaled by strength `lam`. -/
@[nolint defsWithUnderscore]
noncomputable def llfsSetpoint {dLat : Type*} [Fintype dLat] (lam : ℝ) (ez : dLat → ℝ) : ℝ :=
  lam * ‖WithLp.toLp 2 ez‖

lemma llfsSetpoint_def {dLat : Type*} [Fintype dLat] (lam : ℝ) (ez : dLat → ℝ) :
    llfsSetpoint lam ez = lam * ‖WithLp.toLp 2 ez‖ := by rfl

/-- Online LLFS scalar tracking error `α_s = β_s^{z,*} - (v_s^z)ᵀ z_s`. -/
@[nolint defsWithUnderscore]
def llfsTrackingError {dLat : Type*} [Fintype dLat] (betaStar : ℝ) (vz z : dLat → ℝ) : ℝ :=
  betaStar - vz ⬝ᵥ z

lemma llfsTrackingError_def {dLat : Type*} [Fintype dLat] (betaStar : ℝ) (vz z : dLat → ℝ) :
    llfsTrackingError betaStar vz z = betaStar - vz ⬝ᵥ z := by rfl

@[simp, grind =]
lemma llfsTrackingError_eq {dLat : Type*} [Fintype dLat] (betaStar : ℝ) (vz z : dLat → ℝ) :
    llfsTrackingError betaStar vz z = betaStar - vz ⬝ᵥ z := by rfl

/-- Minimum-norm latent setpoint target `z'_s = z_s + α_s v_s^z` for tracking error `α_s`. -/
@[nolint defsWithUnderscore]
def llfsTargetState {dLat : Type*} [Fintype dLat] (betaStar : ℝ) (vz z : dLat → ℝ) : dLat → ℝ :=
  z + llfsTrackingError betaStar vz z • vz

lemma llfsTargetState_def {dLat : Type*} [Fintype dLat] (betaStar : ℝ) (vz z : dLat → ℝ) :
    llfsTargetState betaStar vz z = z + (betaStar - vz ⬝ᵥ z) • vz := by rfl

@[simp, grind =]
lemma llfsTargetState_apply {dLat : Type*} [Fintype dLat] (betaStar : ℝ) (vz z : dLat → ℝ)
    (i : dLat) :
    llfsTargetState betaStar vz z i = z i + (betaStar - vz ⬝ᵥ z) * vz i := by rfl

/-- Latent state tracking deviation `δz_s = z_s - z'_s`. -/
@[nolint defsWithUnderscore]
def llfsStateDeviation {dLat : Type*} [Fintype dLat] (betaStar : ℝ) (vz z : dLat → ℝ) :
    dLat → ℝ :=
  z - llfsTargetState betaStar vz z

lemma llfsStateDeviation_def {dLat : Type*} [Fintype dLat] (betaStar : ℝ) (vz z : dLat → ℝ) :
    llfsStateDeviation betaStar vz z = z - llfsTargetState betaStar vz z := by rfl

@[simp, grind =]
lemma llfsStateDeviation_apply {dLat : Type*} [Fintype dLat] (betaStar : ℝ) (vz z : dLat → ℝ)
    (i : dLat) :
    llfsStateDeviation betaStar vz z i = -((betaStar - vz ⬝ᵥ z) * vz i) := by
  simp only [llfsStateDeviation_def, Pi.sub_apply, llfsTargetState_apply]
  ring

/-- Online Latent Activation LQR (LA-LQR) feedback intervention `u_s^* = ū_s - K_s δz_s`. -/
@[nolint defsWithUnderscore]
def laLqrControl {dLat dCtrl : Type*} [Fintype dLat] (uBar : dCtrl → ℝ)
    (K : Matrix dCtrl dLat ℝ) (betaStar : ℝ) (vz z : dLat → ℝ) : dCtrl → ℝ :=
  uBar - K *ᵥ llfsStateDeviation betaStar vz z

lemma laLqrControl_def {dLat dCtrl : Type*} [Fintype dLat] (uBar : dCtrl → ℝ)
    (K : Matrix dCtrl dLat ℝ) (betaStar : ℝ) (vz z : dLat → ℝ) :
    laLqrControl uBar K betaStar vz z = uBar - K *ᵥ llfsStateDeviation betaStar vz z := by rfl

@[simp, grind =]
lemma laLqrControl_apply {dLat dCtrl : Type*} [Fintype dLat] (uBar : dCtrl → ℝ)
    (K : Matrix dCtrl dLat ℝ) (betaStar : ℝ) (vz z : dLat → ℝ) (j : dCtrl) :
    laLqrControl uBar K betaStar vz z j =
      uBar j - (K *ᵥ llfsStateDeviation betaStar vz z) j := by rfl

/-- Projection retention factor `γ_s = ‖P_s v_s^x‖₂` of a raw feature direction `vx`. -/
@[nolint defsWithUnderscore]
noncomputable def projectionRetentionFactor {dLat dAct : Type*} [Fintype dLat] [Fintype dAct]
    (P : Matrix dLat dAct ℝ) (vx : dAct → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (P *ᵥ vx)‖

lemma projectionRetentionFactor_def {dLat dAct : Type*} [Fintype dLat] [Fintype dAct]
    (P : Matrix dLat dAct ℝ) (vx : dAct → ℝ) :
    projectionRetentionFactor P vx = ‖WithLp.toLp 2 (P *ᵥ vx)‖ := by rfl

/-- Normalized projected feature direction `v_s^z = P_s v_s^x / γ_s`. -/
@[nolint defsWithUnderscore]
noncomputable def projectedFeatureDirection {dLat dAct : Type*} [Fintype dLat] [Fintype dAct]
    (P : Matrix dLat dAct ℝ) (vx : dAct → ℝ) : dLat → ℝ :=
  (projectionRetentionFactor P vx)⁻¹ • (P *ᵥ vx)

lemma projectedFeatureDirection_def {dLat dAct : Type*} [Fintype dLat] [Fintype dAct]
    (P : Matrix dLat dAct ℝ) (vx : dAct → ℝ) :
    projectedFeatureDirection P vx =
      (projectionRetentionFactor P vx)⁻¹ • (P *ᵥ vx) := by rfl

@[simp, grind =]
lemma projectedFeatureDirection_apply {dLat dAct : Type*} [Fintype dLat] [Fintype dAct]
    (P : Matrix dLat dAct ℝ) (vx : dAct → ℝ) (i : dLat) :
    projectedFeatureDirection P vx i =
      (projectionRetentionFactor P vx)⁻¹ * (P *ᵥ vx) i := by rfl

/-- Feature component discarded by the projection: `η_s(x_s) = ((I - Π_s) v_s^x)ᵀ x_s`. -/
@[nolint defsWithUnderscore]
def nullFeatureLoss {dLat dAct : Type*} [Fintype dLat] [Fintype dAct] [DecidableEq dAct]
    (P : Matrix dLat dAct ℝ) (vx x : dAct → ℝ) : ℝ :=
  (nullProjector P *ᵥ vx) ⬝ᵥ x

lemma nullFeatureLoss_def {dLat dAct : Type*} [Fintype dLat] [Fintype dAct] [DecidableEq dAct]
    (P : Matrix dLat dAct ℝ) (vx x : dAct → ℝ) :
    nullFeatureLoss P vx x = (nullProjector P *ᵥ vx) ⬝ᵥ x := by rfl

@[simp, grind =]
lemma nullFeatureLoss_apply {dLat dAct : Type*} [Fintype dLat] [Fintype dAct] [DecidableEq dAct]
    (P : Matrix dLat dAct ℝ) (vx x : dAct → ℝ) :
    nullFeatureLoss P vx x = (vx - Pᵀ *ᵥ (P *ᵥ vx)) ⬝ᵥ x := by
  rw [nullFeatureLoss_def, nullProjector_mulVec]

/-- Projection-calibrated latent setpoint `β_s^{z,⋆} = (β_s^{x,⋆} - η̄_s) / γ_s`. -/
@[nolint defsWithUnderscore]
noncomputable def calibratedLatentSetpoint (betaXStar etaBar gamma : ℝ) : ℝ :=
  (betaXStar - etaBar) / gamma

lemma calibratedLatentSetpoint_def (betaXStar etaBar gamma : ℝ) :
    calibratedLatentSetpoint betaXStar etaBar gamma = (betaXStar - etaBar) / gamma := by rfl

@[simp, grind =]
lemma calibratedLatentSetpoint_eq (betaXStar etaBar gamma : ℝ) :
    calibratedLatentSetpoint betaXStar etaBar gamma = (betaXStar - etaBar) / gamma := by rfl

/-- Empirical null-space calibration average `η̄_s = (1 / M) ∑_{p=1}^M η_s(x_s(p))` over a
calibration dataset of size `M`. -/
@[nolint defsWithUnderscore]
noncomputable def empiricalNullCalibration {dLat dAct : Type*} [Fintype dLat] [Fintype dAct]
    [DecidableEq dAct] {M : ℕ} (P : Matrix dLat dAct ℝ) (vx : dAct → ℝ)
    (xCal : Fin M → dAct → ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ p : Fin M, nullFeatureLoss P vx (xCal p)

lemma empiricalNullCalibration_def {dLat dAct : Type*} [Fintype dLat] [Fintype dAct]
    [DecidableEq dAct] {M : ℕ} (P : Matrix dLat dAct ℝ) (vx : dAct → ℝ)
    (xCal : Fin M → dAct → ℝ) :
    empiricalNullCalibration P vx xCal =
      (M : ℝ)⁻¹ * ∑ p : Fin M, nullFeatureLoss P vx (xCal p) := by rfl

/-- Raw-space linear feature tracking error `ε_s^x = (v_s^x)ᵀ x_s - β_s^{x,⋆}`. -/
@[nolint defsWithUnderscore]
def rawTrackingError {dAct : Type*} [Fintype dAct] (vx x : dAct → ℝ) (betaXStar : ℝ) : ℝ :=
  vx ⬝ᵥ x - betaXStar

lemma rawTrackingError_def {dAct : Type*} [Fintype dAct] (vx x : dAct → ℝ) (betaXStar : ℝ) :
    rawTrackingError vx x betaXStar = vx ⬝ᵥ x - betaXStar := by rfl

@[simp, grind =]
lemma rawTrackingError_eq {dAct : Type*} [Fintype dAct] (vx x : dAct → ℝ) (betaXStar : ℝ) :
    rawTrackingError vx x betaXStar = vx ⬝ᵥ x - betaXStar := by rfl

end Papers.arxiv_2606_04775
