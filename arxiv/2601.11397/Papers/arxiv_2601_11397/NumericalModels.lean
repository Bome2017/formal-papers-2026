module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emma Hart, Bas Peters, Julianne Chung,
   Matthias Chung, "Latent Space Inference via Paired Autoencoders", arXiv:2601.11397 (v1),
   https://arxiv.org/abs/2601.11397. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2601_11397.PAIRFramework

import Mathlib.Tactic.NormNum

/-!
# Numerical Models, Masking Projections, and OOD Diagnostic Metrics

Formalization of Section 4.1 empirical losses, column-masking
projections, CT sinogram masks, and Section 4 out-of-distribution (OOD) diagnostic metrics from Emma
Hart, Bas Peters, Julianne Chung, and Matthias Chung, *"Latent Space Inference via Paired
Autoencoders"* (`arXiv:2601.11397v1`):

1. **Frobenius matrix norm and empirical encoder-decoder / PAIR losses**:
   `frobeniusNorm`, isometric equivalence `matToEuclid` / `euclidToMat` with
   `EuclideanSpace ℝ (Fin rows × Fin cols)`, end-to-end encoder-decoder loss `edLoss`, matrix
   PAIR loss `matrixPairLoss`,
   nonnegativity, and zero-loss equivalences.
2. **Column-masking projection operators (`P_rand`, `P_rect`, `\tilde{P}_rand`, `\tilde{P}_rect`)**:
   `colMaskMat`, `colMaskLinear`, idempotence (`colMaskMat_idem`), Pythagorean Frobenius
   decomposition (`frobeniusNorm_sq_colMask_add_compl`), orthogonal projection best-approximation
   optimality (`colMaskMat_best_approx`), global `1`-Lipschitzness (`L_P = 1`), restricted
   isometry (`\alpha_P = \beta_P = 1`) on column-supported matrices, connections to Section 3.2
   LSI error and residual bounds (`colMask_lsi_error_bound`, `colMask_actual_proj_res_bound`),
   and concrete CT `96 × 181` sinogram (`181 - 45 = 136` retained angles) and `52 × 52` image mask
   witnesses (`ctPRand`, `ctPRect`, `ctPRandTilde`, `ctPRectTilde`) proving pairwise distinctness
   and angle counts.
3. **PAIR out-of-distribution (OOD) diagnostic metrics and relative reconstruction error**:
   `relReconError`, `relResidualEstimate`, `relAutoencodedDataDiff`, and the LSI diagnostic
   coupling bound `relResidualEstimate_lsi_le`.

## Source correspondence

From `main.tex` (`arXiv:2601.11397v1`, Section 4):

- `\label{eq:EDloss}`: `frobeniusNorm`, `edSampleLoss`, `edLoss`, `edLoss_nonneg`,
  `edLoss_eq_zero_iff`, `matrixPairLoss`, `matrixPairLoss_eq_zero_iff`.
- Example 1 column-masking projections and CT dimensions (lines 345–362): `colMaskMat`,
  `colMaskLinear`, `colMaskMat_idem`, `frobeniusNorm_sq_colMask_add_compl`,
  `colMaskMat_best_approx`, `colMaskMat_lipschitz`, `colMaskMat_restricted_isometry`,
  `colMask_lsi_error_bound`, `colMask_actual_proj_res_bound`, `ctPRand`, `ctPRect`,
  `ctPRandTilde`, `ctPRectTilde`, `ctMasks_pairwise_ne`, `ctMasks_retained_card`.
- `\label{tab:results_all}` & `\label{fig:OODmetrics}`: `relReconError`, `relResidualEstimate`,
  `relAutoencodedDataDiff`, `relResidualEstimate_lsi_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_11397

open Matrix WithLp

/-! ### 1. Frobenius Matrix Norm and Empirical Encoder-Decoder / PAIR Losses -/

section FrobeniusAndLosses

/-- Frobenius norm `‖M‖_F = √(∑_{i,j} M_{i,j}^2)` on real `rows × cols` matrices. -/
noncomputable def frobeniusNorm {rows cols : ℕ} (M : Matrix (Fin rows) (Fin cols) ℝ) : ℝ :=
  @Norm.norm (Matrix (Fin rows) (Fin cols) ℝ)
    Matrix.frobeniusSeminormedAddCommGroup.toNorm M

theorem frobeniusNorm_def {rows cols : ℕ} (M : Matrix (Fin rows) (Fin cols) ℝ) :
    frobeniusNorm M =
      @Norm.norm (Matrix (Fin rows) (Fin cols) ℝ)
        Matrix.frobeniusSeminormedAddCommGroup.toNorm M :=
  rfl

theorem frobeniusNorm_nonneg {rows cols : ℕ} (M : Matrix (Fin rows) (Fin cols) ℝ) :
    0 ≤ frobeniusNorm M :=
  @norm_nonneg _ Matrix.frobeniusSeminormedAddCommGroup.toSeminormedAddGroup M

@[simp]
theorem frobeniusNorm_zero (rows cols : ℕ) :
    frobeniusNorm (0 : Matrix (Fin rows) (Fin cols) ℝ) = 0 :=
  @norm_zero _ Matrix.frobeniusSeminormedAddCommGroup.toSeminormedAddGroup

@[simp]
theorem frobeniusNorm_eq_zero_iff {rows cols : ℕ} (M : Matrix (Fin rows) (Fin cols) ℝ) :
    frobeniusNorm M = 0 ↔ M = 0 :=
  @norm_eq_zero _ Matrix.frobeniusNormedAddCommGroup.toNormedAddGroup M

theorem frobeniusNorm_sub_comm {rows cols : ℕ} (M₁ M₂ : Matrix (Fin rows) (Fin cols) ℝ) :
    frobeniusNorm (M₁ - M₂) = frobeniusNorm (M₂ - M₁) :=
  @norm_sub_rev _ Matrix.frobeniusSeminormedAddCommGroup.toSeminormedAddGroup M₁ M₂

theorem frobeniusNorm_sub_le {rows cols : ℕ} (M₁ M₂ M₃ : Matrix (Fin rows) (Fin cols) ℝ) :
    frobeniusNorm (M₁ - M₃) ≤ frobeniusNorm (M₁ - M₂) + frobeniusNorm (M₂ - M₃) :=
  @norm_sub_le_norm_sub_add_norm_sub _
    Matrix.frobeniusSeminormedAddCommGroup.toSeminormedAddGroup M₁ M₂ M₃

theorem frobeniusNorm_smul {rows cols : ℕ} (c : ℝ) (M : Matrix (Fin rows) (Fin cols) ℝ) :
    frobeniusNorm (c • M) = |c| * frobeniusNorm M := by
  simpa [frobeniusNorm_def, Real.norm_eq_abs] using
    @norm_smul ℝ (Matrix (Fin rows) (Fin cols) ℝ) _
      Matrix.frobeniusSeminormedAddCommGroup.toNorm _
      Matrix.frobeniusNormSMulClass c M

/-- Squared Frobenius norm equals the sum of squared entries `∑ i, ∑ j, (M i j)^2`. -/
theorem frobeniusNorm_sq {rows cols : ℕ} (M : Matrix (Fin rows) (Fin cols) ℝ) :
    frobeniusNorm M ^ 2 = ∑ i : Fin rows, ∑ j : Fin cols, (M i j) ^ 2 := by
  have hdef : frobeniusNorm M =
      (∑ i : Fin rows, ∑ j : Fin cols, ‖M i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [frobeniusNorm_def]
    exact @Matrix.frobenius_norm_def (Fin rows) (Fin cols) ℝ _ _ _ M
  have hnonneg : 0 ≤ ∑ i : Fin rows, ∑ j : Fin cols, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [hdef, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnonneg]
  simp [Real.norm_eq_abs]

/-- Isometric embedding of `Matrix (Fin rows) (Fin cols) ℝ` into
`EuclideanSpace ℝ (Fin rows × Fin cols)`. -/
noncomputable def matToEuclid {rows cols : ℕ} (M : Matrix (Fin rows) (Fin cols) ℝ) :
    EuclideanSpace ℝ (Fin rows × Fin cols) :=
  WithLp.toLp 2 (fun p : Fin rows × Fin cols ↦ M p.1 p.2)

/-- Inverse coordinate map from `EuclideanSpace ℝ (Fin rows × Fin cols)` to
`Matrix (Fin rows) (Fin cols) ℝ`. -/
noncomputable def euclidToMat {rows cols : ℕ}
    (v : EuclideanSpace ℝ (Fin rows × Fin cols)) :
    Matrix (Fin rows) (Fin cols) ℝ :=
  Matrix.of fun i j ↦ v (i, j)

@[simp]
theorem euclidToMat_matToEuclid {rows cols : ℕ} (M : Matrix (Fin rows) (Fin cols) ℝ) :
    euclidToMat (matToEuclid M) = M :=
  rfl

@[simp]
theorem matToEuclid_euclidToMat {rows cols : ℕ}
    (v : EuclideanSpace ℝ (Fin rows × Fin cols)) :
    matToEuclid (euclidToMat v) = v := by
  ext p
  rfl

@[simp]
theorem matToEuclid_sub {rows cols : ℕ} (M₁ M₂ : Matrix (Fin rows) (Fin cols) ℝ) :
    matToEuclid (M₁ - M₂) = matToEuclid M₁ - matToEuclid M₂ :=
  rfl

/-- `matToEuclid` preserves the Frobenius norm as the Euclidean norm on
`EuclideanSpace ℝ (Fin rows × Fin cols)`. -/
theorem norm_matToEuclid {rows cols : ℕ} (M : Matrix (Fin rows) (Fin cols) ℝ) :
    ‖matToEuclid M‖ = frobeniusNorm M := by
  refine (sq_eq_sq₀ (norm_nonneg _) (frobeniusNorm_nonneg M)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, frobeniusNorm_sq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [matToEuclid]

/-- Single-sample end-to-end encoder-decoder Frobenius loss (`\label{eq:EDloss}` summand):
`‖(d ∘ m ∘ e)(Y) - X‖_F^2`. -/
noncomputable def edSampleLoss {Y ZY ZX : Type*} {rx cx : ℕ}
    (e : Y → ZY) (m : ZY → ZX) (d : ZX → Matrix (Fin rx) (Fin cx) ℝ)
    (Yval : Y) (Xval : Matrix (Fin rx) (Fin cx) ℝ) : ℝ :=
  frobeniusNorm ((d ∘ m ∘ e) Yval - Xval) ^ 2

/-- Empirical end-to-end encoder-decoder Frobenius training loss:
`∑_{i ∈ s} ‖(d ∘ m ∘ e)(Y_i) - X_i‖_F^2`. -/
noncomputable def edLoss {ι Y ZY ZX : Type*} {rx cx : ℕ}
    (e : Y → ZY) (m : ZY → ZX) (d : ZX → Matrix (Fin rx) (Fin cx) ℝ)
    (s : Finset ι) (Ys : ι → Y) (Xs : ι → Matrix (Fin rx) (Fin cx) ℝ) : ℝ :=
  ∑ i ∈ s, edSampleLoss e m d (Ys i) (Xs i)

theorem edSampleLoss_nonneg {Y ZY ZX : Type*} {rx cx : ℕ}
    (e : Y → ZY) (m : ZY → ZX) (d : ZX → Matrix (Fin rx) (Fin cx) ℝ)
    (Yval : Y) (Xval : Matrix (Fin rx) (Fin cx) ℝ) :
    0 ≤ edSampleLoss e m d Yval Xval :=
  sq_nonneg _

theorem edLoss_nonneg {ι Y ZY ZX : Type*} {rx cx : ℕ}
    (e : Y → ZY) (m : ZY → ZX) (d : ZX → Matrix (Fin rx) (Fin cx) ℝ)
    (s : Finset ι) (Ys : ι → Y) (Xs : ι → Matrix (Fin rx) (Fin cx) ℝ) :
    0 ≤ edLoss e m d s Ys Xs :=
  Finset.sum_nonneg fun i _ ↦ edSampleLoss_nonneg e m d (Ys i) (Xs i)

theorem edSampleLoss_eq_zero_iff {Y ZY ZX : Type*} {rx cx : ℕ}
    (e : Y → ZY) (m : ZY → ZX) (d : ZX → Matrix (Fin rx) (Fin cx) ℝ)
    (Yval : Y) (Xval : Matrix (Fin rx) (Fin cx) ℝ) :
    edSampleLoss e m d Yval Xval = 0 ↔ (d ∘ m ∘ e) Yval = Xval := by
  rw [edSampleLoss, sq_eq_zero_iff, frobeniusNorm_eq_zero_iff, sub_eq_zero]

/-- Empirical encoder-decoder training loss vanishes if and only if `(d ∘ m ∘ e)(Y_i) = X_i`
for every sample `i ∈ s`. -/
theorem edLoss_eq_zero_iff {ι Y ZY ZX : Type*} {rx cx : ℕ}
    (e : Y → ZY) (m : ZY → ZX) (d : ZX → Matrix (Fin rx) (Fin cx) ℝ)
    (s : Finset ι) (Ys : ι → Y) (Xs : ι → Matrix (Fin rx) (Fin cx) ℝ) :
    edLoss e m d s Ys Xs = 0 ↔ ∀ i ∈ s, (d ∘ m ∘ e) (Ys i) = Xs i := by
  rw [edLoss, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ edSampleLoss_nonneg e m d _ _)]
  exact forall₂_congr fun i _ ↦ edSampleLoss_eq_zero_iff e m d (Ys i) (Xs i)

/-- Single-sample Frobenius PAIR loss on matrix-valued parameter and observation spaces. -/
noncomputable def matrixPairSampleLoss {rx cx ry cy : ℕ} {ZX ZY : Type*}
    (ae : PairedAutoencoder
      (Matrix (Fin rx) (Fin cx) ℝ) (Matrix (Fin ry) (Fin cy) ℝ) ZX ZY)
    (Xval : Matrix (Fin rx) (Fin cx) ℝ) (Yval : Matrix (Fin ry) (Fin cy) ℝ) : ℝ :=
  frobeniusNorm (ae.ax Xval - Xval) ^ 2 +
    frobeniusNorm (ae.ay Yval - Yval) ^ 2 +
    frobeniusNorm (ae.pairInverse Yval - Xval) ^ 2 +
    frobeniusNorm (ae.pairForward Xval - Yval) ^ 2

/-- Empirical Frobenius PAIR loss summed over a finite dataset `s`. -/
noncomputable def matrixPairLoss {ι : Type*} {rx cx ry cy : ℕ} {ZX ZY : Type*}
    (ae : PairedAutoencoder
      (Matrix (Fin rx) (Fin cx) ℝ) (Matrix (Fin ry) (Fin cy) ℝ) ZX ZY)
    (s : Finset ι)
    (Xs : ι → Matrix (Fin rx) (Fin cx) ℝ)
    (Ys : ι → Matrix (Fin ry) (Fin cy) ℝ) : ℝ :=
  ∑ i ∈ s, matrixPairSampleLoss ae (Xs i) (Ys i)

theorem matrixPairSampleLoss_nonneg {rx cx ry cy : ℕ} {ZX ZY : Type*}
    (ae : PairedAutoencoder
      (Matrix (Fin rx) (Fin cx) ℝ) (Matrix (Fin ry) (Fin cy) ℝ) ZX ZY)
    (Xval : Matrix (Fin rx) (Fin cx) ℝ) (Yval : Matrix (Fin ry) (Fin cy) ℝ) :
    0 ≤ matrixPairSampleLoss ae Xval Yval := by
  rw [matrixPairSampleLoss]
  positivity

theorem matrixPairLoss_nonneg {ι : Type*} {rx cx ry cy : ℕ} {ZX ZY : Type*}
    (ae : PairedAutoencoder
      (Matrix (Fin rx) (Fin cx) ℝ) (Matrix (Fin ry) (Fin cy) ℝ) ZX ZY)
    (s : Finset ι)
    (Xs : ι → Matrix (Fin rx) (Fin cx) ℝ)
    (Ys : ι → Matrix (Fin ry) (Fin cy) ℝ) :
    0 ≤ matrixPairLoss ae s Xs Ys :=
  Finset.sum_nonneg fun i _ ↦ matrixPairSampleLoss_nonneg ae (Xs i) (Ys i)

theorem matrixPairSampleLoss_eq_zero_iff {rx cx ry cy : ℕ} {ZX ZY : Type*}
    (ae : PairedAutoencoder
      (Matrix (Fin rx) (Fin cx) ℝ) (Matrix (Fin ry) (Fin cy) ℝ) ZX ZY)
    (Xval : Matrix (Fin rx) (Fin cx) ℝ) (Yval : Matrix (Fin ry) (Fin cy) ℝ) :
    matrixPairSampleLoss ae Xval Yval = 0 ↔
      ae.ax Xval = Xval ∧ ae.ay Yval = Yval ∧
        ae.pairInverse Yval = Xval ∧ ae.pairForward Xval = Yval := by
  rw [matrixPairSampleLoss]
  have h1 : 0 ≤ frobeniusNorm (ae.ax Xval - Xval) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ frobeniusNorm (ae.ay Yval - Yval) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ frobeniusNorm (ae.pairInverse Yval - Xval) ^ 2 := sq_nonneg _
  have h4 : 0 ≤ frobeniusNorm (ae.pairForward Xval - Yval) ^ 2 := sq_nonneg _
  constructor
  · intro h
    have h10 : frobeniusNorm (ae.ax Xval - Xval) ^ 2 = 0 := by linarith
    have h20 : frobeniusNorm (ae.ay Yval - Yval) ^ 2 = 0 := by linarith
    have h30 : frobeniusNorm (ae.pairInverse Yval - Xval) ^ 2 = 0 := by linarith
    have h40 : frobeniusNorm (ae.pairForward Xval - Yval) ^ 2 = 0 := by linarith
    exact ⟨sub_eq_zero.mp ((frobeniusNorm_eq_zero_iff _).mp (sq_eq_zero_iff.mp h10)),
      sub_eq_zero.mp ((frobeniusNorm_eq_zero_iff _).mp (sq_eq_zero_iff.mp h20)),
      sub_eq_zero.mp ((frobeniusNorm_eq_zero_iff _).mp (sq_eq_zero_iff.mp h30)),
      sub_eq_zero.mp ((frobeniusNorm_eq_zero_iff _).mp (sq_eq_zero_iff.mp h40))⟩
  · rintro ⟨hax, hay, hinv, hfwd⟩
    rw [hax, hay, hinv, hfwd]
    simp

/-- Empirical Frobenius PAIR loss vanishes if and only if both autoencoders and both
cross-domain maps are exact on every training sample `(Xs i, Ys i)` (`i ∈ s`). -/
theorem matrixPairLoss_eq_zero_iff {ι : Type*} {rx cx ry cy : ℕ} {ZX ZY : Type*}
    (ae : PairedAutoencoder
      (Matrix (Fin rx) (Fin cx) ℝ) (Matrix (Fin ry) (Fin cy) ℝ) ZX ZY)
    (s : Finset ι)
    (Xs : ι → Matrix (Fin rx) (Fin cx) ℝ)
    (Ys : ι → Matrix (Fin ry) (Fin cy) ℝ) :
    matrixPairLoss ae s Xs Ys = 0 ↔
      ∀ i ∈ s, ae.ax (Xs i) = Xs i ∧ ae.ay (Ys i) = Ys i ∧
        ae.pairInverse (Ys i) = Xs i ∧ ae.pairForward (Xs i) = Ys i := by
  rw [matrixPairLoss,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ matrixPairSampleLoss_nonneg ae _ _)]
  exact forall₂_congr fun i _ ↦ matrixPairSampleLoss_eq_zero_iff ae (Xs i) (Ys i)

end FrobeniusAndLosses

/-! ### 2. Column-Masking Projection Operators and CT Angle-Masking Example -/

section ColumnMasking

/-- Column-masking projection `P` retaining columns `j ∈ keep` and zeroing columns `j ∉ keep`
(modeling `P_rand`, `P_rect`, `\tilde{P}_rand`, `\tilde{P}_rect` in Example 1). -/
def colMaskMat {rows cols : ℕ} (keep : Finset (Fin cols))
    (Y : Matrix (Fin rows) (Fin cols) ℝ) : Matrix (Fin rows) (Fin cols) ℝ :=
  Matrix.of fun i j ↦ if j ∈ keep then Y i j else 0

@[simp]
theorem colMaskMat_apply {rows cols : ℕ} (keep : Finset (Fin cols))
    (Y : Matrix (Fin rows) (Fin cols) ℝ) (i : Fin rows) (j : Fin cols) :
    colMaskMat keep Y i j = if j ∈ keep then Y i j else 0 :=
  rfl

@[simp]
theorem colMaskMat_add {rows cols : ℕ} (keep : Finset (Fin cols))
    (Y₁ Y₂ : Matrix (Fin rows) (Fin cols) ℝ) :
    colMaskMat keep (Y₁ + Y₂) = colMaskMat keep Y₁ + colMaskMat keep Y₂ := by
  ext i j
  simp only [colMaskMat_apply, Matrix.add_apply]
  split_ifs <;> ring

@[simp]
theorem colMaskMat_sub {rows cols : ℕ} (keep : Finset (Fin cols))
    (Y₁ Y₂ : Matrix (Fin rows) (Fin cols) ℝ) :
    colMaskMat keep (Y₁ - Y₂) = colMaskMat keep Y₁ - colMaskMat keep Y₂ := by
  ext i j
  simp only [colMaskMat_apply, Matrix.sub_apply]
  split_ifs <;> ring

@[simp]
theorem colMaskMat_smul {rows cols : ℕ} (keep : Finset (Fin cols))
    (c : ℝ) (Y : Matrix (Fin rows) (Fin cols) ℝ) :
    colMaskMat keep (c • Y) = c • colMaskMat keep Y := by
  ext i j
  simp only [colMaskMat_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- Linear operator `colMaskLinear keep` on `Matrix (Fin rows) (Fin cols) ℝ`. -/
def colMaskLinear (rows : ℕ) {cols : ℕ} (keep : Finset (Fin cols)) :
    Matrix (Fin rows) (Fin cols) ℝ →ₗ[ℝ] Matrix (Fin rows) (Fin cols) ℝ where
  toFun := colMaskMat keep
  map_add' := colMaskMat_add keep
  map_smul' := colMaskMat_smul keep

/-- Column masking is idempotent (`P ∘ P = P`). -/
@[simp]
theorem colMaskMat_idem {rows cols : ℕ} (keep : Finset (Fin cols))
    (Y : Matrix (Fin rows) (Fin cols) ℝ) :
    colMaskMat keep (colMaskMat keep Y) = colMaskMat keep Y := by
  ext i j
  simp only [colMaskMat_apply]
  split_ifs <;> rfl

/-- Pythagorean Frobenius norm decomposition for column masking:
`‖Y‖_F^2 = ‖P(Y)‖_F^2 + ‖Y - P(Y)‖_F^2`. -/
theorem frobeniusNorm_sq_colMask_add_compl {rows cols : ℕ} (keep : Finset (Fin cols))
    (Y : Matrix (Fin rows) (Fin cols) ℝ) :
    frobeniusNorm Y ^ 2 =
      frobeniusNorm (colMaskMat keep Y) ^ 2 + frobeniusNorm (Y - colMaskMat keep Y) ^ 2 := by
  rw [frobeniusNorm_sq, frobeniusNorm_sq, frobeniusNorm_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.sub_apply, colMaskMat_apply]
  split_ifs <;> ring

/-- Column masking does not increase the Frobenius norm (`‖P(Y)‖_F ≤ ‖Y‖_F`). -/
theorem frobeniusNorm_colMask_le {rows cols : ℕ} (keep : Finset (Fin cols))
    (Y : Matrix (Fin rows) (Fin cols) ℝ) :
    frobeniusNorm (colMaskMat keep Y) ≤ frobeniusNorm Y := by
  have hsq : frobeniusNorm (colMaskMat keep Y) ^ 2 ≤ frobeniusNorm Y ^ 2 := by
    rw [frobeniusNorm_sq_colMask_add_compl keep Y]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact (sq_le_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp hsq

/-- Global `1`-Lipschitz continuity (`L_P = 1`) of `colMaskMat keep` in the Frobenius norm. -/
theorem colMaskMat_lipschitz {rows cols : ℕ} (keep : Finset (Fin cols))
    (Y₁ Y₂ : Matrix (Fin rows) (Fin cols) ℝ) :
    frobeniusNorm (colMaskMat keep Y₁ - colMaskMat keep Y₂) ≤
      1 * frobeniusNorm (Y₁ - Y₂) := by
  rw [one_mul, ← colMaskMat_sub]
  exact frobeniusNorm_colMask_le keep (Y₁ - Y₂)

/-- Subspace `S` of matrices whose entries vanish on masked columns `j ∉ keep`. -/
def colMaskSubspace (rows : ℕ) {cols : ℕ} (keep : Finset (Fin cols)) :
    Set (Matrix (Fin rows) (Fin cols) ℝ) :=
  {W | ∀ i j, j ∉ keep → W i j = 0}

theorem colMaskMat_mem_subspace {rows cols : ℕ} (keep : Finset (Fin cols))
    (Y : Matrix (Fin rows) (Fin cols) ℝ) :
    colMaskMat keep Y ∈ colMaskSubspace rows keep := by
  intro i j hj
  simp [colMaskMat_apply, hj]

theorem colMaskMat_eq_self_of_mem {rows cols : ℕ} {keep : Finset (Fin cols)}
    {W : Matrix (Fin rows) (Fin cols) ℝ} (hW : W ∈ colMaskSubspace rows keep) :
    colMaskMat keep W = W := by
  ext i j
  by_cases hj : j ∈ keep
  · simp [colMaskMat_apply, hj]
  · simp [colMaskMat_apply, hj, hW i j hj]

/-- Exact restricted isometry (`\alpha_P = 1`, `\beta_P = 1`) of `colMaskMat keep` on
`colMaskSubspace rows keep`. -/
theorem colMaskMat_restricted_isometry {rows cols : ℕ} (keep : Finset (Fin cols))
    {W₁ W₂ : Matrix (Fin rows) (Fin cols) ℝ}
    (hW₁ : W₁ ∈ colMaskSubspace rows keep) (hW₂ : W₂ ∈ colMaskSubspace rows keep) :
    1 * frobeniusNorm (W₁ - W₂) ≤ frobeniusNorm (colMaskMat keep W₁ - colMaskMat keep W₂) ∧
      frobeniusNorm (colMaskMat keep W₁ - colMaskMat keep W₂) ≤
        1 * frobeniusNorm (W₁ - W₂) := by
  rw [colMaskMat_eq_self_of_mem hW₁, colMaskMat_eq_self_of_mem hW₂, one_mul]
  exact ⟨le_rfl, le_rfl⟩

/-- Orthogonal projection best-approximation optimality in the Frobenius norm:
`colMaskMat keep Y` is the unique closest point in `colMaskSubspace rows keep` to `Y`. -/
theorem colMaskMat_best_approx {rows cols : ℕ} (keep : Finset (Fin cols))
    (Y W : Matrix (Fin rows) (Fin cols) ℝ) (hW : W ∈ colMaskSubspace rows keep) :
    frobeniusNorm (Y - colMaskMat keep Y) ≤ frobeniusNorm (Y - W) := by
  have hsq : frobeniusNorm (Y - W) ^ 2 =
      frobeniusNorm (Y - colMaskMat keep Y) ^ 2 +
        frobeniusNorm (colMaskMat keep Y - W) ^ 2 := by
    rw [frobeniusNorm_sq, frobeniusNorm_sq, frobeniusNorm_sq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j ∈ keep
    · simp only [Matrix.sub_apply, colMaskMat_apply, hj, ↓reduceIte]
      ring
    · simp only [Matrix.sub_apply, colMaskMat_apply, hj, ↓reduceIte, hW i j hj]
      ring
  have hle : frobeniusNorm (Y - colMaskMat keep Y) ^ 2 ≤ frobeniusNorm (Y - W) ^ 2 := by
    rw [hsq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact (sq_le_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp hle

/-- Euclidean-space wrapper for `colMaskMat keep`, enabling direct instantiation of Section 3.2
LSI error bounds on `EuclideanSpace ℝ (Fin rows × Fin cols)`. -/
noncomputable def euclidColMask (rows : ℕ) {cols : ℕ} (keep : Finset (Fin cols))
    (v : EuclideanSpace ℝ (Fin rows × Fin cols)) :
    EuclideanSpace ℝ (Fin rows × Fin cols) :=
  matToEuclid (colMaskMat keep (euclidToMat v))

private lemma euclidColMask_lipschitz (rows : ℕ) {cols : ℕ} (keep : Finset (Fin cols))
    (w₁ w₂ : EuclideanSpace ℝ (Fin rows × Fin cols)) :
    ‖euclidColMask rows keep w₁ - euclidColMask rows keep w₂‖ ≤ 1 * ‖w₁ - w₂‖ := by
  have hw : w₁ - w₂ = matToEuclid (euclidToMat w₁ - euclidToMat w₂) := by
    ext p; rfl
  rw [euclidColMask, euclidColMask, ← matToEuclid_sub, hw, norm_matToEuclid, norm_matToEuclid]
  exact colMaskMat_lipschitz keep (euclidToMat w₁) (euclidToMat w₂)

private lemma euclidColMask_restricted_isometry (rows : ℕ) {cols : ℕ} (keep : Finset (Fin cols))
    {w₁ w₂ : EuclideanSpace ℝ (Fin rows × Fin cols)}
    (hw₁ : euclidToMat w₁ ∈ colMaskSubspace rows keep)
    (hw₂ : euclidToMat w₂ ∈ colMaskSubspace rows keep) :
    (1 : ℝ) * ‖w₁ - w₂‖ ≤ ‖euclidColMask rows keep w₁ - euclidColMask rows keep w₂‖ ∧
      ‖euclidColMask rows keep w₁ - euclidColMask rows keep w₂‖ ≤ 1 * ‖w₁ - w₂‖ := by
  have hw : w₁ - w₂ = matToEuclid (euclidToMat w₁ - euclidToMat w₂) := by
    ext p; rfl
  rw [euclidColMask, euclidColMask, ← matToEuclid_sub, hw, norm_matToEuclid, norm_matToEuclid]
  exact colMaskMat_restricted_isometry keep hw₁ hw₂

/-- **Section 3.2 + Example 1 bridge for column-masking projections
(`L_P = \alpha_P = \beta_P = 1`).**
When `P = euclidColMask rows keep` and `S` is the column-supported subspace
`{w | euclidToMat w ∈ colMaskSubspace rows keep}`, Proposition 1 (`lsi_error_bound_global_lip`)
holds with `L_P = \alpha_P = \beta_P = 1`. -/
theorem colMask_lsi_error_bound {rx cx ry cy : ℕ} {ZX ZY : Type*}
    [NormedAddCommGroup ZX] [NormedAddCommGroup ZY]
    (ae : PairedAutoencoder
      (EuclideanSpace ℝ (Fin rx × Fin cx)) (EuclideanSpace ℝ (Fin ry × Fin cy)) ZX ZY)
    (keep : Finset (Fin cy))
    {Ldx LmFrom Ley εx εy γm δ : ℝ}
    (hAutoY : ∀ w, ‖(ae.dy ∘ ae.ey) w - w‖ ≤ εy)
    (hLdx : 0 ≤ Ldx) (hdx : ∀ z₁ z₂ : ZX, ‖ae.dx z₁ - ae.dx z₂‖ ≤ Ldx * ‖z₁ - z₂‖)
    (hLmFrom : 0 ≤ LmFrom) (hmFrom : ∀ z₁ z₂ : ZY, ‖ae.mFrom z₁ - ae.mFrom z₂‖ ≤ LmFrom * ‖z₁ - z₂‖)
    (hLey : 0 ≤ Ley) (hey : ∀ w₁ w₂, ‖ae.ey w₁ - ae.ey w₂‖ ≤ Ley * ‖w₁ - w₂‖)
    (hAutoX : ∀ t, ‖(ae.dx ∘ ae.ex) t - t‖ ≤ εx)
    (hLatentCycle : ∀ t : ZX, ‖(ae.mFrom ∘ ae.mTo) t - t‖ ≤ γm)
    (hAutoRepre : ∀ v₁ v₂ : ZY, ‖v₁ - v₂‖ ≤ ‖(ae.ey ∘ ae.dy) v₁ - (ae.ey ∘ ae.dy) v₂‖)
    {x : EuclideanSpace ℝ (Fin rx × Fin cx)}
    {y : EuclideanSpace ℝ (Fin ry × Fin cy)}
    {zHat : ZY}
    (hyS : euclidToMat y ∈ colMaskSubspace ry keep)
    (hdyS : euclidToMat (ae.dy zHat) ∈ colMaskSubspace ry keep)
    (hzHat : IsObsLatentMin ae (euclidColMask ry keep) (euclidColMask ry keep y) zHat)
    (hδ : ‖y - (ae.dy ∘ ae.mTo ∘ ae.ex) x‖ ≤ δ) :
    ‖lsiObsRecon ae zHat - x‖ ≤ Ldx * (LmFrom * Ley * (εy + δ) + γm) + εx := by
  let S : Set (EuclideanSpace ℝ (Fin ry × Fin cy)) :=
    {w | euclidToMat w ∈ colMaskSubspace ry keep}
  have hbound := lsi_error_bound_global_lip ae (euclidColMask ry keep) S
    zero_le_one (euclidColMask_lipschitz ry keep) hAutoY zero_lt_one
    (fun w₁ hw₁ w₂ hw₂ ↦ euclidColMask_restricted_isometry ry keep hw₁ hw₂)
    hLdx hdx hLmFrom hmFrom hLey hey hAutoX hLatentCycle hAutoRepre
    hyS hdyS hzHat hδ
  simpa only [div_one, one_mul] using hbound

/-- **Section 3.2 Statement 2 + Example 1 bridge for column-masking projections.**
For `P = euclidColMask ry keep`, `actual_proj_res_bound_global_lip` holds with
`L_P = \alpha_P = \beta_P = 1`. -/
theorem colMask_actual_proj_res_bound {rx cx ry cy : ℕ} {ZX ZY : Type*}
    [NormedAddCommGroup ZX] [NormedAddCommGroup ZY]
    (ae : PairedAutoencoder
      (EuclideanSpace ℝ (Fin rx × Fin cx)) (EuclideanSpace ℝ (Fin ry × Fin cy)) ZX ZY)
    (A : EuclideanSpace ℝ (Fin rx × Fin cx) → EuclideanSpace ℝ (Fin ry × Fin cy))
    (keep : Finset (Fin cy))
    {LA Ldx LmFrom Ley εx εy γm δ : ℝ}
    (hAutoY : ∀ w, ‖(ae.dy ∘ ae.ey) w - w‖ ≤ εy)
    (hLdx : 0 ≤ Ldx) (hdx : ∀ z₁ z₂ : ZX, ‖ae.dx z₁ - ae.dx z₂‖ ≤ Ldx * ‖z₁ - z₂‖)
    (hLmFrom : 0 ≤ LmFrom) (hmFrom : ∀ z₁ z₂ : ZY, ‖ae.mFrom z₁ - ae.mFrom z₂‖ ≤ LmFrom * ‖z₁ - z₂‖)
    (hLey : 0 ≤ Ley) (hey : ∀ w₁ w₂, ‖ae.ey w₁ - ae.ey w₂‖ ≤ Ley * ‖w₁ - w₂‖)
    (hAutoX : ∀ t, ‖(ae.dx ∘ ae.ex) t - t‖ ≤ εx)
    (hLatentCycle : ∀ t : ZX, ‖(ae.mFrom ∘ ae.mTo) t - t‖ ≤ γm)
    (hAutoRepre : ∀ v₁ v₂ : ZY, ‖v₁ - v₂‖ ≤ ‖(ae.ey ∘ ae.dy) v₁ - (ae.ey ∘ ae.dy) v₂‖)
    (hLA : 0 ≤ LA) (hA : ∀ x₁ x₂, ‖A x₁ - A x₂‖ ≤ LA * ‖x₁ - x₂‖)
    {x : EuclideanSpace ℝ (Fin rx × Fin cx)}
    {y ε : EuclideanSpace ℝ (Fin ry × Fin cy)}
    {zHat : ZY} (hy : y = A x + ε)
    (hyS : euclidToMat y ∈ colMaskSubspace ry keep)
    (hdyS : euclidToMat (ae.dy zHat) ∈ colMaskSubspace ry keep)
    (hzHat : IsObsLatentMin ae (euclidColMask ry keep) (euclidColMask ry keep y) zHat)
    (hδ : ‖y - (ae.dy ∘ ae.mTo ∘ ae.ex) x‖ ≤ δ) :
    ‖euclidColMask ry keep (A (lsiObsRecon ae zHat)) - euclidColMask ry keep y‖ ≤
      LA * (Ldx * (LmFrom * Ley * (εy + δ) + γm) + εx) + ‖ε‖ := by
  let S : Set (EuclideanSpace ℝ (Fin ry × Fin cy)) :=
    {w | euclidToMat w ∈ colMaskSubspace ry keep}
  have hbound := actual_proj_res_bound_global_lip ae A (euclidColMask ry keep) S
    zero_le_one (euclidColMask_lipschitz ry keep) hAutoY zero_lt_one
    (fun w₁ hw₁ w₂ hw₂ ↦ euclidColMask_restricted_isometry ry keep hw₁ hw₂)
    hLdx hdx hLmFrom hmFrom hLey hey hAutoX hLatentCycle hAutoRepre
    hLA hA hy hyS hdyS hzHat hδ
  simpa only [div_one, one_mul] using hbound

/-- Sinogram row dimension `96` in the 2DeteCT CT experiment (`\mathbf{Y} ∈ ℝ^{96 × 181}`). -/
abbrev ctSinogramRows : ℕ := 96

/-- Sinogram column (angle) dimension `181` in the 2DeteCT CT experiment. -/
abbrev ctSinogramCols : ℕ := 181

/-- Parameter image dimension `52` in the 2DeteCT CT experiment (`\mathbf{X} ∈ ℝ^{52 × 52}`). -/
abbrev ctImageDim : ℕ := 52

/-- Number of masked projection angles `45` (`25%` of `180` angles) in Example 1. -/
abbrev ctMaskedAngleCount : ℕ := 45

/-- Number of retained projection angles `181 - 45 = 136` in Example 1. -/
abbrev ctRetainedAngleCount : ℕ := ctSinogramCols - ctMaskedAngleCount

theorem ctRetainedAngleCount_eq : ctRetainedAngleCount = 136 := rfl

/-- Contiguous block of 45 masked columns `{0, ..., 44}` for `P_rect`. -/
def ctMaskedRect : Finset (Fin ctSinogramCols) :=
  (Finset.range 45).attach.map
    ⟨fun k ↦ ⟨k.1, by have := Finset.mem_range.mp k.2; dsimp only [ctSinogramCols]; omega⟩,
      fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩

/-- Disjoint contiguous block of 45 masked columns `{45, ..., 89}` for `\tilde{P}_rect`. -/
def ctMaskedRectTilde : Finset (Fin ctSinogramCols) :=
  (Finset.Ico 45 90).attach.map
    ⟨fun k ↦ ⟨k.1, by have := Finset.mem_Ico.mp k.2; dsimp only [ctSinogramCols]; omega⟩,
      fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩

/-- Non-contiguous 45-column mask `{4 * k | k < 45}` for `P_rand`. -/
def ctMaskedRand : Finset (Fin ctSinogramCols) :=
  (Finset.range 45).attach.map
    ⟨fun k ↦ ⟨4 * k.1, by have := Finset.mem_range.mp k.2; dsimp only [ctSinogramCols]; omega⟩,
      fun a b h ↦ Subtype.ext (by have := Fin.mk.inj h; omega)⟩

/-- Shifted non-contiguous 45-column mask `{4 * k + 1 | k < 45}` for `\tilde{P}_rand`. -/
def ctMaskedRandTilde : Finset (Fin ctSinogramCols) :=
  (Finset.range 45).attach.map
    ⟨fun k ↦
        ⟨4 * k.1 + 1, by have := Finset.mem_range.mp k.2; dsimp only [ctSinogramCols]; omega⟩,
      fun a b h ↦ Subtype.ext (by have := Fin.mk.inj h; omega)⟩

/-- Retained angle set `Finset.univ \ masked` for a CT mask `masked`. -/
def ctKeepCols (masked : Finset (Fin ctSinogramCols)) : Finset (Fin ctSinogramCols) :=
  Finset.univ \ masked

/-- Column-masking projection `P_rect` (`96 × 181` sinogram, 45 contiguous angles zeroed). -/
def ctPRect :
    Matrix (Fin ctSinogramRows) (Fin ctSinogramCols) ℝ →
      Matrix (Fin ctSinogramRows) (Fin ctSinogramCols) ℝ :=
  colMaskMat (ctKeepCols ctMaskedRect)

/-- Shifted contiguous block mask `\tilde{P}_rect` (`96 × 181` sinogram, 45 angles zeroed). -/
def ctPRectTilde :
    Matrix (Fin ctSinogramRows) (Fin ctSinogramCols) ℝ →
      Matrix (Fin ctSinogramRows) (Fin ctSinogramCols) ℝ :=
  colMaskMat (ctKeepCols ctMaskedRectTilde)

/-- Non-contiguous 45-column mask `P_rand` (`96 × 181` sinogram, 45 scattered angles zeroed). -/
def ctPRand :
    Matrix (Fin ctSinogramRows) (Fin ctSinogramCols) ℝ →
      Matrix (Fin ctSinogramRows) (Fin ctSinogramCols) ℝ :=
  colMaskMat (ctKeepCols ctMaskedRand)

/-- Shifted non-contiguous 45-column mask `\tilde{P}_rand`. -/
def ctPRandTilde :
    Matrix (Fin ctSinogramRows) (Fin ctSinogramCols) ℝ →
      Matrix (Fin ctSinogramRows) (Fin ctSinogramCols) ℝ :=
  colMaskMat (ctKeepCols ctMaskedRandTilde)

private lemma card_ctKeepCols {masked : Finset (Fin ctSinogramCols)} (hcard : masked.card = 45) :
    (ctKeepCols masked).card = 136 := by
  rw [ctKeepCols, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcard]
  rfl

/-- Each of the four CT masks (`P_rect`, `\tilde{P}_rect`, `P_rand`, `\tilde{P}_rand`) removes
`45` angles and retains `136` out of `181` angles. -/
theorem ctMasks_retained_card :
    (ctKeepCols ctMaskedRect).card = 136 ∧
    (ctKeepCols ctMaskedRectTilde).card = 136 ∧
    (ctKeepCols ctMaskedRand).card = 136 ∧
    (ctKeepCols ctMaskedRandTilde).card = 136 := by
  refine ⟨card_ctKeepCols ?_, card_ctKeepCols ?_, card_ctKeepCols ?_, card_ctKeepCols ?_⟩
  · simp [ctMaskedRect]
  · simp [ctMaskedRectTilde]
  · simp [ctMaskedRand]
  · simp [ctMaskedRandTilde]

private lemma mem_ctMaskedRect_one : (1 : Fin ctSinogramCols) ∈ ctMaskedRect := by
  simp only [ctMaskedRect, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_range]
  exact ⟨1, by decide, rfl⟩

private lemma mem_ctMaskedRect_zero : (0 : Fin ctSinogramCols) ∈ ctMaskedRect := by
  simp only [ctMaskedRect, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_range]
  exact ⟨0, by decide, rfl⟩

private lemma not_mem_ctMaskedRectTilde_zero :
    (0 : Fin ctSinogramCols) ∉ ctMaskedRectTilde := by
  simp only [ctMaskedRectTilde, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_Ico]
  rintro ⟨k, hk, h⟩
  have hval : (⟨k, by omega⟩ : Fin 181).val = (0 : Fin 181).val := congrArg Fin.val h
  simp only [Fin.val_zero] at hval
  omega

private lemma not_mem_ctMaskedRectTilde_one :
    (1 : Fin ctSinogramCols) ∉ ctMaskedRectTilde := by
  simp only [ctMaskedRectTilde, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_Ico]
  rintro ⟨k, hk, h⟩
  have hval : (⟨k, by omega⟩ : Fin 181).val = (1 : Fin 181).val := congrArg Fin.val h
  simp only [Fin.val_one] at hval
  omega

private lemma mem_ctMaskedRand_zero : (0 : Fin ctSinogramCols) ∈ ctMaskedRand := by
  simp only [ctMaskedRand, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_range]
  exact ⟨0, by decide, rfl⟩

private lemma not_mem_ctMaskedRand_one : (1 : Fin ctSinogramCols) ∉ ctMaskedRand := by
  simp only [ctMaskedRand, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_range]
  rintro ⟨k, hk, h⟩
  have hval : (⟨4 * k, by omega⟩ : Fin 181).val = (1 : Fin 181).val := congrArg Fin.val h
  simp only [Fin.val_one] at hval
  omega

private lemma not_mem_ctMaskedRandTilde_zero :
    (0 : Fin ctSinogramCols) ∉ ctMaskedRandTilde := by
  simp only [ctMaskedRandTilde, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_range]
  rintro ⟨k, hk, h⟩
  have hval : (⟨4 * k + 1, by omega⟩ : Fin 181).val = (0 : Fin 181).val := congrArg Fin.val h
  simp only [Fin.val_zero] at hval
  omega

private lemma mem_ctMaskedRandTilde_one :
    (1 : Fin ctSinogramCols) ∈ ctMaskedRandTilde := by
  simp only [ctMaskedRandTilde, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_range]
  exact ⟨0, by decide, rfl⟩

/-- The four CT masking operators `P_rect`, `\tilde{P}_rect`, `P_rand`, `\tilde{P}_rand` are
pairwise distinct on the all-ones `96 × 181` sinogram. -/
theorem ctMasks_pairwise_ne :
    let onesMat : Matrix (Fin ctSinogramRows) (Fin ctSinogramCols) ℝ := Matrix.of fun _ _ ↦ 1
    ctPRect onesMat ≠ ctPRectTilde onesMat ∧
    ctPRect onesMat ≠ ctPRand onesMat ∧
    ctPRect onesMat ≠ ctPRandTilde onesMat ∧
    ctPRectTilde onesMat ≠ ctPRand onesMat ∧
    ctPRectTilde onesMat ≠ ctPRandTilde onesMat ∧
    ctPRand onesMat ≠ ctPRandTilde onesMat := by
  intro onesMat
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrFun (congrFun h 0) 0
    simp only [ctPRect, ctPRectTilde, colMaskMat_apply, ctKeepCols, Finset.mem_sdiff,
      Finset.mem_univ, true_and, mem_ctMaskedRect_zero, not_mem_ctMaskedRectTilde_zero,
      not_true_eq_false, not_false_eq_true, ↓reduceIte, onesMat, Matrix.of_apply] at h0
    norm_num at h0
  · have h0 := congrFun (congrFun h 0) 1
    simp only [ctPRect, ctPRand, colMaskMat_apply, ctKeepCols, Finset.mem_sdiff,
      Finset.mem_univ, true_and, mem_ctMaskedRect_one, not_mem_ctMaskedRand_one,
      not_true_eq_false, not_false_eq_true, ↓reduceIte, onesMat, Matrix.of_apply] at h0
    norm_num at h0
  · have h0 := congrFun (congrFun h 0) 0
    simp only [ctPRect, ctPRandTilde, colMaskMat_apply, ctKeepCols, Finset.mem_sdiff,
      Finset.mem_univ, true_and, mem_ctMaskedRect_zero, not_mem_ctMaskedRandTilde_zero,
      not_true_eq_false, not_false_eq_true, ↓reduceIte, onesMat, Matrix.of_apply] at h0
    norm_num at h0
  · have h0 := congrFun (congrFun h 0) 0
    simp only [ctPRectTilde, ctPRand, colMaskMat_apply, ctKeepCols, Finset.mem_sdiff,
      Finset.mem_univ, true_and, not_mem_ctMaskedRectTilde_zero, mem_ctMaskedRand_zero,
      not_false_eq_true, not_true_eq_false, ↓reduceIte, onesMat, Matrix.of_apply] at h0
    norm_num at h0
  · have h0 := congrFun (congrFun h 0) 1
    simp only [ctPRectTilde, ctPRandTilde, colMaskMat_apply, ctKeepCols, Finset.mem_sdiff,
      Finset.mem_univ, true_and, not_mem_ctMaskedRectTilde_one, mem_ctMaskedRandTilde_one,
      not_false_eq_true, not_true_eq_false, ↓reduceIte, onesMat, Matrix.of_apply] at h0
    norm_num at h0
  · have h0 := congrFun (congrFun h 0) 0
    simp only [ctPRand, ctPRandTilde, colMaskMat_apply, ctKeepCols, Finset.mem_sdiff,
      Finset.mem_univ, true_and, mem_ctMaskedRand_zero, not_mem_ctMaskedRandTilde_zero,
      not_true_eq_false, not_false_eq_true, ↓reduceIte, onesMat, Matrix.of_apply] at h0
    norm_num at h0

end ColumnMasking

/-! ### 3. Out-of-Distribution (OOD) Diagnostic Metrics and Coupling Bound -/

section OODMetrics

/-- Relative reconstruction error (RRE):
`‖X_pred - X‖_F / ‖X‖_F`. -/
noncomputable def relReconError {rx cx : ℕ}
    (XPred X : Matrix (Fin rx) (Fin cx) ℝ) : ℝ :=
  frobeniusNorm (XPred - X) / frobeniusNorm X

/-- Relative residual estimate (`\label{fig:OODmetrics}` y-axis):
`‖(d_y ∘ m^→ ∘ e_x)(X_pred) - Y‖ / ‖Y‖`. -/
noncomputable def relResidualEstimate {X Y ZX ZY : Type*} [NormedAddCommGroup Y]
    (ae : PairedAutoencoder X Y ZX ZY) (XPred : X) (Yval : Y) : ℝ :=
  ‖ae.pairForward XPred - Yval‖ / ‖Yval‖

/-- Relative autoencoded data difference (`\label{fig:OODmetrics}` x-axis):
`‖d_y(z_y) - Y‖ / ‖Y‖`. -/
noncomputable def relAutoencodedDataDiff {X Y ZX ZY : Type*} [NormedAddCommGroup Y]
    (ae : PairedAutoencoder X Y ZX ZY) (zy : ZY) (Yval : Y) : ℝ :=
  ‖ae.dy zy - Yval‖ / ‖Yval‖

theorem relReconError_nonneg {rx cx : ℕ} (XPred X : Matrix (Fin rx) (Fin cx) ℝ) :
    0 ≤ relReconError XPred X :=
  div_nonneg (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)

theorem relResidualEstimate_nonneg {X Y ZX ZY : Type*} [NormedAddCommGroup Y]
    (ae : PairedAutoencoder X Y ZX ZY) (XPred : X) (Yval : Y) :
    0 ≤ relResidualEstimate ae XPred Yval :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

theorem relAutoencodedDataDiff_nonneg {X Y ZX ZY : Type*} [NormedAddCommGroup Y]
    (ae : PairedAutoencoder X Y ZX ZY) (zy : ZY) (Yval : Y) :
    0 ≤ relAutoencodedDataDiff ae zy Yval :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- **OOD diagnostic coupling bound for PAIR + LSI.**
When `X_pred = (d_x ∘ m^←)(zHat)` and `z_y = zHat`, the relative residual estimate is controlled
by the relative autoencoded data difference `relAutoencodedDataDiff ae zHat Yval` plus the
latent autoencoding discrepancies:
`relResidualEstimate ae (lsiObsRecon ae zHat) Yval ≤ relAutoencodedDataDiff ae zHat Yval +`
`(L_{d_y} * (L_{m^→} * ‖(e_x ∘ d_x)(m^← zHat) - m^← zHat‖ +`
`‖(m^→ ∘ m^←) zHat - zHat‖)) / ‖Yval‖`. -/
theorem relResidualEstimate_lsi_le {X Y ZX ZY : Type*}
    [NormedAddCommGroup Y] [NormedAddCommGroup ZX] [NormedAddCommGroup ZY]
    (ae : PairedAutoencoder X Y ZX ZY)
    {Ldy LmTo : ℝ} (hLdy : 0 ≤ Ldy) (hdy : ∀ v₁ v₂ : ZY, ‖ae.dy v₁ - ae.dy v₂‖ ≤ Ldy * ‖v₁ - v₂‖)
    (hmTo : ∀ u₁ u₂ : ZX, ‖ae.mTo u₁ - ae.mTo u₂‖ ≤ LmTo * ‖u₁ - u₂‖)
    (zHat : ZY) (Yval : Y) :
    relResidualEstimate ae (lsiObsRecon ae zHat) Yval ≤
      relAutoencodedDataDiff ae zHat Yval +
        (Ldy * (LmTo * ‖(ae.ex ∘ ae.dx) (ae.mFrom zHat) - ae.mFrom zHat‖ +
          ‖(ae.mTo ∘ ae.mFrom) zHat - zHat‖)) / ‖Yval‖ := by
  have hlat : ‖ae.mTo (ae.ex (ae.dx (ae.mFrom zHat))) - zHat‖ ≤
      LmTo * ‖(ae.ex ∘ ae.dx) (ae.mFrom zHat) - ae.mFrom zHat‖ +
        ‖(ae.mTo ∘ ae.mFrom) zHat - zHat‖ := by
    calc ‖ae.mTo (ae.ex (ae.dx (ae.mFrom zHat))) - zHat‖
        ≤ ‖ae.mTo (ae.ex (ae.dx (ae.mFrom zHat))) - ae.mTo (ae.mFrom zHat)‖ +
            ‖(ae.mTo ∘ ae.mFrom) zHat - zHat‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ (ae.mTo (ae.mFrom zHat)) _
      _ ≤ LmTo * ‖(ae.ex ∘ ae.dx) (ae.mFrom zHat) - ae.mFrom zHat‖ +
            ‖(ae.mTo ∘ ae.mFrom) zHat - zHat‖ := by
          gcongr
          exact hmTo _ _
  have hnum : ‖ae.pairForward (lsiObsRecon ae zHat) - Yval‖ ≤
      ‖ae.dy zHat - Yval‖ +
        Ldy * (LmTo * ‖(ae.ex ∘ ae.dx) (ae.mFrom zHat) - ae.mFrom zHat‖ +
          ‖(ae.mTo ∘ ae.mFrom) zHat - zHat‖) := by
    calc ‖ae.pairForward (lsiObsRecon ae zHat) - Yval‖
        ≤ ‖ae.dy (ae.mTo (ae.ex (ae.dx (ae.mFrom zHat)))) - ae.dy zHat‖ +
            ‖ae.dy zHat - Yval‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ (ae.dy zHat) _
      _ ≤ Ldy * ‖ae.mTo (ae.ex (ae.dx (ae.mFrom zHat))) - zHat‖ + ‖ae.dy zHat - Yval‖ := by
          gcongr
          exact hdy _ _
      _ ≤ Ldy * (LmTo * ‖(ae.ex ∘ ae.dx) (ae.mFrom zHat) - ae.mFrom zHat‖ +
            ‖(ae.mTo ∘ ae.mFrom) zHat - zHat‖) + ‖ae.dy zHat - Yval‖ := by
          gcongr
      _ = ‖ae.dy zHat - Yval‖ +
            Ldy * (LmTo * ‖(ae.ex ∘ ae.dx) (ae.mFrom zHat) - ae.mFrom zHat‖ +
              ‖(ae.mTo ∘ ae.mFrom) zHat - zHat‖) := by
          ring
  rw [relResidualEstimate, relAutoencodedDataDiff, ← add_div]
  exact div_le_div_of_nonneg_right hnum (norm_nonneg _)

end OODMetrics

end Papers.arxiv_2601_11397
