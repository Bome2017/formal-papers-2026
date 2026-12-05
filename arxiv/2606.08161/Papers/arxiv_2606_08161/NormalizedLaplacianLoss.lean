module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiechen Huang, Hector R. Rodriguez,
   Dingcheng Yang, Zuochang Ye, Yibo Lin, Wenjian Yu, "AttentionCap: Transformer Based
   Capacitance Matrix Learning Toward Full-Chip Extraction", arXiv:2606.08161 (v1),
   https://arxiv.org/abs/2606.08161v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2606_08161.Architecture

/-!
# Symmetric Laplacian Normalization and Normalized Laplacian Loss

This module formalizes the normalized Laplacian loss function (Section 3.3, Eqs. 12–13) of
*AttentionCap: Transformer Based Capacitance Matrix Learning Toward Full-Chip Extraction*
(`arXiv:2606.08161v1`):

1. **Symmetric Laplacian Degree Normalization (Section 3.3, Eq. 12)**:
   - Inverse square-root diagonal matrix $\mathbf{D}^{-1/2} = \mathrm{diag}(C_{11}^{-1/2}, \dots,
     C_{nn}^{-1/2})$ (`invSqrtDiag`) and symmetric Laplacian normalization
     $\mathbf{A}' = \mathbf{D}^{-1/2}\mathbf{A}\mathbf{D}^{-1/2}$ (`laplacianNormalize`, Eq. 12).
   - Unit diagonal property $C'_{ii} = 1$ for $C_{ii} > 0$, preservation of symmetry and positive
     semi-definiteness (`posSemidef_laplacianNormalize`), and permutation conjugation equivariance
     (`laplacianNormalize_submatrix`, `laplacianNormalize_permMatrix_mul`).
2. **Normalized Laplacian Loss (Section 3.3, Eq. 13)**:
   - Frobenius-norm formulation
     $\mathcal{L}(\mathbf{C}, \hat{\mathbf{C}}) =
       \frac{1}{n}\|\mathbf{C}' - \hat{\mathbf{C}}'\|_F^2$
     (`normalizedLaplacianLoss`) and exact equivalence with the entrywise formula
     (Eq. 13, `normalizedLaplacianLoss_eq_sum`).
   - Non-negativity, definite vanishing ($\mathcal{L}(\mathbf{C}, \hat{\mathbf{C}}) = 0 \iff
     \hat{\mathbf{C}} = \mathbf{C}$ when $n > 0$ and $C_{ii} > 0$), conductor-permutation
     invariance (`normalizedLaplacianLoss_submatrix`, `normalizedLaplacianLoss_permMatrix_mul`),
     end-to-end single-node and multi-node training-loss permutation invariance with
     `AttentionCapModel` (`normalizedLaplacianLoss_predictCapMatrix_permMatrix_mul`,
     `normalizedLaplacianLoss_multiNodePredictCapMatrix_permMatrix_mul`), and multi-scale diagonal
     rescaling invariance (`normalizedLaplacianLoss_diagonal_scale_invariant`,
     `normalizedLaplacianLoss_smul_invariant`).
3. **Intended-Domain Non-Vacuity Witness**:
   - Concrete 3-conductor signless Laplacian capacitance matrices (`threeConductorSignlessCap` and
     `samplePerturbedThreeConductorCap`) exhibiting unit normalized diagonal, positive
     semi-definiteness, vanishing self-loss, and strictly positive loss on distinct matrices
     (`normalizedLaplacianLoss_nonvacuity`).

## Main declarations

- `Papers.arxiv_2606_08161.invSqrtDiag`, `Papers.arxiv_2606_08161.laplacianNormalize`,
  `Papers.arxiv_2606_08161.posSemidef_laplacianNormalize`,
  `Papers.arxiv_2606_08161.laplacianNormalize_submatrix`,
  `Papers.arxiv_2606_08161.laplacianNormalize_permMatrix_mul`
- `Papers.arxiv_2606_08161.normalizedLaplacianLoss`,
  `Papers.arxiv_2606_08161.normalizedLaplacianLoss_eq_sum`,
  `Papers.arxiv_2606_08161.normalizedLaplacianLoss_eq_zero_iff`,
  `Papers.arxiv_2606_08161.normalizedLaplacianLoss_submatrix`,
  `Papers.arxiv_2606_08161.normalizedLaplacianLoss_permMatrix_mul`,
  `Papers.arxiv_2606_08161.normalizedLaplacianLoss_predictCapMatrix_permMatrix_mul`,
  `Papers.arxiv_2606_08161.normalizedLaplacianLoss_multiNodePredictCapMatrix_permMatrix_mul`,
  `Papers.arxiv_2606_08161.normalizedLaplacianLoss_diagonal_scale_invariant`,
  `Papers.arxiv_2606_08161.normalizedLaplacianLoss_smul_invariant`,
  `Papers.arxiv_2606_08161.samplePerturbedThreeConductorCap`,
  `Papers.arxiv_2606_08161.normalizedLaplacianLoss_nonvacuity`

## Source correspondence

- Section 3.3, Eqs. (12)–(13) (`dac26_acm_v2_camera.tex`, lines 273–283):
  `invSqrtDiag`, `laplacianNormalize`, `laplacianNormalize_submatrix`,
  `laplacianNormalize_permMatrix_mul`, `normalizedLaplacianLoss`,
  `normalizedLaplacianLoss_eq_sum`, `normalizedLaplacianLoss_eq_zero_iff`,
  `normalizedLaplacianLoss_diagonal_scale_invariant`,
  `normalizedLaplacianLoss_predictCapMatrix_permMatrix_mul`,
  `normalizedLaplacianLoss_multiNodePredictCapMatrix_permMatrix_mul`,
  `normalizedLaplacianLoss_nonvacuity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08161

open Matrix
open scoped Matrix Matrix.Norms.Frobenius

/-! ### Symmetric Laplacian Normalization and Normalized Laplacian Loss (Section 3.3) -/

section NormalizedLaplacianLoss

variable {n : Type*}

/-- Diagonal inverse-square-root matrix
$\mathbf{D}^{-1/2} = \mathrm{diag}(C_{11}^{-1/2}, \dots, C_{nn}^{-1/2})$ associated with the
diagonal entries $D_{ii} = C_{ii}$ of ground-truth capacitance matrix $\mathbf{C}$ (Eq. 12). -/
noncomputable def invSqrtDiag [DecidableEq n] (C : Matrix n n ℝ) : Matrix n n ℝ :=
  diagonal fun i ↦ (Real.sqrt (C i i))⁻¹

lemma invSqrtDiag_def [DecidableEq n] (C : Matrix n n ℝ) :
    invSqrtDiag C = diagonal fun i ↦ (Real.sqrt (C i i))⁻¹ := by rfl

@[simp]
lemma isSymm_invSqrtDiag [DecidableEq n] (C : Matrix n n ℝ) :
    (invSqrtDiag C).IsSymm :=
  isSymm_diagonal _

/-- Symmetric Laplacian normalization $\mathbf{A}' = \mathbf{D}^{-1/2}\mathbf{A}\mathbf{D}^{-1/2}$
based on the diagonal of ground-truth capacitance matrix $\mathbf{C}$ (Eq. 12). -/
noncomputable def laplacianNormalize [Fintype n] [DecidableEq n]
    (C A : Matrix n n ℝ) : Matrix n n ℝ :=
  invSqrtDiag C * A * invSqrtDiag C

lemma laplacianNormalize_def [Fintype n] [DecidableEq n]
    (C A : Matrix n n ℝ) :
    laplacianNormalize C A = invSqrtDiag C * A * invSqrtDiag C := by rfl

/-- Entrywise formula for `laplacianNormalize C A`:
$(\mathbf{D}^{-1/2}\mathbf{A}\mathbf{D}^{-1/2})_{ij} =
  \frac{A_{ij}}{\sqrt{C_{ii}}\sqrt{C_{jj}}}$. -/
@[simp, grind =]
theorem laplacianNormalize_apply [Fintype n] [DecidableEq n]
    (C A : Matrix n n ℝ) (i j : n) :
    laplacianNormalize C A i j =
      A i j / (Real.sqrt (C i i) * Real.sqrt (C j j)) := by
  rw [laplacianNormalize_def, invSqrtDiag_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

/-- When $C_{ii} \ge 0$, the denominator in `laplacianNormalize C A i j` combines into
$\sqrt{C_{ii} C_{jj}}$. -/
theorem laplacianNormalize_apply_of_diag_nonneg [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : ∀ i : n, 0 ≤ C i i) (A : Matrix n n ℝ) (i j : n) :
    laplacianNormalize C A i j = A i j / Real.sqrt (C i i * C j j) := by
  rw [laplacianNormalize_apply, ← Real.sqrt_mul (hC i)]

/-- For $C_{ii} > 0$, the normalized ground-truth matrix $\mathbf{C}'$ has unit diagonal
$C'_{ii} = 1$. -/
theorem laplacianNormalize_self_diag [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} {i : n} (hC : 0 < C i i) :
    laplacianNormalize C C i i = 1 := by
  rw [laplacianNormalize_apply, Real.mul_self_sqrt hC.le, div_self hC.ne']

/-- Linearity of `laplacianNormalize C` in the second matrix argument:
$\mathbf{C}' - \hat{\mathbf{C}}' =
  \mathbf{D}^{-1/2}(\mathbf{C} - \hat{\mathbf{C}})\mathbf{D}^{-1/2}$. -/
theorem laplacianNormalize_sub [Fintype n] [DecidableEq n]
    (C A B : Matrix n n ℝ) :
    laplacianNormalize C A - laplacianNormalize C B =
      laplacianNormalize C (A - B) := by
  rw [laplacianNormalize_def, laplacianNormalize_def, laplacianNormalize_def, ← sub_mul, ← mul_sub]

/-- Symmetric Laplacian normalization preserves matrix symmetry. -/
theorem isSymm_laplacianNormalize [Fintype n] [DecidableEq n]
    (C : Matrix n n ℝ) {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (laplacianNormalize C A).IsSymm := by
  ext i j
  have hsymm : A j i = A i j := by
    simpa only [transpose_apply] using congrFun (congrFun hA i) j
  simp [laplacianNormalize_apply, hsymm, mul_comm]

/-- Symmetric Laplacian normalization preserves positive semi-definiteness. -/
theorem posSemidef_laplacianNormalize [Fintype n] [DecidableEq n]
    (C : Matrix n n ℝ) {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    (laplacianNormalize C A).PosSemidef := by
  rw [laplacianNormalize_def]
  have htr : (invSqrtDiag C)ᴴ = invSqrtDiag C := by
    rw [conjTranspose_eq_transpose_of_trivial]
    exact isSymm_invSqrtDiag C
  nth_rw 1 [← htr]
  exact hA.conjTranspose_mul_mul_same (invSqrtDiag C)

/-- Simultaneous row-and-column permutation commutes with symmetric Laplacian normalization
$\mathbf{A}' = \mathbf{D}^{-1/2}\mathbf{A}\mathbf{D}^{-1/2}$. -/
theorem laplacianNormalize_submatrix [Fintype n] [DecidableEq n]
    (π : Equiv.Perm n) (C A : Matrix n n ℝ) :
    laplacianNormalize (C.submatrix π π) (A.submatrix π π) =
      (laplacianNormalize C A).submatrix π π := by
  ext i j
  simp [laplacianNormalize_apply]

/-- Permutation-matrix conjugation equivariance of symmetric Laplacian normalization:
$(\mathbf{P}_\pi \mathbf{A} \mathbf{P}_\pi^\top)' =
  \mathbf{P}_\pi \mathbf{A}' \mathbf{P}_\pi^\top$. -/
theorem laplacianNormalize_permMatrix_mul [Fintype n] [DecidableEq n]
    (π : Equiv.Perm n) (C A : Matrix n n ℝ) :
    laplacianNormalize (π.permMatrix ℝ * C * (π.permMatrix ℝ)ᵀ)
        (π.permMatrix ℝ * A * (π.permMatrix ℝ)ᵀ) =
      π.permMatrix ℝ * laplacianNormalize C A * (π.permMatrix ℝ)ᵀ := by
  rw [conj_permMatrix_eq_submatrix, conj_permMatrix_eq_submatrix, conj_permMatrix_eq_submatrix,
    laplacianNormalize_submatrix]

/-- **Normalized Laplacian Loss** (Section 3.3, Eq. 13), defined via the squared Frobenius norm of
the difference between the normalized ground-truth and predicted capacitance matrices:
$$\mathcal{L}(\mathbf{C}, \hat{\mathbf{C}}) =
  \frac{1}{n}\|\mathbf{C}' - \hat{\mathbf{C}}'\|_F^2.$$ -/
noncomputable def normalizedLaplacianLoss [Fintype n] [DecidableEq n]
    (C Chat : Matrix n n ℝ) : ℝ :=
  ‖laplacianNormalize C C - laplacianNormalize C Chat‖ ^ 2 / (Fintype.card n : ℝ)

lemma normalizedLaplacianLoss_def [Fintype n] [DecidableEq n]
    (C Chat : Matrix n n ℝ) :
    normalizedLaplacianLoss C Chat =
      ‖laplacianNormalize C C - laplacianNormalize C Chat‖ ^ 2 / (Fintype.card n : ℝ) := by rfl

private lemma frobenius_norm_sq_eq_sum [Fintype n] (M : Matrix n n ℝ) :
    ‖M‖ ^ 2 = ∑ i : n, ∑ j : n, (M i j) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : n, ∑ j : n, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [frobenius_norm_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hnonneg,
    Nat.cast_ofNat, one_div_mul_cancel two_ne_zero, Real.rpow_one]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- **Equivalence of Frobenius and Entrywise Normalized Laplacian Loss** (Section 3.3, Eq. 13):
for any ground-truth matrix $\mathbf{C}$ with non-negative diagonal entries $C_{ii} \ge 0$ and any
prediction $\hat{\mathbf{C}}$,
$$\mathcal{L}(\mathbf{C}, \hat{\mathbf{C}}) =
  \frac{1}{n}\|\mathbf{C}' - \hat{\mathbf{C}}'\|_F^2 =
  \frac{1}{n}\sum_{i=1}^n \sum_{j=1}^n
    \left(\frac{C_{ij} - \hat{C}_{ij}}{\sqrt{C_{ii}C_{jj}}}\right)^2.$$ -/
theorem normalizedLaplacianLoss_eq_sum [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : ∀ i : n, 0 ≤ C i i) (Chat : Matrix n n ℝ) :
    normalizedLaplacianLoss C Chat =
      (∑ i : n, ∑ j : n, ((C i j - Chat i j) / Real.sqrt (C i i * C j j)) ^ 2) /
        (Fintype.card n : ℝ) := by
  rw [normalizedLaplacianLoss_def, frobenius_norm_sq_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [laplacianNormalize_sub, laplacianNormalize_apply_of_diag_nonneg hC, Matrix.sub_apply]

/-- The normalized Laplacian loss is always non-negative. -/
theorem normalizedLaplacianLoss_nonneg [Fintype n] [DecidableEq n]
    (C Chat : Matrix n n ℝ) :
    0 ≤ normalizedLaplacianLoss C Chat :=
  div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

/-- The normalized Laplacian loss vanishes when $\hat{\mathbf{C}} = \mathbf{C}$. -/
@[simp]
theorem normalizedLaplacianLoss_self [Fintype n] [DecidableEq n]
    (C : Matrix n n ℝ) :
    normalizedLaplacianLoss C C = 0 := by
  simp [normalizedLaplacianLoss_def]

/-- When the conductor set is non-empty and all total capacitances are strictly positive
($C_{ii} > 0$), $\mathcal{L}(\mathbf{C}, \hat{\mathbf{C}}) = 0$ if and only if
$\hat{\mathbf{C}} = \mathbf{C}$. -/
theorem normalizedLaplacianLoss_eq_zero_iff [Fintype n] [DecidableEq n] [Nonempty n]
    {C : Matrix n n ℝ} (hC : ∀ i : n, 0 < C i i) {Chat : Matrix n n ℝ} :
    normalizedLaplacianLoss C Chat = 0 ↔ Chat = C := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, normalizedLaplacianLoss_self]⟩
  have hcard : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [normalizedLaplacianLoss_def, div_eq_zero_iff] at h
  rcases h with hnorm | hcard0
  · have hdiff : laplacianNormalize C C = laplacianNormalize C Chat :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
    ext i j
    have hij := congrFun (congrFun hdiff i) j
    simp only [laplacianNormalize_apply] at hij
    have hden : Real.sqrt (C i i) * Real.sqrt (C j j) ≠ 0 :=
      mul_ne_zero (Real.sqrt_pos.mpr (hC i)).ne' (Real.sqrt_pos.mpr (hC j)).ne'
    exact ((div_left_inj₀ hden).mp hij).symm
  · linarith

/-- Simultaneous row-and-column permutation of $\mathbf{C}$ and $\hat{\mathbf{C}}$ leaves the
normalized Laplacian loss invariant. -/
theorem normalizedLaplacianLoss_submatrix [Fintype n] [DecidableEq n]
    (π : Equiv.Perm n) (C Chat : Matrix n n ℝ) :
    normalizedLaplacianLoss (C.submatrix π π) (Chat.submatrix π π) =
      normalizedLaplacianLoss C Chat := by
  rw [normalizedLaplacianLoss_def, normalizedLaplacianLoss_def, frobenius_norm_sq_eq_sum,
    frobenius_norm_sq_eq_sum]
  congr 1
  have hrow : ∀ i : n,
      (∑ j : n, ((laplacianNormalize (C.submatrix π π) (C.submatrix π π) -
        laplacianNormalize (C.submatrix π π) (Chat.submatrix π π)) i j) ^ 2) =
      ∑ j : n, ((laplacianNormalize C C - laplacianNormalize C Chat) (π i) j) ^ 2 := by
    intro i
    have hterm : ∀ j : n,
        ((laplacianNormalize (C.submatrix π π) (C.submatrix π π) -
          laplacianNormalize (C.submatrix π π) (Chat.submatrix π π)) i j) ^ 2 =
        ((laplacianNormalize C C - laplacianNormalize C Chat) (π i) (π j)) ^ 2 := by
      intro j
      simp [laplacianNormalize_apply]
    simp_rw [hterm]
    exact Equiv.sum_comp π fun j ↦
      ((laplacianNormalize C C - laplacianNormalize C Chat) (π i) j) ^ 2
  simp_rw [hrow]
  exact Equiv.sum_comp π fun i ↦
    ∑ j : n, ((laplacianNormalize C C - laplacianNormalize C Chat) i j) ^ 2

/-- Permutation-matrix conjugation invariance of the normalized Laplacian loss:
$\mathcal{L}(\mathbf{P}_\pi \mathbf{C} \mathbf{P}_\pi^\top,
  \mathbf{P}_\pi \hat{\mathbf{C}} \mathbf{P}_\pi^\top) =
  \mathcal{L}(\mathbf{C}, \hat{\mathbf{C}})$. -/
theorem normalizedLaplacianLoss_permMatrix_mul [Fintype n] [DecidableEq n]
    (π : Equiv.Perm n) (C Chat : Matrix n n ℝ) :
    normalizedLaplacianLoss (π.permMatrix ℝ * C * (π.permMatrix ℝ)ᵀ)
      (π.permMatrix ℝ * Chat * (π.permMatrix ℝ)ᵀ) =
      normalizedLaplacianLoss C Chat := by
  rw [conj_permMatrix_eq_submatrix, conj_permMatrix_eq_submatrix, normalizedLaplacianLoss_submatrix]

/-- **End-to-End Training-Loss Permutation Invariance**: permuting the input conductors by
$\mathbf{P}_\pi$ and conjugating the ground-truth capacitance matrix $\mathbf{C}$ by
$\mathbf{P}_\pi$ leaves the AttentionCap normalized Laplacian loss strictly unchanged. -/
theorem normalizedLaplacianLoss_predictCapMatrix_permMatrix_mul [Fintype n] [DecidableEq n]
    {M d d_k d_ff : ℕ} (model : AttentionCapModel M d d_k d_ff) (π : Equiv.Perm n)
    (C : Matrix n n ℝ) (S : Matrix n (Fin 4) ℝ) :
    normalizedLaplacianLoss (π.permMatrix ℝ * C * (π.permMatrix ℝ)ᵀ)
      (model.predictCapMatrix (π.permMatrix ℝ * S)) =
      normalizedLaplacianLoss C (model.predictCapMatrix S) := by
  rw [model.predictCapMatrix_permMatrix_mul, normalizedLaplacianLoss_permMatrix_mul]

/-- **Multi-Process-Node Training-Loss Permutation Invariance**: permuting input conductors by
$\mathbf{P}_\pi$ and conjugating $\mathbf{C}$ by $\mathbf{P}_\pi$ leaves the multi-node
AttentionCap normalized Laplacian loss strictly unchanged. -/
theorem normalizedLaplacianLoss_multiNodePredictCapMatrix_permMatrix_mul
    [Fintype n] [DecidableEq n] {M d d_k d_ff : ℕ} (model : AttentionCapModel M d d_k d_ff)
    (nodeEmbed : Fin d → ℝ) (π : Equiv.Perm n) (C : Matrix n n ℝ) (S : Matrix n (Fin 4) ℝ) :
    normalizedLaplacianLoss (π.permMatrix ℝ * C * (π.permMatrix ℝ)ᵀ)
      (model.multiNodePredictCapMatrix nodeEmbed (π.permMatrix ℝ * S)) =
      normalizedLaplacianLoss C (model.multiNodePredictCapMatrix nodeEmbed S) := by
  rw [model.multiNodePredictCapMatrix_permMatrix_mul, normalizedLaplacianLoss_permMatrix_mul]

/-- **Multi-Scale Diagonal Rescaling Invariance of the Normalized Laplacian Loss**:
for any positive per-conductor scale factors $s_i > 0$ and $\mathbf{S} = \mathrm{diag}(s)$,
rescaling $(\mathbf{C}, \hat{\mathbf{C}}) \mapsto
(\mathbf{S}\mathbf{C}\mathbf{S}, \mathbf{S}\hat{\mathbf{C}}\mathbf{S})$ leaves
$\mathcal{L}(\mathbf{C}, \hat{\mathbf{C}})$ invariant. -/
theorem normalizedLaplacianLoss_diagonal_scale_invariant [Fintype n] [DecidableEq n]
    {s : n → ℝ} (hs : ∀ i : n, 0 < s i) (C Chat : Matrix n n ℝ) :
    normalizedLaplacianLoss (diagonal s * C * diagonal s)
      (diagonal s * Chat * diagonal s) =
      normalizedLaplacianLoss C Chat := by
  have heq : ∀ A : Matrix n n ℝ,
      laplacianNormalize (diagonal s * C * diagonal s)
        (diagonal s * A * diagonal s) =
        laplacianNormalize C A := by
    intro A
    ext i j
    rw [laplacianNormalize_apply, laplacianNormalize_apply,
      Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hdiag : ∀ k : n, Real.sqrt (s k * C k k * s k) = s k * Real.sqrt (C k k) := fun k ↦ by
      have hrew : s k * C k k * s k = s k ^ 2 * C k k := by ring
      rw [hrew, Real.sqrt_mul (sq_nonneg (s k)), Real.sqrt_sq (hs k).le]
    rw [hdiag i, hdiag j]
    have hsi : s i ≠ 0 := (hs i).ne'
    have hsj : s j ≠ 0 := (hs j).ne'
    have hfrac : s i * A i j * s j / (s i * Real.sqrt (C i i) * (s j * Real.sqrt (C j j))) =
        (s i * s j) * A i j / ((s i * s j) * (Real.sqrt (C i i) * Real.sqrt (C j j))) := by
      ring
    rw [hfrac, mul_div_mul_left _ _ (mul_ne_zero hsi hsj)]
  rw [normalizedLaplacianLoss_def, normalizedLaplacianLoss_def, heq C, heq Chat]

/-- **Uniform Positive Scale Invariance of the Normalized Laplacian Loss**:
for any positive scalar $\alpha > 0$,
$\mathcal{L}(\alpha \mathbf{C}, \alpha \hat{\mathbf{C}}) =
  \mathcal{L}(\mathbf{C}, \hat{\mathbf{C}})$. -/
theorem normalizedLaplacianLoss_smul_invariant [Fintype n] [DecidableEq n]
    {α : ℝ} (hα : 0 < α) (C Chat : Matrix n n ℝ) :
    normalizedLaplacianLoss (α • C) (α • Chat) = normalizedLaplacianLoss C Chat := by
  let s : n → ℝ := fun _ ↦ Real.sqrt α
  have hs : ∀ i : n, 0 < s i := fun _ ↦ Real.sqrt_pos.mpr hα
  have hdiag : ∀ A : Matrix n n ℝ, diagonal s * A * diagonal s = α • A := fun A ↦ by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    dsimp [s]
    calc
      Real.sqrt α * A i j * Real.sqrt α
        = (Real.sqrt α * Real.sqrt α) * A i j := by ring
      _ = α * A i j := by rw [Real.mul_self_sqrt hα.le]
  rw [← hdiag C, ← hdiag Chat, normalizedLaplacianLoss_diagonal_scale_invariant hs]

end NormalizedLaplacianLoss

/-! ### Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-degenerate 3-conductor signless Laplacian capacitance matrix with
nearest-neighbor couplings $c_{01} = c_{12} = 1$, $c_{02} = 0$, distinct from
`threeConductorSignlessCap`:
$$\hat{\mathbf{C}}_3^+ = \begin{pmatrix} 1 & 1 & 0 \\ 1 & 2 & 1 \\ 0 & 1 & 1 \end{pmatrix}.$$ -/
def samplePerturbedThreeConductorCap : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 1 => 2
    | 2, 2 => 1
    | 0, 1 | 1, 0 => 1
    | 1, 2 | 2, 1 => 1
    | _, _ => 0

/-- Intended-domain non-vacuity witness for symmetric Laplacian normalization and the normalized
Laplacian loss on concrete 3-conductor signless Laplacian capacitance matrices:
`samplePerturbedThreeConductorCap` is a valid signless Laplacian capacitance matrix, the
normalized matrix of `threeConductorSignlessCap` has unit diagonal and is positive semi-definite,
the self-loss vanishes, and the loss against the distinct matrix
`samplePerturbedThreeConductorCap` is strictly positive. -/
theorem normalizedLaplacianLoss_nonvacuity :
    IsSignlessLaplacianMatrix samplePerturbedThreeConductorCap ∧
      (∀ i : Fin 3, laplacianNormalize threeConductorSignlessCap
        threeConductorSignlessCap i i = 1) ∧
      (laplacianNormalize threeConductorSignlessCap
        threeConductorSignlessCap).PosSemidef ∧
      normalizedLaplacianLoss threeConductorSignlessCap threeConductorSignlessCap = 0 ∧
      0 < normalizedLaplacianLoss threeConductorSignlessCap samplePerturbedThreeConductorCap := by
  have hPert : IsSignlessLaplacianMatrix samplePerturbedThreeConductorCap := by
    refine ⟨fun i j _ ↦ ?_, ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [samplePerturbedThreeConductorCap]
    · ext i j
      fin_cases i <;> fin_cases j <;> norm_num [samplePerturbedThreeConductorCap]
    · fin_cases i <;>
        simp only [Fin.sum_univ_three, Finset.mem_univ, Finset.sum_erase_eq_sub] <;>
        norm_num [samplePerturbedThreeConductorCap]
  have hdiag : ∀ i : Fin 3,
      laplacianNormalize threeConductorSignlessCap threeConductorSignlessCap i i = 1 :=
    fun i ↦ laplacianNormalize_self_diag (threeConductorCap_nonvacuity.2.2.2.1 i)
  have hpsd : (laplacianNormalize threeConductorSignlessCap
      threeConductorSignlessCap).PosSemidef :=
    posSemidef_laplacianNormalize threeConductorSignlessCap threeConductorCap_nonvacuity.2.2.2.2
  have hne : samplePerturbedThreeConductorCap ≠ threeConductorSignlessCap := by
    intro heq
    let x : Fin 3 → ℝ := fun i ↦ if i = 1 then -1 else 1
    have hx : x ≠ 0 := by
      intro h0
      have h00 := congrFun h0 0
      norm_num [x] at h00
    have hpos_qf : 0 < star x ⬝ᵥ (threeConductorSignlessCap *ᵥ x) :=
      posDef_threeConductorSignlessCap.dotProduct_mulVec_pos hx
    rw [← heq] at hpos_qf
    have hzero_qf : star x ⬝ᵥ (samplePerturbedThreeConductorCap *ᵥ x) = 0 := by
      rw [star_trivial]
      simp only [dotProduct, mulVec, Fin.sum_univ_three]
      norm_num [x, samplePerturbedThreeConductorCap]
    linarith
  have hloss_ne :
      normalizedLaplacianLoss threeConductorSignlessCap samplePerturbedThreeConductorCap ≠ 0 := by
    intro h0
    exact hne ((normalizedLaplacianLoss_eq_zero_iff
      threeConductorCap_nonvacuity.2.2.2.1).mp h0)
  have hpos :
      0 < normalizedLaplacianLoss threeConductorSignlessCap samplePerturbedThreeConductorCap :=
    lt_of_le_of_ne (normalizedLaplacianLoss_nonneg _ _) hloss_ne.symm
  exact ⟨hPert, hdiag, hpsd, normalizedLaplacianLoss_self _, hpos⟩

end NonVacuity

end Papers.arxiv_2606_08161
