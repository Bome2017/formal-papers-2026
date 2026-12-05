module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeanie Schreiber, Tyrus Berry, Zeeshan
   Ahmed, "Orthogonal Dendritic Intrinsic Networks: An Architecture for Significance-Ordered,
   Orthogonal Latent Spaces", arXiv:2607.05653 (v1), https://arxiv.org/abs/2607.05653. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Definitions and Algebraic API for Linear ODIN and Ordered PCA

Core matrix constructions, linear dendritic autoencoder maps, PCA and ODIN loss functionals,
and signed permutation / sign-diagonal matrix predicates for the formalization of
`arXiv:2607.05653v1` (Schreiber, Berry, and Ahmed, 2026).

## Main declarations

* `truncEye`, `prefixCols`, `zeroPadPrefix`: rectangular truncation matrix `I_{n × k}`,
  leading-column submatrix `M_{[i]}`, and zero-padded latent matrix `Z_{[i]} ⊕ 0`.
* `linearEncoder`, `linearDecoder`, `linearDendriticRecon`, `linearLatentModes`: linear
  encoder `Z = X W`, decoder `Dec(Z) = Z Wᵀ`, dendritic reconstructions `Dec(Z_{[i]} ⊕ 0)`,
  and latent modes `R = Zᵀ X`.
* `pcaVariance`, `pcaLagrangian`, `mseLoss`, `dendriticLoss`, `orthPenalty`, `odinLoss`,
  `mseOrthLoss`: PCA variance/Lagrangian, MSE reconstruction, dendritic loss, orthogonality
  penalty, and combined ODIN objectives.
* `IsSignDiagonal`, `IsSignedPermMatrix`: diagonal `±1` sign matrices and signed permutation
  matrices.

## Source correspondence

Corresponds to `ODIN_JMLR.tex` (`arXiv:2607.05653v1`),
Section 3 (`ODIN`, lines 133–265), Section 4 (`Latent Modes`, lines 283–288), Appendix A
(lines 531–540), and Appendix B (lines 733–737, 822–826).
-/

public section

namespace Papers.arxiv_2607_05653

open scoped Matrix Matrix.Norms.Frobenius

section MatrixPrefixes

/-- Rectangular truncation matrix `I_{n × k} : Matrix (Fin n) (Fin k) ℝ` with `1` on the main
diagonal (`i.1 = j.1`) and `0` elsewhere. -/
def truncEye (n k : ℕ) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0

/-- Definitional expansion of `truncEye`. -/
theorem truncEye_def (n k : ℕ) :
    truncEye n k = Matrix.of fun i j ↦ if i.1 = j.1 then (1 : ℝ) else 0 := by rfl

/-- Entry formula for `truncEye`. -/
@[simp, grind =]
theorem truncEye_apply (n k : ℕ) (i : Fin n) (j : Fin k) :
    truncEye n k i j = if i.1 = j.1 then 1 else 0 := by rfl

/-- When `k = n`, `truncEye n n` is the identity matrix. -/
@[simp]
theorem truncEye_self (n : ℕ) : truncEye n n = 1 := by
  ext i j
  simp [Matrix.one_apply, Fin.ext_iff]

/-- Leading `i` columns `M_{[i]} : Matrix (Fin m) (Fin i) ℝ` of `M : Matrix (Fin m) (Fin n) ℝ`
for `hi : i ≤ n`. -/
def prefixCols {m n i : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (hi : i ≤ n) :
    Matrix (Fin m) (Fin i) ℝ :=
  M.submatrix id (Fin.castLE hi)

/-- Definitional expansion of `prefixCols`. -/
theorem prefixCols_def {m n i : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (hi : i ≤ n) :
    prefixCols M hi = M.submatrix id (Fin.castLE hi) := by rfl

/-- Entry formula for `prefixCols`. -/
@[simp, grind =]
theorem prefixCols_apply {m n i : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (hi : i ≤ n)
    (r : Fin m) (c : Fin i) :
    prefixCols M hi r c = M r (Fin.castLE hi c) := by rfl

/-- Taking all `n` columns recovers the matrix `M`. -/
@[simp]
theorem prefixCols_self {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    prefixCols M le_rfl = M := by
  ext r c
  simp

/-- Taking a prefix of a prefix composes to a shorter prefix. -/
@[simp]
theorem prefixCols_prefixCols {m n i j : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (hi : i ≤ n) (hj : j ≤ i) :
    prefixCols (prefixCols M hi) hj = prefixCols M (hj.trans hi) := by
  ext r c
  simp

/-- The prefix matrix `M_{[k]}` equals `M * truncEye n k` whenever `k ≤ n`. -/
theorem prefixCols_eq_mul_truncEye {m n k : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (hk : k ≤ n) :
    prefixCols M hk = M * truncEye n k := by
  ext r c
  rw [prefixCols_apply, Matrix.mul_apply]
  have hmem : Fin.castLE hk c ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  rw [Finset.sum_eq_single (Fin.castLE hk c)]
  · simp
  · intro t _ hne
    have hval : t.1 ≠ c.1 := fun h ↦ hne (Fin.ext h)
    simp [hval]
  · intro h
    exact absurd hmem h

/-- Right-multiplying `M` by a diagonal matrix commutes with taking column prefixes. -/
theorem prefixCols_mul_diagonal {m n k : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (d : Fin n → ℝ) (hk : k ≤ n) :
    prefixCols (M * Matrix.diagonal d) hk =
      prefixCols M hk * Matrix.diagonal (d ∘ Fin.castLE hk) := by
  ext r c
  simp [Matrix.mul_diagonal]

/-- Prefix columns of a matrix with orthonormal columns have orthonormal columns. -/
theorem isOrthonormalCols_prefixCols {m n k : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : M.IsOrthonormalCols) (hk : k ≤ n) :
    (prefixCols M hk).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hM ⊢
  ext a b
  have hab := congrFun (congrFun hM (Fin.castLE hk a)) (Fin.castLE hk b)
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, prefixCols_apply, Matrix.one_apply,
    (Fin.castLE_injective hk).eq_iff] using hab

/-- Columns of an orthogonal matrix have orthonormal prefix columns. -/
theorem isOrthonormalCols_prefixCols_of_mem_orthogonalGroup {n k : ℕ}
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hk : k ≤ n) :
    (prefixCols V hk).IsOrthonormalCols := by
  refine isOrthonormalCols_prefixCols ?_ hk
  rw [Matrix.isOrthonormalCols_iff]
  exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV

/-- Inner product of `truncEye n k` and `truncEye n j` recovers the rectangular inclusion matrix
whenever `k ≤ n`. -/
theorem transpose_truncEye_mul_truncEye {n k j : ℕ} (hk : k ≤ n) :
    (truncEye n k)ᵀ * truncEye n j =
      Matrix.of fun (a : Fin k) (b : Fin j) ↦ if a.1 = b.1 then (1 : ℝ) else 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.of_apply]
  by_cases hab : a.1 = b.1
  · have ha : a.1 < n := lt_of_lt_of_le a.2 hk
    rw [Finset.sum_eq_single ⟨a.1, ha⟩]
    · simp [hab]
    · intro r _ hne
      have hr : r.1 ≠ a.1 := fun h ↦ hne (Fin.ext h)
      simp [hr]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab)]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hra : r.1 = a.1
    · simp [hra, hab]
    · simp [hra]

/-- Left-multiplying `W_{[j]}` by `W_{[k]}ᵀ` when `W` has orthonormal columns and `j, k ≤ n`
yields the rectangular inclusion matrix `I_{k × j}`. -/
theorem transpose_prefixCols_mul_prefixCols {m n k j : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : M.IsOrthonormalCols) (hk : k ≤ n) (hj : j ≤ n) :
    (prefixCols M hk)ᵀ * prefixCols M hj =
      Matrix.of fun (a : Fin k) (b : Fin j) ↦ if a.1 = b.1 then (1 : ℝ) else 0 := by
  rw [prefixCols_eq_mul_truncEye M hk, prefixCols_eq_mul_truncEye M hj, Matrix.transpose_mul,
    Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ M, Matrix.isOrthonormalCols_iff.mp hM,
    Matrix.one_mul, transpose_truncEye_mul_truncEye hk]

/-- Zero-padded latent prefix `Z_{[i]} ⊕ 0 : Matrix (Fin N) (Fin k) ℝ`, preserving columns
with index `< i` and zeroing columns with index `≥ i`. -/
def zeroPadPrefix {N k : ℕ} (Z : Matrix (Fin N) (Fin k) ℝ) (i : ℕ) :
    Matrix (Fin N) (Fin k) ℝ :=
  Matrix.of fun r c ↦ if c.1 < i then Z r c else 0

/-- Definitional expansion of `zeroPadPrefix`. -/
theorem zeroPadPrefix_def {N k : ℕ} (Z : Matrix (Fin N) (Fin k) ℝ) (i : ℕ) :
    zeroPadPrefix Z i = Matrix.of fun r c ↦ if c.1 < i then Z r c else 0 := by rfl

/-- Entry formula for `zeroPadPrefix`. -/
@[simp, grind =]
theorem zeroPadPrefix_apply {N k : ℕ} (Z : Matrix (Fin N) (Fin k) ℝ) (i : ℕ)
    (r : Fin N) (c : Fin k) :
    zeroPadPrefix Z i r c = if c.1 < i then Z r c else 0 := by rfl

end MatrixPrefixes

section AutoencoderMaps

/-- Mean-centered linear encoder `Z = X * W`. -/
def linearEncoder {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin N) (Fin k) ℝ :=
  X * W

/-- Definitional expansion of `linearEncoder`. -/
theorem linearEncoder_def {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) :
    linearEncoder X W = X * W := by rfl

/-- Entry formula for `linearEncoder`. -/
@[simp, grind =]
theorem linearEncoder_apply {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) (r : Fin N) (c : Fin k) :
    linearEncoder X W r c = (X * W) r c := by rfl

/-- Mean-centered linear decoder `Dec_W(Z) = Z * Wᵀ`. -/
def linearDecoder {N n k : ℕ} (W : Matrix (Fin n) (Fin k) ℝ)
    (Z : Matrix (Fin N) (Fin k) ℝ) : Matrix (Fin N) (Fin n) ℝ :=
  Z * Wᵀ

/-- Definitional expansion of `linearDecoder`. -/
theorem linearDecoder_def {N n k : ℕ} (W : Matrix (Fin n) (Fin k) ℝ)
    (Z : Matrix (Fin N) (Fin k) ℝ) :
    linearDecoder W Z = Z * Wᵀ := by rfl

/-- Entry formula for `linearDecoder`. -/
@[simp, grind =]
theorem linearDecoder_apply {N n k : ℕ} (W : Matrix (Fin n) (Fin k) ℝ)
    (Z : Matrix (Fin N) (Fin k) ℝ) (r : Fin N) (c : Fin n) :
    linearDecoder W Z r c = (Z * Wᵀ) r c := by rfl

/-- `i`-th dendritic reconstruction `X̂_i = Dec_W(Z_{[i]} ⊕ 0)` of the linear ODIN autoencoder. -/
def linearDendriticRecon {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) (i : ℕ) : Matrix (Fin N) (Fin n) ℝ :=
  linearDecoder W (zeroPadPrefix (linearEncoder X W) i)

/-- Definitional expansion of `linearDendriticRecon`. -/
theorem linearDendriticRecon_def {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) (i : ℕ) :
    linearDendriticRecon X W i = linearDecoder W (zeroPadPrefix (linearEncoder X W) i) := by rfl

/-- For `hi : i ≤ k`, the `i`-th linear dendritic reconstruction equals `X * W_{[i]} * W_{[i]}ᵀ`. -/
theorem linearDendriticRecon_eq_prefixCols {N n k i : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) (hi : i ≤ k) :
    linearDendriticRecon X W i = X * prefixCols W hi * (prefixCols W hi)ᵀ := by
  ext r c
  rw [linearDendriticRecon_def, linearDecoder_def, linearEncoder_def, Matrix.mul_apply]
  have hpad :
      ∑ s : Fin k, zeroPadPrefix (X * W) i r s * Wᵀ s c =
        ∑ s ∈ Finset.univ.filter (fun s : Fin k ↦ s.1 < i), (X * W) r s * W c s := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin k ↦ s.1 < i)]
    have hzero :
        ∑ s ∈ Finset.univ.filter (fun s : Fin k ↦ ¬ s.1 < i),
          zeroPadPrefix (X * W) i r s * Wᵀ s c = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hns : ¬ s.1 < i := (Finset.mem_filter.mp hs).2
      simp [hns]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsi : s.1 < i := (Finset.mem_filter.mp hs).2
    simp [hsi]
  rw [hpad, Matrix.mul_apply]
  have hrhs :
      ∑ s : Fin i, (X * prefixCols W hi) r s * (prefixCols W hi)ᵀ s c =
        ∑ s : Fin i, (X * W) r (Fin.castLE hi s) * W c (Fin.castLE hi s) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [Matrix.mul_apply, Matrix.transpose_apply, prefixCols_apply]
  rw [hrhs]
  symm
  refine Finset.sum_bij (fun s _ ↦ Fin.castLE hi s) ?_ ?_ ?_ ?_
  · intro s _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩
  · intro a _ b _ h
    exact Fin.castLE_injective hi h
  · intro s hs
    have hsi : s.1 < i := (Finset.mem_filter.mp hs).2
    exact ⟨⟨s.1, hsi⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro s _
    rfl

/-- Rank-one outer-product expansion of `linearDendriticRecon`. -/
theorem linearDendriticRecon_eq_sum_outer {N n k i : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) (hi : i ≤ k) :
    linearDendriticRecon X W i =
      X * ∑ s : Fin i,
        Matrix.vecMulVec (fun t ↦ W t (Fin.castLE hi s)) (fun t ↦ W t (Fin.castLE hi s)) := by
  rw [linearDendriticRecon_eq_prefixCols X W hi, Matrix.mul_assoc]
  congr 1
  ext a b
  rw [Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [Matrix.vecMulVec_apply]

/-- Latent modes `R = Zᵀ * X = (X * W)ᵀ * X` extracted from linear encodings. -/
def linearLatentModes {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) : Matrix (Fin k) (Fin n) ℝ :=
  (linearEncoder X W)ᵀ * X

/-- Definitional expansion of `linearLatentModes`. -/
theorem linearLatentModes_def {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) :
    linearLatentModes X W = (linearEncoder X W)ᵀ * X := by rfl

/-- `linearLatentModes X W` simplifies to `Wᵀ * (Xᵀ * X)`. -/
@[simp, grind =]
theorem linearLatentModes_eq {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) :
    linearLatentModes X W = Wᵀ * (Xᵀ * X) := by
  rw [linearLatentModes_def, linearEncoder_def, Matrix.transpose_mul, Matrix.mul_assoc]

end AutoencoderMaps

section Objectives

/-- Projected PCA variance objective `Tr(Wᵀ * Xᵀ * X * W)`. -/
def pcaVariance {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  (Wᵀ * (Xᵀ * X) * W).trace

/-- Definitional expansion of `pcaVariance`. -/
theorem pcaVariance_def {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) :
    pcaVariance X W = (Wᵀ * (Xᵀ * X) * W).trace := by rfl

/-- Projected PCA variance equals the squared Frobenius norm `‖X * W‖ ^ 2`. -/
theorem pcaVariance_eq_frobenius_norm_sq {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) :
    pcaVariance X W = ‖X * W‖ ^ 2 := by
  have hmul : (X * W)ᴴ * (X * W) = Wᵀ * (Xᵀ * X) * W := by
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [pcaVariance_def, ← hmul, ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    real_inner_self_eq_norm_sq]

/-- Nonnegativity of `pcaVariance`. -/
theorem pcaVariance_nonneg {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) : 0 ≤ pcaVariance X W := by
  rw [pcaVariance_eq_frobenius_norm_sq]
  positivity

/-- Standard PCA Lagrangian `L(W, Λ) = Tr(Wᵀ * Xᵀ * X * W) - Tr(Λ * (Wᵀ * W - 1))`. -/
def pcaLagrangian {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) (Λ : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  (Wᵀ * (Xᵀ * X) * W).trace - (Λ * (Wᵀ * W - 1)).trace

/-- Definitional expansion of `pcaLagrangian`. -/
theorem pcaLagrangian_def {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) (Λ : Matrix (Fin k) (Fin k) ℝ) :
    pcaLagrangian X W Λ = (Wᵀ * (Xᵀ * X) * W).trace - (Λ * (Wᵀ * W - 1)).trace := by rfl

/-- When `W` has orthonormal columns (`Wᵀ * W = 1`), the PCA Lagrangian equals `pcaVariance`. -/
theorem pcaLagrangian_eq_pcaVariance_of_isOrthonormalCols {N n k : ℕ}
    (X : Matrix (Fin N) (Fin n) ℝ) {W : Matrix (Fin n) (Fin k) ℝ}
    (hW : W.IsOrthonormalCols) (Λ : Matrix (Fin k) (Fin k) ℝ) :
    pcaLagrangian X W Λ = pcaVariance X W := by
  rw [pcaLagrangian_def, pcaVariance_def, Matrix.isOrthonormalCols_iff.mp hW, sub_self,
    Matrix.mul_zero, Matrix.trace_zero, sub_zero]

/-- Squared Frobenius reconstruction loss `‖Xᵀ - W * Wᵀ * Xᵀ‖ ^ 2`. -/
noncomputable def mseLoss {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  ‖Xᵀ - W * Wᵀ * Xᵀ‖ ^ 2

/-- Definitional expansion of `mseLoss`. -/
theorem mseLoss_def {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) :
    mseLoss X W = ‖Xᵀ - W * Wᵀ * Xᵀ‖ ^ 2 := by rfl

/-- Nonnegativity of `mseLoss`. -/
theorem mseLoss_nonneg {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) : 0 ≤ mseLoss X W :=
  sq_nonneg _

/-- Transpose invariance: `‖Xᵀ - W * Wᵀ * Xᵀ‖ ^ 2 = ‖X - X * W * Wᵀ‖ ^ 2`. -/
theorem mseLoss_eq_transpose {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) :
    mseLoss X W = ‖X - X * W * Wᵀ‖ ^ 2 := by
  rw [mseLoss_def, ← Matrix.frobenius_norm_transpose (X - X * W * Wᵀ)]
  congr 2
  simp [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Trace formula `mseLoss X W = ((Xᵀ - W * Wᵀ * Xᵀ)ᵀ * (Xᵀ - W * Wᵀ * Xᵀ)).trace`. -/
theorem mseLoss_eq_trace {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) :
    mseLoss X W = ((Xᵀ - W * Wᵀ * Xᵀ)ᵀ * (Xᵀ - W * Wᵀ * Xᵀ)).trace := by
  rw [mseLoss_def, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Dendritic nested reconstruction loss `∑ i = 1..k, ‖Xᵀ - W_{[i]} * W_{[i]}ᵀ * Xᵀ‖ ^ 2`. -/
noncomputable def dendriticLoss {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  ∑ i : Fin k, mseLoss X (prefixCols W (Nat.succ_le_of_lt i.2))

/-- Definitional expansion of `dendriticLoss`. -/
theorem dendriticLoss_def {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) :
    dendriticLoss X W =
      ∑ i : Fin k, mseLoss X (prefixCols W (Nat.succ_le_of_lt i.2)) := by rfl

/-- Nonnegativity of `dendriticLoss`. -/
theorem dendriticLoss_nonneg {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) : 0 ≤ dendriticLoss X W :=
  Finset.sum_nonneg fun i _ ↦ mseLoss_nonneg X (prefixCols W (Nat.succ_le_of_lt i.2))

/-- Equivalence between `dendriticLoss X W` and the linear dendritic autoencoder objective
`∑ i : Fin k, ‖X - linearDendriticRecon X W (i.1 + 1)‖ ^ 2`. -/
theorem dendriticLoss_eq_linearAutoencoder {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) :
    dendriticLoss X W = ∑ i : Fin k, ‖X - linearDendriticRecon X W (i.1 + 1)‖ ^ 2 := by
  rw [dendriticLoss_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mseLoss_eq_transpose, linearDendriticRecon_eq_prefixCols X W (Nat.succ_le_of_lt i.2)]

/-- Latent orthogonality penalty `L_orth(Z) = ∑_{i < j} (Zᵀ * Z)_{ij}^2`. -/
def orthPenalty {N k : ℕ} (Z : Matrix (Fin N) (Fin k) ℝ) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k, if i < j then ((Zᵀ * Z) i j) ^ 2 else 0

/-- Definitional expansion of `orthPenalty`. -/
theorem orthPenalty_def {N k : ℕ} (Z : Matrix (Fin N) (Fin k) ℝ) :
    orthPenalty Z = ∑ i : Fin k, ∑ j : Fin k, if i < j then ((Zᵀ * Z) i j) ^ 2 else 0 := by rfl

/-- Nonnegativity of `orthPenalty`. -/
theorem orthPenalty_nonneg {N k : ℕ} (Z : Matrix (Fin N) (Fin k) ℝ) :
    0 ≤ orthPenalty Z := by
  rw [orthPenalty_def]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs <;> positivity

/-- Symmetry characterization: `orthPenalty Z = 0` iff `Zᵀ * Z` is diagonal (all off-diagonal
entries vanish). -/
theorem orthPenalty_eq_zero_iff {N k : ℕ} (Z : Matrix (Fin N) (Fin k) ℝ) :
    orthPenalty Z = 0 ↔ ∀ i j : Fin k, i ≠ j → (Zᵀ * Z) i j = 0 := by
  rw [orthPenalty_def]
  have hterm : ∀ i j : Fin k, 0 ≤ if i < j then ((Zᵀ * Z) i j) ^ 2 else 0 := fun i j ↦ by
    split_ifs <;> positivity
  constructor
  · intro h i j hij
    have hi : ∑ j' : Fin k, (if i < j' then ((Zᵀ * Z) i j') ^ 2 else 0) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ hterm a b).mp h i (Finset.mem_univ i)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hterm i b).mp hi j
        (Finset.mem_univ j)
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hlt hn)] at hsq
      exact sq_eq_zero_iff.mp hsq
    · have hjrow : ∑ j' : Fin k, (if j < j' then ((Zᵀ * Z) j j') ^ 2 else 0) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ hterm a b).mp h j (Finset.mem_univ j)
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hterm j b).mp hjrow i
        (Finset.mem_univ i)
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hgt hn)] at hsq
      have hji : (Zᵀ * Z) j i = 0 := sq_eq_zero_iff.mp hsq
      have hsym : (Zᵀ * Z) i j = (Zᵀ * Z) j i := by
        simp [Matrix.mul_apply, mul_comm]
      exact hsym.trans hji
  · intro h
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hij
    · simp [h i j hij.ne]
    · rfl

/-- Exact Frobenius-norm identity:
`orthPenalty Z = (1 / 2) * ‖Zᵀ * Z - Matrix.diagonal (Matrix.diag (Zᵀ * Z))‖ ^ 2`. -/
theorem orthPenalty_eq_half_frobenius {N k : ℕ} (Z : Matrix (Fin N) (Fin k) ℝ) :
    orthPenalty Z =
      (1 / 2 : ℝ) * ‖Zᵀ * Z - Matrix.diagonal (Matrix.diag (Zᵀ * Z))‖ ^ 2 := by
  let G := Zᵀ * Z
  have hGsym : ∀ i j : Fin k, G i j = G j i := fun i j ↦ by
    simp [G, Matrix.mul_apply, mul_comm]
  have hFrob :
      ‖G - Matrix.diagonal (Matrix.diag G)‖ ^ 2 =
        ∑ i : Fin k, ∑ j : Fin k, if i ≠ j then G i j ^ 2 else 0 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, sq]
  have hsplit :
      ∑ i : Fin k, ∑ j : Fin k, (if i ≠ j then G i j ^ 2 else 0) =
        2 * ∑ i : Fin k, ∑ j : Fin k, (if i < j then G i j ^ 2 else 0) := by
    have hneq :
        ∑ i : Fin k, ∑ j : Fin k, (if i ≠ j then G i j ^ 2 else 0) =
          (∑ i : Fin k, ∑ j : Fin k, if i < j then G i j ^ 2 else 0) +
            (∑ i : Fin k, ∑ j : Fin k, if j < i then G i j ^ 2 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy i j with hlt | heq | hgt
      · simp [hlt.ne, hlt, not_lt.mpr hlt.le]
      · subst heq
        simp
      · simp [hgt.ne', not_lt.mpr hgt.le, hgt]
    have hswap :
        ∑ i : Fin k, ∑ j : Fin k, (if j < i then G i j ^ 2 else 0) =
          ∑ i : Fin k, ∑ j : Fin k, (if i < j then G i j ^ 2 else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hGsym i j]
    rw [hneq, hswap, two_mul]
  rw [orthPenalty_def, hFrob, hsplit]
  ring

/-- Combined ODIN linear objective `L_Dend(X, W) + lam * L_orth(X * W)`. -/
noncomputable def odinLoss {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) (lam : ℝ) : ℝ :=
  dendriticLoss X W + lam * orthPenalty (X * W)

/-- Definitional expansion of `odinLoss`. -/
theorem odinLoss_def {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) (lam : ℝ) :
    odinLoss X W lam = dendriticLoss X W + lam * orthPenalty (X * W) := by rfl

/-- When `lam = 0`, `odinLoss` reduces to `dendriticLoss`. -/
@[simp]
theorem odinLoss_zero {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) :
    odinLoss X W 0 = dendriticLoss X W := by
  simp [odinLoss_def]

/-- Plain MSE + orthogonality objective `mseLoss X W + orthPenalty (X * W)`. -/
noncomputable def mseOrthLoss {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  mseLoss X W + orthPenalty (X * W)

/-- Definitional expansion of `mseOrthLoss`. -/
theorem mseOrthLoss_def {N n k : ℕ} (X : Matrix (Fin N) (Fin n) ℝ)
    (W : Matrix (Fin n) (Fin k) ℝ) :
    mseOrthLoss X W = mseLoss X W + orthPenalty (X * W) := by rfl

end Objectives

section SignAndPermMatrices

/-- Predicate asserting that `S : Matrix ι ι ℝ` is a diagonal sign matrix `diagonal ε` with
`ε i ∈ {1, -1}`. -/
def IsSignDiagonal {ι : Type*} [DecidableEq ι] (S : Matrix ι ι ℝ) : Prop :=
  ∃ ε : ι → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ S = Matrix.diagonal ε

/-- Characterization of `IsSignDiagonal`. -/
theorem isSignDiagonal_iff {ι : Type*} [DecidableEq ι] (S : Matrix ι ι ℝ) :
    IsSignDiagonal S ↔ ∃ ε : ι → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ S = Matrix.diagonal ε := by
  rfl

/-- Every sign-diagonal matrix lies in the orthogonal group. -/
theorem IsSignDiagonal.mem_orthogonalGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : IsSignDiagonal S) :
    S ∈ Matrix.orthogonalGroup ι ℝ := by
  rcases hS with ⟨ε, hε, rfl⟩
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
    Matrix.one_apply]
  split_ifs with hij
  · rcases hε i with h | h <;> simp [h]
  · rfl

/-- Predicate asserting that `A : Matrix ι ι ℝ` is a signed permutation matrix `P * S`, where
`P = σ.permMatrix ℝ` and `S = diagonal ε` with `ε i ∈ {1, -1}`. -/
def IsSignedPermMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : Prop :=
  ∃ (σ : Equiv.Perm ι) (ε : ι → ℝ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ A = σ.permMatrix ℝ * Matrix.diagonal ε

/-- Characterization of `IsSignedPermMatrix`. -/
theorem isSignedPermMatrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    IsSignedPermMatrix A ↔
      ∃ (σ : Equiv.Perm ι) (ε : ι → ℝ),
        (∀ i, ε i = 1 ∨ ε i = -1) ∧ A = σ.permMatrix ℝ * Matrix.diagonal ε := by
  rfl

/-- Every sign-diagonal matrix is a signed permutation matrix (with identity permutation). -/
theorem IsSignDiagonal.isSignedPermMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : IsSignDiagonal S) : IsSignedPermMatrix S := by
  rcases hS with ⟨ε, hε, rfl⟩
  refine ⟨1, ε, hε, ?_⟩
  simp

/-- Every permutation matrix is a signed permutation matrix (with all `+1` signs). -/
theorem isSignedPermMatrix_of_isPermutationMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hP : Matrix.IsPermutationMatrix P) : IsSignedPermMatrix P := by
  rcases (Matrix.isPermutationMatrix_def P).mp hP with ⟨σ, rfl⟩
  refine ⟨σ, fun _ ↦ 1, fun _ ↦ Or.inl rfl, ?_⟩
  simp

/-- Every signed permutation matrix lies in the orthogonal group. -/
theorem IsSignedPermMatrix.mem_orthogonalGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : IsSignedPermMatrix A) :
    A ∈ Matrix.orthogonalGroup ι ℝ := by
  rcases hA with ⟨σ, ε, hε, rfl⟩
  have hP : σ.permMatrix ℝ ∈ Matrix.orthogonalGroup ι ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
      Matrix.one_apply]
    have hsum :
        ∑ k : ι, (if σ i = k then (1 : ℝ) else 0) * (if σ j = k then (1 : ℝ) else 0) =
          if i = j then 1 else 0 := by
      rw [Finset.sum_eq_single (σ i)]
      · simp [σ.injective.eq_iff, eq_comm]
      · intro k _ hk
        simp [Ne.symm hk]
      · intro h
        exact absurd (Finset.mem_univ _) h
    exact hsum
  have hS : Matrix.diagonal ε ∈ Matrix.orthogonalGroup ι ℝ :=
    IsSignDiagonal.mem_orthogonalGroup ⟨ε, hε, rfl⟩
  exact Submonoid.mul_mem _ hP hS

end SignAndPermMatrices

end Papers.arxiv_2607_05653
