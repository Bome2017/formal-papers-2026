module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kearney, "Information as
   Maximum-Caliber Deviation: A bridge between Integrated Information Theory and the Free Energy
   Principle", arXiv:2605.12536 (v1), https://arxiv.org/abs/2605.12536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12536.MaxCalDeviation
public import Papers.arxiv_2605_12536.IITSystems

/-!
# Stochastic Partitioned Networks, Multi-Node Bipartitions, and Minimal Integration

Formalization of Section 5.1.4 (`5-IIT-FEP/5_IIT_FEP.tex`) of
`arXiv:2605.12536v1`:

1. **Product-space partitioned networks (Definition 5.3)**:
   marginal distributions `fstMarginal`, `sndMarginal`, product distributions `prodDist`, tensor
   matrices `tensorMatrix`, factor conditional transition matrices `partCondMatrixFst`,
   `partCondMatrixSnd`, partitioned transition matrix
   $\bm{P}^\rho_{\mathcal{P}} = \bm{P}^\rho_1 \otimes \bm{P}^\rho_2$ (`partitionedMatrix`),
   product-distribution marginal invariance (`outputMarginal_partitionedMatrix_prodDist`),
   additivity of row/conditional path entropies, multiplicativity of $\kappa$, tensorization of
   $\mu$, partitioned information $\psi^{\mathcal{P}}(\rho, \bm{P})$ (`partitionedInfo`), and
   integration $\phi^{\mathcal{P}}(\rho, \bm{P})$ (`partitionIntegration`) with both conditional
   and KL-difference formulas.
2. **Multi-node bipartitions and minimal integration (Definition 5.4)**:
   canonical node-subset bipartition equivalence `nodePartitionEquiv` on `FullSpace Ω`, lifted
   partitioned transition matrix `nodePartitionedMatrix ρ P Y V` for independent input/output
   bipartitions $(Y, V)$, stochasticity preservation `isStochasticMatrix_nodePartitionedMatrix`,
   `nodePartitionedInfo`, `nodePartitionIntegration`, genuine system integration `minIntegration`
   minimized over `(bipartitions univ) ×ˢ (bipartitions univ)` (`2 ≤ Fintype.card ι`), negative
   integration witness (`exists_partitionIntegration_neg`, `5_IIT_FEP.tex:329`), and asymmetric
   2-bit separation (`exists_asymmetric_minIntegration_lt_symmetric`).

## Main declarations

- `Papers.arxiv_2605_12536.fstMarginal`, `Papers.arxiv_2605_12536.sndMarginal`,
  `Papers.arxiv_2605_12536.prodDist`, `Papers.arxiv_2605_12536.tensorMatrix`.
- `Papers.arxiv_2605_12536.partCondMatrixFst`, `Papers.arxiv_2605_12536.partCondMatrixSnd`,
  `Papers.arxiv_2605_12536.partitionedMatrix`,
  `Papers.arxiv_2605_12536.outputMarginal_partitionedMatrix_prodDist`,
  `Papers.arxiv_2605_12536.partitionIntegration`,
  `Papers.arxiv_2605_12536.partitionIntegration_eq_log_div_sub_condPathEntropy`,
  `Papers.arxiv_2605_12536.partitionIntegration_eq_discreteKLDiv_sub`,
  `Papers.arxiv_2605_12536.partitionIntegration_tensorMatrix`.
- `Papers.arxiv_2605_12536.nodePartitionEquiv`,
  `Papers.arxiv_2605_12536.nodePartitionedMatrix`,
  `Papers.arxiv_2605_12536.isStochasticMatrix_nodePartitionedMatrix`,
  `Papers.arxiv_2605_12536.nodePartitionedInfo`,
  `Papers.arxiv_2605_12536.nodePartitionIntegration`,
  `Papers.arxiv_2605_12536.minIntegration`,
  `Papers.arxiv_2605_12536.minIntegration_le_of_mem`,
  `Papers.arxiv_2605_12536.exists_mem_eq_minIntegration`,
  `Papers.arxiv_2605_12536.exists_partitionIntegration_neg`,
  `Papers.arxiv_2605_12536.exists_asymmetric_minIntegration_lt_symmetric`.

## Source correspondence

Corresponds to Section 5.1.4 (`5-IIT-FEP/5_IIT_FEP.tex`) of `arXiv:2605.12536v1`:
`\label{partitionedNetworks}`, `\label{integration}`.

## Formalization notes

See `Papers/arxiv_2605_12536/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2605_12536/Errata.lean` for the Section 5.1.4 parenthetical `= ρ P` discrepancy
at `5-IIT-FEP/5_IIT_FEP.tex:325` (`outputMarginal_partitionedMatrix_prodDist` proves
$\rho \bm{P}^\rho_{\mathcal{P}} = (\rho \bm{P})_1 \otimes (\rho \bm{P})_2$, which equals
$\rho \bm{P}$ when $\bm{P}$ is factorized rather than for general coupled $\bm{P}$).
-/

public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_2605_12536

/-! ### 1. Product-Space Partitioned Networks -/

section PartitionedNetworks

variable {X X₁ X₂ Y Y₁ Y₂ : Type*}

/-- The first marginal $\rho_1(x_1) = \sum_{x_2 \in X_2} \rho(x_1, x_2)$ of $\rho$ on
$X_1 \times X_2$. -/
def fstMarginal [Fintype X₂] (ρ : X₁ × X₂ → ℝ) (x₁ : X₁) : ℝ :=
  ∑ x₂ : X₂, ρ (x₁, x₂)

/-- Unfolding lemma for `fstMarginal`. -/
lemma fstMarginal_def [Fintype X₂] (ρ : X₁ × X₂ → ℝ) :
    fstMarginal ρ = fun x₁ ↦ ∑ x₂ : X₂, ρ (x₁, x₂) := by rfl

@[grind =]
lemma fstMarginal_apply [Fintype X₂] (ρ : X₁ × X₂ → ℝ) (x₁ : X₁) :
    fstMarginal ρ x₁ = ∑ x₂ : X₂, ρ (x₁, x₂) := by rfl

/-- The second marginal $\rho_2(x_2) = \sum_{x_1 \in X_1} \rho(x_1, x_2)$ of $\rho$ on
$X_1 \times X_2$. -/
def sndMarginal [Fintype X₁] (ρ : X₁ × X₂ → ℝ) (x₂ : X₂) : ℝ :=
  ∑ x₁ : X₁, ρ (x₁, x₂)

/-- Unfolding lemma for `sndMarginal`. -/
lemma sndMarginal_def [Fintype X₁] (ρ : X₁ × X₂ → ℝ) :
    sndMarginal ρ = fun x₂ ↦ ∑ x₁ : X₁, ρ (x₁, x₂) := by rfl

@[grind =]
lemma sndMarginal_apply [Fintype X₁] (ρ : X₁ × X₂ → ℝ) (x₂ : X₂) :
    sndMarginal ρ x₂ = ∑ x₁ : X₁, ρ (x₁, x₂) := by rfl

/-- The first marginal of a probability distribution is a probability distribution. -/
theorem isProbDist_fstMarginal [Fintype X₁] [Fintype X₂] {ρ : X₁ × X₂ → ℝ} (hρ : IsProbDist ρ) :
    IsProbDist (fstMarginal ρ) := by
  rw [isProbDist_iff]
  refine ⟨fun x₁ ↦ Finset.sum_nonneg fun x₂ _ ↦ hρ.nonneg (x₁, x₂), ?_⟩
  simp_rw [fstMarginal_apply, ← Fintype.sum_prod_type]
  exact hρ.sum_eq_one

/-- The second marginal of a probability distribution is a probability distribution. -/
theorem isProbDist_sndMarginal [Fintype X₁] [Fintype X₂] {ρ : X₁ × X₂ → ℝ} (hρ : IsProbDist ρ) :
    IsProbDist (sndMarginal ρ) := by
  rw [isProbDist_iff]
  refine ⟨fun x₂ ↦ Finset.sum_nonneg fun x₁ _ ↦ hρ.nonneg (x₁, x₂), ?_⟩
  simp_rw [sndMarginal_apply]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type]
  exact hρ.sum_eq_one

/-- Product distribution $(\rho_1 \otimes \rho_2)(x_1, x_2) = \rho_1(x_1) \rho_2(x_2)$ on
$X_1 \times X_2$. -/
def prodDist (ρ₁ : X₁ → ℝ) (ρ₂ : X₂ → ℝ) (x : X₁ × X₂) : ℝ :=
  ρ₁ x.1 * ρ₂ x.2

/-- Unfolding lemma for `prodDist`. -/
lemma prodDist_def (ρ₁ : X₁ → ℝ) (ρ₂ : X₂ → ℝ) :
    prodDist ρ₁ ρ₂ = fun x ↦ ρ₁ x.1 * ρ₂ x.2 := by rfl

@[grind =]
lemma prodDist_apply (ρ₁ : X₁ → ℝ) (ρ₂ : X₂ → ℝ) (x₁ : X₁) (x₂ : X₂) :
    prodDist ρ₁ ρ₂ (x₁, x₂) = ρ₁ x₁ * ρ₂ x₂ := by rfl

/-- The product of two probability distributions is a probability distribution. -/
theorem isProbDist_prodDist [Fintype X₁] [Fintype X₂] {ρ₁ : X₁ → ℝ} {ρ₂ : X₂ → ℝ}
    (hρ₁ : IsProbDist ρ₁) (hρ₂ : IsProbDist ρ₂) :
    IsProbDist (prodDist ρ₁ ρ₂) := by
  rw [isProbDist_iff]
  refine ⟨fun ⟨x₁, x₂⟩ ↦ mul_nonneg (hρ₁.nonneg x₁) (hρ₂.nonneg x₂), ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [prodDist_apply, ← Finset.mul_sum, hρ₂.sum_eq_one, mul_one]
  exact hρ₁.sum_eq_one

/-- First marginal of a product distribution $\rho_1 \otimes \rho_2$. -/
theorem fstMarginal_prodDist [Fintype X₂] (ρ₁ : X₁ → ℝ) {ρ₂ : X₂ → ℝ} (hρ₂ : IsProbDist ρ₂) :
    fstMarginal (prodDist ρ₁ ρ₂) = ρ₁ := by
  ext x₁; simp [fstMarginal_apply, prodDist_apply, ← Finset.mul_sum, hρ₂.sum_eq_one]

/-- Second marginal of a product distribution $\rho_1 \otimes \rho_2$. -/
theorem sndMarginal_prodDist [Fintype X₁] {ρ₁ : X₁ → ℝ} (hρ₁ : IsProbDist ρ₁) (ρ₂ : X₂ → ℝ) :
    sndMarginal (prodDist ρ₁ ρ₂) = ρ₂ := by
  ext x₂; simp [sndMarginal_apply, prodDist_apply, ← Finset.sum_mul, hρ₁.sum_eq_one]

/-- Tensor product $(\bm{P}_1 \otimes \bm{P}_2)((x_1, x_2), (y_1, y_2)) =
\bm{P}_1(x_1, y_1) \bm{P}_2(x_2, y_2)$ of two transition matrices. -/
def tensorMatrix (P₁ : Matrix X₁ Y₁ ℝ) (P₂ : Matrix X₂ Y₂ ℝ) :
    Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ :=
  fun x y ↦ P₁ x.1 y.1 * P₂ x.2 y.2

/-- Unfolding lemma for `tensorMatrix`. -/
lemma tensorMatrix_def (P₁ : Matrix X₁ Y₁ ℝ) (P₂ : Matrix X₂ Y₂ ℝ) :
    tensorMatrix P₁ P₂ = fun x y ↦ P₁ x.1 y.1 * P₂ x.2 y.2 := by rfl

@[grind =]
lemma tensorMatrix_apply (P₁ : Matrix X₁ Y₁ ℝ) (P₂ : Matrix X₂ Y₂ ℝ)
    (x₁ : X₁) (x₂ : X₂) (y₁ : Y₁) (y₂ : Y₂) :
    tensorMatrix P₁ P₂ (x₁, x₂) (y₁, y₂) = P₁ x₁ y₁ * P₂ x₂ y₂ := by rfl

/-- The tensor product of two row-stochastic transition matrices is row-stochastic. -/
theorem isStochasticMatrix_tensorMatrix [Fintype Y₁] [Fintype Y₂]
    {P₁ : Matrix X₁ Y₁ ℝ} {P₂ : Matrix X₂ Y₂ ℝ}
    (hP₁ : IsStochasticMatrix P₁) (hP₂ : IsStochasticMatrix P₂) :
    IsStochasticMatrix (tensorMatrix P₁ P₂) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ↦ mul_nonneg (hP₁.nonneg x₁ y₁) (hP₂.nonneg x₂ y₂),
    fun ⟨x₁, x₂⟩ ↦ ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [tensorMatrix_apply, ← Finset.mul_sum, hP₂.row_sum x₂, mul_one]
  exact hP₁.row_sum x₁

/-- The first factor conditional transition matrix
$\bm{P}^\rho_1(x_1, y_1) = \sum_{x_2, y_2} \rho_2(x_2) \bm{P}((x_1, x_2), (y_1, y_2))$
of a partitioned network. -/
def partCondMatrixFst [Fintype X₁] [Fintype X₂] [Fintype Y₂]
    (ρ : X₁ × X₂ → ℝ) (P : Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ) : Matrix X₁ Y₁ ℝ :=
  fun x₁ y₁ ↦ ∑ x₂ : X₂, ∑ y₂ : Y₂, sndMarginal ρ x₂ * P (x₁, x₂) (y₁, y₂)

/-- Unfolding lemma for `partCondMatrixFst`. -/
lemma partCondMatrixFst_def [Fintype X₁] [Fintype X₂] [Fintype Y₂]
    (ρ : X₁ × X₂ → ℝ) (P : Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ) :
    partCondMatrixFst ρ P =
      fun x₁ y₁ ↦ ∑ x₂ : X₂, ∑ y₂ : Y₂, sndMarginal ρ x₂ * P (x₁, x₂) (y₁, y₂) := by rfl

@[grind =]
lemma partCondMatrixFst_apply [Fintype X₁] [Fintype X₂] [Fintype Y₂]
    (ρ : X₁ × X₂ → ℝ) (P : Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ) (x₁ : X₁) (y₁ : Y₁) :
    partCondMatrixFst ρ P x₁ y₁ =
      ∑ x₂ : X₂, ∑ y₂ : Y₂, sndMarginal ρ x₂ * P (x₁, x₂) (y₁, y₂) := by rfl

/-- The second factor conditional transition matrix
$\bm{P}^\rho_2(x_2, y_2) = \sum_{x_1, y_1} \rho_1(x_1) \bm{P}((x_1, x_2), (y_1, y_2))$
of a partitioned network. -/
def partCondMatrixSnd [Fintype X₁] [Fintype X₂] [Fintype Y₁]
    (ρ : X₁ × X₂ → ℝ) (P : Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ) : Matrix X₂ Y₂ ℝ :=
  fun x₂ y₂ ↦ ∑ x₁ : X₁, ∑ y₁ : Y₁, fstMarginal ρ x₁ * P (x₁, x₂) (y₁, y₂)

/-- Unfolding lemma for `partCondMatrixSnd`. -/
lemma partCondMatrixSnd_def [Fintype X₁] [Fintype X₂] [Fintype Y₁]
    (ρ : X₁ × X₂ → ℝ) (P : Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ) :
    partCondMatrixSnd ρ P =
      fun x₂ y₂ ↦ ∑ x₁ : X₁, ∑ y₁ : Y₁, fstMarginal ρ x₁ * P (x₁, x₂) (y₁, y₂) := by rfl

@[grind =]
lemma partCondMatrixSnd_apply [Fintype X₁] [Fintype X₂] [Fintype Y₁]
    (ρ : X₁ × X₂ → ℝ) (P : Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ) (x₂ : X₂) (y₂ : Y₂) :
    partCondMatrixSnd ρ P x₂ y₂ =
      ∑ x₁ : X₁, ∑ y₁ : Y₁, fstMarginal ρ x₁ * P (x₁, x₂) (y₁, y₂) := by rfl

/-- The partitioned transition matrix
$\bm{P}^\rho_{\mathcal{P}} = \bm{P}^\rho_1 \otimes \bm{P}^\rho_2$
(**Definition 5.3**). -/
def partitionedMatrix [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (ρ : X₁ × X₂ → ℝ) (P : Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ) :
    Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ :=
  tensorMatrix (partCondMatrixFst ρ P) (partCondMatrixSnd ρ P)

/-- Unfolding lemma for `partitionedMatrix`. -/
lemma partitionedMatrix_def [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (ρ : X₁ × X₂ → ℝ) (P : Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ) :
    partitionedMatrix ρ P =
      tensorMatrix (partCondMatrixFst ρ P) (partCondMatrixSnd ρ P) := by rfl

@[grind =]
lemma partitionedMatrix_apply [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (ρ : X₁ × X₂ → ℝ) (P : Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ)
    (x₁ : X₁) (x₂ : X₂) (y₁ : Y₁) (y₂ : Y₂) :
    partitionedMatrix ρ P (x₁, x₂) (y₁, y₂) =
      partCondMatrixFst ρ P x₁ y₁ * partCondMatrixSnd ρ P x₂ y₂ := by rfl

/-- Whenever $\rho$ is a probability distribution and $\bm{P}$ is row-stochastic, $\bm{P}^\rho_1$
is row-stochastic. -/
theorem isStochasticMatrix_partCondMatrixFst [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    {ρ : X₁ × X₂ → ℝ} {P : Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) :
    IsStochasticMatrix (partCondMatrixFst ρ P) := by
  have hρ₂ := isProbDist_sndMarginal hρ
  rw [isStochasticMatrix_iff]
  refine ⟨fun x₁ y₁ ↦ Finset.sum_nonneg fun x₂ _ ↦ Finset.sum_nonneg fun y₂ _ ↦
    mul_nonneg (hρ₂.nonneg x₂) (hP.nonneg (x₁, x₂) (y₁, y₂)), fun x₁ ↦ ?_⟩
  simp_rw [partCondMatrixFst_apply]
  rw [Finset.sum_comm]
  have hrow : ∀ x₂ : X₂,
      (∑ y₁ : Y₁, ∑ y₂ : Y₂, sndMarginal ρ x₂ * P (x₁, x₂) (y₁, y₂)) = sndMarginal ρ x₂ :=
    fun x₂ ↦ by
      simp_rw [← Finset.mul_sum]
      rw [← Fintype.sum_prod_type, hP.row_sum (x₁, x₂), mul_one]
  simp_rw [hrow]
  exact hρ₂.sum_eq_one

/-- Whenever $\rho$ is a probability distribution and $\bm{P}$ is row-stochastic, $\bm{P}^\rho_2$
is row-stochastic. -/
theorem isStochasticMatrix_partCondMatrixSnd [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    {ρ : X₁ × X₂ → ℝ} {P : Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) :
    IsStochasticMatrix (partCondMatrixSnd ρ P) := by
  have hρ₁ := isProbDist_fstMarginal hρ
  rw [isStochasticMatrix_iff]
  refine ⟨fun x₂ y₂ ↦ Finset.sum_nonneg fun x₁ _ ↦ Finset.sum_nonneg fun y₁ _ ↦
    mul_nonneg (hρ₁.nonneg x₁) (hP.nonneg (x₁, x₂) (y₁, y₂)), fun x₂ ↦ ?_⟩
  simp_rw [partCondMatrixSnd_apply]
  rw [Finset.sum_comm]
  have hrow : ∀ x₁ : X₁,
      (∑ y₂ : Y₂, ∑ y₁ : Y₁, fstMarginal ρ x₁ * P (x₁, x₂) (y₁, y₂)) = fstMarginal ρ x₁ :=
    fun x₁ ↦ by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      rw [← Fintype.sum_prod_type, hP.row_sum (x₁, x₂), mul_one]
  simp_rw [hrow]
  exact hρ₁.sum_eq_one

/-- Whenever $\rho$ is a probability distribution and $\bm{P}$ is row-stochastic, the partitioned
transition matrix $\bm{P}^\rho_{\mathcal{P}}$ is row-stochastic. -/
theorem isStochasticMatrix_partitionedMatrix [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    {ρ : X₁ × X₂ → ℝ} {P : Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) :
    IsStochasticMatrix (partitionedMatrix ρ P) :=
  isStochasticMatrix_tensorMatrix
    (isStochasticMatrix_partCondMatrixFst hρ hP)
    (isStochasticMatrix_partCondMatrixSnd hρ hP)

/-- For $\bm{P} = \bm{P}_1 \otimes \bm{P}_2$ with row-stochastic $\bm{P}_2$ and probability
distribution $\rho$, $\bm{P}^\rho_1 = \bm{P}_1$. -/
theorem partCondMatrixFst_tensorMatrix [Fintype X₁] [Fintype X₂] [Fintype Y₂]
    {ρ : X₁ × X₂ → ℝ} (hρ : IsProbDist ρ) (P₁ : Matrix X₁ Y₁ ℝ)
    {P₂ : Matrix X₂ Y₂ ℝ} (hP₂ : IsStochasticMatrix P₂) :
    partCondMatrixFst ρ (tensorMatrix P₁ P₂) = P₁ := by
  have hρ₂ := isProbDist_sndMarginal hρ
  ext x₁ y₁
  rw [partCondMatrixFst_apply]
  have hinner : ∀ x₂ : X₂,
      (∑ y₂ : Y₂, sndMarginal ρ x₂ * tensorMatrix P₁ P₂ (x₁, x₂) (y₁, y₂)) =
        sndMarginal ρ x₂ * P₁ x₁ y₁ := fun x₂ ↦ by
    simp_rw [tensorMatrix_apply, ← mul_assoc, ← Finset.mul_sum, hP₂.row_sum x₂, mul_one]
  simp_rw [hinner, ← Finset.sum_mul, hρ₂.sum_eq_one, one_mul]

/-- For $\bm{P} = \bm{P}_1 \otimes \bm{P}_2$ with row-stochastic $\bm{P}_1$ and probability
distribution $\rho$, $\bm{P}^\rho_2 = \bm{P}_2$. -/
theorem partCondMatrixSnd_tensorMatrix [Fintype X₁] [Fintype X₂] [Fintype Y₁]
    {ρ : X₁ × X₂ → ℝ} (hρ : IsProbDist ρ) {P₁ : Matrix X₁ Y₁ ℝ}
    (hP₁ : IsStochasticMatrix P₁) (P₂ : Matrix X₂ Y₂ ℝ) :
    partCondMatrixSnd ρ (tensorMatrix P₁ P₂) = P₂ := by
  have hρ₁ := isProbDist_fstMarginal hρ
  ext x₂ y₂
  rw [partCondMatrixSnd_apply]
  have hinner : ∀ x₁ : X₁,
      (∑ y₁ : Y₁, fstMarginal ρ x₁ * tensorMatrix P₁ P₂ (x₁, x₂) (y₁, y₂)) =
        fstMarginal ρ x₁ * P₂ x₂ y₂ := fun x₁ ↦ by
    have hmul : ∀ y₁ : Y₁,
        fstMarginal ρ x₁ * (P₁ x₁ y₁ * P₂ x₂ y₂) =
          (fstMarginal ρ x₁ * P₂ x₂ y₂) * P₁ x₁ y₁ := fun y₁ ↦ by ring
    simp_rw [tensorMatrix_apply, hmul, ← Finset.mul_sum, hP₁.row_sum x₁, mul_one]
  simp_rw [hinner, ← Finset.sum_mul, hρ₁.sum_eq_one, one_mul]

/-- When $\bm{P} = \bm{P}_1 \otimes \bm{P}_2$ is a tensor product of row-stochastic matrices,
$\bm{P}^\rho_{\mathcal{P}} = \bm{P}$. -/
theorem partitionedMatrix_tensorMatrix [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    {ρ : X₁ × X₂ → ℝ} (hρ : IsProbDist ρ) {P₁ : Matrix X₁ Y₁ ℝ} {P₂ : Matrix X₂ Y₂ ℝ}
    (hP₁ : IsStochasticMatrix P₁) (hP₂ : IsStochasticMatrix P₂) :
    partitionedMatrix ρ (tensorMatrix P₁ P₂) = tensorMatrix P₁ P₂ := by
  rw [partitionedMatrix_def, partCondMatrixFst_tensorMatrix hρ P₁ hP₂,
    partCondMatrixSnd_tensorMatrix hρ hP₁ P₂]

/-- When $\rho = \rho_1 \otimes \rho_2$ is a product input distribution,
`outputMarginal ρ (partitionedMatrix ρ P)` computes $(\rho \bm{P})_1 \otimes (\rho \bm{P})_2$,
i.e. $(\rho \bm{P}^\rho_{\mathcal{P}})(y_1, y_2) = (\rho \bm{P})_1(y_1) \cdot (\rho \bm{P})_2(y_2)$
(`5-IIT-FEP/5_IIT_FEP.tex:325`). The source's parenthetical `= ρ P` at `5_IIT_FEP.tex:325`
only holds when `P` is already factorized (`partitionedMatrix_tensorMatrix`), not for
coupled `P` (see `Papers/arxiv_2605_12536/README.md` `## Formalization Notes` and
`Papers/arxiv_2605_12536/Errata.lean`). -/
theorem outputMarginal_partitionedMatrix_prodDist [Fintype X₁] [Fintype X₂] [Fintype Y₁]
    [Fintype Y₂] {ρ₁ : X₁ → ℝ} {ρ₂ : X₂ → ℝ} (hρ₁ : IsProbDist ρ₁) (hρ₂ : IsProbDist ρ₂)
    (P : Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ) (y₁ : Y₁) (y₂ : Y₂) :
    outputMarginal (prodDist ρ₁ ρ₂) (partitionedMatrix (prodDist ρ₁ ρ₂) P) (y₁, y₂) =
      fstMarginal (outputMarginal (prodDist ρ₁ ρ₂) P) y₁ *
        sndMarginal (outputMarginal (prodDist ρ₁ ρ₂) P) y₂ := by
  rw [outputMarginal_apply, Fintype.sum_prod_type]
  simp_rw [prodDist_apply, partitionedMatrix_apply]
  have hfactor :
      (∑ x₁ : X₁, ∑ x₂ : X₂,
        (ρ₁ x₁ * ρ₂ x₂) *
          (partCondMatrixFst (prodDist ρ₁ ρ₂) P x₁ y₁ *
            partCondMatrixSnd (prodDist ρ₁ ρ₂) P x₂ y₂)) =
      (∑ x₁ : X₁, ρ₁ x₁ * partCondMatrixFst (prodDist ρ₁ ρ₂) P x₁ y₁) *
        (∑ x₂ : X₂, ρ₂ x₂ * partCondMatrixSnd (prodDist ρ₁ ρ₂) P x₂ y₂) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x₂ _ ↦ by ring
  rw [hfactor]
  have h1 : ∑ x₁ : X₁, ρ₁ x₁ * partCondMatrixFst (prodDist ρ₁ ρ₂) P x₁ y₁ =
      fstMarginal (outputMarginal (prodDist ρ₁ ρ₂) P) y₁ := by
    rw [fstMarginal_apply]
    simp_rw [partCondMatrixFst_apply, sndMarginal_prodDist hρ₁ ρ₂, outputMarginal_apply,
      Fintype.sum_prod_type, prodDist_apply, Finset.mul_sum]
    rw [eq_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun y₂' _ ↦ by ring
  have h2 : ∑ x₂ : X₂, ρ₂ x₂ * partCondMatrixSnd (prodDist ρ₁ ρ₂) P x₂ y₂ =
      sndMarginal (outputMarginal (prodDist ρ₁ ρ₂) P) y₂ := by
    rw [sndMarginal_apply]
    simp_rw [partCondMatrixSnd_apply, fstMarginal_prodDist ρ₁ hρ₂, outputMarginal_apply,
      Fintype.sum_prod_type, prodDist_apply, Finset.mul_sum]
    rw [Finset.sum_comm, eq_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x₂ _ ↦ Finset.sum_congr rfl fun y₁' _ ↦ by ring
  rw [h1, h2]

/-- **Row conditional entropy additivity for tensor-product transition matrices**:
$h(\bm{P}_1 \otimes \bm{P}_2)(x_1, x_2) = h(\bm{P}_1)(x_1) + h(\bm{P}_2)(x_2)$. -/
theorem rowCondEntropy_tensorMatrix [Fintype Y₁] [Fintype Y₂]
    {P₁ : Matrix X₁ Y₁ ℝ} {P₂ : Matrix X₂ Y₂ ℝ}
    (hP₁ : IsStochasticMatrix P₁) (hP₂ : IsStochasticMatrix P₂) (x₁ : X₁) (x₂ : X₂) :
    rowCondEntropy (tensorMatrix P₁ P₂) (x₁, x₂) =
      rowCondEntropy P₁ x₁ + rowCondEntropy P₂ x₂ := by
  rw [rowCondEntropy_def, rowCondEntropy_def, rowCondEntropy_def,
    finiteShannonEntropy_def, finiteShannonEntropy_def, finiteShannonEntropy_def,
    Fintype.sum_prod_type]
  have hinner : ∀ y₁ : Y₁,
      (∑ y₂ : Y₂, tensorMatrix P₁ P₂ (x₁, x₂) (y₁, y₂) *
        Real.log (tensorMatrix P₁ P₂ (x₁, x₂) (y₁, y₂))) =
      P₁ x₁ y₁ * Real.log (P₁ x₁ y₁) - P₁ x₁ y₁ * rowCondEntropy P₂ x₂ := fun y₁ ↦ by
    by_cases h1 : P₁ x₁ y₁ = 0
    · simp [tensorMatrix_apply, h1]
    · have hterm : ∀ y₂ : Y₂,
          P₁ x₁ y₁ * P₂ x₂ y₂ * Real.log (P₁ x₁ y₁ * P₂ x₂ y₂) =
            (P₁ x₁ y₁ * Real.log (P₁ x₁ y₁)) * P₂ x₂ y₂ +
              P₁ x₁ y₁ * (P₂ x₂ y₂ * Real.log (P₂ x₂ y₂)) := fun y₂ ↦ by
        by_cases h2 : P₂ x₂ y₂ = 0
        · simp [h2]
        · rw [Real.log_mul h1 h2]; ring
      simp_rw [tensorMatrix_apply, hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hP₂.row_sum x₂, mul_one, ← Finset.mul_sum,
        rowCondEntropy_def, finiteShannonEntropy_def]
      ring
  simp_rw [hinner]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hP₁.row_sum x₁, one_mul,
    rowCondEntropy_def, finiteShannonEntropy_def]
  ring

/-- **Row conditional entropy additivity for partitioned networks** (Section 5.1.4, line 332):
$h^\rho_{\mathcal{P}}(x_1, x_2) = h(\bm{P}^\rho_1)(x_1) + h(\bm{P}^\rho_2)(x_2)$. -/
theorem rowCondEntropy_partitionedMatrix [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    {ρ : X₁ × X₂ → ℝ} {P : Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) (x₁ : X₁) (x₂ : X₂) :
    rowCondEntropy (partitionedMatrix ρ P) (x₁, x₂) =
      rowCondEntropy (partCondMatrixFst ρ P) x₁ + rowCondEntropy (partCondMatrixSnd ρ P) x₂ :=
  rowCondEntropy_tensorMatrix
    (isStochasticMatrix_partCondMatrixFst hρ hP)
    (isStochasticMatrix_partCondMatrixSnd hρ hP) x₁ x₂

/-- **Conditional path entropy additivity for tensor-product transition matrices**:
$h(\rho, \bm{P}_1 \otimes \bm{P}_2) = h(\rho_1, \bm{P}_1) + h(\rho_2, \bm{P}_2)$. -/
theorem condPathEntropy_tensorMatrix [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (ρ : X₁ × X₂ → ℝ) {P₁ : Matrix X₁ Y₁ ℝ} {P₂ : Matrix X₂ Y₂ ℝ}
    (hP₁ : IsStochasticMatrix P₁) (hP₂ : IsStochasticMatrix P₂) :
    condPathEntropy ρ (tensorMatrix P₁ P₂) =
      condPathEntropy (fstMarginal ρ) P₁ + condPathEntropy (sndMarginal ρ) P₂ := by
  rw [condPathEntropy_def, condPathEntropy_def, condPathEntropy_def, Fintype.sum_prod_type]
  simp_rw [rowCondEntropy_tensorMatrix hP₁ hP₂, mul_add, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [← Finset.sum_mul, fstMarginal_apply]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    rw [← Finset.sum_mul, sndMarginal_apply]

/-- **Conditional path entropy additivity for partitioned networks** (Section 5.1.4, line 332):
$h^\rho_{\mathcal{P}}(\rho) = h(\rho_1, \bm{P}^\rho_1) + h(\rho_2, \bm{P}^\rho_2)$. -/
theorem condPathEntropy_partitionedMatrix [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    {ρ : X₁ × X₂ → ℝ} {P : Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) :
    condPathEntropy ρ (partitionedMatrix ρ P) =
      condPathEntropy (fstMarginal ρ) (partCondMatrixFst ρ P) +
        condPathEntropy (sndMarginal ρ) (partCondMatrixSnd ρ P) :=
  condPathEntropy_tensorMatrix ρ
    (isStochasticMatrix_partCondMatrixFst hρ hP)
    (isStochasticMatrix_partCondMatrixSnd hρ hP)

/-- **MaxCal partition constant multiplicativity for tensor-product transition matrices**:
$\kappa(\bm{P}_1 \otimes \bm{P}_2) = \kappa(\bm{P}_1) \cdot \kappa(\bm{P}_2)$. -/
theorem maxCalPartition_tensorMatrix [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    {P₁ : Matrix X₁ Y₁ ℝ} {P₂ : Matrix X₂ Y₂ ℝ}
    (hP₁ : IsStochasticMatrix P₁) (hP₂ : IsStochasticMatrix P₂) :
    maxCalPartition (tensorMatrix P₁ P₂) = maxCalPartition P₁ * maxCalPartition P₂ := by
  rw [maxCalPartition_def, maxCalPartition_def, maxCalPartition_def, Fintype.sum_prod_type]
  simp_rw [rowCondEntropy_tensorMatrix hP₁ hP₂, Real.exp_add, ← Finset.mul_sum, ← Finset.sum_mul]

/-- **MaxCal partition constant multiplicativity for partitioned networks**
(Section 5.1.4, line 332):
$\kappa(\bm{P}^\rho_{\mathcal{P}}) = \kappa(\bm{P}^\rho_1) \cdot \kappa(\bm{P}^\rho_2)$. -/
theorem maxCalPartition_partitionedMatrix [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    {ρ : X₁ × X₂ → ℝ} {P : Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) :
    maxCalPartition (partitionedMatrix ρ P) =
      maxCalPartition (partCondMatrixFst ρ P) * maxCalPartition (partCondMatrixSnd ρ P) :=
  maxCalPartition_tensorMatrix
    (isStochasticMatrix_partCondMatrixFst hρ hP)
    (isStochasticMatrix_partCondMatrixSnd hρ hP)

/-- **MaxCal input marginal tensorization for tensor-product transition matrices**:
$\mu(\bm{P}_1 \otimes \bm{P}_2)(x_1, x_2) = \mu(\bm{P}_1)(x_1) \cdot \mu(\bm{P}_2)(x_2)$. -/
theorem maxCalInputDist_tensorMatrix [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    {P₁ : Matrix X₁ Y₁ ℝ} {P₂ : Matrix X₂ Y₂ ℝ}
    (hP₁ : IsStochasticMatrix P₁) (hP₂ : IsStochasticMatrix P₂) (x₁ : X₁) (x₂ : X₂) :
    maxCalInputDist (tensorMatrix P₁ P₂) (x₁, x₂) =
      maxCalInputDist P₁ x₁ * maxCalInputDist P₂ x₂ := by
  rw [maxCalInputDist_apply, maxCalInputDist_apply, maxCalInputDist_apply,
    rowCondEntropy_tensorMatrix hP₁ hP₂, Real.exp_add, maxCalPartition_tensorMatrix hP₁ hP₂,
    div_mul_div_comm]

/-- **MaxCal input marginal tensorization for partitioned networks** (Section 5.1.4, line 332):
$\mu(\bm{P}^\rho_{\mathcal{P}})(x_1, x_2) =
\mu(\bm{P}^\rho_1)(x_1) \cdot \mu(\bm{P}^\rho_2)(x_2)$. -/
theorem maxCalInputDist_partitionedMatrix [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    {ρ : X₁ × X₂ → ℝ} {P : Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) (x₁ : X₁) (x₂ : X₂) :
    maxCalInputDist (partitionedMatrix ρ P) (x₁, x₂) =
      maxCalInputDist (partCondMatrixFst ρ P) x₁ * maxCalInputDist (partCondMatrixSnd ρ P) x₂ :=
  maxCalInputDist_tensorMatrix
    (isStochasticMatrix_partCondMatrixFst hρ hP)
    (isStochasticMatrix_partCondMatrixSnd hρ hP) x₁ x₂

/-- **Partitioned information**
$\psi^{\mathcal{P}}(\rho, \bm{P}) = \psi(\rho, \bm{P}^\rho_{\mathcal{P}})$. -/
def partitionedInfo [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (ρ : X₁ × X₂ → ℝ) (P : Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ) : ℝ :=
  stochasticInfo ρ (partitionedMatrix ρ P)

/-- Unfolding lemma for `partitionedInfo`. -/
lemma partitionedInfo_def [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (ρ : X₁ × X₂ → ℝ) (P : Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ) :
    partitionedInfo ρ P = stochasticInfo ρ (partitionedMatrix ρ P) := by rfl

/-- **Integration across a partition**
$\phi^{\mathcal{P}}(\rho, \bm{P}) = \psi(\rho, \bm{P}) - \psi^{\mathcal{P}}(\rho, \bm{P})$
(**Definition 5.4**). -/
def partitionIntegration [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (ρ : X₁ × X₂ → ℝ) (P : Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ) : ℝ :=
  stochasticInfo ρ P - partitionedInfo ρ P

/-- Unfolding lemma for `partitionIntegration`. -/
lemma partitionIntegration_def [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    (ρ : X₁ × X₂ → ℝ) (P : Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ) :
    partitionIntegration ρ P = stochasticInfo ρ P - partitionedInfo ρ P := by rfl

/-- **Input-entropy-independent formula for integration**:
$$\phi^{\mathcal{P}}(\rho, \bm{P}) =
\log \frac{\kappa(\bm{P})}{\kappa(\bm{P}^\rho_{\mathcal{P}})} - h(\rho, \bm{P}) +
h(\rho, \bm{P}^\rho_{\mathcal{P}}).$$ -/
theorem partitionIntegration_eq_log_div_sub_condPathEntropy
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂] [Nonempty X₁] [Nonempty X₂]
    {ρ : X₁ × X₂ → ℝ} {P : Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) :
    partitionIntegration ρ P =
      Real.log (maxCalPartition P / maxCalPartition (partitionedMatrix ρ P)) -
        condPathEntropy ρ P + condPathEntropy ρ (partitionedMatrix ρ P) := by
  have hP_part := isStochasticMatrix_partitionedMatrix hρ hP
  rw [partitionIntegration_def, partitionedInfo_def, stochasticInfo_eq_log_sub hρ.nonneg hP,
    stochasticInfo_eq_log_sub hρ.nonneg hP_part,
    Real.log_div (maxCalPartition_pos P).ne' (maxCalPartition_pos (partitionedMatrix ρ P)).ne']
  ring

/-- **KL divergence difference formula for integration**:
$$\phi^{\mathcal{P}}(\rho, \bm{P}) =
\mathcal{D}(\rho \parallel \mu_{\bm{P}}) -
\mathcal{D}(\rho \parallel \mu_{\bm{P}^\rho_{\mathcal{P}}}).$$ -/
theorem partitionIntegration_eq_discreteKLDiv_sub
    [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂] [Nonempty X₁] [Nonempty X₂]
    {ρ : X₁ × X₂ → ℝ} {P : Matrix (X₁ × X₂) (Y₁ × Y₂) ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) :
    partitionIntegration ρ P =
      discreteKLDiv ρ (maxCalInputDist P) -
        discreteKLDiv ρ (maxCalInputDist (partitionedMatrix ρ P)) := by
  have hP_part := isStochasticMatrix_partitionedMatrix hρ hP
  rw [partitionIntegration_def, partitionedInfo_def, stochasticInfo_eq_discreteKLDiv hρ hP,
    stochasticInfo_eq_discreteKLDiv hρ hP_part]

/-- Integration across a bipartition vanishes identically for any tensor-product transition matrix
$\bm{P} = \bm{P}_1 \otimes \bm{P}_2$: $\phi^{\mathcal{P}}(\rho, \bm{P}_1 \otimes \bm{P}_2) = 0$. -/
theorem partitionIntegration_tensorMatrix [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    {ρ : X₁ × X₂ → ℝ} (hρ : IsProbDist ρ) {P₁ : Matrix X₁ Y₁ ℝ} {P₂ : Matrix X₂ Y₂ ℝ}
    (hP₁ : IsStochasticMatrix P₁) (hP₂ : IsStochasticMatrix P₂) :
    partitionIntegration ρ (tensorMatrix P₁ P₂) = 0 := by
  rw [partitionIntegration_def, partitionedInfo_def, partitionedMatrix_tensorMatrix hρ hP₁ hP₂,
    sub_self]

end PartitionedNetworks

/-! ### 2. Multi-Node Bipartitions on `FullSpace Ω` and Minimal Integration -/

section MultiNodeIntegration

variable {ι : Type*} {Ω : ι → Type*}

/-- Canonical equivalence splitting a multi-node state space `FullSpace Ω` across a subset
`A : Finset ι` and its complement `Finset.univ \ A`. -/
def nodePartitionEquiv [Fintype ι] [DecidableEq ι] (A : Finset ι) :
    FullSpace Ω ≃ SubsystemSpace Ω A × SubsystemSpace Ω (Finset.univ \ A) :=
  (fullSpaceEquivUniv (Ω := Ω)).trans (subsystemSplitEquiv (Finset.subset_univ A))

/-- Transported partitioned transition matrix `nodePartitionedMatrix ρ P Y V` on `FullSpace Ω`
corresponding to cutting cross-dependencies across independent input/output node bipartitions
$\mathcal{P} = \{ \bm{Y}^t, \bm{V}^{t+1} \} \sqcup \{ (\iota \setminus \bm{Y})^t,
(\iota \setminus \bm{V})^{t+1} \}$ (**Definition 5.3**). -/
def nodePartitionedMatrix [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    (ρ : FullSpace Ω → ℝ) (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (Y V : Finset ι) :
    Matrix (FullSpace Ω) (FullSpace Ω) ℝ :=
  fun x y ↦
    let eIn := nodePartitionEquiv (Ω := Ω) Y
    let eOut := nodePartitionEquiv (Ω := Ω) V
    partitionedMatrix (fun p ↦ ρ (eIn.symm p))
      (fun p q ↦ P (eIn.symm p) (eOut.symm q)) (eIn x) (eOut y)

private lemma isProbDist_reindexed_nodePartition [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    {ρ : FullSpace Ω → ℝ} (hρ : IsProbDist ρ) (Y : Finset ι) :
    IsProbDist (fun p ↦ ρ ((nodePartitionEquiv (Ω := Ω) Y).symm p)) := by
  rw [isProbDist_iff]
  refine ⟨fun p ↦ hρ.nonneg _, ?_⟩
  rw [Equiv.sum_comp (nodePartitionEquiv (Ω := Ω) Y).symm ρ]
  exact hρ.sum_eq_one

private lemma isStochasticMatrix_reindexed_nodePartition [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (Ω i)] {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ}
    (hP : IsStochasticMatrix P) (Y V : Finset ι) :
    IsStochasticMatrix
      (fun p q ↦ P ((nodePartitionEquiv (Ω := Ω) Y).symm p)
        ((nodePartitionEquiv (Ω := Ω) V).symm q) :
        Matrix (SubsystemSpace Ω Y × SubsystemSpace Ω (Finset.univ \ Y))
          (SubsystemSpace Ω V × SubsystemSpace Ω (Finset.univ \ V)) ℝ) := by
  let M : Matrix (SubsystemSpace Ω Y × SubsystemSpace Ω (Finset.univ \ Y))
      (SubsystemSpace Ω V × SubsystemSpace Ω (Finset.univ \ V)) ℝ :=
    fun p q ↦ P ((nodePartitionEquiv (Ω := Ω) Y).symm p) ((nodePartitionEquiv (Ω := Ω) V).symm q)
  change IsStochasticMatrix M
  rw [isStochasticMatrix_iff]
  refine ⟨fun p q ↦ hP.nonneg _ _, fun p ↦ ?_⟩
  rw [Equiv.sum_comp (nodePartitionEquiv (Ω := Ω) V).symm (fun y ↦ P _ y)]
  exact hP.row_sum _

/-- Whenever $\rho$ is a probability distribution and $\bm{P}$ is row-stochastic on `FullSpace Ω`,
the node-partitioned transition matrix `nodePartitionedMatrix ρ P Y V` is row-stochastic. -/
theorem isStochasticMatrix_nodePartitionedMatrix [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    {ρ : FullSpace Ω → ℝ} {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) (Y V : Finset ι) :
    IsStochasticMatrix (nodePartitionedMatrix ρ P Y V) := by
  let eIn := nodePartitionEquiv (Ω := Ω) Y
  let eOut := nodePartitionEquiv (Ω := Ω) V
  have hp := isStochasticMatrix_partitionedMatrix
    (isProbDist_reindexed_nodePartition hρ Y)
    (isStochasticMatrix_reindexed_nodePartition hP Y V)
  rw [isStochasticMatrix_iff]
  refine ⟨fun x y ↦ hp.nonneg (eIn x) (eOut y), fun x ↦ ?_⟩
  change ∑ y : FullSpace Ω,
      partitionedMatrix (fun p ↦ ρ (eIn.symm p))
        (fun p q ↦ P (eIn.symm p) (eOut.symm q)) (eIn x) (eOut y) = 1
  rw [Equiv.sum_comp eOut]
  exact hp.row_sum (eIn x)

/-- Partitioned information $\psi^{\mathcal{P}}(\rho, \bm{P})$ for an independent input/output
bipartition $(Y, V)$ of `FullSpace Ω`. -/
def nodePartitionedInfo [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    (ρ : FullSpace Ω → ℝ) (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (Y V : Finset ι) : ℝ :=
  stochasticInfo ρ (nodePartitionedMatrix ρ P Y V)

/-- Integration $\phi^{\mathcal{P}}(\rho, \bm{P}) = \psi(\rho, \bm{P}) -
\psi^{\mathcal{P}}(\rho, \bm{P})$ across an independent input/output bipartition $(Y, V)$
(`5_IIT_FEP.tex:336-353`). -/
def nodePartitionIntegration [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    (ρ : FullSpace Ω → ℝ) (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (Y V : Finset ι) : ℝ :=
  stochasticInfo ρ P - nodePartitionedInfo ρ P Y V

/-- KL divergence difference formula for `nodePartitionIntegration`:
$\phi^{Y, V}(\rho, \bm{P}) = \mathcal{D}(\rho \parallel \mu_{\bm{P}}) -
\mathcal{D}(\rho \parallel \mu_{\bm{P}^\rho_{Y, V}})$. -/
theorem nodePartitionIntegration_eq_discreteKLDiv_sub [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    {ρ : FullSpace Ω → ℝ} {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) (Y V : Finset ι) :
    nodePartitionIntegration ρ P Y V =
      discreteKLDiv ρ (maxCalInputDist P) -
        discreteKLDiv ρ (maxCalInputDist (nodePartitionedMatrix ρ P Y V)) := by
  have hP_part := isStochasticMatrix_nodePartitionedMatrix hρ hP Y V
  rw [nodePartitionIntegration, nodePartitionedInfo, stochasticInfo_eq_discreteKLDiv hρ hP,
    stochasticInfo_eq_discreteKLDiv hρ hP_part]

/-- Conditional entropy and partition-constant formula for `nodePartitionIntegration`. -/
theorem nodePartitionIntegration_eq_log_div_sub_condPathEntropy [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    {ρ : FullSpace Ω → ℝ} {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ}
    (hρ : IsProbDist ρ) (hP : IsStochasticMatrix P) (Y V : Finset ι) :
    nodePartitionIntegration ρ P Y V =
      Real.log (maxCalPartition P / maxCalPartition (nodePartitionedMatrix ρ P Y V)) -
        condPathEntropy ρ P + condPathEntropy ρ (nodePartitionedMatrix ρ P Y V) := by
  have hP_part := isStochasticMatrix_nodePartitionedMatrix hρ hP Y V
  rw [nodePartitionIntegration, nodePartitionedInfo, stochasticInfo_eq_log_sub hρ.nonneg hP,
    stochasticInfo_eq_log_sub hρ.nonneg hP_part,
    Real.log_div (maxCalPartition_pos P).ne' (maxCalPartition_pos _).ne']
  ring

/-- **Minimal integration across all nontrivial input/output node bipartitions**
(`\label{integration}`, `5_IIT_FEP.tex:371-376`):
$$\phi(\rho, \bm{P}) =
\min_{(Y, V) \in \mathrm{bipartitions}(\iota) \times \mathrm{bipartitions}(\iota)}
\phi^{Y, V}(\rho, \bm{P}).$$ -/
def minIntegration [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    (hcard : 2 ≤ Fintype.card ι) (ρ : FullSpace Ω → ℝ)
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) : ℝ :=
  let bp := bipartitions (Finset.univ : Finset ι)
  (bp ×ˢ bp).inf'
    (Finset.Nonempty.product
      (bipartitions_nonempty_iff.mpr (by simpa using hcard))
      (bipartitions_nonempty_iff.mpr (by simpa using hcard)))
    (fun p ↦ nodePartitionIntegration ρ P p.1 p.2)

/-- Minimal integration is bounded above by the integration across every nontrivial
input/output bipartition pair $(Y, V) \in \mathrm{bipartitions}(\iota)^2$. -/
theorem minIntegration_le_of_mem [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    (hcard : 2 ≤ Fintype.card ι) (ρ : FullSpace Ω → ℝ)
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ)
    {Y V : Finset ι} (hY : Y ∈ bipartitions (Finset.univ : Finset ι))
    (hV : V ∈ bipartitions (Finset.univ : Finset ι)) :
    minIntegration hcard ρ P ≤ nodePartitionIntegration ρ P Y V := by
  let f : Finset ι × Finset ι → ℝ := fun p ↦ nodePartitionIntegration ρ P p.1 p.2
  have hle : (bipartitions (Finset.univ : Finset ι) ×ˢ bipartitions (Finset.univ : Finset ι)).inf'
      ⟨(Y, V), Finset.mem_product.mpr ⟨hY, hV⟩⟩ f ≤ f (Y, V) :=
    Finset.inf'_le (b := (Y, V)) f (Finset.mem_product.mpr ⟨hY, hV⟩)
  exact hle

/-- Minimal integration is attained at some nontrivial input/output bipartition pair
$(Y, V) \in \mathrm{bipartitions}(\iota)^2$. -/
theorem exists_mem_eq_minIntegration [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    (hcard : 2 ≤ Fintype.card ι) (ρ : FullSpace Ω → ℝ)
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) :
    ∃ Y ∈ bipartitions (Finset.univ : Finset ι),
      ∃ V ∈ bipartitions (Finset.univ : Finset ι),
        nodePartitionIntegration ρ P Y V = minIntegration hcard ρ P := by
  let bp := bipartitions (Finset.univ : Finset ι)
  have hne : (bp ×ˢ bp).Nonempty := Finset.Nonempty.product
    (bipartitions_nonempty_iff.mpr (by rw [Finset.card_univ]; exact hcard))
    (bipartitions_nonempty_iff.mpr (by rw [Finset.card_univ]; exact hcard))
  obtain ⟨⟨Y, V⟩, hmem, heq⟩ :=
    Finset.exists_mem_eq_inf' hne (fun p ↦ nodePartitionIntegration ρ P p.1 p.2)
  rcases Finset.mem_product.mp hmem with ⟨hY, hV⟩
  exact ⟨Y, hY, V, hV, heq.symm⟩

/-- **Sign generality of `partitionIntegration` (`5_IIT_FEP.tex:329`)**:
on a genuine deterministic 2-bit transition matrix on `Bool × Bool` with uniform MaxCal input
distribution $\rho = \mu_{\bm{P}}$, the full network has zero MaxCal deviation while the
partitioned network has strictly positive MaxCal deviation, giving
$\phi^{\mathcal{P}}(\mu_{\bm{P}}, \bm{P}) < 0$ (confirming that integration can be positive, zero,
or negative depending on whether the partitioned model incurs more or less MaxCal deviation). -/
theorem exists_partitionIntegration_neg :
    ∃ (ρ : Bool × Bool → ℝ) (P : Matrix (Bool × Bool) (Bool × Bool) ℝ),
      IsProbDist ρ ∧ IsStochasticMatrix P ∧ partitionIntegration ρ P < 0 := by
  let next : Bool × Bool → Bool × Bool := fun x ↦
    match x with
    | (false, false) => (false, false)
    | (false, true) => (true, false)
    | (true, false) => (false, false)
    | (true, true) => (true, true)
  let P : Matrix (Bool × Bool) (Bool × Bool) ℝ := fun x y ↦ if y = next x then 1 else 0
  have hP_det : IsDeterministicMatrix P := by
    rw [isDeterministicMatrix_def, isStochasticMatrix_iff]
    refine ⟨⟨fun x y ↦ by dsimp [P]; split_ifs <;> norm_num, fun x ↦ by simp [P]⟩,
      fun x ↦ ⟨next x, by simp [P]⟩⟩
  let ρ : Bool × Bool → ℝ := maxCalInputDist P
  have hρ : IsProbDist ρ := isProbDist_maxCalInputDist P
  have hρ_unif : ∀ x : Bool × Bool, ρ x = (1 : ℝ) / 4 := fun x ↦ by
    simp only [ρ, maxCalInputDist_apply, rowCondEntropy_eq_zero_of_isDeterministicMatrix hP_det,
      Real.exp_zero, maxCalPartition_def, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool]
    norm_num
  have hpsi0 : stochasticInfo ρ P = 0 := by
    rw [stochasticInfo_eq_zero_iff hρ hP_det.1]
  have hP_part := isStochasticMatrix_partitionedMatrix hρ hP_det.1
  have hfst : fstMarginal ρ = fun _ : Bool ↦ (1 : ℝ) / 2 := by
    ext x₁; rw [fstMarginal_apply, Fintype.sum_bool, hρ_unif, hρ_unif]; norm_num
  have hsnd : sndMarginal ρ = fun _ : Bool ↦ (1 : ℝ) / 2 := by
    ext x₂; rw [sndMarginal_apply, Fintype.sum_bool, hρ_unif, hρ_unif]; norm_num
  have hp2_false : partCondMatrixSnd ρ P false = Pi.single false (1 : ℝ) := by
    ext y₂
    rw [partCondMatrixSnd_apply, hfst]
    cases y₂
    · simp [P, next]; norm_num
    · simp [P, next]
  have hp2_true : partCondMatrixSnd ρ P true = fun _ : Bool ↦ (1 : ℝ) / 2 := by
    ext y₂
    rw [partCondMatrixSnd_apply, hfst]
    cases y₂ <;> simp [P, next]
  have hrow0 : rowCondEntropy (partCondMatrixSnd ρ P) false = 0 := by
    rw [rowCondEntropy_def, hp2_false, finiteShannonEntropy_pi_single]
  have hrow1 : rowCondEntropy (partCondMatrixSnd ρ P) true = Real.log 2 := by
    rw [rowCondEntropy_def, hp2_true, finiteShannonEntropy_def, Fintype.sum_bool]
    have hinv : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    rw [hinv]
    ring
  have hne : ρ ≠ maxCalInputDist (partitionedMatrix ρ P) := by
    intro heq
    have hff := congrFun heq (false, false)
    have hft := congrFun heq (false, true)
    rw [maxCalInputDist_partitionedMatrix hρ hP_det.1] at hff hft
    rw [hρ_unif (false, false)] at hff
    rw [hρ_unif (false, true)] at hft
    have hm1pos : 0 < maxCalInputDist (partCondMatrixFst ρ P) false :=
      maxCalInputDist_pos _ _
    have hm2_eq : maxCalInputDist (partCondMatrixSnd ρ P) false =
        maxCalInputDist (partCondMatrixSnd ρ P) true :=
      mul_left_cancel₀ hm1pos.ne' (hff.symm.trans hft)
    rw [maxCalInputDist_apply, maxCalInputDist_apply, div_eq_div_iff
      (maxCalPartition_pos _).ne' (maxCalPartition_pos _).ne'] at hm2_eq
    have hexp : Real.exp (rowCondEntropy (partCondMatrixSnd ρ P) false) =
        Real.exp (rowCondEntropy (partCondMatrixSnd ρ P) true) :=
      mul_right_cancel₀ (maxCalPartition_pos _).ne' hm2_eq
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hrow_eq := Real.exp_injective hexp
    rw [hrow0, hrow1] at hrow_eq
    linarith
  have hpsi_part_pos : 0 < partitionedInfo ρ P := by
    rw [partitionedInfo_def]
    have hnn := stochasticInfo_nonneg hρ hP_part
    have hne0 : stochasticInfo ρ (partitionedMatrix ρ P) ≠ 0 := by
      rwa [ne_eq, stochasticInfo_eq_zero_iff hρ hP_part]
    exact lt_of_le_of_ne hnn (Ne.symm hne0)
  refine ⟨ρ, P, hρ, hP_det.1, ?_⟩
  rw [partitionIntegration_def, hpsi0, zero_sub]
  linarith

/-- **Asymmetric bipartition witness (`5_IIT_FEP.tex:310-322, 369-376`)**:
on a 2-bit network over `Fin 2 → Bool` where output bit `0` copies input bit `1` and output bit `1`
depends on input bit `0` (`false ↦ (1/2, 1/2)`, `true ↦ (1, 0)`), with uniform input distribution
$\rho$, the asymmetric bipartition `(Y = {1}, V = {0})` gives zero integration (`= 0`) whereas both
symmetric bipartitions `A = {0}` and `A = {1}` give strictly positive integration
`(1 / 2) * Real.log (9 / 8) > 0`; thus `minIntegration = 0 < (1 / 2) * Real.log (9 / 8)`. -/
theorem exists_asymmetric_minIntegration_lt_symmetric :
    let Ω : Fin 2 → Type := fun _ ↦ Bool
    ∃ (ρ : FullSpace Ω → ℝ) (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ),
      IsProbDist ρ ∧ IsStochasticMatrix P ∧
        nodePartitionIntegration ρ P {1} {0} = 0 ∧
        (∀ A ∈ bipartitions (Finset.univ : Finset (Fin 2)),
          nodePartitionIntegration ρ P A A = (1 / 2 : ℝ) * Real.log (9 / 8)) ∧
        minIntegration (Ω := Ω) (by decide) ρ P = 0 ∧
        0 < (1 / 2 : ℝ) * Real.log (9 / 8) := by
  let Ω : Fin 2 → Type := fun _ ↦ Bool
  let P_fn : Bool → Bool → Bool → Bool → ℝ := fun x0 x1 y0 y1 ↦
    (if y0 = x1 then (1 : ℝ) else 0) * (if x0 then (if y1 then 1 else 0) else (1 : ℝ) / 2)
  let ρ : FullSpace Ω → ℝ := fun _ ↦ (1 : ℝ) / 4
  let P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ := fun x y ↦ P_fn (x 0) (x 1) (y 0) (y 1)
  let e2 : FullSpace Ω ≃ Bool × Bool :=
    { toFun := fun f ↦ (f 0, f 1)
      invFun := fun p i ↦ match i with | 0 => p.1 | 1 => p.2
      left_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hρ : IsProbDist ρ := by
    rw [isProbDist_iff]
    refine ⟨fun _ ↦ by norm_num [ρ], ?_⟩
    rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    norm_num [ρ]
  have hP : IsStochasticMatrix P := by
    rw [isStochasticMatrix_iff]
    refine ⟨fun x y ↦ mul_nonneg (by split_ifs <;> norm_num)
      (by cases hx : (x : Fin 2 → Bool) 0 <;> [norm_num; split_ifs <;> norm_num]), fun x ↦ ?_⟩
    rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
    have hterm : ∀ b0 b1 : Bool,
        P x (e2.symm (b0, b1)) = P_fn (x 0) (x 1) b0 b1 := fun _ _ ↦ rfl
    simp_rw [hterm, Fintype.sum_bool, P_fn]
    cases (x : Fin 2 → Bool) 0 <;> cases (x : Fin 2 → Bool) 1 <;> norm_num
  let eSub : ∀ {k : Fin 2} {S : Finset (Fin 2)}, (∀ i, i ∈ S ↔ i = k) →
      SubsystemSpace Ω S ≃ Bool := fun {k S} hS ↦
    { toFun := fun u ↦ u ⟨k, (hS k).mpr rfl⟩
      invFun := fun (b : Bool) (_ : ↥S) ↦ b
      left_inv := fun u ↦ by
        refine SubsystemSpace.ext (Ω := Ω) (S := S) fun x ↦ ?_
        obtain ⟨i, hi⟩ := x
        obtain rfl : i = k := (hS i).mp hi
        rfl
      right_inv := fun _ ↦ rfl }
  have h0_s : ∀ i : Fin 2, i ∈ ({0} : Finset (Fin 2)) ↔ i = 0 := by simp
  have h1_s : ∀ i : Fin 2, i ∈ ({1} : Finset (Fin 2)) ↔ i = 1 := by simp
  have hc0_s : ∀ i : Fin 2, i ∈ (Finset.univ \ ({0} : Finset (Fin 2))) ↔ i = 1 := by
    intro i; fin_cases i <;> decide
  have hc1_s : ∀ i : Fin 2, i ∈ (Finset.univ \ ({1} : Finset (Fin 2))) ↔ i = 0 := by
    intro i; fin_cases i <;> decide
  have heSub_symm : ∀ {k : Fin 2} {S : Finset (Fin 2)} (hS : ∀ i, i ∈ S ↔ i = k)
      (b : Bool) (j : ↥S), (eSub hS).symm b j = b := fun _ _ _ ↦ rfl
  have h_part10 : nodePartitionedMatrix ρ P {1} {0} = P := by
    ext x y
    let eIn := nodePartitionEquiv (Ω := Ω) {1}
    let eOut := nodePartitionEquiv (Ω := Ω) {0}
    let ex₂ := eSub hc1_s
    let ey₂ := eSub hc0_s
    let ex₁ := eSub h1_s
    let ey₁ := eSub h0_s
    have hsnd : ∀ u₂ : SubsystemSpace Ω (Finset.univ \ {1}),
        sndMarginal (fun p ↦ ρ (eIn.symm p)) u₂ = 1 / 2 := fun u₂ ↦ by
      rw [sndMarginal_apply, ← Equiv.sum_comp ex₁.symm, Fintype.sum_bool]; norm_num [ρ]
    have hfst : ∀ u₁ : SubsystemSpace Ω {1},
        fstMarginal (fun p ↦ ρ (eIn.symm p)) u₁ = 1 / 2 := fun u₁ ↦ by
      rw [fstMarginal_apply, ← Equiv.sum_comp ex₂.symm, Fintype.sum_bool]; norm_num [ρ]
    have hP_eval : ∀ (u₁ : SubsystemSpace Ω {1}) (u₂ : SubsystemSpace Ω (Finset.univ \ {1}))
        (v₁ : SubsystemSpace Ω {0}) (v₂ : SubsystemSpace Ω (Finset.univ \ {0})),
        P (eIn.symm (u₁, u₂)) (eOut.symm (v₁, v₂)) =
          P_fn (u₂ ⟨0, by decide⟩) (u₁ ⟨1, by simp⟩) (v₁ ⟨0, by simp⟩) (v₂ ⟨1, by decide⟩) :=
      fun _ _ _ _ ↦ rfl
    have hf : partCondMatrixFst (fun p ↦ ρ (eIn.symm p))
        (Matrix.of fun p q ↦ P (eIn.symm p) (eOut.symm q)) (eIn x).1 (eOut y).1 =
        if (y : Fin 2 → Bool) 0 = x 1 then 1 else 0 := by
      rw [partCondMatrixFst_apply]
      simp_rw [hsnd, Matrix.of_apply, hP_eval]
      rw [← Equiv.sum_comp ex₂.symm]
      simp_rw [← Equiv.sum_comp ey₂.symm, Fintype.sum_bool]
      change (1 / 2 * P_fn true (x 1) (y 0) true + 1 / 2 * P_fn true (x 1) (y 0) false) +
          (1 / 2 * P_fn false (x 1) (y 0) true + 1 / 2 * P_fn false (x 1) (y 0) false) = _
      cases (x : Fin 2 → Bool) 1 <;> cases (y : Fin 2 → Bool) 0 <;> norm_num [P_fn]
    have hs : partCondMatrixSnd (fun p ↦ ρ (eIn.symm p))
        (Matrix.of fun p q ↦ P (eIn.symm p) (eOut.symm q)) (eIn x).2 (eOut y).2 =
        if (x : Fin 2 → Bool) 0 then (if (y : Fin 2 → Bool) 1 then 1 else 0) else 1 / 2 := by
      rw [partCondMatrixSnd_apply]
      simp_rw [hfst, Matrix.of_apply, hP_eval]
      rw [← Equiv.sum_comp ex₁.symm]
      simp_rw [← Equiv.sum_comp ey₁.symm, Fintype.sum_bool]
      change (1 / 2 * P_fn (x 0) true true (y 1) + 1 / 2 * P_fn (x 0) true false (y 1)) +
          (1 / 2 * P_fn (x 0) false true (y 1) + 1 / 2 * P_fn (x 0) false false (y 1)) = _
      cases (x : Fin 2 → Bool) 0 <;> cases (y : Fin 2 → Bool) 1 <;> norm_num [P_fn]
    change partCondMatrixFst (fun p ↦ ρ (eIn.symm p))
        (Matrix.of fun p q ↦ P (eIn.symm p) (eOut.symm q)) (eIn x).1 (eOut y).1 *
      partCondMatrixSnd (fun p ↦ ρ (eIn.symm p))
        (Matrix.of fun p q ↦ P (eIn.symm p) (eOut.symm q)) (eIn x).2 (eOut y).2 =
      P_fn (x 0) (x 1) (y 0) (y 1)
    rw [hf, hs]
  have h_part01 : nodePartitionedMatrix ρ P {0} {1} = P := by
    ext x y
    let eIn := nodePartitionEquiv (Ω := Ω) {0}
    let eOut := nodePartitionEquiv (Ω := Ω) {1}
    let ex₂ := eSub hc0_s
    let ey₂ := eSub hc1_s
    let ex₁ := eSub h0_s
    let ey₁ := eSub h1_s
    have hsnd : ∀ u₂ : SubsystemSpace Ω (Finset.univ \ {0}),
        sndMarginal (fun p ↦ ρ (eIn.symm p)) u₂ = 1 / 2 := fun u₂ ↦ by
      rw [sndMarginal_apply, ← Equiv.sum_comp ex₁.symm, Fintype.sum_bool]; norm_num [ρ]
    have hfst : ∀ u₁ : SubsystemSpace Ω {0},
        fstMarginal (fun p ↦ ρ (eIn.symm p)) u₁ = 1 / 2 := fun u₁ ↦ by
      rw [fstMarginal_apply, ← Equiv.sum_comp ex₂.symm, Fintype.sum_bool]; norm_num [ρ]
    have hP_eval : ∀ (u₁ : SubsystemSpace Ω {0}) (u₂ : SubsystemSpace Ω (Finset.univ \ {0}))
        (v₁ : SubsystemSpace Ω {1}) (v₂ : SubsystemSpace Ω (Finset.univ \ {1})),
        P (eIn.symm (u₁, u₂)) (eOut.symm (v₁, v₂)) =
          P_fn (u₁ ⟨0, by simp⟩) (u₂ ⟨1, by decide⟩) (v₂ ⟨0, by decide⟩) (v₁ ⟨1, by simp⟩) :=
      fun _ _ _ _ ↦ rfl
    have hf : partCondMatrixFst (fun p ↦ ρ (eIn.symm p))
        (Matrix.of fun p q ↦ P (eIn.symm p) (eOut.symm q)) (eIn x).1 (eOut y).1 =
        if (x : Fin 2 → Bool) 0 then (if (y : Fin 2 → Bool) 1 then 1 else 0) else 1 / 2 := by
      rw [partCondMatrixFst_apply]
      simp_rw [hsnd, Matrix.of_apply, hP_eval]
      rw [← Equiv.sum_comp ex₂.symm]
      simp_rw [← Equiv.sum_comp ey₂.symm, Fintype.sum_bool]
      change (1 / 2 * P_fn (x 0) true true (y 1) + 1 / 2 * P_fn (x 0) true false (y 1)) +
          (1 / 2 * P_fn (x 0) false true (y 1) + 1 / 2 * P_fn (x 0) false false (y 1)) = _
      cases (x : Fin 2 → Bool) 0 <;> cases (y : Fin 2 → Bool) 1 <;> norm_num [P_fn]
    have hs : partCondMatrixSnd (fun p ↦ ρ (eIn.symm p))
        (Matrix.of fun p q ↦ P (eIn.symm p) (eOut.symm q)) (eIn x).2 (eOut y).2 =
        if (y : Fin 2 → Bool) 0 = x 1 then 1 else 0 := by
      rw [partCondMatrixSnd_apply]
      simp_rw [hfst, Matrix.of_apply, hP_eval]
      rw [← Equiv.sum_comp ex₁.symm]
      simp_rw [← Equiv.sum_comp ey₁.symm, Fintype.sum_bool]
      change (1 / 2 * P_fn true (x 1) (y 0) true + 1 / 2 * P_fn true (x 1) (y 0) false) +
          (1 / 2 * P_fn false (x 1) (y 0) true + 1 / 2 * P_fn false (x 1) (y 0) false) = _
      cases (x : Fin 2 → Bool) 1 <;> cases (y : Fin 2 → Bool) 0 <;> norm_num [P_fn]
    change partCondMatrixFst (fun p ↦ ρ (eIn.symm p))
        (Matrix.of fun p q ↦ P (eIn.symm p) (eOut.symm q)) (eIn x).1 (eOut y).1 *
      partCondMatrixSnd (fun p ↦ ρ (eIn.symm p))
        (Matrix.of fun p q ↦ P (eIn.symm p) (eOut.symm q)) (eIn x).2 (eOut y).2 =
      P_fn (x 0) (x 1) (y 0) (y 1)
    rw [hf, hs, mul_comm]
  have hQ00 : ∀ x y : FullSpace Ω,
      nodePartitionedMatrix ρ P {0} {0} x y =
        (1 / 2 : ℝ) * (if (y : Fin 2 → Bool) 1 then (3 : ℝ) / 4 else 1 / 4) := by
    intro x y
    let eIn := nodePartitionEquiv (Ω := Ω) {0}
    let eOut := nodePartitionEquiv (Ω := Ω) {0}
    let ex₂ := eSub hc0_s
    let ey₂ := eSub hc0_s
    let ex₁ := eSub h0_s
    let ey₁ := eSub h0_s
    have hsnd : ∀ u₂ : SubsystemSpace Ω (Finset.univ \ {0}),
        sndMarginal (fun p ↦ ρ (eIn.symm p)) u₂ = 1 / 2 := fun u₂ ↦ by
      rw [sndMarginal_apply, ← Equiv.sum_comp ex₁.symm, Fintype.sum_bool]; norm_num [ρ]
    have hfst : ∀ u₁ : SubsystemSpace Ω {0},
        fstMarginal (fun p ↦ ρ (eIn.symm p)) u₁ = 1 / 2 := fun u₁ ↦ by
      rw [fstMarginal_apply, ← Equiv.sum_comp ex₂.symm, Fintype.sum_bool]; norm_num [ρ]
    have hP_eval : ∀ (u₁ : SubsystemSpace Ω {0}) (u₂ : SubsystemSpace Ω (Finset.univ \ {0}))
        (v₁ : SubsystemSpace Ω {0}) (v₂ : SubsystemSpace Ω (Finset.univ \ {0})),
        P (eIn.symm (u₁, u₂)) (eOut.symm (v₁, v₂)) =
          P_fn (u₁ ⟨0, by simp⟩) (u₂ ⟨1, by decide⟩) (v₁ ⟨0, by simp⟩) (v₂ ⟨1, by decide⟩) :=
      fun _ _ _ _ ↦ rfl
    have hf : partCondMatrixFst (fun p ↦ ρ (eIn.symm p))
        (Matrix.of fun p q ↦ P (eIn.symm p) (eOut.symm q)) (eIn x).1 (eOut y).1 = 1 / 2 := by
      rw [partCondMatrixFst_apply]
      simp_rw [hsnd, Matrix.of_apply, hP_eval]
      rw [← Equiv.sum_comp ex₂.symm]
      simp_rw [← Equiv.sum_comp ey₂.symm, Fintype.sum_bool]
      change (1 / 2 * P_fn (x 0) true (y 0) true + 1 / 2 * P_fn (x 0) true (y 0) false) +
          (1 / 2 * P_fn (x 0) false (y 0) true + 1 / 2 * P_fn (x 0) false (y 0) false) = 1 / 2
      cases (x : Fin 2 → Bool) 0 <;> cases (y : Fin 2 → Bool) 0 <;> norm_num [P_fn]
    have hs : partCondMatrixSnd (fun p ↦ ρ (eIn.symm p))
        (Matrix.of fun p q ↦ P (eIn.symm p) (eOut.symm q)) (eIn x).2 (eOut y).2 =
        if (y : Fin 2 → Bool) 1 then (3 : ℝ) / 4 else 1 / 4 := by
      rw [partCondMatrixSnd_apply]
      simp_rw [hfst, Matrix.of_apply, hP_eval]
      rw [← Equiv.sum_comp ex₁.symm]
      simp_rw [← Equiv.sum_comp ey₁.symm, Fintype.sum_bool]
      change (1 / 2 * P_fn true (x 1) true (y 1) + 1 / 2 * P_fn true (x 1) false (y 1)) +
          (1 / 2 * P_fn false (x 1) true (y 1) + 1 / 2 * P_fn false (x 1) false (y 1)) = _
      cases (x : Fin 2 → Bool) 1 <;> cases (y : Fin 2 → Bool) 1 <;> norm_num [P_fn]
    change partCondMatrixFst (fun p ↦ ρ (eIn.symm p))
        (Matrix.of fun p q ↦ P (eIn.symm p) (eOut.symm q)) (eIn x).1 (eOut y).1 *
      partCondMatrixSnd (fun p ↦ ρ (eIn.symm p))
        (Matrix.of fun p q ↦ P (eIn.symm p) (eOut.symm q)) (eIn x).2 (eOut y).2 = _
    rw [hf, hs]
  have hQ11 : nodePartitionedMatrix ρ P {1} {1} = nodePartitionedMatrix ρ P {0} {0} := by
    ext x y
    let eIn := nodePartitionEquiv (Ω := Ω) {1}
    let eOut := nodePartitionEquiv (Ω := Ω) {1}
    let ex₂ := eSub hc1_s
    let ey₂ := eSub hc1_s
    let ex₁ := eSub h1_s
    let ey₁ := eSub h1_s
    have hsnd : ∀ u₂ : SubsystemSpace Ω (Finset.univ \ {1}),
        sndMarginal (fun p ↦ ρ (eIn.symm p)) u₂ = 1 / 2 := fun u₂ ↦ by
      rw [sndMarginal_apply, ← Equiv.sum_comp ex₁.symm, Fintype.sum_bool]; norm_num [ρ]
    have hfst : ∀ u₁ : SubsystemSpace Ω {1},
        fstMarginal (fun p ↦ ρ (eIn.symm p)) u₁ = 1 / 2 := fun u₁ ↦ by
      rw [fstMarginal_apply, ← Equiv.sum_comp ex₂.symm, Fintype.sum_bool]; norm_num [ρ]
    have hP_eval : ∀ (u₁ : SubsystemSpace Ω {1}) (u₂ : SubsystemSpace Ω (Finset.univ \ {1}))
        (v₁ : SubsystemSpace Ω {1}) (v₂ : SubsystemSpace Ω (Finset.univ \ {1})),
        P (eIn.symm (u₁, u₂)) (eOut.symm (v₁, v₂)) =
          P_fn (u₂ ⟨0, by decide⟩) (u₁ ⟨1, by simp⟩) (v₂ ⟨0, by decide⟩) (v₁ ⟨1, by simp⟩) :=
      fun _ _ _ _ ↦ rfl
    have hf : partCondMatrixFst (fun p ↦ ρ (eIn.symm p))
        (Matrix.of fun p q ↦ P (eIn.symm p) (eOut.symm q)) (eIn x).1 (eOut y).1 =
        if (y : Fin 2 → Bool) 1 then (3 : ℝ) / 4 else 1 / 4 := by
      rw [partCondMatrixFst_apply]
      simp_rw [hsnd, Matrix.of_apply, hP_eval]
      rw [← Equiv.sum_comp ex₂.symm]
      simp_rw [← Equiv.sum_comp ey₂.symm, Fintype.sum_bool]
      change (1 / 2 * P_fn true (x 1) true (y 1) + 1 / 2 * P_fn true (x 1) false (y 1)) +
          (1 / 2 * P_fn false (x 1) true (y 1) + 1 / 2 * P_fn false (x 1) false (y 1)) = _
      cases (x : Fin 2 → Bool) 1 <;> cases (y : Fin 2 → Bool) 1 <;> norm_num [P_fn]
    have hs : partCondMatrixSnd (fun p ↦ ρ (eIn.symm p))
        (Matrix.of fun p q ↦ P (eIn.symm p) (eOut.symm q)) (eIn x).2 (eOut y).2 = 1 / 2 := by
      rw [partCondMatrixSnd_apply]
      simp_rw [hfst, Matrix.of_apply, hP_eval]
      rw [← Equiv.sum_comp ex₁.symm]
      simp_rw [← Equiv.sum_comp ey₁.symm, Fintype.sum_bool]
      change (1 / 2 * P_fn (x 0) true (y 0) true + 1 / 2 * P_fn (x 0) true (y 0) false) +
          (1 / 2 * P_fn (x 0) false (y 0) true + 1 / 2 * P_fn (x 0) false (y 0) false) = 1 / 2
      cases (x : Fin 2 → Bool) 0 <;> cases (y : Fin 2 → Bool) 0 <;> norm_num [P_fn]
    rw [hQ00 x y]
    change partCondMatrixFst (fun p ↦ ρ (eIn.symm p))
        (Matrix.of fun p q ↦ P (eIn.symm p) (eOut.symm q)) (eIn x).1 (eOut y).1 *
      partCondMatrixSnd (fun p ↦ ρ (eIn.symm p))
        (Matrix.of fun p q ↦ P (eIn.symm p) (eOut.symm q)) (eIn x).2 (eOut y).2 = _
    rw [hf, hs, mul_comm]
  have hQ00_const_info : nodePartitionedInfo ρ P {0} {0} = 0 := by
    let Q : Matrix (FullSpace Ω) (FullSpace Ω) ℝ := nodePartitionedMatrix ρ P {0} {0}
    have hQ : IsStochasticMatrix Q := isStochasticMatrix_nodePartitionedMatrix hρ hP {0} {0}
    have hconst : ∀ x₁ x₂ : FullSpace Ω, rowCondEntropy Q x₁ = rowCondEntropy Q x₂ := fun x₁ x₂ ↦ by
      simp_rw [rowCondEntropy_def, finiteShannonEntropy_def]
      congr 1; congr 1; ext y; simp only [Q, hQ00 x₁ y, hQ00 x₂ y]
    have hmu : maxCalInputDist Q = ρ := by
      ext x
      rw [maxCalInputDist_apply, maxCalPartition_def]
      simp_rw [hconst _ x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hexp : Real.exp (rowCondEntropy Q x) ≠ 0 := (Real.exp_pos _).ne'
      have hcard4 : (Fintype.card (FullSpace Ω) : ℝ) = 4 := by
        rw [Fintype.card_congr e2, Fintype.card_prod, Fintype.card_bool]
        norm_num
      rw [hcard4, div_mul_cancel_right₀ hexp]
      dsimp [ρ]; norm_num
    rw [nodePartitionedInfo, stochasticInfo_eq_discreteKLDiv hρ hQ, hmu, discreteKLDiv_self]
  have hpsi_val : stochasticInfo ρ P = (1 / 2 : ℝ) * Real.log (9 / 8) := by
    rw [stochasticInfo_eq_log_sub hρ.nonneg hP]
    have hrow : ∀ x : FullSpace Ω, rowCondEntropy P x = if x 0 then 0 else Real.log 2 := fun x ↦ by
      rw [rowCondEntropy_def, finiteShannonEntropy_def, ← Equiv.sum_comp e2.symm,
        Fintype.sum_prod_type]
      have hPe : ∀ b0 b1 : Bool, P x (e2.symm (b0, b1)) = P_fn (x 0) (x 1) b0 b1 := fun _ _ ↦ rfl
      simp_rw [hPe, Fintype.sum_bool]
      cases (x : Fin 2 → Bool) 0 <;> cases (x : Fin 2 → Bool) 1 <;>
        simp [P_fn] <;> ring
    have hκ : maxCalPartition P = 6 := by
      rw [maxCalPartition_def, ← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
      have hpt : ∀ b0 b1 : Bool,
          Real.exp (rowCondEntropy P (e2.symm (b0, b1))) = if b0 then 1 else 2 := fun b0 b1 ↦ by
        rw [hrow]; change Real.exp (if b0 then 0 else Real.log 2) = _
        cases b0 <;> simp [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      simp_rw [hpt, Fintype.sum_bool]
      norm_num
    have hH : finiteShannonEntropy ρ = 2 * Real.log 2 := by
      rw [finiteShannonEntropy_def, ← Equiv.sum_comp e2.symm]
      have hpt : ∀ p : Bool × Bool, ρ (e2.symm p) * Real.log (ρ (e2.symm p)) =
          (1 / 4 : ℝ) * Real.log (1 / 4) := fun _ ↦ rfl
      simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool]
      have h4 : Real.log ((1 : ℝ) / 4) = -(2 * Real.log 2) := by
        rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [h4]
      ring
    have hh : condPathEntropy ρ P = (1 / 2 : ℝ) * Real.log 2 := by
      rw [condPathEntropy_def, ← Equiv.sum_comp e2.symm]
      have hpt : ∀ p : Bool × Bool, ρ (e2.symm p) * rowCondEntropy P (e2.symm p) =
          (1 / 4 : ℝ) * (if p.1 then 0 else Real.log 2) := fun p ↦ by
        rw [hrow]; rfl
      rw [Fintype.sum_prod_type]
      simp_rw [hpt, Fintype.sum_bool]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      ring
    rw [hκ, hH, hh]
    have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have h98 : Real.log (9 / 8) = 2 * Real.log 3 - 3 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num),
        show (9 : ℝ) = 3 ^ 2 by norm_num, show (8 : ℝ) = 2 ^ 3 by norm_num,
        Real.log_pow, Real.log_pow]
      norm_num
    rw [h6, h98]; ring
  have h10 : nodePartitionIntegration ρ P {1} {0} = 0 := by
    rw [nodePartitionIntegration, nodePartitionedInfo, h_part10, sub_self]
  have h01 : nodePartitionIntegration ρ P {0} {1} = 0 := by
    rw [nodePartitionIntegration, nodePartitionedInfo, h_part01, sub_self]
  have h00 : nodePartitionIntegration ρ P {0} {0} = (1 / 2 : ℝ) * Real.log (9 / 8) := by
    rw [nodePartitionIntegration, hQ00_const_info, sub_zero, hpsi_val]
  have h11 : nodePartitionIntegration ρ P {1} {1} = (1 / 2 : ℝ) * Real.log (9 / 8) := by
    rw [nodePartitionIntegration, nodePartitionedInfo, hQ11, ← nodePartitionedInfo,
      ← nodePartitionIntegration, h00]
  have hmem_bp : ∀ A : Finset (Fin 2),
      A ∈ bipartitions (Finset.univ : Finset (Fin 2)) ↔ A = {0} ∨ A = {1} := by
    decide
  have hsym : ∀ A ∈ bipartitions (Finset.univ : Finset (Fin 2)),
      nodePartitionIntegration ρ P A A = (1 / 2 : ℝ) * Real.log (9 / 8) := fun A hA ↦ by
    rcases (hmem_bp A).mp hA with rfl | rfl
    · exact h00
    · exact h11
  have hpos98 : 0 < (1 / 2 : ℝ) * Real.log (9 / 8) :=
    mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hmin0 : minIntegration (Ω := Ω) (by decide) ρ P = 0 := by
    apply le_antisymm
    · exact (minIntegration_le_of_mem (Ω := Ω) (by decide) ρ P
        ((hmem_bp {1}).mpr (Or.inr rfl)) ((hmem_bp {0}).mpr (Or.inl rfl))).trans_eq h10
    · rw [minIntegration, Finset.le_inf'_iff]
      rintro ⟨Y, V⟩ hYV
      rcases Finset.mem_product.mp hYV with ⟨hY, hV⟩
      rcases (hmem_bp Y).mp hY with rfl | rfl <;>
        rcases (hmem_bp V).mp hV with rfl | rfl
      · linarith [h00]
      · exact h01.ge
      · exact h10.ge
      · linarith [h11]
  exact ⟨ρ, P, hρ, hP, h10, hsym, hmin0, hpos98⟩

end MultiNodeIntegration

end Papers.arxiv_2605_12536

end
