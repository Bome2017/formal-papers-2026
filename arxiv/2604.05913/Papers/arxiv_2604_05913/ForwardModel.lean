module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joonas Lahtinen and Alexandra Koulouri,
   "Overview of Bayesian Solvers in EEG Distributed Source Models: Prior Selection, Algorithmic
   Implementation, and Depth Bias Reduction", arXiv:2604.05913 (v1),
   https://arxiv.org/abs/2604.05913v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Laplace.Basic

/-!
# Bayesian EEG Distributed Source Forward Model, Standard Priors, and Hierarchical Foundations

This module formalizes Section 2 (plus the Kronecker/sub-lead-field notation of Section 3) of
Joonas Lahtinen and Alexandra Koulouri, *Overview of Bayesian Solvers in EEG Distributed Source
Models: Prior Selection, Algorithmic Implementation, and Depth Bias Reduction* (`arXiv:2604.05913`,
v1).

## Main declarations

- **Block-dipole distributed source carriers**:
  `dipoleFlatEquiv`, `dipoleBlock`,
  `dipoleBlockL1`, `dipoleL2Sq`,
  `dipoleL1`, `leadFieldBlock`,
  `frobNormSq`, `blockDiagMatrix`.
- **EEG forward model, likelihood, posterior, and MAP**:
  `eegForward`, `eegForward_map_withDensity`,
  `noiseMisfitSq`, `eegGaussianLikelihood`,
  `eegPosteriorDensity`, `eegMapObjective`,
  `isMaxOn_eegPosteriorDensity_iff_isMinOn_eegMapObjective`.
- **Regularized least squares, MNE, and MCE**:
  `posDef_normalPrecision`, `posDef_dataCovariance`,
  `regularizedLS_pushThrough`, `regularizedLS_optimality`,
  `isoGaussianPriorPDF`, `mneObjective`,
  `mneEstimate`, `isMaxOn_eegPosteriorDensity_isoGaussian_iff`,
  `productLaplacePriorPDF`, `mceObjective`,
  `exists_isMinOn_mceObjective`, `mceUnscaledObjective`,
  `mceUnscaled_fin_one_discrepancy_witness`.
- **Hierarchical Bayesian IAS and EM foundations**:
  `ias_coordinate_descent_monotone`,
  `ias_coordinate_ascent_monotone`,
  `condPosteriorGamma_eq`, `emQFunction`,
  `emQFunction_sub_le_logJoint_sub`,
  `logJoint_le_of_emQFunction_le`.

## Source correspondence

- `\label{eq:forwardModel}`: linear EEG observation model `eegForward`.
- `\label{eq:MAP}`: MAP equivalence `isMaxOn_eegPosteriorDensity_iff_isMinOn_eegMapObjective`.
- Section 2.1: isotropic Gaussian prior, MNE dual/primal equivalence, Laplace prior, and MCE.
- Section 2.2: IAS monotonicity and EM minorization-maximization.
- Section 3 Kronecker/sub-lead-field notation: `blockDiagMatrix_eq_kronecker`, `leadFieldBlock`,
  and `trace_leadField_mul_blockDiagMatrix_mul_transpose`.

## Formalization Notes

- In Section 2.1 (`arXiv:2604.05913` v1, line 179), the MCE objective drops the factor `1 / 2` on
  the Gaussian data-misfit term while keeping the unscaled penalty `γ * ‖x‖₁` (instead of
  `2 * γ * ‖x‖₁`). We formalize the exact MAP objective `mceObjective` and exhibit a concrete
  nondegenerate one-dimensional witness (`mceUnscaled_fin_one_discrepancy_witness`) where the
  unscaled display has unique minimizer `5 / 8` while the exact MAP estimate is `1 / 4`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2604_05913

open MeasureTheory ProbabilityTheory Real
open scoped Matrix RealInnerProductSpace

section BlockDipoleCarriers

/-- Canonical flattening equivalence `Fin n × Fin d ≃ Fin (n * d)` for `n` dipoles with `d`
orientation degrees of freedom. -/
def dipoleFlatEquiv (n d : ℕ) : Fin n × Fin d ≃ Fin (n * d) := finProdFinEquiv

theorem dipoleFlatEquiv_def (n d : ℕ) : dipoleFlatEquiv n d = finProdFinEquiv := rfl

@[simp, grind =]
theorem dipoleFlatEquiv_apply (n d : ℕ) (p : Fin n × Fin d) :
    (dipoleFlatEquiv n d p : ℕ) = (p.2 : ℕ) + d * (p.1 : ℕ) := rfl

@[simp, grind =]
theorem dipoleFlatEquiv_symm_apply (n d : ℕ) (j : Fin (n * d)) :
    (dipoleFlatEquiv n d).symm j = (j.divNat, j.modNat) := rfl

/-- Extract the `k`-th `d`-dimensional dipole block `x_k ∈ ℝ^d` from a distributed source vector
`x : Fin n × Fin d → ℝ`. -/
def dipoleBlock {n d : ℕ} (x : Fin n × Fin d → ℝ) (k : Fin n) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ x (k, i))

theorem dipoleBlock_def {n d : ℕ} (x : Fin n × Fin d → ℝ) (k : Fin n) :
    dipoleBlock x k = WithLp.toLp 2 (fun i : Fin d ↦ x (k, i)) := rfl

@[simp, grind =]
theorem dipoleBlock_apply {n d : ℕ} (x : Fin n × Fin d → ℝ) (k : Fin n) (i : Fin d) :
    dipoleBlock x k i = x (k, i) := rfl

@[simp, grind =]
theorem dipoleBlock_zero {n d : ℕ} (k : Fin n) :
    dipoleBlock (0 : Fin n × Fin d → ℝ) k = 0 := by ext i; rfl

@[simp, grind =]
theorem dipoleBlock_add {n d : ℕ} (x y : Fin n × Fin d → ℝ) (k : Fin n) :
    dipoleBlock (x + y) k = dipoleBlock x k + dipoleBlock y k := by ext i; rfl

@[simp, grind =]
theorem dipoleBlock_sub {n d : ℕ} (x y : Fin n × Fin d → ℝ) (k : Fin n) :
    dipoleBlock (x - y) k = dipoleBlock x k - dipoleBlock y k := by ext i; rfl

@[simp, grind =]
theorem dipoleBlock_smul {n d : ℕ} (c : ℝ) (x : Fin n × Fin d → ℝ) (k : Fin n) :
    dipoleBlock (c • x) k = c • dipoleBlock x k := by ext i; rfl

/-- Squared Euclidean norm of the `k`-th dipole block `‖x_k‖₂²`. -/
theorem norm_dipoleBlock_sq {n d : ℕ} (x : Fin n × Fin d → ℝ) (k : Fin n) :
    ‖dipoleBlock x k‖ ^ 2 = ∑ i : Fin d, (x (k, i)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; rfl

/-- Block `ℓ₁` norm `‖x_k‖₁ = ∑ i, |x (k, i)|` of the `k`-th dipole block. -/
def dipoleBlockL1 {n d : ℕ} (x : Fin n × Fin d → ℝ) (k : Fin n) : ℝ := ∑ i : Fin d, |x (k, i)|

theorem dipoleBlockL1_def {n d : ℕ} (x : Fin n × Fin d → ℝ) (k : Fin n) :
    dipoleBlockL1 x k = ∑ i : Fin d, |x (k, i)| := rfl

@[simp]
theorem dipoleBlockL1_zero {n d : ℕ} (k : Fin n) :
    dipoleBlockL1 (0 : Fin n × Fin d → ℝ) k = 0 := by simp [dipoleBlockL1]

theorem dipoleBlockL1_nonneg {n d : ℕ} (x : Fin n × Fin d → ℝ) (k : Fin n) :
    0 ≤ dipoleBlockL1 x k := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem dipoleBlockL1_eq_zero_iff {n d : ℕ} (x : Fin n × Fin d → ℝ) (k : Fin n) :
    dipoleBlockL1 x k = 0 ↔ dipoleBlock x k = 0 := by
  rw [dipoleBlockL1, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  simp only [Finset.mem_univ, abs_eq_zero, forall_true_left]
  exact ⟨fun h ↦ by ext i; exact h i,
    fun h i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h⟩

theorem dipoleBlockL1_add_le {n d : ℕ} (x y : Fin n × Fin d → ℝ) (k : Fin n) :
    dipoleBlockL1 (x + y) k ≤ dipoleBlockL1 x k + dipoleBlockL1 y k := by
  simp only [dipoleBlockL1, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le _ _

@[simp]
theorem dipoleBlockL1_smul {n d : ℕ} (c : ℝ) (x : Fin n × Fin d → ℝ) (k : Fin n) :
    dipoleBlockL1 (c • x) k = |c| * dipoleBlockL1 x k := by
  simp only [dipoleBlockL1, Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]

/-- For scalar dipoles (`d = 1`), the block `ℓ₁` norm coincides with the Euclidean norm. -/
theorem dipoleBlockL1_fin_one {n : ℕ} (x : Fin n × Fin 1 → ℝ) (k : Fin n) :
    dipoleBlockL1 x k = ‖dipoleBlock x k‖ := by
  rw [dipoleBlockL1, Fin.sum_univ_one]
  have hsq : ‖dipoleBlock x k‖ ^ 2 = (x (k, 0)) ^ 2 := by rw [norm_dipoleBlock_sq, Fin.sum_univ_one]
  rw [← Real.sqrt_sq (abs_nonneg (x (k, 0))), sq_abs, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Total squared Euclidean norm `‖x‖₂² = ∑ p, (x p)²` of a distributed source vector. -/
def dipoleL2Sq {n d : ℕ} (x : Fin n × Fin d → ℝ) : ℝ := ∑ p : Fin n × Fin d, (x p) ^ 2

theorem dipoleL2Sq_def {n d : ℕ} (x : Fin n × Fin d → ℝ) :
    dipoleL2Sq x = ∑ p : Fin n × Fin d, (x p) ^ 2 := rfl

theorem dipoleL2Sq_nonneg {n d : ℕ} (x : Fin n × Fin d → ℝ) : 0 ≤ dipoleL2Sq x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Block decomposition `‖x‖₂² = ∑ k, ‖x_k‖₂²`. -/
theorem dipoleL2Sq_eq_sum_norm_sq {n d : ℕ} (x : Fin n × Fin d → ℝ) :
    dipoleL2Sq x = ∑ k : Fin n, ‖dipoleBlock x k‖ ^ 2 := by
  rw [dipoleL2Sq, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k _ ↦ (norm_dipoleBlock_sq x k).symm

/-- Dot-product presentation `‖x‖₂² = x ⬝ᵥ x`. -/
theorem dipoleL2Sq_eq_dotProduct {n d : ℕ} (x : Fin n × Fin d → ℝ) :
    dipoleL2Sq x = x ⬝ᵥ x := by simp only [dipoleL2Sq, dotProduct, sq]

@[simp]
theorem dipoleL2Sq_zero {n d : ℕ} : dipoleL2Sq (0 : Fin n × Fin d → ℝ) = 0 := by simp [dipoleL2Sq]

theorem dipoleL2Sq_eq_zero_iff {n d : ℕ} (x : Fin n × Fin d → ℝ) : dipoleL2Sq x = 0 ↔ x = 0 := by
  rw [dipoleL2Sq, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, sq_eq_zero_iff, forall_true_left, funext_iff, Pi.zero_apply]

/-- Total `ℓ₁` norm `‖x‖₁ = ∑ p, |x p|` of a distributed source vector. -/
def dipoleL1 {n d : ℕ} (x : Fin n × Fin d → ℝ) : ℝ := ∑ p : Fin n × Fin d, |x p|

theorem dipoleL1_def {n d : ℕ} (x : Fin n × Fin d → ℝ) :
    dipoleL1 x = ∑ p : Fin n × Fin d, |x p| := rfl

theorem dipoleL1_nonneg {n d : ℕ} (x : Fin n × Fin d → ℝ) : 0 ≤ dipoleL1 x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Block decomposition `‖x‖₁ = ∑ k, ‖x_k‖₁`. -/
theorem dipoleL1_eq_sum_blockL1 {n d : ℕ} (x : Fin n × Fin d → ℝ) :
    dipoleL1 x = ∑ k : Fin n, dipoleBlockL1 x k := by rw [dipoleL1, Fintype.sum_prod_type]; rfl

/-- Convexity of the total `ℓ₁` norm `dipoleL1` on `ℝ^{n × d}`. -/
theorem convexOn_dipoleL1 (n d : ℕ) : ConvexOn ℝ Set.univ (@dipoleL1 n d) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [dipoleL1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  calc |a * x p + b * y p| ≤ |a * x p| + |b * y p| := abs_add_le _ _
    _ = a * |x p| + b * |y p| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- Sub-lead-field matrix `L_k ∈ ℝ^{m × d}` corresponding to the `k`-th dipole location. -/
def leadFieldBlock {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (k : Fin n) :
    Matrix (Fin m) (Fin d) ℝ := Matrix.of fun r i ↦ L r (k, i)

theorem leadFieldBlock_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (k : Fin n) :
    leadFieldBlock L k = Matrix.of fun r i ↦ L r (k, i) := rfl

@[simp, grind =]
theorem leadFieldBlock_apply {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (k : Fin n) (r : Fin m) (i : Fin d) : leadFieldBlock L k r i = L r (k, i) := rfl

/-- Block decomposition `(L *ᵥ x) r = ∑ k, (leadFieldBlock L k *ᵥ (fun i ↦ x (k, i))) r`. -/
theorem mulVec_leadField_eq_sum {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (x : Fin n × Fin d → ℝ) (r : Fin m) :
    (L *ᵥ x) r = ∑ k : Fin n, (leadFieldBlock L k *ᵥ fun i ↦ x (k, i)) r := by
  simp only [Matrix.mulVec, dotProduct, leadFieldBlock_apply, Fintype.sum_prod_type]

/-- Squared Frobenius norm `‖A‖_F² = ∑ r, ∑ c, (A r c)²` of a real matrix. -/
def frobNormSq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) : ℝ :=
  ∑ r : ι, ∑ c : κ, (A r c) ^ 2

theorem frobNormSq_def {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    frobNormSq A = ∑ r : ι, ∑ c : κ, (A r c) ^ 2 := rfl

theorem frobNormSq_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    0 ≤ frobNormSq A := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem frobNormSq_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    frobNormSq A = 0 ↔ A = 0 := by
  rw [frobNormSq]
  have hnonneg : ∀ r ∈ (Finset.univ : Finset ι), 0 ≤ ∑ c : κ, (A r c) ^ 2 :=
    fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  simp only [Finset.mem_univ, forall_true_left]
  refine ⟨fun h ↦ ?_, fun h r ↦ by simp [h]⟩
  ext r c
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    fun _ _ ↦ sq_nonneg _).mp (h r) c (Finset.mem_univ c))

theorem frobNormSq_pos_iff {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    0 < frobNormSq A ↔ A ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (frobNormSq_nonneg A), ne_comm,
    (frobNormSq_eq_zero_iff A).ne]

/-- Trace characterization `‖A‖_F² = trace(A Aᵀ)`. -/
theorem frobNormSq_eq_trace_mul_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : frobNormSq A = (A * Aᵀ).trace := by
  simp only [frobNormSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    sq]

/-- Trace characterization `‖A‖_F² = trace(Aᵀ A)`. -/
theorem frobNormSq_eq_trace_transpose_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : frobNormSq A = (Aᵀ * A).trace := by
  rw [frobNormSq_eq_trace_mul_transpose, Matrix.trace_mul_comm]

/-- Decomposition of the lead-field squared Frobenius norm over dipole blocks `L_k`. -/
theorem frobNormSq_leadField_eq_sum {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ) :
    frobNormSq L = ∑ k : Fin n, frobNormSq (leadFieldBlock L k) := by
  simp only [frobNormSq, leadFieldBlock_apply]
  have hinner : ∀ r : Fin m,
      (∑ c : Fin n × Fin d, (L r c) ^ 2) = ∑ k : Fin n, ∑ i : Fin d, (L r (k, i)) ^ 2 :=
    fun r ↦ Fintype.sum_prod_type _
  simp_rw [hinner]; exact Finset.sum_comm

/-- Block-diagonal matrix `diag(θ_1, ..., θ_n) ⊗ I_d` on `Fin n × Fin d`. -/
def blockDiagMatrix {n : ℕ} (d : ℕ) (θ : Fin n → ℝ) :
    Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  Matrix.diagonal (fun p : Fin n × Fin d ↦ θ p.1)

theorem blockDiagMatrix_def {n : ℕ} (d : ℕ) (θ : Fin n → ℝ) :
    blockDiagMatrix d θ = Matrix.diagonal (fun p : Fin n × Fin d ↦ θ p.1) := rfl

@[simp, grind =]
theorem blockDiagMatrix_apply {n : ℕ} (d : ℕ) (θ : Fin n → ℝ) (p q : Fin n × Fin d) :
    blockDiagMatrix d θ p q = if p = q then θ p.1 else 0 := Matrix.diagonal_apply _ p q

/-- Kronecker-product characterization `blockDiagMatrix d θ = diag(θ) ⊗ I_d`. -/
theorem blockDiagMatrix_eq_kronecker {n : ℕ} (d : ℕ) (θ : Fin n → ℝ) :
    blockDiagMatrix d θ =
      Matrix.kroneckerMap (· * ·) (Matrix.diagonal θ) (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext p q
  simp only [blockDiagMatrix_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply,
    Matrix.one_apply]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2
  · have hpq : p = q := Prod.ext h1 h2; simp [hpq]
  · have hpq : p ≠ q := fun h ↦ h2 (congrArg Prod.snd h); simp [hpq, h2]
  · have hpq : p ≠ q := fun h ↦ h1 (congrArg Prod.fst h); simp [hpq, h1]
  · have hpq : p ≠ q := fun h ↦ h1 (congrArg Prod.fst h); simp [hpq, h1]

/-- Positive definiteness of `blockDiagMatrix d θ` when every block weight is positive. -/
theorem posDef_blockDiagMatrix {n d : ℕ} {θ : Fin n → ℝ} (hθ : ∀ k, 0 < θ k) :
    (blockDiagMatrix d θ).PosDef := by
  rw [blockDiagMatrix, Matrix.posDef_diagonal_iff]; exact fun p ↦ hθ p.1

theorem posDef_blockDiagMatrix_iff {n d : ℕ} (hd : 0 < d) (θ : Fin n → ℝ) :
    (blockDiagMatrix d θ).PosDef ↔ ∀ k, 0 < θ k := by
  rw [blockDiagMatrix, Matrix.posDef_diagonal_iff]
  exact ⟨fun h k ↦ h (k, ⟨0, hd⟩), fun h p ↦ h p.1⟩

theorem blockDiagMatrix_inv {n d : ℕ} {θ : Fin n → ℝ} (hθ : ∀ k, θ k ≠ 0) :
    (blockDiagMatrix d θ)⁻¹ = blockDiagMatrix d (fun k ↦ (θ k)⁻¹) := by
  apply Matrix.inv_eq_right_inv; ext p q
  simp only [blockDiagMatrix, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · exact mul_inv_cancel₀ (hθ p.1)
  · rfl

/-- Quadratic form of `blockDiagMatrix d w` decomposes over dipole blocks:
`xᵀ (diag(w) ⊗ I_d) x = ∑ k, w_k ‖x_k‖₂²`. -/
theorem dotProduct_blockDiagMatrix_mulVec {n d : ℕ} (w : Fin n → ℝ) (x : Fin n × Fin d → ℝ) :
    x ⬝ᵥ (blockDiagMatrix d w *ᵥ x) = ∑ k : Fin n, w k * ‖dipoleBlock x k‖ ^ 2 := by
  simp only [dotProduct, blockDiagMatrix, Matrix.mulVec_diagonal]; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [norm_dipoleBlock_sq, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Trace identity `trace(L (diag(θ) ⊗ I_d) Lᵀ) = ∑ k, θ_k ‖L_k‖_F²`. -/
theorem trace_leadField_mul_blockDiagMatrix_mul_transpose {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (θ : Fin n → ℝ) :
    (L * blockDiagMatrix d θ * Lᵀ).trace =
      ∑ k : Fin n, θ k * frobNormSq (leadFieldBlock L k) := by
  simp only [blockDiagMatrix, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, frobNormSq, leadFieldBlock_apply]
  have hrow : ∀ r : Fin m, (∑ p : Fin n × Fin d, L r p * θ p.1 * L r p) =
      ∑ k : Fin n, θ k * ∑ i : Fin d, (L r (k, i)) ^ 2 := fun r ↦ by
    rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hrow]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum, Finset.sum_comm]

end BlockDipoleCarriers

section ForwardModelAndMAP

/-- Linear EEG forward observation model `\label{eq:forwardModel}`: `y = L x + ξ`. -/
def eegForward {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (x : Fin n × Fin d → ℝ) (ξ : Fin m → ℝ) : Fin m → ℝ := L *ᵥ x + ξ

theorem eegForward_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (x : Fin n × Fin d → ℝ) (ξ : Fin m → ℝ) : eegForward L x ξ = L *ᵥ x + ξ := rfl

@[simp, grind =]
theorem eegForward_apply {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (x : Fin n × Fin d → ℝ) (ξ : Fin m → ℝ) (r : Fin m) :
    eegForward L x ξ r = (L *ᵥ x) r + ξ r := rfl

/-- Pushing forward a noise distribution `pNoise` on `ℝ^m` along `ξ ↦ L x + ξ` produces
Lebesgue measure weighted by the translated density `y ↦ pNoise (y - L x)`. -/
theorem eegForward_map_withDensity {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (x : Fin n × Fin d → ℝ) (pNoise : (Fin m → ℝ) → ENNReal) :
    (volume.withDensity pNoise).map (eegForward L x) =
      volume.withDensity (fun y ↦ pNoise (y - L *ᵥ x)) := by
  have hfun : eegForward L x = fun ξ ↦ ξ + L *ᵥ x := funext fun ξ ↦ add_comm _ _
  rw [hfun, Measure.map_add_right_withDensity]

/-- Translation invariance of the total integral of an integrable noise density under
`y ↦ y - L x`. -/
theorem integral_noise_sub_mulVec {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (x : Fin n × Fin d → ℝ) (pNoise : (Fin m → ℝ) → ℝ) :
    ∫ y : Fin m → ℝ, pNoise (y - L *ᵥ x) = ∫ ξ : Fin m → ℝ, pNoise ξ :=
  integral_sub_right_eq_self pNoise (L *ᵥ x)

/-- Weighted Mahalanobis squared misfit `rᵀ Γ_ξ⁻¹ r` with respect to noise covariance `Γ_ξ`. -/
def noiseMisfitSq {m : ℕ} (Γξ : Matrix (Fin m) (Fin m) ℝ) (r : Fin m → ℝ) : ℝ := r ⬝ᵥ (Γξ⁻¹ *ᵥ r)

theorem noiseMisfitSq_def {m : ℕ} (Γξ : Matrix (Fin m) (Fin m) ℝ) (r : Fin m → ℝ) :
    noiseMisfitSq Γξ r = r ⬝ᵥ (Γξ⁻¹ *ᵥ r) := rfl

/-- Symmetry of the Mahalanobis misfit under difference reversal `r - s ↦ s - r`. -/
theorem noiseMisfitSq_sub_comm {m : ℕ} (Γξ : Matrix (Fin m) (Fin m) ℝ) (r s : Fin m → ℝ) :
    noiseMisfitSq Γξ (r - s) = noiseMisfitSq Γξ (s - r) := by
  have hneg : s - r = -(r - s) := (neg_sub r s).symm
  simp only [noiseMisfitSq, hneg, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

theorem noiseMisfitSq_nonneg {m : ℕ} {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    (r : Fin m → ℝ) : 0 ≤ noiseMisfitSq Γξ r := by
  simpa only [noiseMisfitSq, star_trivial] using hΓξ.inv.posSemidef.dotProduct_mulVec_nonneg r

theorem noiseMisfitSq_eq_zero_iff {m : ℕ} {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    (r : Fin m → ℝ) : noiseMisfitSq Γξ r = 0 ↔ r = 0 := by
  refine ⟨fun hr ↦ ?_, fun h ↦ by simp [h, noiseMisfitSq]⟩
  by_contra hne
  have hpos : 0 < noiseMisfitSq Γξ r := by
    simpa only [noiseMisfitSq, star_trivial] using hΓξ.inv.dotProduct_mulVec_pos hne
  linarith

/-- Bridge between the Euclidean inner product `⟪r, Γ_ξ⁻¹ r⟫` and `noiseMisfitSq Γξ r`. -/
theorem inner_toEuclideanLin_inv_eq_noiseMisfitSq {m : ℕ} (Γξ : Matrix (Fin m) (Fin m) ℝ)
    (r : Fin m → ℝ) :
    ⟪WithLp.toLp 2 r, Γξ⁻¹.toEuclideanLin (WithLp.toLp 2 r)⟫ = noiseMisfitSq Γξ r := by
  rw [PiLp.inner_apply, noiseMisfitSq, dotProduct]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
    RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Gaussian additive-noise likelihood `p(y ∣ x)` for `ξ ~ N(ξ*, Γ_ξ)`. -/
def eegGaussianLikelihood {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (ξstar : Fin m → ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin n × Fin d → ℝ) (y : Fin m → ℝ) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 (L *ᵥ x + ξstar)) Γξ
    (WithLp.toLp 2 y)

theorem eegGaussianLikelihood_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (ξstar : Fin m → ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin n × Fin d → ℝ) (y : Fin m → ℝ) :
    eegGaussianLikelihood L ξstar Γξ x y =
      TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 (L *ᵥ x + ξstar)) Γξ
        (WithLp.toLp 2 y) := rfl

theorem eegGaussianLikelihood_pos {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (ξstar : Fin m → ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    (x : Fin n × Fin d → ℝ) (y : Fin m → ℝ) : 0 < eegGaussianLikelihood L ξstar Γξ x y :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos hΓξ.det_pos _ _

theorem eegGaussianLikelihood_nonneg {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (ξstar : Fin m → ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ)
    (x : Fin n × Fin d → ℝ) (y : Fin m → ℝ) : 0 ≤ eegGaussianLikelihood L ξstar Γξ x y :=
  TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _

theorem eegGaussianLikelihood_eq {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (ξstar : Fin m → ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    (x : Fin n × Fin d → ℝ) (y : Fin m → ℝ) :
    eegGaussianLikelihood L ξstar Γξ x y =
      ((2 * π) ^ m * Γξ.det) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x - ξstar)) := by
  rw [eegGaussianLikelihood, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only; rw [Fintype.card_fin]
  have hpi : (2 * π) ^ (-(m : ℝ) / 2) * Γξ.det ^ (-(1 : ℝ) / 2) =
      ((2 * π) ^ m * Γξ.det) ^ (-(1 : ℝ) / 2) := by
    have hpow : (2 * π) ^ (-(m : ℝ) / 2) = ((2 * π) ^ m) ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast (2 * π) m, ← Real.rpow_mul (by positivity)]; congr 1; ring
    rw [hpow, ← Real.mul_rpow (by positivity) hΓξ.det_pos.le]
  have hsub : WithLp.toLp 2 y - WithLp.toLp 2 (L *ᵥ x + ξstar) =
      WithLp.toLp 2 (y - L *ᵥ x - ξstar) := by
    ext i; change y i - ((L *ᵥ x) i + ξstar i) = y i - (L *ᵥ x) i - ξstar i; ring
  rw [hpi, hsub, inner_toEuclideanLin_inv_eq_noiseMisfitSq]; congr 2; ring

private lemma integral_multivariateGaussianPDFReal_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (m : EuclideanSpace ℝ ι) :
    ∫ z : EuclideanSpace ℝ ι, TauCeti.Probability.multivariateGaussianPDFReal m S z = 1 := by
  have h1 : (volume : Measure (EuclideanSpace ℝ ι)).withDensity
      (TauCeti.Probability.multivariateGaussianPDF m S) = multivariateGaussian m S :=
    (TauCeti.Probability.multivariateGaussian_eq_withDensity hS m).symm
  have h2 : ∫ z : EuclideanSpace ℝ ι, TauCeti.Probability.multivariateGaussianPDFReal m S z =
      ∫ z : EuclideanSpace ℝ ι, (1 : ℝ) ∂
        (volume.withDensity fun w ↦
          ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m S w)) := by
    rw [TauCeti.Probability.integral_withDensity_ofReal
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal m S).aemeasurable
      (Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S))]
    simp
  have hpdf : (fun w ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m S w)) =
      TauCeti.Probability.multivariateGaussianPDF m S :=
    funext fun w ↦ (TauCeti.Probability.multivariateGaussianPDF_def m S ▸ rfl)
  rw [h2, hpdf, h1]; simp

/-- Normalization of the Gaussian EEG likelihood `∫ y, p(y ∣ x) dy = 1` when `Γ_ξ.PosDef`. -/
theorem integral_eegGaussianLikelihood_eq_one {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (ξstar : Fin m → ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef) (x : Fin n × Fin d → ℝ) :
    ∫ y : Fin m → ℝ, eegGaussianLikelihood L ξstar Γξ x y = 1 := by
  have hmp : MeasurePreserving (@WithLp.toLp 2 (Fin m → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin m)
  have hfun : (fun y : Fin m → ℝ ↦ eegGaussianLikelihood L ξstar Γξ x y) =
      fun y ↦ TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 (L *ᵥ x + ξstar))
        Γξ (WithLp.toLp 2 y) := rfl
  rw [hfun, hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurableEmbedding
    (TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 (L *ᵥ x + ξstar)) Γξ)]
  exact integral_multivariateGaussianPDFReal_eq_one hΓξ _

/-- Bayes posterior density `p(x ∣ y) = p(y ∣ x) p(x) / ∫ p(y ∣ x') p(x') dx'`. -/
def eegPosteriorDensity {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (ξstar : Fin m → ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ)
    (prior : (Fin n × Fin d → ℝ) → ℝ) (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) : ℝ :=
  eegGaussianLikelihood L ξstar Γξ x y * prior x /
    ∫ x' : Fin n × Fin d → ℝ, eegGaussianLikelihood L ξstar Γξ x' y * prior x'

theorem eegPosteriorDensity_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (ξstar : Fin m → ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ)
    (prior : (Fin n × Fin d → ℝ) → ℝ) (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) :
    eegPosteriorDensity L ξstar Γξ prior y x =
      eegGaussianLikelihood L ξstar Γξ x y * prior x /
        ∫ x' : Fin n × Fin d → ℝ, eegGaussianLikelihood L ξstar Γξ x' y * prior x' := rfl

/-- Normalization of the Bayes posterior density when the marginal likelihood is positive. -/
theorem integral_eegPosteriorDensity_eq_one {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (ξstar : Fin m → ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (prior : (Fin n × Fin d → ℝ) → ℝ) (y : Fin m → ℝ)
    (hmarg : 0 < ∫ x' : Fin n × Fin d → ℝ, eegGaussianLikelihood L ξstar Γξ x' y * prior x') :
    ∫ x : Fin n × Fin d → ℝ, eegPosteriorDensity L ξstar Γξ prior y x = 1 := by
  simp only [eegPosteriorDensity, div_eq_mul_inv, integral_mul_const]
  exact mul_inv_cancel₀ hmarg.ne'

/-- Negative log-posterior MAP objective (`\label{eq:MAP}`, line 144) up to additive constant:
`½ (y - L x - ξ*)ᵀ Γ_ξ⁻¹ (y - L x - ξ*) - log p(x)`. -/
def eegMapObjective {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (ξstar : Fin m → ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ)
    (prior : (Fin n × Fin d → ℝ) → ℝ) (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) : ℝ :=
  (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x - ξstar) - Real.log (prior x)

theorem eegMapObjective_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (ξstar : Fin m → ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ)
    (prior : (Fin n × Fin d → ℝ) → ℝ) (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) :
    eegMapObjective L ξstar Γξ prior y x =
      (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x - ξstar) - Real.log (prior x) := rfl

private lemma eegPosteriorDensity_eq_const_mul_exp_neg_map {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (ξstar : Fin m → ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    (prior : (Fin n × Fin d → ℝ) → ℝ) (yr : Fin m → ℝ) {x : Fin n × Fin d → ℝ}
    (hx : 0 < prior x) :
    eegPosteriorDensity L ξstar Γξ prior yr x =
      (((2 * π) ^ m * Γξ.det) ^ (-(1 : ℝ) / 2) /
        ∫ x' : Fin n × Fin d → ℝ, eegGaussianLikelihood L ξstar Γξ x' yr * prior x') *
        Real.exp (-(eegMapObjective L ξstar Γξ prior yr x)) := by
  rw [eegPosteriorDensity, eegGaussianLikelihood_eq L ξstar hΓξ, eegMapObjective, neg_sub,
    Real.exp_sub, Real.exp_log hx]
  have hexp : Real.exp (-(1 / 2) * noiseMisfitSq Γξ (yr - L *ᵥ x - ξstar)) =
      (Real.exp ((1 / 2) * noiseMisfitSq Γξ (yr - L *ᵥ x - ξstar)))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hexp]; ring

/-- Exact bidirectional MAP equivalence on `{x | 0 < prior x}`. -/
theorem isMaxOn_eegPosteriorDensity_iff_isMinOn_eegMapObjective {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (ξstar : Fin m → ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    (prior : (Fin n × Fin d → ℝ) → ℝ) (y : Fin m → ℝ)
    (hmarg : 0 < ∫ x' : Fin n × Fin d → ℝ, eegGaussianLikelihood L ξstar Γξ x' y * prior x')
    (xhat : Fin n × Fin d → ℝ) (hxhat : 0 < prior xhat) :
    IsMaxOn (eegPosteriorDensity L ξstar Γξ prior y) {x | 0 < prior x} xhat ↔
      IsMinOn (eegMapObjective L ξstar Γξ prior y) {x | 0 < prior x} xhat := by
  let Z := ∫ x' : Fin n × Fin d → ℝ, eegGaussianLikelihood L ξstar Γξ x' y * prior x'
  let C := ((2 * π) ^ m * Γξ.det) ^ (-(1 : ℝ) / 2)
  have hCZ : 0 < C / Z := div_pos
    (Real.rpow_pos_of_pos (mul_pos (by positivity) hΓξ.det_pos) _) hmarg
  simp only [isMaxOn_iff, isMinOn_iff, Set.mem_ofPred_eq]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hle := h x hx
    rw [eegPosteriorDensity_eq_const_mul_exp_neg_map L ξstar hΓξ prior y hx,
      eegPosteriorDensity_eq_const_mul_exp_neg_map L ξstar hΓξ prior y hxhat,
      mul_le_mul_iff_right₀ hCZ, Real.exp_le_exp] at hle
    linarith
  · have hle := h x hx
    rw [eegPosteriorDensity_eq_const_mul_exp_neg_map L ξstar hΓξ prior y hx,
      eegPosteriorDensity_eq_const_mul_exp_neg_map L ξstar hΓξ prior y hxhat,
      mul_le_mul_iff_right₀ hCZ, Real.exp_le_exp]
    linarith

end ForwardModelAndMAP

section RegularizedLeastSquares

/-- The regularized normal precision matrix `Lᵀ Γ_ξ⁻¹ L + Γ_x⁻¹` is positive definite whenever
`Γ_ξ` and `Γ_x` are positive definite. -/
theorem posDef_normalPrecision {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (L : Matrix m n ℝ)
    {Γξ : Matrix m m ℝ} (hΓξ : Γξ.PosDef) {Γx : Matrix n n ℝ} (hΓx : Γx.PosDef) :
    (Lᵀ * Γξ⁻¹ * L + Γx⁻¹).PosDef := by
  have h1 : (Lᵀ * Γξ⁻¹ * L).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hΓξ.inv.posSemidef.conjTranspose_mul_mul_same L
  exact hΓx.inv.posSemidef_add h1

/-- The dual regularized data covariance `L Γ_x Lᵀ + Γ_ξ` is positive definite whenever
`Γ_ξ` and `Γ_x` are positive definite. -/
theorem posDef_dataCovariance {m n : Type*} [Finite m] [Fintype n] (L : Matrix m n ℝ)
    {Γξ : Matrix m m ℝ} (hΓξ : Γξ.PosDef) {Γx : Matrix n n ℝ} (hΓx : Γx.PosDef) :
    (L * Γx * Lᵀ + Γξ).PosDef := by
  have h1 : (L * Γx * Lᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hΓx.posSemidef.mul_mul_conjTranspose_same L
  exact hΓξ.posSemidef_add h1

/-- Primal-dual push-through (Woodbury) identity:
`(Lᵀ Γ_ξ⁻¹ L + Γ_x⁻¹)⁻¹ Lᵀ Γ_ξ⁻¹ = Γ_x Lᵀ (L Γ_x Lᵀ + Γ_ξ)⁻¹`. -/
theorem regularizedLS_pushThrough {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (L : Matrix m n ℝ)
    {Γξ : Matrix m m ℝ} (hΓξ : Γξ.PosDef) {Γx : Matrix n n ℝ} (hΓx : Γx.PosDef) :
    (Lᵀ * Γξ⁻¹ * L + Γx⁻¹)⁻¹ * Lᵀ * Γξ⁻¹ = Γx * Lᵀ * (L * Γx * Lᵀ + Γξ)⁻¹ := by
  have hP := posDef_normalPrecision L hΓξ hΓx
  have hD := posDef_dataCovariance L hΓξ hΓx
  have hP_unit : IsUnit (Lᵀ * Γξ⁻¹ * L + Γx⁻¹).det := (Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit
  have hD_unit : IsUnit (L * Γx * Lᵀ + Γξ).det := (Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit
  have hkey : (Lᵀ * Γξ⁻¹ * L + Γx⁻¹) * (Γx * Lᵀ) = (Lᵀ * Γξ⁻¹) * (L * Γx * Lᵀ + Γξ) := by
    have h1 : Γx⁻¹ * Γx = 1 :=
      Matrix.nonsing_inv_mul Γx ((Matrix.isUnit_iff_isUnit_det _).mp hΓx.isUnit)
    have h2 : Γξ⁻¹ * Γξ = 1 :=
      Matrix.nonsing_inv_mul Γξ ((Matrix.isUnit_iff_isUnit_det _).mp hΓξ.isUnit)
    calc (Lᵀ * Γξ⁻¹ * L + Γx⁻¹) * (Γx * Lᵀ)
        = (Lᵀ * Γξ⁻¹ * L) * (Γx * Lᵀ) + (Γx⁻¹ * Γx) * Lᵀ := by
            simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = Lᵀ * Γξ⁻¹ * (L * Γx * Lᵀ) + Lᵀ * (Γξ⁻¹ * Γξ) := by
            rw [h1, Matrix.one_mul, h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Lᵀ * Γξ⁻¹) * (L * Γx * Lᵀ + Γξ) := by simp only [Matrix.mul_add, Matrix.mul_assoc]
  calc (Lᵀ * Γξ⁻¹ * L + Γx⁻¹)⁻¹ * Lᵀ * Γξ⁻¹
      = (Lᵀ * Γξ⁻¹ * L + Γx⁻¹)⁻¹ *
          ((Lᵀ * Γξ⁻¹) * ((L * Γx * Lᵀ + Γξ) * (L * Γx * Lᵀ + Γξ)⁻¹)) := by
          rw [Matrix.mul_nonsing_inv _ hD_unit, Matrix.mul_one, Matrix.mul_assoc]
    _ = (Lᵀ * Γξ⁻¹ * L + Γx⁻¹)⁻¹ * ((Lᵀ * Γξ⁻¹ * L + Γx⁻¹) * (Γx * Lᵀ)) *
          (L * Γx * Lᵀ + Γξ)⁻¹ := by
          rw [← Matrix.mul_assoc (Lᵀ * Γξ⁻¹), ← hkey, ← Matrix.mul_assoc]
    _ = Γx * Lᵀ * (L * Γx * Lᵀ + Γξ)⁻¹ := by
          rw [Matrix.nonsing_inv_mul_cancel_left _ _ hP_unit, Matrix.mul_assoc]

private lemma hermitian_dotProduct_mulVec_comm {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (u v : ι → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  calc u ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ u) ⬝ᵥ v := by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    _ = (A *ᵥ u) ⬝ᵥ v := by
          have hT : Aᵀ = A := by
            simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
          rw [hT]
    _ = v ⬝ᵥ (A *ᵥ u) := dotProduct_comm _ _

/-- General SPD quadratic Tikhonov completion-of-the-square identity: at
`xstar = (Lᵀ Γ_ξ⁻¹ L + Γ_x⁻¹)⁻¹ Lᵀ Γ_ξ⁻¹ r`, the objective gap equals
`½ (x - xstar)ᵀ (Lᵀ Γ_ξ⁻¹ L + Γ_x⁻¹) (x - xstar)`. -/
theorem regularizedLS_sq_gap {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (L : Matrix m n ℝ)
    {Γξ : Matrix m m ℝ} (hΓξ : Γξ.PosDef) {Γx : Matrix n n ℝ} (hΓx : Γx.PosDef)
    (r : m → ℝ) (x : n → ℝ) :
    let P := Lᵀ * Γξ⁻¹ * L + Γx⁻¹
    let xstar := P⁻¹ *ᵥ (Lᵀ *ᵥ (Γξ⁻¹ *ᵥ r))
    ((1 / 2 : ℝ) * ((r - L *ᵥ x) ⬝ᵥ (Γξ⁻¹ *ᵥ (r - L *ᵥ x))) +
        (1 / 2 : ℝ) * (x ⬝ᵥ (Γx⁻¹ *ᵥ x))) -
      ((1 / 2 : ℝ) * ((r - L *ᵥ xstar) ⬝ᵥ (Γξ⁻¹ *ᵥ (r - L *ᵥ xstar))) +
        (1 / 2 : ℝ) * (xstar ⬝ᵥ (Γx⁻¹ *ᵥ xstar))) =
      (1 / 2 : ℝ) * ((x - xstar) ⬝ᵥ (P *ᵥ (x - xstar))) := by
  intro P xstar
  have hP := posDef_normalPrecision L hΓξ hΓx
  have hP_unit : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit
  have hPx : P *ᵥ xstar = Lᵀ *ᵥ (Γξ⁻¹ *ᵥ r) := by
    dsimp [xstar]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hP_unit, Matrix.one_mulVec]
  have hLadj : ∀ (u : n → ℝ) (v : m → ℝ), (L *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Lᵀ *ᵥ v) := fun u v ↦ by
    rw [Matrix.mulVec_transpose, dotProduct_comm (L *ᵥ u) v, Matrix.dotProduct_mulVec,
      dotProduct_comm]
  have h1 : ∀ u : n → ℝ,
      (r - L *ᵥ u) ⬝ᵥ (Γξ⁻¹ *ᵥ (r - L *ᵥ u)) + u ⬝ᵥ (Γx⁻¹ *ᵥ u) =
        r ⬝ᵥ (Γξ⁻¹ *ᵥ r) - 2 * (u ⬝ᵥ (P *ᵥ xstar)) + u ⬝ᵥ (P *ᵥ u) := fun u ↦ by
    have hPu : u ⬝ᵥ (P *ᵥ u) = (L *ᵥ u) ⬝ᵥ (Γξ⁻¹ *ᵥ (L *ᵥ u)) + u ⬝ᵥ (Γx⁻¹ *ᵥ u) := by
      simp only [P, Matrix.add_mulVec, dotProduct_add, Matrix.mulVec_mulVec]
      congr 1; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hLadj, Matrix.mulVec_mulVec]
    have hcross : r ⬝ᵥ (Γξ⁻¹ *ᵥ (L *ᵥ u)) = u ⬝ᵥ (P *ᵥ xstar) := by
      rw [hermitian_dotProduct_mulVec_comm hΓξ.inv.isHermitian, hLadj, hPx]
    have hcross2 : (L *ᵥ u) ⬝ᵥ (Γξ⁻¹ *ᵥ r) = u ⬝ᵥ (P *ᵥ xstar) := by rw [hLadj, hPx]
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]; rw [hPu, hcross, hcross2]; ring
  rw [← mul_add, ← mul_add, h1 x, h1 xstar]
  have hPsym : xstar ⬝ᵥ (P *ᵥ x) = x ⬝ᵥ (P *ᵥ xstar) :=
    hermitian_dotProduct_mulVec_comm hP.isHermitian xstar x
  have hquad : (x - xstar) ⬝ᵥ (P *ᵥ (x - xstar)) =
      x ⬝ᵥ (P *ᵥ x) - 2 * (x ⬝ᵥ (P *ᵥ xstar)) + xstar ⬝ᵥ (P *ᵥ xstar) := by
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]; rw [hPsym]; ring
  rw [hquad]; ring

/-- Unique global strict optimality for the general SPD regularized least-squares objective. -/
theorem regularizedLS_optimality {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (L : Matrix m n ℝ)
    {Γξ : Matrix m m ℝ} (hΓξ : Γξ.PosDef) {Γx : Matrix n n ℝ} (hΓx : Γx.PosDef)
    (r : m → ℝ) :
    let obj (x : n → ℝ) :=
      (1 / 2 : ℝ) * ((r - L *ᵥ x) ⬝ᵥ (Γξ⁻¹ *ᵥ (r - L *ᵥ x))) + (1 / 2 : ℝ) * (x ⬝ᵥ (Γx⁻¹ *ᵥ x))
    let xstar := (Lᵀ * Γξ⁻¹ * L + Γx⁻¹)⁻¹ *ᵥ (Lᵀ *ᵥ (Γξ⁻¹ *ᵥ r))
    (∀ x, x ≠ xstar → obj xstar < obj x) ∧ IsMinOn obj Set.univ xstar := by
  intro obj xstar
  have hP := posDef_normalPrecision L hΓξ hΓx
  have hstrict : ∀ x, x ≠ xstar → obj xstar < obj x := fun x hx ↦ by
    have hgap := regularizedLS_sq_gap L hΓξ hΓx r x
    have hpos : 0 < (x - xstar) ⬝ᵥ ((Lᵀ * Γξ⁻¹ * L + Γx⁻¹) *ᵥ (x - xstar)) := by
      simpa only [star_trivial] using hP.dotProduct_mulVec_pos (sub_ne_zero.mpr hx)
    dsimp [obj] at hgap ⊢; linarith
  refine ⟨hstrict, isMinOn_univ_iff.mpr fun x ↦ ?_⟩
  by_cases hx : x = xstar
  · rw [hx]
  · exact (hstrict x hx).le

end RegularizedLeastSquares

section StandardPriorsMNEAndMCE

private lemma continuous_eegGaussianLikelihood {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (ξstar : Fin m → ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef) (y : Fin m → ℝ) :
    Continuous (fun z ↦ eegGaussianLikelihood L ξstar Γξ z y) := by
  have heq : (fun z ↦ eegGaussianLikelihood L ξstar Γξ z y) = fun z ↦
      ((2 * π) ^ m * Γξ.det) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(1 / 2) * (∑ i : Fin m, (y i - (∑ k, L i k * z k) - ξstar i) *
          (∑ j : Fin m, Γξ⁻¹ i j * (y j - (∑ k, L j k * z k) - ξstar j)))) := by
    funext z; rw [eegGaussianLikelihood_eq L ξstar hΓξ]
    simp only [noiseMisfitSq, dotProduct, Matrix.mulVec, Pi.sub_apply]
  rw [heq]; fun_prop

private lemma norm_eegGaussianLikelihood_le {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (ξstar : Fin m → ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef) (y : Fin m → ℝ)
    (z : Fin n × Fin d → ℝ) :
    ‖eegGaussianLikelihood L ξstar Γξ z y‖ ≤ ((2 * π) ^ m * Γξ.det) ^ (-(1 : ℝ) / 2) := by
  rw [Real.norm_of_nonneg (eegGaussianLikelihood_pos L ξstar hΓξ z y).le,
    eegGaussianLikelihood_eq L ξstar hΓξ]
  refine mul_le_of_le_one_right (Real.rpow_nonneg (mul_nonneg (by positivity) hΓξ.det_pos.le) _) ?_
  rw [Real.exp_le_one_iff]; linarith [noiseMisfitSq_nonneg hΓξ (y - L *ᵥ z - ξstar)]

private lemma pos_integral_likelihood_mul_prior {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (ξstar : Fin m → ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef) (y : Fin m → ℝ)
    {prior : (Fin n × Fin d → ℝ) → ℝ}
    (hprior_int : Integrable prior volume) (hprior_pos : ∀ z, 0 < prior z) :
    0 < ∫ x' : Fin n × Fin d → ℝ, eegGaussianLikelihood L ξstar Γξ x' y * prior x' := by
  have hint : Integrable (fun z ↦ eegGaussianLikelihood L ξstar Γξ z y * prior z) volume :=
    hprior_int.bdd_mul (continuous_eegGaussianLikelihood L ξstar hΓξ y).aestronglyMeasurable
      (.of_forall (norm_eegGaussianLikelihood_le L ξstar hΓξ y))
  have hnn : 0 ≤ fun z ↦ eegGaussianLikelihood L ξstar Γξ z y * prior z :=
    fun z ↦ mul_nonneg (eegGaussianLikelihood_nonneg L ξstar Γξ z y) (hprior_pos z).le
  rw [integral_pos_iff_support_of_nonneg hnn hint]
  have hsupp : Function.support (fun z ↦ eegGaussianLikelihood L ξstar Γξ z y * prior z) =
      Set.univ := by
    ext z; simp only [Function.mem_support, Set.mem_univ, iff_true, ne_eq, mul_eq_zero, not_or]
    exact ⟨(eegGaussianLikelihood_pos L ξstar hΓξ z y).ne', (hprior_pos z).ne'⟩
  rw [hsupp]; exact isOpen_univ.measure_pos volume Set.univ_nonempty

/-- Isotropic zero-mean Gaussian prior density `N(0, γ I_{nd})` (Section 2.1, line 155). -/
def isoGaussianPriorPDF (n d : ℕ) (γ : ℝ) (x : Fin n × Fin d → ℝ) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal 0 (γ • (1 : Matrix (Fin n × Fin d)
    (Fin n × Fin d) ℝ)) (WithLp.toLp 2 x)

theorem isoGaussianPriorPDF_def (n d : ℕ) (γ : ℝ) (x : Fin n × Fin d → ℝ) :
    isoGaussianPriorPDF n d γ x =
      TauCeti.Probability.multivariateGaussianPDFReal 0
        (γ • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)) (WithLp.toLp 2 x) := rfl

theorem isoGaussianPriorPDF_pos {n d : ℕ} {γ : ℝ} (hγ : 0 < γ) (x : Fin n × Fin d → ℝ) :
    0 < isoGaussianPriorPDF n d γ x :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos (Matrix.PosDef.one.smul hγ).det_pos _ _

theorem isoGaussianPriorPDF_eq {n d : ℕ} {γ : ℝ} (hγ : 0 < γ) (x : Fin n × Fin d → ℝ) :
    isoGaussianPriorPDF n d γ x =
      (2 * π * γ) ^ (-(n * d : ℝ) / 2) * Real.exp (-(1 / (2 * γ)) * dipoleL2Sq x) := by
  have hdet : (γ • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)).det = γ ^ (n * d) := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
  have hinv : (γ • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ))⁻¹ =
      γ⁻¹ • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one, mul_inv_cancel₀ hγ.ne',
      one_smul]
  have hinner : ⟪WithLp.toLp 2 x - 0, (γ • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ))⁻¹
      |>.toEuclideanLin (WithLp.toLp 2 x - 0)⟫ = γ⁻¹ * dipoleL2Sq x := by
    rw [sub_zero, hinv, PiLp.inner_apply, dipoleL2Sq]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    have hsum : (∑ p : Fin n × Fin d, γ⁻¹ * x p * x p) = ∑ p : Fin n × Fin d, γ⁻¹ * (x p) ^ 2 :=
      Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hsum, ← Finset.mul_sum]
  rw [isoGaussianPriorPDF, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only; rw [hdet, hinner, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
  have hpow : (2 * π) ^ (-(↑n * ↑d : ℝ) / 2) * (γ ^ (n * d)) ^ (-(1 : ℝ) / 2) =
      (2 * π * γ) ^ (-(↑n * ↑d : ℝ) / 2) := by
    rw [← Real.rpow_natCast γ (n * d), ← Real.rpow_mul hγ.le]
    have hexp : ((n * d : ℕ) : ℝ) * (-(1 : ℝ) / 2) = -(↑n * ↑d : ℝ) / 2 := by
      rw [Nat.cast_mul]; ring
    rw [hexp, ← Real.mul_rpow (by positivity) hγ.le]
  rw [hpow]; congr 2; ring

/-- Normalization of the isotropic Gaussian prior density `∫ x, p(x ∣ γ) dx = 1`. -/
theorem integral_isoGaussianPriorPDF_eq_one (n d : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∫ x : Fin n × Fin d → ℝ, isoGaussianPriorPDF n d γ x = 1 := by
  have hS : (γ • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hγ
  have hmp : MeasurePreserving (@WithLp.toLp 2 (Fin n × Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin n × Fin d)
  have hfun : (fun x : Fin n × Fin d → ℝ ↦ isoGaussianPriorPDF n d γ x) =
      fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal 0
        (γ • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)) (WithLp.toLp 2 x) := rfl
  rw [hfun, hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin n × Fin d → ℝ)).measurableEmbedding
    (TauCeti.Probability.multivariateGaussianPDFReal 0
      (γ • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)))]
  exact integral_multivariateGaussianPDFReal_eq_one hS 0

private lemma integrable_isoGaussianPriorPDF (n d : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    Integrable (isoGaussianPriorPDF n d γ) volume := by
  have hS : (γ • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hγ
  have heq : multivariateGaussian 0 (γ • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)) =
      volume.withDensity fun z ↦ ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal 0
        (γ • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)) z) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
      TauCeti.Probability.multivariateGaussianPDF_def]
  have hpdf_int := TauCeti.Probability.integrable_of_eq_withDensity heq
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 _).aemeasurable
    (Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 _))
  exact (PiLp.volume_preserving_toLp (Fin n × Fin d)).integrable_comp_of_integrable hpdf_int

/-- Minimum Norm Estimate (MNE) Tikhonov objective (Section 2.1):
`½ (y - L x - ξ*)ᵀ Γ_ξ⁻¹ (y - L x - ξ*) + (1 / (2γ)) ‖x‖₂²`. -/
def mneObjective {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (ξstar : Fin m → ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) : ℝ :=
  (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x - ξstar) + (1 / (2 * γ)) * dipoleL2Sq x

theorem mneObjective_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (ξstar : Fin m → ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) :
    mneObjective L ξstar Γξ γ y x =
      (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x - ξstar) + (1 / (2 * γ)) * dipoleL2Sq x := rfl

/-- Closed-form MNE estimator `x̂ = Lᵀ (L Lᵀ + γ⁻¹ Γ_ξ)⁻¹ (y - ξ*)` (Section 2.1, line 166). -/
def mneEstimate {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (ξstar : Fin m → ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (y : Fin m → ℝ) : Fin n × Fin d → ℝ :=
  Lᵀ *ᵥ ((L * Lᵀ + γ⁻¹ • Γξ)⁻¹ *ᵥ (y - ξstar))

theorem mneEstimate_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (ξstar : Fin m → ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (y : Fin m → ℝ) :
    mneEstimate L ξstar Γξ γ y = Lᵀ *ᵥ ((L * Lᵀ + γ⁻¹ • Γξ)⁻¹ *ᵥ (y - ξstar)) := rfl

/-- Equivalence between the dual MNE estimator `Lᵀ (L Lᵀ + γ⁻¹ Γ_ξ)⁻¹ (y - ξ*)` and the primal
normal-equation estimator `(Lᵀ Γ_ξ⁻¹ L + (γ I)⁻¹)⁻¹ Lᵀ Γ_ξ⁻¹ (y - ξ*)`. -/
theorem mneEstimate_eq_primal {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (ξstar : Fin m → ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {γ : ℝ} (hγ : 0 < γ) (y : Fin m → ℝ) :
    mneEstimate L ξstar Γξ γ y =
      (Lᵀ * Γξ⁻¹ * L + (γ • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ))⁻¹)⁻¹ *ᵥ
        (Lᵀ *ᵥ (Γξ⁻¹ *ᵥ (y - ξstar))) := by
  have hΓx : (γ • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hγ
  have hpush := regularizedLS_pushThrough L hΓξ hΓx
  have hD : (L * Lᵀ + γ⁻¹ • Γξ).PosDef := by
    have hLL : (L * Lᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose L
    exact (hΓξ.smul (inv_pos.mpr hγ)).posSemidef_add hLL
  have hinv : (γ • (L * Lᵀ + γ⁻¹ • Γξ))⁻¹ = γ⁻¹ • (L * Lᵀ + γ⁻¹ • Γξ)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit)]
  have hmat : L * (γ • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)) * Lᵀ + Γξ =
      γ • (L * Lᵀ + γ⁻¹ • Γξ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_add, smul_smul,
      mul_inv_cancel₀ hγ.ne', one_smul]
  have hrhs : (γ • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)) * Lᵀ *
      (L * (γ • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)) * Lᵀ + Γξ)⁻¹ =
      Lᵀ * (L * Lᵀ + γ⁻¹ • Γξ)⁻¹ := by
    rw [hmat, hinv, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
  rw [hrhs] at hpush
  have hleft : mneEstimate L ξstar Γξ γ y = (Lᵀ * (L * Lᵀ + γ⁻¹ • Γξ)⁻¹) *ᵥ (y - ξstar) := by
    rw [mneEstimate, Matrix.mulVec_mulVec]
  have hright : (Lᵀ * Γξ⁻¹ * L + (γ • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ))⁻¹)⁻¹ *ᵥ
      (Lᵀ *ᵥ (Γξ⁻¹ *ᵥ (y - ξstar))) =
      ((Lᵀ * Γξ⁻¹ * L + (γ • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ))⁻¹)⁻¹ *
        Lᵀ * Γξ⁻¹) *ᵥ (y - ξstar) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hleft, hright, hpush]

/-- Strict global optimality of `mneEstimate L ξstar Γξ γ y` for `mneObjective`. -/
theorem mneObjective_strict_min {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (ξstar : Fin m → ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {γ : ℝ} (hγ : 0 < γ) (y : Fin m → ℝ) {x : Fin n × Fin d → ℝ}
    (hx : x ≠ mneEstimate L ξstar Γξ γ y) :
    mneObjective L ξstar Γξ γ y (mneEstimate L ξstar Γξ γ y) <
      mneObjective L ξstar Γξ γ y x := by
  have hΓx : (γ • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hγ
  have hopt := (regularizedLS_optimality L hΓξ hΓx (y - ξstar)).1
  have hinv_γ : (γ • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ))⁻¹ =
      γ⁻¹ • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one, mul_inv_cancel₀ hγ.ne',
      one_smul]
  have hobj : ∀ z, mneObjective L ξstar Γξ γ y z =
      (1 / 2 : ℝ) * (((y - ξstar) - L *ᵥ z) ⬝ᵥ (Γξ⁻¹ *ᵥ ((y - ξstar) - L *ᵥ z))) +
        (1 / 2 : ℝ) * (z ⬝ᵥ ((γ • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ))⁻¹ *ᵥ z)) := by
    intro z
    have hsub : y - L *ᵥ z - ξstar = y - ξstar - L *ᵥ z := by ext i; simp only [Pi.sub_apply]; ring
    rw [mneObjective, noiseMisfitSq, hsub, hinv_γ, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, ← dipoleL2Sq_eq_dotProduct]; ring
  rw [hobj, hobj, mneEstimate_eq_primal L ξstar hΓξ hγ y]
  exact hopt x (by rwa [← mneEstimate_eq_primal L ξstar hΓξ hγ y])

theorem isMinOn_mneObjective_iff {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (ξstar : Fin m → ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {γ : ℝ} (hγ : 0 < γ) (y : Fin m → ℝ) (xhat : Fin n × Fin d → ℝ) :
    IsMinOn (mneObjective L ξstar Γξ γ y) Set.univ xhat ↔
      xhat = mneEstimate L ξstar Γξ γ y := by
  rw [isMinOn_univ_iff]
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ fun z ↦ ?_⟩
  · by_contra hne
    have hlt := mneObjective_strict_min L ξstar hΓξ hγ y hne
    have hle := hmin (mneEstimate L ξstar Γξ γ y)
    linarith
  · by_cases hz : z = mneEstimate L ξstar Γξ γ y
    · rw [hz]
    · exact (mneObjective_strict_min L ξstar hΓξ hγ y hz).le

/-- Exact equivalence between maximizing the isotropic-Gaussian posterior and equaling the
closed-form MNE estimator `mneEstimate L ξstar Γξ γ y`. -/
theorem isMaxOn_eegPosteriorDensity_isoGaussian_iff {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (ξstar : Fin m → ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {γ : ℝ} (hγ : 0 < γ) (y : Fin m → ℝ) (xhat : Fin n × Fin d → ℝ) :
    IsMaxOn (eegPosteriorDensity L ξstar Γξ (isoGaussianPriorPDF n d γ) y) Set.univ xhat ↔
      xhat = mneEstimate L ξstar Γξ γ y := by
  have hset : {x : Fin n × Fin d → ℝ | 0 < isoGaussianPriorPDF n d γ x} = Set.univ := by
    ext x; exact ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ isoGaussianPriorPDF_pos hγ x⟩
  have hmarg := pos_integral_likelihood_mul_prior L ξstar hΓξ y
    (integrable_isoGaussianPriorPDF n d hγ) (isoGaussianPriorPDF_pos hγ)
  rw [← hset, isMaxOn_eegPosteriorDensity_iff_isMinOn_eegMapObjective L ξstar hΓξ _ y hmarg
    xhat (isoGaussianPriorPDF_pos hγ xhat), hset]
  have hdiff : ∀ z, eegMapObjective L ξstar Γξ (isoGaussianPriorPDF n d γ) y z =
      mneObjective L ξstar Γξ γ y z - Real.log ((2 * π * γ) ^ (-(n * d : ℝ) / 2)) := by
    intro z
    rw [eegMapObjective, mneObjective, isoGaussianPriorPDF_eq hγ z,
      Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne' (Real.exp_pos _).ne',
      Real.log_exp]; ring
  simp only [isMinOn_iff, Set.mem_univ, forall_true_left, hdiff, sub_le_sub_iff_right]
  rw [← isMinOn_univ_iff]; exact isMinOn_mneObjective_iff L ξstar hΓξ hγ y xhat

/-- Product Laplace prior density (Section 2.1, line 172):
`∏ p, (γ_p / 2) * exp (-γ_p |x_p - μ_p|)`. -/
def productLaplacePriorPDF {n d : ℕ} (μ γ : Fin n × Fin d → ℝ)
    (x : Fin n × Fin d → ℝ) : ℝ :=
  ∏ p : Fin n × Fin d, TauCeti.Probability.laplacePDFReal (μ p) ((γ p)⁻¹) (x p)

theorem productLaplacePriorPDF_def {n d : ℕ} (μ γ : Fin n × Fin d → ℝ)
    (x : Fin n × Fin d → ℝ) :
    productLaplacePriorPDF μ γ x =
      ∏ p : Fin n × Fin d, TauCeti.Probability.laplacePDFReal (μ p) ((γ p)⁻¹) (x p) := rfl

theorem productLaplacePriorPDF_pos {n d : ℕ} (μ : Fin n × Fin d → ℝ) {γ : Fin n × Fin d → ℝ}
    (hγ : ∀ p, 0 < γ p) (x : Fin n × Fin d → ℝ) :
    0 < productLaplacePriorPDF μ γ x :=
  Finset.prod_pos fun p _ ↦ TauCeti.Probability.laplacePDFReal_pos (inv_pos.mpr (hγ p)) _ _

theorem productLaplacePriorPDF_eq {n d : ℕ} (μ : Fin n × Fin d → ℝ) {γ : Fin n × Fin d → ℝ}
    (hγ : ∀ p, 0 < γ p) (x : Fin n × Fin d → ℝ) :
    productLaplacePriorPDF μ γ x =
      ∏ p : Fin n × Fin d, (γ p / 2) * Real.exp (-γ p * |x p - μ p|) := by
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [TauCeti.Probability.laplacePDFReal_of_pos (inv_pos.mpr (hγ p))]
  congr 1
  · field_simp [(hγ p).ne']
  · congr 1; field_simp [(hγ p).ne']

/-- Normalization of the product Laplace prior density `∫ x, Lap(x ∣ μ, γ) dx = 1`. -/
theorem integral_productLaplacePriorPDF_eq_one {n d : ℕ} (μ : Fin n × Fin d → ℝ)
    {γ : Fin n × Fin d → ℝ} (hγ : ∀ p, 0 < γ p) :
    ∫ x : Fin n × Fin d → ℝ, productLaplacePriorPDF μ γ x = 1 := by
  have hfun : (fun x : Fin n × Fin d → ℝ ↦ productLaplacePriorPDF μ γ x) =
      fun x ↦ ∏ p : Fin n × Fin d, TauCeti.Probability.laplacePDFReal (μ p) ((γ p)⁻¹) (x p) :=
    rfl
  rw [hfun, integral_fintype_prod_volume_eq_prod
    (fun p r ↦ TauCeti.Probability.laplacePDFReal (μ p) ((γ p)⁻¹) r)]
  exact Finset.prod_eq_one fun p _ ↦
    TauCeti.Probability.integral_laplacePDFReal (inv_pos.mpr (hγ p)) (μ p)

private lemma integrable_productLaplacePriorPDF (n d : ℕ) (γ : ℝ) :
    Integrable (productLaplacePriorPDF (n := n) (d := d) 0 (fun _ ↦ γ)) volume := by
  have hfac : ∀ p : Fin n × Fin d,
      Integrable (fun r : ℝ ↦ TauCeti.Probability.laplacePDFReal (0 : ℝ) γ⁻¹ r) volume :=
    fun _ ↦ TauCeti.Probability.integrable_laplacePDFReal 0
  have hfun : productLaplacePriorPDF (n := n) (d := d) 0 (fun _ ↦ γ) =
      fun x ↦ ∏ p : Fin n × Fin d, TauCeti.Probability.laplacePDFReal (0 : ℝ) γ⁻¹ (x p) := by
    funext x; rfl
  rw [hfun]; simpa only [volume_pi] using Integrable.fintype_prod hfac

/-- Exact Minimum Current Estimate (MCE) MAP objective for the zero-mean isotropic Laplace prior:
`½ (y - L x - ξ*)ᵀ Γ_ξ⁻¹ (y - L x - ξ*) + γ ‖x‖₁`. -/
def mceObjective {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (ξstar : Fin m → ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) : ℝ :=
  (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x - ξstar) + γ * dipoleL1 x

theorem mceObjective_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (ξstar : Fin m → ℝ)
    (Γξ : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) :
    mceObjective L ξstar Γξ γ y x =
      (1 / 2) * noiseMisfitSq Γξ (y - L *ᵥ x - ξstar) + γ * dipoleL1 x := rfl

theorem eegMapObjective_productLaplace_eq {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (ξstar : Fin m → ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    (y : Fin m → ℝ) (x : Fin n × Fin d → ℝ) :
    eegMapObjective L ξstar Γξ (productLaplacePriorPDF 0 (fun _ ↦ γ)) y x =
      mceObjective L ξstar Γξ γ y x - (n * d : ℝ) * Real.log (γ / 2) := by
  rw [eegMapObjective, mceObjective, productLaplacePriorPDF_eq 0 (fun _ ↦ hγ) x]
  have hpos : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin d)),
      (γ / 2) * Real.exp (-γ * |x p - (0 : Fin n × Fin d → ℝ) p|) ≠ 0 :=
    fun p _ ↦ mul_ne_zero (div_pos hγ two_pos).ne' (Real.exp_pos _).ne'
  rw [Real.log_prod hpos]
  have hterm : ∀ p : Fin n × Fin d,
      Real.log ((γ / 2) * Real.exp (-γ * |x p - (0 : Fin n × Fin d → ℝ) p|)) =
        Real.log (γ / 2) - γ * |x p| := fun p ↦ by
    rw [Real.log_mul (div_pos hγ two_pos).ne' (Real.exp_pos _).ne', Real.log_exp, Pi.zero_apply,
      sub_zero]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, ← Finset.mul_sum]
  rw [dipoleL1]; ring

theorem isMaxOn_eegPosteriorDensity_productLaplace_iff {m n d : ℕ}
    (L : Matrix (Fin m) (Fin n × Fin d) ℝ) (ξstar : Fin m → ℝ)
    {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {γ : ℝ} (hγ : 0 < γ) (y : Fin m → ℝ) (xhat : Fin n × Fin d → ℝ) :
    IsMaxOn (eegPosteriorDensity L ξstar Γξ (productLaplacePriorPDF 0 (fun _ ↦ γ)) y)
      Set.univ xhat ↔ IsMinOn (mceObjective L ξstar Γξ γ y) Set.univ xhat := by
  have hset : {x : Fin n × Fin d → ℝ | 0 < productLaplacePriorPDF 0 (fun _ ↦ γ) x} = Set.univ := by
    ext x; exact ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ productLaplacePriorPDF_pos 0 (fun _ ↦ hγ) x⟩
  have hmarg := pos_integral_likelihood_mul_prior L ξstar hΓξ y
    (integrable_productLaplacePriorPDF n d γ) (productLaplacePriorPDF_pos 0 (fun _ ↦ hγ))
  rw [← hset, isMaxOn_eegPosteriorDensity_iff_isMinOn_eegMapObjective L ξstar hΓξ _ y hmarg
    xhat (productLaplacePriorPDF_pos 0 (fun _ ↦ hγ) xhat), hset]
  simp only [isMinOn_iff, Set.mem_univ, forall_true_left,
    eegMapObjective_productLaplace_eq L ξstar Γξ hγ y, sub_le_sub_iff_right]

/-- Convexity of the exact MCE objective `mceObjective` when `Γ_ξ.PosDef` and `0 ≤ γ`. -/
theorem convexOn_mceObjective {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (ξstar : Fin m → ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {γ : ℝ} (hγ : 0 ≤ γ) (y : Fin m → ℝ) :
    ConvexOn ℝ Set.univ (mceObjective L ξstar Γξ γ y) := by
  have hquad : ConvexOn ℝ Set.univ
      (fun x : Fin n × Fin d → ℝ ↦ (1 / 2 : ℝ) * noiseMisfitSq Γξ (y - L *ᵥ x - ξstar)) := by
    refine ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ ?_⟩
    dsimp only
    let u := y - L *ᵥ x - ξstar
    let v := y - L *ᵥ z - ξstar
    have hlin : y - L *ᵥ (a • x + b • z) - ξstar = a • u + b • v := by
      ext i
      simp only [u, v, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_add,
        Matrix.mulVec_smul]
      have hab1 : a * y i + b * y i = y i := by rw [← add_mul, hab, one_mul]
      have hab2 : a * ξstar i + b * ξstar i = ξstar i := by rw [← add_mul, hab, one_mul]
      linarith
    rw [hlin, noiseMisfitSq, noiseMisfitSq, noiseMisfitSq]
    have hsym : u ⬝ᵥ (Γξ⁻¹ *ᵥ v) = v ⬝ᵥ (Γξ⁻¹ *ᵥ u) :=
      hermitian_dotProduct_mulVec_comm hΓξ.inv.isHermitian u v
    have hcv : (a • u + b • v) ⬝ᵥ (Γξ⁻¹ *ᵥ (a • u + b • v)) =
        a ^ 2 * (u ⬝ᵥ (Γξ⁻¹ *ᵥ u)) + 2 * a * b * (u ⬝ᵥ (Γξ⁻¹ *ᵥ v)) +
          b ^ 2 * (v ⬝ᵥ (Γξ⁻¹ *ᵥ v)) := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym]; ring
    have hdiff_uv : (u - v) ⬝ᵥ (Γξ⁻¹ *ᵥ (u - v)) =
        u ⬝ᵥ (Γξ⁻¹ *ᵥ u) - 2 * (u ⬝ᵥ (Γξ⁻¹ *ᵥ v)) + v ⬝ᵥ (Γξ⁻¹ *ᵥ v) := by
      simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hsym]; ring
    have hcomb : a * (u ⬝ᵥ (Γξ⁻¹ *ᵥ u)) + b * (v ⬝ᵥ (Γξ⁻¹ *ᵥ v)) -
        ((a • u + b • v) ⬝ᵥ (Γξ⁻¹ *ᵥ (a • u + b • v))) =
        a * b * ((u - v) ⬝ᵥ (Γξ⁻¹ *ᵥ (u - v))) := by
      have haa : a - a ^ 2 = a * b := by
        calc a - a ^ 2 = a * (1 - a) := by ring
          _ = a * ((a + b) - a) := by rw [hab]
          _ = a * b := by ring
      have hbb : b - b ^ 2 = a * b := by
        calc b - b ^ 2 = b * (1 - b) := by ring
          _ = b * ((a + b) - b) := by rw [hab]
          _ = a * b := by ring
      rw [hcv, hdiff_uv]
      linear_combination (u ⬝ᵥ (Γξ⁻¹ *ᵥ u)) * haa + (v ⬝ᵥ (Γξ⁻¹ *ᵥ v)) * hbb
    have hnn : 0 ≤ a * b * ((u - v) ⬝ᵥ (Γξ⁻¹ *ᵥ (u - v))) :=
      mul_nonneg (mul_nonneg ha hb) (noiseMisfitSq_nonneg hΓξ (u - v))
    change (1 / 2 : ℝ) * ((a • u + b • v) ⬝ᵥ (Γξ⁻¹ *ᵥ (a • u + b • v))) ≤
      a * ((1 / 2 : ℝ) * (u ⬝ᵥ (Γξ⁻¹ *ᵥ u))) + b * ((1 / 2 : ℝ) * (v ⬝ᵥ (Γξ⁻¹ *ᵥ v)))
    linarith
  exact hquad.add ((convexOn_dipoleL1 n d).smul hγ)

/-- Existence of a global MCE minimizer when `Γ_ξ.PosDef` and `0 < γ`. -/
theorem exists_isMinOn_mceObjective {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (ξstar : Fin m → ℝ) {Γξ : Matrix (Fin m) (Fin m) ℝ} (hΓξ : Γξ.PosDef)
    {γ : ℝ} (hγ : 0 < γ) (y : Fin m → ℝ) :
    ∃ xhat : Fin n × Fin d → ℝ, IsMinOn (mceObjective L ξstar Γξ γ y) Set.univ xhat := by
  have hcont : Continuous (mceObjective L ξstar Γξ γ y) := by
    have heq : mceObjective L ξstar Γξ γ y = fun z ↦
        (1 / 2 : ℝ) * (∑ i : Fin m, (y i - (∑ k, L i k * z k) - ξstar i) *
          (∑ j : Fin m, Γξ⁻¹ i j * (y j - (∑ k, L j k * z k) - ξstar j))) +
        γ * ∑ p : Fin n × Fin d, |z p| := by
      funext z; rw [mceObjective, noiseMisfitSq, dipoleL1]
      simp only [dotProduct, Matrix.mulVec, Pi.sub_apply]
    rw [heq]; fun_prop
  have hbd : Bornology.IsBounded
      {z : Fin n × Fin d → ℝ | mceObjective L ξstar Γξ γ y z ≤ mceObjective L ξstar Γξ γ y 0} := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨mceObjective L ξstar Γξ γ y 0 / γ, fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsum : γ * dipoleL1 z ≤ mceObjective L ξstar Γξ γ y 0 := by
      have h1 : γ * dipoleL1 z ≤ mceObjective L ξstar Γξ γ y z := by
        rw [mceObjective]; linarith [noiseMisfitSq_nonneg hΓξ (y - L *ᵥ z - ξstar)]
      exact h1.trans hz
    have hnorm : ‖z‖ ≤ dipoleL1 z := by
      rw [pi_norm_le_iff_of_nonneg (dipoleL1_nonneg z)]
      intro p
      simpa only [Real.norm_eq_abs, dipoleL1] using
        Finset.single_le_sum (f := fun q : Fin n × Fin d ↦ |z q|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p)
    exact hnorm.trans ((le_div_iff₀' hγ).mpr hsum)
  obtain ⟨xhat, hxhat⟩ := hcont.exists_forall_le_of_isBounded 0 hbd
  exact ⟨xhat, fun z _ ↦ hxhat z⟩

/-- Unhalved MCE objective printed in Section 2.1 (line 179 of `arXiv:2604.05913` v1):
`(y - L x - ξ*)ᵀ Γ_ξ⁻¹ (y - L x - ξ*) + γ ‖x‖₁`. -/
def mceUnscaledObjective {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (ξstar : Fin m → ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (y : Fin m → ℝ)
    (x : Fin n × Fin d → ℝ) : ℝ :=
  noiseMisfitSq Γξ (y - L *ᵥ x - ξstar) + γ * dipoleL1 x

theorem mceUnscaledObjective_def {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (ξstar : Fin m → ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (y : Fin m → ℝ)
    (x : Fin n × Fin d → ℝ) :
    mceUnscaledObjective L ξstar Γξ γ y x =
      noiseMisfitSq Γξ (y - L *ᵥ x - ξstar) + γ * dipoleL1 x := rfl

theorem mceUnscaledObjective_two_mul {m n d : ℕ} (L : Matrix (Fin m) (Fin n × Fin d) ℝ)
    (ξstar : Fin m → ℝ) (Γξ : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (y : Fin m → ℝ)
    (x : Fin n × Fin d → ℝ) :
    mceUnscaledObjective L ξstar Γξ (2 * γ) y x = 2 * mceObjective L ξstar Γξ γ y x := by
  rw [mceUnscaledObjective, mceObjective]; ring

private lemma strict_min_fin1_quad_abs {a x0 : ℝ} (ha : 0 < a) (hcrit : 2 * a * x0 = 2 * a - 3 / 4)
    {r : ℝ} (hr : r ≠ x0) (hx0 : 0 ≤ x0) :
    a * (1 - x0) ^ 2 + (3 / 4 : ℝ) * |x0| < a * (1 - r) ^ 2 + (3 / 4 : ℝ) * |r| := by
  have h1 : (3 / 4 : ℝ) = 2 * a * (1 - x0) := by linarith
  rcases le_total r 0 with hle | hge
  · rw [abs_of_nonpos hle, abs_of_nonneg hx0, h1]
    have hdiff : (a * (1 - r) ^ 2 + 2 * a * (1 - x0) * (-r)) -
        (a * (1 - x0) ^ 2 + 2 * a * (1 - x0) * x0) =
        a * (r - x0) ^ 2 + 4 * a * (1 - x0) * (-r) := by ring
    have hpos : 0 < a * (r - x0) ^ 2 := mul_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr hr))
    have hnonneg : 0 ≤ 4 * a * (1 - x0) * (-r) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha.le) (by nlinarith)) (neg_nonneg.mpr hle)
    linarith
  · rw [abs_of_nonneg hge, abs_of_nonneg hx0, h1]
    have hdiff : (a * (1 - r) ^ 2 + 2 * a * (1 - x0) * r) -
        (a * (1 - x0) ^ 2 + 2 * a * (1 - x0) * x0) = a * (r - x0) ^ 2 := by ring
    have hpos : 0 < a * (r - x0) ^ 2 := mul_pos ha (sq_pos_of_ne_zero (sub_ne_zero.mpr hr))
    linarith

/-- Nondegenerate 1D counterexample showing that the unhalved line-179 objective in
`arXiv:2604.05913` v1 has unique minimizer `5 / 8` whereas the exact MAP / `mceObjective`
minimizer is `1 / 4 ≠ 5 / 8`. -/
theorem mceUnscaled_fin_one_discrepancy_witness :
    let L : Matrix (Fin 1) (Fin 1 × Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let Γξ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let ξstar : Fin 1 → ℝ := 0
    let y : Fin 1 → ℝ := fun _ ↦ 1
    let γ : ℝ := 3 / 4
    let xMAP : Fin 1 × Fin 1 → ℝ := fun _ ↦ 1 / 4
    let xPaper : Fin 1 × Fin 1 → ℝ := fun _ ↦ 5 / 8
    Γξ.PosDef ∧ 0 < γ ∧
      (∀ x, x ≠ xMAP →
        eegPosteriorDensity L ξstar Γξ (productLaplacePriorPDF 0 (fun _ ↦ γ)) y x <
          eegPosteriorDensity L ξstar Γξ (productLaplacePriorPDF 0 (fun _ ↦ γ)) y xMAP) ∧
      (∀ x, x ≠ xPaper →
        mceUnscaledObjective L ξstar Γξ γ y xPaper < mceUnscaledObjective L ξstar Γξ γ y x) ∧
      xMAP ≠ xPaper := by
  intro L Γξ ξstar y γ xMAP xPaper
  have hΓξ : Γξ.PosDef := Matrix.PosDef.one
  have hγ : 0 < γ := by norm_num [γ]
  have hL1 : ∀ z : Fin 1 × Fin 1 → ℝ, (L *ᵥ z) 0 = z (0, 0) := fun z ↦ by
    simp [L, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hΓinv1 : Γξ⁻¹ = 1 := inv_one
  have hξ0 : ξstar 0 = 0 := rfl
  have hmce_eq : ∀ z : Fin 1 × Fin 1 → ℝ,
      mceObjective L ξstar Γξ γ y z =
        (1 / 2 : ℝ) * (1 - z (0, 0)) ^ 2 + (3 / 4 : ℝ) * |z (0, 0)| := fun z ↦ by
    rw [mceObjective, noiseMisfitSq, dipoleL1, hΓinv1]
    simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_one, Pi.sub_apply, hL1 z, hξ0, y, γ,
      Fintype.sum_prod_type]; ring
  have hunsc_eq : ∀ z : Fin 1 × Fin 1 → ℝ,
      mceUnscaledObjective L ξstar Γξ γ y z =
        (1 - z (0, 0)) ^ 2 + (3 / 4 : ℝ) * |z (0, 0)| := fun z ↦ by
    rw [mceUnscaledObjective, noiseMisfitSq, dipoleL1, hΓinv1]
    simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_one, Pi.sub_apply, hL1 z, hξ0, y, γ,
      Fintype.sum_prod_type]; ring
  have hcoord_ne : ∀ (c : ℝ) (z : Fin 1 × Fin 1 → ℝ), z ≠ (fun _ ↦ c) → z (0, 0) ≠ c :=
    fun c z hz h0 ↦ hz <| by
      ext p; rcases p with ⟨i, j⟩; rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]; exact h0
  have hMAP_min : ∀ z, z ≠ xMAP →
      mceObjective L ξstar Γξ γ y xMAP < mceObjective L ξstar Γξ γ y z := by
    intro z hz; rw [hmce_eq z, hmce_eq xMAP]
    exact strict_min_fin1_quad_abs (a := 1 / 2) (x0 := 1 / 4) (by norm_num) (by norm_num)
      (hcoord_ne (1 / 4) z hz) (by norm_num)
  have hpost_max : ∀ x, x ≠ xMAP →
      eegPosteriorDensity L ξstar Γξ (productLaplacePriorPDF 0 (fun _ ↦ γ)) y x <
        eegPosteriorDensity L ξstar Γξ (productLaplacePriorPDF 0 (fun _ ↦ γ)) y xMAP := by
    intro x hx
    let Z := ∫ x' : Fin 1 × Fin 1 → ℝ,
      eegGaussianLikelihood L ξstar Γξ x' y * productLaplacePriorPDF 0 (fun _ ↦ γ) x'
    let C := ((2 * π) ^ 1 * Γξ.det) ^ (-(1 : ℝ) / 2)
    have hCZ : 0 < C / Z := div_pos
      (Real.rpow_pos_of_pos (mul_pos (by positivity) hΓξ.det_pos) _)
      (pos_integral_likelihood_mul_prior L ξstar hΓξ y (integrable_productLaplacePriorPDF 1 1 γ)
        (productLaplacePriorPDF_pos 0 (fun _ ↦ hγ)))
    rw [eegPosteriorDensity_eq_const_mul_exp_neg_map L ξstar hΓξ _ y
        (productLaplacePriorPDF_pos 0 (fun _ ↦ hγ) x),
      eegPosteriorDensity_eq_const_mul_exp_neg_map L ξstar hΓξ _ y
        (productLaplacePriorPDF_pos 0 (fun _ ↦ hγ) xMAP),
      mul_lt_mul_iff_right₀ hCZ, Real.exp_lt_exp, neg_lt_neg_iff,
      eegMapObjective_productLaplace_eq L ξstar Γξ hγ y x,
      eegMapObjective_productLaplace_eq L ξstar Γξ hγ y xMAP, sub_lt_sub_iff_right]
    exact hMAP_min x hx
  have hPaper_min : ∀ x, x ≠ xPaper →
      mceUnscaledObjective L ξstar Γξ γ y xPaper < mceUnscaledObjective L ξstar Γξ γ y x := by
    intro x hx; rw [hunsc_eq x, hunsc_eq xPaper]
    simpa only [one_mul] using
      strict_min_fin1_quad_abs (a := 1) (x0 := 5 / 8) (by norm_num) (by norm_num)
        (hcoord_ne (5 / 8) x hx) (by norm_num)
  have hneq : xMAP ≠ xPaper := by
    intro h; have h0 := congrArg (fun f ↦ f (0, 0)) h; norm_num [xMAP, xPaper] at h0
  exact ⟨hΓξ, hγ, hpost_max, hPaper_min, hneq⟩

end StandardPriorsMNEAndMCE

section HierarchicalIASAndEM

/-- General IAS coordinate-descent monotonicity (Section 2.2, lines 213–216): alternating updates
minimizing `x ↦ J x γ₀` over `X` and `γ ↦ J x₁ γ` over `S` monotonically decrease `J`. -/
theorem ias_coordinate_descent_monotone {X Γ : Type*} (J : X → Γ → ℝ) (S : Set Γ)
    {x₀ x₁ : X} {γ₀ γ₁ : Γ} (hγ₀ : γ₀ ∈ S)
    (hx : IsMinOn (fun x ↦ J x γ₀) Set.univ x₁)
    (hγ : IsMinOn (fun γ ↦ J x₁ γ) S γ₁) :
    J x₁ γ₁ ≤ J x₁ γ₀ ∧ J x₁ γ₁ ≤ J x₀ γ₀ := by
  have hstep2 : J x₁ γ₁ ≤ J x₁ γ₀ := hγ hγ₀
  exact ⟨hstep2, hstep2.trans (hx (Set.mem_univ x₀))⟩

/-- Dual IAS coordinate-ascent monotonicity for the joint log-posterior
`log p(y ∣ x) + log p(x ∣ γ) + log p(γ)`. -/
theorem ias_coordinate_ascent_monotone {X Γ : Type*} (logLik : X → ℝ)
    (logPrior : X → Γ → ℝ) (logHyper : Γ → ℝ) (S : Set Γ)
    {x₀ x₁ : X} {γ₀ γ₁ : Γ} (hγ₀ : γ₀ ∈ S)
    (hx : IsMaxOn (fun x ↦ logLik x + logPrior x γ₀) Set.univ x₁)
    (hγ : IsMaxOn (fun γ ↦ logPrior x₁ γ + logHyper γ) S γ₁) :
    logLik x₁ + logPrior x₁ γ₁ + logHyper γ₁ ≥ logLik x₁ + logPrior x₁ γ₀ + logHyper γ₀ ∧
      logLik x₁ + logPrior x₁ γ₁ + logHyper γ₁ ≥ logLik x₀ + logPrior x₀ γ₀ + logHyper γ₀ := by
  have hstep2 : logPrior x₁ γ₀ + logHyper γ₀ ≤ logPrior x₁ γ₁ + logHyper γ₁ := hγ hγ₀
  have hstep1 : logLik x₀ + logPrior x₀ γ₀ ≤ logLik x₁ + logPrior x₁ γ₀ := hx (Set.mem_univ x₀)
  refine ⟨by linarith, by linarith⟩

/-- Conditional independence of hyperparameters `γ` and data `y` given `x`:
`(lik x * jointPrior x γ) / (∫ γ', lik x * jointPrior x γ' ∂μ) =
  jointPrior x γ / ∫ γ', jointPrior x γ' ∂μ`,
explaining why Eq. `\label{eq:EMobj}` takes expectation over `γ ∣ x̂`. -/
theorem condPosteriorGamma_eq {Γ X : Type*} [MeasurableSpace Γ] (μ : Measure Γ)
    (lik : X → ℝ) (jointPrior : X → Γ → ℝ) {x : X} (hlik : lik x ≠ 0) (γ : Γ) :
    (lik x * jointPrior x γ) / (∫ γ', lik x * jointPrior x γ' ∂μ) =
      jointPrior x γ / (∫ γ', jointPrior x γ' ∂μ) := by
  rw [integral_const_mul]; exact mul_div_mul_left _ _ hlik

/-- EM surrogate objective (`\label{eq:EMobj}`, line 224):
`Q(x; x₀) = log p(y ∣ x) + ∫ (jointPrior x₀ γ / margPrior x₀) log(jointPrior x γ) dμ(γ)`. -/
def emQFunction {Γ X : Type*} [MeasurableSpace Γ] (μ : Measure Γ)
    (lik : X → ℝ) (jointPrior : X → Γ → ℝ) (x₀ x : X) : ℝ :=
  Real.log (lik x) +
    ∫ γ, (jointPrior x₀ γ / ∫ γ', jointPrior x₀ γ' ∂μ) * Real.log (jointPrior x γ) ∂μ

theorem emQFunction_def {Γ X : Type*} [MeasurableSpace Γ] (μ : Measure Γ)
    (lik : X → ℝ) (jointPrior : X → Γ → ℝ) (x₀ x : X) :
    emQFunction μ lik jointPrior x₀ x =
      Real.log (lik x) +
        ∫ γ, (jointPrior x₀ γ / ∫ γ', jointPrior x₀ γ' ∂μ) * Real.log (jointPrior x γ) ∂μ := rfl

/-- EM minorization-maximization / KL-nonnegativity inequality:
`Q(x; x₀) - Q(x₀; x₀) ≤ log(p(y ∣ x) p(x)) - log(p(y ∣ x₀) p(x₀))`. -/
theorem emQFunction_sub_le_logJoint_sub {Γ X : Type*} [MeasurableSpace Γ] (μ : Measure Γ)
    (lik : X → ℝ) (jointPrior : X → Γ → ℝ)
    (hjoint_pos : ∀ x γ, 0 < jointPrior x γ)
    (hjoint_int : ∀ x, Integrable (fun γ ↦ jointPrior x γ) μ)
    (hlog_int : ∀ x x₀, Integrable (fun γ ↦ jointPrior x₀ γ * Real.log (jointPrior x γ)) μ)
    (x₀ x : X)
    (hm0 : 0 < ∫ γ, jointPrior x₀ γ ∂μ)
    (hm : 0 < ∫ γ, jointPrior x γ ∂μ) :
    emQFunction μ lik jointPrior x₀ x - emQFunction μ lik jointPrior x₀ x₀ ≤
      (Real.log (lik x) + Real.log (∫ γ, jointPrior x γ ∂μ)) -
        (Real.log (lik x₀) + Real.log (∫ γ, jointPrior x₀ γ ∂μ)) := by
  let margPrior (z : X) := ∫ γ, jointPrior z γ ∂μ
  let condGamma (z : X) (γ : Γ) := jointPrior z γ / margPrior z
  have hcond_int_one : ∫ γ, condGamma x₀ γ ∂μ = 1 := by
    simp only [condGamma, div_eq_mul_inv, integral_mul_const]; exact mul_inv_cancel₀ hm0.ne'
  have hcond_int : Integrable (condGamma x₀) μ := by
    simp only [condGamma, div_eq_mul_inv]; exact (hjoint_int x₀).mul_const _
  have hqlog_int : ∀ z, Integrable (fun γ ↦ condGamma x₀ γ * Real.log (jointPrior z γ)) μ := by
    intro z
    have hfun : (fun γ ↦ condGamma x₀ γ * Real.log (jointPrior z γ)) =
        fun γ ↦ (margPrior x₀)⁻¹ * (jointPrior x₀ γ * Real.log (jointPrior z γ)) := by
      funext γ; dsimp [condGamma]; ring
    rw [hfun]; exact (hlog_int z x₀).const_mul _
  have hpt : ∀ γ, condGamma x₀ γ * Real.log (condGamma x γ / condGamma x₀ γ) ≤
      condGamma x γ - condGamma x₀ γ := fun γ ↦ by
    have hc0 : 0 < condGamma x₀ γ := div_pos (hjoint_pos x₀ γ) hm0
    have hc : 0 < condGamma x γ := div_pos (hjoint_pos x γ) hm
    have hmul := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hc hc0)) hc0.le
    rw [mul_sub, mul_div_cancel₀ _ hc0.ne', mul_one] at hmul; exact hmul
  have hlog_eq : ∀ γ, condGamma x₀ γ * Real.log (condGamma x γ / condGamma x₀ γ) =
      (condGamma x₀ γ * Real.log (jointPrior x γ) -
        condGamma x₀ γ * Real.log (jointPrior x₀ γ)) -
        condGamma x₀ γ * (Real.log (margPrior x) - Real.log (margPrior x₀)) := fun γ ↦ by
    dsimp [condGamma]
    rw [Real.log_div (div_pos (hjoint_pos x γ) hm).ne' (div_pos (hjoint_pos x₀ γ) hm0).ne',
      Real.log_div (hjoint_pos x γ).ne' hm.ne', Real.log_div (hjoint_pos x₀ γ).ne' hm0.ne']
    ring
  have hint_lhs : Integrable
      (fun γ ↦ condGamma x₀ γ * Real.log (condGamma x γ / condGamma x₀ γ)) μ := by
    simp_rw [hlog_eq]; exact ((hqlog_int x).sub (hqlog_int x₀)).sub (hcond_int.mul_const _)
  have hcx_int : Integrable (condGamma x) μ := by
    simp only [condGamma, div_eq_mul_inv]; exact (hjoint_int x).mul_const _
  have hint_le := integral_mono hint_lhs (hcx_int.sub hcond_int) hpt
  have hrhs_zero : ∫ γ, (condGamma x - condGamma x₀) γ ∂μ = 0 := by
    have hsub : ∫ γ, (condGamma x - condGamma x₀) γ ∂μ =
        ∫ γ, condGamma x γ ∂μ - ∫ γ, condGamma x₀ γ ∂μ :=
      integral_sub hcx_int hcond_int
    have hcx_one : ∫ γ, condGamma x γ ∂μ = 1 := by
      simp only [condGamma, div_eq_mul_inv, integral_mul_const]; exact mul_inv_cancel₀ hm.ne'
    rw [hsub, hcx_one, hcond_int_one, sub_self]
  rw [hrhs_zero] at hint_le
  have hlhs_eq : ∫ γ, condGamma x₀ γ * Real.log (condGamma x γ / condGamma x₀ γ) ∂μ =
      (∫ γ, condGamma x₀ γ * Real.log (jointPrior x γ) ∂μ -
        ∫ γ, condGamma x₀ γ * Real.log (jointPrior x₀ γ) ∂μ) -
        (Real.log (margPrior x) - Real.log (margPrior x₀)) := by
    have hsplit : (fun γ ↦ condGamma x₀ γ * Real.log (condGamma x γ / condGamma x₀ γ)) =
        (fun γ ↦ (condGamma x₀ γ * Real.log (jointPrior x γ) -
          condGamma x₀ γ * Real.log (jointPrior x₀ γ)) -
          condGamma x₀ γ * (Real.log (margPrior x) - Real.log (margPrior x₀))) :=
      funext hlog_eq
    have h2 :
        ∫ γ, ((condGamma x₀ γ * Real.log (jointPrior x γ) -
          condGamma x₀ γ * Real.log (jointPrior x₀ γ)) -
          condGamma x₀ γ * (Real.log (margPrior x) - Real.log (margPrior x₀))) ∂μ =
        ∫ γ, (condGamma x₀ γ * Real.log (jointPrior x γ) -
          condGamma x₀ γ * Real.log (jointPrior x₀ γ)) ∂μ -
        ∫ γ, condGamma x₀ γ * (Real.log (margPrior x) - Real.log (margPrior x₀)) ∂μ :=
      integral_sub ((hqlog_int x).sub (hqlog_int x₀))
        (hcond_int.mul_const (Real.log (margPrior x) - Real.log (margPrior x₀)))
    have h1 := integral_sub (hqlog_int x) (hqlog_int x₀)
    rw [hsplit, h2, h1, integral_mul_const, hcond_int_one, one_mul]
  rw [hlhs_eq] at hint_le
  rw [emQFunction, emQFunction]
  change (Real.log (lik x) + ∫ γ, condGamma x₀ γ * Real.log (jointPrior x γ) ∂μ) -
      (Real.log (lik x₀) + ∫ γ, condGamma x₀ γ * Real.log (jointPrior x₀ γ) ∂μ) ≤
    (Real.log (lik x) + Real.log (margPrior x)) -
      (Real.log (lik x₀) + Real.log (margPrior x₀))
  linarith

/-- Any EM M-step improvement `Q(x₁; x₀) ≥ Q(x₀; x₀)` guarantees marginal log-posterior ascent. -/
theorem logJoint_le_of_emQFunction_le {Γ X : Type*} [MeasurableSpace Γ] (μ : Measure Γ)
    (lik : X → ℝ) (jointPrior : X → Γ → ℝ)
    (hjoint_pos : ∀ x γ, 0 < jointPrior x γ)
    (hjoint_int : ∀ x, Integrable (fun γ ↦ jointPrior x γ) μ)
    (hlog_int : ∀ x x₀, Integrable (fun γ ↦ jointPrior x₀ γ * Real.log (jointPrior x γ)) μ)
    {x₀ x₁ : X}
    (hm0 : 0 < ∫ γ, jointPrior x₀ γ ∂μ)
    (hm1 : 0 < ∫ γ, jointPrior x₁ γ ∂μ)
    (hQ : emQFunction μ lik jointPrior x₀ x₀ ≤ emQFunction μ lik jointPrior x₀ x₁) :
    Real.log (lik x₀) + Real.log (∫ γ, jointPrior x₀ γ ∂μ) ≤
      Real.log (lik x₁) + Real.log (∫ γ, jointPrior x₁ γ ∂μ) := by
  have hminor := emQFunction_sub_le_logJoint_sub μ lik jointPrior hjoint_pos hjoint_int hlog_int
    x₀ x₁ hm0 hm1
  linarith

/-- Exponentiated EM ascent: `lik x₀ * margPrior x₀ ≤ lik x₁ * margPrior x₁`. -/
theorem likelihood_mul_margPrior_le_of_emQFunction_le {Γ X : Type*} [MeasurableSpace Γ]
    (μ : Measure Γ) (lik : X → ℝ) (jointPrior : X → Γ → ℝ)
    (hlik_pos : ∀ x, 0 < lik x)
    (hjoint_pos : ∀ x γ, 0 < jointPrior x γ)
    (hjoint_int : ∀ x, Integrable (fun γ ↦ jointPrior x γ) μ)
    (hlog_int : ∀ x x₀, Integrable (fun γ ↦ jointPrior x₀ γ * Real.log (jointPrior x γ)) μ)
    {x₀ x₁ : X}
    (hm0 : 0 < ∫ γ, jointPrior x₀ γ ∂μ)
    (hm1 : 0 < ∫ γ, jointPrior x₁ γ ∂μ)
    (hQ : emQFunction μ lik jointPrior x₀ x₀ ≤ emQFunction μ lik jointPrior x₀ x₁) :
    lik x₀ * (∫ γ, jointPrior x₀ γ ∂μ) ≤ lik x₁ * (∫ γ, jointPrior x₁ γ ∂μ) := by
  have hlog := logJoint_le_of_emQFunction_le μ lik jointPrior hjoint_pos hjoint_int hlog_int
    hm0 hm1 hQ
  have h0 := Real.log_mul (hlik_pos x₀).ne' hm0.ne'
  have h1 := Real.log_mul (hlik_pos x₁).ne' hm1.ne'
  rw [← h0, ← h1] at hlog
  exact (Real.log_le_log_iff (mul_pos (hlik_pos x₀) hm0) (mul_pos (hlik_pos x₁) hm1)).mp hlog

end HierarchicalIASAndEM

end Papers.arxiv_2604_05913
