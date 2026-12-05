module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjiang Wu, Lihua Feng, "Rigidity and
   stability for biased cross-intersecting families", arXiv:2607.26871,
   https://arxiv.org/abs/2607.26871. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basis
public import Papers.arxiv_2607_26871.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Tensor-Product Semidefinite Matrices and Operator Identities

One-coordinate $2 \times 2$ matrices on `Bool`, subset-indexed tensor-product operators on
`Finset ι`, mode eigenvalues, and the intertwining, measure-orthogonality, transpose-symmetry,
support, nonnegativity, and rank-one projection identities in `arXiv:2607.26871`
(`arXiv:2607.26871v1`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_26871.coordSqrtOdds`, `Papers.arxiv_2607_26871.coordA`,
  `Papers.arxiv_2607_26871.coordD`, `Papers.arxiv_2607_26871.coordV`,
  `Papers.arxiv_2607_26871.coordDelta`: single-coordinate square-root odds and $2 \times 2$
  matrices $A_{ij}^{(\ell)}, D_{ij}^{(\ell)}, V_i^{(\ell)}, \Delta_i^{(\ell)}$ on `Bool`.
- `Papers.arxiv_2607_26871.tensorProdMat`: subset-indexed tensor product
  $\bigotimes_{\ell \in \iota} M^{(\ell)}$ on `Finset ι`, with multiplicativity, transpose
  compatibility, diagonal specialization, and identity preservation.
- `Papers.arxiv_2607_26871.sdpA`, `Papers.arxiv_2607_26871.sdpD`,
  `Papers.arxiv_2607_26871.sdpV`, `Papers.arxiv_2607_26871.sdpDelta`,
  `Papers.arxiv_2607_26871.allOnesMat`, `Papers.arxiv_2607_26871.sdpEigenval`,
  `Papers.arxiv_2607_26871.sdpRho`: subset-indexed operators $A_{ij}, D_{ij}, V_i, \Delta_i$,
  all-ones matrix $J$, diagonal mode eigenvalues $\lambda_{ij}(T)$, and odds products
  $\rho_{\mathbf{r}}(T)$.
- `Papers.arxiv_2607_26871.sdpA_mul_sdpV`,
  `Papers.arxiv_2607_26871.sdpV_transpose_mul_sdpDelta_mul_sdpV`,
  `Papers.arxiv_2607_26871.sdpDelta_mul_sdpA_transpose`,
  `Papers.arxiv_2607_26871.sdpV_transpose_mul_allOnesMat`: intertwining, measure-orthogonality,
  transpose symmetry, and rank-one projection identities.

## Source correspondence

- `Rigidity_and_stability.tex` (`arXiv:2607.26871v1`):
  - Section 3.1: one-coordinate and tensor-product matrices
    (lines 3036–3146),  (lines 3148–3324), and mode-eigenvalue
    bounds used in  (lines 3452–3725).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_26871

open scoped Matrix

/-! ### One-coordinate matrices on `Bool` -/

/-- Coordinate square-root odds $c = \sqrt{r / (1 - r)}$. -/
def coordSqrtOdds (r : ℝ) : ℝ := Real.sqrt (r / (1 - r))

/-- Unfolding equation for `coordSqrtOdds`. -/
theorem coordSqrtOdds_def (r : ℝ) : coordSqrtOdds r = Real.sqrt (r / (1 - r)) := by rfl

/-- Positivity of `coordSqrtOdds r` for $r \in (0, 1)$. -/
theorem coordSqrtOdds_pos {r : ℝ} (hr : r ∈ Set.Ioo 0 1) : 0 < coordSqrtOdds r :=
  Real.sqrt_pos.mpr (div_pos hr.1 (sub_pos.mpr hr.2))

/-- Nonvanishing of `coordSqrtOdds r` for $r \in (0, 1)$. -/
theorem coordSqrtOdds_ne_zero {r : ℝ} (hr : r ∈ Set.Ioo 0 1) : coordSqrtOdds r ≠ 0 :=
  (coordSqrtOdds_pos hr).ne'

/-- Square identity $(c(r))^2 = r / (1 - r)$ for $r \in [0, 1)$. -/
theorem sq_coordSqrtOdds {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    coordSqrtOdds r ^ 2 = r / (1 - r) :=
  Real.sq_sqrt (div_nonneg hr0 (sub_pos.mpr hr1).le)

/-- Monotonicity and upper bound for coordinate odds $r / (1 - r)$ when $0 < r \le t < 1/2$. -/
theorem odds_bounds {r t : ℝ} (hr0 : 0 < r) (hrt : r ≤ t) (ht : t < 1 / 2) :
    0 < r / (1 - r) ∧ r / (1 - r) ≤ t / (1 - t) ∧ t / (1 - t) < 1 := by
  have h1r : 0 < 1 - r := by linarith
  have h1t : 0 < 1 - t := by linarith
  exact ⟨div_pos hr0 h1r, (div_le_div_iff₀ h1r h1t).mpr (by nlinarith),
    (div_lt_one h1t).mpr (by linarith)⟩

/-- Single-coordinate $2 \times 2$ transition matrix $A_{ij}^{(\ell)}$ on `Bool`. -/
def coordA (r₁ r₂ : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of fun b₁ b₂ ↦ if b₁ then (if b₂ then 0 else 1)
    else (if b₂ then r₂ / (1 - r₁) else 1 - r₂ / (1 - r₁))

/-- Unfolding equation for `coordA`. -/
theorem coordA_def (r₁ r₂ : ℝ) :
    coordA r₁ r₂ = Matrix.of fun b₁ b₂ ↦ if b₁ then (if b₂ then 0 else 1)
      else (if b₂ then r₂ / (1 - r₁) else 1 - r₂ / (1 - r₁)) := by rfl

/-- Entry evaluation of `coordA`. -/
@[simp, grind =] theorem coordA_apply (r₁ r₂ : ℝ) (b₁ b₂ : Bool) :
    coordA r₁ r₂ b₁ b₂ = if b₁ then (if b₂ then 0 else 1)
      else (if b₂ then r₂ / (1 - r₁) else 1 - r₂ / (1 - r₁)) := by rfl

/-- Single-coordinate $2 \times 2$ diagonal eigenvalue matrix $D_{ij}^{(\ell)}$ on `Bool`. -/
def coordD (r₁ r₂ : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of fun b₁ b₂ ↦ if b₁ then (if b₂ then -coordSqrtOdds r₁ * coordSqrtOdds r₂ else 0)
    else (if b₂ then 0 else 1)

/-- Unfolding equation for `coordD`. -/
theorem coordD_def (r₁ r₂ : ℝ) :
    coordD r₁ r₂ = Matrix.of fun b₁ b₂ ↦
      if b₁ then (if b₂ then -coordSqrtOdds r₁ * coordSqrtOdds r₂ else 0)
      else (if b₂ then 0 else 1) := by rfl

/-- Entry evaluation of `coordD`. -/
@[simp, grind =] theorem coordD_apply (r₁ r₂ : ℝ) (b₁ b₂ : Bool) :
    coordD r₁ r₂ b₁ b₂ = if b₁ then (if b₂ then -coordSqrtOdds r₁ * coordSqrtOdds r₂ else 0)
      else (if b₂ then 0 else 1) := by rfl

/-- Single-coordinate $2 \times 2$ Fourier basis matrix $V_i^{(\ell)}$ on `Bool`. -/
def coordV (r : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of fun b₁ b₂ ↦ if b₁ then (if b₂ then -1 / coordSqrtOdds r else 1)
    else (if b₂ then coordSqrtOdds r else 1)

/-- Unfolding equation for `coordV`. -/
theorem coordV_def (r : ℝ) :
    coordV r = Matrix.of fun b₁ b₂ ↦ if b₁ then (if b₂ then -1 / coordSqrtOdds r else 1)
      else (if b₂ then coordSqrtOdds r else 1) := by rfl

/-- Entry evaluation of `coordV`. -/
@[simp, grind =] theorem coordV_apply (r : ℝ) (b₁ b₂ : Bool) :
    coordV r b₁ b₂ = if b₁ then (if b₂ then -1 / coordSqrtOdds r else 1)
      else (if b₂ then coordSqrtOdds r else 1) := by rfl

/-- Single-coordinate $2 \times 2$ diagonal measure matrix $\Delta_i^{(\ell)}$ on `Bool`. -/
def coordDelta (r : ℝ) : Matrix Bool Bool ℝ :=
  Matrix.of fun b₁ b₂ ↦ if b₁ then (if b₂ then r else 0) else (if b₂ then 0 else 1 - r)

/-- Unfolding equation for `coordDelta`. -/
theorem coordDelta_def (r : ℝ) :
    coordDelta r = Matrix.of fun b₁ b₂ ↦
      if b₁ then (if b₂ then r else 0) else (if b₂ then 0 else 1 - r) := by rfl

/-- Entry evaluation of `coordDelta`. -/
@[simp, grind =] theorem coordDelta_apply (r : ℝ) (b₁ b₂ : Bool) :
    coordDelta r b₁ b₂ = if b₁ then (if b₂ then r else 0) else (if b₂ then 0 else 1 - r) := by rfl

private lemma one_sub_mul_sq_coordSqrtOdds {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    (1 - r) * coordSqrtOdds r ^ 2 = r := by
  rw [sq_coordSqrtOdds hr.1.le hr.2, mul_div_cancel₀ r (sub_pos.mpr hr.2).ne']

private lemma coordA_mul_coordV {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1) (hr₂ : r₂ ∈ Set.Ioo 0 1) :
    coordA r₁ r₂ * coordV r₂ = coordV r₁ * coordD r₁ r₂ := by
  have h1 : 1 - r₁ ≠ 0 := (sub_pos.mpr hr₁.2).ne'
  have hc₁ := coordSqrtOdds_ne_zero hr₁
  have hc₂ := coordSqrtOdds_ne_zero hr₂
  have hsq₁ := one_sub_mul_sq_coordSqrtOdds hr₁
  have hsq₂ := one_sub_mul_sq_coordSqrtOdds hr₂
  ext b₁ b₂; cases b₁ <;> cases b₂ <;> simp [Matrix.mul_apply]
  · field_simp [h1, hc₂]; nlinarith
  · field_simp [hc₁]

private lemma coordV_transpose_mul_coordDelta_mul_coordV {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    (coordV r)ᵀ * coordDelta r * coordV r = 1 := by
  have hc := coordSqrtOdds_ne_zero hr
  have hsq := one_sub_mul_sq_coordSqrtOdds hr
  have hsq2 : (1 - r) * coordSqrtOdds r ^ 4 = r * coordSqrtOdds r ^ 2 := by
    linear_combination coordSqrtOdds r ^ 2 * hsq
  ext b₁ b₂; cases b₁ <;> cases b₂ <;> simp [Matrix.mul_apply]
  · field_simp [hc]; linarith
  · field_simp [hc]; linarith
  · field_simp [hc]; linarith

private lemma coordDelta_mul_coordA_eq_of_ne_one {r₁ r₂ : ℝ} (hr₁ : r₁ ≠ 1) (b₁ b₂ : Bool) :
    (coordDelta r₁ * coordA r₁ r₂) b₁ b₂ =
      if b₁ then (if b₂ then 0 else r₁) else (if b₂ then r₂ else 1 - r₁ - r₂) := by
  have h1 : 1 - r₁ ≠ 0 := sub_ne_zero.mpr hr₁.symm
  cases b₁ <;> cases b₂ <;> simp [Matrix.mul_apply] <;> field_simp [h1]

private lemma coordDelta_mul_coordA_transpose {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1)
    (hr₂ : r₂ ∈ Set.Ioo 0 1) :
    (coordDelta r₁ * coordA r₁ r₂)ᵀ = coordDelta r₂ * coordA r₂ r₁ := by
  ext b₁ b₂
  rw [Matrix.transpose_apply, coordDelta_mul_coordA_eq_of_ne_one hr₁.2.ne,
    coordDelta_mul_coordA_eq_of_ne_one hr₂.2.ne]
  cases b₁ <;> cases b₂ <;> simp; ring

/-! ### Subset-indexed tensor products and semidefinite operators -/

section TensorOperators
variable {ι : Type*} [Fintype ι]

/-- Subset-indexed tensor product $\bigotimes_{\ell \in \iota} M^{(\ell)}$ of single-coordinate
`Bool × Bool` matrices. -/
def tensorProdMat (M : ι → Matrix Bool Bool ℝ) : Matrix (Finset ι) (Finset ι) ℝ :=
  by classical exact Matrix.of fun S T ↦ ∏ ℓ : ι, M ℓ (decide (ℓ ∈ S)) (decide (ℓ ∈ T))

/-- Unfolding equation for `tensorProdMat`. -/
theorem tensorProdMat_def (M : ι → Matrix Bool Bool ℝ) :
    tensorProdMat M = (by
      classical exact Matrix.of fun S T ↦ ∏ ℓ : ι, M ℓ (decide (ℓ ∈ S)) (decide (ℓ ∈ T))) := by
  rfl

/-- Entry evaluation of `tensorProdMat`. -/
@[simp, grind =] theorem tensorProdMat_apply [DecidableEq ι]
    (M : ι → Matrix Bool Bool ℝ) (S T : Finset ι) :
    tensorProdMat M S T = ∏ ℓ : ι, M ℓ (decide (ℓ ∈ S)) (decide (ℓ ∈ T)) := by
  rw [tensorProdMat_def, Matrix.of_apply]
  exact Finset.prod_congr rfl fun ℓ _ ↦ by
    by_cases hS : ℓ ∈ S <;> by_cases hT : ℓ ∈ T <;> simp [hS, hT]

/-- Multiplicativity of `tensorProdMat` under matrix multiplication. -/
theorem tensorProdMat_mul (M N : ι → Matrix Bool Bool ℝ) :
    tensorProdMat M * tensorProdMat N = tensorProdMat fun ℓ ↦ M ℓ * N ℓ := by
  classical
  ext S T
  simp only [Matrix.mul_apply, tensorProdMat_apply, ← Finset.prod_mul_distrib]
  rw [← Equiv.sum_comp boolToFinsetEquiv
    (fun U ↦ ∏ ℓ : ι, M ℓ (decide (ℓ ∈ S)) (decide (ℓ ∈ U)) *
      N ℓ (decide (ℓ ∈ U)) (decide (ℓ ∈ T)))]
  have hmem : ∀ (ω : ι → Bool) (ℓ : ι), decide (ℓ ∈ boolToFinsetEquiv ω) = ω ℓ :=
    fun ω ℓ ↦ by simp
  simp_rw [hmem]
  exact (Fintype.prod_sum fun ℓ b ↦ M ℓ (decide (ℓ ∈ S)) b * N ℓ b (decide (ℓ ∈ T))).symm

/-- Transpose compatibility of `tensorProdMat`. -/
theorem tensorProdMat_transpose (M : ι → Matrix Bool Bool ℝ) :
    (tensorProdMat M)ᵀ = tensorProdMat fun ℓ ↦ (M ℓ)ᵀ := by
  classical ext S T; simp

/-- Tensor product of coordinatewise diagonal matrices on `Bool`. -/
theorem tensorProdMat_diagonal [DecidableEq ι] (d : ι → Bool → ℝ) :
    tensorProdMat (fun ℓ ↦ Matrix.diagonal (d ℓ)) =
      Matrix.diagonal fun S : Finset ι ↦ ∏ ℓ : ι, d ℓ (decide (ℓ ∈ S)) := by
  ext S T; rw [tensorProdMat_apply]
  by_cases hST : S = T
  · subst hST; simp
  · rw [Matrix.diagonal_apply_ne _ hST]
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ¬ (ℓ ∈ S ↔ ℓ ∈ T) := by
      by_contra hall; push Not at hall; exact hST (Finset.ext hall)
    refine Finset.prod_eq_zero (Finset.mem_univ ℓ) ?_
    by_cases hS : ℓ ∈ S <;> by_cases hT : ℓ ∈ T <;> simp_all

/-- The tensor product of $2 \times 2$ identity matrices is the subset-indexed identity matrix. -/
@[simp] theorem tensorProdMat_one [DecidableEq ι] :
    tensorProdMat (fun _ : ι ↦ (1 : Matrix Bool Bool ℝ)) = 1 := by
  have h1 : (fun _ : ι ↦ (1 : Matrix Bool Bool ℝ)) =
      fun _ : ι ↦ Matrix.diagonal (fun _ : Bool ↦ (1 : ℝ)) :=
    funext fun _ ↦ Matrix.diagonal_one.symm
  rw [h1, tensorProdMat_diagonal]; simp

/-- Subset-indexed transition matrix $A_{ij} = \bigotimes_{\ell \in \iota} A_{ij}^{(\ell)}$. -/
def sdpA (r₁ r₂ : ι → ℝ) : Matrix (Finset ι) (Finset ι) ℝ :=
  tensorProdMat fun ℓ ↦ coordA (r₁ ℓ) (r₂ ℓ)

/-- Unfolding equation for `sdpA`. -/
theorem sdpA_def (r₁ r₂ : ι → ℝ) : sdpA r₁ r₂ = tensorProdMat fun ℓ ↦ coordA (r₁ ℓ) (r₂ ℓ) := by
  rfl

/-- Entry evaluation of `sdpA`. -/
theorem sdpA_apply [DecidableEq ι] (r₁ r₂ : ι → ℝ) (S T : Finset ι) :
    sdpA r₁ r₂ S T = ∏ ℓ : ι, coordA (r₁ ℓ) (r₂ ℓ) (decide (ℓ ∈ S)) (decide (ℓ ∈ T)) := by
  rw [sdpA_def, tensorProdMat_apply]

/-- Subset-indexed diagonal eigenvalue matrix $D_{ij}$. -/
def sdpD (r₁ r₂ : ι → ℝ) : Matrix (Finset ι) (Finset ι) ℝ :=
  tensorProdMat fun ℓ ↦ coordD (r₁ ℓ) (r₂ ℓ)

/-- Unfolding equation for `sdpD`. -/
theorem sdpD_def (r₁ r₂ : ι → ℝ) : sdpD r₁ r₂ = tensorProdMat fun ℓ ↦ coordD (r₁ ℓ) (r₂ ℓ) := by
  rfl

/-- Entry evaluation of `sdpD`. -/
theorem sdpD_apply [DecidableEq ι] (r₁ r₂ : ι → ℝ) (S T : Finset ι) :
    sdpD r₁ r₂ S T = ∏ ℓ : ι, coordD (r₁ ℓ) (r₂ ℓ) (decide (ℓ ∈ S)) (decide (ℓ ∈ T)) := by
  rw [sdpD_def, tensorProdMat_apply]

/-- Subset-indexed Fourier basis matrix $V_i = \bigotimes_{\ell \in \iota} V_i^{(\ell)}$. -/
def sdpV (r : ι → ℝ) : Matrix (Finset ι) (Finset ι) ℝ :=
  tensorProdMat fun ℓ ↦ coordV (r ℓ)

/-- Unfolding equation for `sdpV`. -/
theorem sdpV_def (r : ι → ℝ) : sdpV r = tensorProdMat fun ℓ ↦ coordV (r ℓ) := by rfl

/-- Entry evaluation of `sdpV`. -/
theorem sdpV_apply [DecidableEq ι] (r : ι → ℝ) (S T : Finset ι) :
    sdpV r S T = ∏ ℓ : ι, coordV (r ℓ) (decide (ℓ ∈ S)) (decide (ℓ ∈ T)) := by
  rw [sdpV_def, tensorProdMat_apply]

/-- Subset-indexed diagonal measure matrix $\Delta_i$. -/
def sdpDelta (r : ι → ℝ) : Matrix (Finset ι) (Finset ι) ℝ :=
  tensorProdMat fun ℓ ↦ coordDelta (r ℓ)

/-- Unfolding equation for `sdpDelta`. -/
theorem sdpDelta_def (r : ι → ℝ) : sdpDelta r = tensorProdMat fun ℓ ↦ coordDelta (r ℓ) := by rfl

/-- Entry evaluation of `sdpDelta`. -/
theorem sdpDelta_apply [DecidableEq ι] (r : ι → ℝ) (S T : Finset ι) :
    sdpDelta r S T = ∏ ℓ : ι, coordDelta (r ℓ) (decide (ℓ ∈ S)) (decide (ℓ ∈ T)) := by
  rw [sdpDelta_def, tensorProdMat_apply]

end TensorOperators

/-- Subset-indexed all-ones matrix $J$ on `Finset ι`. -/
def allOnesMat {ι : Type*} : Matrix (Finset ι) (Finset ι) ℝ := Matrix.of fun _ _ ↦ 1

/-- Unfolding equation for `allOnesMat`. -/
theorem allOnesMat_def {ι : Type*} :
    (allOnesMat : Matrix (Finset ι) (Finset ι) ℝ) = Matrix.of fun _ _ ↦ 1 := by rfl

/-- Entry evaluation of `allOnesMat`. -/
@[simp, grind =] theorem allOnesMat_apply {ι : Type*} (S T : Finset ι) : allOnesMat S T = 1 := by
  rfl

/-- Symmetry of `allOnesMat` under transpose. -/
@[simp] theorem allOnesMat_transpose {ι : Type*} :
    (allOnesMat : Matrix (Finset ι) (Finset ι) ℝ)ᵀ = allOnesMat := by
  ext; simp

/-! ### Mode eigenvalues and odds products -/

/-- Diagonal mode eigenvalue
$\lambda_{ij}(T) = \prod_{\ell \in T} (-c_i^{(\ell)} c_j^{(\ell)})$. -/
def sdpEigenval {ι : Type*} (r₁ r₂ : ι → ℝ) (T : Finset ι) : ℝ :=
  ∏ ℓ ∈ T, (-coordSqrtOdds (r₁ ℓ) * coordSqrtOdds (r₂ ℓ))

/-- Unfolding equation for `sdpEigenval`. -/
theorem sdpEigenval_def {ι : Type*} (r₁ r₂ : ι → ℝ) (T : Finset ι) :
    sdpEigenval r₁ r₂ T = ∏ ℓ ∈ T, (-coordSqrtOdds (r₁ ℓ) * coordSqrtOdds (r₂ ℓ)) := by rfl

/-- Empty-mode eigenvalue $\lambda_{ij}(\emptyset) = 1$. -/
@[simp] theorem sdpEigenval_empty {ι : Type*} (r₁ r₂ : ι → ℝ) :
    sdpEigenval r₁ r₂ (∅ : Finset ι) = 1 := by simp [sdpEigenval_def]

/-- Singleton-mode eigenvalue $\lambda_{ij}(\{\ell\}) = -c_i^{(\ell)} c_j^{(\ell)}$. -/
@[simp] theorem sdpEigenval_singleton {ι : Type*} (r₁ r₂ : ι → ℝ) (ℓ : ι) :
    sdpEigenval r₁ r₂ {ℓ} = -coordSqrtOdds (r₁ ℓ) * coordSqrtOdds (r₂ ℓ) := by
  simp [sdpEigenval_def]

/-- Symmetry $\lambda_{ij}(T) = \lambda_{ji}(T)$ in the two weight vectors. -/
theorem sdpEigenval_comm {ι : Type*} (r₁ r₂ : ι → ℝ) (T : Finset ι) :
    sdpEigenval r₁ r₂ T = sdpEigenval r₂ r₁ T :=
  Finset.prod_congr rfl fun _ _ ↦ by ring

/-- Coordinatewise odds product
$\rho_{\mathbf{r}}(T) = \prod_{\ell \in T} r_\ell / (1 - r_\ell)$. -/
def sdpRho {ι : Type*} (r : ι → ℝ) (T : Finset ι) : ℝ :=
  ∏ ℓ ∈ T, (r ℓ / (1 - r ℓ))

/-- Unfolding equation for `sdpRho`. -/
theorem sdpRho_def {ι : Type*} (r : ι → ℝ) (T : Finset ι) :
    sdpRho r T = ∏ ℓ ∈ T, (r ℓ / (1 - r ℓ)) := by rfl

/-- Empty-mode odds product $\rho_{\mathbf{r}}(\emptyset) = 1$. -/
@[simp] theorem sdpRho_empty {ι : Type*} (r : ι → ℝ) :
    sdpRho r (∅ : Finset ι) = 1 := by simp [sdpRho_def]

private lemma prod_nonneg_le {α : Type*} (s : Finset α) {f g : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
          (fun x hx ↦ hfg x (Finset.mem_insert_of_mem hx)))
      (Finset.prod_nonneg fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Signed odds factorization
$\lambda_{\mathbf{r}, \mathbf{r}}(T) = (-1)^{|T|} \rho_{\mathbf{r}}(T)$. -/
theorem sdpEigenval_self_eq_sign_mul_sdpRho {ι : Type*} {r : ι → ℝ}
    (hr : ∀ ℓ, r ℓ ∈ Set.Ioo 0 1) (T : Finset ι) :
    sdpEigenval r r T = (-1 : ℝ) ^ T.card * sdpRho r T := by
  rw [sdpEigenval_def, sdpRho_def, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  have hsq := sq_coordSqrtOdds (hr ℓ).1.le (hr ℓ).2
  nlinarith

/-- Square identity $\lambda_{12}(T)^2 = \rho_1(T) \rho_2(T)$. -/
theorem sq_sdpEigenval_eq_mul_sdpRho {ι : Type*} {r₁ r₂ : ι → ℝ}
    (hr₁ : ∀ ℓ, r₁ ℓ ∈ Set.Ioo 0 1) (hr₂ : ∀ ℓ, r₂ ℓ ∈ Set.Ioo 0 1) (T : Finset ι) :
    sdpEigenval r₁ r₂ T ^ 2 = sdpRho r₁ T * sdpRho r₂ T := by
  rw [sdpEigenval_def, ← Finset.prod_pow, sdpRho_def, sdpRho_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  rw [show (-coordSqrtOdds (r₁ ℓ) * coordSqrtOdds (r₂ ℓ)) ^ 2 =
    coordSqrtOdds (r₁ ℓ) ^ 2 * coordSqrtOdds (r₂ ℓ) ^ 2 by ring,
    sq_coordSqrtOdds (hr₁ ℓ).1.le (hr₁ ℓ).2, sq_coordSqrtOdds (hr₂ ℓ).1.le (hr₂ ℓ).2]

/-- Positivity and uniform power bound for `sdpRho r T` when $0 < r_\ell \le t < 1/2$. -/
theorem sdpRho_bounds {ι : Type*} {r : ι → ℝ} {t : ℝ}
    (hr : ∀ ℓ, 0 < r ℓ ∧ r ℓ ≤ t) (ht : t < 1 / 2) (T : Finset ι) :
    0 < sdpRho r T ∧ sdpRho r T ≤ (t / (1 - t)) ^ T.card := by
  rw [sdpRho_def]
  refine ⟨Finset.prod_pos fun ℓ _ ↦ (odds_bounds (hr ℓ).1 (hr ℓ).2 ht).1, ?_⟩
  rw [← Finset.prod_const]
  exact prod_nonneg_le T (fun ℓ _ ↦ (odds_bounds (hr ℓ).1 (hr ℓ).2 ht).1.le)
    (fun ℓ _ ↦ (odds_bounds (hr ℓ).1 (hr ℓ).2 ht).2.1)

/-- Uniform contraction $|\lambda_{12}(T)| \le 1$ when $r_{1,\ell}, r_{2,\ell} \in (0, 1/2)$. -/
theorem abs_sdpEigenval_le_one {ι : Type*} {r₁ r₂ : ι → ℝ}
    (hr₁ : ∀ ℓ, r₁ ℓ ∈ Set.Ioo 0 (1 / 2)) (hr₂ : ∀ ℓ, r₂ ℓ ∈ Set.Ioo 0 (1 / 2))
    (T : Finset ι) : |sdpEigenval r₁ r₂ T| ≤ 1 := by
  have hr₁' : ∀ ℓ, r₁ ℓ ∈ Set.Ioo 0 1 := fun ℓ ↦ ⟨(hr₁ ℓ).1, by linarith [(hr₁ ℓ).2]⟩
  have hr₂' : ∀ ℓ, r₂ ℓ ∈ Set.Ioo 0 1 := fun ℓ ↦ ⟨(hr₂ ℓ).1, by linarith [(hr₂ ℓ).2]⟩
  have hle1 : ∀ {r : ι → ℝ} (_ : ∀ ℓ, r ℓ ∈ Set.Ioo 0 (1 / 2)), sdpRho r T ≤ 1 := fun {r} hr ↦ by
    rw [sdpRho_def]
    exact (prod_nonneg_le T (fun ℓ _ ↦ div_nonneg (hr ℓ).1.le (by linarith [(hr ℓ).2]))
      (fun ℓ _ ↦ ((div_lt_one (by linarith [(hr ℓ).2])).mpr
        (by linarith [(hr ℓ).2])).le)).trans_eq Finset.prod_const_one
  have h0 : 0 ≤ sdpRho r₁ T := by
    rw [sdpRho_def]
    exact Finset.prod_nonneg fun ℓ _ ↦ div_nonneg (hr₁ ℓ).1.le (by linarith [(hr₁ ℓ).2])
  have hsq : sdpEigenval r₁ r₂ T ^ 2 ≤ 1 := by
    rw [sq_sdpEigenval_eq_mul_sdpRho hr₁' hr₂']; nlinarith [hle1 hr₁, hle1 hr₂]
  exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)

/-! ### Subset-indexed operator identities -/

section OperatorIdentities
variable {ι : Type*} [Fintype ι]

/-- Identification of `sdpDelta r` with the diagonal matrix of `biasedWeight r`. -/
theorem sdpDelta_eq_diagonal [DecidableEq ι] (r : ι → ℝ) :
    sdpDelta r = Matrix.diagonal (biasedWeight r) := by
  have hc : (fun ℓ ↦ coordDelta (r ℓ)) =
      fun ℓ ↦ Matrix.diagonal (fun b : Bool ↦ if b then r ℓ else 1 - r ℓ) := by
    funext ℓ; ext b₁ b₂; cases b₁ <;> cases b₂ <;> simp [Matrix.diagonal]
  rw [sdpDelta_def, hc, tensorProdMat_diagonal]
  congr 1; funext S; rw [biasedWeight_eq_prod_ite]
  exact Finset.prod_congr rfl fun ℓ _ ↦ by by_cases h : ℓ ∈ S <;> simp [h]

/-- Diagonal entry $(\Delta_{\mathbf{r}})_{S, S} = \mu_{\mathbf{r}}(\{S\})$. -/
@[simp] theorem sdpDelta_apply_same (r : ι → ℝ) (S : Finset ι) :
    sdpDelta r S S = biasedWeight r S := by
  classical rw [sdpDelta_eq_diagonal, Matrix.diagonal_apply_eq]

/-- Symmetry of `sdpDelta r` under transpose. -/
@[simp] theorem sdpDelta_transpose (r : ι → ℝ) : (sdpDelta r)ᵀ = sdpDelta r := by
  classical rw [sdpDelta_eq_diagonal, Matrix.diagonal_transpose]

/-- Identification of `sdpD r₁ r₂` with the diagonal matrix of `sdpEigenval r₁ r₂`. -/
theorem sdpD_eq_diagonal [DecidableEq ι] (r₁ r₂ : ι → ℝ) :
    sdpD r₁ r₂ = Matrix.diagonal (sdpEigenval r₁ r₂) := by
  have hc : (fun ℓ ↦ coordD (r₁ ℓ) (r₂ ℓ)) = fun ℓ ↦
      Matrix.diagonal (fun b : Bool ↦
        if b then -coordSqrtOdds (r₁ ℓ) * coordSqrtOdds (r₂ ℓ) else 1) := by
    funext ℓ; ext b₁ b₂; cases b₁ <;> cases b₂ <;> simp [Matrix.diagonal]
  rw [sdpD_def, hc, tensorProdMat_diagonal]
  congr 1; funext T
  have h1 : (∏ ℓ : ι, (if decide (ℓ ∈ T) = true
      then -coordSqrtOdds (r₁ ℓ) * coordSqrtOdds (r₂ ℓ) else 1)) =
      ∏ ℓ : ι, if ℓ ∈ T then -coordSqrtOdds (r₁ ℓ) * coordSqrtOdds (r₂ ℓ) else 1 :=
    Finset.prod_congr rfl fun ℓ _ ↦ by by_cases h : ℓ ∈ T <;> simp [h]
  rw [h1, Finset.prod_ite_mem, Finset.univ_inter, sdpEigenval_def]

/-- Support property of $\Delta_1 A_{12}$: $(\Delta_1 A_{12})_{S, T} = 0$ whenever
$S \cap T \neq \emptyset$. -/
theorem sdpDelta_mul_sdpA_eq_zero_of_not_disjoint (r₁ r₂ : ι → ℝ) {S T : Finset ι}
    (h : ¬ Disjoint S T) : (sdpDelta r₁ * sdpA r₁ r₂) S T = 0 := by
  classical
  rw [sdpDelta_def, sdpA_def, tensorProdMat_mul, tensorProdMat_apply]
  obtain ⟨ℓ, hℓS, hℓT⟩ := Finset.not_disjoint_iff.mp h
  refine Finset.prod_eq_zero (Finset.mem_univ ℓ) ?_
  simp [hℓS, hℓT, Matrix.mul_apply]

/-- Explicit disjoint-pair entry formula for $\Delta_1 A_{12}$. -/
theorem sdpDelta_mul_sdpA_of_disjoint [DecidableEq ι] {r₁ : ι → ℝ} (hr₁ : ∀ ℓ, r₁ ℓ ≠ 1)
    (r₂ : ι → ℝ) {S T : Finset ι} (h : Disjoint S T) :
    (sdpDelta r₁ * sdpA r₁ r₂) S T =
      (∏ ℓ ∈ S, r₁ ℓ) * (∏ ℓ ∈ T, r₂ ℓ) * ∏ ℓ ∈ Finset.univ \ (S ∪ T), (1 - r₁ ℓ - r₂ ℓ) := by
  rw [sdpDelta_def, sdpA_def, tensorProdMat_mul, tensorProdMat_apply]
  have hpart₁ : S ∪ (T ∪ Finset.univ \ (S ∪ T)) = Finset.univ := by
    ext ℓ; by_cases hS : ℓ ∈ S <;> by_cases hT : ℓ ∈ T <;> simp [hS, hT]
  have hd₁ : Disjoint S (T ∪ Finset.univ \ (S ∪ T)) :=
    Finset.disjoint_union_right.mpr
      ⟨h, disjoint_sdiff_self_right.mono_left Finset.subset_union_left⟩
  have hd₂ : Disjoint T (Finset.univ \ (S ∪ T)) :=
    disjoint_sdiff_self_right.mono_left Finset.subset_union_right
  conv_lhs => rw [← hpart₁]
  rw [Finset.prod_union hd₁, Finset.prod_union hd₂, ← mul_assoc]
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun ℓ hℓS ↦ ?_
      simp [coordDelta_mul_coordA_eq_of_ne_one (hr₁ ℓ), hℓS, Finset.disjoint_left.mp h hℓS]
    · refine Finset.prod_congr rfl fun ℓ hℓT ↦ ?_
      simp [coordDelta_mul_coordA_eq_of_ne_one (hr₁ ℓ), Finset.disjoint_right.mp h hℓT, hℓT]
  · refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at hℓ
    simp [coordDelta_mul_coordA_eq_of_ne_one (hr₁ ℓ), hℓ.1, hℓ.2]

/-- Entrywise nonnegativity of $\Delta_{\mathbf{r}} A_{\mathbf{r}, \mathbf{r}}$ when
$r_\ell \in (0, 1/2)$ for every $\ell$. -/
theorem sdpDelta_mul_sdpA_self_nonneg {r : ι → ℝ} (hr : ∀ ℓ, r ℓ ∈ Set.Ioo 0 (1 / 2))
    (S T : Finset ι) : 0 ≤ (sdpDelta r * sdpA r r) S T := by
  classical
  rw [sdpDelta_def, sdpA_def, tensorProdMat_mul, tensorProdMat_apply]
  refine Finset.prod_nonneg fun ℓ _ ↦ ?_
  rw [coordDelta_mul_coordA_eq_of_ne_one (by linarith [(hr ℓ).2])]
  cases decide (ℓ ∈ S) <;> cases decide (ℓ ∈ T) <;> simp <;> linarith [(hr ℓ).1, (hr ℓ).2]

/-- Intertwining identity $A_{12} V_2 = V_1 D_{12}$. -/
theorem sdpA_mul_sdpV {r₁ r₂ : ι → ℝ} (hr₁ : ∀ ℓ, r₁ ℓ ∈ Set.Ioo 0 1)
    (hr₂ : ∀ ℓ, r₂ ℓ ∈ Set.Ioo 0 1) :
    sdpA r₁ r₂ * sdpV r₂ = sdpV r₁ * sdpD r₁ r₂ := by
  rw [sdpA_def, sdpV_def, sdpV_def, sdpD_def, tensorProdMat_mul, tensorProdMat_mul]
  exact congrArg tensorProdMat (funext fun ℓ ↦ coordA_mul_coordV (hr₁ ℓ) (hr₂ ℓ))

/-- Measure-orthogonality identity $V^{\mathsf T} \Delta V = I$. -/
theorem sdpV_transpose_mul_sdpDelta_mul_sdpV [DecidableEq ι] {r : ι → ℝ}
    (hr : ∀ ℓ, r ℓ ∈ Set.Ioo 0 1) :
    (sdpV r)ᵀ * sdpDelta r * sdpV r = 1 := by
  rw [sdpV_def, sdpDelta_def, tensorProdMat_transpose, tensorProdMat_mul, tensorProdMat_mul,
    ← tensorProdMat_one]
  exact congrArg tensorProdMat
    (funext fun ℓ ↦ coordV_transpose_mul_coordDelta_mul_coordV (hr ℓ))

/-- Right-inverse identity $V (V^{\mathsf T} \Delta) = I$ deduced from
$V^{\mathsf T} \Delta V = I$. -/
theorem sdpV_mul_transpose_mul_sdpDelta [DecidableEq ι] {r : ι → ℝ}
    (hr : ∀ ℓ, r ℓ ∈ Set.Ioo 0 1) :
    sdpV r * ((sdpV r)ᵀ * sdpDelta r) = 1 :=
  mul_eq_one_comm.mpr (sdpV_transpose_mul_sdpDelta_mul_sdpV hr)

/-- Transpose symmetry $(\Delta_1 A_{12})^{\mathsf T} = \Delta_2 A_{21}$. -/
theorem sdpDelta_mul_sdpA_transpose {r₁ r₂ : ι → ℝ} (hr₁ : ∀ ℓ, r₁ ℓ ∈ Set.Ioo 0 1)
    (hr₂ : ∀ ℓ, r₂ ℓ ∈ Set.Ioo 0 1) :
    (sdpDelta r₁ * sdpA r₁ r₂)ᵀ = sdpDelta r₂ * sdpA r₂ r₁ := by
  rw [sdpDelta_def, sdpA_def, sdpDelta_def, sdpA_def, tensorProdMat_mul, tensorProdMat_mul,
    tensorProdMat_transpose]
  exact congrArg tensorProdMat (funext fun ℓ ↦ coordDelta_mul_coordA_transpose (hr₁ ℓ) (hr₂ ℓ))

/-- Rank-one projection identity
$V_1^{\mathsf T} \Delta_1 J \Delta_2 V_2 = E_{\emptyset, \emptyset}$. -/
theorem sdpV_transpose_mul_allOnesMat [DecidableEq ι] {r₁ r₂ : ι → ℝ}
    (hr₁ : ∀ ℓ, r₁ ℓ ∈ Set.Ioo 0 1) (hr₂ : ∀ ℓ, r₂ ℓ ∈ Set.Ioo 0 1) :
    (sdpV r₁)ᵀ * sdpDelta r₁ * allOnesMat * sdpDelta r₂ * sdpV r₂ =
      Matrix.single (∅ : Finset ι) (∅ : Finset ι) 1 := by
  have hall : (allOnesMat : Matrix (Finset ι) (Finset ι) ℝ) =
      tensorProdMat (fun _ : ι ↦ Matrix.of fun _ _ : Bool ↦ (1 : ℝ)) := by ext S T; simp
  rw [sdpV_def, sdpDelta_def, hall, sdpDelta_def, sdpV_def, tensorProdMat_transpose,
    tensorProdMat_mul, tensorProdMat_mul, tensorProdMat_mul, tensorProdMat_mul]
  ext S T; rw [tensorProdMat_apply, Matrix.single_apply]
  have hcoord : ∀ ℓ : ι,
      ((coordV (r₁ ℓ))ᵀ * coordDelta (r₁ ℓ) * (Matrix.of fun _ _ : Bool ↦ (1 : ℝ)) *
        coordDelta (r₂ ℓ) * coordV (r₂ ℓ)) (decide (ℓ ∈ S)) (decide (ℓ ∈ T)) =
        if ℓ ∉ S ∧ ℓ ∉ T then 1 else 0 := fun ℓ ↦ by
    have hc₁ := coordSqrtOdds_ne_zero (hr₁ ℓ); have hc₂ := coordSqrtOdds_ne_zero (hr₂ ℓ)
    have hsq₁ := one_sub_mul_sq_coordSqrtOdds (hr₁ ℓ)
    have hsq₂ := one_sub_mul_sq_coordSqrtOdds (hr₂ ℓ)
    by_cases hS : ℓ ∈ S <;> by_cases hT : ℓ ∈ T <;> simp [hS, hT, Matrix.mul_apply]
    · field_simp [hc₁, hc₂]
      linear_combination ((1 - r₂ ℓ) * coordSqrtOdds (r₂ ℓ) ^ 2 - r₂ ℓ) * hsq₁
    · field_simp [hc₁]; linarith
    · field_simp [hc₂]; linarith
  simp_rw [hcoord]
  by_cases hST : ∅ = S ∧ ∅ = T
  · rcases hST with ⟨rfl, rfl⟩; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hST h).elim]
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ι, ¬ (ℓ ∉ S ∧ ℓ ∉ T) := by
      by_contra hall'; push Not at hall'
      exact hST ⟨(Finset.eq_empty_iff_forall_notMem.mpr fun x ↦ (hall' x).1).symm,
        (Finset.eq_empty_iff_forall_notMem.mpr fun x ↦ (hall' x).2).symm⟩
    exact Finset.prod_eq_zero (Finset.mem_univ ℓ) (ite_eq_right_iff.mpr fun h ↦ (hℓ h).elim)

end OperatorIdentities

end Papers.arxiv_2607_26871
