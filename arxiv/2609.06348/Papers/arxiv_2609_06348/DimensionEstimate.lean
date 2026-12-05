module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.StdBasis
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Levi Block Gram Factorization and Dimension Estimate

Section 4 (`\section{A dimension estimate}`) of Yun Gao, *A High-Rank Gap Theorem for Type-I Bounded
Symmetric Domains* (`arXiv:2609.06348`):

1. **Column-direction tangent matrices and block Gram matrix**: decomposing the complex tangent
   space `Matrix (Fin r) (Fin (s - r)) ℂ` into single-column tangent matrices `X_j(x)`
   (`colTangentMatrix j x`), stacking the `j`-th column differentials `L (colTangentMatrix j e_α)`
   into `stackedColDiff L j`, and assembling the `r × r` block matrix
   `𝒢_{Z₀} = leviBlockGram M₀` with `(α, β)` block `M₀ (E_{αβ})`.
2. **Gram factorization of `M₀` and dimension count**: from the Levi form
   intertwining identity `L X * (L Y)ᴴ = M₀ (X * Yᴴ)`, we obtain
   `stackedColDiff L j * (stackedColDiff L j)ᴴ = leviBlockGram M₀` for every `j : Fin (s - r)`.
   Hence `leviBlockGram M₀` is positive semidefinite of rank `g(Z₀)`, `M₀` admits the operator
   factorization `M₀ T = ∑ μ : Fin g(Z₀), A μ * T * (A μ)ᴴ` (`\eqref{eq:matrix-factorization}`),
   and the `s - r` row-image subspaces `ℰ_j = colImageSubspace L j ⊆ ℂ^{s' - r'}` are mutually
   orthogonal of dimension `g(Z₀)`, giving `g(Z₀) * (s - r) ≤ s' - r'` (`\eqref{eq:capacity}`).

## Main declarations

* `Papers.arxiv_2609_06348.colTangentMatrix`: single-column tangent matrix `X_j(x)`.
* `Papers.arxiv_2609_06348.leviBlockGram`: block matrix `[M₀(E_{αβ})]_{α, β}` indexed by
  `Fin r × Fin r'`.
* `Papers.arxiv_2609_06348.stackedColDiff`: stacked matrix `[L_j(e₁); ...; L_j(e_r)]`.
* `Papers.arxiv_2609_06348.colImageSubspace`: span `ℰ_j` of row vectors `u * L_j(x)` in
  `Fin n' → ℂ`.
* `Papers.arxiv_2609_06348.posSemidef_leviBlockGram`: positive semidefiniteness of `𝒢_{Z₀}`.
* `exists_levi_factorization_and_capacity`: full Section 4 lemma yielding positive
  semidefiniteness, the sum-of-congruences
  factorization `\eqref{eq:matrix-factorization}`, and the rank bound `\eqref{eq:capacity}`.

## Source correspondence

* Section 4, definitions of `X_j(x)`, `L_j(x)`, `E_{αβ}`, `𝒢_{Z₀}`, `\mathbf{L}_j`, `ℰ_j`, and
  Lemma, `\eqref{eq:orthogonal-L}`, `\eqref{eq:matrix-factorization}`,
  `\eqref{eq:capacity}`: `colTangentMatrix`, `leviBlockGram`, `stackedColDiff`, `colImageSubspace`,
  `exists_levi_factorization_and_capacity`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped ComplexOrder MatrixOrder

namespace Papers.arxiv_2609_06348

section DimensionEstimate

/-- Single-column tangent matrix `X_j(x)` in `Matrix (Fin r) (Fin m) ℂ` whose `j`-th column is
`x` and whose other columns vanish. -/
def colTangentMatrix {r m : ℕ} (j : Fin m) (x : Fin r → ℂ) : Matrix (Fin r) (Fin m) ℂ :=
  Matrix.of fun i k ↦ if k = j then x i else 0

/-- Definitional unfolding of `colTangentMatrix`. -/
theorem colTangentMatrix_def {r m : ℕ} (j : Fin m) (x : Fin r → ℂ) :
    colTangentMatrix j x = Matrix.of fun i k ↦ if k = j then x i else 0 := by
  rfl

@[simp, grind =]
theorem colTangentMatrix_apply {r m : ℕ} (j : Fin m) (x : Fin r → ℂ) (i : Fin r) (k : Fin m) :
    colTangentMatrix j x i k = if k = j then x i else 0 := by
  rfl

/-- Additivity of `colTangentMatrix j` in the column vector `x`. -/
theorem colTangentMatrix_add {r m : ℕ} (j : Fin m) (x y : Fin r → ℂ) :
    colTangentMatrix j (x + y) = colTangentMatrix j x + colTangentMatrix j y := by
  ext i k
  by_cases hk : k = j <;> simp [hk]

/-- Complex linearity of `colTangentMatrix j` in the column vector `x`. -/
theorem colTangentMatrix_smul {r m : ℕ} (j : Fin m) (c : ℂ) (x : Fin r → ℂ) :
    colTangentMatrix j (c • x) = c • colTangentMatrix j x := by
  ext i k
  by_cases hk : k = j <;> simp [hk]

/-- Product `X_i(x) * X_j(y)ᴴ` equals `δ_{ij} x yᴴ`. -/
theorem colTangentMatrix_mul_conjTranspose {r m : ℕ} (i j : Fin m) (x y : Fin r → ℂ) :
    colTangentMatrix i x * (colTangentMatrix j y)ᴴ =
      if i = j then Matrix.vecMulVec x (star y) else 0 := by
  classical
  ext α β
  simp only [Matrix.mul_apply, conjTranspose_apply, colTangentMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Matrix.vecMulVec_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  · simp only [hij, ↓reduceIte, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k = i
    · have hkj : k ≠ j := hki ▸ hij
      simp [hkj]
    · simp [hki]

/-- Standard-basis specialization `X_i(e_α) * X_j(e_β)ᴴ = δ_{ij} E_{αβ}`. -/
theorem colTangentMatrix_single_mul_conjTranspose {r m : ℕ} (i j : Fin m) (α β : Fin r) :
    colTangentMatrix i (Pi.single α (1 : ℂ)) * (colTangentMatrix j (Pi.single β (1 : ℂ)))ᴴ =
      if i = j then Matrix.single α β (1 : ℂ) else 0 := by
  classical
  rw [colTangentMatrix_mul_conjTranspose]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.single_eq_single_vecMulVec_single]
    ext a b
    by_cases hb : b = β <;> simp [Matrix.vecMulVec_apply, Pi.single_apply, hb]
  · simp [hij]

/-- Block Gram matrix `𝒢_{Z₀}` indexed by `(α, p), (β, q) : Fin r × Fin r'` with `(α, β)` block
`M₀ (E_{αβ})`. -/
def leviBlockGram {r r' : ℕ}
    (M₀ : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin r') ℂ) :
    Matrix (Fin r × Fin r') (Fin r × Fin r') ℂ :=
  Matrix.of fun a b ↦ M₀ (Matrix.single a.1 b.1 1) a.2 b.2

/-- Definitional unfolding of `leviBlockGram`. -/
theorem leviBlockGram_def {r r' : ℕ}
    (M₀ : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin r') ℂ) :
    leviBlockGram M₀ = Matrix.of fun a b ↦ M₀ (Matrix.single a.1 b.1 1) a.2 b.2 := by
  rfl

@[simp, grind =]
theorem leviBlockGram_apply {r r' : ℕ}
    (M₀ : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin r') ℂ)
    (a b : Fin r × Fin r') :
    leviBlockGram M₀ a b = M₀ (Matrix.single a.1 b.1 1) a.2 b.2 := by
  rfl

/-- Stacked `j`-th column differential matrix `\mathbf{L}_j` with rows indexed by
`Fin r × Fin r'` and `(α, p)`-th row given by the `p`-th row of `L (X_j(e_α))`. -/
def stackedColDiff {r m r' n' : ℕ}
    (L : Matrix (Fin r) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin n') ℂ) (j : Fin m) :
    Matrix (Fin r × Fin r') (Fin n') ℂ :=
  Matrix.of fun a k ↦ L (colTangentMatrix j (Pi.single a.1 1)) a.2 k

/-- Definitional unfolding of `stackedColDiff`. -/
theorem stackedColDiff_def {r m r' n' : ℕ}
    (L : Matrix (Fin r) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin n') ℂ) (j : Fin m) :
    stackedColDiff L j = Matrix.of fun a k ↦ L (colTangentMatrix j (Pi.single a.1 1)) a.2 k := by
  rfl

@[simp, grind =]
theorem stackedColDiff_apply {r m r' n' : ℕ}
    (L : Matrix (Fin r) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin n') ℂ) (j : Fin m)
    (a : Fin r × Fin r') (k : Fin n') :
    stackedColDiff L j a k = L (colTangentMatrix j (Pi.single a.1 1)) a.2 k := by
  rfl

/-- Block Gram factorization `\mathbf{L}_j * \mathbf{L}_jᴴ = 𝒢_{Z₀}` for every column index
`j : Fin m` under the Levi intertwining identity. -/
theorem stackedColDiff_mul_conjTranspose_eq_leviBlockGram {r m r' n' : ℕ}
    {L : Matrix (Fin r) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin n') ℂ}
    {M₀ : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin r') ℂ}
    (hInter : ∀ X Y : Matrix (Fin r) (Fin m) ℂ, L X * (L Y)ᴴ = M₀ (X * Yᴴ)) (j : Fin m) :
    stackedColDiff L j * (stackedColDiff L j)ᴴ = leviBlockGram M₀ := by
  ext ⟨α, p⟩ ⟨β, q⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, stackedColDiff_apply, leviBlockGram_apply]
  have heq : (∑ k : Fin n',
      L (colTangentMatrix j (Pi.single α 1)) p k *
        star (L (colTangentMatrix j (Pi.single β 1)) q k)) =
      (L (colTangentMatrix j (Pi.single α 1)) * (L (colTangentMatrix j (Pi.single β 1)))ᴴ) p q := by
    simp [Matrix.mul_apply, conjTranspose_apply]
  rw [heq, hInter, colTangentMatrix_single_mul_conjTranspose]
  simp

/-- Row-image subspace `ℰ_j = span { u * L_j(x) : x ∈ ℂ^r, u ∈ ℂ^{r'} } ⊆ ℂ^{n'}` associated
to column index `j : Fin m`. -/
def colImageSubspace {r m r' n' : ℕ}
    (L : Matrix (Fin r) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin n') ℂ) (j : Fin m) :
    Submodule ℂ (Fin n' → ℂ) :=
  Submodule.span ℂ
    {v | ∃ (u : Fin r' → ℂ) (x : Fin r → ℂ), v = u ᵥ* L (colTangentMatrix j x)}

/-- Definitional unfolding of `colImageSubspace`. -/
theorem colImageSubspace_def {r m r' n' : ℕ}
    (L : Matrix (Fin r) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin n') ℂ) (j : Fin m) :
    colImageSubspace L j = Submodule.span ℂ
      {v | ∃ (u : Fin r' → ℂ) (x : Fin r → ℂ), v = u ᵥ* L (colTangentMatrix j x)} := by
  rfl

/-- Every vector `u ᵥ* L (colTangentMatrix j x)` belongs to `colImageSubspace L j`. -/
theorem vecMul_colTangentMatrix_mem_colImageSubspace {r m r' n' : ℕ}
    (L : Matrix (Fin r) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin n') ℂ) (j : Fin m)
    (u : Fin r' → ℂ) (x : Fin r → ℂ) :
    u ᵥ* L (colTangentMatrix j x) ∈ colImageSubspace L j :=
  Submodule.subset_span ⟨u, x, rfl⟩

/-- `colImageSubspace L j` coincides with the row space of the stacked matrix
`stackedColDiff L j`. -/
theorem colImageSubspace_eq_range_vecMulLinear {r m r' n' : ℕ}
    (L : Matrix (Fin r) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin n') ℂ) (j : Fin m) :
    colImageSubspace L j = LinearMap.range (stackedColDiff L j).vecMulLinear := by
  classical
  refine le_antisymm ?_ ?_
  · rw [colImageSubspace_def, Submodule.span_le]
    rintro _ ⟨u, x, rfl⟩
    refine ⟨fun a : Fin r × Fin r' ↦ x a.1 * u a.2, ?_⟩
    have hx : x = ∑ α : Fin r, x α • Pi.single α (1 : ℂ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    have hX : colTangentMatrix j x = ∑ α : Fin r, x α • colTangentMatrix j (Pi.single α 1) := by
      conv_lhs => rw [hx]
      induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
      | empty =>
        ext i k; simp [colTangentMatrix_apply]
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, colTangentMatrix_add,
          colTangentMatrix_smul, ih]
    have hLX : L (colTangentMatrix j x) =
        ∑ α : Fin r, x α • L (colTangentMatrix j (Pi.single α 1)) := by
      rw [hX, map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ map_smul L (x α) _
    ext k
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, hLX, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [stackedColDiff_apply]
    ring
  · rintro _ ⟨c, rfl⟩
    have hc : c ᵥ* stackedColDiff L j =
        ∑ a : Fin r × Fin r',
          c a • ((Pi.single a.2 (1 : ℂ)) ᵥ* L (colTangentMatrix j (Pi.single a.1 1))) := by
      ext k
      simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        stackedColDiff_apply]
      refine Finset.sum_congr rfl fun ⟨α, p⟩ _ ↦ ?_
      simp [Pi.single_apply]
    rw [Matrix.vecMulLinear_apply, hc]
    exact Submodule.sum_mem _ fun a _ ↦
      Submodule.smul_mem _ _ (vecMul_colTangentMatrix_mem_colImageSubspace L j _ _)

/-- Dimension of `colImageSubspace L j` equals `(stackedColDiff L j).rank`. -/
theorem finrank_colImageSubspace_eq_rank_stackedColDiff {r m r' n' : ℕ}
    (L : Matrix (Fin r) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin n') ℂ) (j : Fin m) :
    Module.finrank ℂ (colImageSubspace L j) = (stackedColDiff L j).rank := by
  have heq : (stackedColDiff L j).vecMulLinear = (stackedColDiff L j)ᵀ.mulVecLin :=
    LinearMap.ext fun u ↦ (Matrix.mulVec_transpose (stackedColDiff L j) u).symm
  rw [colImageSubspace_eq_range_vecMulLinear, heq, ← Matrix.rank, Matrix.rank_transpose]

/-- Distinct column subspaces `colImageSubspace L i` and `colImageSubspace L j` (`i ≠ j`) are
orthogonal with respect to the standard Hermitian dot product `v ⬝ᵥ star w`. -/
theorem colImageSubspace_pairwise_orthogonal {r m r' n' : ℕ}
    {L : Matrix (Fin r) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin n') ℂ}
    {M₀ : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin r') ℂ}
    (hInter : ∀ X Y : Matrix (Fin r) (Fin m) ℂ, L X * (L Y)ᴴ = M₀ (X * Yᴴ))
    {i j : Fin m} (hij : i ≠ j) :
    ∀ v ∈ colImageSubspace L i, ∀ w ∈ colImageSubspace L j, v ⬝ᵥ star w = 0 := by
  have hgen : ∀ (u₁ : Fin r' → ℂ) (x : Fin r → ℂ) (u₂ : Fin r' → ℂ) (y : Fin r → ℂ),
      (u₁ ᵥ* L (colTangentMatrix i x)) ⬝ᵥ star (u₂ ᵥ* L (colTangentMatrix j y)) = 0 := by
    intro u₁ x u₂ y
    have hmul : L (colTangentMatrix i x) * (L (colTangentMatrix j y))ᴴ = 0 := by
      simp [hInter, colTangentMatrix_mul_conjTranspose, hij]
    rw [star_vecMul, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hmul, Matrix.vecMul_zero,
      zero_dotProduct]
  have hfirst : ∀ v ∈ colImageSubspace L i, ∀ (u₂ : Fin r' → ℂ) (y : Fin r → ℂ),
      v ⬝ᵥ star (u₂ ᵥ* L (colTangentMatrix j y)) = 0 := by
    intro v hv u₂ y
    rw [colImageSubspace_def] at hv
    refine Submodule.span_induction ?_ (zero_dotProduct _)
      (fun a b _ _ ha hb ↦ by rw [add_dotProduct, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [smul_dotProduct, ha, smul_zero]) hv
    rintro _ ⟨u₁, x, rfl⟩
    exact hgen u₁ x u₂ y
  intro v hv w hw
  rw [colImageSubspace_def] at hw
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [star_add, dotProduct_add, ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [star_smul, dotProduct_smul, ha, smul_zero]) hw
  rintro _ ⟨u₂, y, rfl⟩
  exact hfirst v hv u₂ y

/-- Positive semidefiniteness of `leviBlockGram M₀` when `r < s` and `L, M₀` satisfy the Levi form
intertwining identity. -/
theorem posSemidef_leviBlockGram {r s r' s' : ℕ} (hrs : r < s)
    {L : Matrix (Fin r) (Fin (s - r)) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin (s' - r')) ℂ}
    {M₀ : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin r') ℂ}
    (hInter : ∀ X Y : Matrix (Fin r) (Fin (s - r)) ℂ, L X * (L Y)ᴴ = M₀ (X * Yᴴ)) :
    (leviBlockGram M₀).PosSemidef := by
  let j₀ : Fin (s - r) := ⟨0, Nat.sub_pos_of_lt hrs⟩
  rw [← stackedColDiff_mul_conjTranspose_eq_leviBlockGram hInter j₀]
  exact posSemidef_self_mul_conjTranspose (stackedColDiff L j₀)

/-- **Levi block Gram factorization and capacity estimate.** Under `r < s` and the Levi
form intertwining identity `L X * (L Y)ᴴ = M₀ (X * Yᴴ)`:
1. `leviBlockGram M₀` is positive semidefinite;
2. putting `g = (leviBlockGram M₀).rank`, there exist matrices
   `A : Fin g → Matrix (Fin r') (Fin r) ℂ` such that
   `M₀ T = ∑ μ : Fin g, A μ * T * (A μ)ᴴ` for all `T : Matrix (Fin r) (Fin r) ℂ`;
3. `(leviBlockGram M₀).rank * (s - r) ≤ s' - r'`. -/
theorem exists_levi_factorization_and_capacity {r s r' s' : ℕ} (hrs : r < s)
    {L : Matrix (Fin r) (Fin (s - r)) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin (s' - r')) ℂ}
    {M₀ : Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] Matrix (Fin r') (Fin r') ℂ}
    (hInter : ∀ X Y : Matrix (Fin r) (Fin (s - r)) ℂ, L X * (L Y)ᴴ = M₀ (X * Yᴴ)) :
    (leviBlockGram M₀).PosSemidef ∧
      (∃ A : Fin (leviBlockGram M₀).rank → Matrix (Fin r') (Fin r) ℂ,
        ∀ T : Matrix (Fin r) (Fin r) ℂ,
          M₀ T = ∑ μ : Fin (leviBlockGram M₀).rank, A μ * T * (A μ)ᴴ) ∧
      (leviBlockGram M₀).rank * (s - r) ≤ s' - r' := by
  classical
  set G := leviBlockGram M₀
  set g := G.rank
  have hG_psd : G.PosSemidef := posSemidef_leviBlockGram hrs hInter
  refine ⟨hG_psd, ?_, ?_⟩
  · have hrank_le : G.rank ≤ Fintype.card (Fin g) := by simp [g]
    obtain ⟨B, hB⟩ := hG_psd.exists_eq_conjTranspose_mul_self_of_rank_le hrank_le
    let A : Fin g → Matrix (Fin r') (Fin r) ℂ :=
      fun μ ↦ Matrix.of fun p α ↦ star (B μ (α, p))
    refine ⟨A, fun T ↦ ?_⟩
    have hunit : ∀ α β : Fin r, M₀ (Matrix.single α β (1 : ℂ)) =
        ∑ μ : Fin g, A μ * Matrix.single α β (1 : ℂ) * (A μ)ᴴ := by
      intro α β
      ext p q
      have hG_entry : M₀ (Matrix.single α β (1 : ℂ)) p q = G (α, p) (β, q) := rfl
      rw [hG_entry, hB]
      simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, A, Matrix.of_apply,
        Matrix.single]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.sum_eq_single β]
      · rw [Finset.sum_eq_single α]
        · simp
        · intro a _ ha
          simp [ha.symm]
        · simp
      · intro b _ hb
        rw [Finset.sum_eq_zero fun x _ ↦ by simp [hb.symm], zero_mul]
      · simp
    calc M₀ T
        = M₀ (∑ α : Fin r, ∑ β : Fin r, T α β • Matrix.single α β (1 : ℂ)) := by
          congr 1
          conv_lhs => rw [matrix_eq_sum_single T]
          refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
          rw [smul_single, smul_eq_mul, mul_one]
      _ = ∑ α : Fin r, ∑ β : Fin r, T α β • M₀ (Matrix.single α β (1 : ℂ)) := by
          simp only [map_sum, map_smul]
      _ = ∑ α : Fin r, ∑ β : Fin r, T α β •
            (∑ μ : Fin g, A μ * Matrix.single α β (1 : ℂ) * (A μ)ᴴ) := by
          simp_rw [hunit]
      _ = ∑ μ : Fin g, ∑ α : Fin r, ∑ β : Fin r,
            T α β • (A μ * Matrix.single α β (1 : ℂ) * (A μ)ᴴ) := by
          simp only [Finset.smul_sum]
          calc ∑ α : Fin r, ∑ β : Fin r, ∑ μ : Fin g,
                  T α β • (A μ * Matrix.single α β (1 : ℂ) * (A μ)ᴴ)
              = ∑ α : Fin r, ∑ μ : Fin g, ∑ β : Fin r,
                  T α β • (A μ * Matrix.single α β (1 : ℂ) * (A μ)ᴴ) :=
                Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm
            _ = ∑ μ : Fin g, ∑ α : Fin r, ∑ β : Fin r,
                  T α β • (A μ * Matrix.single α β (1 : ℂ) * (A μ)ᴴ) :=
                Finset.sum_comm
      _ = ∑ μ : Fin g, A μ * (∑ α : Fin r, ∑ β : Fin r, T α β • Matrix.single α β (1 : ℂ)) *
            (A μ)ᴴ := by
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = ∑ μ : Fin g, A μ * T * (A μ)ᴴ := by
          refine Finset.sum_congr rfl fun μ _ ↦ ?_
          congr 2
          conv_rhs => rw [matrix_eq_sum_single T]
          refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
          rw [smul_single, smul_eq_mul, mul_one]
  · have hrank_j : ∀ j : Fin (s - r), (stackedColDiff L j).rank = g := fun j ↦ by
      rw [← Matrix.rank_self_mul_conjTranspose (stackedColDiff L j),
        stackedColDiff_mul_conjTranspose_eq_leviBlockGram hInter j]
    have hfinrank_j : ∀ j : Fin (s - r), Module.finrank ℂ (colImageSubspace L j) = g := fun j ↦ by
      rw [finrank_colImageSubspace_eq_rank_stackedColDiff, hrank_j j]
    let b : ∀ j : Fin (s - r), Module.Basis (Fin g) ℂ (colImageSubspace L j) :=
      fun j ↦ (Module.finBasis ℂ (colImageSubspace L j)).reindex (finCongr (hfinrank_j j))
    let v : Fin (s - r) × Fin g → (Fin (s' - r') → ℂ) :=
      fun p ↦ ((b p.1 p.2 : colImageSubspace L p.1) : Fin (s' - r') → ℂ)
    have hv_li : LinearIndependent ℂ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc p
      let w : Fin (s - r) → (Fin (s' - r') → ℂ) :=
        fun j ↦ ∑ μ : Fin g, c (j, μ) • v (j, μ)
      have hw_mem : ∀ j : Fin (s - r), w j ∈ colImageSubspace L j := fun j ↦
        Submodule.sum_mem _ fun μ _ ↦ Submodule.smul_mem _ _ (b j μ).2
      have hsum_w : ∑ j : Fin (s - r), w j = 0 := by
        simpa only [w, Fintype.sum_prod_type] using hc
      have hw_zero : ∀ j : Fin (s - r), w j = 0 := fun j ↦ by
        have hdot : (∑ i : Fin (s - r), w i) ⬝ᵥ star (w j) = 0 := by
          rw [hsum_w, zero_dotProduct]
        rw [sum_dotProduct, Finset.sum_eq_single j] at hdot
        · rw [dotProduct_comm] at hdot
          exact dotProduct_star_self_eq_zero.mp hdot
        · intro i _ hij
          exact colImageSubspace_pairwise_orthogonal hInter hij (w i) (hw_mem i) (w j) (hw_mem j)
        · simp
      have hcomb : ((∑ μ : Fin g, c (p.1, μ) • b p.1 μ : colImageSubspace L p.1) :
          Fin (s' - r') → ℂ) = 0 := by
        simpa [w, v] using hw_zero p.1
      have hzero_sub : ∑ μ : Fin g, c (p.1, μ) • b p.1 μ = 0 := Subtype.ext hcomb
      exact (Fintype.linearIndependent_iff.mp (b p.1).linearIndependent) _ hzero_sub p.2
    have hcard := hv_li.fintype_card_le_finrank
    simp only [Fintype.card_prod, Fintype.card_fin, Module.finrank_pi] at hcard
    simpa [Nat.mul_comm] using hcard

end DimensionEstimate

end Papers.arxiv_2609_06348
