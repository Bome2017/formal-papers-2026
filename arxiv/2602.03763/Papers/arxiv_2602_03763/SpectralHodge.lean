module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Hudoba de Badyn, Tyler Summers,
   "Optimizing Weighted Hodge Laplacian Flows on Simplicial Complexes", arXiv:2602.03763 (v1),
   https://arxiv.org/abs/2602.03763, DOI: https://doi.org/10.1109/CDC57313.2025.11312795.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03763.Defs

/-!
# Spectral Properties and Numerical Hodge Decomposition of Weighted Hodge Laplacians

Formalization of Section III of Hudoba de Badyn and Summers (2026), *Optimizing Weighted Hodge
Laplacian Flows on Simplicial Complexes* (`arXiv:2602.03763v1`):

- **Theorem 4** (`thr:1`): spectral separation and lifting properties of `L_k^d`, `L_k^u`, and
  `L_k` (including the sharp eigenspace decomposition repair for Part 3 when `L_k^d` and `L_k^u`
  share a nonzero eigenvalue).
- **Theorem 5** (`thm:hodge_decomp`): the three-way `W_k`-orthogonal weighted Hodge decomposition
  `C_k(K, ℝ) = Im(∂_k^†) ⊕ ker(L_k) ⊕ Im(∂_{k+1})`, bridged directly to
  `AbstractSimplicialComplex.existsUnique_hodge_decomposition`.
- **Theorem 6** (`thm:num_hodge_decomp`): three-way equivalence between weighted Hodge
  decompositions, weighted Laplacian linear systems (`L_{k-1}^u α = ∂_k s`,
  `L_{k+1}^d β = ∂_{k+1}^† s`), and weighted least-squares problems (with the repaired operator
  indices).

## Main declarations

- `Papers.arxiv_2602_03763.upLaplacian_mulVec_eq_zero_of_down_eigenvector`,
  `downLaplacian_mulVec_eq_zero_of_up_eigenvector`,
  `weightedInner_eq_zero_of_down_up_eigenvector` (Theorem 4, Part 1).
- `Papers.arxiv_2602_03763.downLaplacian_coboundary_eigenvector`,
  `coboundary_ne_zero_of_up_eigenvector` (Theorem 4, Part 2).
- `Papers.arxiv_2602_03763.hodge_eigenvector_of_down`, `hodge_eigenvector_of_up`,
  `hodge_eigenvector_decomp`, `hodge_eigenvector_either_or_of_disjoint_spectrum`
  (Theorem 4, Part 3, repaired).
- `Papers.arxiv_2602_03763.hodge_nonzero_eigenvalue_iff` (Theorem 4, Part 4).
- `Papers.arxiv_2602_03763.mem_ker_hodgeLaplacian_zero_iff`,
  `mem_ker_hodgeLaplacian_succ_iff`, `existsUnique_weightedHodgeDecomposition_zero`,
  `existsUnique_weightedHodgeDecomposition_succ`, `exists_weightedHodgeDecomposition_succ`
  (Theorem 5).
- `Papers.arxiv_2602_03763.weightedHodgeDecomposition_tfae`,
  `weightedHodgeDecomposition_zero_tfae`, `exists_leastSquares_hodgeDecomposition`
  (Theorem 6, repaired).
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2602_03763

universe u

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
  [Finite (TauCeti.SetLike.Face K)]

/-! ### Theorem 4 (`thr:1`): Spectral Properties of Weighted Hodge Laplacians -/

section Theorem4

/-- If `L_k^d u = μ • u` with `μ ≠ 0`, then `L_k^u u = 0`. -/
theorem upLaplacian_mulVec_eq_zero_of_down_eigenvector
    (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ)
    {u : K.RealizationCell k → ℝ} {μ : ℝ} (hμ : μ ≠ 0)
    (hu : downLaplacian K w k *ᵥ u = μ • u) :
    upLaplacian K w k *ᵥ u = 0 := by
  have h1 : μ • (upLaplacian K w k *ᵥ u) = 0 := by
    calc
      μ • (upLaplacian K w k *ᵥ u) = upLaplacian K w k *ᵥ (μ • u) :=
        (Matrix.mulVec_smul _ _ _).symm
      _ = upLaplacian K w k *ᵥ (downLaplacian K w k *ᵥ u) := by rw [hu]
      _ = (upLaplacian K w k * downLaplacian K w k) *ᵥ u := Matrix.mulVec_mulVec _ _ _
      _ = 0 := by rw [upLaplacian_mul_downLaplacian, Matrix.zero_mulVec]
  exact (smul_eq_zero.mp h1).resolve_left hμ

/-- If `L_k^u v = ν • v` with `ν ≠ 0`, then `L_k^d v = 0`. -/
theorem downLaplacian_mulVec_eq_zero_of_up_eigenvector
    {w : ∀ n : ℕ, K.RealizationCell n → ℝ} (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    {v : K.RealizationCell k → ℝ} {ν : ℝ} (hν : ν ≠ 0)
    (hv : upLaplacian K w k *ᵥ v = ν • v) :
    downLaplacian K w k *ᵥ v = 0 := by
  have h1 : ν • (downLaplacian K w k *ᵥ v) = 0 := by
    calc
      ν • (downLaplacian K w k *ᵥ v) = downLaplacian K w k *ᵥ (ν • v) :=
        (Matrix.mulVec_smul _ _ _).symm
      _ = downLaplacian K w k *ᵥ (upLaplacian K w k *ᵥ v) := by rw [hv]
      _ = (downLaplacian K w k * upLaplacian K w k) *ᵥ v := Matrix.mulVec_mulVec _ _ _
      _ = 0 := by rw [downLaplacian_mul_upLaplacian K hw k, Matrix.zero_mulVec]
  exact (smul_eq_zero.mp h1).resolve_left hν

/-- **Theorem 4, Part 1** (`thr:1`): eigenvectors associated with nonzero eigenvalues of `L_k^d`
and `L_k^u` are orthogonal with respect to the weighted cochain inner product `(·, ·)_{W_k}`. -/
theorem weightedInner_eq_zero_of_down_up_eigenvector
    {w : ∀ n : ℕ, K.RealizationCell n → ℝ} (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    {u v : K.RealizationCell k → ℝ} {μ ν : ℝ} (hμ : μ ≠ 0) (hν : ν ≠ 0)
    (hu : downLaplacian K w k *ᵥ u = μ • u) (hv : upLaplacian K w k *ᵥ v = ν • v) :
    weightedInner K w k u v = 0 := by
  have hu0 : upLaplacian K w k *ᵥ u = 0 :=
    upLaplacian_mulVec_eq_zero_of_down_eigenvector K w k hμ hu
  have hprod : ν * weightedInner K w k u v = 0 := by
    calc
      ν * weightedInner K w k u v = weightedInner K w k u (ν • v) :=
        (weightedInner_smul_right K w k ν u v).symm
      _ = weightedInner K w k u (upLaplacian K w k *ᵥ v) := by rw [hv]
      _ = weightedInner K w k (upLaplacian K w k *ᵥ u) v :=
        (weightedInner_upLaplacian_symm K hw k u v).symm
      _ = 0 := by rw [hu0, weightedInner_zero_left]
  exact (mul_eq_zero.mp hprod).resolve_left hν

/-- **Theorem 4, Part 2** (`thr:1`, eigenvalue equation): if `L_n^u v = μ • v`, then
`L_{n+1}^d (B_{n+1}^T v) = μ • (B_{n+1}^T v)`. -/
theorem downLaplacian_coboundary_eigenvector
    (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (n : ℕ)
    {v : K.RealizationCell n → ℝ} {μ : ℝ} (hv : upLaplacian K w n *ᵥ v = μ • v) :
    downLaplacian K w (n + 1) *ᵥ (coboundaryMatrix K n *ᵥ v) =
      μ • (coboundaryMatrix K n *ᵥ v) := by
  calc
    downLaplacian K w (n + 1) *ᵥ (coboundaryMatrix K n *ᵥ v)
        = (coboundaryMatrix K n * weightedBoundaryMatrix K w n) *ᵥ (coboundaryMatrix K n *ᵥ v) :=
          rfl
    _ = coboundaryMatrix K n *ᵥ
          ((weightedBoundaryMatrix K w n * coboundaryMatrix K n) *ᵥ v) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    _ = coboundaryMatrix K n *ᵥ (upLaplacian K w n *ᵥ v) := rfl
    _ = coboundaryMatrix K n *ᵥ (μ • v) := by rw [hv]
    _ = μ • (coboundaryMatrix K n *ᵥ v) := Matrix.mulVec_smul _ _ _

/-- **Theorem 4, Part 2** (`thr:1`, nonvanishing for `μ ≠ 0`): if `L_n^u v = μ • v` with
`μ ≠ 0` and `v ≠ 0`, then `B_{n+1}^T v ≠ 0`, so `B_{n+1}^T v` is a genuine eigenvector of
`L_{n+1}^d` with eigenvalue `μ`. -/
theorem coboundary_ne_zero_of_up_eigenvector
    (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (n : ℕ)
    {v : K.RealizationCell n → ℝ} {μ : ℝ} (hμ : μ ≠ 0) (hv0 : v ≠ 0)
    (hv : upLaplacian K w n *ᵥ v = μ • v) :
    coboundaryMatrix K n *ᵥ v ≠ 0 := by
  intro hzero
  have h1 : μ • v = 0 := by
    rw [← hv, upLaplacian_def, ← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero]
  exact hv0 ((smul_eq_zero.mp h1).resolve_left hμ)

/-- Every eigenvector of `L_k^d` with nonzero eigenvalue `μ` is an eigenvector of `L_k` with the
same eigenvalue `μ`. -/
theorem hodge_eigenvector_of_down (w : ∀ n : ℕ, K.RealizationCell n → ℝ) (k : ℕ)
    {u : K.RealizationCell k → ℝ} {μ : ℝ} (hμ : μ ≠ 0)
    (hu : downLaplacian K w k *ᵥ u = μ • u) :
    hodgeLaplacianMatrix K w k *ᵥ u = μ • u := by
  rw [hodgeLaplacianMatrix_def, Matrix.add_mulVec,
    upLaplacian_mulVec_eq_zero_of_down_eigenvector K w k hμ hu, hu, zero_add]

/-- Every eigenvector of `L_k^u` with nonzero eigenvalue `μ` is an eigenvector of `L_k` with the
same eigenvalue `μ`. -/
theorem hodge_eigenvector_of_up {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    {v : K.RealizationCell k → ℝ} {μ : ℝ} (hμ : μ ≠ 0)
    (hv : upLaplacian K w k *ᵥ v = μ • v) :
    hodgeLaplacianMatrix K w k *ᵥ v = μ • v := by
  rw [hodgeLaplacianMatrix_def, Matrix.add_mulVec,
    downLaplacian_mulVec_eq_zero_of_up_eigenvector K hw k hμ hv, hv, add_zero]

/-- **Theorem 4, Part 3** (`thr:1`, sharp repaired eigenspace decomposition): every `μ`-eigenvector
`x` of `L_k` with `μ ≠ 0` decomposes uniquely into a `W_k`-orthogonal sum `x = u + v` where
`L_k^d u = μ • u`, `L_k^u u = 0`, `L_k^u v = μ • v`, and `L_k^d v = 0`. -/
theorem hodge_eigenvector_decomp {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    {x : K.RealizationCell k → ℝ} {μ : ℝ} (hμ : μ ≠ 0)
    (hx : hodgeLaplacianMatrix K w k *ᵥ x = μ • x) :
    ∃! p : (K.RealizationCell k → ℝ) × (K.RealizationCell k → ℝ),
      x = p.1 + p.2 ∧
      downLaplacian K w k *ᵥ p.1 = μ • p.1 ∧
      upLaplacian K w k *ᵥ p.1 = 0 ∧
      upLaplacian K w k *ᵥ p.2 = μ • p.2 ∧
      downLaplacian K w k *ᵥ p.2 = 0 ∧
      weightedInner K w k p.1 p.2 = 0 := by
  let u : K.RealizationCell k → ℝ := μ⁻¹ • (downLaplacian K w k *ᵥ x)
  let v : K.RealizationCell k → ℝ := μ⁻¹ • (upLaplacian K w k *ᵥ x)
  have hsum : x = u + v := by
    have hadd : u + v = μ⁻¹ • (hodgeLaplacianMatrix K w k *ᵥ x) := by
      dsimp [u, v]
      rw [← smul_add, hodgeLaplacianMatrix_def, Matrix.add_mulVec, add_comm]
    rw [hadd, hx, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have hu_up : upLaplacian K w k *ᵥ u = 0 := by
    dsimp [u]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, upLaplacian_mul_downLaplacian,
      Matrix.zero_mulVec, smul_zero]
  have hv_dn : downLaplacian K w k *ᵥ v = 0 := by
    dsimp [v]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, downLaplacian_mul_upLaplacian K hw k,
      Matrix.zero_mulVec, smul_zero]
  have hu_dn : downLaplacian K w k *ᵥ u = μ • u := by
    have h1 : downLaplacian K w k *ᵥ x = downLaplacian K w k *ᵥ u := by
      conv_lhs => rw [hsum]
      rw [Matrix.mulVec_add, hv_dn, add_zero]
    rw [← h1]
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ hμ, one_smul]
  have hv_up : upLaplacian K w k *ᵥ v = μ • v := by
    have h1 : upLaplacian K w k *ᵥ x = upLaplacian K w k *ᵥ v := by
      conv_lhs => rw [hsum]
      rw [Matrix.mulVec_add, hu_up, zero_add]
    rw [← h1]
    dsimp [v]
    rw [smul_smul, mul_inv_cancel₀ hμ, one_smul]
  have horth : weightedInner K w k u v = 0 :=
    weightedInner_eq_zero_of_down_up_eigenvector K hw k hμ hμ hu_dn hv_up
  refine ⟨(u, v), ⟨hsum, hu_dn, hu_up, hv_up, hv_dn, horth⟩, ?_⟩
  rintro ⟨u', v'⟩ ⟨hsum', hu'_dn, _, hv'_up, hv'_dn, _⟩
  have hu_eq : u' = u := by
    have hdn : downLaplacian K w k *ᵥ x = μ • u' := by
      rw [hsum', Matrix.mulVec_add, hu'_dn, hv'_dn, add_zero]
    dsimp [u]
    rw [hdn, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have hv_eq : v' = v := by
    dsimp only at hsum'
    have h1 : u' + v' = u' + v := by rw [← hsum', hsum, hu_eq]
    exact add_left_cancel h1
  exact Prod.ext hu_eq hv_eq

/-- **Theorem 4, Part 3** (`thr:1`, disjoint-spectrum specialization): if `μ ≠ 0` is not
simultaneously an eigenvalue of both `L_k^d` and `L_k^u`, then every `μ`-eigenvector of `L_k` is an
eigenvector of either `L_k^d` or `L_k^u`. -/
theorem hodge_eigenvector_either_or_of_disjoint_spectrum
    {w : ∀ n : ℕ, K.RealizationCell n → ℝ} (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    {x : K.RealizationCell k → ℝ} {μ : ℝ} (hμ : μ ≠ 0)
    (hdisj : ¬ ((∃ u ≠ 0, downLaplacian K w k *ᵥ u = μ • u) ∧
      (∃ v ≠ 0, upLaplacian K w k *ᵥ v = μ • v)))
    (hx : hodgeLaplacianMatrix K w k *ᵥ x = μ • x) :
    downLaplacian K w k *ᵥ x = μ • x ∨ upLaplacian K w k *ᵥ x = μ • x := by
  obtain ⟨⟨u, v⟩, ⟨hsum, hu_dn, _, hv_up, _, _⟩, _⟩ :=
    hodge_eigenvector_decomp K hw k hμ hx
  by_cases hu0 : u = 0
  · right
    rw [hsum, hu0, zero_add]
    exact hv_up
  · by_cases hv0 : v = 0
    · left
      rw [hsum, hv0, add_zero]
      exact hu_dn
    · exact absurd ⟨⟨u, hu0, hu_dn⟩, ⟨v, hv0, hv_up⟩⟩ hdisj

/-- **Theorem 4, Part 4** (`thr:1`): the nonzero eigenvalues of `L_k` are precisely the union of
the nonzero eigenvalues of `L_k^d` and `L_k^u`. -/
theorem hodge_nonzero_eigenvalue_iff {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) {μ : ℝ} (hμ : μ ≠ 0) :
    (∃ x ≠ 0, hodgeLaplacianMatrix K w k *ᵥ x = μ • x) ↔
      (∃ u ≠ 0, downLaplacian K w k *ᵥ u = μ • u) ∨
        (∃ v ≠ 0, upLaplacian K w k *ᵥ v = μ • v) := by
  constructor
  · rintro ⟨x, hx0, hx⟩
    obtain ⟨⟨u, v⟩, ⟨hsum, hu_dn, _, hv_up, _, _⟩, _⟩ :=
      hodge_eigenvector_decomp K hw k hμ hx
    by_cases hu0 : u = 0
    · right
      refine ⟨v, ?_, hv_up⟩
      intro hv0
      exact hx0 (by rw [hsum, hu0, hv0, add_zero])
    · exact Or.inl ⟨u, hu0, hu_dn⟩
  · rintro (⟨u, hu0, hu⟩ | ⟨v, hv0, hv⟩)
    · exact ⟨u, hu0, hodge_eigenvector_of_down K w k hμ hu⟩
    · exact ⟨v, hv0, hodge_eigenvector_of_up K hw k hμ hv⟩

end Theorem4

/-! ### Theorem 5 (`thm:hodge_decomp`): Weighted Hodge Decomposition -/

section Theorem5

/-- Kernel characterization in degree `0`: `L_0 s = 0 ↔ B_1^T s = 0`. -/
theorem mem_ker_hodgeLaplacian_zero_iff {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (s : K.RealizationCell 0 → ℝ) :
    hodgeLaplacianMatrix K w 0 *ᵥ s = 0 ↔ coboundaryMatrix K 0 *ᵥ s = 0 := by
  constructor
  · intro h
    have he := weightedInner_hodgeLaplacian_zero_self K hw s
    rw [h, weightedInner_zero_left] at he
    exact (weightedNormSq_eq_zero_iff K hw 1 _).mp he.symm
  · intro h
    rw [hodgeLaplacianMatrix_def, downLaplacian_zero, add_zero, upLaplacian_def,
      ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

/-- Kernel characterization in positive degree:
`L_{n+1} s = 0 ↔ ∂_{n+1} s = 0 ∧ ∂_{n+2}^† s = 0`. -/
theorem mem_ker_hodgeLaplacian_succ_iff {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ) (s : K.RealizationCell (n + 1) → ℝ) :
    hodgeLaplacianMatrix K w (n + 1) *ᵥ s = 0 ↔
      weightedBoundaryMatrix K w n *ᵥ s = 0 ∧ coboundaryMatrix K (n + 1) *ᵥ s = 0 := by
  constructor
  · intro h
    have he := weightedInner_hodgeLaplacian_succ_self K hw n s
    rw [h, weightedInner_zero_left] at he
    have h1 := weightedNormSq_nonneg K hw (n + 2) (coboundaryMatrix K (n + 1) *ᵥ s)
    have h2 := weightedNormSq_nonneg K hw n (weightedBoundaryMatrix K w n *ᵥ s)
    have hz1 : weightedNormSq K w (n + 2) (coboundaryMatrix K (n + 1) *ᵥ s) = 0 := by linarith
    have hz2 : weightedNormSq K w n (weightedBoundaryMatrix K w n *ᵥ s) = 0 := by linarith
    exact ⟨(weightedNormSq_eq_zero_iff K hw n _).mp hz2,
      (weightedNormSq_eq_zero_iff K hw (n + 2) _).mp hz1⟩
  · rintro ⟨hbd, hcb⟩
    rw [hodgeLaplacianMatrix_def, Matrix.add_mulVec, upLaplacian_def, downLaplacian_succ_def,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcb, hbd, Matrix.mulVec_zero,
      Matrix.mulVec_zero, add_zero]

/-- Pairwise `W_{n+1}`-orthogonality of `Im(∂_{n+1}^†)` and `Im(∂_{n+2})`. -/
theorem weightedInner_coboundary_weightedBoundary_eq_zero
    {w : ∀ n : ℕ, K.RealizationCell n → ℝ} (hw : K.IsPositiveSimplicialWeight w) (n : ℕ)
    (α : K.RealizationCell n → ℝ) (β : K.RealizationCell (n + 2) → ℝ) :
    weightedInner K w (n + 1) (coboundaryMatrix K n *ᵥ α)
      (weightedBoundaryMatrix K w (n + 1) *ᵥ β) = 0 := by
  rw [weightedInner_coboundaryMatrix_left K hw n, Matrix.mulVec_mulVec,
    weightedBoundaryMatrix_mul_succ K hw n, Matrix.zero_mulVec, weightedInner_zero_right]

/-- Pairwise `W_{n+1}`-orthogonality of `Im(∂_{n+1}^†)` and `ker(L_{n+1})`. -/
theorem weightedInner_coboundary_harmonic_eq_zero
    {w : ∀ n : ℕ, K.RealizationCell n → ℝ} (hw : K.IsPositiveSimplicialWeight w) (n : ℕ)
    (α : K.RealizationCell n → ℝ) {h : K.RealizationCell (n + 1) → ℝ}
    (hh : hodgeLaplacianMatrix K w (n + 1) *ᵥ h = 0) :
    weightedInner K w (n + 1) (coboundaryMatrix K n *ᵥ α) h = 0 := by
  have hbd := ((mem_ker_hodgeLaplacian_succ_iff K hw n h).mp hh).1
  rw [weightedInner_coboundaryMatrix_left K hw n, hbd, weightedInner_zero_right]

/-- Pairwise `W_k`-orthogonality of `ker(L_k)` and `Im(∂_{k+1})`. -/
theorem weightedInner_harmonic_weightedBoundary_eq_zero
    {w : ∀ n : ℕ, K.RealizationCell n → ℝ} (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    {h : K.RealizationCell k → ℝ} (hh : hodgeLaplacianMatrix K w k *ᵥ h = 0)
    (β : K.RealizationCell (k + 1) → ℝ) :
    weightedInner K w k h (weightedBoundaryMatrix K w k *ᵥ β) = 0 := by
  rw [← weightedInner_coboundaryMatrix_left K hw k]
  have hcb : coboundaryMatrix K k *ᵥ h = 0 := by
    cases k with
    | zero => exact (mem_ker_hodgeLaplacian_zero_iff K hw h).mp hh
    | succ n => exact ((mem_ker_hodgeLaplacian_succ_iff K hw n h).mp hh).2
  rw [hcb, weightedInner_zero_left]

private lemma weightedBoundary_from_hilbert {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    (u : K.HilbertChain (k + 1)) :
    invSqrtWeightMatrix K w k *ᵥ
        (fun d ↦ K.weightedBoundary (isPositiveSimplicialWeight_invSimplicialWeight K hw) k u d) =
      weightedBoundaryMatrix K w k *ᵥ
        (invSqrtWeightMatrix K w (k + 1) *ᵥ fun e ↦ u e) := by
  have hwe : ∀ d : K.RealizationCell k,
      K.weightedBoundary (isPositiveSimplicialWeight_invSimplicialWeight K hw) k u d =
        ((invSqrtWeightMatrix K w k * incidenceMatrix K k * sqrtWeightMatrix K w (k + 1)) *ᵥ
          fun e ↦ u e) d := by
    intro d
    have h1 := congrArg (fun f ↦ f d)
      (K.weightScaleEquiv_weightedBoundary
        (isPositiveSimplicialWeight_invSimplicialWeight K hw) k u)
    rw [K.weightScaleEquiv_apply] at h1
    have hsqrt_inv : ∀ m (c : K.RealizationCell m),
        (Real.sqrt (invSimplicialWeight K w m c))⁻¹ = Real.sqrt (w m c) := fun m c ↦ by
      rw [invSimplicialWeight_apply, Real.sqrt_inv, inv_inv]
    rw [hsqrt_inv k d] at h1
    have hscale :
        K.weightScaleEquiv (isPositiveSimplicialWeight_invSimplicialWeight K hw) (k + 1) u =
          Finsupp.equivFunOnFinite.symm (fun c ↦ Real.sqrt (w (k + 1) c) * u c) := by
      ext c
      simp [K.weightScaleEquiv_apply]
    rw [hscale, ← incidenceMatrix_mulVec_eq_boundary K k] at h1
    have hpos : Real.sqrt (w k d) ≠ 0 := (Real.sqrt_pos.mpr (hw k d)).ne'
    have hmul :
        K.weightedBoundary (isPositiveSimplicialWeight_invSimplicialWeight K hw) k u d =
          (Real.sqrt (w k d))⁻¹ *
            (incidenceMatrix K k *ᵥ fun c ↦ Real.sqrt (w (k + 1) c) * u c) d := by
      apply mul_left_cancel₀ hpos
      rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul, h1]
    rw [hmul, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      invSqrtWeightMatrix_def, sqrtWeightMatrix_def, Matrix.mulVec_diagonal]
    congr 2
    ext c
    simp [Matrix.mulVec_diagonal]
  have hfun :
      (fun d ↦ K.weightedBoundary (isPositiveSimplicialWeight_invSimplicialWeight K hw) k u d) =
        (invSqrtWeightMatrix K w k * incidenceMatrix K k * sqrtWeightMatrix K w (k + 1)) *ᵥ
          fun e ↦ u e := funext hwe
  rw [hfun, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  rw [weightedBoundaryMatrix_def]
  calc
    invSqrtWeightMatrix K w k *
        (invSqrtWeightMatrix K w k * incidenceMatrix K k * sqrtWeightMatrix K w (k + 1))
      = (invSqrtWeightMatrix K w k * invSqrtWeightMatrix K w k) *
          incidenceMatrix K k * sqrtWeightMatrix K w (k + 1) := by
          simp only [Matrix.mul_assoc]
    _ = invWeightMatrix K w k * incidenceMatrix K k *
          (weightMatrix K w (k + 1) * invSqrtWeightMatrix K w (k + 1)) := by
          rw [invSqrtWeightMatrix_mul_self K hw k,
            weightMatrix_mul_invSqrtWeightMatrix K hw (k + 1)]
    _ = invWeightMatrix K w k * incidenceMatrix K k * weightMatrix K w (k + 1) *
          invSqrtWeightMatrix K w (k + 1) := by
          simp only [Matrix.mul_assoc]

private lemma adjoint_weightedBoundary_from_hilbert {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ)
    (v : K.HilbertChain n) :
    invSqrtWeightMatrix K w (n + 1) *ᵥ (fun d ↦
        ContinuousLinearMap.adjoint
          (K.weightedBoundary (isPositiveSimplicialWeight_invSimplicialWeight K hw) n) v d) =
      coboundaryMatrix K n *ᵥ (invSqrtWeightMatrix K w n *ᵥ fun e ↦ v e) := by
  have hfun :
      (fun d ↦ ContinuousLinearMap.adjoint
          (K.weightedBoundary (isPositiveSimplicialWeight_invSimplicialWeight K hw) n) v d) =
        (sqrtWeightMatrix K w (n + 1) * (incidenceMatrix K n)ᵀ * invSqrtWeightMatrix K w n) *ᵥ
          fun e ↦ v e := by
    ext c
    let e : K.HilbertChain (n + 1) := K.hilbertBasis (n + 1) c
    have h1 :
        ContinuousLinearMap.adjoint
            (K.weightedBoundary (isPositiveSimplicialWeight_invSimplicialWeight K hw) n) v c =
          ⟪K.weightedBoundary (isPositiveSimplicialWeight_invSimplicialWeight K hw) n e, v⟫_ℝ := by
      rw [← K.inner_hilbertBasis_left (n + 1) c, ContinuousLinearMap.adjoint_inner_right]
    rw [h1, lp.inner_eq_tsum, tsum_fintype]
    have he : ∀ d : K.RealizationCell n,
        K.weightedBoundary (isPositiveSimplicialWeight_invSimplicialWeight K hw) n e d =
          (invSqrtWeightMatrix K w n * incidenceMatrix K n * sqrtWeightMatrix K w (n + 1)) d c := by
      intro d
      have hwb := weightedBoundary_from_hilbert K hw n e
      have hmul :
          (fun d' ↦
              K.weightedBoundary (isPositiveSimplicialWeight_invSimplicialWeight K hw) n e d') =
            sqrtWeightMatrix K w n *ᵥ (invSqrtWeightMatrix K w n *ᵥ fun d' ↦
              K.weightedBoundary (isPositiveSimplicialWeight_invSimplicialWeight K hw) n e d') := by
        rw [Matrix.mulVec_mulVec, sqrtWeightMatrix_mul_invSqrtWeightMatrix K hw n,
          Matrix.one_mulVec]
      have hmul_d :
          K.weightedBoundary (isPositiveSimplicialWeight_invSimplicialWeight K hw) n e d =
            (sqrtWeightMatrix K w n *ᵥ (weightedBoundaryMatrix K w n *ᵥ
              (invSqrtWeightMatrix K w (n + 1) *ᵥ fun e' ↦ e e'))) d := by
        rw [← hwb]
        exact congrFun hmul d
      rw [hmul_d, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have hfe : (fun c' ↦ e c') = Pi.single c (1 : ℝ) := by
        ext c'
        by_cases h : c' = c
        · subst h; simp [e]
        · simp [e, h]
      rw [hfe, Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
      refine congrFun (congrFun ?_ d) c
      rw [weightedBoundaryMatrix_def]
      calc
        sqrtWeightMatrix K w n *
            (invWeightMatrix K w n * incidenceMatrix K n * weightMatrix K w (n + 1)) *
              invSqrtWeightMatrix K w (n + 1)
          = (sqrtWeightMatrix K w n * invWeightMatrix K w n) * incidenceMatrix K n *
              (weightMatrix K w (n + 1) * invSqrtWeightMatrix K w (n + 1)) := by
              simp only [Matrix.mul_assoc]
        _ = invSqrtWeightMatrix K w n * incidenceMatrix K n * sqrtWeightMatrix K w (n + 1) := by
              rw [sqrtWeightMatrix_mul_invWeightMatrix K hw n,
                weightMatrix_mul_invSqrtWeightMatrix K hw (n + 1)]
    have htrans :
        sqrtWeightMatrix K w (n + 1) * (incidenceMatrix K n)ᵀ * invSqrtWeightMatrix K w n =
          (invSqrtWeightMatrix K w n * incidenceMatrix K n * sqrtWeightMatrix K w (n + 1))ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, sqrtWeightMatrix_transpose,
        invSqrtWeightMatrix_transpose, Matrix.mul_assoc]
    rw [htrans]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun d _ ↦ by rw [he d, mul_comm]
  rw [hfun, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  rw [coboundaryMatrix_def]
  calc
    invSqrtWeightMatrix K w (n + 1) *
        (sqrtWeightMatrix K w (n + 1) * (incidenceMatrix K n)ᵀ * invSqrtWeightMatrix K w n)
      = (invSqrtWeightMatrix K w (n + 1) * sqrtWeightMatrix K w (n + 1)) *
          (incidenceMatrix K n)ᵀ * invSqrtWeightMatrix K w n := by
          simp only [Matrix.mul_assoc]
    _ = (incidenceMatrix K n)ᵀ * invSqrtWeightMatrix K w n := by
          rw [invSqrtWeightMatrix_mul_sqrtWeightMatrix K hw (n + 1), Matrix.one_mul]

/-- **Theorem 5** (`thm:hodge_decomp`, degree `0`): every `0`-chain `s` decomposes uniquely as
`s = s_H + ∂_1 s^1` with `s_H ∈ ker(L_0)` and `∂_1 s^1 ∈ Im(∂_1)`. -/
theorem existsUnique_weightedHodgeDecomposition_zero
    {w : ∀ n : ℕ, K.RealizationCell n → ℝ} (hw : K.IsPositiveSimplicialWeight w)
    (s : K.RealizationCell 0 → ℝ) :
    ∃! t :
      LinearMap.ker (hodgeLaplacianMatrix K w 0).mulVecLin ×
        LinearMap.range (weightedBoundaryMatrix K w 0).mulVecLin,
      s = t.1.1 + t.2.1 := by
  let x : K.HilbertChain 0 := ⟨sqrtWeightMatrix K w 0 *ᵥ s, Memℓp.all _⟩
  obtain ⟨⟨⟨b, hb⟩, ⟨h, hh⟩, ⟨c, hc⟩⟩, hx_eq, _⟩ :=
    K.existsUnique_hodge_decomposition (isPositiveSimplicialWeight_invSimplicialWeight K hw) 0 x
  have hc0 : c = 0 := by
    rcases hc with ⟨u, rfl⟩
    simp
  subst hc0
  rw [add_zero] at hx_eq
  rcases hb with ⟨u, rfl⟩
  let s_H : K.RealizationCell 0 → ℝ := invSqrtWeightMatrix K w 0 *ᵥ fun d ↦ h d
  let s_u : K.RealizationCell 0 → ℝ :=
    weightedBoundaryMatrix K w 0 *ᵥ (invSqrtWeightMatrix K w 1 *ᵥ fun e ↦ u e)
  have hh_ker : s_H ∈ LinearMap.ker (hodgeLaplacianMatrix K w 0).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hL : K.hodgeLaplacian (isPositiveSimplicialWeight_invSimplicialWeight K hw) 0 h = 0 :=
      (K.mem_harmonicSubspace_iff _ 0).mp hh
    have hsym : symmHodgeLaplacian K w 0 *ᵥ (fun d ↦ h d) = 0 := by
      ext d
      rw [symmHodgeLaplacian_mulVec_eq_hodgeLaplacian K hw 0 h d, hL]
      rfl
    dsimp [s_H]
    rw [hodgeLaplacianMatrix_eq_conj_symm K hw 0, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mul_assoc, sqrtWeightMatrix_mul_invSqrtWeightMatrix K hw 0, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, hsym, Matrix.mulVec_zero]
  have hs_eq : s = s_H + s_u := by
    have h1 : invSqrtWeightMatrix K w 0 *ᵥ (fun d ↦ x d) =
        (invSqrtWeightMatrix K w 0 *ᵥ fun d ↦ h d) +
          (invSqrtWeightMatrix K w 0 *ᵥ fun d ↦
            K.weightedBoundary (isPositiveSimplicialWeight_invSimplicialWeight K hw) 0 u d) := by
      rw [← Matrix.mulVec_add]
      congr 1
      ext d
      have hd := congrArg (fun f : K.HilbertChain 0 ↦ f d) hx_eq
      simp only [lp.coeFn_add, Pi.add_apply, ContinuousLinearMap.coe_coe] at hd ⊢
      linarith
    have hx_left : invSqrtWeightMatrix K w 0 *ᵥ (fun d ↦ x d) = s := by
      change invSqrtWeightMatrix K w 0 *ᵥ (sqrtWeightMatrix K w 0 *ᵥ s) = s
      rw [Matrix.mulVec_mulVec, invSqrtWeightMatrix_mul_sqrtWeightMatrix K hw 0, Matrix.one_mulVec]
    rw [hx_left, weightedBoundary_from_hilbert K hw 0 u] at h1
    exact h1
  refine ⟨(⟨s_H, hh_ker⟩, ⟨s_u, ⟨_, rfl⟩⟩), hs_eq, ?_⟩
  rintro ⟨⟨h', hh'⟩, ⟨u', hu'⟩⟩ hs'
  rcases hu' with ⟨β', rfl⟩
  have hdiff : h' - s_H = weightedBoundaryMatrix K w 0 *ᵥ
      ((invSqrtWeightMatrix K w 1 *ᵥ fun e ↦ u e) - β') := by
    rw [Matrix.mulVec_sub]
    ext d
    have hd := congrFun (hs_eq.symm.trans hs') d
    simp only [Pi.add_apply, Pi.sub_apply, Matrix.mulVecLin_apply, s_u] at hd ⊢
    linarith
  have hker_diff : hodgeLaplacianMatrix K w 0 *ᵥ (h' - s_H) = 0 := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hh' hh_ker
    rw [Matrix.mulVec_sub, hh', hh_ker, sub_self]
  have horth : weightedNormSq K w 0 (h' - s_H) = 0 := by
    rw [weightedNormSq_def]
    conv_rhs => rw [← weightedInner_harmonic_weightedBoundary_eq_zero K hw 0 hker_diff
      ((invSqrtWeightMatrix K w 1 *ᵥ fun e ↦ u e) - β')]
    rw [← hdiff]
  have hh_eq : h' = s_H := sub_eq_zero.mp ((weightedNormSq_eq_zero_iff K hw 0 _).mp horth)
  have hu_eq : weightedBoundaryMatrix K w 0 *ᵥ β' = s_u := by
    have hthis := hs_eq.symm.trans hs'
    dsimp only at hthis
    rw [Matrix.mulVecLin_apply, hh_eq] at hthis
    exact (add_left_cancel hthis).symm
  exact Prod.ext (Subtype.ext hh_eq) (Subtype.ext hu_eq)

/-- **Theorem 5** (`thm:hodge_decomp`, positive degree): the space `C_{n+1}(K, ℝ)` decomposes as
the `W_{n+1}`-orthogonal direct sum `Im(∂_{n+1}^†) ⊕ ker(L_{n+1}) ⊕ Im(∂_{n+2})`, so every
signal `s` has a unique decomposition `s = s_d + s_H + s_u` into these three subspaces. -/
theorem existsUnique_weightedHodgeDecomposition_succ
    {w : ∀ n : ℕ, K.RealizationCell n → ℝ} (hw : K.IsPositiveSimplicialWeight w) (n : ℕ)
    (s : K.RealizationCell (n + 1) → ℝ) :
    ∃! t :
      LinearMap.range (coboundaryMatrix K n).mulVecLin ×
        LinearMap.ker (hodgeLaplacianMatrix K w (n + 1)).mulVecLin ×
        LinearMap.range (weightedBoundaryMatrix K w (n + 1)).mulVecLin,
      s = t.1.1 + t.2.1.1 + t.2.2.1 := by
  let x : K.HilbertChain (n + 1) := ⟨sqrtWeightMatrix K w (n + 1) *ᵥ s, Memℓp.all _⟩
  obtain ⟨⟨⟨b, hb⟩, ⟨h, hh⟩, ⟨c, hc⟩⟩, hx_eq, _⟩ :=
    K.existsUnique_hodge_decomposition
      (isPositiveSimplicialWeight_invSimplicialWeight K hw) (n + 1) x
  rcases hb with ⟨u, rfl⟩
  rcases hc with ⟨v, rfl⟩
  let s_d : K.RealizationCell (n + 1) → ℝ :=
    coboundaryMatrix K n *ᵥ (invSqrtWeightMatrix K w n *ᵥ fun e ↦ v e)
  let s_H : K.RealizationCell (n + 1) → ℝ := invSqrtWeightMatrix K w (n + 1) *ᵥ fun d ↦ h d
  let s_u : K.RealizationCell (n + 1) → ℝ :=
    weightedBoundaryMatrix K w (n + 1) *ᵥ (invSqrtWeightMatrix K w (n + 2) *ᵥ fun e ↦ u e)
  have hh_ker : s_H ∈ LinearMap.ker (hodgeLaplacianMatrix K w (n + 1)).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hL :
        K.hodgeLaplacian (isPositiveSimplicialWeight_invSimplicialWeight K hw) (n + 1) h = 0 :=
      (K.mem_harmonicSubspace_iff _ (n + 1)).mp hh
    have hsym : symmHodgeLaplacian K w (n + 1) *ᵥ (fun d ↦ h d) = 0 := by
      ext d
      rw [symmHodgeLaplacian_mulVec_eq_hodgeLaplacian K hw (n + 1) h d, hL]
      rfl
    dsimp [s_H]
    rw [hodgeLaplacianMatrix_eq_conj_symm K hw (n + 1), Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mul_assoc, sqrtWeightMatrix_mul_invSqrtWeightMatrix K hw (n + 1), Matrix.mul_one,
      ← Matrix.mulVec_mulVec, hsym, Matrix.mulVec_zero]
  have hs_eq : s = s_d + s_H + s_u := by
    have h1 : invSqrtWeightMatrix K w (n + 1) *ᵥ (fun d ↦ x d) =
        (invSqrtWeightMatrix K w (n + 1) *ᵥ fun d ↦
          ContinuousLinearMap.adjoint
            (K.weightedBoundary (isPositiveSimplicialWeight_invSimplicialWeight K hw) n) v d) +
        (invSqrtWeightMatrix K w (n + 1) *ᵥ fun d ↦ h d) +
        (invSqrtWeightMatrix K w (n + 1) *ᵥ fun d ↦
          K.weightedBoundary
            (isPositiveSimplicialWeight_invSimplicialWeight K hw) (n + 1) u d) := by
      rw [← Matrix.mulVec_add, ← Matrix.mulVec_add]
      congr 1
      ext d
      have hd := congrArg (fun f : K.HilbertChain (n + 1) ↦ f d) hx_eq
      simp only [lp.coeFn_add, Pi.add_apply, ContinuousLinearMap.coe_coe,
        K.weightedOutBoundary_succ] at hd ⊢
      rw [hd, add_comm (_ + _), add_comm _ (h d), ← add_assoc]
      rfl
    have hx_left : invSqrtWeightMatrix K w (n + 1) *ᵥ (fun d ↦ x d) = s := by
      change invSqrtWeightMatrix K w (n + 1) *ᵥ (sqrtWeightMatrix K w (n + 1) *ᵥ s) = s
      rw [Matrix.mulVec_mulVec, invSqrtWeightMatrix_mul_sqrtWeightMatrix K hw (n + 1),
        Matrix.one_mulVec]
    rw [hx_left, adjoint_weightedBoundary_from_hilbert K hw n v,
      weightedBoundary_from_hilbert K hw (n + 1) u] at h1
    exact h1
  refine ⟨(⟨s_d, ⟨_, rfl⟩⟩, ⟨s_H, hh_ker⟩, ⟨s_u, ⟨_, rfl⟩⟩), hs_eq, ?_⟩
  rintro ⟨⟨d', hd'⟩, ⟨h', hh'⟩, ⟨u', hu'⟩⟩ hs'
  rcases hd' with ⟨α', rfl⟩
  rcases hu' with ⟨β', rfl⟩
  let δα := α' - (invSqrtWeightMatrix K w n *ᵥ fun e ↦ v e)
  let δh := h' - s_H
  let δβ := β' - (invSqrtWeightMatrix K w (n + 2) *ᵥ fun e ↦ u e)
  have hsum0 : coboundaryMatrix K n *ᵥ δα + δh + weightedBoundaryMatrix K w (n + 1) *ᵥ δβ = 0 := by
    simp only [δα, δh, δβ, Matrix.mulVec_sub]
    ext e
    have he := congrFun (hs'.symm.trans hs_eq) e
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Matrix.mulVecLin_apply, s_d, s_u] at he ⊢
    linarith
  have hδh_ker : hodgeLaplacianMatrix K w (n + 1) *ᵥ δh = 0 := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hh' hh_ker
    rw [Matrix.mulVec_sub, hh', hh_ker, sub_self]
  have hnorm0 :
      weightedNormSq K w (n + 1) (coboundaryMatrix K n *ᵥ δα) +
        weightedNormSq K w (n + 1) δh +
        weightedNormSq K w (n + 1) (weightedBoundaryMatrix K w (n + 1) *ᵥ δβ) = 0 := by
    have h0 : weightedNormSq K w (n + 1)
        (coboundaryMatrix K n *ᵥ δα + δh + weightedBoundaryMatrix K w (n + 1) *ᵥ δβ) = 0 := by
      rw [hsum0]
      simp [weightedNormSq_def]
    rw [weightedNormSq_add, weightedNormSq_add, weightedInner_add_left,
      weightedInner_coboundary_harmonic_eq_zero K hw n δα hδh_ker,
      weightedInner_coboundary_weightedBoundary_eq_zero K hw n δα δβ,
      weightedInner_harmonic_weightedBoundary_eq_zero K hw (n + 1) hδh_ker δβ] at h0
    linarith
  have hn1 := weightedNormSq_nonneg K hw (n + 1) (coboundaryMatrix K n *ᵥ δα)
  have hn2 := weightedNormSq_nonneg K hw (n + 1) δh
  have hn3 := weightedNormSq_nonneg K hw (n + 1) (weightedBoundaryMatrix K w (n + 1) *ᵥ δβ)
  have hd0 : coboundaryMatrix K n *ᵥ δα = 0 :=
    (weightedNormSq_eq_zero_iff K hw (n + 1) _).mp (by linarith)
  have hh0 : δh = 0 :=
    (weightedNormSq_eq_zero_iff K hw (n + 1) _).mp (by linarith)
  have hu0 : weightedBoundaryMatrix K w (n + 1) *ᵥ δβ = 0 :=
    (weightedNormSq_eq_zero_iff K hw (n + 1) _).mp (by linarith)
  have hd_eq : coboundaryMatrix K n *ᵥ α' = s_d := by
    rw [Matrix.mulVec_sub] at hd0
    exact sub_eq_zero.mp hd0
  have hh_eq : h' = s_H := sub_eq_zero.mp hh0
  have hu_eq : weightedBoundaryMatrix K w (n + 1) *ᵥ β' = s_u := by
    rw [Matrix.mulVec_sub] at hu0
    exact sub_eq_zero.mp hu0
  exact Prod.ext (Subtype.ext hd_eq) (Prod.ext (Subtype.ext hh_eq) (Subtype.ext hu_eq))

/-- Signal-decomposition form of **Theorem 5** in degree `0`:
`s^0 = s^0_H + W_0^{-1} B_1 W_1 s^1` with `s^0_H ∈ ker(L_0)`. -/
theorem exists_weightedHodgeDecomposition_zero
    {w : ∀ n : ℕ, K.RealizationCell n → ℝ} (hw : K.IsPositiveSimplicialWeight w)
    (s : K.RealizationCell 0 → ℝ) :
    ∃ (s_H : K.RealizationCell 0 → ℝ) (s_next : K.RealizationCell 1 → ℝ),
      hodgeLaplacianMatrix K w 0 *ᵥ s_H = 0 ∧
        s = s_H + weightedBoundaryMatrix K w 0 *ᵥ s_next := by
  obtain ⟨⟨⟨s_H, hh⟩, ⟨_, ⟨s_next, rfl⟩⟩⟩, hs_eq, _⟩ :=
    existsUnique_weightedHodgeDecomposition_zero K hw s
  exact ⟨s_H, s_next, LinearMap.mem_ker.mp hh, hs_eq⟩

/-- Signal-decomposition form of **Theorem 5** in positive degree:
`s^{n+1} = B_{n+1}^T s^n + s^{n+1}_H + W_{n+1}^{-1} B_{n+2} W_{n+2} s^{n+2}`
with `s^{n+1}_H ∈ ker(L_{n+1})`. -/
theorem exists_weightedHodgeDecomposition_succ
    {w : ∀ n : ℕ, K.RealizationCell n → ℝ} (hw : K.IsPositiveSimplicialWeight w) (n : ℕ)
    (s : K.RealizationCell (n + 1) → ℝ) :
    ∃ (s_prev : K.RealizationCell n → ℝ) (s_H : K.RealizationCell (n + 1) → ℝ)
      (s_next : K.RealizationCell (n + 2) → ℝ),
      hodgeLaplacianMatrix K w (n + 1) *ᵥ s_H = 0 ∧
        s = coboundaryMatrix K n *ᵥ s_prev + s_H +
          weightedBoundaryMatrix K w (n + 1) *ᵥ s_next := by
  obtain ⟨⟨⟨_, ⟨s_prev, rfl⟩⟩, ⟨s_H, hh⟩, ⟨_, ⟨s_next, rfl⟩⟩⟩, hs_eq, _⟩ :=
    existsUnique_weightedHodgeDecomposition_succ K hw n s
  exact ⟨s_prev, s_H, s_next, LinearMap.mem_ker.mp hh, hs_eq⟩

end Theorem5

/-! ### Theorem 6 (`thm:num_hodge_decomp`): Numerical Weighted Hodge Decomposition -/

section Theorem6

private lemma leastSquares_coboundary_iff {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ)
    (s : K.RealizationCell (n + 1) → ℝ) (α : K.RealizationCell n → ℝ) :
    upLaplacian K w n *ᵥ α = weightedBoundaryMatrix K w n *ᵥ s ↔
      ∀ α' : K.RealizationCell n → ℝ,
        weightedNormSq K w (n + 1) (coboundaryMatrix K n *ᵥ α - s) ≤
          weightedNormSq K w (n + 1) (coboundaryMatrix K n *ᵥ α' - s) := by
  constructor
  · intro heq α'
    have hsplit : coboundaryMatrix K n *ᵥ α' - s =
        (coboundaryMatrix K n *ᵥ α - s) + coboundaryMatrix K n *ᵥ (α' - α) := by
      rw [Matrix.mulVec_sub]
      abel
    rw [hsplit, weightedNormSq_add]
    have horth : weightedInner K w (n + 1) (coboundaryMatrix K n *ᵥ α - s)
        (coboundaryMatrix K n *ᵥ (α' - α)) = 0 := by
      rw [weightedInner_comm, weightedInner_coboundaryMatrix_left K hw n, Matrix.mulVec_sub,
        Matrix.mulVec_mulVec]
      change weightedInner K w n (α' - α)
        (upLaplacian K w n *ᵥ α - weightedBoundaryMatrix K w n *ᵥ s) = 0
      rw [heq, sub_self, weightedInner_zero_right]
    have hnn := weightedNormSq_nonneg K hw (n + 1) (coboundaryMatrix K n *ᵥ (α' - α))
    linarith
  · intro hmin
    let r : K.RealizationCell n → ℝ :=
      upLaplacian K w n *ᵥ α - weightedBoundaryMatrix K w n *ᵥ s
    have hquad : ∀ t : ℝ,
        0 ≤ 2 * t * weightedNormSq K w n r +
          t ^ 2 * weightedNormSq K w (n + 1) (coboundaryMatrix K n *ᵥ r) := by
      intro t
      have hle := hmin (α + t • r)
      have hsplit : coboundaryMatrix K n *ᵥ (α + t • r) - s =
          (coboundaryMatrix K n *ᵥ α - s) + t • (coboundaryMatrix K n *ᵥ r) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul]
        abel
      rw [hsplit, weightedNormSq_add, weightedInner_smul_right, weightedInner_comm _ _ _ _
        (coboundaryMatrix K n *ᵥ r), weightedInner_coboundaryMatrix_left K hw n,
        Matrix.mulVec_sub, Matrix.mulVec_mulVec] at hle
      have hnorm : weightedNormSq K w (n + 1) (t • (coboundaryMatrix K n *ᵥ r)) =
          t ^ 2 * weightedNormSq K w (n + 1) (coboundaryMatrix K n *ᵥ r) := by
        rw [weightedNormSq_def, weightedInner_smul_left, weightedInner_smul_right,
          ← weightedNormSq_def]
        ring
      rw [hnorm] at hle
      change weightedNormSq K w (n + 1) (coboundaryMatrix K n *ᵥ α - s) ≤
        weightedNormSq K w (n + 1) (coboundaryMatrix K n *ᵥ α - s) +
          2 * (t * weightedInner K w n r r) +
          t ^ 2 * weightedNormSq K w (n + 1) (coboundaryMatrix K n *ᵥ r) at hle
      rw [← weightedNormSq_def] at hle
      linarith
    have hr0 : weightedNormSq K w n r = 0 := by
      by_contra hne
      have hrpos : 0 < weightedNormSq K w n r :=
        lt_of_le_of_ne (weightedNormSq_nonneg K hw n r) (Ne.symm hne)
      let c := weightedNormSq K w (n + 1) (coboundaryMatrix K n *ᵥ r)
      have hc : 0 ≤ c := weightedNormSq_nonneg K hw (n + 1) _
      let t := -(weightedNormSq K w n r) / (c + 1)
      have hq := hquad t
      have hden : 0 < c + 1 := by linarith
      have hcalc : 2 * t * weightedNormSq K w n r + t ^ 2 * c =
          -(weightedNormSq K w n r) ^ 2 * (c + 2) / (c + 1) ^ 2 := by
        dsimp [t]
        field_simp [hden.ne']
        ring
      rw [hcalc] at hq
      have hneg : -(weightedNormSq K w n r) ^ 2 * (c + 2) / (c + 1) ^ 2 < 0 := by
        apply div_neg_of_neg_of_pos
        · nlinarith
        · positivity
      linarith
    exact sub_eq_zero.mp ((weightedNormSq_eq_zero_iff K hw n r).mp hr0)

private lemma leastSquares_weightedBoundary_iff {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    (s : K.RealizationCell k → ℝ) (β : K.RealizationCell (k + 1) → ℝ) :
    downLaplacian K w (k + 1) *ᵥ β = coboundaryMatrix K k *ᵥ s ↔
      ∀ β' : K.RealizationCell (k + 1) → ℝ,
        weightedNormSq K w k (weightedBoundaryMatrix K w k *ᵥ β - s) ≤
          weightedNormSq K w k (weightedBoundaryMatrix K w k *ᵥ β' - s) := by
  constructor
  · intro heq β'
    have hsplit : weightedBoundaryMatrix K w k *ᵥ β' - s =
        (weightedBoundaryMatrix K w k *ᵥ β - s) + weightedBoundaryMatrix K w k *ᵥ (β' - β) := by
      rw [Matrix.mulVec_sub]
      abel
    rw [hsplit, weightedNormSq_add]
    have horth : weightedInner K w k (weightedBoundaryMatrix K w k *ᵥ β - s)
        (weightedBoundaryMatrix K w k *ᵥ (β' - β)) = 0 := by
      rw [← weightedInner_coboundaryMatrix_left K hw k, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      change weightedInner K w (k + 1)
        (downLaplacian K w (k + 1) *ᵥ β - coboundaryMatrix K k *ᵥ s) (β' - β) = 0
      rw [heq, sub_self, weightedInner_zero_left]
    have hnn := weightedNormSq_nonneg K hw k (weightedBoundaryMatrix K w k *ᵥ (β' - β))
    linarith
  · intro hmin
    let r : K.RealizationCell (k + 1) → ℝ :=
      downLaplacian K w (k + 1) *ᵥ β - coboundaryMatrix K k *ᵥ s
    have hquad : ∀ t : ℝ,
        0 ≤ 2 * t * weightedNormSq K w (k + 1) r +
          t ^ 2 * weightedNormSq K w k (weightedBoundaryMatrix K w k *ᵥ r) := by
      intro t
      have hle := hmin (β + t • r)
      have hsplit : weightedBoundaryMatrix K w k *ᵥ (β + t • r) - s =
          (weightedBoundaryMatrix K w k *ᵥ β - s) + t • (weightedBoundaryMatrix K w k *ᵥ r) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul]
        abel
      rw [hsplit, weightedNormSq_add, weightedInner_smul_right,
        ← weightedInner_coboundaryMatrix_left K hw k, Matrix.mulVec_sub,
        Matrix.mulVec_mulVec] at hle
      have hnorm : weightedNormSq K w k (t • (weightedBoundaryMatrix K w k *ᵥ r)) =
          t ^ 2 * weightedNormSq K w k (weightedBoundaryMatrix K w k *ᵥ r) := by
        rw [weightedNormSq_def, weightedInner_smul_left, weightedInner_smul_right,
          ← weightedNormSq_def]
        ring
      rw [hnorm] at hle
      change weightedNormSq K w k (weightedBoundaryMatrix K w k *ᵥ β - s) ≤
        weightedNormSq K w k (weightedBoundaryMatrix K w k *ᵥ β - s) +
          2 * (t * weightedInner K w (k + 1) r r) +
          t ^ 2 * weightedNormSq K w k (weightedBoundaryMatrix K w k *ᵥ r) at hle
      rw [← weightedNormSq_def] at hle
      linarith
    have hr0 : weightedNormSq K w (k + 1) r = 0 := by
      by_contra hne
      have hrpos : 0 < weightedNormSq K w (k + 1) r :=
        lt_of_le_of_ne (weightedNormSq_nonneg K hw (k + 1) r) (Ne.symm hne)
      let c := weightedNormSq K w k (weightedBoundaryMatrix K w k *ᵥ r)
      have hc : 0 ≤ c := weightedNormSq_nonneg K hw k _
      let t := -(weightedNormSq K w (k + 1) r) / (c + 1)
      have hq := hquad t
      have hden : 0 < c + 1 := by linarith
      have hcalc : 2 * t * weightedNormSq K w (k + 1) r + t ^ 2 * c =
          -(weightedNormSq K w (k + 1) r) ^ 2 * (c + 2) / (c + 1) ^ 2 := by
        dsimp [t]
        field_simp [hden.ne']
        ring
      rw [hcalc] at hq
      have hneg : -(weightedNormSq K w (k + 1) r) ^ 2 * (c + 2) / (c + 1) ^ 2 < 0 := by
        apply div_neg_of_neg_of_pos
        · nlinarith
        · positivity
      linarith
    exact sub_eq_zero.mp ((weightedNormSq_eq_zero_iff K hw (k + 1) r).mp hr0)

/-- **Theorem 6** (`thm:num_hodge_decomp`, weighted analog of Hirani Theorem 6.2, repaired
indices): for a positive-degree signal `s ∈ C_{n+1}(K, ℝ)` and potentials `(α, β)`, the
following three statements are equivalent:
1. `s = B_{n+1}^T α + s_H + W_{n+1}^{-1} B_{n+2} W_{n+2} β` with `s_H ∈ ker(L_{n+1})`;
2. `L_n^u α = ∂_{n+1} s` and `L_{n+2}^d β = ∂_{n+2}^† s`;
3. `α` minimizes `‖B_{n+1}^T α' - s‖_{W_{n+1}}^2` and `β` minimizes
   `‖W_{n+1}^{-1} B_{n+2} W_{n+2} β' - s‖_{W_{n+1}}^2`. -/
theorem weightedHodgeDecomposition_tfae {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ)
    (s : K.RealizationCell (n + 1) → ℝ)
    (α : K.RealizationCell n → ℝ) (β : K.RealizationCell (n + 2) → ℝ) :
    List.TFAE [
      hodgeLaplacianMatrix K w (n + 1) *ᵥ
        (s - coboundaryMatrix K n *ᵥ α - weightedBoundaryMatrix K w (n + 1) *ᵥ β) = 0,
      upLaplacian K w n *ᵥ α = weightedBoundaryMatrix K w n *ᵥ s ∧
        downLaplacian K w (n + 2) *ᵥ β = coboundaryMatrix K (n + 1) *ᵥ s,
      (∀ α' : K.RealizationCell n → ℝ,
        weightedNormSq K w (n + 1) (coboundaryMatrix K n *ᵥ α - s) ≤
          weightedNormSq K w (n + 1) (coboundaryMatrix K n *ᵥ α' - s)) ∧
      (∀ β' : K.RealizationCell (n + 2) → ℝ,
        weightedNormSq K w (n + 1) (weightedBoundaryMatrix K w (n + 1) *ᵥ β - s) ≤
          weightedNormSq K w (n + 1) (weightedBoundaryMatrix K w (n + 1) *ᵥ β' - s))
    ] := by
  have h12 :
      hodgeLaplacianMatrix K w (n + 1) *ᵥ
          (s - coboundaryMatrix K n *ᵥ α - weightedBoundaryMatrix K w (n + 1) *ᵥ β) = 0 ↔
        upLaplacian K w n *ᵥ α = weightedBoundaryMatrix K w n *ᵥ s ∧
          downLaplacian K w (n + 2) *ᵥ β = coboundaryMatrix K (n + 1) *ᵥ s := by
    rw [mem_ker_hodgeLaplacian_succ_iff K hw n]
    simp only [Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      weightedBoundaryMatrix_mul_succ K hw n, coboundaryMatrix_succ_mul K n,
      Matrix.zero_mulVec, sub_zero]
    change weightedBoundaryMatrix K w n *ᵥ s - upLaplacian K w n *ᵥ α = 0 ∧
      coboundaryMatrix K (n + 1) *ᵥ s - downLaplacian K w (n + 2) *ᵥ β = 0 ↔ _
    rw [sub_eq_zero, sub_eq_zero, eq_comm, eq_comm (a := coboundaryMatrix K (n + 1) *ᵥ s)]
  have h23 :
      (upLaplacian K w n *ᵥ α = weightedBoundaryMatrix K w n *ᵥ s ∧
          downLaplacian K w (n + 2) *ᵥ β = coboundaryMatrix K (n + 1) *ᵥ s) ↔
        (∀ α' : K.RealizationCell n → ℝ,
          weightedNormSq K w (n + 1) (coboundaryMatrix K n *ᵥ α - s) ≤
            weightedNormSq K w (n + 1) (coboundaryMatrix K n *ᵥ α' - s)) ∧
        (∀ β' : K.RealizationCell (n + 2) → ℝ,
          weightedNormSq K w (n + 1) (weightedBoundaryMatrix K w (n + 1) *ᵥ β - s) ≤
            weightedNormSq K w (n + 1) (weightedBoundaryMatrix K w (n + 1) *ᵥ β' - s)) :=
    and_congr (leastSquares_coboundary_iff K hw n s α)
      (leastSquares_weightedBoundary_iff K hw (n + 1) s β)
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- Degree-`0` analogue of **Theorem 6** (`thm:num_hodge_decomp`). -/
theorem weightedHodgeDecomposition_zero_tfae {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (s : K.RealizationCell 0 → ℝ)
    (β : K.RealizationCell 1 → ℝ) :
    List.TFAE [
      hodgeLaplacianMatrix K w 0 *ᵥ (s - weightedBoundaryMatrix K w 0 *ᵥ β) = 0,
      downLaplacian K w 1 *ᵥ β = coboundaryMatrix K 0 *ᵥ s,
      ∀ β' : K.RealizationCell 1 → ℝ,
        weightedNormSq K w 0 (weightedBoundaryMatrix K w 0 *ᵥ β - s) ≤
          weightedNormSq K w 0 (weightedBoundaryMatrix K w 0 *ᵥ β' - s)
    ] := by
  have h12 :
      hodgeLaplacianMatrix K w 0 *ᵥ (s - weightedBoundaryMatrix K w 0 *ᵥ β) = 0 ↔
        downLaplacian K w 1 *ᵥ β = coboundaryMatrix K 0 *ᵥ s := by
    rw [mem_ker_hodgeLaplacian_zero_iff K hw, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    change coboundaryMatrix K 0 *ᵥ s - downLaplacian K w 1 *ᵥ β = 0 ↔ _
    rw [sub_eq_zero, eq_comm]
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := leastSquares_weightedBoundary_iff K hw 0 s β
  tfae_finish

/-- Existence of least-squares / Laplacian-system potentials `(α, β)` for every positive-degree
signal `s` (combining Theorems 5 and 6). -/
theorem exists_leastSquares_hodgeDecomposition {w : ∀ n : ℕ, K.RealizationCell n → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (n : ℕ) (s : K.RealizationCell (n + 1) → ℝ) :
    ∃ (α : K.RealizationCell n → ℝ) (β : K.RealizationCell (n + 2) → ℝ),
      (upLaplacian K w n *ᵥ α = weightedBoundaryMatrix K w n *ᵥ s ∧
        downLaplacian K w (n + 2) *ᵥ β = coboundaryMatrix K (n + 1) *ᵥ s) ∧
      (∀ α' : K.RealizationCell n → ℝ,
        weightedNormSq K w (n + 1) (coboundaryMatrix K n *ᵥ α - s) ≤
          weightedNormSq K w (n + 1) (coboundaryMatrix K n *ᵥ α' - s)) ∧
      (∀ β' : K.RealizationCell (n + 2) → ℝ,
        weightedNormSq K w (n + 1) (weightedBoundaryMatrix K w (n + 1) *ᵥ β - s) ≤
          weightedNormSq K w (n + 1) (weightedBoundaryMatrix K w (n + 1) *ᵥ β' - s)) := by
  obtain ⟨α, s_H, β, hker, hs⟩ := exists_weightedHodgeDecomposition_succ K hw n s
  have h1 : hodgeLaplacianMatrix K w (n + 1) *ᵥ
      (s - coboundaryMatrix K n *ᵥ α - weightedBoundaryMatrix K w (n + 1) *ᵥ β) = 0 := by
    have hsub : s - coboundaryMatrix K n *ᵥ α - weightedBoundaryMatrix K w (n + 1) *ᵥ β = s_H := by
      rw [hs]; abel
    rw [hsub]
    exact hker
  have htfae := weightedHodgeDecomposition_tfae K hw n s α β
  exact ⟨α, β, (htfae.out 1 2).mp h1, (htfae.out 1 3).mp h1⟩

end Theorem6

end Papers.arxiv_2602_03763
