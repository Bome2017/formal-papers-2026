module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahui Chen, Sebastian Wilcox,
   "Geometry-Induced Hodge Stars on Rips and Dowker--Rips Complexes", arXiv:2607.18692v1,
   https://arxiv.org/abs/2607.18692v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18692.WeightedHodge

/-!
# Weighted Chain Laplacians, Symmetric Representatives, and the Eckmann Bridge

Formalization of Remark 3.2 and the chain/symmetric Laplacian bridge of Chen and Wilcox
(*Geometry-Induced Hodge Stars on Rips and Dowker--Rips Complexes*, `arXiv:2607.18692`),
constructing the diagonal metric square-root matrices, weighted chain Laplacian `L_k^W`,
symmetric representative `\widehat{\Delta}_k^W = W_k^{1/2} L_k^W W_k^{-1/2}`, similarity
invariance of characteristic polynomials and spectra, and the isometric identification between
`\widehat{\Delta}_k^W` and `AbstractSimplicialComplex.hodgeLaplacian`.

## Main declarations

- **Diagonal metric transforms**: `diagInvMetricMatrix`, `diagSqrtMetricMatrix`,
  `diagSqrtInvMetricMatrix`.
- **Chain and symmetric Laplacians (Remark 3.2)**: `chainLaplacianMatrix`,
  `symChainLaplacianMatrix`, `symChainLaplacianMatrix_eq_conj`,
  `transpose_chainLaplacianMatrix_eq_cochain`, `charpoly_chainLaplacianMatrix_eq_sym`,
  `spectrum_chainLaplacianMatrix_eq_sym`.
- **Eckmann / Hilbert-chain bridge**: `hilbertChainEquivEuclidean`,
  `toEuclideanLin_symChainLaplacianMatrix_eq_hodgeLaplacian`,
  `isHermitian_symChainLaplacianMatrix`, `posSemidef_symChainLaplacianMatrix`,
  `finrank_ker_symChainLaplacianMatrix_eq_bettiNumber`,
  `finrank_ker_chainLaplacianMatrix_eq_bettiNumber`.

## Source correspondence

- `paper_hodge_star.tex`, Section 3 (Remark 3.2) and Section 4 (Propositions 4.4 and 4.5, chain
  and symmetric formulations).
-/

@[expose] public section

noncomputable section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2607_18692

open AbstractSimplicialComplex

section WeightedChainAndSymmetricLaplacians

variable {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι)

/-- Diagonal matrix of inverse weights `W_k^{-1} = \mathrm{diag}\{w_k(\sigma)^{-1}\}`. -/
def diagInvMetricMatrix (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) :
    Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ := by
  classical
  exact Matrix.diagonal fun σ ↦ (w k σ)⁻¹

/-- Diagonal square-root matrix `W_k^{1/2} = \mathrm{diag}\{\sqrt{w_k(\sigma)}\}`. -/
def diagSqrtMetricMatrix (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) :
    Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ := by
  classical
  exact Matrix.diagonal fun σ ↦ Real.sqrt (w k σ)

/-- Diagonal inverse-square-root matrix `W_k^{-1/2} = \mathrm{diag}\{\sqrt{w_k(\sigma)}^{-1}\}`. -/
def diagSqrtInvMetricMatrix (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) :
    Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ := by
  classical
  exact Matrix.diagonal fun σ ↦ (Real.sqrt (w k σ))⁻¹

/-- Diagonal matrix equality for `diagInvMetricMatrix`. -/
theorem diagInvMetricMatrix_eq (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ)
    [DecidableEq (K.RealizationCell k)] :
    diagInvMetricMatrix K w k = Matrix.diagonal fun σ ↦ (w k σ)⁻¹ := by
  dsimp [diagInvMetricMatrix]; congr!

/-- Diagonal matrix equality for `diagSqrtMetricMatrix`. -/
theorem diagSqrtMetricMatrix_eq (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ)
    [DecidableEq (K.RealizationCell k)] :
    diagSqrtMetricMatrix K w k = Matrix.diagonal fun σ ↦ Real.sqrt (w k σ) := by
  dsimp [diagSqrtMetricMatrix]; congr!

/-- Diagonal matrix equality for `diagSqrtInvMetricMatrix`. -/
theorem diagSqrtInvMetricMatrix_eq (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ)
    [DecidableEq (K.RealizationCell k)] :
    diagSqrtInvMetricMatrix K w k = Matrix.diagonal fun σ ↦ (Real.sqrt (w k σ))⁻¹ := by
  dsimp [diagSqrtInvMetricMatrix]; congr!

private theorem diag_sqrt_mul_sqrt_inv {w : ∀ k : ℕ, K.RealizationCell k → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) [Fintype (K.RealizationCell k)]
    [DecidableEq (K.RealizationCell k)] :
    diagSqrtMetricMatrix K w k * diagSqrtInvMetricMatrix K w k = 1 := by
  rw [diagSqrtMetricMatrix_eq K, diagSqrtInvMetricMatrix_eq K, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with σ
  exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hw k σ)).ne'

private theorem diag_sqrt_inv_mul_sqrt {w : ∀ k : ℕ, K.RealizationCell k → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) [Fintype (K.RealizationCell k)]
    [DecidableEq (K.RealizationCell k)] :
    diagSqrtInvMetricMatrix K w k * diagSqrtMetricMatrix K w k = 1 := by
  rw [diagSqrtInvMetricMatrix_eq K, diagSqrtMetricMatrix_eq K, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with σ
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hw k σ)).ne'

private theorem diag_sqrt_mul_inv {w : ∀ k : ℕ, K.RealizationCell k → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) [Fintype (K.RealizationCell k)] :
    diagSqrtMetricMatrix K w k * diagInvMetricMatrix K w k = diagSqrtInvMetricMatrix K w k := by
  classical
  rw [diagSqrtMetricMatrix_eq K, diagInvMetricMatrix_eq K, diagSqrtInvMetricMatrix_eq K,
    Matrix.diagonal_mul_diagonal]
  congr 1; ext σ
  have hp : 0 < w k σ := hw k σ
  calc Real.sqrt (w k σ) * (w k σ)⁻¹
      = Real.sqrt (w k σ) * (Real.sqrt (w k σ) * Real.sqrt (w k σ))⁻¹ := by
        rw [Real.mul_self_sqrt hp.le]
    _ = (Real.sqrt (w k σ))⁻¹ := by field_simp [(Real.sqrt_pos.mpr hp).ne']

private theorem diag_metric_mul_sqrt_inv {w : ∀ k : ℕ, K.RealizationCell k → ℝ}
    (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) [Fintype (K.RealizationCell k)] :
    diagMetricMatrix K w k * diagSqrtInvMetricMatrix K w k = diagSqrtMetricMatrix K w k := by
  classical
  rw [diagMetricMatrix_eq K, diagSqrtInvMetricMatrix_eq K, diagSqrtMetricMatrix_eq K,
    Matrix.diagonal_mul_diagonal]
  congr 1; ext σ
  have hp : 0 < w k σ := hw k σ
  calc w k σ * (Real.sqrt (w k σ))⁻¹
      = (Real.sqrt (w k σ) * Real.sqrt (w k σ)) * (Real.sqrt (w k σ))⁻¹ := by
        rw [Real.mul_self_sqrt hp.le]
    _ = Real.sqrt (w k σ) := by field_simp [(Real.sqrt_pos.mpr hp).ne']

variable [Finite (TauCeti.SetLike.Face K)]

/-- Weighted chain Laplacian `L_k^W = W_k^{-1} \partial_k^T W_{k-1} \partial_k +
\partial_{k+1} W_{k+1}^{-1} \partial_{k+1}^T W_k` used in matrix computations. -/
def chainLaplacianMatrix (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) :
    Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ :=
  let := Fintype.ofFinite (K.RealizationCell k)
  let := Fintype.ofFinite (K.RealizationCell (k + 1))
  let := finite_orderedPrevCell K k
  let := Fintype.ofFinite (K.OrderedPrevCell k)
  let prevW := prevMetricMatrix K (diagMetricMatrix K w) k
  diagInvMetricMatrix K w k * (outBoundaryMatrix K k)ᵀ * prevW * outBoundaryMatrix K k +
    boundaryMatrix K k * diagInvMetricMatrix K w (k + 1) * (boundaryMatrix K k)ᵀ *
      diagMetricMatrix K w k

/-- Symmetric weighted Hodge Laplacian representative `\widehat{\Delta}_k^W =
W_k^{-1/2} \partial_k^T W_{k-1} \partial_k W_k^{-1/2} +
W_k^{1/2} \partial_{k+1} W_{k+1}^{-1} \partial_{k+1}^T W_k^{1/2}`. -/
def symChainLaplacianMatrix (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) :
    Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ :=
  let := Fintype.ofFinite (K.RealizationCell k)
  let := Fintype.ofFinite (K.RealizationCell (k + 1))
  let := finite_orderedPrevCell K k
  let := Fintype.ofFinite (K.OrderedPrevCell k)
  let prevW := prevMetricMatrix K (diagMetricMatrix K w) k
  diagSqrtInvMetricMatrix K w k * (outBoundaryMatrix K k)ᵀ * prevW * outBoundaryMatrix K k *
      diagSqrtInvMetricMatrix K w k +
    diagSqrtMetricMatrix K w k * boundaryMatrix K k * diagInvMetricMatrix K w (k + 1) *
      (boundaryMatrix K k)ᵀ * diagSqrtMetricMatrix K w k

/-- Expanded matrix formula for `chainLaplacianMatrix`. -/
theorem chainLaplacianMatrix_eq (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ)
    [Fintype (K.RealizationCell k)] [Fintype (K.RealizationCell (k + 1))]
    [Fintype (K.OrderedPrevCell k)] :
    chainLaplacianMatrix K w k =
      diagInvMetricMatrix K w k * (outBoundaryMatrix K k)ᵀ *
        prevMetricMatrix K (diagMetricMatrix K w) k * outBoundaryMatrix K k +
      boundaryMatrix K k * diagInvMetricMatrix K w (k + 1) * (boundaryMatrix K k)ᵀ *
        diagMetricMatrix K w k := by dsimp [chainLaplacianMatrix]; congr!

/-- Expanded matrix formula for `symChainLaplacianMatrix`. -/
theorem symChainLaplacianMatrix_eq (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ)
    [Fintype (K.RealizationCell k)] [Fintype (K.RealizationCell (k + 1))]
    [Fintype (K.OrderedPrevCell k)] :
    symChainLaplacianMatrix K w k =
      diagSqrtInvMetricMatrix K w k * (outBoundaryMatrix K k)ᵀ *
        prevMetricMatrix K (diagMetricMatrix K w) k * outBoundaryMatrix K k *
        diagSqrtInvMetricMatrix K w k +
      diagSqrtMetricMatrix K w k * boundaryMatrix K k * diagInvMetricMatrix K w (k + 1) *
        (boundaryMatrix K k)ᵀ * diagSqrtMetricMatrix K w k := by
  dsimp [symChainLaplacianMatrix]; congr!

/-- Conjugation similarity identity `\widehat{\Delta}_k^W = W_k^{1/2} L_k^W W_k^{-1/2}`
for any positive weight family `w`. -/
theorem symChainLaplacianMatrix_eq_conj
    {w : ∀ k : ℕ, K.RealizationCell k → ℝ} (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    [Fintype (K.RealizationCell k)] :
    symChainLaplacianMatrix K w k =
      diagSqrtMetricMatrix K w k * chainLaplacianMatrix K w k *
        diagSqrtInvMetricMatrix K w k := by
  let := Fintype.ofFinite (K.RealizationCell (k + 1))
  let := finite_orderedPrevCell K k
  let := Fintype.ofFinite (K.OrderedPrevCell k)
  rw [symChainLaplacianMatrix_eq K w k, chainLaplacianMatrix_eq K w k]
  simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc]
  rw [diag_sqrt_mul_inv K hw k, Matrix.mul_assoc _ (diagMetricMatrix K w k),
    diag_metric_mul_sqrt_inv K hw k]

/-- Relation between the weighted chain and cochain Laplacians: `(L_k^W)^T = \Delta_k^{W^{-1}}`. -/
theorem transpose_chainLaplacianMatrix_eq_cochain
    {w : ∀ k : ℕ, K.RealizationCell k → ℝ} (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    (chainLaplacianMatrix K w k)ᵀ =
      cochainLaplacianMatrix K (diagInvMetricMatrix K w) k := by
  classical
  let := Fintype.ofFinite (K.RealizationCell k)
  let := Fintype.ofFinite (K.RealizationCell (k + 1))
  let := finite_orderedPrevCell K k
  let := Fintype.ofFinite (K.OrderedPrevCell k)
  have hW_symm : ∀ j, (diagMetricMatrix K w j)ᵀ = diagMetricMatrix K w j := fun j ↦
    Matrix.diagonal_transpose (w j)
  have hWinv_symm : ∀ j, (diagInvMetricMatrix K w j)ᵀ = diagInvMetricMatrix K w j := fun j ↦
    Matrix.diagonal_transpose _
  have hinv_cancel : ∀ j [Fintype (K.RealizationCell j)] [DecidableEq (K.RealizationCell j)],
      (diagInvMetricMatrix K w j)⁻¹ = diagMetricMatrix K w j := fun j _ _ ↦ by
    apply Matrix.inv_eq_right_inv
    rw [diagInvMetricMatrix_eq K, diagMetricMatrix_eq K, Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with σ
    exact inv_mul_cancel₀ (hw j σ).ne'
  rw [chainLaplacianMatrix_eq K w k, cochainLaplacianMatrix_eq K, Matrix.transpose_add, add_comm]
  congr 1
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hW_symm, hWinv_symm,
      cochainAdjointMatrix_eq K (diagInvMetricMatrix K w) k, coboundaryMatrix_transpose,
      hinv_cancel k, ← coboundaryMatrix_def K k]
    simp only [Matrix.mul_assoc]
  · cases k with
    | zero => simp [outBoundaryMatrix_zero, outCoboundaryMatrix_zero, outCochainAdjointMatrix_zero]
    | succ m =>
      let _ : Fintype (K.RealizationCell m) := ‹Fintype (K.OrderedPrevCell (m + 1))›
      let := Classical.decEq (K.RealizationCell m)
      have hsub : (diagInvMetricMatrix K w (m + 1) * ((boundaryMatrix K m)ᵀ *
            (diagMetricMatrix K w m * boundaryMatrix K m)))ᵀ =
          coboundaryMatrix K m * (diagMetricMatrix K w m * (boundaryMatrix K m *
            diagInvMetricMatrix K w (m + 1))) := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hW_symm, hWinv_symm,
          Matrix.mul_assoc]
        rw [← coboundaryMatrix_def K m]
      rw [outCoboundaryMatrix_succ, outCochainAdjointMatrix_succ,
        cochainAdjointMatrix_eq K (diagInvMetricMatrix K w) m, coboundaryMatrix_transpose,
        hinv_cancel m]
      simp only [Matrix.mul_assoc]
      exact hsub

/-- Characteristic polynomial invariance: `L_k^W` and `\widehat{\Delta}_k^W` have the same
characteristic polynomial. -/
theorem charpoly_chainLaplacianMatrix_eq_sym
    {w : ∀ k : ℕ, K.RealizationCell k → ℝ} (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)] :
    (chainLaplacianMatrix K w k).charpoly = (symChainLaplacianMatrix K w k).charpoly := by
  rw [symChainLaplacianMatrix_eq_conj K hw k, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    diag_sqrt_inv_mul_sqrt K hw k, Matrix.one_mul]

/-- Spectrum invariance: `\mathrm{spec}_{\mathbb{R}}(L_k^W) =
\mathrm{spec}_{\mathbb{R}}(\widehat{\Delta}_k^W)`. -/
theorem spectrum_chainLaplacianMatrix_eq_sym
    {w : ∀ k : ℕ, K.RealizationCell k → ℝ} (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)] :
    spectrum ℝ (chainLaplacianMatrix K w k) = spectrum ℝ (symChainLaplacianMatrix K w k) := by
  ext r
  rw [spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    symChainLaplacianMatrix_eq_conj K hw k]
  have hconj : r • (1 : Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ) -
      diagSqrtMetricMatrix K w k * chainLaplacianMatrix K w k * diagSqrtInvMetricMatrix K w k =
      diagSqrtMetricMatrix K w k * (r • 1 - chainLaplacianMatrix K w k) *
        diagSqrtInvMetricMatrix K w k := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      diag_sqrt_mul_sqrt_inv K hw k]
  rw [hconj]
  have hu1 : IsUnit (diagSqrtMetricMatrix K w k) :=
    Units.isUnit ⟨diagSqrtMetricMatrix K w k, diagSqrtInvMetricMatrix K w k,
      diag_sqrt_mul_sqrt_inv K hw k, diag_sqrt_inv_mul_sqrt K hw k⟩
  have hu2 : IsUnit (diagSqrtInvMetricMatrix K w k) :=
    Units.isUnit ⟨diagSqrtInvMetricMatrix K w k, diagSqrtMetricMatrix K w k,
      diag_sqrt_inv_mul_sqrt K hw k, diag_sqrt_mul_sqrt_inv K hw k⟩
  refine not_iff_not.mpr ⟨fun h ↦ (hu1.mul h).mul hu2, fun h ↦ ?_⟩
  have heq : r • (1 : Matrix (K.RealizationCell k) (K.RealizationCell k) ℝ) -
      chainLaplacianMatrix K w k = diagSqrtInvMetricMatrix K w k *
        (diagSqrtMetricMatrix K w k * (r • 1 - chainLaplacianMatrix K w k) *
          diagSqrtInvMetricMatrix K w k) * diagSqrtMetricMatrix K w k := by
    rw [← Matrix.mul_assoc (diagSqrtInvMetricMatrix K w k),
      ← Matrix.mul_assoc (diagSqrtInvMetricMatrix K w k),
      diag_sqrt_inv_mul_sqrt K hw k, Matrix.one_mul, Matrix.mul_assoc,
      diag_sqrt_inv_mul_sqrt K hw k, Matrix.mul_one]
  rw [heq]; exact (hu2.mul h).mul hu1

/-- Orthonormal isometric identification
`K.HilbertChain k ≃ₗᵢ[ℝ] EuclideanSpace ℝ (K.RealizationCell k)` sending `K.hilbertBasis k c` to
the standard Euclidean basis vector. -/
def hilbertChainEquivEuclidean (k : ℕ) [Fintype (K.RealizationCell k)] :
    K.HilbertChain k ≃ₗᵢ[ℝ] EuclideanSpace ℝ (K.RealizationCell k) where
  toFun x := WithLp.toLp 2 (fun c ↦ x c)
  invFun y := ⟨y.ofLp, Memℓp.all _⟩
  left_inv _ := by ext c; rfl
  right_inv _ := by ext c; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, tsum_fintype]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, sq]; rfl

/-- Action of `hilbertChainEquivEuclidean` on `K.hilbertBasis k c`. -/
@[simp]
theorem hilbertChainEquivEuclidean_hilbertBasis (k : ℕ) [Fintype (K.RealizationCell k)]
    (c : K.RealizationCell k) :
    hilbertChainEquivEuclidean K k (K.hilbertBasis k c) =
      EuclideanSpace.basisFun (K.RealizationCell k) ℝ c := by
  classical
  ext d
  rw [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  change (K.hilbertBasis k c) d = ite (d = c) 1 0
  by_cases hd : d = c
  · subst hd; simp
  · simp [hd]

/-- Under `hilbertChainEquivEuclidean K k`, the symmetric weighted chain Laplacian
`\widehat{\Delta}_k^W` coincides with `AbstractSimplicialComplex.hodgeLaplacian`. -/
theorem toEuclideanLin_symChainLaplacianMatrix_eq_hodgeLaplacian
    {w : ∀ k : ℕ, K.RealizationCell k → ℝ} (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    [Fintype (K.RealizationCell k)] :
    (symChainLaplacianMatrix K w k).toEuclideanLin =
      (hilbertChainEquivEuclidean K k).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        K.hodgeLaplacian hw k ∘L
          (hilbertChainEquivEuclidean K k).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  classical
  let e := hilbertChainEquivEuclidean K k
  let := Fintype.ofFinite (K.RealizationCell (k + 1))
  let := finite_orderedPrevCell K k
  let := Fintype.ofFinite (K.OrderedPrevCell k)
  ext1 x
  have hx : x = ∑ c : K.RealizationCell k,
      x c • EuclideanSpace.basisFun (K.RealizationCell k) ℝ c := by
    ext d; simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  conv_rhs => rw [hx, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [map_smul]; congr 1; ext d
  have hlhs : ((symChainLaplacianMatrix K w k).toEuclideanLin
      (EuclideanSpace.basisFun (K.RealizationCell k) ℝ c)) d =
      symChainLaplacianMatrix K w k d c := by
    rw [Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply, WithLp.ofLp_toLp,
      PiLp.ofLp_single, Matrix.mulVec_single_one, Matrix.col_apply]
  have hbasis : EuclideanSpace.basisFun (K.RealizationCell k) ℝ c =
      e (K.hilbertBasis k c) := (hilbertChainEquivEuclidean_hilbertBasis K k c).symm
  have hrhs_coord :
      (e (K.hodgeLaplacian hw k (e.symm (e (K.hilbertBasis k c))))) d =
        ⟪K.hilbertBasis k d, K.hodgeLaplacian hw k (K.hilbertBasis k c)⟫_ℝ := by
    rw [e.symm_apply_apply, K.inner_hilbertBasis_left]; rfl
  change _ = (e (K.hodgeLaplacian hw k (e.symm
    (EuclideanSpace.basisFun (K.RealizationCell k) ℝ c)))) d
  rw [hlhs, hbasis, hrhs_coord]
  have hbd_inner : ∀ (m : ℕ) (σ : K.RealizationCell m) (τ : K.RealizationCell (m + 1)),
      ⟪K.hilbertBasis m σ, K.weightedBoundary hw m (K.hilbertBasis (m + 1) τ)⟫_ℝ =
        Real.sqrt (w m σ) * boundaryMatrix K m σ τ * (Real.sqrt (w (m + 1) τ))⁻¹ := by
    intro m σ τ
    rw [K.weightedBoundary_hilbertBasis hw m τ, inner_sum]
    simp_rw [inner_smul_right]
    by_cases hsub : σ.1.1 ⊆ τ.1.1
    · obtain ⟨j, hj⟩ := (τ.exists_face_eq_iff_subset σ).mpr hsub
      rw [Finset.sum_eq_single j]
      · rw [hj, K.inner_hilbertBasis_left, K.hilbertBasis_apply_self, mul_one,
          boundaryMatrix_apply, ← hj, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face,
          Real.sqrt_div (hw m (τ.face j)).le]
        ring
      · intro i _ hij
        have hne : τ.face i ≠ σ := fun h ↦ hij (τ.face_injective (h.trans hj.symm))
        rw [K.inner_hilbertBasis_left, K.hilbertBasis_apply_of_ne m hne.symm, mul_zero]
      · simp
    · rw [Finset.sum_eq_zero, boundaryMatrix_apply,
        TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℝ τ σ hsub,
        mul_zero, zero_mul]
      intro j _
      have hne : τ.face j ≠ σ := fun h ↦ hsub (h ▸ RealizationCell.face_val_subset τ j)
      rw [K.inner_hilbertBasis_left, K.hilbertBasis_apply_of_ne m hne.symm, mul_zero]
  have hadj_coord (m : ℕ) (σ : K.RealizationCell m) (τ : K.RealizationCell (m + 1)) :
      (ContinuousLinearMap.adjoint (K.weightedBoundary hw m) (K.hilbertBasis m σ)) τ =
        Real.sqrt (w m σ) * boundaryMatrix K m σ τ * (Real.sqrt (w (m + 1) τ))⁻¹ := by
    rw [← K.inner_hilbertBasis_left (m + 1) τ, ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm, hbd_inner]
  have hup_entry :
      ⟪K.hilbertBasis k d,
        (K.weightedBoundary hw k ∘L
          ContinuousLinearMap.adjoint (K.weightedBoundary hw k)) (K.hilbertBasis k c)⟫_ℝ =
      (diagSqrtMetricMatrix K w k * boundaryMatrix K k * diagInvMetricMatrix K w (k + 1) *
        (boundaryMatrix K k)ᵀ * diagSqrtMetricMatrix K w k) d c := by
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
      lp.inner_eq_tsum, tsum_fintype]
    simp only [RCLike.inner_apply, conj_trivial, hadj_coord]
    rw [diagSqrtMetricMatrix_eq K, diagInvMetricMatrix_eq K, Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [show (w (k + 1) τ)⁻¹ = ((Real.sqrt (w (k + 1) τ))⁻¹) ^ 2 by
      rw [inv_pow, Real.sq_sqrt (hw (k + 1) τ).le]]
    ring
  rw [symChainLaplacianMatrix_eq K w k, Matrix.add_apply]
  cases k with
  | zero =>
    rw [K.hodgeLaplacian_zero hw, outBoundaryMatrix_zero,
      Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply, zero_add]
    exact hup_entry.symm
  | succ m =>
    let := Fintype.ofFinite (K.RealizationCell m)
    have hdown_entry :
        ⟪K.hilbertBasis (m + 1) d,
          (ContinuousLinearMap.adjoint (K.weightedBoundary hw m) ∘L
            K.weightedBoundary hw m) (K.hilbertBasis (m + 1) c)⟫_ℝ =
        (diagSqrtInvMetricMatrix K w (m + 1) * (boundaryMatrix K m)ᵀ *
          diagMetricMatrix K w m * boundaryMatrix K m *
          diagSqrtInvMetricMatrix K w (m + 1)) d c := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        lp.inner_eq_tsum, tsum_fintype]
      simp only [RCLike.inner_apply, conj_trivial, ← K.inner_hilbertBasis_left m, hbd_inner]
      rw [diagSqrtInvMetricMatrix_eq K, diagMetricMatrix_eq K,
        Matrix.mul_diagonal, Matrix.mul_apply]
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      conv_rhs => rw [← Real.sq_sqrt (hw m σ).le]
      ring
    rw [K.hodgeLaplacian_succ hw m, outBoundaryMatrix_succ, prevMetricMatrix_succ, add_apply,
      inner_add_right, hup_entry, hdown_entry]
    exact add_comm _ _

/-- `\widehat{\Delta}_k^W` is Hermitian (`IsHermitian` = real symmetric) for every weight
family `w`. -/
theorem isHermitian_symChainLaplacianMatrix
    (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (k : ℕ) :
    (symChainLaplacianMatrix K w k).IsHermitian := by
  classical
  let := Fintype.ofFinite (K.RealizationCell k)
  let := Fintype.ofFinite (K.RealizationCell (k + 1))
  let := finite_orderedPrevCell K k
  let := Fintype.ofFinite (K.OrderedPrevCell k)
  have hp : (prevMetricMatrix K (diagMetricMatrix K w) k)ᵀ =
      prevMetricMatrix K (diagMetricMatrix K w) k := by
    cases k with
    | zero => ext i; exact PEmpty.elim i
    | succ m => exact Matrix.diagonal_transpose (w m)
  rw [symChainLaplacianMatrix_eq K w k]
  refine Matrix.IsHermitian.add ?_ ?_ <;>
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] <;>
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hp,
      diagSqrtInvMetricMatrix, diagSqrtMetricMatrix, diagInvMetricMatrix,
      Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- `\widehat{\Delta}_k^W` is positive semidefinite for every positive weight family `w`. -/
theorem posSemidef_symChainLaplacianMatrix
    {w : ∀ k : ℕ, K.RealizationCell k → ℝ} (hw : K.IsPositiveSimplicialWeight w) (k : ℕ) :
    (symChainLaplacianMatrix K w k).PosSemidef := by
  let := Fintype.ofFinite (K.RealizationCell k)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_symChainLaplacianMatrix K w k, fun x ↦ ?_⟩
  let e := hilbertChainEquivEuclidean K k
  let v : EuclideanSpace ℝ (K.RealizationCell k) := WithLp.toLp 2 x
  have h1 : star x ⬝ᵥ (symChainLaplacianMatrix K w k *ᵥ x) =
      ⟪v, (symChainLaplacianMatrix K w k).toEuclideanLin v⟫_ℝ := by
    rw [PiLp.inner_apply]
    simp only [Matrix.toLpLin_apply, star_trivial, dotProduct, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm (x i) _
  rw [h1, toEuclideanLin_symChainLaplacianMatrix_eq_hodgeLaplacian K hw k]
  change 0 ≤ ⟪v, e (K.hodgeLaplacian hw k (e.symm v))⟫_ℝ
  have h2 : ⟪v, e (K.hodgeLaplacian hw k (e.symm v))⟫_ℝ =
      ⟪K.hodgeLaplacian hw k (e.symm v), e.symm v⟫_ℝ := by
    conv_lhs => rw [← e.apply_symm_apply v, e.inner_map_map]
    exact real_inner_comm _ _
  rw [h2]
  exact (K.isPositive_hodgeLaplacian hw k).inner_nonneg_left _

/-- Betti-number identity for the symmetric weighted chain Laplacian:
`\dim \ker \widehat{\Delta}_k^W = \beta_k(K)`. -/
theorem finrank_ker_symChainLaplacianMatrix_eq_bettiNumber
    {w : ∀ k : ℕ, K.RealizationCell k → ℝ} (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    [Fintype (K.RealizationCell k)] :
    Module.finrank ℝ (LinearMap.ker (symChainLaplacianMatrix K w k).mulVecLin) =
      K.bettiNumber ℝ k := by
  let e := hilbertChainEquivEuclidean K k
  have hbridge : ∀ y : EuclideanSpace ℝ (K.RealizationCell k),
      (symChainLaplacianMatrix K w k).toEuclideanLin y = e (K.hodgeLaplacian hw k (e.symm y)) :=
    fun y ↦ congrFun (congrArg DFunLike.coe
      (toEuclideanLin_symChainLaplacianMatrix_eq_hodgeLaplacian K hw k)) y
  have hker_eq : LinearMap.ker (symChainLaplacianMatrix K w k).mulVecLin ≃ₗ[ℝ]
      K.harmonicSubspace hw k :=
    { toFun := fun x ↦ ⟨e.symm (WithLp.toLp 2 x.1), by
        rw [K.mem_harmonicSubspace_iff]
        apply e.injective
        rw [← hbridge (WithLp.toLp 2 x.1), map_zero]
        ext σ
        change ((symChainLaplacianMatrix K w k).toEuclideanLin (WithLp.toLp 2 x.1)).ofLp σ = 0
        rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
        exact congrFun (LinearMap.mem_ker.mp x.2) σ⟩
      invFun := fun y ↦ ⟨(e y.1).ofLp, by
        rw [LinearMap.mem_ker]
        have hb := hbridge (e y.1)
        rw [e.symm_apply_apply, (K.mem_harmonicSubspace_iff hw k).mp y.2, map_zero] at hb
        ext σ; simpa [Matrix.toLpLin_apply] using congrFun (congrArg WithLp.ofLp hb) σ⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add e.symm (WithLp.toLp 2 _) (WithLp.toLp 2 _))
      map_smul' := fun r x ↦ Subtype.ext (map_smul e.symm r (WithLp.toLp 2 x.1)) }
  rw [hker_eq.finrank_eq, K.finrank_harmonicSubspace hw k]

/-- Betti-number identity for the weighted chain Laplacian: `\dim \ker L_k^W = \beta_k(K)`
for any positive weight family `w`. -/
theorem finrank_ker_chainLaplacianMatrix_eq_bettiNumber
    {w : ∀ k : ℕ, K.RealizationCell k → ℝ} (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    [Fintype (K.RealizationCell k)] :
    Module.finrank ℝ (LinearMap.ker (chainLaplacianMatrix K w k).mulVecLin) =
      K.bettiNumber ℝ k := by
  classical
  have hsym := symChainLaplacianMatrix_eq_conj K hw k
  let eU : (K.RealizationCell k → ℝ) ≃ₗ[ℝ] (K.RealizationCell k → ℝ) :=
    { toLinearMap := (diagSqrtMetricMatrix K w k).mulVecLin
      invFun := (diagSqrtInvMetricMatrix K w k).mulVecLin
      left_inv := fun x ↦ by simp [Matrix.mulVec_mulVec, diag_sqrt_inv_mul_sqrt K hw k]
      right_inv := fun x ↦ by simp [Matrix.mulVec_mulVec, diag_sqrt_mul_sqrt_inv K hw k] }
  have hker : LinearMap.ker (chainLaplacianMatrix K w k).mulVecLin ≃ₗ[ℝ]
      LinearMap.ker (symChainLaplacianMatrix K w k).mulVecLin :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨eU x, by
        rw [LinearMap.mem_ker]
        have hx0 : chainLaplacianMatrix K w k *ᵥ x = 0 := LinearMap.mem_ker.mp hx
        change symChainLaplacianMatrix K w k *ᵥ (diagSqrtMetricMatrix K w k *ᵥ x) = 0
        rw [Matrix.mulVec_mulVec, hsym, Matrix.mul_assoc _ _ (diagSqrtMetricMatrix K w k),
          diag_sqrt_inv_mul_sqrt K hw k, Matrix.mul_one, ← Matrix.mulVec_mulVec, hx0,
          Matrix.mulVec_zero]⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨eU.symm y, by
        rw [LinearMap.mem_ker]; apply eU.injective; rw [map_zero]
        have hy0 : symChainLaplacianMatrix K w k *ᵥ y = 0 := LinearMap.mem_ker.mp hy
        change diagSqrtMetricMatrix K w k *ᵥ
          (chainLaplacianMatrix K w k *ᵥ (diagSqrtInvMetricMatrix K w k *ᵥ y)) = 0
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← hsym, hy0]⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (eU.symm_apply_apply _)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (eU.apply_symm_apply _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add eU _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul eU _ _) }
  rw [hker.finrank_eq, finrank_ker_symChainLaplacianMatrix_eq_bettiNumber K hw k]

end WeightedChainAndSymmetricLaplacians

end Papers.arxiv_2607_18692
