module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Lin, Laura P. Schaposnik, "TAPS:
   Target-Aware Permanent Sampling for Graph Diffusion", arXiv:2609.37247,
   https://arxiv.org/abs/2609.37247. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Graph Diffusion Semigroup and Similarity Networks for TAPS

This module formalizes the weighted graph-Laplacian spectral decomposition, retained `K`-mode
graph-Fourier truncation, continuous-time heat diffusion semigroup `e^{-t L}`, and empirical
correlation and prospective environmental similarity `ResistorNetwork` constructors for
Target-Aware Permanent Sampling (TAPS).

## Main declarations

- **Weighted adjacency, degree, and ordered Laplacian eigendecomposition**:
  - `weightedAdjMatrix`, `degreeMatrix`, `laplacianMatrix_eq_degreeMatrix_sub_weightedAdjMatrix`:
    weighted adjacency matrix `W`, diagonal degree matrix `D`, and decomposition `L = D - W`.
  - `laplacianEigenvalues`, `laplacianFourierBasis`, `laplacianFourierBasis_transpose_mul_self`,
    `laplacianFourierBasis_mul_transpose_self`, `laplacianMatrix_mul_laplacianFourierBasis`,
    `laplacianMatrix_eq_fourier_spectral`, `laplacianEigenvalues_nonneg`,
    `monotone_laplacianEigenvalues`: increasing ordered graph-Fourier eigendecomposition
    `L = U Λ Uᵀ` with `0 ≤ λ_0 ≤ ⋯ ≤ λ_{n-1}`.
  - `card_pos_of_connected`, `laplacianEigenvalues_zero_of_connected`,
    `laplacianEigenvalues_pos_of_connected`, `sq_dotProduct_of_laplacianMatrix_mulVec_eq_zero`:
    strict spectral gap `0 = λ_0 < λ_1 ≤ ⋯ ≤ λ_{n-1}` and harmonic inner-product formula.
- **Retained `K`-mode eigenbases and heat diffusion semigroup**:
  - `IsRetainedEigenbasis`, `IsRetainedEigenbasis.eigenvalues_nonneg`, `retainedModes`,
    `retainedEigenvalues`, `isRetainedEigenbasis_retainedModes`: retained `K`-mode eigenbases.
  - `diffusionOp`, `diffuse`, `diffusionOp_zero`, `diffuse_zero`, `diffusionOp_add`, `diffuse_add`,
    `transpose_diffusionOp`, `diffuse_const`, `diffusionOp_mul_of_laplacian_mul`,
    `diffuse_mulVec_eq`, `diffusionOp_eq_fourier_spectral`: matrix heat semigroup `e^{-t L}`,
    modal decay, and constant-mode preservation.
- **Empirical correlation and prospective environmental similarity networks**:
  - `localCorrelationNetwork`, `globalCorrelationNetwork`,
    `globalCorrelationNetwork_eq_localCorrelationNetwork`, `environmentalSimilarityNetwork`,
    `supportGraph_environmentalSimilarityNetwork`,
    `connected_environmentalSimilarityNetwork_iff`.

## Source correspondence

- Section 2.1 of `arXiv:2609.37247`:
  - Eq. (1) and spectral ordering `0 = λ_0 < λ_1 ≤ ⋯ ≤ λ_{n-1}`:
    `laplacianEigenvalues`, `laplacianFourierBasis`, `laplacianMatrix_eq_fourier_spectral`,
    `laplacianEigenvalues_zero_of_connected`, `laplacianEigenvalues_pos_of_connected`.
  - Eq. (2): `IsRetainedEigenbasis`, `retainedModes`, `retainedEigenvalues`,
    `isRetainedEigenbasis_retainedModes`.
  - Eq. (3): `diffusionOp`, `diffuse`, `diffuse_const`,
    `diffusionOp_mul_of_laplacian_mul`, `diffuse_mulVec_eq`.
- Sections 3.2, 3.3 (Eq. (27)), and 4.6:
  `localCorrelationNetwork`, `globalCorrelationNetwork`, `environmentalSimilarityNetwork`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2609_37247

open ElectricalNetwork

/-! ### 1. Weighted Adjacency Matrix, Degree Matrix, and `L = D - W` -/

section WeightedAdjMatrix

variable {V : Type*} (N : ResistorNetwork V)

/-- The weighted adjacency matrix `W` of a resistor network `N`, with entries
`W u v = N.conductance u v`. -/
def weightedAdjMatrix : Matrix V V ℝ :=
  Matrix.of N.conductance

/-- Definitional expansion of `weightedAdjMatrix`. -/
theorem weightedAdjMatrix_def : weightedAdjMatrix N = Matrix.of N.conductance := rfl

@[simp, grind =]
theorem weightedAdjMatrix_apply (u v : V) : weightedAdjMatrix N u v = N.conductance u v := rfl

/-- Diagonal entries of `weightedAdjMatrix N` vanish. -/
theorem weightedAdjMatrix_self (v : V) : weightedAdjMatrix N v v = 0 := N.conductance_self v

/-- The weighted adjacency matrix is symmetric (`Wᵀ = W`). -/
theorem transpose_weightedAdjMatrix : (weightedAdjMatrix N)ᵀ = weightedAdjMatrix N := by
  ext u v; exact N.conductance_symm v u

/-- `weightedAdjMatrix N` satisfies `Matrix.IsSymm`. -/
theorem isSymm_weightedAdjMatrix : (weightedAdjMatrix N).IsSymm := transpose_weightedAdjMatrix N

/-- `weightedAdjMatrix N` is Hermitian. -/
theorem isHermitian_weightedAdjMatrix : (weightedAdjMatrix N).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact transpose_weightedAdjMatrix N

end WeightedAdjMatrix

section DegreeMatrix

variable {V : Type*} [Fintype V] [DecidableEq V] (N : ResistorNetwork V)

/-- The diagonal matrix `D = \mathrm{diag}(∑_u ω_{vu})` of weighted vertex degrees of `N`. -/
def degreeMatrix : Matrix V V ℝ :=
  Matrix.diagonal fun v ↦ ∑ u : V, N.conductance v u

/-- Definitional expansion of `degreeMatrix`. -/
theorem degreeMatrix_def :
    degreeMatrix N = Matrix.diagonal fun v ↦ ∑ u : V, N.conductance v u := rfl

@[simp, grind =]
theorem degreeMatrix_apply (u v : V) :
    degreeMatrix N u v = if u = v then ∑ w : V, N.conductance u w else 0 := by
  rw [degreeMatrix_def, Matrix.diagonal_apply]

/-- Diagonal `(v, v)`-entry of `degreeMatrix N`. -/
@[grind =]
theorem degreeMatrix_apply_diag (v : V) :
    degreeMatrix N v v = ∑ u : V, N.conductance v u := by simp

/-- Off-diagonal entries of `degreeMatrix N` vanish. -/
@[grind =]
theorem degreeMatrix_apply_ne {u v : V} (h : u ≠ v) :
    degreeMatrix N u v = 0 := by simp [h]

/-- The diagonal degree matrix is symmetric (`Dᵀ = D`). -/
theorem transpose_degreeMatrix : (degreeMatrix N)ᵀ = degreeMatrix N :=
  Matrix.diagonal_transpose _

/-- `degreeMatrix N` satisfies `Matrix.IsSymm`. -/
theorem isSymm_degreeMatrix : (degreeMatrix N).IsSymm := transpose_degreeMatrix N

/-- `degreeMatrix N` is Hermitian. -/
theorem isHermitian_degreeMatrix : (degreeMatrix N).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact transpose_degreeMatrix N

/-- Unnormalized weighted graph Laplacian decomposition `L = D - W`. -/
theorem laplacianMatrix_eq_degreeMatrix_sub_weightedAdjMatrix :
    N.laplacianMatrix = degreeMatrix N - weightedAdjMatrix N := by
  ext u v
  by_cases huv : u = v
  · subst huv
    simp [ResistorNetwork.laplacianMatrix_apply, N.conductance_self]
  · simp [ResistorNetwork.laplacianMatrix_apply, huv]

end DegreeMatrix

/-! ### 2. Increasing Ordered Laplacian Eigendecomposition -/

section ConnectedCard

variable {V : Type*} [Fintype V]

/-- Every connected resistor network has a nonempty vertex set (`0 < |V|`). -/
theorem card_pos_of_connected {N : ResistorNetwork V} (hN : N.Connected) : 0 < Fintype.card V :=
  @Fintype.card_pos V _ hN.nonempty

end ConnectedCard

section SpectralDecomposition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The eigenvalues `λ_0 ≤ λ_1 ≤ ⋯ ≤ λ_{|V|-1}` of `N.laplacianMatrix` ordered increasingly. -/
noncomputable def laplacianEigenvalues (N : ResistorNetwork V) : Fin (Fintype.card V) → ℝ :=
  fun i ↦ N.isHermitian_laplacianMatrix.eigenvalues₀ i.rev

/-- Definitional expansion of `laplacianEigenvalues`. -/
theorem laplacianEigenvalues_def (N : ResistorNetwork V) :
    laplacianEigenvalues N = fun i ↦ N.isHermitian_laplacianMatrix.eigenvalues₀ i.rev := rfl

/-- Evaluation of `laplacianEigenvalues N` at spectral index `i`. -/
@[simp, grind =]
theorem laplacianEigenvalues_apply (N : ResistorNetwork V) (i : Fin (Fintype.card V)) :
    laplacianEigenvalues N i = N.isHermitian_laplacianMatrix.eigenvalues₀ i.rev := rfl

/-- The orthonormal graph-Fourier basis matrix `U : Matrix V (Fin |V|) ℝ` whose columns `φ_0, …,
φ_{|V|-1}` are unit eigenvectors of `N.laplacianMatrix` ordered to match
`laplacianEigenvalues N`. -/
noncomputable def laplacianFourierBasis (N : ResistorNetwork V) :
    Matrix V (Fin (Fintype.card V)) ℝ :=
  Matrix.of fun v i ↦
    (N.isHermitian_laplacianMatrix.eigenvectorBasis
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) i.rev)).ofLp v

/-- Definitional expansion of `laplacianFourierBasis`. -/
theorem laplacianFourierBasis_def (N : ResistorNetwork V) :
    laplacianFourierBasis N =
      Matrix.of fun v i ↦
        (N.isHermitian_laplacianMatrix.eigenvectorBasis
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) i.rev)).ofLp v := rfl

/-- Entry `(v, i)` of `laplacianFourierBasis N`. -/
@[simp, grind =]
theorem laplacianFourierBasis_apply (N : ResistorNetwork V) (v : V) (i : Fin (Fintype.card V)) :
    laplacianFourierBasis N v i =
      (N.isHermitian_laplacianMatrix.eigenvectorBasis
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) i.rev)).ofLp v := rfl

private noncomputable def spectralIndexEquiv : Fin (Fintype.card V) ≃ V :=
  Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)))

private lemma laplacianFourierBasis_eq_submatrix (N : ResistorNetwork V) :
    laplacianFourierBasis N =
      (N.isHermitian_laplacianMatrix.eigenvectorUnitary.1 : Matrix V V ℝ).submatrix id
        spectralIndexEquiv := by
  ext v i
  rfl

private lemma eigenvalues_spectralIndexEquiv (N : ResistorNetwork V) (i : Fin (Fintype.card V)) :
    N.isHermitian_laplacianMatrix.eigenvalues (spectralIndexEquiv (V := V) i) =
      laplacianEigenvalues N i := by
  dsimp only [spectralIndexEquiv, Equiv.trans_apply, Fin.revPerm_apply, laplacianEigenvalues]
  exact N.isHermitian_laplacianMatrix.eigenvalues_apply_equivOfCardEq i.rev

/-- Column orthonormality of the graph-Fourier basis: `Uᵀ * U = I`. -/
theorem laplacianFourierBasis_transpose_mul_self (N : ResistorNetwork V) :
    (laplacianFourierBasis N)ᵀ * laplacianFourierBasis N = 1 := by
  set U₀ : Matrix V V ℝ := N.isHermitian_laplacianMatrix.eigenvectorUnitary.1
  have hU₀ : U₀ᵀ * U₀ = 1 := by
    have h := Unitary.coe_star_mul_self N.isHermitian_laplacianMatrix.eigenvectorUnitary
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [laplacianFourierBasis_eq_submatrix, Matrix.transpose_submatrix]
  have hmul :
      U₀ᵀ.submatrix (spectralIndexEquiv (V := V)) id *
          U₀.submatrix id (spectralIndexEquiv (V := V)) =
        (U₀ᵀ * U₀).submatrix (spectralIndexEquiv (V := V)) (spectralIndexEquiv (V := V)) :=
    Matrix.submatrix_mul_equiv U₀ᵀ U₀ _ (Equiv.refl V) _
  rw [show (id : V → V) = Equiv.refl V from rfl]
  exact hmul.trans (by rw [hU₀]; exact Matrix.submatrix_one_equiv (spectralIndexEquiv (V := V)))

/-- Row orthogonality of the graph-Fourier basis: `U * Uᵀ = I`. -/
theorem laplacianFourierBasis_mul_transpose_self (N : ResistorNetwork V) :
    laplacianFourierBasis N * (laplacianFourierBasis N)ᵀ = 1 := by
  set U₀ : Matrix V V ℝ := N.isHermitian_laplacianMatrix.eigenvectorUnitary.1
  have hU₀ : U₀ * U₀ᵀ = 1 := by
    have h := Unitary.coe_mul_star_self N.isHermitian_laplacianMatrix.eigenvectorUnitary
    rwa [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [laplacianFourierBasis_eq_submatrix, Matrix.transpose_submatrix]
  have hmul :
      U₀.submatrix id (spectralIndexEquiv (V := V)) *
          U₀ᵀ.submatrix (spectralIndexEquiv (V := V)) id =
        (U₀ * U₀ᵀ).submatrix id id :=
    Matrix.submatrix_mul_equiv U₀ U₀ᵀ id (spectralIndexEquiv (V := V)) id
  exact hmul.trans (by rw [hU₀]; rfl)

/-- Matrix eigenvector equation `L * U = U * \mathrm{diag}(λ)` for the graph-Fourier basis. -/
theorem laplacianMatrix_mul_laplacianFourierBasis (N : ResistorNetwork V) :
    N.laplacianMatrix * laplacianFourierBasis N =
      laplacianFourierBasis N * Matrix.diagonal (laplacianEigenvalues N) := by
  ext v i
  set w := spectralIndexEquiv (V := V) i
  have hcol : (N.laplacianMatrix * laplacianFourierBasis N) v i =
      (N.laplacianMatrix *ᵥ ⇑(N.isHermitian_laplacianMatrix.eigenvectorBasis w)) v := by
    simp [laplacianFourierBasis_apply, w, spectralIndexEquiv, Matrix.mul_apply, Matrix.mulVec,
      dotProduct]
  rw [hcol, N.isHermitian_laplacianMatrix.mulVec_eigenvectorBasis w, Pi.smul_apply, smul_eq_mul,
    eigenvalues_spectralIndexEquiv, Matrix.mul_diagonal, laplacianFourierBasis_apply]
  dsimp only [w, spectralIndexEquiv, Equiv.trans_apply, Fin.revPerm_apply]
  exact mul_comm _ _

/-- Orthogonal graph-Fourier spectral decomposition `L = U * \mathrm{diag}(λ) * Uᵀ`. -/
theorem laplacianMatrix_eq_fourier_spectral (N : ResistorNetwork V) :
    N.laplacianMatrix =
      laplacianFourierBasis N * Matrix.diagonal (laplacianEigenvalues N) *
        (laplacianFourierBasis N)ᵀ := by
  calc N.laplacianMatrix
      = N.laplacianMatrix * (laplacianFourierBasis N * (laplacianFourierBasis N)ᵀ) := by
        rw [laplacianFourierBasis_mul_transpose_self, Matrix.mul_one]
    _ = (N.laplacianMatrix * laplacianFourierBasis N) * (laplacianFourierBasis N)ᵀ := by
        rw [Matrix.mul_assoc]
    _ = laplacianFourierBasis N * Matrix.diagonal (laplacianEigenvalues N) *
          (laplacianFourierBasis N)ᵀ := by
        rw [laplacianMatrix_mul_laplacianFourierBasis]

/-- Every Laplacian eigenvalue `λ_i` of a resistor network is nonnegative. -/
theorem laplacianEigenvalues_nonneg (N : ResistorNetwork V) (i : Fin (Fintype.card V)) :
    0 ≤ laplacianEigenvalues N i :=
  N.posSemidef_laplacianMatrix.eigenvalues₀_nonneg i.rev

/-- The Laplacian eigenvalues `laplacianEigenvalues N` are monotonically nondecreasing. -/
theorem monotone_laplacianEigenvalues (N : ResistorNetwork V) :
    Monotone (laplacianEigenvalues N) := fun _ _ hij ↦
  N.isHermitian_laplacianMatrix.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- On a connected network, the smallest Laplacian eigenvalue `λ_0` vanishes. -/
theorem laplacianEigenvalues_zero_of_connected {N : ResistorNetwork V} (hN : N.Connected) :
    laplacianEigenvalues N ⟨0, card_pos_of_connected hN⟩ = 0 := by
  rw [laplacianEigenvalues_apply]
  refine N.posSemidef_laplacianMatrix.eigenvalues₀_eq_zero_of_rank_le
    (N.rank_laplacianMatrix_of_connected hN).le _ ?_
  simp [Fin.rev]

/-- On a connected network, every Laplacian eigenvalue `λ_i` with `0 < i` is strictly positive
(`0 = λ_0 < λ_1 ≤ ⋯ ≤ λ_{n-1}`). -/
theorem laplacianEigenvalues_pos_of_connected {N : ResistorNetwork V} (hN : N.Connected)
    {i : Fin (Fintype.card V)} (hi : 0 < i.1) :
    0 < laplacianEigenvalues N i := by
  refine lt_of_le_of_ne (laplacianEigenvalues_nonneg N i) fun h0 ↦ ?_
  have hzero : ∀ k : Fin (Fintype.card V), (i.rev : ℕ) ≤ k →
      N.isHermitian_laplacianMatrix.eigenvalues₀ k = 0 := fun k hk ↦
    le_antisymm
      ((N.isHermitian_laplacianMatrix.eigenvalues₀_antitone hk).trans h0.symm.le)
      (N.posSemidef_laplacianMatrix.eigenvalues₀_nonneg k)
  have hrank : N.laplacianMatrix.rank ≤ (i.rev : ℕ) :=
    (N.posSemidef_laplacianMatrix.rank_le_iff_eigenvalues₀_eq_zero (i.rev : ℕ)).mpr hzero
  rw [N.rank_laplacianMatrix_of_connected hN, Fin.val_rev] at hrank
  omega

/-- On a connected network, any unit harmonic vector `φ` (`L φ = 0`, `φ ⬝ᵥ φ = 1`) pairs with
`c : V → ℝ` as `(φ ⬝ᵥ c) ^ 2 = (∑ v, c v) ^ 2 / |V|`. -/
theorem sq_dotProduct_of_laplacianMatrix_mulVec_eq_zero {N : ResistorNetwork V}
    (hN : N.Connected) {φ : V → ℝ} (hLφ : N.laplacianMatrix.mulVec φ = 0) (hunit : φ ⬝ᵥ φ = 1)
    (c : V → ℝ) :
    (φ ⬝ᵥ c) ^ 2 = (∑ v : V, c v) ^ 2 / (Fintype.card V : ℝ) := by
  obtain ⟨a, ha⟩ := (N.laplacianMatrix_mulVec_eq_zero_iff_const_of_connected hN φ).mp hLφ
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (card_pos_of_connected hN)
  have ha_sq : (Fintype.card V : ℝ) * a ^ 2 = 1 := by
    simpa [dotProduct, ha, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq] using hunit
  have hdot : φ ⬝ᵥ c = a * ∑ v : V, c v := by
    simp [dotProduct, ha, ← Finset.mul_sum]
  rw [hdot, eq_div_iff hn_pos.ne']
  calc (a * ∑ v : V, c v) ^ 2 * (Fintype.card V : ℝ)
      = ((Fintype.card V : ℝ) * a ^ 2) * (∑ v : V, c v) ^ 2 := by ring
    _ = (∑ v : V, c v) ^ 2 := by rw [ha_sq, one_mul]

/-! ### 3. Retained `K`-Mode Eigenbases and Canonical Truncation -/

/-- `(U_K, lam)` is a retained `K`-mode orthonormal eigenbasis of `N.laplacianMatrix` if the
columns of `U_K` are orthonormal (`U_Kᵀ * U_K = 1`), satisfy `L * U_K = U_K * \mathrm{diag}(lam)`,
and `lam` is monotonically nondecreasing. -/
def IsRetainedEigenbasis (N : ResistorNetwork V) {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) : Prop :=
  U_Kᵀ * U_K = 1 ∧ N.laplacianMatrix * U_K = U_K * Matrix.diagonal lam ∧ Monotone lam

@[simp, grind =]
theorem isRetainedEigenbasis_iff (N : ResistorNetwork V) {K : ℕ} (U_K : Matrix V (Fin K) ℝ)
    (lam : Fin K → ℝ) :
    IsRetainedEigenbasis N U_K lam ↔
      U_Kᵀ * U_K = 1 ∧ N.laplacianMatrix * U_K = U_K * Matrix.diagonal lam ∧ Monotone lam :=
  Iff.rfl

/-- Column orthonormality `U_Kᵀ * U_K = 1` of a retained eigenbasis. -/
theorem IsRetainedEigenbasis.transpose_mul_self {N : ResistorNetwork V} {K : ℕ}
    {U_K : Matrix V (Fin K) ℝ} {lam : Fin K → ℝ} (hE : IsRetainedEigenbasis N U_K lam) :
    U_Kᵀ * U_K = 1 := hE.1

/-- Matrix eigenvalue identity `L * U_K = U_K * \mathrm{diag}(lam)` of a retained eigenbasis. -/
theorem IsRetainedEigenbasis.laplacianMatrix_mul {N : ResistorNetwork V} {K : ℕ}
    {U_K : Matrix V (Fin K) ℝ} {lam : Fin K → ℝ} (hE : IsRetainedEigenbasis N U_K lam) :
    N.laplacianMatrix * U_K = U_K * Matrix.diagonal lam := hE.2.1

/-- Monotonicity of the retained eigenvalues `lam`. -/
theorem IsRetainedEigenbasis.monotone {N : ResistorNetwork V} {K : ℕ}
    {U_K : Matrix V (Fin K) ℝ} {lam : Fin K → ℝ} (hE : IsRetainedEigenbasis N U_K lam) :
    Monotone lam := hE.2.2

omit [DecidableEq V] in
private lemma col_dotProduct_self_of_transpose_mul_self {K : ℕ} {U_K : Matrix V (Fin K) ℝ}
    (hU : U_Kᵀ * U_K = 1) (ℓ : Fin K) :
    (fun v ↦ U_K v ℓ) ⬝ᵥ (fun v ↦ U_K v ℓ) = 1 := by
  have h := congrFun (congrFun hU ℓ) ℓ
  simpa [Matrix.mul_apply, dotProduct] using h

private lemma laplacianMatrix_mulVec_col_of_mul_diagonal {N : ResistorNetwork V} {K : ℕ}
    {U_K : Matrix V (Fin K) ℝ} {lam : Fin K → ℝ}
    (hLU : N.laplacianMatrix * U_K = U_K * Matrix.diagonal lam) (ℓ : Fin K) :
    N.laplacianMatrix.mulVec (fun v ↦ U_K v ℓ) = lam ℓ • fun v ↦ U_K v ℓ := by
  funext v
  have h := congrFun (congrFun hLU v) ℓ
  rw [Matrix.mul_diagonal] at h
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using h

/-- Every eigenvalue in a retained eigenbasis of `N.laplacianMatrix` is nonnegative. -/
theorem IsRetainedEigenbasis.eigenvalues_nonneg {N : ResistorNetwork V} {K : ℕ}
    {U_K : Matrix V (Fin K) ℝ} {lam : Fin K → ℝ} (hE : IsRetainedEigenbasis N U_K lam)
    (ℓ : Fin K) : 0 ≤ lam ℓ := by
  set φ : V → ℝ := fun v ↦ U_K v ℓ
  have hunit : φ ⬝ᵥ φ = 1 := col_dotProduct_self_of_transpose_mul_self hE.1 ℓ
  have hLφ : N.laplacianMatrix.mulVec φ = lam ℓ • φ :=
    laplacianMatrix_mulVec_col_of_mul_diagonal hE.2.1 ℓ
  have hquad : φ ⬝ᵥ N.laplacianMatrix.mulVec φ = lam ℓ := by
    rw [hLφ, dotProduct_smul, smul_eq_mul, hunit, mul_one]
  linarith [N.dotProduct_laplacianMatrix_mulVec φ, N.dirichletEnergy_nonneg φ, hquad]

/-- The full graph-Fourier basis `(laplacianFourierBasis N, laplacianEigenvalues N)` is a retained
eigenbasis of bandwidth `|V|`. -/
theorem isRetainedEigenbasis_laplacianFourierBasis (N : ResistorNetwork V) :
    IsRetainedEigenbasis N (laplacianFourierBasis N) (laplacianEigenvalues N) :=
  ⟨laplacianFourierBasis_transpose_mul_self N, laplacianMatrix_mul_laplacianFourierBasis N,
    monotone_laplacianEigenvalues N⟩

/-- Canonical `K`-mode retained eigenvector matrix `U_K = [φ_0 ⋯ φ_{K-1}]` obtained by keeping the
first `K` columns of `laplacianFourierBasis N`. -/
noncomputable def retainedModes (N : ResistorNetwork V) (K : ℕ) (hK : K ≤ Fintype.card V) :
    Matrix V (Fin K) ℝ :=
  (laplacianFourierBasis N).submatrix id (Fin.castLE hK)

/-- Definitional expansion of `retainedModes`. -/
theorem retainedModes_def (N : ResistorNetwork V) (K : ℕ) (hK : K ≤ Fintype.card V) :
    retainedModes N K hK = (laplacianFourierBasis N).submatrix id (Fin.castLE hK) := rfl

@[simp, grind =]
theorem retainedModes_apply (N : ResistorNetwork V) (K : ℕ) (hK : K ≤ Fintype.card V)
    (v : V) (ℓ : Fin K) :
    retainedModes N K hK v ℓ = laplacianFourierBasis N v (Fin.castLE hK ℓ) := rfl

/-- Canonical `K`-mode retained eigenvalues `λ_0, …, λ_{K-1}` obtained by restricting
`laplacianEigenvalues N` to the first `K` indices. -/
noncomputable def retainedEigenvalues (N : ResistorNetwork V) (K : ℕ) (hK : K ≤ Fintype.card V) :
    Fin K → ℝ :=
  fun ℓ ↦ laplacianEigenvalues N (Fin.castLE hK ℓ)

/-- Definitional expansion of `retainedEigenvalues`. -/
theorem retainedEigenvalues_def (N : ResistorNetwork V) (K : ℕ) (hK : K ≤ Fintype.card V) :
    retainedEigenvalues N K hK = fun ℓ ↦ laplacianEigenvalues N (Fin.castLE hK ℓ) := rfl

@[simp, grind =]
theorem retainedEigenvalues_apply (N : ResistorNetwork V) (K : ℕ) (hK : K ≤ Fintype.card V)
    (ℓ : Fin K) :
    retainedEigenvalues N K hK ℓ = laplacianEigenvalues N (Fin.castLE hK ℓ) := rfl

/-- The canonical `K`-mode truncation `(retainedModes N K hK, retainedEigenvalues N K hK)` satisfies
`IsRetainedEigenbasis`. -/
theorem isRetainedEigenbasis_retainedModes (N : ResistorNetwork V) {K : ℕ}
    (hK : K ≤ Fintype.card V) :
    IsRetainedEigenbasis N (retainedModes N K hK) (retainedEigenvalues N K hK) := by
  refine ⟨?_, ?_, fun i j hij ↦ monotone_laplacianEigenvalues N hij⟩
  · ext i j
    have h := congrFun (congrFun (laplacianFourierBasis_transpose_mul_self N) (Fin.castLE hK i))
      (Fin.castLE hK j)
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using h
  · ext v ℓ
    have h := congrFun (congrFun (laplacianMatrix_mul_laplacianFourierBasis N) v)
      (Fin.castLE hK ℓ)
    rw [Matrix.mul_diagonal] at h ⊢
    simpa [Matrix.mul_apply] using h

/-- On a connected network, the leading retained eigenvalue `λ_0` vanishes whenever `1 ≤ K`. -/
theorem retainedEigenvalues_zero_of_connected {N : ResistorNetwork V} (hN : N.Connected) {K : ℕ}
    (hK_pos : 1 ≤ K) (hK : K ≤ Fintype.card V) :
    retainedEigenvalues N K hK ⟨0, hK_pos⟩ = 0 := by
  rw [retainedEigenvalues_apply]
  exact laplacianEigenvalues_zero_of_connected hN

/-- On a connected network, every retained eigenvalue `λ_ℓ` with `0 < ℓ` is strictly positive. -/
theorem retainedEigenvalues_pos_of_connected {N : ResistorNetwork V} (hN : N.Connected)
    {K : ℕ} (hK : K ≤ Fintype.card V) {ℓ : Fin K} (hℓ : 0 < ℓ.1) :
    0 < retainedEigenvalues N K hK ℓ :=
  laplacianEigenvalues_pos_of_connected hN hℓ

/-! ### 4. Graph Diffusion Semigroup -/

/-- The continuous-time graph diffusion operator `e^{-t L_N}` at time `t : ℝ`. -/
noncomputable def diffusionOp (N : ResistorNetwork V) (t : ℝ) : Matrix V V ℝ :=
  NormedSpace.exp (-t • N.laplacianMatrix)

/-- Definitional expansion of `diffusionOp`. -/
theorem diffusionOp_def (N : ResistorNetwork V) (t : ℝ) :
    diffusionOp N t = NormedSpace.exp (-t • N.laplacianMatrix) := rfl

/-- Graph diffusion evolution `x(t) = e^{-t L_N} x₀` of an initial vertex state `x₀ : V → ℝ`. -/
noncomputable def diffuse (N : ResistorNetwork V) (t : ℝ) (x₀ : V → ℝ) : V → ℝ :=
  (diffusionOp N t).mulVec x₀

/-- Definitional expansion of `diffuse`. -/
theorem diffuse_def (N : ResistorNetwork V) (t : ℝ) (x₀ : V → ℝ) :
    diffuse N t x₀ = (diffusionOp N t).mulVec x₀ := rfl

@[simp, grind =]
theorem diffusionOp_zero (N : ResistorNetwork V) : diffusionOp N 0 = 1 := by
  rw [diffusionOp_def, neg_zero, zero_smul, NormedSpace.exp_zero]

@[simp, grind =]
theorem diffuse_zero (N : ResistorNetwork V) (x₀ : V → ℝ) : diffuse N 0 x₀ = x₀ := by
  rw [diffuse_def, diffusionOp_zero, Matrix.one_mulVec]

/-- Semigroup law `e^{-(s + t) L_N} = e^{-s L_N} * e^{-t L_N}`. -/
theorem diffusionOp_add (N : ResistorNetwork V) (s t : ℝ) :
    diffusionOp N (s + t) = diffusionOp N s * diffusionOp N t := by
  rw [diffusionOp_def, diffusionOp_def, diffusionOp_def,
    show -(s + t) • N.laplacianMatrix = -s • N.laplacianMatrix + -t • N.laplacianMatrix by
      rw [neg_add, add_smul]]
  exact Matrix.exp_add_of_commute _ _
    (((Commute.refl N.laplacianMatrix).smul_left (-s)).smul_right (-t))

/-- Semigroup composition `diffuse N (s + t) x₀ = diffuse N s (diffuse N t x₀)`. -/
theorem diffuse_add (N : ResistorNetwork V) (s t : ℝ) (x₀ : V → ℝ) :
    diffuse N (s + t) x₀ = diffuse N s (diffuse N t x₀) := by
  rw [diffuse_def, diffuse_def, diffuse_def, diffusionOp_add, Matrix.mulVec_mulVec]

/-- The diffusion operator `e^{-t L_N}` is symmetric. -/
theorem transpose_diffusionOp (N : ResistorNetwork V) (t : ℝ) :
    (diffusionOp N t)ᵀ = diffusionOp N t := by
  rw [diffusionOp_def, ← Matrix.exp_transpose, Matrix.transpose_smul, N.laplacianMatrix_transpose]

/-- The diffusion operator `e^{-t L_N}` is Hermitian. -/
theorem isHermitian_diffusionOp (N : ResistorNetwork V) (t : ℝ) :
    (diffusionOp N t).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact transpose_diffusionOp N t

/-- Intertwining identity `e^{-t L_N} * U_K = U_K * \mathrm{diag}(e^{-t λ_ℓ})` for any matrix `U_K`
satisfying `L_N * U_K = U_K * \mathrm{diag}(lam)`. -/
theorem diffusionOp_mul_of_laplacian_mul {N : ResistorNetwork V} {K : ℕ}
    {U_K : Matrix V (Fin K) ℝ} {lam : Fin K → ℝ}
    (hLU : N.laplacianMatrix * U_K = U_K * Matrix.diagonal lam) (t : ℝ) :
    diffusionOp N t * U_K = U_K * Matrix.diagonal (fun ℓ ↦ Real.exp (-t * lam ℓ)) := by
  open scoped Matrix.Norms.Operator in
  set A : Matrix V V ℝ := -t • N.laplacianMatrix
  set D : Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal fun ℓ ↦ -t * lam ℓ
  have hAU : A * U_K = U_K * D := by
    have hD : -t • Matrix.diagonal lam = D := by
      ext i j; by_cases hij : i = j <;> simp [D, hij]
    rw [show A * U_K = -t • (N.laplacianMatrix * U_K) from Matrix.smul_mul (-t) _ _,
      hLU, ← Matrix.mul_smul, hD]
  have hpow : ∀ n : ℕ, A ^ n * U_K = U_K * D ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hAU, Matrix.mul_assoc, ← pow_succ']
  let rightMul : Matrix V V ℝ →+ Matrix V (Fin K) ℝ :=
    AddMonoidHom.mk' (fun M ↦ M * U_K) fun M₁ M₂ ↦ Matrix.add_mul M₁ M₂ U_K
  let leftMul : Matrix (Fin K) (Fin K) ℝ →+ Matrix V (Fin K) ℝ :=
    AddMonoidHom.mk' (fun M ↦ U_K * M) fun M₁ M₂ ↦ Matrix.mul_add U_K M₁ M₂
  have hsumL : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • A ^ n) * U_K) (NormedSpace.exp A * U_K) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).map rightMul
      (continuous_id.matrix_mul continuous_const)
  have hsumR : HasSum (fun n : ℕ ↦ U_K * ((n.factorial : ℝ)⁻¹ • D ^ n)) (U_K * NormedSpace.exp D) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) D).map leftMul
      (continuous_const.matrix_mul continuous_id)
  have hterm : (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ • A ^ n) * U_K) =
      fun n : ℕ ↦ U_K * ((n.factorial : ℝ)⁻¹ • D ^ n) := by
    funext n; rw [Matrix.smul_mul, hpow n, Matrix.mul_smul]
  have hexp : NormedSpace.exp A * U_K = U_K * NormedSpace.exp D :=
    hsumL.unique (hterm ▸ hsumR)
  have hexpD : NormedSpace.exp D = Matrix.diagonal (fun ℓ ↦ Real.exp (-t * lam ℓ)) := by
    rw [Matrix.exp_diagonal]
    congr 1; funext ℓ
    rw [Pi.exp_def, Real.exp_eq_exp_ℝ]
  rw [diffusionOp_def, hexp, hexpD]

/-- Spectral modal decay of a retained initial state `x₀ = U_K α` under graph diffusion:
`e^{-t L_N} (U_K α) = U_K (\mathrm{diag}(e^{-t λ_ℓ}) α)`. -/
theorem diffuse_mulVec_eq {N : ResistorNetwork V} {K : ℕ} {U_K : Matrix V (Fin K) ℝ}
    {lam : Fin K → ℝ} (hLU : N.laplacianMatrix * U_K = U_K * Matrix.diagonal lam) (t : ℝ)
    (α : Fin K → ℝ) :
    diffuse N t (U_K.mulVec α) =
      U_K.mulVec ((Matrix.diagonal fun ℓ ↦ Real.exp (-t * lam ℓ)).mulVec α) := by
  rw [diffuse_def, Matrix.mulVec_mulVec, diffusionOp_mul_of_laplacian_mul hLU t,
    ← Matrix.mulVec_mulVec]

/-- Constant spatial modes are preserved at all diffusion times:
`e^{-t L_N} (a • 1) = a • 1`. -/
@[simp]
theorem diffuse_const (N : ResistorNetwork V) (t a : ℝ) :
    diffuse N t (fun _ ↦ a) = fun _ ↦ a := by
  let U₁ : Matrix V (Fin 1) ℝ := Matrix.of fun _ _ ↦ a
  have hLU : N.laplacianMatrix * U₁ = U₁ * Matrix.diagonal (fun _ ↦ (0 : ℝ)) := by
    ext v i
    have hc : (N.laplacianMatrix * U₁) v i = (N.laplacianMatrix.mulVec (fun _ ↦ a)) v := by
      simp [U₁, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hc, N.laplacianMatrix_mulVec_const]; simp
  have hdiff := diffuse_mulVec_eq hLU t (fun _ ↦ (1 : ℝ))
  have hmul : U₁.mulVec (fun _ ↦ (1 : ℝ)) = fun _ ↦ a := by
    funext v; simp [U₁, Matrix.mulVec, dotProduct]
  simpa [hmul] using hdiff

/-- Spectral expansion of the diffusion operator in the full graph-Fourier basis:
`e^{-t L_N} = U * \mathrm{diag}(e^{-t λ_i}) * Uᵀ`. -/
theorem diffusionOp_eq_fourier_spectral (N : ResistorNetwork V) (t : ℝ) :
    diffusionOp N t =
      laplacianFourierBasis N *
        Matrix.diagonal (fun i ↦ Real.exp (-t * laplacianEigenvalues N i)) *
        (laplacianFourierBasis N)ᵀ := by
  calc diffusionOp N t
      = diffusionOp N t * (laplacianFourierBasis N * (laplacianFourierBasis N)ᵀ) := by
        rw [laplacianFourierBasis_mul_transpose_self, Matrix.mul_one]
    _ = (diffusionOp N t * laplacianFourierBasis N) * (laplacianFourierBasis N)ᵀ := by
        rw [Matrix.mul_assoc]
    _ = laplacianFourierBasis N *
          Matrix.diagonal (fun i ↦ Real.exp (-t * laplacianEigenvalues N i)) *
          (laplacianFourierBasis N)ᵀ := by
        rw [diffusionOp_mul_of_laplacian_mul (laplacianMatrix_mul_laplacianFourierBasis N) t]

end SpectralDecomposition

/-! ### 5. Empirical Correlation and Prospective Environmental Similarity Networks -/

section SimilarityNetworks

variable {V : Type*}

/-- Empirical correlation-weighted similarity network with local vertex distance scales `σ : V → ℝ`
and correlation exponent `q : ℝ`: on edges `G.Adj u v`, conductance is
`exp(-d(u, v)^2 / (σ u * σ v)) * max(ρ u v, 0)^q`, and `0` otherwise. -/
noncomputable def localCorrelationNetwork (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → V → ℝ) (hd : ∀ u v, d u v = d v u) (σ : V → ℝ)
    (ρ : V → V → ℝ) (hρ : ∀ u v, ρ u v = ρ v u) (q : ℝ) :
    ResistorNetwork V where
  conductance u v :=
    if G.Adj u v then Real.exp (-(d u v ^ 2 / (σ u * σ v))) * max (ρ u v) 0 ^ q else 0
  conductance_nonneg u v := by
    split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_max_right _ _) q)
    · exact le_rfl
  conductance_symm u v := by
    simp only [G.adj_comm u v, hd u v, mul_comm (σ u) (σ v), hρ u v]
  conductance_self u := by
    simp

/-- Definitional expansion of `localCorrelationNetwork`. -/
theorem localCorrelationNetwork_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → V → ℝ) (hd : ∀ u v, d u v = d v u) (σ : V → ℝ)
    (ρ : V → V → ℝ) (hρ : ∀ u v, ρ u v = ρ v u) (q : ℝ) :
    (localCorrelationNetwork G d hd σ ρ hρ q).conductance = fun u v ↦
      if G.Adj u v then Real.exp (-(d u v ^ 2 / (σ u * σ v))) * max (ρ u v) 0 ^ q else 0 := rfl

@[simp, grind =]
theorem localCorrelationNetwork_conductance (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → V → ℝ) (hd : ∀ u v, d u v = d v u) (σ : V → ℝ)
    (ρ : V → V → ℝ) (hρ : ∀ u v, ρ u v = ρ v u) (q : ℝ) (u v : V) :
    (localCorrelationNetwork G d hd σ ρ hρ q).conductance u v =
      if G.Adj u v then Real.exp (-(d u v ^ 2 / (σ u * σ v))) * max (ρ u v) 0 ^ q else 0 := rfl

/-- Empirical correlation-weighted similarity network with global distance scale `σ_d : ℝ` and
quadratic positive-correlation weight (`q = 2`): on edges `G.Adj u v`, conductance is
`exp(-(d(u, v) / σ_d)^2) * max(ρ u v, 0)^2`, and `0` otherwise. -/
noncomputable def globalCorrelationNetwork (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → V → ℝ) (hd : ∀ u v, d u v = d v u) (σ_d : ℝ)
    (ρ : V → V → ℝ) (hρ : ∀ u v, ρ u v = ρ v u) :
    ResistorNetwork V where
  conductance u v :=
    if G.Adj u v then Real.exp (-((d u v / σ_d) ^ 2)) * max (ρ u v) 0 ^ 2 else 0
  conductance_nonneg u v := by
    split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    · exact le_rfl
  conductance_symm u v := by
    simp only [G.adj_comm u v, hd u v, hρ u v]
  conductance_self u := by
    simp

/-- Definitional expansion of `globalCorrelationNetwork`. -/
theorem globalCorrelationNetwork_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → V → ℝ) (hd : ∀ u v, d u v = d v u) (σ_d : ℝ)
    (ρ : V → V → ℝ) (hρ : ∀ u v, ρ u v = ρ v u) :
    (globalCorrelationNetwork G d hd σ_d ρ hρ).conductance = fun u v ↦
      if G.Adj u v then Real.exp (-((d u v / σ_d) ^ 2)) * max (ρ u v) 0 ^ 2 else 0 := rfl

@[simp, grind =]
theorem globalCorrelationNetwork_conductance (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → V → ℝ) (hd : ∀ u v, d u v = d v u) (σ_d : ℝ)
    (ρ : V → V → ℝ) (hρ : ∀ u v, ρ u v = ρ v u) (u v : V) :
    (globalCorrelationNetwork G d hd σ_d ρ hρ).conductance u v =
      if G.Adj u v then Real.exp (-((d u v / σ_d) ^ 2)) * max (ρ u v) 0 ^ 2 else 0 := rfl

/-- `globalCorrelationNetwork` is the specialization of `localCorrelationNetwork` to constant
distance scale `fun _ ↦ σ_d` and exponent `q = 2`. -/
theorem globalCorrelationNetwork_eq_localCorrelationNetwork (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : V → V → ℝ) (hd : ∀ u v, d u v = d v u) (σ_d : ℝ)
    (ρ : V → V → ℝ) (hρ : ∀ u v, ρ u v = ρ v u) :
    globalCorrelationNetwork G d hd σ_d ρ hρ =
      localCorrelationNetwork G d hd (fun _ ↦ σ_d) ρ hρ 2 := by
  ext u v
  simp [div_pow, ← sq]

/-- Prospective greenfield environmental similarity network constructed from geographic distance
`d` (scale `σ_d`) and exogenous environmental feature distance `e` (scale `σ_e`): on edges
`G.Adj u v`, conductance is `exp(-(d(u, v) / σ_d)^2) * exp(-(e(u, v) / σ_e)^2)`, and `0`
otherwise. -/
noncomputable def environmentalSimilarityNetwork (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → V → ℝ) (hd : ∀ u v, d u v = d v u) (σ_d : ℝ)
    (e : V → V → ℝ) (he : ∀ u v, e u v = e v u) (σ_e : ℝ) :
    ResistorNetwork V where
  conductance u v :=
    if G.Adj u v then
      Real.exp (-((d u v / σ_d) ^ 2)) * Real.exp (-((e u v / σ_e) ^ 2))
    else 0
  conductance_nonneg u v := by
    split_ifs
    · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    · exact le_rfl
  conductance_symm u v := by
    simp only [G.adj_comm u v, hd u v, he u v]
  conductance_self u := by
    simp

/-- Definitional expansion of `environmentalSimilarityNetwork`. -/
theorem environmentalSimilarityNetwork_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → V → ℝ) (hd : ∀ u v, d u v = d v u) (σ_d : ℝ)
    (e : V → V → ℝ) (he : ∀ u v, e u v = e v u) (σ_e : ℝ) :
    (environmentalSimilarityNetwork G d hd σ_d e he σ_e).conductance = fun u v ↦
      if G.Adj u v then
        Real.exp (-((d u v / σ_d) ^ 2)) * Real.exp (-((e u v / σ_e) ^ 2))
      else 0 := rfl

@[simp, grind =]
theorem environmentalSimilarityNetwork_conductance (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → V → ℝ) (hd : ∀ u v, d u v = d v u) (σ_d : ℝ)
    (e : V → V → ℝ) (he : ∀ u v, e u v = e v u) (σ_e : ℝ) (u v : V) :
    (environmentalSimilarityNetwork G d hd σ_d e he σ_e).conductance u v =
      if G.Adj u v then
        Real.exp (-((d u v / σ_d) ^ 2)) * Real.exp (-((e u v / σ_e) ^ 2))
      else 0 := rfl

/-- Because Gaussian similarity weights are strictly positive on every edge, the support graph of
`environmentalSimilarityNetwork G d hd σ_d e he σ_e` equals `G`. -/
@[simp, grind =]
theorem supportGraph_environmentalSimilarityNetwork (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → V → ℝ) (hd : ∀ u v, d u v = d v u) (σ_d : ℝ)
    (e : V → V → ℝ) (he : ∀ u v, e u v = e v u) (σ_e : ℝ) :
    (environmentalSimilarityNetwork G d hd σ_d e he σ_e).supportGraph = G := by
  ext u v
  rw [ResistorNetwork.supportGraph_adj, environmentalSimilarityNetwork_conductance]
  by_cases hadj : G.Adj u v
  · simp [hadj, mul_pos (Real.exp_pos _) (Real.exp_pos _)]
  · simp [hadj]

/-- `environmentalSimilarityNetwork G d hd σ_d e he σ_e` is connected if and only if `G` is
connected. -/
theorem connected_environmentalSimilarityNetwork_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → V → ℝ) (hd : ∀ u v, d u v = d v u) (σ_d : ℝ)
    (e : V → V → ℝ) (he : ∀ u v, e u v = e v u) (σ_e : ℝ) :
    (environmentalSimilarityNetwork G d hd σ_d e he σ_e).Connected ↔ G.Connected := by
  rw [ResistorNetwork.connected_iff, supportGraph_environmentalSimilarityNetwork]

end SimilarityNetworks

end Papers.arxiv_2609_37247

end
