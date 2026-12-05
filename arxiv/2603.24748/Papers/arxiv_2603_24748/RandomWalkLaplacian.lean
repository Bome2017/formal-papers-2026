module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lusine Poghosyan, Anna Manucharyan,
   Mikayel Aramyan, Naira Hovakimyan, and Tigran Bakaryan, "Distributed MPC For Coordinated
   Path-Following", arXiv:2603.24748 (v1, DistributedMPCForCoordinated.tex),
   https://arxiv.org/abs/2603.24748v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.NormalizedAdjacency
public import Mathlib.Analysis.Matrix.Normed

/-!
# Random-Walk Normalized Laplacian and Spectral Diagonalization

This module formalizes the degree-matrix inversion, the random-walk normalized graph Laplacian
`D⁻¹ L`, its similarity to the symmetric normalized Laplacian `ℒ = D^{-1/2} L D^{-1/2}`, its
ascending spectrum `0 = λ₀ < λ₁ ≤ ⋯ ≤ λ_{N-1} ≤ 2` on connected undirected graphs, the explicit
similarity diagonalization `D⁻¹ L = V Λ V⁻¹` whose first column is the all-ones consensus vector
`1`, the pairwise disagreement reconstruction identity along non-consensus modes, `ℓ^∞` operator
norm positivity bounds for `V` and `V⁻¹`, and the concrete non-regular connected path graph `P₃`
benchmark witness.

## Main declarations

- **Connected-graph positive degree and inverse degree matrix**:
  `connected_degree_pos`, `connected_degree_pos_fin`, `connected_neighborFinset_nonempty_fin`,
  `invDegMatrix`, `invDegMatrix_def`, `invDegMatrix_apply_self`, `invDegMatrix_apply_of_ne`,
  `invDegMatrix_mulVec_apply`, `degMatrix_mul_invDegMatrix_eq_one`,
  `invDegMatrix_mul_degMatrix_eq_one`, `invSqrtDegMatrix_sq_eq_invDegMatrix`.
- **Random-walk normalized Laplacian**:
  `randomWalkLapMatrix`, `randomWalkLapMatrix_def`, `randomWalkLapMatrix_apply_self`,
  `randomWalkLapMatrix_apply_of_adj`, `randomWalkLapMatrix_apply_of_ne_not_adj`,
  `randomWalkLapMatrix_mulVec_apply`, `randomWalkLapMatrix_eq_one_sub_normWalkMatrix`,
  `randomWalkLapMatrix_eq_invSqrt_mul_normLap_mul_sqrt`, `randomWalkLapMatrix_mulVec_one`.
- **Ascending eigenvalues and diagonalization `D⁻¹ L = V Λ V⁻¹` on `Fin N`**:
  `randomWalkEigenvalues`, `randomWalkEigenvalues_def`,
  `randomWalkEigenvalues_eq_one_sub_normAdjEigenvalue`, `randomWalkEigenvalues_monotone`,
  `randomWalkEigenvalues_nonneg`, `randomWalkEigenvalues_le_two`,
  `randomWalkEigenvalues_zero_eq_zero`, `randomWalkEigenvalues_one_pos`,
  `randomWalkEigenvalues_pos_of_ne_zero`, `randomWalkEigenmatrix`, `randomWalkEigenmatrix_def`,
  `randomWalkEigenmatrixInv`, `randomWalkEigenmatrixInv_def`, `randomWalkEigenmatrix_mul_inv`,
  `randomWalkEigenmatrixInv_mul_self`, `randomWalkLapMatrix_eq_eigenmatrix_conj`,
  `eigenmatrixInv_mul_randomWalkLapMatrix_mul_eigenmatrix`,
  `randomWalkLapMatrix_mulVec_eigenmatrix_col`, `randomWalkEigenmatrix_col_zero`,
  `sub_mulVec_randomWalkEigenmatrix`, `one_le_mul_linfty_opNorm_randomWalkEigenmatrix`,
  `linfty_opNorm_randomWalkEigenmatrix_pos`, `linfty_opNorm_randomWalkEigenmatrixInv_pos`.
- **Concrete non-regular connected benchmark witness (`P₃` on `Fin 3`)**:
  `pathGraphThree`, `instDecidableRelPathGraphThreeAdj`, `pathGraphThree_adj`,
  `connected_pathGraphThree`, `degree_pathGraphThree`,
  `not_isSymm_randomWalkLapMatrix_pathGraphThree`, `randomWalkEigenvalues_pathGraphThree`.

## Source correspondence

Corresponds to Section IV.A of `DistributedMPCForCoordinated.tex`
(`arXiv:2603.24748v1`):
- Network assumption `\label{ass:graph}`, compact control law `\label{control2}`, and similarity
  `D⁻¹ L = D^{-1/2} ℒ D^{1/2}` (lines 386–392, 488–554): `connected_degree_pos`,
  `connected_degree_pos_fin`, `connected_neighborFinset_nonempty_fin`, `invDegMatrix`,
  `degMatrix_mul_invDegMatrix_eq_one`, `invDegMatrix_mul_degMatrix_eq_one`,
  `invSqrtDegMatrix_sq_eq_invDegMatrix`, `randomWalkLapMatrix`,
  `randomWalkLapMatrix_mulVec_apply`, `randomWalkLapMatrix_eq_one_sub_normWalkMatrix`,
  `randomWalkLapMatrix_eq_invSqrt_mul_normLap_mul_sqrt`, `randomWalkLapMatrix_mulVec_one`.
- Spectral ordering `0 = λ₁ < λ₂ ≤ ⋯ ≤ λ_N ≤ 2`, similarity diagonalization `D⁻¹ L = V Λ V⁻¹`
  with constant first column `1`, modal transformation `\label{varsub}`, and pairwise disagreement
  reconstruction (lines 555–592, 1104–1120): `randomWalkEigenvalues`,
  `randomWalkEigenvalues_monotone`, `randomWalkEigenvalues_nonneg`,
  `randomWalkEigenvalues_le_two`, `randomWalkEigenvalues_zero_eq_zero`,
  `randomWalkEigenvalues_one_pos`, `randomWalkEigenvalues_pos_of_ne_zero`,
  `randomWalkEigenmatrix`, `randomWalkEigenmatrixInv`, `randomWalkEigenmatrix_mul_inv`,
  `randomWalkEigenmatrixInv_mul_self`, `randomWalkLapMatrix_eq_eigenmatrix_conj`,
  `eigenmatrixInv_mul_randomWalkLapMatrix_mul_eigenmatrix`,
  `randomWalkEigenmatrix_col_zero`, `sub_mulVec_randomWalkEigenmatrix`,
  `one_le_mul_linfty_opNorm_randomWalkEigenmatrix`,
  `linfty_opNorm_randomWalkEigenmatrix_pos`, `linfty_opNorm_randomWalkEigenmatrixInv_pos`.
- Non-symmetry of `D⁻¹ L` on non-regular connected graphs (line 551): `pathGraphThree`,
  `connected_pathGraphThree`, `degree_pathGraphThree`,
  `not_isSymm_randomWalkLapMatrix_pathGraphThree`, `randomWalkEigenvalues_pathGraphThree`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_24748

open Finset Matrix SimpleGraph
open scoped InnerProductSpace

/-! ### 1. Connected-Graph Positive Degree, Inverse Degree Matrix, and Random-Walk Laplacian -/

section ConnectedDegree

/-- Every vertex of a connected simple graph on a nontrivial finite vertex type has strictly
positive degree. -/
theorem connected_degree_pos {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (v : V) : 0 < G.degree v :=
  hG.preconnected.degree_pos_of_nontrivial v

/-- Every vertex of a connected simple graph on `Fin N` with `2 ≤ N` has strictly positive
degree. -/
theorem connected_degree_pos_fin {N : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 2 ≤ N) (i : Fin N) : 0 < G.degree i := by
  have : Nontrivial (Fin N) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  exact connected_degree_pos hG i

/-- Every vertex of a connected simple graph on `Fin N` with `2 ≤ N` has a nonempty neighbor
finset. -/
theorem connected_neighborFinset_nonempty_fin {N : ℕ} {G : SimpleGraph (Fin N)}
    [DecidableRel G.Adj] (hG : G.Connected) (hN : 2 ≤ N) (i : Fin N) :
    (G.neighborFinset i).Nonempty := by
  rw [← Finset.card_pos, G.card_neighborFinset_eq_degree]
  exact connected_degree_pos_fin hG hN i

end ConnectedDegree

section RandomWalkLapMatrix

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The Moore–Penrose inverse degree matrix `D⁻¹` of a finite simple graph `G`, whose diagonal
entry at `v` is `(deg_G(v))⁻¹` (evaluating to `0` at isolated vertices `deg_G(v) = 0`). -/
noncomputable def invDegMatrix : Matrix V V ℝ :=
  Matrix.diagonal fun v ↦ (G.degree v : ℝ)⁻¹

/-- Definitional expansion of `invDegMatrix`. -/
theorem invDegMatrix_def :
    invDegMatrix G = Matrix.diagonal fun v ↦ (G.degree v : ℝ)⁻¹ :=
  rfl

@[simp, grind =]
theorem invDegMatrix_apply_self (v : V) :
    invDegMatrix G v v = (G.degree v : ℝ)⁻¹ := by
  simp [invDegMatrix_def]

@[simp, grind =]
theorem invDegMatrix_apply_of_ne {u v : V} (h : u ≠ v) :
    invDegMatrix G u v = 0 := by
  simp [invDegMatrix_def, h]

@[simp, grind =]
theorem invDegMatrix_mulVec_apply (x : V → ℝ) (v : V) :
    (invDegMatrix G *ᵥ x) v = (G.degree v : ℝ)⁻¹ * x v := by
  rw [invDegMatrix_def, Matrix.mulVec_diagonal]

/-- When every vertex of `G` has positive degree, `D * D⁻¹ = 1`. -/
theorem degMatrix_mul_invDegMatrix_eq_one (hdeg : ∀ v : V, 0 < G.degree v) :
    G.degMatrix ℝ * invDegMatrix G = 1 := by
  rw [degMatrix, invDegMatrix_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext v
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hdeg v).ne')

/-- When every vertex of `G` has positive degree, `D⁻¹ * D = 1`. -/
theorem invDegMatrix_mul_degMatrix_eq_one (hdeg : ∀ v : V, 0 < G.degree v) :
    invDegMatrix G * G.degMatrix ℝ = 1 := by
  rw [invDegMatrix_def, degMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext v
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hdeg v).ne')

/-- Squaring `G.invSqrtDegMatrix` recovers `invDegMatrix G` unconditionally. -/
theorem invSqrtDegMatrix_sq_eq_invDegMatrix :
    G.invSqrtDegMatrix * G.invSqrtDegMatrix = invDegMatrix G := by
  rw [G.invSqrtDegMatrix_def, invDegMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1
  funext v
  rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- The random-walk normalized Laplacian matrix `D⁻¹ L` of a finite simple graph `G`, defined as
`invDegMatrix G * G.lapMatrix ℝ`. -/
noncomputable def randomWalkLapMatrix : Matrix V V ℝ :=
  invDegMatrix G * G.lapMatrix ℝ

/-- Definitional expansion of `randomWalkLapMatrix`. -/
theorem randomWalkLapMatrix_def :
    randomWalkLapMatrix G = invDegMatrix G * G.lapMatrix ℝ :=
  rfl

@[simp, grind =]
theorem randomWalkLapMatrix_apply_self (v : V) :
    randomWalkLapMatrix G v v = if G.degree v = 0 then 0 else 1 := by
  rw [randomWalkLapMatrix_def, invDegMatrix_def, Matrix.diagonal_mul]
  simp only [lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply_eq, adjMatrix_apply,
    G.loopless.irrefl v, ↓reduceIte, sub_zero]
  by_cases hv : G.degree v = 0
  · simp [hv]
  · simp only [hv, ↓reduceIte]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hv)

@[simp, grind =]
theorem randomWalkLapMatrix_apply_of_adj {u v : V} (hadj : G.Adj u v) :
    randomWalkLapMatrix G u v = -(G.degree u : ℝ)⁻¹ := by
  rw [randomWalkLapMatrix_def, invDegMatrix_def, Matrix.diagonal_mul]
  simp [lapMatrix, degMatrix, Matrix.diagonal_apply_ne _ hadj.ne, adjMatrix_apply, hadj]

@[simp, grind =]
theorem randomWalkLapMatrix_apply_of_ne_not_adj {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    randomWalkLapMatrix G u v = 0 := by
  rw [randomWalkLapMatrix_def, invDegMatrix_def, Matrix.diagonal_mul]
  simp [lapMatrix, degMatrix, hne, adjMatrix_apply, hnadj]

/-- Row-action identity for the random-walk normalized Laplacian:
`(D⁻¹ L x)_i = (deg_G(i))⁻¹ ∑_{j ∈ N_i} (x_i - x_j)`. -/
theorem randomWalkLapMatrix_mulVec_apply (x : V → ℝ) (i : V) :
    (randomWalkLapMatrix G *ᵥ x) i =
      (G.degree i : ℝ)⁻¹ * ∑ j ∈ G.neighborFinset i, (x i - x j) := by
  rw [randomWalkLapMatrix_def, ← Matrix.mulVec_mulVec, invDegMatrix_mulVec_apply,
    G.lapMatrix_mulVec_apply']

/-- When every vertex has positive degree, `randomWalkLapMatrix G = 1 - G.normWalkMatrix`. -/
theorem randomWalkLapMatrix_eq_one_sub_normWalkMatrix (hdeg : ∀ v : V, 0 < G.degree v) :
    randomWalkLapMatrix G = 1 - G.normWalkMatrix := by
  ext u v
  by_cases huv : u = v
  · subst huv
    simp [(hdeg u).ne']
  · by_cases hadj : G.Adj u v <;> simp [huv, hadj]

/-- Similarity factorization `D⁻¹ L = D^{-1/2} ℒ D^{1/2}` relating the random-walk normalized
Laplacian to the symmetric normalized Laplacian when every vertex has positive degree. -/
theorem randomWalkLapMatrix_eq_invSqrt_mul_normLap_mul_sqrt (hdeg : ∀ v : V, 0 < G.degree v) :
    randomWalkLapMatrix G = G.invSqrtDegMatrix * G.normLapMatrix * G.sqrtDegMatrix := by
  calc randomWalkLapMatrix G
      = invDegMatrix G * G.lapMatrix ℝ * 1 := by
        rw [randomWalkLapMatrix_def, Matrix.mul_one]
    _ = (G.invSqrtDegMatrix * G.invSqrtDegMatrix) * G.lapMatrix ℝ *
          (G.invSqrtDegMatrix * G.sqrtDegMatrix) := by
        rw [invSqrtDegMatrix_sq_eq_invDegMatrix G,
          G.invSqrtDegMatrix_mul_sqrtDegMatrix_eq_one hdeg]
    _ = G.invSqrtDegMatrix *
          (G.invSqrtDegMatrix * G.lapMatrix ℝ * G.invSqrtDegMatrix) * G.sqrtDegMatrix := by
        simp only [Matrix.mul_assoc]
    _ = G.invSqrtDegMatrix * G.normLapMatrix * G.sqrtDegMatrix := by
        rw [← G.normLapMatrix_eq_invSqrtDegMatrix_mul_lapMatrix_mul]

/-- The all-ones vector `1` lies in the kernel of `randomWalkLapMatrix G`. -/
theorem randomWalkLapMatrix_mulVec_one :
    randomWalkLapMatrix G *ᵥ (1 : V → ℝ) = 0 := by
  rw [randomWalkLapMatrix_def, ← Matrix.mulVec_mulVec, G.lapMatrix_mulVec_one_eq_zero ℝ,
    Matrix.mulVec_zero]

end RandomWalkLapMatrix

/-! ### 2. Ascending Eigenvalues and Diagonalization `D⁻¹ L = V Λ V⁻¹` on `Fin N` -/

section EigenvaluesFin

variable {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]

/-- The eigenvalues `λ₀ ≤ λ₁ ≤ ⋯ ≤ λ_{N-1}` of the normalized Laplacian (and hence of
`randomWalkLapMatrix G` when every vertex has positive degree), indexed in ascending order on
`Fin N`. -/
noncomputable def randomWalkEigenvalues (i : Fin N) : ℝ :=
  G.isHermitian_normLapMatrix.eigenvalues₀ (Fin.rev (finCongr (Fintype.card_fin N).symm i))

/-- Definitional expansion of `randomWalkEigenvalues`. -/
theorem randomWalkEigenvalues_def (i : Fin N) :
    randomWalkEigenvalues G i =
      G.isHermitian_normLapMatrix.eigenvalues₀
        (Fin.rev (finCongr (Fintype.card_fin N).symm i)) :=
  rfl

/-- Exact duality `λ_i = 1 - μ_i` between the ascending random-walk Laplacian eigenvalues and the
descending normalized adjacency eigenvalues. -/
theorem randomWalkEigenvalues_eq_one_sub_normAdjEigenvalue (i : Fin N) :
    randomWalkEigenvalues G i =
      1 - G.normAdjEigenvalue (finCongr (Fintype.card_fin N).symm i) := by
  rw [G.normAdjEigenvalue_eq_one_sub_normLapMatrix, randomWalkEigenvalues_def, sub_sub_cancel]

/-- The sequence `randomWalkEigenvalues G` is monotone nondecreasing. -/
theorem randomWalkEigenvalues_monotone : Monotone (randomWalkEigenvalues G) := by
  intro i j hij
  rw [randomWalkEigenvalues_def, randomWalkEigenvalues_def]
  exact G.isHermitian_normLapMatrix.eigenvalues₀_antitone
    (Fin.rev_le_rev.mpr (by simpa using hij))

/-- Every eigenvalue `randomWalkEigenvalues G i` is nonnegative. -/
theorem randomWalkEigenvalues_nonneg (i : Fin N) : 0 ≤ randomWalkEigenvalues G i := by
  rw [randomWalkEigenvalues_def]
  exact G.eigenvalues₀_normLapMatrix_nonneg _

/-- Every eigenvalue `randomWalkEigenvalues G i` is bounded above by `2`. -/
theorem randomWalkEigenvalues_le_two (i : Fin N) : randomWalkEigenvalues G i ≤ 2 := by
  rw [randomWalkEigenvalues_def]
  exact G.eigenvalues₀_normLapMatrix_le_two _

/-- When `2 ≤ N`, the smallest eigenvalue `λ₀` of `randomWalkEigenvalues G` equals `0`. -/
theorem randomWalkEigenvalues_zero_eq_zero (hN : 2 ≤ N) :
    randomWalkEigenvalues G ⟨0, by omega⟩ = 0 := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  rw [randomWalkEigenvalues_eq_one_sub_normAdjEigenvalue]
  have h0 : finCongr (Fintype.card_fin N).symm ⟨0, by omega⟩ = ⟨0, Fintype.card_pos⟩ :=
    Fin.ext rfl
  rw [h0, G.normAdjEigenvalue_zero_eq_one, sub_self]

/-- On a connected graph on `Fin N` with `2 ≤ N`, the second-smallest eigenvalue `λ₁` is strictly
positive (`0 < λ₁`). -/
theorem randomWalkEigenvalues_one_pos (hN : 2 ≤ N) (hG : G.Connected) :
    0 < randomWalkEigenvalues G ⟨1, by omega⟩ := by
  rw [randomWalkEigenvalues_eq_one_sub_normAdjEigenvalue]
  have hcard : 2 ≤ Fintype.card (Fin N) := by rw [Fintype.card_fin]; exact hN
  have h1 : finCongr (Fintype.card_fin N).symm ⟨1, by omega⟩ = ⟨1, hcard⟩ :=
    Fin.ext rfl
  rw [h1]
  linarith [hG.normAdjEigenvalue_one_lt_one hcard]

/-- On a connected graph on `Fin N` with `2 ≤ N`, every eigenvalue `λ_i` with `i.val ≠ 0` is
strictly positive. -/
theorem randomWalkEigenvalues_pos_of_ne_zero (hN : 2 ≤ N) (hG : G.Connected) {i : Fin N}
    (hi : i.val ≠ 0) : 0 < randomWalkEigenvalues G i := by
  have h1le : (⟨1, by omega⟩ : Fin N) ≤ i :=
    Fin.mk_le_mk.mpr (Nat.one_le_iff_ne_zero.mpr hi)
  exact (randomWalkEigenvalues_one_pos G hN hG).trans_le (randomWalkEigenvalues_monotone G h1le)

end EigenvaluesFin

section DiagonalizationFin

variable {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]

/-- Totalized matrix `V` of right eigenvectors of `randomWalkLapMatrix G` ordered according to
`randomWalkEigenvalues G`, normalized on connected nontrivial graphs so that its zeroth column is
the all-ones consensus vector `1`. -/
noncomputable def randomWalkEigenmatrix : Matrix (Fin N) (Fin N) ℝ :=
  let σ : Fin N ≃ Fin N :=
    (finCongr (Fintype.card_fin N).symm).trans
      (Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))))
  let U : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i s ↦ ⇑(G.isHermitian_normLapMatrix.eigenvectorBasis (σ s)) i
  let W : Matrix (Fin N) (Fin N) ℝ := G.invSqrtDegMatrix * U
  W * Matrix.diagonal fun s ↦ if s.val = 0 then (W s s)⁻¹ else 1

/-- Definitional expansion of `randomWalkEigenmatrix`. -/
theorem randomWalkEigenmatrix_def :
    randomWalkEigenmatrix G =
      let σ : Fin N ≃ Fin N :=
        (finCongr (Fintype.card_fin N).symm).trans
          (Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))))
      let U : Matrix (Fin N) (Fin N) ℝ :=
        Matrix.of fun i s ↦ ⇑(G.isHermitian_normLapMatrix.eigenvectorBasis (σ s)) i
      let W : Matrix (Fin N) (Fin N) ℝ := G.invSqrtDegMatrix * U
      W * Matrix.diagonal fun s ↦ if s.val = 0 then (W s s)⁻¹ else 1 :=
  rfl

/-- Totalized inverse eigenmatrix `V⁻¹` accompanying `randomWalkEigenmatrix G`. -/
noncomputable def randomWalkEigenmatrixInv : Matrix (Fin N) (Fin N) ℝ :=
  let σ : Fin N ≃ Fin N :=
    (finCongr (Fintype.card_fin N).symm).trans
      (Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))))
  let U : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i s ↦ ⇑(G.isHermitian_normLapMatrix.eigenvectorBasis (σ s)) i
  let W : Matrix (Fin N) (Fin N) ℝ := G.invSqrtDegMatrix * U
  Matrix.diagonal (fun s ↦ if s.val = 0 then W s s else 1) * Uᵀ * G.sqrtDegMatrix

/-- Definitional expansion of `randomWalkEigenmatrixInv`. -/
theorem randomWalkEigenmatrixInv_def :
    randomWalkEigenmatrixInv G =
      let σ : Fin N ≃ Fin N :=
        (finCongr (Fintype.card_fin N).symm).trans
          (Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))))
      let U : Matrix (Fin N) (Fin N) ℝ :=
        Matrix.of fun i s ↦ ⇑(G.isHermitian_normLapMatrix.eigenvectorBasis (σ s)) i
      let W : Matrix (Fin N) (Fin N) ℝ := G.invSqrtDegMatrix * U
      Matrix.diagonal (fun s ↦ if s.val = 0 then W s s else 1) * Uᵀ * G.sqrtDegMatrix :=
  rfl

private noncomputable def ascIndexEquiv (N : ℕ) : Fin N ≃ Fin N :=
  (finCongr (Fintype.card_fin N).symm).trans
    (Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))))

private noncomputable def normLapOrthMatrix : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i s ↦ ⇑(G.isHermitian_normLapMatrix.eigenvectorBasis (ascIndexEquiv N s)) i

private noncomputable def unscaledEigenmatrix : Matrix (Fin N) (Fin N) ℝ :=
  G.invSqrtDegMatrix * normLapOrthMatrix G

private noncomputable def colZeroScale (s : Fin N) : ℝ :=
  if s.val = 0 then unscaledEigenmatrix G s s else 1

private lemma randomWalkEigenmatrix_eq_aux :
    randomWalkEigenmatrix G =
      unscaledEigenmatrix G * Matrix.diagonal fun s ↦ (colZeroScale G s)⁻¹ := by
  rw [randomWalkEigenmatrix_def]
  dsimp only [unscaledEigenmatrix, normLapOrthMatrix, ascIndexEquiv, colZeroScale]
  congr 2
  funext s
  by_cases hs : s.val = 0 <;> simp [hs]

private lemma randomWalkEigenmatrixInv_eq_aux :
    randomWalkEigenmatrixInv G =
      Matrix.diagonal (colZeroScale G) * (normLapOrthMatrix G)ᵀ * G.sqrtDegMatrix :=
  rfl

private lemma normLapOrthMatrix_transpose_mul_self :
    (normLapOrthMatrix G)ᵀ * normLapOrthMatrix G = 1 := by
  let b := G.isHermitian_normLapMatrix.eigenvectorBasis
  ext r s
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner :
      (∑ i : Fin N, (normLapOrthMatrix G)ᵀ r i * normLapOrthMatrix G i s) =
        ⟪b (ascIndexEquiv N r), b (ascIndexEquiv N s)⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl
  rw [hinner, orthonormal_iff_ite.mp b.orthonormal]
  simp [(ascIndexEquiv N).injective.eq_iff]

private lemma normLapOrthMatrix_mul_transpose :
    normLapOrthMatrix G * (normLapOrthMatrix G)ᵀ = 1 :=
  mul_eq_one_comm.mp (normLapOrthMatrix_transpose_mul_self G)

private lemma normLapMatrix_mul_normLapOrthMatrix :
    G.normLapMatrix * normLapOrthMatrix G =
      normLapOrthMatrix G * Matrix.diagonal (randomWalkEigenvalues G) := by
  let hL := G.isHermitian_normLapMatrix
  ext i s
  have hlhs :
      (G.normLapMatrix * normLapOrthMatrix G) i s =
        (G.normLapMatrix *ᵥ ⇑(hL.eigenvectorBasis (ascIndexEquiv N s))) i := by
    rfl
  have heig : hL.eigenvalues (ascIndexEquiv N s) = randomWalkEigenvalues G s := by
    simp [Matrix.IsHermitian.eigenvalues, ascIndexEquiv, randomWalkEigenvalues_def]
  rw [hlhs, hL.mulVec_eigenvectorBasis, heig, Matrix.mul_diagonal]
  simp [normLapOrthMatrix, mul_comm]

private lemma normLapMatrix_eq_orth_conj :
    G.normLapMatrix =
      normLapOrthMatrix G * Matrix.diagonal (randomWalkEigenvalues G) *
        (normLapOrthMatrix G)ᵀ := by
  calc G.normLapMatrix
      = G.normLapMatrix * (normLapOrthMatrix G * (normLapOrthMatrix G)ᵀ) := by
        rw [normLapOrthMatrix_mul_transpose G, Matrix.mul_one]
    _ = (G.normLapMatrix * normLapOrthMatrix G) * (normLapOrthMatrix G)ᵀ := by
        rw [Matrix.mul_assoc]
    _ = normLapOrthMatrix G * Matrix.diagonal (randomWalkEigenvalues G) *
          (normLapOrthMatrix G)ᵀ := by
        rw [normLapMatrix_mul_normLapOrthMatrix G]

private lemma unscaledEigenmatrix_col_zero_const_and_ne_zero (hN : 2 ≤ N) (hG : G.Connected) :
    let s₀ : Fin N := ⟨0, by omega⟩
    (∀ i : Fin N, unscaledEigenmatrix G i s₀ = unscaledEigenmatrix G s₀ s₀) ∧
      unscaledEigenmatrix G s₀ s₀ ≠ 0 := by
  intro s₀
  let hL := G.isHermitian_normLapMatrix
  let u₀ : Fin N → ℝ := ⇑(hL.eigenvectorBasis (ascIndexEquiv N s₀))
  have hentry : ∀ i : Fin N, unscaledEigenmatrix G i s₀ = u₀ i / Real.sqrt (G.degree i) := by
    intro i
    change (G.invSqrtDegMatrix * normLapOrthMatrix G) i s₀ = _
    rw [G.invSqrtDegMatrix_def, Matrix.diagonal_mul, div_eq_inv_mul]
    rfl
  have hker : G.normLapMatrix *ᵥ u₀ = 0 := by
    ext i
    have hmul := congrFun (congrFun (normLapMatrix_mul_normLapOrthMatrix G) i) s₀
    rw [Matrix.mul_diagonal, randomWalkEigenvalues_zero_eq_zero G hN, mul_zero] at hmul
    exact hmul
  have hedge := (G.normLapMatrix_mulVec_eq_zero_iff u₀).mp hker
  have hconst : ∀ i j : Fin N, unscaledEigenmatrix G i s₀ = unscaledEigenmatrix G j s₀ := by
    intro i j
    rw [hentry i, hentry j]
    obtain ⟨p⟩ := hG i j
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hedge _ _ hadj).trans ih
  refine ⟨fun i ↦ hconst i s₀, fun h0 ↦ ?_⟩
  have hu0 : hL.eigenvectorBasis (ascIndexEquiv N s₀) = 0 := by
    ext i
    have hi : u₀ i / Real.sqrt (G.degree i) = 0 := by
      rw [← hentry i, hconst i s₀, h0]
    have hdeg := connected_degree_pos_fin hG hN i
    have hsqrt : Real.sqrt (G.degree i) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hdeg)).ne'
    exact (div_eq_zero_iff.mp hi).resolve_right hsqrt
  exact hL.eigenvectorBasis.orthonormal.ne_zero (ascIndexEquiv N s₀) hu0

private lemma colZeroScale_ne_zero (hN : 2 ≤ N) (hG : G.Connected) (s : Fin N) :
    colZeroScale G s ≠ 0 := by
  rw [colZeroScale]
  by_cases hs : s.val = 0
  · simp only [hs, ↓reduceIte]
    have hs₀ : s = ⟨0, by omega⟩ := Fin.ext hs
    rw [hs₀]
    exact (unscaledEigenmatrix_col_zero_const_and_ne_zero G hN hG).2
  · simp [hs]

/-- On a connected graph on `Fin N` with `2 ≤ N`, `V * V⁻¹ = 1`. -/
theorem randomWalkEigenmatrix_mul_inv (hN : 2 ≤ N) (hG : G.Connected) :
    randomWalkEigenmatrix G * randomWalkEigenmatrixInv G = 1 := by
  have hdiag :
      (Matrix.diagonal fun s ↦ (colZeroScale G s)⁻¹) * Matrix.diagonal (colZeroScale G) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext s
    exact inv_mul_cancel₀ (colZeroScale_ne_zero G hN hG s)
  calc randomWalkEigenmatrix G * randomWalkEigenmatrixInv G
      = G.invSqrtDegMatrix * normLapOrthMatrix G *
          ((Matrix.diagonal fun s ↦ (colZeroScale G s)⁻¹) * Matrix.diagonal (colZeroScale G)) *
          (normLapOrthMatrix G)ᵀ * G.sqrtDegMatrix := by
        rw [randomWalkEigenmatrix_eq_aux G, randomWalkEigenmatrixInv_eq_aux G, unscaledEigenmatrix]
        simp only [Matrix.mul_assoc]
    _ = G.invSqrtDegMatrix * (normLapOrthMatrix G * (normLapOrthMatrix G)ᵀ) *
          G.sqrtDegMatrix := by
        rw [hdiag, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [normLapOrthMatrix_mul_transpose G, Matrix.mul_one,
          G.invSqrtDegMatrix_mul_sqrtDegMatrix_eq_one (connected_degree_pos_fin hG hN)]

/-- On a connected graph on `Fin N` with `2 ≤ N`, `V⁻¹ * V = 1`. -/
theorem randomWalkEigenmatrixInv_mul_self (hN : 2 ≤ N) (hG : G.Connected) :
    randomWalkEigenmatrixInv G * randomWalkEigenmatrix G = 1 :=
  mul_eq_one_comm.mp (randomWalkEigenmatrix_mul_inv G hN hG)

/-- Spectral diagonalization `D⁻¹ L = V Λ V⁻¹` of the random-walk normalized Laplacian on a
connected graph on `Fin N` with `2 ≤ N`. -/
theorem randomWalkLapMatrix_eq_eigenmatrix_conj (hN : 2 ≤ N) (hG : G.Connected) :
    randomWalkLapMatrix G =
      randomWalkEigenmatrix G * Matrix.diagonal (randomWalkEigenvalues G) *
        randomWalkEigenmatrixInv G := by
  have hdiag_comm :
      (Matrix.diagonal fun s ↦ (colZeroScale G s)⁻¹) *
          Matrix.diagonal (randomWalkEigenvalues G) * Matrix.diagonal (colZeroScale G) =
        Matrix.diagonal (randomWalkEigenvalues G) := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext s
    have hs := colZeroScale_ne_zero G hN hG s
    field_simp [hs]
  calc randomWalkLapMatrix G
      = G.invSqrtDegMatrix * G.normLapMatrix * G.sqrtDegMatrix :=
        randomWalkLapMatrix_eq_invSqrt_mul_normLap_mul_sqrt G (connected_degree_pos_fin hG hN)
    _ = G.invSqrtDegMatrix *
          (normLapOrthMatrix G * Matrix.diagonal (randomWalkEigenvalues G) *
            (normLapOrthMatrix G)ᵀ) * G.sqrtDegMatrix := by
        rw [normLapMatrix_eq_orth_conj G]
    _ = G.invSqrtDegMatrix * normLapOrthMatrix G *
          ((Matrix.diagonal fun s ↦ (colZeroScale G s)⁻¹) *
            Matrix.diagonal (randomWalkEigenvalues G) * Matrix.diagonal (colZeroScale G)) *
          (normLapOrthMatrix G)ᵀ * G.sqrtDegMatrix := by
        rw [hdiag_comm]
        simp only [Matrix.mul_assoc]
    _ = randomWalkEigenmatrix G * Matrix.diagonal (randomWalkEigenvalues G) *
          randomWalkEigenmatrixInv G := by
        rw [randomWalkEigenmatrix_eq_aux G, randomWalkEigenmatrixInv_eq_aux G, unscaledEigenmatrix]
        simp only [Matrix.mul_assoc]

/-- Inverse similarity identity `V⁻¹ (D⁻¹ L) V = Λ` diagonalizing `randomWalkLapMatrix G` on a
connected graph on `Fin N` with `2 ≤ N`. -/
theorem eigenmatrixInv_mul_randomWalkLapMatrix_mul_eigenmatrix (hN : 2 ≤ N) (hG : G.Connected) :
    randomWalkEigenmatrixInv G * randomWalkLapMatrix G * randomWalkEigenmatrix G =
      Matrix.diagonal (randomWalkEigenvalues G) := by
  calc randomWalkEigenmatrixInv G * randomWalkLapMatrix G * randomWalkEigenmatrix G
      = randomWalkEigenmatrixInv G *
          (randomWalkEigenmatrix G * Matrix.diagonal (randomWalkEigenvalues G) *
            randomWalkEigenmatrixInv G) * randomWalkEigenmatrix G := by
        rw [randomWalkLapMatrix_eq_eigenmatrix_conj G hN hG]
    _ = (randomWalkEigenmatrixInv G * randomWalkEigenmatrix G) *
          Matrix.diagonal (randomWalkEigenvalues G) *
          (randomWalkEigenmatrixInv G * randomWalkEigenmatrix G) := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (randomWalkEigenvalues G) := by
        rw [randomWalkEigenmatrixInv_mul_self G hN hG, Matrix.one_mul, Matrix.mul_one]

/-- Each `s`-th column of `randomWalkEigenmatrix G` is a right eigenvector of
`randomWalkLapMatrix G` with eigenvalue `randomWalkEigenvalues G s`. -/
theorem randomWalkLapMatrix_mulVec_eigenmatrix_col (hN : 2 ≤ N) (hG : G.Connected) (s : Fin N) :
    randomWalkLapMatrix G *ᵥ (fun i ↦ randomWalkEigenmatrix G i s) =
      randomWalkEigenvalues G s • (fun i ↦ randomWalkEigenmatrix G i s) := by
  have hmul :
      randomWalkLapMatrix G * randomWalkEigenmatrix G =
        randomWalkEigenmatrix G * Matrix.diagonal (randomWalkEigenvalues G) := by
    calc randomWalkLapMatrix G * randomWalkEigenmatrix G
        = randomWalkEigenmatrix G * Matrix.diagonal (randomWalkEigenvalues G) *
            (randomWalkEigenmatrixInv G * randomWalkEigenmatrix G) := by
          rw [randomWalkLapMatrix_eq_eigenmatrix_conj G hN hG, Matrix.mul_assoc]
      _ = randomWalkEigenmatrix G * Matrix.diagonal (randomWalkEigenvalues G) := by
          rw [randomWalkEigenmatrixInv_mul_self G hN hG, Matrix.mul_one]
  ext i
  have hi := congrFun (congrFun hmul i) s
  rw [Matrix.mul_apply, Matrix.mul_diagonal] at hi
  simpa [Matrix.mulVec, dotProduct, mul_comm] using hi

/-- On a connected graph on `Fin N` with `2 ≤ N`, the zeroth column of `randomWalkEigenmatrix G`
is identically equal to `1`. -/
theorem randomWalkEigenmatrix_col_zero (hN : 2 ≤ N) (hG : G.Connected) (i : Fin N) :
    randomWalkEigenmatrix G i ⟨0, by omega⟩ = 1 := by
  let s₀ : Fin N := ⟨0, by omega⟩
  obtain ⟨hconst, hne⟩ := unscaledEigenmatrix_col_zero_const_and_ne_zero G hN hG
  rw [randomWalkEigenmatrix_eq_aux G, Matrix.mul_diagonal]
  change unscaledEigenmatrix G i s₀ * (colZeroScale G s₀)⁻¹ = 1
  have hscale : colZeroScale G s₀ = unscaledEigenmatrix G s₀ s₀ := rfl
  rw [hscale, hconst i]
  exact mul_inv_cancel₀ hne

/-- Pairwise disagreement reconstruction identity: since the zeroth column of `V` is the constant
vector `1`, the consensus mode `s = 0` cancels in `(V y)_i - (V y)_j`, leaving only the sum over
non-consensus modes `s.val ≠ 0`. -/
theorem sub_mulVec_randomWalkEigenmatrix (hN : 2 ≤ N) (hG : G.Connected) (y : Fin N → ℝ)
    (i j : Fin N) :
    (randomWalkEigenmatrix G *ᵥ y) i - (randomWalkEigenmatrix G *ᵥ y) j =
      ∑ s ∈ Finset.univ.filter (fun s : Fin N ↦ s.val ≠ 0),
        (randomWalkEigenmatrix G i s - randomWalkEigenmatrix G j s) * y s := by
  let s₀ : Fin N := ⟨0, by omega⟩
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀)]
  have h0 : (randomWalkEigenmatrix G i s₀ - randomWalkEigenmatrix G j s₀) * y s₀ = 0 := by
    rw [randomWalkEigenmatrix_col_zero G hN hG i, randomWalkEigenmatrix_col_zero G hN hG j,
      sub_self, zero_mul]
  rw [h0, zero_add]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext s
  simp [s₀, Fin.ext_iff]

section OperatorNorms

open scoped Matrix.Norms.Operator

/-- On a connected graph on `Fin N` with `2 ≤ N`, the `ℓ^∞` operator norms of `V` and `V⁻¹`
satisfy `1 ≤ ‖V‖ * ‖V⁻¹‖`. -/
theorem one_le_mul_linfty_opNorm_randomWalkEigenmatrix (hN : 2 ≤ N) (hG : G.Connected) :
    1 ≤ ‖randomWalkEigenmatrix G‖ * ‖randomWalkEigenmatrixInv G‖ := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  calc (1 : ℝ)
      = ‖(1 : Matrix (Fin N) (Fin N) ℝ)‖ := norm_one.symm
    _ = ‖randomWalkEigenmatrix G * randomWalkEigenmatrixInv G‖ := by
        rw [randomWalkEigenmatrix_mul_inv G hN hG]
    _ ≤ ‖randomWalkEigenmatrix G‖ * ‖randomWalkEigenmatrixInv G‖ :=
        Matrix.linfty_opNorm_mul _ _

/-- On a connected graph on `Fin N` with `2 ≤ N`, the `ℓ^∞` operator norm `‖V‖` of
`randomWalkEigenmatrix G` is strictly positive. -/
theorem linfty_opNorm_randomWalkEigenmatrix_pos (hN : 2 ≤ N) (hG : G.Connected) :
    0 < ‖randomWalkEigenmatrix G‖ :=
  pos_of_mul_pos_left
    (zero_lt_one.trans_le (one_le_mul_linfty_opNorm_randomWalkEigenmatrix G hN hG))
    (norm_nonneg _)

/-- On a connected graph on `Fin N` with `2 ≤ N`, the `ℓ^∞` operator norm `‖V⁻¹‖` of
`randomWalkEigenmatrixInv G` is strictly positive. -/
theorem linfty_opNorm_randomWalkEigenmatrixInv_pos (hN : 2 ≤ N) (hG : G.Connected) :
    0 < ‖randomWalkEigenmatrixInv G‖ :=
  pos_of_mul_pos_right
    (zero_lt_one.trans_le (one_le_mul_linfty_opNorm_randomWalkEigenmatrix G hN hG))
    (norm_nonneg _)

end OperatorNorms

end DiagonalizationFin

/-! ### 3. Concrete Non-Regular Connected Benchmark Witness (`P₃` on `Fin 3`) -/

section PathGraphThree

/-- The 3-vertex path graph `P₃` (`0 — 1 — 2`) on `Fin 3`, serving as a concrete non-regular
connected communication graph. -/
def pathGraphThree : SimpleGraph (Fin 3) where
  Adj i j := (i.val + 1 = j.val) ∨ (j.val + 1 = i.val)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Decidability of adjacency in `pathGraphThree`. -/
instance instDecidableRelPathGraphThreeAdj : DecidableRel pathGraphThree.Adj :=
  fun i j ↦ inferInstanceAs (Decidable ((i.val + 1 = j.val) ∨ (j.val + 1 = i.val)))

@[simp, grind =]
theorem pathGraphThree_adj (i j : Fin 3) :
    pathGraphThree.Adj i j ↔ (i.val + 1 = j.val) ∨ (j.val + 1 = i.val) :=
  Iff.rfl

/-- The path graph `pathGraphThree` is connected. -/
theorem connected_pathGraphThree : pathGraphThree.Connected := by
  have h01 : pathGraphThree.Adj 0 1 := Or.inl rfl
  have h12 : pathGraphThree.Adj 1 2 := Or.inl rfl
  have hreach1 : ∀ i : Fin 3, pathGraphThree.Reachable 1 i := by
    intro i
    fin_cases i
    · exact (Walk.cons h01.symm Walk.nil).reachable
    · exact Reachable.refl 1
    · exact (Walk.cons h12 Walk.nil).reachable
  exact ⟨fun i j ↦ (hreach1 i).symm.trans (hreach1 j)⟩

/-- Vertex degrees of `pathGraphThree`: endpoints `0` and `2` have degree `1`, while the central
vertex `1` has degree `2`. -/
theorem degree_pathGraphThree :
    pathGraphThree.degree 0 = 1 ∧
      pathGraphThree.degree 1 = 2 ∧
      pathGraphThree.degree 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The random-walk normalized Laplacian `D⁻¹ L` of `pathGraphThree` is not symmetric,
witnessing that `D⁻¹ L` need not be symmetric on non-regular connected graphs. -/
theorem not_isSymm_randomWalkLapMatrix_pathGraphThree :
    ¬ (randomWalkLapMatrix pathGraphThree).IsSymm := by
  intro hsymm
  have h01 : pathGraphThree.Adj 0 1 := Or.inl rfl
  have heq := hsymm.apply 0 1
  rw [randomWalkLapMatrix_apply_of_adj pathGraphThree h01.symm,
    randomWalkLapMatrix_apply_of_adj pathGraphThree h01,
    degree_pathGraphThree.2.1, degree_pathGraphThree.1] at heq
  norm_num at heq

private lemma isBipartite_pathGraphThree : pathGraphThree.IsBipartite := by
  refine ⟨Coloring.mk ![0, 1, 0] ?_⟩
  intro i j hadj
  fin_cases i <;> fin_cases j <;> simp_all

/-- The ascending eigenvalues of `pathGraphThree` are `0`, `1`, and `2`. -/
theorem randomWalkEigenvalues_pathGraphThree :
    randomWalkEigenvalues pathGraphThree 0 = 0 ∧
      randomWalkEigenvalues pathGraphThree 1 = 1 ∧
      randomWalkEigenvalues pathGraphThree 2 = 2 := by
  have h0 : randomWalkEigenvalues pathGraphThree 0 = 0 :=
    randomWalkEigenvalues_zero_eq_zero pathGraphThree (by omega)
  have h2 : randomWalkEigenvalues pathGraphThree 2 = 2 := by
    rw [randomWalkEigenvalues_eq_one_sub_normAdjEigenvalue]
    have hcard : 2 ≤ Fintype.card (Fin 3) := by simp
    have hlast_idx :
        finCongr (Fintype.card_fin 3).symm (2 : Fin 3) = ⟨Fintype.card (Fin 3) - 1, by omega⟩ :=
      Fin.ext (by simp)
    have hneg1 :
        pathGraphThree.normAdjEigenvalue ⟨Fintype.card (Fin 3) - 1, by omega⟩ = -1 :=
      (connected_pathGraphThree.normAdjEigenvalue_last_eq_neg_one_iff hcard).mpr
        isBipartite_pathGraphThree
    rw [hlast_idx, hneg1]
    norm_num
  have hsum :
      randomWalkEigenvalues pathGraphThree 0 +
        randomWalkEigenvalues pathGraphThree 1 +
        randomWalkEigenvalues pathGraphThree 2 = 3 := by
    let hL := pathGraphThree.isHermitian_normLapMatrix
    have htr : pathGraphThree.normLapMatrix.trace = 3 := by
      rw [pathGraphThree.trace_normLapMatrix, Fin.sum_univ_three,
        degree_pathGraphThree.1, degree_pathGraphThree.2.1, degree_pathGraphThree.2.2]
      norm_num
    have hsum_eig := hL.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hsum_eig
    rw [htr, ← Fintype.sum_equiv (ascIndexEquiv 3)
      (fun s ↦ hL.eigenvalues (ascIndexEquiv 3 s)) (fun x ↦ hL.eigenvalues x)
      (fun _ ↦ rfl)] at hsum_eig
    have heig : ∀ s : Fin 3,
        hL.eigenvalues (ascIndexEquiv 3 s) = randomWalkEigenvalues pathGraphThree s := by
      intro s
      simp [Matrix.IsHermitian.eigenvalues, ascIndexEquiv, randomWalkEigenvalues_def]
    simp only [heig, Fin.sum_univ_three] at hsum_eig
    exact hsum_eig.symm
  refine ⟨h0, by linarith, h2⟩

end PathGraphThree

end Papers.arxiv_2603_24748
