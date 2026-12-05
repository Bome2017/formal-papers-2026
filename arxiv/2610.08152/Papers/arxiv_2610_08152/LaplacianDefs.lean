module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabella Yin, Laura P. Schaposnik,
   "Movement Stability of D-Optimal Sensor Placement Under Projector Perturbations",
   arXiv:2610.08152, https://arxiv.org/abs/2610.08152. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import Papers.arxiv_2610_08152.Defs
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Weighted Graph Laplacians and Low-Frequency Spectral Projectors

Develops auxiliary properties of `SimpleGraph.weightedLapMatrix` on an undirected simple graph
and defines the rank-`K` low-frequency spectral projector predicate `IsLowFreqSpectralProj`,
together with existence for any real symmetric matrix (`exists_isLowFreqSpectralProj`).

## Main declarations

- `weightedLapMatrix_mulVec_apply`, `weightedLapMatrix_posSemidef`: quadratic action and
  positive semidefiniteness of `SimpleGraph.weightedLapMatrix` for symmetric nonnegative edge
  weights.
- `IsLowFreqSpectralProj`, `exists_isLowFreqSpectralProj`: rank-`K` low-frequency spectral
  projector for a real symmetric matrix.

## Source correspondence

`ArXivPaper1_Final.tex`, Section 4.1 (L579–581):
- Combinatorial weighted Laplacian `L_t = D_t - A_t`: `SimpleGraph.weightedLapMatrix`,
  `weightedLapMatrix_mulVec_apply`, `weightedLapMatrix_posSemidef`.
- Low-frequency spectral projector `Π_t = U_t U_tᵀ`: `IsLowFreqSpectralProj`,
  `exists_isLowFreqSpectralProj`.
-/

public section

noncomputable section

open scoped BigOperators Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2610_08152

section WeightedLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Action `(L *ᵥ x) i = ∑_{j ~ i} w_{ij} (x_i - x_j)` of `SimpleGraph.weightedLapMatrix G w` for
symmetric edge weights `w`. -/
theorem weightedLapMatrix_mulVec_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → V → ℝ} (hw_symm : ∀ i j, w i j = w j i) (x : V → ℝ) (i : V) :
    (SimpleGraph.weightedLapMatrix G w *ᵥ x) i =
      ∑ j : V, if G.Adj i j then w i j * (x i - x j) else 0 := by
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.weightedLapMatrix_def, Matrix.of_apply]
  have hdiag : (∑ k : V, if G.Adj k i then w k i else 0) =
      ∑ k : V, if G.Adj i k then w i k else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by simp only [G.adj_comm, hw_symm k i]
  have hsplit : ∑ j : V,
      (if i = j then ∑ k : V, if G.Adj k i then w k i else 0
        else if G.Adj i j then -w i j else 0) * x j =
      (∑ k : V, if G.Adj i k then w i k else 0) * x i +
        ∑ j ∈ Finset.univ.erase i, (if G.Adj i j then -w i j else 0) * x j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, hdiag]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
    simp [hij]
  rw [hsplit, Finset.sum_mul]
  have herase : ∑ j ∈ Finset.univ.erase i, (if G.Adj i j then -w i j else 0) * x j =
      ∑ j : V, (if G.Adj i j then -w i j else 0) * x j := by
    refine Finset.sum_subset (Finset.erase_subset _ _) fun j _ hj ↦ ?_
    have hij : i = j := by
      by_contra hne
      exact hj (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩)
    subst hij
    simp
  rw [herase, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- `SimpleGraph.weightedLapMatrix G w` is positive semidefinite when `w` is symmetric and
nonnegative on edges. -/
theorem weightedLapMatrix_posSemidef (G : SimpleGraph V) {w : V → V → ℝ}
    (hw_symm : ∀ i j, w i j = w j i) (hw_nonneg : ∀ i j, G.Adj i j → 0 ≤ w i j) :
    (SimpleGraph.weightedLapMatrix G w).PosSemidef := by
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨SimpleGraph.isSymm_weightedLapMatrix G hw_symm, fun x ↦ ?_⟩
  simp only [star_trivial]
  have hquad : 2 * (x ⬝ᵥ (SimpleGraph.weightedLapMatrix G w *ᵥ x)) =
      ∑ i : V, ∑ j : V, if G.Adj i j then w i j * (x i - x j) ^ 2 else 0 := by
    simp only [dotProduct, weightedLapMatrix_mulVec_apply G hw_symm]
    have h1 : ∑ i : V, x i * ∑ j : V, (if G.Adj i j then w i j * (x i - x j) else 0) =
        ∑ i : V, ∑ j : V, if G.Adj i j then w i j * x i * (x i - x j) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    have h2 : ∑ i : V, ∑ j : V, (if G.Adj i j then w i j * x i * (x i - x j) else 0) =
        ∑ i : V, ∑ j : V, if G.Adj i j then -w i j * x j * (x i - x j) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hadj : G.Adj j i
      · have hadj' : G.Adj i j := hadj.symm
        simp only [hadj, hadj', ↓reduceIte, hw_symm j i]
        ring
      · have hadj' : ¬G.Adj i j := fun h ↦ hadj h.symm
        simp [hadj, hadj']
    linarith [show ∑ i : V, ∑ j : V, (if G.Adj i j then w i j * (x i - x j) ^ 2 else 0) =
        (∑ i : V, ∑ j : V, if G.Adj i j then w i j * x i * (x i - x j) else 0) +
        (∑ i : V, ∑ j : V, if G.Adj i j then -w i j * x j * (x i - x j) else 0) by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring]
  have hsum_nonneg : 0 ≤ ∑ i : V, ∑ j : V, if G.Adj i j then w i j * (x i - x j) ^ 2 else 0 := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs with hadj
    · exact mul_nonneg (hw_nonneg i j hadj) (sq_nonneg _)
    · exact le_rfl
  linarith

/-- `Proj` is a rank-`K` low-frequency spectral projector of a real symmetric matrix `L` if
`Proj = U * Uᵀ` for an orthonormal column basis `U` whose `j`-th column is a
`λ_{j+1}(L)`-eigenvector (`0 ≤ j < K`). -/
def IsLowFreqSpectralProj {L : Matrix V V ℝ} (hL : L.IsHermitian) (K : ℕ)
    (Proj : Matrix V V ℝ) : Prop :=
  ∃ (hKn : K < Fintype.card V) (U : Matrix V (Fin K) ℝ),
    IsOrthonormalBasisFor Proj U ∧
    ∀ j : Fin K, L *ᵥ (U.col j) = hL.eigenvaluesInc ⟨j.1, lt_trans j.2 hKn⟩ • (U.col j)

theorem IsLowFreqSpectralProj_def {L : Matrix V V ℝ} (hL : L.IsHermitian) (K : ℕ)
    (Proj : Matrix V V ℝ) :
    IsLowFreqSpectralProj hL K Proj ↔
      ∃ (hKn : K < Fintype.card V) (U : Matrix V (Fin K) ℝ),
        IsOrthonormalBasisFor Proj U ∧
        ∀ j : Fin K, L *ᵥ (U.col j) = hL.eigenvaluesInc ⟨j.1, lt_trans j.2 hKn⟩ • (U.col j) :=
  Iff.rfl

/-- Every real symmetric matrix `L` with `K < Fintype.card V` admits a rank-`K` low-frequency
spectral projector. -/
theorem exists_isLowFreqSpectralProj {L : Matrix V V ℝ} (hL : L.IsHermitian) {K : ℕ}
    (hKn : K < Fintype.card V) :
    ∃ Proj : Matrix V V ℝ, IsLowFreqSpectralProj hL K Proj := by
  let e : Fin (Fintype.card V) ≃ V :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let b := hL.eigenvectorBasis
  let idx : Fin K → V := fun j ↦ e (⟨j.1, lt_trans j.2 hKn⟩ : Fin (Fintype.card V)).rev
  let U : Matrix V (Fin K) ℝ := Matrix.of fun v j ↦ (b (idx j)).ofLp v
  refine ⟨U * Uᵀ, hKn, U, ⟨?_, rfl⟩, fun j ↦ ?_⟩
  · ext j₁ j₂
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    have horth : inner ℝ (b (idx j₁)) (b (idx j₂)) = if j₁ = j₂ then 1 else 0 := by
      split_ifs with h1
      · subst h1
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow]
      · refine b.orthonormal.2 fun h ↦ h1 ?_
        have h' : (⟨j₁.1, lt_trans j₁.2 hKn⟩ : Fin (Fintype.card V)).rev =
            (⟨j₂.1, lt_trans j₂.2 hKn⟩ : Fin (Fintype.card V)).rev := e.injective h
        exact Fin.ext (congrArg (Fin.val : Fin (Fintype.card V) → ℕ) (Fin.rev_inj.mp h'))
    rw [← horth, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  · have hcol : U.col j = (b (idx j)).ofLp := by ext v; rfl
    have heig : hL.eigenvalues (idx j) = hL.eigenvaluesInc ⟨j.1, lt_trans j.2 hKn⟩ := by
      rw [Matrix.IsHermitian.eigenvaluesInc_def,
        ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hL]
    rw [hcol, ← heig]
    exact hL.mulVec_eigenvectorBasis (idx j)

end WeightedLaplacian

end Papers.arxiv_2610_08152
