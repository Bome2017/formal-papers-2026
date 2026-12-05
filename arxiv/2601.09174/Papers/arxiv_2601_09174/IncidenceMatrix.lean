module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kauê Cardoso, "Line Multigraphs of
   Hypergraphs" ("Line Multigraphs of General Hypergraphs"), arXiv:2601.09174v2 (2026-07-27),
   https://arxiv.org/abs/2601.09174. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.EdgeInduced
public import Papers.arxiv_2601_09174.Preliminaries
public import Papers.arxiv_2601_09174.MultigraphAdj
public import Papers.arxiv_2601_09174.MultigraphSpectrum
public import Papers.arxiv_2601_09174.RegularityAndCollars
public import Mathlib.Analysis.Matrix.PosDef

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Incidence Matrices, Line Multigraph Spectra, and Signless Laplacians

This module formalizes Section 4 and the foundational signless Laplacian definitions from the
beginning of Section 5 of Kauê Cardoso, "Line Multigraphs of General Hypergraphs"
(`arXiv:2601.09174v2`), strictly inside `namespace Papers.arxiv_2601_09174`, under standard
Lean axioms.

## Main declarations & source correspondence (`Line_Arxiv.tex`)

* **Section 4, Definition (lines 372–381)**: `hypergraphIncidenceMatrix`,
  `hypergraphCardMatrix`, `hypergraphIncidenceMatrix_mulVec_one_apply`,
  `isUniform_hypergraphCardMatrix_eq`.
* **Section 4, Theorem (, lines 387–402)**:
  `transpose_mul_incidenceMatrix_eq`, `reindexed_transpose_mul_incidenceMatrix_eq`,
  `sum_sq_incidenceMatrix_mulVec_eq`.
* **Section 4, Proposition (, lines 406–424)**:
  `maxRank_neg_le_eigenvalue_of_mulVec`, `maxRank_neg_le_eigenvalues`,
  `maxRank_neg_le_of_isRoot_charpoly`.
* **Section 4, Lemma (, lines 430–444) & Remark (lines 445–447)**:
  `neg_maxRank_mulVec_lineMultigraph_iff`, `neg_maxRank_exists_mulVec_lineMultigraph_iff`,
  `neg_maxRank_isRoot_charpoly_lineMultigraph_iff`,
  `neg_uniform_isRoot_charpoly_lineMultigraph_iff`.
* **Section 4, Definition (, lines 453–455)**: `uniformCore`,
  `uniformCore_def`, `uniformCore_vertexSet`, `uniformCore_edgeSet`,
  `mem_uniformCore_edgeSet_iff`, `uniformCore_isSubhypergraph`, `uniformCore_isUniform`,
  `uniformCore_isSimpleHypergraph`, `uniformCore_edgeSet_eq_of_isUniform`.
* **Section 4, Theorem (, lines 457–478)**:
  `neg_maxRank_exists_mulVec_of_subhypergraph_isCollar`,
  `neg_maxRank_exists_eigenvalue_of_subhypergraph_isCollar`,
  `neg_maxRank_isRoot_charpoly_of_subhypergraph_isCollar`,
  `neg_maxRank_exists_mulVec_of_subhypergraph_isCollar_isConnected`,
  `neg_maxRank_isRoot_charpoly_of_subhypergraph_isCollar_isConnected`, together with the
  uniform specializations `neg_uniform_exists_mulVec_of_subhypergraph_isCollar`,
  `neg_uniform_exists_eigenvalue_of_subhypergraph_isCollar`,
  `neg_uniform_isRoot_charpoly_of_subhypergraph_isCollar`,
  `neg_uniform_exists_mulVec_of_subhypergraph_isCollar_isConnected`,
  `neg_uniform_isRoot_charpoly_of_subhypergraph_isCollar_isConnected`, and
  `neg_uniform_isRoot_charpoly_of_isCollar`.
* **Section 5, Definition (, lines 535–537) & Remark
  (lines 538–540)**: `signlessLaplacian`, `signlessLaplacian_diag`,
  `signlessLaplacian_off_diag`, `posSemidef_signlessLaplacian`, `signlessLapSpectralRadius`,
  `exists_unit_nonneg_eigenvector_signlessLapSpectralRadius`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_09174

open scoped Finset Hypergraph Matrix

/-! ### 1. Incidence Matrix and Cardinality Matrix -/

section IncidenceAndCardinality

variable {V : Type*}

private lemma sum_ite_mem_eq_ncard {α : Type*} {U s : Set α} [Fintype U] (hs : s ⊆ U)
    (R : Type*) [Semiring R] :
    (∑ u : U, @ite R ((u : α) ∈ s) (Classical.propDecidable _) 1 0) = (s.ncard : R) := by
  classical
  have hs_fin : s.Finite := (Set.toFinite U).subset hs
  rw [Finset.sum_boole]; congr 1; rw [Set.ncard_eq_toFinset_card s hs_fin]
  refine Finset.card_bij (fun u _ ↦ u.1)
    (fun u hu ↦ hs_fin.mem_toFinset.mpr ((Finset.mem_filter.mp hu).2))
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, hs (hs_fin.mem_toFinset.mp hx)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_fin.mem_toFinset.mp hx⟩, rfl⟩)

/-- The vertex-hyperedge incidence matrix `B(H)` of a hypergraph `H` over `R`, indexed by
`V(H) × E(H)`, with `(v, e)`-entry `1` if `v ∈ e` and `0` otherwise. -/
noncomputable def hypergraphIncidenceMatrix (H : Hypergraph V) (R : Type*) [Zero R] [One R] :
    Matrix V(H) E(H) R :=
  Matrix.of fun (v : V(H)) (e : E(H)) ↦
    @ite R ((v : V) ∈ (e : Set V)) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `hypergraphIncidenceMatrix`. -/
lemma hypergraphIncidenceMatrix_def (H : Hypergraph V) (R : Type*) [Zero R] [One R] :
    hypergraphIncidenceMatrix H R = Matrix.of fun (v : V(H)) (e : E(H)) ↦
      @ite R ((v : V) ∈ (e : Set V)) (Classical.propDecidable _) 1 0 := (rfl)

/-- Entrywise evaluation of `hypergraphIncidenceMatrix`. -/
@[simp]
theorem hypergraphIncidenceMatrix_apply (H : Hypergraph V) (R : Type*) [Zero R] [One R]
    (v : V(H)) (e : E(H)) :
    hypergraphIncidenceMatrix H R v e =
      @ite R ((v : V) ∈ (e : Set V)) (Classical.propDecidable _) 1 0 := (rfl)

/-- Entrywise conditional formula for `hypergraphIncidenceMatrix` under `[Decidable (v ∈ e)]`. -/
theorem hypergraphIncidenceMatrix_apply_eq_ite (H : Hypergraph V) (R : Type*) [Zero R] [One R]
    (v : V(H)) (e : E(H)) [Decidable ((v : V) ∈ (e : Set V))] :
    hypergraphIncidenceMatrix H R v e = if (v : V) ∈ (e : Set V) then 1 else 0 := by
  by_cases h : (v : V) ∈ (e : Set V) <;> simp [h]

/-- If `v ∈ e`, the `(v, e)`-entry of `hypergraphIncidenceMatrix H R` is `1`. -/
theorem hypergraphIncidenceMatrix_apply_of_mem (H : Hypergraph V) (R : Type*) [Zero R] [One R]
    {v : V(H)} {e : E(H)} (h : (v : V) ∈ (e : Set V)) :
    hypergraphIncidenceMatrix H R v e = 1 := by simp [h]

/-- If `v ∉ e`, the `(v, e)`-entry of `hypergraphIncidenceMatrix H R` is `0`. -/
theorem hypergraphIncidenceMatrix_apply_of_notMem (H : Hypergraph V) (R : Type*) [Zero R] [One R]
    {v : V(H)} {e : E(H)} (h : (v : V) ∉ (e : Set V)) :
    hypergraphIncidenceMatrix H R v e = 0 := by simp [h]

/-- Every entry of `hypergraphIncidenceMatrix H ℝ` is nonnegative. -/
theorem hypergraphIncidenceMatrix_nonneg (H : Hypergraph V) (v : V(H)) (e : E(H)) :
    0 ≤ hypergraphIncidenceMatrix H ℝ v e := by
  by_cases h : (v : V) ∈ (e : Set V) <;> simp [h]

/-- Multiplying `hypergraphIncidenceMatrix H R` by the all-ones vector gives vertex degrees. -/
theorem hypergraphIncidenceMatrix_mulVec_one_apply (H : Hypergraph V) [Fintype E(H)]
    (R : Type*) [Semiring R] (v : V(H)) :
    (hypergraphIncidenceMatrix H R *ᵥ fun _ ↦ (1 : R)) v = (H.degree v.1 : R) := by
  simp only [Matrix.mulVec, dotProduct, mul_one, hypergraphIncidenceMatrix_apply]
  have hsub : H.incEdges v.1 ⊆ E(H) := H.incEdges_subset_edgeSet v.1
  have hcongr : (∑ e : E(H), @ite R (v.1 ∈ (e : Set V)) (Classical.propDecidable _) 1 0) =
      ∑ e : E(H), @ite R ((e : Set V) ∈ H.incEdges v.1) (Classical.propDecidable _) 1 0 := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hv : v.1 ∈ (e : Set V)
    · have hv' : (e : Set V) ∈ H.incEdges v.1 := Hypergraph.mem_incEdges_iff.mpr ⟨e.2, hv⟩
      simp [hv, hv']
    · have hv' : (e : Set V) ∉ H.incEdges v.1 :=
        fun hc ↦ hv (Hypergraph.mem_incEdges_iff.mp hc).2
      simp [hv, hv']
  rw [hcongr, sum_ite_mem_eq_ncard hsub R, Hypergraph.degree_def]

/-- Multiplying `(hypergraphIncidenceMatrix H R)ᵀ` by the all-ones vector gives hyperedge
cardinalities. -/
theorem hypergraphIncidenceMatrix_transpose_mulVec_one_apply (H : Hypergraph V) [Fintype V(H)]
    (R : Type*) [Semiring R] (e : E(H)) :
    ((hypergraphIncidenceMatrix H R)ᵀ *ᵥ fun _ ↦ (1 : R)) e = ((e : Set V).ncard : R) := by
  simp only [Matrix.mulVec, dotProduct, mul_one, Matrix.transpose_apply,
    hypergraphIncidenceMatrix_apply]
  exact sum_ite_mem_eq_ncard (H.subset_vertexSet_of_mem_edgeSet e.2) R

/-- The hyperedge cardinality matrix `C(H)` of a hypergraph `H` over `R`: the diagonal
`E(H) × E(H)` matrix whose `(e, e)`-entry is `(e.ncard : R)`. -/
noncomputable def hypergraphCardMatrix (H : Hypergraph V) (R : Type*) [Semiring R] :
    Matrix E(H) E(H) R :=
  @Matrix.diagonal E(H) R (Classical.typeDecidableEq _) _ fun (e : E(H)) ↦ ((e : Set V).ncard : R)

/-- Definitional unfolding of `hypergraphCardMatrix`. -/
lemma hypergraphCardMatrix_def (H : Hypergraph V) (R : Type*) [Semiring R] :
    hypergraphCardMatrix H R = @Matrix.diagonal E(H) R (Classical.typeDecidableEq _) _
      fun (e : E(H)) ↦ ((e : Set V).ncard : R) := (rfl)

/-- Compatibility of `hypergraphCardMatrix` with `Matrix.diagonal` under `[DecidableEq E(H)]`. -/
theorem hypergraphCardMatrix_eq_diagonal (H : Hypergraph V) (R : Type*) [Semiring R]
    [DecidableEq E(H)] :
    hypergraphCardMatrix H R = Matrix.diagonal fun (e : E(H)) ↦ ((e : Set V).ncard : R) := by
  ext e₁ e₂; by_cases h : e₁ = e₂ <;> simp [hypergraphCardMatrix_def, Matrix.diagonal, h]

/-- Diagonal entries of `hypergraphCardMatrix H R` equal the coerced hyperedge cardinalities. -/
@[simp, grind =]
theorem hypergraphCardMatrix_apply_self (H : Hypergraph V) (R : Type*) [Semiring R] (e : E(H)) :
    hypergraphCardMatrix H R e e = ((e : Set V).ncard : R) := by simp [hypergraphCardMatrix_def]

/-- Off-diagonal entries of `hypergraphCardMatrix H R` vanish. -/
theorem hypergraphCardMatrix_apply_of_ne (H : Hypergraph V) (R : Type*) [Semiring R]
    {e₁ e₂ : E(H)} (hne : e₁ ≠ e₂) : hypergraphCardMatrix H R e₁ e₂ = 0 := by
  simp [hypergraphCardMatrix_def, Matrix.diagonal, hne]

/-- Entrywise conditional formula for `hypergraphCardMatrix` under `[DecidableEq E(H)]`. -/
theorem hypergraphCardMatrix_apply_eq_ite (H : Hypergraph V) (R : Type*) [Semiring R]
    [DecidableEq E(H)] (e₁ e₂ : E(H)) :
    hypergraphCardMatrix H R e₁ e₂ = if e₁ = e₂ then ((e₁ : Set V).ncard : R) else 0 := by
  rw [hypergraphCardMatrix_eq_diagonal, Matrix.diagonal_apply]

/-- Transposing `hypergraphCardMatrix H R` leaves it unchanged. -/
@[simp]
theorem transpose_hypergraphCardMatrix (H : Hypergraph V) (R : Type*) [Semiring R] :
    (hypergraphCardMatrix H R)ᵀ = hypergraphCardMatrix H R := by
  ext e₁ e₂; by_cases h : e₁ = e₂
  · subst h; simp
  · rw [Matrix.transpose_apply, hypergraphCardMatrix_apply_of_ne H R (Ne.symm h),
      hypergraphCardMatrix_apply_of_ne H R h]

/-- The cardinality matrix `hypergraphCardMatrix H R` is symmetric. -/
theorem isSymm_hypergraphCardMatrix (H : Hypergraph V) (R : Type*) [Semiring R] :
    (hypergraphCardMatrix H R).IsSymm := transpose_hypergraphCardMatrix H R

/-- The cardinality matrix `hypergraphCardMatrix H R` is Hermitian when `R` has trivial star. -/
theorem isHermitian_hypergraphCardMatrix (H : Hypergraph V) (R : Type*) [Semiring R] [Star R]
    [TrivialStar R] : (hypergraphCardMatrix H R).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    transpose_hypergraphCardMatrix]

/-- Every entry of `hypergraphCardMatrix H ℝ` is nonnegative. -/
theorem hypergraphCardMatrix_nonneg (H : Hypergraph V) (e₁ e₂ : E(H)) :
    0 ≤ hypergraphCardMatrix H ℝ e₁ e₂ := by
  by_cases h : e₁ = e₂
  · subst h; simp
  · rw [hypergraphCardMatrix_apply_of_ne H ℝ h]

/-- Action of `hypergraphCardMatrix H R` on a vector `x : E(H) → R`. -/
@[simp]
theorem hypergraphCardMatrix_mulVec_apply (H : Hypergraph V) [Fintype E(H)] (R : Type*)
    [Semiring R] (x : E(H) → R) (e : E(H)) :
    (hypergraphCardMatrix H R *ᵥ x) e = ((e : Set V).ncard : R) * x e := by
  classical rw [hypergraphCardMatrix_eq_diagonal, Matrix.mulVec_diagonal]

/-- Quadratic form of `hypergraphCardMatrix H ℝ`. -/
theorem dotProduct_hypergraphCardMatrix_mulVec (H : Hypergraph V) [Fintype E(H)]
    (x : E(H) → ℝ) :
    x ⬝ᵥ (hypergraphCardMatrix H ℝ *ᵥ x) = ∑ e : E(H), ((e : Set V).ncard : ℝ) * x e ^ 2 := by
  simp only [dotProduct, hypergraphCardMatrix_mulVec_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Co-rank lower bound on the quadratic form of `hypergraphCardMatrix H ℝ`. -/
theorem coRank_mul_dotProduct_le_hypergraphCardMatrix (H : Hypergraph V) [Fintype E(H)]
    (x : E(H) → ℝ) :
    (coRank H : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (hypergraphCardMatrix H ℝ *ᵥ x) := by
  rw [dotProduct_hypergraphCardMatrix_mulVec]
  have hlhs : (coRank H : ℝ) * (x ⬝ᵥ x) = ∑ e : E(H), (coRank H : ℝ) * x e ^ 2 := by
    simp only [dotProduct, Finset.mul_sum, sq]
  rw [hlhs]
  exact Finset.sum_le_sum fun e _ ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (coRank_le_ncard e.2)) (sq_nonneg _)

/-- Maximum-rank upper bound on the quadratic form of `hypergraphCardMatrix H ℝ`. -/
theorem hypergraphCardMatrix_le_maxRank_mul_dotProduct (H : Hypergraph V) [Fintype E(H)]
    (x : E(H) → ℝ) :
    x ⬝ᵥ (hypergraphCardMatrix H ℝ *ᵥ x) ≤ (H.maxRank : ℝ) * (x ⬝ᵥ x) := by
  rw [dotProduct_hypergraphCardMatrix_mulVec]
  have hrhs : (H.maxRank : ℝ) * (x ⬝ᵥ x) = ∑ e : E(H), (H.maxRank : ℝ) * x e ^ 2 := by
    simp only [dotProduct, Finset.mul_sum, sq]
  rw [hrhs]
  have hE : E(H).Finite := Set.toFinite E(H)
  exact Finset.sum_le_sum fun e _ ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (H.le_maxRank_of_mem hE e.2)) (sq_nonneg _)

/-- For a `k`-uniform hypergraph `H`, `hypergraphCardMatrix H R = (k : R) • 1`. -/
theorem isUniform_hypergraphCardMatrix_eq {H : Hypergraph V} {k : ℕ} (hu : H.IsUniform k)
    (R : Type*) [Semiring R] [DecidableEq E(H)] :
    hypergraphCardMatrix H R = (k : R) • (1 : Matrix E(H) E(H) R) := by
  ext e₁ e₂
  rw [hypergraphCardMatrix_apply_eq_ite, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : e₁ = e₂
  · subst h; simp [hu.ncard_eq e₁.2]
  · simp [h]

end IncidenceAndCardinality

/-! ### 2. Gram Matrix Identity `Bᵀ * B = C + A_L` and Quadratic Form -/

section GramIdentity

variable {V : Type*}

/-- Entrywise formula for `(hypergraphIncidenceMatrix H R)ᵀ * hypergraphIncidenceMatrix H R`. -/
theorem transpose_mul_incidenceMatrix_apply (H : Hypergraph V) [Fintype V(H)] (R : Type*)
    [Semiring R] (e₁ e₂ : E(H)) :
    ((hypergraphIncidenceMatrix H R)ᵀ * hypergraphIncidenceMatrix H R) e₁ e₂ =
      (((e₁ : Set V) ∩ (e₂ : Set V)).ncard : R) := by
  rw [Matrix.mul_apply]
  have hsub : (e₁ : Set V) ∩ (e₂ : Set V) ⊆ V(H) :=
    Set.inter_subset_left.trans (H.subset_vertexSet_of_mem_edgeSet e₁.2)
  rw [← sum_ite_mem_eq_ncard hsub R]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Matrix.transpose_apply]
  by_cases hv₁ : (v : V) ∈ (e₁ : Set V) <;> by_cases hv₂ : (v : V) ∈ (e₂ : Set V) <;>
    simp [hv₁, hv₂]

/-- Gram matrix factorization `B(H)ᵀ * B(H) = C(H) + A(L(H))` on `E(H)`. -/
theorem transpose_mul_incidenceMatrix_eq (H : Hypergraph V) [Fintype V(H)] (R : Type*)
    [Semiring R] :
    (hypergraphIncidenceMatrix H R)ᵀ * hypergraphIncidenceMatrix H R =
      hypergraphCardMatrix H R +
        (graphAdjMatrix (lineMultigraph H) R).reindex
          (lineMultigraphVertexEquiv H) (lineMultigraphVertexEquiv H) := by
  ext e₁ e₂
  rw [transpose_mul_incidenceMatrix_apply, Matrix.add_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  by_cases h : e₁ = e₂
  · subst h
    rw [Set.inter_self, hypergraphCardMatrix_apply_self, graphAdjMatrix_apply_self, add_zero]
  · have hsymm : (lineMultigraphVertexEquiv H).symm e₁ ≠
        (lineMultigraphVertexEquiv H).symm e₂ :=
      fun heq ↦ h ((lineMultigraphVertexEquiv H).symm.injective heq)
    rw [hypergraphCardMatrix_apply_of_ne H R h, zero_add,
      graphAdjMatrix_apply_of_ne (lineMultigraph H) R hsymm,
      coe_lineMultigraphVertexEquiv_symm, coe_lineMultigraphVertexEquiv_symm,
      lineMultigraph_edgeMultiplicity_eq H e₁.2 e₂.2 (Subtype.coe_ne_coe.mpr h)]

/-- Reindexed Gram matrix factorization on `Graph.vertexSet (lineMultigraph H)`. -/
theorem reindexed_transpose_mul_incidenceMatrix_eq (H : Hypergraph V) [Fintype V(H)]
    (R : Type*) [Semiring R] :
    ((hypergraphIncidenceMatrix H R)ᵀ * hypergraphIncidenceMatrix H R).reindex
        (lineMultigraphVertexEquiv H).symm (lineMultigraphVertexEquiv H).symm =
      (hypergraphCardMatrix H R).reindex
        (lineMultigraphVertexEquiv H).symm (lineMultigraphVertexEquiv H).symm +
        graphAdjMatrix (lineMultigraph H) R := by
  ext u v
  have h := congrFun (congrFun (transpose_mul_incidenceMatrix_eq H R)
    (lineMultigraphVertexEquiv H u)) (lineMultigraphVertexEquiv H v)
  simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply,
    Equiv.symm_symm, Equiv.symm_apply_apply] using h

/-- Over `ℝ`, `(hypergraphIncidenceMatrix H ℝ)ᵀ * hypergraphIncidenceMatrix H ℝ` is positive
semidefinite. -/
theorem posSemidef_transpose_mul_incidenceMatrix (H : Hypergraph V) [Fintype V(H)]
    [Finite E(H)] :
    ((hypergraphIncidenceMatrix H ℝ)ᵀ * hypergraphIncidenceMatrix H ℝ).PosSemidef := by
  classical
  let _ : Fintype E(H) := Fintype.ofFinite E(H)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  · rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Quadratic-form identity `∑ v, (B *ᵥ x) v ^ 2 = x ⬝ᵥ (C *ᵥ x) + x ⬝ᵥ (A_L *ᵥ x)`. -/
theorem sum_sq_incidenceMatrix_mulVec_eq (H : Hypergraph V) [Fintype V(H)] [Fintype E(H)]
    (x : E(H) → ℝ) :
    ∑ v : V(H), (hypergraphIncidenceMatrix H ℝ *ᵥ x) v ^ 2 =
      x ⬝ᵥ (hypergraphCardMatrix H ℝ *ᵥ x) +
        x ⬝ᵥ ((graphAdjMatrix (lineMultigraph H) ℝ).reindex
          (lineMultigraphVertexEquiv H) (lineMultigraphVertexEquiv H) *ᵥ x) := by
  let B := hypergraphIncidenceMatrix H ℝ
  have hsq : ∑ v : V(H), (B *ᵥ x) v ^ 2 = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by simp only [dotProduct, sq]
  rw [hsq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm,
    Matrix.mulVec_mulVec, transpose_mul_incidenceMatrix_eq H ℝ, Matrix.add_mulVec, dotProduct_add]

end GramIdentity

/-! ### 3. Eigenvalue Characterizations and Lower Bound `-maxRank` -/

section LowerBound

variable {V : Type*}

/-- For a real Hermitian matrix `A`, `μ` is a root of `A.charpoly` iff `μ = hA.eigenvalues i` for
some `i`. -/
theorem isHermitian_charpoly_isRoot_iff_exists_eigenvalue {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian) (μ : ℝ) :
    A.charpoly.IsRoot μ ↔ ∃ i : n, hA.eigenvalues i = μ := by
  rw [Polynomial.IsRoot, hA.charpoly_eq, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, RCLike.ofReal_real_eq_id, id_eq]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (sub_eq_zero.mp hi).symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, sub_eq_zero.mpr hi.symm⟩⟩

/-- For a real Hermitian matrix `A`, `μ` is an indexed eigenvalue iff `A` admits a nonzero
eigenvector `x : n → ℝ` with `A *ᵥ x = μ • x`. -/
theorem isHermitian_exists_eigenvalue_iff_exists_mulVec {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian) (μ : ℝ) :
    (∃ i : n, hA.eigenvalues i = μ) ↔ ∃ x : n → ℝ, x ≠ 0 ∧ A *ᵥ x = μ • x := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨⇑(hA.eigenvectorBasis i),
      (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero i),
      hA.mulVec_eigenvectorBasis i⟩
  · rintro ⟨x, hx, hAx⟩
    have hrepr : hA.eigenvectorBasis.repr (WithLp.toLp 2 x) ≠ 0 :=
      hA.eigenvectorBasis.repr.map_eq_zero_iff.ne.2 ((WithLp.toLp_eq_zero 2).ne.2 hx)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ((WithLp.ofLp_eq_zero 2).ne.2 hrepr)
    rw [Pi.zero_apply, hA.eigenvectorBasis.repr_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hi
    have hsymm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA
    let v : n → ℝ := ⇑(hA.eigenvectorBasis i)
    have hdot1 : x ⬝ᵥ (A *ᵥ v) = (hA.eigenvalues i) * (x ⬝ᵥ v) := by
      change x ⬝ᵥ (A *ᵥ ⇑(hA.eigenvectorBasis i)) = _
      rw [hA.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul]
    have hdot2 : x ⬝ᵥ (A *ᵥ v) = μ * (x ⬝ᵥ v) := by
      rw [← hsymm.dotProduct_mulVec_comm, dotProduct_comm v (A *ᵥ x), hAx, smul_dotProduct,
        smul_eq_mul]
    exact ⟨i, mul_right_cancel₀ hi (hdot1.symm.trans hdot2)⟩

/-- For a real Hermitian matrix `A`, `μ` is a root of `A.charpoly` iff there exists `x ≠ 0` with
`A *ᵥ x = μ • x`. -/
theorem isHermitian_charpoly_isRoot_iff_exists_mulVec {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian) (μ : ℝ) :
    A.charpoly.IsRoot μ ↔ ∃ x : n → ℝ, x ≠ 0 ∧ A *ᵥ x = μ • x :=
  (isHermitian_charpoly_isRoot_iff_exists_eigenvalue hA μ).trans
    (isHermitian_exists_eigenvalue_iff_exists_mulVec hA μ)

private lemma reindex_mulVec_comp_symm {m n R : Type*} [Fintype m] [Fintype n] [Semiring R]
    (M : Matrix m m R) (e : m ≃ n) (y : m → R) :
    M.reindex e e *ᵥ (y ∘ e.symm) = (M *ᵥ y) ∘ e.symm := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

private lemma exists_mulVec_reindex_iff {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m m ℝ) (e : m ≃ n) (μ : ℝ) :
    (∃ y : m → ℝ, y ≠ 0 ∧ M *ᵥ y = μ • y) ↔
      ∃ x : n → ℝ, x ≠ 0 ∧ M.reindex e e *ᵥ x = μ • x := by
  constructor
  · rintro ⟨y, hy, hMy⟩
    refine ⟨y ∘ e.symm, fun h0 ↦ hy (funext fun i ↦ by simpa using congrFun h0 (e i)), ?_⟩
    rw [reindex_mulVec_comp_symm, hMy]; rfl
  · rintro ⟨x, hx, hMx⟩
    let y : m → ℝ := x ∘ e
    have hyx : y ∘ e.symm = x := funext fun j ↦ by simp [y]
    refine ⟨y, fun h0 ↦ hx (funext fun j ↦ by simpa [y] using congrFun h0 (e.symm j)), ?_⟩
    ext i
    have h := congrFun (reindex_mulVec_comp_symm M e y) (e i)
    rw [hyx, hMx] at h
    simpa [y, Function.comp_apply] using h.symm

private lemma dotProduct_self_pos_of_ne_zero {n : Type*} [Fintype n] {v : n → ℝ}
    (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i))
    ⟨u, Finset.mem_univ u, mul_self_pos.mpr hu⟩

/-- Every eigenvalue `μ` of `graphAdjMatrix (lineMultigraph H) ℝ` on a finite-vertex hypergraph
satisfies `-(H.maxRank : ℝ) ≤ μ`. -/
theorem maxRank_neg_le_eigenvalue_of_mulVec {H : Hypergraph V} (hV : V(H).Finite)
    [Fintype (Graph.vertexSet (lineMultigraph H))]
    {x : Graph.vertexSet (lineMultigraph H) → ℝ} (hx : x ≠ 0) {μ : ℝ}
    (heig : graphAdjMatrix (lineMultigraph H) ℝ *ᵥ x = μ • x) :
    -(H.maxRank : ℝ) ≤ μ := by
  classical
  let _ : Fintype V(H) := hV.fintype
  let ev := lineMultigraphVertexEquiv H
  let _ : Fintype E(H) := Fintype.ofEquiv _ ev
  obtain ⟨y, hy, hAy⟩ :=
    (exists_mulVec_reindex_iff (graphAdjMatrix (lineMultigraph H) ℝ) ev μ).mp ⟨x, hx, heig⟩
  have hy_pos : 0 < y ⬝ᵥ y := dotProduct_self_pos_of_ne_zero hy
  have hnn : 0 ≤ ∑ v : V(H), (hypergraphIncidenceMatrix H ℝ *ᵥ y) v ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [sum_sq_incidenceMatrix_mulVec_eq H y, hAy, dotProduct_smul, smul_eq_mul] at hnn
  have hcard := hypergraphCardMatrix_le_maxRank_mul_dotProduct H y
  have hprod : 0 ≤ ((H.maxRank : ℝ) + μ) * (y ⬝ᵥ y) := by linarith
  have hsum_nn : 0 ≤ (H.maxRank : ℝ) + μ := nonneg_of_mul_nonneg_left hprod hy_pos
  linarith

/-- Every indexed eigenvalue of `graphAdjMatrix (lineMultigraph H) ℝ` on a finite-vertex
hypergraph is at least `-(H.maxRank : ℝ)`. -/
theorem maxRank_neg_le_eigenvalues {H : Hypergraph V} (hV : V(H).Finite)
    [Fintype (Graph.vertexSet (lineMultigraph H))]
    [DecidableEq (Graph.vertexSet (lineMultigraph H))]
    (u : Graph.vertexSet (lineMultigraph H)) :
    -(H.maxRank : ℝ) ≤ (isHermitian_graphAdjMatrix (lineMultigraph H) ℝ).eigenvalues u := by
  let hA := isHermitian_graphAdjMatrix (lineMultigraph H) ℝ
  exact maxRank_neg_le_eigenvalue_of_mulVec hV
    ((WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero u))
    (hA.mulVec_eigenvectorBasis u)

/-- Every real root `μ` of `(graphAdjMatrix (lineMultigraph H) ℝ).charpoly` on a finite-vertex
hypergraph satisfies `-(H.maxRank : ℝ) ≤ μ`. -/
theorem maxRank_neg_le_of_isRoot_charpoly {H : Hypergraph V} (hV : V(H).Finite)
    [Fintype (Graph.vertexSet (lineMultigraph H))]
    [DecidableEq (Graph.vertexSet (lineMultigraph H))] {μ : ℝ}
    (hroot : (graphAdjMatrix (lineMultigraph H) ℝ).charpoly.IsRoot μ) :
    -(H.maxRank : ℝ) ≤ μ := by
  obtain ⟨u, rfl⟩ :=
    (isHermitian_charpoly_isRoot_iff_exists_eigenvalue
      (isHermitian_graphAdjMatrix (lineMultigraph H) ℝ) μ).mp hroot
  exact maxRank_neg_le_eigenvalues hV u

end LowerBound

/-! ### 4. Characterization of `-maxRank` and `-k` as Line Multigraph Eigenvalues -/

section NegMaxRankEigenvalue

variable {V : Type*}

/-- Pointwise characterization of eigenvectors of `A(L(H))` (reindexed to `E(H)`) for
`-(H.maxRank : ℝ)`: `A_L *ᵥ x = -r • x` iff `B(H) *ᵥ x = 0` and `x e = 0` whenever
`e.ncard < H.maxRank`. -/
theorem neg_maxRank_mulVec_lineMultigraph_iff (H : Hypergraph V) [Finite V(H)] [Fintype E(H)]
    (x : E(H) → ℝ) :
    (graphAdjMatrix (lineMultigraph H) ℝ).reindex
        (lineMultigraphVertexEquiv H) (lineMultigraphVertexEquiv H) *ᵥ x =
        -(H.maxRank : ℝ) • x ↔
      hypergraphIncidenceMatrix H ℝ *ᵥ x = 0 ∧
        ∀ e : E(H), (e : Set V).ncard < H.maxRank → x e = 0 := by
  classical
  let _ : Fintype V(H) := Fintype.ofFinite V(H)
  let B := hypergraphIncidenceMatrix H ℝ
  let C_mat := hypergraphCardMatrix H ℝ
  have hE : E(H).Finite := Set.toFinite E(H)
  constructor
  · intro hAx
    have hquad := sum_sq_incidenceMatrix_mulVec_eq H x
    rw [hAx, dotProduct_hypergraphCardMatrix_mulVec, dotProduct_smul, smul_eq_mul] at hquad
    have hrhs : (∑ e : E(H), ((e : Set V).ncard : ℝ) * x e ^ 2) + -(H.maxRank : ℝ) * (x ⬝ᵥ x) =
        -(∑ e : E(H), ((H.maxRank : ℝ) - ((e : Set V).ncard : ℝ)) * x e ^ 2) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrhs] at hquad
    have hB_nn : 0 ≤ ∑ v : V(H), (B *ᵥ x) v ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hC_nn : 0 ≤ ∑ e : E(H), ((H.maxRank : ℝ) - ((e : Set V).ncard : ℝ)) * x e ^ 2 :=
      Finset.sum_nonneg fun e _ ↦ mul_nonneg
        (sub_nonneg.mpr (Nat.cast_le.mpr (H.le_maxRank_of_mem hE e.2))) (sq_nonneg _)
    have hBv : ∀ v ∈ (Finset.univ : Finset V(H)), (B *ᵥ x) v ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp (by linarith)
    have hCe : ∀ e ∈ (Finset.univ : Finset E(H)),
        ((H.maxRank : ℝ) - ((e : Set V).ncard : ℝ)) * x e ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ mul_nonneg
        (sub_nonneg.mpr (Nat.cast_le.mpr (H.le_maxRank_of_mem hE e.2))) (sq_nonneg _)).mp
        (by linarith)
    refine ⟨funext fun v ↦ sq_eq_zero_iff.mp (hBv v (Finset.mem_univ v)), fun e hlt ↦ ?_⟩
    have hpos : (0 : ℝ) < (H.maxRank : ℝ) - ((e : Set V).ncard : ℝ) :=
      sub_pos.mpr (Nat.cast_lt.mpr hlt)
    exact sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (hCe e (Finset.mem_univ e))).resolve_left hpos.ne')
  · rintro ⟨hBx, hvan⟩
    have hCx : C_mat *ᵥ x = (H.maxRank : ℝ) • x := by
      ext e
      rw [hypergraphCardMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
      rcases lt_or_eq_of_le (H.le_maxRank_of_mem hE e.2) with hlt | heq
      · rw [hvan e hlt, mul_zero, mul_zero]
      · rw [heq]
    have hgram : (Bᵀ * B) *ᵥ x = 0 := by rw [← Matrix.mulVec_mulVec, hBx, Matrix.mulVec_zero]
    rw [transpose_mul_incidenceMatrix_eq H ℝ, Matrix.add_mulVec, hCx] at hgram
    exact (eq_neg_of_add_eq_zero_right hgram).trans (neg_smul (H.maxRank : ℝ) x).symm

/-- `-(H.maxRank : ℝ)` is an eigenvalue of the reindexed line multigraph adjacency matrix on
`E(H)` iff there exists `x ≠ 0` with `B(H) *ᵥ x = 0` vanishing when `e.ncard < H.maxRank`. -/
theorem neg_maxRank_exists_mulVec_lineMultigraph_iff (H : Hypergraph V) [Finite V(H)]
    [Fintype E(H)] :
    (∃ x : E(H) → ℝ, x ≠ 0 ∧
        (graphAdjMatrix (lineMultigraph H) ℝ).reindex
          (lineMultigraphVertexEquiv H) (lineMultigraphVertexEquiv H) *ᵥ x =
          -(H.maxRank : ℝ) • x) ↔
      ∃ x : E(H) → ℝ, x ≠ 0 ∧ hypergraphIncidenceMatrix H ℝ *ᵥ x = 0 ∧
        ∀ e : E(H), (e : Set V).ncard < H.maxRank → x e = 0 :=
  exists_congr fun x ↦ and_congr_right fun _ ↦ neg_maxRank_mulVec_lineMultigraph_iff H x

/-- Eigenvector characterization of `-(H.maxRank : ℝ)` on `Graph.vertexSet (lineMultigraph H)`. -/
theorem neg_maxRank_exists_mulVec_lineMultigraph_vertex_iff (H : Hypergraph V) [Finite V(H)]
    [Fintype E(H)] [Fintype (Graph.vertexSet (lineMultigraph H))] :
    (∃ y : Graph.vertexSet (lineMultigraph H) → ℝ, y ≠ 0 ∧
        graphAdjMatrix (lineMultigraph H) ℝ *ᵥ y = -(H.maxRank : ℝ) • y) ↔
      ∃ x : E(H) → ℝ, x ≠ 0 ∧ hypergraphIncidenceMatrix H ℝ *ᵥ x = 0 ∧
        ∀ e : E(H), (e : Set V).ncard < H.maxRank → x e = 0 :=
  (exists_mulVec_reindex_iff (graphAdjMatrix (lineMultigraph H) ℝ)
    (lineMultigraphVertexEquiv H) (-(H.maxRank : ℝ))).trans
    (neg_maxRank_exists_mulVec_lineMultigraph_iff H)

/-- Indexed-eigenvalue characterization of `-(H.maxRank : ℝ)` for `lineMultigraph H`. -/
theorem neg_maxRank_exists_eigenvalue_lineMultigraph_iff (H : Hypergraph V) [Finite V(H)]
    [Fintype E(H)] [Fintype (Graph.vertexSet (lineMultigraph H))]
    [DecidableEq (Graph.vertexSet (lineMultigraph H))] :
    (∃ u : Graph.vertexSet (lineMultigraph H),
        (isHermitian_graphAdjMatrix (lineMultigraph H) ℝ).eigenvalues u = -(H.maxRank : ℝ)) ↔
      ∃ x : E(H) → ℝ, x ≠ 0 ∧ hypergraphIncidenceMatrix H ℝ *ᵥ x = 0 ∧
        ∀ e : E(H), (e : Set V).ncard < H.maxRank → x e = 0 :=
  (isHermitian_exists_eigenvalue_iff_exists_mulVec
    (isHermitian_graphAdjMatrix (lineMultigraph H) ℝ) (-(H.maxRank : ℝ))).trans
    (neg_maxRank_exists_mulVec_lineMultigraph_vertex_iff H)

/-- Characteristic-polynomial root characterization of `-(H.maxRank : ℝ)` for
`lineMultigraph H`. -/
theorem neg_maxRank_isRoot_charpoly_lineMultigraph_iff (H : Hypergraph V) [Finite V(H)]
    [Fintype E(H)] [Fintype (Graph.vertexSet (lineMultigraph H))]
    [DecidableEq (Graph.vertexSet (lineMultigraph H))] :
    (graphAdjMatrix (lineMultigraph H) ℝ).charpoly.IsRoot (-(H.maxRank : ℝ)) ↔
      ∃ x : E(H) → ℝ, x ≠ 0 ∧ hypergraphIncidenceMatrix H ℝ *ᵥ x = 0 ∧
        ∀ e : E(H), (e : Set V).ncard < H.maxRank → x e = 0 :=
  (isHermitian_charpoly_isRoot_iff_exists_mulVec
    (isHermitian_graphAdjMatrix (lineMultigraph H) ℝ) (-(H.maxRank : ℝ))).trans
    (neg_maxRank_exists_mulVec_lineMultigraph_vertex_iff H)

/-- For a `k`-uniform hypergraph `H`, `-(k : ℝ)` is an eigenvalue of `lineMultigraph H` iff
there exists `x ≠ 0` with `hypergraphIncidenceMatrix H ℝ *ᵥ x = 0`. -/
theorem neg_uniform_exists_mulVec_lineMultigraph_iff (H : Hypergraph V) [Finite V(H)]
    [Fintype E(H)] [Fintype (Graph.vertexSet (lineMultigraph H))] {k : ℕ} (hu : H.IsUniform k) :
    (∃ y : Graph.vertexSet (lineMultigraph H) → ℝ, y ≠ 0 ∧
        graphAdjMatrix (lineMultigraph H) ℝ *ᵥ y = -(k : ℝ) • y) ↔
      ∃ x : E(H) → ℝ, x ≠ 0 ∧ hypergraphIncidenceMatrix H ℝ *ᵥ x = 0 := by
  rcases E(H).eq_empty_or_nonempty with hemp | heE
  · have _ : IsEmpty E(H) := Set.isEmpty_coe_sort.mpr hemp
    have _ : IsEmpty (Graph.vertexSet (lineMultigraph H)) := (lineMultigraphVertexEquiv H).isEmpty
    exact ⟨fun ⟨y, hy, _⟩ ↦ absurd (Subsingleton.elim y 0) hy,
      fun ⟨x, hx, _⟩ ↦ absurd (Subsingleton.elim x 0) hx⟩
  · rw [← hu.maxRank_eq heE, neg_maxRank_exists_mulVec_lineMultigraph_vertex_iff H]
    refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
    rw [and_iff_left_iff_imp]
    intro _ e hlt
    rw [hu.ncard_eq e.2, hu.maxRank_eq heE] at hlt
    exact absurd hlt (lt_irrefl k)

/-- For a `k`-uniform hypergraph `H`, `-(k : ℝ)` is a root of
`(graphAdjMatrix (lineMultigraph H) ℝ).charpoly` iff `∃ x ≠ 0, B(H) *ᵥ x = 0`. -/
theorem neg_uniform_isRoot_charpoly_lineMultigraph_iff (H : Hypergraph V) [Finite V(H)]
    [Fintype E(H)] [Fintype (Graph.vertexSet (lineMultigraph H))]
    [DecidableEq (Graph.vertexSet (lineMultigraph H))] {k : ℕ} (hu : H.IsUniform k) :
    (graphAdjMatrix (lineMultigraph H) ℝ).charpoly.IsRoot (-(k : ℝ)) ↔
      ∃ x : E(H) → ℝ, x ≠ 0 ∧ hypergraphIncidenceMatrix H ℝ *ᵥ x = 0 :=
  (isHermitian_charpoly_isRoot_iff_exists_mulVec
    (isHermitian_graphAdjMatrix (lineMultigraph H) ℝ) (-(k : ℝ))).trans
    (neg_uniform_exists_mulVec_lineMultigraph_iff H hu)

end NegMaxRankEigenvalue

/-! ### 5. The `maxRank`-Uniform Core -/

section UniformCore

variable {V : Type*}

/-- The *`maxRank`-uniform core* of a hypergraph `H`: the edge-induced subhypergraph formed by
all hyperedges of `H` having maximum cardinality `H.maxRank` and their incident vertices. -/
noncomputable def uniformCore (H : Hypergraph V) : Hypergraph V :=
  H.edgeInduce {e ∈ E(H) | e.ncard = H.maxRank}

/-- Definitional unfolding of `uniformCore`. -/
lemma uniformCore_def (H : Hypergraph V) :
    uniformCore H = H.edgeInduce {e ∈ E(H) | e.ncard = H.maxRank} := (rfl)

/-- The vertex set of `uniformCore H` is the union of all hyperedges of `H` of cardinality
`H.maxRank`. -/
@[simp]
theorem uniformCore_vertexSet (H : Hypergraph V) :
    V(uniformCore H) = ⋃₀ {e ∈ E(H) | e.ncard = H.maxRank} := by
  have hsub : {e ∈ E(H) | e.ncard = H.maxRank} ⊆ E(H) := fun _ h ↦ h.1
  rw [uniformCore_def, Hypergraph.edgeInduce_vertexSet, Set.inter_eq_left.mpr hsub]

/-- The hyperedge set of `uniformCore H` consists of all hyperedges of `H` of cardinality
`H.maxRank`. -/
@[simp]
theorem uniformCore_edgeSet (H : Hypergraph V) :
    E(uniformCore H) = {e ∈ E(H) | e.ncard = H.maxRank} := by
  have hsub : {e ∈ E(H) | e.ncard = H.maxRank} ⊆ E(H) := fun _ h ↦ h.1
  rw [uniformCore_def, Hypergraph.edgeInduce_edgeSet, Set.inter_eq_left.mpr hsub]

/-- Membership characterization for `E(uniformCore H)`. -/
theorem mem_uniformCore_edgeSet_iff (H : Hypergraph V) {e : Set V} :
    e ∈ E(uniformCore H) ↔ e ∈ E(H) ∧ e.ncard = H.maxRank := by
  rw [uniformCore_edgeSet]; exact Iff.rfl

/-- `uniformCore H` is a subhypergraph of `H`. -/
theorem uniformCore_isSubhypergraph (H : Hypergraph V) :
    (uniformCore H).IsSubhypergraph H :=
  H.isSubhypergraph_edgeInduce {e ∈ E(H) | e.ncard = H.maxRank}

/-- On a finite-vertex hypergraph `H`, `uniformCore H` is `H.maxRank`-uniform. -/
theorem uniformCore_isUniform {H : Hypergraph V} (hV : V(H).Finite) :
    (uniformCore H).IsUniform H.maxRank := by
  intro e he
  obtain ⟨heH, hcard⟩ := (mem_uniformCore_edgeSet_iff H).mp he
  exact ⟨H.finite_of_mem_edgeSet hV heH, hcard⟩

/-- The `maxRank`-uniform core of a simple hypergraph is simple. -/
theorem uniformCore_isSimpleHypergraph {H : Hypergraph V} (hsimp : IsSimpleHypergraph H) :
    IsSimpleHypergraph (uniformCore H) := by
  rw [isSimpleHypergraph_def]
  refine ⟨(Hypergraph.hasNonemptyEdges_def _).mpr fun e he ↦
      hsimp.hasNonemptyEdges e ((mem_uniformCore_edgeSet_iff H).mp he).1,
    fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hsub ↦ ?_⟩
  · have heH := ((mem_uniformCore_edgeSet_iff H).mp he).1
    exact ⟨hsimp.finite_of_mem_edgeSet heH, hsimp.two_le_ncard heH⟩
  · exact hsimp.eq_of_subset ((mem_uniformCore_edgeSet_iff H).mp he₁).1
      ((mem_uniformCore_edgeSet_iff H).mp he₂).1 hsub

/-- If `H` is `r`-uniform with `E(H).Nonempty`, then `E(uniformCore H) = E(H)`. -/
theorem uniformCore_edgeSet_eq_of_isUniform {H : Hypergraph V} {r : ℕ} (hu : H.IsUniform r)
    (hne : E(H).Nonempty) : E(uniformCore H) = E(H) := by
  ext e
  rw [mem_uniformCore_edgeSet_iff, hu.maxRank_eq hne]
  exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, hu.ncard_eq he⟩⟩

end UniformCore

/-! ### 6. Collar Subhypergraphs and `-maxRank` / `-k` Eigenvalues -/

section CollarEigenvalue

variable {V : Type*}

private lemma exists_kernel_vec_of_subhypergraph_isCollar {H C : Hypergraph V} [Fintype E(H)]
    (hsub : C.IsSubhypergraph H) (hcol : IsCollar C) (hCE : E(C).Nonempty) :
    ∃ x : E(H) → ℝ, x ≠ 0 ∧ hypergraphIncidenceMatrix H ℝ *ᵥ x = 0 ∧
      ∀ e : E(H), (e : Set V) ∉ E(C) → x e = 0 := by
  classical
  obtain ⟨hreg, f, hf⟩ := (isCollar_iff C).mp hcol
  let x : E(H) → ℝ := fun e ↦
    if heC : (e : Set V) ∈ E(C) then (if f ⟨(e : Set V), heC⟩ = 0 then 1 else -1) else 0
  have hx_ne : x ≠ 0 := by
    obtain ⟨e₀, he₀⟩ := hCE
    intro hx0
    have hval := congrFun hx0 ⟨e₀, hsub.2 he₀⟩
    simp only [x, Pi.zero_apply, he₀, ↓reduceDIte] at hval
    split_ifs at hval <;> norm_num at hval
  refine ⟨x, hx_ne, ?_, fun e heC ↦ by simp [x, heC]⟩
  ext v; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  by_cases hvC : (v : V) ∈ V(C)
  · obtain ⟨e₀, e₁, hv₀, hv₁, hf₀, hf₁, hinc⟩ :=
      IsCollar.exists_pair_incEdges hreg hf hvC
    let e₀H : E(H) := ⟨e₀.1, hsub.2 e₀.2⟩
    let e₁H : E(H) := ⟨e₁.1, hsub.2 e₁.2⟩
    have he_ne : e₀H ≠ e₁H := fun heq ↦ by
      have hc : e₀ = e₁ := Subtype.ext (congrArg (Subtype.val : E(H) → Set V) heq)
      exact absurd (hf₀.symm.trans (hc ▸ hf₁)) (by decide)
    have hvanish : ∀ e ∈ (Finset.univ : Finset E(H)), e ≠ e₀H → e ≠ e₁H →
        hypergraphIncidenceMatrix H ℝ v e * x e = 0 := fun e _ hne0 hne1 ↦ by
      by_cases hve : (v : V) ∈ (e : Set V)
      · by_cases heC : (e : Set V) ∈ E(C)
        · have hmem : (e : Set V) ∈ C.incEdges (v : V) :=
            Hypergraph.mem_incEdges_iff.mpr ⟨heC, hve⟩
          rw [hinc] at hmem; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with he | he
          · exact absurd (Subtype.ext he) hne0
          · exact absurd (Subtype.ext he) hne1
        · have hxe : x e = 0 := by simp [x, heC]
          rw [hxe, mul_zero]
      · rw [hypergraphIncidenceMatrix_apply_of_notMem H ℝ hve, zero_mul]
    have hpair : ∑ e : E(H), hypergraphIncidenceMatrix H ℝ v e * x e =
        ∑ e ∈ ({e₀H, e₁H} : Finset E(H)), hypergraphIncidenceMatrix H ℝ v e * x e := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun e hu hnot ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hvanish e hu hnot.1 hnot.2
    rw [hpair, Finset.sum_pair he_ne, hypergraphIncidenceMatrix_apply_of_mem H ℝ hv₀,
      hypergraphIncidenceMatrix_apply_of_mem H ℝ hv₁]
    have hx0 : x e₀H = 1 := by simp [x, e₀H, e₀.2, hf₀]
    have hx1 : x e₁H = -1 := by simp [x, e₁H, e₁.2, hf₁]
    rw [hx0, hx1]; ring
  · refine Finset.sum_eq_zero fun e _ ↦ ?_
    by_cases hve : (v : V) ∈ (e : Set V)
    · have heC : (e : Set V) ∉ E(C) := fun hc ↦ hvC (C.mem_vertexSet_of_mem_edgeSet hc hve)
      have hxe : x e = 0 := by simp [x, heC]
      rw [hxe, mul_zero]
    · rw [hypergraphIncidenceMatrix_apply_of_notMem H ℝ hve, zero_mul]

/-- If a finite-vertex hypergraph `H` contains an `H.maxRank`-uniform collar `C` with
`E(C).Nonempty` as a subhypergraph, then `-(H.maxRank : ℝ)` is an eigenvalue of
`graphAdjMatrix (lineMultigraph H) ℝ`. -/
theorem neg_maxRank_exists_mulVec_of_subhypergraph_isCollar (H C : Hypergraph V)
    [Finite V(H)] [Fintype (Graph.vertexSet (lineMultigraph H))]
    (hsub : C.IsSubhypergraph H) (hcol : IsCollar C) (hCE : E(C).Nonempty)
    (hCu : C.IsUniform H.maxRank) :
    ∃ x : Graph.vertexSet (lineMultigraph H) → ℝ, x ≠ 0 ∧
      graphAdjMatrix (lineMultigraph H) ℝ *ᵥ x = -(H.maxRank : ℝ) • x := by
  let _ : Fintype E(H) := Fintype.ofEquiv _ (lineMultigraphVertexEquiv H)
  obtain ⟨x, hx, hBx, hsupp⟩ := exists_kernel_vec_of_subhypergraph_isCollar hsub hcol hCE
  refine (neg_maxRank_exists_mulVec_lineMultigraph_vertex_iff H).mpr ⟨x, hx, hBx, fun e hlt ↦ ?_⟩
  refine hsupp e fun heC ↦ ?_
  have heq : (e : Set V).ncard = H.maxRank := hCu.ncard_eq heC
  omega

/-- Indexed-eigenvalue form for a nonempty `H.maxRank`-uniform collar subhypergraph of a
finite-vertex hypergraph. -/
theorem neg_maxRank_exists_eigenvalue_of_subhypergraph_isCollar (H C : Hypergraph V)
    [Finite V(H)] [Fintype (Graph.vertexSet (lineMultigraph H))]
    [DecidableEq (Graph.vertexSet (lineMultigraph H))]
    (hsub : C.IsSubhypergraph H) (hcol : IsCollar C) (hCE : E(C).Nonempty)
    (hCu : C.IsUniform H.maxRank) :
    ∃ u : Graph.vertexSet (lineMultigraph H),
      (isHermitian_graphAdjMatrix (lineMultigraph H) ℝ).eigenvalues u = -(H.maxRank : ℝ) :=
  (isHermitian_exists_eigenvalue_iff_exists_mulVec
    (isHermitian_graphAdjMatrix (lineMultigraph H) ℝ) (-(H.maxRank : ℝ))).mpr
    (neg_maxRank_exists_mulVec_of_subhypergraph_isCollar H C hsub hcol hCE hCu)

/-- Characteristic-polynomial form for a nonempty `H.maxRank`-uniform collar subhypergraph of a
finite-vertex hypergraph. -/
theorem neg_maxRank_isRoot_charpoly_of_subhypergraph_isCollar (H C : Hypergraph V)
    [Finite V(H)] [Fintype (Graph.vertexSet (lineMultigraph H))]
    [DecidableEq (Graph.vertexSet (lineMultigraph H))]
    (hsub : C.IsSubhypergraph H) (hcol : IsCollar C) (hCE : E(C).Nonempty)
    (hCu : C.IsUniform H.maxRank) :
    (graphAdjMatrix (lineMultigraph H) ℝ).charpoly.IsRoot (-(H.maxRank : ℝ)) := by
  let _ : Fintype E(H) := Fintype.ofEquiv _ (lineMultigraphVertexEquiv H)
  obtain ⟨x, hx, hBx, hsupp⟩ := exists_kernel_vec_of_subhypergraph_isCollar hsub hcol hCE
  refine (neg_maxRank_isRoot_charpoly_lineMultigraph_iff H).mpr ⟨x, hx, hBx, fun e hlt ↦ ?_⟩
  refine hsupp e fun heC ↦ ?_
  have heq : (e : Set V).ncard = H.maxRank := hCu.ncard_eq heC
  omega

/-- If a `k`-uniform hypergraph `H` contains a collar `C` with `E(C).Nonempty` as a subhypergraph,
then `-(k : ℝ)` is an eigenvalue of `graphAdjMatrix (lineMultigraph H) ℝ`. -/
theorem neg_uniform_exists_mulVec_of_subhypergraph_isCollar (H C : Hypergraph V)
    [Finite V(H)] [Fintype (Graph.vertexSet (lineMultigraph H))]
    {k : ℕ} (hu : H.IsUniform k) (hsub : C.IsSubhypergraph H) (hcol : IsCollar C)
    (hCE : E(C).Nonempty) :
    ∃ x : Graph.vertexSet (lineMultigraph H) → ℝ, x ≠ 0 ∧
      graphAdjMatrix (lineMultigraph H) ℝ *ᵥ x = -(k : ℝ) • x := by
  let _ : Fintype E(H) := Fintype.ofEquiv _ (lineMultigraphVertexEquiv H)
  obtain ⟨x, hx, hBx, -⟩ := exists_kernel_vec_of_subhypergraph_isCollar hsub hcol hCE
  exact (neg_uniform_exists_mulVec_lineMultigraph_iff H hu).mpr ⟨x, hx, hBx⟩

/-- Indexed-eigenvalue form for a nonempty collar subhypergraph of a `k`-uniform hypergraph. -/
theorem neg_uniform_exists_eigenvalue_of_subhypergraph_isCollar (H C : Hypergraph V)
    [Finite V(H)] [Fintype (Graph.vertexSet (lineMultigraph H))]
    [DecidableEq (Graph.vertexSet (lineMultigraph H))]
    {k : ℕ} (hu : H.IsUniform k) (hsub : C.IsSubhypergraph H) (hcol : IsCollar C)
    (hCE : E(C).Nonempty) :
    ∃ u : Graph.vertexSet (lineMultigraph H),
      (isHermitian_graphAdjMatrix (lineMultigraph H) ℝ).eigenvalues u = -(k : ℝ) :=
  (isHermitian_exists_eigenvalue_iff_exists_mulVec
    (isHermitian_graphAdjMatrix (lineMultigraph H) ℝ) (-(k : ℝ))).mpr
    (neg_uniform_exists_mulVec_of_subhypergraph_isCollar H C hu hsub hcol hCE)

/-- Characteristic-polynomial form for a nonempty collar subhypergraph of a `k`-uniform
hypergraph. -/
theorem neg_uniform_isRoot_charpoly_of_subhypergraph_isCollar (H C : Hypergraph V)
    [Finite V(H)] [Fintype (Graph.vertexSet (lineMultigraph H))]
    [DecidableEq (Graph.vertexSet (lineMultigraph H))]
    {k : ℕ} (hu : H.IsUniform k) (hsub : C.IsSubhypergraph H) (hcol : IsCollar C)
    (hCE : E(C).Nonempty) :
    (graphAdjMatrix (lineMultigraph H) ℝ).charpoly.IsRoot (-(k : ℝ)) := by
  let _ : Fintype E(H) := Fintype.ofEquiv _ (lineMultigraphVertexEquiv H)
  obtain ⟨x, hx, hBx, -⟩ := exists_kernel_vec_of_subhypergraph_isCollar hsub hcol hCE
  exact (neg_uniform_isRoot_charpoly_lineMultigraph_iff H hu).mpr ⟨x, hx, hBx⟩

private lemma edgeSet_nonempty_of_isCollar_isConnected {C : Hypergraph V} (hcol : IsCollar C)
    (hconn : C.IsConnected) : E(C).Nonempty := by
  obtain ⟨v₀, hv₀⟩ := ((Hypergraph.isConnected_def C).mp hconn).1
  have hdeg : (C.incEdges v₀).ncard = 2 := by
    rw [← Hypergraph.degree_def,
      (Hypergraph.isRegularOfDegree_iff C 2).mp hcol.isRegularOfDegree _ hv₀]
  obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (C.incEdges v₀).ncard ≠ 0)
  exact ⟨e, (Hypergraph.mem_incEdges_iff.mp he).1⟩

/-- Connected-collar specialization: every connected `H.maxRank`-uniform collar subhypergraph `C`
of a finite-vertex hypergraph `H` yields an eigenvector of `lineMultigraph H` with eigenvalue
`-(H.maxRank : ℝ)`. -/
theorem neg_maxRank_exists_mulVec_of_subhypergraph_isCollar_isConnected (H C : Hypergraph V)
    [Finite V(H)] [Fintype (Graph.vertexSet (lineMultigraph H))]
    (hsub : C.IsSubhypergraph H) (hcol : IsCollar C) (hconn : C.IsConnected)
    (hCu : C.IsUniform H.maxRank) :
    ∃ x : Graph.vertexSet (lineMultigraph H) → ℝ, x ≠ 0 ∧
      graphAdjMatrix (lineMultigraph H) ℝ *ᵥ x = -(H.maxRank : ℝ) • x :=
  neg_maxRank_exists_mulVec_of_subhypergraph_isCollar H C hsub hcol
    (edgeSet_nonempty_of_isCollar_isConnected hcol hconn) hCu

/-- Connected-collar specialization of `-(H.maxRank : ℝ)` for
`(graphAdjMatrix (lineMultigraph H) ℝ).charpoly`. -/
theorem neg_maxRank_isRoot_charpoly_of_subhypergraph_isCollar_isConnected (H C : Hypergraph V)
    [Finite V(H)] [Fintype (Graph.vertexSet (lineMultigraph H))]
    [DecidableEq (Graph.vertexSet (lineMultigraph H))]
    (hsub : C.IsSubhypergraph H) (hcol : IsCollar C) (hconn : C.IsConnected)
    (hCu : C.IsUniform H.maxRank) :
    (graphAdjMatrix (lineMultigraph H) ℝ).charpoly.IsRoot (-(H.maxRank : ℝ)) :=
  neg_maxRank_isRoot_charpoly_of_subhypergraph_isCollar H C hsub hcol
    (edgeSet_nonempty_of_isCollar_isConnected hcol hconn) hCu

/-- Connected-collar specialization: every connected collar subhypergraph `C` of a `k`-uniform
hypergraph `H` yields an eigenvector of `lineMultigraph H` with eigenvalue `-(k : ℝ)`. -/
theorem neg_uniform_exists_mulVec_of_subhypergraph_isCollar_isConnected (H C : Hypergraph V)
    [Finite V(H)] [Fintype (Graph.vertexSet (lineMultigraph H))]
    {k : ℕ} (hu : H.IsUniform k) (hsub : C.IsSubhypergraph H) (hcol : IsCollar C)
    (hconn : C.IsConnected) :
    ∃ x : Graph.vertexSet (lineMultigraph H) → ℝ, x ≠ 0 ∧
      graphAdjMatrix (lineMultigraph H) ℝ *ᵥ x = -(k : ℝ) • x :=
  neg_uniform_exists_mulVec_of_subhypergraph_isCollar H C hu hsub hcol
    (edgeSet_nonempty_of_isCollar_isConnected hcol hconn)

/-- Connected-collar specialization for `(graphAdjMatrix (lineMultigraph H) ℝ).charpoly`. -/
theorem neg_uniform_isRoot_charpoly_of_subhypergraph_isCollar_isConnected (H C : Hypergraph V)
    [Finite V(H)] [Fintype (Graph.vertexSet (lineMultigraph H))]
    [DecidableEq (Graph.vertexSet (lineMultigraph H))]
    {k : ℕ} (hu : H.IsUniform k) (hsub : C.IsSubhypergraph H) (hcol : IsCollar C)
    (hconn : C.IsConnected) :
    (graphAdjMatrix (lineMultigraph H) ℝ).charpoly.IsRoot (-(k : ℝ)) :=
  neg_uniform_isRoot_charpoly_of_subhypergraph_isCollar H C hu hsub hcol
    (edgeSet_nonempty_of_isCollar_isConnected hcol hconn)

/-- Every nonempty `k`-uniform collar `H` has `-(k : ℝ)` as a root of
`(graphAdjMatrix (lineMultigraph H) ℝ).charpoly`. -/
theorem neg_uniform_isRoot_charpoly_of_isCollar (H : Hypergraph V)
    [Finite V(H)] [Fintype (Graph.vertexSet (lineMultigraph H))]
    [DecidableEq (Graph.vertexSet (lineMultigraph H))]
    {k : ℕ} (hu : H.IsUniform k) (hcol : IsCollar H) (heE : E(H).Nonempty) :
    (graphAdjMatrix (lineMultigraph H) ℝ).charpoly.IsRoot (-(k : ℝ)) :=
  neg_uniform_isRoot_charpoly_of_subhypergraph_isCollar H H hu
    (Hypergraph.IsSubhypergraph.refl H) hcol heE

end CollarEigenvalue

/-! ### 7. Signless Laplacian Matrix and Signless Laplacian Spectral Radius -/

section SignlessLaplacian

variable {V : Type*}

/-- The signless Laplacian matrix `Q(H) = B(H) * B(H)ᵀ` of a hypergraph `H` with `[Fintype E(H)]`
over a semiring `R`. -/
noncomputable def signlessLaplacian (H : Hypergraph V) [Fintype E(H)] (R : Type*) [Semiring R] :
    Matrix V(H) V(H) R :=
  hypergraphIncidenceMatrix H R * (hypergraphIncidenceMatrix H R)ᵀ

/-- Definitional unfolding of `signlessLaplacian`. -/
lemma signlessLaplacian_def (H : Hypergraph V) [Fintype E(H)] (R : Type*) [Semiring R] :
    signlessLaplacian H R =
      hypergraphIncidenceMatrix H R * (hypergraphIncidenceMatrix H R)ᵀ := (rfl)

/-- Combinatorial entry formula for `signlessLaplacian H R`: the `(u, v)`-entry counts the
hyperedges in `E(H)` containing both `u` and `v`. -/
theorem signlessLaplacian_apply (H : Hypergraph V) [Fintype E(H)] (R : Type*) [Semiring R]
    (u v : V(H)) :
    signlessLaplacian H R u v = ({e ∈ E(H) | (u : V) ∈ e ∧ (v : V) ∈ e}.ncard : R) := by
  rw [signlessLaplacian_def, Matrix.mul_apply]
  have hsub : {e ∈ E(H) | (u : V) ∈ e ∧ (v : V) ∈ e} ⊆ E(H) := fun _ h ↦ h.1
  rw [← sum_ite_mem_eq_ncard hsub R]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Matrix.transpose_apply]
  by_cases hu : (u : V) ∈ (e : Set V) <;> by_cases hv : (v : V) ∈ (e : Set V) <;>
    simp [hu, hv, e.2]

/-- Transposing `signlessLaplacian H R` leaves it unchanged. -/
@[simp]
theorem transpose_signlessLaplacian (H : Hypergraph V) [Fintype E(H)] (R : Type*) [Semiring R] :
    (signlessLaplacian H R)ᵀ = signlessLaplacian H R := by
  ext u v; rw [Matrix.transpose_apply, signlessLaplacian_apply, signlessLaplacian_apply]
  simp only [and_comm]

/-- The signless Laplacian matrix `signlessLaplacian H R` is symmetric. -/
theorem isSymm_signlessLaplacian (H : Hypergraph V) [Fintype E(H)] (R : Type*) [Semiring R] :
    (signlessLaplacian H R).IsSymm := transpose_signlessLaplacian H R

/-- The signless Laplacian matrix `signlessLaplacian H R` is Hermitian under trivial star. -/
theorem isHermitian_signlessLaplacian (H : Hypergraph V) [Fintype E(H)] (R : Type*) [Semiring R]
    [Star R] [TrivialStar R] : (signlessLaplacian H R).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    transpose_signlessLaplacian]

/-- Diagonal entries of `signlessLaplacian H R` equal the vertex degrees `H.degree v.1`. -/
@[simp, grind =]
theorem signlessLaplacian_diag (H : Hypergraph V) [Fintype E(H)] (R : Type*) [Semiring R]
    (v : V(H)) : signlessLaplacian H R v v = (H.degree v.1 : R) := by
  rw [signlessLaplacian_apply]
  have heq : {e ∈ E(H) | (v : V) ∈ e ∧ (v : V) ∈ e} = H.incEdges v.1 := by
    ext e; simp [Hypergraph.mem_incEdges_iff]
  rw [heq, Hypergraph.degree_def]

/-- Off-diagonal entries of `signlessLaplacian H R` count hyperedges containing `u` and `v`. -/
theorem signlessLaplacian_off_diag (H : Hypergraph V) [Fintype E(H)] (R : Type*) [Semiring R]
    {u v : V(H)} (_huv : u ≠ v) :
    signlessLaplacian H R u v = ({e ∈ E(H) | (u : V) ∈ e ∧ (v : V) ∈ e}.ncard : R) :=
  signlessLaplacian_apply H R u v

/-- Every entry of `signlessLaplacian H ℝ` is nonnegative. -/
theorem signlessLaplacian_nonneg (H : Hypergraph V) [Fintype E(H)] (u v : V(H)) :
    0 ≤ signlessLaplacian H ℝ u v := by
  rw [signlessLaplacian_apply]; exact Nat.cast_nonneg _

/-- Over `ℝ`, `signlessLaplacian H ℝ` is positive semidefinite. -/
theorem posSemidef_signlessLaplacian (H : Hypergraph V) [Finite V(H)] [Fintype E(H)] :
    (signlessLaplacian H ℝ).PosSemidef := by
  classical
  let _ : Fintype V(H) := Fintype.ofFinite V(H)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_signlessLaplacian H ℝ) fun y ↦ ?_
  rw [star_trivial, signlessLaplacian_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Quadratic form `y ⬝ᵥ (Q(H) *ᵥ y) = ∑ e : E(H), (B(H)ᵀ *ᵥ y) e ^ 2`. -/
theorem dotProduct_signlessLaplacian_mulVec (H : Hypergraph V) [Fintype V(H)] [Fintype E(H)]
    (y : V(H) → ℝ) :
    y ⬝ᵥ (signlessLaplacian H ℝ *ᵥ y) =
      ∑ e : E(H), ((hypergraphIncidenceMatrix H ℝ)ᵀ *ᵥ y) e ^ 2 := by
  rw [signlessLaplacian_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  simp only [dotProduct, sq]

/-- The real spectral radius `ρ(Q(H))` of the signless Laplacian matrix of a finite hypergraph. -/
noncomputable def signlessLapSpectralRadius (H : Hypergraph V) [Fintype V(H)] [Fintype E(H)] :
    ℝ :=
  realSpectralRadius (signlessLaplacian H ℝ)

/-- Definitional unfolding of `signlessLapSpectralRadius`. -/
lemma signlessLapSpectralRadius_def (H : Hypergraph V) [Fintype V(H)] [Fintype E(H)] :
    signlessLapSpectralRadius H = realSpectralRadius (signlessLaplacian H ℝ) := (rfl)

/-- `signlessLapSpectralRadius` is independent of the `Fintype` instances on `V(H)` and `E(H)`. -/
theorem signlessLapSpectralRadius_congr (H : Hypergraph V) (fV₁ fV₂ : Fintype V(H))
    (fE₁ fE₂ : Fintype E(H)) :
    @signlessLapSpectralRadius V H fV₁ fE₁ = @signlessLapSpectralRadius V H fV₂ fE₂ := by
  have hV : fV₁ = fV₂ := Subsingleton.elim _ _; have hE : fE₁ = fE₂ := Subsingleton.elim _ _
  subst hV; subst hE; rfl

/-- Nonnegativity of `signlessLapSpectralRadius`. -/
theorem signlessLapSpectralRadius_nonneg (H : Hypergraph V) [Fintype V(H)] [Fintype E(H)] :
    0 ≤ signlessLapSpectralRadius H :=
  realSpectralRadius_nonneg (signlessLaplacian H ℝ)

/-- On an empty vertex set, `signlessLapSpectralRadius H` vanishes. -/
@[simp]
theorem signlessLapSpectralRadius_isEmpty (H : Hypergraph V) [Fintype V(H)] [Fintype E(H)]
    [IsEmpty V(H)] : signlessLapSpectralRadius H = 0 :=
  realSpectralRadius_isEmpty (signlessLaplacian H ℝ)

/-- On a nonempty vertex set, `signlessLapSpectralRadius H` equals the largest eigenvalue of
`signlessLaplacian H ℝ`. -/
theorem signlessLapSpectralRadius_eq_maxEigenvalue (H : Hypergraph V) [Fintype V(H)]
    [Fintype E(H)] [Nonempty V(H)] :
    signlessLapSpectralRadius H = (isSymm_signlessLaplacian H ℝ).maxEigenvalue :=
  realSpectralRadius_eq_maxEigenvalue_of_nonneg (isSymm_signlessLaplacian H ℝ)
    (signlessLaplacian_nonneg H)

/-- Rayleigh upper bound `c ⬝ᵥ (Q(H) *ᵥ c) ≤ signlessLapSpectralRadius H * (c ⬝ᵥ c)`. -/
theorem signlessLapSpectralRadius_dotProduct_mulVec_le (H : Hypergraph V) [Fintype V(H)]
    [Fintype E(H)] (c : V(H) → ℝ) :
    c ⬝ᵥ (signlessLaplacian H ℝ *ᵥ c) ≤ signlessLapSpectralRadius H * (c ⬝ᵥ c) := by
  rcases isEmpty_or_nonempty V(H) with hV | hV
  · simp
  · rw [signlessLapSpectralRadius_eq_maxEigenvalue]
    exact (isSymm_signlessLaplacian H ℝ).dotProduct_mulVec_le_maxEigenvalue_mul c

/-- Rayleigh lower bound for `signlessLapSpectralRadius`. -/
theorem le_signlessLapSpectralRadius_of_dotProduct_mulVec (H : Hypergraph V) [Fintype V(H)]
    [Fintype E(H)] {c : V(H) → ℝ} (hc : c ≠ 0) {r : ℝ}
    (hrc : r * (c ⬝ᵥ c) ≤ c ⬝ᵥ (signlessLaplacian H ℝ *ᵥ c)) :
    r ≤ signlessLapSpectralRadius H := by
  have hc_pos : 0 < c ⬝ᵥ c := dotProduct_self_pos_of_ne_zero hc
  exact le_of_mul_le_mul_right
    (hrc.trans (signlessLapSpectralRadius_dotProduct_mulVec_le H c)) hc_pos

/-- Every finite hypergraph on a nonempty vertex set admits a nonnegative unit eigenvector for
`signlessLapSpectralRadius H`. -/
theorem exists_unit_nonneg_eigenvector_signlessLapSpectralRadius (H : Hypergraph V)
    [Fintype V(H)] [Fintype E(H)] [Nonempty V(H)] :
    ∃ v : V(H) → ℝ, (∀ u, 0 ≤ v u) ∧ v ⬝ᵥ v = 1 ∧
      signlessLaplacian H ℝ *ᵥ v = signlessLapSpectralRadius H • v := by
  obtain ⟨r, hr0, hρ, w, hw0, hw_ne, hQw⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg (signlessLaplacian_nonneg H)
  have hr_eq : signlessLapSpectralRadius H = r := by
    rw [signlessLapSpectralRadius_def, realSpectralRadius_def, hρ, ENNReal.toReal_ofReal hr0]
  have hw_pos : 0 < w ⬝ᵥ w := dotProduct_self_pos_of_ne_zero hw_ne
  let s : ℝ := (Real.sqrt (w ⬝ᵥ w))⁻¹
  have hs_nonneg : 0 ≤ s := inv_nonneg.mpr (Real.sqrt_nonneg _)
  refine ⟨s • w, fun u ↦ mul_nonneg hs_nonneg (hw0 u), ?_, ?_⟩
  · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have hsq : s * s = (w ⬝ᵥ w)⁻¹ := by
      simp only [s, ← mul_inv, Real.mul_self_sqrt hw_pos.le]
    rw [hsq, inv_mul_cancel₀ hw_pos.ne']
  · rw [Matrix.mulVec_smul, hQw, hr_eq, smul_comm]

end SignlessLaplacian

end Papers.arxiv_2601_09174
