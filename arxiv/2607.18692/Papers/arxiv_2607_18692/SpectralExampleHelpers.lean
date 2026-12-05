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

public import Papers.arxiv_2607_18692.GeometricStars
public import Papers.arxiv_2607_18692.SpectralDescriptors

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Spectral, Combinatorial, and Exponential Helpers for Validation Examples

Shared computational and spectral-bridge lemmas supporting the formal verification of the
experimental validation examples in Section 6 ("Experiments") of Chen and Wilcox
(*Geometry-Induced Hodge Stars on Rips and Dowker--Rips Complexes*, `arXiv:2607.18692`).

## Main declarations

- **Euclidean point constructors and distance equivalences**: `r2Pt`, `dist_sq_r2Pt`,
  `dist_le_iff_r2Pt`, `r3Pt`, `dist_sq_r3Pt`, `dist_le_iff_r3Pt`.
- **Simplex cell enumeration and explicit boundary matrix formulas**: `mkCell`,
  `card_realizationCell_eq_of_equiv`, `faceCount_eq_card_equiv`, `vertexEmbedding_pair`,
  `vertexEmbedding_triple`, `vertexEmbedding_quad`, `face_pair`, `face_triple_val`,
  `face_quad_val`, `boundaryMatrix_zero_pair_apply`, `boundaryMatrix_one_triple_apply`,
  `boundaryMatrix_two_quad_apply`.
- **Zero-degree, Euler--Poincare, and spectral Betti helpers**:
  `vertex_sub_mem_range_boundary_zero`, `bettiNumber_zero_eq_one_of_spans_sub`,
  `bettiNumber_zero_eq_card_of_isEmpty_one`, `bettiNumber_one_eq_of_card_le_two`,
  `bettiNumber_one_eq_of_card_le_three`, `bettiNumber_eq_zero_of_forall_eigenvalue_pos`,
  `bettiNumber_eq_one_of_first_zero_pos`.
- **Characteristic polynomial to ordered eigenvalue bridges and quadratic root bounds**:
  `chainLaplacianMatrix_zero_submatrix`, `chainLaplacianMatrix_succ_submatrix`,
  `chainLaplacianMatrix_succ_top_submatrix`, `charpoly_submatrix_equiv`,
  `charpoly_conj_eq_of_mul_eq_one`, `charpoly_fin_one`, `charpoly_blockDiag_finAdd`,
  `quadratic_eq_prod_roots`, `laplacianEigenvalues_eq_of_charpoly`,
  `laplacianEigenvalues_eq_of_chain_charpoly`, `lt_quadratic_root_left`,
  `quadratic_root_left_lt`, `lt_quadratic_root_right`, `quadratic_root_right_lt`.
- **Taylor exponential bounds**: `exp_neg_div_pow_bounds`.

## Source correspondence

- Infrastructure shared across `paper_hodge_star.tex`, Section 6 (`\label{sec:experiments}`).
-/

@[expose] public section

noncomputable section

open Filter Polynomial Matrix
open scoped RealInnerProductSpace

namespace Papers.arxiv_2607_18692.Examples

/-! ### 1. Euclidean point constructors and distance characterizations -/

section EuclideanPoints

/-- Construct a planar point in `EuclideanSpace ℝ (Fin 2)` from Cartesian coordinates. -/
def r2Pt (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then a else b

@[simp, grind =]
theorem r2Pt_zero (a b : ℝ) : r2Pt a b 0 = a := rfl

@[simp, grind =]
theorem r2Pt_one (a b : ℝ) : r2Pt a b 1 = b := rfl

/-- Squared Euclidean distance formula in `EuclideanSpace ℝ (Fin 2)`. -/
theorem dist_sq_r2Pt (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, Real.dist_eq, sq_abs]

/-- Distance threshold characterization in `EuclideanSpace ℝ (Fin 2)`. -/
theorem dist_le_iff_r2Pt {p q : EuclideanSpace ℝ (Fin 2)} {ε : ℝ} (hε : 0 ≤ ε) :
    dist p q ≤ ε ↔ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 ≤ ε ^ 2 := by
  rw [← dist_sq_r2Pt p q, sq_le_sq₀ dist_nonneg hε]

/-- Construct a spatial point in `EuclideanSpace ℝ (Fin 3)` from Cartesian coordinates. -/
def r3Pt (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ if i = 0 then a else if i = 1 then b else c

@[simp, grind =]
theorem r3Pt_zero (a b c : ℝ) : r3Pt a b c 0 = a := rfl

@[simp, grind =]
theorem r3Pt_one (a b c : ℝ) : r3Pt a b c 1 = b := rfl

@[simp, grind =]
theorem r3Pt_two (a b c : ℝ) : r3Pt a b c 2 = c := rfl

/-- Squared Euclidean distance formula in `EuclideanSpace ℝ (Fin 3)`. -/
theorem dist_sq_r3Pt (p q : EuclideanSpace ℝ (Fin 3)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three]
  simp only [Fin.isValue, Real.dist_eq, sq_abs]

/-- Distance threshold characterization in `EuclideanSpace ℝ (Fin 3)`. -/
theorem dist_le_iff_r3Pt {p q : EuclideanSpace ℝ (Fin 3)} {ε : ℝ} (hε : 0 ≤ ε) :
    dist p q ≤ ε ↔ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 ≤ ε ^ 2 := by
  rw [← dist_sq_r3Pt p q, sq_le_sq₀ dist_nonneg hε]

end EuclideanPoints

/-! ### 2. Simplicial cell enumeration, faces, and explicit boundary matrices -/

section SimplicialCells

/-- Package a simplex `σ ∈ K` of cardinality `k + 1` as a `K.RealizationCell k`. -/
def mkCell {ι : Type*} (K : AbstractSimplicialComplex ι) (k : ℕ) (σ : Finset ι)
    (hmem : σ ∈ K) (hcard : σ.card = k + 1) : K.RealizationCell k :=
  ⟨⟨σ, hmem⟩, hcard⟩

@[simp, grind =]
theorem mkCell_val {ι : Type*} (K : AbstractSimplicialComplex ι) (k : ℕ) (σ : Finset ι)
    (hmem : σ ∈ K) (hcard : σ.card = k + 1) :
    (mkCell K k σ hmem hcard).1.1 = σ := rfl

/-- Cardinality of `K.RealizationCell k` induced by an explicit `Fin N` enumeration. -/
theorem card_realizationCell_eq_of_equiv {ι : Type*} (K : AbstractSimplicialComplex ι)
    {k N : ℕ} [Fintype (K.RealizationCell k)] (e : Fin N ≃ K.RealizationCell k) :
    Fintype.card (K.RealizationCell k) = N :=
  (Fintype.card_congr e.symm).trans (Fintype.card_fin N)

/-- `K.faceCount k` induced by an explicit `Fin N ≃ K.RealizationCell k` equivalence. -/
theorem faceCount_eq_card_equiv {ι : Type*} (K : AbstractSimplicialComplex ι)
    {k N : ℕ} (e : Fin N ≃ K.RealizationCell k) :
    K.faceCount k = N := by
  rw [← K.natCard_realizationCell_eq_faceCount, Nat.card_congr e.symm, Nat.card_fin]

/-- Ordered vertex embedding of a `1`-simplex `{a, b}` with `a < b`. -/
theorem vertexEmbedding_pair {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    {a b : ι} (hab : a < b) (τ : K.RealizationCell 1) (hτ : τ.1.1 = {a, b}) :
    τ.vertexEmbedding 0 = a ∧ τ.vertexEmbedding 1 = b := by
  have hmem : ∀ i : Fin 2, τ.vertexEmbedding i = a ∨ τ.vertexEmbedding i = b := fun i ↦ by
    simpa [hτ] using τ.vertexEmbedding_mem i
  have h01 : τ.vertexEmbedding 0 < τ.vertexEmbedding 1 :=
    τ.strictMono_vertexEmbedding (by decide)
  have hv1 : τ.vertexEmbedding 1 = b := by
    rcases hmem 1 with h1 | h1
    · rcases hmem 0 with h0 | h0
      · exact absurd h01 (by rw [h0, h1]; exact lt_irrefl a)
      · exact absurd h01 (by rw [h0, h1]; exact not_lt_of_gt hab)
    · exact h1
  have hv0 : τ.vertexEmbedding 0 = a := by
    rcases hmem 0 with h0 | h0
    · exact h0
    · exact absurd h01 (by rw [h0, hv1]; exact lt_irrefl b)
  exact ⟨hv0, hv1⟩

/-- Ordered vertex embedding of a `2`-simplex `{a, b, c}` with `a < b < c`. -/
theorem vertexEmbedding_triple {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    {a b c : ι} (hab : a < b) (hbc : b < c) (τ : K.RealizationCell 2) (hτ : τ.1.1 = {a, b, c}) :
    τ.vertexEmbedding 0 = a ∧ τ.vertexEmbedding 1 = b ∧ τ.vertexEmbedding 2 = c := by
  have hac : a < c := hab.trans hbc
  have hmem : ∀ i : Fin 3,
      τ.vertexEmbedding i = a ∨ τ.vertexEmbedding i = b ∨ τ.vertexEmbedding i = c := fun i ↦ by
    simpa [hτ] using τ.vertexEmbedding_mem i
  have hle : ∀ i : Fin 3, τ.vertexEmbedding i ≤ c := fun i ↦ by
    rcases hmem i with h | h | h
    · rw [h]; exact hac.le
    · rw [h]; exact hbc.le
    · rw [h]
  have h01 : τ.vertexEmbedding 0 < τ.vertexEmbedding 1 :=
    τ.strictMono_vertexEmbedding (by decide)
  have h12 : τ.vertexEmbedding 1 < τ.vertexEmbedding 2 :=
    τ.strictMono_vertexEmbedding (by decide)
  have hv0 : τ.vertexEmbedding 0 = a := by
    rcases hmem 0 with h0 | h0 | h0
    · exact h0
    · rcases hmem 1 with h1 | h1 | h1
      · exact absurd h01 (by rw [h0, h1]; exact not_lt_of_gt hab)
      · exact absurd h01 (by rw [h0, h1]; exact lt_irrefl b)
      · exact absurd (h12.trans_le (hle 2)) (by rw [h1]; exact lt_irrefl c)
    · exact absurd (h01.trans_le (hle 1)) (by rw [h0]; exact lt_irrefl c)
  have hv1 : τ.vertexEmbedding 1 = b := by
    rcases hmem 1 with h1 | h1 | h1
    · exact absurd h01 (by rw [hv0, h1]; exact lt_irrefl a)
    · exact h1
    · exact absurd (h12.trans_le (hle 2)) (by rw [h1]; exact lt_irrefl c)
  have hv2 : τ.vertexEmbedding 2 = c := by
    rcases hmem 2 with h2 | h2 | h2
    · exact absurd h12 (by rw [hv1, h2]; exact not_lt_of_gt hab)
    · exact absurd h12 (by rw [hv1, h2]; exact lt_irrefl b)
    · exact h2
  exact ⟨hv0, hv1, hv2⟩

/-- Ordered vertex embedding of a `3`-simplex `{a, b, c, d}` with `a < b < c < d`. -/
theorem vertexEmbedding_quad {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    {a b c d : ι} (hab : a < b) (hbc : b < c) (hcd : c < d) (τ : K.RealizationCell 3)
    (hτ : τ.1.1 = {a, b, c, d}) :
    τ.vertexEmbedding 0 = a ∧ τ.vertexEmbedding 1 = b ∧
      τ.vertexEmbedding 2 = c ∧ τ.vertexEmbedding 3 = d := by
  have hac : a < c := hab.trans hbc
  have had : a < d := hac.trans hcd
  have hbd : b < d := hbc.trans hcd
  have hmem : ∀ i : Fin 4,
      τ.vertexEmbedding i = a ∨ τ.vertexEmbedding i = b ∨
        τ.vertexEmbedding i = c ∨ τ.vertexEmbedding i = d := fun i ↦ by
    simpa [hτ] using τ.vertexEmbedding_mem i
  have hle : ∀ i : Fin 4, τ.vertexEmbedding i ≤ d := fun i ↦ by
    rcases hmem i with h | h | h | h
    · rw [h]; exact had.le
    · rw [h]; exact hbd.le
    · rw [h]; exact hcd.le
    · rw [h]
  have h01 : τ.vertexEmbedding 0 < τ.vertexEmbedding 1 :=
    τ.strictMono_vertexEmbedding (by decide)
  have h12 : τ.vertexEmbedding 1 < τ.vertexEmbedding 2 :=
    τ.strictMono_vertexEmbedding (by decide)
  have h23 : τ.vertexEmbedding 2 < τ.vertexEmbedding 3 :=
    τ.strictMono_vertexEmbedding (by decide)
  have hv0 : τ.vertexEmbedding 0 = a := by
    rcases hmem 0 with h0 | h0 | h0 | h0
    · exact h0
    · rcases hmem 1 with h1 | h1 | h1 | h1
      · exact absurd h01 (by rw [h0, h1]; exact not_lt_of_gt hab)
      · exact absurd h01 (by rw [h0, h1]; exact lt_irrefl b)
      · rcases hmem 2 with h2 | h2 | h2 | h2
        · exact absurd h12 (by rw [h1, h2]; exact not_lt_of_gt hac)
        · exact absurd h12 (by rw [h1, h2]; exact not_lt_of_gt hbc)
        · exact absurd h12 (by rw [h1, h2]; exact lt_irrefl c)
        · exact absurd (h23.trans_le (hle 3)) (by rw [h2]; exact lt_irrefl d)
      · exact absurd (h12.trans (h23.trans_le (hle 3))) (by rw [h1]; exact lt_irrefl d)
    · rcases hmem 1 with h1 | h1 | h1 | h1
      · exact absurd h01 (by rw [h0, h1]; exact not_lt_of_gt hac)
      · exact absurd h01 (by rw [h0, h1]; exact not_lt_of_gt hbc)
      · exact absurd h01 (by rw [h0, h1]; exact lt_irrefl c)
      · exact absurd (h12.trans (h23.trans_le (hle 3))) (by rw [h1]; exact lt_irrefl d)
    · exact absurd (h01.trans (h12.trans (h23.trans_le (hle 3)))) (by rw [h0]; exact lt_irrefl d)
  have hv1 : τ.vertexEmbedding 1 = b := by
    rcases hmem 1 with h1 | h1 | h1 | h1
    · exact absurd h01 (by rw [hv0, h1]; exact lt_irrefl a)
    · exact h1
    · rcases hmem 2 with h2 | h2 | h2 | h2
      · exact absurd h12 (by rw [h1, h2]; exact not_lt_of_gt hac)
      · exact absurd h12 (by rw [h1, h2]; exact not_lt_of_gt hbc)
      · exact absurd h12 (by rw [h1, h2]; exact lt_irrefl c)
      · exact absurd (h23.trans_le (hle 3)) (by rw [h2]; exact lt_irrefl d)
    · exact absurd (h12.trans (h23.trans_le (hle 3))) (by rw [h1]; exact lt_irrefl d)
  have hv2 : τ.vertexEmbedding 2 = c := by
    rcases hmem 2 with h2 | h2 | h2 | h2
    · exact absurd h12 (by rw [hv1, h2]; exact not_lt_of_gt hab)
    · exact absurd h12 (by rw [hv1, h2]; exact lt_irrefl b)
    · exact h2
    · exact absurd (h23.trans_le (hle 3)) (by rw [h2]; exact lt_irrefl d)
  have hv3 : τ.vertexEmbedding 3 = d := by
    rcases hmem 3 with h3 | h3 | h3 | h3
    · exact absurd h23 (by rw [hv2, h3]; exact not_lt_of_gt hac)
    · exact absurd h23 (by rw [hv2, h3]; exact not_lt_of_gt hbc)
    · exact absurd h23 (by rw [hv2, h3]; exact lt_irrefl c)
    · exact h3
  exact ⟨hv0, hv1, hv2, hv3⟩

/-- Faces of an oriented `1`-simplex `{a, b}` with `a < b`. -/
theorem face_pair {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    {a b : ι} (hab : a < b) (τ : K.RealizationCell 1) (hτ : τ.1.1 = {a, b}) :
    τ.face 0 = AbstractSimplicialComplex.RealizationCell.vertex K b ∧
      τ.face 1 = AbstractSimplicialComplex.RealizationCell.vertex K a := by
  obtain ⟨h0, h1⟩ := vertexEmbedding_pair hab τ hτ
  refine ⟨AbstractSimplicialComplex.RealizationCell.ext ?_,
    AbstractSimplicialComplex.RealizationCell.ext ?_⟩
  · simp [AbstractSimplicialComplex.RealizationCell.face_val, hτ, h0, hab.ne]
  · simp only [AbstractSimplicialComplex.RealizationCell.face_val, hτ, h1,
      AbstractSimplicialComplex.RealizationCell.vertex_val]
    exact Finset.pair_comm a b ▸ Finset.erase_insert (Finset.notMem_singleton.mpr hab.ne')

/-- Face vertex sets of an oriented `2`-simplex `{a, b, c}` with `a < b < c`. -/
theorem face_triple_val {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    {a b c : ι} (hab : a < b) (hbc : b < c) (τ : K.RealizationCell 2) (hτ : τ.1.1 = {a, b, c}) :
    (τ.face 0).1.1 = {b, c} ∧ (τ.face 1).1.1 = {a, c} ∧ (τ.face 2).1.1 = {a, b} := by
  have hac := hab.trans hbc
  obtain ⟨h0, h1, h2⟩ := vertexEmbedding_triple hab hbc τ hτ
  refine ⟨?_, ?_, ?_⟩
  · rw [AbstractSimplicialComplex.RealizationCell.face_val, hτ, h0,
      Finset.erase_insert (by simp [hab.ne, hac.ne])]
  · rw [AbstractSimplicialComplex.RealizationCell.face_val, hτ, h1,
      Finset.erase_insert_of_ne hab.ne, Finset.erase_insert (Finset.notMem_singleton.mpr hbc.ne)]
  · rw [AbstractSimplicialComplex.RealizationCell.face_val, hτ, h2,
      Finset.erase_insert_of_ne hac.ne, Finset.erase_insert_of_ne hbc.ne]
    simp

/-- Face vertex sets of an oriented `3`-simplex `{a, b, c, d}` with `a < b < c < d`. -/
theorem face_quad_val {ι : Type*} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
    {a b c d : ι} (hab : a < b) (hbc : b < c) (hcd : c < d) (τ : K.RealizationCell 3)
    (hτ : τ.1.1 = {a, b, c, d}) :
    (τ.face 0).1.1 = {b, c, d} ∧ (τ.face 1).1.1 = {a, c, d} ∧
      (τ.face 2).1.1 = {a, b, d} ∧ (τ.face 3).1.1 = {a, b, c} := by
  have hac := hab.trans hbc
  have had := hac.trans hcd
  have hbd := hbc.trans hcd
  obtain ⟨h0, h1, h2, h3⟩ := vertexEmbedding_quad hab hbc hcd τ hτ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [AbstractSimplicialComplex.RealizationCell.face_val, hτ, h0,
      Finset.erase_insert (by simp [hab.ne, hac.ne, had.ne])]
  · rw [AbstractSimplicialComplex.RealizationCell.face_val, hτ, h1,
      Finset.erase_insert_of_ne hab.ne,
      Finset.erase_insert (by simp [hbc.ne, hbd.ne])]
  · rw [AbstractSimplicialComplex.RealizationCell.face_val, hτ, h2,
      Finset.erase_insert_of_ne hac.ne, Finset.erase_insert_of_ne hbc.ne,
      Finset.erase_insert (Finset.notMem_singleton.mpr hcd.ne)]
  · rw [AbstractSimplicialComplex.RealizationCell.face_val, hτ, h3,
      Finset.erase_insert_of_ne had.ne, Finset.erase_insert_of_ne hbd.ne,
      Finset.erase_insert_of_ne hcd.ne]
    simp

/-- Entry formula for `boundaryMatrix K 0` on an edge `{a, b}` with `a < b`. -/
theorem boundaryMatrix_zero_pair_apply {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {a b v : ι} (hab : a < b) (τ : K.RealizationCell 1)
    (hτ : τ.1.1 = {a, b}) :
    boundaryMatrix K 0 (AbstractSimplicialComplex.RealizationCell.vertex K v) τ =
      (if v = b then (1 : ℝ) else 0) - (if v = a then 1 else 0) := by
  obtain ⟨hf0, hf1⟩ := face_pair hab τ hτ
  let vtx := AbstractSimplicialComplex.RealizationCell.vertex K v
  rw [boundaryMatrix_apply]
  by_cases hvb : v = b <;> by_cases hva : v = a <;>
    simp only [hvb, hva, ↓reduceIte, hab.ne, hab.ne', sub_zero, zero_sub, sub_self]
  · exact absurd (hvb.symm.trans hva) hab.ne'
  · rw [← hf0, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face, Fin.val_zero, pow_zero]
  · rw [← hf1, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face, Fin.val_one, pow_one]
  · have hnot : ¬ vtx.1.1 ⊆ τ.1.1 := by simp [vtx, hτ, hva, hvb]
    exact TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℝ τ vtx hnot

/-- Entry formula for `boundaryMatrix K 1` on a triangle `{a, b, c}` with `a < b < c`. -/
theorem boundaryMatrix_one_triple_apply {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {a b c : ι} (hab : a < b) (hbc : b < c)
    (σ : K.RealizationCell 1) (τ : K.RealizationCell 2) (hτ : τ.1.1 = {a, b, c}) :
    boundaryMatrix K 1 σ τ =
      if σ.1.1 = {b, c} then 1
      else if σ.1.1 = {a, c} then -1
      else if σ.1.1 = {a, b} then 1
      else 0 := by
  obtain ⟨hf0, hf1, hf2⟩ := face_triple_val hab hbc τ hτ
  rw [boundaryMatrix_apply]
  split_ifs with h0 h1 h2
  · have hσ : σ = τ.face 0 := AbstractSimplicialComplex.RealizationCell.ext (h0.trans hf0.symm)
    rw [hσ, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]; simp
  · have hσ : σ = τ.face 1 := AbstractSimplicialComplex.RealizationCell.ext (h1.trans hf1.symm)
    rw [hσ, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]; simp
  · have hσ : σ = τ.face 2 := AbstractSimplicialComplex.RealizationCell.ext (h2.trans hf2.symm)
    rw [hσ, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]; simp
  · have hnot : ¬ σ.1.1 ⊆ τ.1.1 := by
      intro hsub
      obtain ⟨j, hj⟩ := (τ.exists_face_eq_iff_subset σ).mpr hsub
      fin_cases j
      · exact h0 (hj ▸ hf0)
      · exact h1 (hj ▸ hf1)
      · exact h2 (hj ▸ hf2)
    exact TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℝ τ σ hnot

/-- Entry formula for `boundaryMatrix K 2` on a tetrahedron `{a, b, c, d}` with `a < b < c < d`. -/
theorem boundaryMatrix_two_quad_apply {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {a b c d : ι} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (σ : K.RealizationCell 2) (τ : K.RealizationCell 3) (hτ : τ.1.1 = {a, b, c, d}) :
    boundaryMatrix K 2 σ τ =
      if σ.1.1 = {b, c, d} then 1
      else if σ.1.1 = {a, c, d} then -1
      else if σ.1.1 = {a, b, d} then 1
      else if σ.1.1 = {a, b, c} then -1
      else 0 := by
  obtain ⟨hf0, hf1, hf2, hf3⟩ := face_quad_val hab hbc hcd τ hτ
  rw [boundaryMatrix_apply]
  split_ifs with h0 h1 h2 h3
  · have hσ : σ = τ.face 0 := AbstractSimplicialComplex.RealizationCell.ext (h0.trans hf0.symm)
    rw [hσ, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]; simp
  · have hσ : σ = τ.face 1 := AbstractSimplicialComplex.RealizationCell.ext (h1.trans hf1.symm)
    rw [hσ, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]; simp
  · have hσ : σ = τ.face 2 := AbstractSimplicialComplex.RealizationCell.ext (h2.trans hf2.symm)
    rw [hσ, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]; simp
  · have hσ : σ = τ.face 3 := AbstractSimplicialComplex.RealizationCell.ext (h3.trans hf3.symm)
    rw [hσ, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]; norm_num
  · have hnot : ¬ σ.1.1 ⊆ τ.1.1 := by
      intro hsub
      obtain ⟨j, hj⟩ := (τ.exists_face_eq_iff_subset σ).mpr hsub
      fin_cases j
      · exact h0 (hj ▸ hf0)
      · exact h1 (hj ▸ hf1)
      · exact h2 (hj ▸ hf2)
      · exact h3 (hj ▸ hf3)
    exact TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℝ τ σ hnot

end SimplicialCells

/-! ### 3. Zero-degree connectivity and Euler--Poincare Betti helpers -/

section HomologyHelpers

/-- Difference of adjacent vertices `single u 1 - single v 1` is a simplicial `0`-boundary. -/
theorem vertex_sub_mem_range_boundary_zero {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {u v : ι} (huv : u ≠ v) (hmem : ({u, v} : Finset ι) ∈ K) :
    Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K u) (1 : ℝ) -
        Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K v) 1 ∈
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ 0) := by
  have hc : ({u, v} : Finset ι).card = 2 := Finset.card_pair huv
  let e : K.RealizationCell 1 := mkCell K 1 {u, v} hmem hc
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · obtain ⟨hf0, hf1⟩ := face_pair hlt e rfl
    refine ⟨-Finsupp.single e 1, ?_⟩
    rw [map_neg, TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two, hf0, hf1]
    simp [sub_eq_add_neg]
  · have he : e.1.1 = {v, u} := Finset.pair_comm u v
    obtain ⟨hf0, hf1⟩ := face_pair hgt e he
    refine ⟨Finsupp.single e 1, ?_⟩
    rw [TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two, hf0, hf1]
    simp [sub_eq_add_neg]

/-- If every vertex difference `single w 1 - single v₀ 1` lies in `im ∂₁`, then `β₀(K; ℝ) = 1`. -/
theorem bettiNumber_zero_eq_one_of_spans_sub {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (v₀ : ι)
    (hsub : ∀ w : ι,
      Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K w) (1 : ℝ) -
        Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K v₀) 1 ∈
          LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ 0)) :
    K.bettiNumber ℝ 0 = 1 := by
  let ε : TauCeti.OrderedSimplicialChain K ℝ 0 →ₗ[ℝ] ℝ :=
    Finsupp.linearCombination ℝ (fun _ ↦ (1 : ℝ))
  have hker_out : LinearMap.ker (K.orderedOutBoundary ℝ 0) = ⊤ := by ext x; simp
  have hrange : LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ 0) =
      LinearMap.ker ε := by
    apply le_antisymm
    · rw [LinearMap.range_le_ker_iff]
      exact TauCeti.OrderedSimplicialChain.augmentation_comp_boundary ℝ
    · intro z hz
      rw [LinearMap.mem_ker] at hz
      have hdecomp : z =
          ε z • Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K v₀) 1 +
          ∑ c ∈ z.support, z c •
            (Finsupp.single c 1 -
              Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K v₀) 1) := by
        classical
        have hε : ε z = ∑ c ∈ z.support, z c := by
          simp [ε, Finsupp.linearCombination_apply, Finsupp.sum]
        rw [hε, Finset.sum_smul]
        conv_lhs => rw [← z.sum_single]
        simp only [Finsupp.sum, smul_sub, Finset.sum_sub_distrib, Finsupp.smul_single,
          smul_eq_mul, mul_one]
        abel
      rw [hz, zero_smul, zero_add] at hdecomp
      rw [hdecomp]
      refine Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ ?_
      rw [c.eq_vertex]
      exact hsub (c.vertexEmbedding 0)
  have hsurj : Function.Surjective ε := fun a ↦
    ⟨Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex K v₀) a, by simp [ε]⟩
  let eTop : (LinearMap.ker (K.orderedOutBoundary ℝ 0) : Type _) ≃ₗ[ℝ]
      TauCeti.OrderedSimplicialChain K ℝ 0 :=
    { toFun := Subtype.val
      invFun := fun z ↦ ⟨z, hker_out ▸ Submodule.mem_top⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eHom : K.SimplicialHomology ℝ 0 ≃ₗ[ℝ] ℝ :=
    (Submodule.Quotient.equiv _ (LinearMap.ker ε) eTop (by
      ext x
      rw [Submodule.mem_map, LinearMap.mem_ker]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, hy, rfl⟩
        rw [Submodule.mem_comap, Submodule.coe_subtype, hrange, LinearMap.mem_ker] at hy
        exact hy
      · intro hx
        refine ⟨⟨x, hker_out ▸ Submodule.mem_top⟩, ?_, rfl⟩
        rwa [Submodule.mem_comap, Submodule.coe_subtype, hrange, LinearMap.mem_ker])).trans
      (ε.quotKerEquivOfSurjective hsurj)
  rw [AbstractSimplicialComplex.bettiNumber_def, eHom.finrank_eq, Module.finrank_self]

/-- When `K` has no `1`-cells, `β₀(K; ℝ)` equals the number of `0`-cells (`faceCount 0`). -/
theorem bettiNumber_zero_eq_card_of_isEmpty_one {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)]
    (h1 : IsEmpty (K.RealizationCell 1)) :
    K.bettiNumber ℝ 0 = K.faceCount 0 := by
  have hsub : Subsingleton (TauCeti.OrderedSimplicialChain K ℝ 1) := inferInstance
  have hker : LinearMap.ker (K.orderedOutBoundary ℝ 0) = ⊤ := by ext x; simp
  have hbd : LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ 0) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨u, rfl⟩
    rw [Subsingleton.elim u 0, map_zero]
    rfl
  let eTop : (LinearMap.ker (K.orderedOutBoundary ℝ 0) : Type _) ≃ₗ[ℝ]
      TauCeti.OrderedSimplicialChain K ℝ 0 :=
    { toFun := Subtype.val
      invFun := fun z ↦ ⟨z, hker ▸ Submodule.mem_top⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcomap : (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ 0)).comap
      (LinearMap.ker (K.orderedOutBoundary ℝ 0)).subtype = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_comap, Submodule.coe_subtype, hbd, Submodule.mem_bot] at hx
    exact Subtype.ext hx
  rw [AbstractSimplicialComplex.bettiNumber_def]
  change Module.finrank ℝ (LinearMap.ker (K.orderedOutBoundary ℝ 0) ⧸
    (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ 0)).comap _) = _
  rw [hcomap, (Submodule.quotEquivOfEqBot _ rfl).finrank_eq, eTop.finrank_eq,
    K.finrank_orderedSimplicialChain ℝ 0]

/-- Euler--Poincare relation `β₁ = f₁ - f₀ + β₀` when every simplex has cardinality at most `2`. -/
theorem bettiNumber_one_eq_of_card_le_two {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)]
    (hd : ∀ σ ∈ K, σ.card ≤ 2) (hfin : K.faces.Finite) :
    K.bettiNumber ℝ 1 + K.faceCount 0 = K.bettiNumber ℝ 0 + K.faceCount 1 := by
  have h1 := K.eulerChar_eq_sum_bettiNumber ℝ hd
  have h2 := K.eulerChar_eq_sum_faceCount hfin hd
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h1 h2
  omega

/-- Euler--Poincare relation `β₁ + f₂ - f₁ + f₀ = β₀ + β₂` when every simplex has card `≤ 3`. -/
theorem bettiNumber_one_eq_of_card_le_three {ι : Type*} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)]
    (hd : ∀ σ ∈ K, σ.card ≤ 3) (hfin : K.faces.Finite) :
    K.bettiNumber ℝ 1 + K.faceCount 0 + K.faceCount 2 =
      K.bettiNumber ℝ 0 + K.bettiNumber ℝ 2 + K.faceCount 1 := by
  have h1 := K.eulerChar_eq_sum_bettiNumber ℝ hd
  have h2 := K.eulerChar_eq_sum_faceCount hfin hd
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h1 h2
  omega

/-- If every eigenvalue of the weighted `k`-Laplacian is strictly positive, then `β_k(K; ℝ) = 0`. -/
theorem bettiNumber_eq_zero_of_forall_eigenvalue_pos {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    {w : ∀ m, K.RealizationCell m → ℝ} (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)]
    (hpos : ∀ i : Fin (Fintype.card (K.RealizationCell k)), 0 < laplacianEigenvalues K w k i) :
    K.bettiNumber ℝ k = 0 := by
  rw [← card_filter_laplacianEigenvalues_eq_zero K hw k, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  exact fun i _ ↦ (hpos i).ne'

/-- If `λ_0 = 0` and `λ_i > 0` for all `i ≠ 0`, then `β_k(K; ℝ) = 1`. -/
theorem bettiNumber_eq_one_of_first_zero_pos {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    {w : ∀ m, K.RealizationCell m → ℝ} (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)]
    (hne : 0 < Fintype.card (K.RealizationCell k))
    (hzero : laplacianEigenvalues K w k ⟨0, hne⟩ = 0)
    (hpos : ∀ i : Fin (Fintype.card (K.RealizationCell k)), i.1 ≠ 0 →
      0 < laplacianEigenvalues K w k i) :
    K.bettiNumber ℝ k = 1 := by
  rw [← card_filter_laplacianEigenvalues_eq_zero K hw k]
  have hf : Finset.univ.filter (fun i ↦ laplacianEigenvalues K w k i = 0) = {⟨0, hne⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi
      by_contra h0
      exact (hpos i (fun h ↦ h0 (Fin.ext h))).ne' hi
    · rintro rfl
      exact hzero
  rw [hf, Finset.card_singleton]

end HomologyHelpers

/-! ### 4. Characteristic polynomial bridges and quadratic root localization -/

section SpectralBridges

private lemma submatrix_mul_equiv {α β γ α' β' γ' : Type*} [Fintype β] [Fintype β']
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) (e₁ : α' ≃ α) (e₂ : β' ≃ β) (e₃ : γ' ≃ γ) :
    (A * B).submatrix e₁ e₃ = A.submatrix e₁ e₂ * B.submatrix e₂ e₃ := by
  ext i j
  exact (Equiv.sum_comp e₂ fun x ↦ A (e₁ i) x * B x (e₃ j)).symm

private lemma diagonal_submatrix_equiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : β ≃ α) (d : α → ℝ) :
    (Matrix.diagonal d).submatrix e e = Matrix.diagonal (d ∘ e) := by
  ext i j
  simp [Matrix.diagonal_apply, e.apply_eq_iff_eq]

/-- Explicit matrix-product formula for `(chainLaplacianMatrix K w 0).submatrix e₀ e₀` under
cell enumerations `e₀` and `e₁`. -/
theorem chainLaplacianMatrix_zero_submatrix
    {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (w : ∀ m, K.RealizationCell m → ℝ) {N₀ N₁ : ℕ}
    (e₀ : Fin N₀ ≃ K.RealizationCell 0) (e₁ : Fin N₁ ≃ K.RealizationCell 1) :
    (chainLaplacianMatrix K w 0).submatrix e₀ e₀ =
      ((boundaryMatrix K 0).submatrix e₀ e₁) *
        Matrix.diagonal (fun m ↦ (w 1 (e₁ m))⁻¹) *
          ((boundaryMatrix K 0).submatrix e₀ e₁)ᵀ *
            Matrix.diagonal (fun j ↦ w 0 (e₀ j)) := by
  classical
  let _ := Fintype.ofFinite (K.RealizationCell 0)
  let _ := Fintype.ofFinite (K.RealizationCell 1)
  let _ := finite_orderedPrevCell K 0
  let _ := Fintype.ofFinite (K.OrderedPrevCell 0)
  rw [chainLaplacianMatrix_eq K w 0, outBoundaryMatrix_zero K, Matrix.mul_zero, zero_add]
  rw [submatrix_mul_equiv _ _ e₀ e₀ e₀, submatrix_mul_equiv _ _ e₀ e₁ e₀,
    submatrix_mul_equiv _ _ e₀ e₁ e₁]
  rw [diagInvMetricMatrix_eq K, diagMetricMatrix_eq K,
    diagonal_submatrix_equiv, diagonal_submatrix_equiv]
  rfl

/-- Explicit matrix-product formula for `(chainLaplacianMatrix K w (k + 1)).submatrix e₁ e₁` under
cell enumerations `e₀`, `e₁`, `e₂`. -/
theorem chainLaplacianMatrix_succ_submatrix
    {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (w : ∀ m, K.RealizationCell m → ℝ) (k : ℕ) {N₀ N₁ N₂ : ℕ}
    (e₀ : Fin N₀ ≃ K.RealizationCell k) (e₁ : Fin N₁ ≃ K.RealizationCell (k + 1))
    (e₂ : Fin N₂ ≃ K.RealizationCell (k + 2)) :
    (chainLaplacianMatrix K w (k + 1)).submatrix e₁ e₁ =
      Matrix.diagonal (fun i ↦ (w (k + 1) (e₁ i))⁻¹) *
        ((boundaryMatrix K k).submatrix e₀ e₁)ᵀ *
          Matrix.diagonal (fun m ↦ w k (e₀ m)) *
            ((boundaryMatrix K k).submatrix e₀ e₁) +
      ((boundaryMatrix K (k + 1)).submatrix e₁ e₂) *
        Matrix.diagonal (fun m ↦ (w (k + 2) (e₂ m))⁻¹) *
          ((boundaryMatrix K (k + 1)).submatrix e₁ e₂)ᵀ *
            Matrix.diagonal (fun j ↦ w (k + 1) (e₁ j)) := by
  classical
  let _ := Fintype.ofFinite (K.RealizationCell k)
  let _ := Fintype.ofFinite (K.RealizationCell (k + 1))
  let _ := Fintype.ofFinite (K.RealizationCell (k + 2))
  let _ := finite_orderedPrevCell K (k + 1)
  let _ := Fintype.ofFinite (K.OrderedPrevCell (k + 1))
  let e₀' : Fin N₀ ≃ K.OrderedPrevCell (k + 1) := e₀
  rw [chainLaplacianMatrix_eq K w (k + 1)]
  have hadd : ∀ A B : Matrix (K.RealizationCell (k + 1)) (K.RealizationCell (k + 1)) ℝ,
      (A + B).submatrix e₁ e₁ = A.submatrix e₁ e₁ + B.submatrix e₁ e₁ := fun _ _ ↦ rfl
  rw [hadd]
  congr 1
  · have hB : (outBoundaryMatrix K (k + 1)).submatrix e₀' e₁ =
        (boundaryMatrix K k).submatrix e₀ e₁ := rfl
    have hBt : (outBoundaryMatrix K (k + 1))ᵀ.submatrix e₁ e₀' =
        ((boundaryMatrix K k).submatrix e₀ e₁)ᵀ := rfl
    have hW0 : (prevMetricMatrix K (diagMetricMatrix K w) (k + 1)).submatrix e₀' e₀' =
        Matrix.diagonal (fun m ↦ w k (e₀ m)) := by
      ext a b
      change (diagMetricMatrix K w k) (e₀ a) (e₀ b) = _
      rw [diagMetricMatrix_eq K]
      simp [Matrix.diagonal_apply, e₀.apply_eq_iff_eq]
    rw [submatrix_mul_equiv _ _ e₁ e₀' e₁, submatrix_mul_equiv _ _ e₁ e₀' e₀',
      submatrix_mul_equiv _ _ e₁ e₁ e₀', hB, hBt, hW0, diagInvMetricMatrix_eq K,
      diagonal_submatrix_equiv]
    rfl
  · rw [submatrix_mul_equiv _ _ e₁ e₁ e₁, submatrix_mul_equiv _ _ e₁ e₂ e₁,
      submatrix_mul_equiv _ _ e₁ e₂ e₂, diagInvMetricMatrix_eq K, diagMetricMatrix_eq K,
      diagonal_submatrix_equiv, diagonal_submatrix_equiv]
    rfl

/-- Top-degree specialization of `chainLaplacianMatrix_succ_submatrix` when
`K.RealizationCell (k + 2)` is empty (so only the down-Laplacian term appears). -/
theorem chainLaplacianMatrix_succ_top_submatrix
    {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (w : ∀ m, K.RealizationCell m → ℝ) (k : ℕ) [IsEmpty (K.RealizationCell (k + 2))]
    {N₀ N₁ : ℕ} (e₀ : Fin N₀ ≃ K.RealizationCell k) (e₁ : Fin N₁ ≃ K.RealizationCell (k + 1)) :
    (chainLaplacianMatrix K w (k + 1)).submatrix e₁ e₁ =
      Matrix.diagonal (fun i ↦ (w (k + 1) (e₁ i))⁻¹) *
        ((boundaryMatrix K k).submatrix e₀ e₁)ᵀ *
          Matrix.diagonal (fun m ↦ w k (e₀ m)) *
            ((boundaryMatrix K k).submatrix e₀ e₁) := by
  let e₂ : Fin 0 ≃ K.RealizationCell (k + 2) := Equiv.equivOfIsEmpty (Fin 0) _
  rw [chainLaplacianMatrix_succ_submatrix K w k e₀ e₁ e₂]
  have hzero : ((boundaryMatrix K (k + 1)).submatrix e₁ e₂) = 0 := by ext i j; exact Fin.elim0 j
  rw [hzero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, add_zero]

/-- Reindexing a finite matrix by an equivalence preserves its characteristic polynomial. -/
theorem charpoly_submatrix_equiv {n : Type*} [Fintype n] [DecidableEq n] {N : ℕ}
    (e : Fin N ≃ n) (M : Matrix n n ℝ) :
    (M.submatrix e e).charpoly = M.charpoly :=
  Matrix.charpoly_reindex e.symm M

/-- Similarity conjugation `Q * M * P` preserves `charpoly` whenever `P * Q = 1`. -/
theorem charpoly_conj_eq_of_mul_eq_one {N : ℕ} {P Q M : Matrix (Fin N) (Fin N) ℝ}
    (hPQ : P * Q = 1) : (Q * M * P).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hPQ, Matrix.one_mul]

/-- Characteristic polynomial of a `1 × 1` matrix over `ℝ`. -/
theorem charpoly_fin_one (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M.charpoly = X - C (M 0 0) := by
  simp [Matrix.charpoly, Matrix.det_unique]

/-- Block-diagonal `(m + n) × (m + n)` characteristic polynomial splits as the product of block
characteristic polynomials. -/
theorem charpoly_blockDiag_finAdd {m n : ℕ} (M : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (h12 : ∀ (i : Fin m) (j : Fin n), M (Fin.castAdd n i) (Fin.natAdd m j) = 0)
    (h21 : ∀ (i : Fin n) (j : Fin m), M (Fin.natAdd m i) (Fin.castAdd n j) = 0) :
    M.charpoly =
      (M.submatrix (Fin.castAdd n) (Fin.castAdd n)).charpoly *
        (M.submatrix (Fin.natAdd m) (Fin.natAdd m)).charpoly := by
  let B := M.submatrix finSumFinEquiv finSumFinEquiv
  have hchar : B.charpoly = M.charpoly := Matrix.charpoly_reindex finSumFinEquiv.symm M
  let A₁₁ := M.submatrix (Fin.castAdd n) (Fin.castAdd n)
  let A₂₂ := M.submatrix (Fin.natAdd m) (Fin.natAdd m)
  have hB : B = Matrix.fromBlocks A₁₁ 0 0 A₂₂ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [B, A₁₁]
    · simp [B, h12 i j]
    · simp [B, h21 i j]
    · simp [B, A₂₂]
  rw [← hchar, hB, Matrix.charpoly_fromBlocks_zero₁₂]

/-- Real quadratic factorization `X^2 - b X + c = (X - r₁)(X - r₂)` when `b^2 - 4c ≥ 0`. -/
theorem quadratic_eq_prod_roots {b c : ℝ} (hdisc : 0 ≤ b ^ 2 - 4 * c) :
    let r₁ := (b - Real.sqrt (b ^ 2 - 4 * c)) / 2
    let r₂ := (b + Real.sqrt (b ^ 2 - 4 * c)) / 2
    r₁ ≤ r₂ ∧ X ^ 2 - C b * X + C c = (X - C r₁) * (X - C r₂) := by
  intro r₁ r₂
  refine ⟨by dsimp [r₁, r₂]; linarith [Real.sqrt_nonneg (b ^ 2 - 4 * c)], ?_⟩
  have hr_sum : r₁ + r₂ = b := by dsimp [r₁, r₂]; ring
  have hr_prod : r₁ * r₂ = c := by
    dsimp [r₁, r₂]
    calc ((b - Real.sqrt (b ^ 2 - 4 * c)) / 2) * ((b + Real.sqrt (b ^ 2 - 4 * c)) / 2)
        = (b ^ 2 - Real.sqrt (b ^ 2 - 4 * c) ^ 2) / 4 := by ring
      _ = (b ^ 2 - (b ^ 2 - 4 * c)) / 4 := by rw [Real.sq_sqrt hdisc]
      _ = c := by ring
  calc X ^ 2 - C b * X + C c
      = X ^ 2 - C (r₁ + r₂) * X + C (r₁ * r₂) := by rw [hr_sum, hr_prod]
    _ = (X - C r₁) * (X - C r₂) := by simp only [map_add, map_mul]; ring

/-- Recover every ascending eigenvalue `laplacianEigenvalues K w k i` from an explicit
monotone factorization of a matrix sharing the characteristic polynomial of
`symChainLaplacianMatrix K w k`. -/
theorem laplacianEigenvalues_eq_of_charpoly
    {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (w : ∀ m, K.RealizationCell m → ℝ) (k N : ℕ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)]
    (hN : Fintype.card (K.RealizationCell k) = N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hcharA : A.charpoly = (symChainLaplacianMatrix K w k).charpoly)
    (r : Fin N → ℝ) (hr_mono : Monotone r)
    (hpoly : A.charpoly = ∏ j : Fin N, (X - C (r j)))
    (i : Fin (Fintype.card (K.RealizationCell k))) :
    laplacianEigenvalues K w k i = r ⟨i.1, hN ▸ i.2⟩ := by
  classical
  have hsort := (isHermitian_symChainLaplacianMatrix K w k).sort_roots_charpoly_eq_eigenvalues₀
  have hroots : ((symChainLaplacianMatrix K w k).charpoly.roots.map RCLike.re) =
      ↑(List.ofFn fun j : Fin N ↦ r j.rev) := by
    rw [← hcharA, hpoly]
    have hprod : (∏ j : Fin N, (X - C (r j))) =
        ((↑(List.ofFn fun j : Fin N ↦ r j.rev) : Multiset ℝ).map fun a ↦ X - C a).prod := by
      rw [← Equiv.prod_comp Fin.revPerm (fun j : Fin N ↦ X - C (r j)),
        Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
      rfl
    rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]
    simp only [Multiset.map_coe, RCLike.re_to_real, List.map_ofFn]
    rfl
  have hperm : (List.ofFn (isHermitian_symChainLaplacianMatrix K w k).eigenvalues₀).Perm
      (List.ofFn fun j : Fin N ↦ r j.rev) := by
    rw [← hsort, ← Multiset.coe_eq_coe, Multiset.sort_eq, hroots]
  have hp1 : List.Pairwise (· ≥ ·)
      (List.ofFn (isHermitian_symChainLaplacianMatrix K w k).eigenvalues₀) := by
    rw [List.pairwise_iff_get]
    intro a b hab
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    have hab' : a.1 < b.1 := by simpa [List.length_ofFn] using hab
    exact (isHermitian_symChainLaplacianMatrix K w k).eigenvalues₀_antitone
      (Fin.mk_le_mk.mpr (Nat.le_of_lt hab'))
  have hp2 : List.Pairwise (· ≥ ·) (List.ofFn fun j : Fin N ↦ r j.rev) := by
    rw [List.pairwise_iff_get]
    intro a b hab
    simp only [List.get_eq_getElem, List.getElem_ofFn, ge_iff_le]
    have hab' : a.1 < b.1 := by simpa [List.length_ofFn] using hab
    exact hr_mono (Fin.rev_le_rev.mpr (Fin.mk_le_mk.mpr (Nat.le_of_lt hab')))
  have heq : List.ofFn (isHermitian_symChainLaplacianMatrix K w k).eigenvalues₀ =
      List.ofFn fun j : Fin N ↦ r j.rev :=
    hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1) hp1 hp2
  have hget := congrArg (fun l : List ℝ ↦ l[i.rev.1]?) heq
  simp only [List.getElem?_ofFn, i.rev.isLt, ↓reduceDIte, show i.rev.1 < N by omega] at hget
  have hres := Option.some.inj hget
  rw [laplacianEigenvalues_apply]
  refine hres.trans (congrArg r ?_)
  ext
  simp [Fin.val_rev]
  omega

/-- Convenience specialization using `(chainLaplacianMatrix K w k).submatrix e e` for positive
weights `w` and cell enumeration `e : Fin N ≃ K.RealizationCell k`. -/
theorem laplacianEigenvalues_eq_of_chain_charpoly
    {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    {w : ∀ m, K.RealizationCell m → ℝ} (hw : K.IsPositiveSimplicialWeight w) (k N : ℕ)
    [Fintype (K.RealizationCell k)] [DecidableEq (K.RealizationCell k)]
    (e : Fin N ≃ K.RealizationCell k) (r : Fin N → ℝ) (hr_mono : Monotone r)
    (hpoly : ((chainLaplacianMatrix K w k).submatrix e e).charpoly =
      ∏ j : Fin N, (X - C (r j)))
    (i : Fin (Fintype.card (K.RealizationCell k))) :
    laplacianEigenvalues K w k i = r ⟨i.1, (card_realizationCell_eq_of_equiv K e) ▸ i.2⟩ :=
  laplacianEigenvalues_eq_of_charpoly K w k N (card_realizationCell_eq_of_equiv K e)
    ((charpoly_submatrix_equiv e (chainLaplacianMatrix K w k)).trans
      (charpoly_chainLaplacianMatrix_eq_sym K hw k))
    r hr_mono hpoly i

private lemma quadratic_roots_sep {b c m : ℝ} (hdisc : 0 ≤ b ^ 2 - 4 * c)
    (hm : m ^ 2 - b * m + c < 0) :
    (b - Real.sqrt (b ^ 2 - 4 * c)) / 2 < m ∧
      m < (b + Real.sqrt (b ^ 2 - 4 * c)) / 2 ∧
      ∀ z : ℝ, z ^ 2 - b * z + c =
        (z - (b - Real.sqrt (b ^ 2 - 4 * c)) / 2) *
          (z - (b + Real.sqrt (b ^ 2 - 4 * c)) / 2) := by
  set r₁ := (b - Real.sqrt (b ^ 2 - 4 * c)) / 2
  set r₂ := (b + Real.sqrt (b ^ 2 - 4 * c)) / 2
  have hfac : ∀ z : ℝ, z ^ 2 - b * z + c = (z - r₁) * (z - r₂) := fun z ↦ by
    have hsq : Real.sqrt (b ^ 2 - 4 * c) ^ 2 = b ^ 2 - 4 * c := Real.sq_sqrt hdisc
    dsimp [r₁, r₂]; nlinarith
  have hm' : (m - r₁) * (m - r₂) < 0 := hfac m ▸ hm
  have hr₁₂ : r₁ ≤ r₂ := by dsimp [r₁, r₂]; linarith [Real.sqrt_nonneg (b ^ 2 - 4 * c)]
  rcases mul_neg_iff.mp hm' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by linarith, by linarith, hfac⟩
  · exact ⟨by linarith, by linarith, hfac⟩

/-- Lower bound on the smaller real root `r₁ = (b - √(b² - 4c)) / 2` of `z² - bz + c` via a
separating point `m` satisfying `m² - bm + c < 0`. -/
theorem lt_quadratic_root_left {b c x m : ℝ} (hdisc : 0 ≤ b ^ 2 - 4 * c)
    (hm : m ^ 2 - b * m + c < 0) (hxm : x ≤ m) (hx : 0 < x ^ 2 - b * x + c) :
    x < (b - Real.sqrt (b ^ 2 - 4 * c)) / 2 := by
  obtain ⟨_, hmr₂, hfac⟩ := quadratic_roots_sep hdisc hm
  rw [hfac x] at hx
  rcases mul_pos_iff.mp hx with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith

/-- Upper bound on the smaller real root `r₁ = (b - √(b² - 4c)) / 2` of `z² - bz + c` via a
separating point `m` satisfying `m² - bm + c < 0`. -/
theorem quadratic_root_left_lt {b c x m : ℝ} (hdisc : 0 ≤ b ^ 2 - 4 * c)
    (hm : m ^ 2 - b * m + c < 0) (hx : x ^ 2 - b * x + c < 0) :
    (b - Real.sqrt (b ^ 2 - 4 * c)) / 2 < x := by
  obtain ⟨_, _, hfac⟩ := quadratic_roots_sep hdisc hm
  rw [hfac x] at hx
  rcases mul_neg_iff.mp hx with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith

/-- Lower bound on the larger real root `r₂ = (b + √(b² - 4c)) / 2` of `z² - bz + c` via a
separating point `m` satisfying `m² - bm + c < 0`. -/
theorem lt_quadratic_root_right {b c x m : ℝ} (hdisc : 0 ≤ b ^ 2 - 4 * c)
    (hm : m ^ 2 - b * m + c < 0) (hx : x ^ 2 - b * x + c < 0) :
    x < (b + Real.sqrt (b ^ 2 - 4 * c)) / 2 := by
  obtain ⟨_, _, hfac⟩ := quadratic_roots_sep hdisc hm
  rw [hfac x] at hx
  rcases mul_neg_iff.mp hx with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

/-- Upper bound on the larger real root `r₂ = (b + √(b² - 4c)) / 2` of `z² - bz + c` via a
separating point `m` satisfying `m² - bm + c < 0`. -/
theorem quadratic_root_right_lt {b c x m : ℝ} (hdisc : 0 ≤ b ^ 2 - 4 * c)
    (hm : m ^ 2 - b * m + c < 0) (hmx : m ≤ x) (hx : 0 < x ^ 2 - b * x + c) :
    (b + Real.sqrt (b ^ 2 - 4 * c)) / 2 < x := by
  obtain ⟨hr₁m, _, hfac⟩ := quadratic_roots_sep hdisc hm
  rw [hfac x] at hx
  rcases mul_pos_iff.mp hx with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith

end SpectralBridges

/-! ### 5. Exponential Taylor bounds -/

section ExpBounds

/-- Quantitative two-sided Taylor bound on `exp (-r)` via `k`-th powers of `exp (-r / k)`
whenever `0 ≤ r ≤ k` and `0 < n`. -/
theorem exp_neg_div_pow_bounds {r : ℝ} (hr0 : 0 ≤ r) (k : ℕ) (hk : 1 ≤ k) (hrk : r ≤ k)
    (n : ℕ) (hn : 0 < n) :
    let y : ℝ := -(r / k)
    let s : ℝ := ∑ m ∈ Finset.range n, y ^ m / m.factorial
    let err : ℝ := (r / k) ^ n * (n + 1 : ℝ) / (n.factorial * n)
    (max 0 (s - err)) ^ k ≤ Real.exp (-r) ∧ Real.exp (-r) ≤ (s + err) ^ k := by
  intro y s err
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hy_abs : |y| ≤ 1 := by
    dsimp [y]; rw [abs_neg, abs_of_nonneg (div_nonneg hr0 hkpos.le), div_le_one hkpos]; exact hrk
  have hb := Real.exp_bound hy_abs hn
  have herr : |y| ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * n)) = err := by
    dsimp [y, err]
    rw [abs_neg, abs_of_nonneg (div_nonneg hr0 hkpos.le)]
    push_cast
    ring
  rw [herr] at hb
  change |Real.exp y - s| ≤ err at hb
  have h1 : max 0 (s - err) ≤ Real.exp y :=
    max_le (Real.exp_pos _).le (by linarith [(abs_sub_le_iff.mp hb).2])
  have h2 : Real.exp y ≤ s + err := by linarith [(abs_sub_le_iff.mp hb).1]
  have hexp_pow : Real.exp y ^ k = Real.exp (-r) := by
    rw [← Real.exp_nat_mul]; congr 1; dsimp [y]; field_simp [hkpos.ne']
  rw [← hexp_pow]
  exact ⟨pow_le_pow_left₀ (le_max_left _ _) h1 k, pow_le_pow_left₀ (Real.exp_pos _).le h2 k⟩

end ExpBounds

end Papers.arxiv_2607_18692.Examples
