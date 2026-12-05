module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Perera-Lago, Alvaro Torras-Casas,
   Rocio Gonzalez-Diaz, "L-fuzzy simplicial homology", arXiv:2604.08166 (v1),
   https://arxiv.org/abs/2604.08166v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2604_08166.FuzzyHomology
public import Papers.arxiv_2604_08166.HomologyBlocks

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Planar Bi-Chromatic Simplicial Complex, Smith Reduction, and Homology Blocks

This module formalizes under standard Lean axioms the planar bi-chromatic simplicial complex,
its `FreeDistribLattice (Fin 2)`-fuzzy subcomplex, simultaneous downward Smith reduction,
`(U | T | R | F)` homology-adapted basis blocks, crisp homology groups, and the single-basis
conjugation trace counterexample from Javier Perera-Lago, Alvaro Torras-Casas, and
Rocio Gonzalez-Diaz, *L-fuzzy simplicial homology* (`arXiv:2604.08166v1`, Section 8 Part 1 and
Section 7):

1. **Planar geometric realization** (`bichromaticGeomVertex`, `bichromaticComplex`,
   `bichromaticGeomComplex`, `bichromaticGeomFaceOrderIso`): five points in
   `EuclideanSpace ℝ (Fin 2)` realizing the 11-face 2-dimensional complex `bichromaticComplex`.
2. **Bi-chromatic dataset and fuzzy subcomplex** (`bichromaticColoring`, `bichromaticDataset`,
   `bichromaticSubcomplex`, `bichromaticSubcomplex_grades`, `bichromaticFuzzyHomology`).
3. **Boundary matrices, Smith reduction, and homology blocks** (`bichromaticMatrixComplex`,
   `bichromaticChainEquiv`, `bichromaticSimplicialHomologyEquiv`, `bichromaticMDH0`,
   `bichromaticMDH1`, `bichromaticMDH2`, `bichromaticReduction`, `bichromaticHomology0EquivProd`,
   `bichromaticHomology1EquivInt`).
4. **Trace obstruction** (`trace_bichromaticM1`, `trace_zeroPadLeft_rectDiagonal_eq_zero`,
   `not_exists_conj_eq_zeroPadLeft_bichromaticM1`,
   `bichromaticReduction_M_HD_one_conj_ne_reducedBoundary`).

## Main declarations

- `Papers.arxiv_2604_08166.bichromaticGeomVertex`, `Papers.arxiv_2604_08166.bichromaticComplex`,
  `Papers.arxiv_2604_08166.bichromaticGeomComplex`,
  `Papers.arxiv_2604_08166.bichromaticGeomFaceOrderIso`.
- `Papers.arxiv_2604_08166.bichromaticDataset`, `Papers.arxiv_2604_08166.bichromaticSubcomplex`,
  `Papers.arxiv_2604_08166.bichromaticSubcomplex_grades`.
- `Papers.arxiv_2604_08166.bichromaticMatrixComplex`,
  `Papers.arxiv_2604_08166.bichromaticChainEquiv`,
  `Papers.arxiv_2604_08166.bichromaticSimplicialHomologyEquiv`,
  `Papers.arxiv_2604_08166.bichromaticReduction`,
  `Papers.arxiv_2604_08166.bichromaticHomology0EquivProd`,
  `Papers.arxiv_2604_08166.bichromaticHomology1EquivInt`.
- `Papers.arxiv_2604_08166.not_exists_conj_eq_zeroPadLeft_bichromaticM1`,
  `Papers.arxiv_2604_08166.bichromaticReduction_M_HD_one_conj_ne_reducedBoundary`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2604.08166v1`):
`\label{sec:example}`, `\label{fig:delta_mu}`
(lines 1475–1717) and `\label{prop:diagonals-product-zero}` (line 938).

## Formalization Notes

- `arXiv:2604.08166v1`, Section 7, Proposition 7.2 (`\label{prop:diagonals-product-zero}`,
  line 938): writes $D_d \coloneqq M^{H,\Delta}_d M_d M^{\Delta,H}_d$ with
  $M^{\Delta,H}_d = (M^{H,\Delta}_d)^{-1}$ in place of $M^{H,\Delta}_{d-1} M_d M^{\Delta,H}_d$
  (lines 948–1010). On the Section 8 complex, $M_1$ is $5 \times 5$ with $\mathrm{rank}(M_2) = 1$
  and $\mathrm{tr}(M_1) = 1$, whereas $\mathrm{tr}([0_{n \times p} \mid D']) = 0$ for $1 \le p \le
  n$; thus `not_exists_conj_eq_zeroPadLeft_bichromaticM1` proves
  $P M_1 P^{-1} \ne [0_{5 \times 1} \mid D'_1]$ for all $P \in \mathrm{GL}_5(\mathbb{Z})$.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2604_08166

/-! ### Planar Geometric Simplicial Complex and Abstract Face Structure -/

section PlanarGeometricComplex

/-- Planar coordinates of the five vertices $v_0, \dots, v_4$ in `EuclideanSpace ℝ (Fin 2)`:
$v_0 = (0, 0)$, $v_1 = (2, 0)$, $v_2 = (2, 2)$, $v_3 = (0, 2)$, and $v_4 = (1/2, 1/2)$. -/
noncomputable def bichromaticGeomVertex : Fin 5 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![0, 0] | 1 => WithLp.toLp 2 ![2, 0] | 2 => WithLp.toLp 2 ![2, 2]
  | 3 => WithLp.toLp 2 ![0, 2] | 4 => WithLp.toLp 2 ![1 / 2, 1 / 2]

lemma bichromaticGeomVertex_def (i : Fin 5) :
    bichromaticGeomVertex i = match i with
      | 0 => WithLp.toLp 2 ![0, 0] | 1 => WithLp.toLp 2 ![2, 0] | 2 => WithLp.toLp 2 ![2, 2]
      | 3 => WithLp.toLp 2 ![0, 2] | 4 => WithLp.toLp 2 ![1 / 2, 1 / 2] := by fin_cases i <;> rfl

@[simp, grind =] lemma bichromaticGeomVertex_zero_zero : bichromaticGeomVertex 0 0 = 0 := rfl
@[simp, grind =] lemma bichromaticGeomVertex_zero_one : bichromaticGeomVertex 0 1 = 0 := rfl
@[simp, grind =] lemma bichromaticGeomVertex_one_zero : bichromaticGeomVertex 1 0 = 2 := rfl
@[simp, grind =] lemma bichromaticGeomVertex_one_one : bichromaticGeomVertex 1 1 = 0 := rfl
@[simp, grind =] lemma bichromaticGeomVertex_two_zero : bichromaticGeomVertex 2 0 = 2 := rfl
@[simp, grind =] lemma bichromaticGeomVertex_two_one : bichromaticGeomVertex 2 1 = 2 := rfl
@[simp, grind =] lemma bichromaticGeomVertex_three_zero : bichromaticGeomVertex 3 0 = 0 := rfl
@[simp, grind =] lemma bichromaticGeomVertex_three_one : bichromaticGeomVertex 3 1 = 2 := rfl
@[simp, grind =] lemma bichromaticGeomVertex_four_zero : bichromaticGeomVertex 4 0 = 1 / 2 := rfl
@[simp, grind =] lemma bichromaticGeomVertex_four_one : bichromaticGeomVertex 4 1 = 1 / 2 := rfl

/-- The five planar vertices $v_0, v_1, v_2, v_3, v_4$ in `EuclideanSpace ℝ (Fin 2)` are pairwise
distinct. -/
theorem bichromaticGeomVertex_injective : Function.Injective bichromaticGeomVertex := by
  intro i j hij
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hij
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hij
  fin_cases i <;> fin_cases j <;> first | rfl | (dsimp [bichromaticGeomVertex] at h0 h1; linarith)

/-- Canonical embedding `Fin 5 ↪ EuclideanSpace ℝ (Fin 2)` induced by `bichromaticGeomVertex`. -/
noncomputable def bichromaticGeomEmbedding : Fin 5 ↪ EuclideanSpace ℝ (Fin 2) :=
  ⟨bichromaticGeomVertex, bichromaticGeomVertex_injective⟩

@[simp, grind =] lemma bichromaticGeomEmbedding_apply (i : Fin 5) :
    bichromaticGeomEmbedding i = bichromaticGeomVertex i := rfl

/-- Finite set of the 11 faces of the bi-chromatic simplicial complex on `Fin 5`. -/
def bichromaticFacesFinset : Finset (Finset (Fin 5)) :=
  {{0}, {1}, {2}, {3}, {4}, {0, 1}, {0, 3}, {1, 2}, {1, 3}, {2, 3}, {1, 2, 3}}

/-- `bichromaticFacesFinset` contains exactly 11 faces. -/
@[simp] theorem card_bichromaticFacesFinset : bichromaticFacesFinset.card = 11 := by decide

private lemma bichromaticFacesFinset_nonempty_and_downClosed :
    ∀ s ∈ bichromaticFacesFinset,
      s.Nonempty ∧ ∀ t : Finset (Fin 5), t ⊆ s → t.Nonempty → t ∈ bichromaticFacesFinset := by
  decide

/-- The 2-dimensional abstract simplicial complex on `Fin 5` consisting of the five vertices
`{0}`, `{1}`, `{2}`, `{3}`, `{4}`, the five edges `{0, 1}`, `{0, 3}`, `{1, 2}`, `{1, 3}`, `{2, 3}`,
and the single triangle `{1, 2, 3}`. -/
def bichromaticComplex : PreAbstractSimplicialComplex (Fin 5) where
  faces := (bichromaticFacesFinset : Set (Finset (Fin 5)))
  isRelLowerSet_faces := by
    intro s hs
    exact ⟨(bichromaticFacesFinset_nonempty_and_downClosed s hs).1,
      fun t hts ht ↦ (bichromaticFacesFinset_nonempty_and_downClosed s hs).2 t hts ht⟩

instance instDecidableMemBichromaticComplexFaces (s : Finset (Fin 5)) :
    Decidable (s ∈ bichromaticComplex.faces) :=
  inferInstanceAs (Decidable (s ∈ bichromaticFacesFinset))
@[simp, grind =] lemma mem_bichromaticComplex_faces_iff {s : Finset (Fin 5)} :
    s ∈ bichromaticComplex.faces ↔ s ∈ bichromaticFacesFinset := Iff.rfl
instance instFiniteBichromaticComplexFaces : Finite bichromaticComplex.faces :=
  bichromaticFacesFinset.finite_toSet.to_subtype

/-- `bichromaticComplex` has at least one face. -/
theorem bichromaticComplex_faces_nonempty : bichromaticComplex.faces.Nonempty := ⟨{0}, by decide⟩

/-- The set of $0$-simplices of `bichromaticComplex` consists of the five vertex singletons. -/
theorem simplicesOfDim_bichromaticComplex_zero :
    simplicesOfDim bichromaticComplex 0 = {{0}, {1}, {2}, {3}, {4}} := by
  ext s; simp only [mem_simplicesOfDim_iff, mem_bichromaticComplex_faces_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]; revert s; decide

/-- The set of $1$-simplices of `bichromaticComplex` consists of `{0, 1}`, `{0, 3}`, `{1, 2}`,
`{1, 3}`, and `{2, 3}`. -/
theorem simplicesOfDim_bichromaticComplex_one :
    simplicesOfDim bichromaticComplex 1 = {{0, 1}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by
  ext s; simp only [mem_simplicesOfDim_iff, mem_bichromaticComplex_faces_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]; revert s; decide

/-- The set of $2$-simplices of `bichromaticComplex` is the singleton `{{1, 2, 3}}`. -/
theorem simplicesOfDim_bichromaticComplex_two :
    simplicesOfDim bichromaticComplex 2 = {{1, 2, 3}} := by
  ext s; simp only [mem_simplicesOfDim_iff, mem_bichromaticComplex_faces_iff,
    Set.mem_singleton_iff]; revert s; decide

/-- The vertex set of `bichromaticComplex` is all of `Fin 5`. -/
@[simp] theorem vertexSet_bichromaticComplex : vertexSet bichromaticComplex = Set.univ := by
  ext v; simp only [mem_vertexSet_iff, Set.mem_univ, iff_true]; fin_cases v <;> decide

/-- The combinatorial dimension of `bichromaticComplex` equals `2`. -/
theorem complexDim_bichromaticComplex :
    complexDim bichromaticComplex bichromaticComplex_faces_nonempty = 2 := by
  refine le_antisymm ?_
    (le_complexDim_of_simplicesOfDim_nonempty bichromaticComplex_faces_nonempty
      ⟨{1, 2, 3}, by decide, by decide⟩)
  obtain ⟨σ, hσ, hcard⟩ :=
    (isGreatest_complexDim bichromaticComplex bichromaticComplex_faces_nonempty).1
  have hle : σ.card ≤ 3 := by clear hcard; revert σ hσ; decide
  omega

private lemma bichromaticFaces_cover {σ : Finset (Fin 5)} (hσ : σ ∈ bichromaticFacesFinset) :
    σ ⊆ ({0, 1, 3} : Finset (Fin 5)) ∨ σ ⊆ ({1, 2, 3} : Finset (Fin 5)) ∨ σ = {4} := by
  revert σ hσ; decide

private lemma bichromaticFaces_not_four_cover {σ : Finset (Fin 5)}
    (hσ : σ ∈ bichromaticFacesFinset) (hne : σ ≠ {4}) :
    σ ⊆ ({0, 1} : Finset (Fin 5)) ∨ σ ⊆ ({0, 3} : Finset (Fin 5)) ∨
      σ ⊆ ({1, 2, 3} : Finset (Fin 5)) := by
  revert σ hσ hne; decide

private lemma sum_fin5_triple {M : Type*} [AddCommMonoid M] {a b c : Fin 5}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : Fin 5 → M) :
    ∑ i ∈ ({a, b, c} : Finset (Fin 5)), f i = f a + f b + f c := by
  have habc : a ∉ ({b, c} : Finset (Fin 5)) := by simp [hab, hac]
  have hbc' : b ∉ ({c} : Finset (Fin 5)) := by simp [hbc]
  rw [Finset.sum_insert habc, Finset.sum_insert hbc', Finset.sum_singleton, add_assoc]

private lemma affineIndependent_geom_triple {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c)
    (hdet : (bichromaticGeomVertex b 0 - bichromaticGeomVertex a 0) *
        (bichromaticGeomVertex c 1 - bichromaticGeomVertex a 1) -
      (bichromaticGeomVertex c 0 - bichromaticGeomVertex a 0) *
        (bichromaticGeomVertex b 1 - bichromaticGeomVertex a 1) ≠ 0) :
    AffineIndependent ℝ
      ((↑) : ↑(({a, b, c} : Finset (Fin 5)).map bichromaticGeomEmbedding) →
        EuclideanSpace ℝ (Fin 2)) := by
  by_contra hnot
  obtain ⟨w, hsum_vec, hsum_wt, x, hx, hwx⟩ :=
    exists_nontrivial_relation_sum_zero_of_not_affine_ind hnot
  rw [Finset.sum_map, sum_fin5_triple hab hac hbc] at hsum_vec hsum_wt
  have hc0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hsum_vec
  have hc1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hsum_vec
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
    bichromaticGeomEmbedding_apply] at hc0 hc1 hsum_wt
  have hwb : w (bichromaticGeomVertex b) = 0 := by
    apply mul_right_cancel₀ hdet
    linear_combination
      (bichromaticGeomVertex c 1 - bichromaticGeomVertex a 1) * hc0 -
      (bichromaticGeomVertex c 0 - bichromaticGeomVertex a 0) * hc1 +
      (bichromaticGeomVertex a 1 * bichromaticGeomVertex c 0 -
        bichromaticGeomVertex a 0 * bichromaticGeomVertex c 1) * hsum_wt
  have hwc : w (bichromaticGeomVertex c) = 0 := by
    apply mul_right_cancel₀ hdet
    linear_combination
      -(bichromaticGeomVertex b 1 - bichromaticGeomVertex a 1) * hc0 +
      (bichromaticGeomVertex b 0 - bichromaticGeomVertex a 0) * hc1 +
      (bichromaticGeomVertex a 0 * bichromaticGeomVertex b 1 -
        bichromaticGeomVertex a 1 * bichromaticGeomVertex b 0) * hsum_wt
  have hwa : w (bichromaticGeomVertex a) = 0 := by linarith
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
  rcases (by simpa using hi : i = a ∨ i = b ∨ i = c) with rfl | rfl | rfl <;>
    exact hwx (by simpa)

private noncomputable abbrev geomSet (σ : Finset (Fin 5)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (σ.map bichromaticGeomEmbedding : Finset (EuclideanSpace ℝ (Fin 2)))

private lemma affineIndependent_geom_013 :
    AffineIndependent ℝ (Subtype.val : geomSet {0, 1, 3} → EuclideanSpace ℝ (Fin 2)) :=
  affineIndependent_geom_triple (by decide) (by decide) (by decide) (by norm_num)

private lemma affineIndependent_geom_123 :
    AffineIndependent ℝ (Subtype.val : geomSet {1, 2, 3} → EuclideanSpace ℝ (Fin 2)) :=
  affineIndependent_geom_triple (by decide) (by decide) (by decide) (by norm_num)

private lemma convex_halfspace (c₀ c₁ bound : ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | bound ≤ c₀ * p 0 + c₁ * p 1} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
  calc bound = a * bound + b * bound := by linear_combination -bound * hab
    _ ≤ a * (c₀ * p 0 + c₁ * p 1) + b * (c₀ * q 0 + c₁ * q 1) :=
        add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)
    _ = c₀ * (a * p 0 + b * q 0) + c₁ * (a * p 1 + b * q 1) := by ring

private lemma convexHull_123_subset_sum_ge_two :
    convexHull ℝ (geomSet {1, 2, 3}) ⊆
      {p : EuclideanSpace ℝ (Fin 2) | 2 ≤ 1 * p 0 + 1 * p 1} := by
  refine convexHull_min ?_ (convex_halfspace 1 1 2)
  rintro p hp; obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hp
  rcases (by simpa using hi : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl <;>
    (simp only [Set.mem_ofPred_eq, bichromaticGeomEmbedding_apply]; norm_num)

private lemma convexHull_013_inter_123_subset_13 :
    convexHull ℝ (geomSet {0, 1, 3}) ∩ convexHull ℝ (geomSet {1, 2, 3}) ⊆
      convexHull ℝ (geomSet {1, 3}) := by
  rintro p ⟨hp013, hp123⟩
  have hge2 : 2 ≤ 1 * p 0 + 1 * p 1 := convexHull_123_subset_sum_ge_two hp123
  rw [Finset.mem_convexHull'] at hp013 ⊢; obtain ⟨w, hw_nn, hw_sum, hwp⟩ := hp013
  rw [Finset.sum_map, sum_fin5_triple (by decide) (by decide) (by decide)] at hw_sum hwp
  have hw0_nn : 0 ≤ w (bichromaticGeomVertex 0) :=
    hw_nn (bichromaticGeomEmbedding 0) (Finset.mem_map_of_mem bichromaticGeomEmbedding (by decide))
  have hc0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hwp.symm
  have hc1 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hwp.symm
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, bichromaticGeomEmbedding_apply,
    bichromaticGeomVertex_zero_zero, bichromaticGeomVertex_zero_one,
    bichromaticGeomVertex_one_zero, bichromaticGeomVertex_one_one,
    bichromaticGeomVertex_three_zero, bichromaticGeomVertex_three_one] at hc0 hc1 hw_sum
  have hw0_zero : w (bichromaticGeomVertex 0) = 0 := by linarith
  refine ⟨w, fun x hx ↦ hw_nn x (Finset.map_subset_map.mpr (by decide) hx), ?_, ?_⟩
  · rw [Finset.sum_map, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [bichromaticGeomEmbedding_apply]; linarith
  · rw [Finset.sum_map, Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [bichromaticGeomEmbedding_apply] at hwp ⊢; rw [← hwp, hw0_zero, zero_smul, zero_add]

private lemma inter_subset_convexHull_of_sub_013_123 {σ τ : Finset (Fin 5)}
    (hσ : σ ⊆ {0, 1, 3}) (hτ : τ ⊆ {1, 2, 3}) :
    convexHull ℝ (geomSet σ) ∩ convexHull ℝ (geomSet τ) ⊆
      convexHull ℝ (geomSet σ ∩ geomSet τ) := by
  classical
  let s := σ.map bichromaticGeomEmbedding; let t := τ.map bichromaticGeomEmbedding
  let C := ({1, 3} : Finset (Fin 5)).map bichromaticGeomEmbedding
  have hsA := Finset.map_subset_map (f := bichromaticGeomEmbedding).mpr hσ
  have htB := Finset.map_subset_map (f := bichromaticGeomEmbedding).mpr hτ
  have hCA := Finset.map_subset_map (f := bichromaticGeomEmbedding).mpr
    (by decide : ({1, 3} : Finset (Fin 5)) ⊆ {0, 1, 3})
  have hCB := Finset.map_subset_map (f := bichromaticGeomEmbedding).mpr
    (by decide : ({1, 3} : Finset (Fin 5)) ⊆ {1, 2, 3})
  rintro x ⟨hxs, hxt⟩
  have hxC := convexHull_013_inter_123_subset_13
    ⟨convexHull_mono (Finset.coe_subset.mpr hsA) hxs,
      convexHull_mono (Finset.coe_subset.mpr htB) hxt⟩
  have hxsC : x ∈ convexHull ℝ ((s ∩ C : Finset _) : Set _) := by
    rw [Finset.coe_inter, affineIndependent_geom_013.convexHull_inter hsA hCA]; exact ⟨hxs, hxC⟩
  have hxstC : x ∈ convexHull ℝ (((s ∩ C) ∩ t : Finset _) : Set _) := by
    rw [Finset.coe_inter,
      affineIndependent_geom_123.convexHull_inter (Finset.inter_subset_right.trans hCB) htB]
    exact ⟨hxsC, hxt⟩
  refine convexHull_mono ?_ hxstC
  rw [Finset.coe_inter, Finset.coe_inter]; exact fun _ hy ↦ ⟨hy.1.1, hy.2⟩

private lemma inter_subset_convexHull_v4_left {τ : Finset (Fin 5)}
    (hτ : τ ∈ bichromaticFacesFinset) (hne : τ ≠ {4}) :
    convexHull ℝ (geomSet {4}) ∩ convexHull ℝ (geomSet τ) ⊆
      convexHull ℝ (geomSet {4} ∩ geomSet τ) := by
  rintro x ⟨hx4, hxτ⟩
  rw [geomSet, Finset.map_singleton, Finset.coe_singleton, convexHull_singleton,
    Set.mem_singleton_iff] at hx4
  subst hx4; change bichromaticGeomVertex 4 ∈ _ at hxτ
  rcases bichromaticFaces_not_four_cover hτ hne with h01 | h03 | h123
  · have hsub : convexHull ℝ (geomSet {0, 1}) ⊆
        {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ 0 * p 0 + (-1) * p 1} := by
      refine convexHull_min ?_ (convex_halfspace 0 (-1) 0)
      rintro p hp; obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hp
      rcases (by simpa using hi : i = 0 ∨ i = 1) with rfl | rfl <;>
        (simp only [Set.mem_ofPred_eq, bichromaticGeomEmbedding_apply]; norm_num)
    have hval := hsub (convexHull_mono (Finset.coe_subset.mpr (Finset.map_subset_map.mpr h01)) hxτ)
    change 0 ≤ 0 * bichromaticGeomVertex 4 0 + (-1) * bichromaticGeomVertex 4 1 at hval
    norm_num at hval
  · have hsub : convexHull ℝ (geomSet {0, 3}) ⊆
        {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ (-1) * p 0 + 0 * p 1} := by
      refine convexHull_min ?_ (convex_halfspace (-1) 0 0)
      rintro p hp; obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hp
      rcases (by simpa using hi : i = 0 ∨ i = 3) with rfl | rfl <;>
        (simp only [Set.mem_ofPred_eq, bichromaticGeomEmbedding_apply]; norm_num)
    have hval := hsub (convexHull_mono (Finset.coe_subset.mpr (Finset.map_subset_map.mpr h03)) hxτ)
    change 0 ≤ (-1) * bichromaticGeomVertex 4 0 + 0 * bichromaticGeomVertex 4 1 at hval
    norm_num at hval
  · have hval := convexHull_123_subset_sum_ge_two
      (convexHull_mono (Finset.coe_subset.mpr (Finset.map_subset_map.mpr h123)) hxτ)
    change 2 ≤ 1 * bichromaticGeomVertex 4 0 + 1 * bichromaticGeomVertex 4 1 at hval
    norm_num at hval

/-- Genuine planar geometric simplicial complex in `EuclideanSpace ℝ (Fin 2)` realizing
`bichromaticComplex` on the five points $v_0, v_1, v_2, v_3, v_4$. -/
noncomputable def bichromaticGeomComplex : EuclideanSimplicialComplex 2 where
  faces := (fun s : Finset (Fin 5) ↦ s.map bichromaticGeomEmbedding) '' bichromaticComplex.faces
  isRelLowerSet_faces := by
    rintro _ ⟨σ, hσ, rfl⟩
    refine ⟨Finset.map_nonempty.mpr (bichromaticComplex.isRelLowerSet_faces hσ).1,
      fun t hts ht ↦ ?_⟩
    classical
    let τ : Finset (Fin 5) := Finset.univ.filter fun i ↦ bichromaticGeomEmbedding i ∈ t
    have hτ_map : τ.map bichromaticGeomEmbedding = t := by
      ext p; simp only [τ, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hip, heq⟩ ↦ heq ▸ hip, fun hp ↦ ?_⟩
      obtain ⟨i, _, hi_eq⟩ := Finset.mem_map.mp (hts hp)
      exact ⟨i, hi_eq ▸ hp, hi_eq⟩
    rw [← hτ_map] at hts ht ⊢
    exact ⟨τ, (bichromaticComplex.isRelLowerSet_faces hσ).2
      (Finset.map_subset_map.mp hts) (Finset.map_nonempty.mp ht), rfl⟩
  indep := by
    rintro _ ⟨σ, hσ, rfl⟩; dsimp only
    rcases bichromaticFaces_cover hσ with h013 | h123 | rfl
    · exact affineIndependent_geom_013.mono
        (Finset.coe_subset.mpr (Finset.map_subset_map.mpr h013))
    · exact affineIndependent_geom_123.mono
        (Finset.coe_subset.mpr (Finset.map_subset_map.mpr h123))
    · rw [Finset.map_singleton]; exact affineIndependent_of_subsingleton ℝ _
  inter_subset_convexHull := by
    rintro _ _ ⟨σ, hσ, rfl⟩ ⟨τ, hτ, rfl⟩; dsimp only
    rcases bichromaticFaces_cover hσ with hσ013 | hσ123 | rfl
    · rcases bichromaticFaces_cover hτ with hτ013 | hτ123 | rfl
      · rw [affineIndependent_geom_013.convexHull_inter
          (Finset.map_subset_map.mpr hσ013) (Finset.map_subset_map.mpr hτ013)]
      · exact inter_subset_convexHull_of_sub_013_123 hσ013 hτ123
      · by_cases hσ4 : σ = {4}
        · subst hσ4; rw [Set.inter_self, Set.inter_self]
        · intro x hx; rw [Set.inter_comm]; exact inter_subset_convexHull_v4_left hσ hσ4 ⟨hx.2, hx.1⟩
    · rcases bichromaticFaces_cover hτ with hτ013 | hτ123 | rfl
      · intro x hx; rw [Set.inter_comm]
        exact inter_subset_convexHull_of_sub_013_123 hτ013 hσ123 ⟨hx.2, hx.1⟩
      · rw [affineIndependent_geom_123.convexHull_inter
          (Finset.map_subset_map.mpr hσ123) (Finset.map_subset_map.mpr hτ123)]
      · by_cases hσ4 : σ = {4}
        · subst hσ4; rw [Set.inter_self, Set.inter_self]
        · intro x hx; rw [Set.inter_comm]; exact inter_subset_convexHull_v4_left hσ hσ4 ⟨hx.2, hx.1⟩
    · by_cases hτ4 : τ = {4}
      · subst hτ4; rw [Set.inter_self, Set.inter_self]
      · exact inter_subset_convexHull_v4_left hτ hτ4

lemma bichromaticGeomComplex_faces :
    bichromaticGeomComplex.faces =
      (fun s : Finset (Fin 5) ↦ s.map bichromaticGeomEmbedding) '' bichromaticComplex.faces := rfl

/-- Over any `DecidableEq` instance on `EuclideanSpace ℝ (Fin 2)`, the faces of
`bichromaticGeomComplex` equal `Finset.image bichromaticGeomVertex '' bichromaticComplex.faces`. -/
theorem bichromaticGeomComplex_faces_eq_image [DecidableEq (EuclideanSpace ℝ (Fin 2))] :
    bichromaticGeomComplex.faces =
      Finset.image bichromaticGeomVertex '' bichromaticComplex.faces := by
  ext s; simp [bichromaticGeomComplex_faces, bichromaticGeomEmbedding, Finset.map_eq_image]

/-- Canonical order isomorphism between the face poset of `bichromaticComplex` and the face poset
of `bichromaticGeomComplex`. -/
noncomputable def bichromaticGeomFaceOrderIso :
    bichromaticComplex.faces ≃o bichromaticGeomComplex.faces where
  toFun σ := ⟨σ.1.map bichromaticGeomEmbedding, ⟨σ.1, σ.2, rfl⟩⟩
  invFun τ := ⟨Finset.univ.filter (fun i ↦ bichromaticGeomEmbedding i ∈ τ.1), by
    obtain ⟨σ, hσ, hmap⟩ := τ.2
    have heq : (Finset.univ.filter fun i ↦ bichromaticGeomEmbedding i ∈ τ.1) = σ := by
      ext i; simp [← hmap, bichromaticGeomVertex_injective.eq_iff]
    exact heq ▸ hσ⟩
  left_inv σ := by ext i; simp [bichromaticGeomVertex_injective.eq_iff]
  right_inv τ := by
    obtain ⟨σ, _, hmap⟩ := τ.2
    apply Subtype.ext; ext p
    simp only [← hmap, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, ⟨j, hj, hij⟩, hip⟩ ↦ ⟨j, hj, hij.trans hip⟩,
      fun ⟨i, hi, hip⟩ ↦ ⟨i, ⟨i, hi, rfl⟩, hip⟩⟩
  map_rel_iff' := Finset.map_subset_map

@[simp, grind =] lemma bichromaticGeomFaceOrderIso_coe (σ : bichromaticComplex.faces) :
    (bichromaticGeomFaceOrderIso σ : Finset (EuclideanSpace ℝ (Fin 2))) =
      σ.1.map bichromaticGeomEmbedding := rfl

end PlanarGeometricComplex

/-! ### Bi-Chromatic Dataset and Free Distributive Lattice Subcomplex -/

section BichromaticFuzzySubcomplex

/-- Vertex coloring `Fin 5 → Fin 2` assigning color `0` (red) to vertices `0, 1, 3` and color `1`
(blue) to vertices `2, 4`. -/
def bichromaticColoring : Fin 5 → Fin 2
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 1

lemma bichromaticColoring_def (i : Fin 5) :
    bichromaticColoring i =
      match i with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 0 | 4 => 1 := by
  fin_cases i <;> rfl

@[simp, grind =] lemma bichromaticColoring_zero : bichromaticColoring 0 = 0 := rfl
@[simp, grind =] lemma bichromaticColoring_one : bichromaticColoring 1 = 0 := rfl
@[simp, grind =] lemma bichromaticColoring_two : bichromaticColoring 2 = 1 := rfl
@[simp, grind =] lemma bichromaticColoring_three : bichromaticColoring 3 = 0 := rfl
@[simp, grind =] lemma bichromaticColoring_four : bichromaticColoring 4 = 1 := rfl

/-- The planar `ChromaticDataset 2 (Fin 2)` consisting of the five vertices
`Finset.univ.map bichromaticGeomEmbedding` in `EuclideanSpace ℝ (Fin 2)` labeled by
`bichromaticColoring`. -/
noncomputable def bichromaticDataset : ChromaticDataset 2 (Fin 2) where
  points := Finset.univ.map bichromaticGeomEmbedding
  labeling p := if p.1 0 = 2 ∧ p.1 1 = 2 then 1 else if p.1 0 = 1 / 2 then 1 else 0

lemma bichromaticDataset_points :
    bichromaticDataset.points = Finset.univ.map bichromaticGeomEmbedding := rfl
@[simp] theorem card_bichromaticDataset_points : bichromaticDataset.points.card = 5 := by
  simp [bichromaticDataset_points]
theorem mem_bichromaticDataset_points (i : Fin 5) :
    bichromaticGeomVertex i ∈ bichromaticDataset.points :=
  Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩

/-- `bichromaticDataset.labeling` agrees on every planar vertex `bichromaticGeomVertex i` with
`bichromaticColoring i`. -/
@[simp] theorem bichromaticDataset_labeling_vertex (i : Fin 5) :
    bichromaticDataset.labeling ⟨bichromaticGeomVertex i, mem_bichromaticDataset_points i⟩ =
      bichromaticColoring i := by
  fin_cases i <;>
    (dsimp [bichromaticDataset, bichromaticGeomVertex, bichromaticColoring]; norm_num)

/-- Bi-chromatic `FreeDistribLattice (Fin 2)`-fuzzy subcomplex `μ ∈ ℱ𝒞(Δ, FDL(x, y))` induced by
`bichromaticColoring`, where red vertices take value `x = gen 0` and blue vertices take value
`y = gen 1`. -/
def bichromaticSubcomplex : LFuzzySubcomplex bichromaticComplex (FreeDistribLattice (Fin 2)) :=
  chromaticSubcomplex bichromaticComplex bichromaticColoring
lemma bichromaticSubcomplex_def :
    bichromaticSubcomplex = chromaticSubcomplex bichromaticComplex bichromaticColoring := rfl
@[simp, grind =] lemma bichromaticSubcomplex_apply (σ : bichromaticComplex.faces) :
    bichromaticSubcomplex σ =
      ⨅ v ∈ (σ : Finset (Fin 5)), FreeDistribLattice.gen (bichromaticColoring v) :=
  chromaticSubcomplex_apply bichromaticComplex bichromaticColoring σ

/-- `bichromaticSubcomplex` has full support equal to `bichromaticComplex` (`μ^* = Δ`). -/
@[simp] theorem bichromaticSubcomplex_supportComplex :
    bichromaticSubcomplex.supportComplex = bichromaticComplex :=
  supportComplex_chromaticSubcomplex bichromaticComplex bichromaticColoring

private lemma bichromaticSubcomplex_pair_eq {a b : Fin 5}
    (h : ({a, b} : Finset (Fin 5)) ∈ bichromaticComplex.faces) :
    bichromaticSubcomplex ⟨{a, b}, h⟩ = FreeDistribLattice.gen (bichromaticColoring a) ⊓
      FreeDistribLattice.gen (bichromaticColoring b) := by
  rw [bichromaticSubcomplex_apply]
  change (⨅ v ∈ ({a, b} : Finset (Fin 5)), FreeDistribLattice.gen (bichromaticColoring v)) = _
  rw [Finset.iInf_insert, Finset.iInf_singleton]

theorem bichromaticSubcomplex_singleton_zero :
    bichromaticSubcomplex ⟨{0}, by decide⟩ = FreeDistribLattice.gen (0 : Fin 2) := by simp
theorem bichromaticSubcomplex_singleton_one :
    bichromaticSubcomplex ⟨{1}, by decide⟩ = FreeDistribLattice.gen (0 : Fin 2) := by simp
theorem bichromaticSubcomplex_singleton_two :
    bichromaticSubcomplex ⟨{2}, by decide⟩ = FreeDistribLattice.gen (1 : Fin 2) := by simp
theorem bichromaticSubcomplex_singleton_three :
    bichromaticSubcomplex ⟨{3}, by decide⟩ = FreeDistribLattice.gen (0 : Fin 2) := by simp
theorem bichromaticSubcomplex_singleton_four :
    bichromaticSubcomplex ⟨{4}, by decide⟩ = FreeDistribLattice.gen (1 : Fin 2) := by simp
theorem bichromaticSubcomplex_edge_01 :
    bichromaticSubcomplex ⟨{0, 1}, by decide⟩ = FreeDistribLattice.gen (0 : Fin 2) := by
  rw [bichromaticSubcomplex_pair_eq]; simp
theorem bichromaticSubcomplex_edge_03 :
    bichromaticSubcomplex ⟨{0, 3}, by decide⟩ = FreeDistribLattice.gen (0 : Fin 2) := by
  rw [bichromaticSubcomplex_pair_eq]; simp
theorem bichromaticSubcomplex_edge_12 :
    bichromaticSubcomplex ⟨{1, 2}, by decide⟩ =
      FreeDistribLattice.gen (0 : Fin 2) ⊓ FreeDistribLattice.gen (1 : Fin 2) :=
  bichromaticSubcomplex_pair_eq _
theorem bichromaticSubcomplex_edge_13 :
    bichromaticSubcomplex ⟨{1, 3}, by decide⟩ = FreeDistribLattice.gen (0 : Fin 2) := by
  rw [bichromaticSubcomplex_pair_eq]; simp
theorem bichromaticSubcomplex_edge_23 :
    bichromaticSubcomplex ⟨{2, 3}, by decide⟩ =
      FreeDistribLattice.gen (0 : Fin 2) ⊓ FreeDistribLattice.gen (1 : Fin 2) := by
  rw [bichromaticSubcomplex_pair_eq]; simp [inf_comm]
theorem bichromaticSubcomplex_triangle_123 :
    bichromaticSubcomplex ⟨{1, 2, 3}, by decide⟩ =
      FreeDistribLattice.gen (0 : Fin 2) ⊓ FreeDistribLattice.gen (1 : Fin 2) := by
  rw [bichromaticSubcomplex_apply]
  change (⨅ v ∈ ({1, 2, 3} : Finset (Fin 5)), FreeDistribLattice.gen (bichromaticColoring v)) = _
  rw [Finset.iInf_insert, Finset.iInf_insert, Finset.iInf_singleton]; simp [inf_comm]

/-- Complete table of membership grades of `bichromaticSubcomplex` on all 11 faces of
`bichromaticComplex` in `FreeDistribLattice (Fin 2)` (`x = gen 0`, `y = gen 1`). -/
theorem bichromaticSubcomplex_grades :
    let x := FreeDistribLattice.gen (0 : Fin 2); let y := FreeDistribLattice.gen (1 : Fin 2)
    bichromaticSubcomplex ⟨{0}, by decide⟩ = x ∧ bichromaticSubcomplex ⟨{1}, by decide⟩ = x ∧
    bichromaticSubcomplex ⟨{2}, by decide⟩ = y ∧ bichromaticSubcomplex ⟨{3}, by decide⟩ = x ∧
    bichromaticSubcomplex ⟨{4}, by decide⟩ = y ∧ bichromaticSubcomplex ⟨{0, 1}, by decide⟩ = x ∧
    bichromaticSubcomplex ⟨{0, 3}, by decide⟩ = x ∧
    bichromaticSubcomplex ⟨{1, 2}, by decide⟩ = x ⊓ y ∧
    bichromaticSubcomplex ⟨{1, 3}, by decide⟩ = x ∧
    bichromaticSubcomplex ⟨{2, 3}, by decide⟩ = x ⊓ y ∧
    bichromaticSubcomplex ⟨{1, 2, 3}, by decide⟩ = x ⊓ y :=
  ⟨bichromaticSubcomplex_singleton_zero, bichromaticSubcomplex_singleton_one,
   bichromaticSubcomplex_singleton_two, bichromaticSubcomplex_singleton_three,
   bichromaticSubcomplex_singleton_four, bichromaticSubcomplex_edge_01,
   bichromaticSubcomplex_edge_03, bichromaticSubcomplex_edge_12,
   bichromaticSubcomplex_edge_13, bichromaticSubcomplex_edge_23,
   bichromaticSubcomplex_triangle_123⟩

/-- Well-defined `FreeDistribLattice (Fin 2)`-fuzzy homology submodule `η_d ∈ ℱℳ(H_d, L)` of
`bichromaticSubcomplex` over `ℤ`, using `μ^* = Δ` and meet-primality of `⊥` in
`FreeDistribLattice (Fin 2)`. -/
noncomputable def bichromaticFuzzyHomology (d : ℤ) :
    LFuzzySubmodule ℤ (HomologyModule bichromaticComplex ℤ d) (FreeDistribLattice (Fin 2)) :=
  fuzzyHomologyOnH bichromaticSubcomplex ℤ d
    bichromaticSubcomplex_supportComplex (FreeDistribLattice.infPrime_bot (Fin 2))

lemma bichromaticFuzzyHomology_def (d : ℤ) :
    bichromaticFuzzyHomology d = fuzzyHomologyOnH bichromaticSubcomplex ℤ d
      bichromaticSubcomplex_supportComplex (FreeDistribLattice.infPrime_bot (Fin 2)) := rfl

end BichromaticFuzzySubcomplex

/-! ### Explicit Boundary Matrices, Simplicial Basis Isomorphism, Smith Reduction, and Blocks -/

section MatrixReductionAndHomology

/-- Zero boundary matrix $M_0 \in \mathbb{Z}^{0 \times 5}$ representing $\partial_0 : C_0 \to
C_{-1} = \{0\}$. -/
def bichromaticM0 : Matrix (Fin 0) (Fin 5) ℤ := Matrix.of fun i _ ↦ i.elim0

/-- Boundary matrix $M_1 \in \mathbb{Z}^{5 \times 5}$ of $\partial_1 : C_1 \to C_0$ with respect to
the lexicographically ordered bases $E^\Delta_1$ and $E^\Delta_0$. -/
def bichromaticM1 : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of ![![-1, -1, 0, 0, 0], ![1, 0, -1, -1, 0], ![0, 0, 1, 0, -1],
    ![0, 1, 0, 1, 1], ![0, 0, 0, 0, 0]]

/-- Boundary matrix $M_2 \in \mathbb{Z}^{5 \times 1}$ of $\partial_2 : C_2 \to C_1$ with respect to
$E^\Delta_2 = \{[v_1, v_2, v_3]\}$ and $E^\Delta_1$. -/
def bichromaticM2 : Matrix (Fin 5) (Fin 1) ℤ := Matrix.of ![![0], ![0], ![1], ![-1], ![1]]

/-- Chain-complex relation $M_1 M_2 = 0$ on the explicit boundary matrices. -/
@[simp] theorem bichromaticM1_mul_bichromaticM2 : bichromaticM1 * bichromaticM2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Chain-module basis dimensions of `bichromaticComplex` across integer degrees `d : ℤ`. -/
def bichromaticDim : ℤ → ℕ | 0 => 5 | 1 => 5 | 2 => 1 | _ => 0

@[simp] lemma bichromaticDim_neg_one : bichromaticDim (-1) = 0 := rfl
@[simp] lemma bichromaticDim_zero : bichromaticDim 0 = 5 := rfl
@[simp] lemma bichromaticDim_one : bichromaticDim 1 = 5 := rfl
@[simp] lemma bichromaticDim_two : bichromaticDim 2 = 1 := rfl
lemma bichromaticDim_of_neg {d : ℤ} (hd : d < 0) : bichromaticDim d = 0 := by
  match d with | (n : ℕ) => omega | Int.negSucc _ => rfl
lemma bichromaticDim_of_gt_two {d : ℤ} (hd : 2 < d) : bichromaticDim d = 0 := by
  match d with | 0 | 1 | 2 => omega | (n + 3 : ℕ) => rfl | Int.negSucc _ => omega

/-- Degree-indexed boundary matrices of `bichromaticMatrixComplex`. -/
def bichromaticBoundary (d : ℤ) :
    Matrix (Fin (bichromaticDim (d - 1))) (Fin (bichromaticDim d)) ℤ :=
  match d with | 0 => bichromaticM0 | 1 => bichromaticM1 | 2 => bichromaticM2 | _ => 0

@[simp] lemma bichromaticBoundary_zero : bichromaticBoundary 0 = bichromaticM0 := rfl
@[simp] lemma bichromaticBoundary_one : bichromaticBoundary 1 = bichromaticM1 := rfl
@[simp] lemma bichromaticBoundary_two : bichromaticBoundary 2 = bichromaticM2 := rfl
lemma bichromaticBoundary_of_other {d : ℤ} (h0 : d ≠ 0) (h1 : d ≠ 1) (h2 : d ≠ 2) :
    bichromaticBoundary d = 0 := by
  match d with
  | 0 => exact (h0 rfl).elim | 1 => exact (h1 rfl).elim | 2 => exact (h2 rfl).elim
  | (n + 3 : ℕ) => rfl | Int.negSucc _ => rfl

/-- Finite matrix chain complex over `ℤ` encoding `bichromaticComplex` in the standard ordered
simplex bases $E^\Delta_0, E^\Delta_1, E^\Delta_2$. -/
def bichromaticMatrixComplex : MatrixChainComplex ℤ where
  topDim := 2
  dim := bichromaticDim
  dim_neg := fun _ hd ↦ bichromaticDim_of_neg hd
  dim_gt := fun _ hd ↦ bichromaticDim_of_gt_two hd
  boundary := bichromaticBoundary
  boundary_mul_succ d := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, Matrix.mulVecLin_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply]
    by_cases hd0 : d = 0
    · subst hd0; exact i.elim0
    · by_cases hd1 : d = 1
      · subst hd1; let v' : Fin 1 → ℤ := v; let i' : Fin 5 := i
        change (bichromaticM1 *ᵥ (bichromaticM2 *ᵥ v')) i' = 0
        rw [Matrix.mulVec_mulVec, bichromaticM1_mul_bichromaticM2, Matrix.zero_mulVec]; rfl
      · by_cases hd2 : d = 2
        · subst hd2
          have h3 : bichromaticBoundary (2 + 1) = 0 :=
            bichromaticBoundary_of_other (by omega) (by omega) (by omega)
          rw [h3, Matrix.zero_mulVec, map_zero, Matrix.mulVec_zero, Pi.zero_apply]
        · rw [bichromaticBoundary_of_other hd0 hd1 hd2, Matrix.zero_mulVec, Pi.zero_apply]

lemma bichromaticMatrixComplex_dim (d : ℤ) :
    bichromaticMatrixComplex.dim d = bichromaticDim d := rfl
@[simp] lemma bichromaticMatrixComplex_boundary_zero :
    bichromaticMatrixComplex.boundary 0 = bichromaticM0 := rfl
@[simp] lemma bichromaticMatrixComplex_boundary_one :
    bichromaticMatrixComplex.boundary 1 = bichromaticM1 := rfl
@[simp] lemma bichromaticMatrixComplex_boundary_two :
    bichromaticMatrixComplex.boundary 2 = bichromaticM2 := rfl

/-- Lexicographically ordered enumeration $E^\Delta_0$ of the five $0$-simplices of
`bichromaticComplex`. -/
def bichromaticSimplex0Equiv : Fin 5 ≃ Simplex bichromaticComplex 0 where
  toFun
    | 0 => ⟨{0}, by decide, by decide⟩ | 1 => ⟨{1}, by decide, by decide⟩
    | 2 => ⟨{2}, by decide, by decide⟩ | 3 => ⟨{3}, by decide, by decide⟩
    | 4 => ⟨{4}, by decide, by decide⟩
  invFun s := if (0 : Fin 5) ∈ s.1 then 0 else if (1 : Fin 5) ∈ s.1 then 1
    else if (2 : Fin 5) ∈ s.1 then 2 else if (3 : Fin 5) ∈ s.1 then 3 else 4
  left_inv i := by fin_cases i <;> decide
  right_inv s := by obtain ⟨σ, hσ, hcard⟩ := s; apply Simplex.ext; revert σ hσ hcard; decide

/-- Lexicographically ordered enumeration $E^\Delta_1$ of the five $1$-simplices of
`bichromaticComplex`. -/
def bichromaticSimplex1Equiv : Fin 5 ≃ Simplex bichromaticComplex 1 where
  toFun
    | 0 => ⟨{0, 1}, by decide, by decide⟩ | 1 => ⟨{0, 3}, by decide, by decide⟩
    | 2 => ⟨{1, 2}, by decide, by decide⟩ | 3 => ⟨{1, 3}, by decide, by decide⟩
    | 4 => ⟨{2, 3}, by decide, by decide⟩
  invFun s := if s.1 = {0, 1} then 0 else if s.1 = {0, 3} then 1
    else if s.1 = {1, 2} then 2 else if s.1 = {1, 3} then 3 else 4
  left_inv i := by fin_cases i <;> decide
  right_inv s := by obtain ⟨σ, hσ, hcard⟩ := s; apply Simplex.ext; revert σ hσ hcard; decide

/-- Enumeration $E^\Delta_2 = \{[v_1, v_2, v_3]\}$ of the unique $2$-simplex of
`bichromaticComplex`. -/
def bichromaticSimplex2Equiv : Fin 1 ≃ Simplex bichromaticComplex 2 where
  toFun _ := ⟨{1, 2, 3}, by decide, by decide⟩
  invFun _ := 0
  left_inv i := by fin_cases i; rfl
  right_inv s := by obtain ⟨σ, hσ, hcard⟩ := s; apply Simplex.ext; revert σ hσ hcard; decide

/-- Uniform ordered-basis bijection
`Fin (bichromaticMatrixComplex.dim d) ≃ Simplex bichromaticComplex d` across all `d : ℤ`. -/
def bichromaticSimplexEquiv (d : ℤ) :
    Fin (bichromaticMatrixComplex.dim d) ≃ Simplex bichromaticComplex d :=
  match d with
  | 0 => bichromaticSimplex0Equiv | 1 => bichromaticSimplex1Equiv | 2 => bichromaticSimplex2Equiv
  | (n + 3 : ℕ) =>
      @Equiv.equivOfIsEmpty (Fin 0) (Simplex bichromaticComplex ((n + 3 : ℕ) : ℤ)) inferInstance
        (by have hc := complexDim_bichromaticComplex
            exact isEmpty_simplex_of_gt_complexDim bichromaticComplex_faces_nonempty (by omega))
  | Int.negSucc n =>
      @Equiv.equivOfIsEmpty (Fin 0) (Simplex bichromaticComplex (Int.negSucc n)) inferInstance
        (isEmpty_simplex_of_neg (Int.negSucc_lt_zero n))

/-- Canonical `ℤ`-linear coordinate isomorphism identifying `ChainModule bichromaticComplex ℤ d`
with `Fin (bichromaticMatrixComplex.dim d) → ℤ` via the ordered simplex basis $E^\Delta_d$. -/
noncomputable def bichromaticChainEquiv (d : ℤ) :
    ChainModule bichromaticComplex ℤ d ≃ₗ[ℤ] (Fin (bichromaticMatrixComplex.dim d) → ℤ) :=
  (Finsupp.domLCongr (bichromaticSimplexEquiv d).symm).trans
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin (bichromaticMatrixComplex.dim d)))

@[simp] lemma bichromaticChainEquiv_apply (d : ℤ) (c : ChainModule bichromaticComplex ℤ d)
    (i : Fin (bichromaticMatrixComplex.dim d)) :
    bichromaticChainEquiv d c i = c (bichromaticSimplexEquiv d i) := by
  change (Finsupp.domLCongr (R := ℤ) (M := ℤ) (bichromaticSimplexEquiv d).symm c) i = _
  rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply]; rfl

@[simp] lemma bichromaticChainEquiv_symm_single (d : ℤ) (i : Fin (bichromaticMatrixComplex.dim d))
    (a : ℤ) :
    (bichromaticChainEquiv d).symm (Pi.single i a) =
      Finsupp.single (bichromaticSimplexEquiv d i) a := by
  apply (bichromaticChainEquiv d).injective; rw [LinearEquiv.apply_symm_apply]; ext j
  simp only [bichromaticChainEquiv_apply, Pi.single_apply, Finsupp.single_apply,
    (bichromaticSimplexEquiv d).injective.eq_iff, eq_comm]

private lemma orderEmbOfFin_pair {a b : Fin 5} (hab : a < b) :
    (({a, b} : Finset (Fin 5)).orderEmbOfFin
      (Finset.card_pair hab.ne) : Fin 2 → Fin 5) = ![a, b] :=
  (Finset.orderEmbOfFin_unique (Finset.card_pair hab.ne) (fun i ↦ by fin_cases i <;> simp)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · exact (lt_irrefl _ hij).elim
      · exact hab
      · exact (not_lt_of_gt hij (by decide)).elim
      · exact (lt_irrefl _ hij).elim)).symm

private lemma orderEmbOfFin_123 :
    (({1, 2, 3} : Finset (Fin 5)).orderEmbOfFin (by decide) : Fin 3 → Fin 5) = ![1, 2, 3] :=
  (Finset.orderEmbOfFin_unique (by decide) (fun i ↦ by fin_cases i <;> decide)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> revert hij <;> decide)).symm

private lemma simplexFace_pair_val {a b : Fin 5} (hab : a < b) (s : Simplex bichromaticComplex 1)
    (hs : s.1 = {a, b}) :
    (simplexFace (by decide : (0 : ℤ) < 1) s 0).1 = {b} ∧
      (simplexFace (by decide : (0 : ℤ) < 1) s 1).1 = {a} := by
  rcases s with ⟨σ, hσ, hcard⟩; dsimp at hs; subst hs; have hemb := orderEmbOfFin_pair hab
  refine ⟨?_, ?_⟩
  · rw [simplexFace_val]
    change ({a, b} : Finset (Fin 5)).erase (({a, b} : Finset (Fin 5)).orderEmbOfFin _ 0) = {b}
    rw [congrFun hemb 0]; exact Finset.erase_insert (by simp [hab.ne])
  · rw [simplexFace_val]
    change ({a, b} : Finset (Fin 5)).erase (({a, b} : Finset (Fin 5)).orderEmbOfFin _ 1) = {a}
    rw [congrFun hemb 1, Finset.pair_comm]; exact Finset.erase_insert (by simp [hab.ne'])

private lemma boundaryMap_bichromatic_deg1 (j i : Fin 5) :
    (∑ k : Fin 2, ((-1 : ℤ) ^ (k : ℕ) •
      Finsupp.single (simplexFace (by decide : (0 : ℤ) < 1) (bichromaticSimplex1Equiv j) k) (1 : ℤ))
        (bichromaticSimplex0Equiv i)) = bichromaticM1 i j := by
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    Finsupp.coe_neg, Pi.neg_apply, Finsupp.single_apply, Subtype.ext_iff]
  rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
    rfl | rfl | rfl | rfl | rfl
  · obtain ⟨hf0, hf1⟩ := simplexFace_pair_val (by decide) (bichromaticSimplex1Equiv 0) rfl
    rw [hf0, hf1]; fin_cases i <;> decide
  · obtain ⟨hf0, hf1⟩ := simplexFace_pair_val (by decide) (bichromaticSimplex1Equiv 1) rfl
    rw [hf0, hf1]; fin_cases i <;> decide
  · obtain ⟨hf0, hf1⟩ := simplexFace_pair_val (by decide) (bichromaticSimplex1Equiv 2) rfl
    rw [hf0, hf1]; fin_cases i <;> decide
  · obtain ⟨hf0, hf1⟩ := simplexFace_pair_val (by decide) (bichromaticSimplex1Equiv 3) rfl
    rw [hf0, hf1]; fin_cases i <;> decide
  · obtain ⟨hf0, hf1⟩ := simplexFace_pair_val (by decide) (bichromaticSimplex1Equiv 4) rfl
    rw [hf0, hf1]; fin_cases i <;> decide

private lemma boundaryMap_bichromatic_deg2 (j : Fin 1) (i : Fin 5) :
    (∑ k : Fin 3, ((-1 : ℤ) ^ (k : ℕ) •
      Finsupp.single (simplexFace (by decide : (0 : ℤ) < 2) (bichromaticSimplex2Equiv j) k) (1 : ℤ))
        (bichromaticSimplex1Equiv i)) = bichromaticM2 i j := by
  rcases Subsingleton.elim j 0 with rfl; rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    Fin.val_two, even_two, Even.neg_pow, one_pow, Finsupp.coe_neg, Pi.neg_apply,
    Finsupp.single_apply, Subtype.ext_iff]
  have hf0 : (simplexFace (by decide : (0 : ℤ) < 2) (bichromaticSimplex2Equiv 0) 0).1 = {2, 3} := by
    rw [simplexFace_val]
    change ({1, 2, 3} : Finset (Fin 5)).erase (({1, 2, 3} : Finset _).orderEmbOfFin _ 0) = {2, 3}
    rw [congrFun orderEmbOfFin_123 0]; decide
  have hf1 : (simplexFace (by decide : (0 : ℤ) < 2) (bichromaticSimplex2Equiv 0) 1).1 = {1, 3} := by
    rw [simplexFace_val]
    change ({1, 2, 3} : Finset (Fin 5)).erase (({1, 2, 3} : Finset _).orderEmbOfFin _ 1) = {1, 3}
    rw [congrFun orderEmbOfFin_123 1]; decide
  have hf2 : (simplexFace (by decide : (0 : ℤ) < 2) (bichromaticSimplex2Equiv 0) 2).1 = {1, 2} := by
    rw [simplexFace_val]
    change ({1, 2, 3} : Finset (Fin 5)).erase (({1, 2, 3} : Finset _).orderEmbOfFin _ 2) = {1, 2}
    rw [congrFun orderEmbOfFin_123 2]; decide
  rw [hf0, hf1, hf2]; fin_cases i <;> decide

/-- `bichromaticChainEquiv` intertwines `boundaryMap bichromaticComplex ℤ d` with matrix-vector
multiplication by `bichromaticMatrixComplex.boundary d` in every integer degree `d`. -/
theorem bichromaticChainEquiv_boundaryMap (d : ℤ) (c : ChainModule bichromaticComplex ℤ d) :
    bichromaticChainEquiv (d - 1) (boundaryMap bichromaticComplex ℤ d c) =
      bichromaticMatrixComplex.boundary d *ᵥ bichromaticChainEquiv d c := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, Matrix.mulVec_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Matrix.mulVec_add]
  | single s a =>
    have hsmul : Finsupp.single s a = a • Finsupp.single s (1 : ℤ) := by simp
    rw [hsmul, map_smul, map_smul, map_smul, Matrix.mulVec_smul]; congr 1
    obtain ⟨j, rfl⟩ := (bichromaticSimplexEquiv d).surjective s
    rw [show bichromaticChainEquiv d (Finsupp.single (bichromaticSimplexEquiv d j) 1) =
        Pi.single j 1 by rw [← bichromaticChainEquiv_symm_single, LinearEquiv.apply_symm_apply],
      Matrix.mulVec_single_one]
    by_cases hd1 : d = 1
    · subst hd1; rw [boundaryMap_single_one _ ℤ (by decide : (0 : ℤ) < 1)]; ext i
      rw [map_sum, Finset.sum_apply]; simp_rw [bichromaticChainEquiv_apply]
      exact boundaryMap_bichromatic_deg1 j i
    · by_cases hd2 : d = 2
      · subst hd2; rw [boundaryMap_single_one _ ℤ (by decide : (0 : ℤ) < 2)]; ext i
        rw [map_sum, Finset.sum_apply]; simp_rw [bichromaticChainEquiv_apply]
        exact boundaryMap_bichromatic_deg2 j i
      · by_cases hd0 : d = 0
        · subst hd0; ext i; exact i.elim0
        · have hdim0 : bichromaticMatrixComplex.dim d = 0 := by
            rw [bichromaticMatrixComplex_dim]
            rcases lt_or_gt_of_ne hd0 with hneg | hpos
            · exact bichromaticDim_of_neg hneg
            · exact bichromaticDim_of_gt_two (by omega)
          exact (finCongr hdim0 j).elim0

/-- `bichromaticChainEquiv` intertwines `boundaryNext bichromaticComplex ℤ d` with
`(bichromaticMatrixComplex.boundarySucc d).mulVecLin`. -/
theorem bichromaticChainEquiv_boundaryNext (d : ℤ)
    (c : ChainModule bichromaticComplex ℤ (d + 1)) :
    bichromaticChainEquiv d (boundaryNext bichromaticComplex ℤ d c) =
      bichromaticMatrixComplex.boundarySucc d *ᵥ bichromaticChainEquiv (d + 1) c := by
  have hcast : ∀ (d₁ d₂ : ℤ) (h : d₁ = d₂) (x : ChainModule bichromaticComplex ℤ d₁)
      (i : Fin (bichromaticMatrixComplex.dim d₂)),
      bichromaticChainEquiv d₂ (chainDegreeCast bichromaticComplex ℤ h x) i =
        bichromaticChainEquiv d₁ x
          ((finCongr (congrArg bichromaticMatrixComplex.dim h)).symm i) := by
    rintro d₁ _ rfl x i; rw [chainDegreeCast_rfl, LinearEquiv.refl_apply]; rfl
  ext i; rw [boundaryNext_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
    hcast (d + 1 - 1) d (add_sub_cancel_right d 1), bichromaticChainEquiv_boundaryMap (d + 1) c]
  rfl

/-- Canonical `ℤ`-linear isomorphism between `HomologyModule bichromaticComplex ℤ d` and
`bichromaticMatrixComplex.homology d`. -/
noncomputable def bichromaticSimplicialHomologyEquiv (d : ℤ) :
    HomologyModule bichromaticComplex ℤ d ≃ₗ[ℤ] bichromaticMatrixComplex.homology d :=
  Submodule.Quotient.equiv
    ((boundarySubmodule bichromaticComplex ℤ d).comap
      (cycleSubmodule bichromaticComplex ℤ d).subtype)
    ((bichromaticMatrixComplex.boundaries d).comap (bichromaticMatrixComplex.cycles d).subtype)
    ((bichromaticChainEquiv d).ofSubmodules
      (cycleSubmodule bichromaticComplex ℤ d) (bichromaticMatrixComplex.cycles d) (by
        ext z; simp only [Submodule.mem_map, LinearEquiv.coe_coe]; refine ⟨?_, ?_⟩
        · rintro ⟨c, hc, rfl⟩
          rw [MatrixChainComplex.mem_cycles_ker_iff, ← bichromaticChainEquiv_boundaryMap,
            mem_cycleSubmodule_iff.mp hc, map_zero]
        · intro hz; refine ⟨(bichromaticChainEquiv d).symm z, ?_, LinearEquiv.apply_symm_apply _ _⟩
          rw [mem_cycleSubmodule_iff]; apply (bichromaticChainEquiv (d - 1)).injective
          rw [map_zero, bichromaticChainEquiv_boundaryMap, LinearEquiv.apply_symm_apply]
          exact (MatrixChainComplex.mem_cycles_ker_iff _ d z).mp hz))
    (by
      ext y; simp only [Submodule.mem_map, LinearEquiv.coe_coe]; refine ⟨?_, ?_⟩
      · rintro ⟨⟨c, hc⟩, hcb, rfl⟩
        rw [Submodule.mem_comap, Submodule.coe_subtype, mem_boundarySubmodule_iff] at hcb
        obtain ⟨a, rfl⟩ := hcb
        rw [Submodule.mem_comap, Submodule.coe_subtype,
          MatrixChainComplex.mem_boundaries_range_iff]
        exact ⟨bichromaticChainEquiv (d + 1) a, (bichromaticChainEquiv_boundaryNext d a).symm⟩
      · intro hy
        rw [Submodule.mem_comap, Submodule.coe_subtype,
          MatrixChainComplex.mem_boundaries_range_iff] at hy
        obtain ⟨w, hw⟩ := hy; let a := (bichromaticChainEquiv (d + 1)).symm w
        refine ⟨⟨boundaryNext bichromaticComplex ℤ d a,
          boundarySubmodule_le_cycleSubmodule bichromaticComplex ℤ d ⟨a, rfl⟩⟩, ⟨a, rfl⟩,
          Subtype.ext ?_⟩
        change bichromaticChainEquiv d (boundaryNext bichromaticComplex ℤ d a) = y.1
        rw [bichromaticChainEquiv_boundaryNext, LinearEquiv.apply_symm_apply, hw])

/-- Change-of-basis matrix $M^{\Delta, H}_0 \in \mathrm{GL}_5(\mathbb{Z})$ in degree $0$. -/
def bichromaticMDH0 : GL (Fin 5) ℤ where
  val := Matrix.of ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0],
    ![-1, -1, -1, 1, 0], ![0, 0, 0, 0, 1]]
  inv := Matrix.of ![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0],
    ![1, 1, 1, 1, 0], ![0, 0, 0, 0, 1]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> decide
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Change-of-basis matrix $M^{\Delta, H}_1 \in \mathrm{GL}_5(\mathbb{Z})$ in degree $1$. -/
def bichromaticMDH1 : GL (Fin 5) ℤ where
  val := Matrix.of ![![0, 0, 1, 0, 1], ![0, -1, -1, 0, -1], ![1, 0, 0, 0, 0],
    ![-1, 0, 0, 0, 1], ![1, 0, 0, -1, 0]]
  inv := Matrix.of ![![0, 0, 1, 0, 0], ![-1, -1, 0, 0, 0], ![1, 0, -1, -1, 0],
    ![0, 0, 1, 0, -1], ![0, 0, 1, 1, 0]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> decide
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Change-of-basis matrix $M^{\Delta, H}_2 = (1) \in \mathrm{GL}_1(\mathbb{Z})$ in degree $2$. -/
def bichromaticMDH2 : GL (Fin 1) ℤ := 1

/-- Reduced block-diagonal matrix $D_1 = [0_{5 \times 1} \mid \mathrm{diag}_{5 \times 4}(1,1,1)]$
in degree $1$. -/
def bichromaticD1 : Matrix (Fin 5) (Fin 5) ℤ :=
  zeroPadLeft (by decide : 1 ≤ 5) (Matrix.rectDiagonal 5 4 (fun _ : Fin 3 ↦ (1 : ℤ)))

/-- Reduced diagonal matrix $D_2 = [1, 0, 0, 0, 0]^T \in \mathbb{Z}^{5 \times 1}$ in degree $2$. -/
def bichromaticD2 : Matrix (Fin 5) (Fin 1) ℤ :=
  Matrix.rectDiagonal 5 1 (fun _ : Fin 1 ↦ (1 : ℤ))

/-- Explicit entries of `bichromaticD1`: `1` at `(0, 1)`, `(1, 2)`, `(2, 3)` and `0` elsewhere. -/
theorem bichromaticD1_eq :
    bichromaticD1 = Matrix.of ![![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Explicit entries of `bichromaticD2`: column `[1, 0, 0, 0, 0]ᵀ`. -/
theorem bichromaticD2_eq : bichromaticD2 = Matrix.of ![![1], ![0], ![0], ![0], ![0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Exact reduction identity $(M^{\Delta, H}_0)^{-1} M_1 M^{\Delta, H}_1 = D_1$ in degree $1$. -/
theorem bichromaticMDH0_inv_mul_M1_mul_MDH1 :
    (↑bichromaticMDH0⁻¹ : Matrix (Fin 5) (Fin 5) ℤ) * bichromaticM1 *
      (bichromaticMDH1 : Matrix (Fin 5) (Fin 5) ℤ) = bichromaticD1 := by
  rw [bichromaticD1_eq]; ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Exact reduction identity $(M^{\Delta, H}_1)^{-1} M_2 M^{\Delta, H}_2 = D_2$ in degree $2$. -/
theorem bichromaticMDH1_inv_mul_M2_mul_MDH2 :
    (↑bichromaticMDH1⁻¹ : Matrix (Fin 5) (Fin 5) ℤ) * bichromaticM2 *
      (bichromaticMDH2 : Matrix (Fin 1) (Fin 1) ℤ) = bichromaticD2 := by
  rw [bichromaticD2_eq]; ext i j; fin_cases i <;> fin_cases j <;> decide

private def colShiftGL5 : GL (Fin 5) ℤ where
  val := Matrix.of ![![0, 0, 0, 0, 1], ![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0]]
  inv := Matrix.of ![![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 1], ![1, 0, 0, 0, 0]]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> decide
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> decide

/-- The boundary matrix `bichromaticM1` has rank `3`. -/
@[simp] theorem rank_bichromaticM1 : bichromaticM1.rank = 3 := by
  have hshift : bichromaticD1 * (colShiftGL5 : Matrix (Fin 5) (Fin 5) ℤ) =
      Matrix.rectDiagonal 5 5 (fun _ : Fin 3 ↦ (1 : ℤ)) := by
    rw [bichromaticD1_eq]; ext i j; fin_cases i <;> fin_cases j <;> decide
  have hrk : (((↑bichromaticMDH0⁻¹ : Matrix (Fin 5) (Fin 5) ℤ) * bichromaticM1 *
      (bichromaticMDH1 : Matrix (Fin 5) (Fin 5) ℤ)) *
      (colShiftGL5 : Matrix (Fin 5) (Fin 5) ℤ)).rank = bichromaticM1.rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (gl_isUnit_det colShiftGL5),
      Matrix.rank_mul_eq_left_of_isUnit_det _ _ (gl_isUnit_det bichromaticMDH1),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (gl_isUnit_det bichromaticMDH0⁻¹)]
  rw [bichromaticMDH0_inv_mul_M1_mul_MDH1, hshift,
    rank_rectDiagonal (by decide) (by decide) (fun _ ↦ one_ne_zero)] at hrk
  exact hrk.symm

/-- The boundary matrix `bichromaticM2` has rank `1`. -/
@[simp] theorem rank_bichromaticM2 : bichromaticM2.rank = 1 := by
  have hrk : ((↑bichromaticMDH1⁻¹ : Matrix (Fin 5) (Fin 5) ℤ) * bichromaticM2 *
      (bichromaticMDH2 : Matrix (Fin 1) (Fin 1) ℤ)).rank = bichromaticM2.rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (gl_isUnit_det bichromaticMDH2),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ (gl_isUnit_det bichromaticMDH1⁻¹)]
  rw [bichromaticMDH1_inv_mul_M2_mul_MDH2, bichromaticD2,
    rank_rectDiagonal (by decide) (by decide) (fun _ ↦ one_ne_zero)] at hrk
  exact hrk.symm

@[simp] theorem rk_bichromaticMatrixComplex_zero : bichromaticMatrixComplex.rk 0 = 0 :=
  bichromaticMatrixComplex.rk_eq_zero_of_le_zero le_rfl
@[simp] theorem rk_bichromaticMatrixComplex_one : bichromaticMatrixComplex.rk 1 = 3 := by
  rw [MatrixChainComplex.rk_def]; exact rank_bichromaticM1
@[simp] theorem rk_bichromaticMatrixComplex_two : bichromaticMatrixComplex.rk 2 = 1 := by
  rw [MatrixChainComplex.rk_def]; exact rank_bichromaticM2

theorem rk_bichromaticMatrixComplex_of_other {d : ℤ} (h1 : d ≠ 1) (h2 : d ≠ 2) :
    bichromaticMatrixComplex.rk d = 0 := by
  by_cases hd0 : d ≤ 0
  · exact bichromaticMatrixComplex.rk_eq_zero_of_le_zero hd0
  · exact bichromaticMatrixComplex.rk_eq_zero_of_gt_topDim (by change 2 < d; omega)

/-- Degree-indexed change-of-basis matrices $M^{H, \Delta}_d = (M^{\Delta, H}_d)^{-1}$ of
`bichromaticReduction`. -/
def bichromaticMHD (d : ℤ) : GL (Fin (bichromaticMatrixComplex.dim d)) ℤ :=
  match d with
  | 0 => bichromaticMDH0⁻¹ | 1 => bichromaticMDH1⁻¹ | 2 => bichromaticMDH2⁻¹ | _ => 1

private lemma zeroPadLeft_rectDiagonal_ones_congr {m n p p' r r' : ℕ}
    (hpp : p' = p) (hrr : r' = r) (hp' : p' ≤ n) (hp : p ≤ n) :
    zeroPadLeft hp' (Matrix.rectDiagonal m (n - p') (fun _ : Fin r' ↦ (1 : ℤ))) =
      zeroPadLeft hp (Matrix.rectDiagonal m (n - p) (fun _ : Fin r ↦ (1 : ℤ))) := by
  subst hpp; subst hrr; rfl

/-- Explicit `ChainReductionData` for `bichromaticMatrixComplex` using the exact change-of-basis
matrices `bichromaticMDH0`, `bichromaticMDH1`, and `bichromaticMDH2`. -/
noncomputable def bichromaticReduction : ChainReductionData bichromaticMatrixComplex where
  M_HD := bichromaticMHD
  rk_succ_add_rk_le d := by
    by_cases h0 : d = 0
    · subst h0; simp [bichromaticMatrixComplex_dim]
    · by_cases h1 : d = 1
      · subst h1; simp [bichromaticMatrixComplex_dim]
      · by_cases h2 : d = 2
        · subst h2
          rw [rk_bichromaticMatrixComplex_of_other (by omega) (by omega),
            rk_bichromaticMatrixComplex_two]; decide
        · rw [rk_bichromaticMatrixComplex_of_other (by omega) (by omega),
            rk_bichromaticMatrixComplex_of_other h1 h2]; omega
  invFactors _ _ := 1
  invFactors_ne_zero _ _ := one_ne_zero
  invFactors_dvd _ _ _ _ := dvd_rfl
  reduced_eq d := by
    by_cases hd0 : d ≤ 0
    · have hdim : bichromaticMatrixComplex.dim (d - 1) = 0 := bichromaticDim_of_neg (by omega)
      ext i _; exact (finCongr hdim i).elim0
    · by_cases hd1 : d = 1
      · subst hd1
        have hrhs := zeroPadLeft_rectDiagonal_ones_congr (m := 5) (n := 5)
          rk_bichromaticMatrixComplex_two rk_bichromaticMatrixComplex_one
          (by rw [rk_bichromaticMatrixComplex_two]; decide) (by decide : 1 ≤ 5)
        exact bichromaticMDH0_inv_mul_M1_mul_MDH1.trans hrhs.symm
      · by_cases hd2 : d = 2
        · subst hd2
          have hr3 : bichromaticMatrixComplex.rk (2 + 1) = 0 :=
            rk_bichromaticMatrixComplex_of_other (by omega) (by omega)
          have hrhs := zeroPadLeft_rectDiagonal_ones_congr (m := 5) (n := 1)
            hr3 rk_bichromaticMatrixComplex_two (by rw [hr3]; exact Nat.zero_le _) (Nat.zero_le 1)
          have hpad0 : zeroPadLeft (Nat.zero_le 1) bichromaticD2 = bichromaticD2 := by
            ext i j; fin_cases i <;> fin_cases j <;> decide
          exact bichromaticMDH1_inv_mul_M2_mul_MDH2.trans (hpad0.symm.trans hrhs.symm)
        · have hdim : bichromaticMatrixComplex.dim d = 0 := bichromaticDim_of_gt_two (by omega)
          ext _ j; exact (finCongr hdim j).elim0

@[simp] lemma bichromaticReduction_M_DH_zero : bichromaticReduction.M_DH 0 = bichromaticMDH0 := rfl
@[simp] lemma bichromaticReduction_M_DH_one : bichromaticReduction.M_DH 1 = bichromaticMDH1 := rfl
@[simp] lemma bichromaticReduction_M_DH_two : bichromaticReduction.M_DH 2 = bichromaticMDH2 := rfl
@[simp] theorem bichromaticReduction_reducedBoundary_one :
    bichromaticReduction.reducedBoundary 1 = bichromaticD1 := bichromaticMDH0_inv_mul_M1_mul_MDH1
@[simp] theorem bichromaticReduction_reducedBoundary_two :
    bichromaticReduction.reducedBoundary 2 = bichromaticD2 := bichromaticMDH1_inv_mul_M2_mul_MDH2

/-- Every degree `d` of `bichromaticReduction` is torsion-free (`n_T(d) = 0`). -/
@[simp] theorem bichromaticReduction_nT_eq_zero (d : ℤ) : bichromaticReduction.nT d = 0 := by
  rcases Nat.eq_zero_or_pos (bichromaticReduction.nT d) with h0 | hpos
  · exact h0
  · exact (bichromaticReduction.torsionFactors_not_isUnit d ⟨0, hpos⟩ isUnit_one).elim

theorem bichromaticReduction_nU_zero : bichromaticReduction.nU 0 = 3 := by
  have h := bichromaticReduction.nU_add_nT 0
  rw [bichromaticReduction_nT_eq_zero, add_zero, show (0 : ℤ) + 1 = 1 from rfl,
    rk_bichromaticMatrixComplex_one] at h; exact h
theorem bichromaticReduction_nT_zero : bichromaticReduction.nT 0 = 0 :=
  bichromaticReduction_nT_eq_zero 0
theorem bichromaticReduction_nR_zero : bichromaticReduction.nR 0 = 0 := by
  rw [bichromaticReduction.nR_def, rk_bichromaticMatrixComplex_zero]
theorem bichromaticReduction_nF_zero : bichromaticReduction.nF 0 = 2 := by
  rw [bichromaticReduction.nF_def, show (0 : ℤ) + 1 = 1 from rfl,
    rk_bichromaticMatrixComplex_one, rk_bichromaticMatrixComplex_zero]; rfl
theorem bichromaticReduction_nU_one : bichromaticReduction.nU 1 = 1 := by
  have h := bichromaticReduction.nU_add_nT 1
  rw [bichromaticReduction_nT_eq_zero, add_zero, show (1 : ℤ) + 1 = 2 from rfl,
    rk_bichromaticMatrixComplex_two] at h; exact h
theorem bichromaticReduction_nT_one : bichromaticReduction.nT 1 = 0 :=
  bichromaticReduction_nT_eq_zero 1
theorem bichromaticReduction_nR_one : bichromaticReduction.nR 1 = 3 := by
  rw [bichromaticReduction.nR_def, rk_bichromaticMatrixComplex_one]
theorem bichromaticReduction_nF_one : bichromaticReduction.nF 1 = 1 := by
  rw [bichromaticReduction.nF_def, show (1 : ℤ) + 1 = 2 from rfl,
    rk_bichromaticMatrixComplex_two, rk_bichromaticMatrixComplex_one]; rfl

/-- Explicit $U_0 \in \mathbb{Z}^{5 \times 3}$ block of $M^{\Delta, H}_0$. -/
def bichromaticU0 : Matrix (Fin 5) (Fin 3) ℤ :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![-1, -1, -1], ![0, 0, 0]]
/-- Explicit $F_0 \in \mathbb{Z}^{5 \times 2}$ block of $M^{\Delta, H}_0$. -/
def bichromaticF0 : Matrix (Fin 5) (Fin 2) ℤ :=
  Matrix.of ![![0, 0], ![0, 0], ![0, 0], ![1, 0], ![0, 1]]
/-- Explicit $U_1 \in \mathbb{Z}^{5 \times 1}$ block of $M^{\Delta, H}_1$. -/
def bichromaticU1 : Matrix (Fin 5) (Fin 1) ℤ := Matrix.of ![![0], ![0], ![1], ![-1], ![1]]
/-- Explicit $R_1 \in \mathbb{Z}^{5 \times 3}$ block of $M^{\Delta, H}_1$. -/
def bichromaticR1 : Matrix (Fin 5) (Fin 3) ℤ :=
  Matrix.of ![![0, 1, 0], ![-1, -1, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, -1]]
/-- Explicit $F_1 \in \mathbb{Z}^{5 \times 1}$ block of $M^{\Delta, H}_1$. -/
def bichromaticF1 : Matrix (Fin 5) (Fin 1) ℤ := Matrix.of ![![1], ![-1], ![0], ![1], ![0]]

/-- Row `0` of `bichromaticU1 *ᵥ v` vanishes identically for every `v : Fin 1 → ℤ`. -/
@[simp] theorem bichromaticU1_mulVec_zero_row (v : Fin 1 → ℤ) :
    (bichromaticU1 *ᵥ v) 0 = 0 := by
  simp [Matrix.mulVec, dotProduct, bichromaticU1]

/-- Explicit coordinate formula for `bichromaticU0 *ᵥ υ + bichromaticF0 *ᵥ ![φ₁, φ₂]`. -/
theorem bichromaticU0_mulVec_add_bichromaticF0_mulVec (υ : Fin 3 → ℤ) (φ₁ φ₂ : ℤ) (i : Fin 5) :
    (bichromaticU0 *ᵥ υ + bichromaticF0 *ᵥ ![φ₁, φ₂]) i =
      ![υ 0, υ 1, υ 2, -υ 0 - υ 1 - υ 2 + φ₁, φ₂] i := by
  rw [Pi.add_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_three,
    Fin.sum_univ_two]
  fin_cases i
  · simp [bichromaticU0, bichromaticF0]
  · simp [bichromaticU0, bichromaticF0]
  · simp [bichromaticU0, bichromaticF0]
  · simp [bichromaticU0, bichromaticF0]; omega
  · simp [bichromaticU0, bichromaticF0]

private lemma colSlice_reindex_eq {m off off' k k' : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)
    (hoff : off = off') (hk : k = k') (hb : ∀ j : Fin k, off + (j : ℕ) < m)
    (hb' : ∀ j : Fin k', off' + (j : ℕ) < m) :
    (Matrix.of fun (i : Fin m) (j : Fin k) ↦ M i ⟨off + j, hb j⟩).reindex
      (Equiv.refl (Fin m)) (finCongr hk) =
      Matrix.of fun (i : Fin m) (j : Fin k') ↦ M i ⟨off' + j, hb' j⟩ := by
  subst hoff; subst hk; ext i j; rfl

/-- `bichromaticReduction.UBlock 0` matches `bichromaticU0` along `nU 0 = 3`. -/
theorem bichromaticReduction_UBlock_zero :
    (bichromaticReduction.UBlock 0).reindex (Equiv.refl (Fin 5))
      (finCongr bichromaticReduction_nU_zero) = bichromaticU0 := by
  ext i j; change (bichromaticMDH0 : Matrix (Fin 5) (Fin 5) ℤ) i ⟨j, by omega⟩ = bichromaticU0 i j
  fin_cases i <;> fin_cases j <;> decide

/-- `bichromaticReduction.FBlock 0` matches `bichromaticF0` along `nF 0 = 2`. -/
theorem bichromaticReduction_FBlock_zero :
    (bichromaticReduction.FBlock 0).reindex (Equiv.refl (Fin 5))
      (finCongr bichromaticReduction_nF_zero) = bichromaticF0 := by
  have hoff : bichromaticReduction.nU 0 + bichromaticReduction.nT 0 +
      bichromaticReduction.nR 0 = 3 := by
    rw [bichromaticReduction_nU_zero, bichromaticReduction_nT_zero, bichromaticReduction_nR_zero]
  exact (colSlice_reindex_eq (bichromaticMDH0 : Matrix (Fin 5) (Fin 5) ℤ)
    hoff bichromaticReduction_nF_zero
    (fun j ↦ by have h := bichromaticReduction.nU_add_nT_add_nR_add_nF 0; change _ = 5 at h; omega)
    (fun j ↦ by omega)).trans (by ext i j; fin_cases i <;> fin_cases j <;> decide)

/-- `bichromaticReduction.UBlock 1` matches `bichromaticU1` along `nU 1 = 1`. -/
theorem bichromaticReduction_UBlock_one :
    (bichromaticReduction.UBlock 1).reindex (Equiv.refl (Fin 5))
      (finCongr bichromaticReduction_nU_one) = bichromaticU1 := by
  ext i j; change (bichromaticMDH1 : Matrix (Fin 5) (Fin 5) ℤ) i ⟨j, by omega⟩ = bichromaticU1 i j
  fin_cases i <;> fin_cases j <;> decide

/-- `bichromaticReduction.RBlock 1` matches `bichromaticR1` along `nR 1 = 3`. -/
theorem bichromaticReduction_RBlock_one :
    (bichromaticReduction.RBlock 1).reindex (Equiv.refl (Fin 5))
      (finCongr bichromaticReduction_nR_one) = bichromaticR1 := by
  have hoff : bichromaticReduction.nU 1 + bichromaticReduction.nT 1 = 1 := by
    rw [bichromaticReduction_nU_one, bichromaticReduction_nT_one]
  exact (colSlice_reindex_eq (bichromaticMDH1 : Matrix (Fin 5) (Fin 5) ℤ)
    hoff bichromaticReduction_nR_one
    (fun j ↦ by have h := bichromaticReduction.nU_add_nT_add_nR_add_nF 1; change _ = 5 at h; omega)
    (fun j ↦ by omega)).trans (by ext i j; fin_cases i <;> fin_cases j <;> decide)

/-- `bichromaticReduction.FBlock 1` matches `bichromaticF1` along `nF 1 = 1`. -/
theorem bichromaticReduction_FBlock_one :
    (bichromaticReduction.FBlock 1).reindex (Equiv.refl (Fin 5))
      (finCongr bichromaticReduction_nF_one) = bichromaticF1 := by
  have hoff : bichromaticReduction.nU 1 + bichromaticReduction.nT 1 +
      bichromaticReduction.nR 1 = 4 := by
    rw [bichromaticReduction_nU_one, bichromaticReduction_nT_one, bichromaticReduction_nR_one]
  exact (colSlice_reindex_eq (bichromaticMDH1 : Matrix (Fin 5) (Fin 5) ℤ)
    hoff bichromaticReduction_nF_one
    (fun j ↦ by have h := bichromaticReduction.nU_add_nT_add_nR_add_nF 1; change _ = 5 at h; omega)
    (fun j ↦ by omega)).trans (by ext i j; fin_cases i <;> fin_cases j <;> decide)

/-- Explicit `ℤ`-linear isomorphism `bichromaticMatrixComplex.homology 0 ≃ₗ[ℤ] (Fin 2 → ℤ)` induced
by `bichromaticReduction`. -/
noncomputable def bichromaticHomology0EquivFun :
    bichromaticMatrixComplex.homology 0 ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  (bichromaticReduction.homologyEquiv 0).trans
    ((LinearEquiv.ofBijective (LinearMap.snd ℤ _ _)
      ⟨fun _ _ h ↦ Prod.ext (funext fun i ↦ (finCongr bichromaticReduction_nT_zero i).elim0) h,
       fun φ ↦ ⟨(fun i ↦ (finCongr bichromaticReduction_nT_zero i).elim0, φ), rfl⟩⟩).trans
      (LinearEquiv.funCongrLeft ℤ ℤ (finCongr bichromaticReduction_nF_zero).symm))

/-- Explicit `ℤ`-linear isomorphism `bichromaticMatrixComplex.homology 0 ≃ₗ[ℤ] ℤ × ℤ`. -/
noncomputable def bichromaticHomology0EquivProd :
    bichromaticMatrixComplex.homology 0 ≃ₗ[ℤ] ℤ × ℤ :=
  bichromaticHomology0EquivFun.trans
    { toFun := fun φ ↦ (φ 0, φ 1), invFun := fun p ↦ ![p.1, p.2]
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun φ ↦ by ext i; fin_cases i <;> rfl, right_inv := fun _ ↦ rfl }

/-- Explicit `ℤ`-linear isomorphism `bichromaticMatrixComplex.homology 1 ≃ₗ[ℤ] (Fin 1 → ℤ)` induced
by `bichromaticReduction`. -/
noncomputable def bichromaticHomology1EquivFun :
    bichromaticMatrixComplex.homology 1 ≃ₗ[ℤ] (Fin 1 → ℤ) :=
  (bichromaticReduction.homologyEquiv 1).trans
    ((LinearEquiv.ofBijective (LinearMap.snd ℤ _ _)
      ⟨fun _ _ h ↦ Prod.ext (funext fun i ↦ (finCongr bichromaticReduction_nT_one i).elim0) h,
       fun φ ↦ ⟨(fun i ↦ (finCongr bichromaticReduction_nT_one i).elim0, φ), rfl⟩⟩).trans
      (LinearEquiv.funCongrLeft ℤ ℤ (finCongr bichromaticReduction_nF_one).symm))

/-- Explicit `ℤ`-linear isomorphism `bichromaticMatrixComplex.homology 1 ≃ₗ[ℤ] ℤ`. -/
noncomputable def bichromaticHomology1EquivInt :
    bichromaticMatrixComplex.homology 1 ≃ₗ[ℤ] ℤ :=
  bichromaticHomology1EquivFun.trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ)

/-- Crisp simplicial $0$-homology isomorphism
`HomologyModule bichromaticComplex ℤ 0 ≃ₗ[ℤ] ℤ × ℤ`. -/
noncomputable def bichromaticSimplicialHomology0EquivProd :
    HomologyModule bichromaticComplex ℤ 0 ≃ₗ[ℤ] ℤ × ℤ :=
  (bichromaticSimplicialHomologyEquiv 0).trans bichromaticHomology0EquivProd

/-- Crisp simplicial $1$-homology isomorphism
`HomologyModule bichromaticComplex ℤ 1 ≃ₗ[ℤ] ℤ`. -/
noncomputable def bichromaticSimplicialHomology1EquivInt :
    HomologyModule bichromaticComplex ℤ 1 ≃ₗ[ℤ] ℤ :=
  (bichromaticSimplicialHomologyEquiv 1).trans bichromaticHomology1EquivInt

/-- The crisp $0$-th Betti number of `bichromaticMatrixComplex` equals `2`. -/
@[simp] theorem pidBettiNumber_bichromaticHomology0 :
    pidBettiNumber ℤ (bichromaticMatrixComplex.homology 0) = 2 := by
  rw [bichromaticReduction.pidBettiNumber_homology 0, bichromaticReduction_nF_zero]

/-- The crisp $1$-st Betti number of `bichromaticMatrixComplex` equals `1`. -/
@[simp] theorem pidBettiNumber_bichromaticHomology1 :
    pidBettiNumber ℤ (bichromaticMatrixComplex.homology 1) = 1 := by
  rw [bichromaticReduction.pidBettiNumber_homology 1, bichromaticReduction_nF_one]

end MatrixReductionAndHomology

/-! ### Trace Obstruction to Single-Basis Boundary Conjugation -/

section TraceCounterexample

/-- The square boundary matrix `bichromaticM1` has trace `1` (`-1 + 0 + 1 + 1 + 0 = 1`). -/
@[simp] theorem trace_bichromaticM1 : Matrix.trace bichromaticM1 = 1 := by decide

/-- Whenever `1 ≤ p` (`hp : p ≤ n`), the square matrix
`zeroPadLeft hp (Matrix.rectDiagonal n (n - p) d)` has every diagonal entry equal to `0` and hence
has trace `0`. -/
@[simp] theorem trace_zeroPadLeft_rectDiagonal_eq_zero {R : Type*} [AddCommMonoid R]
    {n p r : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ n) (d : Fin r → R) :
    Matrix.trace (zeroPadLeft hp (Matrix.rectDiagonal n (n - p) d)) = 0 := by
  change ∑ i : Fin n, zeroPadLeft hp (Matrix.rectDiagonal n (n - p) d) i i = 0
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : (i : ℕ) < p
  · exact zeroPadLeft_apply_lt hp _ i hi
  · rw [zeroPadLeft_apply_ge hp _ i (Nat.le_of_not_lt hi)]
    exact Matrix.rectDiagonal_apply_ne n (n - p) d (by dsimp; omega)

/-- The reduced degree-1 boundary matrix `bichromaticReduction.reducedBoundary 1` has trace `0`. -/
theorem trace_bichromaticReduction_reducedBoundary_one :
    Matrix.trace (bichromaticReduction.reducedBoundary 1) = 0 := by
  have h1 : Matrix.trace bichromaticD1 = 0 :=
    trace_zeroPadLeft_rectDiagonal_eq_zero (n := 5) (p := 1) (by decide) (by decide) _
  exact (congrArg Matrix.trace bichromaticReduction_reducedBoundary_one).trans h1

/-- Counterexample to single-basis boundary conjugation: for every invertible matrix
`P : GL (Fin 5) ℤ`, rank parameter `r : ℕ`, and sequence `d : Fin r → ℤ`, the conjugate
`P * bichromaticM1 * P⁻¹` never equals `[0_{5 × 1} | Matrix.rectDiagonal 5 4 d]` because their
traces are `1` and `0` respectively. -/
theorem not_exists_conj_eq_zeroPadLeft_bichromaticM1 (P : GL (Fin 5) ℤ) (r : ℕ) (d : Fin r → ℤ) :
    (P : Matrix (Fin 5) (Fin 5) ℤ) * bichromaticM1 * (↑P⁻¹ : Matrix (Fin 5) (Fin 5) ℤ) ≠
      zeroPadLeft (by decide : 1 ≤ 5) (Matrix.rectDiagonal 5 4 d) := by
  intro heq
  have htr := congrArg Matrix.trace heq
  rw [Matrix.trace_units_conj, trace_bichromaticM1] at htr
  have hzero : Matrix.trace (zeroPadLeft (by decide : 1 ≤ 5) (Matrix.rectDiagonal 5 4 d)) = 0 :=
    trace_zeroPadLeft_rectDiagonal_eq_zero (n := 5) (p := 1) (by decide) (by decide) d
  exact one_ne_zero (htr.trans hzero)

/-- Using the same degree-1 basis matrix `M_HD 1` and its inverse `M_DH 1` on both sides of
`bichromaticM1` does not produce `bichromaticReduction.reducedBoundary 1`. -/
theorem bichromaticReduction_M_HD_one_conj_ne_reducedBoundary :
    Units.val (α := Matrix (Fin 5) (Fin 5) ℤ) (bichromaticReduction.M_HD 1) * bichromaticM1 *
        Units.val (α := Matrix (Fin 5) (Fin 5) ℤ) (bichromaticReduction.M_DH 1) ≠
      bichromaticReduction.reducedBoundary 1 := by
  intro heq
  exact not_exists_conj_eq_zeroPadLeft_bichromaticM1 (bichromaticReduction.M_HD 1) 3 _
    (heq.trans bichromaticReduction_reducedBoundary_one)

end TraceCounterexample

end Papers.arxiv_2604_08166
