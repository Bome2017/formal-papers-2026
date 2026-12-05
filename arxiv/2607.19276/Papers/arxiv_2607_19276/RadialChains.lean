module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hehui Wu, Ningyuan Yang, "A Chain-Level
   Borsuk--Ulam Obstruction Proof of Norine's Antipodal-Coloring Conjecture", arXiv:2607.19276v1
   (arXiv:2607.19276, https://arxiv.org/abs/2607.19276). Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19276.RadialCones

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Geometry.Convex.Cone.Face.Simplicial

/-!
# Degenerate Radial Cancellation and Simplicial Boundary Identities

This module formalizes the second part of Section 5.3 of `arXiv:2607.19276v1` under standard Lean
axioms: generic fiber counting on degenerate affine simplices, mod-2 boundary cancellation for
linearly dependent radial simplices, and the simplicial boundary and antipodal identities for
radial chains:

1. **Generic fibers of degenerate affine simplices** (`simplexBaryMap`, `simplexFacetHull`,
   `degenerateSkeletonImage`, `generic_degenerate_fiber`): Carathéodory containment of
   low-dimensional facets in the `(j - 2)`-skeleton image and parity-2 incidence of generic points
   in `(j - 1)`-dimensional facet images.
2. **Cancellation for degenerate radial boundaries** (`sum_radialChain_succAbove_eq_zero`): for a
   linearly dependent family `v : Fin (j + 2) → E` of nonzero vectors with
   `0 ∉ convexHull ℝ (Set.range v)`, the sum of the codimension-one radial chains vanishes in
   `Convex.SphericalPolyChain E j`.
3. **Simplicial boundary and antipodal identities** (`polyBoundary_radialChain`,
   `polyAntipodalMap_radialChain`): exact formulas for `Convex.polyBoundary` and
   `Convex.polyAntipodalMap` on radial chains.
4. **Non-vacuity and sharpness witnesses** on `EuclideanSpace.zeroSumHyperplane 3`: an explicit
   independent root pair with nonzero radial chain and nonzero boundary, an explicit dependent root
   triple whose three radial faces are individually nonzero yet sum to zero, and a vanishing
   witness where `0` lies in the convex hull.

## Main declarations

* `Papers.arxiv_2607_19276.simplexBaryMap`, `Papers.arxiv_2607_19276.simplexFacetHull`,
  `Papers.arxiv_2607_19276.degenerateSkeletonImage`,
  `simplexFacetHull_subset_degenerateSkeletonImage_of_affineDim_add_two_le`,
  `Papers.arxiv_2607_19276.generic_degenerate_fiber`
* `Papers.arxiv_2607_19276.sum_radialChain_succAbove_eq_zero`,
  `Papers.arxiv_2607_19276.polyBoundary_radialChain`,
  `Papers.arxiv_2607_19276.polyAntipodalMap_radialChain`
* `Papers.arxiv_2607_19276.witnessRootPair`,
  `Papers.arxiv_2607_19276.witnessDependentRootTriple`,
  `Papers.arxiv_2607_19276.sum_radialChain_witnessDependentRootTriple_succAbove_eq_zero`

## Source correspondence

* `hypercube_coloring_topological.tex` (`arXiv:2607.19276v1`),
  Section 5.3:
  * :
    `simplexFacetHull_subset_degenerateSkeletonImage_of_affineDim_add_two_le`.
  * :
    `Papers.arxiv_2607_19276.generic_degenerate_fiber`.
  * :
    `Papers.arxiv_2607_19276.sum_radialChain_succAbove_eq_zero`.
  * , ,
    : `Papers.arxiv_2607_19276.polyBoundary_radialChain`,
    `Papers.arxiv_2607_19276.polyAntipodalMap_radialChain`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_19276

open Set Filter Topology Convex
open scoped Pointwise RealInnerProductSpace

/-! ### 1. Generic Degenerate Simplex Fibers -/

section GenericDegenerateFiber

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Barycentric linear map `t ↦ ∑ i, t i • w i` from `Fin (j + 1) → ℝ` to `E`. -/
def simplexBaryMap {j : ℕ} (w : Fin (j + 1) → E) (t : Fin (j + 1) → ℝ) : E :=
  ∑ i, t i • w i

/-- Definitional unfolding of `simplexBaryMap`. -/
theorem simplexBaryMap_def {j : ℕ} (w : Fin (j + 1) → E) (t : Fin (j + 1) → ℝ) :
    simplexBaryMap w t = ∑ i, t i • w i := rfl

private lemma convex_simplexWeights {j : ℕ} (P : (Fin (j + 1) → ℝ) → Prop)
    (hP : ∀ {t₁ t₂ : Fin (j + 1) → ℝ} {a b : ℝ},
      0 ≤ a → 0 ≤ b → a + b = 1 → P t₁ → P t₂ → P (a • t₁ + b • t₂)) :
    Convex ℝ {t : Fin (j + 1) → ℝ | (∀ k, 0 ≤ t k) ∧ (∑ k, t k = 1) ∧ P t} := by
  rintro t₁ ⟨ht₁0, ht₁1, hP₁⟩ t₂ ⟨ht₂0, ht₂1, hP₂⟩ a b ha hb hab
  refine ⟨fun k ↦ add_nonneg (mul_nonneg ha (ht₁0 k)) (mul_nonneg hb (ht₂0 k)), ?_,
    hP ha hb hab hP₁ hP₂⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    ht₁1, ht₂1, mul_one, hab]

private def simplexBaryLinearMap {j : ℕ} (w : Fin (j + 1) → E) :
    (Fin (j + 1) → ℝ) →ₗ[ℝ] E where
  toFun := simplexBaryMap w
  map_add' t₁ t₂ := by
    simp only [simplexBaryMap_def, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c t := by
    simp only [simplexBaryMap_def, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
      RingHom.id_apply]

/-- The convex hull `convexHull ℝ (Set.range w)` is the image of the standard simplex under
`simplexBaryMap w`. -/
theorem convexHull_range_eq_image_simplexBaryMap {j : ℕ} (w : Fin (j + 1) → E) :
    convexHull ℝ (Set.range w) =
      simplexBaryMap w '' {t : Fin (j + 1) → ℝ | (∀ k, 0 ≤ t k) ∧ ∑ k, t k = 1} := by
  have hconv : Convex ℝ (simplexBaryMap w ''
      {t : Fin (j + 1) → ℝ | (∀ k, 0 ≤ t k) ∧ ∑ k, t k = 1}) := by
    have hset : {t : Fin (j + 1) → ℝ | (∀ k, 0 ≤ t k) ∧ ∑ k, t k = 1} =
        {t : Fin (j + 1) → ℝ | (∀ k, 0 ≤ t k) ∧ (∑ k, t k = 1) ∧ True} := by ext t; simp
    rw [hset]
    exact (convex_simplexWeights (fun _ ↦ True) fun _ _ _ _ _ ↦ trivial).linear_image
      (simplexBaryLinearMap w)
  refine Subset.antisymm (convexHull_min ?_ hconv) ?_
  · rintro _ ⟨k, rfl⟩
    refine ⟨Pi.single k (1 : ℝ), ⟨fun m ↦ ?_, by simp⟩, by simp [simplexBaryMap_def]⟩
    by_cases hmk : m = k <;> simp [hmk]
  · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact mem_convexHull_of_exists_fintype t w ht0 ht1 (fun i ↦ Set.mem_range_self i) rfl

/-- The `i`-th facet hull `F_i = conv{w_0, …, \widehat{w_i}, …, w_j}`. -/
def simplexFacetHull {j : ℕ} (w : Fin (j + 1) → E) (i : Fin (j + 1)) : Set E :=
  convexHull ℝ (w '' ({i}ᶜ : Set (Fin (j + 1))))

/-- Definitional unfolding of `simplexFacetHull`. -/
theorem simplexFacetHull_def {j : ℕ} (w : Fin (j + 1) → E) (i : Fin (j + 1)) :
    simplexFacetHull w i = convexHull ℝ (w '' ({i}ᶜ : Set (Fin (j + 1)))) := rfl

/-- For `w : Fin (j + 2) → E`, `simplexFacetHull w i` equals
`convexHull ℝ (Set.range (w ∘ i.succAbove))`. -/
theorem simplexFacetHull_eq_convexHull_range_succAbove {j : ℕ} (w : Fin (j + 2) → E)
    (i : Fin (j + 2)) :
    simplexFacetHull w i = convexHull ℝ (Set.range (w ∘ i.succAbove)) := by
  rw [simplexFacetHull_def, Set.range_comp, Fin.range_succAbove]

/-- Every facet hull `simplexFacetHull w i` is contained in `convexHull ℝ (Set.range w)`. -/
theorem simplexFacetHull_subset_convexHull {j : ℕ} (w : Fin (j + 1) → E) (i : Fin (j + 1)) :
    simplexFacetHull w i ⊆ convexHull ℝ (Set.range w) := by
  rw [simplexFacetHull_def]; exact convexHull_mono (Set.image_subset_range _ _)

/-- Barycentric description of `simplexFacetHull w i`: points `simplexBaryMap w t` with
`t ≥ 0`, `∑ t = 1`, and `t i = 0`. -/
theorem simplexFacetHull_eq_image_simplexBaryMap {j : ℕ} (w : Fin (j + 1) → E)
    (i : Fin (j + 1)) :
    simplexFacetHull w i =
      simplexBaryMap w '' {t : Fin (j + 1) → ℝ | (∀ k, 0 ≤ t k) ∧ (∑ k, t k = 1) ∧ t i = 0} := by
  have hconv : Convex ℝ (simplexBaryMap w ''
      {t : Fin (j + 1) → ℝ | (∀ k, 0 ≤ t k) ∧ (∑ k, t k = 1) ∧ t i = 0}) :=
    (convex_simplexWeights (fun t ↦ t i = 0) fun _ _ _ h₁ h₂ ↦ by
      simp [Pi.add_apply, Pi.smul_apply, h₁, h₂]).linear_image (simplexBaryLinearMap w)
  rw [simplexFacetHull_def]
  refine Subset.antisymm (convexHull_min ?_ hconv) ?_
  · rintro _ ⟨k, hk, rfl⟩
    refine ⟨Pi.single k (1 : ℝ), ⟨fun m ↦ ?_, by simp, ?_⟩, by simp [simplexBaryMap_def]⟩
    · by_cases hmk : m = k <;> simp [hmk]
    · have hik : i ≠ k := fun h ↦ hk (Set.mem_singleton_iff.mpr h.symm)
      simp [hik]
  · rintro _ ⟨t, ⟨ht0, ht1, hti⟩, rfl⟩
    have hsupp : ∑ k ∈ Finset.univ.erase i, t k = 1 := by
      rw [← ht1, ← Finset.add_sum_erase Finset.univ t (Finset.mem_univ i), hti, zero_add]
    rw [show simplexBaryMap w t = ∑ k ∈ Finset.univ.erase i, t k • w k by
      rw [simplexBaryMap_def,
        ← Finset.add_sum_erase Finset.univ (fun k ↦ t k • w k) (Finset.mem_univ i),
        hti, zero_smul, zero_add]]
    exact (convex_convexHull ℝ (w '' ({i}ᶜ : Set (Fin (j + 1))))).sum_mem
      (fun k _ ↦ ht0 k) hsupp fun k hk ↦ subset_convexHull ℝ _ ⟨k, (Finset.mem_erase.mp hk).1, rfl⟩

/-- The image `E = f((Δʲ)^{(j-2)})` of the `(j - 2)`-skeleton of the standard `j`-simplex,
defined as the union of convex hulls of at most `j - 1` vertices (empty when `j = 1`). -/
def degenerateSkeletonImage {j : ℕ} (w : Fin (j + 1) → E) : Set E :=
  ⋃ (S : Finset (Fin (j + 1))) (_ : S.card ≤ j - 1), convexHull ℝ (w '' (S : Set (Fin (j + 1))))

/-- Definitional unfolding of `degenerateSkeletonImage`. -/
theorem degenerateSkeletonImage_def {j : ℕ} (w : Fin (j + 1) → E) :
    degenerateSkeletonImage w =
      ⋃ (S : Finset (Fin (j + 1))) (_ : S.card ≤ j - 1),
        convexHull ℝ (w '' (S : Set (Fin (j + 1)))) := rfl

/-- Membership characterization for `degenerateSkeletonImage`. -/
theorem mem_degenerateSkeletonImage_iff {j : ℕ} {w : Fin (j + 1) → E} {y : E} :
    y ∈ degenerateSkeletonImage w ↔
      ∃ S : Finset (Fin (j + 1)), S.card ≤ j - 1 ∧
        y ∈ convexHull ℝ (w '' (S : Set (Fin (j + 1)))) := by
  rw [degenerateSkeletonImage_def, Set.mem_iUnion₂]; simp only [exists_prop]

/-- For `j = 1`, `degenerateSkeletonImage w` is empty. -/
@[simp]
theorem degenerateSkeletonImage_one (w : Fin 2 → E) : degenerateSkeletonImage w = ∅ := by
  ext y; rw [mem_degenerateSkeletonImage_iff]
  simp only [Nat.sub_self, Nat.le_zero, Finset.card_eq_zero, Set.mem_empty_iff_false, iff_false,
    not_exists, not_and]
  rintro S rfl; simp

/-- Taking `convexHull ℝ` leaves `affineDim` invariant. -/
theorem affineDim_convexHull (s : Set E) : affineDim (convexHull ℝ s) = affineDim s := by
  rw [affineDim_def, affineDim_def, ← direction_affineSpan, affineSpan_convexHull,
    direction_affineSpan]

private lemma finite_vectorSpan_of_finite {s : Set E} (hs : s.Finite) :
    Module.Finite ℝ (vectorSpan ℝ s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · rw [vectorSpan_empty]; infer_instance
  · refine (Submodule.fg_iff_finiteDimensional _).mp ⟨(hs.image fun x ↦ x - x₀).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset]
    refine le_antisymm (Submodule.span_le.mpr fun _ ⟨_, hx, h⟩ ↦ h ▸ vsub_mem_vectorSpan ℝ hx hx₀)
      (by rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
          change a - b ∈ Submodule.span ℝ ((fun x ↦ x - x₀) '' s)
          rw [show a - b = (a - x₀) - (b - x₀) by abel]
          exact Submodule.sub_mem _ (Submodule.subset_span ⟨a, ha, rfl⟩)
            (Submodule.subset_span ⟨b, hb, rfl⟩))

/-- Carathéodory facet containment: for `1 ≤ j`, if a facet hull `simplexFacetHull w i` satisfies
`affineDim (simplexFacetHull w i) + 2 ≤ j` (avoiding natural-number truncation at `j = 1`), then
`simplexFacetHull w i ⊆ degenerateSkeletonImage w`. -/
theorem simplexFacetHull_subset_degenerateSkeletonImage_of_affineDim_add_two_le
    {j : ℕ} (hj : 1 ≤ j) {w : Fin (j + 1) → E} {i : Fin (j + 1)}
    (hdim : affineDim (simplexFacetHull w i) + 2 ≤ j) :
    simplexFacetHull w i ⊆ degenerateSkeletonImage w := by
  classical
  have hj_use := hj
  intro y hy; rw [simplexFacetHull_def] at hy
  obtain ⟨ι, hιfin, z, c, hzsub, hzind, hc0, hc1, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hy
  have hιne : Nonempty ι := by
    by_contra h; rw [not_nonempty_iff] at h; simp [Finset.sum_eq_zero] at hc1
  choose idx _ hidx_eq using fun k : ι ↦ hzsub (Set.mem_range_self k)
  let S : Finset (Fin (j + 1)) := Finset.univ.image idx
  have hfin_facet : Module.Finite ℝ (vectorSpan ℝ (simplexFacetHull w i)) := by
    have hfin_gen : Module.Finite ℝ (vectorSpan ℝ (w '' ({i}ᶜ : Set (Fin (j + 1))))) :=
      finite_vectorSpan_of_finite ((Set.toFinite _).image w)
    have hvec : vectorSpan ℝ (simplexFacetHull w i) =
        vectorSpan ℝ (w '' ({i}ᶜ : Set (Fin (j + 1)))) := by
      rw [simplexFacetHull_def, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
    rwa [hvec]
  have hcard_le : S.card ≤ j - 1 := by
    have hpos : 0 < Fintype.card ι := Fintype.card_pos
    have hcard_z : Fintype.card ι = Module.finrank ℝ (vectorSpan ℝ (Set.range z)) + 1 := by
      have h := hzind.finrank_vectorSpan (Nat.sub_add_cancel hpos).symm; omega
    have hfin_mono : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤
        affineDim (simplexFacetHull w i) := by
      rw [affineDim_def]
      exact Submodule.finrank_mono (vectorSpan_mono ℝ (hzsub.trans (subset_convexHull ℝ _)))
    have hS_le : S.card ≤ Fintype.card ι := Finset.card_image_le.trans_eq Finset.card_univ
    have hS_dim : S.card ≤ affineDim (simplexFacetHull w i) + 1 :=
      hS_le.trans (by rw [hcard_z]; exact Nat.add_le_add_right hfin_mono 1)
    omega
  rw [mem_degenerateSkeletonImage_iff]
  refine ⟨S, hcard_le, ?_⟩
  rw [show ∑ k : ι, c k • z k = ∑ k : ι, c k • w (idx k) from
    Finset.sum_congr rfl fun k _ ↦ by rw [hidx_eq k]]
  exact (convex_convexHull ℝ (w '' (S : Set (Fin (j + 1))))).sum_mem (fun k _ ↦ (hc0 k).le) hc1
    fun k _ ↦ subset_convexHull ℝ _ ⟨idx k, Finset.mem_image_of_mem idx (Finset.mem_univ k), rfl⟩

private lemma exists_degenerate_fiber_dir {j : ℕ} (hj : 1 ≤ j) {w : Fin (j + 1) → E}
    (hdim : affineDim (convexHull ℝ (Set.range w)) = j - 1) :
    ∃ ξ : Fin (j + 1) → ℝ, ξ ≠ 0 ∧ (∑ i, ξ i = 0) ∧ simplexBaryMap w ξ = 0 ∧
      ∀ η : Fin (j + 1) → ℝ, (∑ i, η i = 0) → simplexBaryMap w η = 0 →
        ∃ s : ℝ, η = s • ξ := by
  let sumLin : (Fin (j + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun t ↦ ∑ i, t i
      map_add' := fun t₁ t₂ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c t ↦ by simp [Finset.mul_sum] }
  let Z : Submodule ℝ (Fin (j + 1) → ℝ) := LinearMap.ker sumLin
  have hsum_ne : sumLin ≠ 0 := fun h0 ↦ by
    have h1 := LinearMap.congr_fun h0 (Pi.single 0 (1 : ℝ)); simp [sumLin] at h1
  have hZ_fin : Module.finrank ℝ Z = j := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hsum_ne
    change Module.finrank ℝ Z + 1 = Module.finrank ℝ (Fin (j + 1) → ℝ) at h
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h; omega
  have hmem_vec (ξ : Fin (j + 1) → ℝ) (hξ : ξ ∈ Z) :
      simplexBaryMap w ξ ∈ vectorSpan ℝ (Set.range w) := by
    have hsum0 : ∑ i, ξ i = 0 := LinearMap.mem_ker.mp hξ
    rw [show simplexBaryMap w ξ = ∑ i, ξ i • (w i - w 0) by
      simp only [simplexBaryMap_def, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
        hsum0, zero_smul, sub_zero]]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self 0))
  let L : Z →ₗ[ℝ] vectorSpan ℝ (Set.range w) :=
    { toFun := fun ξ ↦ ⟨simplexBaryMap w ξ.1, hmem_vec ξ.1 ξ.2⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by
        simp only [Submodule.coe_add, simplexBaryMap_def, Pi.add_apply, add_smul,
          Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ Subtype.ext <| by
        simp only [SetLike.val_smul, simplexBaryMap_def, Pi.smul_apply, smul_eq_mul, mul_smul,
          Finset.smul_sum, RingHom.id_apply] }
  have hL_range : LinearMap.range L = ⊤ := by
    have hmem_L : ∀ v (hv : v ∈ vectorSpan ℝ (Set.range w)),
        (⟨v, hv⟩ : vectorSpan ℝ (Set.range w)) ∈ LinearMap.range L := by
      intro v hv; rw [vectorSpan_def] at hv
      induction hv using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨_, ⟨ia, rfl⟩, _, ⟨ib, rfl⟩, rfl⟩ := Set.mem_vsub.mp hz
        let ξab : Fin (j + 1) → ℝ := Pi.single ia 1 - Pi.single ib 1
        exact ⟨⟨ξab, by rw [LinearMap.mem_ker]; simp [sumLin, ξab]⟩, Subtype.ext <| by
          simp [L, simplexBaryMap_def, ξab, sub_smul, Finset.sum_sub_distrib, vsub_eq_sub]⟩
      | zero => exact Submodule.zero_mem _
      | add _ _ ha hb iha ihb => exact Submodule.add_mem _ (iha ha) (ihb hb)
      | smul _ _ ha iha => exact Submodule.smul_mem _ _ (iha ha)
    rw [eq_top_iff]; rintro ⟨v, hv⟩ _; exact hmem_L v hv
  have hfin_span : Module.Finite ℝ (vectorSpan ℝ (Set.range w)) :=
    finite_vectorSpan_of_finite (Set.finite_range w)
  have hker_dim : Module.finrank ℝ (LinearMap.ker L) = 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L
    rw [hL_range, finrank_top, hZ_fin, ← affineDim_def, ← affineDim_convexHull, hdim] at hrk
    omega
  have hker_nontriv : Nontrivial (LinearMap.ker L) := Module.finrank_pos_iff (R := ℝ).mp (by omega)
  obtain ⟨ξ₀, hξ₀_ne⟩ := exists_ne (0 : LinearMap.ker L)
  have hker_span : Submodule.span ℝ {ξ₀} = (⊤ : Submodule ℝ (LinearMap.ker L)) := by
    refine Submodule.eq_of_le_of_finrank_eq le_top ?_
    rw [finrank_span_singleton hξ₀_ne, finrank_top, hker_dim]
  refine ⟨ξ₀.1.1, fun h ↦ hξ₀_ne (Subtype.ext (Subtype.ext h)), LinearMap.mem_ker.mp ξ₀.1.2,
    congrArg Subtype.val (LinearMap.mem_ker.mp ξ₀.2), fun η hη_sum hη_vec ↦ ?_⟩
  have hmem_span : (⟨⟨η, LinearMap.mem_ker.mpr hη_sum⟩,
      LinearMap.mem_ker.mpr (Subtype.ext hη_vec)⟩ : LinearMap.ker L) ∈ Submodule.span ℝ {ξ₀} := by
    rw [hker_span]; trivial
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hmem_span
  exact ⟨s, congrArg (fun p : LinearMap.ker L ↦ p.1.1) hs.symm⟩

private lemma at_most_one_zero_of_notMem_degenerateSkeleton {j : ℕ} {w : Fin (j + 1) → E} {y : E}
    (hy_not : y ∉ degenerateSkeletonImage w) {t : Fin (j + 1) → ℝ}
    (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∑ i, t i = 1) (hty : simplexBaryMap w t = y)
    {i₁ i₂ : Fin (j + 1)} (hi₁ : t i₁ = 0) (hi₂ : t i₂ = 0) : i₁ = i₂ := by
  classical
  let S : Finset (Fin (j + 1)) := Finset.univ.filter fun i ↦ t i ≠ 0
  have hyS : y ∈ convexHull ℝ (w '' (S : Set (Fin (j + 1)))) := by
    have hsum_vec : ∑ i ∈ S, t i • w i = y := by
      rw [Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun i _ hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        rw [hi, zero_smul], ← hty, simplexBaryMap_def]
    have hsum_one : ∑ i ∈ S, t i = 1 := by
      rw [Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun i _ hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; exact hi, ht1]
    rw [← hsum_vec]
    exact (convex_convexHull ℝ (w '' (S : Set (Fin (j + 1))))).sum_mem (fun i _ ↦ ht0 i)
      hsum_one fun i hi ↦ subset_convexHull ℝ _ ⟨i, hi, rfl⟩
  have hS_ge : j ≤ S.card := by
    by_contra hlt; exact hy_not (mem_degenerateSkeletonImage_iff.mpr ⟨S, by omega, hyS⟩)
  have hcompl : Finset.univ \ S = Finset.univ.filter fun i ↦ t i = 0 := by ext i; simp [S]
  have hzero_card : (Finset.univ.filter fun i ↦ t i = 0).card ≤ 1 := by
    rw [← hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      Fintype.card_fin]; omega
  by_contra hne
  have h2 := Finset.card_le_card (show ({i₁, i₂} : Finset (Fin (j + 1))) ⊆
    Finset.univ.filter fun i ↦ t i = 0 from fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁⟩
      · rw [Finset.mem_singleton.mp hi']; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₂⟩)
  rw [Finset.card_pair hne] at h2; omega

/-- Generic degenerate fiber counting: for `1 ≤ j`, `w : Fin (j + 1) → E` with
`affineDim (convexHull ℝ (Set.range w)) = j - 1`, and every
`y ∈ affineSpan ℝ (Set.range w) \ degenerateSkeletonImage w`:
1. if `y ∈ convexHull ℝ (Set.range w)`, then exactly two of the facet hulls `simplexFacetHull w i`
   contain `y`, and each such facet hull has `affineDim (simplexFacetHull w i) = j - 1`;
2. if `y ∉ convexHull ℝ (Set.range w)`, then no facet hull `simplexFacetHull w i` contains `y`;
3. consequently, `# {i | y ∈ simplexFacetHull w i ∧ affineDim (simplexFacetHull w i) = j - 1} = 0`
   in `ZMod 2`. -/
theorem generic_degenerate_fiber {j : ℕ} (hj : 1 ≤ j) {w : Fin (j + 1) → E}
    (hdim : affineDim (convexHull ℝ (Set.range w)) = j - 1)
    {y : E} (hy_aff : y ∈ affineSpan ℝ (Set.range w))
    (hy_not : y ∉ degenerateSkeletonImage w) :
    (y ∈ convexHull ℝ (Set.range w) →
      {i : Fin (j + 1) | y ∈ simplexFacetHull w i}.ncard = 2 ∧
      ∀ i : Fin (j + 1), y ∈ simplexFacetHull w i → affineDim (simplexFacetHull w i) = j - 1) ∧
    (y ∉ convexHull ℝ (Set.range w) →
      ∀ i : Fin (j + 1), y ∉ simplexFacetHull w i) ∧
    (({i : Fin (j + 1) |
      y ∈ simplexFacetHull w i ∧ affineDim (simplexFacetHull w i) = j - 1}.ncard : ℕ) :
        ZMod 2) = 0 := by
  classical
  have hy_use := hy_aff
  obtain ⟨ξ, hξ_ne, hξ_sum, hξ_vec, hfiber_diff⟩ := exists_degenerate_fiber_dir hj hdim
  have hpart1 : y ∈ convexHull ℝ (Set.range w) →
      {i : Fin (j + 1) | y ∈ simplexFacetHull w i}.ncard = 2 ∧
      ∀ i : Fin (j + 1), y ∈ simplexFacetHull w i → affineDim (simplexFacetHull w i) = j - 1 := by
    intro hy_conv; rw [convexHull_range_eq_image_simplexBaryMap] at hy_conv
    obtain ⟨t₀, ⟨ht₀0, ht₀1⟩, ht₀y⟩ := hy_conv
    let Ppos : Finset (Fin (j + 1)) := Finset.univ.filter fun i ↦ 0 < ξ i
    let Pneg : Finset (Fin (j + 1)) := Finset.univ.filter fun i ↦ ξ i < 0
    have hPpos_ne : Ppos.Nonempty := by_contra fun hemp ↦ hξ_ne <| funext fun i ↦
      (Finset.sum_eq_zero_iff_of_nonpos fun k _ ↦ by_contra fun hlt ↦
        Finset.notMem_empty k ((Finset.not_nonempty_iff_eq_empty.mp hemp) ▸
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, not_le.mp hlt⟩)).mp
        hξ_sum i (Finset.mem_univ i)
    have hPneg_ne : Pneg.Nonempty := by_contra fun hemp ↦ hξ_ne <| funext fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by_contra fun hlt ↦
        Finset.notMem_empty k ((Finset.not_nonempty_iff_eq_empty.mp hemp) ▸
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, not_le.mp hlt⟩)).mp
        hξ_sum i (Finset.mem_univ i)
    let sMin : ℝ := Ppos.sup' hPpos_ne fun i ↦ -(t₀ i / ξ i)
    let sMax : ℝ := Pneg.inf' hPneg_ne fun i ↦ -(t₀ i / ξ i)
    obtain ⟨iMin, hiMin_mem, hiMin_eq⟩ := Finset.exists_mem_eq_sup' hPpos_ne fun i ↦ -(t₀ i / ξ i)
    obtain ⟨iMax, hiMax_mem, hiMax_eq⟩ := Finset.exists_mem_eq_inf' hPneg_ne fun i ↦ -(t₀ i / ξ i)
    have hξ_iMin : 0 < ξ iMin := (Finset.mem_filter.mp hiMin_mem).2
    have hξ_iMax : ξ iMax < 0 := (Finset.mem_filter.mp hiMax_mem).2
    have hi_ne : iMin ≠ iMax := fun h ↦ by linarith [h ▸ hξ_iMin, hξ_iMax]
    have hz_min : t₀ iMin + sMin * ξ iMin = 0 := by
      have hs : sMin = -(t₀ iMin / ξ iMin) := hiMin_eq
      rw [hs, neg_mul, div_mul_cancel₀ _ hξ_iMin.ne', add_neg_cancel]
    have hz_max : t₀ iMax + sMax * ξ iMax = 0 := by
      have hs : sMax = -(t₀ iMax / ξ iMax) := hiMax_eq
      rw [hs, neg_mul, div_mul_cancel₀ _ hξ_iMax.ne, add_neg_cancel]
    have hline_valid (s : ℝ) (hs1 : sMin ≤ s) (hs2 : s ≤ sMax) :
        (∀ k, 0 ≤ t₀ k + s * ξ k) ∧ (∑ k, (t₀ k + s * ξ k) = 1) ∧
          simplexBaryMap w (fun k ↦ t₀ k + s * ξ k) = y := by
      refine ⟨fun k ↦ ?_, by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ht₀1, hξ_sum, mul_zero, add_zero],
        by dsimp only [simplexBaryMap_def]; simp_rw [add_smul, mul_smul]
           rw [Finset.sum_add_distrib, ← Finset.smul_sum]
           have h1 : ∑ i, t₀ i • w i = y := ht₀y
           have h2 : ∑ i, ξ i • w i = 0 := hξ_vec
           rw [h1, h2, smul_zero, add_zero]⟩
      rcases lt_trichotomy (ξ k) 0 with hk_neg | hk_zero | hk_pos
      · have hs_le : s ≤ -(t₀ k / ξ k) :=
          hs2.trans (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_neg⟩))
        have hmul : -(t₀ k / ξ k) * ξ k ≤ s * ξ k := mul_le_mul_of_nonpos_right hs_le hk_neg.le
        rw [neg_mul, div_mul_cancel₀ _ hk_neg.ne] at hmul; linarith
      · rw [hk_zero, mul_zero, add_zero]; exact ht₀0 k
      · have hle_s : -(t₀ k / ξ k) ≤ s :=
          (Finset.le_sup' (fun i ↦ -(t₀ i / ξ i))
            (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_pos⟩)).trans hs1
        have hmul : -(t₀ k / ξ k) * ξ k ≤ s * ξ k := mul_le_mul_of_nonneg_right hle_s hk_pos.le
        rw [neg_mul, div_mul_cancel₀ _ hk_pos.ne'] at hmul; linarith
    have hs_bounds {s : ℝ} (hs : ∀ k, 0 ≤ t₀ k + s * ξ k) : sMin ≤ s ∧ s ≤ sMax :=
      ⟨Finset.sup'_le hPpos_ne _ fun k hk ↦ by
        rw [neg_le, le_div_iff₀ (Finset.mem_filter.mp hk).2]; linarith [hs k],
      Finset.le_inf' hPneg_ne _ fun k hk ↦ by
        rw [le_neg, div_le_iff_of_neg (Finset.mem_filter.mp hk).2]; linarith [hs k]⟩
    have hsMin_lt_sMax : sMin < sMax := by
      have hb0 := hs_bounds (s := 0) fun k ↦ by simpa using ht₀0 k
      refine lt_of_le_of_ne (hb0.1.trans hb0.2) fun heq ↦ hi_ne ?_
      obtain ⟨ht_nn, ht_sum, ht_y⟩ := hline_valid sMin le_rfl (heq ▸ le_rfl)
      exact at_most_one_zero_of_notMem_degenerateSkeleton hy_not ht_nn ht_sum ht_y
        hz_min (heq ▸ hz_max)
    have hmin_mem : y ∈ simplexFacetHull w iMin := by
      rw [simplexFacetHull_eq_image_simplexBaryMap]
      obtain ⟨h1, h2, h3⟩ := hline_valid sMin le_rfl hsMin_lt_sMax.le
      exact ⟨fun k ↦ t₀ k + sMin * ξ k, ⟨h1, h2, hz_min⟩, h3⟩
    have hmax_mem : y ∈ simplexFacetHull w iMax := by
      rw [simplexFacetHull_eq_image_simplexBaryMap]
      obtain ⟨h1, h2, h3⟩ := hline_valid sMax hsMin_lt_sMax.le le_rfl
      exact ⟨fun k ↦ t₀ k + sMax * ξ k, ⟨h1, h2, hz_max⟩, h3⟩
    have hmem_iff (i : Fin (j + 1)) : y ∈ simplexFacetHull w i ↔ i = iMin ∨ i = iMax := by
      refine ⟨fun hyi ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ hmin_mem) (fun h ↦ h ▸ hmax_mem)⟩
      rw [simplexFacetHull_eq_image_simplexBaryMap] at hyi
      obtain ⟨t, ⟨ht0, ht1, hti⟩, hty⟩ := hyi
      have hη_vec : simplexBaryMap w (t - t₀) = 0 := by
        dsimp only [simplexBaryMap_def]; simp_rw [Pi.sub_apply, sub_smul]
        rw [Finset.sum_sub_distrib]; exact sub_eq_zero.mpr (hty.trans ht₀y.symm)
      obtain ⟨s, hs⟩ := hfiber_diff (t - t₀)
        (by simp [Pi.sub_apply, Finset.sum_sub_distrib, ht1, ht₀1]) hη_vec
      have ht_eq (k : Fin (j + 1)) : t k = t₀ k + s * ξ k := by
        have hk := congrFun hs k
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk; linarith
      obtain ⟨hs_lo, hs_hi⟩ := hs_bounds fun k ↦ (ht_eq k).symm ▸ ht0 k
      have hti_eq : t₀ i + s * ξ i = 0 := by rw [← ht_eq i, hti]
      rcases lt_trichotomy (ξ i) 0 with hi_neg | hi_zero | hi_pos
      · have hs_eq : s = -(t₀ i / ξ i) := by field_simp [hi_neg.ne]; linarith
        have hs_sMax : s = sMax := le_antisymm hs_hi (hs_eq ▸ Finset.inf'_le _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_neg⟩))
        obtain ⟨h1, h2, h3⟩ := hline_valid sMax hsMin_lt_sMax.le le_rfl
        exact Or.inr (at_most_one_zero_of_notMem_degenerateSkeleton hy_not h1 h2 h3
          (hs_sMax ▸ hti_eq) hz_max)
      · have ht₀i : t₀ i = 0 := by simpa [hi_zero] using hti_eq
        obtain ⟨h1, h2, h3⟩ := hline_valid sMin le_rfl hsMin_lt_sMax.le
        obtain ⟨h1', h2', h3'⟩ := hline_valid sMax hsMin_lt_sMax.le le_rfl
        exact False.elim (hi_ne ((at_most_one_zero_of_notMem_degenerateSkeleton hy_not h1 h2 h3
          (by simp [ht₀i, hi_zero] : t₀ i + sMin * ξ i = 0) hz_min).symm.trans
          (at_most_one_zero_of_notMem_degenerateSkeleton hy_not h1' h2' h3'
            (by simp [ht₀i, hi_zero] : t₀ i + sMax * ξ i = 0) hz_max)))
      · have hs_eq : s = -(t₀ i / ξ i) := by field_simp [hi_pos.ne']; linarith
        have hs_sMin : s = sMin := le_antisymm (hs_eq ▸ Finset.le_sup' (fun k ↦ -(t₀ k / ξ k))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_pos⟩)) hs_lo
        obtain ⟨h1, h2, h3⟩ := hline_valid sMin le_rfl hsMin_lt_sMax.le
        exact Or.inl (at_most_one_zero_of_notMem_degenerateSkeleton hy_not h1 h2 h3
          (hs_sMin ▸ hti_eq) hz_min)
    have hset_eq : {i : Fin (j + 1) | y ∈ simplexFacetHull w i} = {iMin, iMax} := by
      ext i; exact hmem_iff i
    refine ⟨by rw [hset_eq, Set.ncard_pair hi_ne], fun i hyi ↦ ?_⟩
    have hle : affineDim (simplexFacetHull w i) ≤ j - 1 := by
      rw [← hdim, simplexFacetHull_def, affineDim_convexHull, affineDim_convexHull,
        affineDim_def, affineDim_def]
      have hfin_w : Module.Finite ℝ (vectorSpan ℝ (Set.range w)) :=
        finite_vectorSpan_of_finite (Set.finite_range w)
      exact Submodule.finrank_mono (vectorSpan_mono ℝ (Set.image_subset_range _ _))
    by_contra hne
    exact hy_not (simplexFacetHull_subset_degenerateSkeletonImage_of_affineDim_add_two_le
      hj (by omega) hyi)
  refine ⟨hpart1, fun hy_not_conv i hyi ↦ hy_not_conv (simplexFacetHull_subset_convexHull w i hyi),
    ?_⟩
  by_cases hy_conv : y ∈ convexHull ℝ (Set.range w)
  · obtain ⟨hcard2, hdim_eq⟩ := hpart1 hy_conv
    have hset : {i : Fin (j + 1) |
          y ∈ simplexFacetHull w i ∧ affineDim (simplexFacetHull w i) = j - 1} =
        {i : Fin (j + 1) | y ∈ simplexFacetHull w i} := by
      ext i; exact ⟨And.left, fun hyi ↦ ⟨hyi, hdim_eq i hyi⟩⟩
    rw [hset, hcard2]; decide
  · have hemp : {i : Fin (j + 1) |
          y ∈ simplexFacetHull w i ∧ affineDim (simplexFacetHull w i) = j - 1} = ∅ := by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hyi ↦ False.elim (hy_conv (simplexFacetHull_subset_convexHull w i hyi))
    rw [hemp, Set.ncard_empty, Nat.cast_zero]

end GenericDegenerateFiber

/-! ### 2. Cancellation for Degenerate Radial Boundaries -/

section DegenerateRadialCancellation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma mem_affineSpan_pointedCone_iff {C : PointedCone ℝ E} {x : E} :
    x ∈ affineSpan ℝ (C : Set E) ↔ x ∈ Submodule.span ℝ (C : Set E) := by
  have hdir : (affineSpan ℝ (C : Set E)).direction = Submodule.span ℝ (C : Set E) := by
    rw [direction_affineSpan]
    refine le_antisymm ?_ (Submodule.span_le.mpr fun z hz ↦ by
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hz C.zero_mem)
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
  have h0 : (0 : E) ∈ affineSpan ℝ (C : Set E) := subset_affineSpan ℝ _ C.zero_mem
  exact ⟨fun hx ↦ hdir ▸ (by simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx h0),
    fun hx ↦ by simpa using AffineSubspace.vadd_mem_of_mem_direction (hdir ▸ hx) h0⟩

private lemma normInvSmul_mem_sphericalRelint_of_mem_intrinsicInterior_coneSection
    {D : PointedCone ℝ E} {ℓ : StrongDual ℝ E} (hℓ : ∀ x ∈ D, x ≠ 0 → 0 < ℓ x)
    {y : E} (hy : y ∈ intrinsicInterior ℝ (coneSection D ℓ)) :
    ‖y‖⁻¹ • y ∈ sphericalRelint (Metric.sphere (0 : E) 1 ∩ (D : Set E)) := by
  have hy_sec : y ∈ coneSection D ℓ := intrinsicInterior_subset hy
  have hyD : y ∈ D := (mem_coneSection_iff.mp hy_sec).1
  have hy1 : ℓ y = 1 := (mem_coneSection_iff.mp hy_sec).2
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr fun h0 ↦ by rw [h0, map_zero] at hy1; exact zero_ne_one hy1
  have hy_intD : y ∈ intrinsicInterior ℝ (D : Set E) := by
    rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hy ⊢
    refine ⟨subset_affineSpan ℝ (D : Set E) hyD, ?_⟩
    let φ : E → E := fun z ↦ (ℓ z)⁻¹ • z
    have hφ_cont : ContinuousAt φ y :=
      (ℓ.continuous.continuousAt.inv₀ (by rw [hy1]; exact one_ne_zero)).smul continuousAt_id
    have hφ_tend : Tendsto φ (𝓝 y) (𝓝 y) := by
      convert hφ_cont.tendsto using 2; simp [φ, hy1]
    have hℓ_ev : ∀ᶠ z in 𝓝 y, 0 < ℓ z :=
      ℓ.continuous.continuousAt.eventually (lt_mem_nhds (by rw [hy1]; exact zero_lt_one))
    filter_upwards [hφ_tend.eventually hy.2, hℓ_ev] with z hz_sec hz_pos hzA
    have hφ_1 : ℓ (φ z) = 1 := by simp only [φ, map_smul, smul_eq_mul, inv_mul_cancel₀ hz_pos.ne']
    have hφ_aff : φ z ∈ affineSpan ℝ (coneSection D ℓ) := by
      obtain ⟨p, hp, n, hn, hpn⟩ :=
        PointedCone.mem_span.mp (Submodule.smul_mem _ _ (mem_affineSpan_pointedCone_iff.mp hzA))
      have hpn' : φ z = p - n := hpn
      have hℓpn : ℓ p - ℓ n = 1 := by have h := congrArg ℓ hpn'; rw [map_sub] at h; linarith [hφ_1]
      have hℓn_nn : 0 ≤ ℓ n := (eq_or_ne n 0).elim (by rintro rfl; simp) fun hn0 ↦ (hℓ n hn hn0).le
      have hℓp_pos : 0 < ℓ p := by linarith
      have hp_sec : (ℓ p)⁻¹ • p ∈ coneSection D ℓ := mem_coneSection_iff.mpr
        ⟨PointedCone.smul_mem D (inv_nonneg.mpr hℓp_pos.le) hp,
          by simp [map_smul, smul_eq_mul, inv_mul_cancel₀ hℓp_pos.ne']⟩
      rcases eq_or_ne n 0 with rfl | hn0
      · have hp_eq : (ℓ p)⁻¹ • p = φ z := by
          rw [show ℓ p = 1 by simpa using hℓpn, inv_one, one_smul, show p = φ z by simpa using
            hpn'.symm]
        exact subset_affineSpan ℝ _ (hp_eq ▸ hp_sec)
      · have hℓn_pos : 0 < ℓ n := hℓ n hn hn0
        have hn_sec : (ℓ n)⁻¹ • n ∈ coneSection D ℓ := mem_coneSection_iff.mpr
          ⟨PointedCone.smul_mem D (inv_nonneg.mpr hℓn_pos.le) hn,
            by simp [map_smul, smul_eq_mul, inv_mul_cancel₀ hℓn_pos.ne']⟩
        have hline : AffineMap.lineMap ((ℓ n)⁻¹ • n) ((ℓ p)⁻¹ • p) (ℓ p) = φ z := by
          rw [AffineMap.lineMap_apply_module, smul_smul, smul_smul, mul_inv_cancel₀ hℓp_pos.ne',
            one_smul, show 1 - ℓ p = -ℓ n by linarith, neg_mul, mul_inv_cancel₀ hℓn_pos.ne',
            neg_one_smul, hpn']; abel
        exact hline ▸ AffineMap.lineMap_mem (ℓ p) (subset_affineSpan ℝ _ hn_sec)
          (subset_affineSpan ℝ _ hp_sec)
    simpa [φ, smul_inv_smul₀ hz_pos.ne'] using
      PointedCone.smul_mem D hz_pos.le (mem_coneSection_iff.mp (hz_sec hφ_aff)).1
  rw [mem_sphericalRelint_iff, hull_eq_of_eq_sphere_inter_cone (P := Metric.sphere (0 : E) 1 ∩
    (D : Set E)) (C := D) rfl]
  refine ⟨by rw [Metric.mem_sphere, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hny.le), inv_mul_cancel₀ hny.ne'], ?_⟩
  rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hy_intD ⊢
  refine ⟨mem_affineSpan_pointedCone_iff.mpr (Submodule.smul_mem _ _
    (mem_affineSpan_pointedCone_iff.mp hy_intD.1)), ?_⟩
  have htend : Tendsto (fun z : E ↦ ‖y‖ • z) (𝓝 (‖y‖⁻¹ • y)) (𝓝 y) := by
    convert (continuous_const_smul ‖y‖).tendsto (‖y‖⁻¹ • y) using 2
    exact (smul_inv_smul₀ hny.ne' y).symm
  filter_upwards [htend.eventually hy_intD.2] with z hz hzA
  simpa [inv_smul_smul₀ hny.ne'] using PointedCone.smul_mem D (inv_nonneg.mpr hny.le)
    (hz (mem_affineSpan_pointedCone_iff.mpr (Submodule.smul_mem _ _
      (mem_affineSpan_pointedCone_iff.mp hzA))))

variable [FiniteDimensional ℝ E]

/-- Degenerate radial cancellation: if `v : Fin (j + 2) → E` consists of nonzero vectors with
`0 ∉ convexHull ℝ (Set.range v)` and `¬ LinearIndependent ℝ v`, then the sum of the
codimension-one radial chains vanishes in `SphericalPolyChain E j`. -/
theorem sum_radialChain_succAbove_eq_zero {j : ℕ} {v : Fin (j + 2) → E}
    (hv : ∀ i, v i ≠ 0) (h0 : (0 : E) ∉ convexHull ℝ (Set.range v))
    (hdep : ¬ LinearIndependent ℝ v) :
    ∑ i : Fin (j + 2), radialChain (v ∘ i.succAbove) = 0 := by
  classical
  let C : PointedCone ℝ E := posCone v
  let ℓ : StrongDual ℝ E := minNormDual C
  let w : Fin (j + 2) → E := radialSectionPoint v
  have hw_dep : ¬ AffineIndependent ℝ w :=
    mt (linearIndependent_iff_affineIndependent_radialSectionPoint hv h0).mpr hdep
  have hdim_le : affineDim (convexHull ℝ (Set.range w)) ≤ j := by
    rw [affineDim_convexHull, affineDim_def]
    exact (finrank_vectorSpan_le_iff_not_affineIndependent ℝ w (Fintype.card_fin (j + 2))).mpr
      hw_dep
  rcases lt_or_eq_of_le hdim_le with hdim_lt | hdim_eq
  · refine Finset.sum_eq_zero fun i _ ↦ radialChain_of_not_linearIndependent fun hv_i ↦ ?_
    have hfin_i : Module.finrank ℝ (vectorSpan ℝ (Set.range (w ∘ i.succAbove))) = j :=
      ((linearIndependent_comp_iff_affineIndependent hv h0 i.succAbove).mp hv_i).finrank_vectorSpan
        (Fintype.card_fin (j + 1))
    have hmono : Module.finrank ℝ (vectorSpan ℝ (Set.range (w ∘ i.succAbove))) ≤
        affineDim (convexHull ℝ (Set.range w)) := by
      rw [affineDim_convexHull, affineDim_def]
      exact Submodule.finrank_mono (vectorSpan_mono ℝ (Set.range_comp_subset_range i.succAbove w))
    omega
  · have h0_i (i : Fin (j + 2)) : (0 : E) ∉ convexHull ℝ (Set.range (v ∘ i.succAbove)) :=
      fun hmem ↦ h0 (convexHull_mono (Set.range_comp_subset_range i.succAbove v) hmem)
    let z_i (i : Fin (j + 2)) : FreeSphericalChain E j :=
      if hi : LinearIndependent ℝ (v ∘ i.succAbove) then
        Finsupp.single (radialSphericalPolytope (v ∘ i.succAbove) (h0_i i) hi) 1
      else 0
    let z : FreeSphericalChain E j := ∑ i : Fin (j + 2), z_i i
    have hz_quot : polyQuotMap E j z = ∑ i : Fin (j + 2), radialChain (v ∘ i.succAbove) := by
      dsimp only [z]; rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [z_i]; split_ifs with hi
      · rw [polyQuotMap_single, one_smul, radialChain_of_linearIndependent (h0_i i) hi]
      · rw [map_zero, radialChain_of_not_linearIndependent hi]
    rw [← hz_quot]
    let F : Finset (Σ k, SphericalPolytope E k) :=
      Finset.univ.biUnion fun i : Fin (j + 2) ↦
        if hi : LinearIndependent ℝ (v ∘ i.succAbove) then
          {⟨j, radialSphericalPolytope (v ∘ i.succAbove) (h0_i i) hi⟩}
        else ∅
    obtain ⟨K, hKref, -⟩ := exists_commonSphericalRefinement F
    have hsub_z : ∀ P, P ∈ z.support ∨ P ∈ (0 : FreeSphericalChain E j).support →
        IsSphericalSubdivision P (subdivisionPieces K P) := by
      have finset_sum_apply {s : Finset (Fin (j + 2))} (f : Fin (j + 2) → FreeSphericalChain E j)
          (P : SphericalPolytope E j) : (∑ i ∈ s, f i) P = ∑ i ∈ s, f i P := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]
      rintro P (hPz | hP0)
      · have hzP : z P ≠ 0 := Finsupp.mem_support_iff.mp hPz
        dsimp only [z] at hzP; rw [finset_sum_apply] at hzP
        obtain ⟨i, -, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hzP
        dsimp only [z_i] at hi_ne; split_ifs at hi_ne with hi
        · rw [Finsupp.single_apply] at hi_ne
          have hPeq : radialSphericalPolytope (v ∘ i.succAbove) (h0_i i) hi = P :=
            by_contra fun hne ↦ by simp [hne] at hi_ne
          exact hKref.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by
            rw [dite_eq_left_of_eq_true (eq_true hi), Finset.mem_singleton, hPeq]⟩)
        · exact False.elim (hi_ne rfl)
      · simp at hP0
    rw [← map_zero (polyQuotMap E j), polyQuotMap_eq_iff_refinementCoeff_eq hKref.1 hsub_z]
    intro Q hQK; rw [refinementCoeff_zero]
    have hcoeff_sum : refinementCoeff z Q = ∑ i : Fin (j + 2), refinementCoeff (z_i i) Q := by
      dsimp only [z]
      induction (Finset.univ : Finset (Fin (j + 2))) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, refinementCoeff_add, ih, Finset.sum_insert ha]
    rw [hcoeff_sum]
    by_cases hex : ∃ (i₀ : Fin (j + 2)) (hi₀ : LinearIndependent ℝ (v ∘ i₀.succAbove)),
        (Q : Set E) ⊆ (radialSphericalPolytope (v ∘ i₀.succAbove) (h0_i i₀) hi₀ : Set E)
    · obtain ⟨i₀, hi₀, hQP₀⟩ := hex
      let P₀ := radialSphericalPolytope (v ∘ i₀.succAbove) (h0_i i₀) hi₀
      have hℓpos_C : ∀ x ∈ C, x ≠ 0 → 0 < ℓ x :=
        fun x hx hx0 ↦ minNormDual_posCone_pos_of_mem hv h0 hx hx0
      have hP_le_C (i : Fin (j + 2)) (hi : LinearIndependent ℝ (v ∘ i.succAbove)) :
          (radialSphericalPolytope (v ∘ i.succAbove) (h0_i i) hi).cone ≤ C := by
        dsimp only [C]; rw [cone_radialSphericalPolytope, posCone_def, posCone_def]
        exact Submodule.span_mono (Set.range_comp_subset_range i.succAbove v)
      have hQP_cone : Q.cone ≤ P₀.cone := by
        rw [Q.cone_def, P₀.cone_def]; exact Submodule.span_mono hQP₀
      have hℓQ : ∀ x ∈ Q.cone, x ≠ 0 → 0 < ℓ x :=
        fun x hx hx0 ↦ hℓpos_C x (hP_le_C i₀ hi₀ (hQP_cone hx)) hx0
      let Qaff : Set E := coneSection Q.cone ℓ
      have hQaff_dim : affineDim Qaff = j := by
        dsimp only [Qaff]
        have h := affineDim_coneSection Q.cone_ne_bot Q.cone_fg ℓ hℓQ
        rw [Q.finrank_span_cone] at h; omega
      let ℬ : Finset (Finset (Fin (j + 2))) :=
        Finset.univ.filter fun S : Finset (Fin (j + 2)) ↦ S.Nonempty ∧ S.card ≤ j
      obtain ⟨y, hy_int, hy_avoid⟩ := exists_mem_intrinsicInterior_not_mem_biUnion
        (coneSection_nonempty Q.cone_ne_bot ℓ hℓQ) (coneSection_convex Q.cone ℓ)
        (ℬ.image fun S : Finset (Fin (j + 2)) ↦ affineSpan ℝ (w '' (S : Set (Fin (j + 2)))))
        fun A hA hle ↦ by
          obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hA
          obtain ⟨hSne, hScard⟩ := (Finset.mem_filter.mp hS).2
          have h1 : affineDim (w '' (S : Set (Fin (j + 2)))) ≤ S.card - 1 := by
            rw [affineDim_def, ← Finset.coe_image]
            exact finrank_vectorSpan_image_finset_le ℝ w S (Nat.sub_add_cancel hSne.card_pos).symm
          have hle_dim : affineDim Qaff ≤ affineDim (w '' (S : Set (Fin (j + 2)))) := by
            have hd := AffineSubspace.direction_le hle
            rw [direction_affineSpan, direction_affineSpan] at hd; exact Submodule.finrank_mono hd
          have hj_pos : 1 ≤ j := Nat.one_le_of_lt (lt_of_lt_of_le hSne.card_pos hScard)
          omega
      have hy_not_skel : y ∉ degenerateSkeletonImage w := by
        rw [mem_degenerateSkeletonImage_iff]; rintro ⟨S, hScard, hyS⟩
        rcases S.eq_empty_or_nonempty with rfl | hSne
        · simp at hyS
        · exact hy_avoid (affineSpan ℝ (w '' (S : Set (Fin (j + 2)))))
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSne, by omega⟩))
            (convexHull_subset_affineSpan _ hyS)
      have hsec_eq (i : Fin (j + 2)) (hi : LinearIndependent ℝ (v ∘ i.succAbove)) :
          coneSection (radialSphericalPolytope (v ∘ i.succAbove) (h0_i i) hi).cone ℓ =
            simplexFacetHull w i := by
        rw [coneSection_def, cone_radialSphericalPolytope, posCone_def, Set.range_comp,
          Fin.range_succAbove]
        rw [show ((PointedCone.hull ℝ (v '' ({i}ᶜ : Set (Fin (j + 2)))) : Set E) ∩
            {x : E | ℓ x = 1}) = affineHyperplane C ∩
            (PointedCone.hull ℝ (v '' ({i}ᶜ : Set (Fin (j + 2)))) : Set E) by
          ext u; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_affineHyperplane_iff]; tauto]
        exact affineHyperplane_inter_posCone_restrict hv h0 ⟨i.succAbove 0, Fin.succAbove_ne i 0⟩
      have hy_Qaff : y ∈ Qaff := intrinsicInterior_subset hy_int
      have hy_aff : y ∈ affineSpan ℝ (Set.range w) := by
        have hy_P0 : y ∈ coneSection P₀.cone ℓ :=
          ⟨hQP_cone (mem_coneSection_iff.mp hy_Qaff).1, (mem_coneSection_iff.mp hy_Qaff).2⟩
        exact convexHull_subset_affineSpan _
          (simplexFacetHull_subset_convexHull w i₀ (hsec_eq i₀ hi₀ ▸ hy_P0))
      let x : E := ‖y‖⁻¹ • y
      have hx_Q : x ∈ sphericalRelint (Q : Set E) := by
        have h := normInvSmul_mem_sphericalRelint_of_mem_intrinsicInterior_coneSection hℓQ hy_int
        rwa [← Q.coe_eq_sphere_inter_cone] at h
      have hQ_sub_iff (i : Fin (j + 2)) (hi : LinearIndependent ℝ (v ∘ i.succAbove)) :
          (Q : Set E) ⊆ (radialSphericalPolytope (v ∘ i.succAbove) (h0_i i) hi : Set E) ↔
            y ∈ simplexFacetHull w i := by
        let P_i := radialSphericalPolytope (v ∘ i.succAbove) (h0_i i) hi
        constructor
        · intro hQP
          have hx_Pi : x ∈ (P_i : Set E) := hQP (sphericalRelint_subset Q.isSphericalPolytope hx_Q)
          have hy_1 : ℓ y = 1 := (mem_coneSection_iff.mp hy_Qaff).2
          have hny : 0 < ‖y‖ := norm_pos_iff.mpr fun h0y ↦ by
            rw [h0y, map_zero] at hy_1; exact zero_ne_one hy_1
          have hy_Pi_cone : y ∈ P_i.cone := by
            simpa [x, smul_inv_smul₀ hny.ne'] using
              PointedCone.smul_mem P_i.cone hny.le (P_i.mem_cone_of_mem hx_Pi)
          rw [← hsec_eq i hi]; exact mem_coneSection_iff.mpr ⟨hy_Pi_cone, hy_1⟩
        · intro hy_Fi
          have hy_Fi' : y ∈ convexHull ℝ (Set.range (w ∘ i.succAbove)) :=
            simplexFacetHull_eq_convexHull_range_succAbove w i ▸ hy_Fi
          rw [convexHull_range_eq_image_simplexBaryMap] at hy_Fi'
          obtain ⟨t, ⟨ht0, ht1⟩, hty⟩ := hy_Fi'
          have ht_pos : ∀ k : Fin (j + 1), 0 < t k := fun k ↦
            (ht0 k).lt_of_ne fun htk0 ↦ hy_not_skel (mem_degenerateSkeletonImage_iff.mpr <| by
              let S : Finset (Fin (j + 2)) := (Finset.univ.erase k).image i.succAbove
              have hcard_er : (Finset.univ.erase k : Finset (Fin (j + 1))).card = j := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]; omega
              refine ⟨S, Finset.card_image_le.trans (by omega), ?_⟩
              have hsum_er : ∑ m ∈ Finset.univ.erase k, t m = 1 := by
                rw [← ht1, ← Finset.add_sum_erase Finset.univ t (Finset.mem_univ k), ← htk0,
                  zero_add]
              rw [show y = ∑ m ∈ Finset.univ.erase k, t m • w (i.succAbove m) by
                rw [← hty, simplexBaryMap_def, ← Finset.add_sum_erase Finset.univ
                  (fun m ↦ t m • (w ∘ i.succAbove) m) (Finset.mem_univ k), ← htk0,
                  zero_smul, zero_add]; rfl]
              exact (convex_convexHull ℝ (w '' (S : Set (Fin (j + 2))))).sum_mem
                (fun m _ ↦ ht0 m) hsum_er fun m hm ↦
                subset_convexHull ℝ _ ⟨i.succAbove m, Finset.mem_image_of_mem _ hm, rfl⟩)
          have hw_i_ind : AffineIndependent ℝ (w ∘ i.succAbove) :=
            (linearIndependent_comp_iff_affineIndependent hv h0 i.succAbove).mp hi
          have hy_int_Fi : y ∈ intrinsicInterior ℝ (simplexFacetHull w i) := by
            rw [simplexFacetHull_eq_convexHull_range_succAbove]
            refine hw_i_ind.mem_intrinsicInterior_convexHull_iff.mpr ⟨t, ht_pos, ht1, ?_⟩
            rw [Finset.affineCombination_eq_linear_combination _ _ _ ht1]; exact hty
          rw [← hsec_eq i hi] at hy_int_Fi
          have hx_Pi : x ∈ sphericalRelint (P_i : Set E) := by
            have h := normInvSmul_mem_sphericalRelint_of_mem_intrinsicInterior_coneSection
              (fun u hu hu0 ↦ hℓpos_C u (hP_le_C i hi hu) hu0) hy_int_Fi
            rwa [← P_i.coe_eq_sphere_inter_cone] at h
          have hPiF : (⟨j, P_i⟩ : Σ k, SphericalPolytope E k) ∈ F :=
            Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by
              rw [dite_eq_left_of_eq_true (eq_true hi)]; simp [P_i]⟩
          exact sphericalRefinement_subset_of_inter_relint_nonempty hKref.1
            (hKref.2 hPiF) (mem_topCellsOfComplex_iff.mp hQK) ⟨x, hx_Q, hx_Pi⟩
      have hsum_terms : (∑ i : Fin (j + 2), refinementCoeff (z_i i) Q) =
          (({i : Fin (j + 2) |
            y ∈ simplexFacetHull w i ∧ affineDim (simplexFacetHull w i) = (j + 1) - 1}.ncard :
              ℕ) : ZMod 2) := by
        have hterm (i : Fin (j + 2)) : refinementCoeff (z_i i) Q =
            if y ∈ simplexFacetHull w i ∧ affineDim (simplexFacetHull w i) = (j + 1) - 1
            then (1 : ZMod 2) else 0 := by
          dsimp only [z_i]; split_ifs with hi hcond hcond'
          · rw [refinementCoeff_single, ite_eq_left_iff]
            exact fun h ↦ False.elim (h ((hQ_sub_iff i hi).mpr hcond.1))
          · have hnot : ¬ (Q : Set E) ⊆
                (radialSphericalPolytope (v ∘ i.succAbove) (h0_i i) hi : Set E) := fun hsub ↦
              hcond ⟨(hQ_sub_iff i hi).mp hsub, by
                rw [simplexFacetHull_eq_convexHull_range_succAbove, affineDim_convexHull,
                  affineDim_def, ((linearIndependent_comp_iff_affineIndependent hv h0
                    i.succAbove).mp hi).finrank_vectorSpan (Fintype.card_fin (j + 1)),
                  Nat.add_sub_cancel]⟩
            rw [refinementCoeff_single, ite_eq_right_iff]
            exact fun h ↦ False.elim (hnot h)
          · exfalso; apply hi
            rw [linearIndependent_comp_iff_affineIndependent hv h0 i.succAbove]
            refine (affineIndependent_iff_finrank_vectorSpan_eq ℝ (w ∘ i.succAbove)
              (Fintype.card_fin (j + 1))).mpr ?_
            have hdim_i := hcond'.2
            rwa [simplexFacetHull_eq_convexHull_range_succAbove, affineDim_convexHull,
              affineDim_def, Nat.add_sub_cancel] at hdim_i
          · rw [refinementCoeff_zero]
        simp_rw [hterm]
        have hcoe_fin : ((Finset.univ.filter fun i : Fin (j + 2) ↦
              y ∈ simplexFacetHull w i ∧ affineDim (simplexFacetHull w i) = (j + 1) - 1 :
              Finset (Fin (j + 2))) : Set (Fin (j + 2))) =
            {i : Fin (j + 2) |
              y ∈ simplexFacetHull w i ∧ affineDim (simplexFacetHull w i) = (j + 1) - 1} := by
          ext i; simp
        rw [Finset.sum_boole, ← Set.ncard_coe_finset, hcoe_fin]
      rw [hsum_terms]
      exact (generic_degenerate_fiber (j := j + 1) (by omega)
        (by simpa only [Nat.add_sub_cancel] using hdim_eq) hy_aff hy_not_skel).2.2
    · push Not at hex
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      dsimp only [z_i]; split_ifs with hi
      · rw [refinementCoeff_single, ite_eq_right_iff]
        exact fun h ↦ False.elim (hex i hi h)
      · exact refinementCoeff_zero Q

end DegenerateRadialCancellation

/-! ### 3. Simplicial Boundary and Antipodal Identities -/

section Identities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial simplex boundary identity: for every `v : Fin (j + 2) → E` consisting of nonzero
vectors with `0 ∉ convexHull ℝ (Set.range v)`,
`polyBoundary E j (radialChain v) = ∑ i : Fin (j + 2), radialChain (v ∘ i.succAbove)`. -/
theorem polyBoundary_radialChain [FiniteDimensional ℝ E] {j : ℕ} {v : Fin (j + 2) → E}
    (hv : ∀ i, v i ≠ 0) (h0 : (0 : E) ∉ convexHull ℝ (Set.range v)) :
    polyBoundary E j (radialChain v) = ∑ i : Fin (j + 2), radialChain (v ∘ i.succAbove) := by
  by_cases hv_ind : LinearIndependent ℝ v
  · have h0_i (i : Fin (j + 2)) : (0 : E) ∉ convexHull ℝ (Set.range (v ∘ i.succAbove)) :=
      fun hmem ↦ h0 (convexHull_mono (Set.range_comp_subset_range i.succAbove v) hmem)
    have hv_i (i : Fin (j + 2)) : LinearIndependent ℝ (v ∘ i.succAbove) :=
      hv_ind.comp i.succAbove Fin.succAbove_right_injective
    let P : SphericalPolytope E (j + 1) := radialSphericalPolytope v h0 hv_ind
    let P_i (i : Fin (j + 2)) : SphericalPolytope E j :=
      radialSphericalPolytope (v ∘ i.succAbove) (h0_i i) (hv_i i)
    rw [radialChain_of_linearIndependent h0 hv_ind, polyBoundary_polyClass]
    have hmem_fac (i : Fin (j + 2)) : P_i i ∈ P.facetsFinset := by
      rw [SphericalPolytope.mem_facetsFinset_iff]; refine ⟨by omega, ?_⟩
      rw [isSphericalFace_iff]
      refine ⟨(P_i i).cone, ?_, (P_i i).cone_ne_bot, (P_i i).coe_eq_sphere_inter_cone⟩
      rw [← P.cone_def, cone_radialSphericalPolytope, cone_radialSphericalPolytope, posCone_def,
        Set.range_comp, Fin.range_succAbove]
      exact PointedCone.isFaceOf_hull_image hv_ind (posCone_def v) ({i}ᶜ : Set (Fin (j + 2)))
    have hinj : ∀ i₁ ∈ (Finset.univ : Finset (Fin (j + 2))),
        ∀ i₂ ∈ (Finset.univ : Finset (Fin (j + 2))), P_i i₁ = P_i i₂ → i₁ = i₂ := by
      intro i₁ _ i₂ _ heq; by_contra hne
      have hcone_eq : (P_i i₁).cone = (P_i i₂).cone := congrArg SphericalPolytope.cone heq
      dsimp only [P_i] at hcone_eq
      rw [cone_radialSphericalPolytope, cone_radialSphericalPolytope, posCone_def, posCone_def,
        Set.range_comp, Set.range_comp, Fin.range_succAbove, Fin.range_succAbove] at hcone_eq
      have hv_mem : v i₂ ∈ PointedCone.hull ℝ (v '' ({i₁}ᶜ : Set (Fin (j + 2)))) :=
        PointedCone.subset_hull ⟨i₂, fun h ↦ hne (Set.mem_singleton_iff.mp h).symm, rfl⟩
      rw [hcone_eq, PointedCone.apply_mem_hull_image_iff hv_ind] at hv_mem
      exact hv_mem (Set.mem_singleton i₂)
    have hsurj : ∀ F ∈ P.facetsFinset, ∃ i ∈ (Finset.univ : Finset (Fin (j + 2))), P_i i = F := by
      intro F hF
      have hFC_face : F.cone.IsFaceOf P.cone := by
        rw [F.cone_def, P.cone_def]
        exact (SphericalPolytope.mem_facetsFinset_iff.mp hF).2.cone_isFaceOf
      have hPcone : P.cone = PointedCone.hull ℝ (Set.range v) := by
        rw [cone_radialSphericalPolytope, posCone_def]
      let G : P.cone.Face := ⟨F.cone, hFC_face⟩
      let A : Set (Fin (j + 2)) := PointedCone.faceOrderIsoSet hv_ind hPcone G
      classical
      let Afin : Finset (Fin (j + 2)) := A.toFinite.toFinset
      have hAfin_card : Afin.card = j + 1 := by
        have h := TauCeti.finrank_span_face_eq_card_faceOrderIsoSet v hv_ind hPcone G
        change Module.finrank ℝ (Submodule.span ℝ (F.cone : Set E)) =
          Nat.card {k : Fin (j + 2) // k ∈ A} at h
        rw [F.finrank_span_cone, Nat.card_coe_set_eq,
          Set.ncard_eq_toFinset_card A A.toFinite] at h
        exact h.symm
      obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp (show (Finset.univ \ Afin).card = 1 by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ Afin), Finset.card_univ,
          Fintype.card_fin, hAfin_card]; omega)
      have hA_eq : A = ({i}ᶜ : Set (Fin (j + 2))) := by
        ext k; rw [Set.mem_compl_iff, Set.mem_singleton_iff]
        refine ⟨fun hk hki ↦ (Finset.mem_sdiff.mp (show k ∈ Finset.univ \ Afin by
          rw [hi_eq, hki]; exact Finset.mem_singleton_self i)).2 (A.toFinite.mem_toFinset.mpr hk),
          fun hki ↦ by_contra fun hk ↦ ?_⟩
        have hmem : k ∈ Finset.univ \ Afin :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, fun hm ↦ hk (A.toFinite.mem_toFinset.mp hm)⟩
        rw [hi_eq, Finset.mem_singleton] at hmem; exact hki hmem
      have hF_cone : F.cone = (P_i i).cone := by
        have hG := G.eq_hull_image hPcone
        have hA_set : {k : Fin (j + 2) | v k ∈ G} = A :=
          (PointedCone.faceOrderIsoSet_apply hv_ind hPcone G).symm
        change F.cone = PointedCone.hull ℝ (v '' {k | v k ∈ G}) at hG
        rw [hG, hA_set, hA_eq, ← Fin.range_succAbove i, ← Set.range_comp]
        dsimp only [P_i]; rw [cone_radialSphericalPolytope, posCone_def]
      refine ⟨i, Finset.mem_univ i, SetLike.coe_injective ?_⟩
      rw [F.coe_eq_sphere_inter_cone, (P_i i).coe_eq_sphere_inter_cone, hF_cone]
    refine (Finset.sum_bij (fun i _ ↦ P_i i) (fun i _ ↦ hmem_fac i) hinj
      (fun F hF ↦ let ⟨i, hi, heq⟩ := hsurj F hF; ⟨i, hi, heq⟩)
      fun i _ ↦ (radialChain_of_linearIndependent (h0_i i) (hv_i i))).symm
  · rw [radialChain_of_not_linearIndependent hv_ind, map_zero,
      sum_radialChain_succAbove_eq_zero hv h0 hv_ind]

/-- Radial antipodal identity: for every `j : ℕ` and `v : Fin (j + 1) → E`,
`polyAntipodalMap E j (radialChain v) = radialChain (-v)`. -/
@[simp]
theorem polyAntipodalMap_radialChain {j : ℕ} (v : Fin (j + 1) → E) :
    polyAntipodalMap E j (radialChain v) = radialChain (-v) := by
  have h0_iff : (0 : E) ∉ convexHull ℝ (Set.range (-v)) ↔
      (0 : E) ∉ convexHull ℝ (Set.range v) := by
    rw [show Set.range (-v) = -Set.range v by
      ext x; simp only [Set.mem_range, Pi.neg_apply, Set.mem_neg]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by simpa using congrArg Neg.neg hi⟩,
        fun ⟨i, hi⟩ ↦ ⟨i, by simpa using congrArg Neg.neg hi⟩⟩, convexHull_neg, Set.mem_neg,
      neg_zero]
  have hind_iff : LinearIndependent ℝ (-v) ↔ LinearIndependent ℝ v := by
    let e : E ≃ₗ[ℝ] E := LinearEquiv.mk (-LinearMap.id) Neg.neg neg_neg neg_neg
    rw [show (-v) = e ∘ v from funext fun _ ↦ rfl]
    exact LinearMap.linearIndependent_iff e.toLinearMap e.ker
  by_cases h : (0 : E) ∉ convexHull ℝ (Set.range v) ∧ LinearIndependent ℝ v
  · rw [radialChain_of_linearIndependent h.1 h.2, polyAntipodalMap_polyClass,
      radialSphericalPolytope_neg h.1 h.2 (h0_iff.mpr h.1) (hind_iff.mpr h.2),
      radialChain_of_linearIndependent (h0_iff.mpr h.1) (hind_iff.mpr h.2)]
  · have h' : ¬ ((0 : E) ∉ convexHull ℝ (Set.range (-v)) ∧ LinearIndependent ℝ (-v)) := by
      rwa [h0_iff, hind_iff]
    rw [radialChain_def, dite_eq_right_of_eq_false (eq_false h), map_zero,
      radialChain_def, dite_eq_right_of_eq_false (eq_false h')]

end Identities

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses on `EuclideanSpace.zeroSumHyperplane 3` -/

section Witnesses

open EuclideanSpace (zeroSumHyperplane)

/-- Explicit linearly independent root pair `![e₀ - e₁, e₀ - e₂]` in
`EuclideanSpace.zeroSumHyperplane 3`. -/
noncomputable def witnessRootPair : Fin 2 → zeroSumHyperplane 3 :=
  ![omegaRoot (Omega.mk 0 1 (by decide)), omegaRoot (Omega.mk 0 2 (by decide))]

/-- Every entry of `witnessRootPair` is nonzero. -/
theorem witnessRootPair_ne_zero (i : Fin 2) : witnessRootPair i ≠ 0 := by
  fin_cases i <;> exact omegaRoot_ne_zero _

private lemma zero_notMem_convexHull_of_coord_ge_one {m : ℕ}
    (v : Fin m → zeroSumHyperplane 3)
    (hv : ∀ i : Fin m, (1 : ℝ) ≤ (v i : EuclideanSpace ℝ (Fin 3)) 0) :
    (0 : zeroSumHyperplane 3) ∉ convexHull ℝ (Set.range v) := by
  intro h0
  let φ : zeroSumHyperplane 3 →ₗ[ℝ] ℝ :=
    ⟨⟨fun z ↦ (z : EuclideanSpace ℝ (Fin 3)) 0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have h1 : (1 : ℝ) ≤ φ 0 := convexHull_min (by rintro _ ⟨i, rfl⟩; exact hv i)
    ((convex_Ici (1 : ℝ)).linear_preimage φ) h0
  have h0_eq : φ 0 = 0 := map_zero φ
  linarith

/-- `0 ∉ convexHull ℝ (Set.range witnessRootPair)`. -/
theorem zero_notMem_convexHull_witnessRootPair :
    (0 : zeroSumHyperplane 3) ∉ convexHull ℝ (Set.range witnessRootPair) :=
  zero_notMem_convexHull_of_coord_ge_one witnessRootPair fun i ↦ by
    fin_cases i <;> simp [witnessRootPair]

/-- `witnessRootPair` is linearly independent in `EuclideanSpace.zeroSumHyperplane 3`. -/
theorem linearIndependent_witnessRootPair : LinearIndependent ℝ witnessRootPair := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have h1 := congrArg (fun z : zeroSumHyperplane 3 ↦ (z : EuclideanSpace ℝ (Fin 3)) 1) hc
  have h2 := congrArg (fun z : zeroSumHyperplane 3 ↦ (z : EuclideanSpace ℝ (Fin 3)) 2) hc
  simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul, WithLp.ofLp_smul,
    PiLp.add_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, PiLp.zero_apply,
    witnessRootPair, Matrix.cons_val_zero, Matrix.cons_val_one, coe_omegaRoot_apply] at h1 h2
  have hc0 : c 0 = 0 := by norm_num at h1; linarith
  have hc1 : c 1 = 0 := by norm_num at h2; linarith
  fin_cases i <;> assumption

/-- Non-vacuity witness: `radialChain witnessRootPair` is nonzero in degree `1`. -/
theorem radialChain_witnessRootPair_ne_zero : radialChain witnessRootPair ≠ 0 :=
  (radialChain_ne_zero_iff witnessRootPair_ne_zero zero_notMem_convexHull_witnessRootPair).mpr
    linearIndependent_witnessRootPair

/-- Non-vacuity witness: the polyhedral boundary of `radialChain witnessRootPair` is nonzero in
degree `0`. -/
theorem polyBoundary_radialChain_witnessRootPair_ne_zero :
    polyBoundary (zeroSumHyperplane 3) 0 (radialChain witnessRootPair) ≠ 0 :=
  (radialChain_of_linearIndependent zero_notMem_convexHull_witnessRootPair
    linearIndependent_witnessRootPair).symm ▸ polyBoundary_zero_polyClass_ne_zero _

/-- Explicit linearly dependent root triple `(v₀, v₁, v₀ + v₁)` in
`EuclideanSpace.zeroSumHyperplane 3` whose three codimension-one faces are individually nonzero. -/
noncomputable def witnessDependentRootTriple : Fin 3 → zeroSumHyperplane 3 :=
  ![omegaRoot (Omega.mk 0 1 (by decide)), omegaRoot (Omega.mk 0 2 (by decide)),
    omegaRoot (Omega.mk 0 1 (by decide)) + omegaRoot (Omega.mk 0 2 (by decide))]

/-- Every entry of `witnessDependentRootTriple` is nonzero. -/
theorem witnessDependentRootTriple_ne_zero (i : Fin 3) :
    witnessDependentRootTriple i ≠ 0 := fun h0 ↦ by
  have hval := congrArg (fun z : zeroSumHyperplane 3 ↦ (z : EuclideanSpace ℝ (Fin 3)) 0) h0
  fin_cases i <;> simp [witnessDependentRootTriple] at hval

/-- `0 ∉ convexHull ℝ (Set.range witnessDependentRootTriple)`. -/
theorem zero_notMem_convexHull_witnessDependentRootTriple :
    (0 : zeroSumHyperplane 3) ∉ convexHull ℝ (Set.range witnessDependentRootTriple) :=
  zero_notMem_convexHull_of_coord_ge_one witnessDependentRootTriple fun i ↦ by
    fin_cases i <;> simp [witnessDependentRootTriple]

/-- `witnessDependentRootTriple` is linearly dependent (`v₀ + v₁ - v₂ = 0`). -/
theorem not_linearIndependent_witnessDependentRootTriple :
    ¬ LinearIndependent ℝ witnessDependentRootTriple := by
  intro hind; rw [Fintype.linearIndependent_iff] at hind
  let c : Fin 3 → ℝ := ![1, 1, -1]
  have hc : ∑ i : Fin 3, c i • witnessDependentRootTriple i = 0 := by
    rw [Fin.sum_univ_three]; simp [c, witnessDependentRootTriple]; abel
  have h0 := hind c hc 0; simp [c] at h0

/-- The full `2`-chain `radialChain witnessDependentRootTriple` vanishes. -/
theorem radialChain_witnessDependentRootTriple_eq_zero :
    radialChain witnessDependentRootTriple = 0 :=
  radialChain_of_not_linearIndependent not_linearIndependent_witnessDependentRootTriple

/-- Every codimension-one radial face `radialChain (witnessDependentRootTriple ∘ i.succAbove)` is
nonzero, demonstrating nontrivial term-by-term cancellation. -/
theorem radialChain_witnessDependentRootTriple_succAbove_ne_zero (i : Fin 3) :
    radialChain (witnessDependentRootTriple ∘ i.succAbove) ≠ 0 := by
  have h0_i : (0 : zeroSumHyperplane 3) ∉
      convexHull ℝ (Set.range (witnessDependentRootTriple ∘ i.succAbove)) :=
    fun hmem ↦ zero_notMem_convexHull_witnessDependentRootTriple
      (convexHull_mono (Set.range_comp_subset_range _ _) hmem)
  have hv_i : ∀ k : Fin 2, (witnessDependentRootTriple ∘ i.succAbove) k ≠ 0 :=
    fun k ↦ witnessDependentRootTriple_ne_zero (i.succAbove k)
  rw [radialChain_ne_zero_iff hv_i h0_i, Fintype.linearIndependent_iff]
  intro c hc k; rw [Fin.sum_univ_two] at hc
  have h1 := congrArg (fun z : zeroSumHyperplane 3 ↦ (z : EuclideanSpace ℝ (Fin 3)) 1) hc
  have h2 := congrArg (fun z : zeroSumHyperplane 3 ↦ (z : EuclideanSpace ℝ (Fin 3)) 2) hc
  fin_cases i <;> simp [witnessDependentRootTriple, Fin.succAbove] at h1 h2 <;>
    exact (by
      have hc0 : c 0 = 0 := by linarith
      have hc1 : c 1 = 0 := by linarith
      fin_cases k <;> assumption)

/-- Concrete verification on `witnessDependentRootTriple`: the three nonzero radial `1`-chains sum
to zero in `SphericalPolyChain (zeroSumHyperplane 3) 1`. -/
theorem sum_radialChain_witnessDependentRootTriple_succAbove_eq_zero :
    ∑ i : Fin 3, radialChain (witnessDependentRootTriple ∘ i.succAbove) = 0 :=
  sum_radialChain_succAbove_eq_zero witnessDependentRootTriple_ne_zero
    zero_notMem_convexHull_witnessDependentRootTriple
    not_linearIndependent_witnessDependentRootTriple

/-- Sharpness witness: an opposite pair `![v, -v]` of nonzero vectors in
`EuclideanSpace.zeroSumHyperplane 3` has `0 ∈ convexHull ℝ (Set.range _)` and hence zero
radial chain. -/
theorem radialChain_opposite_pair_eq_zero :
    radialChain ![omegaRoot (Omega.mk (r := 3) 0 1 (by decide)),
      -omegaRoot (Omega.mk (r := 3) 0 1 (by decide))] = 0 := by
  let u := omegaRoot (Omega.mk (r := 3) 0 1 (by decide))
  let v : Fin 2 → zeroSumHyperplane 3 := ![u, -u]
  change radialChain v = 0
  refine radialChain_of_zero_mem_convexHull ?_
  have hmid : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • (-u) = 0 := by rw [smul_neg, add_neg_cancel]
  rw [← hmid]
  exact (convex_convexHull ℝ (Set.range v))
    (subset_convexHull ℝ (Set.range v) ⟨(0 : Fin 2), rfl⟩)
    (subset_convexHull ℝ (Set.range v) ⟨(1 : Fin 2), rfl⟩)
    (by norm_num) (by norm_num) (by norm_num)

end Witnesses

end Papers.arxiv_2607_19276
