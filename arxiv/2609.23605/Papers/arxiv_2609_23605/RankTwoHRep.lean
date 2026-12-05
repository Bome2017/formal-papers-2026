module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Snellman, "Hilbert functions over the
   exterior algebra and f-vectors in higher rank I: Amata-Crupi monomial modules, Kozlov
   polytopes, and r-vectors of simplicial complexes", arXiv:2609.23605,
   https://arxiv.org/abs/2609.23605. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23605.KozlovSimplex

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Rank-Two H-Representations, Facet Criterion, and All-Ones Facets

Formalization and unconditional proofs of the right-angle simplex halfspace description, the
general coordinate-hyperplane facet criterion, and the all-ones rank-two halfspace and facet
classifications of `arXiv:2609.23605`
(`exterior-convex_article1_latest.tex`):

1. **Right-angle simplex H-representation and polyhedral facet criterion**:
   halfspace characterization `mem_rightAngleSimplex_iff` of `rightAngleSimplex a` for positive
   leg vectors `a`, rank-two Minkowski-sum membership `mem_rightAnglePolytope_rankTwo_iff`, and
   the general affine-dimension and `Convex.IsFacet` criteria `affineDim_hRep_of_strict_interior`
   and `affineDim_and_isFacet_hRep` for halfspace-defined polytopes in a coordinate hyperplane.
2. **All-ones rank-two H-representation and facets (`conj-ones-hrep`)**:
   explicit halfspace polytope `onesRankTwoHRep`, unconditional proof of
   `rightAnglePolytope_onesVec_eq_hRep`, exact `Convex.IsFacet` classification and facet counts
   of all `n + d + 2` inequalities when `2 ≤ n - d`, and redundancy of `x (n - 1) ≥ x n` together
   with `Convex.IsFacet` status of the `n + d + 1` remaining inequalities when `n - d = 1`.
3. **Worked all-ones example (`ex-ones-facets`)**:
   exact 9-facet H-representation for `n = 5, d = 2`, affine dimension `6`, and verification that
   the ambient hyperplane equation is `x 0 = 1` rather than `x 0 = 5`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_23605.affineDim_hRep_of_strict_interior`,
  `Papers.arxiv_2609_23605.affineDim_and_isFacet_hRep`,
  `Papers.arxiv_2609_23605.mem_rightAngleSimplex_iff`,
  `Papers.arxiv_2609_23605.mem_rightAngleSimplex_onesVec_iff`,
  `Papers.arxiv_2609_23605.mem_rightAngleSimplex_kozlovVec_iff`,
  `Papers.arxiv_2609_23605.mem_rightAnglePolytope_rankTwo_iff`
- `Papers.arxiv_2609_23605.onesRankTwoHRep`,
  `Papers.arxiv_2609_23605.rightAnglePolytope_onesVec_eq_hRep`,
  `Papers.arxiv_2609_23605.OnesFacetIdx`,
  `Papers.arxiv_2609_23605.card_onesFacetIdx`,
  `Papers.arxiv_2609_23605.card_onesFacetIdx_overlap_one`,
  `Papers.arxiv_2609_23605.affineDim_rightAnglePolytope_onesVec`,
  `Papers.arxiv_2609_23605.isFacet_onesRankTwoHRep_all`,
  `Papers.arxiv_2609_23605.isFacet_onesRankTwoHRep_overlap_one`
- `Papers.arxiv_2609_23605.rankTwo_hN_five_two`,
  `Papers.arxiv_2609_23605.mem_rightAnglePolytope_onesVec_five_two_iff`,
  `Papers.arxiv_2609_23605.isFacet_rightAnglePolytope_onesVec_five_two`,
  `Papers.arxiv_2609_23605.counterexample_ex_ones_facets_first_coord`

## Formalization Notes

- In `Example ex-ones-facets` (`arXiv:2609.23605`, `n = 5, d = 2`, all-ones leg vector), the
  displayed text states "with the equation `x_1 = 5` understood", whereas for `onesVec 5` every
  point of `rightAnglePolytope (onesVec 5) ![0, 2] 7 _` satisfies `x_1 = 1` (0-based `x 0 = 1`),
  matching `Conjecture conj-ones-hrep`. Formalized in `counterexample_ex_ones_facets_first_coord`
  and `mem_rightAnglePolytope_onesVec_five_two_iff`.
-/

public section

open Set Finset
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_23605

/-! ### 1. General H-Representation Facet Helper and Right-Angle Simplex H-Description -/

section GeneralHelpers

private noncomputable def coordZeroLM {N : ℕ} (hN : 1 ≤ N) :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] ℝ where
  toFun x := x ⟨0, hN⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma finrank_ker_coordZeroLM {N : ℕ} (hN : 1 ≤ N) :
    Module.finrank ℝ (LinearMap.ker (coordZeroLM hN)) = N - 1 := by
  have hsurj : LinearMap.range (coordZeroLM hN) = ⊤ :=
    eq_top_iff.mpr fun r _ ↦
      ⟨EuclideanSpace.single ⟨0, hN⟩ r, by
        change (EuclideanSpace.single (⟨0, hN⟩ : Fin N) r) ⟨0, hN⟩ = r; simp⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker (coordZeroLM hN)
  rw [hsurj, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrank
  omega

private lemma exists_pos_smul_bound {ι : Type*} {N : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin N) →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (x₀ v : EuclideanSpace ℝ (Fin N)) (hstrict : ∀ k ∈ s, b k < f k x₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ k ∈ s, ε * |f k v| ≤ f k x₀ - b k := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, one_pos, fun _ hk ↦ (Finset.notMem_empty _ hk).elim⟩
  | @insert k s _ ih =>
    obtain ⟨ε₁, hε₁, hbd₁⟩ := ih fun j hj ↦ hstrict j (Finset.mem_insert_of_mem hj)
    have hgap : 0 < f k x₀ - b k := sub_pos.mpr (hstrict k (Finset.mem_insert_self k s))
    have hden : 0 < |f k v| + 1 := by positivity
    let ε₂ : ℝ := (f k x₀ - b k) / (|f k v| + 1)
    refine ⟨min ε₁ ε₂, lt_min hε₁ (div_pos hgap hden), fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)).trans ?_
      dsimp [ε₂]; rw [div_mul_eq_mul_div, div_le_iff₀ hden]; nlinarith
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans (hbd₁ j hjs)

private lemma mem_hRep_perturbation {N : ℕ}
    {ι : Type*} (f : ι → EuclideanSpace ℝ (Fin N) →ₗ[ℝ] ℝ) (b : ι → ℝ)
    {x₀ v : EuclideanSpace ℝ (Fin N)} {ε : ℝ} (hε : 0 < ε)
    (k : ι) (hbd : ε * |f k v| ≤ f k x₀ - b k) :
    b k ≤ f k (x₀ + ε • v) := by
  rw [map_add, map_smul, smul_eq_mul]
  have h2 : -(ε * |f k v|) ≤ ε * f k v := by
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le (f k v)) hε.le
  linarith

private lemma vectorSpan_hRep_eq_ker {N : ℕ} (hN : 1 ≤ N) (c : ℝ)
    {ι : Type*} [Finite ι] (f : ι → EuclideanSpace ℝ (Fin N) →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (P : Set (EuclideanSpace ℝ (Fin N)))
    (hP : P = {x | x ⟨0, hN⟩ = c ∧ ∀ k : ι, b k ≤ f k x})
    {x_int : EuclideanSpace ℝ (Fin N)} (hx : x_int ∈ P) (hstrict : ∀ k : ι, b k < f k x_int) :
    vectorSpan ℝ P = LinearMap.ker (coordZeroLM hN) := by
  rw [hP] at hx ⊢
  refine le_antisymm ?_ fun v hv ↦ ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hxP, y, hyP, rfl⟩
    change (x - y) ⟨0, hN⟩ = 0; simp [hxP.1, hyP.1]
  · let uFin : Finset ι := (Set.toFinite (Set.univ : Set ι)).toFinset
    obtain ⟨ε, hε, hbd⟩ := exists_pos_smul_bound uFin f b x_int v fun k _ ↦ hstrict k
    have hmem : x_int + ε • v ∈ {x : EuclideanSpace ℝ (Fin N) |
        x ⟨0, hN⟩ = c ∧ ∀ k : ι, b k ≤ f k x} :=
      ⟨by simp [hx.1, show v ⟨0, hN⟩ = 0 from hv], fun k ↦
        mem_hRep_perturbation f b hε k
          (hbd k ((Set.Finite.mem_toFinset _).mpr (Set.mem_univ k)))⟩
    have hsub := vsub_mem_vectorSpan ℝ hmem hx
    rw [vsub_eq_sub, add_sub_cancel_left] at hsub
    simpa [inv_smul_smul₀ hε.ne'] using (vectorSpan ℝ _).smul_mem ε⁻¹ hsub

/-- If a finite halfspace intersection `P` in the coordinate hyperplane `{x | x 0 = c}` has a
strictly interior point `x_int` satisfying `b k < f k x_int` for all `k`, then
`Convex.affineDim P = N - 1`. -/
theorem affineDim_hRep_of_strict_interior {N : ℕ} (hN : 1 ≤ N) (c : ℝ)
    {ι : Type*} [Finite ι] (f : ι → EuclideanSpace ℝ (Fin N) →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (P : Set (EuclideanSpace ℝ (Fin N)))
    (hP : P = {x | x ⟨0, hN⟩ = c ∧ ∀ k : ι, b k ≤ f k x})
    {x_int : EuclideanSpace ℝ (Fin N)} (hx : x_int ∈ P) (hstrict : ∀ k : ι, b k < f k x_int) :
    Convex.affineDim P = N - 1 := by
  rw [Convex.affineDim_def, vectorSpan_hRep_eq_ker hN c f b P hP hx hstrict,
    finrank_ker_coordZeroLM hN]

/-- General affine-dimension and facet criterion for a finite halfspace intersection `P` inside
the coordinate hyperplane `{x | x 0 = c}`: if `x₀ ∈ P` is tight on `k₀` and strictly interior to
all other inequalities `k ≠ k₀`, and `x₁ ∈ P` is strict on `k₀`, then `Convex.affineDim P = N - 1`
and `{x ∈ P | f k₀ x = b k₀}` is a `Convex.IsFacet` of `P`. -/
theorem affineDim_and_isFacet_hRep {N : ℕ} (hN : 1 ≤ N) (c : ℝ)
    {ι : Type*} [Finite ι] (f : ι → EuclideanSpace ℝ (Fin N) →ₗ[ℝ] ℝ) (b : ι → ℝ)
    (P : Set (EuclideanSpace ℝ (Fin N)))
    (hP : P = {x | x ⟨0, hN⟩ = c ∧ ∀ k : ι, b k ≤ f k x})
    (k₀ : ι) {x₀ x₁ : EuclideanSpace ℝ (Fin N)}
    (hx₀ : x₀ ∈ P) (htight : f k₀ x₀ = b k₀)
    (hstrict : ∀ k : ι, k ≠ k₀ → b k < f k x₀)
    (hx₁ : x₁ ∈ P) (hgt : b k₀ < f k₀ x₁) :
    Convex.affineDim P = N - 1 ∧ Convex.IsFacet P {x ∈ P | f k₀ x = b k₀} := by
  classical
  have hx₀' : x₀ ⟨0, hN⟩ = c ∧ ∀ k, b k ≤ f k x₀ := by rwa [hP] at hx₀
  have hx₁' : x₁ ⟨0, hN⟩ = c ∧ ∀ k, b k ≤ f k x₁ := by rwa [hP] at hx₁
  let x_int : EuclideanSpace ℝ (Fin N) := (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x₁
  have hint_strict : ∀ k : ι, b k < f k x_int := fun k ↦ by
    dsimp [x_int]; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    by_cases hk : k = k₀
    · subst hk; linarith
    · linarith [hstrict k hk, hx₁'.2 k]
  have hint_mem : x_int ∈ P := by
    rw [hP]
    refine ⟨by dsimp [x_int]; simp [hx₀'.1, hx₁'.1]; ring, fun k ↦ (hint_strict k).le⟩
  have hvP : vectorSpan ℝ P = LinearMap.ker (coordZeroLM hN) :=
    vectorSpan_hRep_eq_ker hN c f b P hP hint_mem hint_strict
  have hdimP : Convex.affineDim P = N - 1 := by
    rw [Convex.affineDim_def, hvP, finrank_ker_coordZeroLM hN]
  let F : Set (EuclideanSpace ℝ (Fin N)) := {x ∈ P | f k₀ x = b k₀}
  have hface : Convex.IsFace P F := fun _ ↦ ⟨(-f k₀).toContinuousLinearMap, by
    ext x
    simp only [F, mem_ofPred_eq, LinearMap.coe_toContinuousLinearMap', LinearMap.neg_apply,
      neg_le_neg_iff]
    refine and_congr_right fun hxP ↦ ⟨fun hxe y hyP ↦ hxe ▸ (hP ▸ hyP).2 k₀, fun hmin ↦
      le_antisymm ((hmin x₀ hx₀).trans htight.le) ((hP ▸ hxP).2 k₀)⟩⟩
  have hvF : vectorSpan ℝ F = LinearMap.ker (coordZeroLM hN) ⊓ LinearMap.ker (f k₀) := by
    refine le_antisymm ?_ ?_
    · rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hxF, y, hyF, rfl⟩
      refine ⟨by change (x - y) ⟨0, hN⟩ = 0; simp [(hP ▸ hxF.1).1, (hP ▸ hyF.1).1],
        by change f k₀ (x - y) = 0; rw [map_sub, hxF.2, hyF.2, sub_self]⟩
    · rintro v ⟨hv0, hvf⟩
      let sFin : Finset ι := ((Set.toFinite (Set.univ : Set ι)).toFinset).erase k₀
      obtain ⟨ε, hε, hbd⟩ := exists_pos_smul_bound sFin f b x₀ v
        fun k hk ↦ hstrict k (Finset.mem_erase.mp hk).1
      have hfk : f k₀ (x₀ + ε • v) = b k₀ := by
        rw [map_add, map_smul, smul_eq_mul, show f k₀ v = 0 from hvf, mul_zero, add_zero, htight]
      have hmem : x₀ + ε • v ∈ F := ⟨hP ▸ ⟨by simp [hx₀'.1, show v ⟨0, hN⟩ = 0 from hv0],
        fun k ↦ if hk : k = k₀ then hk ▸ hfk.ge else mem_hRep_perturbation f b hε k
          (hbd k (Finset.mem_erase.mpr ⟨hk, (Set.Finite.mem_toFinset _).mpr (Set.mem_univ k)⟩))⟩,
        hfk⟩
      have hsub := vsub_mem_vectorSpan ℝ hmem ⟨hx₀, htight⟩
      rw [vsub_eq_sub, add_sub_cancel_left] at hsub
      simpa [inv_smul_smul₀ hε.ne'] using (vectorSpan ℝ F).smul_mem ε⁻¹ hsub
  have hdimF : Convex.affineDim F + 1 = Convex.affineDim P := by
    let H := LinearMap.ker (coordZeroLM hN)
    let g : H →ₗ[ℝ] ℝ := (f k₀).comp H.subtype
    have hdiff_mem : x₁ - x₀ ∈ H := by change (x₁ - x₀) ⟨0, hN⟩ = 0; simp [hx₁'.1, hx₀'.1]
    have hdiff_pos : 0 < g ⟨x₁ - x₀, hdiff_mem⟩ := by
      change 0 < f k₀ (x₁ - x₀); rw [map_sub, htight]; linarith
    have hsurj : LinearMap.range g = ⊤ := eq_top_iff.mpr fun r _ ↦
      ⟨(r / g ⟨x₁ - x₀, hdiff_mem⟩) • ⟨x₁ - x₀, hdiff_mem⟩, by
        rw [map_smul, smul_eq_mul]; exact div_mul_cancel₀ r hdiff_pos.ne'⟩
    have hmap : Submodule.map H.subtype (LinearMap.ker g) = H ⊓ LinearMap.ker (f k₀) := by
      ext v; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype,
        Submodule.mem_inf, g, LinearMap.comp_apply]
      exact ⟨fun ⟨⟨_, hw⟩, hgw, hweq⟩ ↦ hweq ▸ ⟨hw, hgw⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨v, h1⟩, h2, rfl⟩⟩
    have hrank := LinearMap.finrank_range_add_finrank_ker g
    rw [hsurj, finrank_top, Module.finrank_self, ← Submodule.finrank_map_subtype_eq H, hmap]
      at hrank
    rw [Convex.affineDim_def, Convex.affineDim_def, hvF, hvP]; dsimp only [H] at hrank; omega
  exact ⟨hdimP, hface, ⟨x₀, hx₀, htight⟩,
    fun heq ↦ hgt.ne' (heq.symm.subset hx₁).2, hdimF⟩

/-- Linear scaling equivalence taking `completeSkeletonVec n j` to `legVertex a j`. -/
private noncomputable def scaleFromKozlovEquiv {n : ℕ} (a : Fin n → ℝ) (ha : ∀ k : Fin n, 0 < a k) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun k : Fin n ↦ (a k / (n.choose (k.val + 1) : ℝ)) * x k
  map_add' _ _ := by ext k; simp [mul_add]
  map_smul' _ _ := by ext k; simp; ring
  invFun y := WithLp.toLp 2 fun k : Fin n ↦ ((n.choose (k.val + 1) : ℝ) / a k) * y k
  left_inv x := by
    ext k
    have hc : (n.choose (k.val + 1) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos k.isLt)).ne'
    have hak : a k ≠ 0 := (ha k).ne'
    simp; field_simp [hak, hc]
  right_inv y := by
    ext k
    have hc : (n.choose (k.val + 1) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos k.isLt)).ne'
    have hak : a k ≠ 0 := (ha k).ne'
    simp; field_simp [hak, hc]

/-- Halfspace H-description of `rightAngleSimplex a` for any positive leg vector `a` (`1 ≤ n`). -/
theorem mem_rightAngleSimplex_iff {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ}
    (ha : ∀ k : Fin n, 0 < a k) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ rightAngleSimplex a ↔
      x ⟨0, hn⟩ = a ⟨0, hn⟩ ∧
      (∀ j k : Fin n, j.val + 1 = k.val → x k / a k ≤ x j / a j) ∧
      0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  let e := scaleFromKozlovEquiv a ha
  have hcp : ∀ k : Fin n, (n.choose (k.val + 1) : ℝ) ≠ 0 := fun k ↦
    (Nat.cast_pos.mpr (Nat.choose_pos k.isLt)).ne'
  have he_vert : ∀ j : Fin n, e (completeSkeletonVec n j) = legVertex a j := fun j ↦ by
    ext k; simp only [e, scaleFromKozlovEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, completeSkeletonVec_apply, legVertex_apply]
    split_ifs
    · exact div_mul_cancel₀ _ (hcp k)
    · exact mul_zero _
  have hras : rightAngleSimplex a = e '' lymChainSet n := by
    rw [rightAngleSimplex_def, ← convexHull_completeSkeletonVec_eq_lymChainSet hn]
    change convexHull ℝ (Set.range (legVertex a)) = (e.toLinearMap) '' convexHull ℝ _
    rw [e.toLinearMap.image_convexHull]
    refine congrArg (convexHull ℝ) ?_
    ext y; simp only [Set.mem_range, Set.mem_image, LinearEquiv.coe_coe]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨_, ⟨j, rfl⟩, (he_vert j).trans hj⟩,
      fun ⟨_, ⟨j, rfl⟩, hj⟩ ↦ ⟨j, (he_vert j).symm.trans hj⟩⟩
  have hlym : ∀ k : Fin n, lymRatioMap n (e.symm x) k = x k / a k := fun k ↦ by
    simp only [lymRatioMap_apply, e, scaleFromKozlovEquiv, LinearEquiv.coe_symm_mk]
    have hc := hcp k; have hak := (ha k).ne'
    field_simp [hc, hak]
  rw [hras, show x ∈ e '' lymChainSet n ↔ e.symm x ∈ lymChainSet n from
    ⟨by rintro ⟨_, hy, rfl⟩; simpa using hy, fun h ↦ ⟨_, h, e.apply_symm_apply x⟩⟩,
    mem_lymChainSet_iff]
  simp only [hlym]
  constructor
  · rintro ⟨h0, hstep, hlast⟩
    refine ⟨(div_eq_one_iff_eq (ha ⟨0, hn⟩).ne').mp (h0 ⟨0, hn⟩ rfl), hstep, ?_⟩
    exact (div_nonneg_iff.mp
      (hlast ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (Nat.sub_add_cancel hn))).elim
      And.left fun h ↦ ((ha _).not_ge h.2).elim
  · rintro ⟨h0, hstep, hlast⟩
    exact ⟨fun j hj ↦ by rw [show j = ⟨0, hn⟩ from Fin.ext hj, h0, div_self (ha _).ne'], hstep,
      fun j hj ↦ by
        rw [show j = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ from Fin.ext (by dsimp only; omega)]
        exact div_nonneg hlast (ha _).le⟩

/-- Halfspace H-description of `rightAngleSimplex (onesVec n)` (`1 ≤ n`). -/
theorem mem_rightAngleSimplex_onesVec_iff {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ rightAngleSimplex (onesVec n) ↔
      x ⟨0, hn⟩ = 1 ∧
      (∀ j k : Fin n, j.val + 1 = k.val → x k ≤ x j) ∧
      0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  rw [mem_rightAngleSimplex_iff (a := onesVec n) hn (fun _ ↦ one_pos)]; simp [onesVec_apply]

/-- Halfspace H-description of `rightAngleSimplex (kozlovVec n)` (`1 ≤ n`). -/
theorem mem_rightAngleSimplex_kozlovVec_iff {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ rightAngleSimplex (kozlovVec n) ↔
      x ⟨0, hn⟩ = n ∧
      (∀ j k : Fin n, j.val + 1 = k.val →
        x k / (n.choose (k.val + 1) : ℝ) ≤ x j / (n.choose (j.val + 1) : ℝ)) ∧
      0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  rw [mem_rightAngleSimplex_iff (a := kozlovVec n) hn (kozlovVec_pos n)]; simp [kozlovVec_apply]

/-- Minkowski-sum membership characterization for rank-two right-angle polytopes
`rightAnglePolytope a ![0, d] (n + d) hN`. -/
theorem mem_rightAnglePolytope_rankTwo_iff {n d : ℕ} {a : Fin n → ℝ}
    (hN : ∀ i : Fin 2, (![0, d] : Fin 2 → ℕ) i + n ≤ n + d)
    {x : EuclideanSpace ℝ (Fin (n + d))} :
    x ∈ rightAnglePolytope a ![0, d] (n + d) hN ↔
      ∃ y ∈ rightAngleSimplex a, ∃ z ∈ rightAngleSimplex a,
        shiftLinearMap 0 (by omega : 0 + n ≤ n + d) y +
          shiftLinearMap d (by omega : d + n ≤ n + d) z = x := by
  rw [rightAnglePolytope_def, Fin.sum_univ_two, Set.mem_add]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_image]
  exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, h⟩ ↦ ⟨y, hy, z, hz, h⟩,
    fun ⟨y, hy, z, hz, h⟩ ↦ ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, h⟩⟩

private lemma rightAngleSimplex_antitone {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ}
    (ha : ∀ k, 0 < a k) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ rightAngleSimplex a) :
    ∀ {i j : Fin n}, i ≤ j → x j / a j ≤ x i / a i := by
  have hmem := (mem_rightAngleSimplex_iff hn ha).mp hx
  have haux : ∀ m : ℕ, ∀ i j : Fin n, j.val = i.val + m → x j / a j ≤ x i / a i := fun m ↦ by
    induction m with
    | zero => intro i j hij; rw [show i = j from Fin.ext (by omega)]
    | succ m ih =>
      intro i j hij
      exact (hmem.2.1 ⟨i.val + m, by omega⟩ j (by dsimp only; omega)).trans (ih i _ rfl)
  intro i j hij; exact haux (j.val - i.val) i j (by have := Fin.le_def.mp hij; omega)

/-- Every point `x ∈ rightAngleSimplex a` for a positive leg vector `a` satisfies
`0 ≤ x k ≤ a k` coordinatewise. -/
theorem rightAngleSimplex_nonneg_and_le {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℝ}
    (ha : ∀ k, 0 < a k) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ rightAngleSimplex a)
    (k : Fin n) : 0 ≤ x k ∧ x k ≤ a k := by
  have hmem := (mem_rightAngleSimplex_iff hn ha).mp hx
  have hhi : x k / a k ≤ 1 := (rightAngleSimplex_antitone hn ha hx
    (Fin.le_def.mpr (Nat.zero_le _))).trans_eq (by rw [hmem.1, div_self (ha _).ne'])
  have hlo : 0 ≤ x k / a k := (div_nonneg hmem.2.2 (ha _).le).trans
    (rightAngleSimplex_antitone hn ha hx (Fin.le_def.mpr (by dsimp only; omega)))
  exact ⟨(div_nonneg_iff.mp hlo).elim And.left fun h ↦ ((ha k).not_ge h.2).elim,
    (div_le_one (ha k)).mp hhi⟩

/-- Two-coordinate linear functional `x ↦ c₁ * x i₁ + c₂ * x i₂` on `EuclideanSpace ℝ (Fin N)`. -/
@[expose] noncomputable def linCombCoord {N : ℕ} (c₁ : ℝ) (i₁ : Fin N) (c₂ : ℝ) (i₂ : Fin N) :
    EuclideanSpace ℝ (Fin N) →ₗ[ℝ] ℝ where
  toFun x := c₁ * x i₁ + c₂ * x i₂
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp; ring

/-- Coordinate evaluation of `linCombCoord`. -/
@[simp] theorem linCombCoord_apply {N : ℕ} (c₁ : ℝ) (i₁ : Fin N) (c₂ : ℝ) (i₂ : Fin N)
    (x : EuclideanSpace ℝ (Fin N)) :
    linCombCoord c₁ i₁ c₂ i₂ x = c₁ * x i₁ + c₂ * x i₂ := rfl

/-- Coordinate evaluation of `shiftLinearMap 0 h` into `Fin (n + d)`. -/
theorem shift0_apply {n d : ℕ} (h : 0 + n ≤ n + d)
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin (n + d)) :
    shiftLinearMap 0 h y j = if hj : j.val < n then y ⟨j.val, hj⟩ else 0 := by
  rw [shiftLinearMap_apply]
  by_cases hj : j.val < n
  · rw [dite_eq_left ⟨Nat.zero_le _, by omega⟩, dite_eq_left hj]; rfl
  · rw [dite_eq_right (by omega), dite_eq_right hj]

/-- Coordinate evaluation of `shiftLinearMap d h` into `Fin (n + d)`. -/
theorem shiftd_apply {n d : ℕ} (h : d + n ≤ n + d)
    (z : EuclideanSpace ℝ (Fin n)) (j : Fin (n + d)) :
    shiftLinearMap d h z j = if hj : d ≤ j.val then z ⟨j.val - d, by omega⟩ else 0 := by
  rw [shiftLinearMap_apply]
  by_cases hj : d ≤ j.val
  · rw [dite_eq_left ⟨hj, by have := j.isLt; omega⟩, dite_eq_left hj]
  · rw [dite_eq_right (by omega), dite_eq_right hj]

/-- Coordinate evaluation of `shiftLinearMap 0 h0 y + shiftLinearMap d hd z` in `Fin (n + d)`. -/
theorem rankTwo_add_apply {n d : ℕ} (h0 : 0 + n ≤ n + d) (hd : d + n ≤ n + d)
    (y z : EuclideanSpace ℝ (Fin n)) (j : Fin (n + d)) :
    (shiftLinearMap 0 h0 y + shiftLinearMap d hd z) j =
      (if h1 : j.val < n then y ⟨j.val, h1⟩ else 0) +
      (if h2 : d ≤ j.val then z ⟨j.val - d, by omega⟩ else 0) := by
  rw [WithLp.ofLp_add, Pi.add_apply, shift0_apply, shiftd_apply]

end GeneralHelpers

/-! ### 2. All-Ones Rank-Two H-Representation and Facets (`conj-ones-hrep`) -/

section OnesRankTwo

/-- Explicit H-representation of the rank-two all-ones right-angle polytope (`conj-ones-hrep`),
with `0`-based indices on `Fin (n + d)` (corresponding to `1`-based `x_1, ..., x_{n+d}`). -/
def onesRankTwoHRep (n d : ℕ) : Set (EuclideanSpace ℝ (Fin (n + d))) :=
  {x | (∀ h0 : 0 < n + d, x ⟨0, h0⟩ = 1) ∧
    (∀ (k : Fin (n + d)) (hk : k.val + 1 < d), x ⟨k.val + 1, by omega⟩ ≤ x k) ∧
    (∀ (hd1 : 1 ≤ d) (hd : d < n + d),
      x ⟨d, hd⟩ ≤ x ⟨d - 1, by omega⟩ + 1 ∧ 1 ≤ x ⟨d, hd⟩) ∧
    (∀ (k : Fin (n + d)), d ≤ k.val → ∀ (hk : k.val + 1 < n + d), x ⟨k.val + 1, hk⟩ ≤ x k) ∧
    (∀ hn : n < n + d, x ⟨n, hn⟩ ≤ 1) ∧
    (∀ hN : 1 ≤ n + d, 0 ≤ x ⟨n + d - 1, Nat.sub_lt hN zero_lt_one⟩)}

/-- Membership characterization for `onesRankTwoHRep n d`. -/
theorem mem_onesRankTwoHRep_iff {n d : ℕ} {x : EuclideanSpace ℝ (Fin (n + d))} :
    x ∈ onesRankTwoHRep n d ↔
      (∀ h0 : 0 < n + d, x ⟨0, h0⟩ = 1) ∧
      (∀ (k : Fin (n + d)) (hk : k.val + 1 < d), x ⟨k.val + 1, by omega⟩ ≤ x k) ∧
      (∀ (hd1 : 1 ≤ d) (hd : d < n + d),
        x ⟨d, hd⟩ ≤ x ⟨d - 1, by omega⟩ + 1 ∧ 1 ≤ x ⟨d, hd⟩) ∧
      (∀ (k : Fin (n + d)), d ≤ k.val → ∀ (hk : k.val + 1 < n + d), x ⟨k.val + 1, hk⟩ ≤ x k) ∧
      (∀ hn : n < n + d, x ⟨n, hn⟩ ≤ 1) ∧
      (∀ hN : 1 ≤ n + d, 0 ≤ x ⟨n + d - 1, Nat.sub_lt hN zero_lt_one⟩) := Iff.rfl

/-- **Unconditional proof of `conj-ones-hrep`**: for `2 ≤ n` and `1 ≤ d ≤ n - 1`,
`rightAnglePolytope (onesVec n) ![0, d] (n + d) hN = onesRankTwoHRep n d`. -/
theorem rightAnglePolytope_onesVec_eq_hRep {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1)
    (hN : ∀ i : Fin 2, (![0, d] : Fin 2 → ℕ) i + n ≤ n + d) :
    rightAnglePolytope (onesVec n) ![0, d] (n + d) hN = onesRankTwoHRep n d := by
  have hn1 : 1 ≤ n := by omega
  ext x; rw [mem_rightAnglePolytope_rankTwo_iff, mem_onesRankTwoHRep_iff]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    have hy' := (mem_rightAngleSimplex_onesVec_iff hn1).mp hy
    have hz' := (mem_rightAngleSimplex_onesVec_iff hn1).mp hz
    have hyb := fun k ↦ rightAngleSimplex_nonneg_and_le hn1 (fun _ ↦ one_pos) hy k
    have hzb := fun k ↦ rightAngleSimplex_nonneg_and_le hn1 (fun _ ↦ one_pos) hz k
    refine ⟨fun h0 ↦ ?_, fun k hk ↦ ?_, fun _ hd ↦ ?_, fun k hkd hkn ↦ ?_, fun hnn ↦ ?_,
      fun hN1 ↦ ?_⟩
    · rw [rankTwo_add_apply, dite_eq_left (by dsimp only; omega),
        dite_eq_right (by dsimp only; omega), add_zero]; exact hy'.1
    · rw [rankTwo_add_apply, rankTwo_add_apply, dite_eq_left (by dsimp only; omega),
        dite_eq_right (by dsimp only; omega), dite_eq_left (by omega),
        dite_eq_right (by omega), add_zero, add_zero]
      exact hy'.2.1 ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ rfl
    · rw [rankTwo_add_apply, rankTwo_add_apply, dite_eq_left (by dsimp only; omega),
        dite_eq_left (le_refl d), dite_eq_left (by dsimp only; omega),
        dite_eq_right (by dsimp only; omega), add_zero,
        show z ⟨d - d, by omega⟩ = 1 by simpa [Nat.sub_self] using hz'.1]
      have hy_step := hy'.2.1 ⟨d - 1, by omega⟩ ⟨d, by omega⟩ (by dsimp only; omega)
      exact ⟨by linarith, by linarith [(hyb ⟨d, by omega⟩).1]⟩
    · rw [rankTwo_add_apply, rankTwo_add_apply]
      have hzs := hz'.2.1 ⟨k.val - d, by omega⟩ ⟨k.val + 1 - d, by omega⟩ (by dsimp only; omega)
      by_cases hkn1 : k.val + 1 < n
      · rw [dite_eq_left (by dsimp only; omega), dite_eq_left (by dsimp only; omega),
          dite_eq_left (by omega), dite_eq_left hkd]
        exact add_le_add (hy'.2.1 ⟨k.val, by omega⟩ ⟨k.val + 1, hkn1⟩ rfl) hzs
      · by_cases hkn0 : k.val < n
        · rw [dite_eq_right (by dsimp only; omega), dite_eq_left (by dsimp only; omega),
            dite_eq_left hkn0, dite_eq_left hkd, zero_add]
          linarith [(hyb ⟨k.val, hkn0⟩).1, hzs]
        · rw [dite_eq_right (by dsimp only; omega), dite_eq_left (by dsimp only; omega),
            dite_eq_right hkn0, dite_eq_left hkd, zero_add, zero_add]; exact hzs
    · rw [rankTwo_add_apply, dite_eq_right (lt_irrefl n), dite_eq_left (by dsimp only; omega),
        zero_add]; exact (hzb ⟨n - d, by omega⟩).2
    · rw [rankTwo_add_apply, dite_eq_right (by dsimp only; omega),
        dite_eq_left (by dsimp only; omega), zero_add,
        show (⟨n + d - 1 - d, by omega⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn1 zero_lt_one⟩ from
          Fin.ext (by dsimp only; omega)]
      exact hz'.2.2
  · rintro ⟨hx0, hblk1, hbump, hchain, hcap, hlast⟩
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun k : Fin n ↦
      if k.val < d then x ⟨k.val, by omega⟩ else max 0 (x ⟨k.val, by omega⟩ - 1)
    let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun s : Fin n ↦
      if s.val < n - d then min 1 (x ⟨d + s.val, by omega⟩) else x ⟨d + s.val, by omega⟩
    have hxd_ge : 1 ≤ x ⟨d, by omega⟩ := (hbump hd1 (by omega)).2
    have hxn_le : x ⟨n, by omega⟩ ≤ 1 := hcap (by omega)
    refine ⟨y, (mem_rightAngleSimplex_onesVec_iff hn1).mpr ⟨?_, ?_, ?_⟩,
      z, (mem_rightAngleSimplex_onesVec_iff hn1).mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [y, show (0 : ℕ) < d by omega, ite_true]; exact hx0 (by omega)
    · intro j k hjk; simp only [y]
      by_cases hk : k.val < d
      · rw [ite_eq_left hk, ite_eq_left (by omega : j.val < d)]
        simpa [hjk] using hblk1 ⟨j.val, by omega⟩ (by dsimp only; omega)
      · by_cases hj : j.val < d
        · rw [ite_eq_right hk, ite_eq_left hj]
          have h1 := (hbump hd1 (by omega)).1
          have h2 : x ⟨k.val, by omega⟩ = x ⟨d, by omega⟩ :=
            congrArg x.ofLp (Fin.ext (by dsimp only; omega))
          have h3 : x ⟨j.val, by omega⟩ = x ⟨d - 1, by omega⟩ :=
            congrArg x.ofLp (Fin.ext (by dsimp only; omega))
          exact max_le (by linarith) (by linarith)
        · rw [ite_eq_right hk, ite_eq_right hj]
          have hstep := hchain ⟨j.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
          exact max_le_max_left 0 (sub_le_sub_right (by simpa [hjk] using hstep) 1)
    · simp only [y, show ¬ (n - 1 < d) by omega, ite_false]; exact le_max_left 0 _
    · simp only [z, show (0 : ℕ) < n - d by omega, ite_true, add_zero]; exact min_eq_left hxd_ge
    · intro j k hjk; simp only [z]
      have hstep : x ⟨d + k.val, by omega⟩ ≤ x ⟨d + j.val, by omega⟩ := by
        simpa [← hjk, Nat.add_assoc] using
          hchain ⟨d + j.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      by_cases hk : k.val < n - d
      · rw [ite_eq_left hk, ite_eq_left (by omega : j.val < n - d)]
        exact min_le_min_left 1 hstep
      · by_cases hj : j.val < n - d
        · rw [ite_eq_right hk, ite_eq_left hj]
          have h1 : x ⟨d + k.val, by omega⟩ ≤ 1 := by
            simpa [show (⟨d + k.val, by omega⟩ : Fin (n + d)) = ⟨n, by omega⟩ from
              Fin.ext (by dsimp only; omega)] using hxn_le
          exact le_min h1 hstep
        · rw [ite_eq_right hk, ite_eq_right hj]; exact hstep
    · simp only [z, show ¬ (n - 1 < n - d) by omega, ite_false]
      rw [show (⟨d + (n - 1), by omega⟩ : Fin (n + d)) =
        ⟨n + d - 1, Nat.sub_lt (by omega) zero_lt_one⟩ from Fin.ext (by dsimp only; omega)]
      exact hlast (by omega)
    · ext j; rw [rankTwo_add_apply]
      by_cases hj1 : j.val < d
      · rw [dite_eq_left (by omega), dite_eq_right (by omega), add_zero]
        change (if j.val < d then _ else _) = x j; rw [ite_eq_left hj1]
      · by_cases hj2 : j.val < n
        · rw [dite_eq_left hj2, dite_eq_left (by omega)]
          change (if j.val < d then _ else _) + (if j.val - d < n - d then _ else _) = x j
          rw [ite_eq_right hj1, ite_eq_left (by omega),
            show (⟨d + (j.val - d), by omega⟩ : Fin (n + d)) = j from
              Fin.ext (by dsimp only; omega)]
          rcases le_total (x j) 1 with h | h
          · rw [max_eq_left (by linarith), min_eq_right h, zero_add]
          · rw [max_eq_right (by linarith), min_eq_left h]; ring
        · rw [dite_eq_right hj2, dite_eq_left (by omega), zero_add]
          change (if j.val - d < n - d then _ else _) = x j
          rw [ite_eq_right (by omega)]; exact congrArg x.ofLp (Fin.ext (by dsimp only; omega))

/-- Index type for the `n + d + 2` inequalities of `onesRankTwoHRep n d`:
- `blk1 k` (`k : Fin (d - 1)`): `x k - x (k + 1) ≥ 0` (`1 ≤ k + 1 < d`),
- `bump`: `x (d - 1) - x d ≥ -1`,
- `entry`: `x d ≥ 1`,
- `chain k` (`k : Fin (n - 1)`): `x (d + k) - x (d + k + 1) ≥ 0`,
- `cap`: `-x n ≥ -1`,
- `last`: `x (n + d - 1) ≥ 0`. -/
inductive OnesFacetIdx (n d : ℕ) : Type
  | blk1 (k : Fin (d - 1)) | bump | entry | chain (k : Fin (n - 1)) | cap | last
  deriving DecidableEq

/-- Explicit equivalence between `OnesFacetIdx n d` and a finite disjoint sum. -/
def onesFacetIdxEquiv (n d : ℕ) :
    OnesFacetIdx n d ≃ (Fin (d - 1) ⊕ Unit ⊕ Unit ⊕ Fin (n - 1) ⊕ Unit ⊕ Unit) where
  toFun
    | .blk1 k => .inl k
    | .bump => .inr (.inl ())
    | .entry => .inr (.inr (.inl ()))
    | .chain k => .inr (.inr (.inr (.inl k)))
    | .cap => .inr (.inr (.inr (.inr (.inl ()))))
    | .last => .inr (.inr (.inr (.inr (.inr ()))))
  invFun
    | .inl k => .blk1 k
    | .inr (.inl ()) => .bump
    | .inr (.inr (.inl ())) => .entry
    | .inr (.inr (.inr (.inl k))) => .chain k
    | .inr (.inr (.inr (.inr (.inl ())))) => .cap
    | .inr (.inr (.inr (.inr (.inr ())))) => .last
  left_inv i := by cases i <;> rfl
  right_inv s := by rcases s with _ | ⟨⟩ | ⟨⟩ | _ | ⟨⟩ | ⟨⟩ <;> rfl

/-- `Fintype` instance for `OnesFacetIdx n d`. -/
instance instFintypeOnesFacetIdx (n d : ℕ) : Fintype (OnesFacetIdx n d) :=
  Fintype.ofEquiv _ (onesFacetIdxEquiv n d).symm

/-- Exact cardinality of `OnesFacetIdx n d` (`conj-ones-hrep`): `n + d + 2` for `1 ≤ n` and
`1 ≤ d` (including `d = 1`, where `blk1` is empty). -/
theorem card_onesFacetIdx {n d : ℕ} (hn : 1 ≤ n) (hd1 : 1 ≤ d) :
    Fintype.card (OnesFacetIdx n d) = n + d + 2 := by
  rw [Fintype.card_congr (onesFacetIdxEquiv n d)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

/-- Exact cardinality of the irredundant facet index set when `n - d = 1` (`m = 1`):
`n + d + 1` for `2 ≤ n` and `1 ≤ d` (including `n = 2, d = 1`). -/
theorem card_onesFacetIdx_overlap_one {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) :
    Fintype.card {i : OnesFacetIdx n d // i ≠ .chain ⟨0, by omega⟩} = n + d + 1 := by
  rw [Fintype.card_subtype_compl, card_onesFacetIdx (by omega) hd1, Fintype.card_unique]
  omega

/-- Linear functional for each inequality of `onesRankTwoHRep n d`. -/
noncomputable def onesFacetLM {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (_hd2 : d ≤ n - 1) :
    OnesFacetIdx n d → EuclideanSpace ℝ (Fin (n + d)) →ₗ[ℝ] ℝ
  | .blk1 k => linCombCoord 1 ⟨k.val, by omega⟩ (-1) ⟨k.val + 1, by omega⟩
  | .bump => linCombCoord 1 ⟨d - 1, by omega⟩ (-1) ⟨d, by omega⟩
  | .entry => linCombCoord 1 ⟨d, by omega⟩ 0 ⟨0, by omega⟩
  | .chain k => linCombCoord 1 ⟨d + k.val, by omega⟩ (-1) ⟨d + k.val + 1, by omega⟩
  | .cap => linCombCoord (-1) ⟨n, by omega⟩ 0 ⟨0, by omega⟩
  | .last => linCombCoord 1 ⟨n + d - 1, by omega⟩ 0 ⟨0, by omega⟩

/-- Right-hand lower bound for each inequality of `onesRankTwoHRep n d`. -/
def onesFacetBound (n d : ℕ) : OnesFacetIdx n d → ℝ
  | .blk1 _ => 0 | .bump => -1 | .entry => 1 | .chain _ => 0 | .cap => -1 | .last => 0

private lemma onesRankTwoHRep_eq_indexed {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1) :
    onesRankTwoHRep n d =
      {x : EuclideanSpace ℝ (Fin (n + d)) |
        x ⟨0, by omega⟩ = 1 ∧
        ∀ i : OnesFacetIdx n d, onesFacetBound n d i ≤ onesFacetLM hn hd1 hd2 i x} := by
  ext x; rw [mem_onesRankTwoHRep_iff]; simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨hx0, hblk1, hbump, hchain, hcap, hlast⟩
    refine ⟨hx0 (by omega), fun i ↦ ?_⟩
    cases i with
    | blk1 k =>
      simp only [onesFacetBound, onesFacetLM, linCombCoord_apply]
      linarith [hblk1 ⟨k.val, by omega⟩ (by dsimp only; omega)]
    | bump =>
      simp only [onesFacetBound, onesFacetLM, linCombCoord_apply]
      linarith [(hbump hd1 (by omega)).1]
    | entry =>
      simp only [onesFacetBound, onesFacetLM, linCombCoord_apply]
      linarith [(hbump hd1 (by omega)).2]
    | chain k =>
      simp only [onesFacetBound, onesFacetLM, linCombCoord_apply]
      linarith [hchain ⟨d + k.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
    | cap =>
      simp only [onesFacetBound, onesFacetLM, linCombCoord_apply]; linarith [hcap (by omega)]
    | last =>
      simp only [onesFacetBound, onesFacetLM, linCombCoord_apply]; linarith [hlast (by omega)]
  · rintro ⟨hx0, hall⟩
    refine ⟨fun _ ↦ hx0, fun k hk ↦ ?_, fun _ _ ↦ ⟨?_, ?_⟩, fun k hkd hkn ↦ ?_, fun _ ↦ ?_,
      fun _ ↦ ?_⟩
    · have h := hall (.blk1 ⟨k.val, by omega⟩)
      simp only [onesFacetBound, onesFacetLM, linCombCoord_apply] at h; linarith
    · have h := hall .bump
      simp only [onesFacetBound, onesFacetLM, linCombCoord_apply] at h; linarith
    · have h := hall .entry
      simp only [onesFacetBound, onesFacetLM, linCombCoord_apply] at h; linarith
    · have h := hall (.chain ⟨k.val - d, by omega⟩)
      simp only [onesFacetBound, onesFacetLM, linCombCoord_apply] at h
      rw [show (⟨d + (k.val - d), by omega⟩ : Fin (n + d)) = k from Fin.ext (by dsimp only; omega),
        show (⟨d + (k.val - d) + 1, by omega⟩ : Fin (n + d)) = ⟨k.val + 1, by omega⟩ from
          Fin.ext (by dsimp only; omega)] at h
      linarith
    · have h := hall .cap
      simp only [onesFacetBound, onesFacetLM, linCombCoord_apply] at h; linarith
    · have h := hall .last
      simp only [onesFacetBound, onesFacetLM, linCombCoord_apply] at h; linarith

/-- Blockwise step-profile point of `EuclideanSpace ℝ (Fin (n + d))` for all-ones facet tests. -/
private noncomputable def onesBlockPt (n d : ℕ) (a b : ℝ) (δ : ℕ → ℝ) :
    EuclideanSpace ℝ (Fin (n + d)) :=
  WithLp.toLp 2 fun j : Fin (n + d) ↦
    if j.val < d then 1 - ∑ t ∈ Finset.range j.val, δ t
    else if j.val < n then a - ∑ t ∈ Finset.range (j.val - d), δ (d + t)
    else b - ∑ t ∈ Finset.range (j.val - n), δ (n + t)

private lemma onesBlockPt_eval {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1)
    (a b : ℝ) (δ : ℕ → ℝ) :
    onesBlockPt n d a b δ ⟨0, by omega⟩ = 1 ∧
    (∀ i : OnesFacetIdx n d,
      onesFacetLM hn hd1 hd2 i (onesBlockPt n d a b δ) - onesFacetBound n d i =
        match i with
        | .blk1 k => δ k.val
        | .bump => 2 - ∑ t ∈ Finset.range (d - 1), δ t - a
        | .entry => a - 1
        | .chain k =>
          if d + k.val + 1 = n then a - ∑ t ∈ Finset.range k.val, δ (d + t) - b
          else δ (d + k.val)
        | .cap => 1 - b
        | .last => b - ∑ t ∈ Finset.range (d - 1), δ (n + t)) := by
  refine ⟨by simp [onesBlockPt, show (0 : ℕ) < d by omega], fun i ↦ ?_⟩
  cases i with
  | blk1 k =>
    simp only [onesFacetLM, onesFacetBound, linCombCoord_apply, onesBlockPt,
      show k.val < d by omega, show k.val + 1 < d by omega, ite_true, Finset.sum_range_succ]; ring
  | bump =>
    simp only [onesFacetLM, onesFacetBound, linCombCoord_apply, onesBlockPt,
      show d - 1 < d by omega, show ¬ (d < d) by omega, show d < n by omega, ite_true, ite_false,
      Nat.sub_self, Finset.range_zero, Finset.sum_empty, sub_zero]; ring
  | entry =>
    simp only [onesFacetLM, onesFacetBound, linCombCoord_apply, onesBlockPt,
      show ¬ (d < d) by omega, show d < n by omega, ite_true, ite_false, Nat.sub_self,
      Finset.range_zero, Finset.sum_empty, sub_zero]; ring
  | chain k =>
    simp only [onesFacetLM, onesFacetBound, linCombCoord_apply, onesBlockPt,
      show ¬ (d + k.val < d) by omega, show ¬ (d + k.val + 1 < d) by omega, ite_false]
    rcases lt_trichotomy (d + k.val + 1) n with hlt | heq | hgt
    · rw [ite_eq_left (by omega : d + k.val < n), ite_eq_left hlt, ite_eq_right (by omega),
        show d + k.val - d = k.val by omega, show d + k.val + 1 - d = k.val + 1 by omega,
        Finset.sum_range_succ]; ring
    · rw [ite_eq_left (by omega : d + k.val < n), ite_eq_right (by omega : ¬ (d + k.val + 1 < n)),
        ite_eq_left heq, show d + k.val - d = k.val by omega, show d + k.val + 1 - n = 0 by omega,
        Finset.range_zero, Finset.sum_empty, sub_zero]; ring
    · rw [ite_eq_right (by omega : ¬ (d + k.val < n)),
        ite_eq_right (by omega : ¬ (d + k.val + 1 < n)), ite_eq_right (by omega),
        show d + k.val + 1 - n = (d + k.val - n) + 1 by omega, Finset.sum_range_succ,
        show n + (d + k.val - n) = d + k.val by omega]; ring
  | cap =>
    simp only [onesFacetLM, onesFacetBound, linCombCoord_apply, onesBlockPt,
      show ¬ (n < d) by omega, show ¬ (n < n) by omega, ite_false, Nat.sub_self,
      Finset.range_zero, Finset.sum_empty, sub_zero]; ring
  | last =>
    simp only [onesFacetLM, onesFacetBound, linCombCoord_apply, onesBlockPt,
      show ¬ (n + d - 1 < d) by omega, show ¬ (n + d - 1 < n) by omega, ite_false,
      show n + d - 1 - n = d - 1 by omega]; ring

private lemma ones_strict_interior {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1) :
    ∃ x ∈ onesRankTwoHRep n d,
      ∀ i : OnesFacetIdx n d, onesFacetBound n d i < onesFacetLM hn hd1 hd2 i x := by
  let ε : ℝ := 1 / (4 * ((n + d : ℝ) + 8))
  have hε : 0 < ε := by positivity
  have hsum : ∀ s : ℕ, s ≤ n + d → (s : ℝ) * ε < 1 / 4 := fun s hs ↦ by
    dsimp [ε]; rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    have : (s : ℝ) ≤ (n + d : ℝ) := by exact_mod_cast hs
    linarith
  have hev := onesBlockPt_eval hn hd1 hd2 (3 / 2) (1 / 2) (fun _ ↦ ε)
  have hstr : ∀ i : OnesFacetIdx n d,
      onesFacetBound n d i <
        onesFacetLM hn hd1 hd2 i (onesBlockPt n d (3 / 2) (1 / 2) (fun _ ↦ ε)) := fun i ↦ by
    have hi := hev.2 i
    cases i with
    | blk1 _ | entry | cap => dsimp only at hi; linarith
    | bump | last =>
      dsimp only at hi; simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hi
      linarith [hsum (d - 1) (by omega)]
    | chain k =>
      dsimp only at hi; split_ifs at hi
      · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hi
        linarith [hsum k.val (by omega)]
      · linarith
  exact ⟨_, by rw [onesRankTwoHRep_eq_indexed hn hd1 hd2]; exact ⟨hev.1, fun i ↦ (hstr i).le⟩, hstr⟩

/-- Affine dimension of `rightAnglePolytope (onesVec n) ![0, d] (n + d) hN` is `n + d - 1`
(`conj-ones-hrep`). -/
theorem affineDim_rightAnglePolytope_onesVec {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hd2 : d ≤ n - 1) (hN : ∀ i : Fin 2, (![0, d] : Fin 2 → ℕ) i + n ≤ n + d) :
    Convex.affineDim (rightAnglePolytope (onesVec n) ![0, d] (n + d) hN) = n + d - 1 := by
  rw [rightAnglePolytope_onesVec_eq_hRep hn hd1 hd2 hN]
  obtain ⟨x, hx, hstr⟩ := ones_strict_interior hn hd1 hd2
  exact affineDim_hRep_of_strict_interior (by omega) 1 (onesFacetLM hn hd1 hd2)
    (onesFacetBound n d) (onesRankTwoHRep n d) (onesRankTwoHRep_eq_indexed hn hd1 hd2) hx hstr

private lemma exists_tight_ones {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1)
    (i₀ : OnesFacetIdx n d) (hnot : ¬ (n - d = 1 ∧ i₀ = .chain ⟨0, by omega⟩)) :
    ∃ x₀ ∈ onesRankTwoHRep n d,
      onesFacetLM hn hd1 hd2 i₀ x₀ = onesFacetBound n d i₀ ∧
      ∀ i : OnesFacetIdx n d, i ≠ i₀ →
        onesFacetBound n d i < onesFacetLM hn hd1 hd2 i x₀ := by
  let ε : ℝ := 1 / (4 * ((n + d : ℝ) + 8))
  have hε : 0 < ε := by positivity
  have hsum : ∀ (s : ℕ) (δ : ℕ → ℝ), s ≤ n + d → (∀ t, δ t ≤ ε) →
      ∑ t ∈ Finset.range s, δ t < 1 / 4 := fun s δ hs hle ↦ by
    calc ∑ t ∈ Finset.range s, δ t
        ≤ ∑ _t ∈ Finset.range s, ε := Finset.sum_le_sum fun t _ ↦ hle t
      _ = (s : ℝ) * ε := by simp
      _ < 1 / 4 := by
        dsimp [ε]; rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
        have : (s : ℝ) ≤ (n + d : ℝ) := by exact_mod_cast hs
        linarith
  have hpack : ∀ (a b : ℝ) (δ : ℕ → ℝ),
      onesFacetLM hn hd1 hd2 i₀ (onesBlockPt n d a b δ) - onesFacetBound n d i₀ = 0 →
      (∀ i ≠ i₀,
        0 < onesFacetLM hn hd1 hd2 i (onesBlockPt n d a b δ) - onesFacetBound n d i) →
      ∃ x₀ ∈ onesRankTwoHRep n d, onesFacetLM hn hd1 hd2 i₀ x₀ = onesFacetBound n d i₀ ∧
        ∀ i ≠ i₀, onesFacetBound n d i < onesFacetLM hn hd1 hd2 i x₀ := fun a b δ h0 hpos ↦ by
    have h0' := sub_eq_zero.mp h0
    have hp : ∀ i ≠ i₀,
        onesFacetBound n d i < onesFacetLM hn hd1 hd2 i (onesBlockPt n d a b δ) :=
      fun i hi ↦ sub_pos.mp (hpos i hi)
    refine ⟨_, ?_, h0', hp⟩
    rw [onesRankTwoHRep_eq_indexed hn hd1 hd2]
    exact ⟨(onesBlockPt_eval hn hd1 hd2 a b δ).1,
      fun i ↦ if hi : i = i₀ then hi ▸ h0'.ge else (hp i hi).le⟩
  have hconst_pos : ∀ (a b : ℝ) (δ : ℕ → ℝ), (∀ t, δ t ≤ ε) →
      (∀ k : Fin (d - 1), i₀ ≠ .blk1 k → 0 < δ k.val) →
      (i₀ ≠ .bump → a < 7 / 4) → (i₀ ≠ .entry → 1 < a) →
      (∀ k : Fin (n - 1), i₀ ≠ .chain k → d + k.val + 1 ≠ n → 0 < δ (d + k.val)) →
      (i₀ ≠ .cap → b < 1) → (i₀ ≠ .last → ∑ t ∈ Finset.range (d - 1), δ (n + t) < b) →
      (b + 1 / 4 < a) →
      ∀ i ≠ i₀, 0 < onesFacetLM hn hd1 hd2 i (onesBlockPt n d a b δ) - onesFacetBound n d i :=
    fun a b δ hle hb1 hbu hen hch hca hla hba i hi ↦ by
      rw [(onesBlockPt_eval hn hd1 hd2 a b δ).2]
      cases i with
      | blk1 k => exact hb1 k hi.symm
      | bump => dsimp only; linarith [hbu hi.symm, hsum (d - 1) δ (by omega) hle]
      | entry => dsimp only; linarith [hen hi.symm]
      | chain k =>
        dsimp only; split_ifs with hmk
        · linarith [hsum k.val (fun t ↦ δ (d + t)) (by omega) fun t ↦ hle _]
        · exact hch k hi.symm hmk
      | cap => dsimp only; linarith [hca hi.symm]
      | last => dsimp only; linarith [hla hi.symm]
  have hs1 : ∑ _t ∈ Finset.range (d - 1), ε < 1 / 4 :=
    hsum (d - 1) (fun _ ↦ ε) (by omega) fun _ ↦ le_rfl
  cases i₀ with
  | blk1 k₀ =>
    let δ : ℕ → ℝ := fun t ↦ if t = k₀.val then 0 else ε
    have hδle : ∀ t, δ t ≤ ε := fun t ↦ by dsimp [δ]; split_ifs <;> linarith
    refine hpack (3 / 2) (1 / 2) δ (by rw [(onesBlockPt_eval hn hd1 hd2 _ _ δ).2]; simp [δ])
      (hconst_pos (3 / 2) (1 / 2) δ hδle
        (fun k hk ↦ by
          dsimp [δ]; rw [ite_eq_right fun h ↦ hk (congrArg _ (Fin.ext h.symm))]; exact hε)
        (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
        (fun k _ _ ↦ by dsimp [δ]; rw [ite_eq_right (by omega)]; exact hε)
        (fun _ ↦ by norm_num)
        (fun _ ↦ by linarith [hsum (d - 1) (fun t ↦ δ (n + t)) (by omega) fun t ↦ hδle _])
        (by norm_num))
  | bump =>
    let a : ℝ := 2 - ∑ _t ∈ Finset.range (d - 1), ε
    exact hpack a (1 / 2) (fun _ ↦ ε)
      (by rw [(onesBlockPt_eval hn hd1 hd2 a (1 / 2) _).2]; dsimp [a]; ring)
      (hconst_pos a (1 / 2) _ (fun _ ↦ le_rfl) (fun _ _ ↦ hε) (fun h ↦ (h rfl).elim)
        (fun _ ↦ by dsimp [a]; linarith) (fun _ _ _ ↦ hε) (fun _ ↦ by norm_num)
        (fun _ ↦ by linarith) (by dsimp [a]; linarith))
  | entry =>
    exact hpack 1 (1 / 2) (fun _ ↦ ε)
      (by rw [(onesBlockPt_eval hn hd1 hd2 1 (1 / 2) _).2]; dsimp only; ring)
      (hconst_pos 1 (1 / 2) _ (fun _ ↦ le_rfl) (fun _ _ ↦ hε) (fun _ ↦ by norm_num)
        (fun h ↦ (h rfl).elim) (fun _ _ _ ↦ hε) (fun _ ↦ by norm_num)
        (fun _ ↦ by linarith) (by norm_num))
  | chain k₀ =>
    by_cases hmid : d + k₀.val + 1 = n
    · have hkpos : 1 ≤ k₀.val := by
        by_contra h0
        exact hnot ⟨by omega, congrArg OnesFacetIdx.chain (Fin.ext (by dsimp only; omega))⟩
      let δ : ℕ → ℝ := fun t ↦ if d ≤ t ∧ t < n - 1 then 1 / (2 * (k₀.val : ℝ)) else ε
      have hδpos : ∀ t, 0 < δ t := fun t ↦ by
        dsimp [δ]; split_ifs
        · have : (0 : ℝ) < (k₀.val : ℝ) := by exact_mod_cast hkpos
          positivity
        · exact hε
      have hsum_k0 : ∑ t ∈ Finset.range k₀.val, δ (d + t) = 1 / 2 := by
        have hkR : (0 : ℝ) < (k₀.val : ℝ) := by exact_mod_cast hkpos
        calc ∑ t ∈ Finset.range k₀.val, δ (d + t)
            = ∑ _t ∈ Finset.range k₀.val, (1 / (2 * (k₀.val : ℝ))) :=
              Finset.sum_congr rfl fun t ht ↦ by
                have := Finset.mem_range.mp ht; dsimp [δ]; rw [ite_eq_left ⟨by omega, by omega⟩]
          _ = 1 / 2 := by simp; field_simp [hkR.ne']
      have hsr : ∑ t ∈ Finset.range (d - 1), δ t = ∑ _t ∈ Finset.range (d - 1), ε :=
        Finset.sum_congr rfl fun t ht ↦ by
          have := Finset.mem_range.mp ht; dsimp [δ]; rw [ite_eq_right (by omega)]
      have hsn : ∑ t ∈ Finset.range (d - 1), δ (n + t) = ∑ _t ∈ Finset.range (d - 1), ε :=
        Finset.sum_congr rfl fun t _ ↦ by dsimp [δ]; rw [ite_eq_right (by omega)]
      have hev := (onesBlockPt_eval hn hd1 hd2 (5 / 4) (3 / 4) δ).2
      refine hpack (5 / 4) (3 / 4) δ
        (by rw [hev]; dsimp only; rw [ite_eq_left hmid, hsum_k0]; ring) fun i hi ↦ ?_
      rw [hev]; cases i with
      | blk1 _ => exact hδpos _
      | bump | last => dsimp only; linarith
      | entry | cap => dsimp only; norm_num
      | chain k =>
        dsimp only; split_ifs with hkm
        · exact (hi (congrArg _ (Fin.ext (by omega)))).elim
        · exact hδpos _
    · let δ : ℕ → ℝ := fun t ↦ if t = d + k₀.val then 0 else ε
      have hδle : ∀ t, δ t ≤ ε := fun t ↦ by dsimp [δ]; split_ifs <;> linarith
      refine hpack (3 / 2) (1 / 2) δ
        (by
          rw [(onesBlockPt_eval hn hd1 hd2 _ _ δ).2]; dsimp only; rw [ite_eq_right hmid]; simp [δ])
        (hconst_pos (3 / 2) (1 / 2) δ hδle
          (fun _ _ ↦ by dsimp [δ]; rw [ite_eq_right (by omega)]; exact hε)
          (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
          (fun k hk _ ↦ by
            dsimp [δ]; rw [ite_eq_right fun h ↦ hk (congrArg _ (Fin.ext (by omega)))]; exact hε)
          (fun _ ↦ by norm_num)
          (fun _ ↦ by linarith [hsum (d - 1) (fun t ↦ δ (n + t)) (by omega) fun t ↦ hδle _])
          (by norm_num))
  | cap =>
    exact hpack (3 / 2) 1 (fun _ ↦ ε)
      (by rw [(onesBlockPt_eval hn hd1 hd2 (3 / 2) 1 _).2]; dsimp only; ring)
      (hconst_pos (3 / 2) 1 _ (fun _ ↦ le_rfl) (fun _ _ ↦ hε) (fun _ ↦ by norm_num)
        (fun _ ↦ by norm_num) (fun _ _ _ ↦ hε) (fun h ↦ (h rfl).elim)
        (fun _ ↦ by linarith) (by norm_num))
  | last =>
    let b : ℝ := ∑ _t ∈ Finset.range (d - 1), ε
    exact hpack (3 / 2) b (fun _ ↦ ε)
      (by rw [(onesBlockPt_eval hn hd1 hd2 (3 / 2) b _).2]; dsimp [b]; ring)
      (hconst_pos (3 / 2) b _ (fun _ ↦ le_rfl) (fun _ _ ↦ hε) (fun _ ↦ by norm_num)
        (fun _ ↦ by norm_num) (fun _ _ _ ↦ hε) (fun _ ↦ by dsimp [b]; linarith)
        (fun h ↦ (h rfl).elim) (by dsimp [b]; linarith))

/-- **Exact facet status for `onesRankTwoHRep` when `2 ≤ n - d`** (`conj-ones-hrep`): all
`n + d + 2` inequalities define `Convex.IsFacet` of `rightAnglePolytope (onesVec n) ![0, d]`,
and distinct indices produce distinct facets. -/
theorem isFacet_onesRankTwoHRep_all {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1)
    (hm : 2 ≤ n - d) (i₀ : OnesFacetIdx n d) :
    Convex.IsFacet (onesRankTwoHRep n d)
      {x ∈ onesRankTwoHRep n d | onesFacetLM hn hd1 hd2 i₀ x = onesFacetBound n d i₀} := by
  obtain ⟨x₀, hx₀, htight, hstrict⟩ := exists_tight_ones hn hd1 hd2 i₀ (by intro h; omega)
  obtain ⟨x₁, hx₁, hstr₁⟩ := ones_strict_interior hn hd1 hd2
  exact (affineDim_and_isFacet_hRep (by omega) 1 (onesFacetLM hn hd1 hd2) (onesFacetBound n d)
    (onesRankTwoHRep n d) (onesRankTwoHRep_eq_indexed hn hd1 hd2) i₀ hx₀ htight hstrict
    hx₁ (hstr₁ i₀)).2

/-- Distinct indices in `OnesFacetIdx n d` determine distinct facets of `onesRankTwoHRep n d`
whenever `2 ≤ n - d` (giving `n + d + 2` distinct facets together with `card_onesFacetIdx`). -/
theorem onesFacet_injective_all {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1)
    (hm : 2 ≤ n - d) :
    Function.Injective fun i : OnesFacetIdx n d ↦
      {x ∈ onesRankTwoHRep n d | onesFacetLM hn hd1 hd2 i x = onesFacetBound n d i} := by
  intro i₁ i₂ heq
  dsimp only at heq
  by_contra hne
  obtain ⟨x₀, hx₀, htight, hstrict⟩ := exists_tight_ones hn hd1 hd2 i₁ (by intro h; omega)
  have hx₂ : x₀ ∈ {x ∈ onesRankTwoHRep n d | onesFacetLM hn hd1 hd2 i₂ x = onesFacetBound n d i₂} :=
    heq.subset ⟨hx₀, htight⟩
  exact (hstrict i₂ (Ne.symm hne)).ne hx₂.2.symm

/-- **Redundancy at `n - d = 1` (`m = 1`)** (`conj-ones-hrep`): when `n - d = 1`, the transition
inequality `x (n - 1) ≥ x n` (i.e. `x d ≥ x (d + 1)`) is implied by `x d ≥ 1` and `x n ≤ 1`,
and every one of the remaining `n + d + 1` inequalities defines `Convex.IsFacet`. -/
theorem isFacet_onesRankTwoHRep_overlap_one {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hm : n - d = 1) :
    (∀ x : EuclideanSpace ℝ (Fin (n + d)),
      1 ≤ x ⟨d, by omega⟩ → x ⟨n, by omega⟩ ≤ 1 →
      x ⟨n, by omega⟩ ≤ x ⟨n - 1, by omega⟩) ∧
    (∀ i₀ : OnesFacetIdx n d, i₀ ≠ .chain ⟨0, by omega⟩ →
      Convex.IsFacet (onesRankTwoHRep n d)
        {x ∈ onesRankTwoHRep n d |
          onesFacetLM hn hd1 (by omega) i₀ x = onesFacetBound n d i₀}) := by
  refine ⟨fun x h1 h2 ↦ by
      rw [show (⟨n - 1, by omega⟩ : Fin (n + d)) = ⟨d, by omega⟩ from
        Fin.ext (by dsimp only; omega)]
      linarith,
    fun i₀ hi₀ ↦ ?_⟩
  obtain ⟨x₀, hx₀, htight, hstrict⟩ := exists_tight_ones hn hd1 (by omega) i₀ (fun h ↦ hi₀ h.2)
  obtain ⟨x₁, hx₁, hstr₁⟩ := ones_strict_interior hn hd1 (by omega)
  exact (affineDim_and_isFacet_hRep (by omega) 1 (onesFacetLM hn hd1 (by omega))
    (onesFacetBound n d) (onesRankTwoHRep n d) (onesRankTwoHRep_eq_indexed hn hd1 (by omega))
    i₀ hx₀ htight hstrict hx₁ (hstr₁ i₀)).2

/-- Distinct non-redundant indices in `OnesFacetIdx n d` determine distinct facets when
`n - d = 1` (giving `n + d + 1` distinct facets together with `card_onesFacetIdx_overlap_one`). -/
theorem onesFacet_injective_overlap_one {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hm : n - d = 1) :
    Function.Injective fun i : {i : OnesFacetIdx n d // i ≠ .chain ⟨0, by omega⟩} ↦
      {x ∈ onesRankTwoHRep n d |
        onesFacetLM hn hd1 (by omega) i.1 x = onesFacetBound n d i.1} := by
  intro i₁ i₂ heq
  dsimp only at heq
  apply Subtype.ext
  by_contra hne
  obtain ⟨x₀, hx₀, htight, hstrict⟩ := exists_tight_ones hn hd1 (by omega) i₁.1 (fun h ↦ i₁.2 h.2)
  have hx₂ : x₀ ∈ {x ∈ onesRankTwoHRep n d |
      onesFacetLM hn hd1 (by omega) i₂.1 x = onesFacetBound n d i₂.1} := heq.subset ⟨hx₀, htight⟩
  exact (hstrict i₂.1 (Ne.symm hne)).ne hx₂.2.symm

end OnesRankTwo

/-! ### 3. Worked All-Ones Example (`ex-ones-facets`, `n = 5, d = 2`) and Erratum #2 -/

section OnesFiveTwoExample

/-- Ambient dimension bound `d_i + 5 ≤ 7` for `n = 5, d = 2`. -/
theorem rankTwo_hN_five_two : ∀ i : Fin 2, (![0, 2] : Fin 2 → ℕ) i + 5 ≤ 5 + 2 := by
  intro i; fin_cases i <;> decide

/-- Exact H-representation of `rightAnglePolytope (onesVec 5) ![0, 2] 7 _` (`ex-ones-facets`,
corrected hyperplane `x 0 = 1` and all 9 inequalities). -/
theorem mem_rightAnglePolytope_onesVec_five_two_iff {x : EuclideanSpace ℝ (Fin 7)} :
    x ∈ rightAnglePolytope (onesVec 5) ![0, 2] 7 rankTwo_hN_five_two ↔
      x 0 = 1 ∧
      x 1 ≤ 1 ∧ x 1 - x 2 ≥ -1 ∧ x 2 ≥ 1 ∧
      x 2 - x 3 ≥ 0 ∧ x 3 - x 4 ≥ 0 ∧ x 4 - x 5 ≥ 0 ∧
      x 5 - x 6 ≥ 0 ∧ x 5 ≤ 1 ∧ x 6 ≥ 0 := by
  rw [rightAnglePolytope_onesVec_eq_hRep (by omega) (by omega) (by omega) rankTwo_hN_five_two,
    onesRankTwoHRep_eq_indexed (by omega) (by omega) (by omega)]
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨hx0, hall⟩
    have h0 : x 0 = 1 := hx0
    have h1 : 0 ≤ 1 * x 0 + -1 * x 1 := hall (.blk1 0)
    have h2 : -1 ≤ 1 * x 1 + -1 * x 2 := hall .bump
    have h3 : 1 ≤ 1 * x 2 + 0 * x 0 := hall .entry
    have h4 : 0 ≤ 1 * x 2 + -1 * x 3 := hall (.chain 0)
    have h5 : 0 ≤ 1 * x 3 + -1 * x 4 := hall (.chain 1)
    have h6 : 0 ≤ 1 * x 4 + -1 * x 5 := hall (.chain 2)
    have h7 : 0 ≤ 1 * x 5 + -1 * x 6 := hall (.chain 3)
    have h8 : -1 ≤ -1 * x 5 + 0 * x 0 := hall .cap
    have h9 : 0 ≤ 1 * x 6 + 0 * x 0 := hall .last
    exact ⟨h0, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨h0, fun i ↦ ?_⟩
    cases i with
    | blk1 k => fin_cases k; change 0 ≤ 1 * x 0 + -1 * x 1; linarith
    | bump => change -1 ≤ 1 * x 1 + -1 * x 2; linarith
    | entry => change 1 ≤ 1 * x 2 + 0 * x 0; linarith
    | chain k =>
      fin_cases k
      · change 0 ≤ 1 * x 2 + -1 * x 3; linarith
      · change 0 ≤ 1 * x 3 + -1 * x 4; linarith
      · change 0 ≤ 1 * x 4 + -1 * x 5; linarith
      · change 0 ≤ 1 * x 5 + -1 * x 6; linarith
    | cap => change -1 ≤ -1 * x 5 + 0 * x 0; linarith
    | last => change 0 ≤ 1 * x 6 + 0 * x 0; linarith

/-- Dimension `6` and exact `Convex.IsFacet` status of all 9 displayed inequalities of
`ex-ones-facets` (`n = 5, d = 2`). -/
theorem isFacet_rightAnglePolytope_onesVec_five_two :
    let P := rightAnglePolytope (onesVec 5) ![0, 2] 7 rankTwo_hN_five_two
    Convex.affineDim P = 6 ∧
    Convex.IsFacet P {x ∈ P | x 1 = 1} ∧ Convex.IsFacet P {x ∈ P | x 1 - x 2 = -1} ∧
    Convex.IsFacet P {x ∈ P | x 2 = 1} ∧ Convex.IsFacet P {x ∈ P | x 2 - x 3 = 0} ∧
    Convex.IsFacet P {x ∈ P | x 3 - x 4 = 0} ∧ Convex.IsFacet P {x ∈ P | x 4 - x 5 = 0} ∧
    Convex.IsFacet P {x ∈ P | x 5 - x 6 = 0} ∧ Convex.IsFacet P {x ∈ P | x 5 = 1} ∧
    Convex.IsFacet P {x ∈ P | x 6 = 0} := by
  intro P
  have hP : P = onesRankTwoHRep 5 2 :=
    rightAnglePolytope_onesVec_eq_hRep (by omega) (by omega) (by omega) rankTwo_hN_five_two
  have hrew : ∀ (i₀ : OnesFacetIdx 5 2) (q : EuclideanSpace ℝ (Fin 7) → Prop),
      (∀ x ∈ P, (onesFacetLM (n := 5) (d := 2) (by omega) (by omega) (by omega) i₀ x =
        onesFacetBound 5 2 i₀ ↔ q x)) → Convex.IsFacet P {x ∈ P | q x} := fun i₀ q hq ↦ by
    rw [show {x ∈ P | q x} = {x ∈ onesRankTwoHRep 5 2 |
        onesFacetLM (n := 5) (d := 2) (by omega) (by omega) (by omega) i₀ x =
        onesFacetBound 5 2 i₀} by
      ext x; simp only [mem_ofPred_eq, hP]; exact and_congr_right fun hx ↦ (hq x (hP ▸ hx)).symm,
      hP]
    exact isFacet_onesRankTwoHRep_all (n := 5) (d := 2) (by omega) (by omega) (by omega)
      (by omega) i₀
  refine ⟨affineDim_rightAnglePolytope_onesVec (by omega) (by omega) (by omega) rankTwo_hN_five_two,
    hrew (.blk1 0) _ fun x hx ↦ by
      have h0 := (mem_rightAnglePolytope_onesVec_five_two_iff.mp hx).1
      change 1 * x 0 + -1 * x 1 = 0 ↔ x 1 = 1; constructor <;> intro h <;> linarith,
    hrew .bump _ fun x _ ↦ by
      change 1 * x 1 + -1 * x 2 = -1 ↔ x 1 - x 2 = -1; constructor <;> intro h <;> linarith,
    hrew .entry _ fun x _ ↦ by
      change 1 * x 2 + 0 * x 0 = 1 ↔ x 2 = 1; constructor <;> intro h <;> linarith,
    hrew (.chain 0) _ fun x _ ↦ by
      change 1 * x 2 + -1 * x 3 = 0 ↔ x 2 - x 3 = 0; constructor <;> intro h <;> linarith,
    hrew (.chain 1) _ fun x _ ↦ by
      change 1 * x 3 + -1 * x 4 = 0 ↔ x 3 - x 4 = 0; constructor <;> intro h <;> linarith,
    hrew (.chain 2) _ fun x _ ↦ by
      change 1 * x 4 + -1 * x 5 = 0 ↔ x 4 - x 5 = 0; constructor <;> intro h <;> linarith,
    hrew (.chain 3) _ fun x _ ↦ by
      change 1 * x 5 + -1 * x 6 = 0 ↔ x 5 - x 6 = 0; constructor <;> intro h <;> linarith,
    hrew .cap _ fun x _ ↦ by
      change -1 * x 5 + 0 * x 0 = -1 ↔ x 5 = 1; constructor <;> intro h <;> linarith,
    hrew .last _ fun x _ ↦ by
      change 1 * x 6 + 0 * x 0 = 0 ↔ x 6 = 0; constructor <;> intro h <;> linarith⟩

/-- **Erratum #2 (`ex-ones-facets`, `arXiv:2609.23605`)**: every point of
`rightAnglePolytope (onesVec 5) ![0, 2] 7 _` satisfies `x 0 = 1 ≠ 5`, and a concrete point
in the polytope witnesses that the ambient equation `x_1 = 5` printed in `ex-ones-facets`
does not hold for `onesVec 5`. -/
theorem counterexample_ex_ones_facets_first_coord :
    (∀ x ∈ rightAnglePolytope (onesVec 5) ![0, 2] 7 rankTwo_hN_five_two, x 0 = 1 ∧ x 0 ≠ 5) ∧
    ∃ x ∈ rightAnglePolytope (onesVec 5) ![0, 2] 7 rankTwo_hN_five_two, x 0 ≠ 5 := by
  have hall : ∀ x ∈ rightAnglePolytope (onesVec 5) ![0, 2] 7 rankTwo_hN_five_two,
      x 0 = 1 ∧ x 0 ≠ 5 := fun x hx ↦
    ⟨(mem_rightAnglePolytope_onesVec_five_two_iff.mp hx).1, by
      linarith [(mem_rightAnglePolytope_onesVec_five_two_iff.mp hx).1]⟩
  let x₀ : EuclideanSpace ℝ (Fin 7) := WithLp.toLp 2 ![1, 1, 1, 0, 0, 0, 0]
  have hx₀ : x₀ ∈ rightAnglePolytope (onesVec 5) ![0, 2] 7 rankTwo_hN_five_two := by
    rw [mem_rightAnglePolytope_onesVec_five_two_iff]; dsimp [x₀]; norm_num
  exact ⟨hall, x₀, hx₀, (hall x₀ hx₀).2⟩

end OnesFiveTwoExample

end Papers.arxiv_2609_23605
