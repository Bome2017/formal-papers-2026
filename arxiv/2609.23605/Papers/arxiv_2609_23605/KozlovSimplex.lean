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

public import Papers.arxiv_2609_23605.SimplicialComplex

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# The Kozlov Simplex and Its Facets

Formalization of Section 5 (before Section 5.1) of `arXiv:2609.23605`
(`exterior-convex_article1_latest.tex`):
downward local LYM (`lem-lym`), complete-skeleton complexes and vertices (`eq:skeleton`),
the LYM ratio linear automorphism (`def-lym-ratios`), the LYM-chain simplex characterization,
affine independence, dimension $n - 1$, and exact facet classification (`lem-mu`), Kozlov's
convex-hull theorem (`thm-kozlov`), the Kozlov simplex (`def-kozsimplex`), its coordinate
halfspace and facet description (`cor-facets`), and the worked $n = 3$ example (`ex-facets`).

## Main declarations

- `Papers.arxiv_2609_23605.local_lym_mul`, `Papers.arxiv_2609_23605.local_lym_div`,
  `Papers.arxiv_2609_23605.completeSkeletonComplex`,
  `Papers.arxiv_2609_23605.completeSkeletonVec`, `Papers.arxiv_2609_23605.lymRatioMap`,
  `Papers.arxiv_2609_23605.lymChainSet`, `Papers.arxiv_2609_23605.permissiveLymChainSet`
- `Papers.arxiv_2609_23605.convexHull_completeSkeletonVec_eq_lymChainSet`,
  `Papers.arxiv_2609_23605.affineIndependent_completeSkeletonVec`,
  `Papers.arxiv_2609_23605.isFacet_completeSkeletonVec_iff`,
  `Papers.arxiv_2609_23605.convexHull_projDropZero_properFVecSet`,
  `Papers.arxiv_2609_23605.kozlovSimplex`,
  `Papers.arxiv_2609_23605.mem_projDropZero_kozlovSimplex_iff`,
  `Papers.arxiv_2609_23605.isFacet_projDropZero_kozlovSimplex_iff`,
  `Papers.arxiv_2609_23605.isFacet_projDropZero_kozlovSimplex_fin_three`

## Formalization Notes

None.
-/

@[expose] public section

open Set Finset
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_23605

private lemma convex_coord_eq {N : ℕ} (i : Fin N) (c : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin N) | x i = c} := fun _ hx _ hy _ _ _ _ hab ↦ by
  simp only [mem_ofPred_eq, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul] at hx hy ⊢; rw [hx, hy, ← add_mul, hab, one_mul]

section KozlovSimplex

/-- Downward multiplicative local LYM inequality (`lem-lym`). -/
theorem local_lym_mul {n j : ℕ} (Δ : LowerSet (Finset (Fin n))) (hj : j < n) :
    (j + 1) * Δ.faceCount (j + 1) ≤ (n - j) * Δ.faceCount j :=
  LowerSet.local_lym_faceCount_mul Δ hj

/-- Normalized downward local LYM inequality (`lem-lym`). -/
theorem local_lym_div {n j : ℕ} (Δ : LowerSet (Finset (Fin n))) (hj : j < n) :
    (Δ.faceCount (j + 1) : ℝ) / n.choose (j + 1) ≤ (Δ.faceCount j : ℝ) / n.choose j :=
  LowerSet.local_lym_faceCount_div Δ hj

/-- The **complete `k`-skeleton** on `Fin n`: all subsets of size at most `k`. -/
def completeSkeletonComplex (n k : ℕ) : LowerSet (Finset (Fin n)) :=
  ⟨{σ : Finset (Fin n) | σ.card ≤ k}, fun _ _ hτσ hσ ↦ (Finset.card_le_card hτσ).trans hσ⟩
@[simp] theorem mem_completeSkeletonComplex {n k : ℕ} {σ : Finset (Fin n)} :
    σ ∈ completeSkeletonComplex n k ↔ σ.card ≤ k := Iff.rfl
theorem isSimplicialComplex_completeSkeletonComplex {n k : ℕ} (hk : 1 ≤ k) :
    IsSimplicialComplex (completeSkeletonComplex n k) :=
  ⟨mem_completeSkeletonComplex.mpr (by simp), fun i ↦ mem_completeSkeletonComplex.mpr (by simpa)⟩

theorem faceCount_completeSkeletonComplex_of_le {n k j : ℕ} (hjk : j ≤ k) :
    (completeSkeletonComplex n k).faceCount j = n.choose j := by
  have hfaces : (completeSkeletonComplex n k).facesOfCard j =
      (Finset.univ : Finset (Fin n)).powersetCard j := by
    ext σ; rw [LowerSet.mem_facesOfCard, Finset.mem_powersetCard_univ]
    exact ⟨And.right, fun h ↦ ⟨by simpa [h] using hjk, h⟩⟩
  rw [LowerSet.faceCount_def, hfaces, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem faceCount_completeSkeletonComplex_of_gt {n k j : ℕ} (hkj : k < j) :
    (completeSkeletonComplex n k).faceCount j = 0 := by
  have hfaces : (completeSkeletonComplex n k).facesOfCard j = ∅ := by
    ext σ; simp only [LowerSet.mem_facesOfCard, mem_completeSkeletonComplex,
      Finset.notMem_empty, iff_false, not_and]; intro hle hcard; omega
  rw [LowerSet.faceCount_def, hfaces, Finset.card_empty]

/-- The projected $f$-vector $\tilde F_{j+1}$ of the complete $(j + 1)$-skeleton (`eq:skeleton`). -/
noncomputable def completeSkeletonVec (n : ℕ) (j : Fin n) : EuclideanSpace ℝ (Fin n) :=
  legVertex (kozlovVec n) j
theorem completeSkeletonVec_def (n : ℕ) (j : Fin n) :
    completeSkeletonVec n j = legVertex (kozlovVec n) j := rfl
@[simp] theorem completeSkeletonVec_apply (n : ℕ) (j k : Fin n) :
    completeSkeletonVec n j k = if k ≤ j then (n.choose (k.val + 1) : ℝ) else 0 := rfl

theorem projDropZero_fVec_completeSkeletonComplex (n : ℕ) (j : Fin n) :
    projDropZero (fVec (completeSkeletonComplex n (j.val + 1))) = completeSkeletonVec n j := by
  ext k; simp only [projDropZero_apply, fVec_apply, Fin.val_succ, completeSkeletonVec_apply]
  split_ifs with hk
  · rw [faceCount_completeSkeletonComplex_of_le (Nat.add_le_add_right hk 1)]
  · rw [faceCount_completeSkeletonComplex_of_gt
      (Nat.add_lt_add_right (Fin.not_le.mp hk) 1), Nat.cast_zero]

/-- The **LYM ratio linear automorphism** `μ` (`def-lym-ratios`). -/
noncomputable def lymRatioMap (n : ℕ) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun j : Fin n ↦ x j / (n.choose (j.val + 1) : ℝ)
  map_add' _ _ := by ext j; simp [add_div]
  map_smul' _ _ := by ext j; simp [mul_div_assoc]
  invFun y := WithLp.toLp 2 fun j : Fin n ↦ (n.choose (j.val + 1) : ℝ) * y j
  left_inv x := by
    ext j; have hne : (n.choose (j.val + 1) : ℝ) ≠ 0 := (kozlovVec_pos n j).ne'
    simp [mul_div_cancel₀ _ hne]
  right_inv y := by
    ext j; have hne : (n.choose (j.val + 1) : ℝ) ≠ 0 := (kozlovVec_pos n j).ne'
    simp [mul_div_cancel_left₀ _ hne]

@[simp] theorem lymRatioMap_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    lymRatioMap n x j = x j / (n.choose (j.val + 1) : ℝ) := rfl
@[simp] theorem lymRatioMap_symm_apply (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (lymRatioMap n).symm y j = (n.choose (j.val + 1) : ℝ) * y j := rfl
@[simp] theorem lymRatioMap_completeSkeletonVec (n : ℕ) (j : Fin n) :
    lymRatioMap n (completeSkeletonVec n j) = legVertex (onesVec n) j := by
  ext k; simp only [lymRatioMap_apply, completeSkeletonVec_apply, legVertex_apply, onesVec_apply]
  have hpos : (n.choose (k.val + 1) : ℝ) ≠ 0 := (kozlovVec_pos n k).ne'
  split_ifs <;> simp [div_self hpos]

/-- The LYM-chain polytope `{x | μ_0 = 1 ≥ μ_1 ≥ ... ≥ μ_{n-1} ≥ 0}`. -/
def lymChainSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ j : Fin n, j.val = 0 → lymRatioMap n x j = 1) ∧
    (∀ j k : Fin n, j.val + 1 = k.val → lymRatioMap n x k ≤ lymRatioMap n x j) ∧
    (∀ j : Fin n, j.val + 1 = n → 0 ≤ lymRatioMap n x j)}
/-- The permissive LYM-chain polytope `{x | 1 ≥ μ_0 ≥ μ_1 ≥ ... ≥ μ_{n-1} ≥ 0}`. -/
def permissiveLymChainSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ j : Fin n, j.val = 0 → lymRatioMap n x j ≤ 1) ∧
    (∀ j k : Fin n, j.val + 1 = k.val → lymRatioMap n x k ≤ lymRatioMap n x j) ∧
    (∀ j : Fin n, j.val + 1 = n → 0 ≤ lymRatioMap n x j)}

theorem mem_lymChainSet_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ lymChainSet n ↔ (∀ j : Fin n, j.val = 0 → lymRatioMap n x j = 1) ∧
      (∀ j k : Fin n, j.val + 1 = k.val → lymRatioMap n x k ≤ lymRatioMap n x j) ∧
      (∀ j : Fin n, j.val + 1 = n → 0 ≤ lymRatioMap n x j) := Iff.rfl

theorem mem_permissiveLymChainSet_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ permissiveLymChainSet n ↔ (∀ j : Fin n, j.val = 0 → lymRatioMap n x j ≤ 1) ∧
      (∀ j k : Fin n, j.val + 1 = k.val → lymRatioMap n x k ≤ lymRatioMap n x j) ∧
      (∀ j : Fin n, j.val + 1 = n → 0 ≤ lymRatioMap n x j) := Iff.rfl

private lemma convex_lymChainSet (n : ℕ) : Convex ℝ (lymChainSet n) :=
  fun _ hx _ hy _ _ ha hb hab ↦ by
    simp only [lymChainSet, mem_ofPred_eq, map_add, map_smul, WithLp.ofLp_add, Pi.add_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨fun j hj ↦ by rw [hx.1 j hj, hy.1 j hj, mul_one, mul_one, hab],
      fun j k hjk ↦ add_le_add (mul_le_mul_of_nonneg_left (hx.2.1 j k hjk) ha)
        (mul_le_mul_of_nonneg_left (hy.2.1 j k hjk) hb),
      fun j hj ↦ add_nonneg (mul_nonneg ha (hx.2.2 j hj)) (mul_nonneg hb (hy.2.2 j hj))⟩

private lemma sum_telescope_fin (n : ℕ) (f : Fin n → ℝ) :
    ∀ (m : ℕ) (k : Fin n), n - 1 - k.val ≤ m →
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j),
        (if hj : j.val + 1 < n then f j - f ⟨j.val + 1, hj⟩ else f j) = f k
  | 0, k, hm => by
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ k ≤ j) = {k} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.le_def]; exact ⟨fun h ↦ by omega, fun h ↦ h ▸ le_rfl⟩
    rw [hfilt, Finset.sum_singleton, dite_eq_right fun h ↦ by omega]
  | m + 1, k, hm => by
    by_cases hk : k.val + 1 < n
    · let k' : Fin n := ⟨k.val + 1, hk⟩
      have hsplit : Finset.univ.filter (fun j : Fin n ↦ k ≤ j) =
          insert k (Finset.univ.filter (fun j : Fin n ↦ k' ≤ j)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, Fin.le_def, k']
        exact ⟨fun h ↦ by omega, fun h ↦ h.elim (fun h1 ↦ h1 ▸ le_rfl) fun h2 ↦ by omega⟩
      rw [hsplit, Finset.sum_insert (by simp [Fin.le_def, k']), dite_eq_left hk,
        sum_telescope_fin n f m k' (by dsimp [k']; omega)]; ring
    · exact sum_telescope_fin n f 0 k (by omega)

/-- Telescoping barycentric decomposition of any vector `x` in terms of `completeSkeletonVec n`
and consecutive differences of its LYM ratios `lymRatioMap n x` (`lem-mu`). -/
theorem lym_weights_combo {n : ℕ} (hn : 1 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    let μ := lymRatioMap n x
    let w : Fin n → ℝ := fun j ↦ if hj : j.val + 1 < n then μ j - μ ⟨j.val + 1, hj⟩ else μ j
    (∑ j : Fin n, w j = μ ⟨0, hn⟩) ∧ (∑ j : Fin n, w j • completeSkeletonVec n j = x) := by
  intro μ w
  have hsum : ∑ j : Fin n, w j = μ ⟨0, hn⟩ := by
    have h0 := sum_telescope_fin n μ (n - 1) ⟨0, hn⟩ le_rfl
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ (⟨0, hn⟩ : Fin n) ≤ j) = Finset.univ := by
      ext j; simp [Fin.le_def]
    rwa [hfilt] at h0
  refine ⟨hsum, (lymRatioMap n).injective ?_⟩
  rw [map_sum]; ext k
  simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, lymRatioMap_completeSkeletonVec,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, legVertex_apply, onesVec_apply, mul_ite,
    mul_one, mul_zero, ← Finset.sum_filter]
  exact sum_telescope_fin n μ (n - 1 - k.val) k le_rfl

/-- **The LYM chain (`lem-mu`)**: for `1 ≤ n`,
`convexHull ℝ (Set.range (completeSkeletonVec n)) = lymChainSet n`. -/
theorem convexHull_completeSkeletonVec_eq_lymChainSet {n : ℕ} (hn : 1 ≤ n) :
    convexHull ℝ (Set.range (completeSkeletonVec n)) = lymChainSet n := by
  refine Subset.antisymm (convexHull_min ?_ (convex_lymChainSet n)) ?_
  · rintro _ ⟨j, rfl⟩
    simp only [lymChainSet, mem_ofPred_eq, lymRatioMap_completeSkeletonVec, legVertex_apply,
      onesVec_apply]
    refine ⟨fun k hk ↦ ite_eq_left (Fin.le_def.mpr (by omega)), fun k₁ k₂ hk ↦ ?_,
      fun k _ ↦ by split_ifs <;> norm_num⟩
    by_cases h2 : k₂ ≤ j
    · rw [ite_eq_left h2, ite_eq_left (Fin.le_def.mpr (by have := Fin.le_def.mp h2; omega))]
    · rw [ite_eq_right h2]; split_ifs <;> norm_num
  · intro x hx; simp only [lymChainSet, mem_ofPred_eq] at hx
    let μ := lymRatioMap n x
    let w : Fin n → ℝ := fun j ↦ if hj : j.val + 1 < n then μ j - μ ⟨j.val + 1, hj⟩ else μ j
    obtain ⟨hsum, hpt⟩ := lym_weights_combo hn x; rw [← hpt]
    exact (convex_convexHull ℝ _).sum_mem (fun j _ ↦ by
        dsimp only [w]; split_ifs with hj
        · exact sub_nonneg.mpr (hx.2.1 j ⟨j.val + 1, hj⟩ rfl)
        · exact hx.2.2 j (by omega))
      (hsum.trans (hx.1 ⟨0, hn⟩ rfl)) fun j _ ↦ subset_convexHull ℝ _ ⟨j, rfl⟩

/-- Linear independence of the complete-skeleton vertices `completeSkeletonVec n`. -/
theorem linearIndependent_completeSkeletonVec (n : ℕ) :
    LinearIndependent ℝ (completeSkeletonVec n) :=
  linearIndependent_legVertex fun j ↦ (kozlovVec_pos n j).ne'

/-- Affine independence of the complete-skeleton vertices (`lem-mu`). -/
theorem affineIndependent_completeSkeletonVec (n : ℕ) :
    AffineIndependent ℝ (completeSkeletonVec n) :=
  affineIndependent_legVertex fun j _ ↦ (kozlovVec_pos n j).ne'

/-- Simplex witness for `convexHull ℝ (Set.range (completeSkeletonVec n))` (`lem-mu`, `1 ≤ n`). -/
theorem exists_affineSimplex_completeSkeletonVec {n : ℕ} (hn : 1 ≤ n) :
    ∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) (n - 1),
      convexHull ℝ (Set.range (completeSkeletonVec n)) = s.closedSimplex := by
  let e : Fin (n - 1 + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel hn)
  exact ⟨⟨completeSkeletonVec n ∘ e,
    (affineIndependent_completeSkeletonVec n).comp_embedding e.toEmbedding⟩, by
    rw [Affine.Simplex.closedSimplex_def, Set.range_comp, e.range_eq_univ, Set.image_univ]⟩

/-- The affine dimension of `convexHull ℝ (Set.range (completeSkeletonVec n))` is `n - 1`
(`lem-mu`, `1 ≤ n`). -/
theorem affineDim_convexHull_completeSkeletonVec {n : ℕ} (hn : 1 ≤ n) :
    Convex.affineDim (convexHull ℝ (Set.range (completeSkeletonVec n))) = n - 1 := by
  rw [Convex.affineDim_def, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  exact (affineIndependent_completeSkeletonVec n).finrank_vectorSpan
    (by rw [Fintype.card_fin, Nat.sub_add_cancel hn])

/-- The `j`-th facet of the projected Kozlov simplex, opposite `completeSkeletonVec n j`. -/
noncomputable def completeSkeletonFacet (n : ℕ) (j : Fin n) : Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ (completeSkeletonVec n '' ({j}ᶜ : Set (Fin n)))

/-- Hyperplane description of `completeSkeletonFacet n j` (`lem-mu`, `1 ≤ n`). -/
theorem completeSkeletonFacet_eq_hyperplane {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    completeSkeletonFacet n j =
      {x ∈ convexHull ℝ (Set.range (completeSkeletonVec n)) |
        if hj : j.val + 1 < n then
          lymRatioMap n x j = lymRatioMap n x ⟨j.val + 1, hj⟩
        else lymRatioMap n x j = 0} := by
  refine Subset.antisymm (convexHull_min ?_ ?_) ?_
  · rintro _ ⟨i, hi, rfl⟩; refine ⟨subset_convexHull ℝ _ ⟨i, rfl⟩, ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hi; dsimp only
    simp only [lymRatioMap_completeSkeletonVec, legVertex_apply, onesVec_apply]
    by_cases hj : j.val + 1 < n
    · rw [dite_eq_left hj]; by_cases h1 : j ≤ i
      · have hlt : j.val < i.val := lt_of_le_of_ne (Fin.le_def.mp h1) fun h ↦ hi (Fin.ext h.symm)
        have h2 : (⟨j.val + 1, hj⟩ : Fin n) ≤ i := Fin.le_def.mpr (by dsimp only; omega)
        simp [h1, h2]
      · have h2 : ¬ (⟨j.val + 1, hj⟩ : Fin n) ≤ i := fun hle ↦
          h1 (Fin.le_def.mpr (by have := Fin.le_def.mp hle; dsimp only at this; omega))
        simp [h1, h2]
    · rw [dite_eq_right hj]
      have hnot : ¬ j ≤ i := fun hle ↦ hi (Fin.ext (by
        have := Fin.le_def.mp hle; have := i.isLt; omega))
      simp [hnot]
  · intro x hx y hy a b ha hb hab
    refine ⟨convex_convexHull ℝ _ hx.1 hy.1 ha hb hab, ?_⟩
    have hx' := hx.2; have hy' := hy.2; dsimp only at hx' hy' ⊢
    by_cases hj : j.val + 1 < n
    · rw [dite_eq_left hj] at hx' hy' ⊢
      simp only [map_add, map_smul, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul, hx', hy']
    · rw [dite_eq_right hj] at hx' hy' ⊢
      simp only [map_add, map_smul, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul, hx', hy', mul_zero, add_zero]
  · intro x ⟨hxK, hx_eq⟩; dsimp only at hx_eq
    rw [convexHull_completeSkeletonVec_eq_lymChainSet hn] at hxK
    let μ := lymRatioMap n x
    let w : Fin n → ℝ := fun i ↦ if hi : i.val + 1 < n then μ i - μ ⟨i.val + 1, hi⟩ else μ i
    have hw_nn : ∀ i : Fin n, 0 ≤ w i := fun i ↦ by
      dsimp only [w]; split_ifs with hi
      · exact sub_nonneg.mpr (hxK.2.1 i ⟨i.val + 1, hi⟩ rfl)
      · exact hxK.2.2 i (by omega)
    have hwj : w j = 0 := by
      dsimp only [w]; by_cases hj : j.val + 1 < n
      · rw [dite_eq_left hj] at hx_eq ⊢; exact sub_eq_zero.mpr hx_eq
      · rw [dite_eq_right hj] at hx_eq ⊢; exact hx_eq
    obtain ⟨hsum, hpt⟩ := lym_weights_combo hn x
    have hw_sum : ∑ i ∈ Finset.univ.erase j, w i = 1 := by
      have h1 : ∑ i : Fin n, w i = 1 := hsum.trans (hxK.1 ⟨0, hn⟩ rfl)
      rwa [← Finset.add_sum_erase Finset.univ w (Finset.mem_univ j), hwj, zero_add] at h1
    have hpt_erase : ∑ i ∈ Finset.univ.erase j, w i • completeSkeletonVec n i = x := by
      rwa [← Finset.add_sum_erase Finset.univ (fun i ↦ w i • completeSkeletonVec n i)
        (Finset.mem_univ j), hwj, zero_smul, zero_add] at hpt
    rw [← hpt_erase]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw_nn i) hw_sum fun i hi ↦
      subset_convexHull ℝ _ ⟨i, (Finset.mem_erase.mp hi).1, rfl⟩

theorem completeSkeletonVec_notMem_completeSkeletonFacet (n : ℕ) (j : Fin n) :
    completeSkeletonVec n j ∉ completeSkeletonFacet n j := by
  intro hmem
  have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact j.elim0
  rw [completeSkeletonFacet_eq_hyperplane hn j] at hmem
  have h := hmem.2; dsimp only at h
  by_cases hj : j.val + 1 < n
  · rw [dite_eq_left hj] at h
    simp only [lymRatioMap_completeSkeletonVec, legVertex_apply, onesVec_apply, le_rfl, ite_true]
      at h
    have hnot : ¬ (⟨j.val + 1, hj⟩ : Fin n) ≤ j := by simp [Fin.le_def]
    simp [hnot] at h
  · rw [dite_eq_right hj] at h
    simp [lymRatioMap_completeSkeletonVec, legVertex_apply, onesVec_apply] at h

/-- **Facet classification (`lem-mu`)**: for `2 ≤ n`, the facets (`Convex.IsFacet`) of
`convexHull ℝ (Set.range (completeSkeletonVec n))` are precisely `completeSkeletonFacet n j`. -/
theorem isFacet_completeSkeletonVec_iff {n : ℕ} (hn : 2 ≤ n)
    {F : Set (EuclideanSpace ℝ (Fin n))} :
    Convex.IsFacet (convexHull ℝ (Set.range (completeSkeletonVec n))) F ↔
      ∃ j : Fin n, F = completeSkeletonFacet n j := by
  set K := convexHull ℝ (Set.range (completeSkeletonVec n))
  let e : Fin (n - 1 + 1) ≃ Fin n := finCongr (Nat.sub_add_cancel (by omega : 1 ≤ n))
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) (n - 1) :=
    ⟨completeSkeletonVec n ∘ e,
      (affineIndependent_completeSkeletonVec n).comp_embedding e.toEmbedding⟩
  have hsK : K = s.closedSimplex := by
    rw [Affine.Simplex.closedSimplex_def, Set.range_comp, e.range_eq_univ, Set.image_univ]
  have hs_pts : ∀ i, s.points i = completeSkeletonVec n (e i) := fun _ ↦ rfl
  have hdim_sub : ∀ I : Finset (Fin n), I.Nonempty →
      Convex.affineDim (convexHull ℝ (completeSkeletonVec n '' (I : Set (Fin n)))) =
        I.card - 1 := by
    intro I hIne; let k : ℕ := I.card - 1
    let g : Fin (k + 1) ≃ I := (finCongr (Nat.sub_add_cancel hIne.card_pos)).trans I.equivFin.symm
    have hrange : Set.range (fun i : Fin (k + 1) ↦ completeSkeletonVec n (g i).1) =
        completeSkeletonVec n '' (I : Set (Fin n)) := by
      ext y; simp only [Set.mem_range, Set.mem_image, Finset.mem_coe]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨(g i).1, (g i).2, hi⟩,
        fun ⟨x, hxI, hxy⟩ ↦ ⟨g.symm ⟨x, hxI⟩, by simpa using hxy⟩⟩
    have hind : AffineIndependent ℝ (fun i : Fin (k + 1) ↦ completeSkeletonVec n (g i).1) :=
      (affineIndependent_completeSkeletonVec n).comp_embedding
        (g.toEmbedding.trans (Function.Embedding.subtype _))
    rw [Convex.affineDim_def, ← hrange, ← direction_affineSpan, affineSpan_convexHull,
      direction_affineSpan]
    exact hind.finrank_vectorSpan (Fintype.card_fin _)
  constructor
  · rintro ⟨hface, hFne, hFneK, hdim⟩; rw [hsK] at hface
    obtain ⟨I, rfl⟩ := (Convex.isFace_closedSimplex_iff s).mp hface
    let I' : Finset (Fin n) := (I.image e).toFinite.toFinset
    have hI'_eq : (I' : Set (Fin n)) = e '' I := Set.Finite.coe_toFinset _
    have himg : s.points '' I = completeSkeletonVec n '' (I' : Set (Fin n)) := by
      rw [hI'_eq, Set.image_image]; rfl
    rw [himg] at hFne hFneK hdim ⊢
    have hI'ne : I'.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h] at hFne
    have hdimK : Convex.affineDim K = n - 1 := affineDim_convexHull_completeSkeletonVec (by omega)
    rw [hdim_sub I' hI'ne, hdimK] at hdim
    have hcompl_card : (Finset.univ \ I').card = 1 := by
      have hcard_le : I'.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ I'
      have hcard_pos : 1 ≤ I'.card := hI'ne.card_pos
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I'), Finset.card_univ,
        Fintype.card_fin]; omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcompl_card
    refine ⟨j, congrArg (convexHull ℝ ∘ (completeSkeletonVec n '' ·)) ?_⟩
    ext i; simp only [Finset.mem_coe, Set.mem_compl_iff, Set.mem_singleton_iff]
    refine ⟨fun hi heq ↦ by
        subst heq; have hmem : i ∈ Finset.univ \ I' := by rw [hj]; exact Finset.mem_singleton_self i
        exact (Finset.mem_sdiff.mp hmem).2 hi,
      fun hne ↦ by_contra fun hnot ↦ by
        have hmem : i ∈ Finset.univ \ I' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩
        rw [hj, Finset.mem_singleton] at hmem; exact hne hmem⟩
  · rintro ⟨j, rfl⟩
    have hface : Convex.IsFace K (completeSkeletonFacet n j) := by
      rw [hsK, Convex.isFace_closedSimplex_iff s]; refine ⟨e.symm '' ({j}ᶜ : Set (Fin n)), ?_⟩
      rw [completeSkeletonFacet, Set.image_image]; refine congrArg (convexHull ℝ) ?_
      ext y; simp only [Set.mem_image, hs_pts]
      exact ⟨fun ⟨b, hb, hby⟩ ↦ ⟨b, hb, by simpa using hby⟩,
        fun ⟨b, hb, hby⟩ ↦ ⟨b, hb, by simpa using hby⟩⟩
    have hk_ex : ∃ k : Fin n, k ≠ j := by
      by_cases h0 : j.val = 0
      · exact ⟨⟨1, hn⟩, fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ h0 (congrArg Fin.val h).symm⟩
    obtain ⟨k, hk⟩ := hk_ex
    have hI'ne : (Finset.univ.erase j).Nonempty := ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩
    have hcoe : ((Finset.univ.erase j : Finset (Fin n)) : Set (Fin n)) = ({j}ᶜ : Set (Fin n)) := by
      ext i; simp
    refine ⟨hface, ⟨completeSkeletonVec n k, subset_convexHull ℝ _ ⟨k, hk, rfl⟩⟩,
      fun heq ↦ completeSkeletonVec_notMem_completeSkeletonFacet n j
        (heq ▸ subset_convexHull ℝ _ ⟨j, rfl⟩), ?_⟩
    rw [completeSkeletonFacet, ← hcoe, hdim_sub _ hI'ne,
      affineDim_convexHull_completeSkeletonVec (by omega),
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]; omega

/-- **Kozlov's theorem (`thm-kozlov`)**: for `1 ≤ n`,
`convexHull ℝ (projDropZero '' properFVecSet n) = convexHull ℝ (Set.range (completeSkeletonVec n))`.
-/
theorem convexHull_projDropZero_properFVecSet {n : ℕ} (hn : 1 ≤ n) :
    convexHull ℝ (projDropZero '' properFVecSet n) =
      convexHull ℝ (Set.range (completeSkeletonVec n)) := by
  refine Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
    (convexHull_min ?_ (convex_convexHull ℝ _))
  · rintro _ ⟨_, ⟨Δ, hΔ, rfl⟩, rfl⟩
    rw [convexHull_completeSkeletonVec_eq_lymChainSet hn]
    simp only [lymChainSet, mem_ofPred_eq, lymRatioMap_apply, projDropZero_apply, fVec_apply,
      Fin.val_succ]
    refine ⟨fun j hj ↦ ?_, fun j k hjk ↦ ?_, fun j _ ↦ by positivity⟩
    · rw [hj, zero_add, hΔ.faceCount_one, Nat.choose_one_right]
      exact div_self (Nat.cast_ne_zero.mpr (by omega))
    · rw [← hjk]; exact local_lym_div Δ (by omega)
  · rintro _ ⟨j, rfl⟩
    exact subset_convexHull ℝ _ ⟨fVec (completeSkeletonComplex n (j.val + 1)),
      ⟨completeSkeletonComplex n (j.val + 1),
        isSimplicialComplex_completeSkeletonComplex (by omega), rfl⟩,
      projDropZero_fVec_completeSkeletonComplex n j⟩

theorem affineDim_projDropZero_properFVecSet {n : ℕ} (hn : 1 ≤ n) :
    Convex.affineDim (convexHull ℝ (projDropZero '' properFVecSet n)) = n - 1 := by
  rw [convexHull_projDropZero_properFVecSet hn]
  exact affineDim_convexHull_completeSkeletonVec hn

/-- The **Kozlov simplex** $\mathrm{Koz}(n) := \mathrm{conv}(S_n) \subseteq \mathbb{R}^{n+1}$
(`def-kozsimplex`). -/
noncomputable def kozlovSimplex (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  convexHull ℝ (properFVecSet n)

theorem kozlovSimplex_def (n : ℕ) : kozlovSimplex n = convexHull ℝ (properFVecSet n) := rfl

theorem projDropZero_kozlovSimplex (n : ℕ) :
    projDropZero '' kozlovSimplex n = convexHull ℝ (projDropZero '' properFVecSet n) :=
  projDropZero.image_convexHull _

theorem mem_kozlovSimplex_zero_eq_one (n : ℕ) :
    ∀ x ∈ kozlovSimplex n, x 0 = 1 := by
  refine convexHull_min ?_ (convex_coord_eq 0 1)
  rintro _ ⟨_, hΔ, rfl⟩; exact fVec_zero_of_ne_bot hΔ.ne_bot

theorem injOn_projDropZero_kozlovSimplex (n : ℕ) :
    Set.InjOn projDropZero (kozlovSimplex n) := fun x hx y hy hxy ↦
  eq_of_coord_zero_eq_of_projDropZero_eq
    ((mem_kozlovSimplex_zero_eq_one n x hx).trans (mem_kozlovSimplex_zero_eq_one n y hy).symm) hxy

/-- Halfspace H-description of `projDropZero '' kozlovSimplex n` (`cor-facets`, `1 ≤ n`). -/
theorem mem_projDropZero_kozlovSimplex_iff {n : ℕ} (hn : 1 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ projDropZero '' kozlovSimplex n ↔
      x ⟨0, hn⟩ = n ∧
      (∀ j k : Fin n, j.val + 1 = k.val →
        x k / (n.choose (k.val + 1) : ℝ) ≤ x j / (n.choose (j.val + 1) : ℝ)) ∧
      0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  rw [projDropZero_kozlovSimplex, convexHull_projDropZero_properFVecSet hn,
    convexHull_completeSkeletonVec_eq_lymChainSet hn]
  simp only [lymChainSet, mem_ofPred_eq, lymRatioMap_apply]
  constructor
  · rintro ⟨h0, hstep, hn1⟩
    have h0' := h0 ⟨0, hn⟩ rfl
    rw [Nat.zero_add, Nat.choose_one_right, div_eq_one_iff_eq (Nat.cast_ne_zero.mpr (by omega))]
      at h0'
    have hn' := hn1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (Nat.sub_add_cancel hn)
    rw [Nat.sub_add_cancel hn, Nat.choose_self, Nat.cast_one, div_one] at hn'
    exact ⟨h0', hstep, hn'⟩
  · rintro ⟨h0, hstep, hn1⟩
    refine ⟨fun j hj ↦ ?_, hstep, fun j hj ↦ ?_⟩
    · have hj0 : j = ⟨0, hn⟩ := Fin.ext hj; subst hj0
      rw [Nat.zero_add, Nat.choose_one_right, h0]; exact div_self (Nat.cast_ne_zero.mpr (by omega))
    · have hjn : j = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext (by dsimp only; omega)
      subst hjn; rw [Nat.sub_add_cancel hn, Nat.choose_self, Nat.cast_one, div_one]; exact hn1

/-- Explicit coordinate facet classification of `projDropZero '' kozlovSimplex n` (`cor-facets`,
`2 ≤ n`). -/
theorem isFacet_projDropZero_kozlovSimplex_iff {n : ℕ} (hn : 2 ≤ n)
    {F : Set (EuclideanSpace ℝ (Fin n))} :
    Convex.IsFacet (projDropZero '' kozlovSimplex n) F ↔
      (∃ j k : Fin n, j.val + 1 = k.val ∧
        F = {x ∈ projDropZero '' kozlovSimplex n |
          x j / (n.choose (j.val + 1) : ℝ) = x k / (n.choose (k.val + 1) : ℝ)}) ∨
      (∃ j : Fin n, j.val + 1 = n ∧
        F = {x ∈ projDropZero '' kozlovSimplex n | x j = 0}) := by
  have hn1 : 1 ≤ n := by omega
  have hK : projDropZero '' kozlovSimplex n =
      convexHull ℝ (Set.range (completeSkeletonVec n)) :=
    (projDropZero_kozlovSimplex n).trans (convexHull_projDropZero_properFVecSet hn1)
  rw [hK, isFacet_completeSkeletonVec_iff hn]
  constructor
  · rintro ⟨j, rfl⟩; rw [completeSkeletonFacet_eq_hyperplane hn1 j, ← hK]
    by_cases hj : j.val + 1 < n
    · refine Or.inl ⟨j, ⟨j.val + 1, hj⟩, rfl, ?_⟩; ext x; simp [hj, lymRatioMap_apply]
    · refine Or.inr ⟨j, by omega, ?_⟩
      ext x; simp only [mem_ofPred_eq]; rw [dite_eq_right hj]
      simp only [lymRatioMap_apply, show j.val + 1 = n by omega, Nat.choose_self, Nat.cast_one,
        div_one]
  · rintro (⟨j, k, hjk, rfl⟩ | ⟨j, hjn, rfl⟩)
    · refine ⟨j, ?_⟩; rw [completeSkeletonFacet_eq_hyperplane hn1 j, ← hK]
      have hj : j.val + 1 < n := by omega
      have hk : k = ⟨j.val + 1, hj⟩ := Fin.ext hjk.symm
      subst hk; ext x; simp [hj, lymRatioMap_apply]
    · refine ⟨j, ?_⟩; rw [completeSkeletonFacet_eq_hyperplane hn1 j, ← hK]
      have hnot : ¬ j.val + 1 < n := by omega
      ext x; simp only [mem_ofPred_eq]; rw [dite_eq_right hnot]
      simp only [lymRatioMap_apply, hjn, Nat.choose_self, Nat.cast_one, div_one]

section FinThreeExample

theorem completeSkeletonVec_fin_three :
    completeSkeletonVec 3 0 = WithLp.toLp 2 ![3, 0, 0] ∧
    completeSkeletonVec 3 1 = WithLp.toLp 2 ![3, 3, 0] ∧
    completeSkeletonVec 3 2 = WithLp.toLp 2 ![3, 3, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> (ext k; fin_cases k <;> simp)

theorem mem_projDropZero_kozlovSimplex_fin_three_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ projDropZero '' kozlovSimplex 3 ↔
      x 0 = 3 ∧ x 1 ≤ 3 ∧ 3 * x 2 ≤ x 1 ∧ 0 ≤ x 2 := by
  rw [mem_projDropZero_kozlovSimplex_iff (by omega)]
  have hc1 : Nat.choose 3 1 = 3 := by decide
  have hc2 : Nat.choose 3 2 = 3 := by decide
  have hc3 : Nat.choose 3 3 = 1 := by decide
  constructor
  · rintro ⟨h0, hstep, h2⟩
    have h01 := hstep 0 1 rfl; have h12 := hstep 1 2 rfl
    change x 1 / (Nat.choose 3 2 : ℝ) ≤ x 0 / (Nat.choose 3 1 : ℝ) at h01
    change x 2 / (Nat.choose 3 3 : ℝ) ≤ x 1 / (Nat.choose 3 2 : ℝ) at h12
    rw [hc1, hc2] at h01; rw [hc2, hc3] at h12; change x 0 = (3 : ℝ) at h0
    norm_num at h0 h01 h12; exact ⟨h0, by linarith, by linarith, h2⟩
  · rintro ⟨h0, hx1, hx2, hx3⟩
    refine ⟨by exact_mod_cast h0, fun j k hjk ↦ ?_, hx3⟩
    fin_cases j <;> fin_cases k <;> simp at hjk
    · change x 1 / (Nat.choose 3 2 : ℝ) ≤ x 0 / (Nat.choose 3 1 : ℝ)
      rw [hc1, hc2]; norm_num; linarith
    · change x 2 / (Nat.choose 3 3 : ℝ) ≤ x 1 / (Nat.choose 3 2 : ℝ)
      rw [hc2, hc3]; norm_num; linarith

theorem isFacet_projDropZero_kozlovSimplex_fin_three :
    Convex.IsFacet (projDropZero '' kozlovSimplex 3)
      {x ∈ projDropZero '' kozlovSimplex 3 | x 1 = 3} ∧
    Convex.IsFacet (projDropZero '' kozlovSimplex 3)
      {x ∈ projDropZero '' kozlovSimplex 3 | x 1 = 3 * x 2} ∧
    Convex.IsFacet (projDropZero '' kozlovSimplex 3)
      {x ∈ projDropZero '' kozlovSimplex 3 | x 2 = 0} := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isFacet_projDropZero_kozlovSimplex_iff (by omega)]; refine Or.inl ⟨0, 1, rfl, ?_⟩
    ext x; simp only [mem_ofPred_eq]; refine and_congr_right fun hx ↦ ?_
    rw [(mem_projDropZero_kozlovSimplex_fin_three_iff.mp hx).1]; norm_num
    constructor <;> intro h <;> linarith
  · rw [isFacet_projDropZero_kozlovSimplex_iff (by omega)]; refine Or.inl ⟨1, 2, rfl, ?_⟩
    ext x; simp only [mem_ofPred_eq]; refine and_congr_right fun _ ↦ ?_
    norm_num; constructor <;> intro h <;> linarith
  · rw [isFacet_projDropZero_kozlovSimplex_iff (by omega)]; exact Or.inr ⟨2, rfl, rfl⟩

/-- Complete facet classification for `n = 3` (`ex-facets`): the three edges `x 1 = 3`,
`x 1 = 3 * x 2`, and `x 2 = 0` are the only facets of `projDropZero '' kozlovSimplex 3`. -/
theorem isFacet_projDropZero_kozlovSimplex_fin_three_iff {F : Set (EuclideanSpace ℝ (Fin 3))} :
    Convex.IsFacet (projDropZero '' kozlovSimplex 3) F ↔
      F = {x ∈ projDropZero '' kozlovSimplex 3 | x 1 = 3} ∨
      F = {x ∈ projDropZero '' kozlovSimplex 3 | x 1 = 3 * x 2} ∨
      F = {x ∈ projDropZero '' kozlovSimplex 3 | x 2 = 0} := by
  rw [isFacet_projDropZero_kozlovSimplex_iff (by omega)]
  constructor
  · rintro (⟨j, k, hjk, rfl⟩ | ⟨j, hjn, rfl⟩)
    · fin_cases j <;> fin_cases k <;> first
        | (exfalso; dsimp only at hjk; omega)
        | · left; ext x; simp only [mem_ofPred_eq]; refine and_congr_right fun hx ↦ ?_
            change x 0 / (Nat.choose 3 1 : ℝ) = x 1 / (Nat.choose 3 2 : ℝ) ↔ x 1 = 3
            rw [(mem_projDropZero_kozlovSimplex_fin_three_iff.mp hx).1]; norm_num
            constructor <;> intro h <;> linarith
        | · right; left; ext x; simp only [mem_ofPred_eq]; refine and_congr_right fun _ ↦ ?_
            change x 1 / (Nat.choose 3 2 : ℝ) = x 2 / (Nat.choose 3 3 : ℝ) ↔ x 1 = 3 * x 2
            norm_num; constructor <;> intro h <;> linarith
    · fin_cases j <;> first
        | (exfalso; dsimp only at hjn; omega)
        | (right; right; rfl)
  · rintro (rfl | rfl | rfl)
    · exact (isFacet_projDropZero_kozlovSimplex_iff (by omega)).mp
        isFacet_projDropZero_kozlovSimplex_fin_three.1
    · exact (isFacet_projDropZero_kozlovSimplex_iff (by omega)).mp
        isFacet_projDropZero_kozlovSimplex_fin_three.2.1
    · exact (isFacet_projDropZero_kozlovSimplex_iff (by omega)).mp
        isFacet_projDropZero_kozlovSimplex_fin_three.2.2

/-- Endpoint-joining and opposite-vertex identities for `n = 3` (`ex-facets`): `x 1 = 3` joins
`completeSkeletonVec 3 1` to `completeSkeletonVec 3 2` (opposite `0`), `x 1 = 3 * x 2` joins `0`
to `2` (opposite `1`), and `x 2 = 0` joins `0` to `1` (opposite `2`). -/
theorem ex_facets_fin_three_edges :
    {x ∈ projDropZero '' kozlovSimplex 3 | x 1 = 3} =
      convexHull ℝ {completeSkeletonVec 3 1, completeSkeletonVec 3 2} ∧
    {x ∈ projDropZero '' kozlovSimplex 3 | x 1 = 3 * x 2} =
      convexHull ℝ {completeSkeletonVec 3 0, completeSkeletonVec 3 2} ∧
    {x ∈ projDropZero '' kozlovSimplex 3 | x 2 = 0} =
      convexHull ℝ {completeSkeletonVec 3 0, completeSkeletonVec 3 1} := by
  have hK : projDropZero '' kozlovSimplex 3 =
      convexHull ℝ (Set.range (completeSkeletonVec 3)) :=
    (projDropZero_kozlovSimplex 3).trans (convexHull_projDropZero_properFVecSet (by omega))
  have h0 : completeSkeletonFacet 3 0 =
      convexHull ℝ {completeSkeletonVec 3 1, completeSkeletonVec 3 2} := by
    unfold completeSkeletonFacet; congr 1; ext y
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩; fin_cases i
      · exact (hi rfl).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
  have h1 : completeSkeletonFacet 3 1 =
      convexHull ℝ {completeSkeletonVec 3 0, completeSkeletonVec 3 2} := by
    unfold completeSkeletonFacet; congr 1; ext y
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩; fin_cases i
      · exact Or.inl rfl
      · exact (hi rfl).elim
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
  have h2 : completeSkeletonFacet 3 2 =
      convexHull ℝ {completeSkeletonVec 3 0, completeSkeletonVec 3 1} := by
    unfold completeSkeletonFacet; congr 1; ext y
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩; fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hi rfl).elim
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← h0, completeSkeletonFacet_eq_hyperplane (by omega) 0, ← hK]
    ext x; simp only [mem_ofPred_eq]; refine and_congr_right fun hx ↦ ?_
    rw [dite_eq_left (by decide : (0 : Fin 3).val + 1 < 3), lymRatioMap_apply, lymRatioMap_apply]
    change x 1 = 3 ↔ x 0 / (Nat.choose 3 1 : ℝ) = x 1 / (Nat.choose 3 2 : ℝ)
    rw [(mem_projDropZero_kozlovSimplex_fin_three_iff.mp hx).1]; norm_num
    constructor <;> intro h <;> linarith
  · rw [← h1, completeSkeletonFacet_eq_hyperplane (by omega) 1, ← hK]
    ext x; simp only [mem_ofPred_eq]; refine and_congr_right fun _ ↦ ?_
    rw [dite_eq_left (by decide : (1 : Fin 3).val + 1 < 3), lymRatioMap_apply, lymRatioMap_apply]
    change x 1 = 3 * x 2 ↔ x 1 / (Nat.choose 3 2 : ℝ) = x 2 / (Nat.choose 3 3 : ℝ)
    norm_num; constructor <;> intro h <;> linarith
  · rw [← h2, completeSkeletonFacet_eq_hyperplane (by omega) 2, ← hK]
    ext x; simp only [mem_ofPred_eq]; refine and_congr_right fun _ ↦ ?_
    rw [dite_eq_right (by decide : ¬ (2 : Fin 3).val + 1 < 3), lymRatioMap_apply]; norm_num

end FinThreeExample

end KozlovSimplex

end Papers.arxiv_2609_23605
