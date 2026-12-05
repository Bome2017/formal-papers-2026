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
# Properness and the Permissive Convention

Formalization of Section 5.1 (`sec-permissive`) of `arXiv:2609.23605`
(`exterior-convex_article1_latest.tex`):
the $n = 2$ non-proper counterexample, the $n$-dimensional permissive LYM simplex
(`lem-mu-permissive`), projected and unprojected permissive Kozlov theorems
(`prop-permissive-hull`), properness as a facet of $\mathrm{rasimp}(\vec b)$
(`prop-properness-facet`), the fibre decomposition
$S_n^+ = \bigsqcup_{k=0}^n \iota_k(S_k)$ (`prop-permissive-fibres`), and exact
$n = 4$ cardinality counts ($|S_4^+| = 25$ with block sizes $1, 1, 2, 5, 16$ and
$0 \notin \mathrm{conv}(S_4^+)$).

## Main declarations

- `Papers.arxiv_2609_23605.exists_permissive_notMem_projDropZero_kozlovSimplex_fin_two`
- `Papers.arxiv_2609_23605.convexHull_insert_zero_completeSkeletonVec_eq`,
  `Papers.arxiv_2609_23605.affineIndependent_cons_zero_completeSkeletonVec`,
  `Papers.arxiv_2609_23605.isSimplex_convexHull_insert_zero_completeSkeletonVec`
- `Papers.arxiv_2609_23605.projDropZero_convexHull_permissiveFVecSet`,
  `Papers.arxiv_2609_23605.convexHull_permissiveFVecSet_eq_rightAngleSimplex`,
  `Papers.arxiv_2609_23605.rightAngleSimplex_bVec_eq_insert`,
  `Papers.arxiv_2609_23605.kozlovSimplex_eq_inter_and_isFacet`
- `Papers.arxiv_2609_23605.iotaEmbed`, `Papers.arxiv_2609_23605.permissiveFVecSet_eq_biUnion`,
  `Papers.arxiv_2609_23605.pairwiseDisjoint_iotaEmbed_properFVecSet`,
  `Papers.arxiv_2609_23605.permissiveFVecSet_fin_four_counts`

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

private lemma convex_permissiveLymChainSet (n : ℕ) : Convex ℝ (permissiveLymChainSet n) :=
  fun _ hx _ hy _ _ ha hb hab ↦ by
    simp only [mem_permissiveLymChainSet_iff, map_add, map_smul, WithLp.ofLp_add,
      Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨fun j hj ↦ by linarith [mul_le_mul_of_nonneg_left (hx.1 j hj) ha,
        mul_le_mul_of_nonneg_left (hy.1 j hj) hb],
      fun j k hjk ↦ add_le_add (mul_le_mul_of_nonneg_left (hx.2.1 j k hjk) ha)
        (mul_le_mul_of_nonneg_left (hy.2.1 j k hjk) hb),
      fun j hj ↦ add_nonneg (mul_nonneg ha (hx.2.2 j hj)) (mul_nonneg hb (hy.2.2 j hj))⟩

section PermissiveConvention

/-- Counterexample (`L727-731`): at `n = 2`, `{∅, {0}}` has $f$-vector `(1, 1, 0)`, whose projection
`(1, 0)` does not lie in `projDropZero '' kozlovSimplex 2`. -/
theorem exists_permissive_notMem_projDropZero_kozlovSimplex_fin_two :
    let Δ : LowerSet (Finset (Fin 2)) := LowerSet.Iic {0}
    Δ ≠ ⊥ ∧ fVec Δ = WithLp.toLp 2 ![1, 1, 0] ∧
      projDropZero (fVec Δ) ∈ projDropZero '' permissiveFVecSet 2 ∧
      projDropZero (fVec Δ) ∉ projDropZero '' kozlovSimplex 2 := by
  let Δ : LowerSet (Finset (Fin 2)) := LowerSet.Iic {0}
  have hΔ : Δ ≠ ⊥ := LowerSet.empty_mem_finset_iff_ne_bot.mp
    (LowerSet.mem_Iic_iff.mpr (Finset.empty_subset _))
  have hf : fVec Δ = WithLp.toLp 2 ![1, 1, 0] := by
    have h0 : Δ.faceCount 0 = 1 := LowerSet.faceCount_zero_of_ne_bot hΔ
    have h1 : Δ.faceCount 1 = 1 := by
      have : Δ.facesOfCard 1 = {{0}} := by
        ext σ; simp only [LowerSet.mem_facesOfCard, LowerSet.mem_Iic_iff, Δ]; revert σ; decide
      rw [LowerSet.faceCount_def, this, Finset.card_singleton]
    have h2 : Δ.faceCount 2 = 0 := by
      have : Δ.facesOfCard 2 = ∅ := by
        ext σ; simp only [LowerSet.mem_facesOfCard, LowerSet.mem_Iic_iff, Δ]; revert σ; decide
      rw [LowerSet.faceCount_def, this, Finset.card_empty]
    ext j; fin_cases j <;> simp [h0, h1, h2]
  refine ⟨hΔ, hf, ⟨fVec Δ, ⟨Δ, hΔ, rfl⟩, rfl⟩, fun hmem ↦ ?_⟩
  have h0 := (mem_projDropZero_kozlovSimplex_iff (n := 2) (by omega)).mp hmem |>.1
  rw [hf] at h0; simp at h0

/-- **Permissive LYM chain (`lem-mu-permissive`)**: for `1 ≤ n`,
`convexHull ℝ (insert 0 (Set.range (completeSkeletonVec n))) = permissiveLymChainSet n`. -/
theorem convexHull_insert_zero_completeSkeletonVec_eq {n : ℕ} (hn : 1 ≤ n) :
    convexHull ℝ (insert (0 : EuclideanSpace ℝ (Fin n)) (Set.range (completeSkeletonVec n))) =
      permissiveLymChainSet n := by
  refine Subset.antisymm (convexHull_min ?_ (convex_permissiveLymChainSet n)) ?_
  · rintro _ (rfl | ⟨j, rfl⟩)
    · simp [mem_permissiveLymChainSet_iff]
    · have hj : completeSkeletonVec n j ∈ lymChainSet n :=
        (convexHull_completeSkeletonVec_eq_lymChainSet hn).symm ▸ subset_convexHull ℝ _ ⟨j, rfl⟩
      exact ⟨fun k hk ↦ (hj.1 k hk).le, hj.2.1, hj.2.2⟩
  · intro x hx; rw [mem_permissiveLymChainSet_iff] at hx
    let μ := lymRatioMap n x
    let w : Fin n → ℝ := fun j ↦ if hj : j.val + 1 < n then μ j - μ ⟨j.val + 1, hj⟩ else μ j
    let w₀ : ℝ := 1 - μ ⟨0, hn⟩
    obtain ⟨hsum_w, hpt⟩ := lym_weights_combo hn x
    let c : Fin (n + 1) → ℝ := Fin.cons (α := fun _ ↦ ℝ) w₀ w
    let v : Fin (n + 1) → EuclideanSpace ℝ (Fin n) :=
      Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) 0 (completeSkeletonVec n)
    have heq : ∑ i : Fin (n + 1), c i • v i = x := by
      rw [Fin.sum_univ_succ]; simp only [c, v, Fin.cons_zero, Fin.cons_succ, smul_zero, zero_add]
      exact hpt
    have hc_sum : ∑ i : Fin (n + 1), c i = 1 := by
      rw [Fin.sum_univ_succ]; simp only [c, Fin.cons_zero, Fin.cons_succ, w₀]; linarith [hsum_w]
    rw [← heq]
    exact (convex_convexHull ℝ _).sum_mem
      (fun i _ ↦ Fin.cases (sub_nonneg.mpr (hx.1 ⟨0, hn⟩ rfl)) (fun j ↦ by
        dsimp only [c, w]; simp only [Fin.cons_succ]; split_ifs with hj
        · exact sub_nonneg.mpr (hx.2.1 j ⟨j.val + 1, hj⟩ rfl)
        · exact hx.2.2 j (by omega)) i)
      hc_sum fun i _ ↦ subset_convexHull ℝ _ (Fin.cases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) i)

/-- Affine independence of `0, completeSkeletonVec n 0, ..., completeSkeletonVec n (n - 1)`
(`lem-mu-permissive`). -/
theorem affineIndependent_cons_zero_completeSkeletonVec (n : ℕ) :
    AffineIndependent ℝ
      (Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) 0 (completeSkeletonVec n)) := by
  let v := Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) 0 (completeSkeletonVec n)
  rw [affineIndependent_iff_linearIndependent_vsub ℝ v 0]
  have hsub : (fun i : {x : Fin (n + 1) // x ≠ 0} ↦ v i.1 -ᵥ v 0) =
      fun i ↦ completeSkeletonVec n (i.1.pred i.2) := by
    ext i k
    have hi : v i.1 = completeSkeletonVec n (i.1.pred i.2) := by
      rcases i with ⟨i, hi0⟩; obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi0; rfl
    simp [vsub_eq_sub, hi, v]
  rw [hsub]
  exact (linearIndependent_completeSkeletonVec n).comp _ fun i₁ i₂ h ↦ Subtype.ext (by
    have := congrArg Fin.succ h; simpa [Fin.succ_pred] using this)

/-- The permissive LYM simplex is a full-dimensional `Convex.IsSimplex` (`lem-mu-permissive`). -/
theorem isSimplex_convexHull_insert_zero_completeSkeletonVec (n : ℕ) :
    Convex.IsSimplex
      (convexHull ℝ (insert (0 : EuclideanSpace ℝ (Fin n))
        (Set.range (completeSkeletonVec n)))) := by
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let e : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1) ≃ Fin (n + 1) :=
    finCongr (congrArg (· + 1) hrank)
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n))
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨Fin.cons (α := fun _ ↦ EuclideanSpace ℝ (Fin n)) 0 (completeSkeletonVec n) ∘ e,
      (affineIndependent_cons_zero_completeSkeletonVec n).comp_embedding e.toEmbedding⟩
  refine ⟨s, ?_⟩
  rw [Affine.Simplex.closedSimplex_def, Set.range_comp, e.range_eq_univ, Set.image_univ]
  refine congrArg (convexHull ℝ) ?_; ext y; simp only [Set.mem_insert_iff, Set.mem_range]
  refine ⟨fun h ↦ h.elim (fun hy ↦ ⟨0, hy.symm⟩) fun ⟨j, hj⟩ ↦ ⟨j.succ, hj⟩, fun ⟨i, hi⟩ ↦ ?_⟩
  subst hi; by_cases hi0 : i = 0
  · subst hi0; exact Or.inl rfl
  · obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi0; exact Or.inr ⟨j, rfl⟩

/-- Projected permissive Kozlov theorem (`prop-permissive-hull`, `1 ≤ n`). -/
theorem projDropZero_convexHull_permissiveFVecSet {n : ℕ} (hn : 1 ≤ n) :
    projDropZero '' convexHull ℝ (permissiveFVecSet n) =
      convexHull ℝ (insert (0 : EuclideanSpace ℝ (Fin n)) (Set.range (completeSkeletonVec n))) := by
  rw [projDropZero.image_convexHull]
  refine Subset.antisymm ?_ (convexHull_min ?_ (convex_convexHull ℝ _))
  · rw [convexHull_insert_zero_completeSkeletonVec_eq hn]
    refine convexHull_min ?_ (convex_permissiveLymChainSet n)
    rintro _ ⟨_, ⟨Δ, hΔ, rfl⟩, rfl⟩
    simp only [mem_permissiveLymChainSet_iff, lymRatioMap_apply, projDropZero_apply,
      fVec_apply, Fin.val_succ]
    refine ⟨fun j hj ↦ ?_, fun j k hjk ↦ ?_, fun j _ ↦ by positivity⟩
    · rw [hj, zero_add, Nat.choose_one_right, div_le_one (Nat.cast_pos.mpr hn)]
      have h1 : Δ.faceCount 1 ≤ n := by
        rw [LowerSet.faceCount_def]
        calc (Δ.facesOfCard 1).card
            ≤ ((Finset.univ : Finset (Fin n)).powersetCard 1).card :=
              Finset.card_le_card fun σ hσ ↦
                Finset.mem_powersetCard_univ.mpr (LowerSet.mem_facesOfCard.mp hσ).2
          _ = n := by simp
      exact_mod_cast h1
    · rw [← hjk]; exact local_lym_div Δ (by omega)
  · rintro _ (rfl | ⟨j, rfl⟩)
    · let Δ₀ : LowerSet (Finset (Fin n)) := LowerSet.Iic ∅
      have hΔ₀ : Δ₀ ≠ ⊥ := LowerSet.empty_mem_finset_iff_ne_bot.mp
        (LowerSet.mem_Iic_iff.mpr (Finset.empty_subset _))
      have hp : projDropZero (fVec Δ₀) = 0 := by
        ext k; simp only [projDropZero_apply, fVec_apply, WithLp.ofLp_zero, Pi.zero_apply,
          Fin.val_succ, Nat.cast_eq_zero]
        have hf : Δ₀.facesOfCard (k.val + 1) = ∅ := by
          ext σ; simp only [LowerSet.mem_facesOfCard, LowerSet.mem_Iic_iff,
            Finset.subset_empty, Finset.notMem_empty, iff_false, not_and, Δ₀]
          intro h; subst h; simp
        rw [LowerSet.faceCount_def, hf, Finset.card_empty]
      exact hp ▸ subset_convexHull ℝ _ ⟨fVec Δ₀, ⟨Δ₀, hΔ₀, rfl⟩, rfl⟩
    · exact subset_convexHull ℝ _ ⟨fVec (completeSkeletonComplex n (j.val + 1)),
        ⟨completeSkeletonComplex n (j.val + 1),
          (isSimplicialComplex_completeSkeletonComplex (by omega)).ne_bot, rfl⟩,
        projDropZero_fVec_completeSkeletonComplex n j⟩

private abbrev bVec (n : ℕ) : Fin (n + 1) → ℝ := fun j ↦ (n.choose j.val : ℝ)
private lemma mem_convexHull_permissiveFVecSet_zero_eq_one (n : ℕ) :
    ∀ x ∈ convexHull ℝ (permissiveFVecSet n), x 0 = 1 :=
  convexHull_min (by rintro _ ⟨Δ, hΔ, rfl⟩; exact fVec_zero_of_ne_bot hΔ) (convex_coord_eq 0 1)
private lemma mem_rightAngleSimplex_bVec_zero_eq_one (n : ℕ) :
    ∀ x ∈ rightAngleSimplex (bVec n), x 0 = 1 :=
  convexHull_min (by rintro _ ⟨j, rfl⟩; simp [legVertex_apply]) (convex_coord_eq 0 1)
private lemma projDropZero_legVertex_bVec_zero (n : ℕ) :
    projDropZero (legVertex (bVec n) 0) = 0 := by ext k; simp [legVertex_apply, Fin.succ_ne_zero]
private lemma projDropZero_legVertex_bVec_succ (n : ℕ) (j : Fin n) :
    projDropZero (legVertex (bVec n) j.succ) = completeSkeletonVec n j := by
  ext k; simp [legVertex_apply, completeSkeletonVec_apply, bVec, Fin.succ_le_succ_iff]

/-- **Unprojected permissive Kozlov theorem (`prop-permissive-hull`, `1 ≤ n`)**:
`convexHull ℝ (permissiveFVecSet n) = rightAngleSimplex (fun j ↦ (n.choose j.val : ℝ))`. -/
theorem convexHull_permissiveFVecSet_eq_rightAngleSimplex {n : ℕ} (hn : 1 ≤ n) :
    convexHull ℝ (permissiveFVecSet n) =
      rightAngleSimplex (fun j : Fin (n + 1) ↦ (n.choose j.val : ℝ)) := by
  have hproj : projDropZero '' rightAngleSimplex (bVec n) =
      convexHull ℝ (insert (0 : EuclideanSpace ℝ (Fin n)) (Set.range (completeSkeletonVec n))) := by
    rw [rightAngleSimplex_def, projDropZero.image_convexHull]
    congr 1; ext y; simp only [Set.mem_image, Set.mem_range, Set.mem_insert_iff]
    refine ⟨fun ⟨_, ⟨i, hi⟩, hiy⟩ ↦ by
        subst hi; subst hiy; exact Fin.cases (Or.inl (projDropZero_legVertex_bVec_zero n))
          (fun j ↦ Or.inr ⟨j, (projDropZero_legVertex_bVec_succ n j).symm⟩) i,
      fun h ↦ h.elim (fun hy ↦ ⟨legVertex (bVec n) 0, ⟨0, rfl⟩,
          (projDropZero_legVertex_bVec_zero n).trans hy.symm⟩)
        fun ⟨j, hj⟩ ↦ ⟨legVertex (bVec n) j.succ, ⟨j.succ, rfl⟩,
          (projDropZero_legVertex_bVec_succ n j).trans hj⟩⟩
  have hsame := (projDropZero_convexHull_permissiveFVecSet hn).trans hproj.symm
  ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨y, hy, hyx⟩ := hsame ▸ mem_image_of_mem _ hx
    exact (eq_of_coord_zero_eq_of_projDropZero_eq ((mem_convexHull_permissiveFVecSet_zero_eq_one n x
      hx).trans (mem_rightAngleSimplex_bVec_zero_eq_one n y hy).symm) hyx.symm) ▸ hy
  · obtain ⟨y, hy, hyx⟩ := hsame.symm ▸ mem_image_of_mem _ hx
    exact (eq_of_coord_zero_eq_of_projDropZero_eq ((mem_rightAngleSimplex_bVec_zero_eq_one n x
      hx).trans (mem_convexHull_permissiveFVecSet_zero_eq_one n y hy).symm) hyx.symm) ▸ hy

/-- **Cone representation (`prop-properness-facet`)**: for `1 ≤ n`,
`rightAngleSimplex (fun j ↦ (n.choose j.val : ℝ))` equals
`convexHull ℝ (insert (EuclideanSpace.single 0 1) (kozlovSimplex n))`. -/
theorem rightAngleSimplex_bVec_eq_insert {n : ℕ} (hn : 1 ≤ n) :
    rightAngleSimplex (fun j : Fin (n + 1) ↦ (n.choose j.val : ℝ)) =
      convexHull ℝ
        (insert (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) (kozlovSimplex n)) := by
  let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
  have he₀ : legVertex (bVec n) 0 = e₀ := by
    ext k; refine Fin.cases (by simp [bVec, e₀]) (fun j ↦ ?_) k
    simp [legVertex_apply, Fin.succ_ne_zero, (Fin.succ_pos j).not_ge, e₀]
  have hsucc : ∀ j : Fin n, legVertex (bVec n) j.succ ∈ kozlovSimplex n := fun j ↦ by
    have hfv : fVec (completeSkeletonComplex n (j.val + 1)) = legVertex (bVec n) j.succ := by
      ext k; refine Fin.cases ?_ (fun m ↦ ?_) k
      · simp [fVec_apply, (isSimplicialComplex_completeSkeletonComplex (n := n)
          (by omega : 1 ≤ j.val + 1)).faceCount_zero, legVertex_apply, bVec]
      · simp only [fVec_apply, Fin.val_succ, legVertex_apply, bVec, Fin.succ_le_succ_iff]
        split_ifs with hm
        · rw [faceCount_completeSkeletonComplex_of_le (Nat.add_le_add_right hm 1)]
        · rw [faceCount_completeSkeletonComplex_of_gt
            (Nat.add_lt_add_right (Fin.not_le.mp hm) 1), Nat.cast_zero]
    exact hfv ▸ subset_convexHull ℝ _ ⟨completeSkeletonComplex n (j.val + 1),
      isSimplicialComplex_completeSkeletonComplex (by omega), rfl⟩
  refine Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
    (convexHull_min ?_ (convex_convexHull ℝ _))
  · rintro _ ⟨i, rfl⟩
    exact Fin.cases (he₀ ▸ subset_convexHull ℝ _ (Or.inl rfl))
      (fun j ↦ subset_convexHull ℝ _ (Or.inr (hsucc j))) i
  · rintro x (hx | hx)
    · rw [hx]; change e₀ ∈ rightAngleSimplex (bVec n)
      rw [← he₀]; exact subset_convexHull ℝ _ ⟨0, rfl⟩
    · rw [← convexHull_permissiveFVecSet_eq_rightAngleSimplex hn]
      exact convexHull_mono (properFVecSet_subset_permissiveFVecSet n) hx

theorem single_zero_notMem_kozlovSimplex {n : ℕ} (hn : 1 ≤ n) :
    EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) ∉ kozlovSimplex n := by
  intro hmem
  have heq : (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) ⟨1, by omega⟩ = (n : ℝ) :=
    convexHull_min (by rintro _ ⟨Δ, hΔ, rfl⟩; simp [hΔ.faceCount_one])
      (convex_coord_eq ⟨1, by omega⟩ n) hmem
  have hzero : (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) ⟨1, by omega⟩ = 0 := by
    simp [Fin.ext_iff]
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; linarith

/-- **Properness is a facet (`prop-properness-facet`)**: for `1 ≤ n`, `kozlovSimplex n` is the
facet (`Convex.IsFacet`) of `rightAngleSimplex (fun j ↦ (n.choose j.val : ℝ))` cut out by
`x 1 = n`. -/
theorem kozlovSimplex_eq_inter_and_isFacet {n : ℕ} (hn : 1 ≤ n) :
    let P := rightAngleSimplex (fun j : Fin (n + 1) ↦ (n.choose j.val : ℝ))
    kozlovSimplex n = {x ∈ P | x ⟨1, by omega⟩ = (n : ℝ)} ∧ Convex.IsFacet P (kozlovSimplex n) := by
  intro P; let u : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  have hconv_le : Convex ℝ {x : EuclideanSpace ℝ (Fin (n + 1)) | x ⟨1, by omega⟩ ≤ (n : ℝ)} :=
    fun _ hx _ hy _ _ ha hb hab ↦ by
      simp only [mem_ofPred_eq, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul] at hx hy ⊢; nlinarith
  have hle_P : ∀ x ∈ P, x ⟨1, by omega⟩ ≤ (n : ℝ) := convexHull_min (by
    rintro _ ⟨j, rfl⟩; simp only [mem_ofPred_eq, legVertex_apply]
    split_ifs <;> [rw [Nat.choose_one_right]; positivity]) hconv_le
  have heq_K : ∀ x ∈ kozlovSimplex n, x ⟨1, by omega⟩ = (n : ℝ) :=
    convexHull_min (by rintro _ ⟨Δ, hΔ, rfl⟩; simp [hΔ.faceCount_one])
      (convex_coord_eq ⟨1, by omega⟩ n)
  have hK_sub_P : kozlovSimplex n ⊆ P := by
    dsimp only [P]; rw [← convexHull_permissiveFVecSet_eq_rightAngleSimplex hn]
    exact convexHull_mono (properFVecSet_subset_permissiveFVecSet n)
  have hy0_mem : fVec (completeSkeletonComplex n 1) ∈ kozlovSimplex n :=
    subset_convexHull ℝ _ ⟨completeSkeletonComplex n 1,
      isSimplicialComplex_completeSkeletonComplex le_rfl, rfl⟩
  have hK_eq : kozlovSimplex n = {x ∈ P | x ⟨1, by omega⟩ = (n : ℝ)} := by
    refine Subset.antisymm (fun x hx ↦ ⟨hK_sub_P hx, heq_K x hx⟩) fun x ⟨hxP, hx1⟩ ↦ ?_
    have hx_perm : projDropZero x ∈ permissiveLymChainSet n := by
      rw [← convexHull_insert_zero_completeSkeletonVec_eq hn,
        ← projDropZero_convexHull_permissiveFVecSet hn,
        convexHull_permissiveFVecSet_eq_rightAngleSimplex hn]
      exact mem_image_of_mem _ hxP
    have hx_lym : projDropZero x ∈ projDropZero '' kozlovSimplex n := by
      rw [projDropZero_kozlovSimplex, convexHull_projDropZero_properFVecSet hn,
        convexHull_completeSkeletonVec_eq_lymChainSet hn]
      refine ⟨fun j hj ↦ ?_, hx_perm.2.1, hx_perm.2.2⟩
      have hj0 : j = ⟨0, hn⟩ := Fin.ext hj; subst hj0
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [lymRatioMap_apply, projDropZero_apply, hx1, div_self hn0]
    obtain ⟨y, hyK, hyx⟩ := hx_lym
    exact (eq_of_coord_zero_eq_of_projDropZero_eq ((mem_rightAngleSimplex_bVec_zero_eq_one n x
      hxP).trans (mem_kozlovSimplex_zero_eq_one n y hyK).symm) hyx.symm) ▸ hyK
  have hsupp : kozlovSimplex n = Convex.supportFaceSet P u := by
    rw [hK_eq]; ext x
    simp only [mem_ofPred_eq, Convex.mem_supportFaceSet_iff, u, EuclideanSpace.inner_single_right,
      conj_trivial, one_mul]
    refine and_congr_right fun hxP ↦ ⟨fun hx1 y hyP ↦ by rw [hx1]; exact hle_P y hyP, fun hmax ↦ ?_⟩
    have hge := hmax _ (hK_sub_P hy0_mem); rw [heq_K _ hy0_mem] at hge
    exact le_antisymm (hle_P x hxP) hge
  have hKneP : kozlovSimplex n ≠ P := fun h ↦ single_zero_notMem_kozlovSimplex hn
    (h ▸ subset_convexHull ℝ _ (by
      have h0 : legVertex (bVec n) 0 = EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) := by
        ext k; refine Fin.cases (by simp [bVec]) (fun j ↦ ?_) k
        simp [legVertex_apply, Fin.succ_ne_zero, (Fin.succ_pos j).not_ge]
      rw [← h0]; exact ⟨0, rfl⟩))
  have hdimP : Convex.affineDim P = n := by
    simpa [P] using affineDim_rightAngleSimplex (n := n + 1) (by omega) fun j _ ↦
      (Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp j.isLt))).ne'
  have hdimK : Convex.affineDim (kozlovSimplex n) = n - 1 := by
    have hinj : Function.Injective (projDropZero.domRestrict (vectorSpan ℝ (kozlovSimplex n))) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨v, hv⟩ hker
      rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hker
      have hv0 : v 0 = 0 := by
        have hzero : vectorSpan ℝ (kozlovSimplex n) ≤
            LinearMap.ker ((LinearMap.proj (R := ℝ) (ι := Fin (n + 1)) (φ := fun _ ↦ ℝ) 0).comp
              (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).toLinearMap) := by
          rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
          simp [mem_kozlovSimplex_zero_eq_one n x hx, mem_kozlovSimplex_zero_eq_one n y hy]
        simpa using hzero hv
      exact Subtype.ext (eq_of_coord_zero_eq_of_projDropZero_eq hv0 (by simpa using hker))
    have hrank := (LinearEquiv.ofInjective _ hinj).finrank_eq
    have hmap : Submodule.map projDropZero (vectorSpan ℝ (kozlovSimplex n)) =
        vectorSpan ℝ (projDropZero '' kozlovSimplex n) :=
      AffineMap.map_vectorSpan projDropZero.toAffineMap (s := kozlovSimplex n)
    have hrange : LinearMap.range (projDropZero.domRestrict (vectorSpan ℝ (kozlovSimplex n))) =
        vectorSpan ℝ (projDropZero '' kozlovSimplex n) := by
      rw [← hmap]; ext w; simp [Submodule.mem_map]
    rw [hrange] at hrank
    rw [Convex.affineDim_def, hrank, ← Convex.affineDim_def, projDropZero_kozlovSimplex,
      affineDim_projDropZero_properFVecSet hn]
  exact ⟨hK_eq, hsupp ▸ Convex.isFace_supportFaceSet P u, ⟨_, hy0_mem⟩, hKneP,
    by rw [hdimK, hdimP, Nat.sub_add_cancel hn]⟩

/-- The zero-padding embedding `ι_k : ℝ^{k+1} →ₗ[ℝ] ℝ^{n+1}` (`prop-permissive-fibres`). -/
noncomputable def iotaEmbed (k n : ℕ) (hk : k ≤ n) :
    EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  shiftLinearMap 0 (by omega : 0 + (k + 1) ≤ n + 1)
@[simp] theorem iotaEmbed_apply_cast {k n : ℕ} (hk : k ≤ n)
    (x : EuclideanSpace ℝ (Fin (k + 1))) (j : Fin (k + 1)) :
    iotaEmbed k n hk x ⟨j.val, by omega⟩ = x j := by
  rw [iotaEmbed, shiftLinearMap_apply, dite_eq_left ⟨Nat.zero_le _, by simp [j.isLt]⟩]
  exact congrArg x.ofLp (Fin.ext (by simp))
theorem iotaEmbed_apply_ge {k n : ℕ} (hk : k ≤ n)
    (x : EuclideanSpace ℝ (Fin (k + 1))) {j : Fin (n + 1)} (hj : k + 1 ≤ j.val) :
    iotaEmbed k n hk x j = 0 :=
  shiftLinearMap_apply_ge 0 (by omega : 0 + (k + 1) ≤ n + 1) x (by omega)
theorem injective_iotaEmbed (k n : ℕ) (hk : k ≤ n) :
    Function.Injective (iotaEmbed k n hk) := injective_shiftLinearMap 0 (by omega)

private lemma faceCount_map_of_mem_subset {k n : ℕ} (emb : Fin k ↪ Fin n)
    {Δ : LowerSet (Finset (Fin n))} {Δ' : LowerSet (Finset (Fin k))}
    (hmem : ∀ τ : Finset (Fin k), τ ∈ Δ' ↔ τ.map emb ∈ Δ)
    (hsub : ∀ σ ∈ Δ, σ ⊆ Finset.univ.map emb) (j : ℕ) :
    Δ.faceCount j = Δ'.faceCount j := by
  rw [LowerSet.faceCount_def, LowerSet.faceCount_def]; symm
  refine Finset.card_bij (fun τ _ ↦ τ.map emb) (fun τ hτ ↦ by
    rw [LowerSet.mem_facesOfCard] at hτ ⊢
    exact ⟨(hmem τ).mp hτ.1, by rw [Finset.card_map, hτ.2]⟩)
    (fun _ _ _ _ h ↦ Finset.map_injective emb h) (fun σ hσ ↦ ?_)
  rw [LowerSet.mem_facesOfCard] at hσ
  let τ : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ emb i ∈ σ
  have hmap : τ.map emb = σ := by
    ext x; simp only [Finset.mem_map, τ, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi, hix⟩ ↦ hix ▸ hi, fun hx ↦ ?_⟩
    obtain ⟨i, _, hix⟩ := Finset.mem_map.mp (hsub σ hσ.1 hx); exact ⟨i, hix ▸ hx, hix⟩
  refine ⟨τ, LowerSet.mem_facesOfCard.mpr ⟨(hmem τ).mpr (hmap ▸ hσ.1), ?_⟩, hmap⟩
  rw [← Finset.card_map emb, hmap, hσ.2]

private lemma fVec_eq_iotaEmbed_of_emb {k n : ℕ} (hk : k ≤ n) (emb : Fin k ↪ Fin n)
    {Δ : LowerSet (Finset (Fin n))} {Δ' : LowerSet (Finset (Fin k))}
    (hmem : ∀ τ : Finset (Fin k), τ ∈ Δ' ↔ τ.map emb ∈ Δ)
    (hsub : ∀ σ ∈ Δ, σ ⊆ Finset.univ.map emb) :
    fVec Δ = iotaEmbed k n hk (fVec Δ') := by
  ext j; by_cases hj : j.val < k + 1
  · have hj_eq : j = ⟨(⟨j.val, hj⟩ : Fin (k + 1)).val, by omega⟩ := Fin.ext rfl
    rw [hj_eq, iotaEmbed_apply_cast]; simp only [fVec_apply]
    rw [faceCount_map_of_mem_subset emb hmem hsub]
  · rw [iotaEmbed_apply_ge hk _ (by omega), fVec_apply, Nat.cast_eq_zero]
    have hfaces : Δ.facesOfCard j.val = ∅ := by
      ext σ; simp only [LowerSet.mem_facesOfCard, Finset.notMem_empty, iff_false, not_and]
      intro hσ hcard
      have := Finset.card_le_card (hsub σ hσ)
      rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at this; omega
    rw [LowerSet.faceCount_def, hfaces, Finset.card_empty]

/-- **Fibre decomposition (`prop-permissive-fibres`)**: for every `n : ℕ` (including `n = 0`),
`permissiveFVecSet n = ⋃ k : Fin (n + 1), iotaEmbed k.val n ... '' properFVecSet k.val`. -/
theorem permissiveFVecSet_eq_biUnion (n : ℕ) :
    permissiveFVecSet n =
      ⋃ k : Fin (n + 1),
        iotaEmbed k.val n (Nat.lt_succ_iff.mp k.isLt) '' properFVecSet k.val := by
  ext v; simp only [mem_permissiveFVecSet_iff, mem_iUnion, mem_image, mem_properFVecSet_iff]
  constructor
  · rintro ⟨Δ, hΔ, rfl⟩
    let V : Finset (Fin n) := {i : Fin n | ({i} : Finset (Fin n)) ∈ Δ}.toFinite.toFinset
    have hV_iff : ∀ i : Fin n, i ∈ V ↔ ({i} : Finset (Fin n)) ∈ Δ := fun i ↦ by simp [V]
    let k := V.card
    have hk : k ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ V
    let e : Fin k ≃ V := V.equivFin.symm
    let emb : Fin k ↪ Fin n := ⟨fun i ↦ (e i).1, fun i₁ i₂ h ↦ e.injective (Subtype.ext h)⟩
    let Δ' : LowerSet (Finset (Fin k)) :=
      ⟨{τ : Finset (Fin k) | τ.map emb ∈ Δ},
        fun _ _ hτ hmem ↦ Δ.lower (Finset.map_subset_map.mpr hτ) hmem⟩
    have hΔ' : IsSimplicialComplex Δ' := ⟨by
      change (∅ : Finset (Fin k)).map emb ∈ Δ
      simpa using LowerSet.empty_mem_finset_iff_ne_bot.mpr hΔ,
      fun i ↦ by
        change ({i} : Finset (Fin k)).map emb ∈ Δ
        rw [Finset.map_singleton emb i]; exact (hV_iff (e i).1).mp (e i).2⟩
    have hsub : ∀ σ ∈ Δ, σ ⊆ Finset.univ.map emb := fun σ hσ x hx ↦
      Finset.mem_map.mpr ⟨e.symm ⟨x, (hV_iff x).mpr (Δ.lower (Finset.singleton_subset_iff.mpr hx)
        hσ)⟩, Finset.mem_univ _, congrArg Subtype.val (e.apply_symm_apply _)⟩
    exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, fVec Δ', ⟨Δ', hΔ', rfl⟩,
      (fVec_eq_iotaEmbed_of_emb hk emb (fun _ ↦ Iff.rfl) hsub).symm⟩
  · rintro ⟨⟨k, hk_lt⟩, _, ⟨Δ', hΔ', rfl⟩, rfl⟩
    have hk : k ≤ n := Nat.lt_succ_iff.mp hk_lt
    let emb : Fin k ↪ Fin n := ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩,
      fun _ _ h ↦ by ext; simpa using congrArg Fin.val h⟩
    let Δ : LowerSet (Finset (Fin n)) :=
      ⟨{σ : Finset (Fin n) | ∃ τ ∈ Δ', τ.map emb = σ}, fun _ σ₂ hsub ⟨τ, hτ, hσ₁⟩ ↦ by
        let τ₂ : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ emb i ∈ σ₂
        refine ⟨τ₂, Δ'.lower (fun i hi ↦ ?_) hτ, ?_⟩
        · obtain ⟨j, hjτ, hji⟩ := Finset.mem_map.mp (hσ₁ ▸ hsub (Finset.mem_filter.mp hi).2)
          exact emb.injective hji ▸ hjτ
        · ext x; simp only [Finset.mem_map, τ₂, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨i, hi, hix⟩ ↦ hix ▸ hi, fun hx ↦ ?_⟩
          obtain ⟨i, _, hix⟩ := Finset.mem_map.mp (hσ₁ ▸ hsub hx); exact ⟨i, hix ▸ hx, hix⟩⟩
    exact ⟨Δ, LowerSet.empty_mem_finset_iff_ne_bot.mp ⟨∅, hΔ'.1, by simp⟩,
      fVec_eq_iotaEmbed_of_emb hk emb
        (fun τ ↦ ⟨fun h ↦ ⟨τ, h, rfl⟩, fun ⟨_, hτ', heq⟩ ↦ Finset.map_injective emb heq ▸ hτ'⟩)
        fun _ ⟨τ, _, hσ⟩ ↦ hσ ▸ Finset.map_subset_map.mpr (Finset.subset_univ τ)⟩

/-- Disjointness of the `f_1 = k` blocks in `permissiveFVecSet n` (`prop-permissive-fibres`). -/
theorem pairwiseDisjoint_iotaEmbed_properFVecSet (n : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin (n + 1))) fun k : Fin (n + 1) ↦
      iotaEmbed k.val n (Nat.lt_succ_iff.mp k.isLt) '' properFVecSet k.val := by
  intro k₁ _ k₂ _ hne; rw [Function.onFun, Set.disjoint_left]
  rintro v ⟨v₁, ⟨Δ₁, hΔ₁, rfl⟩, rfl⟩ ⟨v₂, ⟨Δ₂, hΔ₂, rfl⟩, heq⟩
  apply hne; ext; rcases Nat.eq_zero_or_pos n with rfl | hn; · omega
  have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z ⟨1, by omega⟩) heq
  have val_at (k : ℕ) (hk : k ≤ n) (Δ : LowerSet (Finset (Fin k))) (hΔ : IsSimplicialComplex Δ) :
      iotaEmbed k n hk (fVec Δ) ⟨1, by omega⟩ = (k : ℝ) := by
    by_cases hk0 : k = 0
    · subst hk0; rw [iotaEmbed_apply_ge (Nat.zero_le n) _ le_rfl, Nat.cast_zero]
    · have h1 : (1 : ℕ) < k + 1 := by omega
      have heq1 : (⟨1, by omega⟩ : Fin (n + 1)) = ⟨(⟨1, h1⟩ : Fin (k + 1)).val, by omega⟩ := rfl
      rw [heq1, iotaEmbed_apply_cast, fVec_apply]; simp [hΔ.faceCount_one]
  rw [val_at k₁.val _ Δ₁ hΔ₁, val_at k₂.val _ Δ₂ hΔ₂, Nat.cast_inj] at hcoord
  exact hcoord.symm

section FinFourCounts

private lemma mem_properFVecSet_iff_isKruskalKatonaSeq {k : ℕ} (hk : 1 ≤ k)
    {v : EuclideanSpace ℝ (Fin (k + 1))} :
    v ∈ properFVecSet k ↔ ∃ h : ℕ → ℕ, LowerSet.isKruskalKatonaSeq k h ∧ h 1 = k ∧
      ∀ j : Fin (k + 1), v j = (h j.val : ℝ) := by
  constructor
  · rintro ⟨Δ, hΔ, rfl⟩
    exact ⟨Δ.faceCount, (LowerSet.exists_faceCount_eq_iff hk).mp ⟨Δ, hΔ.ne_bot, fun _ _ ↦ rfl⟩,
      hΔ.faceCount_one, fun _ ↦ rfl⟩
  · rintro ⟨h, hkk, h1, hv⟩
    obtain ⟨Δ, hΔ_ne, hh⟩ := (LowerSet.exists_faceCount_eq_iff hk).mpr hkk
    have hfaces1 : Δ.facesOfCard 1 = (Finset.univ : Finset (Fin k)).powersetCard 1 :=
      Finset.eq_of_subset_of_card_le (fun _ hσ ↦ Finset.mem_powersetCard_univ.mpr
        (LowerSet.mem_facesOfCard.mp hσ).2) (by
          rw [← LowerSet.faceCount_def, hh 1 hk, h1, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin, Nat.choose_one_right])
    have hΔ : IsSimplicialComplex Δ := ⟨LowerSet.empty_mem_finset_iff_ne_bot.mpr hΔ_ne, fun i ↦
      (LowerSet.mem_facesOfCard.mp (hfaces1 ▸ Finset.mem_powersetCard_univ.mpr
        (Finset.card_singleton i))).1⟩
    exact ⟨Δ, hΔ, by ext j; rw [fVec_apply, hh j.val (Nat.lt_succ_iff.mp j.isLt), hv j]⟩

private noncomputable def tupleToFVec {k : ℕ} (t : Fin (k + 1) → ℕ) :
    EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 fun j ↦ (t j : ℝ)

private lemma injective_tupleToFVec (k : ℕ) : Function.Injective (tupleToFVec (k := k)) :=
  fun _ _ h ↦ funext fun j ↦ Nat.cast_injective <|
    congrArg (fun z : EuclideanSpace ℝ (Fin (k + 1)) ↦ z j) h

private lemma ncard_properFVecSet_of_tuples {k : ℕ} (hk : 1 ≤ k)
    (S : Finset (Fin (k + 1) → ℕ))
    (h1 : ∀ h : ℕ → ℕ, LowerSet.isKruskalKatonaSeq k h → h 1 = k →
      (fun j : Fin (k + 1) ↦ h j.val) ∈ S)
    (h2 : ∀ t ∈ S, LowerSet.isKruskalKatonaSeq k (fun j ↦ if h : j < k + 1 then t ⟨j, h⟩ else 0) ∧
      t ⟨1, by omega⟩ = k) :
    (properFVecSet k).ncard = S.card := by
  have heq : properFVecSet k = (S.image tupleToFVec : Set _) := by
    ext v; rw [mem_properFVecSet_iff_isKruskalKatonaSeq hk, Finset.mem_coe, Finset.mem_image]
    refine ⟨fun ⟨h, hkk, hh1, hv⟩ ↦ ⟨_, h1 h hkk hh1, by ext j; exact (hv j).symm⟩,
      fun ⟨t, ht, hv⟩ ↦ ⟨fun j ↦ if h : j < k + 1 then t ⟨j, h⟩ else 0, (h2 t ht).1, ?_,
        fun j ↦ by simp [← hv, tupleToFVec, j.isLt]⟩⟩
    dsimp only; rw [dite_eq_left (by omega : 1 < k + 1)]; exact (h2 t ht).2
  rw [heq, Set.ncard_coe_finset, Finset.card_image_of_injective _ (injective_tupleToFVec k)]

private def properTuples2 : Finset (Fin 3 → ℕ) := {![1, 2, 0], ![1, 2, 1]}
private def properTuples3 : Finset (Fin 4 → ℕ) :=
  {![1, 3, 0, 0], ![1, 3, 1, 0], ![1, 3, 2, 0], ![1, 3, 3, 0], ![1, 3, 3, 1]}
private def properTuples4 : Finset (Fin 5 → ℕ) :=
  {![1, 4, 0, 0, 0], ![1, 4, 1, 0, 0], ![1, 4, 2, 0, 0], ![1, 4, 3, 0, 0], ![1, 4, 3, 1, 0],
   ![1, 4, 4, 0, 0], ![1, 4, 4, 1, 0], ![1, 4, 5, 0, 0], ![1, 4, 5, 1, 0], ![1, 4, 5, 2, 0],
   ![1, 4, 6, 0, 0], ![1, 4, 6, 1, 0], ![1, 4, 6, 2, 0], ![1, 4, 6, 3, 0], ![1, 4, 6, 4, 0],
   ![1, 4, 6, 4, 1]}

private lemma properFVecSet_zero_ncard : (properFVecSet 0).ncard = 1 := by
  have heq : properFVecSet 0 = {WithLp.toLp 2 ![1]} := by
    ext v; simp only [mem_properFVecSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hΔ, hv⟩ ↦ by subst hv; ext j; fin_cases j; exact fVec_zero_of_ne_bot hΔ.ne_bot,
      fun hv ↦ ⟨⊤, ⟨LowerSet.mem_top, fun i ↦ i.elim0⟩, by
        rw [hv]; ext j; fin_cases j; simp [fVec_apply, LowerSet.faceCount_zero_of_ne_bot]⟩⟩
  rw [heq, Set.ncard_singleton]

private lemma properFVecSet_one_ncard : (properFVecSet 1).ncard = 1 := by
  have heq : properFVecSet 1 = {WithLp.toLp 2 ![1, 1]} := by
    ext v; simp only [mem_properFVecSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, hΔ, hv⟩ ↦ by
        subst hv; ext j; fin_cases j <;> [exact fVec_zero_of_ne_bot hΔ.ne_bot;
          simp [hΔ.faceCount_one]],
      fun hv ↦ by
        let Δ := completeSkeletonComplex 1 1
        have hΔ := isSimplicialComplex_completeSkeletonComplex (n := 1) (k := 1) le_rfl
        have h0 : Δ.faceCount 0 = 1 := hΔ.faceCount_zero
        have h1 : Δ.faceCount 1 = 1 := hΔ.faceCount_one
        exact ⟨Δ, hΔ, by rw [hv]; ext j; fin_cases j <;> simp [h0, h1]⟩⟩
  rw [heq, Set.ncard_singleton]

private lemma mem_properTuples2 : ∀ a ≤ 1, ![1, 2, a] ∈ properTuples2 := by decide
private lemma mem_properTuples3 :
    ∀ a ≤ 3, ∀ b ≤ Nat.kruskalKatonaUpperShadow 2 a, ![1, 3, a, b] ∈ properTuples3 := by decide
private lemma mem_properTuples4 :
    ∀ a ≤ 6, ∀ b ≤ Nat.kruskalKatonaUpperShadow 2 a,
      ∀ c ≤ Nat.kruskalKatonaUpperShadow 3 b, ![1, 4, a, b, c] ∈ properTuples4 := by decide

private lemma properFVecSet_two_ncard : (properFVecSet 2).ncard = 2 := by
  refine (ncard_properFVecSet_of_tuples (by omega) properTuples2 (fun h hkk h1 ↦ ?_)
    fun t ht ↦ ?_).trans (by decide)
  · have h2 := (hkk.2.2 1 (by omega) (by omega)).trans (by rw [h1]; decide :
      Nat.kruskalKatonaUpperShadow 1 (h 1) ≤ 1)
    have hvec : (fun j : Fin 3 ↦ h j.val) = ![1, 2, h 2] := by
      ext j; fin_cases j <;> simp [hkk.1, h1]
    exact hvec ▸ mem_properTuples2 (h 2) h2
  · rw [LowerSet.isKruskalKatonaSeq_iff]; fin_cases ht <;> decide

private lemma properFVecSet_three_ncard : (properFVecSet 3).ncard = 5 := by
  refine (ncard_properFVecSet_of_tuples (by omega) properTuples3 (fun h hkk h1 ↦ ?_)
    fun t ht ↦ ?_).trans (by decide)
  · have h2 := (hkk.2.2 1 (by omega) (by omega)).trans (by rw [h1]; decide :
      Nat.kruskalKatonaUpperShadow 1 (h 1) ≤ 3)
    have h3 := hkk.2.2 2 (by omega) (by omega)
    have hvec : (fun j : Fin 4 ↦ h j.val) = ![1, 3, h 2, h 3] := by
      ext j; fin_cases j <;> simp [hkk.1, h1]
    exact hvec ▸ mem_properTuples3 (h 2) h2 (h 3) h3
  · rw [LowerSet.isKruskalKatonaSeq_iff]; fin_cases ht <;> decide

private lemma properFVecSet_four_ncard : (properFVecSet 4).ncard = 16 := by
  refine (ncard_properFVecSet_of_tuples (by omega) properTuples4 (fun h hkk h1 ↦ ?_)
    fun t ht ↦ ?_).trans (by decide)
  · have h2 := (hkk.2.2 1 (by omega) (by omega)).trans (by rw [h1]; decide :
      Nat.kruskalKatonaUpperShadow 1 (h 1) ≤ 6)
    have h3 := hkk.2.2 2 (by omega) (by omega); have h4 := hkk.2.2 3 (by omega) (by omega)
    have hvec : (fun j : Fin 5 ↦ h j.val) = ![1, 4, h 2, h 3, h 4] := by
      ext j; fin_cases j <;> simp [hkk.1, h1]
    exact hvec ▸ mem_properTuples4 (h 2) h2 (h 3) h3 (h 4) h4
  · rw [LowerSet.isKruskalKatonaSeq_iff]; fin_cases ht <;> decide

/-- Exact $n = 4$ counts (`L894-901`): `(permissiveFVecSet 4).ncard = 25` with fibre block sizes
`1, 1, 2, 5, 16`, and `0 ∉ convexHull ℝ (permissiveFVecSet 4)`. -/
theorem permissiveFVecSet_fin_four_counts :
    (properFVecSet 0).ncard = 1 ∧ (properFVecSet 1).ncard = 1 ∧
    (properFVecSet 2).ncard = 2 ∧ (properFVecSet 3).ncard = 5 ∧
    (properFVecSet 4).ncard = 16 ∧ (permissiveFVecSet 4).ncard = 25 ∧
    (0 : EuclideanSpace ℝ (Fin 5)) ∉ convexHull ℝ (permissiveFVecSet 4) := by
  refine ⟨properFVecSet_zero_ncard, properFVecSet_one_ncard, properFVecSet_two_ncard,
    properFVecSet_three_ncard, properFVecSet_four_ncard, ?_, fun h0 ↦ ?_⟩
  · rw [permissiveFVecSet_eq_biUnion 4]
    let B : Fin 5 → Set (EuclideanSpace ℝ (Fin 5)) := fun k ↦
      iotaEmbed k.val 4 (Nat.lt_succ_iff.mp k.isLt) '' properFVecSet k.val
    have hfin : ∀ k : Fin 5, (B k).Finite := fun k ↦ (finite_properFVecSet k.val).image _
    have hdisj := pairwiseDisjoint_iotaEmbed_properFVecSet 4
    have hunion : (⋃ k : Fin 5, B k) =
        ((Finset.univ.biUnion fun k : Fin 5 ↦ (hfin k).toFinset : Finset _) : Set _) := by
      ext x; simp
    have hcard : ∀ k : Fin 5, (hfin k).toFinset.card = (properFVecSet k.val).ncard := fun k ↦ by
      rw [← Set.ncard_coe_finset, (hfin k).coe_toFinset]
      exact Set.ncard_image_of_injective _ (injective_iotaEmbed k.val 4 _)
    change (⋃ k : Fin 5, B k).ncard = 25
    rw [hunion, Set.ncard_coe_finset, Finset.card_biUnion fun k₁ _ k₂ _ hne ↦ by
      dsimp only [Function.onFun]
      rw [← Finset.disjoint_coe, (hfin k₁).coe_toFinset, (hfin k₂).coe_toFinset]
      exact hdisj (Set.mem_univ k₁) (Set.mem_univ k₂) hne]
    simp_rw [hcard, Fin.sum_univ_five]
    simp [properFVecSet_zero_ncard, properFVecSet_one_ncard, properFVecSet_two_ncard,
      properFVecSet_three_ncard, properFVecSet_four_ncard]
  · have h1 := mem_convexHull_permissiveFVecSet_zero_eq_one 4 0 h0; simp at h1

end FinFourCounts

end PermissiveConvention

end Papers.arxiv_2609_23605
