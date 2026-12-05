module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Meyer, "Finite convexification by
   Minkowski summation", arXiv:2610.26744, https://arxiv.org/abs/2610.26744. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26744.Defs
public import Papers.arxiv_2610_26744.LowerDimensional
public import Papers.arxiv_2610_26744.CentroidCriterion

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Special Cases: Strictly Convex Convexifiers and Planar Characterization

Formalization of Proposition 2.1 and Theorem 2.4 from Section 2 of Mark Meyer's paper
"Finite convexification by Minkowski summation" (`arXiv:2610.26744`):

- **Strictly convex convexifiers (`proposition_strictly_convex`)**: When $n \ge 2$,
  $K \subset \mathbb{R}^n$ is a convex body with strictly convex boundary, and
  $A \subset \mathbb{R}^n$ is a full-dimensional compact set, finite convexification
  $c^{(K)}(A) < \infty$ holds if and only if $\partial \mathrm{conv}(A) \subseteq A$.
- **One-dimensional centered segments and covering-radius identity
  (`centeredSet_eq_segment_of_finrank_le_one`,
  `coveringRadius_mul_diam_eq_two_mul_hausdorffDist`)**: Any nonempty compact convex set
  $G$ lying in a 1-dimensional subspace centers to a symmetric segment
  $[-L/2, L/2] \cdot e$ of length $L = \mathrm{diam}(G^*)$, and when $B$ lies in the same
  1-dimensional affine line and $L > 0$, $\rho^{(G^*)}(B) \cdot L = 2 \, d_H(B, \mathrm{conv}(B))$.
- **Planar length-gap characterization (`theorem_planar_length_gap_characterization`)**:
  For $K, A \subset \mathbb{R}^2$ compact with $K$ convex of dimension $\ge 1$,
  $c^{(K)}(A) < \infty$ if and only if there exists $\lambda > 0$ such that
  $d_H(A_u, \mathrm{conv}(A_u)) \le \lambda \cdot \mathrm{diam}(K_u^*)$ for every
  $u \in \mathbb{S}^1$.

## Main declarations

- `Papers.arxiv_2610_26744.exposedSet_subsingleton_of_hasStrictlyConvexBoundary`
- `Papers.arxiv_2610_26744.proposition_strictly_convex`
- `Papers.arxiv_2610_26744.centeredSet_eq_segment_of_finrank_le_one`
- `Papers.arxiv_2610_26744.coveringRadius_mul_diam_eq_two_mul_hausdorffDist`
- `Papers.arxiv_2610_26744.planar_exposedSet_coveringRadius_mul_diam`
- `Papers.arxiv_2610_26744.theorem_planar_length_gap_characterization`

## Source correspondence

Compiled source:
`generalized_schneider_index/2_MEYER_generalized_index.tex`
(`arXiv:2610.26744`).

- Section 2.1, Proposition 2.1 (`\label{proposition:strictly_convex}`, lines 106–124):
  `proposition_strictly_convex`.
- Section 2 (`\subsection{The planar case $n=2$}`, lines 178–200):
  `planar_exposedSet_coveringRadius_mul_diam`, `theorem_planar_length_gap_characterization`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology Metric MeasureTheory
open scoped Pointwise RealInnerProductSpace ENNReal

namespace Papers.arxiv_2610_26744

/-! ### 1. Strictly convex convexifiers -/

section StrictlyConvex

private lemma finrank_vectorSpan_eq_of_interior_nonempty {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_int : (_root_.interior K).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ K) = n := by
  have haff_int : affineSpan ℝ (_root_.interior K) = ⊤ :=
    IsOpen.affineSpan_eq_top isOpen_interior hK_int
  have haff : affineSpan ℝ K = ⊤ :=
    top_unique (haff_int ▸ affineSpan_mono ℝ interior_subset)
  have hdir : vectorSpan ℝ K = ⊤ := by
    rw [← direction_affineSpan, haff, AffineSubspace.direction_top]
  rw [hdir, finrank_top, finrank_euclideanSpace_fin]

private lemma exposedSet_subset_frontier_of_ne_zero {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_comp : IsCompact S)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    exposedSet S u ⊆ frontier S := by
  intro x hx
  have hxS : x ∈ S := exposedSet_subset S u hx
  refine ⟨subset_closure hxS, fun hx_int ↦ ?_⟩
  rw [mem_exposedSet_iff hS_comp ⟨x, hxS⟩] at hx
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx_int
  obtain ⟨ε, hε, hball⟩ := hx_int
  have hunorm : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let y : EuclideanSpace ℝ (Fin n) := x + (ε / (2 * ‖u‖)) • u
  have hy_ball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : y - x = (ε / (2 * ‖u‖)) • u := by simp [y]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hcalc : (ε / (2 * ‖u‖)) * ‖u‖ = ε / 2 := by
      field_simp [hunorm.ne']
    rw [hcalc]
    exact half_lt_self hε
  have hle : ⟪y, u⟫ ≤ ⟪x, u⟫ := hx.2 y (hball hy_ball)
  have hgt : ⟪x, u⟫ < ⟪y, u⟫ := by
    simp only [y, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hterm : 0 < (ε / (2 * ‖u‖)) * (‖u‖ ^ 2) := by positivity
    linarith
  exact not_lt_of_ge hle hgt

private lemma iteratedExposedSet_subset_first {n : ℕ} :
    ∀ {j : ℕ} (hj : 1 ≤ j) (S : Set (EuclideanSpace ℝ (Fin n)))
      (u : Fin j → EuclideanSpace ℝ (Fin n)),
      iteratedExposedSet S u ⊆ exposedSet S (u ⟨0, hj⟩)
  | 0, hj, _, _ => absurd hj (by omega)
  | 1, _, S, u => by
      rw [iteratedExposedSet_one]
      exact Subset.rfl
  | j + 2, _, S, u => by
      rw [iteratedExposedSet_succ]
      have hih := iteratedExposedSet_subset_first (by omega : 1 ≤ j + 1) S (Fin.init u)
      have h0 : Fin.init u ⟨0, by omega⟩ = u ⟨0, by omega⟩ := rfl
      rw [h0] at hih
      exact (exposedSet_subset _ _).trans hih

/-- If `K` is compact and convex with strictly convex boundary, then every exposed set
`exposedSet K u` in a nonzero direction `u` contains at most one point. -/
theorem exposedSet_subsingleton_of_hasStrictlyConvexBoundary {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_strict : HasStrictlyConvexBoundary K)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    (exposedSet K u).Subsingleton := by
  intro x hx y hy
  by_contra hne
  have hK_ne : K.Nonempty := ⟨x, exposedSet_subset K u hx⟩
  have hexp_conv : Convex ℝ (exposedSet K u) := convex_exposedSet hK_comp hK_ne hK_conv u
  have hexp_fr : exposedSet K u ⊆ frontier K := exposedSet_subset_frontier_of_ne_zero hK_comp hu
  have hseg : segment ℝ x y ⊆ frontier K := (hexp_conv.segment_subset hx hy).trans hexp_fr
  rw [hasStrictlyConvexBoundary_iff] at hK_strict
  exact hK_strict x (hexp_fr hx) y (hexp_fr hy) hne hseg

private lemma centeredSet_iteratedExposedSet_singleton_zero_of_strict {n j : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K)
    (hK_strict : HasStrictlyConvexBoundary K)
    (hj : 1 ≤ j) (u : OrthoFrame n j) :
    centeredSet (iteratedExposedSet K u.1) = {0} := by
  have hu0_ne : u.1 ⟨0, hj⟩ ≠ 0 := by
    intro h0
    have hnorm := mem_sphere_zero_iff_norm.mp (u.2.1 ⟨0, hj⟩)
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hsub : (iteratedExposedSet K u.1).Subsingleton :=
    (exposedSet_subsingleton_of_hasStrictlyConvexBoundary hK_comp hK_conv hK_strict hu0_ne).anti
      (iteratedExposedSet_subset_first hj K u.1)
  have hdim0 : Module.finrank ℝ (vectorSpan ℝ (iteratedExposedSet K u.1)) = 0 := by
    have hvspan_bot : vectorSpan ℝ (iteratedExposedSet K u.1) = ⊥ := by
      rw [vectorSpan_def, Submodule.span_eq_bot]
      rintro z ⟨x, hx, y, hy, rfl⟩
      simp [hsub hx hy]
    rw [hvspan_bot, finrank_bot]
  exact centeredSet_eq_singleton_zero_of_finrank_zero
    (isCompact_iteratedExposedSet hK_comp hK_ne u.1)
    (iteratedExposedSet_nonempty hK_comp hK_ne u.1)
    (convex_iteratedExposedSet hK_comp hK_ne hK_conv u.1) hdim0

/-- For `n ≥ 2`, a convex body `K ⊂ ℝ^n` with strictly convex boundary, and a full-dimensional
compact set `A ⊂ ℝ^n`, finite convexification `c^{(K)}(A) < ∞` holds if and only if
`frontier (convexHull ℝ A) ⊆ A`. -/
theorem proposition_strictly_convex {n : ℕ} (hn : 2 ≤ n)
    {K A : Set (EuclideanSpace ℝ (Fin n))}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_int : (_root_.interior K).Nonempty)
    (hK_strict : HasStrictlyConvexBoundary K)
    (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (hA_int : (_root_.interior (convexHull ℝ A)).Nonempty) :
    convexificationIndex K A < ⊤ ↔ frontier (convexHull ℝ A) ⊆ A := by
  have hK_ne : K.Nonempty := hK_int.mono interior_subset
  have hK_dim : 1 ≤ Module.finrank ℝ (vectorSpan ℝ K) := by
    rw [finrank_vectorSpan_eq_of_interior_nonempty hK_int]
    omega
  have hC_comp : IsCompact (convexHull ℝ A) := IsCompact.convexHull hA_comp
  have hC_ne : (convexHull ℝ A).Nonempty := hA_int.mono interior_subset
  have hC_conv : Convex ℝ (convexHull ℝ A) := convex_convexHull ℝ A
  rw [theorem_main_centroid_criterion hn hK_comp hK_ne hK_conv hK_dim hA_comp hA_ne]
  constructor
  · intro hR
    have hR1 := hR 1 le_rfl (by omega)
    have hsub_all : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        exposedSet (convexHull ℝ A) v.1 ⊆ A := by
      intro v
      let u : OrthoFrame n 1 :=
        ⟨fun _ ↦ v.1, fun _ ↦ v.2, fun i₁ i₂ hne ↦ absurd (Subsingleton.elim i₁ i₂) hne⟩
      have hRu : coveringRadius (centeredSet (iteratedExposedSet K u.1))
          (iteratedExposedSet A u.1) < ⊤ :=
        (le_iSup (fun w : OrthoFrame n 1 ↦
          coveringRadius (centeredSet (iteratedExposedSet K w.1))
            (iteratedExposedSet A w.1)) u).trans_lt hR1
      have hKu_cent : centeredSet (iteratedExposedSet K u.1) = {0} :=
        centeredSet_iteratedExposedSet_singleton_zero_of_strict
          hK_comp hK_ne hK_conv hK_strict le_rfl u
      rw [hKu_cent, iteratedExposedSet_one] at hRu
      have hAv_conv : Convex ℝ (exposedSet A v.1) :=
        coveringRadius_singleton_zero_lt_top_iff.mp hRu
      rw [← convexHull_exposedSet hA_comp hA_ne v.1, hAv_conv.convexHull_eq]
      exact exposedSet_subset A v.1
    rw [frontier_eq_iUnion_exposedSet hC_comp hC_conv]
    exact iUnion_subset hsub_all
  · intro hfr j hj1 _
    have hu_zero : ∀ u : OrthoFrame n j,
        coveringRadius (centeredSet (iteratedExposedSet K u.1))
          (iteratedExposedSet A u.1) = 0 := by
      intro u
      have hu0_ne : u.1 ⟨0, hj1⟩ ≠ 0 := by
        intro h0
        have hnorm := mem_sphere_zero_iff_norm.mp (u.2.1 ⟨0, hj1⟩)
        rw [h0, norm_zero] at hnorm
        exact zero_ne_one hnorm
      have hCu_sub_A : iteratedExposedSet (convexHull ℝ A) u.1 ⊆ A :=
        (iteratedExposedSet_subset_first hj1 (convexHull ℝ A) u.1).trans
          ((exposedSet_subset_frontier_of_ne_zero hC_comp hu0_ne).trans hfr)
      have hAu_eq : iteratedExposedSet A u.1 = iteratedExposedSet (convexHull ℝ A) u.1 := by
        rw [iteratedExposedSet_eq_inter_convexHull hA_comp hA_ne u.1,
          inter_eq_right.mpr hCu_sub_A]
      have hAu_conv : Convex ℝ (iteratedExposedSet A u.1) := by
        rw [hAu_eq]
        exact convex_iteratedExposedSet hC_comp hC_ne hC_conv u.1
      have h0_cent : (0 : EuclideanSpace ℝ (Fin n)) ∈
          centeredSet (iteratedExposedSet K u.1) :=
        zero_mem_centeredSet
          (isCompact_iteratedExposedSet hK_comp hK_ne u.1)
          (iteratedExposedSet_nonempty hK_comp hK_ne u.1)
          (convex_iteratedExposedSet hK_comp hK_ne hK_conv u.1)
      exact coveringRadius_eq_zero_of_convex hAu_conv h0_cent
    calc (⨆ u : OrthoFrame n j,
          coveringRadius (centeredSet (iteratedExposedSet K u.1))
            (iteratedExposedSet A u.1))
      _ ≤ 0 := iSup_le fun u ↦ (hu_zero u).le
      _ < ⊤ := ENNReal.zero_lt_top

end StrictlyConvex

/-! ### 2. One-dimensional centered segments and covering-radius identity -/

section OneDimCoveringAndDiam

private lemma centroid_neg_image {k : ℕ} (S : Set (EuclideanSpace ℝ (Fin k))) :
    Convex.centroid (Neg.neg '' S) = -Convex.centroid S := by
  let f := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin k))
  have hf_app : ∀ x : EuclideanSpace ℝ (Fin k), f x = -x := fun _ ↦ rfl
  have hpre : f ⁻¹' S = Neg.neg '' S := by
    ext x
    simp only [hf_app, mem_preimage, mem_image]
    exact ⟨fun h ↦ ⟨-x, h, neg_neg x⟩, fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy⟩
  have hmp : MeasurePreserving f volume volume := f.measurePreserving
  have hemb : MeasurableEmbedding f := f.toHomeomorph.measurableEmbedding
  have hvol : volume.real (Neg.neg '' S) = volume.real S := by
    rw [← hpre]
    simp only [Measure.real, hmp.measure_preimage_emb hemb S]
  have hint : ∫ x in Neg.neg '' S, x = -∫ x in S, x := by
    have h1 := hmp.setIntegral_preimage_emb hemb (fun x : EuclideanSpace ℝ (Fin k) ↦ x) S
    rw [hpre] at h1
    have h2 : ∫ x in Neg.neg '' S, f x = -∫ x in Neg.neg '' S, x := by
      simp_rw [hf_app]
      exact integral_neg _
    exact neg_eq_iff_eq_neg.mp (h2.symm.trans h1)
  rw [Convex.centroid_def, Convex.centroid_def, hvol, hint, smul_neg]

private lemma relativeCentroid_eq_zero_of_neg_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : Set E}
    (h0 : (0 : E) ∈ G) (hneg : ∀ x ∈ G, -x ∈ G) :
    relativeCentroid G = 0 := by
  set F := vectorSpan ℝ G
  let b := stdOrthonormalBasis ℝ F
  let coordG : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ F))) :=
    b.repr '' (F.orthogonalProjectionOnto '' G)
  have hcoord_neg : Neg.neg '' coordG = coordG := by
    ext z
    simp only [coordG, mem_image]
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      exact ⟨F.orthogonalProjectionOnto (-x), ⟨-x, hneg x hx, rfl⟩, by simp [map_neg]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨b.repr (F.orthogonalProjectionOnto (-x)),
        ⟨F.orthogonalProjectionOnto (-x), ⟨-x, hneg x hx, rfl⟩, rfl⟩, by simp [map_neg]⟩
  have hcent_neg : Convex.centroid coordG = -Convex.centroid coordG :=
    (congrArg Convex.centroid hcoord_neg.symm).trans (centroid_neg_image coordG)
  have hcent_zero : Convex.centroid coordG = 0 := by
    have h2 : (2 : ℝ) • Convex.centroid coordG = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hcent_neg
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [relativeCentroid_eq_add_centroid h0]
  simp only [coordG] at hcent_zero
  rw [hcent_zero, map_zero, map_zero, sub_self, map_zero, add_zero]

private lemma convexHull_real_eq_Icc_of_isCompact {S : Set ℝ}
    (hS_comp : IsCompact S) (hS_ne : S.Nonempty) :
    convexHull ℝ S = Icc (sInf S) (sSup S) := by
  apply subset_antisymm
  · exact convexHull_min
      (fun x hx ↦ ⟨csInf_le hS_comp.bddBelow hx, le_csSup hS_comp.bddAbove hx⟩) (convex_Icc _ _)
  · intro y hy
    have ha_mem : sInf S ∈ S := hS_comp.sInf_mem hS_ne
    have hb_mem : sSup S ∈ S := hS_comp.sSup_mem hS_ne
    have hab : sInf S ≤ sSup S := csInf_le hS_comp.bddBelow hb_mem
    rcases eq_or_lt_of_le hab with heq | hlt
    · have hya : y = sInf S := le_antisymm (hy.2.trans_eq heq.symm) hy.1
      rw [hya]
      exact subset_convexHull ℝ S ha_mem
    · have hden : 0 < sSup S - sInf S := sub_pos.mpr hlt
      let t : ℝ := (y - sInf S) / (sSup S - sInf S)
      have ht_nn : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.1) hden.le
      have ht_le : t ≤ 1 := (div_le_one hden).mpr (by linarith [hy.2])
      have hcomb : (1 - t) • sInf S + t • sSup S = y := by
        simp only [smul_eq_mul, t]
        field_simp [hden.ne']
        ring
      rw [← hcomb]
      exact (convex_convexHull ℝ S) (subset_convexHull ℝ S ha_mem)
        (subset_convexHull ℝ S hb_mem) (sub_nonneg.mpr ht_le) ht_nn (sub_add_cancel 1 t)

private lemma exists_unit_mem_of_finrank_one {n : ℕ}
    {H : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hH : Module.finrank ℝ H = 1) :
    ∃ e : EuclideanSpace ℝ (Fin n), e ∈ H ∧ ‖e‖ = 1 ∧ ∀ y ∈ H, y = ⟪e, y⟫ • e := by
  have _ : Nontrivial H := Module.nontrivial_of_finrank_pos (hH ▸ zero_lt_one)
  obtain ⟨e₀, he₀_ne⟩ := exists_ne (0 : H)
  have he₀_val_ne : (e₀ : EuclideanSpace ℝ (Fin n)) ≠ 0 := Subtype.coe_ne_coe.mpr he₀_ne
  let e : EuclideanSpace ℝ (Fin n) :=
    ‖(e₀ : EuclideanSpace ℝ (Fin n))‖⁻¹ • (e₀ : EuclideanSpace ℝ (Fin n))
  have he_H : e ∈ H := H.smul_mem _ e₀.2
  have he_norm : ‖e‖ = 1 := by
    simp only [e, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ (norm_pos_iff.mpr he₀_val_ne).ne'
  have he_ne : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he_norm]; exact one_ne_zero)
  have hspan_e : (ℝ ∙ e) = H :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (singleton_subset_iff.mpr he_H))
      (by rw [finrank_span_singleton he_ne, hH])
  refine ⟨e, he_H, he_norm, fun y hy ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan_e.symm ▸ hy)
  simp [inner_smul_right, he_norm]

private lemma diam_image_smul_Icc {n : ℕ} {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {h : ℝ} (hh : 0 ≤ h) :
    Metric.diam ((fun t : ℝ ↦ t • e) '' Icc (-h) h) = 2 * h := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := (fun t : ℝ ↦ t • e) '' Icc (-h) h
  have hle : Metric.diam S ≤ 2 * h := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, he, mul_one, abs_le]
    constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
  have hge : 2 * h ≤ Metric.diam S := by
    have hS_comp : IsCompact S := isCompact_Icc.image (continuous_id.smul continuous_const)
    have hx : (-h) • e ∈ S := ⟨-h, ⟨le_rfl, by linarith⟩, rfl⟩
    have hy : h • e ∈ S := ⟨h, ⟨by linarith, le_rfl⟩, rfl⟩
    have hdist : dist ((-h) • e) (h • e) = 2 * h := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, he, mul_one]
      have hneg : -h - h = -(2 * h) := by ring
      rw [hneg, abs_neg, abs_of_nonneg (by positivity)]
    exact hdist ▸ Metric.dist_le_diam_of_mem hS_comp.isBounded hx hy
  exact le_antisymm hle hge

/-- If `G` is nonempty, compact, and convex with `vectorSpan ℝ G ≤ H` for a 1-dimensional
subspace `H` spanned by a unit vector `e`, then its centered translate `centeredSet G` is the
symmetric segment `[-L/2, L/2] • e` where `L = Metric.diam (centeredSet G)`. -/
theorem centeredSet_eq_segment_of_finrank_le_one {n : ℕ}
    {H : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hH : Module.finrank ℝ H = 1)
    {e : EuclideanSpace ℝ (Fin n)} (he_H : e ∈ H) (he_norm : ‖e‖ = 1)
    {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG_comp : IsCompact G) (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G)
    (hG_sub : vectorSpan ℝ G ≤ H) :
    centeredSet G =
      (fun t : ℝ ↦ t • e) ''
        Icc (-(Metric.diam (centeredSet G) / 2)) (Metric.diam (centeredSet G) / 2) := by
  have he_ne : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he_norm]; exact one_ne_zero)
  have hspan_e : (ℝ ∙ e) = H :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (singleton_subset_iff.mpr he_H))
      (by rw [finrank_span_singleton he_ne, hH])
  have hcoord : ∀ y ∈ H, y = ⟪e, y⟫ • e := fun y hy ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hspan_e.symm ▸ hy)
    simp [inner_smul_right, he_norm]
  have ⟨x₀, hx₀⟩ := hG_ne
  let IG : Set ℝ := (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪e, y - x₀⟫) '' G
  have hIG_comp : IsCompact IG :=
    hG_comp.image (continuous_const.inner (continuous_id.sub continuous_const))
  have hIG_ne : IG.Nonempty := ⟨0, x₀, hx₀, by simp⟩
  have hIG_conv : Convex ℝ IG := by
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ a b ha hb hab
    refine ⟨a • y₁ + b • y₂, hG_conv hy₁ hy₂ ha hb hab, ?_⟩
    simp only [smul_eq_mul]
    have hx₀_sum : x₀ = a • x₀ + b • x₀ := by rw [← add_smul, hab, one_smul]
    have hdiff : a • y₁ + b • y₂ - x₀ = a • (y₁ - x₀) + b • (y₂ - x₀) := by
      nth_rw 1 [hx₀_sum]
      rw [smul_sub, smul_sub]
      abel
    rw [hdiff, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hIG_eq : IG = Icc (sInf IG) (sSup IG) :=
    hIG_conv.convexHull_eq.symm.trans (convexHull_real_eq_Icc_of_isCompact hIG_comp hIG_ne)
  set a : ℝ := sInf IG
  set b : ℝ := sSup IG
  have hab : a ≤ b := csInf_le hIG_comp.bddBelow (hIG_comp.sSup_mem hIG_ne)
  let mid : ℝ := (a + b) / 2
  let h : ℝ := (b - a) / 2
  have hh_nn : 0 ≤ h := by dsimp only [h]; linarith
  let m : EuclideanSpace ℝ (Fin n) := x₀ + mid • e
  let G' : Set (EuclideanSpace ℝ (Fin n)) := (-m) +ᵥ G
  have hG_char : ∀ y : EuclideanSpace ℝ (Fin n), y ∈ G ↔ ∃ s ∈ Icc a b, y = x₀ + s • e := by
    intro y
    constructor
    · intro hy
      have hyH : y - x₀ ∈ H :=
        hG_sub (vectorSpan_def ℝ G ▸ Submodule.subset_span (vsub_mem_vsub hy hx₀))
      refine ⟨⟪e, y - x₀⟫, hIG_eq ▸ ⟨y, hy, rfl⟩, ?_⟩
      rw [← hcoord (y - x₀) hyH]
      abel
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨w, hwG, hws⟩ := hIG_eq.symm ▸ hs
      have hwH : w - x₀ ∈ H :=
        hG_sub (vectorSpan_def ℝ G ▸ Submodule.subset_span (vsub_mem_vsub hwG hx₀))
      have hweq : x₀ + s • e = w := by
        rw [← hws, ← hcoord (w - x₀) hwH]
        abel
      rwa [hweq]
  have hG'_eq : G' = (fun t : ℝ ↦ t • e) '' Icc (-h) h := by
    ext z
    simp only [G', mem_vadd_set, vadd_eq_add, mem_image]
    constructor
    · rintro ⟨y, hyG, rfl⟩
      obtain ⟨s, hs, rfl⟩ := (hG_char y).mp hyG
      refine ⟨s - mid, ⟨by dsimp only [h, mid]; linarith [hs.1],
        by dsimp only [h, mid]; linarith [hs.2]⟩, ?_⟩
      dsimp only [m]
      rw [sub_smul]
      abel
    · rintro ⟨t, ht, rfl⟩
      refine ⟨x₀ + (mid + t) • e, (hG_char _).mpr ⟨mid + t,
        ⟨by dsimp only [h, mid] at ht ⊢; linarith [ht.1],
         by dsimp only [h, mid] at ht ⊢; linarith [ht.2]⟩, rfl⟩, ?_⟩
      dsimp only [m]
      rw [add_smul]
      abel
  have h0_G' : (0 : EuclideanSpace ℝ (Fin n)) ∈ G' := by
    rw [hG'_eq]
    exact ⟨0, ⟨by linarith, hh_nn⟩, zero_smul ℝ e⟩
  have hneg_G' : ∀ z ∈ G', -z ∈ G' := by
    rw [hG'_eq]
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, neg_smul t e⟩
  have hcent_G' : centeredSet G' = G' := by
    rw [centeredSet_def, relativeCentroid_eq_zero_of_neg_mem h0_G' hneg_G', neg_zero, zero_vadd]
  have hcent_G : centeredSet G = (fun t : ℝ ↦ t • e) '' Icc (-h) h := by
    rw [← centeredSet_vadd hG_comp hG_ne hG_conv (-m)]
    exact hcent_G'.trans hG'_eq
  have hdiam : Metric.diam (centeredSet G) = 2 * h := by
    rw [hcent_G]
    exact diam_image_smul_Icc he_norm hh_nn
  have hh_eq : h = Metric.diam (centeredSet G) / 2 := by linarith
  rwa [← hh_eq]

private lemma centeredSet_eq_singleton_zero_of_diam_eq_zero {n : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG_comp : IsCompact G) (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G)
    (hL : Metric.diam (centeredSet G) = 0) :
    centeredSet G = {0} := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ centeredSet G :=
    zero_mem_centeredSet hG_comp hG_ne hG_conv
  have hcomp : IsCompact (centeredSet G) := by
    rw [centeredSet_def]
    exact hG_comp.vadd (-relativeCentroid G)
  ext x
  rw [mem_singleton_iff]
  constructor
  · intro hx
    have hdist : dist x 0 ≤ Metric.diam (centeredSet G) :=
      Metric.dist_le_diam_of_mem hcomp.isBounded hx h0
    rw [hL] at hdist
    exact dist_le_zero.mp hdist
  · rintro rfl
    exact h0

/-- For a nonempty compact convex set `G` and nonempty compact set `B` whose vector spans lie
in the same 1-dimensional subspace `H`, whenever `0 < Metric.diam (centeredSet G)`, the
covering radius and diameter satisfy `ρ^{(G^*)}(B) * diam(G^*) = 2 * d_H(B, conv(B))`. -/
theorem coveringRadius_mul_diam_eq_two_mul_hausdorffDist {n : ℕ}
    {H : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hH : Module.finrank ℝ H = 1)
    {G B : Set (EuclideanSpace ℝ (Fin n))}
    (hG_comp : IsCompact G) (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G)
    (hG_sub : vectorSpan ℝ G ≤ H)
    (hB_comp : IsCompact B) (hB_ne : B.Nonempty)
    (hB_sub : vectorSpan ℝ B ≤ H)
    (hL_pos : 0 < Metric.diam (centeredSet G)) :
    coveringRadius (centeredSet G) B * ENNReal.ofReal (Metric.diam (centeredSet G)) =
      2 * ENNReal.ofReal (Metric.hausdorffDist B (convexHull ℝ B)) := by
  obtain ⟨e, he_H, he_norm, hcoord⟩ := exists_unit_mem_of_finrank_one hH
  set L : ℝ := Metric.diam (centeredSet G)
  set d : ℝ := Metric.hausdorffDist B (convexHull ℝ B)
  have hd_nn : 0 ≤ d := Metric.hausdorffDist_nonneg
  have hG_seg : centeredSet G = (fun t : ℝ ↦ t • e) '' Icc (-(L / 2)) (L / 2) :=
    centeredSet_eq_segment_of_finrank_le_one hH he_H he_norm hG_comp hG_ne hG_conv hG_sub
  have hcB_comp : IsCompact (convexHull ℝ B) := IsCompact.convexHull hB_comp
  have hcB_ne : (convexHull ℝ B).Nonempty := hB_ne.convexHull
  have hfin : Metric.hausdorffEDist B (convexHull ℝ B) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hB_ne hcB_ne
      hB_comp.isBounded hcB_comp.isBounded
  have hsub_H : ∀ y ∈ convexHull ℝ B, ∀ b ∈ B, y - b ∈ H := by
    intro y hy b hb
    have hy_aff : y ∈ affineSpan ℝ B :=
      convexHull_min (subset_affineSpan ℝ B) (affineSpan ℝ B).convex hy
    have hb_aff : b ∈ affineSpan ℝ B := subset_affineSpan ℝ B hb
    have hdir : y -ᵥ b ∈ (affineSpan ℝ B).direction :=
      AffineSubspace.vsub_mem_direction hy_aff hb_aff
    rw [direction_affineSpan] at hdir
    exact hB_sub hdir
  have hcov_iff : ∀ r : ℝ, 0 < r →
      (convexHull ℝ B ⊆ B + r • centeredSet G ↔ d ≤ r * (L / 2)) := by
    intro r hr
    constructor
    · intro hsub
      refine Metric.hausdorffDist_le_of_infDist (by positivity) (fun x hx ↦ ?_) (fun y hy ↦ ?_)
      · rw [Metric.infDist_zero_of_mem (subset_convexHull ℝ B hx)]
        positivity
      · obtain ⟨b, hb, _, ⟨g, hg, rfl⟩, hby⟩ := hsub hy
        rw [hG_seg] at hg
        obtain ⟨t, ht, rfl⟩ := hg
        have htab : |t| ≤ L / 2 := abs_le.mpr ht
        have hdist : dist y b ≤ r * (L / 2) := by
          have hyb : y - b = (r * t) • e := by
            dsimp only at hby
            rw [← hby, smul_smul]
            abel
          rw [dist_eq_norm, hyb, norm_smul, Real.norm_eq_abs, he_norm, mul_one,
            abs_mul, abs_of_pos hr]
          exact mul_le_mul_of_nonneg_left htab hr.le
        exact (Metric.infDist_le_dist_of_mem hb).trans hdist
    · intro hd_le y hy
      have hinf_le : Metric.infDist y B ≤ d := by
        have hinf := Metric.infDist_le_hausdorffDist_of_mem (s := convexHull ℝ B) (t := B) hy
          (by rwa [Metric.hausdorffEDist_comm])
        rwa [Metric.hausdorffDist_comm] at hinf
      obtain ⟨b, hb, hdist_eq⟩ := hB_comp.exists_infDist_eq_dist hB_ne y
      have hdist_le : dist y b ≤ r * (L / 2) := hdist_eq ▸ hinf_le.trans hd_le
      have hyb_H : y - b ∈ H := hsub_H y hy b hb
      set c : ℝ := ⟪e, y - b⟫
      have hyb_eq : y - b = c • e := hcoord (y - b) hyb_H
      have hc_le : |c| ≤ r * (L / 2) := by
        have hnorm : dist y b = |c| := by
          rw [dist_eq_norm, hyb_eq, norm_smul, Real.norm_eq_abs, he_norm, mul_one]
        rwa [← hnorm]
      have ht_mem : c / r ∈ Icc (-(L / 2)) (L / 2) := by
        rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hr, div_le_iff₀ hr]
        linarith
      refine ⟨b, hb, r • ((c / r) • e), ⟨(c / r) • e, hG_seg ▸ ⟨c / r, ht_mem, rfl⟩, rfl⟩, ?_⟩
      rw [smul_smul, mul_div_cancel₀ _ hr.ne', ← hyb_eq]
      abel_nf
  have hcov_eq : coveringRadius (centeredSet G) B = ENNReal.ofReal (2 * d / L) := by
    apply le_antisymm
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
      let t : ℝ := 2 * d / L + (ε : ℝ)
      have ht_pos : 0 < t := by positivity
      have hd_le : d ≤ t * (L / 2) := by
        have h1 : 2 * d / L ≤ t := by dsimp only [t]; linarith
        calc d = (2 * d / L) * (L / 2) := by field_simp [hL_pos.ne']
          _ ≤ t * (L / 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
      have hsub : convexHull ℝ B ⊆ B + t • centeredSet G := (hcov_iff t ht_pos).mpr hd_le
      calc coveringRadius (centeredSet G) B
        _ ≤ ENNReal.ofReal t := coveringRadius_le_of_subset ht_pos hsub
        _ = ENNReal.ofReal (2 * d / L) + (ε : ℝ≥0∞) := by
            rw [ENNReal.ofReal_add (by positivity) hε_pos.le, ENNReal.ofReal_coe_nnreal]
    · rw [coveringRadius_def]
      refine le_sInf ?_
      rintro _ ⟨t, ht_pos, rfl, hsub⟩
      have hd_le := (hcov_iff t ht_pos).mp hsub
      have hle : 2 * d / L ≤ t := by
        rw [div_le_iff₀ hL_pos]
        linarith
      exact ENNReal.ofReal_le_ofReal hle
  rw [hcov_eq, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * d / L),
    div_mul_cancel₀ _ hL_pos.ne',
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul zero_le_two]

end OneDimCoveringAndDiam

/-! ### 3. Planar length-gap characterization -/

section PlanarCharacterization

private lemma vectorSpan_exposedSet_le_orthogonal {n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n)) :
    vectorSpan ℝ (exposedSet S u) ≤ (ℝ ∙ u)ᗮ := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro z ⟨x, hx, y, hy, rfl⟩
  rw [exposedSet_def] at hx hy
  rw [SetLike.mem_coe, Submodule.mem_orthogonal]
  intro w hw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  change ⟪c • u, x - y⟫ = 0
  have hx1 : ⟪u, x⟫ = ⟪x, u⟫ := real_inner_comm x u
  have hy1 : ⟪u, y⟫ = ⟪y, u⟫ := real_inner_comm y u
  rw [real_inner_smul_left, inner_sub_right, hx1, hy1, hx.2, hy.2, sub_self, mul_zero]

private lemma finrank_orthogonal_singleton_fin_two
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    Module.finrank ℝ (ℝ ∙ u.1)ᗮ = 1 := by
  have hu_ne : u.1 ≠ 0 := by
    intro h0
    have hnorm := mem_sphere_zero_iff_norm.mp u.2
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u.1)
  rw [finrank_span_singleton hu_ne, finrank_euclideanSpace_fin] at hsum
  omega

/-- For compact convex `K ⊂ ℝ^2`, nonempty compact `A ⊂ ℝ^2`, and unit direction `u ∈ S^1`,
whenever `K_u^*` is a nondegenerate segment (`0 < Metric.diam (centeredSet (exposedSet K u.1))`),
`ρ^{(K_u^*)}(A_u) * diam(K_u^*) = 2 * d_H(A_u, conv(A_u))`. -/
theorem planar_exposedSet_coveringRadius_mul_diam
    {K A : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K)
    (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hL_pos : 0 < Metric.diam (centeredSet (exposedSet K u.1))) :
    coveringRadius (centeredSet (exposedSet K u.1)) (exposedSet A u.1) *
        ENNReal.ofReal (Metric.diam (centeredSet (exposedSet K u.1))) =
      2 * ENNReal.ofReal
        (Metric.hausdorffDist (exposedSet A u.1) (convexHull ℝ (exposedSet A u.1))) :=
  coveringRadius_mul_diam_eq_two_mul_hausdorffDist
    (finrank_orthogonal_singleton_fin_two u)
    (isCompact_exposedSet hK_comp hK_ne u.1)
    (exposedSet_nonempty hK_comp hK_ne u.1)
    (convex_exposedSet hK_comp hK_ne hK_conv u.1)
    (vectorSpan_exposedSet_le_orthogonal K u.1)
    (isCompact_exposedSet hA_comp hA_ne u.1)
    (exposedSet_nonempty hA_comp hA_ne u.1)
    (vectorSpan_exposedSet_le_orthogonal A u.1)
    hL_pos

/-- Planar length-gap characterization: for compact convex `K ⊂ ℝ^2` with `dim K ≥ 1` and
nonempty compact `A ⊂ ℝ^2`, `c^{(K)}(A) < ∞` if and only if there exists `λ > 0` such that
`d_H(A_u, conv(A_u)) ≤ λ * diam(K_u^*)` for all `u ∈ S^1`. -/
theorem theorem_planar_length_gap_characterization
    {K A : Set (EuclideanSpace ℝ (Fin 2))}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K)
    (hK_dim : 1 ≤ Module.finrank ℝ (vectorSpan ℝ K))
    (hA_comp : IsCompact A) (hA_ne : A.Nonempty) :
    convexificationIndex K A < ⊤ ↔
      ∃ lam : ℝ, 0 < lam ∧
        ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          Metric.hausdorffDist (exposedSet A u.1) (convexHull ℝ (exposedSet A u.1)) ≤
            lam * Metric.diam (centeredSet (exposedSet K u.1)) := by
  rw [theorem_main_centroid_criterion le_rfl hK_comp hK_ne hK_conv hK_dim hA_comp hA_ne]
  have hsup_eq :
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 - 1 →
        (⨆ u : OrthoFrame 2 j,
          coveringRadius (centeredSet (iteratedExposedSet K u.1))
            (iteratedExposedSet A u.1)) < ⊤) ↔
      (⨆ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        coveringRadius (centeredSet (exposedSet K u.1)) (exposedSet A u.1)) < ⊤ := by
    have h1 :
        (⨆ u : OrthoFrame 2 1,
          coveringRadius (centeredSet (iteratedExposedSet K u.1))
            (iteratedExposedSet A u.1)) =
        (⨆ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          coveringRadius (centeredSet (exposedSet K v.1)) (exposedSet A v.1)) := by
      refine le_antisymm (iSup_le fun u ↦ ?_) (iSup_le fun v ↦ ?_)
      · rw [iteratedExposedSet_one, iteratedExposedSet_one]
        exact le_iSup (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          coveringRadius (centeredSet (exposedSet K w.1)) (exposedSet A w.1)) ⟨u.1 0, u.2.1 0⟩
      · let u : OrthoFrame 2 1 :=
          ⟨fun _ ↦ v.1, fun _ ↦ v.2, fun i₁ i₂ hne ↦ absurd (Subsingleton.elim i₁ i₂) hne⟩
        have heq : coveringRadius (centeredSet (exposedSet K v.1)) (exposedSet A v.1) =
            coveringRadius (centeredSet (iteratedExposedSet K u.1))
              (iteratedExposedSet A u.1) := by
          rw [iteratedExposedSet_one, iteratedExposedSet_one]
        rw [heq]
        exact le_iSup (fun w : OrthoFrame 2 1 ↦
          coveringRadius (centeredSet (iteratedExposedSet K w.1))
            (iteratedExposedSet A w.1)) u
    constructor
    · intro h
      rw [← h1]
      exact h 1 le_rfl (by omega)
    · intro h j hj1 hjn
      have hj_eq : j = 1 := by omega
      subst hj_eq
      rwa [h1]
  rw [hsup_eq]
  constructor
  · intro hsup
    set M : ℝ≥0∞ := ⨆ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      coveringRadius (centeredSet (exposedSet K u.1)) (exposedSet A u.1)
    let m : ℝ := M.toReal
    have hm_nn : 0 ≤ m := ENNReal.toReal_nonneg
    have hM_eq : M = ENNReal.ofReal m := (ENNReal.ofReal_toReal hsup.ne).symm
    refine ⟨(m + 1) / 2, by linarith, fun u ↦ ?_⟩
    set Ku := exposedSet K u.1
    set Au := exposedSet A u.1
    set L : ℝ := Metric.diam (centeredSet Ku)
    set d : ℝ := Metric.hausdorffDist Au (convexHull ℝ Au)
    have hρ_le : coveringRadius (centeredSet Ku) Au ≤ ENNReal.ofReal m :=
      hM_eq ▸ le_iSup (fun w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        coveringRadius (centeredSet (exposedSet K w.1)) (exposedSet A w.1)) u
    by_cases hL_pos : 0 < L
    · have hmul := planar_exposedSet_coveringRadius_mul_diam
        hK_comp hK_ne hK_conv hA_comp hA_ne u hL_pos
      have hbound : 2 * ENNReal.ofReal d ≤ ENNReal.ofReal m * ENNReal.ofReal L := by
        rw [← hmul]
        exact mul_le_mul' hρ_le le_rfl
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul hm_nn] at hbound
      have h2d : 2 * d ≤ m * L :=
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hm_nn hL_pos.le)).mp hbound
      nlinarith
    · have hL0 : L = 0 := le_antisymm (not_lt.mp hL_pos) Metric.diam_nonneg
      have hKu_cent : centeredSet Ku = {0} := centeredSet_eq_singleton_zero_of_diam_eq_zero
        (isCompact_exposedSet hK_comp hK_ne u.1)
        (exposedSet_nonempty hK_comp hK_ne u.1)
        (convex_exposedSet hK_comp hK_ne hK_conv u.1) hL0
      have hρ_lt : coveringRadius {0} Au < ⊤ :=
        (hKu_cent ▸ hρ_le).trans_lt ENNReal.ofReal_lt_top
      have hAu_conv : Convex ℝ Au := coveringRadius_singleton_zero_lt_top_iff.mp hρ_lt
      have hd0 : d = 0 := by
        dsimp only [d]
        rw [hAu_conv.convexHull_eq, Metric.hausdorffDist_self_zero]
      rw [hd0, hL0, mul_zero]
  · rintro ⟨lam, hlam, hbound⟩
    have hu_le : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        coveringRadius (centeredSet (exposedSet K u.1)) (exposedSet A u.1) ≤
          ENNReal.ofReal (2 * lam) := by
      intro u
      set Ku := exposedSet K u.1
      set Au := exposedSet A u.1
      set L : ℝ := Metric.diam (centeredSet Ku)
      set d : ℝ := Metric.hausdorffDist Au (convexHull ℝ Au)
      have hdu := hbound u
      by_cases hL_pos : 0 < L
      · have hmul := planar_exposedSet_coveringRadius_mul_diam
          hK_comp hK_ne hK_conv hA_comp hA_ne u hL_pos
        have hle_enn : 2 * ENNReal.ofReal d ≤ ENNReal.ofReal (2 * lam) * ENNReal.ofReal L := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
            ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          linarith
        rw [← hmul] at hle_enn
        exact (ENNReal.mul_le_mul_iff_left
          (ENNReal.ofReal_pos.mpr hL_pos).ne' ENNReal.ofReal_ne_top).mp hle_enn
      · have hL0 : L = 0 := le_antisymm (not_lt.mp hL_pos) Metric.diam_nonneg
        have hKu_cent : centeredSet Ku = {0} := centeredSet_eq_singleton_zero_of_diam_eq_zero
          (isCompact_exposedSet hK_comp hK_ne u.1)
          (exposedSet_nonempty hK_comp hK_ne u.1)
          (convex_exposedSet hK_comp hK_ne hK_conv u.1) hL0
        have hdu' : d ≤ lam * L := hdu
        rw [hL0, mul_zero] at hdu'
        have hd0 : d = 0 := le_antisymm hdu' Metric.hausdorffDist_nonneg
        have hAu_comp : IsCompact Au := isCompact_exposedSet hA_comp hA_ne u.1
        have hAu_ne : Au.Nonempty := exposedSet_nonempty hA_comp hA_ne u.1
        have hcAu_comp : IsCompact (convexHull ℝ Au) := IsCompact.convexHull hAu_comp
        have hfin : Metric.hausdorffEDist Au (convexHull ℝ Au) ≠ ⊤ :=
          Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hAu_ne hAu_ne.convexHull
            hAu_comp.isBounded hcAu_comp.isBounded
        have hAu_eq : Au = convexHull ℝ Au :=
          (hAu_comp.isClosed.hausdorffDist_zero_iff_eq hcAu_comp.isClosed hfin).mp hd0
        have hAu_conv : Convex ℝ Au := hAu_eq ▸ convex_convexHull ℝ Au
        rw [hKu_cent, coveringRadius_singleton_zero_eq_zero_iff.mpr hAu_conv]
        exact bot_le
    exact (iSup_le hu_le).trans_lt ENNReal.ofReal_lt_top

end PlanarCharacterization

end Papers.arxiv_2610_26744
