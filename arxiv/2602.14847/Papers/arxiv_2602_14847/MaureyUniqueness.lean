module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Grundbacher, Tomasz Kobos,
   "John-type decompositions for affinely-optimal positions of convex bodies", arXiv:2602.14847
   (v1), https://arxiv.org/abs/2602.14847. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_14847.BanachMazur
public import Papers.arxiv_2602_14847.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Papers.arxiv_2602_14847.EuclideanCharacterization
import Papers.arxiv_2602_14847.GeneralDecomp
import Papers.arxiv_2602_14847.MeanEllipsoid
import Papers.arxiv_2602_14847.SimplexDistance
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Uniqueness of Distance Ellipsoids and Non-Symmetric Maurey Ellipsoid Theorem

Section 6 (L2149–2309) of *John-type decompositions for affinely-optimal positions of convex
bodies* (`arXiv:2602.14847v1`), proved under standard Lean axioms:

- `lem_ball_distance_center` (`lem:ball_distance_center`, L2149–2166): Lemma 6.2.
- `thm_maurey_orthogonal`, `thm_maurey` (`thm:maurey`, L2174–2278): Theorem 6.3.
- `cor_unique_distance_ellipsoids_of_gt_finrank_sub_one`,
  `cor_unique_distance_ellipsoids_of_gt_finrank_sub_one_toReal`,
  `cor_unique_distance_ellipsoids_of_finrank_eq_two`,
  `planar_unitBall_dist_eq_one_unique_witness` (Corollary 2, L2291–2309).

## Formalization notes

Section 6 Corollary 2 (L2294 and L2301–2305) derives uniqueness for all planar bodies (`n = 2`)
from $d_{BM}(K, \mathbb{B}^n) > n - 1$, which fails when $d_{BM}(K, \mathbb{B}^2) = 1$ (ellipsoids,
witnessed by `planar_unitBall_dist_eq_one_unique_witness`). Uniqueness still holds because
`E₁ ⊆ K ⊆ v +ᵥ E₁` forces `v = 0` and `E₁ = K = F₁`; both cases (`d_BM > 1` and `d_BM = 1`) are
proved in `cor_unique_distance_ellipsoids_of_finrank_eq_two` (see
`Papers/arxiv-2602.14847/README.md`, `## Formalization Notes`).
-/

public section

open Filter InnerProductSpace Metric Module Set Topology
open scoped ENNReal InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_2602_14847

section Helpers

private lemma frontier_vadd_set {A : Type*} [NormedAddCommGroup A] (d : A) (S : Set A) :
    frontier (d +ᵥ S) = d +ᵥ frontier S := by
  have h1 (T : Set A) : (Homeomorph.addLeft d) '' T = d +ᵥ T := by
    ext z; simp only [mem_image, mem_vadd_set, Homeomorph.coe_addLeft, vadd_eq_add]
  rw [← h1 S, ← h1 (frontier S), (Homeomorph.addLeft d).image_frontier S]

private lemma frontier_smul_pos_set {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {s : ℝ} (hs : 0 < s) (S : Set A) : frontier (s • S) = s • frontier S := by
  simpa [Set.image_smul] using ((Homeomorph.smulOfNeZero s hs.ne').image_frontier S).symm

private lemma vadd_smul_eq' {E : Type*} [AddCommGroup E] [Module ℝ E] (v : E) (r : ℝ)
    (S : Set E) : r • (v +ᵥ S) = (r • v) +ᵥ (r • S) := by
  ext y; simp only [mem_smul_set, mem_vadd_set, vadd_eq_add]
  constructor <;> rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩ <;> exact ⟨_, ⟨x, hx, rfl⟩, by simp [smul_add]⟩

private lemma linearMap_vadd_smul {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] F) (v : E) (r : ℝ) (S : Set E) :
    (f : E → F) '' (v +ᵥ (r • S)) = f v +ᵥ (r • ((f : E → F) '' S)) := by
  ext y; simp only [mem_image, mem_vadd_set, mem_smul_set, vadd_eq_add]
  constructor <;> rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩ <;>
    exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, by simp [map_add, map_smul]⟩

private lemma closedBall_int_ne (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    (interior (ConvexBody.closedBall (0 : E) 1 zero_le_one : Set E)).Nonempty :=
  (ConvexBody.coe_closedBall (0 : E) 1 zero_le_one).symm ▸
    (Convex.isConvexBody_closedBall (0 : E) one_pos).nonempty_interior

private lemma one_le_distBall_toReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : Convex.IsConvexBody K) :
    1 ≤ (ConvexBody.banachMazurDist hK.toConvexBody
      (ConvexBody.closedBall (0 : E) 1 zero_le_one)).toReal :=
  one_le_banachMazurDist_toReal hK.toConvexBody _ hK.nonempty_interior (closedBall_int_ne E)

private lemma ofReal_distBall_toReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : Convex.IsConvexBody K) :
    ENNReal.ofReal (ConvexBody.banachMazurDist hK.toConvexBody
      (ConvexBody.closedBall (0 : E) 1 zero_le_one)).toReal =
      ConvexBody.banachMazurDist hK.toConvexBody (ConvexBody.closedBall (0 : E) 1 zero_le_one) :=
  ofReal_banachMazurDist_toReal hK.toConvexBody _ hK.nonempty_interior (closedBall_int_ne E)

private lemma orthProj_surj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Submodule ℝ E) :
    Function.Surjective U.orthogonalProjectionOnto.toLinearMap :=
  fun u ↦ ⟨(u : E), U.orthogonalProjectionOnto_mem_subspace_eq_self u⟩

private lemma isometry_img_ball {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (g : A ≃ₗᵢ[ℝ] B) :
    (g : A → B) '' closedBall (0 : A) 1 = closedBall (0 : B) 1 := by
  ext y; simp only [mem_image, mem_closedBall_zero_iff]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ by rwa [← hy, g.norm_map],
    fun hy ↦ ⟨g.symm y, by simpa [g.symm.norm_map] using hy, g.apply_symm_apply y⟩⟩

private lemma sum_inner_sq_eq_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E) (x : E) :
    ∑ i, ⟪x, v i⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
  simpa [Real.norm_eq_abs, sq_abs, real_inner_comm] using v.sum_sq_norm_inner_right x

private lemma sum_sq_mul_inner_eq_of_mem_equalAxes {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    (β : ι → ℝ) {w : E} (hw : w ∈ equalAxesSubspace v β) :
    ∑ i, β i ^ 2 * ⟪w, v i⟫_ℝ ^ 2 = ‖w‖ ^ 2 := by
  rw [← sum_inner_sq_eq_norm_sq v w]
  exact Finset.sum_congr rfl fun i _ ↦ by
    by_cases hi : β i = 1 <;> simp [hi, (mem_equalAxesSubspace_iff v β).mp hw i]

private lemma hasEllipsoidCenter_vadd_smul_diag {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) {R : ℝ} (hR : 0 < R) (d : E) :
    HasEllipsoidCenter (d +ᵥ (R • diagEllipsoid v α)) d := by
  rw [smul_diagEllipsoid v α hR]
  exact hasEllipsoidCenter_iff.mpr ⟨diagLinearEquiv v (fun i ↦ R * α i)
    (fun i ↦ (mul_pos hR (hα i)).ne'),
    by rw [diagEllipsoid_eq_image_closedBall v fun i ↦ mul_pos hR (hα i)]⟩

private noncomputable def isoOfEquiv {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (Φ : E ≃ₗ[ℝ] F) : E ≃ₗᵢ[ℝ] F :=
  (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ F) (finCongr Φ.finrank_eq)

private lemma dist_ball_congr_equiv {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (Φ : E ≃ₗ[ℝ] F) {K : ConvexBody E} {K' : ConvexBody F}
    (hK : (K' : Set F) = (Φ : E → F) '' (K : Set E)) :
    ConvexBody.banachMazurDist K' (ConvexBody.closedBall (0 : F) 1 zero_le_one) =
      ConvexBody.banachMazurDist K (ConvexBody.closedBall (0 : E) 1 zero_le_one) := by
  let iso := isoOfEquiv Φ
  have hKT : (K' : Set F) = (iso : E → F) ''
      ((K.map ((Φ.trans iso.symm.toLinearEquiv).toContinuousLinearEquiv : E →L[ℝ] E) :
        ConvexBody E) : Set E) := by
    rw [hK, ConvexBody.coe_map, ← Set.image_comp]; congr 1; ext x; simp
  rw [banachMazurDist_congr_linearEquiv iso.toLinearEquiv hKT ?_,
    banachMazurDist_map_linearEquiv_left (Φ.trans iso.symm.toLinearEquiv) K]
  rw [ConvexBody.coe_closedBall, ConvexBody.coe_closedBall]; exact (isometry_img_ball iso).symm

private lemma isEllipsoid_image_linearEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (Φ : E ≃ₗ[ℝ] F) {S : Set E}
    (hS : Convex.IsEllipsoid S) : Convex.IsEllipsoid ((Φ : E → F) '' S) := by
  obtain ⟨e, he⟩ := Convex.isEllipsoid_iff.mp hS
  refine Convex.isEllipsoid_iff.mpr
    ⟨((isoOfEquiv Φ).symm.toLinearEquiv.toAffineEquiv.trans e).trans Φ.toAffineEquiv, ?_⟩
  rw [show ⇑(((isoOfEquiv Φ).symm.toLinearEquiv.toAffineEquiv.trans e).trans Φ.toAffineEquiv) =
      (Φ : E → F) ∘ (e : E → E) ∘ ((isoOfEquiv Φ).symm : F → E) from rfl,
    Set.image_comp, Set.image_comp, isometry_img_ball, ← he]

private lemma isPair_congr_equiv {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (Φ : E ≃ₗ[ℝ] F) {K : ConvexBody E} {K' : ConvexBody F}
    (hK : (K' : Set F) = (Φ : E → F) '' (K : Set E)) (E₁ E₂ : Set E) :
    IsPairOfDistanceEllipsoids K' ((Φ : E → F) '' E₁) ((Φ : E → F) '' E₂) ↔
      IsPairOfDistanceEllipsoids K E₁ E₂ := by
  have hEll (S : Set E) : Convex.IsEllipsoid ((Φ : E → F) '' S) ↔ Convex.IsEllipsoid S :=
    ⟨fun h ↦ by have h1 := isEllipsoid_image_linearEquiv Φ.symm h; rwa [← Set.image_comp,
        show ((Φ.symm : F → E) ∘ Φ) = id by ext; simp, Set.image_id] at h1,
      isEllipsoid_image_linearEquiv Φ⟩
  have hv_iff (r : ℝ) : (∃ w : F, (Φ : E → F) '' E₂ = w +ᵥ (r • ((Φ : E → F) '' E₁))) ↔
      ∃ v : E, E₂ = v +ᵥ (r • E₁) :=
    ⟨fun ⟨w, hw⟩ ↦ ⟨Φ.symm w, Φ.injective.image_injective <| by
        have h1 := linearMap_vadd_smul Φ.toLinearMap (Φ.symm w) r E₁
        simp only [LinearEquiv.coe_coe, Φ.apply_symm_apply] at h1; exact hw.trans h1.symm⟩,
      fun ⟨v, hv⟩ ↦ ⟨Φ v, hv ▸ linearMap_vadd_smul Φ.toLinearMap v r E₁⟩⟩
  simp only [isPairOfDistanceEllipsoids_iff, hEll, hK, Set.image_subset_image_iff Φ.injective,
    dist_ball_congr_equiv Φ hK, hv_iff]

private lemma existsUnique_pair_congr {A B : Type*} (e : A ≃ B) {p : Set A × Set A → Prop}
    {q : Set B × Set B → Prop}
    (h : ∀ P : Set A × Set A, p P ↔ q ((e : A → B) '' P.1, (e : A → B) '' P.2)) :
    (∃! Q : Set B × Set B, q Q) ↔ (∃! P : Set A × Set A, p P) :=
  ((⟨fun P ↦ ((e : A → B) '' P.1, (e : A → B) '' P.2),
      fun Q ↦ ((e.symm : B → A) '' Q.1, (e.symm : B → A) '' Q.2),
      fun _ ↦ Prod.ext (by ext; simp) (by ext; simp),
      fun _ ↦ Prod.ext (by ext; simp) (by ext; simp)⟩ :
    (Set A × Set A) ≃ (Set B × Set B)).existsUnique_congr h).symm

private lemma congr_dist_unique_pair {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (Φ : E ≃ₗ[ℝ] F)
    {K : ConvexBody E} {K' : ConvexBody F}
    (hK : (K' : Set F) = (Φ : E → F) '' (K : Set E)) :
    ConvexBody.banachMazurDist K' (ConvexBody.closedBall (0 : F) 1 zero_le_one) =
      ConvexBody.banachMazurDist K (ConvexBody.closedBall (0 : E) 1 zero_le_one) ∧
    ((∃! Q : Set F × Set F, IsPairOfDistanceEllipsoids K' Q.1 Q.2) ↔
      ∃! P : Set E × Set E, IsPairOfDistanceEllipsoids K P.1 P.2) :=
  ⟨dist_ball_congr_equiv Φ hK,
    existsUnique_pair_congr Φ.toEquiv fun P ↦ (isPair_congr_equiv Φ hK P.1 P.2).symm⟩

private noncomputable def vaddSmulEquiv (E : Type*) [AddCommGroup E] [Module ℝ E]
    (v : E) {r : ℝ} (hr : r ≠ 0) : E ≃ᵃ[ℝ] E :=
  (AffineEquiv.constVAdd ℝ E v).trans (LinearEquiv.smulOfNeZero ℝ E r hr).toAffineEquiv

private lemma vaddSmulEquiv_image {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : E) {r : ℝ} (hr : r ≠ 0) (K : Set E) :
    (vaddSmulEquiv E v hr : E → E) '' K = r • (v +ᵥ K) := by
  ext y; simp only [vaddSmulEquiv, AffineEquiv.coe_trans, Function.comp_apply,
    LinearEquiv.coe_toAffineEquiv, LinearEquiv.smulOfNeZero_apply, AffineEquiv.constVAdd_apply,
    mem_image, mem_smul_set, mem_vadd_set]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨v +ᵥ x, ⟨x, hx, rfl⟩, hy⟩, fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨x, hx, hy⟩⟩

private lemma compact_subset_interior_smul_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hK : Convex.IsConvexBody K)
    {S : Set E} (hS : Convex.IsEllipsoid S) (h0S : (0 : E) ∈ interior S) {d : E} {R : ℝ}
    (hR : 0 < R) (hsub : K ⊆ d +ᵥ (R • S)) (hdisj : frontier K ∩ frontier (d +ᵥ (R • S)) = ∅) :
    ∃ R' : ℝ, 0 < R' ∧ R' < R ∧ K ⊆ d +ᵥ (R' • S) := by
  have hSb := hS.isConvexBody; have hSn := mem_interior_iff_mem_nhds.mp h0S
  obtain ⟨z₀, hz₀K, hz₀_max⟩ := hK.isCompact.exists_isMaxOn hK.nonempty
    ((continuous_gauge hSb.convex hSn).comp (continuous_id.sub continuous_const :
      Continuous fun x : E ↦ x - d)).continuousOn
  have hg_lt (z : E) (hzK : z ∈ K) : gauge S (z - d) < R := by
    have hz_mem : z - d ∈ R • S := by
      simpa [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using hsub hzK
    refine lt_of_le_of_ne ((gauge_le_iff_mem_smul_closure hSb.convex hSn hR).mpr
      (by rwa [hSb.isClosed.closure_eq])) fun heq ↦ ?_
    have hz_frS : z ∈ frontier (d +ᵥ (R • S)) := by
      rw [frontier_vadd_set, frontier_smul_pos_set hR, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
        neg_add_eq_sub, Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne',
        ← gauge_eq_one_iff_mem_frontier hSb.convex hSn,
        gauge_smul_of_nonneg (inv_nonneg.mpr hR.le), smul_eq_mul, heq, inv_mul_cancel₀ hR.ne']
    exact Set.eq_empty_iff_forall_notMem.mp hdisj z
      ⟨⟨subset_closure hzK, fun hz_int ↦ hz_frS.2 (interior_mono hsub hz_int)⟩, hz_frS⟩
  let R' := max (R / 2) ((gauge S (z₀ - d) + R) / 2)
  have hR'_pos : 0 < R' := lt_of_lt_of_le (half_pos hR) (le_max_left _ _)
  refine ⟨R', hR'_pos, max_lt (half_lt_self hR) (by linarith [hg_lt z₀ hz₀K]), fun z hzK ↦ ?_⟩
  rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
  have hcl := (gauge_le_iff_mem_smul_closure hSb.convex hSn hR'_pos).mp
    (le_trans (show gauge S (z - d) ≤ gauge S (z₀ - d) from hz₀_max hzK)
      (le_trans (by linarith [hg_lt z₀ hz₀K]) (le_max_right _ _)))
  rwa [hSb.isClosed.closure_eq] at hcl

private lemma dist_ball_eq_of_ellipsoid {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K : ConvexBody E)
    {L : Set E} (hL : Convex.IsEllipsoid L) :
    ConvexBody.banachMazurDist K hL.isConvexBody.toConvexBody =
      ConvexBody.banachMazurDist K (ConvexBody.closedBall (0 : E) 1 zero_le_one) := by
  obtain ⟨e, he⟩ := Convex.isEllipsoid_iff.mp hL
  exact banachMazurDist_congr_affineEquiv_right e
    (by change L = _; rw [he, ConvexBody.coe_closedBall])

private lemma unique_pair_of_dist_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hK : Convex.IsConvexBody K)
    (hd : (ConvexBody.banachMazurDist hK.toConvexBody
      (ConvexBody.closedBall (0 : E) 1 zero_le_one)).toReal = 1) :
    ∃! P : Set E × Set E, IsPairOfDistanceEllipsoids hK.toConvexBody P.1 P.2 := by
  obtain ⟨E₀, F₀, hP₀⟩ := exists_isPairOfDistanceEllipsoids hK.toConvexBody hK.nonempty_interior
  have huniq (A B : Set E) (hAB : IsPairOfDistanceEllipsoids hK.toConvexBody A B) :
      A = K ∧ B = K := by
    obtain ⟨hEA, _, hAK, hKB, v, hv⟩ := isPairOfDistanceEllipsoids_iff.mp hAB
    rw [hd, one_smul] at hv; let convA : ConvexBody E := hEA.isConvexBody.toConvexBody
    have hsupp : convA.innerSupportFun (-v) ≤ convA.innerSupportFun (-v) + ⟪v, -v⟫_ℝ := by
      refine (ConvexBody.innerSupportFun_le_iff.mpr fun x hx ↦
        hK.toConvexBody.inner_le_innerSupportFun (-v) (hAK hx)).trans ?_
      rw [ConvexBody.innerSupportFun_le_iff]; intro x hx; obtain ⟨y, hy, hvy⟩ := hv ▸ hKB hx
      rw [show x = v + y by simpa [vadd_eq_add] using hvy.symm, inner_add_left]
      linarith [convA.inner_le_innerSupportFun (-v) hy]
    have h0 : 0 ≤ ⟪v, -v⟫_ℝ := by linarith
    rw [inner_neg_right, real_inner_self_eq_norm_sq] at h0
    have hv0 : v = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg v])
    have hEqA : A = K := subset_antisymm hAK (by simpa [hv, hv0, zero_vadd] using hKB)
    exact ⟨hEqA, by rw [hv, hv0, zero_vadd, hEqA]⟩
  refine ⟨(E₀, F₀), hP₀, fun ⟨A, B⟩ hAB ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := huniq E₀ F₀ hP₀; obtain ⟨rfl, rfl⟩ := huniq A B hAB; rfl

end Helpers

/-! ### Lemma 6.2 (`lem_ball_distance_center`) -/

section Lemma62

/-- **Lemma 6.2 (`lem:ball_distance_center`)**: any convex body `K ⊆ E` contains a designated
point `x ∈ K` such that whenever `(E₁, F₁)` is a pair of distance ellipsoids for `K`, `x` is the
center of `F₁`. -/
theorem lem_ball_distance_center {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {K : Set E} (hK : Convex.IsConvexBody K) :
    ∃ x ∈ K, ∀ E₁ F₁ : Set E, IsPairOfDistanceEllipsoids hK.toConvexBody E₁ F₁ →
      HasEllipsoidCenter F₁ x := by
  obtain ⟨e, c, hsub_in, hsub_out⟩ := exists_affineEquiv_banachMazurDist_ball_outer hK
  let K' : Set E := (e : E → E) '' K; have hK' : Convex.IsConvexBody K' := hK.image_affineEquiv e
  let B₁ := ConvexBody.closedBall (0 : E) 1 zero_le_one
  let R : ℝ := (ConvexBody.banachMazurDist hK.toConvexBody B₁).toReal
  have hR_ge : 1 ≤ R := one_le_distBall_toReal hK
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge
  have hdist_eq : (ConvexBody.banachMazurDist hK'.toConvexBody B₁).toReal = R := by
    rw [banachMazurDist_congr_affineEquiv_left e (K := hK.toConvexBody) rfl]
  obtain ⟨_, M, _, z, _, mu, _, hM, _, hz, _, hmu, _, _, hbz⟩ :=
    (thm_euclidean_one_iff_three hK' one_pos hR_ge (by simpa using hsub_in)
      (show K' ⊆ (0 : E) +ᵥ (R • closedBall (0 : E) 1) from
        by simpa [R, K'] using hsub_out)).mp (by simpa using hdist_eq)
  have h0K' : (0 : E) ∈ K' := by
    let S : ℝ := ∑ j, mu j
    have hS : 0 < S := Finset.sum_pos (fun j _ ↦ hmu j) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    have hc := hK'.convex.sum_mem (fun j _ ↦ div_nonneg (hmu j).le hS.le)
      (by simp only [div_eq_mul_inv]; rw [← Finset.sum_mul, mul_inv_cancel₀ hS.ne'])
      fun j _ ↦ hK'.isClosed.closure_eq ▸ frontier_subset_closure (hz j).1
    simpa [div_eq_inv_mul, ← smul_smul, ← Finset.smul_sum,
      show ∑ j, mu j • z j = 0 by simpa using hbz] using hc
  have hcenter' : ∀ E₁' F₁' : Set E, IsPairOfDistanceEllipsoids hK'.toConvexBody E₁' F₁' →
      HasEllipsoidCenter F₁' 0 := by
    intro E₁' F₁' hpair
    obtain ⟨hEE₁, _, hE₁K', hK'F₁, vshift, hvshift⟩ := isPairOfDistanceEllipsoids_iff.mp hpair
    obtain ⟨c_e, hc_e⟩ := exists_hasEllipsoidCenter hEE₁
    obtain ⟨T_e, rfl⟩ := hasEllipsoidCenter_iff.mp hc_e
    obtain ⟨v, α, hα, hdiag⟩ := exists_diagEllipsoid_eq_of_isEllipsoid T_e
    rw [← hdiag] at hE₁K' hvshift; rw [hdist_eq, vadd_smul_eq', vadd_vadd] at hvshift
    set d' : E := vshift +ᵥ (R • c_e)
    suffices hd0 : d' = 0 by
      rw [← hd0]; exact hvshift ▸ hasEllipsoidCenter_vadd_smul_diag v hα hR_pos d'
    by_contra hd_ne
    have hlam : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    choose μ hμ_mem hμ_lo hμ_hi using fun i : Fin (Module.finrank ℝ E) ↦
      exists_mu_meanEllipsoid (mul_pos (div_pos hR_pos hR_pos) (hα i)) hlam
    have hmean := thm_general_mean_ellipsoid v c c_e 0 d' hα one_pos one_pos hR_pos hR_pos
      hlam hμ_mem hμ_lo hμ_hi hK'.convex (by simpa [meanEllipsoid_zero] using hsub_in)
      (by simpa [meanEllipsoid_one] using hE₁K') fun w hw ↦
        ⟨by simpa [meanEllipsoid_zero, R, K'] using hsub_out hw,
         by have := hK'F₁ hw; rw [hvshift] at this; simpa [d', meanEllipsoid_one] using this⟩
    have hβ (i) : 0 < α i ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (hα i) _
    have hElam_isEll := meanEllipsoid_def v α (1 / 2) ▸ diagEllipsoid_isEllipsoid v hβ
    have hElam_int := meanEllipsoid_def v α (1 / 2) ▸ zero_mem_interior_diagEllipsoid v hβ
    have hR_lam : R ^ (1 - (1 / 2 : ℝ)) * R ^ (1 / 2 : ℝ) = R := by
      rw [← Real.rpow_add hR_pos]; norm_num
    obtain ⟨R', hR'_pos, hR'_lt, hK'R'⟩ := compact_subset_interior_smul_lt hK' hElam_isEll
      hElam_int (hR_lam.symm ▸ hR_pos) hmean.2.1 (eq_empty_iff_forall_notMem.mpr
        fun _ ⟨hwK', hwE⟩ ↦ hd_ne ((hmean.2.2 ⟨by norm_num, by norm_num⟩).2 _ ⟨hwE, hwK'⟩).2.2.symm)
    have hle := banachMazurDist_le_div_of_chain (K := hK'.toConvexBody)
      (L := hElam_isEll.isConvexBody.toConvexBody) ⟨0, hElam_int⟩ one_pos hR'_pos
      (by simpa using hmean.1) (by simpa using hK'R')
    rw [dist_ball_eq_of_ellipsoid hK'.toConvexBody hElam_isEll, div_one,
      ← ofReal_distBall_toReal hK', hdist_eq] at hle
    linarith [(ENNReal.ofReal_le_ofReal_iff hR'_pos.le).mp hle]
  refine ⟨e.symm 0, by obtain ⟨x₀, hx₀, hx₀0⟩ := h0K'; rwa [← hx₀0, e.symm_apply_apply],
    fun E₁ F₁ hpair ↦ ?_⟩
  obtain ⟨T, hTF⟩ := hasEllipsoidCenter_iff.mp (hcenter' ((e : E → E) '' E₁) ((e : E → E) '' F₁)
    ((isPairOfDistanceEllipsoids_image_affineEquiv_iff e (K := hK.toConvexBody)
      rfl E₁ F₁).mpr hpair))
  rw [hasEllipsoidCenter_iff]; refine ⟨T.trans e.symm.linear, ?_⟩
  rw [show F₁ = (e.symm : E → E) '' ((e : E → E) '' F₁) by ext; simp, hTF, zero_vadd]
  have he (u : E) : e.symm u = e.symm.linear u + e.symm 0 := by
    simpa [vadd_eq_add] using e.symm.map_vadd 0 u
  ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add, LinearEquiv.trans_apply]
  constructor <;> rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩ <;>
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [he (T x), add_comm]⟩

end Lemma62

/-! ### Theorem 6.3 (`thm_maurey_orthogonal`, `thm_maurey`) -/

section MaureyTheorem

private lemma normal_eq_smul_diag_equalAxes {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E)
    {β : ι → ℝ} (hβ : ∀ i, 0 < β i) {c : E} {A : Set E} {y a : E}
    (hcp : IsContactPair A (c +ᵥ diagEllipsoid v β) y a)
    (hy_V : y - c ∈ equalAxesSubspace v β) : ∃ ρ : ℝ, 0 < ρ ∧ a = ρ • (y - c) := by
  have hy_diag : y - c ∈ diagEllipsoid v β := by
    simpa [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using
      ((diagEllipsoid_isClosed v β).vadd c).frontier_subset hcp.mem_frontier_right
  have ha_le : ∀ w ∈ diagEllipsoid v β, ⟪a, w⟫_ℝ ≤ ⟪a, y - c⟫_ℝ := fun w hw ↦ by
    have hle := hcp.inner_le (Or.inr (Set.vadd_mem_vadd_set hw))
    rw [vadd_eq_add, inner_add_right] at hle
    linarith [show ⟪a, y⟫_ℝ = ⟪a, c⟫_ℝ + ⟪a, y - c⟫_ℝ by rw [← inner_add_right, add_sub_cancel]]
  have hsup := diagEllipsoid_support v hβ a; set s := √(∑ i : ι, β i ^ 2 * ⟪a, v i⟫_ℝ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr <| lt_of_le_of_ne
    (Finset.sum_nonneg fun _ _ ↦ by positivity) fun h0 ↦ hcp.ne_zero <| by
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp h0.symm
      rw [← v.sum_repr' a]; exact Finset.sum_eq_zero fun i _ ↦ by
        rw [real_inner_comm, sq_eq_zero_iff.mp ((mul_eq_zero.mp
          (hz i (Finset.mem_univ i))).resolve_left (pow_ne_zero 2 (hβ i).ne')), zero_smul]
  have hay_eq : ⟪a, y - c⟫_ℝ = s := by
    obtain ⟨w, hw, hws⟩ := hsup.2.1; exact le_antisymm (hsup.1 (y - c) hy_diag) (hws ▸ ha_le w hw)
  have hy_rep := (hsup.2.2 hcp.ne_zero (y - c) hy_diag).mp hay_eq
  have hy_coord (i : ι) : ⟪y - c, v i⟫_ℝ = s⁻¹ * (β i ^ 2 * ⟪a, v i⟫_ℝ) := by
    rw [hy_rep, real_inner_smul_left, sum_inner, Finset.sum_eq_single i]
    · simp [real_inner_smul_left, v.orthonormal.1 i]
    · intro j _ hji; rw [real_inner_smul_left, v.orthonormal.2 hji, mul_zero]
    · simp
  refine ⟨s, hs_pos, ?_⟩; rw [← v.sum_repr' a, ← v.sum_repr' (y - c), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, real_inner_comm a (v i), real_inner_comm (y - c) (v i)]
  by_cases hi : β i = 1
  · rw [hy_coord i, hi, one_pow, one_mul, mul_inv_cancel_left₀ hs_pos.ne']
  · have hy0 : ⟪y - c, v i⟫_ℝ = 0 := (mem_equalAxesSubspace_iff v β).mp hy_V i hi
    have h1 := hy_coord i; rw [hy0] at h1
    rw [(mul_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left
      (inv_ne_zero hs_pos.ne'))).resolve_left (pow_ne_zero 2 (hβ i).ne'), hy0, mul_zero]

private lemma norm_eq_frontier_diag_equalAxes {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] (v : OrthonormalBasis ι ℝ E) {β : ι → ℝ}
    (hβ : ∀ i, 0 < β i) {w : E} (hfr : w ∈ frontier (diagEllipsoid v β))
    (hV : w ∈ equalAxesSubspace v β) : ‖w‖ = 1 := by
  rw [frontier_diagEllipsoid v hβ] at hfr
  have hsum : ∑ k, ⟪w, v k⟫_ℝ ^ 2 = 1 := by
    rw [← hfr]; exact Finset.sum_congr rfl fun k _ ↦ by
      by_cases hk : β k = 1 <;> simp [hk, (mem_equalAxesSubspace_iff v β).mp hV k]
  nlinarith [norm_nonneg w, sum_inner_sq_eq_norm_sq v w]

private lemma maurey_proj_ball_dist_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U' : Submodule ℝ E) [Nontrivial U']
    {v : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E} {β : Fin (Module.finrank ℝ E) → ℝ}
    (hβ : ∀ i, 0 < β i) {K₀ : Set E} (hK₀ : Convex.IsConvexBody K₀) {t : E} {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hR₀_ge : 1 ≤ R₀) (hU'_le : U' ≤ equalAxesSubspace v β)
    (hElam_in : t +ᵥ diagEllipsoid v β ⊆ K₀) (hElam_out : K₀ ⊆ R₀ • diagEllipsoid v β)
    {N M : ℕ} (hN : 0 < N) (hM : 0 < M) {y : Fin N → E} {z : Fin M → E}
    {lam' : Fin N → ℝ} {mu' : Fin M → ℝ} (hlam' : ∀ i : Fin N, 0 < lam' i)
    (hmu' : ∀ j : Fin M, 0 < mu' j)
    (hy_cp : ∀ i, IsContactPair K₀ (t +ᵥ (1 : ℝ) • diagEllipsoid v β) (y i) (y i - t))
    (hz_cp : ∀ j, IsContactPair K₀ ((0 : E) +ᵥ R₀ • diagEllipsoid v β) (z j) (z j))
    (hy_U' : ∀ i, y i - t ∈ U') (hz_U' : ∀ j, z j ∈ U')
    (hEq : ∀ x : E, ∑ i, (lam' i * ⟪x, y i - t⟫_ℝ) • y i = ∑ j, (mu' j * ⟪x, z j⟫_ℝ) • z j)
    (hsy : ∑ i, lam' i • (y i - t) = 0) (hsz : ∑ j, mu' j • z j = 0) :
    let π' := U'.orthogonalProjectionOnto.toLinearMap
    let hK' := isConvexBody_image_linearProj π' (orthProj_surj U') hK₀
    (π' t +ᵥ ((1 : ℝ) • closedBall (0 : U') 1) ⊆ π' '' K₀) ∧
    (π' '' K₀ ⊆ (0 : U') +ᵥ (R₀ • closedBall (0 : U') 1)) ∧
    (ConvexBody.banachMazurDist hK'.toConvexBody
      (ConvexBody.closedBall (0 : U') 1 zero_le_one)).toReal = R₀ := by
  intro π' hK'; have hπ_inner (u : U') (w : E) : ⟪u, π' w⟫_ℝ = ⟪(u : E), w⟫_ℝ :=
    U'.inner_orthogonalProjectionOnto_eq_of_mem_left u w
  have hπ'_in : π' t +ᵥ ((1 : ℝ) • closedBall (0 : U') 1) ⊆ π' '' K₀ := by
    rw [one_smul]; rintro u ⟨w, hwB, rfl⟩
    refine ⟨t +ᵥ (w : E), hElam_in ⟨(w : E), ((Set.ext_iff.mp
      (diagEllipsoid_inter_equalAxesSubspace v β) (w : E)).mpr
        ⟨by simpa using hwB, hU'_le w.2⟩).1, rfl⟩, ?_⟩
    change π' (t + (w : E)) = π' t + w
    rw [map_add]; exact congrArg (π' t + ·) (U'.orthogonalProjectionOnto_mem_subspace_eq_self w)
  have hπ'_out : π' '' K₀ ⊆ (0 : U') +ᵥ (R₀ • closedBall (0 : U') 1) := by
    rw [zero_vadd]; rintro _ ⟨x, hxK₀, rfl⟩; obtain ⟨w, hwE, hwx⟩ := hElam_out hxK₀
    refine ⟨π' w, mem_closedBall_zero_iff.mpr ?_,
      by change R₀ • π' w = π' x; rw [← map_smul, show R₀ • w = x from hwx]⟩
    have hle' := (diagEllipsoid_inner_le v hβ (π' w : E) hwE).trans_eq <| by
      rw [sum_sq_mul_inner_eq_of_mem_equalAxes v β (hU'_le (π' w).2),
        Real.sqrt_sq (norm_nonneg _)]
    rw [← hπ_inner (π' w) w, real_inner_self_eq_norm_sq] at hle'
    change ‖π' w‖ ^ 2 ≤ ‖π' w‖ at hle'; nlinarith [norm_nonneg (π' w)]
  have hy'_fr (i : Fin N) :
      π' (y i) ∈ frontier (π' '' K₀) ∩ frontier (π' t +ᵥ ((1 : ℝ) • closedBall (0 : U') 1)) := by
    have hyc : ((π' (y i) - π' t : U') : E) = y i - t := by
      rw [← map_sub]; exact congrArg Subtype.val
        (U'.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y i - t, hy_U' i⟩)
    have hyn : ‖π' (y i) - π' t‖ = 1 := by
      change ‖((π' (y i) - π' t : U') : E)‖ = 1; rw [hyc]
      exact norm_eq_frontier_diag_equalAxes v hβ (by
        simpa [one_smul, frontier_vadd_set, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
          neg_add_eq_sub] using (hy_cp i).mem_frontier_right) (hU'_le (hy_U' i))
    have hfrB : π' (y i) ∈ frontier (π' t +ᵥ ((1 : ℝ) • closedBall (0 : U') 1)) := by
      rw [one_smul, frontier_vadd_set, frontier_closedBall (0 : U') one_ne_zero,
        mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub, mem_sphere_zero_iff_norm, hyn]
    refine ⟨⟨subset_closure ⟨y i, hK₀.isClosed.closure_eq ▸
        frontier_subset_closure (hy_cp i).mem_frontier_left, rfl⟩, fun hint ↦ ?_⟩, hfrB⟩
    obtain ⟨δ, hδ, hδB⟩ := Metric.isOpen_iff.mp isOpen_interior (π' (y i)) hint
    obtain ⟨x, hxK₀, hxw⟩ := interior_subset <| hδB (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), hyn, mul_one]; exact half_lt_self hδ :
      π' (y i) + (δ / 2) • (π' (y i) - π' t) ∈ ball (π' (y i)) δ)
    have h1 : ⟪π' (y i) - π' t, π' (y i) + (δ / 2) • (π' (y i) - π' t)⟫_ℝ ≤
        ⟪π' (y i) - π' t, π' (y i)⟫_ℝ := by
      rw [← hxw, hπ_inner, hπ_inner, hyc]; exact (hy_cp i).inner_le (Or.inl hxK₀)
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hyn] at h1; linarith
  have hz'_fr (j : Fin M) :
      π' (z j) ∈ frontier (π' '' K₀) ∩ frontier ((0 : U') +ᵥ (R₀ • closedBall (0 : U') 1)) := by
    have hzn : ‖π' (z j)‖ = R₀ := by
      have hn1 := norm_eq_frontier_diag_equalAxes v hβ (by
        simpa [zero_vadd, frontier_smul_pos_set hR₀, Set.mem_smul_set_iff_inv_smul_mem₀ hR₀.ne']
          using (hz_cp j).mem_frontier_right)
        ((equalAxesSubspace v β).smul_mem R₀⁻¹ (hU'_le (hz_U' j)))
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR₀.le), inv_mul_eq_one₀ hR₀.ne'] at hn1
      have hπz : ((π' (z j) : U') : E) = z j := congrArg Subtype.val
        (U'.orthogonalProjectionOnto_mem_subspace_eq_self ⟨z j, hz_U' j⟩)
      change ‖((π' (z j) : U') : E)‖ = R₀; rw [hπz, ← hn1]
    have hfrB : π' (z j) ∈ frontier ((0 : U') +ᵥ (R₀ • closedBall (0 : U') 1)) := by
      rw [zero_vadd, frontier_smul_pos_set hR₀, frontier_closedBall (0 : U') one_ne_zero,
        Set.mem_smul_set_iff_inv_smul_mem₀ hR₀.ne', mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hR₀.le), hzn, inv_mul_cancel₀ hR₀.ne']
    exact ⟨⟨subset_closure ⟨z j, hK₀.isClosed.closure_eq ▸
        frontier_subset_closure (hz_cp j).mem_frontier_left, rfl⟩,
      fun hint ↦ hfrB.2 (interior_mono hπ'_out hint)⟩, hfrB⟩
  refine ⟨hπ'_in, hπ'_out, ?_⟩; rw [← div_one R₀]
  refine (thm_euclidean_one_iff_three hK' one_pos hR₀_ge hπ'_in hπ'_out).mpr
    ⟨N, M, fun i ↦ π' (y i), fun j ↦ π' (z j), lam', mu', hN, hM, hy'_fr, hz'_fr, hlam', hmu',
      fun u ↦ ?_, by simp_rw [← map_sub π', ← map_smul π', ← map_sum π', hsy, map_zero],
      by simp_rw [sub_zero, ← map_smul π', ← map_sum π', hsz, map_zero]⟩
  have h0 : ∑ i, lam' i * ⟪(u : E), y i - t⟫_ℝ = 0 := by
    simpa [inner_sum, real_inner_smul_right, inner_zero_right] using congrArg (⟪(u : E), ·⟫_ℝ) hsy
  have hin (i) : ⟪u, π' (y i) - π' t⟫_ℝ = ⟪(u : E), y i - t⟫_ℝ := by rw [← map_sub π', hπ_inner]
  have hL : ∑ i, (lam' i * ⟪u, π' (y i) - π' t⟫_ℝ) • (π' (y i) - π' t) =
      ∑ i, (lam' i * ⟪(u : E), y i - t⟫_ℝ) • π' (y i) := by
    simp_rw [hin, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [h0, zero_smul, sub_zero]
  rw [hL, show ∑ j, (mu' j * ⟪u, π' (z j) - 0⟫_ℝ) • (π' (z j) - 0) =
    ∑ j, (mu' j * ⟪(u : E), z j⟫_ℝ) • π' (z j) by simp_rw [sub_zero, hπ_inner]]
  simpa [map_sum, map_smul] using congrArg π' (hEq (u : E))

private lemma orthProj_comp_lift_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U' : Submodule ℝ E) (U'' : Submodule ℝ U') :
    let U : Submodule ℝ E := U''.map U'.subtype
    let e_lift := Submodule.equivMapOfInjective U'.subtype U'.injective_subtype U''
    U.orthogonalProjectionOnto.toLinearMap =
      (e_lift : U'' →ₗ[ℝ] U) ∘ₗ U''.orthogonalProjectionOnto.toLinearMap ∘ₗ
        U'.orthogonalProjectionOnto.toLinearMap := by
  intro U e_lift; ext1 x; apply Subtype.ext
  refine U.eq_starProjection_of_mem_of_inner_eq_zero
    (e_lift (U''.orthogonalProjectionOnto (U'.orthogonalProjectionOnto x))).2 fun u hu ↦ ?_
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hu
  have h1 : ⟪x - (U'.orthogonalProjectionOnto x : E), (w : E)⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (U'.sub_starProjection_mem_orthogonal x (w : E) w.2)
  have h2 : ⟪(U'.orthogonalProjectionOnto x : E) -
      ((U''.orthogonalProjectionOnto (U'.orthogonalProjectionOnto x) : U') : E), (w : E)⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (U''.sub_starProjection_mem_orthogonal _ w hw)
  change ⟪x - ((U''.orthogonalProjectionOnto (U'.orthogonalProjectionOnto x) : U') : E),
    (w : E)⟫_ℝ = 0
  rw [← sub_add_sub_cancel x (U'.orthogonalProjectionOnto x : E), inner_add_left,
    h1, h2, add_zero]

private lemma maurey_step_subspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {K₀ : Set E} (hK₀ : Convex.IsConvexBody K₀)
    {c₀ : E} {R₀ : ℝ} (hR₀_pos : 0 < R₀)
    (hpair₀ : IsPairOfDistanceEllipsoids hK₀.toConvexBody
      (c₀ +ᵥ closedBall (0 : E) 1) (R₀ • closedBall (0 : E) 1))
    (hnot_uniq : ¬∃! P : Set E × Set E, IsPairOfDistanceEllipsoids hK₀.toConvexBody P.1 P.2) :
    ∃ (U' : Submodule ℝ E) (_ : Nontrivial U'), Module.finrank ℝ U' < Module.finrank ℝ E ∧
      let π' := U'.orthogonalProjectionOnto.toLinearMap
      let hK' := isConvexBody_image_linearProj π' (orthProj_surj U') hK₀
      ∃ t' : U', IsPairOfDistanceEllipsoids hK'.toConvexBody
        (t' +ᵥ closedBall (0 : U') 1) (R₀ • closedBall (0 : U') 1) ∧
        ConvexBody.banachMazurDist hK'.toConvexBody (ConvexBody.closedBall (0 : U') 1 zero_le_one) =
          ConvexBody.banachMazurDist hK₀.toConvexBody
            (ConvexBody.closedBall (0 : E) 1 zero_le_one) := by
  obtain ⟨⟨E₁, F₁⟩, hpair₁, hP_ne⟩ : ∃ P : Set E × Set E,
      IsPairOfDistanceEllipsoids hK₀.toConvexBody P.1 P.2 ∧
      P ≠ (c₀ +ᵥ closedBall (0 : E) 1, R₀ • closedBall (0 : E) 1) := by
    by_contra hnone; push Not at hnone; exact hnot_uniq ⟨_, hpair₀, hnone⟩
  rw [isPairOfDistanceEllipsoids_iff] at hpair₁; dsimp only at hpair₁
  obtain ⟨hEE₁, hEF₁, hE₁K₀, hK₀F₁, vshift, hvshift⟩ := hpair₁
  obtain ⟨c₁, hc_e⟩ := exists_hasEllipsoidCenter hEE₁
  obtain ⟨T_e, rfl⟩ := hasEllipsoidCenter_iff.mp hc_e
  obtain ⟨v, α, hα, hdiag⟩ := exists_diagEllipsoid_eq_of_isEllipsoid T_e
  rw [← hdiag] at hE₁K₀ hvshift hEE₁
  have hR₀_eq : (ConvexBody.banachMazurDist hK₀.toConvexBody
      (ConvexBody.closedBall (0 : E) 1 zero_le_one)).toReal = R₀ := by
    rw [((isPairOfDistanceEllipsoids_vadd_closedBall_iff hK₀.toConvexBody c₀ 0 hR₀_pos).mp
      (by simpa [zero_vadd] using hpair₀)).2.2, ENNReal.toReal_ofReal hR₀_pos.le]
  have hcenter_0 : HasEllipsoidCenter F₁ 0 := by
    obtain ⟨x₀, _, hx₀_c⟩ := lem_ball_distance_center hK₀
    have hx₀0 : x₀ = 0 := hasEllipsoidCenter_unique (hx₀_c _ _ hpair₀)
      (hasEllipsoidCenter_iff.mpr ⟨LinearEquiv.smulOfNeZero ℝ E R₀ hR₀_pos.ne', by
        ext; simp [mem_smul_set, LinearEquiv.smulOfNeZero_apply]⟩)
    exact hx₀0 ▸ hx₀_c (c₁ +ᵥ diagEllipsoid v α) F₁
      (isPairOfDistanceEllipsoids_iff.mpr ⟨hEE₁, hEF₁, hE₁K₀, hK₀F₁, vshift, hvshift⟩)
  rw [hR₀_eq, vadd_smul_eq', vadd_vadd] at hvshift
  have hd₁_eq0 : vshift + R₀ • c₁ = 0 := hasEllipsoidCenter_unique
    (hvshift ▸ hasEllipsoidCenter_vadd_smul_diag v hα hR₀_pos _) hcenter_0
  rw [hd₁_eq0, zero_vadd] at hvshift
  let VE := equalAxesSubspace v α; let U' := VE ⊓ (Submodule.span ℝ {c₀ - c₁})ᗮ
  have hU'_ne_top : U' ≠ ⊤ := fun htop ↦ by
    obtain ⟨hVE_top, horth_top⟩ := inf_eq_top_iff.mp htop
    have hα_one (i) : α i = 1 := by_contra fun hne ↦ by
      have h0 := (mem_equalAxesSubspace_iff v α).mp
        (show v i ∈ VE from hVE_top ▸ Submodule.mem_top) i hne
      rw [real_inner_self_eq_norm_sq, v.orthonormal.1 i] at h0; norm_num at h0
    have hE₀_ball : diagEllipsoid v α = closedBall (0 : E) 1 := by
      ext x; simp only [mem_diagEllipsoid_iff, hα_one, one_pow, div_one, mem_closedBall_zero_iff,
        sum_inner_sq_eq_norm_sq v x]
      exact ⟨fun h ↦ by nlinarith [norm_nonneg x], fun h ↦ by nlinarith [norm_nonneg x]⟩
    have hc_eq : c₀ = c₁ := sub_eq_zero.mp <| inner_self_eq_zero.mp <|
      (Submodule.mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ) (u := c₀ - c₁)
        (v := c₀ - c₁)).mp (horth_top.symm ▸ Submodule.mem_top)
    apply hP_ne; ext1 <;> dsimp only <;> [rw [hc_eq, ← hdiag, hE₀_ball]; rw [hvshift, hE₀_ball]]
  have hlam : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  choose μ hμ_mem hμ_lo hμ_hi using fun i : Fin (Module.finrank ℝ E) ↦
    exists_mu_meanEllipsoid (mul_pos (div_pos hR₀_pos hR₀_pos) (hα i)) hlam
  have hmean := thm_general_mean_ellipsoid v c₀ c₁ 0 0 hα one_pos one_pos hR₀_pos hR₀_pos
    hlam hμ_mem hμ_lo hμ_hi hK₀.convex (by simpa [meanEllipsoid_zero] using hpair₀.subset_left)
    (by simpa [meanEllipsoid_one] using hE₁K₀) fun w hw ↦
      ⟨by simpa [meanEllipsoid_zero] using hpair₀.subset_right hw,
       by have := hK₀F₁ hw; rw [hvshift] at this; simpa [meanEllipsoid_one] using this⟩
  set t := (1 - (1 / 2 : ℝ)) • c₀ + (1 / 2 : ℝ) • c₁; set Elam := meanEllipsoid v α (1 / 2)
  let β : Fin (Module.finrank ℝ E) → ℝ := fun i ↦ α i ^ (1 / 2 : ℝ)
  have hElam_eq : Elam = diagEllipsoid v β := meanEllipsoid_def _ _ _
  have hα_half_pos (i) : 0 < β i := Real.rpow_pos_of_pos (hα i) _
  have hElam_isEll := hElam_eq ▸ diagEllipsoid_isEllipsoid v hα_half_pos
  have h0Elam := hElam_eq ▸ zero_mem_interior_diagEllipsoid v hα_half_pos
  have h0_sum : (∑ i, ((1 - μ i) * ⟪(0 : E), v i⟫_ℝ + μ i * ⟪0, v i⟫_ℝ) • v i) = 0 := by simp
  have hR_lam_eq : R₀ ^ (1 - (1 / 2 : ℝ)) * R₀ ^ (1 / 2 : ℝ) = R₀ := by
    rw [← Real.rpow_add hR₀_pos]; norm_num
  have hElam_in : t +ᵥ Elam ⊆ K₀ := by simpa [t, Elam] using hmean.1
  have hElam_out : K₀ ⊆ R₀ • Elam := by
    have h21 := hmean.2.1; rwa [h0_sum, zero_vadd, hR_lam_eq] at h21
  have hVE_half : equalAxesSubspace v β = VE := by
    have h1 (i) : β i ≠ 1 ↔ α i ≠ 1 := not_congr ⟨fun h ↦ by
      have hsq := congrArg (· ^ (2 : ℝ)) h; rw [← Real.rpow_mul (hα i).le] at hsq
      norm_num at hsq; exact hsq, fun h ↦ by simp [β, h]⟩
    ext x; simp only [mem_equalAxesSubspace_iff, VE, h1]
  have hopt_chain : IsAffinelyOptimal (hK₀.toConvexBody : Set E)
      (hElam_isEll.isConvexBody.toConvexBody : Set E)
      (hElam_isEll.isConvexBody.toConvexBody : Set E) t 0 1 R₀ := by
    rw [← banachMazurDist_eq_div_iff_isAffinelyOptimal hK₀.toConvexBody
        hElam_isEll.isConvexBody.toConvexBody ⟨0, h0Elam⟩ one_pos hR₀_pos
        (by simpa using hElam_in) (by simpa using hElam_out),
      dist_ball_eq_of_ellipsoid hK₀.toConvexBody hElam_isEll, div_one,
      ← ofReal_distBall_toReal hK₀, hR₀_eq]
  obtain ⟨N, M, y, a, z, b, lam, mu, hN, hM, _, hy_cp, hz_cp, hlam_pos, hmu_pos,
      hEq_op, hsum_a, hsum_b, _⟩ := thm_generaldecomp_ader hK₀
    hElam_isEll.isConvexBody hElam_isEll.isConvexBody h0Elam h0Elam hopt_chain
  have hy_in_U' (i : Fin N) : y i - t ∈ U' := by
    have h1 := (hmean.2.2 ⟨by norm_num, by norm_num⟩).1 (y i)
      ⟨by simpa [one_smul] using (hy_cp i).mem_frontier_right, (hy_cp i).mem_frontier_left⟩
    rw [show equalAxesSubspace v (fun i ↦ ((1 : ℝ) / 1) * α i) = VE by simp [VE]] at h1
    rwa [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at h1
  choose ρa hρa_pos ha_eq using fun i : Fin N ↦ normal_eq_smul_diag_equalAxes v hα_half_pos
    (by simpa [hElam_eq] using hy_cp i) (hVE_half.symm ▸ (hy_in_U' i).1)
  have hz_in_VE (j : Fin M) : z j ∈ equalAxesSubspace v β := by
    have hw' := ((hmean.2.2 ⟨by norm_num, by norm_num⟩).2 (z j) (by
      rw [h0_sum, zero_vadd, hR_lam_eq]
      exact ⟨by simpa using (hz_cp j).mem_frontier_right, (hz_cp j).mem_frontier_left⟩)).1
    rw [h0_sum, zero_vadd, show equalAxesSubspace v (fun i ↦ (R₀ / R₀) * α i) = VE by
      simp [VE, div_self hR₀_pos.ne']] at hw'; exact hVE_half ▸ hw'
  have houter_norm (j : Fin M) : ∃ ρ : ℝ, 0 < ρ ∧ b j = ρ • z j := by
    have hcp1 : IsContactPair (R₀⁻¹ • K₀) ((0 : E) +ᵥ diagEllipsoid v β) (R₀⁻¹ • z j) (b j) := by
      have hcp' := (isContactPair_smul_pos_iff (inv_pos.mpr hR₀_pos) K₀ (R₀ • Elam)
        (z j) (b j)).mpr (by simpa [zero_vadd] using hz_cp j)
      rwa [smul_smul, inv_mul_cancel₀ hR₀_pos.ne', one_smul, ← zero_vadd E Elam, hElam_eq] at hcp'
    obtain ⟨ρ, hρ, hb⟩ := normal_eq_smul_diag_equalAxes v hα_half_pos hcp1
      (by rw [sub_zero]; exact (equalAxesSubspace v β).smul_mem R₀⁻¹ (hz_in_VE j))
    exact ⟨ρ * R₀⁻¹, mul_pos hρ (inv_pos.mpr hR₀_pos), by rw [hb, sub_zero, smul_smul]⟩
  choose σb hσb_pos hb_eq using houter_norm
  let lam' : Fin N → ℝ := fun i ↦ lam i * ρa i; let mu' : Fin M → ℝ := fun j ↦ mu j * σb j
  have hmu'_pos (j : Fin M) := mul_pos (hmu_pos j) (hσb_pos j)
  have hsum_y' : ∑ i, lam' i • (y i - t) = 0 :=
    (Finset.sum_congr rfl fun i _ ↦ by dsimp [lam']; rw [ha_eq i, smul_smul]).trans hsum_a
  have hsum_z' : ∑ j, mu' j • z j = 0 :=
    (Finset.sum_congr rfl fun j _ ↦ by dsimp [mu']; rw [hb_eq j, smul_smul]).trans hsum_b
  have hEq_op' (x : E) :
      ∑ i, (lam' i * ⟪x, y i - t⟫_ℝ) • y i = ∑ j, (mu' j * ⟪x, z j⟫_ℝ) • z j := by
    simpa [lam', mu', ha_eq, hb_eq, real_inner_smul_right, mul_assoc] using hEq_op x
  have hz_in_U' (j : Fin M) : z j ∈ U' := by
    rw [← U'.orthogonal_orthogonal]; intro x hx
    have hx_y (i : Fin N) : ⟪x, y i - t⟫_ℝ = 0 := (real_inner_comm _ _).trans (hx _ (hy_in_U' i))
    have h1 := congrArg (⟪x, ·⟫_ℝ) (hEq_op' x)
    simp only [inner_sum, real_inner_smul_right, hx_y, mul_zero, zero_smul, inner_zero_right,
      Finset.sum_const_zero, mul_assoc, ← sq] at h1
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
      mul_nonneg (hmu'_pos j').le (sq_nonneg _)).mp h1.symm j (Finset.mem_univ j))).resolve_left
      (hmu'_pos j).ne')
  have hz0_ne : z ⟨0, hM⟩ ≠ 0 := fun hz0 ↦ by
    have hz_fr := (hz_cp ⟨0, hM⟩).mem_frontier_right; rw [zero_vadd, hz0] at hz_fr
    exact hz_fr.2 (by rw [interior_smul₀ hR₀_pos.ne']; exact ⟨0, h0Elam, smul_zero R₀⟩)
  have hU'_nontriv : Nontrivial U' :=
    ⟨⟨⟨z ⟨0, hM⟩, hz_in_U' ⟨0, hM⟩⟩, 0, fun h ↦ hz0_ne (congrArg Subtype.val h)⟩⟩
  let π' := U'.orthogonalProjectionOnto.toLinearMap
  let hK'_body := isConvexBody_image_linearProj π' (orthProj_surj U') hK₀
  obtain ⟨hπ'_in, hπ'_out, hdist_u'⟩ := maurey_proj_ball_dist_eq U' hα_half_pos hK₀ hR₀_pos
    (hR₀_eq ▸ one_le_distBall_toReal hK₀) (hVE_half.symm ▸ inf_le_left)
    (hElam_eq ▸ hElam_in) (hElam_eq ▸ hElam_out) hN hM
    (fun i ↦ mul_pos (hlam_pos i) (hρa_pos i)) hmu'_pos
    (fun i ↦ by simpa [ha_eq i, smul_smul, (hρa_pos i).ne', one_smul, hElam_eq] using
      (hy_cp i).smul_right (inv_pos.mpr (hρa_pos i)))
    (fun j ↦ by simpa [hb_eq j, smul_smul, (hσb_pos j).ne', one_smul, hElam_eq] using
      (hz_cp j).smul_right (inv_pos.mpr (hσb_pos j)))
    hy_in_U' hz_in_U' hEq_op' hsum_y' hsum_z'
  refine ⟨U', hU'_nontriv, Submodule.finrank_lt hU'_ne_top, π' t, ?_,
    by rw [← ofReal_distBall_toReal hK'_body, hdist_u', ← hR₀_eq, ofReal_distBall_toReal hK₀]⟩
  rw [← zero_vadd U' (R₀ • closedBall (0 : U') 1)]
  exact (isPairOfDistanceEllipsoids_vadd_closedBall_iff hK'_body.toConvexBody
    (π' t) 0 hR₀_pos).mpr ⟨by simpa [one_smul, π'] using hπ'_in,
      by simpa [π'] using hπ'_out, by rw [← ofReal_distBall_toReal hK'_body, hdist_u']⟩

private lemma maurey_orthogonal_aux : ∀ n : ℕ, 0 < n →
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = n → ∀ {K : Set E} (hK : Convex.IsConvexBody K) (c : E) {R : ℝ},
        0 < R → IsPairOfDistanceEllipsoids hK.toConvexBody
          (c +ᵥ closedBall (0 : E) 1) (R • closedBall (0 : E) 1) →
        ∃ (U : Submodule ℝ E) (_ : Nontrivial U),
          let π := U.orthogonalProjectionOnto.toLinearMap
          let hπK := isConvexBody_image_linearProj π (orthProj_surj U) hK
          ConvexBody.banachMazurDist hπK.toConvexBody
            (ConvexBody.closedBall (0 : U) 1 zero_le_one) =
            ConvexBody.banachMazurDist hK.toConvexBody
              (ConvexBody.closedBall (0 : E) 1 zero_le_one) ∧
          ∃! P : Set U × Set U, IsPairOfDistanceEllipsoids hπK.toConvexBody P.1 P.2 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ind =>
    intro hn_pos E _ _ _ hfin K hK c R hR hpair
    have hE_nontriv : Nontrivial E := Module.nontrivial_of_finrank_pos (hfin ▸ hn_pos)
    by_cases huniq : ∃! P : Set E × Set E, IsPairOfDistanceEllipsoids hK.toConvexBody P.1 P.2
    · let iso := LinearEquiv.ofTop (⊤ : Submodule ℝ E) rfl
      let π := (⊤ : Submodule ℝ E).orthogonalProjectionOnto.toLinearMap
      let hπK := isConvexBody_image_linearProj π (orthProj_surj ⊤) hK
      have himg : (hK.toConvexBody : Set E) =
          (iso : (⊤ : Submodule ℝ E) → E) '' (hπK.toConvexBody : Set (⊤ : Submodule ℝ E)) := by
        have hpt (x : E) : iso (π x) = x := congrArg Subtype.val
          ((⊤ : Submodule ℝ E).orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, trivial⟩)
        ext x; simp only [Convex.IsConvexBody.coe_toConvexBody, mem_image]
        exact ⟨fun hx ↦ ⟨π x, ⟨x, hx, rfl⟩, hpt x⟩,
          fun ⟨_, ⟨y, hy, rfl⟩, hux⟩ ↦ by rwa [← hux, hpt y]⟩
      have hc := congr_dist_unique_pair iso himg
      exact ⟨⊤, iso.symm.injective.nontrivial, hc.1.symm, hc.2.mp huniq⟩
    obtain ⟨U', _, hU'_fin_lt, t', hpair_u', hdist_u'⟩ := maurey_step_subspace hK hR hpair huniq
    let π' := U'.orthogonalProjectionOnto.toLinearMap
    let hK'_body := isConvexBody_image_linearProj π' (orthProj_surj U') hK
    obtain ⟨U'', _, hdist_u'', huniq_u''⟩ := ind (Module.finrank ℝ U') (hfin ▸ hU'_fin_lt)
      Module.finrank_pos (E := U') rfl hK'_body t' hR hpair_u'
    let U := U''.map U'.subtype
    let e_lift := Submodule.equivMapOfInjective U'.subtype U'.injective_subtype U''
    let π'' := U''.orthogonalProjectionOnto.toLinearMap
    let π := U.orthogonalProjectionOnto.toLinearMap
    let hπK := isConvexBody_image_linearProj π (orthProj_surj U) hK
    let hπ''K' := isConvexBody_image_linearProj π'' (orthProj_surj U'') hK'_body
    have hcoe_img : (hπK.toConvexBody : Set U) =
        (e_lift : U'' → U) '' (hπ''K'.toConvexBody : Set U'') := by
      change (π : E → U) '' K = (e_lift : U'' → U) '' (π'' '' (π' '' K))
      dsimp only [π]; rw [orthProj_comp_lift_eq U' U'']
      change ((e_lift : U'' → U) ∘ (π'' ∘ π')) '' K = _; rw [Set.image_comp, Set.image_comp]
    have hc := congr_dist_unique_pair e_lift hcoe_img
    exact ⟨U, e_lift.injective.nontrivial, hc.1.trans (hdist_u''.trans hdist_u'),
      hc.2.mpr huniq_u''⟩

/-- **Theorem 6.3 (orthogonal-projection form, `thm:maurey`)**: if `K ⊆ E` has a pair of
Euclidean balls `(c +ᵥ r • closedBall 0 1, d +ᵥ R • closedBall 0 1)` as distance ellipsoids, then
there exists a nontrivial linear subspace `U ≤ E` such that the orthogonal projection
`π := U.orthogonalProjectionOnto` preserves `banachMazurDist` to the Euclidean unit ball and
`π '' K` has a unique pair of distance ellipsoids. -/
theorem thm_maurey_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {K : Set E} (hK : Convex.IsConvexBody K) (c d : E) {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R)
    (hpair : IsPairOfDistanceEllipsoids hK.toConvexBody
      (c +ᵥ (r • closedBall (0 : E) 1)) (d +ᵥ (R • closedBall (0 : E) 1))) :
    ∃ (U : Submodule ℝ E) (_ : Nontrivial U),
      let π : E →ₗ[ℝ] U := U.orthogonalProjectionOnto.toLinearMap
      let hπK : Convex.IsConvexBody (π '' K) :=
        isConvexBody_image_linearProj π
          (fun u ↦ ⟨(u : E), U.orthogonalProjectionOnto_mem_subspace_eq_self u⟩) hK
      ConvexBody.banachMazurDist hπK.toConvexBody (ConvexBody.closedBall (0 : U) 1 zero_le_one) =
        ConvexBody.banachMazurDist hK.toConvexBody (ConvexBody.closedBall (0 : E) 1 zero_le_one) ∧
      ∃! P : Set U × Set U, IsPairOfDistanceEllipsoids hπK.toConvexBody P.1 P.2 := by
  let K₀ : Set E := r⁻¹ • ((-d) +ᵥ K)
  have hK₀ : Convex.IsConvexBody K₀ := (hK.vadd (-d)).smul (inv_pos.mpr hr).ne'
  let c₀ := r⁻¹ • (c - d); let R₀ := R / r; have hR₀_pos := div_pos hR hr
  let eK := vaddSmulEquiv E (-d) (inv_pos.mpr hr).ne'
  have hK₀_eq : (hK₀.toConvexBody : Set E) = (eK : E → E) '' (hK.toConvexBody : Set E) :=
    (vaddSmulEquiv_image (-d) (inv_pos.mpr hr).ne' K).symm
  have hpair₀ : IsPairOfDistanceEllipsoids hK₀.toConvexBody
      (c₀ +ᵥ closedBall (0 : E) 1) (R₀ • closedBall (0 : E) 1) := by
    have h1 := (isPairOfDistanceEllipsoids_image_affineEquiv_iff eK hK₀_eq
      (c +ᵥ (r • closedBall (0 : E) 1)) (d +ᵥ (R • closedBall (0 : E) 1))).mpr hpair
    rwa [vaddSmulEquiv_image, vadd_vadd, vadd_smul_eq', smul_smul, inv_mul_cancel₀ hr.ne',
      one_smul, show r⁻¹ • (-d + c) = c₀ by simp [c₀, sub_eq_add_neg, add_comm],
      vaddSmulEquiv_image, vadd_vadd, neg_add_cancel, zero_vadd, smul_smul,
      show r⁻¹ * R = R₀ by simp [R₀, div_eq_inv_mul]] at h1
  obtain ⟨U, hU, hdist_u, huniq_u⟩ :=
    maurey_orthogonal_aux (Module.finrank ℝ E) Module.finrank_pos rfl hK₀ c₀ hR₀_pos hpair₀
  refine ⟨U, hU, ?_⟩
  let π := U.orthogonalProjectionOnto.toLinearMap
  let hπK := isConvexBody_image_linearProj π (orthProj_surj U) hK
  let hπK₀ := isConvexBody_image_linearProj π (orthProj_surj U) hK₀
  let eU := vaddSmulEquiv U (-π d) (inv_pos.mpr hr).ne'
  have hπK₀_eq : (hπK₀.toConvexBody : Set U) = (eU : U → U) '' (hπK.toConvexBody : Set U) := by
    rw [vaddSmulEquiv_image]; change π '' (r⁻¹ • ((-d) +ᵥ K)) = r⁻¹ • ((-π d) +ᵥ (π '' K))
    have h1 := linearMap_vadd_smul π (-d) 1 K
    have h2 := linearMap_vadd_smul π 0 r⁻¹ ((-d) +ᵥ K)
    simp only [one_smul, map_zero, zero_vadd, map_neg] at h1 h2; rw [h2, h1]
  refine ⟨by rw [← banachMazurDist_congr_affineEquiv_left eU hπK₀_eq, hdist_u,
      banachMazurDist_congr_affineEquiv_left eK hK₀_eq],
    (existsUnique_pair_congr eU.toEquiv fun P ↦
      (isPairOfDistanceEllipsoids_image_affineEquiv_iff eU hπK₀_eq P.1 P.2).symm).mp huniq_u⟩

/-- **Theorem 6.3 (Non-Symmetric Maurey Ellipsoid Theorem, `thm:maurey`)**: for any convex body
`K ⊆ E`, there exist a nontrivial linear subspace `U ≤ E` and a linear projection `π : E →ₗ[ℝ] U`
(i.e. `∀ u : U, π u = u`) such that `d_BM(π '' K, B(U)) = d_BM(K, B(E))` and `π '' K` has a
unique pair of distance ellipsoids; moreover, if `K` has a pair of Euclidean balls as distance
ellipsoids, `π` is the orthogonal projection onto `U`. -/
theorem thm_maurey {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {K : Set E} (hK : Convex.IsConvexBody K) :
    ∃ (U : Submodule ℝ E) (_ : Nontrivial U) (π : E →ₗ[ℝ] U)
      (hproj : ∀ u : U, π (u : E) = u),
      (∀ c d : E, ∀ r R : ℝ, 0 < r → 0 < R →
        IsPairOfDistanceEllipsoids hK.toConvexBody
          (c +ᵥ (r • closedBall (0 : E) 1)) (d +ᵥ (R • closedBall (0 : E) 1)) →
        π = U.orthogonalProjectionOnto.toLinearMap) ∧
      ConvexBody.banachMazurDist
        (isConvexBody_image_linearProj π (fun u ↦ ⟨(u : E), hproj u⟩) hK).toConvexBody
        (ConvexBody.closedBall (0 : U) 1 zero_le_one) =
        ConvexBody.banachMazurDist hK.toConvexBody
          (ConvexBody.closedBall (0 : E) 1 zero_le_one) ∧
      ∃! P : Set U × Set U, IsPairOfDistanceEllipsoids
        (isConvexBody_image_linearProj π
          (fun u ↦ ⟨(u : E), hproj u⟩) hK).toConvexBody P.1 P.2 := by
  classical
  by_cases hball : ∃ (c d : E) (r R : ℝ), 0 < r ∧ 0 < R ∧
      IsPairOfDistanceEllipsoids hK.toConvexBody
        (c +ᵥ (r • closedBall (0 : E) 1)) (d +ᵥ (R • closedBall (0 : E) 1))
  · obtain ⟨c, d, r, R, hr, hR, hpair⟩ := hball
    obtain ⟨U, hU, hdist, huniq⟩ := thm_maurey_orthogonal hK c d hr hR hpair
    exact ⟨U, hU, U.orthogonalProjectionOnto.toLinearMap,
      fun u ↦ U.orthogonalProjectionOnto_mem_subspace_eq_self u,
      fun _ _ _ _ _ _ _ ↦ rfl, hdist, huniq⟩
  · obtain ⟨E₁, F₁, hpair⟩ :=
      exists_isPairOfDistanceEllipsoids hK.toConvexBody hK.nonempty_interior
    obtain ⟨hEE₁, _, _, _, vshift, hvshift⟩ := isPairOfDistanceEllipsoids_iff.mp hpair
    obtain ⟨S, c₁, hE₁_eq⟩ := Convex.isEllipsoid_iff_exists_linearEquiv_add.mp hEE₁
    have hE₁_vadd : E₁ = c₁ +ᵥ ((S : E → E) '' closedBall (0 : E) 1) := by
      rw [hE₁_eq]; ext y; simp [mem_vadd_set, mem_image, add_comm]
    let K' : Set E := (S.symm : E → E) '' K; have hK' := isConvexBody_image_linearEquiv S.symm hK
    let R := (ConvexBody.banachMazurDist hK.toConvexBody
      (ConvexBody.closedBall (0 : E) 1 zero_le_one)).toReal
    have hR_pos : 0 < R := lt_of_lt_of_le one_pos (one_le_distBall_toReal hK)
    have himg_ball (u : E) (s : ℝ) : (S.symm : E → E) ''
        (u +ᵥ (s • ((S : E → E) '' closedBall (0 : E) 1))) =
        S.symm u +ᵥ (s • closedBall (0 : E) 1) := by
      have h1 := linearMap_vadd_smul S.symm.toLinearMap u s ((S : E → E) '' closedBall (0 : E) 1)
      simp only [LinearEquiv.coe_coe] at h1; rw [h1, ← Set.image_comp]; congr 2; ext y; simp
    have hpair' : IsPairOfDistanceEllipsoids hK'.toConvexBody
        (S.symm c₁ +ᵥ ((1 : ℝ) • closedBall (0 : E) 1))
        (S.symm (vshift + R • c₁) +ᵥ (R • closedBall (0 : E) 1)) := by
      have h1 := (isPair_congr_equiv S.symm (K := hK.toConvexBody) (K' := hK'.toConvexBody)
        rfl E₁ F₁).mpr hpair
      rwa [show (S.symm : E → E) '' E₁ = S.symm c₁ +ᵥ ((1 : ℝ) • closedBall (0 : E) 1) by
          rw [hE₁_vadd, ← one_smul ℝ ((S : E → E) '' closedBall (0 : E) 1), himg_ball],
        show (S.symm : E → E) '' F₁ = S.symm (vshift + R • c₁) +ᵥ (R • closedBall (0 : E) 1) by
          rw [hvshift, hE₁_vadd, vadd_smul_eq', vadd_vadd, himg_ball]] at h1
    obtain ⟨U₀, _, hdist₀, huniq₀⟩ :=
      thm_maurey_orthogonal hK' (S.symm c₁) (S.symm (vshift + R • c₁)) one_pos hR_pos hpair'
    let π₀ := U₀.orthogonalProjectionOnto.toLinearMap
    let hπ₀K' := isConvexBody_image_linearProj π₀ (orthProj_surj U₀) hK'
    let U : Submodule ℝ E := U₀.map (S : E →ₗ[ℝ] E); let e_U := S.submoduleMap U₀
    let π : E →ₗ[ℝ] U := (e_U : U₀ →ₗ[ℝ] U) ∘ₗ π₀ ∘ₗ (S.symm : E →ₗ[ℝ] E)
    have hproj (u : U) : π (u : E) = u := by
      obtain ⟨w, hw, hwu⟩ := Submodule.mem_map.mp u.2; change e_U (π₀ (S.symm (u : E))) = u
      rw [show S.symm (u : E) = w by rw [← hwu]; exact S.symm_apply_apply w,
        show π₀ w = ⟨w, hw⟩ from U₀.orthogonalProjectionOnto_mem_subspace_eq_self ⟨w, hw⟩]
      exact Subtype.ext hwu
    let hπK := isConvexBody_image_linearProj π (fun u ↦ ⟨(u : E), hproj u⟩) hK
    have hcoe_img :
        (hπK.toConvexBody : Set U) = (e_U : U₀ → U) '' (hπ₀K'.toConvexBody : Set U₀) := by
      change ((e_U : U₀ → U) ∘ (π₀ ∘ (S.symm : E → E))) '' K =
        (e_U : U₀ → U) '' (π₀ '' ((S.symm : E → E) '' K))
      rw [Set.image_comp, Set.image_comp]
    have hc := congr_dist_unique_pair e_U hcoe_img
    exact ⟨U, e_U.injective.nontrivial, π, hproj,
      fun c d r R hr hR hpair_b ↦ False.elim (hball ⟨c, d, r, R, hr, hR, hpair_b⟩),
      hc.1.trans (hdist₀.trans (dist_ball_congr_equiv S.symm
        (K := hK.toConvexBody) (K' := hK'.toConvexBody) rfl)), hc.2.mpr huniq₀⟩

end MaureyTheorem

/-! ### Section 6, Corollary 2 -/

section Corollary2

/-- **Section 6, Corollary 2 (first assertion, `ℝ≥0∞` form)**: if
`d_BM(K, closedBall 0 1) > finrank ℝ E - 1`, then the pair of distance ellipsoids for `K` is
unique. -/
theorem cor_unique_distance_ellipsoids_of_gt_finrank_sub_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {K : Set E} (hK : Convex.IsConvexBody K)
    (hgt : ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞) <
      ConvexBody.banachMazurDist hK.toConvexBody (ConvexBody.closedBall (0 : E) 1 zero_le_one)) :
    ∃! P : Set E × Set E, IsPairOfDistanceEllipsoids hK.toConvexBody P.1 P.2 := by
  obtain ⟨U, _, π, hproj, _, hdist, huniq⟩ := thm_maurey hK
  let hπK := isConvexBody_image_linearProj π (fun u ↦ ⟨(u : E), hproj u⟩) hK
  have hlt_nat : Module.finrank ℝ E - 1 < Module.finrank ℝ U := by
    exact_mod_cast hgt.trans_le (hdist.symm.trans_le (cor_dist_le_finrank hπK))
  have hU_top : U = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le U) (by omega))
  let eTop := LinearEquiv.ofTop U hU_top
  have hπ_eq : π = (eTop.symm : E →ₗ[ℝ] U) := by
    ext x; exact (congrArg Subtype.val (hproj ⟨x, hU_top ▸ Submodule.mem_top⟩)).trans
      (eTop.apply_symm_apply x).symm
  have himg : (hK.toConvexBody : Set E) = (eTop : U → E) '' (hπK.toConvexBody : Set U) := by
    rw [Convex.IsConvexBody.coe_toConvexBody, Convex.IsConvexBody.coe_toConvexBody,
      hπ_eq, ← Set.image_comp]; ext x; simp
  exact (congr_dist_unique_pair eTop himg).2.mpr huniq

/-- **Section 6, Corollary 2 (first assertion, `.toReal` form)**: if
`(finrank ℝ E : ℝ) - 1 < (d_BM(K, closedBall 0 1)).toReal`, then the pair of distance ellipsoids
for `K` is unique. -/
theorem cor_unique_distance_ellipsoids_of_gt_finrank_sub_one_toReal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {K : Set E} (hK : Convex.IsConvexBody K)
    (hgt : (Module.finrank ℝ E : ℝ) - 1 <
      (ConvexBody.banachMazurDist hK.toConvexBody
        (ConvexBody.closedBall (0 : E) 1 zero_le_one)).toReal) :
    ∃! P : Set E × Set E, IsPairOfDistanceEllipsoids hK.toConvexBody P.1 P.2 := by
  refine cor_unique_distance_ellipsoids_of_gt_finrank_sub_one hK ?_
  rw [← ofReal_distBall_toReal hK, ← ENNReal.ofReal_natCast (Module.finrank ℝ E - 1),
    Nat.cast_sub Module.finrank_pos, Nat.cast_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [one_le_distBall_toReal hK])).mpr hgt

/-- **Section 6, Corollary 2 (second assertion)**: in dimension `2` (`Module.finrank ℝ E = 2`),
every convex body `K ⊆ E` has a unique pair of distance ellipsoids (unconditionally covering both
`d_BM(K, B²) > 1` and the ellipsoid case `d_BM(K, B²) = 1`). -/
theorem cor_unique_distance_ellipsoids_of_finrank_eq_two
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hfin : Module.finrank ℝ E = 2)
    {K : Set E} (hK : Convex.IsConvexBody K) :
    ∃! P : Set E × Set E, IsPairOfDistanceEllipsoids hK.toConvexBody P.1 P.2 := by
  have hNontriv : Nontrivial E := Module.nontrivial_of_finrank_pos (hfin ▸ zero_lt_two)
  rcases (one_le_distBall_toReal hK).eq_or_lt with hd1 | hd_gt
  · exact unique_pair_of_dist_eq_one hK hd1.symm
  · exact cor_unique_distance_ellipsoids_of_gt_finrank_sub_one_toReal hK
      (by rw [hfin]; norm_num; exact hd_gt)

/-- Witness in dimension `2` (`EuclideanSpace ℝ (Fin 2)`) for the Section 6 Corollary 2 proof-step
gap (`arXiv:2602.14847v1`, lines 2294 and 2301–2305): the planar Euclidean unit ball
`K = closedBall 0 1` satisfies `d_BM(K, closedBall 0 1) = 1 = finrank ℝ E - 1` (so the strict
inequality `d_BM(K, B²) > 2 - 1` does not hold), yet `(closedBall 0 1, closedBall 0 1)` is its
unique pair of distance ellipsoids. -/
theorem planar_unitBall_dist_eq_one_unique_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let K : Set E := closedBall (0 : E) 1
    let hK : Convex.IsConvexBody K := Convex.isConvexBody_closedBall (0 : E) one_pos
    Module.finrank ℝ E = 2 ∧
      ConvexBody.banachMazurDist hK.toConvexBody (ConvexBody.closedBall (0 : E) 1 zero_le_one) =
        1 ∧
      ¬ (((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞) <
          ConvexBody.banachMazurDist hK.toConvexBody
            (ConvexBody.closedBall (0 : E) 1 zero_le_one)) ∧
      (∃! P : Set E × Set E, IsPairOfDistanceEllipsoids hK.toConvexBody P.1 P.2) ∧
      IsPairOfDistanceEllipsoids hK.toConvexBody K K := by
  intro E K hK
  have hfin : Module.finrank ℝ E = 2 := by simp [E]
  have hB_eq : hK.toConvexBody = ConvexBody.closedBall (0 : E) 1 zero_le_one := by
    apply SetLike.coe_injective
    rw [Convex.IsConvexBody.coe_toConvexBody, ConvexBody.coe_closedBall]
  have hdist : ConvexBody.banachMazurDist hK.toConvexBody
      (ConvexBody.closedBall (0 : E) 1 zero_le_one) = 1 := by
    rw [hB_eq]; exact ConvexBody.banachMazurDist_self _
  have hpair : IsPairOfDistanceEllipsoids hK.toConvexBody K K := by
    rw [isPairOfDistanceEllipsoids_iff]
    refine ⟨Convex.isEllipsoid_closedBall_one, Convex.isEllipsoid_closedBall_one,
      Subset.rfl, Subset.rfl, 0, ?_⟩
    rw [hdist, ENNReal.toReal_one, one_smul, zero_vadd]
  refine ⟨hfin, hdist, ?_, cor_unique_distance_ellipsoids_of_finrank_eq_two hfin hK, hpair⟩
  rw [hfin, hdist]; simp

end Corollary2

end Papers.arxiv_2602_14847
