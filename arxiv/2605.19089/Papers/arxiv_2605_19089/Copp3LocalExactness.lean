module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunan Wang, Jizhou Yan, Chuxiong Hu, Zeyang
   Li, "Reachability-Augmented Dual Dynamic Programming for Optimal Path Parameterization",
   arXiv:2605.19089v2 (2026-10-30), https://arxiv.org/abs/2605.19089v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19089.Copp3AndExamples
public import Papers.arxiv_2605_19089.GoppConvergence

import Mathlib.Analysis.Convex.Combination

/-!
# COPP3 Ear-Clipping, Vertex Traversal, and Local Exactness Preservation

Formalizes Sections 5.2.2–5.2.3 (`sub2sec:backward_set_copp3_clip`, `sub2sec:OPP3_feasible_KKT`,
Fig. 6, `\widehat{\mathcal{B}}_{\text{e}k}`, `eq:requirement_GOPP_feasible`, and
`eq:KKT_approximate_reachable_set_condition` for `thm:general_KKT`) of `arXiv:2605.19089v2`
(`2026-10-30`) under standard Lean axioms:

1. **Ear-clipping geometric reduction**: `convexPolygon_diff_dropVertex_subset_triangle`,
   hyperplane ball-disjointness (`disjoint_convexHull_triple_ball_of_sep`), and constructive
   multi-step ear-clipping preservation `earClipping_preserves_local_exactness` (directly invoking
   the geometric step decomposition without assumed inclusion callbacks) plus its linear COPP3
   specialization `copp3_earClipping_polytope_local_exactness`.
2. **Projection-based local exactness merge**: one-step backward feasibility inclusion
   (`mem_copp3OneStepExactSet_of_feasible_step`, `copp3_merge_reference_point_subset`),
   constructive 1D three-ray interior update `threeRaySample`
   (`ball_subset_convexHull_threeRaySample`, `copp3_interior_ray_merge_local_exactness`,
   `copp3_projection_interior_merge_local_exactness`), constructive polytopal ray-scale local
   exactness `copp3_polytope_ray_merge_local_exactness` (covering boundary points of polytopic
   `\widehat{\mathcal{B}}_{\text{e}k}`), and a closed-disk counterexample
   `not_local_exactness_closedBall_polytope` explaining why finite polytopic approximation cannot
   enforce `eq:KKT_approximate_reachable_set_condition` on curved boundaries.
3. **Stage-wise bridge to `withExtraStateCon`, `HasLocalReachableExactness`, and KKT convergence**:
   affine halfspace extraction `exists_affineHalfspaces_of_nonempty_copp3Polytope`, backward
   reachable-set equality `backwardReachableSet_withExtraStateCon_eq_of_subset_oneStepExactSet`,
   one-step exactness bridges `copp3OneStepExactSet_withExtraStateCon_eq` and
   `copp3_oneStepExact_withExtraStateCon_local_exactness`, interior/one-step bridges to
   `withExtraStateCon_feasibleSetJoint_inter_ball_eq[_of_oneStep]`, and refined-Slater KKT
   convergence `copp3_gopp_conservative_sequence_local_exactness` /
   `copp3_gopp_conservative_interior_local_exactness` (`HasRefinedConvexifiedSlaterAt`), plus a
   concrete pentagon-to-square ear-clipping witness.
4. **Searching-based 1D/2D LP vertex traversal (Fig. 6(b)–(c))**: 1D edge LP segment containment
   (`copp3_searchAlongLine_segment_subset`), existence of a 2D plane LP maximizer
   (`copp3_searchAlongPlane_exists_maximizer`), ray exactness and extreme-vertex property
   (`copp3_searchAlongPlane_ray_and_extreme`), and 1D/2D edge-face equivalence
   (`copp3_searchAlongLine_eq_searchAlongPlane_of_edge`).

## Main declarations

- `Papers.arxiv_2605_19089.convexPolygon_diff_dropVertex_subset_triangle`,
  `Papers.arxiv_2605_19089.disjoint_convexHull_triple_ball_of_sep`,
  `Papers.arxiv_2605_19089.earClipping_preserves_local_exactness`,
  `Papers.arxiv_2605_19089.copp3_earClipping_polytope_local_exactness`
- `Papers.arxiv_2605_19089.mem_copp3OneStepExactSet_of_feasible_step`,
  `Papers.arxiv_2605_19089.copp3_merge_reference_point_subset`,
  `Papers.arxiv_2605_19089.threeRaySample`,
  `Papers.arxiv_2605_19089.copp3_interior_ray_merge_local_exactness`,
  `Papers.arxiv_2605_19089.copp3_projection_interior_merge_local_exactness`,
  `Papers.arxiv_2605_19089.copp3_polytope_ray_merge_local_exactness`,
  `Papers.arxiv_2605_19089.not_local_exactness_closedBall_polytope`
- `Papers.arxiv_2605_19089.exists_affineHalfspaces_of_nonempty_copp3Polytope`,
  `Papers.arxiv_2605_19089.backwardReachableSet_withExtraStateCon_eq_of_subset_oneStepExactSet`,
  `Papers.arxiv_2605_19089.copp3OneStepExactSet_withExtraStateCon_eq`,
  `Papers.arxiv_2605_19089.copp3_oneStepExact_withExtraStateCon_local_exactness`,
  `Papers.arxiv_2605_19089.copp3_oneStep_withExtraStateCon_local_exactness`,
  `Papers.arxiv_2605_19089.copp3_interior_withExtraStateCon_local_exactness`,
  `Papers.arxiv_2605_19089.copp3_gopp_conservative_sequence_local_exactness`,
  `Papers.arxiv_2605_19089.copp3_gopp_conservative_interior_local_exactness`
- `Papers.arxiv_2605_19089.copp3_searchAlongLine_segment_subset`,
  `Papers.arxiv_2605_19089.copp3_searchAlongPlane_exists_maximizer`,
  `Papers.arxiv_2605_19089.copp3_searchAlongPlane_ray_and_extreme`,
  `Papers.arxiv_2605_19089.copp3_searchAlongLine_eq_searchAlongPlane_of_edge`

## Source correspondence

`document.tex` (`arXiv:2605.19089v2`, `2026-10-30`):
- Section 5.2.2 (`\label{sub2sec:backward_set_copp3_clip}`, `document.tex:780-793`, Fig. 6):
  searching-based computation of `\widehat{\mathcal{B}}_{\text{e}k}` via 1D/2D LP vertex
  traversal along right tangent edges/planes and ear-clipping vertex reduction
- Section 5.2.3 (`\label{sub2sec:OPP3_feasible_KKT}`, `document.tex:794-801`): feasibility
  (`\eqref{eq:requirement_GOPP_feasible}`) and local exactness
  (`\eqref{eq:KKT_approximate_reachable_set_condition}`) guarantees for `thm:general_KKT` across
  projection-based merging and searching-based ear-clipping

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Finset Metric
open scoped Topology InnerProductSpace Affine BigOperators

namespace Papers.arxiv_2605_19089

/-! ### 1. Section 5.2.2–5.2.3: Ear-Clipping & Ball-Disjointness Local Exactness -/

section EarClipping

private lemma mem_convexHull_triple_of_cone' {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {v₁ v₂ vHat z : E} (l : E →L[ℝ] ℝ) {c : ℝ}
    (hl1 : l v₁ = c) (hl2 : l v₂ = c) (hlHat : c < l vHat) (hlz : c ≤ l z)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hcone : z - vHat = α • (v₁ - vHat) + β • (v₂ - vHat)) :
    z ∈ convexHull ℝ ({v₁, v₂, vHat} : Set E) := by
  have hden : 0 < l vHat - c := sub_pos.2 hlHat
  have hl_diff : l z - l vHat = -(α + β) * (l vHat - c) := by
    have hz1 := congrArg l hcone
    rw [map_sub, map_add, map_smul, map_smul, map_sub, map_sub, hl1, hl2, smul_eq_mul,
      smul_eq_mul] at hz1
    linarith
  have hsum_le : α + β ≤ 1 := (mul_le_mul_iff_left₀ hden).1 (by linarith)
  have hγ : 0 ≤ 1 - (α + β) := sub_nonneg.2 hsum_le
  have hz_eq : z = α • v₁ + β • v₂ + (1 - (α + β)) • vHat := by
    rw [eq_add_of_sub_eq' hcone]; module
  have hcomb : α • v₁ + β • v₂ + (1 - (α + β)) • vHat ∈
      convexHull ℝ ({v₁, v₂, vHat} : Set E) := by
    rw [add_assoc]
    by_cases h1 : β + (1 - (α + β)) = 0
    · have hβ0 : β = 0 := by linarith
      have hα1 : α = 1 := by linarith
      simp only [hβ0, hα1, sub_self, zero_smul, add_zero, one_smul]
      exact subset_convexHull ℝ _ (by simp)
    · have h1α : 0 < 1 - α := lt_of_le_of_ne (by linarith) (fun h ↦ h1 (by linarith))
      let p : E := (β / (1 - α)) • v₂ + ((1 - (α + β)) / (1 - α)) • vHat
      have hp_mem : p ∈ convexHull ℝ ({v₁, v₂, vHat} : Set E) := (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
        (div_nonneg hβ h1α.le) (div_nonneg hγ h1α.le) (by field_simp [h1α.ne']; ring)
      rw [show β • v₂ + (1 - (α + β)) • vHat = (1 - α) • p by
        simp only [p, smul_add, smul_smul, mul_div_cancel₀ _ h1α.ne']]
      exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp)) hp_mem hα h1α.le (by ring)
  simpa only [← hz_eq] using hcomb

/-- **Ear-clipping geometric decomposition (`sub2sec:backward_set_copp3_clip`,
`document.tex:786`)**: given a convex polygon `convexHull ℝ (V : Set E)` with vertex `w ∈ V` and
adjacent vertices `vPrev, vNext ∈ V \ {w}`, if a functional `l : E →L[ℝ] ℝ` separates `w`
(`c < l w`) from `V \ {w}` (`l vPrev = c = l vNext`) and `V \ {w}` lies in the convex cone from
`w` spanned by `vPrev - w` and `vNext - w`, then every point of `convexHull ℝ V` lies either in
`convexHull ℝ (V \ {w})` or in the clipped ear triangle `convexHull ℝ {vPrev, w, vNext}`. -/
theorem convexPolygon_diff_dropVertex_subset_triangle {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {V : Finset E} {w vPrev vNext : E} [DecidableEq E]
    (hw : w ∈ V) (hvPrev : vPrev ∈ V.erase w) (hvNext : vNext ∈ V.erase w)
    (l : E →L[ℝ] ℝ) {c : ℝ}
    (hl_prev : l vPrev = c) (hl_next : l vNext = c) (hl_w : c < l w)
    (hcone : ∀ u ∈ V.erase w, ∃ a ≥ (0 : ℝ), ∃ b ≥ (0 : ℝ),
      u - w = a • (vPrev - w) + b • (vNext - w)) :
    convexHull ℝ (V : Set E) ⊆
      convexHull ℝ ((V.erase w : Finset E) : Set E) ∪
        convexHull ℝ ({vPrev, w, vNext} : Set E) := by
  intro z hz
  rcases Finset.mem_convexHull'.1 hz with ⟨g, hg_nn, hg_sum, rfl⟩
  let S := V.erase w
  have hw_not_S : w ∉ S := Finset.notMem_erase w V
  have hsum_split : ∑ v ∈ V, g v = g w + ∑ v ∈ S, g v := by
    rw [← Finset.insert_erase hw, Finset.sum_insert hw_not_S]
  have hvec_split : ∑ v ∈ V, g v • v = g w • w + ∑ v ∈ S, g v • v := by
    rw [← Finset.insert_erase hw, Finset.sum_insert hw_not_S]
  let t := g w
  have ht0 : 0 ≤ t := hg_nn w hw
  have hs_sum : ∑ v ∈ S, g v = 1 - t := by linarith
  by_cases ht_zero : t = 0
  · left
    rw [hvec_split, show g w = t from rfl, ht_zero, zero_smul, zero_add]
    exact Finset.mem_convexHull'.2 ⟨g, fun v hv ↦ hg_nn v (Finset.erase_subset _ _ hv),
      by linarith, rfl⟩
  · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
    by_cases ht_one : t = 1
    · right
      have hs0 : ∀ v ∈ S, g v = 0 := fun v hv ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun u hu ↦
          hg_nn u (Finset.erase_subset _ _ hu))).1 (by linarith) v hv
      have hz_eq_w : (∑ v ∈ V, g v • v) = w := by
        rw [hvec_split, show g w = t from rfl, ht_one, one_smul,
          Finset.sum_eq_zero fun v hv ↦ by rw [hs0 v hv, zero_smul], add_zero]
      exact hz_eq_w ▸ subset_convexHull ℝ _ (by simp)
    · have hs_nn : 0 ≤ ∑ v ∈ S, g v :=
        Finset.sum_nonneg fun v hv ↦ hg_nn v (Finset.erase_subset _ _ hv)
      have hs_pos : 0 < 1 - t := sub_pos.2 (lt_of_le_of_ne (by linarith) ht_one)
      let y : E := (1 - t)⁻¹ • ∑ v ∈ S, g v • v
      have hy_mem : y ∈ convexHull ℝ (S : Set E) := Finset.mem_convexHull'.2
        ⟨fun v ↦ (1 - t)⁻¹ * g v,
          fun v hv ↦ mul_nonneg (inv_nonneg.2 hs_pos.le) (hg_nn v (Finset.erase_subset _ _ hv)),
          by rw [← Finset.mul_sum, hs_sum, inv_mul_cancel₀ hs_pos.ne'],
          by simp only [y, Finset.smul_sum, smul_smul]⟩
      have hcone' : ∀ u : E, ∃ a ≥ (0 : ℝ), ∃ b ≥ (0 : ℝ),
          u ∈ S → u - w = a • (vPrev - w) + b • (vNext - w) := fun u ↦ by
        by_cases hu : u ∈ S
        · rcases hcone u hu with ⟨a, ha, b, hb, heq⟩; exact ⟨a, ha, b, hb, fun _ ↦ heq⟩
        · exact ⟨0, le_rfl, 0, le_rfl, fun h ↦ absurd h hu⟩
      choose a ha_nn b hb_nn hcone_eq using hcone'
      let A : ℝ := ∑ v ∈ S, ((1 - t)⁻¹ * g v) * a v
      let B : ℝ := ∑ v ∈ S, ((1 - t)⁻¹ * g v) * b v
      have hA_nn : 0 ≤ A := Finset.sum_nonneg fun v hv ↦ mul_nonneg
        (mul_nonneg (inv_nonneg.2 hs_pos.le) (hg_nn v (Finset.erase_subset _ _ hv))) (ha_nn v)
      have hB_nn : 0 ≤ B := Finset.sum_nonneg fun v hv ↦ mul_nonneg
        (mul_nonneg (inv_nonneg.2 hs_pos.le) (hg_nn v (Finset.erase_subset _ _ hv))) (hb_nn v)
      have hy_cone : y - w = A • (vPrev - w) + B • (vNext - w) := by
        have hy_sum_w : y - w = ∑ v ∈ S, ((1 - t)⁻¹ * g v) • (v - w) := by
          simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.mul_sum,
            hs_sum, inv_mul_cancel₀ hs_pos.ne', one_smul, y, Finset.smul_sum, smul_smul]
        rw [hy_sum_w, Finset.sum_congr rfl (fun v hv ↦ by
          rw [hcone_eq v hv, smul_add, smul_smul, smul_smul]),
          Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul]
      have hz_eq : (∑ v ∈ V, g v • v) = t • w + (1 - t) • y := by
        rw [hvec_split]; change t • w + ∑ v ∈ S, g v • v = t • w + (1 - t) • y
        simp only [y, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
      by_cases hzc : l (∑ v ∈ V, g v • v) ≤ c
      · left
        have hl_y_diff : l y - l w = -(A + B) * (l w - c) := by
          have h1 := congrArg l hy_cone
          rw [map_sub l y w, map_add, map_smul l A, map_smul l B, map_sub, map_sub, hl_prev,
            hl_next, smul_eq_mul, smul_eq_mul] at h1; linarith
        have hden : 0 < l w - c := sub_pos.2 hl_w
        have hzq : (1 : ℝ) ≤ (1 - t) * (A + B) := by
          have hlz := congrArg l hz_eq
          rw [map_add l (t • w), map_smul l t, map_smul l (1 - t), smul_eq_mul,
            smul_eq_mul] at hlz
          exact (mul_le_mul_iff_left₀ hden).1 (by nlinarith)
        have hAB_gt1 : 1 < A + B := by
          by_contra hle
          have h1 : (1 - t) * (A + B) ≤ (1 - t) * 1 :=
            mul_le_mul_of_nonneg_left (not_lt.1 hle) hs_pos.le
          linarith
        let D : ℝ := A + B - 1
        have hD_pos : 0 < D := sub_pos.2 hAB_gt1
        have hAB_pos : 0 < A + B := by linarith
        let q : E := (A / (A + B)) • vPrev + (B / (A + B)) • vNext
        have hq_mem_S : q ∈ convexHull ℝ (S : Set E) := (convex_convexHull ℝ (S : Set E))
          (subset_convexHull ℝ _ (Finset.mem_coe.2 hvPrev))
          (subset_convexHull ℝ _ (Finset.mem_coe.2 hvNext)) (div_nonneg hA_nn hAB_pos.le)
          (div_nonneg hB_nn hAB_pos.le) (by rw [← add_div, div_self hAB_pos.ne'])
        have hq_sub : q - w = (1 / (A + B)) • (y - w) := by
          have h1 : A / (A + B) + B / (A + B) = 1 := by rw [← add_div, div_self hAB_pos.ne']
          have hq_cone : q - w = (A / (A + B)) • (vPrev - w) + (B / (A + B)) • (vNext - w) := by
            dsimp only [q]
            calc (A / (A + B)) • vPrev + (B / (A + B)) • vNext - w
                = (A / (A + B)) • vPrev + (B / (A + B)) • vNext -
                    ((A / (A + B) + B / (A + B)) • w) := by rw [h1, one_smul]
              _ = (A / (A + B)) • (vPrev - w) + (B / (A + B)) • (vNext - w) := by
                    rw [add_smul, smul_sub, smul_sub]; abel
          rw [hq_cone, hy_cone, smul_add, smul_smul, smul_smul]; simp only [one_div, inv_mul_eq_div]
        have hw_comb : D • w = (A + B) • q - y := by
          have h1 := congrArg ((A + B) • ·) hq_sub
          rw [smul_sub, smul_smul, mul_one_div_cancel hAB_pos.ne', one_smul] at h1
          have h2 : (A + B) • q - y = (A + B) • w - w := by rw [eq_add_of_sub_eq' h1]; abel
          rw [h2]; dsimp only [D]; rw [sub_smul, one_smul]
        let αq : ℝ := t * (A + B) / D
        let βy : ℝ := ((1 - t) * (A + B) - 1) / D
        have hDw : D • (t • w + (1 - t) • y) =
            (t * (A + B)) • q + ((1 - t) * (A + B) - 1) • y := by
          calc D • (t • w + (1 - t) • y)
              = t • (D • w) + (D * (1 - t)) • y := by
                  rw [smul_add, smul_smul, smul_smul, mul_comm D t, ← smul_smul]
            _ = (t * (A + B)) • q + (D * (1 - t) - t) • y := by
                  rw [hw_comb, smul_sub, smul_smul, sub_smul]; abel
            _ = _ := by rw [show D * (1 - t) - t = (1 - t) * (A + B) - 1 by dsimp [D]; ring]
        have hz_qy : (∑ v ∈ V, g v • v) = αq • q + βy • y := by
          have hinv : D⁻¹ • (D • (t • w + (1 - t) • y)) = t • w + (1 - t) • y := by
            rw [smul_smul, inv_mul_cancel₀ hD_pos.ne', one_smul]
          calc ∑ v ∈ V, g v • v = D⁻¹ • (D • (t • w + (1 - t) • y)) := hz_eq.trans hinv.symm
            _ = D⁻¹ • ((t * (A + B)) • q + ((1 - t) * (A + B) - 1) • y) := by rw [hDw]
            _ = αq • q + βy • y := by
                  rw [smul_add, smul_smul D⁻¹ _, smul_smul D⁻¹ _]
                  simp [αq, βy, div_eq_inv_mul]
        rw [hz_qy]
        exact (convex_convexHull ℝ (S : Set E)) hq_mem_S hy_mem
          (div_nonneg (mul_nonneg ht0 hAB_pos.le) hD_pos.le)
          (div_nonneg (sub_nonneg.2 hzq) hD_pos.le)
          (by dsimp only [αq, βy, D]; field_simp [hD_pos.ne']; ring)
      · right
        have hlz_ge : c ≤ l (∑ v ∈ V, g v • v) := (not_le.1 hzc).le
        have hz_cone : (∑ v ∈ V, g v • v) - w =
            ((1 - t) * A) • (vPrev - w) + ((1 - t) * B) • (vNext - w) := by
          calc (∑ v ∈ V, g v • v) - w = (1 - t) • (y - w) := by rw [hz_eq]; module
            _ = ((1 - t) * A) • (vPrev - w) + ((1 - t) * B) • (vNext - w) := by
                  rw [hy_cone, smul_add, smul_smul, smul_smul]
        rw [← show ({vPrev, vNext, w} : Set E) = ({vPrev, w, vNext} : Set E) by
          ext x; simp [or_comm, or_left_comm]]
        exact mem_convexHull_triple_of_cone' l hl_prev hl_next hl_w hlz_ge
          (mul_nonneg hs_pos.le hA_nn) (mul_nonneg hs_pos.le hB_nn) hz_cone

/-- Hyperplane separation certificate for ball-disjointness of a clipped ear triangle
`convexHull ℝ {vPrev, w, vNext}`: if `l` evaluates to at most `b` on `vPrev, w, vNext` while
`b + δ * ‖l‖ ≤ l xRef` and `b < l xRef`, then the ear triangle is disjoint from
`Metric.ball xRef δ`. -/
theorem disjoint_convexHull_triple_ball_of_sep {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {vPrev w vNext xRef : E} {δ b : ℝ} (l : E →L[ℝ] ℝ)
    (hvP : l vPrev ≤ b) (hw : l w ≤ b) (hvN : l vNext ≤ b)
    (hsep : b + δ * ‖l‖ ≤ l xRef) (hlt : b < l xRef) :
    Disjoint (convexHull ℝ ({vPrev, w, vNext} : Set E)) (Metric.ball xRef δ) := by
  refine Set.disjoint_left.2 fun y hy hyb ↦ ?_
  have hy_half : l y ≤ b := convexHull_min
    (by rintro z (rfl | rfl | rfl) <;> assumption)
    (convex_halfSpace_le l.toLinearMap.isLinear b) hy
  rw [Metric.mem_ball, dist_eq_norm] at hyb
  have hdiff : l (xRef - y) ≤ ‖l‖ * ‖y - xRef‖ := by
    calc l (xRef - y) ≤ |l (xRef - y)| := le_abs_self _
      _ = ‖l (xRef - y)‖ := rfl
      _ ≤ ‖l‖ * ‖xRef - y‖ := l.le_opNorm _
      _ = ‖l‖ * ‖y - xRef‖ := by rw [norm_sub_rev]
  have hl_gt : b < l y := by
    by_cases hl0 : ‖l‖ = 0
    · have : l (xRef - y) = 0 := by
        have h1 : ‖l (xRef - y)‖ ≤ 0 := (l.le_opNorm _).trans (by rw [hl0, zero_mul])
        exact norm_eq_zero.1 (le_antisymm h1 (norm_nonneg _))
      rw [map_sub] at this; linarith
    · have hlpos : 0 < ‖l‖ := lt_of_le_of_ne (norm_nonneg l) (Ne.symm hl0)
      have hmul : ‖l‖ * ‖y - xRef‖ < ‖l‖ * δ := mul_lt_mul_of_pos_left hyb hlpos
      rw [map_sub] at hdiff; linarith
  exact (not_le_of_gt hl_gt) hy_half

/-- **Ear-clipping preserves `eq:KKT_approximate_reachable_set_condition` local exactness
(`sub2sec:backward_set_copp3_clip`, `sub2sec:OPP3_feasible_KKT`, `document.tex:786,800`)**: given
an explicit sequence of ear removals `V (m + 1) = (V m).erase (w m)` satisfying the geometric
hypotheses of `convexPolygon_diff_dropVertex_subset_triangle` at every step `m : Fin r`, if every
clipped ear triangle `convexHull ℝ {vPrev m, w m, vNext m}` is disjoint from `Metric.ball xRef δ`,
then `(V (Fin.last r) : Set E) ⊆ V 0` and `(convexHull ℝ (V (Fin.last r) : Set E)) ∩
Metric.ball xRef δ = (convexHull ℝ (V 0 : Set E)) ∩ Metric.ball xRef δ`. -/
theorem earClipping_preserves_local_exactness {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] (r : ℕ) (V : Fin (r + 1) → Finset E)
    (w vPrev vNext : Fin r → E) (l : Fin r → E →L[ℝ] ℝ) (c : Fin r → ℝ) (xRef : E) (δ : ℝ)
    (herase : ∀ m : Fin r, V m.succ = (V m.castSucc).erase (w m))
    (hw : ∀ m : Fin r, w m ∈ V m.castSucc)
    (hvPrev : ∀ m : Fin r, vPrev m ∈ (V m.castSucc).erase (w m))
    (hvNext : ∀ m : Fin r, vNext m ∈ (V m.castSucc).erase (w m))
    (hl_prev : ∀ m : Fin r, l m (vPrev m) = c m)
    (hl_next : ∀ m : Fin r, l m (vNext m) = c m)
    (hl_w : ∀ m : Fin r, c m < l m (w m))
    (hcone : ∀ m : Fin r, ∀ u ∈ (V m.castSucc).erase (w m),
      ∃ a ≥ (0 : ℝ), ∃ b ≥ (0 : ℝ),
        u - w m = a • (vPrev m - w m) + b • (vNext m - w m))
    (hdisj : ∀ m : Fin r,
      Disjoint (convexHull ℝ ({vPrev m, w m, vNext m} : Set E)) (Metric.ball xRef δ)) :
    (V (Fin.last r) : Set E) ⊆ (V 0 : Set E) ∧
      convexHull ℝ (V (Fin.last r) : Set E) ∩ Metric.ball xRef δ =
        convexHull ℝ (V 0 : Set E) ∩ Metric.ball xRef δ := by
  induction r with
  | zero => exact ⟨Set.Subset.rfl, rfl⟩
  | succ r ih =>
      have hstep := ih (fun m ↦ V m.castSucc) (fun m ↦ w m.castSucc)
        (fun m ↦ vPrev m.castSucc) (fun m ↦ vNext m.castSucc)
        (fun m ↦ l m.castSucc) (fun m ↦ c m.castSucc)
        (fun m ↦ by simpa only [Fin.succ_castSucc] using herase m.castSucc)
        (fun m ↦ hw m.castSucc) (fun m ↦ hvPrev m.castSucc) (fun m ↦ hvNext m.castSucc)
        (fun m ↦ hl_prev m.castSucc) (fun m ↦ hl_next m.castSucc) (fun m ↦ hl_w m.castSucc)
        (fun m ↦ hcone m.castSucc) (fun m ↦ hdisj m.castSucc)
      let mLast : Fin (r + 1) := Fin.last r
      have hlast_eq : V (Fin.last (r + 1)) = (V mLast.castSucc).erase (w mLast) := by
        simpa [mLast] using herase mLast
      have hsub_last : (V (Fin.last (r + 1)) : Set E) ⊆ (V mLast.castSucc : Set E) := by
        rw [hlast_eq]; exact Finset.erase_subset _ _
      have hclip : convexHull ℝ (V mLast.castSucc : Set E) ⊆
          convexHull ℝ (V (Fin.last (r + 1)) : Set E) ∪
            convexHull ℝ ({vPrev mLast, w mLast, vNext mLast} : Set E) := by
        rw [hlast_eq]
        exact convexPolygon_diff_dropVertex_subset_triangle (hw mLast) (hvPrev mLast)
          (hvNext mLast) (l mLast) (hl_prev mLast) (hl_next mLast) (hl_w mLast) (hcone mLast)
      have heq_last :
          convexHull ℝ (V (Fin.last (r + 1)) : Set E) ∩ Metric.ball xRef δ =
            convexHull ℝ (V mLast.castSucc : Set E) ∩ Metric.ball xRef δ := by
        apply Set.Subset.antisymm
        · exact Set.inter_subset_inter_left _ (convexHull_mono hsub_last)
        · rintro x ⟨hx, hball⟩
          rcases hclip hx with hx' | hxT
          · exact ⟨hx', hball⟩
          · exact False.elim ((Set.disjoint_left.1 (hdisj mLast) hxT) hball)
      exact ⟨hsub_last.trans hstep.1, heq_last.trans hstep.2⟩

/-- **Linear COPP3 ear-clipping corollary (`sub2sec:backward_set_copp3_clip`,
`sub2sec:OPP3_feasible_KKT`)**: when `\widehat{\mathcal{B}}_{\text{e}k} =
copp3OneStepExactSet P BNext k` equals `copp3InnerPolytope (V 0)`, an ear-clipping vertex reduction
avoiding `Metric.ball xRef δ` yields a conservative sub-polytope `copp3InnerPolytope (V
(Fin.last r)) ⊆ copp3OneStepExactSet P BNext k` satisfying local exactness inside `Metric.ball xRef
δ`. -/
theorem copp3_earClipping_polytope_local_exactness {N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} (P : OppProgram 2 N ιf ιh)
    (BNext : Set (EuclideanSpace ℝ (Fin 2))) (k : Fin N)
    (r : ℕ) (V : Fin (r + 1) → Finset (EuclideanSpace ℝ (Fin 2)))
    (w vPrev vNext : Fin r → EuclideanSpace ℝ (Fin 2))
    (l : Fin r → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) (c : Fin r → ℝ)
    (xRef : EuclideanSpace ℝ (Fin 2)) (δ : ℝ)
    (hexact : copp3OneStepExactSet P BNext k = copp3InnerPolytope (V 0))
    (herase : ∀ m : Fin r, V m.succ = (V m.castSucc).erase (w m))
    (hw : ∀ m : Fin r, w m ∈ V m.castSucc)
    (hvPrev : ∀ m : Fin r, vPrev m ∈ (V m.castSucc).erase (w m))
    (hvNext : ∀ m : Fin r, vNext m ∈ (V m.castSucc).erase (w m))
    (hl_prev : ∀ m : Fin r, l m (vPrev m) = c m)
    (hl_next : ∀ m : Fin r, l m (vNext m) = c m)
    (hl_w : ∀ m : Fin r, c m < l m (w m))
    (hcone : ∀ m : Fin r, ∀ u ∈ (V m.castSucc).erase (w m),
      ∃ a ≥ (0 : ℝ), ∃ b ≥ (0 : ℝ),
        u - w m = a • (vPrev m - w m) + b • (vNext m - w m))
    (hdisj : ∀ m : Fin r, Disjoint
      (convexHull ℝ ({vPrev m, w m, vNext m} : Set (EuclideanSpace ℝ (Fin 2))))
      (Metric.ball xRef δ)) :
    copp3InnerPolytope (V (Fin.last r)) ⊆ copp3OneStepExactSet P BNext k ∧
      copp3InnerPolytope (V (Fin.last r)) ∩ Metric.ball xRef δ =
        copp3OneStepExactSet P BNext k ∩ Metric.ball xRef δ := by
  have hear := earClipping_preserves_local_exactness r V w vPrev vNext l c xRef δ herase hw hvPrev
    hvNext hl_prev hl_next hl_w hcone hdisj
  rw [hexact, copp3InnerPolytope_def, copp3InnerPolytope_def]
  exact ⟨convexHull_mono hear.1, hear.2⟩

end EarClipping

/-! ### 2. Section 5.2.3: Backward Step Inclusion & Constructive Local Exactness Merges -/

section ProjectionLocalExactness

/-- **Backward feasibility propagation (`eq:requirement_GOPP_feasible`, `document.tex:798`)**: if
`(x_q, u_q)` satisfies the stage state/mixed constraints at `k` and its successor `P.dynMat k x_q
+ u_q • P.dynVec k` lies in `B_cNext`, then `x_q ∈ copp3OneStepExactSet P B_cNext k`. -/
theorem mem_copp3OneStepExactSet_of_feasible_step {N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram 2 N ιf ιh}
    {B_cNext : Set (EuclideanSpace ℝ (Fin 2))} {k : Fin N}
    {x_q : EuclideanSpace ℝ (Fin 2)} {u_q : ℝ}
    (hs : ∀ i : ιf k, P.stateCon k x_q i ≤ 0)
    (hm : ∀ j : ιh k, P.mixCon k x_q u_q j ≤ 0)
    (hdyn : P.dynMat k x_q + u_q • P.dynVec k ∈ B_cNext) :
    x_q ∈ copp3OneStepExactSet P B_cNext k :=
  (mem_copp3OneStepExactSet_iff P B_cNext k).2
    ⟨u_q, (mem_copp3PreProjectionSet_iff P B_cNext k).2 ⟨hs, hm, hdyn⟩⟩

/-- Merging `{x_q}` (and any sample set `S_loc ⊆ copp3OneStepExactSet P B_cNext k`) into a
conservative set `B_c ⊆ copp3OneStepExactSet P B_cNext k` remains inside
`copp3OneStepExactSet P B_cNext k` whenever `P` is COPP3 and `B_cNext` is convex. -/
theorem copp3_merge_reference_point_subset {N : ℕ} {ιf : Fin N → Type*} {ιh : Fin N → Type*}
    {P : OppProgram 2 N ιf ιh} (hcopp : IsCOPP P)
    {B_cNext : Set (EuclideanSpace ℝ (Fin 2))} (hB_conv : Convex ℝ B_cNext) (k : Fin N)
    {B_c : Set (EuclideanSpace ℝ (Fin 2))} (hBc : B_c ⊆ copp3OneStepExactSet P B_cNext k)
    {x_q : EuclideanSpace ℝ (Fin 2)} {u_q : ℝ}
    (hs : ∀ i : ιf k, P.stateCon k x_q i ≤ 0)
    (hm : ∀ j : ιh k, P.mixCon k x_q u_q j ≤ 0)
    (hdyn : P.dynMat k x_q + u_q • P.dynVec k ∈ B_cNext) :
    convexHull ℝ (B_c ∪ {x_q}) ⊆ copp3OneStepExactSet P B_cNext k :=
  convexHull_min (Set.union_subset hBc (Set.singleton_subset_iff.2
    (mem_copp3OneStepExactSet_of_feasible_step hs hm hdyn)))
    (convex_copp3OneStepExactSet hcopp hB_conv k)

/-- Three-point 1D directional ray update around `x_q` with step scale `r > 0` along the spanning
directions `(1, 0)`, `(0, 1)`, and `(-1, -1)` in `ℝ^2`. -/
def threeRaySample (x_q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  {x_q + r • WithLp.toLp 2 ![1, 0], x_q + r • WithLp.toLp 2 ![0, 1],
    x_q + r • WithLp.toLp 2 ![-1, -1]}

theorem threeRaySample_def (x_q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    threeRaySample x_q r =
      {x_q + r • WithLp.toLp 2 ![1, 0], x_q + r • WithLp.toLp 2 ![0, 1],
        x_q + r • WithLp.toLp 2 ![-1, -1]} := by rfl

/-- For `0 < r`, every vertex of `threeRaySample x_q r` lies in `Metric.ball x_q (2 * r)`. -/
theorem threeRaySample_subset_ball (x_q : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    (threeRaySample x_q r : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.ball x_q (2 * r) := by
  intro y hy
  simp only [threeRaySample_def, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hy
  rw [Metric.mem_ball, dist_eq_norm]
  have hlt : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 < 4 → ‖v‖ < 2 := fun v hv ↦ by
    nlinarith [norm_nonneg v]
  rcases hy with rfl | rfl | rfl <;>
    · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
      exact (mul_lt_mul_of_pos_left
        (hlt _ (by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; norm_num)) hr).trans_eq
        (by ring)

/-- For `0 < r`, the open ball `Metric.ball x_q (r / 6)` is contained in the convex hull of the
three-point 1D directional sample `threeRaySample x_q r`. -/
theorem ball_subset_convexHull_threeRaySample (x_q : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) :
    Metric.ball x_q (r / 6) ⊆
      convexHull ℝ (threeRaySample x_q r : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  let dx : ℝ := z.ofLp 0 - x_q.ofLp 0
  let dy : ℝ := z.ofLp 1 - x_q.ofLp 1
  have hsq : |dx| ^ 2 + |dy| ^ 2 = ‖z - x_q‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [dx, dy, Real.norm_eq_abs]
  have hlt_sq : ‖z - x_q‖ ^ 2 < (r / 6) ^ 2 :=
    sq_lt_sq' (by linarith [norm_nonneg (z - x_q)]) hz
  have hdx_abs : |dx| < r / 6 := by nlinarith [abs_nonneg dx, sq_nonneg |dy|]
  have hdy_abs : |dy| < r / 6 := by nlinarith [abs_nonneg dy, sq_nonneg |dx|]
  rcases abs_lt.1 hdx_abs with ⟨hdx_lo, hdx_hi⟩
  rcases abs_lt.1 hdy_abs with ⟨hdy_lo, hdy_hi⟩
  let w₂ : ℝ := (1 - (dx + dy) / r) / 3
  let w₀ : ℝ := w₂ + dx / r
  let w₁ : ℝ := w₂ + dy / r
  have hw₂_pos : 0 < w₂ := by
    rw [show w₂ = (r - dx - dy) / (3 * r) by dsimp [w₂]; field_simp [hr.ne']; ring]
    exact div_pos (by linarith) (by positivity)
  have hw₀_pos : 0 < w₀ := by
    rw [show w₀ = (r + 2 * dx - dy) / (3 * r) by dsimp [w₀, w₂]; field_simp [hr.ne']; ring]
    exact div_pos (by linarith) (by positivity)
  have hw₁_pos : 0 < w₁ := by
    rw [show w₁ = (r + 2 * dy - dx) / (3 * r) by dsimp [w₁, w₂]; field_simp [hr.ne']; ring]
    exact div_pos (by linarith) (by positivity)
  have hw_sum : w₀ + (w₁ + w₂) = 1 := by dsimp [w₀, w₁, w₂]; field_simp [hr.ne']; ring
  let p₀ : EuclideanSpace ℝ (Fin 2) := x_q + r • WithLp.toLp 2 ![1, 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := x_q + r • WithLp.toLp 2 ![0, 1]
  let p₂ : EuclideanSpace ℝ (Fin 2) := x_q + r • WithLp.toLp 2 ![-1, -1]
  let S : Set (EuclideanSpace ℝ (Fin 2)) := threeRaySample x_q r
  have hp₀ : p₀ ∈ convexHull ℝ S := subset_convexHull ℝ _ (by simp [S, threeRaySample_def, p₀])
  have hp₁ : p₁ ∈ convexHull ℝ S := subset_convexHull ℝ _ (by simp [S, threeRaySample_def, p₁])
  have hp₂ : p₂ ∈ convexHull ℝ S := subset_convexHull ℝ _ (by simp [S, threeRaySample_def, p₂])
  have hz_eq : z = w₀ • p₀ + (w₁ + w₂) •
      ((w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂) := by
    have h12 : w₁ + w₂ ≠ 0 := by linarith
    rw [show (w₁ + w₂) • ((w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂) = w₁ • p₁ + w₂ • p₂ by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h12, mul_div_cancel₀ _ h12]]
    ext i; fin_cases i
    · change z.ofLp 0 = w₀ * (x_q.ofLp 0 + r * 1) +
        (w₁ * (x_q.ofLp 0 + r * 0) + w₂ * (x_q.ofLp 0 + r * (-1)))
      dsimp [w₀, w₁, w₂, dx, dy]; field_simp [hr.ne']; ring
    · change z.ofLp 1 = w₀ * (x_q.ofLp 1 + r * 0) +
        (w₁ * (x_q.ofLp 1 + r * 1) + w₂ * (x_q.ofLp 1 + r * (-1)))
      dsimp [w₀, w₁, w₂, dx, dy]; field_simp [hr.ne']; ring
  have hp12 : (w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂ ∈ convexHull ℝ S :=
    (convex_convexHull ℝ _) hp₁ hp₂ (div_nonneg hw₁_pos.le (by linarith))
      (div_nonneg hw₂_pos.le (by linarith)) (by rw [← add_div, div_self (by linarith)])
  rw [hz_eq]
  exact (convex_convexHull ℝ _) hp₀ hp12 hw₀_pos.le (by linarith) hw_sum

/-- **Constructive interior 1D-ray merge for `eq:KKT_approximate_reachable_set_condition`
(`sub2sec:OPP3_feasible_KKT`, `document.tex:798`)**: for any convex set `B_e ⊆ ℝ^2`, conservative
subset `B_c ⊆ B_e`, and interior reference point `x_q ∈ interior B_e`, there exist a 3-point finite
1D directional sample `S_loc ⊆ B_e` and `δ > 0` such that `convexHull ℝ (B_c ∪ S_loc) ⊆ B_e`,
`Metric.ball x_q δ ⊆ convexHull ℝ (B_c ∪ S_loc)`, and `convexHull ℝ (B_c ∪ S_loc) ∩ Metric.ball x_q
δ = B_e ∩ Metric.ball x_q δ`. -/
theorem copp3_interior_ray_merge_local_exactness
    {B_e B_c : Set (EuclideanSpace ℝ (Fin 2))}
    (hconv : Convex ℝ B_e) (hBc : B_c ⊆ B_e)
    {x_q : EuclideanSpace ℝ (Fin 2)} (hx_int : x_q ∈ interior B_e) :
    ∃ (S_loc : Finset (EuclideanSpace ℝ (Fin 2))) (δ : ℝ),
      0 < δ ∧
      (S_loc : Set (EuclideanSpace ℝ (Fin 2))) ⊆ B_e ∧
      convexHull ℝ (B_c ∪ (S_loc : Set (EuclideanSpace ℝ (Fin 2)))) ⊆ B_e ∧
      Metric.ball x_q δ ⊆ convexHull ℝ (B_c ∪ (S_loc : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      convexHull ℝ (B_c ∪ (S_loc : Set (EuclideanSpace ℝ (Fin 2)))) ∩ Metric.ball x_q δ =
        B_e ∩ Metric.ball x_q δ := by
  rcases Metric.isOpen_iff.1 isOpen_interior x_q hx_int with ⟨ε, hε, hball⟩
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hS_sub : (threeRaySample x_q r : Set (EuclideanSpace ℝ (Fin 2))) ⊆ B_e := by
    intro y hy
    have hb : y ∈ Metric.ball x_q ε := by
      have hmem := threeRaySample_subset_ball x_q hr hy
      rwa [Metric.mem_ball, show 2 * r = ε by dsimp [r]; ring] at hmem
    exact interior_subset (hball hb)
  refine ⟨threeRaySample x_q r, r / 6, by positivity, hS_sub, ?_, ?_, ?_⟩
  · exact convexHull_min (Set.union_subset hBc hS_sub) hconv
  · exact (ball_subset_convexHull_threeRaySample x_q hr).trans
      (convexHull_mono Set.subset_union_right)
  · have hsub :
        convexHull ℝ (B_c ∪ (threeRaySample x_q r : Set (EuclideanSpace ℝ (Fin 2)))) ⊆ B_e :=
      convexHull_min (Set.union_subset hBc hS_sub) hconv
    have hball_sub : Metric.ball x_q (r / 6) ⊆
        convexHull ℝ (B_c ∪ (threeRaySample x_q r : Set (EuclideanSpace ℝ (Fin 2)))) :=
      (ball_subset_convexHull_threeRaySample x_q hr).trans
        (convexHull_mono Set.subset_union_right)
    exact Set.Subset.antisymm (Set.inter_subset_inter_left _ hsub)
      (Set.subset_inter (Set.inter_subset_right.trans hball_sub) Set.inter_subset_right)

/-- **Section 5.2.3 COPP3 projection-based interior merge (`sub2sec:OPP3_feasible_KKT`,
`document.tex:798`)**: given a feasible stage point `(x_q, u_q)` with `P.dynMat k x_q + u_q •
P.dynVec k ∈ B_cNext` such that `x_q ∈ interior (copp3OneStepExactSet P B_cNext k)`, merging
`{x_q}` together with a finite 3-ray 1D directional sample `S_loc ⊆ copp3OneStepExactSet P B_cNext
k` into `B_c ⊆ copp3OneStepExactSet P B_cNext k` preserves containment in `copp3OneStepExactSet P
B_cNext k` (`\widehat{\mathcal{B}}_{\text{e}k}`) and establishes local exactness around `x_q`. -/
theorem copp3_projection_interior_merge_local_exactness {N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram 2 N ιf ιh} (hcopp : IsCOPP P)
    {B_cNext : Set (EuclideanSpace ℝ (Fin 2))} (hB_conv : Convex ℝ B_cNext) (k : Fin N)
    {B_c : Set (EuclideanSpace ℝ (Fin 2))} (hBc : B_c ⊆ copp3OneStepExactSet P B_cNext k)
    {x_q : EuclideanSpace ℝ (Fin 2)} {u_q : ℝ}
    (hs : ∀ i : ιf k, P.stateCon k x_q i ≤ 0)
    (hm : ∀ j : ιh k, P.mixCon k x_q u_q j ≤ 0)
    (hdyn : P.dynMat k x_q + u_q • P.dynVec k ∈ B_cNext)
    (hx_int : x_q ∈ interior (copp3OneStepExactSet P B_cNext k)) :
    x_q ∈ copp3OneStepExactSet P B_cNext k ∧
    ∃ (S_loc : Finset (EuclideanSpace ℝ (Fin 2))) (δ : ℝ),
      0 < δ ∧
      (S_loc : Set (EuclideanSpace ℝ (Fin 2))) ⊆ copp3OneStepExactSet P B_cNext k ∧
      convexHull ℝ (B_c ∪ ({x_q} ∪ (S_loc : Set (EuclideanSpace ℝ (Fin 2))))) ⊆
        copp3OneStepExactSet P B_cNext k ∧
      Metric.ball x_q δ ⊆
        convexHull ℝ (B_c ∪ ({x_q} ∪ (S_loc : Set (EuclideanSpace ℝ (Fin 2))))) ∧
      convexHull ℝ (B_c ∪ ({x_q} ∪ (S_loc : Set (EuclideanSpace ℝ (Fin 2))))) ∩
          Metric.ball x_q δ =
        copp3OneStepExactSet P B_cNext k ∩ Metric.ball x_q δ := by
  have hx_mem := mem_copp3OneStepExactSet_of_feasible_step hs hm hdyn
  have hmerge_sub : convexHull ℝ (B_c ∪ {x_q}) ⊆ copp3OneStepExactSet P B_cNext k :=
    copp3_merge_reference_point_subset hcopp hB_conv k hBc hs hm hdyn
  rcases copp3_interior_ray_merge_local_exactness (convex_copp3OneStepExactSet hcopp hB_conv k)
      hmerge_sub hx_int with ⟨S_loc, δ, hδ, hS, hsub, hball, heq⟩
  have hull_union :
      convexHull ℝ (B_c ∪ ({x_q} ∪ (S_loc : Set (EuclideanSpace ℝ (Fin 2))))) =
        convexHull ℝ (convexHull ℝ (B_c ∪ {x_q}) ∪
          (S_loc : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [show B_c ∪ ({x_q} ∪ (S_loc : Set (EuclideanSpace ℝ (Fin 2)))) =
      (B_c ∪ {x_q}) ∪ (S_loc : Set (EuclideanSpace ℝ (Fin 2))) by ext z; simp [or_assoc]]
    exact Set.Subset.antisymm
      (convexHull_mono (Set.union_subset_union_left _ (subset_convexHull ℝ _)))
      (convexHull_min (Set.union_subset (convexHull_mono Set.subset_union_left)
        ((subset_convexHull ℝ _).trans' Set.subset_union_right)) (convex_convexHull ℝ _))
  refine ⟨hx_mem, S_loc, δ, hδ, hS, ?_, ?_, ?_⟩ <;> rwa [hull_union]

/-- **Polytopal local exactness merge (`sub2sec:OPP3_feasible_KKT`, `document.tex:798`, boundary
and interior points of a polytopic `\widehat{\mathcal{B}}_{\text{e}k}`)**: when `B_e =
copp3InnerPolytope V_e` is a convex polytope and `x_q ∈ B_e` (whether interior or boundary),
scaling the vertex directions `v - x_q` by any step factor `t ∈ Set.Ioc (0 : ℝ) 1` produces a
finite local sample `S_loc := insert x_q (V_e.image fun v ↦ x_q + t • (v - x_q)) ⊆ B_e` such that
`convexHull ℝ (B_c ∪ S_loc) ⊆ B_e` and `∃ δ > 0` yielding local exactness around `x_q`. -/
theorem copp3_polytope_ray_merge_local_exactness
    {V_e : Finset (EuclideanSpace ℝ (Fin 2))}
    {B_c : Set (EuclideanSpace ℝ (Fin 2))}
    (hBc : B_c ⊆ copp3InnerPolytope V_e)
    {x_q : EuclideanSpace ℝ (Fin 2)} (hx : x_q ∈ copp3InnerPolytope V_e)
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    let S_loc := insert x_q (V_e.image fun v ↦ x_q + t • (v - x_q))
    (S_loc : Set (EuclideanSpace ℝ (Fin 2))) ⊆ copp3InnerPolytope V_e ∧
    convexHull ℝ (B_c ∪ (S_loc : Set (EuclideanSpace ℝ (Fin 2)))) ⊆ copp3InnerPolytope V_e ∧
    ∃ δ > 0,
      convexHull ℝ (B_c ∪ (S_loc : Set (EuclideanSpace ℝ (Fin 2)))) ∩ Metric.ball x_q δ =
        copp3InnerPolytope V_e ∩ Metric.ball x_q δ := by
  intro S_loc
  have ht_pos : 0 < t := ht.1
  have ht_le : t ≤ 1 := ht.2
  have hconv : Convex ℝ (copp3InnerPolytope V_e) := by
    rw [copp3InnerPolytope_def]; exact convex_convexHull ℝ _
  have hS_sub : (S_loc : Set (EuclideanSpace ℝ (Fin 2))) ⊆ copp3InnerPolytope V_e := by
    intro y hy
    simp only [S_loc, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
      Finset.mem_coe] at hy
    rcases hy with rfl | ⟨v, hv, rfl⟩
    · exact hx
    · have hv_mem : v ∈ copp3InnerPolytope V_e := by
        rw [copp3InnerPolytope_def]; exact subset_convexHull ℝ _ hv
      have heq : x_q + t • (v - x_q) = (1 - t) • x_q + t • v := by module
      rw [heq]
      exact hconv hx hv_mem (sub_nonneg.2 ht_le) ht_pos.le (sub_add_cancel 1 t)
  have hhull_sub : convexHull ℝ (B_c ∪ (S_loc : Set (EuclideanSpace ℝ (Fin 2)))) ⊆
      copp3InnerPolytope V_e :=
    convexHull_min (Set.union_subset hBc hS_sub) hconv
  rcases isConvexPolyhedron_iff_exists_strongDual_halfspace.1
      (isPolytope_iff_nonempty_isCompact_isConvexPolyhedron.1
        ⟨⟨x_q, hx⟩, isPolytope_copp3InnerPolytope V_e⟩).2.2 with
    ⟨m, l, c, hBe_eq⟩
  let J_strict : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ l j x_q < c j
  have hx_le : ∀ j : Fin m, l j x_q ≤ c j := fun j ↦ Set.mem_iInter.1 (hBe_eq ▸ hx) j
  have hnon_strict : ∀ (j : Fin m) (_ : j ∉ J_strict) (y : EuclideanSpace ℝ (Fin 2)),
      y ∈ copp3InnerPolytope V_e → l j (x_q + t⁻¹ • (y - x_q)) ≤ c j := fun j hj y hy_Be ↦ by
    have hj_eq : l j x_q = c j := le_antisymm (hx_le j)
      (not_lt.1 fun hlt ↦ hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩))
    have hy_le : l j y ≤ c j := Set.mem_iInter.1 (hBe_eq ▸ hy_Be) j
    rw [map_add, map_smul, map_sub, smul_eq_mul, hj_eq]
    nlinarith [inv_pos.2 ht_pos]
  have hdelta_exists : ∃ δ > 0, ∀ y ∈ copp3InnerPolytope V_e ∩ Metric.ball x_q δ,
      x_q + t⁻¹ • (y - x_q) ∈ copp3InnerPolytope V_e := by
    by_cases hJ : J_strict.Nonempty
    · let M : ℝ := J_strict.sup' hJ (fun j ↦ ‖l j‖) + 1
      have hM_pos : 0 < M := by
        have ⟨j₀, hj₀⟩ := hJ
        have hle : ‖l j₀‖ ≤ J_strict.sup' hJ fun j ↦ ‖l j‖ := Finset.le_sup' (fun j ↦ ‖l j‖) hj₀
        linarith [norm_nonneg (l j₀)]
      have hM_ge : ∀ j ∈ J_strict, ‖l j‖ ≤ M := fun j hj ↦
        (Finset.le_sup' (fun k ↦ ‖l k‖) hj).trans (by linarith)
      let gap : ℝ := J_strict.inf' hJ fun j ↦ c j - l j x_q
      have hgap_pos : 0 < gap := (Finset.lt_inf'_iff hJ).2 fun j hj ↦
        sub_pos.2 (Finset.mem_filter.1 hj).2
      have hgap_le : ∀ j ∈ J_strict, gap ≤ c j - l j x_q := fun j hj ↦
        Finset.inf'_le (fun k ↦ c k - l k x_q) hj
      refine ⟨t * gap / M, by positivity, fun y ⟨hy_Be, hy_ball⟩ ↦ ?_⟩
      rw [hBe_eq, Set.mem_iInter]
      intro j
      by_cases hj : j ∈ J_strict
      · rw [Metric.mem_ball, dist_eq_norm] at hy_ball
        have hnorm : l j (t⁻¹ • (y - x_q)) ≤ ‖l j‖ * (t⁻¹ * ‖y - x_q‖) := by
          calc l j (t⁻¹ • (y - x_q)) ≤ |l j (t⁻¹ • (y - x_q))| := le_abs_self _
            _ = ‖l j (t⁻¹ • (y - x_q))‖ := rfl
            _ ≤ ‖l j‖ * ‖t⁻¹ • (y - x_q)‖ := (l j).le_opNorm _
            _ = ‖l j‖ * (t⁻¹ * ‖y - x_q‖) := by
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht_pos.le)]
        have hbound : ‖l j‖ * (t⁻¹ * ‖y - x_q‖) ≤ gap := by
          calc ‖l j‖ * (t⁻¹ * ‖y - x_q‖)
              ≤ M * (t⁻¹ * (t * gap / M)) :=
                mul_le_mul (hM_ge j hj)
                  (mul_le_mul_of_nonneg_left hy_ball.le (inv_nonneg.2 ht_pos.le))
                  (by positivity) hM_pos.le
            _ = gap := by field_simp [ht_pos.ne', hM_pos.ne']
        have hgapj := hgap_le j hj
        change l j (x_q + t⁻¹ • (y - x_q)) ≤ c j
        rw [map_add]; linarith
      · exact hnon_strict j hj y hy_Be
    · refine ⟨1, zero_lt_one, fun y ⟨hy_Be, _⟩ ↦ ?_⟩
      rw [hBe_eq, Set.mem_iInter]
      exact fun j ↦ hnon_strict j (fun hj ↦ hJ ⟨j, hj⟩) y hy_Be
  rcases hdelta_exists with ⟨δ, hδ, hz_mem⟩
  refine ⟨hS_sub, hhull_sub, δ, hδ,
    Set.Subset.antisymm (Set.inter_subset_inter_left _ hhull_sub) ?_⟩
  rintro y ⟨hy_Be, hy_ball⟩
  refine ⟨?_, hy_ball⟩
  have hz : x_q + t⁻¹ • (y - x_q) ∈ copp3InnerPolytope V_e := hz_mem y ⟨hy_Be, hy_ball⟩
  rw [copp3InnerPolytope_def] at hz
  rcases Finset.mem_convexHull'.1 hz with ⟨g, hg_nn, hg_sum, hz_eq⟩
  have hy_rep : y = ∑ v ∈ V_e, g v • (x_q + t • (v - x_q)) := by
    have hy1 : y = (1 - t) • x_q + t • (x_q + t⁻¹ • (y - x_q)) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]; module
    rw [hy1, ← hz_eq, Finset.smul_sum]
    calc (1 - t) • x_q + ∑ v ∈ V_e, t • (g v • v)
        = ∑ v ∈ V_e, g v • ((1 - t) • x_q) + ∑ v ∈ V_e, g v • (t • v) := by
            rw [← Finset.sum_smul, hg_sum, one_smul]
            refine congrArg _
              (Finset.sum_congr rfl fun v _ ↦ by rw [smul_smul, smul_smul, mul_comm])
      _ = ∑ v ∈ V_e, g v • (x_q + t • (v - x_q)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [← smul_add]; congr 1; module
  rw [hy_rep]
  refine (convex_convexHull ℝ _).sum_mem (fun v hv ↦ hg_nn v hv) hg_sum fun v hv ↦ ?_
  refine subset_convexHull ℝ _ (Set.mem_union_right _ ?_)
  exact Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv))

/-- **Curved-boundary polytope impossibility witness (`sub2sec:OPP3_feasible_KKT`,
`document.tex:798`)**: at the boundary point `x_q = !₂[1, 0]` of the closed Euclidean unit disk
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1`, no finite polytope `convexHull ℝ S` (`S ⊆
closedBall 0 1`) can match `closedBall 0 1` on any open ball `Metric.ball x_q δ` (`0 < δ`),
showing why `thm:general_KKT` cannot guarantee `eq:KKT_approximate_reachable_set_condition` with
finitely many vertices on curved boundaries. -/
theorem not_local_exactness_closedBall_polytope
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hS : (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.closedBall 0 1)
    {δ : ℝ} (hδ : 0 < δ) :
    convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) ∩
        Metric.ball (WithLp.toLp 2 ![1, 0]) δ ≠
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩
        Metric.ball (WithLp.toLp 2 ![1, 0]) δ := by
  let x_q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let circlePt : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
    let s : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
    WithLp.toLp 2 ![(1 - s ^ 2) / (1 + s ^ 2), 2 * s / (1 + s ^ 2)]
  have hcircle_norm : ∀ n : ℕ, ‖circlePt n‖ = 1 := fun n ↦ by
    have hden : (0 : ℝ) < 1 + ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2 := by positivity
    have hsq : ‖circlePt n‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [circlePt, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      field_simp [hden.ne']; ring
    nlinarith [norm_nonneg (circlePt n)]
  have hinj : Function.Injective circlePt := fun m n hmn ↦ by
    have h1 : (circlePt m).ofLp 1 = (circlePt n).ofLp 1 := congrArg (fun v ↦ v.ofLp 1) hmn
    have h0 : (circlePt m).ofLp 0 = (circlePt n).ofLp 0 := congrArg (fun v ↦ v.ofLp 0) hmn
    simp only [circlePt, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    let sm : ℝ := (1 : ℝ) / ((m : ℝ) + 1)
    let sn : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
    have hsm_pos : 0 < sm := by positivity
    have hsn_pos : 0 < sn := by positivity
    have hdm : 0 < 1 + sm ^ 2 := by positivity
    have hdn : 0 < 1 + sn ^ 2 := by positivity
    have h0' : (1 - sm ^ 2) / (1 + sm ^ 2) = (1 - sn ^ 2) / (1 + sn ^ 2) := h0
    have h1' : 2 * sm / (1 + sm ^ 2) = 2 * sn / (1 + sn ^ 2) := h1
    rw [div_eq_div_iff hdm.ne' hdn.ne'] at h0' h1'
    have hsq : sm ^ 2 = sn ^ 2 := by nlinarith
    have hadd_eq : 1 + sm ^ 2 = 1 + sn ^ 2 := by linarith
    have hs_eq : sm = sn := by
      have : 2 * sm * (1 + sn ^ 2) = 2 * sn * (1 + sn ^ 2) := by rw [h1', hadd_eq]
      exact mul_left_cancel₀ (by positivity) ((mul_right_cancel₀ hdn.ne') this)
    have : (m : ℝ) + 1 = (n : ℝ) + 1 := by
      dsimp only [sm, sn] at hs_eq
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm1, hn1] at hs_eq
      exact hs_eq.symm
    exact Nat.cast_injective (R := ℝ) (by linarith)
  have htend : Tendsto circlePt atTop (𝓝 x_q) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    rw [eventually_atTop]
    refine ⟨N, fun n hn ↦ ?_⟩
    let s : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
    have hden : 0 < 1 + s ^ 2 := by positivity
    have hdist_sq : dist (circlePt n) x_q ^ 2 = 4 * s ^ 2 / (1 + s ^ 2) := by
      rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, circlePt, x_q, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      dsimp only [s]
      field_simp [hden.ne']
      ring
    have hle_two_s : dist (circlePt n) x_q ≤ 2 * s := by
      have h1 : dist (circlePt n) x_q ^ 2 ≤ (2 * s) ^ 2 := by
        rw [hdist_sq, div_le_iff₀ hden]
        nlinarith [sq_nonneg s]
      have hs_nn : 0 ≤ 2 * s := by positivity
      nlinarith [dist_nonneg (x := circlePt n) (y := x_q)]
    have hs_lt : 2 * s < ε := by
      have hn1 : (N : ℝ) < (n : ℝ) + 1 := by
        have : N < n + 1 := Nat.lt_succ_of_le hn
        exact_mod_cast this
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : 2 / ε < (n : ℝ) + 1 := hN.trans hn1
      have h3 : 2 < ((n : ℝ) + 1) * ε := (div_lt_iff₀ hε).1 h2
      dsimp only [s]
      rw [mul_one_div, div_lt_iff₀ hn1_pos, mul_comm]
      exact h3
    exact hle_two_s.trans_lt hs_lt
  have hball_evt : ∀ᶠ n in atTop, circlePt n ∈ Metric.ball x_q δ :=
    htend.eventually (Metric.ball_mem_nhds x_q hδ)
  have hnot_evt : ∀ᶠ n in atTop, circlePt n ∉ S := by
    have hfin : {n : ℕ | circlePt n ∈ S}.Finite := S.finite_toSet.preimage hinj.injOn
    rw [eventually_atTop]
    obtain ⟨N₀, hN₀⟩ := hfin.bddAbove
    refine ⟨N₀ + 1, fun n hn hmem ↦ ?_⟩
    have := hN₀ hmem; omega
  obtain ⟨n, hn_ball, hn_notS⟩ := (hball_evt.and hnot_evt).exists
  intro heq
  have hright : circlePt n ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩
      Metric.ball x_q δ :=
    ⟨by rw [Metric.mem_closedBall, dist_zero_right, hcircle_norm n], hn_ball⟩
  rw [← heq] at hright
  have hmem_hull := hright.1
  rcases Finset.mem_convexHull'.1 hmem_hull with ⟨g, hg_nn, hg_sum, hz_eq⟩
  have hself : ⟪circlePt n, circlePt n⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hcircle_norm n, one_pow]
  have hcs : ∀ v ∈ S, ⟪v, circlePt n⟫_ℝ ≤ 1 := fun v hv ↦ by
    have hv_ball : ‖v‖ ≤ 1 := by
      have := hS (Finset.mem_coe.2 hv); rwa [Metric.mem_closedBall, dist_zero_right] at this
    exact (real_inner_le_norm v (circlePt n)).trans (by rw [hcircle_norm n, mul_one]; exact hv_ball)
  have hsum_inner : ∑ v ∈ S, g v * ⟪v, circlePt n⟫_ℝ = 1 := by
    calc ∑ v ∈ S, g v * ⟪v, circlePt n⟫_ℝ
        = ∑ v ∈ S, ⟪g v • v, circlePt n⟫_ℝ :=
          Finset.sum_congr rfl fun v _ ↦ by rw [real_inner_smul_left]
      _ = ⟪∑ v ∈ S, g v • v, circlePt n⟫_ℝ := (sum_inner _ _ _).symm
      _ = 1 := by rw [hz_eq, hself]
  have hterm_eq : ∀ v ∈ S, g v * 1 = g v * ⟪v, circlePt n⟫_ℝ := by
    have hdiff_nn : ∀ v ∈ S, 0 ≤ g v * (1 - ⟪v, circlePt n⟫_ℝ) := fun v hv ↦
      mul_nonneg (hg_nn v hv) (sub_nonneg.2 (hcs v hv))
    have hsum0 : ∑ v ∈ S, g v * (1 - ⟪v, circlePt n⟫_ℝ) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hg_sum, hsum_inner, sub_self]
    intro v hv
    have := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).1 hsum0 v hv
    linarith
  have hpos_mem : ∃ v ∈ S, 0 < g v := by
    by_contra hall
    push Not at hall
    have h0 : ∑ v ∈ S, g v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ le_antisymm (hall v hv) (hg_nn v hv)
    linarith
  rcases hpos_mem with ⟨v, hvS, hv_pos⟩
  have hinner_eq : ⟪v, circlePt n⟫_ℝ = 1 := by
    have := hterm_eq v hvS
    exact mul_left_cancel₀ hv_pos.ne' (by linarith)
  have hv_le : ‖v‖ ≤ 1 := by
    have := hS (Finset.mem_coe.2 hvS); rwa [Metric.mem_closedBall, dist_zero_right] at this
  have hv_sub_sq : ‖v - circlePt n‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, hinner_eq, hcircle_norm n]; nlinarith [norm_nonneg v]
  have hv_eq : v = circlePt n := sub_eq_zero.1 (norm_eq_zero.1
    (le_antisymm (by nlinarith [norm_nonneg (v - circlePt n)]) (norm_nonneg _)))
  exact hn_notS (hv_eq ▸ hvS)

end ProjectionLocalExactness

/-! ### 3. Stage-Wise Bridges to `withExtraStateCon`, `oneStepExact`, and KKT Convergence -/

section StageBridges

/-- Any nonempty convex polytope `B ⊆ ℝ^2` admits a finite family of convex, globally locally
Lipschitz affine halfspace functions `r : ℝ^2 → Fin m → ℝ` cutting out `B`. -/
theorem exists_affineHalfspaces_of_nonempty_copp3Polytope
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hne : B.Nonempty) (hpoly : Convex.IsPolytope B) :
    ∃ (m : ℕ) (r : EuclideanSpace ℝ (Fin 2) → Fin m → ℝ),
      (∀ i, ConvexOn ℝ Set.univ (fun x ↦ r x i)) ∧
      (∀ i x, VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ r z i) x) ∧
      B = { x | ∀ i : Fin m, r x i ≤ 0 } := by
  rcases isConvexPolyhedron_iff_exists_strongDual_halfspace.1
      (isPolytope_iff_nonempty_isCompact_isConvexPolyhedron.1 ⟨hne, hpoly⟩).2.2 with
    ⟨m, l, c, hB_eq⟩
  let r : EuclideanSpace ℝ (Fin 2) → Fin m → ℝ := fun x i ↦ l i x - c i
  have hcv : ∀ i, ConvexOn ℝ Set.univ (fun z ↦ r z i) := fun i ↦
    ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
      have hsmul : ∀ (s : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
          l i (s • v) = s * l i v := fun s v ↦ by
        convert (l i).map_smul s v
      change l i (a • x + b • y) - c i ≤ a * (l i x - c i) + b * (l i y - c i)
      rw [map_add, hsmul a x, hsmul b y]
      have hc : a * c i + b * c i = c i := by rw [← add_mul, hab, one_mul]
      linarith⟩
  refine ⟨m, r, hcv, fun i x ↦ ?_, ?_⟩
  · exact VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt (hcv i)
      ((l i).continuous.sub continuous_const).continuousAt
  · ext x; rw [hB_eq, Set.mem_iInter, Set.mem_ofPred_eq]; simp [r]

/-- **Exact backward reachable set formula for conservative stage polytopes**: if `B_c` satisfies
`B_c N = P.termSet`, `B_c k = {x | ∀ i, rCon k x i ≤ 0}`, and `B_c k ⊆ copp3OneStepExactSet P
(B_c (k + 1)) k` for all `k < N`, then `(P.withExtraStateCon rCon).backwardReachableSet k =
B_c k` at every stage `k : Fin (N + 1)`. -/
theorem backwardReachableSet_withExtraStateCon_eq_of_subset_oneStepExactSet {N : ℕ}
    {ιf ιr : Fin N → Type*} {ιh : Fin N → Type*} (P : OppProgram 2 N ιf ιh)
    (B_c : Fin (N + 1) → Set (EuclideanSpace ℝ (Fin 2)))
    (rCon : (k : Fin N) → EuclideanSpace ℝ (Fin 2) → ιr k → ℝ)
    (hterm : B_c (Fin.last N) = P.termSet)
    (hrep : ∀ k : Fin N, B_c k.castSucc = { x | ∀ i : ιr k, rCon k x i ≤ 0 })
    (hsub : ∀ k : Fin N, B_c k.castSucc ⊆ copp3OneStepExactSet P (B_c k.succ) k) :
    ∀ k : Fin (N + 1), (P.withExtraStateCon rCon).backwardReachableSet k = B_c k := by
  have aux : ∀ j ≤ N, ∀ k : Fin (N + 1), N - k.1 = j →
      (P.withExtraStateCon rCon).backwardReachableSet k = B_c k := by
    intro j
    induction j with
    | zero =>
        intro _ k hk
        have hk_le : k.1 ≤ N := Nat.lt_succ_iff.1 k.isLt
        have hlast : k = Fin.last N := Fin.ext (by rw [Fin.val_last]; omega)
        subst hlast
        rw [OppProgram.backwardReachableSet_last, OppProgram.withExtraStateCon_termSet, hterm]
    | succ j ih =>
        intro hj k hk
        have hk_lt : k.1 < N := by omega
        let k' : Fin N := ⟨k.1, hk_lt⟩
        have hk_eq : k = k'.castSucc := Fin.ext rfl
        rw [hk_eq]
        have hsucc : (P.withExtraStateCon rCon).backwardReachableSet k'.succ = B_c k'.succ :=
          ih (by omega) k'.succ (by simp [k']; omega)
        ext x
        rw [(P.withExtraStateCon rCon).mem_backwardReachableSet_castSucc_iff k' x]
        constructor
        · rintro ⟨hs, _⟩
          rw [hrep k', Set.mem_ofPred_eq]
          intro i
          simpa only [OppProgram.withExtraStateCon_stateCon_inr] using hs (Sum.inr i)
        · intro hx
          have hx_exact : x ∈ copp3OneStepExactSet P (B_c k'.succ) k' := hsub k' hx
          rw [mem_copp3OneStepExactSet_iff] at hx_exact
          rcases hx_exact with ⟨u, hu⟩
          rw [mem_copp3PreProjectionSet_iff] at hu
          rcases hu with ⟨hsP, hmP, hdyn⟩
          refine ⟨?_, u, ?_⟩
          · rintro (i | i)
            · simpa only [OppProgram.withExtraStateCon_stateCon_inl] using hsP i
            · rw [hrep k', Set.mem_ofPred_eq] at hx
              simpa only [OppProgram.withExtraStateCon_stateCon_inr] using hx i
          · rw [(P.withExtraStateCon rCon).mem_admissibleControlSet_iff, hsucc,
              OppProgram.withExtraStateCon_mixCon, OppProgram.withExtraStateCon_dynMat,
              OppProgram.withExtraStateCon_dynVec]
            exact ⟨hmP, hdyn⟩
  intro k
  exact aux (N - k.1) (Nat.sub_le N k.1) k rfl

/-- The linear-COPP3 one-step exact backward reachable set `\widehat{\mathcal{B}}_{\text{e}k}`
evaluated at `(P.withExtraStateCon rCon).backwardReachableSet k.succ` coincides with
`P.oneStepExactWithExtraStateCon rCon k`. -/
theorem copp3OneStepExactSet_withExtraStateCon_eq {N : ℕ} {ιf ιr : Fin N → Type*}
    {ιh : Fin N → Type*} (P : OppProgram 2 N ιf ιh)
    (rCon : (k : Fin N) → EuclideanSpace ℝ (Fin 2) → ιr k → ℝ) (k : Fin N) :
    copp3OneStepExactSet P ((P.withExtraStateCon rCon).backwardReachableSet k.succ) k =
      P.oneStepExactWithExtraStateCon rCon k := by
  ext x
  rw [mem_copp3OneStepExactSet_iff, OppProgram.mem_oneStepExactWithExtraStateCon_iff]
  constructor
  · rintro ⟨u, hu⟩
    rcases (mem_copp3PreProjectionSet_iff P _ k).1 hu with ⟨hs, hm, hdyn⟩
    exact ⟨hs, u, hm, hdyn⟩
  · rintro ⟨hs, u, hm, hdyn⟩
    exact ⟨u, (mem_copp3PreProjectionSet_iff P _ k).2 ⟨hs, hm, hdyn⟩⟩

/-- **Multi-stage one-step-exact `withExtraStateCon` bridge
(`eq:KKT_approximate_reachable_set_condition`, `sub2sec:OPP3_feasible_KKT`,
`document.tex:796-800`)**: given conservative convex stage polytopes `B_c` with
`B_c N = P.termSet`, `B_c k ⊆ copp3OneStepExactSet P (B_c (k + 1)) k`, and one-step local
inclusion `copp3OneStepExactSet P (B_c (k + 1)) k ∩ Metric.ball (xRef k) δ ⊆ B_c k`, constructs
affine constraints `rCon` satisfying `P.oneStepExactWithExtraStateCon rCon k ∩
Metric.ball (xRef k) δ ⊆ (P.withExtraStateCon rCon).backwardReachableSet k` and joint feasible-set
local exactness. -/
theorem copp3_oneStepExact_withExtraStateCon_local_exactness {N : ℕ} {ιf ιh : Fin N → Type*}
    (P : OppProgram 2 N ιf ιh)
    (B_c : Fin (N + 1) → Set (EuclideanSpace ℝ (Fin 2)))
    (xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin 2)) (uRef : Fin N → ℝ) (δ : ℝ)
    (hterm : B_c (Fin.last N) = P.termSet)
    (hne : ∀ k : Fin N, (B_c k.castSucc).Nonempty)
    (hpoly : ∀ k : Fin N, Convex.IsPolytope (B_c k.castSucc))
    (hsub : ∀ k : Fin N, B_c k.castSucc ⊆ copp3OneStepExactSet P (B_c k.succ) k)
    (hloc : ∀ k : Fin N,
      copp3OneStepExactSet P (B_c k.succ) k ∩ Metric.ball (xRef k.castSucc) δ ⊆
        B_c k.castSucc) :
    ∃ (m : Fin N → ℕ) (rCon : (k : Fin N) → EuclideanSpace ℝ (Fin 2) → Fin (m k) → ℝ),
      (∀ k i, ConvexOn ℝ Set.univ (fun x ↦ rCon k x i)) ∧
      (∀ k i x, VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ rCon k z i) x) ∧
      (∀ k : Fin N,
        P.oneStepExactWithExtraStateCon rCon k ∩ Metric.ball (xRef k.castSucc) δ ⊆
          (P.withExtraStateCon rCon).backwardReachableSet k.castSucc) ∧
      (P.withExtraStateCon rCon).feasibleSetJoint ∩ Metric.ball (jointTrajMk xRef uRef) δ =
        P.feasibleSetJoint ∩ Metric.ball (jointTrajMk xRef uRef) δ := by
  have hex : ∀ k : Fin N, ∃ (mk : ℕ) (rk : EuclideanSpace ℝ (Fin 2) → Fin mk → ℝ),
      (∀ i, ConvexOn ℝ Set.univ (fun x ↦ rk x i)) ∧
      (∀ i x, VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ rk z i) x) ∧
      B_c k.castSucc = { x | ∀ i : Fin mk, rk x i ≤ 0 } :=
    fun k ↦ exists_affineHalfspaces_of_nonempty_copp3Polytope (hne k) (hpoly k)
  choose m rCon hr_conv hr_lip hrep using hex
  have hback := backwardReachableSet_withExtraStateCon_eq_of_subset_oneStepExactSet
    P B_c rCon hterm hrep hsub
  have hloc1 : ∀ k : Fin N,
      P.oneStepExactWithExtraStateCon rCon k ∩ Metric.ball (xRef k.castSucc) δ ⊆
        (P.withExtraStateCon rCon).backwardReachableSet k.castSucc := fun k ↦ by
    rw [← copp3OneStepExactSet_withExtraStateCon_eq, hback k.succ, hback k.castSucc]
    exact hloc k
  have hjoint := withExtraStateCon_feasibleSetJoint_inter_ball_eq_of_oneStep
    P rCon (jointTrajMk xRef uRef) δ fun k ↦ by
      simpa only [jointTrajState_jointTrajMk] using hloc1 k
  exact ⟨m, rCon, hr_conv, hr_lip, hloc1, hjoint⟩

/-- **One-step `withExtraStateCon` local exactness bridge (`N = 1` or final-stage reduction)**:
given an `OppProgram 2 1 ιf ιh`, a nonempty conservative convex polytope `B_c ⊆ copp3OneStepExactSet
P P.termSet 0` satisfying `B_c ∩ Metric.ball x₀ δ = copp3OneStepExactSet P P.termSet 0 ∩
Metric.ball x₀ δ` (produced, e.g., by `copp3_earClipping_polytope_local_exactness`,
`copp3_projection_interior_merge_local_exactness`, or `copp3_polytope_ray_merge_local_exactness`),
constructs finite convex locally Lipschitz halfspace constraints `rCon` preserving both stagewise
backward reachable sets and joint feasible sets inside `Metric.ball (jointTrajMk xRef uRef) δ`. -/
theorem copp3_oneStep_withExtraStateCon_local_exactness {ιf ιh : Fin 1 → Type*}
    (P : OppProgram 2 1 ιf ιh)
    {B_c : Set (EuclideanSpace ℝ (Fin 2))} (hBc_ne : B_c.Nonempty)
    (hBc_poly : Convex.IsPolytope B_c)
    (hBc_sub : B_c ⊆ copp3OneStepExactSet P P.termSet 0)
    (xRef : Fin 2 → EuclideanSpace ℝ (Fin 2)) (uRef : Fin 1 → ℝ) (δ : ℝ)
    (hloc : B_c ∩ Metric.ball (xRef 0) δ =
      copp3OneStepExactSet P P.termSet 0 ∩ Metric.ball (xRef 0) δ) :
    ∃ (m : Fin 1 → ℕ) (rCon : (k : Fin 1) → EuclideanSpace ℝ (Fin 2) → Fin (m k) → ℝ),
      (∀ k i, ConvexOn ℝ Set.univ (fun x ↦ rCon k x i)) ∧
      (∀ k i x, VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ rCon k z i) x) ∧
      (∀ k : Fin 2, (P.withExtraStateCon rCon).backwardReachableSet k ∩ Metric.ball (xRef k) δ =
        P.backwardReachableSet k ∩ Metric.ball (xRef k) δ) ∧
      (P.withExtraStateCon rCon).feasibleSetJoint ∩ Metric.ball (jointTrajMk xRef uRef) δ =
        P.feasibleSetJoint ∩ Metric.ball (jointTrajMk xRef uRef) δ := by
  rcases exists_affineHalfspaces_of_nonempty_copp3Polytope hBc_ne hBc_poly with
    ⟨m0, r0, hr0_conv, hr0_lip, hr0_eq⟩
  let m : Fin 1 → ℕ := fun _ ↦ m0
  let rCon : (k : Fin 1) → EuclideanSpace ℝ (Fin 2) → Fin (m k) → ℝ := fun _ ↦ r0
  let BcFun : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦ if k = 0 then B_c else P.termSet
  have hback : ∀ k : Fin 2, (P.withExtraStateCon rCon).backwardReachableSet k = BcFun k :=
    backwardReachableSet_withExtraStateCon_eq_of_subset_oneStepExactSet P BcFun rCon
      (by simp [BcFun])
      (fun k ↦ by fin_cases k; simpa [BcFun, rCon] using hr0_eq)
      (fun k ↦ by fin_cases k; simpa [BcFun] using hBc_sub)
  have hback0 : P.backwardReachableSet 0 = copp3OneStepExactSet P P.termSet 0 := by
    have h := copp3OneStepExactSet_backwardReachableSet_eq P (0 : Fin 1)
    have hsuc : P.backwardReachableSet (0 : Fin 1).succ = P.termSet := by
      simpa [Fin.last] using P.backwardReachableSet_last
    rw [hsuc] at h
    exact h.symm
  have hback1 : P.backwardReachableSet 1 = P.termSet := by
    simpa [Fin.last] using P.backwardReachableSet_last
  have hloc_stages : ∀ k : Fin 2,
      (P.withExtraStateCon rCon).backwardReachableSet k ∩ Metric.ball (xRef k) δ =
        P.backwardReachableSet k ∩ Metric.ball (xRef k) δ := fun k ↦ by
    rw [hback k]
    fin_cases k
    · change B_c ∩ Metric.ball (xRef 0) δ = P.backwardReachableSet 0 ∩ Metric.ball (xRef 0) δ
      rw [hback0]; exact hloc
    · change P.termSet ∩ Metric.ball (xRef 1) δ = P.backwardReachableSet 1 ∩ Metric.ball (xRef 1) δ
      rw [hback1]
  have hjoint := withExtraStateCon_feasibleSetJoint_inter_ball_eq P rCon (jointTrajMk xRef uRef) δ
    fun k ↦ by simpa only [jointTrajState_jointTrajMk] using hloc_stages k
  exact ⟨m, rCon, fun k i ↦ hr0_conv i, fun k i x ↦ hr0_lip i x, hloc_stages, hjoint⟩

/-- **Multi-stage interior `withExtraStateCon` local exactness bridge (`N ≥ 1`)**: given an
arbitrary-horizon `P : OppProgram 2 N ιf ιh` and conservative convex stage polytopes `B_c` with
`B_c N = P.termSet`, `B_c k ⊆ copp3OneStepExactSet P (B_c (k + 1)) k`, and interior balls
`Metric.ball (xRef k) δ_k ⊆ B_c k` (established by `copp3_projection_interior_merge_local_exactness`
or `copp3_earClipping_polytope_local_exactness`), constructs stagewise affine constraints `rCon`
preserving backward reachable sets and joint feasible sets inside `Metric.ball (jointTrajMk xRef
uRef) δ`. -/
theorem copp3_interior_withExtraStateCon_local_exactness {N : ℕ} {ιf ιh : Fin N → Type*}
    (P : OppProgram 2 N ιf ιh)
    (B_c : Fin (N + 1) → Set (EuclideanSpace ℝ (Fin 2)))
    (xRef : Fin (N + 1) → EuclideanSpace ℝ (Fin 2)) (uRef : Fin N → ℝ)
    (δk : Fin (N + 1) → ℝ) (hδk : ∀ k, 0 < δk k)
    (hterm : B_c (Fin.last N) = P.termSet)
    (hpoly : ∀ k : Fin N, Convex.IsPolytope (B_c k.castSucc))
    (hsub : ∀ k : Fin N, B_c k.castSucc ⊆ copp3OneStepExactSet P (B_c k.succ) k)
    (hball : ∀ k : Fin (N + 1), Metric.ball (xRef k) (δk k) ⊆ B_c k) :
    ∃ (m : Fin N → ℕ) (rCon : (k : Fin N) → EuclideanSpace ℝ (Fin 2) → Fin (m k) → ℝ)
      (δ : ℝ), 0 < δ ∧
      (∀ k i, ConvexOn ℝ Set.univ (fun x ↦ rCon k x i)) ∧
      (∀ k i x, VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ rCon k z i) x) ∧
      (∀ k : Fin (N + 1),
        (P.withExtraStateCon rCon).backwardReachableSet k ∩ Metric.ball (xRef k) δ =
          P.backwardReachableSet k ∩ Metric.ball (xRef k) δ) ∧
      (P.withExtraStateCon rCon).feasibleSetJoint ∩ Metric.ball (jointTrajMk xRef uRef) δ =
        P.feasibleSetJoint ∩ Metric.ball (jointTrajMk xRef uRef) δ := by
  have hne : ∀ k : Fin N, (B_c k.castSucc).Nonempty := fun k ↦
    ⟨xRef k.castSucc, hball k.castSucc (Metric.mem_ball_self (hδk k.castSucc))⟩
  have hex : ∀ k : Fin N, ∃ (mk : ℕ) (rk : EuclideanSpace ℝ (Fin 2) → Fin mk → ℝ),
      (∀ i, ConvexOn ℝ Set.univ (fun x ↦ rk x i)) ∧
      (∀ i x, VariationalAnalysis.IsLocallyLipschitzAt (fun z ↦ rk z i) x) ∧
      B_c k.castSucc = { x | ∀ i : Fin mk, rk x i ≤ 0 } :=
    fun k ↦ exists_affineHalfspaces_of_nonempty_copp3Polytope (hne k) (hpoly k)
  choose m rCon hr_conv hr_lip hrep using hex
  have hback := backwardReachableSet_withExtraStateCon_eq_of_subset_oneStepExactSet
    P B_c rCon hterm hrep hsub
  have hBc_sub_exact : ∀ k : Fin (N + 1), B_c k ⊆ P.backwardReachableSet k := fun k ↦ by
    rw [← hback k]; exact OppProgram.backwardReachableSet_subset P rCon k
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δk
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun k _ ↦ hδk k
  have hδ_le : ∀ k : Fin (N + 1), δ ≤ δk k := fun k ↦ Finset.inf'_le δk (Finset.mem_univ k)
  have hloc_stages : ∀ k : Fin (N + 1),
      (P.withExtraStateCon rCon).backwardReachableSet k ∩ Metric.ball (xRef k) δ =
        P.backwardReachableSet k ∩ Metric.ball (xRef k) δ := fun k ↦ by
    rw [hback k]
    have hball_sub : Metric.ball (xRef k) δ ⊆ B_c k :=
      (Metric.ball_subset_ball (hδ_le k)).trans (hball k)
    refine Set.Subset.antisymm (Set.inter_subset_inter_left _ (hBc_sub_exact k)) ?_
    exact Set.subset_inter (Set.inter_subset_right.trans hball_sub) Set.inter_subset_right
  have hjoint := withExtraStateCon_feasibleSetJoint_inter_ball_eq P rCon (jointTrajMk xRef uRef) δ
    fun k ↦ by simpa only [jointTrajState_jointTrajMk] using hloc_stages k
  exact ⟨m, rCon, δ, hδ_pos, hr_conv, hr_lip, hloc_stages, hjoint⟩

/-- **GOPP3 KKT convergence via conservative COPP3 polytopes (`sub2sec:OPP3_feasible_KKT`,
`thm:general_KKT`, `document.tex:794-801`)**: if along a conservative DC sequence `(xSeq, uSeq)` of
a GOPP3 instance `G` (`IsGOPP G`), each iteration's extra state constraints `rCon q` cut out
conservative stage sets `B_c q` satisfying `B_c q N = (G.convexifyAt ...).termSet`, `B_c q k ⊆
copp3OneStepExactSet ...`, and uniform `δ > 0` local ball agreement with `(G.convexifyAt
...).backwardReachableSet k`, then `HasLocalReachableExactness` and all `thm:general_KKT` KKT
convergence conclusions (under `HasRefinedConvexifiedSlaterAt`, `HasMFCQ`, or `HasLICQ`) hold. -/
theorem copp3_gopp_conservative_sequence_local_exactness {N : ℕ} {ιf ιh : Fin N → Type*}
    {ιX0Ineq ιX0Eq ιXfIneq ιXfEq : Type*} {ιr : ℕ → Fin N → Type*}
    [∀ k, Fintype (ιf k)] [∀ k, Fintype (ιh k)]
    [Fintype ιX0Ineq] [Fintype ιX0Eq] [Fintype ιXfIneq] [Fintype ιXfEq]
    {G : GoppProgram 2 N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {rCon : ∀ q k, EuclideanSpace ℝ (Fin 2) → ιr q k → ℝ}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin 2)} {uSeq : ℕ → Fin N → ℝ}
    (B_c : ℕ → Fin (N + 1) → Set (EuclideanSpace ℝ (Fin 2)))
    (hG : IsGOPP G)
    (hseq : IsConservativeDcSequence G rCon xSeq uSeq)
    (hterm : ∀ q ≥ 1, B_c q (Fin.last N) = (G.convexifyAt (xSeq q) (uSeq q)).termSet)
    (hrep : ∀ q ≥ 1, ∀ k : Fin N,
      B_c q k.castSucc = { x | ∀ i : ιr q k, rCon q k x i ≤ 0 })
    (hsub : ∀ q ≥ 1, ∀ k : Fin N,
      B_c q k.castSucc ⊆
        copp3OneStepExactSet (G.convexifyAt (xSeq q) (uSeq q)) (B_c q k.succ) k)
    (hloc : ∃ δ > 0, ∀ q ≥ 1, ∀ k : Fin (N + 1),
      B_c q k ∩ Metric.ball (xSeq q k) δ =
        (G.convexifyAt (xSeq q) (uSeq q)).backwardReachableSet k ∩ Metric.ball (xSeq q k) δ) :
    HasLocalReachableExactness G rCon xSeq uSeq ∧
      (∀ q ≥ 1, G.toOppProgram.IsFeasibleTrajectory (xSeq q) (uSeq q)) ∧
      (∀ q ≥ 1, G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1)) ≤
        G.toOppProgram.totalCost (xSeq q) (uSeq q)) ∧
      (∃ zStar ∈ G.toOppProgram.feasibleSetJoint,
        MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q))) ∧
      (∀ zStar, MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)) →
        (G.HasRefinedConvexifiedSlaterAt zStar ∨ G.toNonlinearProgram.HasMFCQ zStar ∨
          G.toNonlinearProgram.HasLICQ zStar) →
        ∃ (μ : GoppEqIdx 2 N ιX0Eq ιXfEq → ℝ)
          (lam : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq → ℝ),
          G.toNonlinearProgram.IsKKTPoint zStar μ lam) := by
  rcases hloc with ⟨δ, hδ, hloc_eq⟩
  have hLRE : HasLocalReachableExactness G rCon xSeq uSeq := by
    rw [hasLocalReachableExactness_iff]
    refine ⟨δ, hδ, fun q hq k ↦ ?_⟩
    have hback := backwardReachableSet_withExtraStateCon_eq_of_subset_oneStepExactSet
      (G.convexifyAt (xSeq q) (uSeq q)) (B_c q) (rCon q) (hterm q hq) (hrep q hq) (hsub q hq) k
    rw [G.conservativeConvexifyAt_def, hback]
    exact hloc_eq q hq k
  rcases thm_kkt_approximate_reachable_set_refinedSlater hG hseq hLRE with
    ⟨hf, hc, _, hcl, hkkt⟩
  exact ⟨hLRE, hf, hc, hcl, hkkt⟩

/-- **GOPP3 KKT convergence from interior conservative COPP3 polytopes (`sub2sec:OPP3_feasible_KKT`,
`thm:general_KKT`, `document.tex:794-801`)**: when conservative stage sets `B_c q` satisfy
`B_c q N = (G.convexifyAt ...).termSet`, `B_c q k ⊆ copp3OneStepExactSet ... (B_c q (k + 1)) k`,
and uniform interior containment `Metric.ball (xSeq q k) δ ⊆ B_c q k`,
`HasLocalReachableExactness` and all `thm:general_KKT` KKT convergence conclusions (under
`HasRefinedConvexifiedSlaterAt`, `HasMFCQ`, or `HasLICQ`) follow. -/
theorem copp3_gopp_conservative_interior_local_exactness {N : ℕ} {ιf ιh : Fin N → Type*}
    {ιX0Ineq ιX0Eq ιXfIneq ιXfEq : Type*} {ιr : ℕ → Fin N → Type*}
    [∀ k, Fintype (ιf k)] [∀ k, Fintype (ιh k)]
    [Fintype ιX0Ineq] [Fintype ιX0Eq] [Fintype ιXfIneq] [Fintype ιXfEq]
    {G : GoppProgram 2 N ιf ιh ιX0Ineq ιX0Eq ιXfIneq ιXfEq}
    {rCon : ∀ q k, EuclideanSpace ℝ (Fin 2) → ιr q k → ℝ}
    {xSeq : ℕ → Fin (N + 1) → EuclideanSpace ℝ (Fin 2)} {uSeq : ℕ → Fin N → ℝ}
    (B_c : ℕ → Fin (N + 1) → Set (EuclideanSpace ℝ (Fin 2)))
    (hG : IsGOPP G)
    (hseq : IsConservativeDcSequence G rCon xSeq uSeq)
    (hterm : ∀ q ≥ 1, B_c q (Fin.last N) = (G.convexifyAt (xSeq q) (uSeq q)).termSet)
    (hrep : ∀ q ≥ 1, ∀ k : Fin N,
      B_c q k.castSucc = { x | ∀ i : ιr q k, rCon q k x i ≤ 0 })
    (hsub : ∀ q ≥ 1, ∀ k : Fin N,
      B_c q k.castSucc ⊆
        copp3OneStepExactSet (G.convexifyAt (xSeq q) (uSeq q)) (B_c q k.succ) k)
    (hball : ∃ δ > 0, ∀ q ≥ 1, ∀ k : Fin (N + 1), Metric.ball (xSeq q k) δ ⊆ B_c q k) :
    HasLocalReachableExactness G rCon xSeq uSeq ∧
      (∀ q ≥ 1, G.toOppProgram.IsFeasibleTrajectory (xSeq q) (uSeq q)) ∧
      (∀ q ≥ 1, G.toOppProgram.totalCost (xSeq (q + 1)) (uSeq (q + 1)) ≤
        G.toOppProgram.totalCost (xSeq q) (uSeq q)) ∧
      (∃ zStar ∈ G.toOppProgram.feasibleSetJoint,
        MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q))) ∧
      (∀ zStar, MapClusterPt zStar atTop (fun q ↦ jointTrajMk (xSeq q) (uSeq q)) →
        (G.HasRefinedConvexifiedSlaterAt zStar ∨ G.toNonlinearProgram.HasMFCQ zStar ∨
          G.toNonlinearProgram.HasLICQ zStar) →
        ∃ (μ : GoppEqIdx 2 N ιX0Eq ιXfEq → ℝ)
          (lam : GoppIneqIdx N ιf ιh ιX0Ineq ιXfIneq → ℝ),
          G.toNonlinearProgram.IsKKTPoint zStar μ lam) := by
  rcases hball with ⟨δ, hδ, hball_sub⟩
  refine copp3_gopp_conservative_sequence_local_exactness B_c hG hseq hterm hrep hsub
    ⟨δ, hδ, fun q hq k ↦ ?_⟩
  have hback := backwardReachableSet_withExtraStateCon_eq_of_subset_oneStepExactSet
    (G.convexifyAt (xSeq q) (uSeq q)) (B_c q) (rCon q) (hterm q hq) (hrep q hq) (hsub q hq) k
  have hsub_exact : B_c q k ⊆ (G.convexifyAt (xSeq q) (uSeq q)).backwardReachableSet k := by
    rw [← hback]
    exact OppProgram.backwardReachableSet_subset (G.convexifyAt (xSeq q) (uSeq q)) (rCon q) k
  exact Set.Subset.antisymm (Set.inter_subset_inter_left _ hsub_exact)
    (Set.subset_inter (Set.inter_subset_right.trans (hball_sub q hq k)) Set.inter_subset_right)

end StageBridges

/-! ### 4. Concrete Joint Witness for Ear-Clipping Local Exactness -/

section ConcreteEarWitness

/-- Non-vacuous witness instantiating `earClipping_preserves_local_exactness` and
`disjoint_convexHull_triple_ball_of_sep` on a 2D pentagon clipped down to `[0, 1]^2` while
preserving exact intersection with `Metric.ball !₂[1/4, 1/2] (1/4)`. -/
theorem concrete_pentagon_earClipping_local_exactness :
    let v00 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let v10 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let v2h : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1 / 2]
    let v11 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let v01 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let V0 : Finset (EuclideanSpace ℝ (Fin 2)) := {v00, v10, v2h, v11, v01}
    let V1 : Finset (EuclideanSpace ℝ (Fin 2)) := {v00, v10, v11, v01}
    let xRef : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 2]
    (V1 : Set (EuclideanSpace ℝ (Fin 2))) ⊆ V0 ∧
    convexHull ℝ (V1 : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.ball xRef (1 / 4) =
      convexHull ℝ (V0 : Set (EuclideanSpace ℝ (Fin 2))) ∩ Metric.ball xRef (1 / 4) := by
  intro v00 v10 v2h v11 v01 V0 V1 xRef
  have hne : ∀ u ∈ V1, u ≠ v2h := fun u hu h ↦ by
    have hx := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp only [V1, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> norm_num [v00, v10, v11, v01, v2h] at hx
  have hV1 : V0.erase v2h = V1 := by
    ext u; simp only [V0, V1, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun hu ↦ ⟨hne u (by simpa [V1] using hu), by tauto⟩⟩
    rintro ⟨hu, rfl | rfl | rfl | rfl | rfl⟩ <;> simp_all
  let l0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    ({ toFun := fun x ↦ x.ofLp 0
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ).toContinuousLinearMap
  have hl0_norm : ‖l0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound l0 zero_le_one fun x ↦ by
    have hsq : |x.ofLp 0| ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg (x.ofLp 1)]
    rw [one_mul]; exact (Real.norm_eq_abs (x.ofLp 0)).trans_le
      (by nlinarith [abs_nonneg (x.ofLp 0), norm_nonneg x])
  let V : Fin 2 → Finset (EuclideanSpace ℝ (Fin 2)) := fun k ↦ if k = 0 then V0 else V1
  have hV0 : V (0 : Fin 1).castSucc = V0 := rfl
  have hdisj : Disjoint (convexHull ℝ ({v10, v2h, v11} : Set (EuclideanSpace ℝ (Fin 2))))
      (Metric.ball xRef (1 / 4)) := by
    refine disjoint_convexHull_triple_ball_of_sep (-l0) (b := -1)
      (by change -(v10.ofLp 0) ≤ -1; norm_num [v10])
      (by change -(v2h.ofLp 0) ≤ -1; norm_num [v2h])
      (by change -(v11.ofLp 0) ≤ -1; norm_num [v11]) ?_
      (by change -1 < -(xRef.ofLp 0); norm_num [xRef])
    have hnx : ‖-l0‖ ≤ 1 := by simpa [norm_neg] using hl0_norm
    change -1 + (1 / 4 : ℝ) * ‖-l0‖ ≤ -(xRef.ofLp 0)
    simp only [xRef, Matrix.cons_val_zero]; nlinarith
  refine earClipping_preserves_local_exactness 1 V (fun _ ↦ v2h) (fun _ ↦ v10)
    (fun _ ↦ v11) (fun _ ↦ l0) (fun _ ↦ 1) xRef (1 / 4)
    (fun m ↦ by rw [Subsingleton.elim m 0]; simpa [V] using hV1.symm)
    (fun m ↦ by rw [Subsingleton.elim m 0]; simp [V, V0])
    (fun m ↦ by rw [Subsingleton.elim m 0, hV0, hV1]; simp [V1])
    (fun m ↦ by rw [Subsingleton.elim m 0, hV0, hV1]; simp [V1])
    (fun _ ↦ by change v10.ofLp 0 = 1; norm_num [v10])
    (fun _ ↦ by change v11.ofLp 0 = 1; norm_num [v11])
    (fun _ ↦ by change (1 : ℝ) < v2h.ofLp 0; norm_num [v2h])
    (fun m u hu ↦ by
      rw [Subsingleton.elim m 0, hV0, hV1] at hu
      simp only [V1, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact ⟨3 / 2, by norm_num, 1 / 2, by norm_num, by
          ext i; fin_cases i <;> simp [v00, v2h, v10, v11] <;> norm_num⟩
      · exact ⟨1, by norm_num, 0, by norm_num, by ext i; fin_cases i <;> simp [v10, v2h, v11]⟩
      · exact ⟨0, by norm_num, 1, by norm_num, by ext i; fin_cases i <;> simp [v11, v2h, v10]⟩
      · exact ⟨1 / 2, by norm_num, 3 / 2, by norm_num, by
          ext i; fin_cases i <;> simp [v01, v2h, v10, v11] <;> norm_num⟩)
    (fun _ ↦ hdisj)

end ConcreteEarWitness

/-! ### 5. Section 5.2.2 (Fig. 6): Searching-Based 1D/2D LP Vertex Traversal -/

section SearchingVertexTraversal

private lemma orthogonal_eq_smul_of_perp_two {n d v : EuclideanSpace ℝ (Fin 2)}
    (hn : n ≠ 0) (hd : d ≠ 0) (hnd : ⟪n, d⟫_ℝ = 0) (hnv : ⟪n, v⟫_ℝ = 0) :
    ∃ t : ℝ, v = t • d := by
  have hsq_pos : ∀ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 → 0 < w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 :=
    fun w hw ↦ lt_of_le_of_ne (by positivity) fun h0 ↦ hw (by
      have h00 : w.ofLp 0 = 0 ∧ w.ofLp 1 = 0 := ⟨by nlinarith, by nlinarith⟩
      ext i; fin_cases i <;> simp [h00.1, h00.2])
  have hn_sq := hsq_pos n hn; have hd_sq := hsq_pos d hd
  have hnd' : n.ofLp 0 * d.ofLp 0 + n.ofLp 1 * d.ofLp 1 = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm] using hnd
  have hnv' : n.ofLp 0 * v.ofLp 0 + n.ofLp 1 * v.ofLp 1 = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm] using hnv
  have hdet : v.ofLp 0 * d.ofLp 1 - v.ofLp 1 * d.ofLp 0 = 0 := by
    have h0 : n.ofLp 0 * (v.ofLp 0 * d.ofLp 1 - v.ofLp 1 * d.ofLp 0) = 0 := by
      linear_combination d.ofLp 1 * hnv' - v.ofLp 1 * hnd'
    have h1 : n.ofLp 1 * (v.ofLp 0 * d.ofLp 1 - v.ofLp 1 * d.ofLp 0) = 0 := by
      linear_combination -d.ofLp 0 * hnv' + v.ofLp 0 * hnd'
    rcases mul_eq_zero.1 h0 with hn0 | h
    · exact (mul_eq_zero.1 h1).resolve_left fun hn1 ↦ by
        rw [hn0, hn1] at hn_sq; norm_num at hn_sq
    · exact h
  refine ⟨(v.ofLp 0 * d.ofLp 0 + v.ofLp 1 * d.ofLp 1) / (d.ofLp 0 ^ 2 + d.ofLp 1 ^ 2), ?_⟩
  ext i; fin_cases i
  · change v.ofLp 0 = _ * d.ofLp 0; field_simp [hd_sq.ne']; linear_combination d.ofLp 1 * hdet
  · change v.ofLp 1 = _ * d.ofLp 1; field_simp [hd_sq.ne']; linear_combination -d.ofLp 0 * hdet

/-- **Fig. 6(b) 1D edge LP segment containment (`sub2sec:backward_set_copp3_clip`,
`document.tex:784`)**: moving from `(x_i, u_i) ∈ copp3PreProjectionSet P BNext k` along a 3D edge
direction `(d, c)` up to feasible `tStar ≥ 0` keeps the 3D segment in `copp3PreProjectionSet`
and its 2D projection in `copp3OneStepExactSet` (`\widehat{\mathcal{B}}_{\text{e}k}`). -/
theorem copp3_searchAlongLine_segment_subset {N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram 2 N ιf ιh} (hcopp : IsCOPP P)
    {BNext : Set (EuclideanSpace ℝ (Fin 2))} (hB_conv : Convex ℝ BNext) (k : Fin N)
    {x_i d : EuclideanSpace ℝ (Fin 2)} {u_i c tStar : ℝ} (htStar : 0 ≤ tStar)
    (h0 : (x_i, u_i) ∈ copp3PreProjectionSet P BNext k)
    (h1 : (x_i + tStar • d, u_i + tStar * c) ∈ copp3PreProjectionSet P BNext k) :
    ∀ t ∈ Set.Icc (0 : ℝ) tStar,
      (x_i + t • d, u_i + t * c) ∈ copp3PreProjectionSet P BNext k ∧
        x_i + t • d ∈ copp3OneStepExactSet P BNext k := fun t ht ↦ by
  have h3d : (x_i + t • d, u_i + t * c) ∈ copp3PreProjectionSet P BNext k := by
    rcases eq_or_lt_of_le htStar with rfl | htStar_pos
    · simpa [le_antisymm ht.2 ht.1] using h0
    · let s : ℝ := t / tStar
      have hcomb := (convex_copp3PreProjectionSet hcopp hB_conv k) h0 h1
        (sub_nonneg.2 ((div_le_one htStar_pos).2 ht.2)) (div_nonneg ht.1 htStar_pos.le)
        (sub_add_cancel 1 s)
      have heq : (1 - s) • (x_i, u_i) + s • (x_i + tStar • d, u_i + tStar * c) =
          (x_i + t • d, u_i + t * c) := Prod.ext
        (by change (1 - s) • x_i + s • (x_i + tStar • d) = x_i + t • d
            dsimp only [s]; rw [smul_add, smul_smul, div_mul_cancel₀ _ htStar_pos.ne']; module)
        (by change (1 - s) * u_i + s * (u_i + tStar * c) = u_i + t * c
            dsimp only [s]; field_simp [htStar_pos.ne']; ring)
      rwa [← heq]
  exact ⟨h3d, (mem_copp3OneStepExactSet_iff P BNext k).2 ⟨u_i + t * c, h3d⟩⟩

/-- **Fig. 6(c) existence of a 2D plane LP maximizer**: under `HasSmoothCompactAssumptions P` and
closed `BNext`, given `(x_i, u_i) ∈ copp3PreProjectionSet P BNext k` and `d ≠ 0`, the lifted 2D
slice `{(t, u) | (x_i + t • d, u) ∈ copp3PreProjectionSet}` attains its max `tStar ≥ 0`. -/
theorem copp3_searchAlongPlane_exists_maximizer {N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram 2 N ιf ιh} (hsm : HasSmoothCompactAssumptions P)
    {BNext : Set (EuclideanSpace ℝ (Fin 2))} (hB : IsClosed BNext) (k : Fin N)
    {x_i d : EuclideanSpace ℝ (Fin 2)} (hd : d ≠ 0) {u_i : ℝ}
    (h0 : (x_i, u_i) ∈ copp3PreProjectionSet P BNext k) :
    ∃ tStar uStar : ℝ, 0 ≤ tStar ∧
      (x_i + tStar • d, uStar) ∈ copp3PreProjectionSet P BNext k ∧
      ∀ t u : ℝ, (x_i + t • d, u) ∈ copp3PreProjectionSet P BNext k → t ≤ tStar := by
  let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun p ↦ (x_i + p.1 • d, p.2)
  let S : Set (ℝ × ℝ) := φ ⁻¹' copp3PreProjectionSet P BNext k
  have hpre_cpt := isCompact_copp3PreProjectionSet hsm hB k
  have hS_closed : IsClosed S := hpre_cpt.isClosed.preimage
    ((continuous_const.add (continuous_fst.smul continuous_const)).prodMk continuous_snd)
  obtain ⟨R, hR⟩ := hpre_cpt.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2) × ℝ)
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hS_bdd : Bornology.IsBounded S := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).2
      ⟨max ((R + ‖x_i‖) / ‖d‖) R, fun p hp ↦ ?_⟩
    have hp_ball := hR hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hp_ball
    have hx_le : ‖x_i + p.1 • d‖ ≤ R := (le_max_left _ _).trans hp_ball
    have ht_le : ‖p.1‖ ≤ (R + ‖x_i‖) / ‖d‖ := by
      have h2 := norm_sub_le (x_i + p.1 • d) x_i
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h2
      rw [Real.norm_eq_abs, le_div_iff₀ hd_pos]; linarith
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le (ht_le.trans (le_max_left _ _))
      (((le_max_right _ _).trans hp_ball).trans (le_max_right _ _))
  have h0S : (0, u_i) ∈ S := by simpa [S, φ] using h0
  obtain ⟨⟨tStar, uStar⟩, hmem, hmax⟩ := (Metric.isCompact_of_isClosed_isBounded
    hS_closed hS_bdd).exists_isMaxOn ⟨(0, u_i), h0S⟩ continuous_fst.continuousOn
  exact ⟨tStar, uStar, hmax h0S, hmem, fun t u htu ↦ hmax (show (t, u) ∈ S from htu)⟩

/-- **Fig. 6(c) 2D plane LP ray exactness and extreme-vertex property
(`sub2sec:backward_set_copp3_clip`, `document.tex:784`)**: solving `(tStar, uStar) ∈ argmax { t |
(x_i + t • d, u) ∈ \widetilde{\mathcal{B}}_k }` yields the exact ray segment `[x_i, x_i + tStar •
d]` in `\widehat{\mathcal{B}}_{\text{e}k}`, and if `d ≠ 0` is orthogonal to a nonzero supporting
normal `n` at `x_i`, then `x_i + tStar • d` is an extreme point of `copp3OneStepExactSet P BNext
k`. -/
theorem copp3_searchAlongPlane_ray_and_extreme {N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram 2 N ιf ιh} (hcopp : IsCOPP P)
    {BNext : Set (EuclideanSpace ℝ (Fin 2))} (hB_conv : Convex ℝ BNext) (k : Fin N)
    {x_i d : EuclideanSpace ℝ (Fin 2)} {u_i tStar uStar : ℝ} (htStar : 0 ≤ tStar)
    (h0 : (x_i, u_i) ∈ copp3PreProjectionSet P BNext k)
    (h1 : (x_i + tStar • d, uStar) ∈ copp3PreProjectionSet P BNext k)
    (hmax : ∀ t u : ℝ, (x_i + t • d, u) ∈ copp3PreProjectionSet P BNext k → t ≤ tStar) :
    (copp3OneStepExactSet P BNext k ∩ { x | ∃ t ≥ (0 : ℝ), x = x_i + t • d } =
      { x | ∃ t ∈ Set.Icc (0 : ℝ) tStar, x = x_i + t • d }) ∧
    (d ≠ 0 → ∀ n : EuclideanSpace ℝ (Fin 2), n ≠ 0 →
      (∀ x ∈ copp3OneStepExactSet P BNext k, ⟪n, x⟫_ℝ ≤ ⟪n, x_i⟫_ℝ) →
      ⟪n, d⟫_ℝ = 0 →
      x_i + tStar • d ∈ (copp3OneStepExactSet P BNext k).extremePoints ℝ) := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) tStar, x_i + t • d ∈ copp3OneStepExactSet P BNext k := by
    intro t ht
    rcases eq_or_lt_of_le htStar with rfl | htStar_pos
    · exact (mem_copp3OneStepExactSet_iff P BNext k).2
        ⟨u_i, by simpa [le_antisymm ht.2 ht.1] using h0⟩
    · let s : ℝ := t / tStar
      have hcomb := (convex_copp3PreProjectionSet hcopp hB_conv k) h0 h1
        (sub_nonneg.2 ((div_le_one htStar_pos).2 ht.2)) (div_nonneg ht.1 htStar_pos.le)
        (sub_add_cancel 1 s)
      have heq_x : (1 - s) • x_i + s • (x_i + tStar • d) = x_i + t • d := by
        dsimp only [s]; rw [smul_add, smul_smul, div_mul_cancel₀ _ htStar_pos.ne']; module
      refine (mem_copp3OneStepExactSet_iff P BNext k).2 ⟨(1 - s) * u_i + s * uStar, ?_⟩
      rwa [← heq_x]
  refine ⟨ext fun x ↦ ⟨?_, ?_⟩, fun hd n hn hsupp hnd ↦ ?_⟩
  · rintro ⟨hx, t, ht0, rfl⟩
    rcases (mem_copp3OneStepExactSet_iff P BNext k).1 hx with ⟨u, hu⟩
    exact ⟨t, ⟨ht0, hmax t u hu⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨hseg t ht, t, ht.1, rfl⟩
  · rw [mem_extremePoints]
    refine ⟨hseg tStar ⟨htStar, le_rfl⟩, fun y₁ hy₁ y₂ hy₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    have hnx : ⟪n, x_i + tStar • d⟫_ℝ = ⟪n, x_i⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right, hnd, mul_zero, add_zero]
    have hny₁ := hsupp y₁ hy₁; have hny₂ := hsupp y₂ hy₂
    have hna : a * ⟪n, y₁⟫_ℝ + b * ⟪n, y₂⟫_ℝ = ⟪n, x_i⟫_ℝ := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb, hnx]
    have hdiff : a * (⟪n, y₁⟫_ℝ - ⟪n, x_i⟫_ℝ) + b * (⟪n, y₂⟫_ℝ - ⟪n, x_i⟫_ℝ) = 0 := by
      linear_combination hna - ⟪n, x_i⟫_ℝ * hab
    obtain ⟨t₁, ht₁_eq⟩ := orthogonal_eq_smul_of_perp_two (v := y₁ - x_i) hn hd hnd
      (by rw [inner_sub_right]; nlinarith)
    obtain ⟨t₂, ht₂_eq⟩ := orthogonal_eq_smul_of_perp_two (v := y₂ - x_i) hn hd hnd
      (by rw [inner_sub_right]; nlinarith)
    have hy₁_eq : y₁ = x_i + t₁ • d := eq_add_of_sub_eq' ht₁_eq
    have hy₂_eq : y₂ = x_i + t₂ • d := eq_add_of_sub_eq' ht₂_eq
    rcases (mem_copp3OneStepExactSet_iff P BNext k).1 (hy₁_eq ▸ hy₁) with ⟨u₁, hu₁⟩
    rcases (mem_copp3OneStepExactSet_iff P BNext k).1 (hy₂_eq ▸ hy₂) with ⟨u₂, hu₂⟩
    have ht₁_le := hmax t₁ u₁ hu₁; have ht₂_le := hmax t₂ u₂ hu₂
    have hsmul0 : (a * t₁ + b * t₂ - tStar) • d = 0 := by
      have heq : a • y₁ + b • y₂ = x_i + (a * t₁ + b * t₂) • d := by
        rw [hy₁_eq, hy₂_eq, smul_add, smul_add, smul_smul, smul_smul]
        calc (a • x_i + (a * t₁) • d) + (b • x_i + (b * t₂) • d)
            = (a + b) • x_i + (a * t₁ + b * t₂) • d := by rw [add_smul, add_smul]; abel
          _ = x_i + (a * t₁ + b * t₂) • d := by rw [hab, one_smul]
      have hsub := congrArg (fun z ↦ z - (x_i + tStar • d)) (heq ▸ hcomb)
      rwa [sub_self, show (x_i + (a * t₁ + b * t₂) • d) - (x_i + tStar • d) =
        (a * t₁ + b * t₂ - tStar) • d by rw [sub_smul]; abel] at hsub
    have ht_eq : a * t₁ + b * t₂ = tStar := by
      rcases smul_eq_zero.1 hsmul0 with hzero | hdz
      · linarith
      · exact False.elim (hd hdz)
    exact ⟨by rw [hy₁_eq, (by nlinarith : t₁ = tStar)],
      by rw [hy₂_eq, (by nlinarith : t₂ = tStar)]⟩

/-- **Fig. 6(b)-(c) edge-face equivalence**: when every feasible lift `(x_i + t • d, u)` along
`0 ≤ t` satisfies `u = u_i + t * c`, any 1D edge LP maximizer `tStar ≥ 0` yields a 2D plane LP
maximizer `(tStar, u_i + tStar * c)`. -/
theorem copp3_searchAlongLine_eq_searchAlongPlane_of_edge {N : ℕ} {ιf : Fin N → Type*}
    {ιh : Fin N → Type*} {P : OppProgram 2 N ιf ιh}
    {BNext : Set (EuclideanSpace ℝ (Fin 2))} {k : Fin N}
    {x_i d : EuclideanSpace ℝ (Fin 2)} {u_i c tStar : ℝ} (htStar : 0 ≤ tStar)
    (h1 : (x_i + tStar • d, u_i + tStar * c) ∈ copp3PreProjectionSet P BNext k)
    (hmax1 : ∀ t : ℝ, (x_i + t • d, u_i + t * c) ∈ copp3PreProjectionSet P BNext k → t ≤ tStar)
    (hedge : ∀ t ≥ (0 : ℝ), ∀ u : ℝ,
      (x_i + t • d, u) ∈ copp3PreProjectionSet P BNext k → u = u_i + t * c) :
    (x_i + tStar • d, u_i + tStar * c) ∈ copp3PreProjectionSet P BNext k ∧
      ∀ t u : ℝ, (x_i + t • d, u) ∈ copp3PreProjectionSet P BNext k → t ≤ tStar :=
  ⟨h1, fun t u hmem ↦ by
    by_cases ht0 : 0 ≤ t
    · exact hmax1 t ((hedge t ht0 u hmem) ▸ hmem)
    · linarith⟩

end SearchingVertexTraversal

end Papers.arxiv_2605_19089

end
