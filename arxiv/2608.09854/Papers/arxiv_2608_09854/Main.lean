module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Bose, Jean Lou de Carufel, Anil
   Maheshwari, Bobby Miraftab, Michiel Smid, Leonidas Theocharous, "On the Spanning Ratio of the
   Greedy Triangulation for Convex Point Sets", arXiv:2608.09854,
   https://arxiv.org/abs/2608.09854. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09854.BoundedAngle
public import Papers.arxiv_2608_09854.Sweeps

import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Main Theorem: Spanning Ratio of the Greedy Triangulation for Convex Point Sets

Formalizes **Theorem 1 (`thm:main`)** of `arXiv:2608.09854` (*On the Spanning Ratio of the Greedy
Triangulation for Convex Point Sets*): for every finite planar point set `P` in convex position,
every greedy triangulation `T` of `P` is a `κ`-spanner with

`κ = 6 + 72/17 + √2 + 2√(9 + 144/289) < 17.814 < 18`.

Also includes a concrete non-degenerate joint non-vacuity witness on the unit square
`{(0, 0), (1, 0), (1, 1), (0, 1)}`.

## Main results

* `greedyTriangulation_spanning_ratio` (**Theorem 1**, `thm:main`): `IsTSpanner P T kappaGT`.
* `greedyTriangulation_is_eighteen_spanner` (**Theorem 1**, `< 18` corollary): `IsTSpanner P T 18`.
* `unitSquare_nonvacuity_witness`: non-degenerate 4-point convex-position witness instantiating
  Theorem 1, `exists_isGreedyOrder`, and `exists_ccwPolygon`.
-/

public section

namespace Papers.arxiv_2608_09854

open Set

/-- **Theorem 1 (`thm:main`)**: For every finite planar point set `P` in convex position and every
greedy edge ordering `L` of `P`, the greedy triangulation `T = greedyTriangulation P L` is a
`κ`-spanner with `κ = 6 + 72/17 + √2 + 2√(9 + 144/289) < 17.814`. -/
theorem greedyTriangulation_spanning_ratio {P : Finset Point}
    (hP : EuclideanGeometry.IsInConvexPosition P) {L : List (Sym2 Point)}
    (hL : IsGreedyOrder P L) :
    IsTSpanner P (greedyTriangulation P L) kappaGT := by
  rw [isTSpanner_iff]
  intro u hu v hv
  refine ⟨greedyTriangulation_reachable hP hL hu hv, ?_⟩
  have hκ_gt1 : 1 < kappaGT := one_lt_kappaGT
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hcard : P.card ≤ 2
    · -- At most 2 points in `P`, so `u, v` is the unique non-diagonal segment of `P`.
      have hadj : (greedyTriangulation P L).Adj u v := by
        refine mem_greedyTriangulation_of_not_cross_any hL hu hv huv fun p hp q hq hpq hne ↦ ?_
        exfalso
        have hPeq : P = {u, v} := by
          have hsub : ({u, v} : Finset Point) ⊆ P := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hu
            · rw [Finset.mem_singleton.mp hx']; exact hv
          have hcard2 : ({u, v} : Finset Point).card = 2 := Finset.card_pair huv
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        rw [hPeq] at hp hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact hpq rfl
        · exact hne rfl
        · exact hne Sym2.eq_swap
        · exact hpq rfl
      have hd := graphDist_le_of_adj hadj
      nlinarith [dist_nonneg (x := u) (y := v)]
    · have h3 : 3 ≤ P.card := by omega
      obtain ⟨C⟩ := exists_ccwPolygon hP h3
      set i := C.idx u hu
      set j := C.idx v hv
      have hui : C.pt i = u := C.pt_idx hu
      have hvj : C.pt j = v := C.pt_idx hv
      have hij : i ≠ j := fun h ↦ huv (by rw [← hui, ← hvj, h])
      have hdist_pos : 0 < dist u v := dist_pos.mpr huv
      have h4_lt_κ : (4 : ℝ) < kappaGT := by
        rw [kappaGT_eq]
        have h1 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
        have h2 : 0 ≤ Real.sqrt (9 + 144 / 289 : ℝ) := Real.sqrt_nonneg _
        linarith
      -- Case 1: `∠ u ≤ 2π / 3` or `∠ v ≤ 2π / 3` → Corollary 1 (`< 4 |uv|`).
      by_cases hi_ang : C.interiorAngle i ≤ 2 * Real.pi / 3
      · have hcor := (C.graphDist_le_of_angle_le_two_thirds_pi hL i j hi_ang).2 hij
        rw [hui, hvj] at hcor
        nlinarith
      · by_cases hj_ang : C.interiorAngle j ≤ 2 * Real.pi / 3
        · have hcor := (C.graphDist_le_of_angle_le_two_thirds_pi hL j i hj_ang).2 hij.symm
          rw [hui, hvj, graphDist_symm, dist_comm] at hcor
          nlinarith
        · -- Case 2: Apply Lemma 2 (`lem:rectangle`).
          rcases C.hullPath_le_sqrt290_or_exists_rigidMotion_rect i j with
              (hccw | hcw) | ⟨Φ, hmid, hstrip⟩
          · have h1 := C.graphDist_le_ccwHullPath hL i j
            rw [hui, hvj] at h1 hccw
            nlinarith [sqrt_290_lt_kappaGT]
          · have h1 := C.graphDist_le_cwHullPath hL i j
            rw [hui, hvj] at h1 hcw
            nlinarith [sqrt_290_lt_kappaGT]
          · -- Outcome (2): transfer to the normalized frame via `Φ`.
            classical
            set P' := P.image Φ.apply
            set L' := L.map (Sym2.map Φ.apply)
            set C' := C.mapRigidMotion Φ
            have hcard_eq : P'.card = P.card :=
              Finset.card_image_of_injective P Φ.apply_injective
            set i' : Fin P'.card := Fin.cast hcard_eq.symm i
            set j' : Fin P'.card := Fin.cast hcard_eq.symm j
            have hi'_pt : C'.pt i' = Φ.apply u := by
              rw [C.mapRigidMotion_pt Φ i']; simp [i', hui]
            have hj'_pt : C'.pt j' = Φ.apply v := by
              rw [C.mapRigidMotion_pt Φ j']; simp [j', hvj]
            have hL' : IsGreedyOrder P' L' :=
              isGreedyOrder_map Φ.apply_injective Φ.dist_apply hL
            have hdist_inv : dist (C'.pt i') (C'.pt j') = dist u v := by
              rw [hi'_pt, hj'_pt, Φ.dist_apply]
            have hgdist_inv :
                graphDist (greedyTriangulation P' L') (C'.pt i') (C'.pt j') =
                  graphDist (greedyTriangulation P L) u v := by
              rw [hi'_pt, hj'_pt]
              exact (greedyTriangulation_reachable_and_graphDist_map
                Φ.apply_inv_apply Φ.inv_apply_apply Φ.dist_apply Φ.segmentsCross_apply u v).2
            rw [← hgdist_inv, ← hdist_inv]
            by_cases hccw_le : chainLength (C'.ccwHullPath i' j') ≤
                kappaGT * dist (C'.pt i') (C'.pt j')
            · exact (C'.graphDist_le_ccwHullPath hL' i' j').trans hccw_le
            · by_cases hcw_le : chainLength (C'.cwHullPath i' j') ≤
                  kappaGT * dist (C'.pt i') (C'.pt j')
              · exact (C'.graphDist_le_cwHullPath hL' i' j').trans hcw_le
              · -- Neither hull path has length `≤ κ L`: apply Lemma 3 → Lemma 8 → Lemma 4.
                have hmid' : C'.pt i' + C'.pt j' = 0 := by
                  rw [hi'_pt, hj'_pt, ← hui, ← hvj]; exact hmid
                have hstrip' : ∀ z ∈ convexHull ℝ (P' : Set Point),
                    |z 0| ≤ 3 * dist (C'.pt i') (C'.pt j') →
                      |z 1| ≤ (12 / 17 : ℝ) * dist (C'.pt i') (C'.pt j') := by
                  intro z hz hzx
                  rw [hdist_inv, ← hui, ← hvj] at hzx ⊢
                  rw [Finset.coe_image] at hz
                  exact hstrip z hz hzx
                obtain ⟨cfg⟩ := C'.local_chains_of_rectangle hmid' hstrip'
                  (not_le.mp hccw_le) (not_le.mp hcw_le)
                have hbr : cfg.HasBridge L' := cfg.exists_bridge hL'
                have hbd := cfg.graphDist_le_kappaGT_of_bridge hL' hbr
                rwa [cfg.L_eq] at hbd

/-- **Theorem 1 (`thm:main`, `< 18` bound)**: Every greedy triangulation of a finite planar point
set in convex position is an `18`-spanner. -/
theorem greedyTriangulation_is_eighteen_spanner {P : Finset Point}
    (hP : EuclideanGeometry.IsInConvexPosition P) {L : List (Sym2 Point)}
    (hL : IsGreedyOrder P L) :
    IsTSpanner P (greedyTriangulation P L) 18 := by
  rw [isTSpanner_iff]
  intro u hu v hv
  obtain ⟨hreach, hle⟩ := (isTSpanner_iff P _ kappaGT).mp
    (greedyTriangulation_spanning_ratio hP hL) u hu v hv
  refine ⟨hreach, le_trans hle ?_⟩
  exact mul_le_mul_of_nonneg_right kappaGT_lt_eighteen.le dist_nonneg

/-! ### Non-degenerate intended-domain joint non-vacuity witness -/

private lemma notMem_convexHull_of_linear_sep {S : Set Point} {p : Point} (a b c : ℝ)
    (hS : ∀ q ∈ S, c ≤ a * q 0 + b * q 1) (hp : a * p 0 + b * p 1 < c) :
    p ∉ convexHull ℝ S := by
  intro hmem
  have hconv : Convex ℝ {q : Point | c ≤ a * q 0 + b * q 1} := by
    intro x hx y hy r s hr hs hrs
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : a * (r * x 0 + s * y 0) + b * (r * x 1 + s * y 1) =
        r * (a * x 0 + b * x 1) + s * (a * y 0 + b * y 1) := by ring
    have h2 : r * c ≤ r * (a * x 0 + b * x 1) := mul_le_mul_of_nonneg_left hx hr
    have h3 : s * c ≤ s * (a * y 0 + b * y 1) := mul_le_mul_of_nonneg_left hy hs
    have h4 : r * c + s * c = c := by rw [← add_mul, hrs, one_mul]
    linarith
  have hsub : S ⊆ {q : Point | c ≤ a * q 0 + b * q 1} := fun q hq ↦ hS q hq
  have hle : c ≤ a * p 0 + b * p 1 := convexHull_min hsub hconv hmem
  linarith

/-- Concrete non-degenerate joint non-vacuity witness: the unit square
`{(0, 0), (1, 0), (1, 1), (0, 1)}` has cardinality `4 ≥ 3`, lies in convex position, admits a
greedy edge ordering `L`, and satisfies Theorem 1 (`IsTSpanner` with `kappaGT` and `18`). -/
theorem unitSquare_nonvacuity_witness :
    ∃ (P : Finset Point) (L : List (Sym2 Point)),
      P.card = 4 ∧ EuclideanGeometry.IsInConvexPosition P ∧ IsGreedyOrder P L ∧
      Nonempty (CCWPolygon P) ∧
      IsTSpanner P (greedyTriangulation P L) kappaGT ∧
      IsTSpanner P (greedyTriangulation P L) 18 := by
  let p0 : Point := mkPt 0 0
  let p1 : Point := mkPt 1 0
  let p2 : Point := mkPt 1 1
  let p3 : Point := mkPt 0 1
  let P : Finset Point := {p0, p1, p2, p3}
  have h01 : p0 ≠ p1 := fun h ↦ by
    have := congrArg (fun p : Point ↦ p 0) h; simp [p0, p1] at this
  have h02 : p0 ≠ p2 := fun h ↦ by
    have := congrArg (fun p : Point ↦ p 0) h; simp [p0, p2] at this
  have h03 : p0 ≠ p3 := fun h ↦ by
    have := congrArg (fun p : Point ↦ p 1) h; simp [p0, p3] at this
  have h12 : p1 ≠ p2 := fun h ↦ by
    have := congrArg (fun p : Point ↦ p 1) h; simp [p1, p2] at this
  have h13 : p1 ≠ p3 := fun h ↦ by
    have := congrArg (fun p : Point ↦ p 0) h; simp [p1, p3] at this
  have h23 : p2 ≠ p3 := fun h ↦ by
    have := congrArg (fun p : Point ↦ p 0) h; simp [p2, p3] at this
  have hcard : P.card = 4 := by
    simp only [P, Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
      Finset.mem_singleton, not_or, h01, h02, h03, h12, h13, h23, not_false_eq_true, and_self]
  have hconv : EuclideanGeometry.IsInConvexPosition P := by
    rw [EuclideanGeometry.isInConvexPosition_iff]
    intro x hx
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine notMem_convexHull_of_linear_sep 1 1 1 (fun q hq ↦ ?_) (by simp [p0])
      rcases hq with ⟨hqP, hqne⟩
      simp only [P, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hqP
      rcases hqP with rfl | rfl | rfl | rfl
      · exact (hqne rfl).elim
      · simp [p1]
      · simp [p2]
      · simp [p3]
    · refine notMem_convexHull_of_linear_sep (-1) 1 0 (fun q hq ↦ ?_) (by simp [p1])
      rcases hq with ⟨hqP, hqne⟩
      simp only [P, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hqP
      rcases hqP with rfl | rfl | rfl | rfl
      · simp [p0]
      · exact (hqne rfl).elim
      · simp [p2]
      · simp [p3]
    · refine notMem_convexHull_of_linear_sep (-1) (-1) (-1) (fun q hq ↦ ?_) (by simp [p2])
      rcases hq with ⟨hqP, hqne⟩
      simp only [P, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hqP
      rcases hqP with rfl | rfl | rfl | rfl
      · simp [p0]
      · simp [p1]
      · exact (hqne rfl).elim
      · simp [p3]
    · refine notMem_convexHull_of_linear_sep 1 (-1) 0 (fun q hq ↦ ?_) (by simp [p3])
      rcases hq with ⟨hqP, hqne⟩
      simp only [P, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hqP
      rcases hqP with rfl | rfl | rfl | rfl
      · simp [p0]
      · simp [p1]
      · simp [p2]
      · exact (hqne rfl).elim
  obtain ⟨L, hL⟩ := exists_isGreedyOrder P
  exact ⟨P, L, hcard, hconv, hL, exists_ccwPolygon hconv (by omega),
    greedyTriangulation_spanning_ratio hconv hL,
    greedyTriangulation_is_eighteen_spanner hconv hL⟩

end Papers.arxiv_2608_09854
