module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Abdelkader, David M. Mount, "Convex
   Approximation and the Hilbert Geometry", arXiv:2607.28885, https://arxiv.org/abs/2607.28885,
   DOI: https://doi.org/10.1137/1.9781611977936.2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28885.HilbertErosion

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Module

/-!
# Halfspace-Representation Pruning and Hilbert-Metric Stability

This module implements Stage 1 of the constructive preprocessing pipeline for Lemma 4.5
(`apm-construction.lem`) and Theorem 1.1 (`main.thm`) of Abdelkader and Mount,
*"Convex Approximation and the Hilbert Geometry"* (`arXiv:2607.28885`).

Given a `γ`-canonical convex polytope `K ⊆ ℝᵈ` specified as the intersection of `n` closed
halfspaces `H`, we project normalized outer normals onto the `2d` facets of the `L∞` unit cube
`[-1, 1]ᵈ`, bucket them into a grid of side `h_grid = ε / (16 d)`, retain the tightest offset per
nonempty bucket plus `2d` box halfspaces, and scale offsets by `(1 + ε / (4γ))⁻¹`. The resulting
pruned polytope `K'` is defined by `M = O_d(1 / ε^{d-1})` unit-normal halfspaces and satisfies:

1. `(1 - ε / (4γ)) • K ⊆ K' ⊆ K`
2. `K'` is `((7 / 8) * γ)`-canonical
3. `K_ε ⊆ K'_{ε'}` with `γ' = (7 / 8) * γ` and `ε' = (7 / 16) * ε`
4. `d_{K'}(p, q) ≤ d_K(p, q) + log (8 / 7)` for all `p, q ∈ K_ε`.

## Main definitions

* `Papers.arxiv_2607_28885.Halfspace`
* `Papers.arxiv_2607_28885.polytopeOfHalfspaces`
* `Papers.arxiv_2607_28885.pruneHalfspaces`
* `Papers.arxiv_2607_28885.prunedConvexBody`

## Main results

* `Papers.arxiv_2607_28885.pruneHalfspaces_length_le`
* `Papers.arxiv_2607_28885.smul_subset_polytopeOfHalfspaces_pruned`
* `Papers.arxiv_2607_28885.polytopeOfHalfspaces_pruned_subset`
* `Papers.arxiv_2607_28885.isCanonicalForm_prunedConvexBody`
* `Papers.arxiv_2607_28885.erosion_subset_prunedConvexBody_erosion`
* `Papers.arxiv_2607_28885.hilbertDist_prunedConvexBody_le`
-/

public section

namespace Papers.arxiv_2607_28885

open Metric Set Topology
open scoped Pointwise

/-! ### Halfspace Representation of Convex Polytopes -/

/-- A closed halfspace `{ x ∈ ℝᵈ | ⟪normal, x⟫ ≤ offset }`. -/
@[ext]
structure Halfspace (d : ℕ) where
  /-- Outward normal vector of the halfspace. -/
  normal : EuclideanSpace ℝ (Fin d)
  /-- Right-hand-side offset bound in `⟪normal, x⟫ ≤ offset`. -/
  offset : ℝ

/-- The convex polytope defined as the intersection of a list of closed halfspaces. -/
def polytopeOfHalfspaces {d : ℕ} (H : List (Halfspace d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  { x | ∀ h ∈ H, inner ℝ h.normal x ≤ h.offset }

theorem mem_polytopeOfHalfspaces_iff {d : ℕ} {H : List (Halfspace d)}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ polytopeOfHalfspaces H ↔ ∀ h ∈ H, inner ℝ h.normal x ≤ h.offset :=
  Iff.rfl

theorem convex_polytopeOfHalfspaces {d : ℕ} (H : List (Halfspace d)) :
    Convex ℝ (polytopeOfHalfspaces H) := by
  intro x hx y hy a b ha hb hab h hh
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h1 := mul_le_mul_of_nonneg_left (hx h hh) ha
  have h2 := mul_le_mul_of_nonneg_left (hy h hh) hb
  have hsum : a * h.offset + b * h.offset = h.offset := by
    calc a * h.offset + b * h.offset = (a + b) * h.offset := by ring
      _ = h.offset := by rw [hab, one_mul]
  linarith

theorem isClosed_polytopeOfHalfspaces {d : ℕ} (H : List (Halfspace d)) :
    IsClosed (polytopeOfHalfspaces H) := by
  have heq : polytopeOfHalfspaces H =
      ⋂ h ∈ { h : Halfspace d | h ∈ H }, { x | inner ℝ h.normal x ≤ h.offset } := by
    ext x; simp [polytopeOfHalfspaces]
  rw [heq]
  exact isClosed_biInter fun h _ =>
    isClosed_le (continuous_const.inner continuous_id) continuous_const

/-! ### Cube-Facet Direction Bucketing -/

/-- Map `Fin (d - 1)` onto the `d - 1` coordinates of `Fin d` distinct from `i`. -/
private def otherIdx {d : ℕ} (i : Fin d) (j : Fin (d - 1)) : Fin d :=
  if h : j.1 < i.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩

private theorem exists_otherIdx_eq {d : ℕ} {i k : Fin d} (hk : k ≠ i) :
    ∃ j : Fin (d - 1), otherIdx i j = k := by
  have hne : k.1 ≠ i.1 := fun h => hk (Fin.ext h)
  by_cases hlt : k.1 < i.1
  · refine ⟨⟨k.1, by omega⟩, ?_⟩
    simp [otherIdx, hlt]
  · refine ⟨⟨k.1 - 1, by omega⟩, ?_⟩
    have hge : ¬ k.1 - 1 < i.1 := by omega
    simp only [otherIdx, hge, ↓reduceDIte]
    exact Fin.ext (by dsimp; omega)

/-- Bucket key type: facet coordinate `i ∈ Fin d`, sign `s ∈ Bool`, and `d - 1` grid indices
in `Fin (m + 1)`. Total number of buckets is `2 * d * (m + 1)^(d - 1)`. -/
abbrev BucketKey (d m : ℕ) := Fin d × Bool × (Fin (d - 1) → Fin (m + 1))

theorem card_bucketKey (d m : ℕ) :
    Fintype.card (BucketKey d m) = d * (2 * (m + 1) ^ (d - 1)) := by
  simp [BucketKey, Fintype.card_prod]

/-- Facet coordinate maximizing `|u_k|` for `u : ℝᵈ` (`1 ≤ d`). -/
private noncomputable def maxCoord {d : ℕ} (hd : 1 ≤ d)
    (u : EuclideanSpace ℝ (Fin d)) : Fin d :=
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  (Finset.univ.exists_max_image (fun k => |u.ofLp k|) hne).choose

private theorem abs_le_maxCoord {d : ℕ} (hd : 1 ≤ d) (u : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    |u.ofLp k| ≤ |u.ofLp (maxCoord hd u)| :=
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  (Finset.univ.exists_max_image (fun j => |u.ofLp j|) hne).choose_spec.2 k (Finset.mem_univ k)

private theorem maxCoord_abs_pos {d : ℕ} (hd : 1 ≤ d) {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) : 0 < |u.ofLp (maxCoord hd u)| := by
  by_contra hle
  push Not at hle
  have h0 : |u.ofLp (maxCoord hd u)| = 0 := le_antisymm hle (abs_nonneg _)
  have hu0 : u = 0 := by
    ext k
    have hk := abs_le_maxCoord hd u k
    rw [h0] at hk
    exact abs_eq_zero.1 (le_antisymm hk (abs_nonneg _))
  rw [hu0, norm_zero] at hu
  norm_num at hu

/-- Project a unit vector `u` onto the `L∞` unit cube facet and quantize its remaining `d - 1`
coordinates into grid cells of width `h_grid`. -/
private noncomputable def unitCubeBucket {d : ℕ} (hd : 1 ≤ d) (h_grid : ℝ) (m : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) : BucketKey d m :=
  let i := maxCoord hd u
  let s := decide (0 ≤ u.ofLp i)
  let v := |u.ofLp i|⁻¹ • u
  let coords : Fin (d - 1) → Fin (m + 1) := fun j =>
    ⟨min m (Nat.floor ((v.ofLp (otherIdx i j) + 1) / h_grid)),
      Nat.lt_succ_of_le (min_le_left _ _)⟩
  (i, s, coords)

/-- Elementary unit-sphere chord bound: if `‖v‖ ≥ 1` and `‖v'‖ ≥ 1`, then
`‖‖v‖⁻¹ • v - ‖v'‖⁻¹ • v'‖ ≤ 2 * ‖v - v'‖`. -/
private theorem norm_normalize_sub_le {d : ℕ} {v v' : EuclideanSpace ℝ (Fin d)}
    (hv : 1 ≤ ‖v‖) (hv' : 1 ≤ ‖v'‖) :
    ‖‖v‖⁻¹ • v - ‖v'‖⁻¹ • v'‖ ≤ 2 * ‖v - v'‖ := by
  have hv0 : 0 < ‖v‖ := by linarith
  have hv'0 : 0 < ‖v'‖ := by linarith
  have hsplit : ‖v‖⁻¹ • v - ‖v'‖⁻¹ • v' =
      ‖v‖⁻¹ • (v - v') + ((‖v'‖ - ‖v‖) / (‖v‖ * ‖v'‖)) • v' := by
    have hcoeff : ‖v‖⁻¹ - ‖v'‖⁻¹ = (‖v'‖ - ‖v‖) / (‖v‖ * ‖v'‖) := by
      field_simp [hv0.ne', hv'0.ne']
    calc ‖v‖⁻¹ • v - ‖v'‖⁻¹ • v'
        = ‖v‖⁻¹ • (v - v') + (‖v‖⁻¹ - ‖v'‖⁻¹) • v' := by module
      _ = ‖v‖⁻¹ • (v - v') + ((‖v'‖ - ‖v‖) / (‖v‖ * ‖v'‖)) • v' := by rw [hcoeff]
  rw [hsplit]
  have htri := norm_add_le (‖v‖⁻¹ • (v - v')) (((‖v'‖ - ‖v‖) / (‖v‖ * ‖v'‖)) • v')
  have h1 : ‖‖v‖⁻¹ • (v - v')‖ ≤ ‖v - v'‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hv0.le)]
    have hinv : ‖v‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv
    nlinarith [norm_nonneg (v - v')]
  have h2 : ‖((‖v'‖ - ‖v‖) / (‖v‖ * ‖v'‖)) • v'‖ ≤ ‖v - v'‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hv0 hv'0)]
    have heq : |‖v'‖ - ‖v‖| / (‖v‖ * ‖v'‖) * ‖v'‖ = |‖v'‖ - ‖v‖| / ‖v‖ := by
      field_simp [hv0.ne', hv'0.ne']
    rw [heq]
    have hlip : |‖v'‖ - ‖v‖| ≤ ‖v - v'‖ := by
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le v v'
    have hdiv : |‖v'‖ - ‖v‖| / ‖v‖ ≤ |‖v'‖ - ‖v‖| :=
      div_le_self (abs_nonneg _) hv
    exact hdiv.trans hlip
  linarith

/-- Two unit vectors falling in the same cube-facet bucket are within Euclidean distance
`2 * √d * h_grid`. -/
private theorem norm_sub_le_of_bucket_eq {d : ℕ} (hd : 1 ≤ d) {h_grid : ℝ} {m : ℕ}
    (hh : 0 < h_grid) (hm : 2 / h_grid ≤ (m : ℝ))
    {u u' : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    (heq : unitCubeBucket hd h_grid m u = unitCubeBucket hd h_grid m u') :
    ‖u - u'‖ ≤ 2 * Real.sqrt d * h_grid := by
  have hi_eq : maxCoord hd u = maxCoord hd u' := congrArg Prod.fst heq
  have hs_eq : decide (0 ≤ u.ofLp (maxCoord hd u)) = decide (0 ≤ u'.ofLp (maxCoord hd u')) :=
    congrArg (fun p => p.2.1) heq
  set i := maxCoord hd u
  set v := |u.ofLp i|⁻¹ • u
  set v' := |u'.ofLp i|⁻¹ • u'
  have hpos_u : 0 < |u.ofLp i| := maxCoord_abs_pos hd hu
  have hpos_u' : 0 < |u'.ofLp i| := by rw [hi_eq]; exact maxCoord_abs_pos hd hu'
  have hv_norm_ge : 1 ≤ ‖v‖ := by
    have hcoord : |v.ofLp i| = 1 := by
      change |(|u.ofLp i|)⁻¹ * u.ofLp i| = 1
      rw [abs_mul, abs_of_pos (inv_pos.2 hpos_u), inv_mul_cancel₀ hpos_u.ne']
    have hsq : (v.ofLp i) ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq v]
      simpa [Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (f := fun k => ‖v.ofLp k‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hle := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg v)] at hle
    linarith
  have hv'_norm_ge : 1 ≤ ‖v'‖ := by
    have hcoord : |v'.ofLp i| = 1 := by
      change |(|u'.ofLp i|)⁻¹ * u'.ofLp i| = 1
      rw [abs_mul, abs_of_pos (inv_pos.2 hpos_u'), inv_mul_cancel₀ hpos_u'.ne']
    have hsq : (v'.ofLp i) ^ 2 ≤ ‖v'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq v']
      simpa [Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (f := fun k => ‖v'.ofLp k‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hle := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg v')] at hle
    linarith
  have hv_unit : ‖v‖⁻¹ • v = u := by
    have hnv : ‖v‖ = |u.ofLp i|⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos_u.le), hu, mul_one]
    rw [hnv, inv_inv, smul_smul, mul_inv_cancel₀ hpos_u.ne', one_smul]
  have hv'_unit : ‖v'‖⁻¹ • v' = u' := by
    have hnv : ‖v'‖ = |u'.ofLp i|⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos_u'.le), hu', mul_one]
    rw [hnv, inv_inv, smul_smul, mul_inv_cancel₀ hpos_u'.ne', one_smul]
  have hcoord_diff : ∀ k : Fin d, |v.ofLp k - v'.ofLp k| ≤ h_grid := by
    intro k
    by_cases hki : k = i
    · rw [hki]
      have hsame : v.ofLp i = v'.ofLp i := by
        change |u.ofLp i|⁻¹ * u.ofLp i = |u'.ofLp i|⁻¹ * u'.ofLp i
        rw [← hi_eq] at hs_eq
        by_cases hpos : 0 ≤ u.ofLp i
        · have hpos' : 0 ≤ u'.ofLp i :=
            of_decide_eq_true (hs_eq.symm.trans (decide_eq_true hpos))
          rw [abs_of_nonneg hpos, abs_of_nonneg hpos',
            inv_mul_cancel₀ (abs_pos.1 hpos_u), inv_mul_cancel₀ (abs_pos.1 hpos_u')]
        · have hneg : u.ofLp i < 0 := lt_of_not_ge hpos
          have hneg' : u'.ofLp i < 0 := by
            by_contra hge; push Not at hge
            have h1 := decide_eq_true hge
            rw [← hs_eq] at h1
            exact hpos (of_decide_eq_true h1)
          rw [abs_of_neg hneg, abs_of_neg hneg', inv_neg, neg_mul,
            inv_mul_cancel₀ hneg.ne, inv_neg, neg_mul, inv_mul_cancel₀ hneg'.ne]
      rw [hsame, sub_self, abs_zero]
      exact hh.le
    · obtain ⟨j, rfl⟩ := exists_otherIdx_eq hki
      have hbd_v : |v.ofLp (otherIdx i j)| ≤ 1 := by
        change |(|u.ofLp i|)⁻¹ * u.ofLp (otherIdx i j)| ≤ 1
        rw [abs_mul, abs_of_pos (inv_pos.2 hpos_u)]
        exact (inv_mul_le_one₀ hpos_u).2 (abs_le_maxCoord hd u _)
      have hbd_v' : |v'.ofLp (otherIdx i j)| ≤ 1 := by
        change |(|u'.ofLp i|)⁻¹ * u'.ofLp (otherIdx i j)| ≤ 1
        rw [abs_mul, abs_of_pos (inv_pos.2 hpos_u')]
        rw [hi_eq] at hpos_u' ⊢
        exact (inv_mul_le_one₀ hpos_u').2 (abs_le_maxCoord hd u' _)
      have hq1_nn : 0 ≤ (v.ofLp (otherIdx i j) + 1) / h_grid :=
        div_nonneg (by linarith [(abs_le.1 hbd_v).1]) hh.le
      have hq2_nn : 0 ≤ (v'.ofLp (otherIdx i j) + 1) / h_grid :=
        div_nonneg (by linarith [(abs_le.1 hbd_v').1]) hh.le
      have hq1_le : (v.ofLp (otherIdx i j) + 1) / h_grid ≤ (m : ℝ) :=
        (div_le_div_of_nonneg_right (by linarith [(abs_le.1 hbd_v).2]) hh.le).trans hm
      have hq2_le : (v'.ofLp (otherIdx i j) + 1) / h_grid ≤ (m : ℝ) :=
        (div_le_div_of_nonneg_right (by linarith [(abs_le.1 hbd_v').2]) hh.le).trans hm
      have hfl1_le : Nat.floor ((v.ofLp (otherIdx i j) + 1) / h_grid) ≤ m :=
        Nat.floor_le_of_le hq1_le
      have hfl2_le : Nat.floor ((v'.ofLp (otherIdx i j) + 1) / h_grid) ≤ m :=
        Nat.floor_le_of_le hq2_le
      have hc_eq : (unitCubeBucket hd h_grid m u).2.2 j =
          (unitCubeBucket hd h_grid m u').2.2 j := by rw [heq]
      have hval_eq := congrArg Fin.val hc_eq
      dsimp only [unitCubeBucket] at hval_eq
      rw [← hi_eq] at hval_eq
      change min m (Nat.floor ((v.ofLp (otherIdx i j) + 1) / h_grid)) =
          min m (Nat.floor ((v'.ofLp (otherIdx i j) + 1) / h_grid)) at hval_eq
      rw [min_eq_right hfl1_le, min_eq_right hfl2_le] at hval_eq
      set q := Nat.floor ((v.ofLp (otherIdx i j) + 1) / h_grid)
      have h1a : (q : ℝ) ≤ (v.ofLp (otherIdx i j) + 1) / h_grid := Nat.floor_le hq1_nn
      have h1b : (v.ofLp (otherIdx i j) + 1) / h_grid < (q : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2a : (q : ℝ) ≤ (v'.ofLp (otherIdx i j) + 1) / h_grid := by
        rw [hval_eq]; exact Nat.floor_le hq2_nn
      have h2b : (v'.ofLp (otherIdx i j) + 1) / h_grid < (q : ℝ) + 1 := by
        rw [hval_eq]; exact Nat.lt_floor_add_one _
      have hdiff_q : |(v.ofLp (otherIdx i j) - v'.ofLp (otherIdx i j)) / h_grid| ≤ 1 := by
        have hrew : (v.ofLp (otherIdx i j) - v'.ofLp (otherIdx i j)) / h_grid =
            (v.ofLp (otherIdx i j) + 1) / h_grid - (v'.ofLp (otherIdx i j) + 1) / h_grid := by
          ring
        rw [hrew, abs_le]
        constructor <;> linarith
      rw [abs_div, abs_of_pos hh, div_le_one hh] at hdiff_q
      exact hdiff_q
  have hv_dist : ‖v - v'‖ ≤ Real.sqrt d * h_grid := by
    have hsq : ‖v - v'‖ ^ 2 ≤ (Real.sqrt d * h_grid) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq (v - v'), mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      calc ∑ k : Fin d, ‖(v - v').ofLp k‖ ^ 2
          ≤ ∑ _k : Fin d, h_grid ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hk : ‖(v - v').ofLp k‖ = |v.ofLp k - v'.ofLp k| := rfl
            rw [hk]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcoord_diff k) 2
        _ = (d : ℝ) * h_grid ^ 2 := by simp [Finset.sum_const]
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hrt
  calc ‖u - u'‖ = ‖‖v‖⁻¹ • v - ‖v'‖⁻¹ • v'‖ := by rw [hv_unit, hv'_unit]
    _ ≤ 2 * ‖v - v'‖ := norm_normalize_sub_le hv_norm_ge hv'_norm_ge
    _ ≤ 2 * (Real.sqrt d * h_grid) := by gcongr
    _ = 2 * Real.sqrt d * h_grid := by ring

/-! ### Stage 1 Halfspace Pruner -/

/-- The `2d` scaled coordinate-box halfspaces `±e_j · x ≤ (1 + δ)⁻¹ * (1 / 2)`. -/
private noncomputable def boxHalfspaces (d : ℕ) (δ : ℝ) : List (Halfspace d) :=
  (List.finRange d).flatMap fun j =>
    [⟨EuclideanSpace.single j (1 : ℝ), (1 + δ)⁻¹ * (1 / 2)⟩,
     ⟨-(EuclideanSpace.single j (1 : ℝ)), (1 + δ)⁻¹ * (1 / 2)⟩]

private theorem boxHalfspaces_length (d : ℕ) (δ : ℝ) :
    (boxHalfspaces d δ).length = 2 * d := by
  unfold boxHalfspaces
  rw [List.length_flatMap]
  simp [List.sum_replicate, mul_comm]

/-- Prune a halfspace list `H` (defining a `γ`-canonical convex body `K ⊆ ℝᵈ`, `1 ≤ d`) to at most
`2d + 2d * (⌈32 d / ε⌉ + 1)^{d - 1}` unit-normal halfspaces defining `K'` with
`(1 - ε / (4γ)) • K ⊆ K' ⊆ K`. -/
noncomputable def pruneHalfspaces {d : ℕ} (hd : 1 ≤ d) (γ ε : ℝ)
    (H : List (Halfspace d)) : List (Halfspace d) := by
  classical
  let δ : ℝ := ε / (4 * γ)
  let h_grid : ℝ := ε / (16 * (d : ℝ))
  let m : ℕ := Nat.ceil (2 / h_grid)
  let H_nz : Finset (Halfspace d) := H.toFinset.filter (fun h => h.normal ≠ 0)
  let bucketOf : Halfspace d → BucketKey d m := fun h =>
    unitCubeBucket hd h_grid m (‖h.normal‖⁻¹ • h.normal)
  let kept : List (Halfspace d) :=
    (Finset.univ : Finset (BucketKey d m)).toList.filterMap fun key =>
      let cell := H_nz.filter (fun h => bucketOf h = key)
      if hne : cell.Nonempty then
        let hbest := (cell.exists_min_image (fun h => ‖h.normal‖⁻¹ * h.offset) hne).choose
        some ⟨‖hbest.normal‖⁻¹ • hbest.normal, (1 + δ)⁻¹ * (‖hbest.normal‖⁻¹ * hbest.offset)⟩
      else
        none
  exact boxHalfspaces d δ ++ kept

private theorem norm_euclideanSpace_single_one {d : ℕ} (j : Fin d) :
    ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_eq_single j]
    · simp [EuclideanSpace.single]
    · intro b _ hb; simp [EuclideanSpace.single, hb]
    · intro h; exact absurd (Finset.mem_univ j) h
  nlinarith [norm_nonneg (EuclideanSpace.single j (1 : ℝ))]

theorem pruneHalfspaces_length_le {d : ℕ} (hd : 1 ≤ d) {γ ε : ℝ}
    (H : List (Halfspace d)) :
    (pruneHalfspaces hd γ ε H).length ≤
      2 * d + 2 * d * (Nat.ceil (2 / (ε / (16 * (d : ℝ)))) + 1) ^ (d - 1) := by
  unfold pruneHalfspaces
  dsimp only
  rw [List.length_append, boxHalfspaces_length]
  apply Nat.add_le_add_left
  refine (List.length_filterMap_le _ _).trans ?_
  rw [Finset.length_toList, Finset.card_univ, card_bucketKey]
  exact le_of_eq (by ring)

/-- Every halfspace produced by `pruneHalfspaces` has unit Euclidean normal (`‖h.normal‖ = 1`). -/
theorem pruneHalfspaces_norm_eq_one {d : ℕ} (hd : 1 ≤ d) {γ ε : ℝ}
    {H : List (Halfspace d)} {h : Halfspace d} (hh : h ∈ pruneHalfspaces hd γ ε H) :
    ‖h.normal‖ = 1 := by
  classical
  unfold pruneHalfspaces at hh
  dsimp only at hh
  rcases List.mem_append.1 hh with hbox | hkept
  · unfold boxHalfspaces at hbox
    rcases List.mem_flatMap.1 hbox with ⟨j, _, hj⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact norm_euclideanSpace_single_one j
    · rw [norm_neg]; exact norm_euclideanSpace_single_one j
  · rcases List.mem_filterMap.1 hkept with ⟨key, _, hsome⟩
    split_ifs at hsome with hne
    simp only [Option.some.injEq] at hsome
    subst hsome
    set cell := (H.toFinset.filter (fun h => h.normal ≠ 0)).filter
      (fun h => unitCubeBucket hd (ε / (16 * (d : ℝ)))
        (Nat.ceil (2 / (ε / (16 * (d : ℝ))))) (‖h.normal‖⁻¹ • h.normal) = key)
    set hbest := (cell.exists_min_image (fun h => ‖h.normal‖⁻¹ * h.offset) hne).choose
    have hbest_mem := (cell.exists_min_image (fun h => ‖h.normal‖⁻¹ * h.offset) hne).choose_spec.1
    have hne0 : hbest.normal ≠ 0 := (Finset.mem_filter.1 (Finset.mem_filter.1 hbest_mem).1).2
    have hpos : 0 < ‖hbest.normal‖ := norm_pos_iff.2 hne0
    change ‖‖hbest.normal‖⁻¹ • hbest.normal‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']

/-- Inner containment `(1 - ε / (4γ)) • K ⊆ polytopeOfHalfspaces (pruneHalfspaces hd γ ε H)`. -/
theorem smul_subset_polytopeOfHalfspaces_pruned {d : ℕ} (hd : 1 ≤ d) {γ ε : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} {H : List (Halfspace d)}
    (hK : IsCanonicalForm γ K) (hKH : (K : Set _) = polytopeOfHalfspaces H)
    (hε0 : 0 < ε) (hε : 2 * ε < γ) :
    (1 - ε / (4 * γ)) • (K : Set (EuclideanSpace ℝ (Fin d))) ⊆
      polytopeOfHalfspaces (pruneHalfspaces hd γ ε H) := by
  classical
  have hγ := hK.γ_pos
  set δ : ℝ := ε / (4 * γ)
  have hδ0 : 0 < δ := div_pos hε0 (by positivity)
  have h1pδ : 0 < 1 + δ := by linarith
  have hinv_sub : (1 + δ)⁻¹ • (K : Set (EuclideanSpace ℝ (Fin d))) ⊆
      polytopeOfHalfspaces (pruneHalfspaces hd γ ε H) := by
    rintro _ ⟨x, hxK, rfl⟩ h hh
    unfold pruneHalfspaces at hh
    dsimp only at hh
    rcases List.mem_append.1 hh with hbox | hkept
    · unfold boxHalfspaces at hbox
      rcases List.mem_flatMap.1 hbox with ⟨j, _, hj⟩
      have hx_norm : ‖x‖ ≤ 1 / 2 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hK.subset_closedBall hxK
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · rw [real_inner_smul_right]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 h1pδ.le)
        calc inner ℝ (EuclideanSpace.single j (1 : ℝ)) x
            ≤ ‖EuclideanSpace.single j (1 : ℝ)‖ * ‖x‖ := real_inner_le_norm _ _
          _ = ‖x‖ := by rw [norm_euclideanSpace_single_one, one_mul]
          _ ≤ 1 / 2 := hx_norm
      · rw [real_inner_smul_right]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 h1pδ.le)
        calc inner ℝ (-(EuclideanSpace.single j (1 : ℝ))) x
            ≤ ‖-(EuclideanSpace.single j (1 : ℝ))‖ * ‖x‖ := real_inner_le_norm _ _
          _ = ‖x‖ := by rw [norm_neg, norm_euclideanSpace_single_one, one_mul]
          _ ≤ 1 / 2 := hx_norm
    · rcases List.mem_filterMap.1 hkept with ⟨key, _, hsome⟩
      split_ifs at hsome with hne
      simp only [Option.some.injEq] at hsome
      subst hsome
      set cell := (H.toFinset.filter (fun h' => h'.normal ≠ 0)).filter
        (fun h' => unitCubeBucket hd (ε / (16 * (d : ℝ)))
          (Nat.ceil (2 / (ε / (16 * (d : ℝ))))) (‖h'.normal‖⁻¹ • h'.normal) = key)
      set hbest := (cell.exists_min_image (fun h' => ‖h'.normal‖⁻¹ * h'.offset) hne).choose
      have hbest_mem :=
        (cell.exists_min_image (fun h' => ‖h'.normal‖⁻¹ * h'.offset) hne).choose_spec.1
      have hbest_H : hbest ∈ H :=
        List.mem_toFinset.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hbest_mem).1).1
      have hbest_le : inner ℝ hbest.normal x ≤ hbest.offset := by
        rw [hKH] at hxK; exact hxK hbest hbest_H
      change inner ℝ (‖hbest.normal‖⁻¹ • hbest.normal) ((1 + δ)⁻¹ • x) ≤
        (1 + δ)⁻¹ * (‖hbest.normal‖⁻¹ * hbest.offset)
      rw [real_inner_smul_left, real_inner_smul_right]
      have h1 : ‖hbest.normal‖⁻¹ * inner ℝ hbest.normal x ≤ ‖hbest.normal‖⁻¹ * hbest.offset :=
        mul_le_mul_of_nonneg_left hbest_le (inv_nonneg.2 (norm_nonneg _))
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 h1pδ.le)
      linarith
  rintro _ ⟨x, hxK, rfl⟩
  have h1mδ_pos : 0 ≤ 1 - δ := by
    dsimp [δ]; rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hcoef : (1 - δ) * (1 + δ) ≤ 1 := by nlinarith [sq_nonneg δ]
  have hscaled_K : ((1 - δ) * (1 + δ)) • x ∈ (K : Set _) := by
    simpa using K.convex hxK hK.zero_mem
      (mul_nonneg h1mδ_pos h1pδ.le) (sub_nonneg.2 hcoef) (by ring)
  have heq : (1 - δ) • x = (1 + δ)⁻¹ • (((1 - δ) * (1 + δ)) • x) := by
    rw [smul_smul]; congr 1; field_simp [h1pδ.ne']
  change (1 - δ) • x ∈ _
  rw [heq]
  exact hinv_sub ⟨_, hscaled_K, rfl⟩

/-- Outer containment `polytopeOfHalfspaces (pruneHalfspaces hd γ ε H) ⊆ K`. -/
theorem polytopeOfHalfspaces_pruned_subset {d : ℕ} (hd : 1 ≤ d) {γ ε : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} {H : List (Halfspace d)}
    (hK : IsCanonicalForm γ K) (hKH : (K : Set _) = polytopeOfHalfspaces H)
    (hε0 : 0 < ε) (hε : 2 * ε < γ) :
    polytopeOfHalfspaces (pruneHalfspaces hd γ ε H) ⊆ (K : Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  have hγ := hK.γ_pos
  set δ : ℝ := ε / (4 * γ)
  set h_grid : ℝ := ε / (16 * (d : ℝ))
  set m : ℕ := Nat.ceil (2 / h_grid)
  have hδ0 : 0 < δ := div_pos hε0 (by positivity)
  have hδ_lt : δ < 1 / 8 := by
    dsimp [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h1pδ : 0 < 1 + δ := by linarith
  have hh_pos : 0 < h_grid := by
    have : (0 : ℝ) < d := Nat.cast_pos.2 hd
    dsimp [h_grid]; positivity
  have hm_ge : 2 / h_grid ≤ (m : ℝ) := Nat.le_ceil _
  intro x hx'
  rw [hKH]
  intro h hh
  by_cases h0 : h.normal = 0
  · have hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈ polytopeOfHalfspaces H := by
      rw [← hKH]; exact hK.zero_mem
    have h0le := hzero h hh
    rw [h0, inner_zero_left] at h0le ⊢
    exact h0le
  · -- First bound `‖x‖ ≤ √d / 2` from the `2d` box halfspaces in `pruneHalfspaces`.
    have hx_norm : ‖x‖ ≤ Real.sqrt d / 2 := by
      have hcoord : ∀ j : Fin d, |x.ofLp j| ≤ 1 / 2 := by
        intro j
        have hpos_mem : (⟨EuclideanSpace.single j (1 : ℝ), (1 + δ)⁻¹ * (1 / 2)⟩ : Halfspace d) ∈
            pruneHalfspaces hd γ ε H := by
          unfold pruneHalfspaces
          apply List.mem_append_left
          unfold boxHalfspaces
          exact List.mem_flatMap.2 ⟨j, List.mem_finRange j, by simp [δ]⟩
        have hneg_mem : (⟨-(EuclideanSpace.single j (1 : ℝ)), (1 + δ)⁻¹ * (1 / 2)⟩ : Halfspace d) ∈
            pruneHalfspaces hd γ ε H := by
          unfold pruneHalfspaces
          apply List.mem_append_left
          unfold boxHalfspaces
          exact List.mem_flatMap.2 ⟨j, List.mem_finRange j, by simp [δ]⟩
        have hp := hx' _ hpos_mem
        have hn := hx' _ hneg_mem
        have hinv_le1 : (1 + δ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        have hip : inner ℝ (EuclideanSpace.single j (1 : ℝ)) x = x.ofLp j := by
          simp [EuclideanSpace.inner_single_left]
        have hin : inner ℝ (-(EuclideanSpace.single j (1 : ℝ))) x = -x.ofLp j := by
          rw [inner_neg_left, hip]
        rw [hip] at hp
        rw [hin] at hn
        rw [abs_le]
        constructor <;> linarith
      have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt d / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq x, div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
        calc ∑ j : Fin d, ‖x.ofLp j‖ ^ 2
            ≤ ∑ _j : Fin d, (1 / 2 : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hj : ‖x.ofLp j‖ = |x.ofLp j| := rfl
              rw [hj]
              exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
          _ = (d : ℝ) / 2 ^ 2 := by simp [Finset.sum_const]; ring
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq (by positivity)] at hrt
    -- Normalize `(h.normal, h.offset)` to `(u, β)` with `‖u‖ = 1` and `β ≥ γ / 2`.
    have hnorm_pos : 0 < ‖h.normal‖ := norm_pos_iff.2 h0
    set u : EuclideanSpace ℝ (Fin d) := ‖h.normal‖⁻¹ • h.normal
    set β : ℝ := ‖h.normal‖⁻¹ * h.offset
    have hu_unit : ‖u‖ = 1 := by
      dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
    have hβ_ge : γ / 2 ≤ β := by
      have hy_K : ((γ / 2) • u) ∈ (K : Set _) := by
        apply hK.closedBall_subset
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hu_unit,
          Real.norm_of_nonneg (half_pos hγ).le, mul_one]
      rw [hKH] at hy_K
      have hle := hy_K h hh
      rw [real_inner_smul_right] at hle
      have hu_in : inner ℝ h.normal u = ‖h.normal‖ := by
        dsimp [u]
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
          ← mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', one_mul]
      rw [hu_in] at hle
      have := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hnorm_pos.le)
      dsimp [β]
      have hlhs : ‖h.normal‖⁻¹ * (γ / 2 * ‖h.normal‖) = γ / 2 := by field_simp [hnorm_pos.ne']
      linarith
    -- Locate the bucket representative `hbest` for `key = unitCubeBucket hd h_grid m u`.
    set key := unitCubeBucket hd h_grid m u
    have hkept_exists : ∃ hbest ∈ H, hbest.normal ≠ 0 ∧
        unitCubeBucket hd h_grid m (‖hbest.normal‖⁻¹ • hbest.normal) = key ∧
        ‖hbest.normal‖⁻¹ * hbest.offset ≤ β ∧
        (⟨‖hbest.normal‖⁻¹ • hbest.normal,
          (1 + δ)⁻¹ * (‖hbest.normal‖⁻¹ * hbest.offset)⟩ : Halfspace d) ∈
            pruneHalfspaces hd γ ε H := by
      unfold pruneHalfspaces
      dsimp only
      let _ := Classical.decEq (Halfspace d)
      set H_nz' := H.toFinset.filter (fun h' => h'.normal ≠ 0)
      set cell' := H_nz'.filter
        (fun h' => unitCubeBucket hd h_grid m (‖h'.normal‖⁻¹ • h'.normal) = key)
      have hh_c : h ∈ cell' := Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨List.mem_toFinset.2 hh, h0⟩, rfl⟩
      have hne' : cell'.Nonempty := ⟨h, hh_c⟩
      set hbest := (cell'.exists_min_image (fun h' => ‖h'.normal‖⁻¹ * h'.offset) hne').choose
      have hspec := (cell'.exists_min_image (fun h' => ‖h'.normal‖⁻¹ * h'.offset) hne').choose_spec
      refine ⟨hbest, List.mem_toFinset.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hspec.1).1).1,
        (Finset.mem_filter.1 (Finset.mem_filter.1 hspec.1).1).2,
        (Finset.mem_filter.1 hspec.1).2, hspec.2 h hh_c, ?_⟩
      apply List.mem_append_right
      refine List.mem_filterMap.2 ⟨key, Finset.mem_toList.2 (Finset.mem_univ key), ?_⟩
      change (if hne'' : cell'.Nonempty then _ else none) = _
      simp only [hne', ↓reduceDIte]
      rfl
    obtain ⟨hbest, _, hbest_ne0, hbest_key, hbest_β_le, hkept_mem⟩ := hkept_exists
    set u_b := ‖hbest.normal‖⁻¹ • hbest.normal
    have hub_unit : ‖u_b‖ = 1 := by
      have hp : 0 < ‖hbest.normal‖ := norm_pos_iff.2 hbest_ne0
      dsimp [u_b]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hp.le), inv_mul_cancel₀ hp.ne']
    have hkey_eq : unitCubeBucket hd h_grid m u = unitCubeBucket hd h_grid m u_b :=
      hbest_key.symm
    have hdist_u : ‖u - u_b‖ ≤ 2 * Real.sqrt d * h_grid :=
      norm_sub_le_of_bucket_eq hd hh_pos hm_ge hu_unit hub_unit hkey_eq
    have hx_ub : inner ℝ u_b x ≤ (1 + δ)⁻¹ * (‖hbest.normal‖⁻¹ * hbest.offset) := hx' _ hkept_mem
    have hux_le : inner ℝ u x ≤ β := by
      have hsplit : inner ℝ u x = inner ℝ u_b x + inner ℝ (u - u_b) x := by
        rw [inner_sub_left]; ring
      have hcs : inner ℝ (u - u_b) x ≤ ‖u - u_b‖ * ‖x‖ := real_inner_le_norm _ _
      have hcs_bd : ‖u - u_b‖ * ‖x‖ ≤ (d : ℝ) * h_grid := by
        calc ‖u - u_b‖ * ‖x‖
            ≤ (2 * Real.sqrt d * h_grid) * (Real.sqrt d / 2) :=
              mul_le_mul hdist_u hx_norm (norm_nonneg x) (by positivity)
          _ = (Real.sqrt d * Real.sqrt d) * h_grid := by ring
          _ = (d : ℝ) * h_grid := by rw [Real.mul_self_sqrt (Nat.cast_nonneg d)]
      have hgrid_eq : (d : ℝ) * h_grid = ε / 16 := by
        have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.2 hd).ne'
        dsimp [h_grid]; field_simp [hd_ne]
      have hgap : ε / 16 ≤ (δ / (1 + δ)) * β := by
        have h1 : δ * (γ / 2) = ε / 8 := by dsimp [δ]; field_simp [hγ.ne']; ring
        have h2 : δ / (1 + δ) ≥ δ / 2 := by
          exact div_le_div_of_nonneg_left hδ0.le h1pδ (by linarith)
        have h3 : (δ / 2) * (γ / 2) ≤ (δ / (1 + δ)) * β :=
          mul_le_mul h2 hβ_ge (half_pos hγ).le (by positivity)
        linarith
      have hinv_gap : (1 + δ)⁻¹ * β + (δ / (1 + δ)) * β = β := by
        field_simp [h1pδ.ne']
      have h1 : (1 + δ)⁻¹ * (‖hbest.normal‖⁻¹ * hbest.offset) ≤ (1 + δ)⁻¹ * β :=
        mul_le_mul_of_nonneg_left hbest_β_le (inv_nonneg.2 h1pδ.le)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hux_le hnorm_pos.le
    have hlhs : ‖h.normal‖ * inner ℝ u x = inner ℝ h.normal x := by
      dsimp [u]; rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul]
    have hrhs : ‖h.normal‖ * β = h.offset := by
      dsimp [β]; rw [← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul]
    linarith

/-! ### Pruned Convex Body, Canonical Form, Erosion Nesting, and Hilbert Stability -/

/-- Package `polytopeOfHalfspaces (pruneHalfspaces hd γ ε H)` as a `ConvexBody`. -/
noncomputable def prunedConvexBody {d : ℕ} (hd : 1 ≤ d) {γ ε : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} {H : List (Halfspace d)}
    (hK : IsCanonicalForm γ K) (hKH : (K : Set _) = polytopeOfHalfspaces H)
    (hε0 : 0 < ε) (hε : 2 * ε < γ) : ConvexBody (EuclideanSpace ℝ (Fin d)) where
  carrier := polytopeOfHalfspaces (pruneHalfspaces hd γ ε H)
  convex' := convex_polytopeOfHalfspaces _
  isCompact' := K.isCompact.of_isClosed_subset (isClosed_polytopeOfHalfspaces _)
    (polytopeOfHalfspaces_pruned_subset hd hK hKH hε0 hε)
  nonempty' := ⟨0, by
    have hsub := smul_subset_polytopeOfHalfspaces_pruned hd hK hKH hε0 hε
    exact hsub ⟨0, hK.zero_mem, smul_zero _⟩⟩

theorem coe_prunedConvexBody {d : ℕ} (hd : 1 ≤ d) {γ ε : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} {H : List (Halfspace d)}
    (hK : IsCanonicalForm γ K) (hKH : (K : Set _) = polytopeOfHalfspaces H)
    (hε0 : 0 < ε) (hε : 2 * ε < γ) :
    (prunedConvexBody hd hK hKH hε0 hε : Set (EuclideanSpace ℝ (Fin d))) =
      polytopeOfHalfspaces (pruneHalfspaces hd γ ε H) := by
  rfl

/-- The pruned polytope `K'` is `((7 / 8) * γ)`-canonical. -/
theorem isCanonicalForm_prunedConvexBody {d : ℕ} (hd : 1 ≤ d) {γ ε : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} {H : List (Halfspace d)}
    (hK : IsCanonicalForm γ K) (hKH : (K : Set _) = polytopeOfHalfspaces H)
    (hε0 : 0 < ε) (hε : 2 * ε < γ) :
    IsCanonicalForm ((7 / 8) * γ) (prunedConvexBody hd hK hKH hε0 hε) where
  γ_pos := mul_pos (by norm_num) hK.γ_pos
  γ_le_one := by linarith [hK.γ_le_one, hK.γ_pos]
  closedBall_subset := by
    have hγ := hK.γ_pos
    have hsub := smul_subset_polytopeOfHalfspaces_pruned hd hK hKH hε0 hε
    have h1mδ : 7 / 8 ≤ 1 - ε / (4 * γ) := by
      have : ε / (4 * γ) ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hy_K : ((1 - ε / (4 * γ))⁻¹ • x) ∈ (K : Set _) := by
      apply hK.closedBall_subset
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
      have hinv : (1 - ε / (4 * γ))⁻¹ ≤ 8 / 7 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have h1 : (1 - ε / (4 * γ))⁻¹ * ‖x‖ ≤ (8 / 7) * ((7 / 8) * γ / 2) :=
        mul_le_mul hinv hx (norm_nonneg x) (by norm_num)
      linarith
    exact hsub ⟨(1 - ε / (4 * γ))⁻¹ • x, hy_K,
      by dsimp only; rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]⟩
  subset_closedBall :=
    (polytopeOfHalfspaces_pruned_subset hd hK hKH hε0 hε).trans hK.subset_closedBall

/-- Erosion nesting: `K_ε ⊆ K'_{ε'}` with `γ' = (7 / 8) * γ` and `ε' = (7 / 16) * ε`. -/
theorem erosion_subset_prunedConvexBody_erosion {d : ℕ} (hd : 1 ≤ d) {γ ε : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} {H : List (Halfspace d)}
    (hK : IsCanonicalForm γ K) (hKH : (K : Set _) = polytopeOfHalfspaces H)
    (hε0 : 0 < ε) (hε : 2 * ε < γ) :
    erosion γ ε K ⊆
      erosion ((7 / 8) * γ) ((7 / 16) * ε) (prunedConvexBody hd hK hKH hε0 hε) := by
  have hγ := hK.γ_pos
  have hsub := smul_subset_polytopeOfHalfspaces_pruned hd hK hKH hε0 hε
  set a : ℝ := 1 - 2 * ε / γ
  set b : ℝ := 1 - 2 * ((7 / 16) * ε) / ((7 / 8) * γ)
  set c : ℝ := 1 - ε / (4 * γ)
  have hb_eq : b = 1 - ε / γ := by dsimp [b]; field_simp [hγ.ne']; ring
  have ha_pos : 0 < a := by dsimp [a]; rw [sub_pos, div_lt_one hγ]; exact hε
  have hb_pos : 0 < b := by rw [hb_eq, sub_pos, div_lt_one hγ]; linarith
  have hc_pos : 0 < c := by dsimp [c]; rw [sub_pos, div_lt_one (by positivity)]; linarith
  have ha_le_bc : a ≤ b * c := by
    rw [hb_eq]; dsimp [a, c]
    have hsq : 0 ≤ (ε / γ) ^ 2 := sq_nonneg _
    have h1 : (1 - ε / γ) * (1 - ε / (4 * γ)) = 1 - (5 / 4) * (ε / γ) + (1 / 4) * (ε / γ) ^ 2 := by
      field_simp [hγ.ne']; ring
    have h2 : 0 < ε / γ := div_pos hε0 hγ
    have h3 : 2 * ε / γ = 2 * (ε / γ) := by ring
    linarith
  rintro x hx
  rcases mem_erosion_iff.1 hx with ⟨y, hyK, rfl⟩
  have hr0 : 0 ≤ a / (b * c) := div_nonneg ha_pos.le (mul_pos hb_pos hc_pos).le
  have hr1 : a / (b * c) ≤ 1 := (div_le_one (mul_pos hb_pos hc_pos)).2 ha_le_bc
  have hy'_K : (a / (b * c)) • y ∈ (K : Set _) := by
    simpa using K.convex hyK hK.zero_mem hr0 (sub_nonneg.2 hr1) (by ring)
  have hz_K' : c • ((a / (b * c)) • y) ∈ (prunedConvexBody hd hK hKH hε0 hε : Set _) :=
    hsub ⟨_, hy'_K, rfl⟩
  refine mem_erosion_iff.2 ⟨c • ((a / (b * c)) • y), hz_K', ?_⟩
  rw [smul_smul, smul_smul]
  congr 1
  change b * c * (a / (b * c)) = a
  field_simp [hb_pos.ne', hc_pos.ne']

/-- **Hilbert-Metric Stability of Halfspace Pruning**: for all `p, q ∈ K_ε`,
`hilbertDist K' p q ≤ hilbertDist K p q + log (8 / 7)`. -/
theorem hilbertDist_prunedConvexBody_le {d : ℕ} (hd : 1 ≤ d) {γ ε : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} {H : List (Halfspace d)}
    (hK : IsCanonicalForm γ K) (hKH : (K : Set _) = polytopeOfHalfspaces H)
    (hε0 : 0 < ε) (hε : 2 * ε < γ)
    {p q : EuclideanSpace ℝ (Fin d)} (hp : p ∈ erosion γ ε K) (hq : q ∈ erosion γ ε K) :
    hilbertDist (prunedConvexBody hd hK hKH hε0 hε) p q ≤
      hilbertDist K p q + Real.log (8 / 7) := by
  set K' := prunedConvexBody hd hK hKH hε0 hε
  have hK' := isCanonicalForm_prunedConvexBody hd hK hKH hε0 hε
  have hγ := hK.γ_pos
  have hK'_sub : (K' : Set (EuclideanSpace ℝ (Fin d))) ⊆ (K : Set (EuclideanSpace ℝ (Fin d))) :=
    polytopeOfHalfspaces_pruned_subset hd hK hKH hε0 hε
  have hsmul_sub :
      (1 - ε / (4 * γ)) • (K : Set (EuclideanSpace ℝ (Fin d))) ⊆
        (K' : Set (EuclideanSpace ℝ (Fin d))) :=
    smul_subset_polytopeOfHalfspaces_pruned hd hK hKH hε0 hε
  have her_sub := erosion_subset_prunedConvexBody_erosion hd hK hKH hε0 hε
  have hp_int : p ∈ interior (K : Set _) :=
    erosion_subset_interior hK.zero_mem_interior hγ hε0 hε hp
  have hq_int : q ∈ interior (K : Set _) :=
    erosion_subset_interior hK.zero_mem_interior hγ hε0 hε hq
  have hp_int' : p ∈ interior (K' : Set _) :=
    erosion_subset_interior hK'.zero_mem_interior hK'.γ_pos
      (by positivity) (by linarith) (her_sub hp)
  have hq_int' : q ∈ interior (K' : Set _) :=
    erosion_subset_interior hK'.zero_mem_interior hK'.γ_pos
      (by positivity) (by linarith) (her_sub hq)
  by_cases hpq : p = q
  · subst hpq
    rw [hilbertDist_self, hilbertDist_self, zero_add]
    exact Real.log_nonneg (by norm_num)
  · -- Prove `funkDist K' a b ≤ funkDist K a b + log (8 / 7)` for any `a, b ∈ K_ε` with `a ≠ b`.
    have hfunk : ∀ a b : EuclideanSpace ℝ (Fin d),
        a ∈ erosion γ ε K → b ∈ erosion γ ε K → a ≠ b →
        funkDist K' a b ≤ funkDist K a b + Real.log (8 / 7) := by
      intro a b ha hb hab
      have ha_int := erosion_subset_interior hK.zero_mem_interior hγ hε0 hε ha
      have hb_int := erosion_subset_interior hK.zero_mem_interior hγ hε0 hε hb
      have ha_int' := erosion_subset_interior hK'.zero_mem_interior hK'.γ_pos
        (by positivity) (by linarith) (her_sub ha)
      have hb_int' := erosion_subset_interior hK'.zero_mem_interior hK'.γ_pos
        (by positivity) (by linarith) (her_sub hb)
      have hv_ne : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
      set tK := rayExit K a (b - a)
      set tK' := rayExit K' a (b - a)
      have htK_gt1 : 1 < tK :=
        (add_smul_mem_interior_iff_lt_rayExit ha_int hv_ne zero_le_one).1
          (by simpa using hb_int)
      have htK'_gt1 : 1 < tK' := by
        have := (add_smul_mem_interior_iff_lt_rayExit ha_int' hv_ne zero_le_one).1
          (by simpa using hb_int')
        exact this
      have htK'_le : tK' ≤ tK := by
        have hmem := hK'_sub (add_rayExit_smul_mem (interior_subset ha_int') hv_ne)
        exact (add_smul_mem_iff_le_rayExit (interior_subset ha_int) hv_ne
          (by linarith)).1 hmem
      -- Show `z = (1/8) • b + (7/8) • (a + tK • (b - a)) ∈ (1 - ε / (4γ)) • K ⊆ K'`.
      rcases mem_erosion_iff.1 hb with ⟨kb, hkb_K, hkb_eq⟩
      set bK := a + tK • (b - a)
      have hbK_K : bK ∈ (K : Set _) := add_rayExit_smul_mem (interior_subset ha_int) hv_ne
      set α : ℝ := 1 - ε / (4 * γ)
      have hα_pos : 0 < α := by dsimp [α]; rw [sub_pos, div_lt_one (by positivity)]; linarith
      have hcoef_sum : (1 / 8 : ℝ) * (1 - 2 * ε / γ) + 7 / 8 = α := by dsimp [α]; ring
      have hc1_nn : 0 ≤ (1 / 8 : ℝ) * (1 - 2 * ε / γ) / α := by
        have h1 : 0 < 1 - 2 * ε / γ := by rw [sub_pos, div_lt_one hγ]; exact hε
        positivity
      have hc2_nn : 0 ≤ (7 / 8 : ℝ) / α := by positivity
      have hz_K' : (1 / 8 : ℝ) • b + (7 / 8 : ℝ) • bK ∈ (K' : Set _) := by
        apply hsmul_sub
        refine ⟨((1 / 8 : ℝ) * (1 - 2 * ε / γ) / α) • kb + ((7 / 8 : ℝ) / α) • bK,
          K.convex hkb_K hbK_K hc1_nn hc2_nn
            (by rw [← add_div, hcoef_sum, div_self hα_pos.ne']), ?_⟩
        dsimp only
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hα_pos.ne',
          mul_div_cancel₀ _ hα_pos.ne', ← hkb_eq]
        module
      have hz_eq : (1 / 8 : ℝ) • b + (7 / 8 : ℝ) • bK =
          a + (1 + (7 / 8 : ℝ) * (tK - 1)) • (b - a) := by
        dsimp [bK]; module
      rw [hz_eq] at hz_K'
      have htK'_ge : 1 + (7 / 8 : ℝ) * (tK - 1) ≤ tK' :=
        (add_smul_mem_iff_le_rayExit (interior_subset ha_int') hv_ne (by linarith)).1 hz_K'
      -- Now compare `funkDist K' a b = log (tK' / (tK' - 1))` vs `log (tK / (tK - 1))`.
      rw [funkDist_eq_log_rayExit hab, funkDist_eq_log_rayExit hab]
      have h1 : 0 < tK' - 1 := sub_pos.2 htK'_gt1
      have h2 : 0 < tK - 1 := sub_pos.2 htK_gt1
      have hratio : tK' / (tK' - 1) ≤ (8 / 7) * (tK / (tK - 1)) := by
        calc tK' / (tK' - 1)
            ≤ tK / ((7 / 8 : ℝ) * (tK - 1)) := by
              calc tK' / (tK' - 1)
                  ≤ tK / (tK' - 1) := div_le_div_of_nonneg_right htK'_le h1.le
                _ ≤ tK / ((7 / 8 : ℝ) * (tK - 1)) :=
                    div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
          _ = (8 / 7) * (tK / (tK - 1)) := by field_simp [h2.ne']
      have hlog := Real.log_le_log (div_pos (by linarith) h1) hratio
      rw [Real.log_mul (by norm_num) (div_pos (by linarith) h2).ne'] at hlog
      linarith
    have hf1 := hfunk p q hp hq hpq
    have hf2 := hfunk q p hq hp (Ne.symm hpq)
    rw [hilbertDist_eq_avg_funk K' p q, hilbertDist_eq_avg_funk K p q]
    linarith

end Papers.arxiv_2607_28885
