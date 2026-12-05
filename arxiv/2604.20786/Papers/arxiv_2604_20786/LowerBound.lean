module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kellerhals, Mitja Krebs, André
   Nichterlein, Stefan Schmid, "Designing Approximate Binary Trees for Trees", arXiv:2604.20786,
   https://arxiv.org/abs/2604.20786. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2604_20786.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Degree-Bounded Lower Bound (`lem:lower-bound`)

This module formalizes Section 3 (`ssec:lower-bound`, `main.tex:585-649`) of Kellerhals, Krebs,
Nichterlein, and Schmid (*Designing Approximate Binary Trees for Trees*, `arXiv:2604.20786`):
for any supergraph `H` of `G` with maximum degree at most `Δ ≥ 3` and any vertex `v ∈ V(G)`,
we bound the per-vertex cost `cost_H(v)` from below via BFS-sphere counting.

## Main results

* `Papers.arxiv_2604_20786.card_sphere_le`: at distance `ℓ ≥ 1` from `u` in a graph of
  maximum degree `≤ Δ`, there are at most `Δ * (Δ - 1) ^ (ℓ - 1)` vertices.
* `Papers.arxiv_2604_20786.lower_bound_forall_height`: universal-`h` version of Equation (1).
* `Papers.arxiv_2604_20786.bestCaseHeight_eq_floor_logb`: equivalence between
  `bestCaseHeight Δ c` and `1 + ⌊log_{Δ - 1} ⌈c / Δ⌉⌋` for `Δ ≥ 3` and `c > 0`.
* `Papers.arxiv_2604_20786.lower_bound_exact`: Lemma `lem:lower-bound`, Equation (1)
  (`eq:lower-bound-1`, `main.tex:600-603`).
* `Papers.arxiv_2604_20786.lower_bound_simplified`: Lemma `lem:lower-bound`, Equation (2)
  (`eq:lower-bound-2`, `main.tex:605-609`) for `c_v ≥ Δ(Δ - 1)`.
* `Papers.arxiv_2604_20786.lower_bound_degree_three_nat`: exact `ℕ`-valued specialization
  at `Δ = 3` used in `lem:approximation-steiner`.
-/

public section

namespace Papers.arxiv_2604_20786

open SimpleGraph

section SphereCounting

variable {W : Type*} [Fintype W]

/-- The set of vertices in `H` at exact shortest-path distance `ℓ` from `u`. -/
noncomputable def distSphere (H : SimpleGraph W) (u : W) (ℓ : ℕ) : Finset W := by
  classical
  exact Finset.univ.filter fun w : W ↦ H.dist u w = ℓ

theorem mem_distSphere_iff (H : SimpleGraph W) (u w : W) (ℓ : ℕ) :
    w ∈ distSphere H u ℓ ↔ H.dist u w = ℓ := by
  classical
  simp [distSphere]

omit [Fintype W] in
/-- If `H.dist u w = ℓ + 1`, then `w` has a neighbor `x` with `H.dist u x = ℓ`. -/
private lemma exists_adj_dist_eq_of_dist_succ {H : SimpleGraph W} {u w : W} {ℓ : ℕ}
    (hdist : H.dist u w = ℓ + 1) : ∃ x : W, H.Adj x w ∧ H.dist u x = ℓ := by
  have hne0 : H.dist u w ≠ 0 := by omega
  obtain ⟨p, hp⟩ := H.exists_walk_of_dist_ne_zero hne0
  have hreach : H.Reachable u w := p.reachable
  let q := p.reverse
  have hq_len : q.length = ℓ + 1 := by
    rw [Walk.length_reverse, hp, hdist]
  cases hq_eq : q with
  | nil =>
    rw [hq_eq, Walk.length_nil] at hq_len
    omega
  | @cons _ x _ hwx qtail =>
    refine ⟨x, hwx.symm, ?_⟩
    have hle : H.dist u x ≤ ℓ := by
      have hlen_tail : qtail.length = ℓ := by
        rw [hq_eq, Walk.length_cons] at hq_len
        omega
      rw [← hlen_tail, ← Walk.length_reverse]
      exact H.dist_le qtail.reverse
    have hge : ℓ + 1 ≤ H.dist u x + 1 := by
      have htri := hwx.symm.reachable.dist_triangle_right u
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hwx.symm, hdist] at htri
      exact htri
    omega

/-- In a graph `H` where every vertex has degree at most `Δ`, the number of vertices at exact
distance `ℓ ≥ 1` from `u` is at most `Δ * (Δ - 1) ^ (ℓ - 1)`. -/
theorem card_sphere_le (H : SimpleGraph W) [DecidableRel H.Adj] (Δ : ℕ)
    (hdeg : ∀ x : W, H.degree x ≤ Δ) (u : W) :
    ∀ {ℓ : ℕ}, 1 ≤ ℓ → (distSphere H u ℓ).card ≤ Δ * (Δ - 1) ^ (ℓ - 1)
  | 0, h => by omega
  | 1, _ => by
    classical
    have hsub : distSphere H u 1 ⊆ H.neighborFinset u := by
      intro w hw
      rw [mem_distSphere_iff, SimpleGraph.dist_eq_one_iff_adj] at hw
      exact (H.mem_neighborFinset u w).mpr hw
    calc (distSphere H u 1).card
      _ ≤ (H.neighborFinset u).card := Finset.card_le_card hsub
      _ = H.degree u := rfl
      _ ≤ Δ := hdeg u
      _ = Δ * (Δ - 1) ^ 0 := by simp
  | ℓ + 2, _ => by
    classical
    have ih := card_sphere_le H Δ hdeg u (ℓ := ℓ + 1) (by omega)
    have hsub : distSphere H u (ℓ + 2) ⊆
        (distSphere H u (ℓ + 1)).biUnion
          (fun x ↦ (H.neighborFinset x).filter fun w ↦ H.dist u w = ℓ + 2) := by
      intro w hw
      rw [mem_distSphere_iff] at hw
      obtain ⟨x, hxw, hxdist⟩ := exists_adj_dist_eq_of_dist_succ hw
      refine Finset.mem_biUnion.mpr ⟨x, (mem_distSphere_iff H u x (ℓ + 1)).mpr hxdist, ?_⟩
      exact Finset.mem_filter.mpr ⟨(H.mem_neighborFinset x w).mpr hxw, hw⟩
    have hbranch : ∀ x ∈ distSphere H u (ℓ + 1),
        ((H.neighborFinset x).filter fun w ↦ H.dist u w = ℓ + 2).card ≤ Δ - 1 := by
      intro x hx
      rw [mem_distSphere_iff] at hx
      obtain ⟨p, hpx, hpdist⟩ := exists_adj_dist_eq_of_dist_succ hx
      have hsub_erase : ((H.neighborFinset x).filter fun w ↦ H.dist u w = ℓ + 2) ⊆
          (H.neighborFinset x).erase p := by
        intro w hw
        rw [Finset.mem_filter] at hw
        refine Finset.mem_erase.mpr ⟨?_, hw.1⟩
        intro hwp
        subst hwp
        omega
      have hp_mem : p ∈ H.neighborFinset x := (H.mem_neighborFinset x p).mpr hpx.symm
      calc ((H.neighborFinset x).filter fun w ↦ H.dist u w = ℓ + 2).card
        _ ≤ ((H.neighborFinset x).erase p).card := Finset.card_le_card hsub_erase
        _ = H.degree x - 1 := Finset.card_erase_of_mem hp_mem
        _ ≤ Δ - 1 := Nat.sub_le_sub_right (hdeg x) 1
    calc (distSphere H u (ℓ + 2)).card
      _ ≤ ((distSphere H u (ℓ + 1)).biUnion
            (fun x ↦ (H.neighborFinset x).filter fun w ↦ H.dist u w = ℓ + 2)).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ x ∈ distSphere H u (ℓ + 1),
            ((H.neighborFinset x).filter fun w ↦ H.dist u w = ℓ + 2).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ distSphere H u (ℓ + 1), (Δ - 1) := Finset.sum_le_sum hbranch
      _ = (distSphere H u (ℓ + 1)).card * (Δ - 1) := by simp
      _ ≤ (Δ * (Δ - 1) ^ ℓ) * (Δ - 1) := Nat.mul_le_mul_right (Δ - 1) ih
      _ = Δ * (Δ - 1) ^ (ℓ + 1) := by rw [Nat.pow_succ, mul_assoc]

end SphereCounting

section WeightedGeomSum

private lemma geom_sum_real (r : ℝ) (hr : r ≠ 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k = (r ^ n - 1) / (r - 1) := by
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    field_simp [hr1]
    ring

/-- Closed-form identity for the weighted geometric sum appearing in `lem:lower-bound`
(`main.tex:625`): `∑_{ℓ = 1}^{h - 1} (h - ℓ) r^{ℓ - 1} = (r^h - 1 - h(r - 1)) / (r - 1)^2`. -/
theorem sum_weighted_geom (r : ℝ) (hr : r ≠ 1) (h : ℕ) :
    ∑ ℓ ∈ Finset.Ico 1 h, ((h : ℝ) - (ℓ : ℝ)) * r ^ (ℓ - 1) =
      (r ^ h - 1 - (h : ℝ) * (r - 1)) / (r - 1) ^ 2 := by
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  induction h with
  | zero =>
    simp
  | succ h ih =>
    cases h with
    | zero =>
      simp
    | succ h =>
      have h1le : 1 ≤ h + 1 := by omega
      rw [Finset.sum_Ico_succ_top h1le]
      have hsplit : ∑ ℓ ∈ Finset.Ico 1 (h + 1),
            (((h + 1 + 1 : ℕ) : ℝ) - (ℓ : ℝ)) * r ^ (ℓ - 1) =
          (∑ ℓ ∈ Finset.Ico 1 (h + 1), (((h + 1 : ℕ) : ℝ) - (ℓ : ℝ)) * r ^ (ℓ - 1)) +
            ∑ ℓ ∈ Finset.Ico 1 (h + 1), r ^ (ℓ - 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        push_cast
        ring
      have hgeom : ∑ ℓ ∈ Finset.Ico 1 (h + 1), r ^ (ℓ - 1) + r ^ h =
          (r ^ (h + 1) - 1) / (r - 1) := by
        have hshift : ∑ ℓ ∈ Finset.Ico 1 (h + 1), r ^ (ℓ - 1) =
            ∑ k ∈ Finset.range h, r ^ k := by
          refine Finset.sum_nbij (fun ℓ ↦ ℓ - 1) ?_ ?_ ?_ ?_
          · intro ℓ hℓ
            rw [Finset.mem_Ico] at hℓ
            rw [Finset.mem_range]
            omega
          · intro a ha b hb hab
            rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
            dsimp only at hab
            omega
          · intro k hk
            rw [Finset.mem_coe, Finset.mem_range] at hk
            refine ⟨k + 1, ?_, by dsimp only; omega⟩
            rw [Finset.mem_coe, Finset.mem_Ico]
            omega
          · intro ℓ _
            rfl
        rw [hshift, ← Finset.sum_range_succ, geom_sum_real r hr (h + 1)]
      rw [hsplit]
      have hlast : (((h + 1 + 1 : ℕ) : ℝ) - ((h + 1 : ℕ) : ℝ)) * r ^ (h + 1 - 1) = r ^ h := by
        push_cast
        simp
      rw [hlast, ih, add_assoc, hgeom]
      field_simp [hr1]
      push_cast
      ring

end WeightedGeomSum

section LowerBoundProofs

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Universal-`h` form of Lemma `lem:lower-bound`, Equation (1) (`main.tex:600-603`):
for every natural number `h`, any graph `H` of maximum degree `≤ Δ` (`Δ ≥ 3`) in which `v` can
reach all its children in `G` satisfies
`cost_H(v) ≥ c_v h + Δ h / (Δ - 2) - Δ ((Δ - 1)^h - 1) / (Δ - 2)^2`. -/
theorem lower_bound_forall_height (G : SimpleGraph V) (hG : G.IsTree) (r : V)
    (H : SimpleGraph W) [DecidableRel H.Adj] (ι : V ↪ W) (Δ : ℕ) (hΔ : 3 ≤ Δ)
    (hdeg : ∀ w : W, H.degree w ≤ Δ) (v : V)
    (hreach : ∀ w : V, hG.IsChild r v w → H.Reachable (ι v) (ι w)) (h : ℕ) :
    (numChildren G hG r v : ℝ) * (h : ℝ) +
        (Δ : ℝ) * (h : ℝ) / ((Δ : ℝ) - 2) -
        (Δ : ℝ) * (((Δ : ℝ) - 1) ^ h - 1) / ((Δ : ℝ) - 2) ^ 2 ≤
      (vertexCost G hG r H ι v : ℝ) := by
  classical
  let S := hG.childrenFinset r v
  have hc_eq : numChildren G hG r v = S.card := numChildren_eq_card_childrenFinset G hG r v
  have hcost_eq : vertexCost G hG r H ι v = ∑ w ∈ S, H.dist (ι v) (ι w) :=
    vertexCost_eq_sum_childrenFinset G hG r H ι v
  -- Step 1: Decompose `c_v * h ≤ cost_H(v) + ∑_{w ∈ S, d(v,w) < h} (h - d(v,w))`.
  have hstep1 : (S.card : ℝ) * (h : ℝ) ≤
      (∑ w ∈ S, (H.dist (ι v) (ι w) : ℝ)) +
        ∑ w ∈ S.filter (fun w ↦ H.dist (ι v) (ι w) < h),
          ((h : ℝ) - (H.dist (ι v) (ι w) : ℝ)) := by
    have hpoint : ∀ w ∈ S,
        (h : ℝ) ≤ (H.dist (ι v) (ι w) : ℝ) +
          if H.dist (ι v) (ι w) < h then (h : ℝ) - (H.dist (ι v) (ι w) : ℝ) else 0 := by
      intro w _
      split_ifs with hlt
      · linarith
      · have : h ≤ H.dist (ι v) (ι w) := Nat.le_of_not_lt hlt
        have : (h : ℝ) ≤ (H.dist (ι v) (ι w) : ℝ) := Nat.cast_le.mpr this
        linarith
    calc (S.card : ℝ) * (h : ℝ)
      _ = ∑ _w ∈ S, (h : ℝ) := by simp
      _ ≤ ∑ w ∈ S, ((H.dist (ι v) (ι w) : ℝ) +
            if H.dist (ι v) (ι w) < h then (h : ℝ) - (H.dist (ι v) (ι w) : ℝ) else 0) :=
        Finset.sum_le_sum hpoint
      _ = (∑ w ∈ S, (H.dist (ι v) (ι w) : ℝ)) +
            ∑ w ∈ S, (if H.dist (ι v) (ι w) < h
              then (h : ℝ) - (H.dist (ι v) (ι w) : ℝ) else 0) := Finset.sum_add_distrib
      _ = (∑ w ∈ S, (H.dist (ι v) (ι w) : ℝ)) +
            ∑ w ∈ S.filter (fun w ↦ H.dist (ι v) (ι w) < h),
              ((h : ℝ) - (H.dist (ι v) (ι w) : ℝ)) := by
        rw [Finset.sum_filter]
  -- Step 2: Group the slack sum by distance `ℓ ∈ Finset.Ico 1 h` and bound each fiber by
  -- `card_sphere_le`.
  have hmaps : ∀ w ∈ S.filter (fun w ↦ H.dist (ι v) (ι w) < h),
      H.dist (ι v) (ι w) ∈ Finset.Ico 1 h := by
    intro w hw
    rw [Finset.mem_filter] at hw
    rw [Finset.mem_Ico]
    have hch : hG.IsChild r v w := (hG.mem_childrenFinset_iff).mp hw.1
    have hne : ι v ≠ ι w := fun heq ↦ hch.ne (ι.injective heq)
    have hpos : 1 ≤ H.dist (ι v) (ι w) := (hreach w hch).pos_dist_of_ne hne
    exact ⟨hpos, hw.2⟩
  have hstep2 : ∑ w ∈ S.filter (fun w ↦ H.dist (ι v) (ι w) < h),
        ((h : ℝ) - (H.dist (ι v) (ι w) : ℝ)) ≤
      (Δ : ℝ) * ∑ ℓ ∈ Finset.Ico 1 h, ((h : ℝ) - (ℓ : ℝ)) * ((Δ : ℝ) - 1) ^ (ℓ - 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
    rw [Finset.mem_Ico] at hℓ
    have hconst : ∑ w ∈ (S.filter (fun w ↦ H.dist (ι v) (ι w) < h)).filter
          (fun w ↦ H.dist (ι v) (ι w) = ℓ), ((h : ℝ) - (H.dist (ι v) (ι w) : ℝ)) =
        (((S.filter (fun w ↦ H.dist (ι v) (ι w) < h)).filter
          (fun w ↦ H.dist (ι v) (ι w) = ℓ)).card : ℝ) * ((h : ℝ) - (ℓ : ℝ)) := by
      have hcongr : ∑ w ∈ (S.filter (fun w ↦ H.dist (ι v) (ι w) < h)).filter
            (fun w ↦ H.dist (ι v) (ι w) = ℓ), ((h : ℝ) - (H.dist (ι v) (ι w) : ℝ)) =
          ∑ _w ∈ (S.filter (fun w ↦ H.dist (ι v) (ι w) < h)).filter
            (fun w ↦ H.dist (ι v) (ι w) = ℓ), ((h : ℝ) - (ℓ : ℝ)) := by
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [(Finset.mem_filter.mp hw).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hcard_le : ((S.filter (fun w ↦ H.dist (ι v) (ι w) < h)).filter
        (fun w ↦ H.dist (ι v) (ι w) = ℓ)).card ≤ Δ * (Δ - 1) ^ (ℓ - 1) := by
      have hinj : (((S.filter (fun w ↦ H.dist (ι v) (ι w) < h)).filter
          (fun w ↦ H.dist (ι v) (ι w) = ℓ)).image ι) ⊆ distSphere H (ι v) ℓ := by
        intro z hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        exact (mem_distSphere_iff H (ι v) (ι w) ℓ).mpr (Finset.mem_filter.mp hw).2
      calc ((S.filter (fun w ↦ H.dist (ι v) (ι w) < h)).filter
            (fun w ↦ H.dist (ι v) (ι w) = ℓ)).card
        _ = (((S.filter (fun w ↦ H.dist (ι v) (ι w) < h)).filter
            (fun w ↦ H.dist (ι v) (ι w) = ℓ)).image ι).card :=
          (Finset.card_image_of_injective _ ι.injective).symm
        _ ≤ (distSphere H (ι v) ℓ).card := Finset.card_le_card hinj
        _ ≤ Δ * (Δ - 1) ^ (ℓ - 1) := card_sphere_le H Δ hdeg (ι v) hℓ.1
    have hcard_real : ((((S.filter (fun w ↦ H.dist (ι v) (ι w) < h)).filter
        (fun w ↦ H.dist (ι v) (ι w) = ℓ)).card : ℝ)) ≤
        (Δ : ℝ) * ((Δ : ℝ) - 1) ^ (ℓ - 1) := by
      have hcast : ((Δ * (Δ - 1) ^ (ℓ - 1) : ℕ) : ℝ) =
          (Δ : ℝ) * ((Δ : ℝ) - 1) ^ (ℓ - 1) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one]
      rw [← hcast]
      exact Nat.cast_le.mpr hcard_le
    have hnonneg : (0 : ℝ) ≤ (h : ℝ) - (ℓ : ℝ) := by
      have : (ℓ : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hℓ.2.le
      linarith
    calc ((((S.filter (fun w ↦ H.dist (ι v) (ι w) < h)).filter
          (fun w ↦ H.dist (ι v) (ι w) = ℓ)).card : ℝ)) * ((h : ℝ) - (ℓ : ℝ))
      _ ≤ ((Δ : ℝ) * ((Δ : ℝ) - 1) ^ (ℓ - 1)) * ((h : ℝ) - (ℓ : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard_real hnonneg
      _ = (Δ : ℝ) * (((h : ℝ) - (ℓ : ℝ)) * ((Δ : ℝ) - 1) ^ (ℓ - 1)) := by ring
  -- Step 3: Evaluate the weighted geometric sum and rearrange.
  have hΔR : (3 : ℝ) ≤ (Δ : ℝ) := Nat.ofNat_le_cast.mpr hΔ
  have hr_ne : ((Δ : ℝ) - 1) ≠ 1 := by linarith
  have hsum_eval := sum_weighted_geom ((Δ : ℝ) - 1) hr_ne h
  have hsub2 : ((Δ : ℝ) - 1) - 1 = (Δ : ℝ) - 2 := by ring
  rw [hsub2] at hsum_eval
  rw [hsum_eval] at hstep2
  have hΔ2_ne : (Δ : ℝ) - 2 ≠ 0 := by linarith
  have hcost_cast : (vertexCost G hG r H ι v : ℝ) = ∑ w ∈ S, (H.dist (ι v) (ι w) : ℝ) := by
    rw [hcost_eq, Nat.cast_sum]
  rw [hc_eq, hcost_cast]
  have halg : (Δ : ℝ) * ((((Δ : ℝ) - 1) ^ h - 1 - (h : ℝ) * ((Δ : ℝ) - 2)) / ((Δ : ℝ) - 2) ^ 2) =
      (Δ : ℝ) * (((Δ : ℝ) - 1) ^ h - 1) / ((Δ : ℝ) - 2) ^ 2 -
        (Δ : ℝ) * (h : ℝ) / ((Δ : ℝ) - 2) := by
    field_simp [hΔ2_ne]
  linarith [hstep1, hstep2, halg]

/-- Equivalence between `bestCaseHeight Δ c` and the paper's `1 + ⌊log_{Δ - 1} ⌈c / Δ⌉⌋`
(`main.tex:603`) for `Δ ≥ 3` and `c > 0`. -/
theorem bestCaseHeight_eq_floor_logb {Δ c : ℕ} (hΔ : 3 ≤ Δ) (hc : 0 < c) :
    (bestCaseHeight Δ c : ℤ) =
      1 + ⌊Real.logb ((Δ : ℝ) - 1) (Nat.ceil ((c : ℝ) / (Δ : ℝ)) : ℝ)⌋ := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
  have hb_gt1 : 1 < Δ - 1 := by omega
  have hb_real_gt1 : (1 : ℝ) < (Δ : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (Δ : ℝ) := Nat.ofNat_le_cast.mpr hΔ
    linarith
  -- First show `⌈(c : ℝ) / Δ⌉₊ = (c + Δ - 1) / Δ`.
  have hceil_eq : Nat.ceil ((c : ℝ) / (Δ : ℝ)) = (c + Δ - 1) / Δ := by
    apply le_antisymm
    · rw [Nat.ceil_le, div_le_iff₀ hΔ_pos]
      have hdiv : c ≤ ((c + Δ - 1) / Δ) * Δ := by
        have h1 := Nat.div_add_mod (c + Δ - 1) Δ
        have h2 : (c + Δ - 1) % Δ < Δ := Nat.mod_lt _ (by omega)
        rw [mul_comm] at h1
        omega
      exact_mod_cast hdiv
    · rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < Δ)]
      have hceil : (c : ℝ) / (Δ : ℝ) ≤ (Nat.ceil ((c : ℝ) / (Δ : ℝ)) : ℝ) := Nat.le_ceil _
      rw [div_le_iff₀ hΔ_pos] at hceil
      have hnat : c ≤ Δ * Nat.ceil ((c : ℝ) / (Δ : ℝ)) := by
        rw [mul_comm]
        exact_mod_cast hceil
      omega
  set m := (c + Δ - 1) / Δ
  have hm_pos : 0 < m := by
    apply Nat.div_pos
    · omega
    · omega
  have hm_ne : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm_pos
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hpow_le : (Δ - 1) ^ Nat.log (Δ - 1) m ≤ m := Nat.pow_log_le_self (Δ - 1) hm_ne
  have hlt_pow : m < (Δ - 1) ^ (Nat.log (Δ - 1) m + 1) :=
    Nat.lt_pow_succ_log_self hb_gt1 m
  have hcast_b : ((Δ - 1 : ℕ) : ℝ) = (Δ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one]
  have hlog_ge : (Nat.log (Δ - 1) m : ℝ) ≤ Real.logb ((Δ : ℝ) - 1) (m : ℝ) := by
    rw [Real.le_logb_iff_rpow_le hb_real_gt1 hm_real_pos, Real.rpow_natCast, ← hcast_b]
    exact_mod_cast hpow_le
  have hlog_lt : Real.logb ((Δ : ℝ) - 1) (m : ℝ) < ((Nat.log (Δ - 1) m + 1 : ℕ) : ℝ) := by
    rw [Real.logb_lt_iff_lt_rpow hb_real_gt1 hm_real_pos, Real.rpow_natCast, ← hcast_b]
    exact_mod_cast hlt_pow
  have hfloor : ⌊Real.logb ((Δ : ℝ) - 1) (m : ℝ)⌋ = (Nat.log (Δ - 1) m : ℤ) := by
    rw [Int.floor_eq_iff]
    refine ⟨?_, ?_⟩
    · exact_mod_cast hlog_ge
    · push_cast at hlog_lt ⊢
      exact hlog_lt
  rw [hceil_eq, hfloor, bestCaseHeight_eq]
  push_cast
  rfl

/-- **Lemma `lem:lower-bound`, Equation (1)** (`eq:lower-bound-1`, `main.tex:596-603`):
for any supergraph `H` of maximum degree `≤ Δ` (`Δ ≥ 3`) in which `v` can reach its children
in `G`, `cost_H(v) ≥ c_v h_v + Δ h_v / (Δ - 2) - Δ ((Δ - 1)^{h_v} - 1) / (Δ - 2)^2`,
where `h_v = bestCaseHeight Δ c_v` (`= 1 + ⌊log_{Δ - 1} ⌈c_v / Δ⌉⌋`). -/
theorem lower_bound_exact (G : SimpleGraph V) (hG : G.IsTree) (r : V)
    (H : SimpleGraph W) [DecidableRel H.Adj] (ι : V ↪ W) (Δ : ℕ) (hΔ : 3 ≤ Δ)
    (hdeg : ∀ w : W, H.degree w ≤ Δ) (v : V)
    (hreach : ∀ w : V, hG.IsChild r v w → H.Reachable (ι v) (ι w)) :
    let c := numChildren G hG r v
    let h := bestCaseHeight Δ c
    (c : ℝ) * (h : ℝ) + (Δ : ℝ) * (h : ℝ) / ((Δ : ℝ) - 2) -
        (Δ : ℝ) * (((Δ : ℝ) - 1) ^ h - 1) / ((Δ : ℝ) - 2) ^ 2 ≤
      (vertexCost G hG r H ι v : ℝ) :=
  lower_bound_forall_height G hG r H ι Δ hΔ hdeg v hreach
    (bestCaseHeight Δ (numChildren G hG r v))

/-- Exact `ℕ`-valued specialization of `lower_bound_exact` at `Δ = 3` (`main.tex:753`),
matching `LB = c_v h_v + 3 h_v - 3 (2^{h_v} - 1)` in Appendix Table 1 (`tab:bound-ratios`). -/
theorem lower_bound_degree_three_nat (G : SimpleGraph V) (hG : G.IsTree) (r : V)
    (H : SimpleGraph W) [DecidableRel H.Adj] (ι : V ↪ W)
    (hdeg : ∀ w : W, H.degree w ≤ 3) (v : V)
    (hreach : ∀ w : V, hG.IsChild r v w → H.Reachable (ι v) (ι w)) :
    let c := numChildren G hG r v
    let h := bestCaseHeight 3 c
    c * h + 3 * h ≤ vertexCost G hG r H ι v + 3 * (2 ^ h - 1) := by
  have hreal := lower_bound_exact G hG r H ι 3 (le_refl 3) hdeg v hreach
  set c := numChildren G hG r v
  set h := bestCaseHeight 3 c
  have hpow_ge : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have hreal' : (c : ℝ) * (h : ℝ) + 3 * (h : ℝ) - 3 * ((2 : ℝ) ^ h - 1) ≤
      (vertexCost G hG r H ι v : ℝ) := by
    change (c : ℝ) * (h : ℝ) + ((3 : ℕ) : ℝ) * (h : ℝ) / (((3 : ℕ) : ℝ) - 2) -
        ((3 : ℕ) : ℝ) * ((((3 : ℕ) : ℝ) - 1) ^ h - 1) / (((3 : ℕ) : ℝ) - 2) ^ 2 ≤
        (vertexCost G hG r H ι v : ℝ) at hreal
    norm_num at hreal
    linarith
  have hcast : ((c * h + 3 * h : ℕ) : ℝ) ≤
      ((vertexCost G hG r H ι v + 3 * (2 ^ h - 1) : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub hpow_ge]
    linarith
  exact Nat.cast_le.mp hcast

/-- **Lemma `lem:lower-bound`, Equation (2)** (`eq:lower-bound-2`, `main.tex:605-609`):
whenever `c_v ≥ Δ (Δ - 1)` and `Δ ≥ 3`,
`cost_H(v) ≥ c_v * (Real.log c_v / Real.log (Δ - 1) - 4)`. -/
theorem lower_bound_simplified (G : SimpleGraph V) (hG : G.IsTree) (r : V)
    (H : SimpleGraph W) [DecidableRel H.Adj] (ι : V ↪ W) (Δ : ℕ) (hΔ : 3 ≤ Δ)
    (hdeg : ∀ w : W, H.degree w ≤ Δ) (v : V)
    (hreach : ∀ w : V, hG.IsChild r v w → H.Reachable (ι v) (ι w))
    (hc : Δ * (Δ - 1) ≤ numChildren G hG r v) :
    (numChildren G hG r v : ℝ) *
        (Real.log (numChildren G hG r v : ℝ) / Real.log ((Δ : ℝ) - 1) - 4) ≤
      (vertexCost G hG r H ι v : ℝ) := by
  set c := numChildren G hG r v
  set h := bestCaseHeight Δ c
  have hc_pos : 0 < c := by
    have h6 : 6 ≤ Δ * (Δ - 1) := by
      calc 6 = 3 * 2 := by norm_num
        _ ≤ Δ * (Δ - 1) := Nat.mul_le_mul hΔ (by omega)
    omega
  have hΔR : (3 : ℝ) ≤ (Δ : ℝ) := Nat.ofNat_le_cast.mpr hΔ
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by linarith
  have hb_gt1 : (1 : ℝ) < (Δ : ℝ) - 1 := by linarith
  have hlogb_pos : 0 < Real.log ((Δ : ℝ) - 1) := Real.log_pos hb_gt1
  have hΔ2_pos : (0 : ℝ) < (Δ : ℝ) - 2 := by linarith
  have hc_div_ge : (Δ : ℝ) - 1 ≤ (c : ℝ) / (Δ : ℝ) := by
    rw [le_div_iff₀ hΔ_pos]
    have hcR : ((Δ * (Δ - 1) : ℕ) : ℝ) ≤ (c : ℝ) := Nat.cast_le.mpr hc
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one] at hcR
    linarith
  have hx_pos : (0 : ℝ) < (c : ℝ) / (Δ : ℝ) := by linarith
  have hceil_ge : (c : ℝ) / (Δ : ℝ) ≤ (Nat.ceil ((c : ℝ) / (Δ : ℝ)) : ℝ) := Nat.le_ceil _
  have hceil_lt : (Nat.ceil ((c : ℝ) / (Δ : ℝ)) : ℝ) < (c : ℝ) / (Δ : ℝ) + 1 :=
    Nat.ceil_lt_add_one hx_pos.le
  have hceil_pos : (0 : ℝ) < (Nat.ceil ((c : ℝ) / (Δ : ℝ)) : ℝ) := lt_of_lt_of_le hx_pos hceil_ge
  have hh_eq := bestCaseHeight_eq_floor_logb hΔ hc_pos
  -- Bound `h` from below by `log_{Δ-1}(c/Δ)` and from above by `1 + log_{Δ-1}(c/Δ + 1)`.
  have hh_ge : Real.logb ((Δ : ℝ) - 1) ((c : ℝ) / (Δ : ℝ)) ≤ (h : ℝ) := by
    have h1 : Real.logb ((Δ : ℝ) - 1) ((c : ℝ) / (Δ : ℝ)) ≤
        Real.logb ((Δ : ℝ) - 1) (Nat.ceil ((c : ℝ) / (Δ : ℝ)) : ℝ) :=
      Real.logb_le_logb_of_le hb_gt1 hx_pos hceil_ge
    have h2 : Real.logb ((Δ : ℝ) - 1) (Nat.ceil ((c : ℝ) / (Δ : ℝ)) : ℝ) - 1 <
        (⌊Real.logb ((Δ : ℝ) - 1) (Nat.ceil ((c : ℝ) / (Δ : ℝ)) : ℝ)⌋ : ℝ) :=
      Int.sub_one_lt_floor _
    have hhR : (h : ℝ) =
        1 + (⌊Real.logb ((Δ : ℝ) - 1) (Nat.ceil ((c : ℝ) / (Δ : ℝ)) : ℝ)⌋ : ℝ) := by
      exact_mod_cast hh_eq
    linarith
  have hh_le : (h : ℝ) ≤ 1 + Real.logb ((Δ : ℝ) - 1) ((c : ℝ) / (Δ : ℝ) + 1) := by
    have h1 : (⌊Real.logb ((Δ : ℝ) - 1) (Nat.ceil ((c : ℝ) / (Δ : ℝ)) : ℝ)⌋ : ℝ) ≤
        Real.logb ((Δ : ℝ) - 1) (Nat.ceil ((c : ℝ) / (Δ : ℝ)) : ℝ) :=
      Int.floor_le _
    have h2 : Real.logb ((Δ : ℝ) - 1) (Nat.ceil ((c : ℝ) / (Δ : ℝ)) : ℝ) ≤
        Real.logb ((Δ : ℝ) - 1) ((c : ℝ) / (Δ : ℝ) + 1) :=
      Real.logb_le_logb_of_le hb_gt1 hceil_pos hceil_lt.le
    have hhR : (h : ℝ) =
        1 + (⌊Real.logb ((Δ : ℝ) - 1) (Nat.ceil ((c : ℝ) / (Δ : ℝ)) : ℝ)⌋ : ℝ) := by
      exact_mod_cast hh_eq
    linarith
  -- Upper-bound `(Δ - 1)^h ≤ (Δ - 1) * (c / Δ + 1)`.
  have hpow_le : ((Δ : ℝ) - 1) ^ h ≤ ((Δ : ℝ) - 1) * ((c : ℝ) / (Δ : ℝ) + 1) := by
    have hx1_pos : (0 : ℝ) < (c : ℝ) / (Δ : ℝ) + 1 := by linarith
    calc ((Δ : ℝ) - 1) ^ h
      _ = ((Δ : ℝ) - 1) ^ (h : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ ((Δ : ℝ) - 1) ^ (1 + Real.logb ((Δ : ℝ) - 1) ((c : ℝ) / (Δ : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hb_gt1.le hh_le
      _ = ((Δ : ℝ) - 1) ^ (1 : ℝ) *
            ((Δ : ℝ) - 1) ^ (Real.logb ((Δ : ℝ) - 1) ((c : ℝ) / (Δ : ℝ) + 1)) :=
        Real.rpow_add (by linarith) _ _
      _ = ((Δ : ℝ) - 1) * ((c : ℝ) / (Δ : ℝ) + 1) := by
        rw [Real.rpow_one, Real.rpow_logb (by linarith) (ne_of_gt hb_gt1) hx1_pos]
  -- Substitute into Equation (1) (`main.tex:637-641`).
  have hexact := lower_bound_exact G hG r H ι Δ hΔ hdeg v hreach
  have hstep1 :
      (c : ℝ) * Real.logb ((Δ : ℝ) - 1) ((c : ℝ) / (Δ : ℝ)) +
        (Δ : ℝ) * Real.logb ((Δ : ℝ) - 1) ((c : ℝ) / (Δ : ℝ)) / ((Δ : ℝ) - 2) -
        (Δ : ℝ) * (((Δ : ℝ) - 1) * ((c : ℝ) / (Δ : ℝ) + 1) - 1) / ((Δ : ℝ) - 2) ^ 2 ≤
      (vertexCost G hG r H ι v : ℝ) := by
    have ht1 : (c : ℝ) * Real.logb ((Δ : ℝ) - 1) ((c : ℝ) / (Δ : ℝ)) ≤ (c : ℝ) * (h : ℝ) :=
      mul_le_mul_of_nonneg_left hh_ge (Nat.cast_nonneg c)
    have ht2 : (Δ : ℝ) * Real.logb ((Δ : ℝ) - 1) ((c : ℝ) / (Δ : ℝ)) / ((Δ : ℝ) - 2) ≤
        (Δ : ℝ) * (h : ℝ) / ((Δ : ℝ) - 2) := by
      apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh_ge hΔ_pos.le) hΔ2_pos.le
    have ht3 : (Δ : ℝ) * (((Δ : ℝ) - 1) ^ h - 1) / ((Δ : ℝ) - 2) ^ 2 ≤
        (Δ : ℝ) * (((Δ : ℝ) - 1) * ((c : ℝ) / (Δ : ℝ) + 1) - 1) / ((Δ : ℝ) - 2) ^ 2 := by
      apply div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hpow_le 1) hΔ_pos.le) (sq_nonneg _)
    linarith [hexact]
  -- Algebraic simplification (`main.tex:641`).
  have hstep2 :
      (c : ℝ) * Real.logb ((Δ : ℝ) - 1) ((c : ℝ) / (Δ : ℝ)) +
        (Δ : ℝ) * Real.logb ((Δ : ℝ) - 1) ((c : ℝ) / (Δ : ℝ)) / ((Δ : ℝ) - 2) -
        (Δ : ℝ) * (((Δ : ℝ) - 1) * ((c : ℝ) / (Δ : ℝ) + 1) - 1) / ((Δ : ℝ) - 2) ^ 2 =
      (c : ℝ) * (Real.logb ((Δ : ℝ) - 1) ((c : ℝ) / (Δ : ℝ)) -
          ((Δ : ℝ) - 1) / ((Δ : ℝ) - 2) ^ 2) +
        (Δ : ℝ) / ((Δ : ℝ) - 2) * (Real.logb ((Δ : ℝ) - 1) ((c : ℝ) / (Δ : ℝ)) - 1) := by
    field_simp [hΔ_pos.ne', hΔ2_pos.ne']
    ring
  -- Second addend is nonnegative since `c / Δ ≥ Δ - 1`.
  have hlog_ge_one : 1 ≤ Real.logb ((Δ : ℝ) - 1) ((c : ℝ) / (Δ : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le hb_gt1 hx_pos, Real.rpow_one]
    exact hc_div_ge
  have hadd2_nonneg :
      0 ≤ (Δ : ℝ) / ((Δ : ℝ) - 2) * (Real.logb ((Δ : ℝ) - 1) ((c : ℝ) / (Δ : ℝ)) - 1) :=
    mul_nonneg (div_nonneg hΔ_pos.le hΔ2_pos.le) (sub_nonneg.mpr hlog_ge_one)
  -- Change of base and bounds `(Δ - 1)/(Δ - 2)^2 ≤ 2`, `log Δ / log(Δ - 1) ≤ 2` (`main.tex:648`).
  have hlog_div : Real.logb ((Δ : ℝ) - 1) ((c : ℝ) / (Δ : ℝ)) =
      Real.log (c : ℝ) / Real.log ((Δ : ℝ) - 1) -
        Real.log (Δ : ℝ) / Real.log ((Δ : ℝ) - 1) := by
    rw [Real.logb, Real.log_div (Nat.cast_pos.mpr hc_pos).ne' hΔ_pos.ne', sub_div]
  have hbound1 : ((Δ : ℝ) - 1) / ((Δ : ℝ) - 2) ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hΔ2_pos)]
    nlinarith
  have hbound2 : Real.log (Δ : ℝ) / Real.log ((Δ : ℝ) - 1) ≤ 2 := by
    rw [div_le_iff₀ hlogb_pos]
    have hsq : (Δ : ℝ) ≤ ((Δ : ℝ) - 1) ^ 2 := by nlinarith
    have hlog_le : Real.log (Δ : ℝ) ≤ Real.log (((Δ : ℝ) - 1) ^ 2) :=
      Real.log_le_log hΔ_pos hsq
    rw [Real.log_pow] at hlog_le
    norm_num at hlog_le
    linarith
  have hinner : Real.log (c : ℝ) / Real.log ((Δ : ℝ) - 1) - 4 ≤
      Real.logb ((Δ : ℝ) - 1) ((c : ℝ) / (Δ : ℝ)) - ((Δ : ℝ) - 1) / ((Δ : ℝ) - 2) ^ 2 := by
    rw [hlog_div]
    linarith
  calc (c : ℝ) * (Real.log (c : ℝ) / Real.log ((Δ : ℝ) - 1) - 4)
    _ ≤ (c : ℝ) * (Real.logb ((Δ : ℝ) - 1) ((c : ℝ) / (Δ : ℝ)) -
          ((Δ : ℝ) - 1) / ((Δ : ℝ) - 2) ^ 2) :=
      mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg c)
    _ ≤ (c : ℝ) * (Real.logb ((Δ : ℝ) - 1) ((c : ℝ) / (Δ : ℝ)) -
          ((Δ : ℝ) - 1) / ((Δ : ℝ) - 2) ^ 2) +
          (Δ : ℝ) / ((Δ : ℝ) - 2) * (Real.logb ((Δ : ℝ) - 1) ((c : ℝ) / (Δ : ℝ)) - 1) :=
      le_add_of_nonneg_right hadd2_nonneg
    _ ≤ (vertexCost G hG r H ι v : ℝ) := by
      rw [← hstep2]
      exact hstep1

/-- Base-2 logarithm specialization of `lower_bound_simplified` at `Δ = 3` (`main.tex:749`):
for `c_v ≥ 6`, `cost_H(v) ≥ c_v * (log₂ c_v - 4)`. -/
theorem lower_bound_degree_three_logb (G : SimpleGraph V) (hG : G.IsTree) (r : V)
    (H : SimpleGraph W) [DecidableRel H.Adj] (ι : V ↪ W)
    (hdeg : ∀ w : W, H.degree w ≤ 3) (v : V)
    (hreach : ∀ w : V, hG.IsChild r v w → H.Reachable (ι v) (ι w))
    (hc : 6 ≤ numChildren G hG r v) :
    (numChildren G hG r v : ℝ) * (Real.logb 2 (numChildren G hG r v : ℝ) - 4) ≤
      (vertexCost G hG r H ι v : ℝ) := by
  have h := lower_bound_simplified G hG r H ι 3 (le_refl 3) hdeg v hreach (by omega)
  have h2 : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  rw [h2, ← Real.logb] at h
  exact h

end LowerBoundProofs

end Papers.arxiv_2604_20786
