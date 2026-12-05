/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Hu and Yumo Liu,
   "A 21-Coloring of the Plane Without Monochromatic Unit-Area Rectangles",
   arXiv:2609.00583 (v1), https://arxiv.org/abs/2609.00583.
   Original paper copyright (c) 2026 Gary Hu and Yumo Liu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2609_00583.TriangularVoronoi

import Mathlib.Data.ZMod.Basic

/-!
# Sharpness of the Index-21 Sublattice Construction (`arXiv:2609.00583v1`)

This module proves under standard Lean axioms (`arXiv:2609.00583v1`, Section 3) that $21$ is the
minimum index of a finite-index sublattice $M \subset L = \mathbb{Z} + \mathbb{Z}\omega$ whose
scaled hexagonal cells $s (m + 4 H_0)$ separate the origin cell $s (4 H_0) \subset B(0, 2)$ from
every nonzero translate $s (m + 4 H_0)$ avoiding the closed disk $\overline{B}(0, 2)$.

## Main declarations

* `Papers.arxiv_2609_00583.shiftedFourVoronoiCell`,
  `Papers.arxiv_2609_00583.shiftedFourVoronoiCell_def`,
  `Papers.arxiv_2609_00583.mem_shiftedFourVoronoiCell_iff`,
  `Papers.arxiv_2609_00583.mem_shiftedFourVoronoiCell_int_iff`:
  the shifted hexagon $Q = 4H_0 - (1 + \omega)/3$ and its integer triangular-coordinate
  characterization.
* `Papers.arxiv_2609_00583.shiftedHexagonLatticeCoords`,
  `Papers.arxiv_2609_00583.shiftedHexagonLatticeCoords_def`,
  `Papers.arxiv_2609_00583.mem_shiftedHexagonLatticeCoords_iff`,
  `Papers.arxiv_2609_00583.shiftedHexagonLatticeCoords_eq_table`,
  `Papers.arxiv_2609_00583.card_shiftedHexagonLatticeCoords`,
  `Papers.arxiv_2609_00583.ncard_shiftedFourVoronoiCell_inter_triangularLattice`: explicit
  enumeration of the $21$ lattice points in $Q \cap L$.
* `Papers.arxiv_2609_00583.exists_mem_ne_zero_infDist_four_voronoi_le`,
  `Papers.arxiv_2609_00583.enatCard_quotient_le_twenty_iff_relIndex`,
  `Papers.arxiv_2609_00583.exists_mem_ne_zero_infDist_four_voronoi_le_of_enatCard`: any
  sublattice $M \le L$ of index at most $20$ contains a nonzero element $m \in M$ with
  $d(m, 4H_0) \le 4/\sqrt{3}$.
* `Papers.arxiv_2609_00583.scale_lt_sqrt_three_div_two_of_subset_ball`,
  `Papers.arxiv_2609_00583.four_div_sqrt_three_lt_infDist_of_disjoint_closedBall`,
  `Papers.arxiv_2609_00583.IsSeparatingSublattice`,
  `Papers.arxiv_2609_00583.isSeparatingSublattice_def`,
  `Papers.arxiv_2609_00583.twentyOne_le_relIndex_of_isSeparatingSublattice`,
  `Papers.arxiv_2609_00583.isSeparatingSublattice_alphaSublattice`,
  `Papers.arxiv_2609_00583.isLeast_relIndex_isSeparatingSublattice`: separation implies index
  $\ge 21$, the sublattice $\alpha L$ achieves index $21$ at scale $5/6$, and $21$ is the minimum
  index.
* `Papers.arxiv_2609_00583.indexNineteenSublattice`,
  `Papers.arxiv_2609_00583.indexNineteenSublattice_def`,
  `Papers.arxiv_2609_00583.mem_indexNineteenSublattice_iff`,
  `Papers.arxiv_2609_00583.indexNineteenSublattice_le`,
  `Papers.arxiv_2609_00583.add_mul_sixthRoot_mem_indexNineteenSublattice_iff`,
  `Papers.arxiv_2609_00583.relIndex_indexNineteenSublattice`,
  `Papers.arxiv_2609_00583.exists_mem_ne_zero_infDist_four_voronoi_le_indexNineteenSublattice`,
  `Papers.arxiv_2609_00583.not_isSeparatingSublattice_indexNineteenSublattice`: concrete
  index-$19$ sublattice $(3 + 2\omega) L$ illustrating the index bound.

## Source correspondence

* `main.tex` (`arXiv:2609.00583v1`):
  - Section 3 (lines 97--100):
    `Papers.arxiv_2609_00583.scale_lt_sqrt_three_div_two_of_subset_ball`,
    `Papers.arxiv_2609_00583.four_div_sqrt_three_lt_infDist_of_disjoint_closedBall`,
    `Papers.arxiv_2609_00583.IsSeparatingSublattice`.
  - Proposition 3.1 (lines 101--122):
    `Papers.arxiv_2609_00583.shiftedFourVoronoiCell`,
    `Papers.arxiv_2609_00583.mem_shiftedFourVoronoiCell_int_iff`,
    `Papers.arxiv_2609_00583.shiftedHexagonLatticeCoords_eq_table`,
    `Papers.arxiv_2609_00583.card_shiftedHexagonLatticeCoords`,
    `Papers.arxiv_2609_00583.ncard_shiftedFourVoronoiCell_inter_triangularLattice`,
    `Papers.arxiv_2609_00583.exists_mem_ne_zero_infDist_four_voronoi_le`,
    `Papers.arxiv_2609_00583.exists_mem_ne_zero_infDist_four_voronoi_le_of_enatCard`.
  - Section 3 conclusion (line 124):
    `Papers.arxiv_2609_00583.twentyOne_le_relIndex_of_isSeparatingSublattice`,
    `Papers.arxiv_2609_00583.isSeparatingSublattice_alphaSublattice`,
    `Papers.arxiv_2609_00583.isLeast_relIndex_isSeparatingSublattice`.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2609_00583

/-! ### Shifted hexagon $Q = 4H_0 - (1 + \omega)/3$ and its 21 lattice points -/

/-- The shifted scaled Voronoi hexagon $Q = 4H_0 - (1 + \omega)/3$. -/
noncomputable def shiftedFourVoronoiCell : Set ℂ :=
  (-((1 + sixthRoot) / 3)) +ᵥ ((4 : ℝ) • triangularVoronoiCell)

/-- Definitional unfolding of `shiftedFourVoronoiCell`. -/
theorem shiftedFourVoronoiCell_def :
    shiftedFourVoronoiCell = (-((1 + sixthRoot) / 3)) +ᵥ ((4 : ℝ) • triangularVoronoiCell) :=
  rfl

@[simp, grind =]
theorem mem_shiftedFourVoronoiCell_iff {z : ℂ} :
    z ∈ shiftedFourVoronoiCell ↔ z + (1 + sixthRoot) / 3 ∈ (4 : ℝ) • triangularVoronoiCell := by
  rw [shiftedFourVoronoiCell_def, Set.mem_vadd_set]
  simp only [vadd_eq_add]
  constructor
  · rintro ⟨w, hw, rfl⟩
    convert hw using 1
    ring
  · intro hz
    exact ⟨z + (1 + sixthRoot) / 3, hz, by ring⟩

/-- Integer triangular-coordinate characterization of membership in the shifted hexagon $Q$:
$p + q\omega \in Q \iff |2p + q + 1| \le 4 \wedge |p + 2q + 1| \le 4 \wedge |q - p| \le 4$. -/
theorem mem_shiftedFourVoronoiCell_int_iff (p q : ℤ) :
    (p : ℂ) + (q : ℂ) * sixthRoot ∈ shiftedFourVoronoiCell ↔
      |2 * p + q + 1| ≤ 4 ∧ |p + 2 * q + 1| ≤ 4 ∧ |q - p| ≤ 4 := by
  rw [mem_shiftedFourVoronoiCell_iff]
  have hsum : (p : ℂ) + (q : ℂ) * sixthRoot + (1 + sixthRoot) / 3 =
      (((p : ℝ) + 1 / 3 : ℝ) : ℂ) + (((q : ℝ) + 1 / 3 : ℝ) : ℂ) * sixthRoot := by
    push_cast
    ring
  rw [hsum, mem_four_smul_triangularVoronoiCell_coord_iff]
  have h1 : 2 * ((p : ℝ) + 1 / 3) + ((q : ℝ) + 1 / 3) = ((2 * p + q + 1 : ℤ) : ℝ) := by
    push_cast; ring
  have h2 : ((p : ℝ) + 1 / 3) + 2 * ((q : ℝ) + 1 / 3) = ((p + 2 * q + 1 : ℤ) : ℝ) := by
    push_cast; ring
  have h3 : ((q : ℝ) + 1 / 3) - ((p : ℝ) + 1 / 3) = ((q - p : ℤ) : ℝ) := by
    push_cast; ring
  rw [h1, h2, h3]
  have hint : ∀ k : ℤ, |(k : ℝ)| ≤ (4 : ℝ) ↔ |k| ≤ (4 : ℤ) := fun k ↦ by
    rw [← Int.cast_abs]
    norm_cast
  rw [hint, hint, hint]

/-- Finite coordinate set of all integer pairs $(p, q) \in \mathbb{Z}^2$ such that
$p + q\omega \in Q$. -/
def shiftedHexagonLatticeCoords : Finset (ℤ × ℤ) :=
  (Finset.Icc (-3 : ℤ) 2 ×ˢ Finset.Icc (-3 : ℤ) 2).filter
    (fun pq ↦ |2 * pq.1 + pq.2 + 1| ≤ 4 ∧ |pq.1 + 2 * pq.2 + 1| ≤ 4 ∧ |pq.2 - pq.1| ≤ 4)

/-- Definitional unfolding of `shiftedHexagonLatticeCoords`. -/
theorem shiftedHexagonLatticeCoords_def :
    shiftedHexagonLatticeCoords =
      (Finset.Icc (-3 : ℤ) 2 ×ˢ Finset.Icc (-3 : ℤ) 2).filter
        (fun pq ↦ |2 * pq.1 + pq.2 + 1| ≤ 4 ∧ |pq.1 + 2 * pq.2 + 1| ≤ 4 ∧ |pq.2 - pq.1| ≤ 4) :=
  rfl

/-- Equivalence between membership in `shiftedHexagonLatticeCoords` and lattice
membership in `shiftedFourVoronoiCell`. -/
theorem mem_shiftedHexagonLatticeCoords_iff (p q : ℤ) :
    (p, q) ∈ shiftedHexagonLatticeCoords ↔
      (p : ℂ) + (q : ℂ) * sixthRoot ∈ shiftedFourVoronoiCell := by
  rw [mem_shiftedFourVoronoiCell_int_iff, shiftedHexagonLatticeCoords_def, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨_, h1, h2, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    rw [abs_le] at h1 h2 h3
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, abs_le.mpr h1, abs_le.mpr h2,
      abs_le.mpr h3⟩

/-- Explicit table of the $21$ integer coordinate pairs $(p, q)$ of lattice points in $Q$. -/
theorem shiftedHexagonLatticeCoords_eq_table :
    shiftedHexagonLatticeCoords =
      {(1, -3),
       (-1, -2), (0, -2), (1, -2), (2, -2),
       (-2, -1), (-1, -1), (0, -1), (1, -1), (2, -1),
       (-2, 0), (-1, 0), (0, 0), (1, 0),
       (-3, 1), (-2, 1), (-1, 1), (0, 1), (1, 1),
       (-2, 2), (-1, 2)} := by
  decide

/-- There are exactly $21$ coordinate pairs in `shiftedHexagonLatticeCoords`. -/
theorem card_shiftedHexagonLatticeCoords : shiftedHexagonLatticeCoords.card = 21 := by
  decide

/-- There are exactly $21$ points of the triangular lattice $L$ in the shifted hexagon $Q$. -/
theorem ncard_shiftedFourVoronoiCell_inter_triangularLattice :
    (shiftedFourVoronoiCell ∩ (triangularLattice : Set ℂ)).ncard = 21 := by
  let f : ℤ × ℤ → ℂ := fun pq ↦ (pq.1 : ℂ) + (pq.2 : ℂ) * sixthRoot
  have hf_inj : Function.Injective f := by
    intro a b hab
    apply triangularLatticeEquiv.injective
    apply Subtype.ext
    simpa only [triangularLatticeEquiv_apply] using hab
  have hset : shiftedFourVoronoiCell ∩ (triangularLattice : Set ℂ) =
      f '' (shiftedHexagonLatticeCoords : Set (ℤ × ℤ)) := by
    ext z
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_image]
    constructor
    · rintro ⟨hzQ, hzL⟩
      obtain ⟨p, q, rfl⟩ := mem_triangularLattice_iff.mp hzL
      exact ⟨(p, q), Finset.mem_coe.mpr ((mem_shiftedHexagonLatticeCoords_iff p q).mpr hzQ), rfl⟩
    · rintro ⟨⟨p, q⟩, hpq, rfl⟩
      exact ⟨(mem_shiftedHexagonLatticeCoords_iff p q).mp (Finset.mem_coe.mp hpq),
        mem_triangularLattice_iff.mpr ⟨p, q, rfl⟩⟩
  rw [hset, Set.ncard_image_of_injective _ hf_inj, Set.ncard_coe_finset,
    card_shiftedHexagonLatticeCoords]

/-! ### Pigeonhole bound for sublattices of index at most 20 -/

/-- Any finite-index sublattice $M \le L$ of index at most $20$ contains a nonzero element
$m \in M$ at distance at most $4 / \sqrt{3}$ from $4 H_0$. -/
theorem exists_mem_ne_zero_infDist_four_voronoi_le {M : AddSubgroup ℂ}
    (hML : M ≤ triangularLattice) (hfin : M.relIndex triangularLattice ≠ 0)
    (hle : M.relIndex triangularLattice ≤ 20) :
    ∃ m ∈ M, m ≠ 0 ∧ Metric.infDist m ((4 : ℝ) • triangularVoronoiCell) ≤ 4 / Real.sqrt 3 := by
  classical
  let N := M.addSubgroupOf triangularLattice
  have hfinite : Finite (triangularLattice ⧸ N) := Nat.finite_of_card_ne_zero hfin
  have hft : Fintype (triangularLattice ⧸ N) := Fintype.ofFinite _
  let q : triangularLattice →+ (triangularLattice ⧸ N) := QuotientAddGroup.mk' N
  have hcard_lt : (@Finset.univ (triangularLattice ⧸ N) hft).card <
      shiftedHexagonLatticeCoords.card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    change M.relIndex triangularLattice < shiftedHexagonLatticeCoords.card
    rw [card_shiftedHexagonLatticeCoords]
    omega
  obtain ⟨pq₁, hpq₁, pq₂, hpq₂, hne, hmk⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    hcard_lt (fun pq _ ↦ Finset.mem_univ (q (triangularLatticeEquiv pq)))
  let x : ℂ := triangularLatticeEquiv pq₁
  let y : ℂ := triangularLatticeEquiv pq₂
  let m : ℂ := x - y
  have hm_mem : m ∈ M := by
    have hdiff_neg : -(triangularLatticeEquiv pq₁) + triangularLatticeEquiv pq₂ ∈ N :=
      QuotientAddGroup.eq.mp hmk
    have hdiff : triangularLatticeEquiv pq₁ - triangularLatticeEquiv pq₂ ∈ N := by
      have hneg := N.neg_mem hdiff_neg
      convert hneg using 1
      abel
    have hmem_map : triangularLattice.subtype
        (triangularLatticeEquiv pq₁ - triangularLatticeEquiv pq₂) ∈
        N.map triangularLattice.subtype :=
      AddSubgroup.mem_map_of_mem triangularLattice.subtype hdiff
    rw [AddSubgroup.map_addSubgroupOf_eq_of_le hML] at hmem_map
    simpa only [AddSubgroup.coe_subtype, AddSubgroup.coe_sub, x, y, m] using hmem_map
  have hm_ne : m ≠ 0 := by
    intro hm0
    have hxy : x = y := sub_eq_zero.mp hm0
    apply hne
    apply triangularLatticeEquiv.injective
    exact Subtype.ext hxy
  let c : ℂ := (1 + sixthRoot) / 3
  have hxQ : x ∈ shiftedFourVoronoiCell := by
    have h1 := (mem_shiftedHexagonLatticeCoords_iff pq₁.1 pq₁.2).mp hpq₁
    simpa only [x, triangularLatticeEquiv_apply] using h1
  have hyQ : y ∈ shiftedFourVoronoiCell := by
    have h2 := (mem_shiftedHexagonLatticeCoords_iff pq₂.1 pq₂.2).mp hpq₂
    simpa only [y, triangularLatticeEquiv_apply] using h2
  obtain ⟨u, hu, hux⟩ := Set.mem_smul_set.mp (mem_shiftedFourVoronoiCell_iff.mp hxQ)
  obtain ⟨v, hv, hvy⟩ := Set.mem_smul_set.mp (mem_shiftedFourVoronoiCell_iff.mp hyQ)
  let w : ℂ := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • (-v)
  have hw_mem : w ∈ triangularVoronoiCell :=
    convex_triangularVoronoiCell hu (neg_mem_triangularVoronoiCell_iff.mpr hv)
      (by norm_num) (by norm_num) (by norm_num)
  have h4w : (4 : ℝ) • w = m / 2 := by
    have hu' : (4 : ℝ) • u = x + c := hux
    have hv' : (4 : ℝ) • v = y + c := hvy
    calc
      (4 : ℝ) • w = (1 / 2 : ℝ) • ((4 : ℝ) • u) - (1 / 2 : ℝ) • ((4 : ℝ) • v) := by
        simp only [w, smul_add, smul_neg, Complex.real_smul]
        push_cast
        ring
      _ = (1 / 2 : ℝ) • (x + c) - (1 / 2 : ℝ) • (y + c) := by rw [hu', hv']
      _ = m / 2 := by
        simp only [m, Complex.real_smul]
        push_cast
        ring
  have hm2_mem : m / 2 ∈ (4 : ℝ) • triangularVoronoiCell :=
    Set.mem_smul_set.mpr ⟨w, hw_mem, h4w⟩
  have hw_norm : ‖w‖ ≤ 1 / Real.sqrt 3 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      triangularVoronoiCell_subset_closedBall hw_mem
  have hm2_norm : ‖m / 2‖ ≤ 4 / Real.sqrt 3 := by
    rw [← h4w, norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc
      4 * ‖w‖ ≤ 4 * (1 / Real.sqrt 3) := by gcongr
      _ = 4 / Real.sqrt 3 := by ring
  have hdist_m : dist m (m / 2) = ‖m / 2‖ := by
    rw [dist_eq_norm]
    have hhalf : m - m / 2 = m / 2 := by ring
    rw [hhalf]
  refine ⟨m, hm_mem, hm_ne, ?_⟩
  exact (Metric.infDist_le_dist_of_mem hm2_mem).trans (hdist_m ▸ hm2_norm)

/-- Comparison between the `ENat.card` quotient cardinality bound and `AddSubgroup.relIndex`
finiteness and bound. -/
theorem enatCard_quotient_le_twenty_iff_relIndex {M : AddSubgroup ℂ} :
    ENat.card (triangularLattice ⧸ M.addSubgroupOf triangularLattice) ≤ 20 ↔
      M.relIndex triangularLattice ≠ 0 ∧ M.relIndex triangularLattice ≤ 20 := by
  let Q := triangularLattice ⧸ M.addSubgroupOf triangularLattice
  change ENat.card Q ≤ 20 ↔ Nat.card Q ≠ 0 ∧ Nat.card Q ≤ 20
  rcases finite_or_infinite Q with hfin | hinf
  · rw [ENat.card_eq_coe_natCard]
    have hpos : 0 < Nat.card Q := Finite.card_pos
    exact ⟨fun h ↦ ⟨hpos.ne', by exact_mod_cast h⟩, fun ⟨_, h⟩ ↦ by exact_mod_cast h⟩
  · rw [ENat.card_eq_top_of_infinite, Nat.card_eq_zero_of_infinite]
    simp

/-- `ENat.card` quotient formulation of the index-$20$ distance bound: if $M \le L$ has
quotient cardinality at most $20$ in $\mathbb{N}_\infty$, then there exists $0 \ne m \in M$ with
$d(m, 4 H_0) \le 4 / \sqrt{3}$. -/
theorem exists_mem_ne_zero_infDist_four_voronoi_le_of_enatCard {M : AddSubgroup ℂ}
    (hML : M ≤ triangularLattice)
    (hle : ENat.card (triangularLattice ⧸ M.addSubgroupOf triangularLattice) ≤ 20) :
    ∃ m ∈ M, m ≠ 0 ∧ Metric.infDist m ((4 : ℝ) • triangularVoronoiCell) ≤ 4 / Real.sqrt 3 := by
  obtain ⟨hfin, hle'⟩ := enatCard_quotient_le_twenty_iff_relIndex.mp hle
  exact exists_mem_ne_zero_infDist_four_voronoi_le hML hfin hle'

/-! ### Scaling deduction and optimality of index 21 -/

/-- If the scaled cell $s (4 H_0)$ lies inside the open disk $B(0, 2)$ for $s \ge 0$, then
$s < \sqrt{3} / 2$. -/
theorem scale_lt_sqrt_three_div_two_of_subset_ball {s : ℝ} (hs : 0 ≤ s)
    (h0 : s • ((4 : ℝ) • triangularVoronoiCell) ⊆ Metric.ball (0 : ℂ) 2) :
    s < Real.sqrt 3 / 2 := by
  have hp₀ : (4 : ℝ) • ((1 + sixthRoot) / 3) ∈ (4 : ℝ) • triangularVoronoiCell :=
    Set.smul_mem_smul_set one_add_sixthRoot_div_three_mem_triangularVoronoiCell
  have hmem : s • ((4 : ℝ) • ((1 + sixthRoot) / 3)) ∈ Metric.ball (0 : ℂ) 2 :=
    h0 (Set.smul_mem_smul_set hp₀)
  rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_smul, Real.norm_of_nonneg hs,
    Real.norm_of_nonneg (by norm_num), norm_one_add_sixthRoot_div_three] at hmem
  have hsqrt : 0 < Real.sqrt 3 := by positivity
  have h1 : s * 4 < 2 * Real.sqrt 3 := by
    calc
      s * 4 = s * (4 * (1 / Real.sqrt 3)) * Real.sqrt 3 := by field_simp
      _ < 2 * Real.sqrt 3 := by exact mul_lt_mul_of_pos_right hmem hsqrt
  linarith

/-- If $0 < s < \sqrt{3} / 2$ and $s (m + 4 H_0)$ is disjoint from the closed disk
$\overline{B}(0, 2)$, then $4 / \sqrt{3} < d(m, 4 H_0)$. -/
theorem four_div_sqrt_three_lt_infDist_of_disjoint_closedBall {s : ℝ} {m : ℂ}
    (hs_pos : 0 < s) (hs_lt : s < Real.sqrt 3 / 2)
    (hm : Disjoint (s • (m +ᵥ ((4 : ℝ) • triangularVoronoiCell))) (Metric.closedBall (0 : ℂ) 2)) :
    4 / Real.sqrt 3 < Metric.infDist m ((4 : ℝ) • triangularVoronoiCell) := by
  have hcomp : IsCompact ((4 : ℝ) • triangularVoronoiCell) :=
    isCompact_triangularVoronoiCell.smul 4
  have hne : ((4 : ℝ) • triangularVoronoiCell).Nonempty :=
    ⟨(4 : ℝ) • (0 : ℂ), Set.smul_mem_smul_set zero_mem_triangularVoronoiCell⟩
  obtain ⟨y, hy, hyd⟩ := hcomp.exists_infDist_eq_dist hne m
  obtain ⟨u, hu, rfl⟩ := Set.mem_smul_set.mp hy
  have hneg_u : (4 : ℝ) • (-u) ∈ (4 : ℝ) • triangularVoronoiCell :=
    Set.smul_mem_smul_set (neg_mem_triangularVoronoiCell_iff.mpr hu)
  have hvadd : m + (4 : ℝ) • (-u) ∈ m +ᵥ ((4 : ℝ) • triangularVoronoiCell) :=
    Set.vadd_mem_vadd_set hneg_u
  have hsmul : s • (m + (4 : ℝ) • (-u)) ∈ s • (m +ᵥ ((4 : ℝ) • triangularVoronoiCell)) :=
    Set.smul_mem_smul_set hvadd
  have hnot : s • (m + (4 : ℝ) • (-u)) ∉ Metric.closedBall (0 : ℂ) 2 :=
    hm.notMem_of_mem_left hsmul
  rw [Metric.mem_closedBall, not_le, dist_zero_right] at hnot
  have heq : m + (4 : ℝ) • (-u) = m - (4 : ℝ) • u := by
    simp only [smul_neg, sub_eq_add_neg]
  rw [heq, norm_smul, Real.norm_of_nonneg hs_pos.le, ← dist_eq_norm, ← hyd] at hnot
  have hinf_pos : 0 < Metric.infDist m ((4 : ℝ) • triangularVoronoiCell) := by nlinarith
  have hlt : 2 < (Real.sqrt 3 / 2) * Metric.infDist m ((4 : ℝ) • triangularVoronoiCell) :=
    hnot.trans (mul_lt_mul_of_pos_right hs_lt hinf_pos)
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < Real.sqrt 3)]
  linarith

/-- Predicate asserting that a finite-index sublattice $M \le L$ admits a positive scale
factor $s > 0$ placing $s (4 H_0)$ inside $B(0, 2)$ and all nonzero translates
$s (m + 4 H_0)$ ($0 \ne m \in M$) disjoint from $\overline{B}(0, 2)$. -/
def IsSeparatingSublattice (M : AddSubgroup ℂ) : Prop :=
  M ≤ triangularLattice ∧ M.relIndex triangularLattice ≠ 0 ∧
    ∃ s : ℝ, 0 < s ∧ s • ((4 : ℝ) • triangularVoronoiCell) ⊆ Metric.ball (0 : ℂ) 2 ∧
      ∀ m ∈ M, m ≠ 0 →
        Disjoint (s • (m +ᵥ ((4 : ℝ) • triangularVoronoiCell))) (Metric.closedBall (0 : ℂ) 2)

/-- Definitional unfolding of `IsSeparatingSublattice`. -/
theorem isSeparatingSublattice_def (M : AddSubgroup ℂ) :
    IsSeparatingSublattice M =
      (M ≤ triangularLattice ∧ M.relIndex triangularLattice ≠ 0 ∧
        ∃ s : ℝ, 0 < s ∧ s • ((4 : ℝ) • triangularVoronoiCell) ⊆ Metric.ball (0 : ℂ) 2 ∧
          ∀ m ∈ M, m ≠ 0 →
            Disjoint (s • (m +ᵥ ((4 : ℝ) • triangularVoronoiCell)))
              (Metric.closedBall (0 : ℂ) 2)) :=
  rfl

/-- Every separating sublattice $M \le L$ has index at least $21$ in $L$. -/
theorem twentyOne_le_relIndex_of_isSeparatingSublattice {M : AddSubgroup ℂ}
    (hM : IsSeparatingSublattice M) :
    21 ≤ M.relIndex triangularLattice := by
  rw [isSeparatingSublattice_def] at hM
  rcases hM with ⟨hML, hfin, s, hs_pos, h0, hdisj⟩
  have hs_lt : s < Real.sqrt 3 / 2 :=
    scale_lt_sqrt_three_div_two_of_subset_ball hs_pos.le h0
  by_contra hlt
  have hle : M.relIndex triangularLattice ≤ 20 := by omega
  obtain ⟨m, hm, hne, hinf⟩ := exists_mem_ne_zero_infDist_four_voronoi_le hML hfin hle
  have hgt : 4 / Real.sqrt 3 < Metric.infDist m ((4 : ℝ) • triangularVoronoiCell) :=
    four_div_sqrt_three_lt_infDist_of_disjoint_closedBall hs_pos hs_lt (hdisj m hm hne)
  linarith

private lemma four_voronoi_re_le_two {w : ℂ} (hw : w ∈ (4 : ℝ) • triangularVoronoiCell) :
    |w.re| ≤ 2 := by
  obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.mp hw
  have hz_eq : ((triangularCoordEquiv.symm z).1 : ℂ) +
      ((triangularCoordEquiv.symm z).2 : ℂ) * sixthRoot = z := by
    rw [← triangularCoordEquiv_apply]
    exact triangularCoordEquiv.apply_symm_apply z
  set x := (triangularCoordEquiv.symm z).1
  set y := (triangularCoordEquiv.symm z).2
  have h1 := ((mem_triangularVoronoiCell_coord_iff x y).mp (hz_eq ▸ hz)).1
  have hre : ((4 : ℝ) • z).re = 2 * (2 * x + y) := by
    rw [← hz_eq, Complex.real_smul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      sixthRoot_re, sixthRoot_im, zero_mul, sub_zero]
    ring
  rw [hre, abs_mul, abs_of_nonneg (by norm_num)]
  linarith

private lemma five_div_two_le_norm_huLiuAlpha_mul_add {h w : ℂ}
    (hh : h ∈ triangularLattice) (hne : h ≠ 0) (hw : w ∈ (4 : ℝ) • triangularVoronoiCell) :
    5 / 2 ≤ ‖huLiuAlpha * h + w‖ := by
  rcases norm_eq_one_or_sqrt_three_le_of_mem_triangularLattice hh hne with hunit | hlarge
  · have hh_inv : h⁻¹ ∈ triangularLattice := inv_mem_triangularLattice_of_norm_eq_one hh hunit
    have hh_inv_norm : ‖h⁻¹‖ = 1 := by rw [norm_inv, hunit, inv_one]
    obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.mp hw
    have hz' : h⁻¹ * z ∈ triangularVoronoiCell :=
      (mul_mem_triangularVoronoiCell_iff_of_norm_eq_one hh_inv hh_inv_norm).mpr hz
    have hw' : (4 : ℝ) • (h⁻¹ * z) ∈ (4 : ℝ) • triangularVoronoiCell :=
      Set.smul_mem_smul_set hz'
    have hre_bound := (abs_le.mp (four_voronoi_re_le_two hw')).1
    have hmul_eq : huLiuAlpha * h + (4 : ℝ) • z = h * (huLiuAlpha + (4 : ℝ) • (h⁻¹ * z)) := by
      have hh0 : h ≠ 0 := norm_ne_zero_iff.mp (by rw [hunit]; exact one_ne_zero)
      simp only [Complex.real_smul]
      calc
        huLiuAlpha * h + (4 : ℂ) * z = h * huLiuAlpha + (h * h⁻¹) * ((4 : ℂ) * z) := by
          rw [mul_inv_cancel₀ hh0, one_mul, mul_comm huLiuAlpha h]
        _ = h * (huLiuAlpha + (4 : ℂ) * (h⁻¹ * z)) := by ring
    rw [hmul_eq, norm_mul, hunit, one_mul]
    have hre_ge : 5 / 2 ≤ (huLiuAlpha + (4 : ℝ) • (h⁻¹ * z)).re := by
      rw [Complex.add_re, huLiuAlpha_re]
      linarith
    exact hre_ge.trans (Complex.re_le_norm _)
  · obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.mp hw
    have hz_norm : ‖z‖ ≤ 1 / Real.sqrt 3 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        triangularVoronoiCell_subset_closedBall hz
    have hw_norm : ‖(4 : ℝ) • z‖ ≤ 4 / Real.sqrt 3 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      calc
        4 * ‖z‖ ≤ 4 * (1 / Real.sqrt 3) := by gcongr
        _ = 4 / Real.sqrt 3 := by ring
    have hprod_norm : Real.sqrt 63 ≤ ‖huLiuAlpha * h‖ := by
      rw [norm_mul, norm_huLiuAlpha]
      calc
        Real.sqrt 63 = Real.sqrt (21 * 3) := by norm_num
        _ = Real.sqrt 21 * Real.sqrt 3 := Real.sqrt_mul (by norm_num) 3
        _ ≤ Real.sqrt 21 * ‖h‖ := by gcongr
    have hrev : ‖huLiuAlpha * h‖ - ‖(4 : ℝ) • z‖ ≤ ‖huLiuAlpha * h + (4 : ℝ) • z‖ := by
      have h1 := norm_sub_norm_le (huLiuAlpha * h) (-((4 : ℝ) • z))
      simpa only [norm_neg, sub_neg_eq_add] using h1
    have hsqrt63 : (6 : ℝ) ≤ Real.sqrt 63 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hsqrt3 : (3 / 2 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hw_upper : 4 / Real.sqrt 3 < 8 / 3 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith

/-- The index-$21$ sublattice `alphaSublattice` is separating at scale $s = 5/6$. -/
theorem isSeparatingSublattice_alphaSublattice : IsSeparatingSublattice alphaSublattice := by
  rw [isSeparatingSublattice_def]
  refine ⟨alphaSublattice_le, by rw [relIndex_alphaSublattice]; decide, 5 / 6, by norm_num, ?_, ?_⟩
  · intro u hu
    obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp hu
    obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.mp hw
    have hz_norm : ‖z‖ ≤ 1 / Real.sqrt 3 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        triangularVoronoiCell_subset_closedBall hz
    rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
      Real.norm_of_nonneg (by norm_num)]
    have hsqrt3 : (5 / 3 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hbound : (5 / 6 : ℝ) * (4 * (1 / Real.sqrt 3)) < 2 := by
      rw [show (5 / 6 : ℝ) * (4 * (1 / Real.sqrt 3)) = 10 / (3 * Real.sqrt 3) by ring,
        div_lt_iff₀ (by positivity)]
      linarith
    calc
      (5 / 6 : ℝ) * (4 * ‖z‖) ≤ (5 / 6 : ℝ) * (4 * (1 / Real.sqrt 3)) := by gcongr
      _ < 2 := hbound
  · intro m hm hm_ne
    rw [Set.disjoint_left]
    intro u hu hball
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hu
    obtain ⟨w, hw, rfl⟩ := Set.mem_vadd_set.mp hy
    obtain ⟨h, hh, rfl⟩ := mem_alphaSublattice_iff.mp hm
    have hh_ne : h ≠ 0 := right_ne_zero_of_mul hm_ne
    have hnorm := five_div_two_le_norm_huLiuAlpha_mul_add hh hh_ne hw
    rw [Metric.mem_closedBall, dist_zero_right, vadd_eq_add, norm_smul,
      Real.norm_of_nonneg (by norm_num)] at hball
    linarith

/-- Sharpness of index $21$: $21$ is the least index among all separating sublattices of $L$. -/
theorem isLeast_relIndex_isSeparatingSublattice :
    IsLeast {k : ℕ | ∃ M : AddSubgroup ℂ, IsSeparatingSublattice M ∧
      M.relIndex triangularLattice = k} 21 := by
  refine ⟨⟨alphaSublattice, isSeparatingSublattice_alphaSublattice, relIndex_alphaSublattice⟩, ?_⟩
  rintro k ⟨M, hM, rfl⟩
  exact twentyOne_le_relIndex_of_isSeparatingSublattice hM

/-! ### Concrete index-19 sublattice witness -/

/-- The index-$19$ sublattice $(3 + 2\omega) L \subset L$. -/
noncomputable def indexNineteenSublattice : AddSubgroup ℂ :=
  triangularLattice.map (AddMonoidHom.mulLeft (3 + 2 * sixthRoot))

/-- Definitional unfolding of `indexNineteenSublattice`. -/
theorem indexNineteenSublattice_def :
    indexNineteenSublattice = triangularLattice.map (AddMonoidHom.mulLeft (3 + 2 * sixthRoot)) :=
  rfl

/-- Membership characterization of `indexNineteenSublattice`. -/
theorem mem_indexNineteenSublattice_iff {z : ℂ} :
    z ∈ indexNineteenSublattice ↔ ∃ h ∈ triangularLattice, z = (3 + 2 * sixthRoot) * h := by
  simp only [indexNineteenSublattice, AddSubgroup.mem_map, AddMonoidHom.coe_mulLeft, eq_comm]

/-- Containment $(3 + 2\omega) L \le L$. -/
theorem indexNineteenSublattice_le : indexNineteenSublattice ≤ triangularLattice := by
  intro z hz
  obtain ⟨h, hh, rfl⟩ := mem_indexNineteenSublattice_iff.mp hz
  have hbeta : (3 : ℂ) + 2 * sixthRoot ∈ triangularLattice :=
    mem_triangularLattice_iff.mpr ⟨3, 2, by simp⟩
  exact mul_mem_triangularLattice hbeta hh

/-- Congruence characterization of $(3 + 2\omega) L$:
$p + q\omega \in (3 + 2\omega) L \iff 19 \mid (p + 8q)$. -/
theorem add_mul_sixthRoot_mem_indexNineteenSublattice_iff (p q : ℤ) :
    (p : ℂ) + (q : ℂ) * sixthRoot ∈ indexNineteenSublattice ↔ (19 : ℤ) ∣ p + 8 * q := by
  rw [mem_indexNineteenSublattice_iff]
  constructor
  · rintro ⟨h, hh, heq⟩
    obtain ⟨r, s, rfl⟩ := mem_triangularLattice_iff.mp hh
    have hprod : (3 + 2 * sixthRoot) * ((r : ℂ) + (s : ℂ) * sixthRoot) =
        ((3 * r - 2 * s : ℤ) : ℂ) + ((2 * r + 5 * s : ℤ) : ℂ) * sixthRoot := by
      have hsq : sixthRoot ^ 2 = sixthRoot - 1 := sixthRoot_sq
      push_cast
      linear_combination 2 * (s : ℂ) * hsq
    rw [hprod] at heq
    have hval : ((p : ℝ), (q : ℝ)) =
        (((3 * r - 2 * s : ℤ) : ℝ), ((2 * r + 5 * s : ℤ) : ℝ)) := by
      apply triangularCoordEquiv.injective
      simpa [triangularCoordEquiv_apply] using heq
    have hp : p = 3 * r - 2 * s := Int.cast_injective (congr_arg Prod.fst hval)
    have hq : q = 2 * r + 5 * s := Int.cast_injective (congr_arg Prod.snd hval)
    refine ⟨r + 2 * s, ?_⟩
    linarith
  · rintro ⟨k, hk⟩
    refine ⟨((5 * k - 2 * q : ℤ) : ℂ) + ((q - 2 * k : ℤ) : ℂ) * sixthRoot,
      mem_triangularLattice_iff.mpr ⟨5 * k - 2 * q, q - 2 * k, rfl⟩, ?_⟩
    calc
      (p : ℂ) + (q : ℂ) * sixthRoot
          = ((19 * k - 8 * q : ℤ) : ℂ) + (q : ℂ) * sixthRoot := by
            have hp : p = 19 * k - 8 * q := by linarith
            rw [hp]
      _ = (3 + 2 * sixthRoot) *
          (((5 * k - 2 * q : ℤ) : ℂ) + ((q - 2 * k : ℤ) : ℂ) * sixthRoot) := by
          have hsq : sixthRoot ^ 2 = sixthRoot - 1 := sixthRoot_sq
          push_cast
          linear_combination (4 * (k : ℂ) - 2 * (q : ℂ)) * hsq

private noncomputable def indexNineteenModHom : triangularLattice →+ ZMod 19 :=
  AddMonoidHom.comp
    { toFun := fun pq : ℤ × ℤ ↦ (pq.1 : ZMod 19) + 8 * (pq.2 : ZMod 19)
      map_zero' := by simp
      map_add' := fun a b ↦ by simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]; ring }
    triangularLatticeEquiv.symm.toAddMonoidHom

private lemma indexNineteenModHom_surjective : Function.Surjective indexNineteenModHom := by
  intro c
  refine ⟨triangularLatticeEquiv (c.val, 0), ?_⟩
  simp only [indexNineteenModHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_natCast,
    Int.cast_zero, mul_zero, add_zero, ZMod.natCast_zmod_val]

private lemma indexNineteenModHom_ker :
    indexNineteenModHom.ker = indexNineteenSublattice.addSubgroupOf triangularLattice := by
  ext x
  obtain ⟨⟨p, q⟩, rfl⟩ := triangularLatticeEquiv.surjective x
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
  simp only [indexNineteenModHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, triangularLatticeEquiv_apply]
  have hcast : (p : ZMod 19) + 8 * (q : ZMod 19) = ((p + 8 * q : ℤ) : ZMod 19) := by
    push_cast; ring
  rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat,
    add_mul_sixthRoot_mem_indexNineteenSublattice_iff]

/-- The sublattice $(3 + 2\omega) L$ has index $19$ in $L$. -/
theorem relIndex_indexNineteenSublattice :
    indexNineteenSublattice.relIndex triangularLattice = 19 := by
  have heq : (triangularLattice ⧸ indexNineteenSublattice.addSubgroupOf triangularLattice) ≃+
      ZMod 19 :=
    (QuotientAddGroup.quotientAddEquivOfEq indexNineteenModHom_ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective indexNineteenModHom
        indexNineteenModHom_surjective)
  change (indexNineteenSublattice.addSubgroupOf triangularLattice).index = 19
  rw [AddSubgroup.index, Nat.card_congr heq.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

/-- Instantiation on the index-$19$ sublattice $(3 + 2\omega) L$: there exists a nonzero
$m \in (3 + 2\omega) L$ with $d(m, 4 H_0) \le 4 / \sqrt{3}$. -/
theorem exists_mem_ne_zero_infDist_four_voronoi_le_indexNineteenSublattice :
    ∃ m ∈ indexNineteenSublattice, m ≠ 0 ∧
      Metric.infDist m ((4 : ℝ) • triangularVoronoiCell) ≤ 4 / Real.sqrt 3 :=
  exists_mem_ne_zero_infDist_four_voronoi_le indexNineteenSublattice_le
    (by rw [relIndex_indexNineteenSublattice]; decide)
    (by rw [relIndex_indexNineteenSublattice]; decide)

/-- Negative benchmark check: the index-$19$ sublattice $(3 + 2\omega) L$ is not separating. -/
theorem not_isSeparatingSublattice_indexNineteenSublattice :
    ¬ IsSeparatingSublattice indexNineteenSublattice := by
  intro hsep
  have hge := twentyOne_le_relIndex_of_isSeparatingSublattice hsep
  rw [relIndex_indexNineteenSublattice] at hge
  omega

end Papers.arxiv_2609_00583
