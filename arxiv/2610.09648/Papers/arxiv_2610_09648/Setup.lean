module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yaojun Chen, Yaokun Feng, Hui
   Lei, Jifu Lin, Zijian Ren, Xiaolin Wang, Ruilin Zheng, "An asymptotically tight bound on
   oriented diameter", arXiv:2610.09648, https://arxiv.org/abs/2610.09648v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import PaperLib.Algebra.Order.FloorDiv
public import PaperLib.Combinatorics.Digraph.OrientationMetric
public import PaperLib.Combinatorics.Graph.Metric
public import PaperLib.Combinatorics.SimpleGraph.Multigraph.Metric

/-!
# Shared Parameters, Partition Algebra, and Geodesic Trees (`arXiv:2610.09648`)

This module collects the shared combinatorial parameters, vertex partition `X` / `Y`, potential
function `φ`, distance estimates along shortest paths, and geodesic parent-tree constructors used
across Sections 2–5 of Ai–Chen–Feng–Lei–Lin–Ren–Wang–Zheng,
*"An asymptotically tight bound on oriented diameter"* (`arXiv:2610.09648`).

## Main declarations

* `Papers.arxiv_2610_09648.radNat`, `halfDiam`, `diamParity`, `excessRad`, `quadBound`,
  `critIdx`, `partThreshold`, `partX`, `partY`, `potential`: Section 2 parameters and partition.
* `Papers.arxiv_2610_09648.quadBound_eq`, `quadBound_eq_ceil`: quadratic bound identities.
* `Papers.arxiv_2610_09648.radNat_eq`, `excessRad_le_halfDiam`, `critIdx_lt_radNat`,
  `halfDiam_add_one_le_dist_of_mem_partX`, `critIdx_add_one_le_dist_of_mem_partY`,
  `getVert_mem_partX_iff`, `getVert_mem_partY_iff`: partition and geodesic coordinate bounds.
* `Papers.arxiv_2610_09648.geodesicParent`: shortest-path parent map respecting prescribed
  geodesic predecessors.

## Source correspondence

* `new.tex`, Section 2 (`\label{sec:central-core}`, lines 70–76 and
  line 88) and Section 4 (line 350, `L = ⌈d^2/2⌉`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_09648

section Parameters

/-- Finite radius of a simple graph projected to `ℕ`. -/
@[expose] noncomputable def radNat {V : Type*} (G : SimpleGraph V) : ℕ :=
  G.radius.toNat

/-- Definitional unfolding of `radNat`. -/
lemma radNat_def {V : Type*} (G : SimpleGraph V) : radNat G = G.radius.toNat := rfl

/-- Half-diameter `r = ⌊d / 2⌋`. -/
@[expose] def halfDiam (d : ℕ) : ℕ := d / 2

/-- Diameter parity `ε = d % 2 ∈ {0, 1}`. -/
@[expose] def diamParity (d : ℕ) : ℕ := d % 2

/-- Radius excess `t = ρ - (r + ε)`. -/
@[expose] def excessRad (d ρ : ℕ) : ℕ := ρ - (halfDiam d + diamParity d)

/-- Quadratic bound `L = ⌈d^2 / 2⌉ = (d^2 + 1) / 2`. -/
@[expose] def quadBound (d : ℕ) : ℕ := (d ^ 2 + 1) / 2

/-- Critical index `c = t - 1 + ε` on the `p`–`q` geodesic. -/
@[expose] def critIdx (d ρ : ℕ) : ℕ := excessRad d ρ + diamParity d - 1

/-- Integer partition threshold `θ = t - r - 2 + 2ε`. -/
@[expose] def partThreshold (d ρ : ℕ) : ℤ :=
  (excessRad d ρ : ℤ) - (halfDiam d : ℤ) - 2 + 2 * (diamParity d : ℤ)

/-- First part `X = {v | a(v) - b(v) ≤ θ}` with respect to `p` and `q`. -/
def partX {V : Type*} (G : SimpleGraph V) (p q : V) : Set V :=
  {v | (G.dist p v : ℤ) - (G.dist q v : ℤ) ≤ partThreshold G.diam (radNat G)}

/-- Second part `Y = V \ X` with respect to `p` and `q`. -/
def partY {V : Type*} (G : SimpleGraph V) (p q : V) : Set V :=
  (partX G p q)ᶜ

/-- Potential function `φ(v) = a(v)` on `X` and `d + ρ - b(v)` on `Y`. -/
noncomputable def potential {V : Type*} (G : SimpleGraph V) (p q : V) (v : V) : ℤ := by
  classical
  exact if v ∈ partX G p q then (G.dist p v : ℤ)
    else (G.diam : ℤ) + (radNat G : ℤ) - (G.dist q v : ℤ)

lemma halfDiam_def (d : ℕ) : halfDiam d = d / 2 := rfl
lemma diamParity_def (d : ℕ) : diamParity d = d % 2 := rfl
lemma excessRad_def (d ρ : ℕ) : excessRad d ρ = ρ - (halfDiam d + diamParity d) := rfl
lemma quadBound_def (d : ℕ) : quadBound d = (d ^ 2 + 1) / 2 := rfl
lemma critIdx_def (d ρ : ℕ) : critIdx d ρ = excessRad d ρ + diamParity d - 1 := rfl

lemma partThreshold_def (d ρ : ℕ) :
    partThreshold d ρ = (excessRad d ρ : ℤ) - (halfDiam d : ℤ) - 2 + 2 * (diamParity d : ℤ) := rfl

@[simp, grind =]
lemma mem_partX_iff {V : Type*} {G : SimpleGraph V} {p q v : V} :
    v ∈ partX G p q ↔ (G.dist p v : ℤ) - (G.dist q v : ℤ) ≤ partThreshold G.diam (radNat G) :=
  Iff.rfl

@[simp, grind =]
lemma mem_partY_iff {V : Type*} {G : SimpleGraph V} {p q v : V} :
    v ∈ partY G p q ↔
      partThreshold G.diam (radNat G) + 1 ≤ (G.dist p v : ℤ) - (G.dist q v : ℤ) := by
  simp only [partY, Set.mem_compl_iff, mem_partX_iff, not_le]
  omega

lemma notMem_partX_iff {V : Type*} {G : SimpleGraph V} {p q v : V} :
    v ∉ partX G p q ↔ v ∈ partY G p q :=
  Iff.rfl

@[simp]
lemma potential_of_mem_partX {V : Type*} {G : SimpleGraph V} {p q v : V} (hv : v ∈ partX G p q) :
    potential G p q v = (G.dist p v : ℤ) := by
  classical
  simp [potential, hv]

@[simp]
lemma potential_of_mem_partY {V : Type*} {G : SimpleGraph V} {p q v : V} (hv : v ∈ partY G p q) :
    potential G p q v = (G.diam : ℤ) + (radNat G : ℤ) - (G.dist q v : ℤ) := by
  classical
  have hnx : v ∉ partX G p q := hv
  simp [potential, hnx]

/-- Parity decomposition `d = 2 * halfDiam d + diamParity d`. -/
lemma eq_two_mul_halfDiam_add_diamParity (d : ℕ) :
    d = 2 * halfDiam d + diamParity d := by
  simp only [halfDiam_def, diamParity_def]
  omega

/-- Parity `diamParity d` is `0` or `1`. -/
lemma diamParity_eq_zero_or_one (d : ℕ) : diamParity d = 0 ∨ diamParity d = 1 := by
  simp only [diamParity_def]
  omega

/-- Explicit formula `L = 2r(r + ε) + ε`. -/
lemma quadBound_eq (d : ℕ) :
    quadBound d = 2 * halfDiam d * (halfDiam d + diamParity d) + diamParity d := by
  simp only [quadBound_def, halfDiam_def, diamParity_def]
  rcases Nat.even_or_odd' d with ⟨r, rfl | rfl⟩
  · have h1 : (2 * r) ^ 2 + 1 = 1 + 2 * (2 * r * r) := by ring
    have hd2 : (2 * r) / 2 = r := by omega
    have hm2 : (2 * r) % 2 = 0 := by omega
    rw [h1, Nat.add_mul_div_left _ _ zero_lt_two, hd2, hm2]
    norm_num
  · have h1 : (2 * r + 1) ^ 2 + 1 = 2 * (2 * r * (r + 1) + 1) := by ring
    have hd2 : (2 * r + 1) / 2 = r := by omega
    have hm2 : (2 * r + 1) % 2 = 1 := by omega
    rw [h1, Nat.mul_div_right _ zero_lt_two, hd2, hm2]

/-- Equivalence of `quadBound d` with the real ceiling `⌈(d : ℝ)^2 / 2⌉₊`. -/
lemma quadBound_eq_ceil (d : ℕ) : quadBound d = ⌈(d : ℝ) ^ 2 / 2⌉₊ := by
  have hcast : ((d ^ 2 : ℕ) : ℝ) = (d : ℝ) ^ 2 := by push_cast; ring
  have htwo : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  rw [← hcast, ← htwo, Nat.ceil_div_eq_add_sub_one_div (K := ℝ) (d ^ 2) 2]
  simp [quadBound_def]

end Parameters

section MetricPartition

variable {V : Type*} {G : SimpleGraph V}

/-- In a finite connected graph, `(radNat G : ℕ∞) = G.radius`. -/
lemma natCast_radNat_eq_radius [Finite V] (hG : G.Connected) : (radNat G : ℕ∞) = G.radius := by
  have : Nonempty V := hG.nonempty
  exact ENat.natCast_toNat (SimpleGraph.radius_ne_top_iff.mpr hG)

/-- In a finite connected graph, `G.diam ≤ 2 * radNat G`. -/
lemma diam_le_two_mul_radNat [Finite V] (hG : G.Connected) : G.diam ≤ 2 * radNat G := by
  have : Nonempty V := hG.nonempty
  have hdiam : (G.diam : ℕ∞) = G.ediam :=
    SimpleGraph.natCast_diam_eq_ediam_iff.mpr (SimpleGraph.connected_iff_ediam_ne_top.mp hG)
  have hrad : (radNat G : ℕ∞) = G.radius := natCast_radNat_eq_radius hG
  have hle : (G.diam : ℕ∞) ≤ ((2 * radNat G : ℕ) : ℕ∞) := by
    rw [hdiam, Nat.cast_mul, Nat.cast_ofNat, hrad]
    exact SimpleGraph.ediam_le_two_mul_radius
  exact Nat.cast_le.mp hle

/-- In a finite connected graph, `radNat G ≤ G.diam`. -/
lemma radNat_le_diam [Finite V] (hG : G.Connected) : radNat G ≤ G.diam := by
  have : Nonempty V := hG.nonempty
  have hdiam : (G.diam : ℕ∞) = G.ediam :=
    SimpleGraph.natCast_diam_eq_ediam_iff.mpr (SimpleGraph.connected_iff_ediam_ne_top.mp hG)
  have hrad : (radNat G : ℕ∞) = G.radius := natCast_radNat_eq_radius hG
  rw [← Nat.cast_le (α := ℕ∞), hrad, hdiam]
  exact SimpleGraph.radius_le_ediam

/-- In a finite connected graph, `r + ε ≤ ρ`. -/
lemma halfDiam_add_diamParity_le_radNat [Finite V] (hG : G.Connected) :
    halfDiam G.diam + diamParity G.diam ≤ radNat G := by
  have h2 := diam_le_two_mul_radNat hG
  have hdec := eq_two_mul_halfDiam_add_diamParity G.diam
  have hpar := diamParity_eq_zero_or_one G.diam
  omega

/-- Decomposition `ρ = r + t + ε` in a finite connected graph. -/
lemma radNat_eq [Finite V] (hG : G.Connected) :
    radNat G = halfDiam G.diam + excessRad G.diam (radNat G) + diamParity G.diam := by
  have hle := halfDiam_add_diamParity_le_radNat hG
  simp only [excessRad_def]
  omega

/-- Bound `t ≤ r`. -/
lemma excessRad_le_halfDiam [Finite V] (hG : G.Connected) :
    excessRad G.diam (radNat G) ≤ halfDiam G.diam := by
  have hle := radNat_le_diam hG
  have hdec := eq_two_mul_halfDiam_add_diamParity G.diam
  simp only [excessRad_def]
  omega

/-- Under the Section 2 standing condition (`1 ≤ t` if `d` is even), `1 ≤ t + ε` and `c < ρ`. -/
lemma critIdx_lt_radNat [Finite V] (hG : G.Connected)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G)) :
    critIdx G.diam (radNat G) < radNat G := by
  have hrad := radNat_eq hG
  have hpar := diamParity_eq_zero_or_one G.diam
  have hte : 1 ≤ excessRad G.diam (radNat G) + diamParity G.diam := by
    rcases hpar with h0 | h1
    · exact Nat.le_add_right_of_le (heven h0)
    · omega
  simp only [critIdx_def]
  omega

/-- Under the Section 2 standing condition, `(critIdx : ℤ) = t - 1 + ε`. -/
lemma coe_critIdx (d ρ : ℕ) (heven : diamParity d = 0 → 1 ≤ excessRad d ρ) :
    (critIdx d ρ : ℤ) = (excessRad d ρ : ℤ) - 1 + (diamParity d : ℤ) := by
  have hpar := diamParity_eq_zero_or_one d
  have hte : 1 ≤ excessRad d ρ + diamParity d := by
    rcases hpar with h0 | h1
    · exact Nat.le_add_right_of_le (heven h0)
    · omega
  simp only [critIdx_def]
  omega

/-- Every center vertex `p ∈ G.center` satisfies `G.dist p v ≤ radNat G`. -/
lemma dist_le_radNat_of_mem_center [Finite V] (hG : G.Connected) {p : V} (hp : p ∈ G.center)
    (v : V) : G.dist p v ≤ radNat G := by
  have hrad : (radNat G : ℕ∞) = G.radius := natCast_radNat_eq_radius hG
  have hecc : G.edist p v ≤ G.radius :=
    (SimpleGraph.edist_le_eccent).trans ((SimpleGraph.mem_center_iff p).mp hp).le
  rw [← hrad, ← (hG p v).coe_dist_eq_edist] at hecc
  exact Nat.cast_le.mp hecc

/-- Every center `p ∈ G.center` in a finite connected graph has a vertex `q` at distance
`radNat G`. -/
lemma exists_dist_eq_radNat_of_mem_center [Finite V] (hG : G.Connected) {p : V}
    (hp : p ∈ G.center) : ∃ q : V, G.dist p q = radNat G := by
  have : Nonempty V := hG.nonempty
  obtain ⟨q, hq⟩ := G.exists_edist_eq_eccent_of_finite p
  rw [(SimpleGraph.mem_center_iff p).mp hp, ← natCast_radNat_eq_radius hG,
    ← (hG p q).coe_dist_eq_edist] at hq
  exact ⟨q, Nat.cast_injective hq⟩

/-- Distance bound `G.dist u v ≤ G.diam` in a finite connected graph. -/
lemma dist_le_diam_of_connected [Finite V] (hG : G.Connected) (u v : V) :
    G.dist u v ≤ G.diam := by
  have : Nonempty V := hG.nonempty
  exact SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hG)

/-- If `G.dist p q = radNat G`, then `radNat G ≤ G.dist p v + G.dist q v`. -/
lemma radNat_le_dist_add_dist (hG : G.Connected) {p q : V} (hpq : G.dist p q = radNat G)
    (v : V) : radNat G ≤ G.dist p v + G.dist q v := by
  calc
    radNat G = G.dist p q := hpq.symm
    _ ≤ G.dist p v + G.dist v q := hG.dist_triangle
    _ = G.dist p v + G.dist q v := by rw [G.dist_comm (u := v) (v := q)]

/-- For `x ∈ X`, `r + 1 ≤ G.dist q x`. -/
lemma halfDiam_add_one_le_dist_of_mem_partX [Finite V] (hG : G.Connected)
    {p q : V} (hpq : G.dist p q = radNat G) {x : V} (hx : x ∈ partX G p q) :
    halfDiam G.diam + 1 ≤ G.dist q x := by
  rw [mem_partX_iff, partThreshold_def] at hx
  have hsum : (radNat G : ℤ) ≤ (G.dist p x : ℤ) + (G.dist q x : ℤ) := by
    exact_mod_cast radNat_le_dist_add_dist hG hpq x
  have hrad : (radNat G : ℤ) =
      (halfDiam G.diam : ℤ) + (excessRad G.diam (radNat G) : ℤ) + (diamParity G.diam : ℤ) := by
    exact_mod_cast radNat_eq hG
  have hpar := diamParity_eq_zero_or_one G.diam
  omega

/-- For `y ∈ Y`, `c + 1 ≤ G.dist p y` (equivalently `t + ε ≤ G.dist p y`). -/
lemma critIdx_add_one_le_dist_of_mem_partY [Finite V] (hG : G.Connected)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    {p q : V} (hpq : G.dist p q = radNat G) {y : V} (hy : y ∈ partY G p q) :
    critIdx G.diam (radNat G) + 1 ≤ G.dist p y := by
  rw [mem_partY_iff, partThreshold_def] at hy
  have hsum : (radNat G : ℤ) ≤ (G.dist p y : ℤ) + (G.dist q y : ℤ) := by
    exact_mod_cast radNat_le_dist_add_dist hG hpq y
  have hrad : (radNat G : ℤ) =
      (halfDiam G.diam : ℤ) + (excessRad G.diam (radNat G) : ℤ) + (diamParity G.diam : ℤ) := by
    exact_mod_cast radNat_eq hG
  have hcrit := coe_critIdx G.diam (radNat G) heven
  have hpar := diamParity_eq_zero_or_one G.diam
  omega

/-- `p ∈ partX G p q` whenever `G.dist p q = radNat G` and the Section 2 condition holds. -/
lemma mem_partX_left [Finite V] (hG : G.Connected)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    {p q : V} (hpq : G.dist p q = radNat G) : p ∈ partX G p q := by
  rw [mem_partX_iff, G.dist_self, G.dist_comm (u := q) (v := p), hpq, partThreshold_def]
  have hrad : (radNat G : ℤ) =
      (halfDiam G.diam : ℤ) + (excessRad G.diam (radNat G) : ℤ) + (diamParity G.diam : ℤ) := by
    exact_mod_cast radNat_eq hG
  have hpar := diamParity_eq_zero_or_one G.diam
  have hte : 1 ≤ excessRad G.diam (radNat G) + diamParity G.diam := by
    rcases hpar with h0 | h1
    · exact Nat.le_add_right_of_le (heven h0)
    · omega
  omega

/-- `q ∈ partY G p q` whenever `G.dist p q = radNat G` and the Section 2 condition holds. -/
lemma mem_partY_right [Finite V] (hG : G.Connected)
    {p q : V} (hpq : G.dist p q = radNat G) : q ∈ partY G p q := by
  rw [mem_partY_iff, hpq, G.dist_self, partThreshold_def]
  have hrad : (radNat G : ℤ) =
      (halfDiam G.diam : ℤ) + (excessRad G.diam (radNat G) : ℤ) + (diamParity G.diam : ℤ) := by
    exact_mod_cast radNat_eq hG
  have hpar := diamParity_eq_zero_or_one G.diam
  omega

/-- On a geodesic walk `Q : G.Walk p q` (`Q.length = G.dist p q`), the `i`-th vertex satisfies
`G.dist p (Q.getVert i) = i` and `G.dist q (Q.getVert i) = Q.length - i`. -/
lemma dist_getVert_of_geodesic (hG : G.Connected) {p q : V} {Q : G.Walk p q}
    (hQ : Q.length = G.dist p q) {i : ℕ} (hi : i ≤ Q.length) :
    G.dist p (Q.getVert i) = i ∧ G.dist q (Q.getVert i) = Q.length - i := by
  classical
  have hpth : Q.IsPath := Q.isPath_of_length_eq_dist hQ
  have hlt : i < Q.support.length := Q.length_support ▸ Nat.lt_add_one_of_le hi
  have heq : Q.getVert i = Q.support[i] := Q.getVert_eq_support_getElem hi
  have hidx : Q.support.idxOf (Q.getVert i) = i := by
    rw [heq]
    exact hpth.support_nodup.idxOf_getElem i hlt
  have htake : (Q.takeUntil (Q.getVert i) (Q.getVert_mem_support i)).length = i := by
    rw [SimpleGraph.Walk.length_takeUntil, hidx]
  have hdrop : (Q.dropUntil (Q.getVert i) (Q.getVert_mem_support i)).length = Q.length - i := by
    rw [SimpleGraph.Walk.length_dropUntil, hidx]
  have h1 : G.dist p (Q.getVert i) ≤ i :=
    (SimpleGraph.dist_le (Q.takeUntil (Q.getVert i) (Q.getVert_mem_support i))).trans_eq htake
  have h2 : G.dist (Q.getVert i) q ≤ Q.length - i :=
    (SimpleGraph.dist_le (Q.dropUntil (Q.getVert i) (Q.getVert_mem_support i))).trans_eq hdrop
  have htri : Q.length ≤ G.dist p (Q.getVert i) + G.dist (Q.getVert i) q := by
    rw [hQ]
    exact hG.dist_triangle
  have hp : G.dist p (Q.getVert i) = i := by omega
  have hq : G.dist (Q.getVert i) q = Q.length - i := by omega
  rw [G.dist_comm (u := (Q.getVert i)) (v := q)] at hq
  exact ⟨hp, hq⟩

/-- On a shortest `p`–`q` walk `Q` (`Q.length = radNat G`), `Q.getVert i ∈ partX G p q ↔ i ≤ c`. -/
lemma getVert_mem_partX_iff [Finite V] (hG : G.Connected)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    {p q : V} (hpq : G.dist p q = radNat G) {Q : G.Walk p q} (hQ : Q.length = radNat G)
    {i : ℕ} (hi : i ≤ radNat G) :
    Q.getVert i ∈ partX G p q ↔ i ≤ critIdx G.diam (radNat G) := by
  have hlen : Q.length = G.dist p q := hQ.trans hpq.symm
  obtain ⟨ha, hb⟩ := dist_getVert_of_geodesic hG hlen (hQ ▸ hi)
  rw [hQ] at hb
  rw [mem_partX_iff, ha, hb, partThreshold_def]
  have hsub : (radNat G - i : ℤ) = (radNat G : ℤ) - (i : ℤ) := by omega
  have hrad : (radNat G : ℤ) =
      (halfDiam G.diam : ℤ) + (excessRad G.diam (radNat G) : ℤ) + (diamParity G.diam : ℤ) := by
    exact_mod_cast radNat_eq hG
  have hcrit := coe_critIdx G.diam (radNat G) heven
  have hpar := diamParity_eq_zero_or_one G.diam
  have hte : (1 : ℤ) ≤ (excessRad G.diam (radNat G) : ℤ) + (diamParity G.diam : ℤ) := by
    rcases hpar with h0 | h1
    · exact_mod_cast Nat.le_add_right_of_le (heven h0)
    · omega
  omega

/-- On a shortest `p`–`q` walk `Q` (`Q.length = radNat G`), `Q.getVert i ∈ partY G p q ↔ c + 1 ≤ i`.
-/
lemma getVert_mem_partY_iff [Finite V] (hG : G.Connected)
    (heven : diamParity G.diam = 0 → 1 ≤ excessRad G.diam (radNat G))
    {p q : V} (hpq : G.dist p q = radNat G) {Q : G.Walk p q} (hQ : Q.length = radNat G)
    {i : ℕ} (hi : i ≤ radNat G) :
    Q.getVert i ∈ partY G p q ↔ critIdx G.diam (radNat G) + 1 ≤ i := by
  rw [← notMem_partX_iff, getVert_mem_partX_iff hG heven hpq hQ hi]
  omega

end MetricPartition

section GeodesicTree

variable {V : Type*} {G : SimpleGraph V}

/-- Shortest-path parent map rooted at `root : V`, preferring any prescribed predecessor
`override v = some u` (where `G.Adj v u` and `G.dist root u + 1 = G.dist root v`). -/
noncomputable def geodesicParent (G : SimpleGraph V) (hG : G.Connected) (root : V)
    (override : V → Option V) (v : V) : V := by
  classical
  exact if v = root then root
    else match override v with
      | some u => u
      | none => (hG.exists_path_of_dist root v).choose.penultimate

lemma geodesicParent_adj_and_dist (hG : G.Connected) {root : V} {override : V → Option V}
    (hover : ∀ v u, override v = some u → G.Adj v u ∧ G.dist root u + 1 = G.dist root v)
    {v : V} (hv : v ≠ root) :
    G.Adj v (geodesicParent G hG root override v) ∧
      G.dist root (geodesicParent G hG root override v) + 1 = G.dist root v := by
  have hgeod : geodesicParent G hG root override v =
      match override v with
      | some u => u
      | none => (hG.exists_path_of_dist root v).choose.penultimate := by
    rw [geodesicParent]
    split_ifs with heq
    · exact (hv heq).elim
    · rfl
  rw [hgeod]
  cases h : override v with
  | some u => exact hover v u h
  | none =>
    dsimp only
    set p : G.Walk root v := (hG.exists_path_of_dist root v).choose
    have hp_len : p.length = G.dist root v := (hG.exists_path_of_dist root v).choose_spec.2
    have hpos : 0 < G.dist root v := hG.pos_dist_of_ne hv.symm
    have hpnil : ¬ p.Nil := by
      rw [SimpleGraph.Walk.not_nil_iff_lt_length, hp_len]
      exact hpos
    have hadj : G.Adj v p.penultimate := (p.adj_penultimate hpnil).symm
    have hpen : p.getVert (p.length - 1) = p.penultimate := by
      rw [p.getVert_eq_support_getElem (Nat.sub_le p.length 1)]
      exact p.support_getElem_length_sub_one_eq_penultimate
    have hdist := (dist_getVert_of_geodesic hG hp_len (Nat.sub_le p.length 1)).1
    rw [hpen, hp_len] at hdist
    exact ⟨hadj, by omega⟩

lemma geodesicParent_self (hG : G.Connected) (root : V) (override : V → Option V) :
    geodesicParent G hG root override root = root := by
  rw [geodesicParent]
  split_ifs with heq
  · rfl
  · exact absurd rfl heq

lemma geodesicParent_eq_of_some (hG : G.Connected) {root : V} {override : V → Option V}
    {v u : V} (hv : v ≠ root) (h : override v = some u) :
    geodesicParent G hG root override v = u := by
  rw [geodesicParent]
  split_ifs with heq
  · exact (hv heq).elim
  · rw [h]

/-- Override function preferring the preceding vertex along a geodesic walk `P : G.Walk root tip`.
-/
noncomputable def walkPredecessorOverride {root tip : V} (P : G.Walk root tip) (v : V) :
    Option V := by
  classical
  exact if v ∈ P.support ∧ v ≠ root then some (P.getVert (P.support.idxOf v - 1)) else none

lemma walkPredecessorOverride_spec (hG : G.Connected) {root tip : V} {P : G.Walk root tip}
    (hP : P.length = G.dist root tip) (v u : V)
    (h : walkPredecessorOverride P v = some u) :
    G.Adj v u ∧ G.dist root u + 1 = G.dist root v := by
  classical
  rw [walkPredecessorOverride] at h
  by_cases hmem : v ∈ P.support ∧ v ≠ root
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hmem)] at h
    injection h with heq
    subst heq
    have hpth : P.IsPath := P.isPath_of_length_eq_dist hP
    set idx := P.support.idxOf v
    have hlt : idx < P.support.length := List.idxOf_lt_length_of_mem hmem.1
    have hle : idx ≤ P.length := by
      have := P.length_support
      omega
    have hpos : 0 < idx := by
      by_contra h0
      have hiz : idx = 0 := by omega
      have hv0 : P.getVert 0 = v := hiz ▸ P.getVert_support_idxOf hmem.1
      rw [SimpleGraph.Walk.getVert_zero] at hv0
      exact hmem.2 hv0.symm
    have hadj : G.Adj (P.getVert (idx - 1)) (P.getVert idx) := by
      have hsucc : idx - 1 < P.length := by omega
      simpa [Nat.sub_add_cancel hpos] using P.adj_getVert_succ hsucc
    rw [P.getVert_support_idxOf hmem.1] at hadj
    have hd1 := (dist_getVert_of_geodesic hG hP ((Nat.sub_le idx 1).trans hle)).1
    have hd2 := (dist_getVert_of_geodesic hG hP hle).1
    rw [P.getVert_support_idxOf hmem.1] at hd2
    exact ⟨hadj.symm, by omega⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hmem)] at h
    cases h

lemma walkPredecessorOverride_getVert_succ {root tip : V} {P : G.Walk root tip}
    (hP : P.length = G.dist root tip) {i : ℕ} (hi : i < P.length) :
    P.getVert (i + 1) ≠ root ∧
      walkPredecessorOverride P (P.getVert (i + 1)) = some (P.getVert i) := by
  classical
  have hpth : P.IsPath := P.isPath_of_length_eq_dist hP
  have hlt1 : i + 1 < P.support.length := P.length_support ▸ Nat.lt_add_one_of_le hi
  have hmem : P.getVert (i + 1) ∈ P.support := P.getVert_mem_support (i + 1)
  have hget : P.getVert (i + 1) = P.support[i + 1] := P.getVert_eq_support_getElem hi
  have hidx : P.support.idxOf (P.getVert (i + 1)) = i + 1 := by
    rw [hget]
    exact hpth.support_nodup.idxOf_getElem (i + 1) hlt1
  have hne : P.getVert (i + 1) ≠ root := by
    intro h0
    have h0' : P.getVert (i + 1) = P.getVert 0 := by simpa [SimpleGraph.Walk.getVert_zero] using h0
    rw [P.getVert_eq_support_getElem hi, P.getVert_eq_support_getElem (Nat.zero_le _)] at h0'
    have := (hpth.support_nodup.getElem_inj_iff (i := i + 1) (j := 0)).mp h0'
    omega
  refine ⟨hne, ?_⟩
  rw [walkPredecessorOverride, ite_eq_left_of_eq_true _ _ (eq_true ⟨hmem, hne⟩), hidx]
  simp

/-- Distance between two vertices on a geodesic `Q : G.Walk p q` equals the index difference. -/
lemma dist_getVert_getVert_of_geodesic (hG : G.Connected) {p q : V} {Q : G.Walk p q}
    (hQ : Q.length = G.dist p q) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ Q.length) :
    G.dist (Q.getVert i) (Q.getVert j) = j - i := by
  have hle : ∀ d : ℕ, ∀ a b : ℕ, a ≤ b → b ≤ Q.length → b - a = d →
      G.dist (Q.getVert a) (Q.getVert b) ≤ d := by
    intro d
    induction d with
    | zero =>
      intro a b hab _ hdiff
      have heq : a = b := by omega
      subst heq
      simp
    | succ m ih =>
      intro a b hab hb hdiff
      have hpos : 0 < b := by omega
      have hbm : b - 1 < Q.length := by omega
      have hadj : G.Adj (Q.getVert (b - 1)) (Q.getVert b) := by
        simpa [Nat.sub_add_cancel hpos] using Q.adj_getVert_succ hbm
      have hstep := ih a (b - 1) (by omega) (by omega) (by omega)
      have htri : G.dist (Q.getVert a) (Q.getVert b) ≤
          G.dist (Q.getVert a) (Q.getVert (b - 1)) + G.dist (Q.getVert (b - 1)) (Q.getVert b) :=
        hG.dist_triangle
      have h1 : G.dist (Q.getVert (b - 1)) (Q.getVert b) ≤ 1 := by
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
      omega
  have hub := hle (j - i) i j hij hj rfl
  have hpi := (dist_getVert_of_geodesic hG hQ (hij.trans hj)).1
  have hjq := (dist_getVert_of_geodesic hG hQ hj).2
  have htri1 : Q.length ≤ G.dist p (Q.getVert i) + G.dist (Q.getVert i) q := by
    rw [hQ]
    exact hG.dist_triangle
  have htri2 : G.dist (Q.getVert i) q ≤
      G.dist (Q.getVert i) (Q.getVert j) + G.dist (Q.getVert j) q :=
    hG.dist_triangle
  rw [G.dist_comm (u := q) (v := (Q.getVert j))] at hjq
  omega

/-- Two-branch override along a geodesic `Q : G.Walk p q` rooted at `Q.getVert k`:
for `i < k`, step forward to `Q.getVert (i + 1)`; for `k < i`, step backward to
`Q.getVert (i - 1)`. -/
noncomputable def walkTwoBranchOverride {p q : V} (Q : G.Walk p q) (k : ℕ) (v : V) :
    Option V := by
  classical
  exact if v ∈ Q.support then
    let i := Q.support.idxOf v
    if i < k then some (Q.getVert (i + 1))
    else if k < i then some (Q.getVert (i - 1))
    else none
  else none

lemma walkTwoBranchOverride_spec (hG : G.Connected) {p q : V} {Q : G.Walk p q}
    (hQ : Q.length = G.dist p q) {k : ℕ} (hk : k ≤ Q.length) (v u : V)
    (h : walkTwoBranchOverride Q k v = some u) :
    G.Adj v u ∧ G.dist (Q.getVert k) u + 1 = G.dist (Q.getVert k) v := by
  classical
  rw [walkTwoBranchOverride] at h
  by_cases hmem : v ∈ Q.support
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hmem)] at h
    dsimp only at h
    set i := Q.support.idxOf v
    have hlen : i < Q.support.length := List.idxOf_lt_length_of_mem hmem
    have hle : i ≤ Q.length := by
      have := Q.length_support
      omega
    by_cases hlt : i < k
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at h
      injection h with heq
      subst heq
      have hil : i < Q.length := lt_of_lt_of_le hlt hk
      have hadj : G.Adj (Q.getVert i) (Q.getVert (i + 1)) := Q.adj_getVert_succ hil
      rw [Q.getVert_support_idxOf hmem] at hadj
      have hd1 := dist_getVert_getVert_of_geodesic hG hQ (by omega : i + 1 ≤ k) hk
      have hd2 := dist_getVert_getVert_of_geodesic hG hQ (by omega : i ≤ k) hk
      rw [Q.getVert_support_idxOf hmem] at hd2
      rw [G.dist_comm (u := (Q.getVert k)) (v := (Q.getVert (i + 1))),
        G.dist_comm (u := (Q.getVert k)) (v := v)]
      exact ⟨hadj, by omega⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)] at h
      by_cases hgt : k < i
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hgt)] at h
        injection h with heq
        subst heq
        have hipos : 0 < i := by omega
        have hpred : i - 1 < Q.length := by omega
        have hadj : G.Adj (Q.getVert (i - 1)) (Q.getVert i) := by
          simpa [Nat.sub_add_cancel hipos] using Q.adj_getVert_succ hpred
        rw [Q.getVert_support_idxOf hmem] at hadj
        have hd1 := dist_getVert_getVert_of_geodesic hG hQ (by omega : k ≤ i - 1) (by omega)
        have hd2 := dist_getVert_getVert_of_geodesic hG hQ (by omega : k ≤ i) hle
        rw [Q.getVert_support_idxOf hmem] at hd2
        exact ⟨hadj.symm, by omega⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hgt)] at h
        cases h
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hmem)] at h
    cases h

lemma walkTwoBranchOverride_getVert_lt {p q : V} {Q : G.Walk p q}
    (hQ : Q.length = G.dist p q) {k i : ℕ} (hk : k ≤ Q.length) (hi : i < k) :
    Q.getVert i ≠ Q.getVert k ∧
      walkTwoBranchOverride Q k (Q.getVert i) = some (Q.getVert (i + 1)) := by
  classical
  have hpth : Q.IsPath := Q.isPath_of_length_eq_dist hQ
  have hil : i ≤ Q.length := (Nat.le_of_lt hi).trans hk
  have hlti : i < Q.support.length := Q.length_support ▸ Nat.lt_add_one_of_le hil
  have hmem : Q.getVert i ∈ Q.support := Q.getVert_mem_support i
  have hidx : Q.support.idxOf (Q.getVert i) = i := by
    rw [Q.getVert_eq_support_getElem hil]
    exact hpth.support_nodup.idxOf_getElem i hlti
  have hne : Q.getVert i ≠ Q.getVert k := by
    intro heq
    rw [Q.getVert_eq_support_getElem hil, Q.getVert_eq_support_getElem hk] at heq
    have := (hpth.support_nodup.getElem_inj_iff (i := i) (j := k)).mp heq
    omega
  refine ⟨hne, ?_⟩
  rw [walkTwoBranchOverride, ite_eq_left_of_eq_true _ _ (eq_true hmem)]
  dsimp only
  rw [hidx, ite_eq_left_of_eq_true _ _ (eq_true hi)]

lemma walkTwoBranchOverride_getVert_gt {p q : V} {Q : G.Walk p q}
    (hQ : Q.length = G.dist p q) {k i : ℕ} (hi : k < i) (hil : i ≤ Q.length) :
    Q.getVert i ≠ Q.getVert k ∧
      walkTwoBranchOverride Q k (Q.getVert i) = some (Q.getVert (i - 1)) := by
  classical
  have hpth : Q.IsPath := Q.isPath_of_length_eq_dist hQ
  have hk : k ≤ Q.length := (Nat.le_of_lt hi).trans hil
  have hlti : i < Q.support.length := Q.length_support ▸ Nat.lt_add_one_of_le hil
  have hmem : Q.getVert i ∈ Q.support := Q.getVert_mem_support i
  have hidx : Q.support.idxOf (Q.getVert i) = i := by
    rw [Q.getVert_eq_support_getElem hil]
    exact hpth.support_nodup.idxOf_getElem i hlti
  have hne : Q.getVert i ≠ Q.getVert k := by
    intro heq
    rw [Q.getVert_eq_support_getElem hil, Q.getVert_eq_support_getElem hk] at heq
    have := (hpth.support_nodup.getElem_inj_iff (i := i) (j := k)).mp heq
    omega
  have hnotlt : ¬ (i < k) := by omega
  refine ⟨hne, ?_⟩
  rw [walkTwoBranchOverride, ite_eq_left_of_eq_true _ _ (eq_true hmem)]
  dsimp only
  rw [hidx, ite_eq_right_of_eq_false _ _ (eq_false hnotlt), ite_eq_left_of_eq_true _ _ (eq_true hi)]

end GeodesicTree

end Papers.arxiv_2610_09648
