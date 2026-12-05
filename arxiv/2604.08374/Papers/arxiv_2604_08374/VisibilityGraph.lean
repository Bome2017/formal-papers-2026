module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Hodge, Melissa Barrientos Trinanes,
   "City-Scale Visibility Graph Analysis via GPU-Accelerated HyperBall", arXiv:2604.08374,
   https://arxiv.org/abs/2604.08374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric Visibility Graphs and Edge-Density Scaling

This module formalizes the geometric visibility graph construction on a regular 2D spatial grid
with building obstacles and bounded or unlimited visibility radius, together with the degree
and edge-count scaling bounds from Sections 2.1, 2.2, 3.1, and 4.3 of Hodge and Barrientos
Trinanes, *City-Scale Visibility Graph Analysis via GPU-Accelerated HyperBall*
(`arXiv:2604.08374`, `main.tex:138-141, 164-172, 245-263, 680-692`).

## Main definitions

- `Papers.arxiv_2604_08374.gridPoint`: embeds a 2D integer grid coordinate `(i, j) : ℤ × ℤ` at
  grid spacing `s : ℝ` into `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2604_08374.visibilityGraph`: Euclidean visibility graph on
  `EuclideanSpace ℝ (Fin 2)` with obstacle set `O` and visibility radius `r`.
- `Papers.arxiv_2604_08374.unlimitedVisibilityGraph`: Euclidean visibility graph with unlimited
  visibility radius.
- `Papers.arxiv_2604_08374.gridVisibilityGraph`: induced finite visibility graph on a finite set
  of open-space grid cells `V : Finset (ℤ × ℤ)`.
- `Papers.arxiv_2604_08374.gridUnlimitedVisibilityGraph`: induced finite visibility graph with
  unlimited visibility radius.

## Main results

- `Papers.arxiv_2604_08374.visibilityGraph_mono_radius` and
  `Papers.arxiv_2604_08374.visibilityGraph_anti_obstacles`: monotonicity in visibility radius
  and antitonicity in obstacles.
- `Papers.arxiv_2604_08374.degree_gridVisibilityGraph_le`: every node in a bounded-radius grid
  visibility graph has degree at most `(2 * ⌊r / s⌋₊ + 1) ^ 2 - 1 = O((r / s) ^ 2)`.
- `Papers.arxiv_2604_08374.two_mul_card_edgeFinset_gridVisibilityGraph_le`: under bounded
  visibility radius `r` and spacing `s > 0`, `2 * |E| ≤ |V| * ((2 * ⌊r / s⌋₊ + 1) ^ 2 - 1)`,
  establishing linear edge growth `|E| = O(|V|)`.
- `Papers.arxiv_2604_08374.gridUnlimitedVisibilityGraph_empty_obstacles` and
  `Papers.arxiv_2604_08374.two_mul_card_edgeFinset_gridUnlimitedVisibilityGraph_empty`: in an
  obstacle-free domain with unlimited visibility radius, the graph is complete with quadratic edge
  count `2 * |E| = |V| * (|V| - 1)`.
-/

public section

namespace Papers.arxiv_2604_08374

/-- Embeds a 2D integer grid cell `g : ℤ × ℤ` at uniform grid spacing `s : ℝ` into the
Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def gridPoint (s : ℝ) (g : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm fun i ↦
    if i = 0 then s * (g.1 : ℝ) else s * (g.2 : ℝ)

/-- First coordinate of `gridPoint s g`. -/
@[simp] theorem gridPoint_apply_zero (s : ℝ) (g : ℤ × ℤ) :
    gridPoint s g 0 = s * (g.1 : ℝ) := by
  rfl

/-- Second coordinate of `gridPoint s g`. -/
@[simp] theorem gridPoint_apply_one (s : ℝ) (g : ℤ × ℤ) :
    gridPoint s g 1 = s * (g.2 : ℝ) := by
  rfl

/-- When the grid spacing `s` is nonzero, `gridPoint s` is injective. -/
theorem gridPoint_injective {s : ℝ} (hs : s ≠ 0) : Function.Injective (gridPoint s) := by
  intro u v huv
  have h0 : s * (u.1 : ℝ) = s * (v.1 : ℝ) := by
    simpa only [gridPoint_apply_zero] using congrFun (congrArg WithLp.ofLp huv) 0
  have h1 : s * (u.2 : ℝ) = s * (v.2 : ℝ) := by
    simpa only [gridPoint_apply_one] using congrFun (congrArg WithLp.ofLp huv) 1
  have hu1 : u.1 = v.1 := Int.cast_injective (mul_left_cancel₀ hs h0)
  have hu2 : u.2 = v.2 := Int.cast_injective (mul_left_cancel₀ hs h1)
  exact Prod.ext hu1 hu2

/-- Coordinate-wise distance bound between two grid points. -/
theorem abs_sub_fst_le_dist_gridPoint {s : ℝ} (hs : 0 < s) (u v : ℤ × ℤ) :
    s * |(u.1 - v.1 : ℤ)| ≤ dist (gridPoint s u) (gridPoint s v) := by
  have hle : ‖(gridPoint s u - gridPoint s v) 0‖ ≤ ‖gridPoint s u - gridPoint s v‖ :=
    PiLp.norm_apply_le (gridPoint s u - gridPoint s v) 0
  rw [← dist_eq_norm] at hle
  have hcoord : (gridPoint s u - gridPoint s v) 0 = s * ((u.1 - v.1 : ℤ) : ℝ) := by
    simp only [PiLp.sub_apply, gridPoint_apply_zero, Int.cast_sub]
    ring
  rw [hcoord, Real.norm_eq_abs, abs_mul, abs_of_pos hs] at hle
  simpa only [Int.cast_abs] using hle

/-- Second-coordinate distance bound between two grid points. -/
theorem abs_sub_snd_le_dist_gridPoint {s : ℝ} (hs : 0 < s) (u v : ℤ × ℤ) :
    s * |(u.2 - v.2 : ℤ)| ≤ dist (gridPoint s u) (gridPoint s v) := by
  have hle : ‖(gridPoint s u - gridPoint s v) 1‖ ≤ ‖gridPoint s u - gridPoint s v‖ :=
    PiLp.norm_apply_le (gridPoint s u - gridPoint s v) 1
  rw [← dist_eq_norm] at hle
  have hcoord : (gridPoint s u - gridPoint s v) 1 = s * ((u.2 - v.2 : ℤ) : ℝ) := by
    simp only [PiLp.sub_apply, gridPoint_apply_one, Int.cast_sub]
    ring
  rw [hcoord, Real.norm_eq_abs, abs_mul, abs_of_pos hs] at hle
  simpa only [Int.cast_abs] using hle

/-- Euclidean visibility graph on `EuclideanSpace ℝ (Fin 2)` with obstacle set `O` and visibility
radius `r`: two distinct points are adjacent iff they lie within Euclidean distance `r` and their
connecting line segment `segment ℝ p q` is disjoint from `O` (`main.tex:138-141`). -/
def visibilityGraph (O : Set (EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    SimpleGraph (EuclideanSpace ℝ (Fin 2)) where
  Adj p q := p ≠ q ∧ dist p q ≤ r ∧ Disjoint (segment ℝ p q) O
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [dist_comm]; exact h.2.1,
    by rw [segment_symm]; exact h.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `visibilityGraph`. -/
theorem visibilityGraph_adj {O : Set (EuclideanSpace ℝ (Fin 2))} {r : ℝ}
    {p q : EuclideanSpace ℝ (Fin 2)} :
    (visibilityGraph O r).Adj p q ↔ p ≠ q ∧ dist p q ≤ r ∧ Disjoint (segment ℝ p q) O := by
  rfl

/-- Euclidean visibility graph with unlimited visibility radius (`main.tex:561, 680-686`). -/
def unlimitedVisibilityGraph (O : Set (EuclideanSpace ℝ (Fin 2))) :
    SimpleGraph (EuclideanSpace ℝ (Fin 2)) where
  Adj p q := p ≠ q ∧ Disjoint (segment ℝ p q) O
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [segment_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `unlimitedVisibilityGraph`. -/
theorem unlimitedVisibilityGraph_adj {O : Set (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} :
    (unlimitedVisibilityGraph O).Adj p q ↔ p ≠ q ∧ Disjoint (segment ℝ p q) O := by
  rfl

/-- Increasing the visibility radius can only add edges. -/
theorem visibilityGraph_mono_radius {O : Set (EuclideanSpace ℝ (Fin 2))} {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) : visibilityGraph O r₁ ≤ visibilityGraph O r₂ := by
  intro _ _ h
  exact ⟨h.1, h.2.1.trans hr, h.2.2⟩

/-- Enlarging the obstacle set can only remove visibility edges. -/
theorem visibilityGraph_anti_obstacles {O₁ O₂ : Set (EuclideanSpace ℝ (Fin 2))} {r : ℝ}
    (hO : O₁ ⊆ O₂) : visibilityGraph O₂ r ≤ visibilityGraph O₁ r := by
  intro _ _ h
  exact ⟨h.1, h.2.1, h.2.2.mono_right hO⟩

/-- Every bounded-radius visibility graph is a subgraph of the unlimited-radius visibility graph. -/
theorem visibilityGraph_le_unlimited (O : Set (EuclideanSpace ℝ (Fin 2))) (r : ℝ) :
    visibilityGraph O r ≤ unlimitedVisibilityGraph O := by
  intro _ _ h
  exact ⟨h.1, h.2.2⟩

/-- Finite visibility graph on a finite set `V : Finset (ℤ × ℤ)` of open-space grid cells at
spacing `s`, obstacle set `O`, and visibility radius `r` (`main.tex:138-141, 248-250`). -/
noncomputable def gridVisibilityGraph (O : Set (EuclideanSpace ℝ (Fin 2))) (s r : ℝ)
    (V : Finset (ℤ × ℤ)) : SimpleGraph V :=
  (visibilityGraph O r).comap fun v : V ↦ gridPoint s v.1

/-- Finite visibility graph on `V` with unlimited visibility radius (`main.tex:561, 680-686`). -/
noncomputable def gridUnlimitedVisibilityGraph (O : Set (EuclideanSpace ℝ (Fin 2))) (s : ℝ)
    (V : Finset (ℤ × ℤ)) : SimpleGraph V :=
  (unlimitedVisibilityGraph O).comap fun v : V ↦ gridPoint s v.1

/-- Adjacency characterization for `gridVisibilityGraph`. -/
theorem gridVisibilityGraph_adj {O : Set (EuclideanSpace ℝ (Fin 2))} {s r : ℝ}
    {V : Finset (ℤ × ℤ)} {u v : V} :
    (gridVisibilityGraph O s r V).Adj u v ↔
      gridPoint s u.1 ≠ gridPoint s v.1 ∧
        dist (gridPoint s u.1) (gridPoint s v.1) ≤ r ∧
        Disjoint (segment ℝ (gridPoint s u.1) (gridPoint s v.1)) O := by
  rfl

/-- Adjacency characterization for `gridUnlimitedVisibilityGraph`. -/
theorem gridUnlimitedVisibilityGraph_adj {O : Set (EuclideanSpace ℝ (Fin 2))} {s : ℝ}
    {V : Finset (ℤ × ℤ)} {u v : V} :
    (gridUnlimitedVisibilityGraph O s V).Adj u v ↔
      gridPoint s u.1 ≠ gridPoint s v.1 ∧
        Disjoint (segment ℝ (gridPoint s u.1) (gridPoint s v.1)) O := by
  rfl

/-- Monotonicity of `gridVisibilityGraph` in visibility radius. -/
theorem gridVisibilityGraph_mono_radius {O : Set (EuclideanSpace ℝ (Fin 2))} {s r₁ r₂ : ℝ}
    (V : Finset (ℤ × ℤ)) (hr : r₁ ≤ r₂) :
    gridVisibilityGraph O s r₁ V ≤ gridVisibilityGraph O s r₂ V := by
  intro _ _ h
  exact visibilityGraph_mono_radius hr h

/-- Antitonicity of `gridVisibilityGraph` in the obstacle set. -/
theorem gridVisibilityGraph_anti_obstacles {O₁ O₂ : Set (EuclideanSpace ℝ (Fin 2))} {s r : ℝ}
    (V : Finset (ℤ × ℤ)) (hO : O₁ ⊆ O₂) :
    gridVisibilityGraph O₂ s r V ≤ gridVisibilityGraph O₁ s r V := by
  intro _ _ h
  exact visibilityGraph_anti_obstacles hO h

/-- Every bounded-radius grid visibility graph is a subgraph of the unlimited-radius one. -/
theorem gridVisibilityGraph_le_unlimited (O : Set (EuclideanSpace ℝ (Fin 2))) (s r : ℝ)
    (V : Finset (ℤ × ℤ)) :
    gridVisibilityGraph O s r V ≤ gridUnlimitedVisibilityGraph O s V := by
  intro _ _ h
  exact visibilityGraph_le_unlimited O r h

private lemma card_int_Icc_symm (c : ℤ) (K : ℕ) :
    (Finset.Icc (c - (K : ℤ)) (c + (K : ℤ))).card = 2 * K + 1 := by
  rw [Int.card_Icc]
  omega

private lemma mem_int_Icc_of_mul_abs_le {s r : ℝ} (hs : 0 < s) {a b : ℤ}
    (h : s * |(a - b : ℤ)| ≤ r) :
    a ∈ Finset.Icc (b - (⌊r / s⌋₊ : ℤ)) (b + (⌊r / s⌋₊ : ℤ)) := by
  have habs_real : ((a - b).natAbs : ℝ) ≤ r / s := by
    rw [le_div_iff₀ hs]
    have h1 : ((a - b).natAbs : ℝ) = ((|a - b| : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs]
    rw [h1, mul_comm]
    exact h
  have hnat : (a - b).natAbs ≤ ⌊r / s⌋₊ := Nat.le_floor habs_real
  have hint : |(a - b : ℤ)| ≤ (⌊r / s⌋₊ : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hnat
  rw [Finset.mem_Icc]
  have hbounds := abs_le.mp hint
  omega

/-- Bounded-radius degree bound (`main.tex:164-172, 689-692`): on a regular 2D grid with spacing
`s > 0` and bounded visibility radius `r`, every vertex of `gridVisibilityGraph O s r V` has
degree at most `(2 * ⌊r / s⌋₊ + 1) ^ 2 - 1`. -/
theorem degree_gridVisibilityGraph_le (O : Set (EuclideanSpace ℝ (Fin 2))) {s r : ℝ}
    (hs : 0 < s) (V : Finset (ℤ × ℤ)) [DecidableRel (gridVisibilityGraph O s r V).Adj]
    (v : V) :
    (gridVisibilityGraph O s r V).degree v ≤ (2 * ⌊r / s⌋₊ + 1) ^ 2 - 1 := by
  classical
  set K : ℕ := ⌊r / s⌋₊
  set box : Finset (ℤ × ℤ) :=
    Finset.Icc (v.1.1 - (K : ℤ)) (v.1.1 + (K : ℤ)) ×ˢ
      Finset.Icc (v.1.2 - (K : ℤ)) (v.1.2 + (K : ℤ))
  have hv_mem : v.1 ∈ box := by
    simp only [box, Finset.mem_product, Finset.mem_Icc]
    omega
  have hsub : ((gridVisibilityGraph O s r V).neighborFinset v).image Subtype.val ⊆
      box.erase v.1 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    have hadj : (gridVisibilityGraph O s r V).Adj v u :=
      (SimpleGraph.mem_neighborFinset _ _ _).mp hu
    have hne : u.1 ≠ v.1 := fun heq ↦ hadj.1 (congrArg (gridPoint s) heq.symm)
    have hdist : dist (gridPoint s u.1) (gridPoint s v.1) ≤ r := by
      rw [dist_comm]
      exact hadj.2.1
    rw [Finset.mem_erase]
    refine ⟨hne, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · exact mem_int_Icc_of_mul_abs_le hs ((abs_sub_fst_le_dist_gridPoint hs u.1 v.1).trans hdist)
    · exact mem_int_Icc_of_mul_abs_le hs ((abs_sub_snd_le_dist_gridPoint hs u.1 v.1).trans hdist)
  have hcard_img : (((gridVisibilityGraph O s r V).neighborFinset v).image Subtype.val).card =
      (gridVisibilityGraph O s r V).degree v := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective,
      SimpleGraph.card_neighborFinset_eq_degree]
  have hcard_box : (box.erase v.1).card = (2 * K + 1) ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem hv_mem, Finset.card_product,
      card_int_Icc_symm v.1.1 K, card_int_Icc_symm v.1.2 K, sq]
  calc
    (gridVisibilityGraph O s r V).degree v
        = (((gridVisibilityGraph O s r V).neighborFinset v).image Subtype.val).card :=
      hcard_img.symm
    _ ≤ (box.erase v.1).card := Finset.card_le_card hsub
    _ = (2 * K + 1) ^ 2 - 1 := hcard_box

/-- Linear edge-count scaling under bounded visibility radius (`main.tex:689-692`): for fixed
visibility radius `r` and grid spacing `s > 0`, the edge count satisfies
`2 * |E| ≤ |V| * ((2 * ⌊r / s⌋₊ + 1) ^ 2 - 1)`, growing linearly in `|V|`. -/
theorem two_mul_card_edgeFinset_gridVisibilityGraph_le (O : Set (EuclideanSpace ℝ (Fin 2)))
    {s r : ℝ} (hs : 0 < s) (V : Finset (ℤ × ℤ))
    [DecidableRel (gridVisibilityGraph O s r V).Adj] :
    2 * (gridVisibilityGraph O s r V).edgeFinset.card ≤
      V.card * ((2 * ⌊r / s⌋₊ + 1) ^ 2 - 1) := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  calc
    ∑ v : V, (gridVisibilityGraph O s r V).degree v
        ≤ ∑ _v : V, ((2 * ⌊r / s⌋₊ + 1) ^ 2 - 1) :=
      Finset.sum_le_sum fun v _ ↦ degree_gridVisibilityGraph_le O hs V v
    _ = Fintype.card V * ((2 * ⌊r / s⌋₊ + 1) ^ 2 - 1) := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = V.card * ((2 * ⌊r / s⌋₊ + 1) ^ 2 - 1) := by rw [Fintype.card_coe]

/-- Quadratic upper bound on the edge count of any finite simple graph (`main.tex:680-688`). -/
theorem two_mul_card_edgeFinset_le_mul_pred {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  calc
    ∑ v : V, G.degree v ≤ ∑ _v : V, (Fintype.card V - 1) :=
      Finset.sum_le_sum fun v _ ↦ Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
    _ = Fintype.card V * (Fintype.card V - 1) := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- In an obstacle-free space (`O = ∅`) with nonzero grid spacing `s`, the unlimited-radius grid
visibility graph is the complete graph `⊤`. -/
theorem gridUnlimitedVisibilityGraph_empty_obstacles {s : ℝ} (hs : s ≠ 0) (V : Finset (ℤ × ℤ)) :
    gridUnlimitedVisibilityGraph ∅ s V = ⊤ := by
  ext u v
  simp only [gridUnlimitedVisibilityGraph_adj, SimpleGraph.top_adj, Set.disjoint_empty, and_true]
  exact ⟨fun h heq ↦ h (congrArg (fun x : V ↦ gridPoint s x.1) heq),
    fun h heq ↦ h (Subtype.ext (gridPoint_injective hs heq))⟩

/-- Exact quadratic edge growth (`2 * |E| = |V| * (|V| - 1)`) in an obstacle-free domain under
unlimited visibility (`main.tex:680-686`). -/
theorem two_mul_card_edgeFinset_gridUnlimitedVisibilityGraph_empty {s : ℝ} (hs : s ≠ 0)
    (V : Finset (ℤ × ℤ)) [DecidableRel (gridUnlimitedVisibilityGraph ∅ s V).Adj] :
    2 * (gridUnlimitedVisibilityGraph ∅ s V).edgeFinset.card = V.card * (V.card - 1) := by
  classical
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  have htop : gridUnlimitedVisibilityGraph ∅ s V = ⊤ :=
    gridUnlimitedVisibilityGraph_empty_obstacles hs V
  have hdeg : ∀ v : V, (gridUnlimitedVisibilityGraph ∅ s V).degree v = V.card - 1 := by
    intro v
    have heq : (gridUnlimitedVisibilityGraph ∅ s V).neighborFinset v =
        (Finset.univ : Finset V).erase v := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, htop, SimpleGraph.top_adj, Finset.mem_erase,
        Finset.mem_univ, and_true, ne_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, heq,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_coe]
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]

end Papers.arxiv_2604_08374
