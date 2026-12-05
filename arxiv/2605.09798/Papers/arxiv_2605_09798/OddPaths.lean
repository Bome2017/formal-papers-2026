module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yamaan Attwa, Matías Azócar Carvajal,
   Simona Boyadzhiyska, Théo Pierron, Anusch Taraz, "The density of graphs with no $\ell$-path
   connecting equal-degree vertices: a short proof", arXiv:2605.09798,
   https://arxiv.org/abs/2605.09798. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Papers.arxiv_2605_09798.Defs
public import Papers.arxiv_2605_09798.LargeVerticesPaths

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Odd-Length Equal-Degree Paths and Neighborhood-Edge Counterexample

Formalizes the odd-length path density bound $p_{2k+1}(n) \le n^2 / 4 + O(n^{3/2})$ for $k \ge 3$
(Section 2.2), including the double-counting lower bound on vertices with multiple neighbors in the
high-degree set (`cl:sizeofX`), and the 64-vertex counterexample showing that the naive neighborhood
edge condition in Case 1b fails without the top-degree threshold (`erratum2Graph`).

## Main declarations

* `Papers.arxiv_2605_09798.claim_sizeofX`: lower bound
  `(|B| - 2) * |V| ≤ 2 * (|B| - 1) * |X|` on the set `X` of vertices having at least two neighbors
  in a high-degree independent set `B`.
* `Papers.arxiv_2605_09798.card_edgeFinset_le_of_not_hasEqualDegreePath_odd`: parameterized edge
  bound for graphs avoiding equal-degree paths of length `2 * k + 1` (`k ≥ 3`).
* `Papers.arxiv_2605_09798.extremalEqualDegreePathEdges_odd_le`: explicit $O(n^{3/2})$ upper bound
  `4 * p_{2k+1}(n) ≤ n^2 + 2 * (3 * Nat.sqrt n + 3 * k + 10) * n` for `k ≥ 3`.
* `Papers.arxiv_2605_09798.erratum2Graph` and
  `Papers.arxiv_2605_09798.erratum2_counterexample`: 64-vertex counterexample showing that in
  Section 2.2 (Case 1b) for `k = 3` (`ℓ = 7, n = 64, Δ₃ = 55, D = 36`), an edge between `N(u)`
  and `N(w)` for distinct `u, w ∈ B` and vertices `0, 1` of degree `16 = n - Δ₃ + k + 4` do not
  yield a `0-1` path of length `7`.

## Source correspondence

* `cl:sizeofX`: `claim_sizeofX`
* Section 2.2 (Case 1b, `main.tex` line 264): `erratum2Graph`, `erratum2_counterexample`
* Section 2.2 (Odd-length paths): `card_edgeFinset_le_of_not_hasEqualDegreePath_odd`,
  `extremalEqualDegreePathEdges_odd_le`
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2605_09798

section OddPathDoubleCounting

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Double counting of edges between two vertex finsets `A` and `C`. -/
private lemma sum_card_neighborFinset_inter [DecidableEq V] (A C : Finset V) :
    ∑ a ∈ A, (G.neighborFinset a ∩ C).card = ∑ c ∈ C, (G.neighborFinset c ∩ A).card := by
  have h1 : ∀ a : V, (G.neighborFinset a ∩ C).card = ∑ c ∈ C, if G.Adj a c then 1 else 0 := by
    intro a
    rw [← Finset.card_filter]
    congr 1
    ext c
    simp [mem_neighborFinset, and_comm]
  have h2 : ∀ c : V, (G.neighborFinset c ∩ A).card = ∑ a ∈ A, if G.Adj c a then 1 else 0 := by
    intro c
    rw [← Finset.card_filter]
    congr 1
    ext a
    simp [mem_neighborFinset, and_comm]
  simp_rw [h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [G.adj_comm a c]

/-- If `G.neighborFinset a ⊆ C` for every `a ∈ A`, then the degree sum over `A` equals the sum
over `c ∈ C` of `|(G.neighborFinset c) ∩ A|`. -/
private lemma sum_degree_eq_sum_card_inter [DecidableEq V] (A C : Finset V)
    (hsub : ∀ a ∈ A, G.neighborFinset a ⊆ C) :
    ∑ a ∈ A, G.degree a = ∑ c ∈ C, (G.neighborFinset c ∩ A).card := by
  rw [← sum_card_neighborFinset_inter G A C]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.inter_eq_left.mpr (hsub a ha), G.card_neighborFinset_eq_degree]

/-- For an independent set `B`, every vertex outside `B` has at most `|B|` neighbors in `B`, and
if `X` collects vertices with `≥ 2` neighbors in `B` and `Y` collects vertices with `1` neighbor
in `B`, then the number of edges incident to `B` is at most `|B| * |X| + |Y|`, and `B, X, Y` are
pairwise disjoint. -/
private lemma indep_incident_bounds [DecidableEq V] (B : Finset V)
    (hB_indep : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) :
    let X := Finset.univ.filter (fun w ↦ 2 ≤ (G.neighborFinset w ∩ B).card)
    let Y := Finset.univ.filter (fun w ↦ (G.neighborFinset w ∩ B).card = 1)
    Disjoint B X ∧ Disjoint B Y ∧ Disjoint X Y ∧
      ∑ v ∈ B, G.degree v ≤ B.card * X.card + Y.card := by
  intro X Y
  have hB_zero : ∀ w ∈ B, (G.neighborFinset w ∩ B).card = 0 := by
    intro w hw
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rw [Finset.mem_inter, mem_neighborFinset] at hv
    exact hB_indep w hw v hv.2 hv.1
  have hBX : Disjoint B X := by
    rw [Finset.disjoint_left]
    intro w hwB hwX
    rw [Finset.mem_filter] at hwX
    have h0 := hB_zero w hwB
    omega
  have hBY : Disjoint B Y := by
    rw [Finset.disjoint_left]
    intro w hwB hwY
    rw [Finset.mem_filter] at hwY
    have h0 := hB_zero w hwB
    omega
  have hXY : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro w hwX hwY
    rw [Finset.mem_filter] at hwX hwY
    omega
  have hsub_B : ∀ v ∈ B, G.neighborFinset v ⊆ Finset.univ \ B := by
    intro v hv w hw
    rw [mem_neighborFinset] at hw
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwB ↦ hB_indep v hv w hwB hw⟩
  have hsum : ∑ v ∈ B, G.degree v =
      ∑ w ∈ Finset.univ \ B, (G.neighborFinset w ∩ B).card :=
    sum_degree_eq_sum_card_inter G B (Finset.univ \ B) hsub_B
  let R := (Finset.univ \ B) \ (X ∪ Y)
  have hX_sub : X ⊆ Finset.univ \ B :=
    Finset.subset_sdiff.mpr ⟨Finset.subset_univ X, hBX.symm⟩
  have hY_sub : Y ⊆ Finset.univ \ B :=
    Finset.subset_sdiff.mpr ⟨Finset.subset_univ Y, hBY.symm⟩
  have hXY_sub : X ∪ Y ⊆ Finset.univ \ B := Finset.union_subset hX_sub hY_sub
  have hsplit1 : ∑ w ∈ Finset.univ \ B, (G.neighborFinset w ∩ B).card =
      (∑ w ∈ X ∪ Y, (G.neighborFinset w ∩ B).card) +
        (∑ w ∈ R, (G.neighborFinset w ∩ B).card) := by
    rw [← Finset.sum_sdiff hXY_sub, add_comm]
  have hsplit2 : ∑ w ∈ X ∪ Y, (G.neighborFinset w ∩ B).card =
      (∑ w ∈ X, (G.neighborFinset w ∩ B).card) + (∑ w ∈ Y, (G.neighborFinset w ∩ B).card) :=
    Finset.sum_union hXY
  have hX_le : ∑ w ∈ X, (G.neighborFinset w ∩ B).card ≤ B.card * X.card := by
    calc ∑ w ∈ X, (G.neighborFinset w ∩ B).card
        ≤ ∑ _w ∈ X, B.card :=
          Finset.sum_le_sum fun w _ ↦ Finset.card_le_card Finset.inter_subset_right
      _ = B.card * X.card := by simp [mul_comm]
  have hY_eq : ∑ w ∈ Y, (G.neighborFinset w ∩ B).card = Y.card := by
    calc ∑ w ∈ Y, (G.neighborFinset w ∩ B).card
        = ∑ _w ∈ Y, 1 := Finset.sum_congr rfl fun w hw ↦ (Finset.mem_filter.mp hw).2
      _ = Y.card := by simp
  have hR_eq : ∑ w ∈ R, (G.neighborFinset w ∩ B).card = 0 := by
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    simp only [R, X, Y, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, not_or] at hw
    omega
  refine ⟨hBX, hBY, hXY, ?_⟩
  omega

private lemma claim_sizeofX_arith (b x y n D : ℕ) (hb : 3 ≤ b)
    (hbD : b * D ≤ b * x + y) (hBXY : b + x + y ≤ n) (hD : n ≤ 2 * D) :
    (b - 2) * n ≤ 2 * (b - 1) * x := by
  have hb2 : 2 ≤ b := by omega
  have hb1 : 1 ≤ b := by omega
  zify [hb2, hb1]
  nlinarith

end OddPathDoubleCounting

/-- Double-counting lower bound on the number of vertices having at least two neighbors in a
high-degree independent set `B`: `(|B| - 2) * |V| ≤ 2 * (|B| - 1) * |X|`. -/
theorem claim_sizeofX
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (hB_card : 3 ≤ B.card)
    (hB_indep : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (D : ℕ) (hB_deg : ∀ v ∈ B, D ≤ G.degree v)
    (hD : Fintype.card V ≤ 2 * D)
    (X : Finset V)
    (hX : X = Finset.univ.filter (fun w ↦ 2 ≤ (G.neighborFinset w ∩ B).card)) :
    (B.card - 2) * Fintype.card V ≤ 2 * (B.card - 1) * X.card := by
  let X' := Finset.univ.filter (fun w ↦ 2 ≤ (G.neighborFinset w ∩ B).card)
  let Y := Finset.univ.filter (fun w ↦ (G.neighborFinset w ∩ B).card = 1)
  have hXX' : X = X' := hX
  rw [hXX']
  obtain ⟨hBX, hBY, hXY, hsum_le⟩ := indep_incident_bounds G B hB_indep
  have hdeg_sum : B.card * D ≤ ∑ v ∈ B, G.degree v := by
    calc B.card * D = ∑ _v ∈ B, D := by simp [mul_comm]
      _ ≤ ∑ v ∈ B, G.degree v := Finset.sum_le_sum hB_deg
  have hbD : B.card * D ≤ B.card * X'.card + Y.card := hdeg_sum.trans hsum_le
  have hdisj_union : Disjoint (B ∪ X') Y := Finset.disjoint_union_left.mpr ⟨hBY, hXY⟩
  have hcard_union : (B ∪ X' ∪ Y).card = B.card + X'.card + Y.card := by
    rw [Finset.card_union_of_disjoint hdisj_union, Finset.card_union_of_disjoint hBX]
  have hBXY_le : B.card + X'.card + Y.card ≤ Fintype.card V := by
    rw [← hcard_union]
    exact Finset.card_le_univ _
  exact claim_sizeofX_arith B.card X'.card Y.card (Fintype.card V) D hB_card hbD hBXY_le hD

section OddPathUpperBound

private lemma inter_disjoint_of_disjoint {α : Type*} [DecidableEq α] (S A C : Finset α)
    (h : Disjoint A C) : Disjoint (S ∩ A) (S ∩ C) :=
  Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
    Finset.disjoint_left.mp h (Finset.mem_inter.mp hx1).2 (Finset.mem_inter.mp hx2).2

private lemma case2_quad_arith (m x y r n : ℕ) (hm : 4 ≤ m)
    (hn : m + x + y + r = n)
    (hX : (m - 2) * n ≤ 2 * (m - 1) * x) :
    4 * m * (m - 1) * x + 2 * (m - 1) * y ^ 2 + 4 * r * (m * x + y) ≤ m * n ^ 2 := by
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  zify [hm1, hm2] at hX hn ⊢
  set z : ℤ := (m : ℤ) + (r : ℤ)
  have hz0 : 0 ≤ z := by dsimp [z]; omega
  have hn_eq : (n : ℤ) = (x : ℤ) + (y : ℤ) + z := by dsimp [z]; omega
  have hmx : ((m : ℤ) - 2) * ((y : ℤ) + z) ≤ (m : ℤ) * (x : ℤ) := by
    rw [hn_eq] at hX
    nlinarith
  have h2mxy : 2 * ((m : ℤ) - 2) * ((y : ℤ) + z) * (y : ℤ) ≤ 2 * (m : ℤ) * (x : ℤ) * (y : ℤ) :=
    by nlinarith
  have hid : (m : ℤ) * (n : ℤ) ^ 2 -
      (4 * (m : ℤ) * ((m : ℤ) - 1) * (x : ℤ) + 2 * ((m : ℤ) - 1) * (y : ℤ) ^ 2 +
        4 * (r : ℤ) * ((m : ℤ) * (x : ℤ) + (y : ℤ))) =
      (m : ℤ) * ((x : ℤ) - z) ^ 2 + 2 * (m : ℤ) * (x : ℤ) * (y : ℤ) +
        (2 * (m : ℤ) - 4) * (y : ℤ) * z - ((m : ℤ) - 2) * (y : ℤ) ^ 2 +
        4 * (m : ℤ) * ((x : ℤ) + (y : ℤ)) := by
    have hr_eq : (r : ℤ) = z - (m : ℤ) := by dsimp [z]; omega
    rw [hn_eq, hr_eq]
    ring
  have hsq1 : 0 ≤ (m : ℤ) * ((x : ℤ) - z) ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
  have hsq2 : 0 ≤ ((m : ℤ) - 2) * (y : ℤ) ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
  have hyz0 : 0 ≤ ((m : ℤ) - 2) * (y : ℤ) * z :=
    mul_nonneg (mul_nonneg (by omega) (Int.natCast_nonneg _)) hz0
  have hxy0 : 0 ≤ (m : ℤ) * ((x : ℤ) + (y : ℤ)) :=
    mul_nonneg (by omega) (add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  linarith

/-- Case 2 degree-sum bound when `B` (`4 ≤ |B|`) is independent and no edge outside `B` connects
neighbors of distinct vertices in `B`. -/
private lemma case2_odd_edge_bound
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (hB_card : 4 ≤ B.card)
    (hB_indep : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (h_no_cross : ∀ u ∈ B, ∀ w ∈ B, u ≠ w →
      ∀ a₂ ∉ B, ∀ a₂' ∉ B, ¬ (G.Adj u a₂ ∧ G.Adj w a₂' ∧ G.Adj a₂ a₂'))
    (Δ : ℕ) (hB_deg : ∀ v ∈ B, Δ ≤ G.degree v)
    (hB_le : ∀ v ∉ B, G.degree v ≤ Δ)
    (hΔ : Fintype.card V ≤ 2 * Δ) :
    (B.card - 1) * (4 * G.edgeFinset.card) ≤
      B.card * Fintype.card V ^ 2 + 4 * (B.card - 1) * Fintype.card V := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : Finset V,
      X = Finset.univ.filter (fun w ↦ 2 ≤ (G.neighborFinset w ∩ B).card) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Finset V,
      Y = Finset.univ.filter (fun w ↦ (G.neighborFinset w ∩ B).card = 1) := ⟨_, rfl⟩
  let R := (Finset.univ \ B) \ (X ∪ Y)
  obtain ⟨hBX, hBY, hXY, hB_sum⟩ := indep_incident_bounds G B hB_indep
  rw [← hX] at hBX hXY hB_sum
  rw [← hY] at hBY hXY hB_sum
  have hX_sub : X ⊆ Finset.univ \ B :=
    Finset.subset_sdiff.mpr ⟨Finset.subset_univ X, hBX.symm⟩
  have hY_sub : Y ⊆ Finset.univ \ B :=
    Finset.subset_sdiff.mpr ⟨Finset.subset_univ Y, hBY.symm⟩
  have hXY_sub : X ∪ Y ⊆ Finset.univ \ B := Finset.union_subset hX_sub hY_sub
  have hXY_R_disj : Disjoint (X ∪ Y) R := disjoint_sdiff_self_right
  have hXR : Disjoint X R := Finset.disjoint_of_subset_left Finset.subset_union_left hXY_R_disj
  have hYR : Disjoint Y R := Finset.disjoint_of_subset_left Finset.subset_union_right hXY_R_disj
  have hBR : Disjoint B R := by
    rw [Finset.disjoint_left]
    intro v hvB hvR
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvR).1).2 hvB
  have huniv_eq : B ∪ ((X ∪ Y) ∪ R) = Finset.univ := by
    rw [Finset.union_sdiff_of_subset hXY_sub, Finset.union_sdiff_of_subset (Finset.subset_univ B)]
  have hB_XYR_disj : Disjoint B ((X ∪ Y) ∪ R) :=
    Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨hBX, hBY⟩, hBR⟩
  have hcard_univ : B.card + X.card + Y.card + R.card = Fintype.card V := by
    have h1 : (B ∪ ((X ∪ Y) ∪ R)).card = B.card + ((X ∪ Y) ∪ R).card :=
      Finset.card_union_of_disjoint hB_XYR_disj
    have h2 : ((X ∪ Y) ∪ R).card = (X ∪ Y).card + R.card :=
      Finset.card_union_of_disjoint hXY_R_disj
    have h3 : (X ∪ Y).card = X.card + Y.card := Finset.card_union_of_disjoint hXY
    rw [huniv_eq, Finset.card_univ] at h1
    omega
  have hX_ge2 : ∀ w ∈ X, 2 ≤ (G.neighborFinset w ∩ B).card := by
    intro w hw; rw [hX, Finset.mem_filter] at hw; exact hw.2
  have hY_eq1 : ∀ w ∈ Y, (G.neighborFinset w ∩ B).card = 1 := by
    intro w hw; rw [hY, Finset.mem_filter] at hw; exact hw.2
  have hno_adj_XY : ∀ w ∈ X, ∀ z ∈ X ∪ Y, ¬ G.Adj w z := by
    intro w hw z hz hadj
    have hwB : w ∉ B := (Finset.mem_sdiff.mp (hX_sub hw)).2
    have hzB : z ∉ B := (Finset.mem_sdiff.mp (hXY_sub hz)).2
    have hw_ge2 : 1 < (G.neighborFinset w ∩ B).card := by have := hX_ge2 w hw; omega
    obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp hw_ge2
    rw [Finset.mem_inter, mem_neighborFinset] at hu₁ hu₂
    have hz_pos : 0 < (G.neighborFinset z ∩ B).card := by
      rcases Finset.mem_union.mp hz with hzX | hzY
      · have := hX_ge2 z hzX; omega
      · have := hY_eq1 z hzY; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hz_pos
    rw [Finset.mem_inter, mem_neighborFinset] at hv
    by_cases huv : u₁ = v
    · exact h_no_cross u₂ hu₂.2 v hv.2 (huv ▸ hu12.symm) w hwB z hzB
        ⟨hu₂.1.symm, hv.1.symm, hadj⟩
    · exact h_no_cross u₁ hu₁.2 v hv.2 huv w hwB z hzB ⟨hu₁.1.symm, hv.1.symm, hadj⟩
  have hX_nbrs : ∀ w ∈ X, G.neighborFinset w ⊆ B ∪ R := by
    intro w hw z hz
    rw [mem_neighborFinset] at hz
    have hmem : z ∈ B ∪ ((X ∪ Y) ∪ R) := huniv_eq ▸ Finset.mem_univ z
    rcases Finset.mem_union.mp hmem with hzB | hzXYR
    · exact Finset.mem_union_left R hzB
    · rcases Finset.mem_union.mp hzXYR with hzXY | hzR
      · exact absurd hz (hno_adj_XY w hw z hzXY)
      · exact Finset.mem_union_right B hzR
  have hY_nbrs : ∀ w ∈ Y, G.neighborFinset w ⊆ B ∪ (Y ∪ R) := by
    intro w hw z hz
    rw [mem_neighborFinset] at hz
    have hmem : z ∈ B ∪ ((X ∪ Y) ∪ R) := huniv_eq ▸ Finset.mem_univ z
    rcases Finset.mem_union.mp hmem with hzB | hzXYR
    · exact Finset.mem_union_left _ hzB
    · rcases Finset.mem_union.mp hzXYR with hzXY | hzR
      · rcases Finset.mem_union.mp hzXY with hzX | hzY
        · exact absurd hz.symm (hno_adj_XY z hzX w (Finset.mem_union_right X hw))
        · exact Finset.mem_union_right _ (Finset.mem_union_left R hzY)
      · exact Finset.mem_union_right _ (Finset.mem_union_right Y hzR)
  have hX_deg : ∀ w ∈ X,
      G.degree w = (G.neighborFinset w ∩ B).card + (G.neighborFinset w ∩ R).card := by
    intro w hw
    conv_lhs =>
      rw [← G.card_neighborFinset_eq_degree w, ← Finset.inter_eq_left.mpr (hX_nbrs w hw),
        Finset.inter_union_distrib_left]
    exact Finset.card_union_of_disjoint
      (inter_disjoint_of_disjoint (G.neighborFinset w) B R hBR)
  have hY_deg : ∀ w ∈ Y,
      G.degree w = (G.neighborFinset w ∩ B).card + (G.neighborFinset w ∩ Y).card +
        (G.neighborFinset w ∩ R).card := by
    intro w hw
    conv_lhs =>
      rw [← G.card_neighborFinset_eq_degree w, ← Finset.inter_eq_left.mpr (hY_nbrs w hw),
        Finset.inter_union_distrib_left, Finset.inter_union_distrib_left]
    have hd1 : Disjoint (G.neighborFinset w ∩ B)
        (G.neighborFinset w ∩ Y ∪ G.neighborFinset w ∩ R) :=
      Finset.disjoint_union_right.mpr
        ⟨inter_disjoint_of_disjoint (G.neighborFinset w) B Y hBY,
         inter_disjoint_of_disjoint (G.neighborFinset w) B R hBR⟩
    have hd2 : Disjoint (G.neighborFinset w ∩ Y) (G.neighborFinset w ∩ R) :=
      inter_disjoint_of_disjoint (G.neighborFinset w) Y R hYR
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, add_assoc]
  have hX_sum : ∑ w ∈ X, G.degree w ≤
      B.card * X.card + ∑ w ∈ X, (G.neighborFinset w ∩ R).card := by
    calc ∑ w ∈ X, G.degree w
        = ∑ w ∈ X, ((G.neighborFinset w ∩ B).card + (G.neighborFinset w ∩ R).card) :=
          Finset.sum_congr rfl hX_deg
      _ = (∑ w ∈ X, (G.neighborFinset w ∩ B).card) +
            (∑ w ∈ X, (G.neighborFinset w ∩ R).card) := Finset.sum_add_distrib
      _ ≤ B.card * X.card + ∑ w ∈ X, (G.neighborFinset w ∩ R).card := by
          refine Nat.add_le_add_right ?_ _
          calc ∑ w ∈ X, (G.neighborFinset w ∩ B).card
              ≤ ∑ _w ∈ X, B.card :=
                Finset.sum_le_sum fun w _ ↦ Finset.card_le_card Finset.inter_subset_right
            _ = B.card * X.card := by simp [mul_comm]
  have hY_sum : ∑ w ∈ Y, G.degree w ≤
      Y.card + Y.card ^ 2 + ∑ w ∈ Y, (G.neighborFinset w ∩ R).card := by
    calc ∑ w ∈ Y, G.degree w
        = ∑ w ∈ Y, ((G.neighborFinset w ∩ B).card + (G.neighborFinset w ∩ Y).card +
            (G.neighborFinset w ∩ R).card) := Finset.sum_congr rfl hY_deg
      _ = (∑ w ∈ Y, ((G.neighborFinset w ∩ B).card + (G.neighborFinset w ∩ Y).card)) +
            (∑ w ∈ Y, (G.neighborFinset w ∩ R).card) := Finset.sum_add_distrib
      _ ≤ Y.card + Y.card ^ 2 + ∑ w ∈ Y, (G.neighborFinset w ∩ R).card := by
          refine Nat.add_le_add_right ?_ _
          rw [Finset.sum_add_distrib]
          have h1 : ∑ w ∈ Y, (G.neighborFinset w ∩ B).card = Y.card := by
            calc ∑ w ∈ Y, (G.neighborFinset w ∩ B).card
                = ∑ _w ∈ Y, 1 := Finset.sum_congr rfl hY_eq1
              _ = Y.card := by simp
          have h2 : ∑ w ∈ Y, (G.neighborFinset w ∩ Y).card ≤ Y.card ^ 2 := by
            calc ∑ w ∈ Y, (G.neighborFinset w ∩ Y).card
                ≤ ∑ _w ∈ Y, Y.card :=
                  Finset.sum_le_sum fun w _ ↦ Finset.card_le_card Finset.inter_subset_right
              _ = Y.card ^ 2 := by simp [sq]
          omega
  have hXYR_sum : (∑ w ∈ X, (G.neighborFinset w ∩ R).card) +
      (∑ w ∈ Y, (G.neighborFinset w ∩ R).card) ≤ ∑ r ∈ R, G.degree r := by
    rw [← Finset.sum_union hXY, sum_card_neighborFinset_inter G (X ∪ Y) R]
    exact Finset.sum_le_sum fun r _ ↦
      (Finset.card_le_card Finset.inter_subset_left).trans (G.card_neighborFinset_eq_degree r).le
  have hR_sum : ∑ r ∈ R, G.degree r ≤ R.card * Δ := by
    calc ∑ r ∈ R, G.degree r ≤ ∑ _r ∈ R, Δ := by
          refine Finset.sum_le_sum fun r hr ↦ hB_le r ?_
          exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hr).1).2
      _ = R.card * Δ := by simp
  have hdeg_total : 2 * G.edgeFinset.card =
      (∑ v ∈ B, G.degree v) + (∑ w ∈ X, G.degree w) +
        (∑ w ∈ Y, G.degree w) + (∑ r ∈ R, G.degree r) := by
    rw [← sum_degrees_eq_twice_card_edges G]
    conv_lhs => rw [← huniv_eq]
    rw [Finset.sum_union hB_XYR_disj, Finset.sum_union hXY_R_disj, Finset.sum_union hXY]
    ring
  have h4E : 4 * G.edgeFinset.card ≤
      4 * B.card * X.card + 4 * Y.card + 2 * Y.card ^ 2 + 4 * R.card * Δ := by
    calc 4 * G.edgeFinset.card = 2 * (2 * G.edgeFinset.card) := by ring
      _ ≤ 2 * ((B.card * X.card + Y.card) +
            (B.card * X.card + ∑ w ∈ X, (G.neighborFinset w ∩ R).card) +
            (Y.card + Y.card ^ 2 + ∑ w ∈ Y, (G.neighborFinset w ∩ R).card) +
            ∑ r ∈ R, G.degree r) := by omega
      _ ≤ 2 * (2 * (B.card * X.card) + 2 * Y.card + Y.card ^ 2 + 2 * (R.card * Δ)) := by
          omega
      _ = 4 * B.card * X.card + 4 * Y.card + 2 * Y.card ^ 2 + 4 * R.card * Δ := by ring
  have hB_Δ : B.card * Δ ≤ B.card * X.card + Y.card := by
    calc B.card * Δ = ∑ _v ∈ B, Δ := by simp [mul_comm]
      _ ≤ ∑ v ∈ B, G.degree v := Finset.sum_le_sum hB_deg
      _ ≤ B.card * X.card + Y.card := hB_sum
  have hm1_Δ : (B.card - 1) * Δ ≤ B.card * X.card + Y.card :=
    (Nat.mul_le_mul_right Δ (by omega)).trans hB_Δ
  have h4R_Δ : (B.card - 1) * (4 * R.card * Δ) ≤ 4 * R.card * (B.card * X.card + Y.card) := by
    calc (B.card - 1) * (4 * R.card * Δ)
        = 4 * R.card * ((B.card - 1) * Δ) := by ring
      _ ≤ 4 * R.card * (B.card * X.card + Y.card) :=
          Nat.mul_le_mul_left (4 * R.card) hm1_Δ
  have hX_claim : (B.card - 2) * Fintype.card V ≤ 2 * (B.card - 1) * X.card :=
    claim_sizeofX G B (by omega) hB_indep Δ hB_deg hΔ X hX
  have hY_le_n : Y.card ≤ Fintype.card V := Finset.card_le_univ Y
  have h_quad_base :
      4 * B.card * (B.card - 1) * X.card + 2 * (B.card - 1) * Y.card ^ 2 +
        4 * R.card * (B.card * X.card + Y.card) ≤ B.card * Fintype.card V ^ 2 :=
    case2_quad_arith B.card X.card Y.card R.card (Fintype.card V) hB_card hcard_univ hX_claim
  have hmul_4E : (B.card - 1) * (4 * G.edgeFinset.card) ≤
      (4 * B.card * (B.card - 1) * X.card + 2 * (B.card - 1) * Y.card ^ 2 +
        (B.card - 1) * (4 * R.card * Δ)) + 4 * (B.card - 1) * Y.card := by
    have h1 := Nat.mul_le_mul_left (B.card - 1) h4E
    have h2 : (B.card - 1) * (4 * B.card * X.card + 4 * Y.card + 2 * Y.card ^ 2 + 4 * R.card * Δ) =
        (4 * B.card * (B.card - 1) * X.card + 2 * (B.card - 1) * Y.card ^ 2 +
          (B.card - 1) * (4 * R.card * Δ)) + 4 * (B.card - 1) * Y.card := by ring
    omega
  have hY_bound : 4 * (B.card - 1) * Y.card ≤ 4 * (B.card - 1) * Fintype.card V :=
    Nat.mul_le_mul_left (4 * (B.card - 1)) hY_le_n
  omega

/-- Parameterized edge bound for `n`-vertex graphs avoiding equal-degree paths of odd length
`2 * k + 1` (`k ≥ 3`). -/
theorem card_edgeFinset_le_of_not_hasEqualDegreePath_odd
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k m : ℕ} (hk : 3 ≤ k) (hm_ge : k + 1 ≤ m) (hm_le : m ≤ Fintype.card V)
    (hG : ¬ HasEqualDegreePath G (2 * k + 1)) :
    (m - 1) * (4 * G.edgeFinset.card) ≤
      (m - 1) * Fintype.card V ^ 2 + Fintype.card V ^ 2 +
        2 * (m - 1) * (2 * m + k + 7) * Fintype.card V := by
  classical
  set n := Fintype.card V
  obtain ⟨B, Δ, hB_card, hB_deg, hB_le, hΔ_le⟩ := exists_top_degree_subset G hm_le
  have hΔ_n : Δ ≤ n := by
    have h1 := hΔ_le (by omega)
    omega
  by_cases hΔ_small : 2 * Δ < n + 2 * k + 2
  · have hsum : 2 * G.edgeFinset.card = ∑ v : V, G.degree v :=
      (sum_degrees_eq_twice_card_edges G).symm
    have hsplit : ∑ v : V, G.degree v =
        (∑ v ∈ Finset.univ \ B, G.degree v) + (∑ v ∈ B, G.degree v) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ B)]
    have hB_sum : ∑ v ∈ B, G.degree v ≤ m * n := by
      calc ∑ v ∈ B, G.degree v ≤ ∑ _v ∈ B, n :=
            Finset.sum_le_sum fun v _ ↦ (G.degree_lt_card_verts v).le
        _ = m * n := by simp [hB_card]
    have hrest_sum : ∑ v ∈ Finset.univ \ B, G.degree v ≤ (n - m) * Δ := by
      calc ∑ v ∈ Finset.univ \ B, G.degree v ≤ ∑ _v ∈ Finset.univ \ B, Δ :=
            Finset.sum_le_sum fun v hv ↦ hB_le v (Finset.mem_sdiff.mp hv).2
        _ = (Finset.univ \ B).card * Δ := by simp
        _ = (n - m) * Δ := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, hB_card]
    have h4E : 4 * G.edgeFinset.card ≤ 2 * m * n + (n - m) * (2 * Δ) := by
      calc 4 * G.edgeFinset.card = 2 * (2 * G.edgeFinset.card) := by ring
        _ = 2 * ((∑ v ∈ Finset.univ \ B, G.degree v) + (∑ v ∈ B, G.degree v)) := by
            rw [hsum, hsplit]
        _ ≤ 2 * ((n - m) * Δ + m * n) := by omega
        _ = 2 * m * n + (n - m) * (2 * Δ) := by ring
    have h4E_bound : 4 * G.edgeFinset.card ≤ n ^ 2 + 2 * (2 * m + k + 7) * n := by
      have h2Δ : 2 * Δ ≤ n + 2 * k + 1 := by omega
      have hprod : (n - m) * (2 * Δ) ≤ (n - m) * (n + 2 * k + 1) :=
        Nat.mul_le_mul_left (n - m) h2Δ
      have h4E' : 4 * G.edgeFinset.card ≤ 2 * m * n + (n - m) * (n + 2 * k + 1) :=
        h4E.trans (Nat.add_le_add_left hprod _)
      zify [hm_le] at h4E' ⊢
      nlinarith
    have hmul := Nat.mul_le_mul_left (m - 1) h4E_bound
    have hring : (m - 1) * (n ^ 2 + 2 * (2 * m + k + 7) * n) =
        (m - 1) * n ^ 2 + 2 * (m - 1) * (2 * m + k + 7) * n := by ring
    omega
  · have hΔ_big : n + 2 * k + 2 ≤ 2 * Δ := by omega
    by_cases h1a : ∃ u ∈ B, ∃ w ∈ B, G.Adj u w
    · obtain ⟨u, huB, w, hwB, huw⟩ := h1a
      have huw_ne : u ≠ w := G.ne_of_adj huw
      have h_inj : ∀ x y : V, x ∉ B → x ∉ (∅ : Finset V) → y ∉ B → y ∉ (∅ : Finset V) →
          x ≠ y → n - Δ + (k + 4) ≤ G.degree x → n - Δ + (k + 4) ≤ G.degree y →
          G.degree x ≠ G.degree y := by
        intro x y hxB _ hyB _ hxy hx_deg hy_deg hdeg
        have hcard_er : ((B.erase u).erase w).card = m - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huw_ne.symm, hwB⟩),
            Finset.card_erase_of_mem huB, hB_card]
          omega
        obtain ⟨B_rest, hB_rest_sub, hB_rest_card⟩ :=
          Finset.exists_subset_card_eq (show k - 2 ≤ ((B.erase u).erase w).card by omega)
        let B₀ : Finset V := insert u (insert w B_rest)
        have hB₀_sub : B₀ ⊆ B := by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv1
          · exact huB
          · rcases Finset.mem_insert.mp hv1 with rfl | hv2
            · exact hwB
            · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hB_rest_sub hv2))
        have hw_not : w ∉ B_rest :=
          fun h ↦ (Finset.mem_erase.mp (hB_rest_sub h)).1 rfl
        have hu_not : u ∉ insert w B_rest := by
          rw [Finset.mem_insert, not_or]
          exact ⟨huw_ne, fun h ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase
            (hB_rest_sub h))).1 rfl⟩
        have hB₀_card : B₀.card = k := by
          rw [Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hw_not,
            hB_rest_card]
          omega
        obtain ⟨p, hp_path, hp_len⟩ :=
          large_vertices_path_odd_sub G (by omega) le_rfl hΔ_big B₀ hB₀_card
            (fun b hb ↦ hB_deg b (hB₀_sub hb)) x y hxy
            (fun h ↦ hxB (hB₀_sub h)) (fun h ↦ hyB (hB₀_sub h))
            (by omega) (by omega)
            ⟨u, Finset.mem_insert_self u _,
             w, Finset.mem_insert_of_mem (Finset.mem_insert_self w _), huw⟩
        exact hG ⟨x, y, p, hxy, by simp only [G.ncard_neighborSet, hdeg], hp_path, hp_len⟩
      have h4E := four_mul_card_edgeFinset_le_of_injOn_high G B ∅ Δ (k + 4) (by omega)
        hΔ_n hB_le h_inj
      have h4E' : 4 * G.edgeFinset.card ≤ n ^ 2 + 2 * (2 * m + k + 7) * n := by
        rw [hB_card, Finset.card_empty, add_zero] at h4E
        have hle : m + (k + 4) ≤ 2 * m + k + 7 := by omega
        exact h4E.trans (Nat.add_le_add_left
          (Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hle)) _)
      have hmul := Nat.mul_le_mul_left (m - 1) h4E'
      have hring : (m - 1) * (n ^ 2 + 2 * (2 * m + k + 7) * n) =
          (m - 1) * n ^ 2 + 2 * (m - 1) * (2 * m + k + 7) * n := by ring
      omega
    · by_cases h1b : ∃ u ∈ B, ∃ w ∈ B, u ≠ w ∧
          ∃ a₂ ∉ B, ∃ a₂' ∉ B, G.Adj u a₂ ∧ G.Adj w a₂' ∧ G.Adj a₂ a₂'
      · obtain ⟨u, huB, w, hwB, huw, a₂, ha₂B, a₂', ha₂'B, hadj1, hadj2, hadj12⟩ := h1b
        let F : Finset V := {a₂, a₂'}
        have hF_card : F.card ≤ 2 := Finset.card_le_two
        have h_inj : ∀ x y : V, x ∉ B → x ∉ F → y ∉ B → y ∉ F →
            x ≠ y → n - Δ + (k + 3) ≤ G.degree x → n - Δ + (k + 3) ≤ G.degree y →
            G.degree x ≠ G.degree y := by
          intro x y hxB hxF hyB hyF hxy hx_deg hy_deg hdeg
          have hcard_er : ((B.erase u).erase w).card = m - 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huw.symm, hwB⟩),
              Finset.card_erase_of_mem huB, hB_card]
            omega
          obtain ⟨B_rest, hB_rest_sub, hB_rest_card⟩ :=
            Finset.exists_subset_card_eq (show k - 3 ≤ ((B.erase u).erase w).card by omega)
          let B₀ : Finset V := insert u (insert w B_rest)
          have hB₀_sub : B₀ ⊆ B := by
            intro v hv
            rcases Finset.mem_insert.mp hv with rfl | hv1
            · exact huB
            · rcases Finset.mem_insert.mp hv1 with rfl | hv2
              · exact hwB
              · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hB_rest_sub hv2))
          have hw_not : w ∉ B_rest :=
            fun h ↦ (Finset.mem_erase.mp (hB_rest_sub h)).1 rfl
          have hu_not : u ∉ insert w B_rest := by
            rw [Finset.mem_insert, not_or]
            exact ⟨huw, fun h ↦ (Finset.mem_erase.mp (Finset.mem_of_mem_erase
              (hB_rest_sub h))).1 rfl⟩
          have hB₀_card : B₀.card = k - 1 := by
            rw [Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hw_not,
              hB_rest_card]
            omega
          have ha₂x : a₂ ≠ x := fun h ↦ hxF (h ▸ Finset.mem_insert_self a₂ {a₂'})
          have ha₂y : a₂ ≠ y := fun h ↦ hyF (h ▸ Finset.mem_insert_self a₂ {a₂'})
          have ha₂'x : a₂' ≠ x :=
            fun h ↦ hxF (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂'))
          have ha₂'y : a₂' ≠ y :=
            fun h ↦ hyF (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂'))
          obtain ⟨p, hp_path, hp_len⟩ :=
            large_vertices_path_odd_add G (by omega) (by omega) hΔ_big B₀ hB₀_card
              (fun b hb ↦ hB_deg b (hB₀_sub hb)) x y hxy
              (fun h ↦ hxB (hB₀_sub h)) (fun h ↦ hyB (hB₀_sub h))
              (by omega) (by omega)
              u w (Finset.mem_insert_self u _)
              (Finset.mem_insert_of_mem (Finset.mem_insert_self w _)) huw
              a₂ a₂' hadj1 hadj2 hadj12
              (fun h ↦ ha₂B (hB₀_sub h)) ha₂x ha₂y
              (fun h ↦ ha₂'B (hB₀_sub h)) ha₂'x ha₂'y
          have hp_len' : p.length = 2 * k + 1 := by omega
          exact hG ⟨x, y, p, hxy, by simp only [G.ncard_neighborSet, hdeg], hp_path, hp_len'⟩
        have h4E := four_mul_card_edgeFinset_le_of_injOn_high G B F Δ (k + 3) (by omega)
          hΔ_n hB_le h_inj
        have h4E' : 4 * G.edgeFinset.card ≤ n ^ 2 + 2 * (2 * m + k + 7) * n := by
          rw [hB_card] at h4E
          have hle : m + F.card + (k + 3) ≤ 2 * m + k + 7 := by omega
          exact h4E.trans (Nat.add_le_add_left
            (Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hle)) _)
        have hmul := Nat.mul_le_mul_left (m - 1) h4E'
        have hring : (m - 1) * (n ^ 2 + 2 * (2 * m + k + 7) * n) =
            (m - 1) * n ^ 2 + 2 * (m - 1) * (2 * m + k + 7) * n := by ring
        omega
      · have hB_indep : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v :=
          fun u hu v hv hadj ↦ h1a ⟨u, hu, v, hv, hadj⟩
        have h_no_cross : ∀ u ∈ B, ∀ w ∈ B, u ≠ w →
            ∀ a₂ ∉ B, ∀ a₂' ∉ B, ¬ (G.Adj u a₂ ∧ G.Adj w a₂' ∧ G.Adj a₂ a₂') :=
          fun u hu w hw huw a₂ ha₂ a₂' ha₂' h ↦
            h1b ⟨u, hu, w, hw, huw, a₂, ha₂, a₂', ha₂', h⟩
        have hcase2 := case2_odd_edge_bound G B (by omega) hB_indep h_no_cross Δ hB_deg hB_le
          (by omega)
        change (B.card - 1) * (4 * G.edgeFinset.card) ≤
          B.card * n ^ 2 + 4 * (B.card - 1) * n at hcase2
        rw [hB_card] at hcase2
        have hm_split : m * n ^ 2 = (m - 1) * n ^ 2 + n ^ 2 := by
          have hm1 : 1 ≤ m := by omega
          zify [hm1]
          ring
        have hlin : 4 * (m - 1) * n ≤ 2 * (m - 1) * (2 * m + k + 7) * n := by
          have hle : 2 ≤ 2 * m + k + 7 := by omega
          calc 4 * (m - 1) * n = 2 * (m - 1) * 2 * n := by ring
            _ ≤ 2 * (m - 1) * (2 * m + k + 7) * n := by
                refine Nat.mul_le_mul_right n ?_
                exact Nat.mul_le_mul_left (2 * (m - 1)) hle
        change (m - 1) * (4 * G.edgeFinset.card) ≤
          (m - 1) * n ^ 2 + n ^ 2 + 2 * (m - 1) * (2 * m + k + 7) * n
        omega

/-- Explicit $O(n^{3/2})$ upper bound on the extremal edge count `p_{2k+1}(n)` for `k ≥ 3`. -/
theorem extremalEqualDegreePathEdges_odd_le {k : ℕ} (hk : 3 ≤ k) (n : ℕ) :
    4 * extremalEqualDegreePathEdges (2 * k + 1) n ≤
      n ^ 2 + 2 * (3 * Nat.sqrt n + 3 * k + 10) * n := by
  classical
  obtain ⟨G, _, hG, hcard⟩ :=
    exists_graph_card_edgeFinset_eq_extremalEqualDegreePathEdges (by omega : 1 ≤ 2 * k + 1) n
  rw [← hcard]
  by_cases hn_small : n ≤ k
  · have hchoose : G.edgeFinset.card ≤ n.choose 2 := by
      have h1 := extremalEqualDegreePathEdges_le_choose (2 * k + 1) n
      omega
    have h4choose : 4 * n.choose 2 ≤ 2 * (n * n) := by
      have h2 := Nat.choose_two_right n
      have hle : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      have hdiv : 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := Nat.mul_div_le _ 2
      omega
    have h4E : 4 * G.edgeFinset.card ≤ n ^ 2 + n * n := by
      rw [sq]
      omega
    have hn2 : n * n ≤ 2 * (3 * Nat.sqrt n + 3 * k + 10) * n := by
      refine Nat.mul_le_mul_right n ?_
      omega
    omega
  · by_cases hn_mid : n < (k + 1) ^ 2
    · have hm_le : k + 1 ≤ Fintype.card (Fin n) := by simp; omega
      have hbound := card_edgeFinset_le_of_not_hasEqualDegreePath_odd G hk le_rfl hm_le hG
      simp only [Fintype.card_fin, Nat.add_sub_cancel] at hbound
      set s := Nat.sqrt n
      have hs_le : s ≤ k := by
        rw [← Nat.lt_succ_iff]
        exact Nat.sqrt_lt'.mpr hn_mid
      have hn_lt_sq : n < (s + 1) ^ 2 := Nat.lt_succ_sqrt' n
      have hn_le_quad : n ≤ s * s + 2 * s := by
        have hsq : (s + 1) ^ 2 = s * s + 2 * s + 1 := by ring
        omega
      have hn_le_ks : n ≤ k * s + 2 * k := by
        have h1 : s * s ≤ k * s := Nat.mul_le_mul_right s hs_le
        omega
      have h_rhs : k * n ^ 2 + n ^ 2 + 2 * k * (2 * (k + 1) + k + 7) * n ≤
          k * (n ^ 2 + 2 * (3 * s + 3 * k + 10) * n) := by
        have h1 : n + 2 * k * (2 * (k + 1) + k + 7) ≤ 2 * k * (3 * s + 3 * k + 10) := by
          nlinarith
        have h2 : n ^ 2 + 2 * k * (2 * (k + 1) + k + 7) * n =
            (n + 2 * k * (2 * (k + 1) + k + 7)) * n := by ring
        have h3 : k * (n ^ 2 + 2 * (3 * s + 3 * k + 10) * n) =
            k * n ^ 2 + 2 * k * (3 * s + 3 * k + 10) * n := by ring
        nlinarith
      have hk_mul : k * (4 * G.edgeFinset.card) ≤
          k * (n ^ 2 + 2 * (3 * s + 3 * k + 10) * n) := hbound.trans h_rhs
      exact Nat.le_of_mul_le_mul_left hk_mul (by omega)
    · have hn_big : (k + 1) ^ 2 ≤ n := by omega
      set s := Nat.sqrt n
      have hs_ge : k + 1 ≤ s := Nat.le_sqrt'.mpr hn_big
      have hs_sq_le : s * s ≤ n := Nat.sqrt_le n
      have hn_lt_sq : n < (s + 1) ^ 2 := Nat.lt_succ_sqrt' n
      have hm_le : s + k + 1 ≤ Fintype.card (Fin n) := by
        simp only [Fintype.card_fin]
        have hs4 : 4 ≤ s := by omega
        have h1 : 2 * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
        omega
      have hbound :=
        card_edgeFinset_le_of_not_hasEqualDegreePath_odd G hk (by omega) hm_le hG
      simp only [Fintype.card_fin, Nat.add_sub_cancel] at hbound
      have hn_le_2sk : n ≤ 2 * (s + k) * (s + 1) := by
        have h1 : n ≤ s * s + 2 * s := by
          have hsq : (s + 1) ^ 2 = s * s + 2 * s + 1 := by ring
          omega
        nlinarith
      have h_rhs : (s + k) * n ^ 2 + n ^ 2 +
            2 * (s + k) * (2 * (s + k + 1) + k + 7) * n ≤
          (s + k) * (n ^ 2 + 2 * (3 * s + 3 * k + 10) * n) := by
        have hn2 : n ^ 2 ≤ 2 * (s + k) * (s + 1) * n := by nlinarith
        have hring : (s + k) * (n ^ 2 + 2 * (3 * s + 3 * k + 10) * n) =
            (s + k) * n ^ 2 + 2 * (s + k) * (s + 1) * n +
              2 * (s + k) * (2 * (s + k + 1) + k + 7) * n := by ring
        omega
      have hsk_mul : (s + k) * (4 * G.edgeFinset.card) ≤
          (s + k) * (n ^ 2 + 2 * (3 * s + 3 * k + 10) * n) := hbound.trans h_rhs
      exact Nat.le_of_mul_le_mul_left hsk_mul (by omega)

end OddPathUpperBound

section Erratum2Counterexample

/-- Explicit 64-vertex counterexample graph showing that in the odd-length path case (`k = 3`,
`ℓ = 7, n = 64, Δ₃ = 55, D = 36`), `{0, 1, 2, 3, 4}` is completely joined to `{9, ..., 24}`,
`{2, 3, 4, 5, 6}` is completely joined to `{25, ..., 63}`, and the bridge edges `5 ~ 7`, `7 ~ 8`,
`8 ~ 6` connect `N(5)` and `N(6)` while leaving no `0-1` path of length `7`. -/
def erratum2Graph : SimpleGraph (Fin 64) where
  Adj u v :=
    (u.1 < 5 ∧ 9 ≤ v.1 ∧ v.1 < 25) ∨
    (v.1 < 5 ∧ 9 ≤ u.1 ∧ u.1 < 25) ∨
    (2 ≤ u.1 ∧ u.1 < 7 ∧ 25 ≤ v.1) ∨
    (2 ≤ v.1 ∧ v.1 < 7 ∧ 25 ≤ u.1) ∨
    (u.1 = 5 ∧ v.1 = 7) ∨ (u.1 = 7 ∧ v.1 = 5) ∨
    (u.1 = 6 ∧ v.1 = 8) ∨ (u.1 = 8 ∧ v.1 = 6) ∨
    (u.1 = 7 ∧ v.1 = 8) ∨ (u.1 = 8 ∧ v.1 = 7)
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | h | h | h | h | h | h | h | h | h <;> omega⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with h | h | h | h | h | h | h | h | h | h <;> omega⟩

instance : DecidableRel erratum2Graph.Adj :=
  fun u v ↦ decidable_of_iff
    ((u.1 < 5 ∧ 9 ≤ v.1 ∧ v.1 < 25) ∨
     (v.1 < 5 ∧ 9 ≤ u.1 ∧ u.1 < 25) ∨
     (2 ≤ u.1 ∧ u.1 < 7 ∧ 25 ≤ v.1) ∨
     (2 ≤ v.1 ∧ v.1 < 7 ∧ 25 ≤ u.1) ∨
     (u.1 = 5 ∧ v.1 = 7) ∨ (u.1 = 7 ∧ v.1 = 5) ∨
     (u.1 = 6 ∧ v.1 = 8) ∨ (u.1 = 8 ∧ v.1 = 6) ∨
     (u.1 = 7 ∧ v.1 = 8) ∨ (u.1 = 8 ∧ v.1 = 7))
    Iff.rfl

private lemma erratum2Graph_adj_iff (u v : Fin 64) :
    erratum2Graph.Adj u v ↔
      (u.1 < 5 ∧ 9 ≤ v.1 ∧ v.1 < 25) ∨
      (v.1 < 5 ∧ 9 ≤ u.1 ∧ u.1 < 25) ∨
      (2 ≤ u.1 ∧ u.1 < 7 ∧ 25 ≤ v.1) ∨
      (2 ≤ v.1 ∧ v.1 < 7 ∧ 25 ≤ u.1) ∨
      (u.1 = 5 ∧ v.1 = 7) ∨ (u.1 = 7 ∧ v.1 = 5) ∨
      (u.1 = 6 ∧ v.1 = 8) ∨ (u.1 = 8 ∧ v.1 = 6) ∨
      (u.1 = 7 ∧ v.1 = 8) ∨ (u.1 = 8 ∧ v.1 = 7) :=
  Iff.rfl

private lemma erratum2Graph_degree_eq (v : Fin 64) :
    erratum2Graph.degree v =
      (Finset.univ.filter (fun w : Fin 64 ↦
        (v.1 < 5 ∧ 9 ≤ w.1 ∧ w.1 < 25) ∨
        (w.1 < 5 ∧ 9 ≤ v.1 ∧ v.1 < 25) ∨
        (2 ≤ v.1 ∧ v.1 < 7 ∧ 25 ≤ w.1) ∨
        (2 ≤ w.1 ∧ w.1 < 7 ∧ 25 ≤ v.1) ∨
        (v.1 = 5 ∧ w.1 = 7) ∨ (v.1 = 7 ∧ w.1 = 5) ∨
        (v.1 = 6 ∧ w.1 = 8) ∨ (v.1 = 8 ∧ w.1 = 6) ∨
        (v.1 = 7 ∧ w.1 = 8) ∨ (v.1 = 8 ∧ w.1 = 7))).card := by
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp only [mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    erratum2Graph_adj_iff]

private def layer64 (v : Fin 64) : ℕ :=
  if v.1 = 0 then 0
  else if v.1 < 5 then 2
  else if v.1 < 7 then 4
  else if v.1 < 9 then 5
  else if v.1 < 25 then 1
  else 3

private lemma layer64_lip (u v : Fin 64) (h : erratum2Graph.Adj u v) :
    layer64 v ≤ layer64 u + 1 := by
  rw [erratum2Graph_adj_iff] at h
  dsimp only [layer64]
  split_ifs <;> omega

private lemma layer64_parity (u v : Fin 64) (h : erratum2Graph.Adj u v)
    (hu7 : u.1 ≠ 7) (hu8 : u.1 ≠ 8) (hv7 : v.1 ≠ 7) (hv8 : v.1 ≠ 8) :
    (layer64 u + layer64 v) % 2 = 1 := by
  rw [erratum2Graph_adj_iff] at h
  dsimp only [layer64]
  split_ifs <;> omega

private lemma layer64_walk_le {a b : Fin 64} (q : erratum2Graph.Walk a b) :
    layer64 b ≤ layer64 a + q.length := by
  induction q with
  | nil => simp
  | @cons a c b hadj r ih =>
    have h1 := layer64_lip a c hadj
    simp only [Walk.length_cons]
    omega

private lemma layer64_walk_parity {a b : Fin 64} (q : erratum2Graph.Walk a b)
    (h7 : (7 : Fin 64) ∉ q.support) (h8 : (8 : Fin 64) ∉ q.support) :
    (layer64 a + layer64 b + q.length) % 2 = 0 := by
  induction q with
  | nil =>
    simp only [Walk.length_nil, add_zero]
    omega
  | @cons a c b hadj r ih =>
    rw [Walk.support_cons, List.mem_cons, not_or] at h7 h8
    have ha7 : a.1 ≠ 7 := fun h ↦ h7.1 (Fin.ext h).symm
    have ha8 : a.1 ≠ 8 := fun h ↦ h8.1 (Fin.ext h).symm
    have hc7 : c.1 ≠ 7 := fun h ↦ h7.2 ((Fin.ext h : c = 7) ▸ Walk.start_mem_support r)
    have hc8 : c.1 ≠ 8 := fun h ↦ h8.2 ((Fin.ext h : c = 8) ▸ Walk.start_mem_support r)
    have hpar := layer64_parity a c hadj ha7 ha8 hc7 hc8
    have ih' := ih h7.2 h8.2
    simp only [Walk.length_cons]
    omega

private lemma erratum2Graph_not_walk_seven (p : erratum2Graph.Walk 0 1) :
    p.length ≠ 7 := by
  classical
  by_cases h7 : (7 : Fin 64) ∈ p.support
  · have hlen : (p.takeUntil 7 h7).length + (p.dropUntil 7 h7).length = p.length := by
      rw [← Walk.length_append, Walk.take_spec]
    have h1 := layer64_walk_le (p.takeUntil 7 h7)
    have h2 := layer64_walk_le (p.dropUntil 7 h7).reverse
    rw [Walk.length_reverse] at h2
    have hv0 : layer64 0 = 0 := by decide
    have hv1 : layer64 1 = 2 := by decide
    have hv7 : layer64 7 = 5 := by decide
    omega
  · by_cases h8 : (8 : Fin 64) ∈ p.support
    · have hlen : (p.takeUntil 8 h8).length + (p.dropUntil 8 h8).length = p.length := by
        rw [← Walk.length_append, Walk.take_spec]
      have h1 := layer64_walk_le (p.takeUntil 8 h8)
      have h2 := layer64_walk_le (p.dropUntil 8 h8).reverse
      rw [Walk.length_reverse] at h2
      have hv0 : layer64 0 = 0 := by decide
      have hv1 : layer64 1 = 2 := by decide
      have hv8 : layer64 8 = 5 := by decide
      omega
    · have hpar := layer64_walk_parity p h7 h8
      have hv0 : layer64 0 = 0 := by decide
      have hv1 : layer64 1 = 2 := by decide
      omega

/-- Counterexample on `64` vertices (`k = 3`, `ℓ = 7`, `n = 64`, `Δ₃ = 55`, `D = 36`):
`B = {v | 36 ≤ deg(v)} = {2, 3, 4, 5, 6}`, the top `3` vertices `{2, 3, 4}` certify `Δ₃ = 55`,
`0 ≠ 1` lie outside `B` with `deg(0) = deg(1) = 16 = 64 - 55 + 3 + 4`, `5, 6 ∈ B` are distinct
with `7 ∈ N(5)`, `8 ∈ N(6)`, and `Adj 7 8` (so `E(N(5), N(6)) ≠ ∅`), yet `erratum2Graph`
contains no simple `0-1` path of length `7`. -/
theorem erratum2_counterexample :
    let B : Finset (Fin 64) :=
      Finset.univ.filter (fun v : Fin 64 ↦ 36 ≤ erratum2Graph.degree v)
    let B₃ : Finset (Fin 64) := {2, 3, 4}
    Fintype.card (Fin 64) = 64 ∧
    B₃.card = 3 ∧
    (∀ v ∈ B₃, 55 ≤ erratum2Graph.degree v) ∧
    (∀ v ∉ B₃, erratum2Graph.degree v ≤ 55) ∧
    (0 : Fin 64) ≠ 1 ∧ (0 : Fin 64) ∉ B ∧ (1 : Fin 64) ∉ B ∧
    erratum2Graph.degree (0 : Fin 64) = 64 - 55 + 3 + 4 ∧
    erratum2Graph.degree (1 : Fin 64) = 64 - 55 + 3 + 4 ∧
    (5 : Fin 64) ∈ B ∧ (6 : Fin 64) ∈ B ∧ (5 : Fin 64) ≠ 6 ∧
    (7 : Fin 64) ∈ erratum2Graph.neighborSet 5 ∧
    (8 : Fin 64) ∈ erratum2Graph.neighborSet 6 ∧
    erratum2Graph.Adj 7 8 ∧
    ¬ ∃ p : erratum2Graph.Walk 0 1, p.IsPath ∧ p.length = 2 * 3 + 1 := by
  simp only [erratum2Graph_degree_eq, mem_neighborSet, erratum2Graph_adj_iff]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨p, _, hlen⟩
  exact erratum2Graph_not_walk_seven p hlen

end Erratum2Counterexample

end Papers.arxiv_2605_09798
