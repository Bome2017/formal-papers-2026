module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ayush Basu, Christian Reiher, Vojtěch Rödl, Mathias Schacht,
"Regularity method for hypergraphs with 4-cycle-free links", arXiv:2608.24740 (v1),
https://arxiv.org/abs/2608.24740v1. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Density

import PaperLib.Combinatorics.ExtremalGraphTheory.FourCycleExtremal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev

/-!
# Bipartite Edge Counts, $C_4$-Free Two-Path Bounds, and $(\varepsilon, d)$-Regularity

This module develops bipartite edge counts `bipEdgeCount`, the $C_4$-free bipartite two-path
bound `c4_free_bipartite_edges_le`, and bipartite $(\varepsilon, d)$-regularity
(`IsBipartiteRegular`, `IsBipartiteEpsRegular`), including disjoint-graph additivity, density
shifts, and second-moment degree bounds for `arXiv:2608.24740v1`
(`sparse-removal.tex`), proved under standard Lean axioms.

## Main declarations

- **Bipartite edge counts**: `bipEdgeCount`, `bipEdgeCount_def`, `bipEdgeCount_eq_card_interedges`,
  `bipEdgeCount_comm`, `bipEdgeCount_le_mul`, `bipEdgeCount_mono_sets`, `bipEdgeCount_mono_graph`,
  `bipEdgeCount_union_left`, `bipEdgeCount_union_right`, `bipEdgeCount_singleton_left`,
  `bipEdgeCount_singleton_right`, `bipEdgeCount_sum_left`, `bipEdgeCount_sum_right`,
  `bipEdgeCount_sup_of_disjoint`, `bipEdgeCount_top_of_disjoint`, and
  `c4_free_bipartite_edges_le`.
- **Bipartite regularity**: `IsBipartiteRegular`, `IsBipartiteEpsRegular`,
  `IsBipartiteRegular.symm`, `IsBipartiteRegular.mono_eps`, `IsBipartiteRegular.density_shift`,
  `IsBipartiteRegular.sup_of_disjoint`, `sum_sq_bipEdgeCount_singleton_le_of_regular`, and
  `sum_sq_bipEdgeCount_singleton_le`.

## Source correspondence

- Section 2 (`sparse-removal.tex`, lines 448–459, 754–760): `bipEdgeCount`, `IsBipartiteRegular`,
  `IsBipartiteEpsRegular`, `c4_free_bipartite_edges_le`.
- Section 3 (`sparse-removal.tex`, lines 902–913):
  `sum_sq_bipEdgeCount_singleton_le_of_regular`, `sum_sq_bipEdgeCount_singleton_le`.
- Section 6 (`sparse-removal.tex`, lines 2242–2299): `bipEdgeCount_sup_of_disjoint`,
  `IsBipartiteRegular.density_shift`, `IsBipartiteRegular.sup_of_disjoint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_24740

open Finset

/-! ### 1. Bipartite Edge Counts and $C_4$-Free Bipartite Extremal Bound -/

section BipartiteCounts

variable {V : Type*}

/-- Number of ordered pairs `(x, y) ∈ X × Y` forming an edge of `G`. -/
noncomputable def bipEdgeCount (G : SimpleGraph V) (X Y : Finset V) : ℕ := by
  classical
  exact #((X ×ˢ Y).filter fun p ↦ G.Adj p.1 p.2)

/-- Explicit formula for `bipEdgeCount G X Y` when `G.Adj` is decidable. -/
theorem bipEdgeCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    bipEdgeCount G X Y = #((X ×ˢ Y).filter fun p ↦ G.Adj p.1 p.2) := by
  unfold bipEdgeCount
  congr!

/-- `bipEdgeCount G X Y` agrees with `#(G.interedges X Y)`. -/
theorem bipEdgeCount_eq_card_interedges (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) : bipEdgeCount G X Y = #(G.interedges X Y) := by
  rw [bipEdgeCount_def, SimpleGraph.interedges_def]

/-- No bipartite edges exist when the left vertex set is empty. -/
@[simp] theorem bipEdgeCount_empty_left (G : SimpleGraph V) (Y : Finset V) :
    bipEdgeCount G ∅ Y = 0 := by
  classical
  simp [bipEdgeCount_def]

/-- No bipartite edges exist when the right vertex set is empty. -/
@[simp] theorem bipEdgeCount_empty_right (G : SimpleGraph V) (X : Finset V) :
    bipEdgeCount G X ∅ = 0 := by
  classical
  simp [bipEdgeCount_def]

/-- The empty graph has zero bipartite edges between any two sets. -/
@[simp] theorem bipEdgeCount_bot (X Y : Finset V) :
    bipEdgeCount (⊥ : SimpleGraph V) X Y = 0 := by
  classical
  simp [bipEdgeCount_def]

/-- Symmetry of `bipEdgeCount` in the two vertex sets. -/
theorem bipEdgeCount_comm (G : SimpleGraph V) (X Y : Finset V) :
    bipEdgeCount G X Y = bipEdgeCount G Y X := by
  classical
  rw [bipEdgeCount_def, bipEdgeCount_def]
  refine card_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_)
    (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun p hp ↦ ?_)
  · rcases mem_filter.mp hp with ⟨hxy, hadj⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp hxy).2, (mem_product.mp hxy).1⟩,
      hadj.symm⟩
  · rcases mem_filter.mp hp with ⟨hyx, hadj⟩
    exact ⟨p.swap, mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp hyx).2, (mem_product.mp hyx).1⟩,
      hadj.symm⟩, Prod.swap_swap p⟩

/-- Upper bound `bipEdgeCount G X Y ≤ #X * #Y`. -/
theorem bipEdgeCount_le_mul (G : SimpleGraph V) (X Y : Finset V) :
    bipEdgeCount G X Y ≤ #X * #Y := by
  classical
  rw [bipEdgeCount_def, ← card_product]
  exact card_filter_le _ _

/-- Monotonicity of `bipEdgeCount` in both vertex sets. -/
theorem bipEdgeCount_mono_sets {G : SimpleGraph V} {X₁ X₂ Y₁ Y₂ : Finset V}
    (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) :
    bipEdgeCount G X₁ Y₁ ≤ bipEdgeCount G X₂ Y₂ := by
  classical
  rw [bipEdgeCount_def, bipEdgeCount_def]
  exact card_le_card (filter_subset_filter _ (product_subset_product hX hY))

/-- Monotonicity of `bipEdgeCount` with respect to subgraph inclusion. -/
theorem bipEdgeCount_mono_graph {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) (X Y : Finset V) :
    bipEdgeCount G₁ X Y ≤ bipEdgeCount G₂ X Y := by
  classical
  rw [bipEdgeCount_def, bipEdgeCount_def]
  refine card_le_card fun p hp ↦ ?_
  rcases mem_filter.mp hp with ⟨hp_xy, hadj⟩
  exact mem_filter.mpr ⟨hp_xy, h hadj⟩

/-- Additivity of `bipEdgeCount` over disjoint unions in the left vertex set. -/
theorem bipEdgeCount_union_left [DecidableEq V] (G : SimpleGraph V) {X₁ X₂ : Finset V}
    (h : Disjoint X₁ X₂) (Y : Finset V) :
    bipEdgeCount G (X₁ ∪ X₂) Y = bipEdgeCount G X₁ Y + bipEdgeCount G X₂ Y := by
  classical
  rw [bipEdgeCount_def, bipEdgeCount_def, bipEdgeCount_def, union_product, filter_union,
    card_union_of_disjoint]
  rw [disjoint_left]
  intro p hp₁ hp₂
  exact disjoint_left.mp h (mem_product.mp (mem_filter.mp hp₁).1).1
    (mem_product.mp (mem_filter.mp hp₂).1).1

/-- Additivity of `bipEdgeCount` over disjoint unions in the right vertex set. -/
theorem bipEdgeCount_union_right [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    {Y₁ Y₂ : Finset V} (h : Disjoint Y₁ Y₂) :
    bipEdgeCount G X (Y₁ ∪ Y₂) = bipEdgeCount G X Y₁ + bipEdgeCount G X Y₂ := by
  rw [bipEdgeCount_comm, bipEdgeCount_union_left G h X, bipEdgeCount_comm G Y₁ X,
    bipEdgeCount_comm G Y₂ X]

/-- `bipEdgeCount G {x} Y` counts neighbors of `x` in `Y`. -/
theorem bipEdgeCount_singleton_left (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (Y : Finset V) :
    bipEdgeCount G {x} Y = #(Y.filter fun y ↦ G.Adj x y) := by
  classical
  rw [bipEdgeCount_def]
  refine card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_) (fun y hy ↦ ?_)
  · rcases mem_filter.mp hp with ⟨hp_prod, hadj⟩
    rcases mem_product.mp hp_prod with ⟨hx, hy⟩
    rw [mem_singleton.mp hx] at hadj
    exact mem_filter.mpr ⟨hy, hadj⟩
  · rcases mem_product.mp (mem_filter.mp hp₁).1 with ⟨hx₁, _⟩
    rcases mem_product.mp (mem_filter.mp hp₂).1 with ⟨hx₂, _⟩
    exact Prod.ext ((mem_singleton.mp hx₁).trans (mem_singleton.mp hx₂).symm) hEq
  · rcases mem_filter.mp hy with ⟨hyY, hadj⟩
    exact ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨mem_singleton_self x, hyY⟩, hadj⟩, rfl⟩

/-- `bipEdgeCount G X {y}` counts neighbors of `y` in `X`. -/
theorem bipEdgeCount_singleton_right (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) (y : V) :
    bipEdgeCount G X {y} = #(X.filter fun x ↦ G.Adj x y) := by
  rw [bipEdgeCount_comm, bipEdgeCount_singleton_left]
  congr 1
  ext x
  simp [G.adj_comm]

/-- Decomposition of `bipEdgeCount G X Y` by summing over vertices in `X`. -/
theorem bipEdgeCount_sum_left (G : SimpleGraph V) (X Y : Finset V) :
    bipEdgeCount G X Y = ∑ x ∈ X, bipEdgeCount G {x} Y := by
  classical
  induction X using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, ← singleton_union,
      bipEdgeCount_union_left G (disjoint_singleton_left.mpr ha) Y, ih]

/-- Decomposition of `bipEdgeCount G X Y` by summing over vertices in `Y`. -/
theorem bipEdgeCount_sum_right (G : SimpleGraph V) (X Y : Finset V) :
    bipEdgeCount G X Y = ∑ y ∈ Y, bipEdgeCount G X {y} := by
  rw [bipEdgeCount_comm, bipEdgeCount_sum_left]
  exact sum_congr rfl fun y _ ↦ bipEdgeCount_comm G {y} X

/-- Edge-disjoint graph union is additive for `bipEdgeCount` on `X × Y`. -/
theorem bipEdgeCount_sup_of_disjoint {G₁ G₂ : SimpleGraph V} {X Y : Finset V}
    (hdisj : ∀ x ∈ X, ∀ y ∈ Y, ¬ (G₁.Adj x y ∧ G₂.Adj x y)) :
    bipEdgeCount (G₁ ⊔ G₂) X Y = bipEdgeCount G₁ X Y + bipEdgeCount G₂ X Y := by
  classical
  rw [bipEdgeCount_def, bipEdgeCount_def, bipEdgeCount_def]
  have hEq :
      (X ×ˢ Y).filter (fun p ↦ (G₁ ⊔ G₂).Adj p.1 p.2) =
        ((X ×ˢ Y).filter fun p ↦ G₁.Adj p.1 p.2) ∪
          ((X ×ˢ Y).filter fun p ↦ G₂.Adj p.1 p.2) := by
    ext p
    simp [SimpleGraph.sup_adj, and_or_left]
  rw [hEq, card_union_of_disjoint]
  rw [disjoint_left]
  intro p hp₁ hp₂
  rcases mem_product.mp (mem_filter.mp hp₁).1 with ⟨hx, hy⟩
  exact hdisj p.1 hx p.2 hy ⟨(mem_filter.mp hp₁).2, (mem_filter.mp hp₂).2⟩

/-- On disjoint vertex sets `X` and `Y`, the complete graph `⊤` has `#X * #Y` cross-edges. -/
theorem bipEdgeCount_top_of_disjoint {X Y : Finset V} (h : Disjoint X Y) :
    bipEdgeCount (⊤ : SimpleGraph V) X Y = #X * #Y := by
  classical
  rw [bipEdgeCount_def]
  have hfilt : (X ×ˢ Y).filter (fun p ↦ (⊤ : SimpleGraph V).Adj p.1 p.2) = X ×ˢ Y := by
    ext p
    simp only [mem_filter, mem_product, SimpleGraph.top_adj, ne_eq, and_iff_left_iff_imp]
    rintro ⟨hx, hy⟩ heq
    exact disjoint_left.mp h hx (heq ▸ hy)
  rw [hfilt, card_product]

/-- Standard two-path bound on bipartite edges in a $C_4$-free graph:
`e_G(A, B) ≤ #B * √(#A) + #A`. -/
theorem c4_free_bipartite_edges_le {U : Type*} [Finite U] {G : SimpleGraph U}
    (hfree : (SimpleGraph.cycleGraph 4).Free G) (A B : Finset U) :
    (bipEdgeCount G A B : ℝ) ≤ (#B : ℝ) * Real.sqrt (#A : ℝ) + (#A : ℝ) := by
  classical
  let _ := Fintype.ofFinite U
  have hcn := SimpleGraph.free_cycleGraph_four_iff_card_commonNeighbors_le_one.mp hfree
  let N : U → Finset U := fun a ↦ B.filter (G.Adj a)
  have hE_sum : bipEdgeCount G A B = ∑ a ∈ A, #(N a) := by
    rw [bipEdgeCount_sum_left]
    exact sum_congr rfl fun a _ ↦ bipEdgeCount_singleton_left G a B
  have hdouble :
      ∑ a ∈ A, (#(N a)).choose 2 ≤ (#B).choose 2 := by
    have hlhs : ∀ a ∈ A, (#(N a)).choose 2 = #(B.powersetCard 2 |>.filter (· ⊆ N a)) := by
      intro a _
      rw [← card_powersetCard 2 (N a)]
      congr 1
      ext s
      simp only [mem_powersetCard, mem_filter]
      exact ⟨fun ⟨hsN, hcard⟩ ↦ ⟨⟨hsN.trans (filter_subset _ B), hcard⟩, hsN⟩,
        fun ⟨⟨_, hcard⟩, hsN⟩ ↦ ⟨hsN, hcard⟩⟩
    rw [sum_congr rfl hlhs]
    simp_rw [card_filter]
    rw [sum_comm, ← card_powersetCard 2 B, card_eq_sum_ones]
    refine sum_le_sum fun s hs ↦ ?_
    rw [← card_filter]
    rcases card_eq_two.mp (mem_powersetCard.mp hs).2 with ⟨b₁, b₂, hb₁₂, rfl⟩
    have hsub : A.filter ({b₁, b₂} ⊆ N ·) ⊆ G.neighborFinset b₁ ∩ G.neighborFinset b₂ := by
      intro a ha
      rcases mem_filter.mp ha with ⟨_, hab⟩
      have hb₁ : b₁ ∈ N a := hab (mem_insert_self b₁ {b₂})
      have hb₂ : b₂ ∈ N a := hab (mem_insert_of_mem (mem_singleton_self b₂))
      rw [mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      exact ⟨(mem_filter.mp hb₁).2.symm, (mem_filter.mp hb₂).2.symm⟩
    exact (card_le_card hsub).trans (hcn hb₁₂)
  have hchoose_real : ∀ n : ℕ, 2 * (n.choose 2 : ℝ) = (n : ℝ) ^ 2 - (n : ℝ) := by
    intro n
    cases n with
    | zero => simp
    | succ m =>
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      have hdiv : 2 ∣ (m + 1) * m := by
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(2 * k + 1) * k, by ring⟩
        · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
      have hmul : 2 * (((m + 1) * m) / 2) = (m + 1) * m := Nat.mul_div_cancel' hdiv
      have hmulR : (2 : ℝ) * ((((m + 1) * m) / 2 : ℕ) : ℝ) = (((m + 1) * m : ℕ) : ℝ) := by
        exact_mod_cast hmul
      rw [hmulR]
      push_cast
      ring
  have hsum_sq_sub :
      ∑ a ∈ A, ((#(N a) : ℝ) ^ 2 - (#(N a) : ℝ)) ≤ (#B : ℝ) ^ 2 := by
    have h1 : (2 : ℝ) * (∑ a ∈ A, (#(N a)).choose 2 : ℕ) ≤ 2 * ((#B).choose 2 : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hdouble) (by positivity)
    rw [Nat.cast_sum, mul_sum] at h1
    simp_rw [hchoose_real] at h1
    have hB0 : (0 : ℝ) ≤ (#B : ℝ) := Nat.cast_nonneg _
    linarith
  have hsum_sq :
      ∑ a ∈ A, (#(N a) : ℝ) ^ 2 ≤ (bipEdgeCount G A B : ℝ) + (#B : ℝ) ^ 2 := by
    rw [sum_sub_distrib] at hsum_sq_sub
    have hE_real : (bipEdgeCount G A B : ℝ) = ∑ a ∈ A, (#(N a) : ℝ) := by
      exact_mod_cast hE_sum
    linarith
  have hcs :
      (bipEdgeCount G A B : ℝ) ^ 2 ≤
        (#A : ℝ) * ((bipEdgeCount G A B : ℝ) + (#B : ℝ) ^ 2) := by
    have h1 : (∑ a ∈ A, (#(N a) : ℝ)) ^ 2 ≤ (#A : ℝ) * ∑ a ∈ A, (#(N a) : ℝ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hE_real : (bipEdgeCount G A B : ℝ) = ∑ a ∈ A, (#(N a) : ℝ) := by
      exact_mod_cast hE_sum
    rw [← hE_real] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg _))
  set s := Real.sqrt (#A : ℝ)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = (#A : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have ha0 : (0 : ℝ) ≤ (#A : ℝ) := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ (#B : ℝ) := Nat.cast_nonneg _
  have habs : 0 ≤ (#A : ℝ) * (#B : ℝ) * s := mul_nonneg (mul_nonneg ha0 hb0) hs0
  by_contra! hlt
  set d := (bipEdgeCount G A B : ℝ) - ((#B : ℝ) * s + (#A : ℝ))
  have hd : 0 < d := sub_pos.mpr hlt
  have hE_eq : (bipEdgeCount G A B : ℝ) = (#B : ℝ) * s + (#A : ℝ) + d := by ring
  rw [hE_eq] at hcs
  nlinarith [habs, mul_nonneg (mul_nonneg hb0 hs0) hd.le, mul_nonneg ha0 hd.le, sq_pos_of_pos hd]

end BipartiteCounts

/-! ### 2. Bipartite $(\varepsilon, d)$-Regularity and Second-Moment Degree Bounds -/

section BipartiteRegularity

variable {V : Type*}

/-- `(ε, d)`-regularity of a bipartite pair `(X, Y)` in a graph `G`: for all `X' ⊆ X` and
`Y' ⊆ Y`, `|e_G(X', Y') - d * #X' * #Y'| ≤ ε * #X * #Y`. -/
def IsBipartiteRegular (G : SimpleGraph V) (X Y : Finset V) (ε d : ℝ) : Prop :=
  ∀ X' ⊆ X, ∀ Y' ⊆ Y,
    |(bipEdgeCount G X' Y' : ℝ) - d * (#X' : ℝ) * (#Y' : ℝ)| ≤ ε * (#X : ℝ) * (#Y : ℝ)

/-- Definitional unfolding of `IsBipartiteRegular`. -/
theorem isBipartiteRegular_def (G : SimpleGraph V) (X Y : Finset V) (ε d : ℝ) :
    IsBipartiteRegular G X Y ε d =
      (∀ X' ⊆ X, ∀ Y' ⊆ Y,
        |(bipEdgeCount G X' Y' : ℝ) - d * (#X' : ℝ) * (#Y' : ℝ)| ≤
          ε * (#X : ℝ) * (#Y : ℝ)) := by rfl

/-- Characterization of `IsBipartiteRegular G X Y ε d`. -/
@[simp] theorem isBipartiteRegular_iff {G : SimpleGraph V} {X Y : Finset V} {ε d : ℝ} :
    IsBipartiteRegular G X Y ε d ↔
      ∀ X' ⊆ X, ∀ Y' ⊆ Y,
        |(bipEdgeCount G X' Y' : ℝ) - d * (#X' : ℝ) * (#Y' : ℝ)| ≤
          ε * (#X : ℝ) * (#Y : ℝ) := by rfl

/-- Symmetry of `(ε, d)`-regularity in the vertex sets `X` and `Y`. -/
theorem IsBipartiteRegular.symm {G : SimpleGraph V} {X Y : Finset V} {ε d : ℝ}
    (h : IsBipartiteRegular G X Y ε d) : IsBipartiteRegular G Y X ε d := by
  rw [isBipartiteRegular_iff] at h ⊢
  intro Y' hY' X' hX'
  have h' := h X' hX' Y' hY'
  rw [bipEdgeCount_comm G Y' X']
  calc
    |(bipEdgeCount G X' Y' : ℝ) - d * (#Y' : ℝ) * (#X' : ℝ)|
      = |(bipEdgeCount G X' Y' : ℝ) - d * (#X' : ℝ) * (#Y' : ℝ)| := by ring_nf
    _ ≤ ε * (#X : ℝ) * (#Y : ℝ) := h'
    _ = ε * (#Y : ℝ) * (#X : ℝ) := by ring

/-- Monotonicity of `IsBipartiteRegular` in the error parameter `ε`. -/
theorem IsBipartiteRegular.mono_eps {G : SimpleGraph V} {X Y : Finset V} {ε₁ ε₂ d : ℝ}
    (h : IsBipartiteRegular G X Y ε₁ d) (hε : ε₁ ≤ ε₂) :
    IsBipartiteRegular G X Y ε₂ d := by
  rw [isBipartiteRegular_iff] at h ⊢
  intro X' hX' Y' hY'
  exact (h X' hX' Y' hY').trans (by
    have hXY : 0 ≤ (#X : ℝ) * (#Y : ℝ) := by positivity
    nlinarith)

/-- Density-shift rule: if `G` is `(ε, d)`-regular on `(X, Y)` and `|d - d'| ≤ η`, then `G` is
`(ε + η, d')`-regular on `(X, Y)`. -/
theorem IsBipartiteRegular.density_shift {G : SimpleGraph V} {X Y : Finset V} {ε η d d' : ℝ}
    (h : IsBipartiteRegular G X Y ε d) (hshift : |d - d'| ≤ η) :
    IsBipartiteRegular G X Y (ε + η) d' := by
  rw [isBipartiteRegular_iff] at h ⊢
  intro X' hX' Y' hY'
  have h1 := h X' hX' Y' hY'
  have hX'le : (#X' : ℝ) ≤ (#X : ℝ) := Nat.cast_le.mpr (card_le_card hX')
  have hY'le : (#Y' : ℝ) ≤ (#Y : ℝ) := Nat.cast_le.mpr (card_le_card hY')
  have hnn' : 0 ≤ (#X' : ℝ) * (#Y' : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hprod_le : (#X' : ℝ) * (#Y' : ℝ) ≤ (#X : ℝ) * (#Y : ℝ) :=
    mul_le_mul hX'le hY'le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hη0 : 0 ≤ η := (abs_nonneg _).trans hshift
  have h2 : |(d - d') * ((#X' : ℝ) * (#Y' : ℝ))| ≤ η * ((#X : ℝ) * (#Y : ℝ)) := by
    rw [abs_mul, abs_of_nonneg hnn']
    exact mul_le_mul hshift hprod_le hnn' hη0
  have htri :
      |(bipEdgeCount G X' Y' : ℝ) - d' * (#X' : ℝ) * (#Y' : ℝ)| ≤
        |(bipEdgeCount G X' Y' : ℝ) - d * (#X' : ℝ) * (#Y' : ℝ)| +
          |(d - d') * ((#X' : ℝ) * (#Y' : ℝ))| := by
    have hEq :
        (bipEdgeCount G X' Y' : ℝ) - d' * (#X' : ℝ) * (#Y' : ℝ) =
          ((bipEdgeCount G X' Y' : ℝ) - d * (#X' : ℝ) * (#Y' : ℝ)) +
            (d - d') * ((#X' : ℝ) * (#Y' : ℝ)) := by ring
    rw [hEq]
    exact abs_add_le _ _
  linarith

/-- Union of two edge-disjoint `(ε₁, d₁)`- and `(ε₂, d₂)`-regular graphs is
`(ε₁ + ε₂, d₁ + d₂)`-regular. -/
theorem IsBipartiteRegular.sup_of_disjoint {G₁ G₂ : SimpleGraph V} {X Y : Finset V}
    {ε₁ ε₂ d₁ d₂ : ℝ}
    (hdisj : ∀ x ∈ X, ∀ y ∈ Y, ¬ (G₁.Adj x y ∧ G₂.Adj x y))
    (h₁ : IsBipartiteRegular G₁ X Y ε₁ d₁) (h₂ : IsBipartiteRegular G₂ X Y ε₂ d₂) :
    IsBipartiteRegular (G₁ ⊔ G₂) X Y (ε₁ + ε₂) (d₁ + d₂) := by
  rw [isBipartiteRegular_iff] at h₁ h₂ ⊢
  intro X' hX' Y' hY'
  have hsup := bipEdgeCount_sup_of_disjoint
    (fun x hx y hy ↦ hdisj x (hX' hx) y (hY' hy))
  have hEq :
      (bipEdgeCount (G₁ ⊔ G₂) X' Y' : ℝ) - (d₁ + d₂) * (#X' : ℝ) * (#Y' : ℝ) =
        ((bipEdgeCount G₁ X' Y' : ℝ) - d₁ * (#X' : ℝ) * (#Y' : ℝ)) +
          ((bipEdgeCount G₂ X' Y' : ℝ) - d₂ * (#X' : ℝ) * (#Y' : ℝ)) := by
    rw [hsup, Nat.cast_add]
    ring
  rw [hEq]
  linarith [abs_add_le
    ((bipEdgeCount G₁ X' Y' : ℝ) - d₁ * (#X' : ℝ) * (#Y' : ℝ))
    ((bipEdgeCount G₂ X' Y' : ℝ) - d₂ * (#X' : ℝ) * (#Y' : ℝ)),
    h₁ X' hX' Y' hY', h₂ X' hX' Y' hY']

/-- `ε`-regularity of `(X, Y)` in `G`: existence of `d ∈ [0, 1]` such that `(X, Y)` is
`(ε, d)`-regular. -/
def IsBipartiteEpsRegular (G : SimpleGraph V) (X Y : Finset V) (ε : ℝ) : Prop :=
  ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧ IsBipartiteRegular G X Y ε d

/-- Definitional unfolding of `IsBipartiteEpsRegular`. -/
theorem isBipartiteEpsRegular_def (G : SimpleGraph V) (X Y : Finset V) (ε : ℝ) :
    IsBipartiteEpsRegular G X Y ε =
      (∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧ IsBipartiteRegular G X Y ε d) := by rfl

/-- Characterization of `IsBipartiteEpsRegular G X Y ε`. -/
@[simp] theorem isBipartiteEpsRegular_iff {G : SimpleGraph V} {X Y : Finset V} {ε : ℝ} :
    IsBipartiteEpsRegular G X Y ε ↔
      ∃ d : ℝ, 0 ≤ d ∧ d ≤ 1 ∧ IsBipartiteRegular G X Y ε d := by rfl

/-- Symmetry of `IsBipartiteEpsRegular` in `X` and `Y`. -/
theorem IsBipartiteEpsRegular.symm {G : SimpleGraph V} {X Y : Finset V} {ε : ℝ}
    (h : IsBipartiteEpsRegular G X Y ε) : IsBipartiteEpsRegular G Y X ε := by
  rcases isBipartiteEpsRegular_iff.mp h with ⟨d, hd0, hd1, hreg⟩
  exact isBipartiteEpsRegular_iff.mpr ⟨d, hd0, hd1, hreg.symm⟩

/-- Monotonicity of `IsBipartiteEpsRegular` in `ε`. -/
theorem IsBipartiteEpsRegular.mono_eps {G : SimpleGraph V} {X Y : Finset V} {ε₁ ε₂ : ℝ}
    (h : IsBipartiteEpsRegular G X Y ε₁) (hε : ε₁ ≤ ε₂) :
    IsBipartiteEpsRegular G X Y ε₂ := by
  rcases isBipartiteEpsRegular_iff.mp h with ⟨d, hd0, hd1, hreg⟩
  exact isBipartiteEpsRegular_iff.mpr ⟨d, hd0, hd1, hreg.mono_eps hε⟩

/-- Second-moment upper bound on degrees from `Y` into `X` in an `(ε, d)`-regular bipartite
graph with `d ∈ [0, 1]`. -/
theorem sum_sq_bipEdgeCount_singleton_le_of_regular {G : SimpleGraph V} {X Y : Finset V}
    {ε d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hreg : IsBipartiteRegular G X Y ε d) :
    (∑ y ∈ Y, (bipEdgeCount G X {y} : ℝ) ^ 2) ≤ (d ^ 2 + 2 * ε) * (#X : ℝ) ^ 2 * (#Y : ℝ) := by
  classical
  rw [isBipartiteRegular_iff] at hreg
  have hεXY : 0 ≤ ε * (#X : ℝ) * (#Y : ℝ) := by
    have h0 := hreg ∅ (empty_subset X) ∅ (empty_subset Y)
    simpa using (abs_nonneg _).trans h0
  let N_Y : V → Finset V := fun x ↦ Y.filter (G.Adj x)
  have hident :
      (∑ y ∈ Y, (bipEdgeCount G X {y}) ^ 2 : ℕ) = ∑ x ∈ X, bipEdgeCount G X (N_Y x) := by
    have hrhs : ∀ x ∈ X,
        bipEdgeCount G X (N_Y x) =
          ∑ y ∈ Y, if G.Adj x y then bipEdgeCount G X {y} else 0 := by
      intro x _
      rw [bipEdgeCount_sum_right G X (N_Y x), sum_filter]
    rw [sum_congr rfl hrhs, sum_comm]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [← sum_filter, sum_const, smul_eq_mul, sq]
    congr 1
    exact bipEdgeCount_singleton_right G X y
  have hidentR :
      (∑ y ∈ Y, (bipEdgeCount G X {y} : ℝ) ^ 2) = ∑ x ∈ X, (bipEdgeCount G X (N_Y x) : ℝ) := by
    exact_mod_cast hident
  rw [hidentR]
  have hstep1 : ∀ x ∈ X,
      (bipEdgeCount G X (N_Y x) : ℝ) ≤
        d * (#X : ℝ) * (#(N_Y x) : ℝ) + ε * (#X : ℝ) * (#Y : ℝ) := by
    intro x _
    have h := (abs_le.mp (hreg X Subset.rfl (N_Y x) (filter_subset _ Y))).2
    linarith
  have hsumN : (∑ x ∈ X, (#(N_Y x) : ℝ)) = (bipEdgeCount G X Y : ℝ) := by
    have hN : bipEdgeCount G X Y = ∑ x ∈ X, #(N_Y x) := by
      rw [bipEdgeCount_sum_left]
      exact sum_congr rfl fun x _ ↦ bipEdgeCount_singleton_left G x Y
    exact_mod_cast hN.symm
  have hXY_up :
      (bipEdgeCount G X Y : ℝ) ≤ d * (#X : ℝ) * (#Y : ℝ) + ε * (#X : ℝ) * (#Y : ℝ) := by
    have h := (abs_le.mp (hreg X Subset.rfl Y Subset.rfl)).2
    linarith
  calc
    ∑ x ∈ X, (bipEdgeCount G X (N_Y x) : ℝ)
      ≤ ∑ x ∈ X, (d * (#X : ℝ) * (#(N_Y x) : ℝ) + ε * (#X : ℝ) * (#Y : ℝ)) :=
        sum_le_sum hstep1
    _ = d * (#X : ℝ) * (∑ x ∈ X, (#(N_Y x) : ℝ)) + (#X : ℝ) * (ε * (#X : ℝ) * (#Y : ℝ)) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ = d * (#X : ℝ) * (bipEdgeCount G X Y : ℝ) + ε * (#X : ℝ) ^ 2 * (#Y : ℝ) := by
        rw [hsumN]; ring
    _ ≤ d * (#X : ℝ) * (d * (#X : ℝ) * (#Y : ℝ) + ε * (#X : ℝ) * (#Y : ℝ)) +
          ε * (#X : ℝ) ^ 2 * (#Y : ℝ) := by
        have hdX : 0 ≤ d * (#X : ℝ) := mul_nonneg hd0 (Nat.cast_nonneg _)
        linarith [mul_le_mul_of_nonneg_left hXY_up hdX]
    _ = (d ^ 2 + (1 + d) * ε) * (#X : ℝ) ^ 2 * (#Y : ℝ) := by ring
    _ ≤ (d ^ 2 + 2 * ε) * (#X : ℝ) ^ 2 * (#Y : ℝ) := by
        have hεX2Y : 0 ≤ ε * (#X : ℝ) ^ 2 * (#Y : ℝ) := by
          have : ε * (#X : ℝ) ^ 2 * (#Y : ℝ) = (#X : ℝ) * (ε * (#X : ℝ) * (#Y : ℝ)) := by ring
          rw [this]
          exact mul_nonneg (Nat.cast_nonneg _) hεXY
        nlinarith

/-- Second-moment upper bound on degrees in an `(ε, 1 / ℓ)`-regular bipartite graph (`1 ≤ ℓ`). -/
theorem sum_sq_bipEdgeCount_singleton_le {G : SimpleGraph V} {X Y : Finset V} {ε : ℝ} {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hreg : IsBipartiteRegular G X Y ε (1 / (ℓ : ℝ))) :
    (∑ y ∈ Y, (bipEdgeCount G X {y} : ℝ) ^ 2) ≤
      (1 / (ℓ : ℝ) ^ 2 + 2 * ε) * (#X : ℝ) ^ 2 * (#Y : ℝ) := by
  have hd0 : 0 ≤ (1 : ℝ) / (ℓ : ℝ) := by positivity
  have hd1 : (1 : ℝ) / (ℓ : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hℓ) (by positivity)
  simpa [one_div, inv_pow] using sum_sq_bipEdgeCount_singleton_le_of_regular hd0 hd1 hreg

end BipartiteRegularity

end Papers.arxiv_2608_24740
