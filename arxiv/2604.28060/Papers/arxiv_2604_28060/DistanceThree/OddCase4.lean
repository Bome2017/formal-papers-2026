module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen He, Nika Salia, Casey Tompkins, Xiutao
   Zhu, "Turán-Type Extremal Results for Distance-$k$ Graphs", arXiv:2604.28060,
   https://arxiv.org/abs/2604.28060. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_28060.DistanceThree.OddBasic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Triangle-Free Distance-Three Graphs: Odd Order, Case 4 (`|X₃| = 0`, some `|Yᵢ| = 0`)

Eliminates Case 4 (`Odd n`, `n ≥ 19`, `|X₃| = 0`, and `|Y₁| = 0 ∨ |Y₂| = 0 ∨ |Y₃| = 0`) in the
proof of the Turán upper bound for triangle-free distance-three graphs under standard Lean axioms:

- **Shared extremal elimination** (`odd_case4_extremal_XY_contradiction`): shows no shortest
  `v`–`u` path `v - w₁ - w₂ - u` can simultaneously satisfy `|X_{w₂}| = (n - 5) / 2` and
  `|Y_{w₁}| = (n - 5) / 2`, as every `x ∈ X \ {v}` and `y ∈ Y \ {u}` would be adjacent to `w₃`.
- **Subcase 4a (`|Y₃| = 0`)**: forces `|X₂| = 0`, `|X₁| = (n - 5) / 2`, `ℓ = 2`, `|Y₁| = 0`, and
  `|Y₂| = (n - 5) / 2`, reducing to the shared extremal contradiction via `claim_odd2`.
- **Subcase 4b (`|Y₁| = 0`, and symmetrically `|Y₂| = 0`)**: analyzes `ℓ = 0`, `ℓ = 1`, and
  `ℓ = 2`, using `(v, u, v₁, v₂, v₃) ↔ (u, v, v₃, v₂, v₁)` symmetry and the three shortest
  `u'`–`x₁` path configurations in the `ℓ = 2` case.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2604_28060

/-! ## Section 1: Partition, Distance, and Counting Helpers -/

private theorem card_part3_odd {V : Type*} [Fintype V] [DecidableEq V] {X Y : Finset V}
    {v₁ v₂ v₃ : V} (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ) : #X + #Y + 3 = Fintype.card V := by
  have hc := congrArg Finset.card hcov
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hXV, hYV⟩),
    Finset.card_union_of_disjoint hXY, Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_pair h23, Finset.card_univ] at hc
  omega

private theorem card_inter_le_half_sub_five {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {v u v₁ v₂ v₃ w : V}
    (hvX : v ∈ H.neighborFinset u) (hYV : Disjoint (H.neighborFinset v) {v₁, v₂, v₃})
    (hw : w ∈ ({v₁, v₂, v₃} : Finset V))
    (hXcard : #(H.neighborFinset u) = (Fintype.card V - 3) / 2) :
    H.neighborFinset w ∩ H.neighborFinset u ⊆ (H.neighborFinset u).erase v ∧
      #(H.neighborFinset w ∩ H.neighborFinset u) ≤ (Fintype.card V - 5) / 2 := by
  have hsub : H.neighborFinset w ∩ H.neighborFinset u ⊆ (H.neighborFinset u).erase v := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ Finset.disjoint_left.mp hYV
      ((H.mem_neighborFinset v w).mpr
        (heq ▸ (H.mem_neighborFinset w x).mp (mem_inter.mp hx).1).symm)
      hw, (mem_inter.mp hx).2⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hvX, hXcard] at hc
  exact ⟨hsub, by omega⟩

private theorem remEdges_swap_13 {V : Type*} (H : SimpleGraph V) [DecidableRel H.Adj]
    (v₁ v₂ v₃ : V) : remEdges H v₃ v₂ v₁ = remEdges H v₁ v₂ v₃ := by
  simp only [remEdges_def, H.adj_comm v₃ v₂, H.adj_comm v₃ v₁, H.adj_comm v₂ v₁]
  omega

private theorem exists_common_nbr_of_edist_le_two {V : Type*} {G : SimpleGraph V} {a b : V}
    (hne : a ≠ b) (hna : ¬ G.Adj a b) (hle : G.edist a b ≤ 2) :
    ∃ z : V, G.Adj a z ∧ G.Adj z b := by
  have h2 : G.edist a b = 2 := by
    cases hed : G.edist a b with
    | top => rw [hed] at hle; exact absurd hle (by decide)
    | coe k =>
      have hne0 : k ≠ 0 := fun h ↦ hne (SimpleGraph.edist_eq_zero_iff.mp (by rw [hed, h]; rfl))
      have hne1 : k ≠ 1 := fun h ↦ hna (SimpleGraph.edist_eq_one_iff_adj.mp (by rw [hed, h]; rfl))
      rw [hed] at hle
      have hk : k ≤ 2 := by exact_mod_cast hle
      exact_mod_cast (show k = 2 by omega)
  obtain ⟨_, _, ⟨z, haz, hbz⟩⟩ := SimpleGraph.edist_eq_two_iff.mp h2
  exact ⟨z, haz, hbz.symm⟩

private theorem edist_le_three_of_adj3 {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) : G.edist a d ≤ 3 := by
  simpa using (SimpleGraph.Walk.cons h1 (.cons h2 (.cons h3 .nil))).edist_le

private theorem edist_le_two_of_le_three_of_not_adj3 {V : Type*} {G : SimpleGraph V} {a b : V}
    (hle : G.edist a b ≤ 3) (hn3 : ¬ (G.distGraph 3).Adj a b) : G.edist a b ≤ 2 := by
  cases hed : G.edist a b with
  | top => rw [hed] at hle; exact absurd hle (by decide)
  | coe k =>
    rw [hed] at hle
    have hk : k ≤ 3 := by exact_mod_cast hle
    have hne3 : k ≠ 3 := fun h ↦ by
      have h3 : G.edist a b = 3 := by rw [hed, h]; rfl
      exact hn3 (SimpleGraph.distGraph_adj.mpr ⟨ne_of_edist_eq_three h3, h3⟩)
    exact_mod_cast (show k ≤ 2 by omega)

private theorem adj_distGraph_three_of_le_three_not_le_two {V : Type*} {G : SimpleGraph V}
    {a b : V} (hle : G.edist a b ≤ 3) (hgt : ¬ G.edist a b ≤ 2) : (G.distGraph 3).Adj a b := by
  have h3 : G.edist a b = 3 := by
    cases hed : G.edist a b with
    | top => rw [hed] at hle; exact absurd hle (by decide)
    | coe k =>
      rw [hed] at hle hgt
      have hk : k ≤ 3 := by exact_mod_cast hle
      have hk2 : ¬ k ≤ 2 := fun h ↦ hgt (by exact_mod_cast h)
      exact_mod_cast (show k = 3 by omega)
  exact SimpleGraph.distGraph_adj.mpr ⟨ne_of_edist_eq_three h3, h3⟩

private theorem nat_mul_min_nonpos (c : ℕ) (a : ℤ) : (c : ℤ) * min a 0 ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg c) (min_le_right a 0)

private theorem nat_mul_min_le_of_pos {c : ℕ} (hc : 1 ≤ c) (a : ℤ) : (c : ℤ) * min a 0 ≤ a :=
  (mul_le_mul_of_nonpos_right (by exact_mod_cast hc : (1 : ℤ) ≤ c) (min_le_right a 0)).trans
    (by simp)

private theorem nbhdMask_eq_empty {V : Type*} {H : SimpleGraph V} [DecidableRel H.Adj]
    {v₁ v₂ v₃ w : V} (h1 : ¬ H.Adj w v₁) (h2 : ¬ H.Adj w v₂) (h3 : ¬ H.Adj w v₃) :
    nbhdMask H v₁ v₂ v₃ w = ∅ := by
  ext i; fin_cases i <;> simp [mem_nbhdMask, h1, h2, h3]

private theorem nbhdMask_eq_singleton_one {V : Type*} {H : SimpleGraph V} [DecidableRel H.Adj]
    {v₁ v₂ v₃ w : V} (h1 : ¬ H.Adj w v₁) (h2 : H.Adj w v₂) (h3 : ¬ H.Adj w v₃) :
    nbhdMask H v₁ v₂ v₃ w = {1} := by
  ext i; fin_cases i <;> simp [mem_nbhdMask, h1, h2, h3]

private theorem nbhdMask_eq_singleton_two {V : Type*} {H : SimpleGraph V} [DecidableRel H.Adj]
    {v₁ v₂ v₃ w : V} (h1 : ¬ H.Adj w v₁) (h2 : ¬ H.Adj w v₂) (h3 : H.Adj w v₃) :
    nbhdMask H v₁ v₂ v₃ w = {2} := by
  ext i; fin_cases i <;> simp [mem_nbhdMask, h1, h2, h3]

private theorem odd_part_basics {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel (G.distGraph 3).Adj] {v u : V}
    (hcf : (G.distGraph 3).CliqueFree 3) (hn : 19 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset)
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (hXcard : #((G.distGraph 3).neighborFinset u) = (Fintype.card V - 3) / 2)
    (hYcard : #((G.distGraph 3).neighborFinset v) = (Fintype.card V - 3) / 2) :
    (G.distGraph 3).Adj v u ∧ v ∈ (G.distGraph 3).neighborFinset u ∧
      Disjoint ((G.distGraph 3).neighborFinset u) ((G.distGraph 3).neighborFinset v) ∧
      (∀ x₁ ∈ (G.distGraph 3).neighborFinset u, ∀ x₂ ∈ (G.distGraph 3).neighborFinset u,
        ¬ (G.distGraph 3).Adj x₁ x₂) ∧
      (∀ y₁ ∈ (G.distGraph 3).neighborFinset v, ∀ y₂ ∈ (G.distGraph 3).neighborFinset v,
        ¬ (G.distGraph 3).Adj y₁ y₂) ∧
      (∀ y ∈ (G.distGraph 3).neighborFinset v,
        (G.distGraph 3).degree y ≤ #((G.distGraph 3).neighborFinset u)) ∧
      (∀ x ∈ (G.distGraph 3).neighborFinset u,
        (G.distGraph 3).degree x ≤ #((G.distGraph 3).neighborFinset v)) := by
  have hvu : (G.distGraph 3).Adj v u := ((G.distGraph 3).mem_neighborFinset v u).mp huY
  refine ⟨hvu, ((G.distGraph 3).mem_neighborFinset u v).mpr hvu.symm,
    disjoint_neighborFinset_of_cliqueFree_three hcf hvu,
    neighborFinset_indep_of_cliqueFree_three hcf u,
    neighborFinset_indep_of_cliqueFree_three hcf v,
    fun y _ ↦ by have := deg_distGraph_three_le_half_sub_three_of_odd G hn hodd hcf he y; omega,
    fun x _ ↦ by have := deg_distGraph_three_le_half_sub_three_of_odd G hn hodd hcf he x; omega⟩

private theorem claim_2_1_odd_Y_red {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {X Y : Finset V} {v₁ v₂ v₃ : V}
    (hcf : H.CliqueFree 3) (hn : 3 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #H.edgeFinset)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂)
    (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂)
    (hXcard : #X = (Fintype.card V - 3) / 2) (hYcard : #Y = (Fintype.card V - 3) / 2)
    (hYdeg : ∀ y ∈ Y, H.degree y ≤ #X) :
    (((Fintype.card V - 1) / 2 : ℕ) : ℤ) ≤
      (countExact H Y v₁ v₂ v₃ {0, 1} : ℤ) *
        min (-((#((H.neighborFinset v₁ ∩ X) ∪ (H.neighborFinset v₂ ∩ X)) : ℤ)) + 2) 0 +
      (countExact H Y v₁ v₂ v₃ {0} : ℤ) * min (-((#(H.neighborFinset v₁ ∩ X) : ℤ)) + 1) 0 +
      (countExact H Y v₁ v₂ v₃ {1} : ℤ) * min (-((#(H.neighborFinset v₂ ∩ X) : ℤ)) + 1) 0 +
      (#(H.neighborFinset v₁ ∩ X) : ℤ) + (#(H.neighborFinset v₂ ∩ X) : ℤ) +
      (#(H.neighborFinset v₃ ∩ X) : ℤ) + (remEdges H v₁ v₂ v₃ : ℤ) := by
  have h := claim_2_1_odd_Y H hcf hn hodd he h12 h13 h23 hXY hXV hYV hcov hXind hYind
    hXcard hYcard hYdeg
  have h1 := nat_mul_min_nonpos (countExact H Y v₁ v₂ v₃ {0, 1, 2})
    (-((#((H.neighborFinset v₁ ∩ X) ∪ (H.neighborFinset v₂ ∩ X) ∪
      (H.neighborFinset v₃ ∩ X)) : ℤ)) + 3)
  have h2 := nat_mul_min_nonpos (countExact H Y v₁ v₂ v₃ {0, 2})
    (-((#((H.neighborFinset v₁ ∩ X) ∪ (H.neighborFinset v₃ ∩ X)) : ℤ)) + 2)
  have h3 := nat_mul_min_nonpos (countExact H Y v₁ v₂ v₃ {1, 2})
    (-((#((H.neighborFinset v₂ ∩ X) ∪ (H.neighborFinset v₃ ∩ X)) : ℤ)) + 2)
  have h4 := nat_mul_min_nonpos (countExact H Y v₁ v₂ v₃ {2})
    (-((#(H.neighborFinset v₃ ∩ X) : ℤ)) + 1)
  linarith

private theorem claim_2_1_Y_with_deficit_drop {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {X Y : Finset V} {v₁ v₂ v₃ : V}
    (hcf : H.CliqueFree 3) (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂)
    (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂)
    (hYdeg : ∀ y ∈ Y, H.degree y ≤ #X) {y₀ : V} (hy₀ : y₀ ∈ Y) (d : ℕ)
    (hdef : (H.degree y₀ : ℤ) + d ≤ (#X : ℤ) +
      claimBound (H.neighborFinset v₁ ∩ X) (H.neighborFinset v₂ ∩ X)
        (H.neighborFinset v₃ ∩ X) (nbhdMask H v₁ v₂ v₃ y₀)) :
    (#H.edgeFinset : ℤ) + d ≤ (#Y : ℤ) * (#X : ℤ) + (#(H.neighborFinset v₁ ∩ X) : ℤ) +
      (#(H.neighborFinset v₂ ∩ X) : ℤ) + (#(H.neighborFinset v₃ ∩ X) : ℤ) +
      (remEdges H v₁ v₂ v₃ : ℤ) := by
  have h := claim_2_1_Y_with_deficit H hcf h12 h13 h23 hXY hXV hYV hcov hXind hYind hYdeg
    hy₀ d hdef
  have h1 := nat_mul_min_nonpos (countExact H Y v₁ v₂ v₃ {0, 1, 2})
    (-((#((H.neighborFinset v₁ ∩ X) ∪ (H.neighborFinset v₂ ∩ X) ∪
      (H.neighborFinset v₃ ∩ X)) : ℤ)) + 3)
  have h2 := nat_mul_min_nonpos (countExact H Y v₁ v₂ v₃ {0, 1})
    (-((#((H.neighborFinset v₁ ∩ X) ∪ (H.neighborFinset v₂ ∩ X)) : ℤ)) + 2)
  have h3 := nat_mul_min_nonpos (countExact H Y v₁ v₂ v₃ {0, 2})
    (-((#((H.neighborFinset v₁ ∩ X) ∪ (H.neighborFinset v₃ ∩ X)) : ℤ)) + 2)
  have h4 := nat_mul_min_nonpos (countExact H Y v₁ v₂ v₃ {1, 2})
    (-((#((H.neighborFinset v₂ ∩ X) ∪ (H.neighborFinset v₃ ∩ X)) : ℤ)) + 2)
  have h5 := nat_mul_min_nonpos (countExact H Y v₁ v₂ v₃ {0})
    (-((#(H.neighborFinset v₁ ∩ X) : ℤ)) + 1)
  have h6 := nat_mul_min_nonpos (countExact H Y v₁ v₂ v₃ {1})
    (-((#(H.neighborFinset v₂ ∩ X) : ℤ)) + 1)
  have h7 := nat_mul_min_nonpos (countExact H Y v₁ v₂ v₃ {2})
    (-((#(H.neighborFinset v₃ ∩ X) : ℤ)) + 1)
  linarith

private theorem card_inter_eq_sum_countExact_zero_one {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {S : Finset V} (v₁ v₂ v₃ : V)
    (hS3 : #(H.neighborFinset v₃ ∩ S) = 0) :
    #(H.neighborFinset v₁ ∩ S) =
        countExact H S v₁ v₂ v₃ {0, 1} + countExact H S v₁ v₂ v₃ {0} ∧
      #(H.neighborFinset v₂ ∩ S) =
        countExact H S v₁ v₂ v₃ {0, 1} + countExact H S v₁ v₂ v₃ {1} := by
  have hn3 : ∀ x ∈ S, ¬ H.Adj x v₃ := fun x hx h ↦ by
    have := Finset.card_pos.mpr ⟨x, mem_inter.mpr ⟨(H.mem_neighborFinset v₃ x).mpr h.symm, hx⟩⟩
    omega
  have hdisj01 : Disjoint (S.filter fun x ↦ nbhdMask H v₁ v₂ v₃ x = {0, 1})
      (S.filter fun x ↦ nbhdMask H v₁ v₂ v₃ x = {0}) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦
      absurd ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2) (by decide)
  have hdisj10 : Disjoint (S.filter fun x ↦ nbhdMask H v₁ v₂ v₃ x = {0, 1})
      (S.filter fun x ↦ nbhdMask H v₁ v₂ v₃ x = {1}) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦
      absurd ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2) (by decide)
  have h1eq : H.neighborFinset v₁ ∩ S =
      (S.filter fun x ↦ nbhdMask H v₁ v₂ v₃ x = {0, 1}) ∪
      (S.filter fun x ↦ nbhdMask H v₁ v₂ v₃ x = {0}) := by
    ext x
    simp only [mem_inter, SimpleGraph.mem_neighborFinset, mem_union, Finset.mem_filter]
    refine ⟨fun ⟨hv1x, hxS⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hv2x : H.Adj x v₂
      · left; refine ⟨hxS, ?_⟩
        ext i; fin_cases i <;> simp [mem_nbhdMask, hv1x.symm, hv2x, hn3 x hxS]
      · right; refine ⟨hxS, ?_⟩
        ext i; fin_cases i <;> simp [mem_nbhdMask, hv1x.symm, hv2x, hn3 x hxS]
    · rcases h with ⟨hxS, hm⟩ | ⟨hxS, hm⟩
      · exact ⟨(mem_nbhdMask.mp (by rw [hm]; decide : (0 : Fin 3) ∈ _)).symm, hxS⟩
      · exact ⟨(mem_nbhdMask.mp (by rw [hm]; decide : (0 : Fin 3) ∈ _)).symm, hxS⟩
  have h2eq : H.neighborFinset v₂ ∩ S =
      (S.filter fun x ↦ nbhdMask H v₁ v₂ v₃ x = {0, 1}) ∪
      (S.filter fun x ↦ nbhdMask H v₁ v₂ v₃ x = {1}) := by
    ext x
    simp only [mem_inter, SimpleGraph.mem_neighborFinset, mem_union, Finset.mem_filter]
    refine ⟨fun ⟨hv2x, hxS⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hv1x : H.Adj x v₁
      · left; refine ⟨hxS, ?_⟩
        ext i; fin_cases i <;> simp [mem_nbhdMask, hv1x, hv2x.symm, hn3 x hxS]
      · right; refine ⟨hxS, ?_⟩
        ext i; fin_cases i <;> simp [mem_nbhdMask, hv1x, hv2x.symm, hn3 x hxS]
    · rcases h with ⟨hxS, hm⟩ | ⟨hxS, hm⟩
      · exact ⟨(mem_nbhdMask.mp (by rw [hm]; decide : (1 : Fin 3) ∈ _)).symm, hxS⟩
      · exact ⟨(mem_nbhdMask.mp (by rw [hm]; decide : (1 : Fin 3) ∈ _)).symm, hxS⟩
  rw [countExact_def, countExact_def, countExact_def,
    ← Finset.card_union_of_disjoint hdisj01, ← h1eq,
    ← Finset.card_union_of_disjoint hdisj10, ← h2eq]
  exact ⟨rfl, rfl⟩

/-! ## Section 2: Shared Extremal Contradiction (`|X_{w₂}| = |Y_{w₁}| = (n - 5) / 2`) -/

private theorem odd_case4_extremal_XY_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u w₁ w₂ w₃ : V}
    (hcf : (G.distGraph 3).CliqueFree 3) (hn : 19 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset)
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (hXcard : #((G.distGraph 3).neighborFinset u) = (Fintype.card V - 3) / 2)
    (hYcard : #((G.distGraph 3).neighborFinset v) = (Fintype.card V - 3) / 2)
    (hw12 : w₁ ≠ w₂) (hw13 : w₁ ≠ w₃) (hw23 : w₂ ≠ w₃)
    (hXV : Disjoint ((G.distGraph 3).neighborFinset u) {w₁, w₂, w₃})
    (hYV : Disjoint ((G.distGraph 3).neighborFinset v) {w₁, w₂, w₃})
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {w₁, w₂, w₃} = Finset.univ)
    (hvw1 : G.Adj v w₁) (hw1w2 : G.Adj w₁ w₂) (hw2u : G.Adj w₂ u)
    (hXw2 : #((G.distGraph 3).neighborFinset w₂ ∩ (G.distGraph 3).neighborFinset u) =
      (Fintype.card V - 5) / 2)
    (hYw1 : #((G.distGraph 3).neighborFinset w₁ ∩ (G.distGraph 3).neighborFinset v) =
      (Fintype.card V - 5) / 2) : False := by
  obtain ⟨_, hvX, hXY, hXind, hYind, _, _⟩ :=
    odd_part_basics G hcf hn hodd he huY hXcard hYcard
  set X := (G.distGraph 3).neighborFinset u
  set Y := (G.distGraph 3).neighborFinset v
  obtain ⟨_, _, ⟨v', hv'X, hvv', _, _, hv'w3⟩, ⟨u', hu'Y, huu', _, _, hu'w3⟩, _, _, _, _, _, _⟩ :=
    claim_odd2 G hcf hn hodd he huY hXcard hYcard hcov hvw1 hw2u
  have hXw2_eq : (G.distGraph 3).neighborFinset w₂ ∩ X = X.erase v := by
    have ⟨hsub, _⟩ := card_inter_le_half_sub_five (G.distGraph 3) hvX hYV (by simp : w₂ ∈ _) hXcard
    exact Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_erase_of_mem hvX, hXcard, hXw2]; omega)
  have hYw1_eq : (G.distGraph 3).neighborFinset w₁ ∩ Y = Y.erase u := by
    have ⟨hsub, _⟩ := card_inter_le_half_sub_five (G.distGraph 3) huY hXV (by simp : w₁ ∈ _) hYcard
    exact Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_erase_of_mem huY, hYcard, hYw1]; omega)
  have hw2_x : ∀ x ∈ X.erase v, (G.distGraph 3).Adj w₂ x := fun x hx ↦
    ((G.distGraph 3).mem_neighborFinset w₂ x).mp (mem_inter.mp (hXw2_eq ▸ hx)).1
  have hw1_y : ∀ y ∈ Y.erase u, (G.distGraph 3).Adj w₁ y := fun y hy ↦
    ((G.distGraph 3).mem_neighborFinset w₁ y).mp (mem_inter.mp (hYw1_eq ▸ hy)).1
  have hnw2w3 : ¬ G.Adj w₂ w₃ := fun h ↦
    not_adj_distGraph_three_of_common_adj h hv'w3.symm
      (hw2_x v' (Finset.mem_erase.mpr ⟨hvv'.ne.symm, hv'X⟩))
  have hnw1w3 : ¬ G.Adj w₁ w₃ := fun h ↦
    not_adj_distGraph_three_of_common_adj h hu'w3.symm
      (hw1_y u' (Finset.mem_erase.mpr ⟨huu'.ne.symm, hu'Y⟩))
  have hNw1 : ∀ z, G.Adj w₁ z → z = v ∨ z = w₂ := fun z hz ↦ by
    have hm : z ∈ X ∪ Y ∪ {w₁, w₂, w₃} := hcov ▸ Finset.mem_univ z
    simp only [mem_union, mem_insert, mem_singleton] at hm
    rcases hm with (hX | hY) | (h1 | h2 | h3)
    · by_cases hzv : z = v
      · left; exact hzv
      · exact absurd (hw2_x z (Finset.mem_erase.mpr ⟨hzv, hX⟩))
          (not_adj_distGraph_three_of_common_adj hw1w2.symm hz)
    · exact absurd (((G.distGraph 3).mem_neighborFinset v z).mp hY)
        (not_adj_distGraph_three_of_common_adj hvw1 hz)
    · exact absurd h1 hz.ne.symm
    · right; exact h2
    · exact absurd (h3 ▸ hz) hnw1w3
  have hNw2 : ∀ z, G.Adj w₂ z → z = u ∨ z = w₁ := fun z hz ↦ by
    have hm : z ∈ X ∪ Y ∪ {w₁, w₂, w₃} := hcov ▸ Finset.mem_univ z
    simp only [mem_union, mem_insert, mem_singleton] at hm
    rcases hm with (hX | hY) | (h1 | h2 | h3)
    · exact absurd (((G.distGraph 3).mem_neighborFinset u z).mp hX)
        (not_adj_distGraph_three_of_common_adj hw2u.symm hz)
    · by_cases hzu : z = u
      · left; exact hzu
      · exact absurd (hw1_y z (Finset.mem_erase.mpr ⟨hzu, hY⟩))
          (not_adj_distGraph_three_of_common_adj hw1w2 hz)
    · right; exact h1
    · exact absurd h2 hz.ne.symm
    · exact absurd (h3 ▸ hz) hnw2w3
  have hv_allX : ∀ x ∈ X.erase v, G.Adj v x := fun x hx ↦ by
    obtain ⟨p, q, hw2p, hpq, hqx, _, hw2q2, hpx2, _⟩ :=
      exists_path_of_edist_eq_three (SimpleGraph.distGraph_adj.mp (hw2_x x hx)).2
    have hpw1 : p = w₁ := (hNw2 p hw2p).resolve_left fun hpu ↦
      not_adj_distGraph_three_of_edist_le_two (by rw [← hpu, hpx2])
        (((G.distGraph 3).mem_neighborFinset u x).mp (Finset.mem_erase.mp hx).2)
    have hqv : q = v := (hNw1 q (hpw1 ▸ hpq)).resolve_right fun hqw2 ↦ by
      rw [hqw2, SimpleGraph.edist_self] at hw2q2; exact absurd hw2q2 (by decide)
    exact hqv ▸ hqx
  have hu_allY : ∀ y ∈ Y.erase u, G.Adj u y := fun y hy ↦ by
    obtain ⟨p, q, hw1p, hpq, hqy, _, hw1q2, hpy2, _⟩ :=
      exists_path_of_edist_eq_three (SimpleGraph.distGraph_adj.mp (hw1_y y hy)).2
    have hpw2 : p = w₂ := (hNw1 p hw1p).resolve_left fun hpv ↦
      not_adj_distGraph_three_of_edist_le_two (by rw [← hpv, hpy2])
        (((G.distGraph 3).mem_neighborFinset v y).mp (Finset.mem_erase.mp hy).2)
    have hqu : q = u := (hNw2 q (hpw2 ▸ hpq)).resolve_right fun hqw1 ↦ by
      rw [hqw1, SimpleGraph.edist_self] at hw1q2; exact absurd hw1q2 (by decide)
    exact hqu ▸ hqy
  have hx_w3 : ∀ x ∈ X.erase v, G.Adj x w₃ := fun x hx ↦ by
    have hxu : (G.distGraph 3).Adj x u :=
      (((G.distGraph 3).mem_neighborFinset u x).mp (Finset.mem_erase.mp hx).2).symm
    obtain ⟨p, _, hxp, _, _, _, _, hpu2, _⟩ :=
      exists_path_of_edist_eq_three (SimpleGraph.distGraph_adj.mp hxu).2
    have hm : p ∈ X ∪ Y ∪ {w₁, w₂, w₃} := hcov ▸ Finset.mem_univ p
    simp only [mem_union, mem_insert, mem_singleton] at hm
    rcases hm with (hX | hY) | (h1 | h2 | h3)
    · exact absurd (((G.distGraph 3).mem_neighborFinset u p).mp hX)
        (not_adj_distGraph_three_of_edist_le_two (by rw [SimpleGraph.edist_comm, hpu2]))
    · exact absurd (((G.distGraph 3).mem_neighborFinset v p).mp hY)
        (not_adj_distGraph_three_of_common_adj (hv_allX x hx) hxp)
    · rcases hNw1 x (h1 ▸ hxp).symm with hxv | hxw2
      · exact absurd hxv (Finset.mem_erase.mp hx).1
      · exact False.elim (Finset.disjoint_left.mp hXV (Finset.mem_erase.mp hx).2 (by simp [hxw2]))
    · exact absurd (hw2_x x hx) (not_adj_distGraph_three_of_adj (h2 ▸ hxp).symm)
    · exact h3 ▸ hxp
  have hy_w3 : ∀ y ∈ Y.erase u, G.Adj y w₃ := fun y hy ↦ by
    have hyv : (G.distGraph 3).Adj y v :=
      (((G.distGraph 3).mem_neighborFinset v y).mp (Finset.mem_erase.mp hy).2).symm
    obtain ⟨p, _, hyp, _, _, _, _, hpv2, _⟩ :=
      exists_path_of_edist_eq_three (SimpleGraph.distGraph_adj.mp hyv).2
    have hm : p ∈ X ∪ Y ∪ {w₁, w₂, w₃} := hcov ▸ Finset.mem_univ p
    simp only [mem_union, mem_insert, mem_singleton] at hm
    rcases hm with (hX | hY) | (h1 | h2 | h3)
    · exact absurd (((G.distGraph 3).mem_neighborFinset u p).mp hX)
        (not_adj_distGraph_three_of_common_adj (hu_allY y hy) hyp)
    · exact absurd (((G.distGraph 3).mem_neighborFinset v p).mp hY)
        (not_adj_distGraph_three_of_edist_le_two (by rw [SimpleGraph.edist_comm, hpv2]))
    · exact absurd (hw1_y y hy) (not_adj_distGraph_three_of_adj (h1 ▸ hyp).symm)
    · rcases hNw2 y (h2 ▸ hyp).symm with hyu | hyw1
      · exact absurd hyu (Finset.mem_erase.mp hy).1
      · exact False.elim (Finset.disjoint_left.mp hYV (Finset.mem_erase.mp hy).2 (by simp [hyw1]))
    · exact h3 ▸ hyp
  have hsum_le : ∑ y ∈ Y, #((G.distGraph 3).neighborFinset y ∩ X) ≤ #X + (#Y - 1) := by
    rw [← Finset.add_sum_erase Y _ huY]
    have hu_le : #((G.distGraph 3).neighborFinset u ∩ X) ≤ #X :=
      Finset.card_le_card inter_subset_right
    have herase : ∑ y ∈ Y.erase u, #((G.distGraph 3).neighborFinset y ∩ X) ≤ #Y - 1 := by
      have h1 : ∀ y ∈ Y.erase u, #((G.distGraph 3).neighborFinset y ∩ X) ≤ 1 := fun y hy ↦ by
        have hsub : (G.distGraph 3).neighborFinset y ∩ X ⊆ {v} := fun x hx ↦ by
          by_contra hne
          have hxv : x ≠ v := by simpa using hne
          exact not_adj_distGraph_three_of_common_adj (hy_w3 y hy)
            (hx_w3 x (Finset.mem_erase.mpr ⟨hxv, (mem_inter.mp hx).2⟩)).symm
            (((G.distGraph 3).mem_neighborFinset y x).mp (mem_inter.mp hx).1)
        exact (Finset.card_le_card hsub).trans (by simp)
      exact (Finset.sum_le_sum h1).trans (by simp [Finset.card_erase_of_mem huY])
    omega
  have hedge := card_edgeFinset_bipartite_plus_three (G.distGraph 3) hw12 hw13 hw23 hXY hXV hYV hcov
    hXind hYind
  have hell := remEdges_le_two_of_cliqueFree_three hcf w₁ w₂ w₃
  have hle1 : #((G.distGraph 3).neighborFinset w₁ ∩ Y) ≤ #Y :=
    Finset.card_le_card inter_subset_right
  have hle2 : #((G.distGraph 3).neighborFinset w₂ ∩ Y) ≤ #Y :=
    Finset.card_le_card inter_subset_right
  have hle3 : #((G.distGraph 3).neighborFinset w₃ ∩ Y) ≤ #Y :=
    Finset.card_le_card inter_subset_right
  have hle4 : #((G.distGraph 3).neighborFinset w₁ ∩ X) ≤ #X :=
    Finset.card_le_card inter_subset_right
  have hle5 : #((G.distGraph 3).neighborFinset w₂ ∩ X) ≤ #X :=
    Finset.card_le_card inter_subset_right
  have hle6 : #((G.distGraph 3).neighborFinset w₃ ∩ X) ≤ #X :=
    Finset.card_le_card inter_subset_right
  obtain ⟨k, hk⟩ := hodd
  have hsurp := surplus_ge_half_pred (n := Fintype.card V) (Δ := #Y) (by omega) (by omega)
  rw [show Fintype.card V - #Y - 3 = #X by omega] at hsurp
  set m := #X
  have hm_ge : 8 ≤ m := by omega
  have hlo : m * m + (m + 1) ≤ #(G.distGraph 3).edgeFinset := by
    have h1 := hsurp.trans he
    rw [show #Y = m by omega, show (Fintype.card V - 1) / 2 = m + 1 by omega] at h1
    exact h1
  have hhi : #(G.distGraph 3).edgeFinset ≤ 8 * m + 1 := by omega
  nlinarith

/-! ## Section 3: Subcase 4a (`|X₃| = 0`, `|Y₃| = 0`, `|X₁| ≥ |X₂|`) -/

private theorem odd_case4a_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ : V}
    (hcf : (G.distGraph 3).CliqueFree 3) (hn : 19 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset)
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (hXcard : #((G.distGraph 3).neighborFinset u) = (Fintype.card V - 3) / 2)
    (hYcard : #((G.distGraph 3).neighborFinset v) = (Fintype.card V - 3) / 2)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXV : Disjoint ((G.distGraph 3).neighborFinset u) {v₁, v₂, v₃})
    (hYV : Disjoint ((G.distGraph 3).neighborFinset v) {v₁, v₂, v₃})
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₁, v₂, v₃} = Finset.univ)
    (hord12 : #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset u) ≤
      #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset u))
    (hX3z : #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) = 0)
    (hY3z : #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset v) = 0) :
    False := by
  obtain ⟨_, hvX, hXY, hXind, hYind, hYdeg, hXdeg⟩ :=
    odd_part_basics G hcf hn hodd he huY hXcard hYcard
  set X := (G.distGraph 3).neighborFinset u
  set Y := (G.distGraph 3).neighborFinset v
  have hell : remEdges (G.distGraph 3) v₁ v₂ v₃ ≤ 2 :=
    remEdges_le_two_of_cliqueFree_three hcf v₁ v₂ v₃
  have hcY := claim_2_1_odd_Y_red (G.distGraph 3) hcf (by omega) hodd he h12 h13 h23 hXY hXV hYV
    hcov hXind hYind hXcard hYcard hYdeg
  have hcX := claim_2_1_odd_Y_red (G.distGraph 3) hcf (by omega) hodd he h12 h13 h23 hXY.symm
    hYV hXV (by rwa [Finset.union_comm Y X]) hYind hXind hYcard hXcard hXdeg
  have hX2z : #((G.distGraph 3).neighborFinset v₂ ∩ X) = 0 := by
    by_contra hne
    have hXsum := eq_X_1_large_odd (G.distGraph 3) h12 h13 h23 hXY hXV hYV hcov hXind hYind hYdeg
      (by omega) he (by obtain ⟨k, hk⟩ := hodd; omega)
    obtain ⟨hx1sum, hx2sum⟩ := card_inter_eq_sum_countExact_zero_one (G.distGraph 3) v₁ v₂ v₃ hX3z
    have hY1u : #((G.distGraph 3).neighborFinset v₁ ∩ Y) ≤
        #((G.distGraph 3).neighborFinset v₁ ∩ Y ∪ (G.distGraph 3).neighborFinset v₂ ∩ Y) :=
      Finset.card_le_card subset_union_left
    have hY2u : #((G.distGraph 3).neighborFinset v₂ ∩ Y) ≤
        #((G.distGraph 3).neighborFinset v₁ ∩ Y ∪ (G.distGraph 3).neighborFinset v₂ ∩ Y) :=
      Finset.card_le_card subset_union_right
    have hY3zZ : (#((G.distGraph 3).neighborFinset v₃ ∩ Y) : ℤ) = 0 := by exact_mod_cast hY3z
    by_cases hx01_2 : 2 ≤ countExact (G.distGraph 3) X v₁ v₂ v₃ {0, 1}
    · have h01 : (countExact (G.distGraph 3) X v₁ v₂ v₃ {0, 1} : ℤ) *
          min (-((#((G.distGraph 3).neighborFinset v₁ ∩ Y ∪
            (G.distGraph 3).neighborFinset v₂ ∩ Y) : ℤ)) + 2) 0 ≤
          2 * (-((#((G.distGraph 3).neighborFinset v₁ ∩ Y ∪
            (G.distGraph 3).neighborFinset v₂ ∩ Y) : ℤ)) + 2) :=
        (mul_le_mul_of_nonpos_right (by exact_mod_cast hx01_2) (min_le_right _ _)).trans
          (mul_le_mul_of_nonneg_left (min_le_left _ _) (by decide))
      have := nat_mul_min_nonpos (countExact (G.distGraph 3) X v₁ v₂ v₃ {0})
        (-((#((G.distGraph 3).neighborFinset v₁ ∩ Y) : ℤ)) + 1)
      have := nat_mul_min_nonpos (countExact (G.distGraph 3) X v₁ v₂ v₃ {1})
        (-((#((G.distGraph 3).neighborFinset v₂ ∩ Y) : ℤ)) + 1)
      omega
    · by_cases hx01_1 : countExact (G.distGraph 3) X v₁ v₂ v₃ {0, 1} = 1
      · have hx0_1 : 1 ≤ countExact (G.distGraph 3) X v₁ v₂ v₃ {0} := by omega
        have h01 := nat_mul_min_le_of_pos (by omega : 1 ≤ countExact (G.distGraph 3) X v₁ v₂ v₃
          {0, 1}) (-((#((G.distGraph 3).neighborFinset v₁ ∩ Y ∪
            (G.distGraph 3).neighborFinset v₂ ∩ Y) : ℤ)) + 2)
        have h0 := nat_mul_min_le_of_pos hx0_1
          (-((#((G.distGraph 3).neighborFinset v₁ ∩ Y) : ℤ)) + 1)
        have := nat_mul_min_nonpos (countExact (G.distGraph 3) X v₁ v₂ v₃ {1})
          (-((#((G.distGraph 3).neighborFinset v₂ ∩ Y) : ℤ)) + 1)
        omega
      · have hx0_1 : 1 ≤ countExact (G.distGraph 3) X v₁ v₂ v₃ {0} := by omega
        have hx1_1 : 1 ≤ countExact (G.distGraph 3) X v₁ v₂ v₃ {1} := by omega
        have := nat_mul_min_nonpos (countExact (G.distGraph 3) X v₁ v₂ v₃ {0, 1})
          (-((#((G.distGraph 3).neighborFinset v₁ ∩ Y ∪
            (G.distGraph 3).neighborFinset v₂ ∩ Y) : ℤ)) + 2)
        have h0 := nat_mul_min_le_of_pos hx0_1
          (-((#((G.distGraph 3).neighborFinset v₁ ∩ Y) : ℤ)) + 1)
        have h1 := nat_mul_min_le_of_pos hx1_1
          (-((#((G.distGraph 3).neighborFinset v₂ ∩ Y) : ℤ)) + 1)
        omega
  have hX1_le : #((G.distGraph 3).neighborFinset v₁ ∩ X) ≤ (Fintype.card V - 5) / 2 :=
    (card_inter_le_half_sub_five (G.distGraph 3) hvX hYV (by simp : v₁ ∈ _) hXcard).2
  have hX1_ell : #((G.distGraph 3).neighborFinset v₁ ∩ X) = (Fintype.card V - 5) / 2 ∧
      remEdges (G.distGraph 3) v₁ v₂ v₃ = 2 := by
    have hXsum := eq_X_1_large_odd (G.distGraph 3) h12 h13 h23 hXY hXV hYV hcov hXind hYind hYdeg
      (by omega) he (by obtain ⟨k, hk⟩ := hodd; omega)
    obtain ⟨k, hk⟩ := hodd; omega
  have hY1z : #((G.distGraph 3).neighborFinset v₁ ∩ Y) = 0 := by
    by_contra hne
    obtain ⟨hy1sum, _⟩ := card_inter_eq_sum_countExact_zero_one (G.distGraph 3) v₁ v₂ v₃ hY3z
    have hX1u : #((G.distGraph 3).neighborFinset v₁ ∩ X) ≤
        #((G.distGraph 3).neighborFinset v₁ ∩ X ∪ (G.distGraph 3).neighborFinset v₂ ∩ X) :=
      Finset.card_le_card subset_union_left
    have hX2zZ : (#((G.distGraph 3).neighborFinset v₂ ∩ X) : ℤ) = 0 := by exact_mod_cast hX2z
    have hX3zZ : (#((G.distGraph 3).neighborFinset v₃ ∩ X) : ℤ) = 0 := by exact_mod_cast hX3z
    have := nat_mul_min_nonpos (countExact (G.distGraph 3) Y v₁ v₂ v₃ {1})
      (-((#((G.distGraph 3).neighborFinset v₂ ∩ X) : ℤ)) + 1)
    by_cases hy01 : 1 ≤ countExact (G.distGraph 3) Y v₁ v₂ v₃ {0, 1}
    · have h01 := nat_mul_min_le_of_pos hy01
        (-((#((G.distGraph 3).neighborFinset v₁ ∩ X ∪
          (G.distGraph 3).neighborFinset v₂ ∩ X) : ℤ)) + 2)
      have := nat_mul_min_nonpos (countExact (G.distGraph 3) Y v₁ v₂ v₃ {0})
        (-((#((G.distGraph 3).neighborFinset v₁ ∩ X) : ℤ)) + 1)
      omega
    · have hy0 : 1 ≤ countExact (G.distGraph 3) Y v₁ v₂ v₃ {0} := by omega
      have h0 := nat_mul_min_le_of_pos hy0
        (-((#((G.distGraph 3).neighborFinset v₁ ∩ X) : ℤ)) + 1)
      have := nat_mul_min_nonpos (countExact (G.distGraph 3) Y v₁ v₂ v₃ {0, 1})
        (-((#((G.distGraph 3).neighborFinset v₁ ∩ X ∪
          (G.distGraph 3).neighborFinset v₂ ∩ X) : ℤ)) + 2)
      omega
  have hY2_le : #((G.distGraph 3).neighborFinset v₂ ∩ Y) ≤ (Fintype.card V - 5) / 2 :=
    (card_inter_le_half_sub_five (G.distGraph 3) huY hXV (by simp : v₂ ∈ _) hYcard).2
  have hY2_eq : #((G.distGraph 3).neighborFinset v₂ ∩ Y) = (Fintype.card V - 5) / 2 := by
    have hYsum := eq_X_1_large_odd (G.distGraph 3) h12 h13 h23 hXY.symm hYV hXV
      (by rwa [Finset.union_comm Y X]) hYind hXind hXdeg (by omega) he
      (by obtain ⟨k, hk⟩ := hodd; omega)
    obtain ⟨k, hk⟩ := hodd; omega
  obtain ⟨w₁, w₂, w₃, hvw1, hw1w2, hw2u, hw12, hw13, hw23, hset⟩ :=
    exists_shortest_vu_path_in_triple G huY h12 h13 h23 hcov
  have hcov' : X ∪ Y ∪ {w₁, w₂, w₃} = Finset.univ := hset ▸ hcov
  have hXV' : Disjoint X {w₁, w₂, w₃} := hset ▸ hXV
  have hYV' : Disjoint Y {w₁, w₂, w₃} := hset ▸ hYV
  obtain ⟨_, _, _, _, _, _, _, _, hXid, hYid⟩ :=
    claim_odd2 G hcf hn hodd he huY hXcard hYcard hcov' hvw1 hw2u
  have hv1w2 : v₁ = w₂ := hXid v₁ (hset.symm ▸ by simp) hX1_ell.1
  have hv2w1 : v₂ = w₁ := hYid v₂ (hset.symm ▸ by simp) hY2_eq
  exact odd_case4_extremal_XY_contradiction G hcf hn hodd he huY hXcard hYcard hw12 hw13 hw23
    hXV' hYV' hcov' hvw1 hw1w2 hw2u (hv1w2 ▸ hX1_ell.1) (hv2w1 ▸ hY2_eq)

/-! ## Section 4: Subcase 4b (`|X₃| = 0`, `|Y₁| = 0`), `ℓ = 0` and `ℓ = 1` -/

private theorem odd_case4b_ell0_asym {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ : V}
    (hcf : (G.distGraph 3).CliqueFree 3) (hn : 19 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset)
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (hXcard : #((G.distGraph 3).neighborFinset u) = (Fintype.card V - 3) / 2)
    (hYcard : #((G.distGraph 3).neighborFinset v) = (Fintype.card V - 3) / 2)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXV : Disjoint ((G.distGraph 3).neighborFinset u) {v₁, v₂, v₃})
    (hYV : Disjoint ((G.distGraph 3).neighborFinset v) {v₁, v₂, v₃})
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₁, v₂, v₃} = Finset.univ)
    (hX3z : #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) = 0)
    (hY1z : #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset v) = 0)
    (hell0 : remEdges (G.distGraph 3) v₁ v₂ v₃ = 0)
    (hX2ge2 : 2 ≤ #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset u))
    (hY2ge3 : 3 ≤ #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset v)) :
    False := by
  obtain ⟨_, _, hXY, hXind, hYind, _, hXdeg⟩ :=
    odd_part_basics G hcf hn hodd he huY hXcard hYcard
  set X := (G.distGraph 3).neighborFinset u
  set Y := (G.distGraph 3).neighborFinset v
  have hcX := claim_2_1_odd_Y_red (G.distGraph 3) hcf (by omega) hodd he h12 h13 h23 hXY.symm
    hYV hXV (by rwa [Finset.union_comm Y X]) hYind hXind hYcard hXcard hXdeg
  obtain ⟨_, hx2sum⟩ := card_inter_eq_sum_countExact_zero_one (G.distGraph 3) v₁ v₂ v₃ hX3z
  have hY1e : (G.distGraph 3).neighborFinset v₁ ∩ Y = ∅ := Finset.card_eq_zero.mp hY1z
  rw [hY1e, Finset.empty_union, hell0] at hcX
  have h0 := nat_mul_min_nonpos (countExact (G.distGraph 3) X v₁ v₂ v₃ {0})
    (-((#(∅ : Finset V) : ℤ)) + 1)
  set y2 := #((G.distGraph 3).neighborFinset v₂ ∩ Y)
  have hm1 : min (-((y2 : ℤ)) + 2) 0 = -((y2 : ℤ)) + 2 := min_eq_left (by omega)
  have hm2 : min (-((y2 : ℤ)) + 1) 0 = -((y2 : ℤ)) + 1 := min_eq_left (by omega)
  have h01 : (countExact (G.distGraph 3) X v₁ v₂ v₃ {0, 1} : ℤ) * (-((y2 : ℤ)) + 2) +
      (countExact (G.distGraph 3) X v₁ v₂ v₃ {1} : ℤ) * (-((y2 : ℤ)) + 1) ≤
      2 * (-((y2 : ℤ)) + 2) := by
    have hle1 : (countExact (G.distGraph 3) X v₁ v₂ v₃ {1} : ℤ) * (-((y2 : ℤ)) + 1) ≤
        (countExact (G.distGraph 3) X v₁ v₂ v₃ {1} : ℤ) * (-((y2 : ℤ)) + 2) :=
      mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg _)
    have hle2 : ((countExact (G.distGraph 3) X v₁ v₂ v₃ {0, 1} : ℤ) +
        (countExact (G.distGraph 3) X v₁ v₂ v₃ {1} : ℤ)) * (-((y2 : ℤ)) + 2) ≤
        2 * (-((y2 : ℤ)) + 2) :=
      mul_le_mul_of_nonpos_right (by exact_mod_cast (by omega :
        2 ≤ countExact (G.distGraph 3) X v₁ v₂ v₃ {0, 1} +
          countExact (G.distGraph 3) X v₁ v₂ v₃ {1})) (by omega)
    linarith
  have hY3_le : #((G.distGraph 3).neighborFinset v₃ ∩ Y) ≤ (Fintype.card V - 5) / 2 :=
    (card_inter_le_half_sub_five (G.distGraph 3) huY hXV (by simp : v₃ ∈ _) hYcard).2
  rw [hm1, hm2] at hcX
  simp only [Finset.card_empty, Nat.cast_zero] at hcX h0
  obtain ⟨k, hk⟩ := hodd
  omega

private theorem odd_case4b_ell0 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ : V}
    (hcf : (G.distGraph 3).CliqueFree 3) (hn : 19 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset)
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (hXcard : #((G.distGraph 3).neighborFinset u) = (Fintype.card V - 3) / 2)
    (hYcard : #((G.distGraph 3).neighborFinset v) = (Fintype.card V - 3) / 2)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXV : Disjoint ((G.distGraph 3).neighborFinset u) {v₁, v₂, v₃})
    (hYV : Disjoint ((G.distGraph 3).neighborFinset v) {v₁, v₂, v₃})
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₁, v₂, v₃} = Finset.univ)
    (hX3z : #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) = 0)
    (hY1z : #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset v) = 0)
    (hell0 : remEdges (G.distGraph 3) v₁ v₂ v₃ = 0) : False := by
  obtain ⟨hvu, hvX, hXY, hXind, hYind, hYdeg, hXdeg⟩ :=
    odd_part_basics G hcf hn hodd he huY hXcard hYcard
  set X := (G.distGraph 3).neighborFinset u
  set Y := (G.distGraph 3).neighborFinset v
  have hnot_both : ¬ (#((G.distGraph 3).neighborFinset v₁ ∩ X) = (Fintype.card V - 5) / 2 ∧
      #((G.distGraph 3).neighborFinset v₃ ∩ Y) = (Fintype.card V - 5) / 2) := by
    rintro ⟨hX1eq, hY3eq⟩
    obtain ⟨w₁, w₂, w₃, hvw1, hw1w2, hw2u, hw12, hw13, hw23, hset⟩ :=
      exists_shortest_vu_path_in_triple G huY h12 h13 h23 hcov
    have hcov' : X ∪ Y ∪ {w₁, w₂, w₃} = Finset.univ := hset ▸ hcov
    have hXV' : Disjoint X {w₁, w₂, w₃} := hset ▸ hXV
    have hYV' : Disjoint Y {w₁, w₂, w₃} := hset ▸ hYV
    obtain ⟨_, _, _, _, _, _, _, _, hXid, hYid⟩ :=
      claim_odd2 G hcf hn hodd he huY hXcard hYcard hcov' hvw1 hw2u
    have hv1w2 : v₁ = w₂ := hXid v₁ (hset.symm ▸ by simp) hX1eq
    have hv3w1 : v₃ = w₁ := hYid v₃ (hset.symm ▸ by simp) hY3eq
    exact odd_case4_extremal_XY_contradiction G hcf hn hodd he huY hXcard hYcard hw12 hw13 hw23
      hXV' hYV' hcov' hvw1 hw1w2 hw2u (hv1w2 ▸ hX1eq) (hv3w1 ▸ hY3eq)
  obtain ⟨k, hk⟩ := hodd
  have hXsum := eq_X_1_large_odd (G.distGraph 3) h12 h13 h23 hXY hXV hYV hcov hXind hYind hYdeg
    (by omega) he (by omega)
  have hYsum := eq_X_1_large_odd (G.distGraph 3) h12 h13 h23 hXY.symm hYV hXV
    (by rwa [Finset.union_comm Y X]) hYind hXind hXdeg (by omega) he (by omega)
  have hX1le : #((G.distGraph 3).neighborFinset v₁ ∩ X) ≤ (Fintype.card V - 5) / 2 :=
    (card_inter_le_half_sub_five (G.distGraph 3) hvX hYV (by simp : v₁ ∈ _) hXcard).2
  have hY3le : #((G.distGraph 3).neighborFinset v₃ ∩ Y) ≤ (Fintype.card V - 5) / 2 :=
    (card_inter_le_half_sub_five (G.distGraph 3) huY hXV (by simp : v₃ ∈ _) hYcard).2
  have hX2ge2 : 2 ≤ #((G.distGraph 3).neighborFinset v₂ ∩ X) := by omega
  have hY2ge2 : 2 ≤ #((G.distGraph 3).neighborFinset v₂ ∩ Y) := by omega
  by_cases hY3eq : #((G.distGraph 3).neighborFinset v₃ ∩ Y) = (Fintype.card V - 5) / 2
  · have hX2ge3 : 3 ≤ #((G.distGraph 3).neighborFinset v₂ ∩ X) := by omega
    have hset : ({v₃, v₂, v₁} : Finset V) = {v₁, v₂, v₃} := by ext z; simp; tauto
    exact odd_case4b_ell0_asym G hcf hn ⟨k, hk⟩ he hvX hYcard hXcard h23.symm h13.symm h12.symm
      (hset ▸ hYV) (hset ▸ hXV) (by rw [Finset.union_comm Y X, hset]; exact hcov) hY1z hX3z
      (by rw [remEdges_swap_13]; exact hell0) hY2ge2 hX2ge3
  · have hY2ge3 : 3 ≤ #((G.distGraph 3).neighborFinset v₂ ∩ Y) := by omega
    exact odd_case4b_ell0_asym G hcf hn ⟨k, hk⟩ he huY hXcard hYcard h12 h13 h23 hXV hYV hcov
      hX3z hY1z hell0 hX2ge2 hY2ge3

private theorem odd_case4b_ell1_v1v3_w1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ w₂ w₃ : V}
    (hcf : (G.distGraph 3).CliqueFree 3) (hn : 19 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset)
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (hXcard : #((G.distGraph 3).neighborFinset u) = (Fintype.card V - 3) / 2)
    (hYcard : #((G.distGraph 3).neighborFinset v) = (Fintype.card V - 3) / 2)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXV : Disjoint ((G.distGraph 3).neighborFinset u) {v₁, v₂, v₃})
    (hYV : Disjoint ((G.distGraph 3).neighborFinset v) {v₁, v₂, v₃})
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₁, v₂, v₃} = Finset.univ)
    (hX3z : #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) = 0)
    (h13a : (G.distGraph 3).Adj v₁ v₃) (hell1 : remEdges (G.distGraph 3) v₁ v₂ v₃ = 1)
    (hvw1 : G.Adj v v₂) (hw1w2 : G.Adj v₂ w₂) (hw2u : G.Adj w₂ u)
    (hw12 : v₂ ≠ w₂) (hw13 : v₂ ≠ w₃) (hw23 : w₂ ≠ w₃)
    (hset : ({v₂, w₂, w₃} : Finset V) = {v₁, v₂, v₃}) : False := by
  obtain ⟨hvu, hvX, hXY, hXind, hYind, hYdeg, _⟩ :=
    odd_part_basics G hcf hn hodd he huY hXcard hYcard
  set X := (G.distGraph 3).neighborFinset u
  set Y := (G.distGraph 3).neighborFinset v
  have hpair : (w₂ = v₁ ∧ w₃ = v₃) ∨ (w₂ = v₃ ∧ w₃ = v₁) := by
    have hw2m : w₂ ∈ ({v₁, v₂, v₃} : Finset V) := hset ▸ by simp
    have hw3m : w₃ ∈ ({v₁, v₂, v₃} : Finset V) := hset ▸ by simp
    simp only [mem_insert, mem_singleton] at hw2m hw3m
    rcases hw2m with h2a | h2b | h2c <;> rcases hw3m with h3a | h3b | h3c
    · exact absurd (h2a.trans h3a.symm) hw23
    · exact absurd h3b.symm hw13
    · exact Or.inl ⟨h2a, h3c⟩
    · exact absurd h2b.symm hw12
    · exact absurd h2b.symm hw12
    · exact absurd h2b.symm hw12
    · exact Or.inr ⟨h2c, h3a⟩
    · exact absurd h3b.symm hw13
    · exact absurd (h2c.trans h3c.symm) hw23
  have hw2w3_3 : (G.distGraph 3).Adj w₂ w₃ := by
    rcases hpair with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2, h3]; exact h13a
    · rw [h2, h3]; exact h13a.symm
  have hnv2w3_3 : ¬ (G.distGraph 3).Adj v₂ w₃ := by
    rw [remEdges_def] at hell1
    rcases hpair with ⟨_, h3⟩ | ⟨_, h3⟩
    · rw [h3]; intro h; split_ifs at hell1 <;> omega
    · rw [h3]; intro h; have := h.symm; split_ifs at hell1 <;> omega
  have hcov' : X ∪ Y ∪ {v₂, w₂, w₃} = Finset.univ := hset ▸ hcov
  obtain ⟨hnvw3, _, ⟨v', hv'X, hvv', _, _, hv'w3⟩, ⟨u', hu'Y, huu', _, hnw2u', hu'w3⟩,
    _, hXw3_le, _, _, _, _⟩ := claim_odd2 G hcf hn hodd he huY hXcard hYcard hcov' hvw1 hw2u
  have hnv2w3 : ¬ G.Adj v₂ w₃ := fun h ↦
    not_adj_distGraph_three_of_common_adj hw1w2.symm h hw2w3_3
  have hv2u'_3 : (G.distGraph 3).Adj v₂ u' := by
    refine adj_distGraph_three_of_le_three_not_le_two (edist_le_three_of_adj3 hw1w2 hw2u huu') ?_
    intro hle
    have hne : v₂ ≠ u' := fun h ↦ Finset.disjoint_left.mp hYV hu'Y (h ▸ by simp)
    have hna : ¬ G.Adj v₂ u' := fun h ↦ not_adj_distGraph_three_of_common_adj hvw1 h
      (((G.distGraph 3).mem_neighborFinset v u').mp hu'Y)
    obtain ⟨z, hv2z, hzu'⟩ := exists_common_nbr_of_edist_le_two hne hna hle
    have hm : z ∈ X ∪ Y ∪ {v₂, w₂, w₃} := hcov' ▸ Finset.mem_univ z
    simp only [mem_union, mem_insert, mem_singleton] at hm
    rcases hm with (hX | hY) | (h1 | h2 | h3)
    · exact not_adj_distGraph_three_of_common_adj huu' hzu'.symm
        (((G.distGraph 3).mem_neighborFinset u z).mp hX)
    · exact not_adj_distGraph_three_of_common_adj hvw1 hv2z
        (((G.distGraph 3).mem_neighborFinset v z).mp hY)
    · exact hv2z.ne h1.symm
    · exact hnw2u' (h2 ▸ hzu')
    · exact hnv2w3 (h3 ▸ hv2z)
  have hu'_mask : nbhdMask (G.distGraph 3) v₁ v₂ v₃ u' = {1} := by
    have hnw2 : ¬ (G.distGraph 3).Adj u' w₂ :=
      not_adj_distGraph_three_of_common_adj huu'.symm hw2u.symm
    have hnw3 : ¬ (G.distGraph 3).Adj u' w₃ := not_adj_distGraph_three_of_adj hu'w3
    have hnv1 : ¬ (G.distGraph 3).Adj u' v₁ := by
      rcases hpair with ⟨h2, _⟩ | ⟨_, h3⟩
      · exact h2 ▸ hnw2
      · exact h3 ▸ hnw3
    have hnv3 : ¬ (G.distGraph 3).Adj u' v₃ := by
      rcases hpair with ⟨_, h3⟩ | ⟨h2, _⟩
      · exact h3 ▸ hnw3
      · exact h2 ▸ hnw2
    exact nbhdMask_eq_singleton_one hnv1 hv2u'_3.symm hnv3
  have hy2_pos : 1 ≤ countExact (G.distGraph 3) Y v₁ v₂ v₃ {1} :=
    Finset.card_pos.mpr ⟨u', Finset.mem_filter.mpr ⟨hu'Y, hu'_mask⟩⟩
  have hcY := claim_2_1_odd_Y_red (G.distGraph 3) hcf (by omega) hodd he h12 h13 h23 hXY hXV hYV
    hcov hXind hYind hXcard hYcard hYdeg
  have hX1_eq : #((G.distGraph 3).neighborFinset v₁ ∩ X) = (Fintype.card V - 5) / 2 := by
    have := nat_mul_min_nonpos (countExact (G.distGraph 3) Y v₁ v₂ v₃ {0, 1})
      (-((#((G.distGraph 3).neighborFinset v₁ ∩ X ∪
        (G.distGraph 3).neighborFinset v₂ ∩ X) : ℤ)) + 2)
    have := nat_mul_min_nonpos (countExact (G.distGraph 3) Y v₁ v₂ v₃ {0})
      (-((#((G.distGraph 3).neighborFinset v₁ ∩ X) : ℤ)) + 1)
    have h1 := nat_mul_min_le_of_pos hy2_pos
      (-((#((G.distGraph 3).neighborFinset v₂ ∩ X) : ℤ)) + 1)
    have hX1le : #((G.distGraph 3).neighborFinset v₁ ∩ X) ≤ (Fintype.card V - 5) / 2 :=
      (card_inter_le_half_sub_five (G.distGraph 3) hvX hYV (by simp : v₁ ∈ _) hXcard).2
    have hX3zZ : (#((G.distGraph 3).neighborFinset v₃ ∩ X) : ℤ) = 0 := by exact_mod_cast hX3z
    rw [hell1] at hcY
    obtain ⟨k, hk⟩ := hodd; omega
  obtain ⟨v'', hv2v'', hv''w3⟩ := exists_common_nbr_of_edist_le_two hw13 hnv2w3
    (edist_le_two_of_le_three_of_not_adj3 (edist_le_three_of_adj3 hvw1.symm hvv' hv'w3) hnv2w3_3)
  have hv''X : v'' ∈ X := by
    have hm : v'' ∈ X ∪ Y ∪ {v₂, w₂, w₃} := hcov' ▸ Finset.mem_univ v''
    simp only [mem_union, mem_insert, mem_singleton] at hm
    rcases hm with (hX | hY) | (h1 | h2 | h3)
    · exact hX
    · exact absurd (((G.distGraph 3).mem_neighborFinset v v'').mp hY)
        (not_adj_distGraph_three_of_common_adj hvw1 hv2v'')
    · exact absurd h1 hv2v''.ne.symm
    · exact absurd hw2w3_3 (not_adj_distGraph_three_of_adj (h2 ▸ hv''w3))
    · exact absurd h3 hv''w3.ne
  have hv''ne : v'' ≠ v := fun h ↦ hnvw3 (h ▸ hv''w3)
  have hXw2_le : #((G.distGraph 3).neighborFinset w₂ ∩ X) ≤ (Fintype.card V - 7) / 2 := by
    have hsub : (G.distGraph 3).neighborFinset w₂ ∩ X ⊆ (X.erase v).erase v'' := fun x hx ↦ by
      have hadj := ((G.distGraph 3).mem_neighborFinset w₂ x).mp (mem_inter.mp hx).1
      refine Finset.mem_erase.mpr ⟨fun heq ↦ not_adj_distGraph_three_of_common_adj
        hw1w2.symm hv2v'' (heq ▸ hadj), Finset.mem_erase.mpr ⟨fun heq ↦
        not_adj_distGraph_three_of_common_adj hw1w2.symm hvw1.symm (heq ▸ hadj),
        (mem_inter.mp hx).2⟩⟩
    have hc := Finset.card_le_card hsub
    have hm : v'' ∈ X.erase v := Finset.mem_erase.mpr ⟨hv''ne, hv''X⟩
    rw [Finset.card_erase_of_mem hm, Finset.card_erase_of_mem hvX, hXcard] at hc
    obtain ⟨k, hk⟩ := hodd; omega
  have hXw3_le' : #((G.distGraph 3).neighborFinset w₃ ∩ X) ≤ (Fintype.card V - 7) / 2 := hXw3_le
  obtain ⟨k, hk⟩ := hodd
  rcases hpair with ⟨h2, _⟩ | ⟨_, h3⟩
  · rw [← h2] at hX1_eq; omega
  · rw [← h3] at hX1_eq; omega

private theorem odd_case4b_ell1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ : V}
    (hcf : (G.distGraph 3).CliqueFree 3) (hn : 19 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset)
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (hXcard : #((G.distGraph 3).neighborFinset u) = (Fintype.card V - 3) / 2)
    (hYcard : #((G.distGraph 3).neighborFinset v) = (Fintype.card V - 3) / 2)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXV : Disjoint ((G.distGraph 3).neighborFinset u) {v₁, v₂, v₃})
    (hYV : Disjoint ((G.distGraph 3).neighborFinset v) {v₁, v₂, v₃})
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₁, v₂, v₃} = Finset.univ)
    (hX3z : #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) = 0)
    (hY1z : #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset v) = 0)
    (hell1 : remEdges (G.distGraph 3) v₁ v₂ v₃ = 1) : False := by
  obtain ⟨hvu, hvX, hXY, hXind, hYind, hYdeg, hXdeg⟩ :=
    odd_part_basics G hcf hn hodd he huY hXcard hYcard
  set X := (G.distGraph 3).neighborFinset u
  set Y := (G.distGraph 3).neighborFinset v
  obtain ⟨k, hk⟩ := hodd
  by_cases h12a : (G.distGraph 3).Adj v₁ v₂
  · have hdisj : Disjoint ((G.distGraph 3).neighborFinset v₁ ∩ X)
        ((G.distGraph 3).neighborFinset v₂ ∩ X) :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦ not_adj_of_cliqueFree_three hcf
        (((G.distGraph 3).mem_neighborFinset v₁ x).mp (mem_inter.mp h1).1).symm
        (((G.distGraph 3).mem_neighborFinset v₂ x).mp (mem_inter.mp h2).1).symm h12a
    have hsub : ((G.distGraph 3).neighborFinset v₁ ∩ X) ∪ ((G.distGraph 3).neighborFinset v₂ ∩ X) ⊆
        X.erase v := Finset.union_subset
      (card_inter_le_half_sub_five (G.distGraph 3) hvX hYV (by simp : v₁ ∈ _) hXcard).1
      (card_inter_le_half_sub_five (G.distGraph 3) hvX hYV (by simp : v₂ ∈ _) hXcard).1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hvX, hXcard] at hcard
    have h := eq_X_1_large_odd (G.distGraph 3) h12 h13 h23 hXY hXV hYV hcov hXind hYind hYdeg
      (by omega) he (by omega)
    omega
  · by_cases h23a : (G.distGraph 3).Adj v₂ v₃
    · have hdisj : Disjoint ((G.distGraph 3).neighborFinset v₂ ∩ Y)
          ((G.distGraph 3).neighborFinset v₃ ∩ Y) :=
        Finset.disjoint_left.mpr fun y h1 h2 ↦ not_adj_of_cliqueFree_three hcf
          (((G.distGraph 3).mem_neighborFinset v₂ y).mp (mem_inter.mp h1).1).symm
          (((G.distGraph 3).mem_neighborFinset v₃ y).mp (mem_inter.mp h2).1).symm h23a
      have hsub : ((G.distGraph 3).neighborFinset v₂ ∩ Y) ∪
          ((G.distGraph 3).neighborFinset v₃ ∩ Y) ⊆ Y.erase u := Finset.union_subset
        (card_inter_le_half_sub_five (G.distGraph 3) huY hXV (by simp : v₂ ∈ _) hYcard).1
        (card_inter_le_half_sub_five (G.distGraph 3) huY hXV (by simp : v₃ ∈ _) hYcard).1
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem huY, hYcard] at hcard
      have h := eq_X_1_large_odd (G.distGraph 3) h12 h13 h23 hXY.symm hYV hXV
        (by rwa [Finset.union_comm Y X]) hYind hXind hXdeg (by omega) he (by omega)
      omega
    · have h13a : (G.distGraph 3).Adj v₁ v₃ := by
        rw [remEdges_def] at hell1
        by_contra h13n
        split_ifs at hell1; omega
      obtain ⟨w₁, w₂, w₃, hvw1, hw1w2, hw2u, hw12, hw13, hw23, hset⟩ :=
        exists_shortest_vu_path_in_triple G huY h12 h13 h23 hcov
      have hw1m : w₁ ∈ ({v₁, v₂, v₃} : Finset V) := hset ▸ by simp
      have hw2m : w₂ ∈ ({v₁, v₂, v₃} : Finset V) := hset ▸ by simp
      have hw12_n3 : ¬ (G.distGraph 3).Adj w₁ w₂ := not_adj_distGraph_three_of_adj hw1w2
      have hset3 : ({v₃, v₂, v₁} : Finset V) = {v₁, v₂, v₃} := by ext z; simp; tauto
      simp only [mem_insert, mem_singleton] at hw1m hw2m
      rcases hw1m with h1a | h1b | h1c
      · rcases hw2m with h2a | h2b | h2c
        · exact hw12 (h1a.trans h2a.symm)
        · subst h2b
          have hset' : ({w₂, w₁, w₃} : Finset V) = {v₃, w₂, v₁} := by
            rw [hset3, ← hset]; ext z; simp; tauto
          exact odd_case4b_ell1_v1v3_w1 G hcf hn ⟨k, hk⟩ he hvX hYcard hXcard h23.symm h13.symm
            h12.symm (hset3 ▸ hYV) (hset3 ▸ hXV)
            (by rw [Finset.union_comm Y X, hset3]; exact hcov) hY1z h13a.symm
            (by rw [remEdges_swap_13]; exact hell1) hw2u.symm hw1w2.symm hvw1.symm hw12.symm hw23
            hw13 hset'
        · exact hw12_n3 (by rw [h1a, h2c]; exact h13a)
      · subst h1b
        exact odd_case4b_ell1_v1v3_w1 G hcf hn ⟨k, hk⟩ he huY hXcard hYcard h12 h13 h23 hXV hYV
          hcov hX3z h13a hell1 hvw1 hw1w2 hw2u hw12 hw13 hw23 hset
      · rcases hw2m with h2a | h2b | h2c
        · exact hw12_n3 (by rw [h1c, h2a]; exact h13a.symm)
        · subst h2b
          have hset' : ({w₂, w₁, w₃} : Finset V) = {v₃, w₂, v₁} := by
            rw [hset3, ← hset]; ext z; simp; tauto
          exact odd_case4b_ell1_v1v3_w1 G hcf hn ⟨k, hk⟩ he hvX hYcard hXcard h23.symm h13.symm
            h12.symm (hset3 ▸ hYV) (hset3 ▸ hXV)
            (by rw [Finset.union_comm Y X, hset3]; exact hcov) hY1z h13a.symm
            (by rw [remEdges_swap_13]; exact hell1) hw2u.symm hw1w2.symm hvw1.symm hw12.symm hw23
            hw13 hset'
        · exact hw12 (h1c.trans h2c.symm)

/-! ## Section 5: Subcase 4b (`|X₃| = 0`, `|Y₁| = 0`), `ℓ = 2` -/

private theorem deg_eq_forces_all_but_one {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {X Y : Finset V} {v₁ v₂ v₃ w : V}
    (hXV : Disjoint X {v₁, v₂, v₃}) (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂)
    (hwY : w ∈ Y) (hn1 : ¬ H.Adj w v₁) (hn2 : ¬ H.Adj w v₂)
    (hdeg : H.degree w = #X) :
    (∀ a b, a ∈ insert v₃ X → b ∈ insert v₃ X → a ≠ b → ¬ H.Adj w a → ¬ H.Adj w b → False) ∧
    (∀ a ∈ insert v₃ X, ¬ H.Adj w a → ∀ z ∈ insert v₃ X, z ≠ a → H.Adj w z) := by
  have hsub : H.neighborFinset w ⊆ insert v₃ X := fun z hz ↦ by
    have hwz := (H.mem_neighborFinset w z).mp hz
    have hm : z ∈ X ∪ Y ∪ {v₁, v₂, v₃} := hcov ▸ Finset.mem_univ z
    simp only [mem_union, mem_insert, mem_singleton] at hm
    rcases hm with (hX | hY) | (h1 | h2 | h3)
    · exact Finset.mem_insert_of_mem hX
    · exact absurd hwz (hYind w hwY z hY)
    · exact absurd (h1 ▸ hwz) hn1
    · exact absurd (h2 ▸ hwz) hn2
    · exact h3 ▸ Finset.mem_insert_self v₃ X
  have hv3nX : v₃ ∉ X := fun h ↦ Finset.disjoint_left.mp hXV h (by simp)
  have hcard_ins : #(insert v₃ X) = #X + 1 := Finset.card_insert_of_notMem hv3nX
  have htwo : ∀ a b, a ∈ insert v₃ X → b ∈ insert v₃ X → a ≠ b → ¬ H.Adj w a → ¬ H.Adj w b →
      False := fun a b ha hb hab hna hnb ↦ by
    have hs : H.neighborFinset w ⊆ ((insert v₃ X).erase a).erase b := fun z hz ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hnb (h ▸ (H.mem_neighborFinset w z).mp hz),
        Finset.mem_erase.mpr ⟨fun h ↦ hna (h ▸ (H.mem_neighborFinset w z).mp hz), hsub hz⟩⟩
    have hc := Finset.card_le_card hs
    have hbm : b ∈ (insert v₃ X).erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    have hpos : 1 ≤ #((insert v₃ X).erase a) := Finset.card_pos.mpr ⟨b, hbm⟩
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg, Finset.card_erase_of_mem hbm,
      Finset.card_erase_of_mem ha, hcard_ins] at hc
    rw [Finset.card_erase_of_mem ha, hcard_ins] at hpos
    omega
  refine ⟨htwo, fun a ha hna z hz hza ↦ ?_⟩
  by_contra hnz
  exact htwo a z ha hz hza.symm hna hnz

private theorem odd_case4b_ell2_case_i {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ w₂ w₃ u' v' x₁ u'' : V}
    (hXV : Disjoint ((G.distGraph 3).neighborFinset u) {v₁, v₂, v₃})
    (hcov' : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₃, w₂, w₃} = Finset.univ)
    (hYind : ∀ y₁ ∈ (G.distGraph 3).neighborFinset v, ∀ y₂ ∈ (G.distGraph 3).neighborFinset v,
      ¬ (G.distGraph 3).Adj y₁ y₂)
    (hpair : (w₂ = v₁ ∧ w₃ = v₂) ∨ (w₂ = v₂ ∧ w₃ = v₁))
    (hvu : (G.distGraph 3).Adj v u) (hvw1 : G.Adj v v₃) (hw1w2 : G.Adj v₃ w₂)
    (hw2u : G.Adj w₂ u) (hnuw3 : ¬ G.Adj u w₃) (hw2w3_3 : (G.distGraph 3).Adj w₂ w₃)
    (hv'X : v' ∈ (G.distGraph 3).neighborFinset u) (hv'w3 : G.Adj v' w₃)
    (huu' : G.Adj u u') (hu'w3 : G.Adj u' w₃)
    (hx1X : x₁ ∈ (G.distGraph 3).neighborFinset u) (hx1ne : x₁ ≠ v')
    (hu''Y : u'' ∈ (G.distGraph 3).neighborFinset v) (hu''ne : u'' ≠ u)
    (hw3u'' : G.Adj w₃ u'') (hu''x1 : G.Adj u'' x₁)
    (hdeg_all : ∀ y ∈ (G.distGraph 3).neighborFinset v, ¬ (G.distGraph 3).Adj v₂ y →
      ∀ a ∈ insert v₃ ((G.distGraph 3).neighborFinset u), ¬ (G.distGraph 3).Adj y a →
      ∀ z ∈ insert v₃ ((G.distGraph 3).neighborFinset u), z ≠ a → (G.distGraph 3).Adj y z) :
    False := by
  set X := (G.distGraph 3).neighborFinset u
  set Y := (G.distGraph 3).neighborFinset v
  have hnuu'' : ¬ G.Adj u u'' := fun h ↦ not_adj_distGraph_three_of_common_adj h hu''x1
    (((G.distGraph 3).mem_neighborFinset u x₁).mp hx1X)
  have huY : u ∈ Y := ((G.distGraph 3).mem_neighborFinset v u).mpr hvu
  have huu''_le2 : G.edist u u'' ≤ 2 := edist_le_two_of_le_three_of_not_adj3
    (edist_le_three_of_adj3 huu' hu'w3 hw3u'') (hYind u huY u'' hu''Y)
  obtain ⟨y, huy, hyu''⟩ := exists_common_nbr_of_edist_le_two hu''ne.symm hnuu'' huu''_le2
  have hyY : y ∈ Y := by
    have hm : y ∈ X ∪ Y ∪ {v₃, w₂, w₃} := hcov' ▸ Finset.mem_univ y
    simp only [mem_union, mem_insert, mem_singleton] at hm
    rcases hm with (hX | hY) | (h1 | h2 | h3)
    · exact absurd (((G.distGraph 3).mem_neighborFinset u y).mp hX)
        (not_adj_distGraph_three_of_adj huy)
    · exact hY
    · exact absurd hvu (not_adj_distGraph_three_of_common_adj hvw1 (h1 ▸ huy).symm)
    · exact absurd hw2w3_3 (not_adj_distGraph_three_of_common_adj (h2 ▸ hyu'') hw3u''.symm)
    · exact absurd (h3 ▸ huy) hnuw3
  have hnw2y : ¬ (G.distGraph 3).Adj w₂ y := not_adj_distGraph_three_of_common_adj hw2u huy
  have hnw3y : ¬ (G.distGraph 3).Adj w₃ y := not_adj_distGraph_three_of_common_adj hw3u'' hyu''.symm
  have hnv2y : ¬ (G.distGraph 3).Adj v₂ y := by
    rcases hpair with ⟨_, h3⟩ | ⟨h2, _⟩
    · exact h3 ▸ hnw3y
    · exact h2 ▸ hnw2y
  have hnyx1 : ¬ (G.distGraph 3).Adj y x₁ := not_adj_distGraph_three_of_common_adj hyu'' hu''x1
  have hy_all := hdeg_all y hyY hnv2y x₁ (Finset.mem_insert_of_mem hx1X) hnyx1
  have hyv3 : (G.distGraph 3).Adj y v₃ :=
    hy_all v₃ (Finset.mem_insert_self v₃ X) (fun h ↦ Finset.disjoint_left.mp hXV hx1X (by simp [h]))
  have hyv' : (G.distGraph 3).Adj y v' := hy_all v' (Finset.mem_insert_of_mem hv'X) hx1ne.symm
  obtain ⟨_, t, _, _, hty, _, hvt2, _, _⟩ := exists_path_of_edist_eq_three
    (SimpleGraph.distGraph_adj.mp (((G.distGraph 3).mem_neighborFinset v y).mp hyY)).2
  have hm : t ∈ X ∪ Y ∪ {v₃, w₂, w₃} := hcov' ▸ Finset.mem_univ t
  simp only [mem_union, mem_insert, mem_singleton] at hm
  rcases hm with (hX | hY) | (h1 | h2 | h3)
  · exact not_adj_distGraph_three_of_common_adj huy hty.symm
      (((G.distGraph 3).mem_neighborFinset u t).mp hX)
  · exact not_adj_distGraph_three_of_edist_le_two hvt2.le
      (((G.distGraph 3).mem_neighborFinset v t).mp hY)
  · rw [h1, SimpleGraph.edist_eq_one_iff_adj.mpr hvw1] at hvt2; exact absurd hvt2 (by decide)
  · exact not_adj_distGraph_three_of_common_adj (h2 ▸ hty).symm hw1w2.symm hyv3
  · exact not_adj_distGraph_three_of_common_adj (h3 ▸ hty).symm hv'w3.symm hyv'

private theorem odd_case4b_ell2_case_ii {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ w₂ w₃ u' v' x₁ y₁ y₂ : V}
    (hXV : Disjoint ((G.distGraph 3).neighborFinset u) {v₁, v₂, v₃})
    (hcov' : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₃, w₂, w₃} = Finset.univ)
    (hYind : ∀ y₁ ∈ (G.distGraph 3).neighborFinset v, ∀ y₂ ∈ (G.distGraph 3).neighborFinset v,
      ¬ (G.distGraph 3).Adj y₁ y₂)
    (hY1z : #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset v) = 0)
    (hpair : (w₂ = v₁ ∧ w₃ = v₂) ∨ (w₂ = v₂ ∧ w₃ = v₁))
    (hvu : (G.distGraph 3).Adj v u) (hvw1 : G.Adj v v₃) (hw1w2 : G.Adj v₃ w₂)
    (hw2u : G.Adj w₂ u) (hnuw3 : ¬ G.Adj u w₃)
    (hv'X : v' ∈ (G.distGraph 3).neighborFinset u) (hvv' : G.Adj v v') (hv'w3 : G.Adj v' w₃)
    (huu' : G.Adj u u') (hu'w3 : G.Adj u' w₃)
    (hu'_all : ∀ z ∈ insert v₃ ((G.distGraph 3).neighborFinset u), z ≠ v' →
      (G.distGraph 3).Adj u' z)
    (hx1X : x₁ ∈ (G.distGraph 3).neighborFinset u) (hx1ne : x₁ ≠ v')
    (hy1Y : y₁ ∈ (G.distGraph 3).neighborFinset v)
    (hy2Y : y₂ ∈ (G.distGraph 3).neighborFinset v) (hy2ne : y₂ ≠ u)
    (hu'y1 : G.Adj u' y₁) (hy1y2 : G.Adj y₁ y₂) (hy2x1 : G.Adj y₂ x₁)
    (htwo_all : ∀ y ∈ (G.distGraph 3).neighborFinset v, ¬ (G.distGraph 3).Adj v₂ y →
      ∀ a b, a ∈ insert v₃ ((G.distGraph 3).neighborFinset u) →
        b ∈ insert v₃ ((G.distGraph 3).neighborFinset u) → a ≠ b →
        ¬ (G.distGraph 3).Adj y a → ¬ (G.distGraph 3).Adj y b → False) : False := by
  set X := (G.distGraph 3).neighborFinset u
  set Y := (G.distGraph 3).neighborFinset v
  have hv3ne : v₃ ≠ x₁ := fun h ↦ Finset.disjoint_left.mp hXV hx1X (by simp [h])
  have hy1_w2_or_w3 : G.Adj y₁ w₂ ∨ G.Adj y₁ w₃ := by
    obtain ⟨_, t, _, _, hty1, _, hvt2, _, _⟩ := exists_path_of_edist_eq_three
      (SimpleGraph.distGraph_adj.mp (((G.distGraph 3).mem_neighborFinset v y₁).mp hy1Y)).2
    have hm : t ∈ X ∪ Y ∪ {v₃, w₂, w₃} := hcov' ▸ Finset.mem_univ t
    simp only [mem_union, mem_insert, mem_singleton] at hm
    rcases hm with (hX | hY) | (h1 | h2 | h3)
    · by_cases htv' : t = v'
      · rw [htv', SimpleGraph.edist_eq_one_iff_adj.mpr hvv'] at hvt2; exact absurd hvt2 (by decide)
      · exact absurd (hu'_all t (Finset.mem_insert_of_mem hX) htv')
          (not_adj_distGraph_three_of_common_adj hu'y1 hty1.symm)
    · exact absurd (((G.distGraph 3).mem_neighborFinset v t).mp hY)
        (not_adj_distGraph_three_of_edist_le_two hvt2.le)
    · rw [h1, SimpleGraph.edist_eq_one_iff_adj.mpr hvw1] at hvt2; exact absurd hvt2 (by decide)
    · left; exact (h2 ▸ hty1).symm
    · right; exact (h3 ▸ hty1).symm
  have hnw2y1 : ¬ G.Adj y₁ w₂ := fun hy1w2 ↦ by
    have hn_w2 : ¬ (G.distGraph 3).Adj w₂ y₁ := not_adj_distGraph_three_of_adj hy1w2.symm
    have hn_w3 : ¬ (G.distGraph 3).Adj w₃ y₁ :=
      not_adj_distGraph_three_of_common_adj hu'w3.symm hu'y1
    have hnv2 : ¬ (G.distGraph 3).Adj v₂ y₁ := by
      rcases hpair with ⟨_, h3⟩ | ⟨h2, _⟩
      · exact h3 ▸ hn_w3
      · exact h2 ▸ hn_w2
    exact htwo_all y₁ hy1Y hnv2 v₃ x₁ (Finset.mem_insert_self v₃ X) (Finset.mem_insert_of_mem hx1X)
      hv3ne (not_adj_distGraph_three_of_common_adj hy1w2 hw1w2.symm)
      (not_adj_distGraph_three_of_common_adj hy1y2 hy2x1)
  have hy1w3 : G.Adj y₁ w₃ := hy1_w2_or_w3.resolve_left hnw2y1
  have hw2y1_3 : (G.distGraph 3).Adj w₂ y₁ := by
    refine adj_distGraph_three_of_le_three_not_le_two (edist_le_three_of_adj3 hw2u huu' hu'y1) ?_
    intro hle2
    have hn_w2 : ¬ (G.distGraph 3).Adj w₂ y₁ := not_adj_distGraph_three_of_edist_le_two hle2
    have hn_w3 : ¬ (G.distGraph 3).Adj w₃ y₁ := not_adj_distGraph_three_of_adj hy1w3.symm
    have hnv2 : ¬ (G.distGraph 3).Adj v₂ y₁ := by
      rcases hpair with ⟨_, h3⟩ | ⟨h2, _⟩
      · exact h3 ▸ hn_w3
      · exact h2 ▸ hn_w2
    exact htwo_all y₁ hy1Y hnv2 v' x₁ (Finset.mem_insert_of_mem hv'X)
      (Finset.mem_insert_of_mem hx1X) hx1ne.symm
      (not_adj_distGraph_three_of_common_adj hy1w3 hv'w3.symm)
      (not_adj_distGraph_three_of_common_adj hy1y2 hy2x1)
  have hY1_empty : ∀ y ∈ Y, ¬ (G.distGraph 3).Adj v₁ y := fun y hy hadj ↦ by
    have := Finset.card_pos.mpr
      ⟨y, mem_inter.mpr ⟨((G.distGraph 3).mem_neighborFinset v₁ y).mpr hadj, hy⟩⟩
    omega
  obtain ⟨hw2v2, hw3v1⟩ : w₂ = v₂ ∧ w₃ = v₁ := hpair.resolve_left fun ⟨hw2v1, _⟩ ↦
    hY1_empty y₁ hy1Y (hw2v1 ▸ hw2y1_3)
  have huY : u ∈ Y := ((G.distGraph 3).mem_neighborFinset v u).mpr hvu
  have hnu_y2 : ¬ G.Adj u y₂ := fun h ↦ not_adj_distGraph_three_of_common_adj h hy2x1
    (((G.distGraph 3).mem_neighborFinset u x₁).mp hx1X)
  have huy2_le2 : G.edist u y₂ ≤ 2 := edist_le_two_of_le_three_of_not_adj3
    (edist_le_three_of_adj3 huu' hu'y1 hy1y2) (hYind u huY y₂ hy2Y)
  obtain ⟨y, huy, hyy2⟩ := exists_common_nbr_of_edist_le_two hy2ne.symm hnu_y2 huy2_le2
  have hyY : y ∈ Y := by
    have hm : y ∈ X ∪ Y ∪ {v₃, w₂, w₃} := hcov' ▸ Finset.mem_univ y
    simp only [mem_union, mem_insert, mem_singleton] at hm
    rcases hm with (hX | hY) | (h1 | h2 | h3)
    · exact absurd (((G.distGraph 3).mem_neighborFinset u y).mp hX)
        (not_adj_distGraph_three_of_adj huy)
    · exact hY
    · exact absurd hvu (not_adj_distGraph_three_of_common_adj hvw1 (h1 ▸ huy).symm)
    · exact absurd hw2y1_3 (not_adj_distGraph_three_of_common_adj (h2 ▸ hyy2) hy1y2.symm)
    · exact absurd (h3 ▸ huy) hnuw3
  have hnv2y : ¬ (G.distGraph 3).Adj v₂ y :=
    hw2v2 ▸ not_adj_distGraph_three_of_common_adj hw2u huy
  obtain ⟨_, t, _, _, hty, _, hvt2, _, _⟩ := exists_path_of_edist_eq_three
    (SimpleGraph.distGraph_adj.mp (((G.distGraph 3).mem_neighborFinset v y).mp hyY)).2
  have hm : t ∈ X ∪ Y ∪ {v₃, w₂, w₃} := hcov' ▸ Finset.mem_univ t
  simp only [mem_union, mem_insert, mem_singleton] at hm
  rcases hm with (hX | hY) | (h1 | h2 | h3)
  · exact not_adj_distGraph_three_of_common_adj huy hty.symm
      (((G.distGraph 3).mem_neighborFinset u t).mp hX)
  · exact not_adj_distGraph_three_of_edist_le_two hvt2.le
      (((G.distGraph 3).mem_neighborFinset v t).mp hY)
  · rw [h1, SimpleGraph.edist_eq_one_iff_adj.mpr hvw1] at hvt2; exact absurd hvt2 (by decide)
  · exact htwo_all y hyY hnv2y v₃ x₁ (Finset.mem_insert_self v₃ X) (Finset.mem_insert_of_mem hx1X)
      hv3ne (not_adj_distGraph_three_of_common_adj (h2 ▸ hty).symm hw1w2.symm)
      (not_adj_distGraph_three_of_common_adj hyy2 hy2x1)
  · exact htwo_all y hyY hnv2y v' x₁ (Finset.mem_insert_of_mem hv'X) (Finset.mem_insert_of_mem hx1X)
      hx1ne.symm (not_adj_distGraph_three_of_common_adj (h3 ▸ hty).symm hv'w3.symm)
      (not_adj_distGraph_three_of_common_adj hyy2 hy2x1)

private theorem odd_case4b_ell2_adj12 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ : V}
    (hcf : (G.distGraph 3).CliqueFree 3) (hn : 19 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset)
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (hXcard : #((G.distGraph 3).neighborFinset u) = (Fintype.card V - 3) / 2)
    (hYcard : #((G.distGraph 3).neighborFinset v) = (Fintype.card V - 3) / 2)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXV : Disjoint ((G.distGraph 3).neighborFinset u) {v₁, v₂, v₃})
    (hYV : Disjoint ((G.distGraph 3).neighborFinset v) {v₁, v₂, v₃})
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₁, v₂, v₃} = Finset.univ)
    (hX3z : #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) = 0)
    (hY1z : #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset v) = 0)
    (hell2 : remEdges (G.distGraph 3) v₁ v₂ v₃ = 2)
    (h12a : (G.distGraph 3).Adj v₁ v₂) : False := by
  obtain ⟨hvu, hvX, hXY, hXind, hYind, hYdeg, _⟩ :=
    odd_part_basics G hcf hn hodd he huY hXcard hYcard
  set X := (G.distGraph 3).neighborFinset u
  set Y := (G.distGraph 3).neighborFinset v
  obtain ⟨k, hk⟩ := hodd
  have hdisj12 : Disjoint ((G.distGraph 3).neighborFinset v₁ ∩ X)
      ((G.distGraph 3).neighborFinset v₂ ∩ X) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ not_adj_of_cliqueFree_three hcf
      (((G.distGraph 3).mem_neighborFinset v₁ x).mp (mem_inter.mp h1).1).symm
      (((G.distGraph 3).mem_neighborFinset v₂ x).mp (mem_inter.mp h2).1).symm h12a
  have hsub12 : ((G.distGraph 3).neighborFinset v₁ ∩ X) ∪ ((G.distGraph 3).neighborFinset v₂ ∩ X) ⊆
      X.erase v := Finset.union_subset
    (card_inter_le_half_sub_five (G.distGraph 3) hvX hYV (by simp : v₁ ∈ _) hXcard).1
    (card_inter_le_half_sub_five (G.distGraph 3) hvX hYV (by simp : v₂ ∈ _) hXcard).1
  have hX12_le : #((G.distGraph 3).neighborFinset v₁ ∩ X) +
      #((G.distGraph 3).neighborFinset v₂ ∩ X) ≤ (Fintype.card V - 5) / 2 := by
    have hc := Finset.card_le_card hsub12
    rw [Finset.card_union_of_disjoint hdisj12, Finset.card_erase_of_mem hvX, hXcard] at hc; omega
  have hX12_ge : (Fintype.card V - 5) / 2 ≤ #((G.distGraph 3).neighborFinset v₁ ∩ X) +
      #((G.distGraph 3).neighborFinset v₂ ∩ X) := by
    have h := eq_X_1_large_odd (G.distGraph 3) h12 h13 h23 hXY hXV hYV hcov hXind hYind hYdeg
      (by omega) he (by omega)
    omega
  have hX12_eq : ((G.distGraph 3).neighborFinset v₁ ∩ X) ∪ ((G.distGraph 3).neighborFinset v₂ ∩ X) =
      X.erase v := Finset.eq_of_subset_of_card_le hsub12 (by
    rw [Finset.card_union_of_disjoint hdisj12, Finset.card_erase_of_mem hvX, hXcard]; omega)
  have hY1_empty : ∀ y ∈ Y, ¬ (G.distGraph 3).Adj y v₁ := fun y hy h ↦ by
    have := Finset.card_pos.mpr ⟨y, mem_inter.mpr
      ⟨((G.distGraph 3).mem_neighborFinset v₁ y).mpr h.symm, hy⟩⟩
    omega
  have hX3_empty : ∀ x ∈ X, ¬ (G.distGraph 3).Adj x v₃ := fun x hx h ↦ by
    have := Finset.card_pos.mpr ⟨x, mem_inter.mpr
      ⟨((G.distGraph 3).mem_neighborFinset v₃ x).mpr h.symm, hx⟩⟩
    omega
  have hdegY : ∀ w ∈ Y, ¬ (G.distGraph 3).Adj v₂ w → (G.distGraph 3).degree w = #X :=
    fun w hw hn2 ↦ by
      have hle := hYdeg w hw
      by_contra hne
      have hlt : (G.distGraph 3).degree w + 1 ≤ #X := by omega
      have hcb : claimBound ((G.distGraph 3).neighborFinset v₁ ∩ X)
          ((G.distGraph 3).neighborFinset v₂ ∩ X) ((G.distGraph 3).neighborFinset v₃ ∩ X)
          (nbhdMask (G.distGraph 3) v₁ v₂ v₃ w) = 0 := by
        have hmask : nbhdMask (G.distGraph 3) v₁ v₂ v₃ w = ∅ ∨
            nbhdMask (G.distGraph 3) v₁ v₂ v₃ w = {2} := by
          by_cases h3 : (G.distGraph 3).Adj w v₃
          · exact Or.inr (nbhdMask_eq_singleton_two (hY1_empty w hw) (fun h ↦ hn2 h.symm) h3)
          · exact Or.inl (nbhdMask_eq_empty (hY1_empty w hw) (fun h ↦ hn2 h.symm) h3)
        rcases hmask with hm | hm
        · rw [hm, claimBound_empty]
        · rw [hm, claimBound_def, Finset.singleton_biUnion, tripleVert_two, hX3z]; simp
      have hdef := claim_2_1_Y_with_deficit_drop (G.distGraph 3) hcf h12 h13 h23 hXY hXV hYV hcov
        hXind hYind hYdeg hw 1 (by rw [hcb, add_zero]; exact_mod_cast hlt)
      have hsurp := surplus_ge_half_pred (n := Fintype.card V) (Δ := #Y) (by omega) (by omega)
      rw [show Fintype.card V - #Y - 3 = #X by omega] at hsurp
      have hsurpZ : (#Y : ℤ) * (#X : ℤ) + (((Fintype.card V - 1) / 2 : ℕ) : ℤ) ≤
          (#(G.distGraph 3).edgeFinset : ℤ) := by exact_mod_cast hsurp.trans he
      have hX3zZ : (#((G.distGraph 3).neighborFinset v₃ ∩ X) : ℤ) = 0 := by exact_mod_cast hX3z
      rw [hell2] at hdef
      omega
  have htwo_all : ∀ y ∈ Y, ¬ (G.distGraph 3).Adj v₂ y →
      ∀ a b, a ∈ insert v₃ X → b ∈ insert v₃ X → a ≠ b →
        ¬ (G.distGraph 3).Adj y a → ¬ (G.distGraph 3).Adj y b → False := fun y hy hn2 ↦
    (deg_eq_forces_all_but_one (G.distGraph 3) hXV hcov hYind hy (hY1_empty y hy)
      (fun h ↦ hn2 h.symm) (hdegY y hy hn2)).1
  have hdeg_all : ∀ y ∈ Y, ¬ (G.distGraph 3).Adj v₂ y →
      ∀ a ∈ insert v₃ X, ¬ (G.distGraph 3).Adj y a →
      ∀ z ∈ insert v₃ X, z ≠ a → (G.distGraph 3).Adj y z := fun y hy hn2 ↦
    (deg_eq_forces_all_but_one (G.distGraph 3) hXV hcov hYind hy (hY1_empty y hy)
      (fun h ↦ hn2 h.symm) (hdegY y hy hn2)).2
  obtain ⟨w₁, w₂, w₃, hvw1, hw1w2, hw2u, hw12, hw13, hw23, hset⟩ :=
    exists_shortest_vu_path_in_triple G huY h12 h13 h23 hcov
  have hcov' : X ∪ Y ∪ {w₁, w₂, w₃} = Finset.univ := hset ▸ hcov
  obtain ⟨_, hnuw3, ⟨v', hv'X, hvv', _, _, hv'w3⟩, ⟨u', hu'Y, huu', _, hnw2u', hu'w3⟩,
    _, _, _, _, _, _⟩ := claim_odd2 G hcf hn ⟨k, hk⟩ he huY hXcard hYcard hcov' hvw1 hw2u
  have hw1_eq_v3 : w₁ = v₃ := by
    have hv'_mem : v' ∈ ((G.distGraph 3).neighborFinset v₁ ∩ X) ∪
        ((G.distGraph 3).neighborFinset v₂ ∩ X) :=
      hX12_eq.symm ▸ Finset.mem_erase.mpr ⟨hvv'.ne.symm, hv'X⟩
    have hnw1v' : ¬ (G.distGraph 3).Adj w₁ v' :=
      not_adj_distGraph_three_of_common_adj hvw1.symm hvv'
    have hnw3v' : ¬ (G.distGraph 3).Adj w₃ v' := not_adj_distGraph_three_of_adj hv'w3.symm
    have hw1m : w₁ ∈ ({v₁, v₂, v₃} : Finset V) := hset ▸ by simp
    have hw2m : w₂ ∈ ({v₁, v₂, v₃} : Finset V) := hset ▸ by simp
    have hw3m : w₃ ∈ ({v₁, v₂, v₃} : Finset V) := hset ▸ by simp
    have hnw12 : ¬ (G.distGraph 3).Adj w₁ w₂ := not_adj_distGraph_three_of_adj hw1w2
    simp only [mem_insert, mem_singleton] at hw1m hw2m hw3m
    rcases hw1m with h1a | h1b | h1c
    · rcases hw2m with h2a | h2b | h2c
      · exact absurd (h1a.trans h2a.symm) hw12
      · exact absurd (by rw [h1a, h2b]; exact h12a) hnw12
      · rcases hw3m with h3a | h3b | h3c
        · exact absurd (h1a.trans h3a.symm) hw13
        · rcases mem_union.mp hv'_mem with h1 | h2
          · exact absurd (((G.distGraph 3).mem_neighborFinset v₁ v').mp (mem_inter.mp h1).1)
              (h1a ▸ hnw1v')
          · exact absurd (((G.distGraph 3).mem_neighborFinset v₂ v').mp (mem_inter.mp h2).1)
              (h3b ▸ hnw3v')
        · exact absurd (h2c.trans h3c.symm) hw23
    · rcases hw2m with h2a | h2b | h2c
      · exact absurd (by rw [h1b, h2a]; exact h12a.symm) hnw12
      · exact absurd (h1b.trans h2b.symm) hw12
      · rcases hw3m with h3a | h3b | h3c
        · rcases mem_union.mp hv'_mem with h1 | h2
          · exact absurd (((G.distGraph 3).mem_neighborFinset v₁ v').mp (mem_inter.mp h1).1)
              (h3a ▸ hnw3v')
          · exact absurd (((G.distGraph 3).mem_neighborFinset v₂ v').mp (mem_inter.mp h2).1)
              (h1b ▸ hnw1v')
        · exact absurd (h1b.trans h3b.symm) hw13
        · exact absurd (h2c.trans h3c.symm) hw23
    · exact h1c
  subst hw1_eq_v3
  have hpair : (w₂ = v₁ ∧ w₃ = v₂) ∨ (w₂ = v₂ ∧ w₃ = v₁) := by
    have hw2m : w₂ ∈ ({v₁, v₂, w₁} : Finset V) := hset ▸ by simp
    have hw3m : w₃ ∈ ({v₁, v₂, w₁} : Finset V) := hset ▸ by simp
    simp only [mem_insert, mem_singleton] at hw2m hw3m
    rcases hw2m with h2a | h2b | h2c <;> rcases hw3m with h3a | h3b | h3c
    · exact absurd (h2a.trans h3a.symm) hw23
    · exact Or.inl ⟨h2a, h3b⟩
    · exact absurd h3c.symm hw13
    · exact Or.inr ⟨h2b, h3a⟩
    · exact absurd (h2b.trans h3b.symm) hw23
    · exact absurd h3c.symm hw13
    · exact absurd h2c.symm hw12
    · exact absurd h2c.symm hw12
    · exact absurd h2c.symm hw12
  have hw2w3_3 : (G.distGraph 3).Adj w₂ w₃ := by
    rcases hpair with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2, h3]; exact h12a
    · rw [h2, h3]; exact h12a.symm
  have hnw2u'_3 : ¬ (G.distGraph 3).Adj w₂ u' := not_adj_distGraph_three_of_common_adj hw2u huu'
  have hnw3u'_3 : ¬ (G.distGraph 3).Adj w₃ u' := not_adj_distGraph_three_of_adj hu'w3.symm
  have hnv2u' : ¬ (G.distGraph 3).Adj v₂ u' := by
    rcases hpair with ⟨_, h3⟩ | ⟨h2, _⟩
    · exact h3 ▸ hnw3u'_3
    · exact h2 ▸ hnw2u'_3
  have hu'_all : ∀ z ∈ insert w₁ X, z ≠ v' → (G.distGraph 3).Adj u' z :=
    hdeg_all u' hu'Y hnv2u' v' (Finset.mem_insert_of_mem hv'X)
      (not_adj_distGraph_three_of_common_adj hu'w3 hv'w3.symm)
  have hu'w1 : (G.distGraph 3).Adj u' w₁ := hu'_all w₁ (Finset.mem_insert_self w₁ X)
    (fun h ↦ Finset.disjoint_left.mp hXV hv'X (by simp [h]))
  have hall_case3 : ∀ x₁ ∈ X, x₁ ≠ v' → G.Adj v' x₁ ∧ ¬ G.Adj w₃ x₁ := fun x₁ hx1X hx1ne ↦ by
    obtain ⟨p, q, hu'p, hpq, hqx1, _, hu'q2, hpx1_2, _⟩ := exists_path_of_edist_eq_three
      (SimpleGraph.distGraph_adj.mp (hu'_all x₁ (Finset.mem_insert_of_mem hx1X) hx1ne)).2
    have hpm : p ∈ X ∪ Y ∪ {w₁, w₂, w₃} := hcov' ▸ Finset.mem_univ p
    simp only [mem_union, mem_insert, mem_singleton] at hpm
    rcases hpm with (hpX | hpY) | (hp1 | hp2 | hp3)
    · by_cases hpv' : p = v'
      · exact absurd (((G.distGraph 3).mem_neighborFinset v u').mp hu'Y)
          (not_adj_distGraph_three_of_common_adj hvv' (hpv' ▸ hu'p.symm))
      · exact absurd (hu'_all p (Finset.mem_insert_of_mem hpX) hpv')
          (not_adj_distGraph_three_of_adj hu'p)
    · have hqm : q ∈ X ∪ Y ∪ {w₁, w₂, w₃} := hcov' ▸ Finset.mem_univ q
      simp only [mem_union, mem_insert, mem_singleton] at hqm
      rcases hqm with (hqX | hqY) | (hq1 | hq2 | hq3)
      · by_cases hqv' : q = v'
        · exact absurd (((G.distGraph 3).mem_neighborFinset v p).mp hpY)
            (not_adj_distGraph_three_of_common_adj hvv' (hqv' ▸ hpq.symm))
        · exact absurd (hu'_all q (Finset.mem_insert_of_mem hqX) hqv')
            (not_adj_distGraph_three_of_edist_le_two hu'q2.le)
      · have hqne : q ≠ u := fun h ↦ not_adj_distGraph_three_of_adj (h ▸ hqx1)
          (((G.distGraph 3).mem_neighborFinset u x₁).mp hx1X)
        exact absurd (odd_case4b_ell2_case_ii G hXV hcov' hYind hY1z hpair hvu hvw1 hw1w2 hw2u
          hnuw3 hv'X hvv' hv'w3 huu' hu'w3 hu'_all hx1X hx1ne hpY hqY hqne hu'p hpq hqx1 htwo_all)
          id
      · exact absurd hu'w1 (not_adj_distGraph_three_of_edist_le_two (hq1 ▸ hu'q2.le))
      · have hnw2p : ¬ (G.distGraph 3).Adj w₂ p := not_adj_distGraph_three_of_adj (hq2 ▸ hpq).symm
        have hnw3p : ¬ (G.distGraph 3).Adj w₃ p :=
          not_adj_distGraph_three_of_common_adj hu'w3.symm hu'p
        have hnv2p : ¬ (G.distGraph 3).Adj v₂ p := by
          rcases hpair with ⟨_, h3⟩ | ⟨h2, _⟩
          · exact h3 ▸ hnw3p
          · exact h2 ▸ hnw2p
        exact absurd (htwo_all p hpY hnv2p w₁ x₁ (Finset.mem_insert_self w₁ X)
          (Finset.mem_insert_of_mem hx1X)
          (fun h ↦ Finset.disjoint_left.mp hXV hx1X (by simp [h]))
          (not_adj_distGraph_three_of_common_adj (hq2 ▸ hpq) hw1w2.symm)
          (not_adj_distGraph_three_of_common_adj hpq hqx1)) id
      · rw [hq3, SimpleGraph.edist_eq_one_iff_adj.mpr hu'w3] at hu'q2
        exact absurd hu'q2 (by decide)
    · exact absurd hu'w1 (not_adj_distGraph_three_of_adj (hp1 ▸ hu'p))
    · exact absurd (hp2 ▸ hu'p).symm hnw2u'
    · have hqm : q ∈ X ∪ Y ∪ {w₁, w₂, w₃} := hcov' ▸ Finset.mem_univ q
      simp only [mem_union, mem_insert, mem_singleton] at hqm
      rcases hqm with (hqX | hqY) | (hq1 | hq2 | hq3)
      · by_cases hqv' : q = v'
        · refine ⟨hqv' ▸ hqx1, fun h ↦ ?_⟩
          rw [hp3, SimpleGraph.edist_eq_one_iff_adj.mpr h] at hpx1_2
          exact absurd hpx1_2 (by decide)
        · exact absurd (hu'_all q (Finset.mem_insert_of_mem hqX) hqv')
            (not_adj_distGraph_three_of_edist_le_two hu'q2.le)
      · have hqne : q ≠ u := fun h ↦ hnuw3 (h ▸ (hp3 ▸ hpq).symm)
        exact absurd (odd_case4b_ell2_case_i G hXV hcov' hYind hpair hvu hvw1 hw1w2 hw2u hnuw3
          hw2w3_3 hv'X hv'w3 huu' hu'w3 hx1X hx1ne hqY hqne (hp3 ▸ hpq) hqx1 hdeg_all) id
      · exact absurd hu'w1 (not_adj_distGraph_three_of_edist_le_two (hq1 ▸ hu'q2.le))
      · exact absurd hw2w3_3 (not_adj_distGraph_three_of_adj (hq2 ▸ hp3 ▸ hpq).symm)
      · exact absurd (hp3.trans hq3.symm) hpq.ne
  have hXw3_empty : ∀ x ∈ X, ¬ (G.distGraph 3).Adj w₃ x := fun x hx ↦ by
    by_cases hxv' : x = v'
    · exact not_adj_distGraph_three_of_adj (hxv' ▸ hv'w3.symm)
    · exact not_adj_distGraph_three_of_common_adj hv'w3.symm (hall_case3 x hx hxv').1
  have hXw2_all : ∀ x ∈ X.erase v, (G.distGraph 3).Adj w₂ x := fun x hx ↦ by
    have hm : x ∈ ((G.distGraph 3).neighborFinset v₁ ∩ X) ∪
        ((G.distGraph 3).neighborFinset v₂ ∩ X) := hX12_eq.symm ▸ hx
    rcases mem_union.mp hm with h1 | h2
    · rcases hpair with ⟨h2p, _⟩ | ⟨_, h3p⟩
      · exact h2p ▸ ((G.distGraph 3).mem_neighborFinset v₁ x).mp (mem_inter.mp h1).1
      · exact absurd (h3p ▸ ((G.distGraph 3).mem_neighborFinset v₁ x).mp (mem_inter.mp h1).1)
          (hXw3_empty x (Finset.mem_erase.mp hx).2)
    · rcases hpair with ⟨_, h3p⟩ | ⟨h2p, _⟩
      · exact absurd (h3p ▸ ((G.distGraph 3).mem_neighborFinset v₂ x).mp (mem_inter.mp h2).1)
          (hXw3_empty x (Finset.mem_erase.mp hx).2)
      · exact h2p ▸ ((G.distGraph 3).mem_neighborFinset v₂ x).mp (mem_inter.mp h2).1
  have hpos_X : 0 < #((X.erase v).erase v') := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvv'.ne.symm, hv'X⟩),
      Finset.card_erase_of_mem hvX, hXcard]
    omega
  obtain ⟨v'', hv''_mem⟩ := Finset.card_pos.mp hpos_X
  have hv''_nev' : v'' ≠ v' := (Finset.mem_erase.mp hv''_mem).1
  have hv''_ev : v'' ∈ X.erase v := (Finset.mem_erase.mp hv''_mem).2
  have hv''X : v'' ∈ X := (Finset.mem_erase.mp hv''_ev).2
  have hw2v'' : (G.distGraph 3).Adj w₂ v'' := hXw2_all v'' hv''_ev
  obtain ⟨hv'v'', hnw3v''⟩ := hall_case3 v'' hv''X hv''_nev'
  have hnv''w1 : ¬ G.Adj v'' w₁ := fun h ↦
    not_adj_distGraph_three_of_common_adj hw1w2.symm h.symm hw2v''
  have hv''w1_le2 : G.edist v'' w₁ ≤ 2 := edist_le_two_of_le_three_of_not_adj3
    (edist_le_three_of_adj3 hv'v''.symm hvv'.symm hvw1) (hX3_empty v'' hv''X)
  obtain ⟨z, hv''z, hzw1⟩ := exists_common_nbr_of_edist_le_two
    (fun h ↦ Finset.disjoint_left.mp hXV hv''X (by simp [h])) hnv''w1 hv''w1_le2
  have hzv : z = v := by
    have hm : z ∈ X ∪ Y ∪ {w₁, w₂, w₃} := hcov' ▸ Finset.mem_univ z
    simp only [mem_union, mem_insert, mem_singleton] at hm
    rcases hm with (hX | hY) | (h1 | h2 | h3)
    · by_contra hne
      exact not_adj_distGraph_three_of_common_adj hw1w2.symm hzw1.symm
        (hXw2_all z (Finset.mem_erase.mpr ⟨hne, hX⟩))
    · exact absurd (((G.distGraph 3).mem_neighborFinset v z).mp hY)
        (not_adj_distGraph_three_of_common_adj hvw1 hzw1.symm)
    · exact absurd h1 hzw1.ne
    · exact absurd hw2v'' (not_adj_distGraph_three_of_adj (h2 ▸ hv''z).symm)
    · exact absurd (h3 ▸ hv''z).symm hnw3v''
  have hvv'' : G.Adj v v'' := (hzv ▸ hv''z).symm
  obtain ⟨p, _, hv''p, _, _, _, _, hpu2, _⟩ := exists_path_of_edist_eq_three
    (SimpleGraph.distGraph_adj.mp (((G.distGraph 3).mem_neighborFinset u v'').mp hv''X).symm).2
  have hm : p ∈ X ∪ Y ∪ {w₁, w₂, w₃} := hcov' ▸ Finset.mem_univ p
  simp only [mem_union, mem_insert, mem_singleton] at hm
  rcases hm with (hX | hY) | (h1 | h2 | h3)
  · exact not_adj_distGraph_three_of_edist_le_two (by rw [SimpleGraph.edist_comm, hpu2])
      (((G.distGraph 3).mem_neighborFinset u p).mp hX)
  · exact not_adj_distGraph_three_of_common_adj hvv'' hv''p
      (((G.distGraph 3).mem_neighborFinset v p).mp hY)
  · exact hnv''w1 (h1 ▸ hv''p)
  · exact not_adj_distGraph_three_of_adj (h2 ▸ hv''p).symm hw2v''
  · exact hnw3v'' (h3 ▸ hv''p).symm

private theorem odd_case4b_ell2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ : V}
    (hcf : (G.distGraph 3).CliqueFree 3) (hn : 19 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset)
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (hXcard : #((G.distGraph 3).neighborFinset u) = (Fintype.card V - 3) / 2)
    (hYcard : #((G.distGraph 3).neighborFinset v) = (Fintype.card V - 3) / 2)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXV : Disjoint ((G.distGraph 3).neighborFinset u) {v₁, v₂, v₃})
    (hYV : Disjoint ((G.distGraph 3).neighborFinset v) {v₁, v₂, v₃})
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₁, v₂, v₃} = Finset.univ)
    (hX3z : #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) = 0)
    (hY1z : #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset v) = 0)
    (hell2 : remEdges (G.distGraph 3) v₁ v₂ v₃ = 2) : False := by
  by_cases h12a : (G.distGraph 3).Adj v₁ v₂
  · exact odd_case4b_ell2_adj12 G hcf hn hodd he huY hXcard hYcard h12 h13 h23 hXV hYV hcov
      hX3z hY1z hell2 h12a
  · have h23a : (G.distGraph 3).Adj v₂ v₃ := by
      rw [remEdges_def] at hell2
      by_contra h23n
      split_ifs at hell2 <;> omega
    have hvu : (G.distGraph 3).Adj v u := ((G.distGraph 3).mem_neighborFinset v u).mp huY
    have hvX : v ∈ (G.distGraph 3).neighborFinset u :=
      ((G.distGraph 3).mem_neighborFinset u v).mpr hvu.symm
    have hset : ({v₃, v₂, v₁} : Finset V) = {v₁, v₂, v₃} := by ext z; simp; tauto
    exact odd_case4b_ell2_adj12 G hcf hn hodd he hvX hYcard hXcard h23.symm h13.symm h12.symm
      (hset ▸ hYV) (hset ▸ hXV)
      (by rw [Finset.union_comm ((G.distGraph 3).neighborFinset v), hset]; exact hcov)
      hY1z hX3z (by rw [remEdges_swap_13]; exact hell2) h23a.symm

private theorem odd_case4b_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ : V}
    (hcf : (G.distGraph 3).CliqueFree 3) (hn : 19 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset)
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (hXcard : #((G.distGraph 3).neighborFinset u) = (Fintype.card V - 3) / 2)
    (hYcard : #((G.distGraph 3).neighborFinset v) = (Fintype.card V - 3) / 2)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXV : Disjoint ((G.distGraph 3).neighborFinset u) {v₁, v₂, v₃})
    (hYV : Disjoint ((G.distGraph 3).neighborFinset v) {v₁, v₂, v₃})
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₁, v₂, v₃} = Finset.univ)
    (hX3z : #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) = 0)
    (hY1z : #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset v) = 0) :
    False := by
  have hell := remEdges_le_two_of_cliqueFree_three hcf v₁ v₂ v₃
  rcases show remEdges (G.distGraph 3) v₁ v₂ v₃ = 0 ∨ remEdges (G.distGraph 3) v₁ v₂ v₃ = 1 ∨
      remEdges (G.distGraph 3) v₁ v₂ v₃ = 2 by omega with h0 | h1 | h2
  · exact odd_case4b_ell0 G hcf hn hodd he huY hXcard hYcard h12 h13 h23 hXV hYV hcov hX3z hY1z h0
  · exact odd_case4b_ell1 G hcf hn hodd he huY hXcard hYcard h12 h13 h23 hXV hYV hcov hX3z hY1z h1
  · exact odd_case4b_ell2 G hcf hn hodd he huY hXcard hYcard h12 h13 h23 hXV hYV hcov hX3z hY1z h2

/-! ## Section 6: Public Case 4 Contradiction -/

/-- Eliminates Case 4 (`Odd n`, `n ≥ 19`, `|X₃| = 0`, and `|Y₁| = 0 ∨ |Y₂| = 0 ∨ |Y₃| = 0`) of the
Turán upper bound proof for triangle-free distance-three graphs. -/
theorem odd_case4_contradiction {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ : V}
    (hcf : (G.distGraph 3).CliqueFree 3) (hn : 19 ≤ Fintype.card V) (hodd : Odd (Fintype.card V))
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset)
    (hmax : ∀ w, (G.distGraph 3).degree w ≤ (G.distGraph 3).degree v)
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXV : Disjoint ((G.distGraph 3).neighborFinset u) {v₁, v₂, v₃})
    (hYV : Disjoint ((G.distGraph 3).neighborFinset v) {v₁, v₂, v₃})
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₁, v₂, v₃} = Finset.univ)
    (hord12 : #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset u) ≤
      #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset u))
    (hX3z : #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) = 0)
    (hYzero : #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset v) = 0 ∨
      #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset v) = 0 ∨
      #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset v) = 0) :
    False := by
  have hΔ := max_deg_eq_half_sub_three_of_odd G hn hodd hcf he hmax
  have hvu : (G.distGraph 3).Adj v u := ((G.distGraph 3).mem_neighborFinset v u).mp huY
  have hXY := disjoint_neighborFinset_of_cliqueFree_three hcf hvu
  have hpart := card_part3_odd h12 h13 h23 hXY hXV hYV hcov
  have hYcard : #((G.distGraph 3).neighborFinset v) = (Fintype.card V - 3) / 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
  have hXcard : #((G.distGraph 3).neighborFinset u) = (Fintype.card V - 3) / 2 := by
    obtain ⟨k, hk⟩ := hodd; omega
  rcases hYzero with hY1z | hY2z | hY3z
  · exact odd_case4b_contradiction G hcf hn hodd he huY hXcard hYcard h12 h13 h23 hXV hYV hcov
      hX3z hY1z
  · have hset : ({v₂, v₁, v₃} : Finset V) = {v₁, v₂, v₃} := by ext z; simp; tauto
    exact odd_case4b_contradiction G hcf hn hodd he huY hXcard hYcard h12.symm h23 h13
      (hset ▸ hXV) (hset ▸ hYV) (hset ▸ hcov) hX3z hY2z
  · exact odd_case4a_contradiction G hcf hn hodd he huY hXcard hYcard h12 h13 h23 hXV hYV hcov
      hord12 hX3z hY3z

end Papers.arxiv_2604_28060
