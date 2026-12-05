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

public import Papers.arxiv_2604_28060.DistanceThree.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Triangle-Free Distance-Three Graphs: Even Order, Case 2.3 (`|X₃| = 0`, `|Y₁|, |Y₂| ≥ 1`)

Eliminates Case 2.3 (`Even n`, `|X₃| = 0`, `v₁v₂ ∉ E(G₃)`, `|Y₁| ≥ 1`, `|Y₂| ≥ 1`) in the proof of
the Turán upper bound for triangle-free distance-three graphs on `n ≥ 18` vertices under standard
Lean axioms:

- Step 1: Forces `Y₁ = Y₂ = {y₁}` for a unique `y₁ ∈ Y` via `claim_2_1_Y` and `surplus_ge_nine`.
- Step 2: Eliminates `v₃y₁ ∈ E(G₃)` by forcing `X₁ = X₂ = X \ {v}` and chasing a shortest `v`–`y₁`
  path and shortest `a₁`–`u` path.
- Step 3: Rules out `ℓ = 0` directly from `claim_2_1_Y`.
- Step 4: Rules out `ℓ = 2` (`v₁v₃, v₂v₃ ∈ E(G₃)`) via shortest `vᵢ`–`v₃` and `vⱼ`–`v₃` paths,
  using `claim_2_1_X_with_deficit` in the subcase `a₁ = v`, `b₂ ∈ X`.
- Step 5: Rules out `ℓ = 1` (`X₁ = X₂ = X \ {v}`, `Y₃ = Y \ {y₁, u}`) by case analysis over the
  four admissible shortest `v`–`u` paths.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2604_28060

/-! ## Section 1: Arithmetic, Path, and Edge-Counting Helpers -/

private theorem card_part3 {V : Type*} [Fintype V] [DecidableEq V] {X Y : Finset V} {v₁ v₂ v₃ : V}
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ) : #X + #Y + 3 = Fintype.card V := by
  have hc := congrArg Finset.card hcov
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hXV, hYV⟩),
    Finset.card_union_of_disjoint hXY, Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_pair h23, Finset.card_univ] at hc
  omega

private theorem even_sq_div_four (k : ℕ) (hk : 1 ≤ k) : (2 * k - 2) ^ 2 / 4 = (k - 1) ^ 2 := by
  have h4 : (2 * k - 2) ^ 2 = 4 * (k - 1) ^ 2 := by
    zify [show 2 ≤ 2 * k by omega, hk]; ring
  rw [h4, Nat.mul_div_cancel_left _ (by omega)]

private theorem even_amgm_contradiction {k Δ x E : ℕ} (hk : 9 ≤ k) (hΔ : k - 1 ≤ Δ)
    (hsum : x + Δ + 3 = 2 * k) (he : (2 * k - 2) ^ 2 / 4 + 1 ≤ E)
    (hup : E ≤ Δ * x + x + 1) : False := by
  rw [even_sq_div_four k (by omega)] at he
  zify [show 1 ≤ k by omega] at he hup hΔ hsum
  nlinarith

private theorem even_amgm_add_three {k Δ x m E : ℕ} (hk : 9 ≤ k) (hΔ : k - 1 ≤ Δ)
    (hsum : x + Δ + 3 = 2 * k) (hm : m + 1 ≤ x) (he : (2 * k - 2) ^ 2 / 4 + 1 ≤ E)
    (hup : E ≤ Δ * x + m + 3) : Δ = k - 1 ∧ x = k - 2 ∧ m = k - 3 := by
  rw [even_sq_div_four k (by omega)] at he
  have hΔ_le : Δ ≤ k - 1 := by
    by_contra hgt
    zify [show 1 ≤ k by omega] at he hup hΔ hsum hm hgt
    nlinarith
  have hΔeq : Δ = k - 1 := by omega
  have hxeq : x = k - 2 := by omega
  subst hΔeq; subst hxeq
  have hmeq : m = k - 3 := by
    zify [show 1 ≤ k by omega, show 2 ≤ k by omega, show 3 ≤ k by omega] at he hup hm ⊢
    nlinarith
  exact ⟨rfl, rfl, hmeq⟩

private theorem even_amgm_add_four {k Δ x m E : ℕ} (hk : 9 ≤ k) (hΔ : k - 1 ≤ Δ)
    (hsum : x + Δ + 3 = 2 * k) (hm : m + 1 ≤ x) (he : (2 * k - 2) ^ 2 / 4 + 1 ≤ E)
    (hup : E ≤ Δ * x + m + 4) : Δ = k - 1 ∧ x = k - 2 ∧ k - 4 ≤ m := by
  rw [even_sq_div_four k (by omega)] at he
  have hΔ_le : Δ ≤ k - 1 := by
    by_contra hgt
    zify [show 1 ≤ k by omega] at he hup hΔ hsum hm hgt
    nlinarith
  have hΔeq : Δ = k - 1 := by omega
  have hxeq : x = k - 2 := by omega
  subst hΔeq; subst hxeq
  have hmge : k - 4 ≤ m := by
    zify [show 1 ≤ k by omega, show 2 ≤ k by omega, show 4 ≤ k by omega] at he hup hm ⊢
    nlinarith
  exact ⟨rfl, rfl, hmge⟩

private theorem even_Y3_lower {k E y3 c : ℕ} (hk : 9 ≤ k)
    (he : (2 * k - 2) ^ 2 / 4 + 1 ≤ E) (hup : E ≤ (k - 1) * (k - 2) + y3 + c) :
    k - c ≤ y3 := by
  rw [even_sq_div_four k (by omega)] at he
  by_cases hck : c ≤ k
  · zify [show 1 ≤ k by omega, show 2 ≤ k by omega, hck] at he hup ⊢
    nlinarith
  · omega

private theorem distGraph_three_adj_of_walk3 {V : Type*} {G : SimpleGraph V} {a x y b : V}
    (hax : G.Adj a x) (hxy : G.Adj x y) (hyb : G.Adj y b) (hne : a ≠ b) (hnadj : ¬ G.Adj a b)
    (hno2 : ∀ z, G.Adj a z → ¬ G.Adj z b) : (G.distGraph 3).Adj a b := by
  refine SimpleGraph.distGraph_adj.mpr ⟨hne, ?_⟩
  have hle : G.edist a b ≤ 3 := by
    simpa using (SimpleGraph.Walk.cons hax (.cons hxy (.cons hyb .nil))).edist_le
  cases hed : G.edist a b with
  | top => simp [hed] at hle
  | coe d =>
    have hd0 : d ≠ 0 := fun h ↦ hne (SimpleGraph.edist_eq_zero_iff.mp (by rw [hed, h]; rfl))
    have hd1 : d ≠ 1 := fun h ↦
      hnadj (SimpleGraph.edist_eq_one_iff_adj.mp (by rw [hed, h]; rfl))
    have hd2 : d ≠ 2 := fun h ↦ by
      obtain ⟨_, _, ⟨z, haz, hzb⟩⟩ := SimpleGraph.edist_eq_two_iff.mp (by rw [hed, h]; rfl)
      exact hno2 z haz hzb.symm
    rw [hed] at hle; norm_cast at hle ⊢; omega

private theorem shortest_vu_path_in_V {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ : V}
    (hvu : (G.distGraph 3).Adj v u)
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₁, v₂, v₃} = Finset.univ) :
    ∃ w₁ w₂, G.Adj v w₁ ∧ G.Adj w₁ w₂ ∧ G.Adj w₂ u ∧
      G.edist v w₂ = 2 ∧ G.edist w₁ u = 2 ∧ w₁ ≠ w₂ ∧
      w₁ ∈ ({v₁, v₂, v₃} : Finset V) ∧ w₂ ∈ ({v₁, v₂, v₃} : Finset V) := by
  obtain ⟨w₁, w₂, h1, h2, h3, hvw1, hvw2, hw1u, hw2u⟩ :=
    exists_path_of_edist_eq_three (SimpleGraph.distGraph_adj.mp hvu).2
  have hin : ∀ w, G.edist v w ≤ 2 → G.edist w u ≤ 2 → w ∈ ({v₁, v₂, v₃} : Finset V) :=
    fun w hvw hwu ↦ by
      have hm : w ∈ (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
          {v₁, v₂, v₃} := hcov ▸ Finset.mem_univ w
      simp only [mem_union] at hm
      rcases hm with (hX | hY) | hV
      · exact absurd (((G.distGraph 3).mem_neighborFinset u w).mp hX)
          (not_adj_distGraph_three_of_edist_le_two (by rw [SimpleGraph.edist_comm]; exact hwu))
      · exact absurd (((G.distGraph 3).mem_neighborFinset v w).mp hY)
          (not_adj_distGraph_three_of_edist_le_two hvw)
      · exact hV
  exact ⟨w₁, w₂, h1, h2, h3, hvw2, hw1u, h2.ne,
    hin w₁ (by rw [hvw1]; decide) hw1u.le, hin w₂ hvw2.le (by rw [hw2u]; decide)⟩

private theorem card_edgeFinset_le_mul_add_Y {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {X Y : Finset V} {v₁ v₂ v₃ : V}
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂) (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂)
    (hXdeg : ∀ x ∈ X, H.degree x ≤ #Y) :
    #H.edgeFinset ≤ #Y * #X + #(H.neighborFinset v₁ ∩ Y) + #(H.neighborFinset v₂ ∩ Y) +
      #(H.neighborFinset v₃ ∩ Y) + remEdges H v₁ v₂ v₃ := by
  have h := card_edgeFinset_le_mul_add_X_add_remEdges H h12 h13 h23 hXY.symm hYV hXV
    (by rwa [Finset.union_comm Y X]) hYind hXind hXdeg
  rwa [mul_comm] at h

private theorem claim_2_1_X_deficit_drop {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {X Y : Finset V} {v₁ v₂ v₃ x₀ : V} {d : ℕ}
    (hcf : H.CliqueFree 3) (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂) (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂)
    (hXdeg : ∀ x ∈ X, H.degree x ≤ #Y) (hx₀ : x₀ ∈ X)
    (hdef : (H.degree x₀ : ℤ) + d ≤ (#Y : ℤ) +
      claimBound (H.neighborFinset v₁ ∩ Y) (H.neighborFinset v₂ ∩ Y)
        (H.neighborFinset v₃ ∩ Y) (nbhdMask H v₁ v₂ v₃ x₀)) :
    #H.edgeFinset + d ≤ #Y * #X + #(H.neighborFinset v₁ ∩ Y) + #(H.neighborFinset v₂ ∩ Y) +
      #(H.neighborFinset v₃ ∩ Y) + remEdges H v₁ v₂ v₃ := by
  have hc := claim_2_1_X_with_deficit H hcf h12 h13 h23 hXY hXV hYV hcov hXind hYind hXdeg
    hx₀ d hdef
  have hnp : ∀ (n : ℕ) (b : ℤ), (n : ℤ) * min b 0 ≤ 0 := fun n b ↦
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (min_le_right b 0)
  have hsum_le :
      (countExact H X v₁ v₂ v₃ {0, 1, 2} : ℤ) * min (-((#((H.neighborFinset v₁ ∩ Y) ∪
        (H.neighborFinset v₂ ∩ Y) ∪ (H.neighborFinset v₃ ∩ Y)) : ℤ)) + 3) 0 +
      (countExact H X v₁ v₂ v₃ {0, 1} : ℤ) *
        min (-((#((H.neighborFinset v₁ ∩ Y) ∪ (H.neighborFinset v₂ ∩ Y)) : ℤ)) + 2) 0 +
      (countExact H X v₁ v₂ v₃ {0, 2} : ℤ) *
        min (-((#((H.neighborFinset v₁ ∩ Y) ∪ (H.neighborFinset v₃ ∩ Y)) : ℤ)) + 2) 0 +
      (countExact H X v₁ v₂ v₃ {1, 2} : ℤ) *
        min (-((#((H.neighborFinset v₂ ∩ Y) ∪ (H.neighborFinset v₃ ∩ Y)) : ℤ)) + 2) 0 +
      (countExact H X v₁ v₂ v₃ {0} : ℤ) * min (-((#(H.neighborFinset v₁ ∩ Y) : ℤ)) + 1) 0 +
      (countExact H X v₁ v₂ v₃ {1} : ℤ) * min (-((#(H.neighborFinset v₂ ∩ Y) : ℤ)) + 1) 0 +
      (countExact H X v₁ v₂ v₃ {2} : ℤ) * min (-((#(H.neighborFinset v₃ ∩ Y) : ℤ)) + 1) 0 ≤ 0 := by
    refine add_nonpos (add_nonpos (add_nonpos (add_nonpos (add_nonpos (add_nonpos
      (hnp _ _) (hnp _ _)) (hnp _ _)) (hnp _ _)) (hnp _ _)) (hnp _ _)) (hnp _ _)
  have hle : (#H.edgeFinset : ℤ) + (d : ℤ) ≤ (#Y : ℤ) * (#X : ℤ) +
      (#(H.neighborFinset v₁ ∩ Y) : ℤ) + (#(H.neighborFinset v₂ ∩ Y) : ℤ) +
      (#(H.neighborFinset v₃ ∩ Y) : ℤ) + (remEdges H v₁ v₂ v₃ : ℤ) := by linarith
  exact_mod_cast hle

private theorem claim_2_1_Y_single_mask {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {X Y : Finset V} {v₁ v₂ v₃ : V}
    (hcf : H.CliqueFree 3) (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂) (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂)
    (hYdeg : ∀ y ∈ Y, H.degree y ≤ #X) (hX3 : #(H.neighborFinset v₃ ∩ X) = 0)
    {y₁ : V} (hy₁ : y₁ ∈ Y) (hy1_1 : H.Adj v₁ y₁) (hy1_2 : H.Adj v₂ y₁) :
    #H.edgeFinset ≤ #Y * #X + #(H.neighborFinset v₂ ∩ X) +
      (if H.Adj v₃ y₁ then 3 else 2) + remEdges H v₁ v₂ v₃ := by
  set X₁ := H.neighborFinset v₁ ∩ X
  set X₂ := H.neighborFinset v₂ ∩ X
  set X₃ := H.neighborFinset v₃ ∩ X
  have hc := claim_2_1_Y H hcf h12 h13 h23 hXY hXV hYV hcov hXind hYind hYdeg
  have hnp : ∀ (n : ℕ) (b : ℤ), (n : ℤ) * min b 0 ≤ 0 := fun n b ↦
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (min_le_right b 0)
  have h1 := hnp (countExact H Y v₁ v₂ v₃ {0, 2}) (-((#(X₁ ∪ X₃) : ℤ)) + 2)
  have h2 := hnp (countExact H Y v₁ v₂ v₃ {1, 2}) (-((#(X₂ ∪ X₃) : ℤ)) + 2)
  have h3 := hnp (countExact H Y v₁ v₂ v₃ {0}) (-((#X₁ : ℤ)) + 1)
  have h4 := hnp (countExact H Y v₁ v₂ v₃ {1}) (-((#X₂ : ℤ)) + 1)
  have h5 := hnp (countExact H Y v₁ v₂ v₃ {2}) (-((#X₃ : ℤ)) + 1)
  have hX1_le12 : #X₁ ≤ #(X₁ ∪ X₂) := Finset.card_le_card subset_union_left
  have hX1_le123 : #X₁ ≤ #(X₁ ∪ X₂ ∪ X₃) :=
    Finset.card_le_card (subset_union_left.trans subset_union_left)
  have hX3z : (#X₃ : ℤ) = 0 := by exact_mod_cast hX3
  by_cases hy1_3 : H.Adj v₃ y₁
  · have hmask : nbhdMask H v₁ v₂ v₃ y₁ = {0, 1, 2} := by
      ext i; fin_cases i <;> simp [mem_nbhdMask, hy1_1.symm, hy1_2.symm, hy1_3.symm]
    have hc123 : (1 : ℤ) ≤ (countExact H Y v₁ v₂ v₃ {0, 1, 2} : ℤ) := by
      rw [countExact_def]
      exact_mod_cast Finset.card_pos.mpr ⟨y₁, Finset.mem_filter.mpr ⟨hy₁, hmask⟩⟩
    have h01 := hnp (countExact H Y v₁ v₂ v₃ {0, 1}) (-((#(X₁ ∪ X₂) : ℤ)) + 2)
    have h012 : (countExact H Y v₁ v₂ v₃ {0, 1, 2} : ℤ) *
        min (-((#(X₁ ∪ X₂ ∪ X₃) : ℤ)) + 3) 0 ≤ -(#X₁ : ℤ) + 3 :=
      (mul_le_mul_of_nonpos_right hc123 (min_le_right _ _)).trans
        (by rw [one_mul]; exact (min_le_left _ _).trans (by omega))
    have hle : (#H.edgeFinset : ℤ) ≤
        (#Y : ℤ) * (#X : ℤ) + (#X₂ : ℤ) + 3 + (remEdges H v₁ v₂ v₃ : ℤ) := by linarith
    simp only [hy1_3, ↓reduceIte]; exact_mod_cast hle
  · have hmask : nbhdMask H v₁ v₂ v₃ y₁ = {0, 1} := by
      have hny3 : ¬ H.Adj y₁ v₃ := fun h ↦ hy1_3 h.symm
      ext i; fin_cases i <;> simp [mem_nbhdMask, hy1_1.symm, hy1_2.symm, hny3]
    have hc01 : (1 : ℤ) ≤ (countExact H Y v₁ v₂ v₃ {0, 1} : ℤ) := by
      rw [countExact_def]
      exact_mod_cast Finset.card_pos.mpr ⟨y₁, Finset.mem_filter.mpr ⟨hy₁, hmask⟩⟩
    have h012 := hnp (countExact H Y v₁ v₂ v₃ {0, 1, 2}) (-((#(X₁ ∪ X₂ ∪ X₃) : ℤ)) + 3)
    have h01 : (countExact H Y v₁ v₂ v₃ {0, 1} : ℤ) * min (-((#(X₁ ∪ X₂) : ℤ)) + 2) 0 ≤
        -(#X₁ : ℤ) + 2 :=
      (mul_le_mul_of_nonpos_right hc01 (min_le_right _ _)).trans
        (by rw [one_mul]; exact (min_le_left _ _).trans (by omega))
    have hle : (#H.edgeFinset : ℤ) ≤
        (#Y : ℤ) * (#X : ℤ) + (#X₂ : ℤ) + 2 + (remEdges H v₁ v₂ v₃ : ℤ) := by linarith
    simp only [hy1_3, ↓reduceIte]; exact_mod_cast hle

private theorem nbhdMask_eq_zero {V : Type*} {H : SimpleGraph V} [DecidableRel H.Adj]
    {v₁ v₂ v₃ w : V} (h1 : H.Adj v₁ w) (h2 : ¬ H.Adj w v₂) (h3 : ¬ H.Adj w v₃) :
    nbhdMask H v₁ v₂ v₃ w = {0} := by
  ext i; fin_cases i <;> simp [mem_nbhdMask, h1.symm, h2, h3]

private theorem claim_2_1_Y_two_distinct {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {X Y : Finset V} {v₁ v₂ v₃ : V}
    (hcf : H.CliqueFree 3) (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂) (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂)
    (hYdeg : ∀ y ∈ Y, H.degree y ≤ #X) (hX3 : #(H.neighborFinset v₃ ∩ X) = 0)
    {a b : V} (ha : a ∈ H.neighborFinset v₁ ∩ Y) (hb : b ∈ H.neighborFinset v₂ ∩ Y) (hab : a ≠ b) :
    (#H.edgeFinset : ℤ) ≤ (#Y : ℤ) * (#X : ℤ) + 8 := by
  set X₁ := H.neighborFinset v₁ ∩ X
  set X₂ := H.neighborFinset v₂ ∩ X
  set X₃ := H.neighborFinset v₃ ∩ X
  have hc := claim_2_1_Y H hcf h12 h13 h23 hXY hXV hYV hcov hXind hYind hYdeg
  let masks : Finset (Finset (Fin 3)) := {{0, 1, 2}, {0, 1}, {0, 2}, {1, 2}, {0}, {1}, {2}}
  let f : Finset (Fin 3) → ℤ := fun A ↦ (countExact H Y v₁ v₂ v₃ A : ℤ) * claimBound X₁ X₂ X₃ A
  have hsum_eq : ∑ A ∈ masks, f A =
      (countExact H Y v₁ v₂ v₃ {0, 1, 2} : ℤ) * min (-((#(X₁ ∪ X₂ ∪ X₃) : ℤ)) + 3) 0 +
      (countExact H Y v₁ v₂ v₃ {0, 1} : ℤ) * min (-((#(X₁ ∪ X₂) : ℤ)) + 2) 0 +
      (countExact H Y v₁ v₂ v₃ {0, 2} : ℤ) * min (-((#(X₁ ∪ X₃) : ℤ)) + 2) 0 +
      (countExact H Y v₁ v₂ v₃ {1, 2} : ℤ) * min (-((#(X₂ ∪ X₃) : ℤ)) + 2) 0 +
      (countExact H Y v₁ v₂ v₃ {0} : ℤ) * min (-((#X₁ : ℤ)) + 1) 0 +
      (countExact H Y v₁ v₂ v₃ {1} : ℤ) * min (-((#X₂ : ℤ)) + 1) 0 +
      (countExact H Y v₁ v₂ v₃ {2} : ℤ) * min (-((#X₃ : ℤ)) + 1) 0 := by
    have h012 : ({0, 1, 2} : Finset (Fin 3)).biUnion (tripleVert X₁ X₂ X₃) = X₁ ∪ X₂ ∪ X₃ := by
      ext z; simp
    have h01 : ({0, 1} : Finset (Fin 3)).biUnion (tripleVert X₁ X₂ X₃) = X₁ ∪ X₂ := by ext z; simp
    have h02 : ({0, 2} : Finset (Fin 3)).biUnion (tripleVert X₁ X₂ X₃) = X₁ ∪ X₃ := by ext z; simp
    have h12' : ({1, 2} : Finset (Fin 3)).biUnion (tripleVert X₁ X₂ X₃) = X₂ ∪ X₃ := by ext z; simp
    dsimp only [masks, f]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [claimBound_def, h012, h01, h02, h12', Finset.singleton_biUnion, tripleVert_zero,
      tripleVert_one, tripleVert_two]
    rw [show #({0, 1, 2} : Finset (Fin 3)) = 3 by decide,
      show #({0, 1} : Finset (Fin 3)) = 2 by decide, show #({0, 2} : Finset (Fin 3)) = 2 by decide,
      show #({1, 2} : Finset (Fin 3)) = 2 by decide, card_singleton, card_singleton, card_singleton]
    simp only [Nat.cast_ofNat, Nat.cast_one]; ring
  have hf_nonpos : ∀ A ∈ masks, f A ≤ 0 := fun A _ ↦
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (claimBound_nonpos X₁ X₂ X₃ A)
  have hcb_le : ∀ (A : Finset (Fin 3)) (i : Fin 3), i ∈ A →
      claimBound X₁ X₂ X₃ A ≤ -((#(tripleVert X₁ X₂ X₃ i) : ℤ)) + 3 := fun A i hi ↦ by
    rw [claimBound_def]
    have h1 : #(tripleVert X₁ X₂ X₃ i) ≤ #(A.biUnion fun j ↦ tripleVert X₁ X₂ X₃ j) :=
      Finset.card_le_card fun z hz ↦ Finset.mem_biUnion.mpr ⟨i, hi, hz⟩
    have h2 : #A ≤ 3 := (Finset.card_le_univ A).trans (by simp)
    exact (min_le_left _ _).trans (by omega)
  have hmem_masks : ∀ A : Finset (Fin 3), A.Nonempty → A ∈ masks := fun A hne ↦ by
    have huniv : A ∈ ({∅, {0, 1, 2}, {0, 1}, {0, 2}, {1, 2}, {0}, {1}, {2}} :
        Finset (Finset (Fin 3))) := by
      rw [show ({∅, {0, 1, 2}, {0, 1}, {0, 2}, {1, 2}, {0}, {1}, {2}} :
          Finset (Finset (Fin 3))) = Finset.univ by decide]
      exact Finset.mem_univ A
    exact (Finset.mem_insert.mp huniv).resolve_left hne.ne_empty
  set A := nbhdMask H v₁ v₂ v₃ a
  set B := nbhdMask H v₁ v₂ v₃ b
  have h0A : (0 : Fin 3) ∈ A :=
    mem_nbhdMask.mpr ((H.mem_neighborFinset v₁ a).mp (mem_inter.mp ha).1).symm
  have h1B : (1 : Fin 3) ∈ B :=
    mem_nbhdMask.mpr ((H.mem_neighborFinset v₂ b).mp (mem_inter.mp hb).1).symm
  have hA_mem : A ∈ masks := hmem_masks A ⟨0, h0A⟩
  have hB_mem : B ∈ masks := hmem_masks B ⟨1, h1B⟩
  have hcbA : claimBound X₁ X₂ X₃ A ≤ -(#X₁ : ℤ) + 3 := by simpa using hcb_le A 0 h0A
  have hcbB : claimBound X₁ X₂ X₃ B ≤ -(#X₂ : ℤ) + 3 := by simpa using hcb_le B 1 h1B
  have hsum_le : ∑ M ∈ masks, f M ≤ -(#X₁ : ℤ) + 3 + (-(#X₂ : ℤ) + 3) := by
    by_cases hAB : A = B
    · have hge2 : 2 ≤ countExact H Y v₁ v₂ v₃ A := by
        rw [countExact_def]
        have hsub : ({a, b} : Finset V) ⊆ Y.filter (fun w ↦ nbhdMask H v₁ v₂ v₃ w = A) := by
          intro w hw; simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨(mem_inter.mp ha).2, rfl⟩
          · exact Finset.mem_filter.mpr ⟨(mem_inter.mp hb).2, hAB.symm⟩
        simpa [Finset.card_pair hab] using Finset.card_le_card hsub
      have hsub1 : ({A} : Finset (Finset (Fin 3))) ⊆ masks := Finset.singleton_subset_iff.mpr hA_mem
      have h1 := Finset.sum_le_sum_of_subset_of_nonpos hsub1 fun M hM _ ↦ hf_nonpos M hM
      rw [Finset.sum_singleton] at h1
      have h2 : f A ≤ 2 * claimBound X₁ X₂ X₃ A :=
        mul_le_mul_of_nonpos_right (by exact_mod_cast hge2) (claimBound_nonpos X₁ X₂ X₃ A)
      have hcbA2 : claimBound X₁ X₂ X₃ A ≤ -(#X₂ : ℤ) + 3 := hAB ▸ hcbB
      linarith
    · have hcA : (1 : ℤ) ≤ (countExact H Y v₁ v₂ v₃ A : ℤ) := by
        rw [countExact_def]
        exact_mod_cast Finset.card_pos.mpr ⟨a,
          (Finset.mem_filter (p := fun w ↦ nbhdMask H v₁ v₂ v₃ w = A)).mpr
            ⟨(mem_inter.mp ha).2, rfl⟩⟩
      have hcB : (1 : ℤ) ≤ (countExact H Y v₁ v₂ v₃ B : ℤ) := by
        rw [countExact_def]
        exact_mod_cast Finset.card_pos.mpr ⟨b,
          (Finset.mem_filter (p := fun w ↦ nbhdMask H v₁ v₂ v₃ w = B)).mpr
            ⟨(mem_inter.mp hb).2, rfl⟩⟩
      have hsub2 : ({A, B} : Finset (Finset (Fin 3))) ⊆ masks :=
        Finset.insert_subset hA_mem (Finset.singleton_subset_iff.mpr hB_mem)
      have h1 := Finset.sum_le_sum_of_subset_of_nonpos hsub2 fun M hM _ ↦ hf_nonpos M hM
      rw [Finset.sum_pair hAB] at h1
      have hfA : f A ≤ claimBound X₁ X₂ X₃ A := by
        simpa using mul_le_mul_of_nonpos_right hcA (claimBound_nonpos X₁ X₂ X₃ A)
      have hfB : f B ≤ claimBound X₁ X₂ X₃ B := by
        simpa using mul_le_mul_of_nonpos_right hcB (claimBound_nonpos X₁ X₂ X₃ B)
      linarith
  have hell : remEdges H v₁ v₂ v₃ ≤ 2 := remEdges_le_two_of_cliqueFree_three hcf v₁ v₂ v₃
  have hX3z : (#X₃ : ℤ) = 0 := by exact_mod_cast hX3
  linarith

private theorem part3_setup {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ : V}
    (hcf : (G.distGraph 3).CliqueFree 3)
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset)
    (hmax : ∀ w, (G.distGraph 3).degree w ≤ (G.distGraph 3).degree v)
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXV : Disjoint ((G.distGraph 3).neighborFinset u) {v₁, v₂, v₃})
    (hYV : Disjoint ((G.distGraph 3).neighborFinset v) {v₁, v₂, v₃})
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₁, v₂, v₃} = Finset.univ) :
    (G.distGraph 3).Adj v u ∧ v ∈ (G.distGraph 3).neighborFinset u ∧
    Disjoint ((G.distGraph 3).neighborFinset u) ((G.distGraph 3).neighborFinset v) ∧
    (∀ x₁ ∈ (G.distGraph 3).neighborFinset u, ∀ x₂ ∈ (G.distGraph 3).neighborFinset u,
      ¬ (G.distGraph 3).Adj x₁ x₂) ∧
    (∀ y₁ ∈ (G.distGraph 3).neighborFinset v, ∀ y₂ ∈ (G.distGraph 3).neighborFinset v,
      ¬ (G.distGraph 3).Adj y₁ y₂) ∧
    #((G.distGraph 3).neighborFinset u) + #((G.distGraph 3).neighborFinset v) + 3 =
      Fintype.card V ∧
    (∀ y ∈ (G.distGraph 3).neighborFinset v,
      (G.distGraph 3).degree y ≤ #((G.distGraph 3).neighborFinset u)) ∧
    (∀ x ∈ (G.distGraph 3).neighborFinset u,
      (G.distGraph 3).degree x ≤ #((G.distGraph 3).neighborFinset v)) := by
  have hvu : (G.distGraph 3).Adj v u := ((G.distGraph 3).mem_neighborFinset v u).mp huY
  have hvX : v ∈ (G.distGraph 3).neighborFinset u :=
    ((G.distGraph 3).mem_neighborFinset u v).mpr hvu.symm
  have hXY := disjoint_neighborFinset_of_cliqueFree_three hcf hvu
  have hXind := neighborFinset_indep_of_cliqueFree_three hcf u
  have hYind := neighborFinset_indep_of_cliqueFree_three hcf v
  have hpart := card_part3 h12 h13 h23 hXY hXV hYV hcov
  have hYv : #((G.distGraph 3).neighborFinset v) = (G.distGraph 3).degree v :=
    SimpleGraph.card_neighborFinset_eq_degree (G.distGraph 3) v
  refine ⟨hvu, hvX, hXY, hXind, hYind, hpart, fun y hy ↦ ?_, fun x _ ↦ ?_⟩
  · have := deg_distGraph_three_le_sub_three_of_mem_N3 G hcf he hy; omega
  · rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hmax x

private theorem subset_X_erase_v_and_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u w v₁ v₂ v₃ : V}
    (hvX : v ∈ (G.distGraph 3).neighborFinset u)
    (hYV : Disjoint ((G.distGraph 3).neighborFinset v) {v₁, v₂, v₃})
    (hw : w ∈ ({v₁, v₂, v₃} : Finset V)) :
    (G.distGraph 3).neighborFinset w ∩ (G.distGraph 3).neighborFinset u ⊆
      ((G.distGraph 3).neighborFinset u).erase v ∧
    #((G.distGraph 3).neighborFinset w ∩ (G.distGraph 3).neighborFinset u) + 1 ≤
      #((G.distGraph 3).neighborFinset u) := by
  have hsub : (G.distGraph 3).neighborFinset w ∩ (G.distGraph 3).neighborFinset u ⊆
      ((G.distGraph 3).neighborFinset u).erase v := fun x hx ↦
    Finset.mem_erase.mpr ⟨fun h ↦ Finset.disjoint_left.mp hYV
      (((G.distGraph 3).mem_neighborFinset v w).mpr
        (((G.distGraph 3).mem_neighborFinset w v).mp (h ▸ (mem_inter.mp hx).1)).symm) hw,
      (mem_inter.mp hx).2⟩
  have h1 := Finset.card_le_card hsub
  have hpos : 1 ≤ #((G.distGraph 3).neighborFinset u) := Finset.card_pos.mpr ⟨v, hvX⟩
  rw [Finset.card_erase_of_mem hvX] at h1
  exact ⟨hsub, by omega⟩

private theorem y1_mem_and_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v v₁ v₂ y₁ : V}
    (hY1 : (G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset v = {y₁})
    (hY2 : (G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset v = {y₁}) :
    y₁ ∈ (G.distGraph 3).neighborFinset v ∧ (G.distGraph 3).Adj v₁ y₁ ∧
      (G.distGraph 3).Adj v₂ y₁ :=
  ⟨(mem_inter.mp (hY1 ▸ mem_singleton_self y₁)).2,
   ((G.distGraph 3).mem_neighborFinset v₁ y₁).mp (mem_inter.mp (hY1 ▸ mem_singleton_self y₁)).1,
   ((G.distGraph 3).mem_neighborFinset v₂ y₁).mp (mem_inter.mp (hY2 ▸ mem_singleton_self y₁)).1⟩

/-! ## Section 2: Steps 1 and 2 (`Y₁ = Y₂ = {y₁}` and `¬ G₃.Adj v₃ y₁`) -/

private theorem even_case23_unique_y1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ : V}
    (hcf : (G.distGraph 3).CliqueFree 3) (hn : 18 ≤ Fintype.card V)
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset)
    (hmax : ∀ w, (G.distGraph 3).degree w ≤ (G.distGraph 3).degree v)
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXV : Disjoint ((G.distGraph 3).neighborFinset u) {v₁, v₂, v₃})
    (hYV : Disjoint ((G.distGraph 3).neighborFinset v) {v₁, v₂, v₃})
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₁, v₂, v₃} = Finset.univ)
    (hX3zero : #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) = 0)
    (hY1pos : 1 ≤ #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset v))
    (hY2pos : 1 ≤ #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset v)) :
    ∃ y₁ ∈ (G.distGraph 3).neighborFinset v,
      (G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset v = {y₁} ∧
      (G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset v = {y₁} := by
  obtain ⟨_, _, hXY, hXind, hYind, hpart, hYdeg, _⟩ :=
    part3_setup G hcf he hmax huY h12 h13 h23 hXV hYV hcov
  set X := (G.distGraph 3).neighborFinset u
  set Y := (G.distGraph 3).neighborFinset v
  set Y₁ := (G.distGraph 3).neighborFinset v₁ ∩ Y
  set Y₂ := (G.distGraph 3).neighborFinset v₂ ∩ Y
  have hΔ : Fintype.card V - 3 ≤ 2 * #Y := by
    obtain ⟨v', _, hΔ', _⟩ := exists_max_deg_distGraph_three G (by omega) he
    have := hmax v'
    rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
  have hsurp9 : (#Y : ℤ) * (#X : ℤ) + 9 ≤ (#(G.distGraph 3).edgeFinset : ℤ) := by
    have hs := surplus_ge_nine hn hΔ
    rw [show Fintype.card V - #Y - 3 = #X by omega] at hs
    exact_mod_cast hs.trans he
  obtain ⟨y₁, hy1_mem⟩ := Finset.card_pos.mp (by omega : 0 < #Y₁)
  by_contra hnot
  have hpair : ∃ a b, a ∈ Y₁ ∧ b ∈ Y₂ ∧ a ≠ b := by
    by_cases h2 : Y₂ = {y₁}
    · have h1ne : Y₁ ≠ {y₁} := fun h1 ↦ hnot ⟨y₁, (mem_inter.mp hy1_mem).2, h1, h2⟩
      have hpos : 0 < #(Y₁.erase y₁) := by
        rw [Finset.card_pos]; by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply h1ne; ext z; simp only [mem_singleton]
        exact ⟨fun hz ↦ by_contra fun hne ↦ by
          have := Finset.mem_erase.mpr ⟨hne, hz⟩; rw [hemp] at this; exact notMem_empty z this,
          fun hz ↦ hz ▸ hy1_mem⟩
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
      exact ⟨a, y₁, (Finset.mem_erase.mp ha).2, h2 ▸ mem_singleton_self y₁,
        (Finset.mem_erase.mp ha).1⟩
    · have hpos : 0 < #(Y₂.erase y₁) := by
        rw [Finset.card_pos]; by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < #Y₂)
        apply h2; ext z; simp only [mem_singleton]
        refine ⟨fun hz ↦ by_contra fun hne ↦ ?_, fun hz ↦ ?_⟩
        · have := Finset.mem_erase.mpr ⟨hne, hz⟩; rw [hemp] at this; exact notMem_empty z this
        · have hb0eq : b₀ = y₁ := by_contra fun hne ↦ by
            have := Finset.mem_erase.mpr ⟨hne, hb₀⟩; rw [hemp] at this; exact notMem_empty b₀ this
          exact hz ▸ hb0eq ▸ hb₀
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
      exact ⟨y₁, b, hy1_mem, (Finset.mem_erase.mp hb).2, (Finset.mem_erase.mp hb).1.symm⟩
  obtain ⟨a, b, ha, hb, hab⟩ := hpair
  have hle := claim_2_1_Y_two_distinct (G.distGraph 3) hcf h12 h13 h23 hXY hXV hYV hcov
    hXind hYind hYdeg hX3zero ha hb hab
  linarith

private theorem even_case23_not_adj_v3_y1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ y₁ : V} {k : ℕ}
    (hcf : (G.distGraph 3).CliqueFree 3) (hk : 9 ≤ k) (hn : Fintype.card V = 2 * k)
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
    (hX3zero : #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) = 0)
    (hy1Y : y₁ ∈ (G.distGraph 3).neighborFinset v)
    (hy1_1 : (G.distGraph 3).Adj v₁ y₁) (hy1_2 : (G.distGraph 3).Adj v₂ y₁) :
    ¬ (G.distGraph 3).Adj v₃ y₁ := by
  intro hy1_3
  obtain ⟨hvu, hvX, hXY, hXind, hYind, hpart, hYdeg, _⟩ :=
    part3_setup G hcf he hmax huY h12 h13 h23 hXV hYV hcov
  have ⟨hX1_sub, _⟩ := subset_X_erase_v_and_card G hvX hYV (w := v₁) (by simp)
  have ⟨hX2_sub, hX2_le⟩ := subset_X_erase_v_and_card G hvX hYV (w := v₂) (by simp)
  set X := (G.distGraph 3).neighborFinset u
  set Y := (G.distGraph 3).neighborFinset v
  set X₁ := (G.distGraph 3).neighborFinset v₁ ∩ X
  set X₂ := (G.distGraph 3).neighborFinset v₂ ∩ X
  have hΔ : k - 1 ≤ #Y := by
    obtain ⟨v', _, hΔ', _⟩ := exists_max_deg_distGraph_three G (by omega) he
    have := hmax v'
    rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
  have hell0 : remEdges (G.distGraph 3) v₁ v₂ v₃ = 0 := by
    rw [remEdges_def]
    simp only [not_adj_of_cliqueFree_three hcf hy1_1.symm hy1_2.symm,
      not_adj_of_cliqueFree_three hcf hy1_1.symm hy1_3.symm,
      not_adj_of_cliqueFree_three hcf hy1_2.symm hy1_3.symm, ↓reduceIte]
  have hbound : #(G.distGraph 3).edgeFinset ≤ #Y * #X + #X₂ +
      (if (G.distGraph 3).Adj v₃ y₁ then 3 else 2) + remEdges (G.distGraph 3) v₁ v₂ v₃ :=
    claim_2_1_Y_single_mask (G.distGraph 3) hcf h12 h13 h23 hXY hXV hYV hcov
      hXind hYind hYdeg hX3zero hy1Y hy1_1 hy1_2
  simp only [hy1_3, ↓reduceIte, hell0, add_zero] at hbound
  have ⟨hYeq, hXeq, hX2eq⟩ := even_amgm_add_three hk hΔ (by omega) hX2_le (hn ▸ he) hbound
  have hX1_eq : X₁ = X.erase v := Finset.eq_of_subset_of_card_le hX1_sub
    (by rw [Finset.card_erase_of_mem hvX]; omega)
  have hX2_eq : X₂ = X.erase v := Finset.eq_of_subset_of_card_le hX2_sub
    (by rw [Finset.card_erase_of_mem hvX]; omega)
  obtain ⟨w₁, w₂, hvw1, hw1w2, _, _, _, hw12, hw1V, hw2V⟩ := shortest_vu_path_in_V G hvu hcov
  obtain ⟨a₁, _, hva1, _, _, _, _, ha1y1_2, _⟩ := exists_path_of_edist_eq_three
    (SimpleGraph.distGraph_adj.mp (((G.distGraph 3).mem_neighborFinset v y₁).mp hy1Y)).2
  have ha1X : a₁ ∈ X := by
    have hm : a₁ ∈ X ∪ Y ∪ {v₁, v₂, v₃} := hcov ▸ Finset.mem_univ a₁
    simp only [mem_union, mem_insert, mem_singleton] at hm
    rcases hm with (hX | hY) | (h | h | h)
    · exact hX
    · exact absurd (((G.distGraph 3).mem_neighborFinset v a₁).mp hY)
        (not_adj_distGraph_three_of_adj hva1)
    · exact absurd hy1_1 (not_adj_distGraph_three_of_edist_le_two (h ▸ ha1y1_2).le)
    · exact absurd hy1_2 (not_adj_distGraph_three_of_edist_le_two (h ▸ ha1y1_2).le)
    · exact absurd hy1_3 (not_adj_distGraph_three_of_edist_le_two (h ▸ ha1y1_2).le)
  have ha1_er : a₁ ∈ X.erase v := Finset.mem_erase.mpr ⟨hva1.ne.symm, ha1X⟩
  have hv1a1 : (G.distGraph 3).Adj v₁ a₁ :=
    ((G.distGraph 3).mem_neighborFinset v₁ a₁).mp (mem_inter.mp (hX1_eq ▸ ha1_er)).1
  have hv2a1 : (G.distGraph 3).Adj v₂ a₁ :=
    ((G.distGraph 3).mem_neighborFinset v₂ a₁).mp (mem_inter.mp (hX2_eq ▸ ha1_er)).1
  have hw1_not_a1 : ¬ (G.distGraph 3).Adj w₁ a₁ :=
    not_adj_distGraph_three_of_common_adj hvw1.symm hva1
  have hw1_eq_v3 : w₁ = v₃ := by
    simp only [mem_insert, mem_singleton] at hw1V
    rcases hw1V with h | h | h
    · exact absurd hv1a1 (h ▸ hw1_not_a1)
    · exact absurd hv2a1 (h ▸ hw1_not_a1)
    · exact h
  have hw2_12 : w₂ = v₁ ∨ w₂ = v₂ := by
    simp only [mem_insert, mem_singleton] at hw2V
    rcases hw2V with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (hw1_eq_v3.trans h.symm) hw12
  obtain ⟨p, _, ha1p, _, _, _, _, hpu2, _⟩ := exists_path_of_edist_eq_three
    (SimpleGraph.distGraph_adj.mp (((G.distGraph 3).mem_neighborFinset u a₁).mp ha1X).symm).2
  have hpV : p ∈ ({v₁, v₂, v₃} : Finset V) := by
    have hm : p ∈ X ∪ Y ∪ {v₁, v₂, v₃} := hcov ▸ Finset.mem_univ p
    simp only [mem_union] at hm
    rcases hm with (hX | hY) | hV
    · exact absurd (((G.distGraph 3).mem_neighborFinset u p).mp hX)
        (not_adj_distGraph_three_of_edist_le_two (by rw [SimpleGraph.edist_comm, hpu2]))
    · exact absurd (((G.distGraph 3).mem_neighborFinset v p).mp hY)
        (not_adj_distGraph_three_of_common_adj hva1 ha1p)
    · exact hV
  simp only [mem_insert, mem_singleton] at hpV
  rcases hpV with h | h | h
  · exact not_adj_distGraph_three_of_adj (h ▸ ha1p).symm hv1a1
  · exact not_adj_distGraph_three_of_adj (h ▸ ha1p).symm hv2a1
  · have hna : ¬ (G.distGraph 3).Adj w₂ a₁ :=
      not_adj_distGraph_three_of_common_adj (hw1_eq_v3 ▸ hw1w2).symm (h ▸ ha1p).symm
    rcases hw2_12 with h2 | h2
    · exact hna (h2 ▸ hv1a1)
    · exact hna (h2 ▸ hv2a1)

/-! ## Section 3: Step 4 (`ℓ = 2`) -/

private theorem even_case23_ell2_of_path {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u vi vj v₃ y₁ : V} {k : ℕ}
    (hcf : (G.distGraph 3).CliqueFree 3) (hk : 9 ≤ k) (hn : Fintype.card V = 2 * k)
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset)
    (hmax : ∀ w, (G.distGraph 3).degree w ≤ (G.distGraph 3).degree v)
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (hij : vi ≠ vj) (hi3 : vi ≠ v₃) (hj3 : vj ≠ v₃)
    (hXV : Disjoint ((G.distGraph 3).neighborFinset u) {vi, vj, v₃})
    (hYV : Disjoint ((G.distGraph 3).neighborFinset v) {vi, vj, v₃})
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {vi, vj, v₃} = Finset.univ)
    (hYcard : #((G.distGraph 3).neighborFinset v) = k - 1)
    (hXcard : #((G.distGraph 3).neighborFinset u) = k - 2)
    (hXige : k - 4 ≤ #((G.distGraph 3).neighborFinset vi ∩ (G.distGraph 3).neighborFinset u))
    (hY3ge : k - 4 ≤ #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset v))
    (hYi : (G.distGraph 3).neighborFinset vi ∩ (G.distGraph 3).neighborFinset v = {y₁})
    (hYj : (G.distGraph 3).neighborFinset vj ∩ (G.distGraph 3).neighborFinset v = {y₁})
    (hy1_n3 : ¬ (G.distGraph 3).Adj v₃ y₁)
    (hi3_adj : (G.distGraph 3).Adj vi v₃) (hj3_adj : (G.distGraph 3).Adj vj v₃)
    (hvvi : G.Adj v vi) (hvivj : G.Adj vi vj) (hvju : G.Adj vj u) : False := by
  obtain ⟨hvu, hvX, hXY, hXind, hYind, _, _, hXdeg⟩ :=
    part3_setup G hcf he hmax huY hij hi3 hj3 hXV hYV hcov
  set X := (G.distGraph 3).neighborFinset u
  set Y := (G.distGraph 3).neighborFinset v
  set Xi := (G.distGraph 3).neighborFinset vi ∩ X
  set Yi := (G.distGraph 3).neighborFinset vi ∩ Y
  set Yj := (G.distGraph 3).neighborFinset vj ∩ Y
  set Y₃ := (G.distGraph 3).neighborFinset v₃ ∩ Y
  have hy1Y : y₁ ∈ Y := (mem_inter.mp (hYi ▸ mem_singleton_self y₁)).2
  have hvi_y1 : (G.distGraph 3).Adj vi y₁ :=
    ((G.distGraph 3).mem_neighborFinset vi y₁).mp (mem_inter.mp (hYi ▸ mem_singleton_self y₁)).1
  have hvj_y1 : (G.distGraph 3).Adj vj y₁ :=
    ((G.distGraph 3).mem_neighborFinset vj y₁).mp (mem_inter.mp (hYj ▸ mem_singleton_self y₁)).1
  have hu_n3 : ¬ (G.distGraph 3).Adj v₃ u := fun h ↦
    Finset.disjoint_left.mp hXV (((G.distGraph 3).mem_neighborFinset u v₃).mpr h.symm) (by simp)
  have hu_ni : ¬ (G.distGraph 3).Adj vi u := fun h ↦
    Finset.disjoint_left.mp hXV (((G.distGraph 3).mem_neighborFinset u vi).mpr h.symm) (by simp)
  have huy1 : u ≠ y₁ := fun heq ↦ hu_ni (heq ▸ hvi_y1)
  have hX_sdiff : #(X \ Xi) ≤ 2 := by
    have h1 : #(X \ Xi) + #Xi = #X := Finset.card_sdiff_add_card_eq_card inter_subset_right
    omega
  have hY_sdiff : #(Y \ Y₃) ≤ 3 := by
    have h1 : #(Y \ Y₃) + #Y₃ = #Y := Finset.card_sdiff_add_card_eq_card inter_subset_right
    omega
  have hpart_mem : ∀ z, z ∈ X ∨ z ∈ Y ∨ z = vi ∨ z = vj ∨ z = v₃ := fun z ↦ by
    have hm : z ∈ X ∪ Y ∪ {vi, vj, v₃} := hcov ▸ Finset.mem_univ z
    simp only [mem_union, mem_insert, mem_singleton] at hm; tauto
  obtain ⟨a₁, a₂, hvia1, ha1a2, ha2v3, _, hvia2_2, ha1v3_2, _⟩ :=
    exists_path_of_edist_eq_three (SimpleGraph.distGraph_adj.mp hi3_adj).2
  obtain ⟨b₁, b₂, hvjb1, hb1b2, hb2v3, _, hvjb2_2, hb1v3_2, _⟩ :=
    exists_path_of_edist_eq_three (SimpleGraph.distGraph_adj.mp hj3_adj).2
  have ha1X : a₁ ∈ X := by
    rcases hpart_mem a₁ with hX | hY | h | h | h
    · exact hX
    · exact absurd (((G.distGraph 3).mem_neighborFinset v a₁).mp hY)
        (not_adj_distGraph_three_of_common_adj hvvi hvia1)
    · exact absurd h.symm hvia1.ne
    · exact absurd hj3_adj (not_adj_distGraph_three_of_edist_le_two (h ▸ ha1v3_2).le)
    · exact absurd h (ne_of_edist_eq_two ha1v3_2)
  have hb1Y : b₁ ∈ Y := by
    rcases hpart_mem b₁ with hX | hY | h | h | h
    · exact absurd (((G.distGraph 3).mem_neighborFinset u b₁).mp hX)
        (not_adj_distGraph_three_of_common_adj hvju.symm hvjb1)
    · exact hY
    · exact absurd hi3_adj (not_adj_distGraph_three_of_edist_le_two (h ▸ hb1v3_2).le)
    · exact absurd h.symm hvjb1.ne
    · exact absurd h (ne_of_edist_eq_two hb1v3_2)
  have hb1_ny1 : b₁ ≠ y₁ := fun heq ↦ not_adj_distGraph_three_of_adj hvjb1 (heq ▸ hvj_y1)
  have hv_in_sdiff : v ∈ X \ Xi := Finset.mem_sdiff.mpr ⟨hvX, fun h ↦
    not_adj_distGraph_three_of_adj hvvi.symm (((G.distGraph 3).mem_neighborFinset vi v).mp
      (mem_inter.mp h).1)⟩
  by_cases ha1v : a₁ = v
  · have hva2 : G.Adj v a₂ := ha1v ▸ ha1a2
    have ha2X : a₂ ∈ X := by
      rcases hpart_mem a₂ with hX | hY | h | h | h
      · exact hX
      · exact absurd (((G.distGraph 3).mem_neighborFinset v a₂).mp hY)
          (not_adj_distGraph_three_of_adj hva2)
      · exact absurd h.symm (ne_of_edist_eq_two hvia2_2)
      · exact absurd hj3_adj (not_adj_distGraph_three_of_adj (h ▸ ha2v3))
      · exact absurd h ha2v3.ne
    have ha2_in_sdiff : a₂ ∈ X \ Xi := Finset.mem_sdiff.mpr ⟨ha2X, fun h ↦
      not_adj_distGraph_three_of_edist_le_two hvia2_2.le
        (((G.distGraph 3).mem_neighborFinset vi a₂).mp (mem_inter.mp h).1)⟩
    have hsdiff_eq : X \ Xi = {v, a₂} :=
      (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hv_in_sdiff (Finset.singleton_subset_iff.mpr ha2_in_sdiff))
        (by rw [Finset.card_pair hva2.ne]; exact hX_sdiff)).symm
    have hNvi : ∀ z, G.Adj vi z → z = v ∨ z = vj := fun z hviz ↦ by
      rcases hpart_mem z with hX | hY | h | h | h
      · have hz_sd : z ∈ X \ Xi := Finset.mem_sdiff.mpr ⟨hX, fun hm ↦
          not_adj_distGraph_three_of_adj hviz
            (((G.distGraph 3).mem_neighborFinset vi z).mp (mem_inter.mp hm).1)⟩
        rw [hsdiff_eq, mem_insert, mem_singleton] at hz_sd
        rcases hz_sd with hz | hz
        · exact Or.inl hz
        · rw [SimpleGraph.edist_eq_one_iff_adj.mpr (hz ▸ hviz)] at hvia2_2
          exact absurd hvia2_2 (by decide)
      · exact absurd (((G.distGraph 3).mem_neighborFinset v z).mp hY)
          (not_adj_distGraph_three_of_common_adj hvvi hviz)
      · exact absurd h.symm hviz.ne
      · exact Or.inr h
      · exact absurd hi3_adj (not_adj_distGraph_three_of_adj (h ▸ hviz))
    rcases hpart_mem b₂ with hb2X | hb2Y | hb2 | hb2 | hb2
    · have hb2_nv : b₂ ≠ v := fun heq ↦ not_adj_distGraph_three_of_adj (heq ▸ hb1b2.symm)
        (((G.distGraph 3).mem_neighborFinset v b₁).mp hb1Y)
      have hb2_na2 : b₂ ≠ a₂ := fun heq ↦ not_adj_distGraph_three_of_common_adj hva2
        (heq ▸ hb1b2.symm) (((G.distGraph 3).mem_neighborFinset v b₁).mp hb1Y)
      have hb2_Xi : b₂ ∈ Xi := by
        by_contra hnot
        have hm : b₂ ∈ X \ Xi := Finset.mem_sdiff.mpr ⟨hb2X, hnot⟩
        rw [hsdiff_eq, mem_insert, mem_singleton] at hm
        exact hm.elim hb2_nv hb2_na2
      have hvib2 : (G.distGraph 3).Adj vi b₂ :=
        ((G.distGraph 3).mem_neighborFinset vi b₂).mp (mem_inter.mp hb2_Xi).1
      have hmask_b2 : nbhdMask (G.distGraph 3) vi vj v₃ b₂ = {0} :=
        nbhdMask_eq_zero hvib2 (not_adj_distGraph_three_of_edist_le_two
          (by rw [SimpleGraph.edist_comm]; exact hvjb2_2.le))
          (not_adj_distGraph_three_of_adj hb2v3)
      have hdeg_b2 : (G.distGraph 3).degree b₂ + 1 ≤ #Y := by
        have hsub : (G.distGraph 3).neighborFinset b₂ ⊆
            insert vi ((Y.erase b₁).erase y₁) := fun z hz ↦ by
          have hb2z := ((G.distGraph 3).mem_neighborFinset b₂ z).mp hz
          rcases hpart_mem z with hX | hY | hz' | hz' | hz'
          · exact absurd hb2z (hXind b₂ hb2X z hX)
          · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr
              ⟨fun heq ↦ not_adj_of_cliqueFree_three hcf hvib2 hvi_y1 (heq ▸ hb2z),
              Finset.mem_erase.mpr ⟨fun heq ↦ not_adj_distGraph_three_of_adj hb1b2.symm
                (heq ▸ hb2z), hY⟩⟩)
          · rw [hz']; exact Finset.mem_insert_self vi _
          · exact absurd (hz' ▸ hb2z).symm (not_adj_distGraph_three_of_edist_le_two hvjb2_2.le)
          · exact absurd (hz' ▸ hb2z) (not_adj_distGraph_three_of_adj hb2v3)
        have hc := Finset.card_le_card hsub
        have hc2 := Finset.card_insert_le vi ((Y.erase b₁).erase y₁)
        have hy1_er : y₁ ∈ Y.erase b₁ := Finset.mem_erase.mpr ⟨hb1_ny1.symm, hy1Y⟩
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
        rw [Finset.card_erase_of_mem hy1_er, Finset.card_erase_of_mem hb1Y] at hc2
        omega
      have hdef : ((G.distGraph 3).degree b₂ : ℤ) + (1 : ℕ) ≤ (#Y : ℤ) +
          claimBound Yi Yj Y₃ (nbhdMask (G.distGraph 3) vi vj v₃ b₂) := by
        rw [hmask_b2, claimBound_def, Finset.singleton_biUnion, tripleVert_zero,
          Finset.card_singleton, hYi, Finset.card_singleton]
        simp only [Nat.cast_one, neg_add_cancel, min_self, add_zero]
        exact_mod_cast hdeg_b2
      have hdrop : #(G.distGraph 3).edgeFinset + 1 ≤
          #Y * #X + #Yi + #Yj + #Y₃ + remEdges (G.distGraph 3) vi vj v₃ :=
        claim_2_1_X_deficit_drop (G.distGraph 3) hcf hij hi3 hj3 hXY hXV hYV hcov
          hXind hYind hXdeg hb2X hdef
      have hYi_c : #Yi = 1 := by rw [hYi, Finset.card_singleton]
      have hYj_c : #Yj = 1 := by rw [hYj, Finset.card_singleton]
      have hell2 : remEdges (G.distGraph 3) vi vj v₃ ≤ 2 :=
        remEdges_le_two_of_cliqueFree_three hcf vi vj v₃
      have hY3_ge3 : k - 3 ≤ #Y₃ := even_Y3_lower hk (hn ▸ he) (by rw [← hYcard, ← hXcard]; omega)
      have hY_sd2 : #(Y \ Y₃) ≤ 2 := by
        have h1 : #(Y \ Y₃) + #Y₃ = #Y := Finset.card_sdiff_add_card_eq_card inter_subset_right
        omega
      have hub1 : u ≠ b₁ := fun heq ↦ not_adj_distGraph_three_of_adj (heq ▸ hb1b2)
        (((G.distGraph 3).mem_neighborFinset u b₂).mp hb2X)
      have hsub3 : ({u, y₁, b₁} : Finset V) ⊆ Y \ Y₃ := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with hz | hz | hz
        · rw [hz]; exact Finset.mem_sdiff.mpr ⟨huY, fun h ↦ hu_n3
            (((G.distGraph 3).mem_neighborFinset v₃ u).mp (mem_inter.mp h).1)⟩
        · rw [hz]; exact Finset.mem_sdiff.mpr ⟨hy1Y, fun h ↦ hy1_n3
            (((G.distGraph 3).mem_neighborFinset v₃ y₁).mp (mem_inter.mp h).1)⟩
        · rw [hz]; exact Finset.mem_sdiff.mpr ⟨hb1Y, fun h ↦
            not_adj_distGraph_three_of_edist_le_two
              (by rw [SimpleGraph.edist_comm]; exact hb1v3_2.le)
              (((G.distGraph 3).mem_neighborFinset v₃ b₁).mp (mem_inter.mp h).1)⟩
      have hc3 := Finset.card_le_card hsub3
      rw [Finset.card_insert_of_notMem (by simp [huy1, hub1]), Finset.card_pair hb1_ny1.symm] at hc3
      omega
    · have hvib2 : (G.distGraph 3).Adj vi b₂ :=
        distGraph_three_adj_of_walk3 hvivj hvjb1 hb1b2
          (fun h ↦ Finset.disjoint_left.mp hYV hb2Y (by simp [h]))
          (fun h ↦ (hNvi b₂ h).elim
            (fun heq ↦ Finset.disjoint_left.mp hXY (heq ▸ hvX) hb2Y)
            (fun heq ↦ Finset.disjoint_left.mp hYV hb2Y (by simp [heq])))
          (fun z hviz hzb2 ↦ (hNvi z hviz).elim
            (fun heq ↦ not_adj_distGraph_three_of_adj (heq ▸ hzb2)
              (((G.distGraph 3).mem_neighborFinset v b₂).mp hb2Y))
            (fun heq ↦ by
              rw [SimpleGraph.edist_eq_one_iff_adj.mpr (heq ▸ hzb2)] at hvjb2_2
              exact absurd hvjb2_2 (by decide)))
      have hb2_eq_y1 : b₂ = y₁ := by
        have hm : b₂ ∈ Yi := mem_inter.mpr ⟨((G.distGraph 3).mem_neighborFinset vi b₂).mpr hvib2,
          hb2Y⟩
        rw [hYi, mem_singleton] at hm; exact hm
      exact not_adj_distGraph_three_of_edist_le_two hvjb2_2.le (hb2_eq_y1 ▸ hvj_y1)
    · exact absurd hi3_adj (not_adj_distGraph_three_of_adj (hb2 ▸ hb2v3))
    · exact absurd hb2.symm (ne_of_edist_eq_two hvjb2_2)
    · exact absurd hb2 hb2v3.ne
  · have ha1_in_sdiff : a₁ ∈ X \ Xi := Finset.mem_sdiff.mpr ⟨ha1X, fun h ↦
      not_adj_distGraph_three_of_adj hvia1
        (((G.distGraph 3).mem_neighborFinset vi a₁).mp (mem_inter.mp h).1)⟩
    have hsdiff_eq : X \ Xi = {v, a₁} :=
      (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hv_in_sdiff (Finset.singleton_subset_iff.mpr ha1_in_sdiff))
        (by rw [Finset.card_pair (Ne.symm ha1v)]; exact hX_sdiff)).symm
    have ha2Y : a₂ ∈ Y := by
      rcases hpart_mem a₂ with hX | hY | h | h | h
      · have hm : a₂ ∈ X \ Xi := Finset.mem_sdiff.mpr ⟨hX, fun hm ↦
          not_adj_distGraph_three_of_edist_le_two hvia2_2.le
            (((G.distGraph 3).mem_neighborFinset vi a₂).mp (mem_inter.mp hm).1)⟩
        rw [hsdiff_eq, mem_insert, mem_singleton] at hm
        rcases hm with ha2 | ha2
        · rw [SimpleGraph.edist_eq_one_iff_adj.mpr (ha2 ▸ hvvi.symm)] at hvia2_2
          exact absurd hvia2_2 (by decide)
        · exact absurd ha2.symm ha1a2.ne
      · exact hY
      · exact absurd h.symm (ne_of_edist_eq_two hvia2_2)
      · exact absurd hj3_adj (not_adj_distGraph_three_of_adj (h ▸ ha2v3))
      · exact absurd h ha2v3.ne
    have hua2 : u ≠ a₂ := fun heq ↦ not_adj_distGraph_three_of_adj (heq ▸ ha1a2.symm)
      (((G.distGraph 3).mem_neighborFinset u a₁).mp ha1X)
    have hy1a2 : y₁ ≠ a₂ := fun heq ↦ not_adj_distGraph_three_of_edist_le_two hvia2_2.le
      (heq ▸ hvi_y1)
    have hsub3 : ({u, y₁, a₂} : Finset V) ⊆ Y \ Y₃ := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with hz | hz | hz
      · rw [hz]; exact Finset.mem_sdiff.mpr ⟨huY, fun h ↦ hu_n3
          (((G.distGraph 3).mem_neighborFinset v₃ u).mp (mem_inter.mp h).1)⟩
      · rw [hz]; exact Finset.mem_sdiff.mpr ⟨hy1Y, fun h ↦ hy1_n3
          (((G.distGraph 3).mem_neighborFinset v₃ y₁).mp (mem_inter.mp h).1)⟩
      · rw [hz]; exact Finset.mem_sdiff.mpr ⟨ha2Y, fun h ↦ not_adj_distGraph_three_of_adj ha2v3.symm
          (((G.distGraph 3).mem_neighborFinset v₃ a₂).mp (mem_inter.mp h).1)⟩
    have hY_sd_eq : Y \ Y₃ = {u, y₁, a₂} :=
      (Finset.eq_of_subset_of_card_le hsub3
        (by rw [Finset.card_insert_of_notMem (by simp [huy1, hua2]),
          Finset.card_pair hy1a2]; exact hY_sdiff)).symm
    have hb1_sd : b₁ ∈ Y \ Y₃ := Finset.mem_sdiff.mpr ⟨hb1Y, fun h ↦
      not_adj_distGraph_three_of_edist_le_two (by rw [SimpleGraph.edist_comm]; exact hb1v3_2.le)
        (((G.distGraph 3).mem_neighborFinset v₃ b₁).mp (mem_inter.mp h).1)⟩
    rw [hY_sd_eq, mem_insert, mem_insert, mem_singleton] at hb1_sd
    have hb1_eq_u : b₁ = u := by
      rcases hb1_sd with hb1 | hb1 | hb1
      · exact hb1
      · exact absurd hb1 hb1_ny1
      · rw [SimpleGraph.edist_eq_one_iff_adj.mpr (hb1 ▸ ha2v3)] at hb1v3_2
        exact absurd hb1v3_2 (by decide)
    have hub2 : G.Adj u b₂ := hb1_eq_u ▸ hb1b2
    have hb2Y : b₂ ∈ Y := by
      rcases hpart_mem b₂ with hX | hY | h | h | h
      · exact absurd (((G.distGraph 3).mem_neighborFinset u b₂).mp hX)
          (not_adj_distGraph_three_of_adj hub2)
      · exact hY
      · exact absurd hi3_adj (not_adj_distGraph_three_of_adj (h ▸ hb2v3))
      · exact absurd h.symm (ne_of_edist_eq_two hvjb2_2)
      · exact absurd h hb2v3.ne
    have hb2_sd : b₂ ∈ Y \ Y₃ := Finset.mem_sdiff.mpr ⟨hb2Y, fun h ↦
      not_adj_distGraph_three_of_adj hb2v3.symm
        (((G.distGraph 3).mem_neighborFinset v₃ b₂).mp (mem_inter.mp h).1)⟩
    rw [hY_sd_eq, mem_insert, mem_insert, mem_singleton] at hb2_sd
    rcases hb2_sd with hb2 | hb2 | hb2
    · exact absurd hb2.symm hub2.ne
    · exact not_adj_distGraph_three_of_edist_le_two (hb2 ▸ hvjb2_2).le hvj_y1
    · exact not_adj_distGraph_three_of_common_adj (hb2 ▸ hub2) ha1a2.symm
        (((G.distGraph 3).mem_neighborFinset u a₁).mp ha1X)

private theorem even_case23_ell2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ y₁ : V} {k : ℕ}
    (hcf : (G.distGraph 3).CliqueFree 3) (hk : 9 ≤ k) (hn : Fintype.card V = 2 * k)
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
    (hX3zero : #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) = 0)
    (h12_not_adj : ¬ (G.distGraph 3).Adj v₁ v₂)
    (hY1 : (G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset v = {y₁})
    (hY2 : (G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset v = {y₁})
    (hy1_n3 : ¬ (G.distGraph 3).Adj v₃ y₁)
    (hell2 : remEdges (G.distGraph 3) v₁ v₂ v₃ = 2) : False := by
  obtain ⟨hvu, hvX, hXY, hXind, hYind, hpart, hYdeg, hXdeg⟩ :=
    part3_setup G hcf he hmax huY h12 h13 h23 hXV hYV hcov
  have ⟨_, hX2_le⟩ := subset_X_erase_v_and_card G hvX hYV (w := v₂) (by simp)
  set X := (G.distGraph 3).neighborFinset u
  set Y := (G.distGraph 3).neighborFinset v
  set X₁ := (G.distGraph 3).neighborFinset v₁ ∩ X
  set X₂ := (G.distGraph 3).neighborFinset v₂ ∩ X
  set Y₁ := (G.distGraph 3).neighborFinset v₁ ∩ Y
  set Y₂ := (G.distGraph 3).neighborFinset v₂ ∩ Y
  set Y₃ := (G.distGraph 3).neighborFinset v₃ ∩ Y
  have hΔ : k - 1 ≤ #Y := by
    obtain ⟨v', _, hΔ', _⟩ := exists_max_deg_distGraph_three G (by omega) he
    have := hmax v'
    rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
  obtain ⟨hy1Y, hv1y1, hv2y1⟩ := y1_mem_and_adj G hY1 hY2
  have h13_adj : (G.distGraph 3).Adj v₁ v₃ := by
    rw [remEdges_def] at hell2
    by_contra h; simp only [h12_not_adj, h, ↓reduceIte] at hell2; split_ifs at hell2 <;> omega
  have h23_adj : (G.distGraph 3).Adj v₂ v₃ := by
    rw [remEdges_def] at hell2
    by_contra h; simp only [h12_not_adj, h13_adj, h, ↓reduceIte] at hell2; omega
  have hboundY : #(G.distGraph 3).edgeFinset ≤ #Y * #X + #X₂ +
      (if (G.distGraph 3).Adj v₃ y₁ then 3 else 2) + remEdges (G.distGraph 3) v₁ v₂ v₃ :=
    claim_2_1_Y_single_mask (G.distGraph 3) hcf h12 h13 h23 hXY hXV hYV hcov
      hXind hYind hYdeg hX3zero hy1Y hv1y1 hv2y1
  simp only [hy1_n3, ↓reduceIte, hell2] at hboundY
  have ⟨hYcard, hXcard, hX2ge⟩ := even_amgm_add_four hk hΔ (by omega) hX2_le (hn ▸ he) (by omega)
  have hX1ge : k - 4 ≤ #X₁ := hX2ge.trans hord12
  have hE_leX : #(G.distGraph 3).edgeFinset ≤
      #Y * #X + #Y₁ + #Y₂ + #Y₃ + remEdges (G.distGraph 3) v₁ v₂ v₃ :=
    card_edgeFinset_le_mul_add_Y (G.distGraph 3) h12 h13 h23 hXY hXV hYV hcov hXind hYind hXdeg
  have hY1c : #Y₁ = 1 := by rw [hY1, Finset.card_singleton]
  have hY2c : #Y₂ = 1 := by rw [hY2, Finset.card_singleton]
  have hY3ge : k - 4 ≤ #Y₃ := even_Y3_lower hk (hn ▸ he) (by rw [← hYcard, ← hXcard]; omega)
  obtain ⟨w₁, w₂, hvw1, hw1w2, hw2u, _, _, hw12, hw1V, hw2V⟩ := shortest_vu_path_in_V G hvu hcov
  simp only [mem_insert, mem_singleton] at hw1V hw2V
  rcases hw1V with h1 | h1 | h1 <;> rcases hw2V with h2 | h2 | h2
  · exact absurd (h1.trans h2.symm) hw12
  · exact even_case23_ell2_of_path G hcf hk hn he hmax huY h12 h13 h23 hXV hYV hcov
      hYcard hXcard hX1ge hY3ge hY1 hY2 hy1_n3 h13_adj h23_adj
      (h1 ▸ hvw1) (h1 ▸ h2 ▸ hw1w2) (h2 ▸ hw2u)
  · exact not_adj_distGraph_three_of_adj (h1 ▸ h2 ▸ hw1w2) h13_adj
  · have hswap : ({v₂, v₁, v₃} : Finset V) = {v₁, v₂, v₃} := by ext z; simp; tauto
    exact even_case23_ell2_of_path G hcf hk hn he hmax huY h12.symm h23 h13
      (hswap ▸ hXV) (hswap ▸ hYV) (hswap ▸ hcov) hYcard hXcard hX2ge hY3ge hY2 hY1 hy1_n3
      h23_adj h13_adj (h1 ▸ hvw1) (h1 ▸ h2 ▸ hw1w2) (h2 ▸ hw2u)
  · exact absurd (h1.trans h2.symm) hw12
  · exact not_adj_distGraph_three_of_adj (h1 ▸ h2 ▸ hw1w2) h23_adj
  · exact not_adj_distGraph_three_of_adj (h1 ▸ h2 ▸ hw1w2).symm h13_adj
  · exact not_adj_distGraph_three_of_adj (h1 ▸ h2 ▸ hw1w2).symm h23_adj
  · exact absurd (h1.trans h2.symm) hw12

/-! ## Section 4: Step 5 (`ℓ = 1`) -/

private theorem even_case23_ell1_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ y₁ : V} {k : ℕ}
    (hk : 9 ≤ k) (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (h13_adj : (G.distGraph 3).Adj v₁ v₃)
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₁, v₂, v₃} = Finset.univ)
    (hYV : Disjoint ((G.distGraph 3).neighborFinset v) {v₁, v₂, v₃})
    (hXY : Disjoint ((G.distGraph 3).neighborFinset u) ((G.distGraph 3).neighborFinset v))
    (hXcard : #((G.distGraph 3).neighborFinset u) = k - 2)
    (hYcard : #((G.distGraph 3).neighborFinset v) = k - 1)
    (hX1 : (G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset u =
      ((G.distGraph 3).neighborFinset u).erase v)
    (hX2 : (G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset u =
      ((G.distGraph 3).neighborFinset u).erase v)
    (hY1 : (G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset v = {y₁})
    (hY2 : (G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset v = {y₁})
    (hY3 : (G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset v =
      (((G.distGraph 3).neighborFinset v).erase u).erase y₁) : False := by
  set X := (G.distGraph 3).neighborFinset u
  set Y := (G.distGraph 3).neighborFinset v
  set Y₂ := (G.distGraph 3).neighborFinset v₂ ∩ Y
  set Y₃ := (G.distGraph 3).neighborFinset v₃ ∩ Y
  have hvu : (G.distGraph 3).Adj v u := ((G.distGraph 3).mem_neighborFinset v u).mp huY
  have hvX : v ∈ X := ((G.distGraph 3).mem_neighborFinset u v).mpr hvu.symm
  obtain ⟨hy1Y, hv1y1, hv2y1⟩ := y1_mem_and_adj G hY1 hY2
  have hpart_mem : ∀ z, z ∈ X ∨ z ∈ Y ∨ z = v₁ ∨ z = v₂ ∨ z = v₃ := fun z ↦ by
    have hm : z ∈ X ∪ Y ∪ {v₁, v₂, v₃} := hcov ▸ Finset.mem_univ z
    simp only [mem_union, mem_insert, mem_singleton] at hm; tauto
  have hx_v1 : ∀ x ∈ X, x ≠ v → (G.distGraph 3).Adj v₁ x := fun x hx hxv ↦
    ((G.distGraph 3).mem_neighborFinset v₁ x).mp
      (mem_inter.mp (hX1.symm ▸ Finset.mem_erase.mpr ⟨hxv, hx⟩)).1
  have hx_v2 : ∀ x ∈ X, x ≠ v → (G.distGraph 3).Adj v₂ x := fun x hx hxv ↦
    ((G.distGraph 3).mem_neighborFinset v₂ x).mp
      (mem_inter.mp (hX2.symm ▸ Finset.mem_erase.mpr ⟨hxv, hx⟩)).1
  have hy_v3 : ∀ y ∈ Y, y ≠ u → y ≠ y₁ → (G.distGraph 3).Adj v₃ y := fun y hy hyu hy1 ↦
    ((G.distGraph 3).mem_neighborFinset v₃ y).mp
      (mem_inter.mp (hY3.symm ▸ Finset.mem_erase.mpr ⟨hy1, Finset.mem_erase.mpr ⟨hyu, hy⟩⟩)).1
  obtain ⟨w₁, w₂, hvw1, hw1w2, hw2u, hvw2_2, _, hw12, hw1V, hw2V⟩ :=
    shortest_vu_path_in_V G hvu hcov
  simp only [mem_insert, mem_singleton] at hw1V hw2V
  rcases hw1V with h1 | h1 | h1 <;> rcases hw2V with h2 | h2 | h2
  · exact absurd (h1.trans h2.symm) hw12
  · -- Case (1): `v - v₁ - v₂ - u`
    have hvv1 : G.Adj v v₁ := h1 ▸ hvw1
    have hv1v2 : G.Adj v₁ v₂ := h1 ▸ h2 ▸ hw1w2
    have hvv2_2 : G.edist v v₂ = 2 := h2 ▸ hvw2_2
    have hNv1 : ∀ z, G.Adj v₁ z → z = v ∨ z = v₂ := fun z hv1z ↦ by
      rcases hpart_mem z with hX | hY | hz | hz | hz
      · by_cases hzv : z = v
        · exact Or.inl hzv
        · exact absurd (hx_v1 z hX hzv) (not_adj_distGraph_three_of_adj hv1z)
      · exact absurd (((G.distGraph 3).mem_neighborFinset v z).mp hY)
          (not_adj_distGraph_three_of_common_adj hvv1 hv1z)
      · exact absurd hz.symm hv1z.ne
      · exact Or.inr hz
      · exact absurd h13_adj (not_adj_distGraph_three_of_adj (hz ▸ hv1z))
    have hNv : ∀ z, G.Adj v z → z = v₁ := fun z hvz ↦ by
      rcases hpart_mem z with hX | hY | hz | hz | hz
      · exact absurd (hx_v1 z hX hvz.ne.symm) (not_adj_distGraph_three_of_common_adj hvv1.symm hvz)
      · exact absurd (((G.distGraph 3).mem_neighborFinset v z).mp hY)
          (not_adj_distGraph_three_of_adj hvz)
      · exact hz
      · rw [SimpleGraph.edist_eq_one_iff_adj.mpr (hz ▸ hvz)] at hvv2_2
        exact absurd hvv2_2 (by decide)
      · exact absurd h13_adj (not_adj_distGraph_three_of_common_adj hvv1.symm (hz ▸ hvz))
    obtain ⟨p, q, hvp, hpq, hqy1, _, hvq2, _, _⟩ := exists_path_of_edist_eq_three
      (SimpleGraph.distGraph_adj.mp (((G.distGraph 3).mem_neighborFinset v y₁).mp hy1Y)).2
    have hp : p = v₁ := hNv p hvp
    have hq : q = v₂ := (hNv1 q (hp ▸ hpq)).resolve_left (ne_of_edist_eq_two hvq2).symm
    exact not_adj_distGraph_three_of_adj (hq ▸ hqy1) hv2y1
  · exact not_adj_distGraph_three_of_adj (h1 ▸ h2 ▸ hw1w2) h13_adj
  · -- Case (2): `v - v₂ - v₁ - u`
    have hvv2 : G.Adj v v₂ := h1 ▸ hvw1
    have hv2v1 : G.Adj v₂ v₁ := h1 ▸ h2 ▸ hw1w2
    have hv1u : G.Adj v₁ u := h2 ▸ hw2u
    have hNv2 : ∀ z, G.Adj v₂ z → z = v ∨ z = v₁ := fun z hv2z ↦ by
      rcases hpart_mem z with hX | hY | hz | hz | hz
      · by_cases hzv : z = v
        · exact Or.inl hzv
        · exact absurd (hx_v2 z hX hzv) (not_adj_distGraph_three_of_adj hv2z)
      · exact absurd (((G.distGraph 3).mem_neighborFinset v z).mp hY)
          (not_adj_distGraph_three_of_common_adj hvv2 hv2z)
      · exact Or.inr hz
      · exact absurd hz.symm hv2z.ne
      · exact absurd h13_adj (not_adj_distGraph_three_of_common_adj hv2v1.symm (hz ▸ hv2z))
    obtain ⟨a₁, a₂, hy1a1, ha1a2, ha2v1, _, hy1a2_2, ha1v1_2, _⟩ :=
      exists_path_of_edist_eq_three (SimpleGraph.distGraph_adj.mp hv1y1.symm).2
    have ha2Y : a₂ ∈ Y := by
      rcases hpart_mem a₂ with hX | hY | ha2 | ha2 | ha2
      · exact absurd (((G.distGraph 3).mem_neighborFinset u a₂).mp hX)
          (not_adj_distGraph_three_of_common_adj hv1u.symm ha2v1.symm)
      · exact hY
      · exact absurd ha2 ha2v1.ne
      · exact absurd hv2y1 (not_adj_distGraph_three_of_common_adj (ha2 ▸ ha1a2).symm hy1a1.symm)
      · exact absurd h13_adj (not_adj_distGraph_three_of_adj (ha2 ▸ ha2v1).symm)
    have ha1Y : a₁ ∈ Y := by
      rcases hpart_mem a₁ with hX | hY | ha1 | ha1 | ha1
      · have ha1nv : a₁ ≠ v := fun heq ↦ not_adj_distGraph_three_of_adj (heq ▸ hy1a1.symm)
          (((G.distGraph 3).mem_neighborFinset v y₁).mp hy1Y)
        exact absurd (hx_v1 a₁ hX ha1nv) (not_adj_distGraph_three_of_edist_le_two
          (by rw [SimpleGraph.edist_comm]; exact ha1v1_2.le))
      · exact hY
      · exact absurd ha1 (ne_of_edist_eq_two ha1v1_2)
      · exact absurd hv2y1 (not_adj_distGraph_three_of_adj (ha1 ▸ hy1a1).symm)
      · have hv3a2 : G.Adj v₃ a₂ := ha1 ▸ ha1a2
        have ha2nu : a₂ ≠ u := fun heq ↦
          not_adj_distGraph_three_of_common_adj hv1u (heq ▸ hv3a2).symm h13_adj
        have ha2ny1 : a₂ ≠ y₁ := (ne_of_edist_eq_two hy1a2_2).symm
        exact absurd (hy_v3 a₂ ha2Y ha2nu ha2ny1) (not_adj_distGraph_three_of_adj hv3a2)
    have hv2a1 : (G.distGraph 3).Adj v₂ a₁ :=
      distGraph_three_adj_of_walk3 hv2v1 ha2v1.symm ha1a2.symm
        (fun h ↦ Finset.disjoint_left.mp hYV ha1Y (by simp [h]))
        (fun h ↦ (hNv2 a₁ h).elim
          (fun heq ↦ Finset.disjoint_left.mp hXY (heq ▸ hvX) ha1Y)
          (fun heq ↦ Finset.disjoint_left.mp hYV ha1Y (by simp [heq])))
        (fun z hv2z hza1 ↦ (hNv2 z hv2z).elim
          (fun heq ↦ not_adj_distGraph_three_of_adj (heq ▸ hza1)
            (((G.distGraph 3).mem_neighborFinset v a₁).mp ha1Y))
          (fun heq ↦ by
            have he1 : G.edist a₁ v₁ = 1 :=
              SimpleGraph.edist_eq_one_iff_adj.mpr (heq ▸ hza1).symm
            rw [he1] at ha1v1_2; exact absurd ha1v1_2 (by decide)))
    have ha1_eq_y1 : a₁ = y₁ := by
      have hm : a₁ ∈ Y₂ := mem_inter.mpr ⟨((G.distGraph 3).mem_neighborFinset v₂ a₁).mpr hv2a1,
        ha1Y⟩
      rw [hY2, mem_singleton] at hm; exact hm
    exact hy1a1.ne ha1_eq_y1.symm
  · exact absurd (h1.trans h2.symm) hw12
  · -- Case (3): `v - v₂ - v₃ - u`
    have hvv2 : G.Adj v v₂ := h1 ▸ hvw1
    have hv2v3 : G.Adj v₂ v₃ := h1 ▸ h2 ▸ hw1w2
    have hvv3_2 : G.edist v v₃ = 2 := h2 ▸ hvw2_2
    have hNv2 : ∀ z, G.Adj v₂ z → z = v ∨ z = v₃ := fun z hv2z ↦ by
      rcases hpart_mem z with hX | hY | hz | hz | hz
      · by_cases hzv : z = v
        · exact Or.inl hzv
        · exact absurd (hx_v2 z hX hzv) (not_adj_distGraph_three_of_adj hv2z)
      · exact absurd (((G.distGraph 3).mem_neighborFinset v z).mp hY)
          (not_adj_distGraph_three_of_common_adj hvv2 hv2z)
      · exact absurd h13_adj (not_adj_distGraph_three_of_common_adj (hz ▸ hv2z).symm hv2v3)
      · exact absurd hz.symm hv2z.ne
      · exact Or.inr hz
    have hNv : ∀ z, G.Adj v z → z = v₁ ∨ z = v₂ := fun z hvz ↦ by
      rcases hpart_mem z with hX | hY | hz | hz | hz
      · exact absurd (hx_v2 z hX hvz.ne.symm) (not_adj_distGraph_three_of_common_adj hvv2.symm hvz)
      · exact absurd (((G.distGraph 3).mem_neighborFinset v z).mp hY)
          (not_adj_distGraph_three_of_adj hvz)
      · exact Or.inl hz
      · exact Or.inr hz
      · rw [SimpleGraph.edist_eq_one_iff_adj.mpr (hz ▸ hvz)] at hvv3_2
        exact absurd hvv3_2 (by decide)
    have hY3_pos : 0 < #Y₃ := by
      rw [hY3]
      have h1' : #(Y.erase u) = #Y - 1 := Finset.card_erase_of_mem huY
      have h2' : #(Y.erase u) - 1 ≤ #((Y.erase u).erase y₁) := Finset.pred_card_le_card_erase
      omega
    obtain ⟨y, hy3⟩ := Finset.card_pos.mp hY3_pos
    have hv3y : (G.distGraph 3).Adj v₃ y :=
      ((G.distGraph 3).mem_neighborFinset v₃ y).mp (mem_inter.mp hy3).1
    have hyY : y ∈ Y := (mem_inter.mp hy3).2
    obtain ⟨p, q, hvp, hpq, hqy, _, hvq2, _, _⟩ := exists_path_of_edist_eq_three
      (SimpleGraph.distGraph_adj.mp (((G.distGraph 3).mem_neighborFinset v y).mp hyY)).2
    rcases hNv p hvp with hp | hp
    · have hv1q : G.Adj v₁ q := hp ▸ hpq
      rcases hpart_mem q with hX | hY | hq | hq | hq
      · exact absurd (hx_v1 q hX (ne_of_edist_eq_two hvq2).symm)
          (not_adj_distGraph_three_of_adj hv1q)
      · exact absurd (((G.distGraph 3).mem_neighborFinset v q).mp hY)
          (not_adj_distGraph_three_of_common_adj hvp hpq)
      · exact absurd hq.symm hv1q.ne
      · exact absurd h13_adj (not_adj_distGraph_three_of_common_adj (hq ▸ hv1q) hv2v3)
      · exact absurd h13_adj (not_adj_distGraph_three_of_adj (hq ▸ hv1q))
    · have hq : q = v₃ := (hNv2 q (hp ▸ hpq)).resolve_left (ne_of_edist_eq_two hvq2).symm
      exact not_adj_distGraph_three_of_adj (hq ▸ hqy) hv3y
  · exact not_adj_distGraph_three_of_adj (h1 ▸ h2 ▸ hw1w2).symm h13_adj
  · -- Case (4): `v - v₃ - v₂ - u`
    have hvv3 : G.Adj v v₃ := h1 ▸ hvw1
    have hv3v2 : G.Adj v₃ v₂ := h1 ▸ h2 ▸ hw1w2
    have hv2u : G.Adj v₂ u := h2 ▸ hw2u
    have hvv2_2 : G.edist v v₂ = 2 := h2 ▸ hvw2_2
    have hNv2 : ∀ z, G.Adj v₂ z → z = u ∨ z = v₃ := fun z hv2z ↦ by
      rcases hpart_mem z with hX | hY | hz | hz | hz
      · exact absurd (((G.distGraph 3).mem_neighborFinset u z).mp hX)
          (not_adj_distGraph_three_of_common_adj hv2u.symm hv2z)
      · by_cases hzu : z = u
        · exact Or.inl hzu
        · have hzy1 : z ≠ y₁ := fun heq ↦ not_adj_distGraph_three_of_adj hv2z (heq ▸ hv2y1)
          exact absurd (hy_v3 z hY hzu hzy1) (not_adj_distGraph_three_of_common_adj hv3v2 hv2z)
      · exact absurd h13_adj (not_adj_distGraph_three_of_common_adj (hz ▸ hv2z).symm hv3v2.symm)
      · exact absurd hz.symm hv2z.ne
      · exact Or.inr hz
    have hNv3 : ∀ z, G.Adj v₃ z → z = v ∨ z = v₂ := fun z hv3z ↦ by
      rcases hpart_mem z with hX | hY | hz | hz | hz
      · by_cases hzv : z = v
        · exact Or.inl hzv
        · exact absurd (hx_v2 z hX hzv) (not_adj_distGraph_three_of_common_adj hv3v2.symm hv3z)
      · exact absurd (((G.distGraph 3).mem_neighborFinset v z).mp hY)
          (not_adj_distGraph_three_of_common_adj hvv3 hv3z)
      · exact absurd h13_adj (not_adj_distGraph_three_of_adj (hz ▸ hv3z).symm)
      · exact Or.inr hz
      · exact absurd hz.symm hv3z.ne
    have hv_all : ∀ w ∈ X, w ≠ v → G.Adj v w := fun w hw hwv ↦ by
      obtain ⟨p, q, hv2p, hpq, hqw, _, hv2q2, _, _⟩ :=
        exists_path_of_edist_eq_three (SimpleGraph.distGraph_adj.mp (hx_v2 w hw hwv)).2
      have hp : p = v₃ := (hNv2 p hv2p).resolve_left fun hpu ↦
        not_adj_distGraph_three_of_common_adj (hpu ▸ hpq) hqw
          (((G.distGraph 3).mem_neighborFinset u w).mp hw)
      have hq : q = v := (hNv3 q (hp ▸ hpq)).resolve_right (ne_of_edist_eq_two hv2q2).symm
      exact hq ▸ hqw
    have hXer_pos : 0 < #(X.erase v) := by rw [Finset.card_erase_of_mem hvX]; omega
    obtain ⟨a, ha_er⟩ := Finset.card_pos.mp hXer_pos
    rcases Finset.mem_erase.mp ha_er with ⟨hav, haX⟩
    obtain ⟨p, q, hv1p, hpq, hqa, _, hv1q2, _, _⟩ :=
      exists_path_of_edist_eq_three (SimpleGraph.distGraph_adj.mp (hx_v1 a haX hav)).2
    have hqY : q ∈ Y := by
      rcases hpart_mem q with hX | hY | hq | hq | hq
      · by_cases hqv : q = v
        · have hpv : G.Adj p v := hqv ▸ hpq
          rcases hpart_mem p with hpX | hpY | hp | hp | hp
          · exact absurd (hx_v1 p hpX hpv.ne) (not_adj_distGraph_three_of_adj hv1p)
          · exact absurd (((G.distGraph 3).mem_neighborFinset v p).mp hpY)
              (not_adj_distGraph_three_of_adj hpv.symm)
          · exact absurd hp.symm hv1p.ne
          · rw [SimpleGraph.edist_eq_one_iff_adj.mpr (hp ▸ hpv).symm] at hvv2_2
            exact absurd hvv2_2 (by decide)
          · exact absurd h13_adj (not_adj_distGraph_three_of_adj (hp ▸ hv1p))
        · exact absurd (hx_v1 q hX hqv) (not_adj_distGraph_three_of_edist_le_two hv1q2.le)
      · exact hY
      · exact absurd hq.symm (ne_of_edist_eq_two hv1q2)
      · exact absurd (hx_v2 a haX hav) (not_adj_distGraph_three_of_adj (hq ▸ hqa))
      · rcases hNv3 a (hq ▸ hqa) with ha | ha
        · exact absurd ha hav
        · exact False.elim ((hx_v2 a haX hav).ne ha.symm)
    exact not_adj_distGraph_three_of_common_adj (hv_all a haX hav) hqa.symm
      (((G.distGraph 3).mem_neighborFinset v q).mp hqY)
  · exact absurd (h1.trans h2.symm) hw12

private theorem even_case23_ell1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ y₁ : V} {k : ℕ}
    (hcf : (G.distGraph 3).CliqueFree 3) (hk : 9 ≤ k) (hn : Fintype.card V = 2 * k)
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
    (hX3zero : #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) = 0)
    (h12_not_adj : ¬ (G.distGraph 3).Adj v₁ v₂)
    (hY1 : (G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset v = {y₁})
    (hY2 : (G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset v = {y₁})
    (hy1_n3 : ¬ (G.distGraph 3).Adj v₃ y₁)
    (hell1 : remEdges (G.distGraph 3) v₁ v₂ v₃ = 1) : False := by
  obtain ⟨_, hvX, hXY, hXind, hYind, hpart, hYdeg, hXdeg⟩ :=
    part3_setup G hcf he hmax huY h12 h13 h23 hXV hYV hcov
  have ⟨hX1_sub, _⟩ := subset_X_erase_v_and_card G hvX hYV (w := v₁) (by simp)
  have ⟨hX2_sub, hX2_le⟩ := subset_X_erase_v_and_card G hvX hYV (w := v₂) (by simp)
  set X := (G.distGraph 3).neighborFinset u
  set Y := (G.distGraph 3).neighborFinset v
  set X₁ := (G.distGraph 3).neighborFinset v₁ ∩ X
  set X₂ := (G.distGraph 3).neighborFinset v₂ ∩ X
  set Y₁ := (G.distGraph 3).neighborFinset v₁ ∩ Y
  set Y₂ := (G.distGraph 3).neighborFinset v₂ ∩ Y
  set Y₃ := (G.distGraph 3).neighborFinset v₃ ∩ Y
  have hΔ : k - 1 ≤ #Y := by
    obtain ⟨v', _, hΔ', _⟩ := exists_max_deg_distGraph_three G (by omega) he
    have := hmax v'
    rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
  obtain ⟨hy1Y, hv1y1, hv2y1⟩ := y1_mem_and_adj G hY1 hY2
  have hboundY : #(G.distGraph 3).edgeFinset ≤ #Y * #X + #X₂ +
      (if (G.distGraph 3).Adj v₃ y₁ then 3 else 2) + remEdges (G.distGraph 3) v₁ v₂ v₃ :=
    claim_2_1_Y_single_mask (G.distGraph 3) hcf h12 h13 h23 hXY hXV hYV hcov
      hXind hYind hYdeg hX3zero hy1Y hv1y1 hv2y1
  simp only [hy1_n3, ↓reduceIte, hell1] at hboundY
  have ⟨hYcard, hXcard, hX2eq⟩ := even_amgm_add_three hk hΔ (by omega) hX2_le (hn ▸ he) (by omega)
  have hX1_eq : X₁ = X.erase v := Finset.eq_of_subset_of_card_le hX1_sub
    (by rw [Finset.card_erase_of_mem hvX]; omega)
  have hX2_eq : X₂ = X.erase v := Finset.eq_of_subset_of_card_le hX2_sub
    (by rw [Finset.card_erase_of_mem hvX]; omega)
  have hE_leX : #(G.distGraph 3).edgeFinset ≤
      #Y * #X + #Y₁ + #Y₂ + #Y₃ + remEdges (G.distGraph 3) v₁ v₂ v₃ :=
    card_edgeFinset_le_mul_add_Y (G.distGraph 3) h12 h13 h23 hXY hXV hYV hcov hXind hYind hXdeg
  have hY1c : #Y₁ = 1 := by rw [hY1, Finset.card_singleton]
  have hY2c : #Y₂ = 1 := by rw [hY2, Finset.card_singleton]
  have hY3ge : k - 3 ≤ #Y₃ := even_Y3_lower hk (hn ▸ he) (by rw [← hYcard, ← hXcard]; omega)
  have hu_n3 : ¬ (G.distGraph 3).Adj v₃ u := fun h ↦
    Finset.disjoint_left.mp hXV (((G.distGraph 3).mem_neighborFinset u v₃).mpr h.symm) (by simp)
  have hu_n1 : ¬ (G.distGraph 3).Adj v₁ u := fun h ↦
    Finset.disjoint_left.mp hXV (((G.distGraph 3).mem_neighborFinset u v₁).mpr h.symm) (by simp)
  have huy1 : y₁ ≠ u := fun heq ↦ hu_n1 (heq ▸ hv1y1)
  have hY3_sub : Y₃ ⊆ (Y.erase u).erase y₁ := fun y hy ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ hy1_n3 (heq ▸ ((G.distGraph 3).mem_neighborFinset v₃ y).mp
      (mem_inter.mp hy).1),
      Finset.mem_erase.mpr ⟨fun heq ↦ hu_n3 (heq ▸ ((G.distGraph 3).mem_neighborFinset v₃ y).mp
        (mem_inter.mp hy).1), (mem_inter.mp hy).2⟩⟩
  have hY3_eq : Y₃ = (Y.erase u).erase y₁ := Finset.eq_of_subset_of_card_le hY3_sub <| by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huy1, hy1Y⟩),
      Finset.card_erase_of_mem huY]; omega
  by_cases h13a : (G.distGraph 3).Adj v₁ v₃
  · exact even_case23_ell1_of_adj G hk huY h13a hcov hYV hXY hXcard hYcard
      hX1_eq hX2_eq hY1 hY2 hY3_eq
  · have h23a : (G.distGraph 3).Adj v₂ v₃ := by
      rw [remEdges_def] at hell1
      by_contra h; simp only [h12_not_adj, h13a, h, ↓reduceIte] at hell1; omega
    have hswap : ({v₂, v₁, v₃} : Finset V) = {v₁, v₂, v₃} := by ext z; simp; tauto
    exact even_case23_ell1_of_adj G hk huY h23a (hswap ▸ hcov) (hswap ▸ hYV) hXY
      hXcard hYcard hX2_eq hX1_eq hY2 hY1 hY3_eq

/-! ## Section 5: Main Theorem for Case 2.3 -/

/-- Case 2.3 (`Even n`, `|X₃| = 0`, `¬ G₃.Adj v₁ v₂`, `|Y₁| ≥ 1`, `|Y₂| ≥ 1`): no triangle-free
distance-three graph on `n ≥ 18` even vertices with at least `(n - 2)² / 4 + 1` edges can satisfy
these partition conditions. -/
theorem even_case23_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ : V}
    (hcf : (G.distGraph 3).CliqueFree 3) (hn : 18 ≤ Fintype.card V)
    (heven : Even (Fintype.card V))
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
    (hX3zero : #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) = 0)
    (h12_not_adj : ¬ (G.distGraph 3).Adj v₁ v₂)
    (hY1pos : 1 ≤ #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset v))
    (hY2pos : 1 ≤ #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset v)) :
    False := by
  obtain ⟨k, hk_eq⟩ := heven
  have hn_eq : Fintype.card V = 2 * k := by omega
  have hk : 9 ≤ k := by omega
  obtain ⟨y₁, hy1Y, hY1, hY2⟩ := even_case23_unique_y1 G hcf hn he hmax huY
    h12 h13 h23 hXV hYV hcov hX3zero hY1pos hY2pos
  have hv1y1 : (G.distGraph 3).Adj v₁ y₁ :=
    ((G.distGraph 3).mem_neighborFinset v₁ y₁).mp (mem_inter.mp (hY1 ▸ mem_singleton_self y₁)).1
  have hv2y1 : (G.distGraph 3).Adj v₂ y₁ :=
    ((G.distGraph 3).mem_neighborFinset v₂ y₁).mp (mem_inter.mp (hY2 ▸ mem_singleton_self y₁)).1
  have hy1_n3 : ¬ (G.distGraph 3).Adj v₃ y₁ := even_case23_not_adj_v3_y1 G hcf hk hn_eq he hmax
    huY h12 h13 h23 hXV hYV hcov hord12 hX3zero hy1Y hv1y1 hv2y1
  have hell_le : remEdges (G.distGraph 3) v₁ v₂ v₃ ≤ 2 :=
    remEdges_le_two_of_cliqueFree_three hcf v₁ v₂ v₃
  rcases show remEdges (G.distGraph 3) v₁ v₂ v₃ = 0 ∨ remEdges (G.distGraph 3) v₁ v₂ v₃ = 1 ∨
      remEdges (G.distGraph 3) v₁ v₂ v₃ = 2 by omega with h0 | h1 | h2
  · obtain ⟨_, hvX, hXY, hXind, hYind, hpart, hYdeg, _⟩ :=
      part3_setup G hcf he hmax huY h12 h13 h23 hXV hYV hcov
    have ⟨_, hX2_le⟩ := subset_X_erase_v_and_card G hvX hYV (w := v₂) (by simp)
    set X := (G.distGraph 3).neighborFinset u
    set Y := (G.distGraph 3).neighborFinset v
    set X₂ := (G.distGraph 3).neighborFinset v₂ ∩ X
    have hΔ : k - 1 ≤ #Y := by
      obtain ⟨v', _, hΔ', _⟩ := exists_max_deg_distGraph_three G (by omega) he
      have := hmax v'
      rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
    have hbound : #(G.distGraph 3).edgeFinset ≤ #Y * #X + #X₂ +
        (if (G.distGraph 3).Adj v₃ y₁ then 3 else 2) + remEdges (G.distGraph 3) v₁ v₂ v₃ :=
      claim_2_1_Y_single_mask (G.distGraph 3) hcf h12 h13 h23 hXY hXV hYV hcov
        hXind hYind hYdeg hX3zero hy1Y hv1y1 hv2y1
    simp only [hy1_n3, ↓reduceIte, h0, add_zero] at hbound
    exact even_amgm_contradiction (x := #X) hk hΔ (by omega) (hn_eq ▸ he) (by omega)
  · exact even_case23_ell1 G hcf hk hn_eq he hmax huY h12 h13 h23 hXV hYV hcov hord12 hX3zero
      h12_not_adj hY1 hY2 hy1_n3 h1
  · exact even_case23_ell2 G hcf hk hn_eq he hmax huY h12 h13 h23 hXV hYV hcov hord12 hX3zero
      h12_not_adj hY1 hY2 hy1_n3 h2

end Papers.arxiv_2604_28060
