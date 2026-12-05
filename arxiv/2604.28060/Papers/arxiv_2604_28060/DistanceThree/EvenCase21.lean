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
# Triangle-Free Distance-Three Graphs: Even Order, Case 2 Setup, Case 2.1, and Case 2.2

Formalizes the setup and first two subcases of Case 2 (`|X₃| = 0`, even order `n ≥ 18`) in the
proof of the Turán upper bound for triangle-free distance-three graphs under standard Lean axioms:

- `even_case2_setup`: establishes `|X₁| ≥ 1`, `|X₂| ≥ 1`, and `¬ (G.distGraph 3).Adj v₁ v₂`.
- `even_case22_contradiction`: eliminates Case 2.2 (`|Y₁| = |Y₂| = 0`), where `X ∪ {v₃}` and
  `Y ∪ {v₁, v₂}` are independent sets in `G.distGraph 3`, bounding `#E(G₃) ≤ Δ (n - Δ - 2)`.
- `even_case21_contradiction` and `even_case21_symm_contradiction`: eliminate Case 2.1
  (`|Y₂| ≥ 1, |Y₁| = 0` and symmetrically `|Y₁| ≥ 1, |Y₂| = 0`) by splitting on `ℓ = 2` versus
  `ℓ ≤ 1` and analyzing all admissible shortest `v`–`u` paths via `claim_2_1_Y_with_deficit` and
  `claim_2_1_X_with_deficit`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2604_28060

/-! ## Section 1: Arithmetic, Partition, and Edge-Counting Helpers -/

private theorem card_partition_three_eq {V : Type*} [Fintype V] [DecidableEq V] {X Y : Finset V}
    {v₁ v₂ v₃ : V} (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ) : #X + #Y + 3 = Fintype.card V := by
  have hc := congrArg Finset.card hcov
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hXV, hYV⟩),
    Finset.card_union_of_disjoint hXY, Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_pair h23, Finset.card_univ] at hc
  omega

private theorem even_sq_div_four {k : ℕ} (hk : 1 ≤ k) : (k + k - 2) ^ 2 / 4 = (k - 1) ^ 2 := by
  have h : (k + k - 2) ^ 2 = 4 * (k - 1) ^ 2 := by zify [hk, show 2 ≤ k + k by omega]; ring
  rw [h, Nat.mul_div_cancel_left _ (by omega)]

private theorem even_quad_forces_eq {k Δ x x₁ c : ℕ} (hk : 2 ≤ k) (hΔ : k - 1 ≤ Δ)
    (hpart : x + Δ + 3 = k + k) (hx₁ : x₁ + 1 ≤ x) (hc : c ≤ 3)
    (hineq : (k - 1) ^ 2 + 1 ≤ Δ * x + x₁ + c) :
    Δ = k - 1 ∧ x = k - 2 ∧ x₁ = k - 3 ∧ c = 3 := by
  have h1 : (Δ : ℤ) * x + x₁ + c ≤ (k - 1 : ℤ) ^ 2 + (c : ℤ) - 2 := by
    have hkx : (x : ℤ) = 2 * k - Δ - 3 := by omega
    nlinarith [sq_nonneg ((Δ : ℤ) - (k - 1)), show (k : ℤ) - 1 ≤ Δ by omega,
      show (x₁ : ℤ) + 1 ≤ x by omega]
  have h2 : ((k - 1 : ℕ) : ℤ) ^ 2 + 1 ≤ (Δ : ℤ) * x + x₁ + c := by exact_mod_cast hineq
  have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  rw [hk1] at h2
  have hc3 : c = 3 := by omega
  have hΔeq : Δ = k - 1 := by
    have hkx : (x : ℤ) = 2 * k - Δ - 3 := by omega
    have hsq : ((Δ : ℤ) - (k - 1)) ^ 2 ≤ 0 := by
      nlinarith [show (k : ℤ) - 1 ≤ Δ by omega, show (x₁ : ℤ) + 1 ≤ x by omega,
        show (c : ℤ) = 3 by omega]
    have : (Δ : ℤ) - (k - 1) = 0 := by nlinarith [sq_nonneg ((Δ : ℤ) - (k - 1))]
    omega
  have hxeq : x = k - 2 := by omega
  have hx₁eq : x₁ = k - 3 := by
    subst hΔeq; subst hxeq; subst hc3
    have : (k - 1) * (k - 2) + (k - 3) + 3 = (k - 1) ^ 2 + 1 := by
      zify [show 3 ≤ k by omega, show 2 ≤ k by omega, show 1 ≤ k by omega]; ring
    omega
  exact ⟨hΔeq, hxeq, hx₁eq, hc3⟩

private theorem four_mul_mul_sub_le_sq_even (a b : ℕ) : 4 * (a * (b - a)) ≤ b ^ 2 := by
  by_cases h : a ≤ b
  · zify [h]; nlinarith [sq_nonneg ((b : ℤ) - 2 * a)]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h)]; simp

private theorem mem_part_cases {V : Type*} [Fintype V] [DecidableEq V] {X Y : Finset V}
    {v₁ v₂ v₃ : V} (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ) (z : V) :
    z ∈ X ∨ z ∈ Y ∨ z = v₁ ∨ z = v₂ ∨ z = v₃ := by
  have h : z ∈ X ∪ Y ∪ {v₁, v₂, v₃} := hcov ▸ Finset.mem_univ z
  simp only [mem_union, mem_insert, mem_singleton] at h; tauto

private theorem not_mem_nbhd3_of_edist_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel (G.distGraph 3).Adj] {a z : V} (h : G.edist a z ≤ 2) :
    z ∉ (G.distGraph 3).neighborFinset a := fun hz ↦
  not_adj_distGraph_three_of_edist_le_two h (((G.distGraph 3).mem_neighborFinset a z).mp hz)

private theorem not_mem_nbhd3_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel (G.distGraph 3).Adj] {a z : V} (h : G.Adj a z) :
    z ∉ (G.distGraph 3).neighborFinset a := fun hz ↦
  not_adj_distGraph_three_of_adj h (((G.distGraph 3).mem_neighborFinset a z).mp hz)

private theorem not_mem_nbhd3_of_common_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel (G.distGraph 3).Adj] {a b z : V} (hab : G.Adj a b) (hbz : G.Adj b z) :
    z ∉ (G.distGraph 3).neighborFinset a :=
  not_mem_nbhd3_of_edist_le_two (edist_le_two_of_adj_adj hab hbz)

private theorem edist_eq_three_of_mem_nbhd3 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel (G.distGraph 3).Adj] {a z : V} (hz : z ∈ (G.distGraph 3).neighborFinset a) :
    G.edist a z = 3 :=
  (SimpleGraph.distGraph_adj.mp (((G.distGraph 3).mem_neighborFinset a z).mp hz)).2

private theorem edist_eq_three_of_adj3 {V : Type*} {G : SimpleGraph V} {a b : V}
    (h : (G.distGraph 3).Adj a b) : G.edist a b = 3 :=
  (SimpleGraph.distGraph_adj.mp h).2

private theorem edist_eq_three_of_walk3_of_no_short {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (hne : a ≠ d) (hnadj : ¬ G.Adj a d)
    (hno2 : ∀ z, G.Adj a z → ¬ G.Adj z d) : G.edist a d = 3 := by
  have hle : G.edist a d ≤ 3 := by
    simpa using (SimpleGraph.Walk.cons h1 (.cons h2 (.cons h3 .nil))).edist_le
  cases hed : G.edist a d with
  | top => simp [hed] at hle
  | coe m =>
    have hm3 : m ≤ 3 := by rw [hed] at hle; exact_mod_cast hle
    have hm0 : m ≠ 0 := fun h0 ↦ hne (SimpleGraph.edist_eq_zero_iff.mp (by rw [hed, h0]; rfl))
    have hm1 : m ≠ 1 := fun h1' ↦
      hnadj (SimpleGraph.edist_eq_one_iff_adj.mp (by rw [hed, h1']; rfl))
    have hm2 : m ≠ 2 := fun h2' ↦ by
      obtain ⟨_, _, ⟨z, haz, hdz⟩⟩ := SimpleGraph.edist_eq_two_iff.mp (by rw [hed, h2']; rfl)
      exact hno2 z haz hdz.symm
    have : m = 3 := by omega
    rw [this]; rfl

private theorem shortest_vu_path_in_V {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ : V}
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₁, v₂, v₃} = Finset.univ) :
    ∃ p q : V, G.Adj v p ∧ G.Adj p q ∧ G.Adj q u ∧
      G.edist v p = 1 ∧ G.edist v q = 2 ∧ G.edist p u = 2 ∧ G.edist q u = 1 ∧ p ≠ q ∧
      (p = v₁ ∨ p = v₂ ∨ p = v₃) ∧ (q = v₁ ∨ q = v₂ ∨ q = v₃) := by
  obtain ⟨p, q, hvp, hpq, hqu, hvp1, hvq2, hpu2, hqu1⟩ :=
    exists_path_of_edist_eq_three (edist_eq_three_of_mem_nbhd3 huY)
  have hpV : p = v₁ ∨ p = v₂ ∨ p = v₃ := by
    rcases mem_part_cases hcov p with hpX | hpY | hV
    · exact absurd hpX (not_mem_nbhd3_of_edist_le_two (by rw [SimpleGraph.edist_comm, hpu2]))
    · exact absurd hpY (not_mem_nbhd3_of_adj hvp)
    · exact hV
  have hqV : q = v₁ ∨ q = v₂ ∨ q = v₃ := by
    rcases mem_part_cases hcov q with hqX | hqY | hV
    · exact absurd hqX (not_mem_nbhd3_of_adj hqu.symm)
    · exact absurd hqY (not_mem_nbhd3_of_edist_le_two hvq2.le)
    · exact hV
  exact ⟨p, q, hvp, hpq, hqu, hvp1, hvq2, hpu2, hqu1, hpq.ne, hpV, hqV⟩

private theorem nbhdMask_eq_of_iff {V : Type*} {H : SimpleGraph V} [DecidableRel H.Adj]
    {v₁ v₂ v₃ w : V} {A : Finset (Fin 3)}
    (h0 : H.Adj w v₁ ↔ (0 : Fin 3) ∈ A) (h1 : H.Adj w v₂ ↔ (1 : Fin 3) ∈ A)
    (h2 : H.Adj w v₃ ↔ (2 : Fin 3) ∈ A) : nbhdMask H v₁ v₂ v₃ w = A := by
  ext i; fin_cases i
  · change (0 : Fin 3) ∈ nbhdMask H v₁ v₂ v₃ w ↔ (0 : Fin 3) ∈ A
    rw [mem_nbhdMask, tripleVert_zero]; exact h0
  · change (1 : Fin 3) ∈ nbhdMask H v₁ v₂ v₃ w ↔ (1 : Fin 3) ∈ A
    rw [mem_nbhdMask, tripleVert_one]; exact h1
  · change (2 : Fin 3) ∈ nbhdMask H v₁ v₂ v₃ w ↔ (2 : Fin 3) ∈ A
    rw [mem_nbhdMask, tripleVert_two]; exact h2

private theorem term_nonpos (c : ℕ) (z : ℤ) : (c : ℤ) * min z 0 ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg c) (min_le_right z 0)

private theorem term_le_of_pos {c : ℕ} (hc : 1 ≤ c) (z : ℤ) : (c : ℤ) * min z 0 ≤ z :=
  calc (c : ℤ) * min z 0 ≤ 1 * min z 0 :=
        mul_le_mul_of_nonpos_right (by exact_mod_cast hc) (min_le_right z 0)
    _ = min z 0 := one_mul _
    _ ≤ z := min_le_left z 0

private theorem seven_sum_le_second {c₁ c₂ c₃ c₄ c₅ c₆ c₇ : ℕ} {z₁ z₂ z₃ z₄ z₅ z₆ z₇ : ℤ}
    (hc₂ : 1 ≤ c₂) :
    (c₁ : ℤ) * min z₁ 0 + c₂ * min z₂ 0 + c₃ * min z₃ 0 + c₄ * min z₄ 0 +
      c₅ * min z₅ 0 + c₆ * min z₆ 0 + c₇ * min z₇ 0 ≤ z₂ := by
  have := term_nonpos c₁ z₁; have := term_le_of_pos hc₂ z₂; have := term_nonpos c₃ z₃
  have := term_nonpos c₄ z₄; have := term_nonpos c₅ z₅; have := term_nonpos c₆ z₆
  have := term_nonpos c₇ z₇; linarith

private theorem seven_sum_le_fourth {c₁ c₂ c₃ c₄ c₅ c₆ c₇ : ℕ} {z₁ z₂ z₃ z₄ z₅ z₆ z₇ : ℤ}
    (hc₄ : 1 ≤ c₄) :
    (c₁ : ℤ) * min z₁ 0 + c₂ * min z₂ 0 + c₃ * min z₃ 0 + c₄ * min z₄ 0 +
      c₅ * min z₅ 0 + c₆ * min z₆ 0 + c₇ * min z₇ 0 ≤ z₄ := by
  have := term_nonpos c₁ z₁; have := term_nonpos c₂ z₂; have := term_nonpos c₃ z₃
  have := term_le_of_pos hc₄ z₄; have := term_nonpos c₅ z₅; have := term_nonpos c₆ z₆
  have := term_nonpos c₇ z₇; linarith

private theorem seven_sum_le_sixth {c₁ c₂ c₃ c₄ c₅ c₆ c₇ : ℕ} {z₁ z₂ z₃ z₄ z₅ z₆ z₇ : ℤ}
    (hc₆ : 1 ≤ c₆) :
    (c₁ : ℤ) * min z₁ 0 + c₂ * min z₂ 0 + c₃ * min z₃ 0 + c₄ * min z₄ 0 +
      c₅ * min z₅ 0 + c₆ * min z₆ 0 + c₇ * min z₇ 0 ≤ z₆ := by
  have := term_nonpos c₁ z₁; have := term_nonpos c₂ z₂; have := term_nonpos c₃ z₃
  have := term_nonpos c₄ z₄; have := term_nonpos c₅ z₅; have := term_le_of_pos hc₆ z₆
  have := term_nonpos c₇ z₇; linarith

section ClaimKeep
variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
  {X Y : Finset V} {v₁ v₂ v₃ : V}

private theorem claim_terms_keep_one (S T : Finset V) (hy2 : 1 ≤ countExact H T v₁ v₂ v₃ {1}) :
    (countExact H T v₁ v₂ v₃ {0, 1, 2} : ℤ) * min (-((#((H.neighborFinset v₁ ∩ S) ∪
      (H.neighborFinset v₂ ∩ S) ∪ (H.neighborFinset v₃ ∩ S)) : ℤ)) + 3) 0 +
    (countExact H T v₁ v₂ v₃ {0, 1} : ℤ) *
      min (-((#((H.neighborFinset v₁ ∩ S) ∪ (H.neighborFinset v₂ ∩ S)) : ℤ)) + 2) 0 +
    (countExact H T v₁ v₂ v₃ {0, 2} : ℤ) *
      min (-((#((H.neighborFinset v₁ ∩ S) ∪ (H.neighborFinset v₃ ∩ S)) : ℤ)) + 2) 0 +
    (countExact H T v₁ v₂ v₃ {1, 2} : ℤ) *
      min (-((#((H.neighborFinset v₂ ∩ S) ∪ (H.neighborFinset v₃ ∩ S)) : ℤ)) + 2) 0 +
    (countExact H T v₁ v₂ v₃ {0} : ℤ) * min (-((#(H.neighborFinset v₁ ∩ S) : ℤ)) + 1) 0 +
    (countExact H T v₁ v₂ v₃ {1} : ℤ) * min (-((#(H.neighborFinset v₂ ∩ S) : ℤ)) + 1) 0 +
    (countExact H T v₁ v₂ v₃ {2} : ℤ) * min (-((#(H.neighborFinset v₃ ∩ S) : ℤ)) + 1) 0 ≤
    -((#(H.neighborFinset v₂ ∩ S) : ℤ)) + 1 := seven_sum_le_sixth hy2

private theorem claim_terms_keep_onetwo (S T : Finset V)
    (hy23 : 1 ≤ countExact H T v₁ v₂ v₃ {1, 2}) :
    (countExact H T v₁ v₂ v₃ {0, 1, 2} : ℤ) * min (-((#((H.neighborFinset v₁ ∩ S) ∪
      (H.neighborFinset v₂ ∩ S) ∪ (H.neighborFinset v₃ ∩ S)) : ℤ)) + 3) 0 +
    (countExact H T v₁ v₂ v₃ {0, 1} : ℤ) *
      min (-((#((H.neighborFinset v₁ ∩ S) ∪ (H.neighborFinset v₂ ∩ S)) : ℤ)) + 2) 0 +
    (countExact H T v₁ v₂ v₃ {0, 2} : ℤ) *
      min (-((#((H.neighborFinset v₁ ∩ S) ∪ (H.neighborFinset v₃ ∩ S)) : ℤ)) + 2) 0 +
    (countExact H T v₁ v₂ v₃ {1, 2} : ℤ) *
      min (-((#((H.neighborFinset v₂ ∩ S) ∪ (H.neighborFinset v₃ ∩ S)) : ℤ)) + 2) 0 +
    (countExact H T v₁ v₂ v₃ {0} : ℤ) * min (-((#(H.neighborFinset v₁ ∩ S) : ℤ)) + 1) 0 +
    (countExact H T v₁ v₂ v₃ {1} : ℤ) * min (-((#(H.neighborFinset v₂ ∩ S) : ℤ)) + 1) 0 +
    (countExact H T v₁ v₂ v₃ {2} : ℤ) * min (-((#(H.neighborFinset v₃ ∩ S) : ℤ)) + 1) 0 ≤
    -((#((H.neighborFinset v₂ ∩ S) ∪ (H.neighborFinset v₃ ∩ S)) : ℤ)) + 2 :=
  seven_sum_le_fourth hy23

private theorem claim_terms_keep_zeroone (S T : Finset V)
    (hx12 : 1 ≤ countExact H T v₁ v₂ v₃ {0, 1}) :
    (countExact H T v₁ v₂ v₃ {0, 1, 2} : ℤ) * min (-((#((H.neighborFinset v₁ ∩ S) ∪
      (H.neighborFinset v₂ ∩ S) ∪ (H.neighborFinset v₃ ∩ S)) : ℤ)) + 3) 0 +
    (countExact H T v₁ v₂ v₃ {0, 1} : ℤ) *
      min (-((#((H.neighborFinset v₁ ∩ S) ∪ (H.neighborFinset v₂ ∩ S)) : ℤ)) + 2) 0 +
    (countExact H T v₁ v₂ v₃ {0, 2} : ℤ) *
      min (-((#((H.neighborFinset v₁ ∩ S) ∪ (H.neighborFinset v₃ ∩ S)) : ℤ)) + 2) 0 +
    (countExact H T v₁ v₂ v₃ {1, 2} : ℤ) *
      min (-((#((H.neighborFinset v₂ ∩ S) ∪ (H.neighborFinset v₃ ∩ S)) : ℤ)) + 2) 0 +
    (countExact H T v₁ v₂ v₃ {0} : ℤ) * min (-((#(H.neighborFinset v₁ ∩ S) : ℤ)) + 1) 0 +
    (countExact H T v₁ v₂ v₃ {1} : ℤ) * min (-((#(H.neighborFinset v₂ ∩ S) : ℤ)) + 1) 0 +
    (countExact H T v₁ v₂ v₃ {2} : ℤ) * min (-((#(H.neighborFinset v₃ ∩ S) : ℤ)) + 1) 0 ≤
    -((#((H.neighborFinset v₁ ∩ S) ∪ (H.neighborFinset v₂ ∩ S)) : ℤ)) + 2 :=
  seven_sum_le_second hx12

private theorem claim_Y_keep_one (hcf : H.CliqueFree 3)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂) (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂)
    (hYdeg : ∀ y ∈ Y, H.degree y ≤ #X) (hX3 : #(H.neighborFinset v₃ ∩ X) = 0)
    (hy2 : 1 ≤ countExact H Y v₁ v₂ v₃ {1}) :
    #H.edgeFinset ≤ #Y * #X + #(H.neighborFinset v₁ ∩ X) + 1 + remEdges H v₁ v₂ v₃ := by
  have h := claim_2_1_Y H hcf h12 h13 h23 hXY hXV hYV hcov hXind hYind hYdeg
  have hs := claim_terms_keep_one H X Y hy2
  have hz : (#H.edgeFinset : ℤ) ≤
      (#Y : ℤ) * (#X : ℤ) + (#(H.neighborFinset v₁ ∩ X) : ℤ) + 1 + (remEdges H v₁ v₂ v₃ : ℤ) := by
    rw [hX3, Nat.cast_zero] at h hs; linarith
  exact_mod_cast hz

private theorem claim_Y_keep_one_def (hcf : H.CliqueFree 3)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂) (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂)
    (hYdeg : ∀ y ∈ Y, H.degree y ≤ #X) (hX3 : #(H.neighborFinset v₃ ∩ X) = 0)
    (hy2 : 1 ≤ countExact H Y v₁ v₂ v₃ {1}) {y₀ : V} (hy₀ : y₀ ∈ Y) (d : ℕ)
    (hdef : (H.degree y₀ : ℤ) + d ≤ (#X : ℤ) +
      claimBound (H.neighborFinset v₁ ∩ X) (H.neighborFinset v₂ ∩ X)
        (H.neighborFinset v₃ ∩ X) (nbhdMask H v₁ v₂ v₃ y₀)) :
    #H.edgeFinset + d ≤ #Y * #X + #(H.neighborFinset v₁ ∩ X) + 1 + remEdges H v₁ v₂ v₃ := by
  have h := claim_2_1_Y_with_deficit H hcf h12 h13 h23 hXY hXV hYV hcov hXind hYind hYdeg
    hy₀ d hdef
  have hs := claim_terms_keep_one H X Y hy2
  have hz : (#H.edgeFinset : ℤ) + d ≤
      (#Y : ℤ) * (#X : ℤ) + (#(H.neighborFinset v₁ ∩ X) : ℤ) + 1 + (remEdges H v₁ v₂ v₃ : ℤ) := by
    rw [hX3, Nat.cast_zero] at h hs; linarith
  exact_mod_cast hz

private theorem claim_Y_keep_onetwo (hcf : H.CliqueFree 3)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂) (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂)
    (hYdeg : ∀ y ∈ Y, H.degree y ≤ #X) (hX3 : #(H.neighborFinset v₃ ∩ X) = 0)
    (hy23 : 1 ≤ countExact H Y v₁ v₂ v₃ {1, 2}) :
    #H.edgeFinset ≤ #Y * #X + #(H.neighborFinset v₁ ∩ X) + 2 + remEdges H v₁ v₂ v₃ := by
  have h := claim_2_1_Y H hcf h12 h13 h23 hXY hXV hYV hcov hXind hYind hYdeg
  have hX3e : H.neighborFinset v₃ ∩ X = ∅ := Finset.card_eq_zero.mp hX3
  have hs := claim_terms_keep_onetwo H X Y hy23
  have hz : (#H.edgeFinset : ℤ) ≤
      (#Y : ℤ) * (#X : ℤ) + (#(H.neighborFinset v₁ ∩ X) : ℤ) + 2 + (remEdges H v₁ v₂ v₃ : ℤ) := by
    simp only [hX3e, Finset.union_empty, Finset.card_empty, Nat.cast_zero, neg_zero, zero_add,
      add_zero, show min (1 : ℤ) 0 = 0 by decide, mul_zero] at hs h; linarith
  exact_mod_cast hz

private theorem claim_Y_keep_onetwo_def (hcf : H.CliqueFree 3)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂) (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂)
    (hYdeg : ∀ y ∈ Y, H.degree y ≤ #X) (hX3 : #(H.neighborFinset v₃ ∩ X) = 0)
    (hy23 : 1 ≤ countExact H Y v₁ v₂ v₃ {1, 2}) {y₀ : V} (hy₀ : y₀ ∈ Y) (d : ℕ)
    (hdef : (H.degree y₀ : ℤ) + d ≤ (#X : ℤ) +
      claimBound (H.neighborFinset v₁ ∩ X) (H.neighborFinset v₂ ∩ X)
        (H.neighborFinset v₃ ∩ X) (nbhdMask H v₁ v₂ v₃ y₀)) :
    #H.edgeFinset + d ≤ #Y * #X + #(H.neighborFinset v₁ ∩ X) + 2 + remEdges H v₁ v₂ v₃ := by
  have h := claim_2_1_Y_with_deficit H hcf h12 h13 h23 hXY hXV hYV hcov hXind hYind hYdeg
    hy₀ d hdef
  have hX3e : H.neighborFinset v₃ ∩ X = ∅ := Finset.card_eq_zero.mp hX3
  have hs := claim_terms_keep_onetwo H X Y hy23
  have hz : (#H.edgeFinset : ℤ) + d ≤
      (#Y : ℤ) * (#X : ℤ) + (#(H.neighborFinset v₁ ∩ X) : ℤ) + 2 + (remEdges H v₁ v₂ v₃ : ℤ) := by
    simp only [hX3e, Finset.union_empty, Finset.card_empty, Nat.cast_zero, neg_zero, zero_add,
      add_zero, show min (1 : ℤ) 0 = 0 by decide, mul_zero] at hs h; linarith
  exact_mod_cast hz

private theorem claim_X_keep_zeroone (hcf : H.CliqueFree 3)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂) (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂)
    (hXdeg : ∀ x ∈ X, H.degree x ≤ #Y) (hY1 : #(H.neighborFinset v₁ ∩ Y) = 0)
    (hx12 : 1 ≤ countExact H X v₁ v₂ v₃ {0, 1}) :
    #H.edgeFinset ≤ #Y * #X + #(H.neighborFinset v₃ ∩ Y) + 2 + remEdges H v₁ v₂ v₃ := by
  have h := claim_2_1_X H hcf h12 h13 h23 hXY hXV hYV hcov hXind hYind hXdeg
  have hY1e : H.neighborFinset v₁ ∩ Y = ∅ := Finset.card_eq_zero.mp hY1
  have hs := claim_terms_keep_zeroone H Y X hx12
  have hz : (#H.edgeFinset : ℤ) ≤
      (#Y : ℤ) * (#X : ℤ) + (#(H.neighborFinset v₃ ∩ Y) : ℤ) + 2 + (remEdges H v₁ v₂ v₃ : ℤ) := by
    simp only [hY1e, Finset.empty_union, Finset.card_empty, Nat.cast_zero, neg_zero, zero_add,
      add_zero, show min (1 : ℤ) 0 = 0 by decide, mul_zero] at hs h; linarith
  exact_mod_cast hz

private theorem claim_X_keep_zeroone_def (hcf : H.CliqueFree 3)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint X Y) (hXV : Disjoint X {v₁, v₂, v₃}) (hYV : Disjoint Y {v₁, v₂, v₃})
    (hcov : X ∪ Y ∪ {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂) (hYind : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ¬ H.Adj y₁ y₂)
    (hXdeg : ∀ x ∈ X, H.degree x ≤ #Y) (hY1 : #(H.neighborFinset v₁ ∩ Y) = 0)
    (hx12 : 1 ≤ countExact H X v₁ v₂ v₃ {0, 1}) {x₀ : V} (hx₀ : x₀ ∈ X) (d : ℕ)
    (hdef : (H.degree x₀ : ℤ) + d ≤ (#Y : ℤ) +
      claimBound (H.neighborFinset v₁ ∩ Y) (H.neighborFinset v₂ ∩ Y)
        (H.neighborFinset v₃ ∩ Y) (nbhdMask H v₁ v₂ v₃ x₀)) :
    #H.edgeFinset + d ≤ #Y * #X + #(H.neighborFinset v₃ ∩ Y) + 2 + remEdges H v₁ v₂ v₃ := by
  have h := claim_2_1_X_with_deficit H hcf h12 h13 h23 hXY hXV hYV hcov hXind hYind hXdeg
    hx₀ d hdef
  have hY1e : H.neighborFinset v₁ ∩ Y = ∅ := Finset.card_eq_zero.mp hY1
  have hs := claim_terms_keep_zeroone H Y X hx12
  have hz : (#H.edgeFinset : ℤ) + d ≤
      (#Y : ℤ) * (#X : ℤ) + (#(H.neighborFinset v₃ ∩ Y) : ℤ) + 2 + (remEdges H v₁ v₂ v₃ : ℤ) := by
    simp only [hY1e, Finset.empty_union, Finset.card_empty, Nat.cast_zero, neg_zero, zero_add,
      add_zero, show min (1 : ℤ) 0 = 0 by decide, mul_zero] at hs h; linarith
  exact_mod_cast hz

end ClaimKeep

private theorem even_partition_facts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ : V} {k : ℕ}
    (hcf : (G.distGraph 3).CliqueFree 3) (hk : 9 ≤ k) (hcardV : Fintype.card V = k + k)
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset)
    (hmax : ∀ w, (G.distGraph 3).degree w ≤ (G.distGraph 3).degree v)
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXV : Disjoint ((G.distGraph 3).neighborFinset u) {v₁, v₂, v₃})
    (hYV : Disjoint ((G.distGraph 3).neighborFinset v) {v₁, v₂, v₃})
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₁, v₂, v₃} = Finset.univ) :
    v ∈ (G.distGraph 3).neighborFinset u ∧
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
        (G.distGraph 3).degree x ≤ #((G.distGraph 3).neighborFinset v)) ∧
      k - 1 ≤ #((G.distGraph 3).neighborFinset v) ∧
      (∀ w ∈ ({v₁, v₂, v₃} : Finset V), ¬ (G.distGraph 3).Adj w v) := by
  have hvu : (G.distGraph 3).Adj v u := ((G.distGraph 3).mem_neighborFinset v u).mp huY
  have hvX : v ∈ (G.distGraph 3).neighborFinset u :=
    ((G.distGraph 3).mem_neighborFinset u v).mpr hvu.symm
  have hXY := disjoint_neighborFinset_of_cliqueFree_three hcf hvu
  have hpart := card_partition_three_eq h12 h13 h23 hXY hXV hYV hcov
  have hdegY : (G.distGraph 3).degree v = #((G.distGraph 3).neighborFinset v) :=
    (SimpleGraph.card_neighborFinset_eq_degree (G.distGraph 3) v).symm
  refine ⟨hvX, hXY, neighborFinset_indep_of_cliqueFree_three hcf u,
    neighborFinset_indep_of_cliqueFree_three hcf v, hpart, fun y hy ↦ ?_,
    fun x _ ↦ hdegY ▸ hmax x, ?_, fun w hw hadj ↦
      Finset.disjoint_left.mp hYV (((G.distGraph 3).mem_neighborFinset v w).mpr hadj.symm) hw⟩
  · have hle := deg_distGraph_three_le_sub_three_of_mem_N3 G hcf he hy
    rw [hdegY] at hle; omega
  · obtain ⟨v', _, hΔ', _⟩ := exists_max_deg_distGraph_three G (by omega) he
    have := hmax v'; rw [hdegY] at this; omega

/-! ## Section 2: Case 2 Setup and Case 2.2 (`|Y₁| = |Y₂| = 0`) -/

/-- Case 2 setup (`Even n`, `18 ≤ n`, `|X₃| = 0`): forces `|X₁| ≥ 1`, `|X₂| ≥ 1`, and
`¬ (G.distGraph 3).Adj v₁ v₂`. -/
theorem even_case2_setup {V : Type*} [Fintype V] [DecidableEq V]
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
    (hX3 : #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) = 0) :
    1 ≤ #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset u) ∧
      1 ≤ #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset u) ∧
      ¬ (G.distGraph 3).Adj v₁ v₂ := by
  obtain ⟨k, hk⟩ := heven
  obtain ⟨hvX, hXY, hXind, hYind, hpart, hYdeg, _, hΔlo, hv_not⟩ :=
    even_partition_facts G hcf (by omega) hk he hmax huY h12 h13 h23 hXV hYV hcov
  set X := (G.distGraph 3).neighborFinset u
  set Y := (G.distGraph 3).neighborFinset v
  set X₁ := (G.distGraph 3).neighborFinset v₁ ∩ X
  set X₂ := (G.distGraph 3).neighborFinset v₂ ∩ X
  have hlarge := eq_X_1_large (G.distGraph 3) h12 h13 h23 hXY hXV hYV hcov hXind hYind hYdeg
    (by omega) he (by omega)
  change (Fintype.card V + 1) / 2 ≤ #X₁ + #X₂ + #((G.distGraph 3).neighborFinset v₃ ∩ X) +
    remEdges (G.distGraph 3) v₁ v₂ v₃ at hlarge
  have hell2 := remEdges_le_two_of_cliqueFree_three hcf v₁ v₂ v₃
  have hX1_sub : X₁ ⊆ X.erase v := fun x hx ↦ Finset.mem_erase.mpr
    ⟨fun heq ↦ hv_not v₁ (by simp)
      (((G.distGraph 3).mem_neighborFinset v₁ x).mp (mem_inter.mp hx).1 |> (heq ▸ ·)),
      (mem_inter.mp hx).2⟩
  have hX2_sub : X₂ ⊆ X.erase v := fun x hx ↦ Finset.mem_erase.mpr
    ⟨fun heq ↦ hv_not v₂ (by simp)
      (((G.distGraph 3).mem_neighborFinset v₂ x).mp (mem_inter.mp hx).1 |> (heq ▸ ·)),
      (mem_inter.mp hx).2⟩
  have hX1_le : #X₁ ≤ k - 3 := by
    have := Finset.card_le_card hX1_sub; rw [Finset.card_erase_of_mem hvX] at this; omega
  have h12n : ¬ (G.distGraph 3).Adj v₁ v₂ := by
    intro h12a
    have hdisj : Disjoint X₁ X₂ := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      not_adj_of_cliqueFree_three hcf
        (((G.distGraph 3).mem_neighborFinset v₁ x).mp (mem_inter.mp hx1).1).symm
        (((G.distGraph 3).mem_neighborFinset v₂ x).mp (mem_inter.mp hx2).1).symm h12a
    have hle := Finset.card_le_card (Finset.union_subset hX1_sub hX2_sub)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hvX] at hle; omega
  exact ⟨by omega, by omega, h12n⟩

/-- Case 2.2 (`¬ G₃.Adj v₁ v₂`, `|Y₁| = |Y₂| = 0`): `Y ∪ {v₁, v₂}` is independent in
`G.distGraph 3`, so every edge not incident to `X` is incident to `v₃`, yielding
`#E(G₃) ≤ Δ (n - Δ - 2) ≤ (n - 2)² / 4`, contradicting the extremal edge lower bound. -/
theorem even_case22_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ : V}
    (hcf : (G.distGraph 3).CliqueFree 3)
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset)
    (hmax : ∀ w, (G.distGraph 3).degree w ≤ (G.distGraph 3).degree v)
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXV : Disjoint ((G.distGraph 3).neighborFinset u) {v₁, v₂, v₃})
    (hYV : Disjoint ((G.distGraph 3).neighborFinset v) {v₁, v₂, v₃})
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₁, v₂, v₃} = Finset.univ)
    (h12n : ¬ (G.distGraph 3).Adj v₁ v₂)
    (hY1 : #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset v) = 0)
    (hY2 : #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset v) = 0) :
    False := by
  set X := (G.distGraph 3).neighborFinset u
  set Y := (G.distGraph 3).neighborFinset v
  have hvu : (G.distGraph 3).Adj v u := ((G.distGraph 3).mem_neighborFinset v u).mp huY
  have hXY := disjoint_neighborFinset_of_cliqueFree_three hcf hvu
  have hXind := neighborFinset_indep_of_cliqueFree_three hcf u
  have hYind := neighborFinset_indep_of_cliqueFree_three hcf v
  have hpart := card_partition_three_eq h12 h13 h23 hXY hXV hYV hcov
  have hcov' : Y ∪ X ∪ {v₁, v₂, v₃} = Finset.univ := by rw [Finset.union_comm Y X]; exact hcov
  have hedge := card_edgeFinset_eq_sum_degree_add (G.distGraph 3) h12 h13 h23 hXY.symm hYV hXV
    hcov' hYind hXind
  have hdeg_v3 : #((G.distGraph 3).neighborFinset v₃ ∩ Y) + remEdges (G.distGraph 3) v₁ v₂ v₃ ≤
      (G.distGraph 3).degree v₃ := by
    have hdisj : Disjoint ((G.distGraph 3).neighborFinset v₃ ∩ Y)
        ((G.distGraph 3).neighborFinset v₃ ∩ ({v₁, v₂} : Finset V)) :=
      Finset.disjoint_left.mpr fun y hy1 hy2 ↦ Finset.disjoint_left.mp hYV (mem_inter.mp hy1).2
        (by have h := (mem_inter.mp hy2).2; simp only [mem_insert, mem_singleton] at h ⊢; tauto)
    have hcard := Finset.card_le_card (Finset.union_subset
      (inter_subset_left : (G.distGraph 3).neighborFinset v₃ ∩ Y ⊆ _)
      (inter_subset_left : (G.distGraph 3).neighborFinset v₃ ∩ ({v₁, v₂} : Finset V) ⊆ _))
    rw [Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree] at hcard
    have hrem : remEdges (G.distGraph 3) v₁ v₂ v₃ =
        #((G.distGraph 3).neighborFinset v₃ ∩ ({v₁, v₂} : Finset V)) := by
      have hs : (G.distGraph 3).neighborFinset v₃ ∩ ({v₁, v₂} : Finset V) =
          ({v₁, v₂} : Finset V).filter ((G.distGraph 3).Adj v₃) := by
        ext z; simp [SimpleGraph.mem_neighborFinset, and_comm]
      rw [hs, Finset.card_filter, Finset.sum_pair h12, remEdges_def]
      simp only [(G.distGraph 3).adj_comm v₃ v₁, (G.distGraph 3).adj_comm v₃ v₂]
      split_ifs <;> omega
    omega
  have hdegY : (G.distGraph 3).degree v = #Y :=
    (SimpleGraph.card_neighborFinset_eq_degree (G.distGraph 3) v).symm
  have hsumX : ∑ x ∈ X, (G.distGraph 3).degree x ≤ #X * #Y :=
    (Finset.sum_le_sum fun x _ ↦ hdegY ▸ hmax x).trans (by simp)
  have hv3le : (G.distGraph 3).degree v₃ ≤ #Y := hdegY ▸ hmax v₃
  change #X + #Y + 3 = Fintype.card V at hpart
  change #(G.distGraph 3).edgeFinset =
    (∑ x ∈ X, (G.distGraph 3).degree x) + #((G.distGraph 3).neighborFinset v₁ ∩ Y) +
      #((G.distGraph 3).neighborFinset v₂ ∩ Y) + #((G.distGraph 3).neighborFinset v₃ ∩ Y) +
      remEdges (G.distGraph 3) v₁ v₂ v₃ at hedge
  have hmul : #(G.distGraph 3).edgeFinset ≤ #Y * (Fintype.card V - 2 - #Y) := by
    have : #X * #Y + #Y = #Y * (Fintype.card V - 2 - #Y) := by
      rw [show Fintype.card V - 2 - #Y = #X + 1 by omega]; ring
    omega
  have hsq := four_mul_mul_sub_le_sq_even #Y (Fintype.card V - 2)
  omega

/-! ## Section 3: Case 2.1, Subcase `ℓ = 2` -/

private theorem even_case21_ell_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ : V} {k : ℕ}
    (hcf : (G.distGraph 3).CliqueFree 3) (hk : 9 ≤ k) (hcardV : Fintype.card V = k + k)
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset)
    (hmax : ∀ w, (G.distGraph 3).degree w ≤ (G.distGraph 3).degree v)
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXV : Disjoint ((G.distGraph 3).neighborFinset u) {v₁, v₂, v₃})
    (hYV : Disjoint ((G.distGraph 3).neighborFinset v) {v₁, v₂, v₃})
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₁, v₂, v₃} = Finset.univ)
    (hX2pos : 1 ≤ #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset u))
    (hX3 : #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) = 0)
    (h12n : ¬ (G.distGraph 3).Adj v₁ v₂)
    (hY2pos : 1 ≤ #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset v))
    (hY1 : #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset v) = 0)
    (hell : remEdges (G.distGraph 3) v₁ v₂ v₃ = 2) : False := by
  obtain ⟨hvX, hXY, hXind, hYind, hpart, hYdeg, _, hΔlo, hv_not⟩ :=
    even_partition_facts G hcf hk hcardV he hmax huY h12 h13 h23 hXV hYV hcov
  set X := (G.distGraph 3).neighborFinset u
  set Y := (G.distGraph 3).neighborFinset v
  set X₁ := (G.distGraph 3).neighborFinset v₁ ∩ X
  set X₂ := (G.distGraph 3).neighborFinset v₂ ∩ X
  set Y₁ := (G.distGraph 3).neighborFinset v₁ ∩ Y
  set Y₂ := (G.distGraph 3).neighborFinset v₂ ∩ Y
  have h13a : (G.distGraph 3).Adj v₁ v₃ := by
    rw [remEdges_def] at hell; by_contra h; split_ifs at hell <;> omega
  have h23a : (G.distGraph 3).Adj v₂ v₃ := by
    rw [remEdges_def] at hell; by_contra h; split_ifs at hell; omega
  have hY1e : Y₁ = ∅ := Finset.card_eq_zero.mp hY1
  have hmask_of_Y2 : ∀ y ∈ Y₂, nbhdMask (G.distGraph 3) v₁ v₂ v₃ y = {1} := fun y hy ↦ by
    have hyY : y ∈ Y := (mem_inter.mp hy).2
    have hy2a : (G.distGraph 3).Adj y v₂ :=
      (((G.distGraph 3).mem_neighborFinset v₂ y).mp (mem_inter.mp hy).1).symm
    have hy1na : ¬ (G.distGraph 3).Adj y v₁ := fun h1 ↦ Finset.notMem_empty y
      (hY1e ▸ mem_inter.mpr ⟨((G.distGraph 3).mem_neighborFinset v₁ y).mpr h1.symm, hyY⟩)
    have hy3na : ¬ (G.distGraph 3).Adj y v₃ := fun h3 ↦
      not_adj_of_cliqueFree_three hcf hy2a h3 h23a
    exact nbhdMask_eq_of_iff (iff_of_false hy1na (by decide))
      (iff_of_true hy2a (by decide)) (iff_of_false hy3na (by decide))
  have hy2_exact : 1 ≤ countExact (G.distGraph 3) Y v₁ v₂ v₃ {1} := by
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < #Y₂)
    exact Finset.card_pos.mpr ⟨y₀, Finset.mem_filter.mpr ⟨(mem_inter.mp hy₀).2, hmask_of_Y2 y₀ hy₀⟩⟩
  have hbound := claim_Y_keep_one (G.distGraph 3) hcf h12 h13 h23 hXY hXV hYV hcov hXind hYind
    hYdeg hX3 hy2_exact
  change #(G.distGraph 3).edgeFinset ≤ #Y * #X + #X₁ + 1 + remEdges (G.distGraph 3) v₁ v₂ v₃
    at hbound
  have hX1_sub : X₁ ⊆ X.erase v := fun x hx ↦ Finset.mem_erase.mpr
    ⟨fun heq ↦ hv_not v₁ (by simp)
      (((G.distGraph 3).mem_neighborFinset v₁ x).mp (mem_inter.mp hx).1 |> (heq ▸ ·)),
      (mem_inter.mp hx).2⟩
  have hX1_le : #X₁ + 1 ≤ #X := by
    have := Finset.card_le_card hX1_sub
    have := Finset.card_pos.mpr ⟨v, hvX⟩
    rw [Finset.card_erase_of_mem hvX] at *; omega
  have he' : (k - 1) ^ 2 + 1 ≤ #(G.distGraph 3).edgeFinset := by
    rw [hcardV, even_sq_div_four (by omega)] at he; exact he
  obtain ⟨hYeq, hXeq, hX1eq, _⟩ := even_quad_forces_eq (by omega) hΔlo (by omega) hX1_le
    (le_refl 3) (by omega : (k - 1) ^ 2 + 1 ≤ #Y * #X + #X₁ + 3)
  have hX1_eq : X₁ = X.erase v :=
    Finset.eq_of_subset_of_card_le hX1_sub (by rw [Finset.card_erase_of_mem hvX]; omega)
  have hmem_X1 : ∀ z ∈ X, z ≠ v → G.edist v₁ z = 3 := fun z hzX hzv ↦
    edist_eq_three_of_mem_nbhd3 (mem_inter.mp (hX1_eq ▸ Finset.mem_erase.mpr ⟨hzv, hzX⟩)).1
  obtain ⟨p, q, hvp, hpq, hqu, _, _, _, _, hpqne, hpV, hqV⟩ := shortest_vu_path_in_V huY hcov
  have hp_not_v3 : p ≠ v₃ := fun hp3 ↦ by
    subst hp3; rcases hqV with rfl | rfl | rfl
    · exact not_adj_distGraph_three_of_adj hpq.symm h13a
    · exact not_adj_distGraph_three_of_adj hpq.symm h23a
    · exact hpqne rfl
  have hq_not_v3 : q ≠ v₃ := fun hq3 ↦ by
    subst hq3; rcases hpV with rfl | rfl | rfl
    · exact not_adj_distGraph_three_of_adj hpq h13a
    · exact not_adj_distGraph_three_of_adj hpq h23a
    · exact hpqne rfl
  have hpq_cases : (p = v₁ ∧ q = v₂) ∨ (p = v₂ ∧ q = v₁) := by
    rcases hpV with rfl | rfl | rfl <;> rcases hqV with rfl | rfl | rfl
    · exact absurd rfl hpqne
    · exact Or.inl ⟨rfl, rfl⟩
    · exact absurd rfl hq_not_v3
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hpqne
    · exact absurd rfl hq_not_v3
    · exact absurd rfl hp_not_v3
    · exact absurd rfl hp_not_v3
    · exact absurd rfl hpqne
  rcases hpq_cases with ⟨hp1, hq2⟩ | ⟨hp2, hq1⟩
  · -- Subcase A1: `v - v₁ - v₂ - u`
    rw [hp1] at hvp hpq; rw [hq2] at hpq hqu
    obtain ⟨a₁, a₂, hv3a1, ha1a2, ha2v1, _, hv3a2, ha1v1, _⟩ :=
      exists_path_of_edist_eq_three (edist_eq_three_of_adj3 h13a.symm)
    have ha2_eq_v : a₂ = v := by
      rcases mem_part_cases hcov a₂ with ha2X | ha2Y | rfl | rfl | rfl
      · by_contra hne
        have h3 := hmem_X1 a₂ ha2X hne
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr ha2v1.symm] at h3; exact absurd h3 (by decide)
      · exact absurd ha2Y (not_mem_nbhd3_of_common_adj hvp ha2v1.symm)
      · exact absurd rfl ha2v1.ne
      · have h3 := edist_eq_three_of_adj3 h23a.symm; rw [hv3a2] at h3; exact absurd h3 (by decide)
      · exact absurd rfl (ne_of_edist_eq_two hv3a2)
    subst a₂
    rcases mem_part_cases hcov a₁ with ha1X | ha1Y | rfl | rfl | rfl
    · by_cases hne : a₁ = v
      · exact ha1a2.ne hne
      · have h3 := hmem_X1 a₁ ha1X hne; rw [SimpleGraph.edist_comm, ha1v1] at h3
        exact absurd h3 (by decide)
    · exact absurd ha1Y (not_mem_nbhd3_of_adj ha1a2.symm)
    · exact ne_of_edist_eq_two ha1v1 rfl
    · exact not_adj_distGraph_three_of_adj hv3a1 h23a.symm
    · exact hv3a1.ne rfl
  · -- Subcase A2: `v - v₂ - v₁ - u`
    rw [hp2] at hvp hpq; rw [hq1] at hpq hqu
    have hNv2 : ∀ z, G.Adj v₂ z → z = v ∨ z = v₁ := fun z hz ↦ by
      rcases mem_part_cases hcov z with hzX | hzY | rfl | rfl | rfl
      · by_cases hzv : z = v
        · exact Or.inl hzv
        · have h3 := hmem_X1 z hzX hzv
          have hle := edist_le_two_of_adj_adj hpq.symm hz
          rw [h3] at hle; exact absurd hle (by decide)
      · exact absurd hzY (not_mem_nbhd3_of_common_adj hvp hz)
      · exact Or.inr rfl
      · exact absurd rfl hz.ne
      · exact absurd h23a (not_adj_distGraph_three_of_adj hz)
    obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (by omega : 0 < #X₂)
    have hw₁X : w₁ ∈ X := (mem_inter.mp hw₁).2
    have hw₁2a : (G.distGraph 3).Adj v₂ w₁ :=
      ((G.distGraph 3).mem_neighborFinset v₂ w₁).mp (mem_inter.mp hw₁).1
    have hw₁v : w₁ ≠ v := fun heq ↦ hv_not v₂ (by simp) (heq ▸ hw₁2a)
    have hw₁1 : G.edist v₁ w₁ = 3 := hmem_X1 w₁ hw₁X hw₁v
    obtain ⟨r, a₁, hv2r, hra1, ha1w1, _, hv2a1, hrw1, _⟩ :=
      exists_path_of_edist_eq_three (edist_eq_three_of_adj3 hw₁2a)
    have hr_eq_v : r = v := by
      rcases hNv2 r hv2r with rfl | rfl
      · rfl
      · rw [hw₁1] at hrw1; exact absurd hrw1 (by decide)
    subst r
    have ha1X : a₁ ∈ X := by
      rcases mem_part_cases hcov a₁ with ha1X | ha1Y | rfl | rfl | rfl
      · exact ha1X
      · exact absurd ha1Y (not_mem_nbhd3_of_adj hra1)
      · rw [SimpleGraph.edist_eq_one_iff_adj.mpr ha1w1] at hw₁1; exact absurd hw₁1 (by decide)
      · exact absurd rfl (ne_of_edist_eq_two hv2a1)
      · have h3 := edist_eq_three_of_adj3 h23a; rw [hv2a1] at h3; exact absurd h3 (by decide)
    have ha1_not_X2 : a₁ ∉ X₂ := fun h ↦
      not_mem_nbhd3_of_edist_le_two hv2a1.le (mem_inter.mp h).1
    obtain ⟨y₁, y₂, hv1y1, hy1y2, hy2w1, _, hv1y2, hy1w1, _⟩ :=
      exists_path_of_edist_eq_three hw₁1
    have hy1Y : y₁ ∈ Y := by
      rcases mem_part_cases hcov y₁ with hy1X | hy1Y | rfl | rfl | rfl
      · exact absurd hy1X (not_mem_nbhd3_of_common_adj hqu.symm hv1y1)
      · exact hy1Y
      · exact absurd rfl hv1y1.ne
      · have h3 := edist_eq_three_of_adj3 hw₁2a; rw [hy1w1] at h3; exact absurd h3 (by decide)
      · exact absurd h13a (not_adj_distGraph_three_of_adj hv1y1)
    have hy2Y : y₂ ∈ Y := by
      rcases mem_part_cases hcov y₂ with hy2X | hy2Y | rfl | rfl | rfl
      · by_cases hy2v : y₂ = v
        · subst hy2v; exact absurd hy1Y (not_mem_nbhd3_of_adj hy1y2.symm)
        · have h3 := hmem_X1 y₂ hy2X hy2v; rw [hv1y2] at h3; exact absurd h3 (by decide)
      · exact hy2Y
      · exact absurd rfl (ne_of_edist_eq_two hv1y2)
      · exact absurd hw₁2a (not_adj_distGraph_three_of_adj hy2w1)
      · have h3 := edist_eq_three_of_adj3 h13a; rw [hv1y2] at h3; exact absurd h3 (by decide)
    have hv2y2_3 : G.edist v₂ y₂ = 3 :=
      edist_eq_three_of_walk3_of_no_short hpq hv1y1 hy1y2
        (fun heq ↦ Finset.disjoint_left.mp hYV (heq ▸ hy2Y) (by simp))
        (fun hadj ↦ by
          rcases hNv2 y₂ hadj with rfl | rfl
          · exact Finset.disjoint_left.mp hXY hvX hy2Y
          · exact Finset.disjoint_left.mp hYV hy2Y (by simp))
        (fun z hv2z hzy2 ↦ by
          rcases hNv2 z hv2z with rfl | rfl
          · exact not_mem_nbhd3_of_adj hzy2 hy2Y
          · rw [SimpleGraph.edist_eq_one_iff_adj.mpr hzy2] at hv1y2; exact absurd hv1y2 (by decide))
    have hy2_Y2 : y₂ ∈ Y₂ := mem_inter.mpr ⟨((G.distGraph 3).mem_neighborFinset v₂ y₂).mpr
      (SimpleGraph.distGraph_adj.mpr ⟨ne_of_edist_eq_three hv2y2_3, hv2y2_3⟩), hy2Y⟩
    have hy2_mask : nbhdMask (G.distGraph 3) v₁ v₂ v₃ y₂ = {1} := hmask_of_Y2 y₂ hy2_Y2
    have hy2_na1 : ¬ (G.distGraph 3).Adj y₂ a₁ :=
      not_adj_distGraph_three_of_common_adj hy2w1 ha1w1.symm
    have hy2_deg : (G.distGraph 3).degree y₂ + #X₂ + 1 ≤ #X + 1 := by
      have hdisj : Disjoint ((G.distGraph 3).neighborFinset y₂ ∩ X) (insert a₁ X₂) :=
        Finset.disjoint_right.mpr fun z hz hmem ↦ by
          have hy2z := ((G.distGraph 3).mem_neighborFinset y₂ z).mp (mem_inter.mp hmem).1
          rcases mem_insert.mp hz with rfl | hz2
          · exact hy2_na1 hy2z
          · exact not_adj_of_cliqueFree_three hcf
              (((G.distGraph 3).mem_neighborFinset v₂ y₂).mp (mem_inter.mp hy2_Y2).1).symm hy2z
              (((G.distGraph 3).mem_neighborFinset v₂ z).mp (mem_inter.mp hz2).1)
      have hc := Finset.card_le_card (Finset.union_subset
        (inter_subset_right : (G.distGraph 3).neighborFinset y₂ ∩ X ⊆ X)
        (Finset.insert_subset ha1X (inter_subset_right : X₂ ⊆ X)))
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem ha1_not_X2] at hc
      have hsub_y2 : (G.distGraph 3).neighborFinset y₂ ⊆
          insert v₂ ((G.distGraph 3).neighborFinset y₂ ∩ X) := fun z hz ↦ by
        have hy2z := ((G.distGraph 3).mem_neighborFinset y₂ z).mp hz
        rcases mem_part_cases hcov z with hzX | hzY | hz1 | hz2 | hz3
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hz, hzX⟩)
        · exact absurd hy2z (hYind y₂ hy2Y z hzY)
        · exact absurd (mem_nbhdMask.mpr (hz1 ▸ hy2z) :
            (0 : Fin 3) ∈ nbhdMask (G.distGraph 3) v₁ v₂ v₃ y₂) (by rw [hy2_mask]; decide)
        · rw [hz2]; exact mem_insert_self v₂ _
        · exact absurd (mem_nbhdMask.mpr (hz3 ▸ hy2z) :
            (2 : Fin 3) ∈ nbhdMask (G.distGraph 3) v₁ v₂ v₃ y₂) (by rw [hy2_mask]; decide)
      have hdeg_le := Finset.card_le_card hsub_y2
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hdeg_le
      have hins := Finset.card_insert_le v₂ ((G.distGraph 3).neighborFinset y₂ ∩ X)
      omega
    have hdef : ((G.distGraph 3).degree y₂ : ℤ) + 1 ≤ (#X : ℤ) +
        claimBound ((G.distGraph 3).neighborFinset v₁ ∩ X) ((G.distGraph 3).neighborFinset v₂ ∩ X)
          ((G.distGraph 3).neighborFinset v₃ ∩ X) (nbhdMask (G.distGraph 3) v₁ v₂ v₃ y₂) := by
      rw [hy2_mask, claimBound_def, Finset.singleton_biUnion, tripleVert_one, Finset.card_singleton,
        Nat.cast_one, min_eq_left (by omega : -((#X₂ : ℤ)) + 1 ≤ 0)]
      omega
    have hbd := claim_Y_keep_one_def (G.distGraph 3) hcf h12 h13 h23 hXY hXV hYV hcov hXind hYind
      hYdeg hX3 hy2_exact hy2Y 1 hdef
    change #(G.distGraph 3).edgeFinset + 1 ≤ #Y * #X + #X₁ + 1 + remEdges (G.distGraph 3) v₁ v₂ v₃
      at hbd
    rw [hYeq, hXeq, hX1eq, hell] at hbd
    have : (k - 1) * (k - 2) + (k - 3) + 3 = (k - 1) ^ 2 + 1 := by
      zify [show 3 ≤ k by omega, show 2 ≤ k by omega, show 1 ≤ k by omega]; ring
    omega

/-! ## Section 4: Case 2.1, Subcase `ℓ ≤ 1` -/

private theorem even_case21_ell_one_path_i {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ : V}
    (h13a : (G.distGraph 3).Adj v₁ v₃)
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₁, v₂, v₃} = Finset.univ)
    (hmem_X1 : ∀ z ∈ (G.distGraph 3).neighborFinset u, z ≠ v → G.edist v₁ z = 3)
    (hY2pos : 1 ≤ #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset v))
    (hvv1 : G.Adj v v₁) (hv1v2 : G.Adj v₁ v₂) (hvv2_2 : G.edist v v₂ = 2) : False := by
  have hNv : ∀ z, G.Adj v z → z = v₁ := fun z hz ↦ by
    rcases mem_part_cases hcov z with hzX | hzY | rfl | rfl | rfl
    · by_cases hzv : z = v
      · exact absurd hzv hz.ne.symm
      · have h3 := hmem_X1 z hzX hzv
        have hle := edist_le_two_of_adj_adj hvv1.symm hz
        rw [h3] at hle; exact absurd hle (by decide)
    · exact absurd hzY (not_mem_nbhd3_of_adj hz)
    · rfl
    · rw [SimpleGraph.edist_eq_one_iff_adj.mpr hz] at hvv2_2; exact absurd hvv2_2 (by decide)
    · exact absurd h13a (not_adj_distGraph_three_of_common_adj hvv1.symm hz)
  have hNv1 : ∀ z, G.Adj v₁ z → z = v ∨ z = v₂ := fun z hz ↦ by
    rcases mem_part_cases hcov z with hzX | hzY | rfl | rfl | rfl
    · by_cases hzv : z = v
      · exact Or.inl hzv
      · have h3 := hmem_X1 z hzX hzv
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr hz] at h3; exact absurd h3 (by decide)
    · exact absurd hzY (not_mem_nbhd3_of_common_adj hvv1 hz)
    · exact absurd rfl hz.ne
    · exact Or.inr rfl
    · exact absurd h13a (not_adj_distGraph_three_of_adj hz)
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega :
    0 < #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset v))
  obtain ⟨a, b, hva, hab, hby, _, hvb2, _, _⟩ :=
    exists_path_of_edist_eq_three (edist_eq_three_of_mem_nbhd3 (mem_inter.mp hy).2)
  have ha : a = v₁ := hNv a hva; subst ha
  rcases hNv1 b hab with rfl | rfl
  · exact ne_of_edist_eq_two hvb2 rfl
  · exact not_mem_nbhd3_of_adj hby (mem_inter.mp hy).1

private theorem even_case21_ell_one_path_ii {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ : V} {k : ℕ}
    (h13a : (G.distGraph 3).Adj v₁ v₃)
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₁, v₂, v₃} = Finset.univ)
    (hXV : Disjoint ((G.distGraph 3).neighborFinset u) {v₁, v₂, v₃})
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (hYeq : #((G.distGraph 3).neighborFinset v) = k - 1)
    (hY3lo : k - 3 ≤ #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset v))
    (hmem_X1 : ∀ z ∈ (G.distGraph 3).neighborFinset u, z ≠ v → G.edist v₁ z = 3)
    (hY2pos : 1 ≤ #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset v))
    (hvv2 : G.Adj v v₂) (hv2v3 : G.Adj v₂ v₃) (hv3u : G.Adj v₃ u)
    (hvv3_2 : G.edist v v₃ = 2) : False := by
  set Y := (G.distGraph 3).neighborFinset v
  set Y₃ := (G.distGraph 3).neighborFinset v₃ ∩ Y
  obtain ⟨a₁, a₂, hv1a1, ha1a2, ha2v3, _, hv1a2, ha1v3, _⟩ :=
    exists_path_of_edist_eq_three (edist_eq_three_of_adj3 h13a)
  have ha2_cases : a₂ ∈ Y ∨ a₂ = v₂ := by
    rcases mem_part_cases hcov a₂ with ha2X | ha2Y | rfl | rfl | rfl
    · exact absurd ha2X (not_mem_nbhd3_of_common_adj hv3u.symm ha2v3.symm)
    · exact Or.inl ha2Y
    · exact absurd rfl (ne_of_edist_eq_two hv1a2)
    · exact Or.inr rfl
    · exact absurd rfl ha2v3.ne
  rcases ha2_cases with ha2Y | ha2_eq_v2
  · -- Branch 2: `a₂ ∈ Y`
    have ha1Y : a₁ ∈ Y := by
      rcases mem_part_cases hcov a₁ with ha1X | ha1Y | rfl | rfl | rfl
      · by_cases ha1v : a₁ = v
        · subst ha1v; exact absurd ha2Y (not_mem_nbhd3_of_adj ha1a2)
        · have h3 := hmem_X1 a₁ ha1X ha1v
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr hv1a1] at h3; exact absurd h3 (by decide)
      · exact ha1Y
      · exact absurd rfl hv1a1.ne
      · exact absurd h13a (not_adj_distGraph_three_of_common_adj hv1a1 hv2v3)
      · exact absurd rfl (ne_of_edist_eq_two ha1v3)
    have ha1_not_Y3 : a₁ ∉ Y₃ := fun h ↦
      not_mem_nbhd3_of_edist_le_two (by rw [SimpleGraph.edist_comm, ha1v3]) (mem_inter.mp h).1
    have ha2_not_Y3 : a₂ ∉ Y₃ := fun h ↦
      not_mem_nbhd3_of_adj ha2v3.symm (mem_inter.mp h).1
    have hu_not_Y3 : u ∉ Y₃ := fun h ↦
      Finset.disjoint_left.mp hXV (((G.distGraph 3).mem_neighborFinset u v₃).mpr
        (((G.distGraph 3).mem_neighborFinset v₃ u).mp (mem_inter.mp h).1).symm) (by simp)
    have ha1_ne_u : a₁ ≠ u := fun heq ↦
      not_adj_distGraph_three_of_common_adj (heq ▸ hv1a1) hv3u.symm h13a
    have ha2_eq_u : a₂ = u := by
      by_contra hne
      have hsub : ({a₁, a₂, u} : Finset V) ⊆ Y \ Y₃ := fun z hz ↦ by
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨ha1Y, ha1_not_Y3⟩
        · exact Finset.mem_sdiff.mpr ⟨ha2Y, ha2_not_Y3⟩
        · exact Finset.mem_sdiff.mpr ⟨huY, hu_not_Y3⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [ha1a2.ne, ha1_ne_u]), Finset.card_pair hne,
        Finset.card_sdiff_of_subset (inter_subset_right : Y₃ ⊆ Y)] at hc
      change 3 ≤ #Y - #Y₃ at hc; change k - 3 ≤ #Y₃ at hY3lo; omega
    obtain ⟨p, q, hvp, hpq, hqa1, _, hvq2, _, _⟩ :=
      exists_path_of_edist_eq_three (edist_eq_three_of_mem_nbhd3 ha1Y)
    have hq_eq_v1 : q = v₁ := by
      rcases mem_part_cases hcov q with hqX | hqY | rfl | rfl | rfl
      · by_cases hqv : q = v
        · exact absurd hqv (ne_of_edist_eq_two hvq2).symm
        · have h3 := hmem_X1 q hqX hqv
          have hle := edist_le_two_of_adj_adj hv1a1 hqa1.symm
          rw [h3] at hle; exact absurd hle (by decide)
      · exact absurd hqY (not_mem_nbhd3_of_edist_le_two hvq2.le)
      · rfl
      · rw [SimpleGraph.edist_eq_one_iff_adj.mpr hvv2] at hvq2; exact absurd hvq2 (by decide)
      · exact absurd h13a (not_adj_distGraph_three_of_common_adj hv1a1 hqa1.symm)
    subst q
    rcases mem_part_cases hcov p with hpX | hpY | rfl | rfl | rfl
    · by_cases hpv : p = v
      · exact absurd hpv hvp.ne.symm
      · have h3 := hmem_X1 p hpX hpv
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr hpq.symm] at h3; exact absurd h3 (by decide)
    · exact absurd hpY (not_mem_nbhd3_of_adj hvp)
    · exact hpq.ne rfl
    · exact absurd h13a (not_adj_distGraph_three_of_common_adj hpq.symm hv2v3)
    · exact absurd h13a (not_adj_distGraph_three_of_adj hpq.symm)
  · -- Branch 1: `a₂ = v₂`
    subst a₂
    have ha1_eq_v : a₁ = v := by
      rcases mem_part_cases hcov a₁ with ha1X | ha1Y | rfl | rfl | rfl
      · by_contra hne
        have h3 := hmem_X1 a₁ ha1X hne
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr hv1a1] at h3; exact absurd h3 (by decide)
      · exact absurd ha1Y (not_mem_nbhd3_of_common_adj hvv2 ha1a2.symm)
      · exact absurd rfl hv1a1.ne
      · exact absurd rfl ha1a2.ne
      · exact absurd rfl (ne_of_edist_eq_two ha1v3)
    subst a₁
    have hNv1 : ∀ z, G.Adj v₁ z → z = v := fun z hz ↦ by
      rcases mem_part_cases hcov z with hzX | hzY | rfl | rfl | rfl
      · by_contra hne
        have h3 := hmem_X1 z hzX hne
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr hz] at h3; exact absurd h3 (by decide)
      · exact absurd hzY (not_mem_nbhd3_of_common_adj hv1a1.symm hz)
      · exact absurd rfl hz.ne
      · exact absurd h13a (not_adj_distGraph_three_of_common_adj hz hv2v3)
      · exact absurd h13a (not_adj_distGraph_three_of_adj hz)
    have hNv : ∀ z, G.Adj v z → z = v₁ ∨ z = v₂ := fun z hz ↦ by
      rcases mem_part_cases hcov z with hzX | hzY | rfl | rfl | rfl
      · by_cases hzv : z = v
        · exact absurd hzv hz.ne.symm
        · have h3 := hmem_X1 z hzX hzv
          have hle := edist_le_two_of_adj_adj hv1a1 hz
          rw [h3] at hle; exact absurd hle (by decide)
      · exact absurd hzY (not_mem_nbhd3_of_adj hz)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rw [SimpleGraph.edist_eq_one_iff_adj.mpr hz] at hvv3_2; exact absurd hvv3_2 (by decide)
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < #((G.distGraph 3).neighborFinset v₂ ∩ Y))
    obtain ⟨p, q, hvp, hpq, hqy, _, hvq2, _, _⟩ :=
      exists_path_of_edist_eq_three (edist_eq_three_of_mem_nbhd3 (mem_inter.mp hy).2)
    rcases hNv p hvp with rfl | rfl
    · have hq : q = v := hNv1 q hpq; exact ne_of_edist_eq_two hvq2 hq.symm
    · exact not_mem_nbhd3_of_common_adj hpq hqy (mem_inter.mp hy).1

private theorem even_case21_ell_one_path_iii {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ : V} {k : ℕ}
    (hcf : (G.distGraph 3).CliqueFree 3) (hk : 9 ≤ k)
    (he' : (k - 1) ^ 2 + 1 ≤ #(G.distGraph 3).edgeFinset)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint ((G.distGraph 3).neighborFinset u) ((G.distGraph 3).neighborFinset v))
    (hXV : Disjoint ((G.distGraph 3).neighborFinset u) {v₁, v₂, v₃})
    (hYV : Disjoint ((G.distGraph 3).neighborFinset v) {v₁, v₂, v₃})
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ (G.distGraph 3).neighborFinset u, ∀ x₂ ∈ (G.distGraph 3).neighborFinset u,
      ¬ (G.distGraph 3).Adj x₁ x₂)
    (hYind : ∀ y₁ ∈ (G.distGraph 3).neighborFinset v, ∀ y₂ ∈ (G.distGraph 3).neighborFinset v,
      ¬ (G.distGraph 3).Adj y₁ y₂)
    (hXdeg : ∀ x ∈ (G.distGraph 3).neighborFinset u,
      (G.distGraph 3).degree x ≤ #((G.distGraph 3).neighborFinset v))
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (hYeq : #((G.distGraph 3).neighborFinset v) = k - 1)
    (hXeq : #((G.distGraph 3).neighborFinset u) = k - 2)
    (hX2pos : 1 ≤ #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset u))
    (hX3 : #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) = 0)
    (hY1 : #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset v) = 0)
    (hY2sub3 : (G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset v ⊆
      (G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset v)
    (h13a : (G.distGraph 3).Adj v₁ v₃) (hell : remEdges (G.distGraph 3) v₁ v₂ v₃ = 1)
    (hmem_X1 : ∀ z ∈ (G.distGraph 3).neighborFinset u, z ≠ v → G.edist v₁ z = 3)
    (hx12 : 1 ≤ countExact (G.distGraph 3) ((G.distGraph 3).neighborFinset u) v₁ v₂ v₃ {0, 1})
    (hvv2 : G.Adj v v₂) (hv2v1 : G.Adj v₂ v₁) (hv1u : G.Adj v₁ u) : False := by
  set X := (G.distGraph 3).neighborFinset u
  set Y := (G.distGraph 3).neighborFinset v
  set X₂ := (G.distGraph 3).neighborFinset v₂ ∩ X
  set X₃ := (G.distGraph 3).neighborFinset v₃ ∩ X
  set Y₁ := (G.distGraph 3).neighborFinset v₁ ∩ Y
  set Y₃ := (G.distGraph 3).neighborFinset v₃ ∩ Y
  have hvu : (G.distGraph 3).Adj v u := ((G.distGraph 3).mem_neighborFinset v u).mp huY
  have hvX : v ∈ X := ((G.distGraph 3).mem_neighborFinset u v).mpr hvu.symm
  have hX3e : X₃ = ∅ := Finset.card_eq_zero.mp hX3
  have hY1e : Y₁ = ∅ := Finset.card_eq_zero.mp hY1
  have hNv2 : ∀ z, G.Adj v₂ z → z = v ∨ z = v₁ := fun z hz ↦ by
    rcases mem_part_cases hcov z with hzX | hzY | rfl | rfl | rfl
    · by_cases hzv : z = v
      · exact Or.inl hzv
      · have h3 := hmem_X1 z hzX hzv
        have hle := edist_le_two_of_adj_adj hv2v1.symm hz
        rw [h3] at hle; exact absurd hle (by decide)
    · exact absurd hzY (not_mem_nbhd3_of_common_adj hvv2 hz)
    · exact Or.inr rfl
    · exact absurd rfl hz.ne
    · exact absurd h13a (not_adj_distGraph_three_of_common_adj hv2v1.symm hz)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #X₂)
  have hxX : x ∈ X := (mem_inter.mp hx).2
  have hx2a : (G.distGraph 3).Adj v₂ x :=
    ((G.distGraph 3).mem_neighborFinset v₂ x).mp (mem_inter.mp hx).1
  have hxv : x ≠ v := fun heq ↦ Finset.disjoint_left.mp hYV
    (((G.distGraph 3).mem_neighborFinset v v₂).mpr (heq ▸ hx2a).symm) (by simp)
  have hx1 : G.edist v₁ x = 3 := hmem_X1 x hxX hxv
  obtain ⟨a₁, a₂, hv2a1, ha1a2, ha2x, _, hv2a2, ha1x, _⟩ :=
    exists_path_of_edist_eq_three (edist_eq_three_of_adj3 hx2a)
  have ha1_eq_v : a₁ = v := by
    rcases hNv2 a₁ hv2a1 with rfl | rfl
    · rfl
    · rw [hx1] at ha1x; exact absurd ha1x (by decide)
  subst a₁
  obtain ⟨b₁, b₂, hv1b1, hb1b2, hb2x, _, hv1b2, hb1x, _⟩ := exists_path_of_edist_eq_three hx1
  have hb1Y : b₁ ∈ Y := by
    rcases mem_part_cases hcov b₁ with hb1X | hb1Y | rfl | rfl | rfl
    · exact absurd hb1X (not_mem_nbhd3_of_common_adj hv1u.symm hv1b1)
    · exact hb1Y
    · exact absurd rfl hv1b1.ne
    · have h3 := edist_eq_three_of_adj3 hx2a; rw [hb1x] at h3; exact absurd h3 (by decide)
    · exact absurd h13a (not_adj_distGraph_three_of_adj hv1b1)
  have hb2Y : b₂ ∈ Y := by
    rcases mem_part_cases hcov b₂ with hb2X | hb2Y | rfl | rfl | rfl
    · by_cases hb2v : b₂ = v
      · subst b₂; exact absurd hb1Y (not_mem_nbhd3_of_adj hb1b2.symm)
      · have h3 := hmem_X1 b₂ hb2X hb2v; rw [hv1b2] at h3; exact absurd h3 (by decide)
    · exact hb2Y
    · exact absurd rfl (ne_of_edist_eq_two hv1b2)
    · exact absurd hx2a (not_adj_distGraph_three_of_adj hb2x)
    · have h3 := edist_eq_three_of_adj3 h13a; rw [hv1b2] at h3; exact absurd h3 (by decide)
  have hv2b2_3 : G.edist v₂ b₂ = 3 :=
    edist_eq_three_of_walk3_of_no_short hv2v1 hv1b1 hb1b2
      (fun heq ↦ Finset.disjoint_left.mp hYV (heq ▸ hb2Y) (by simp))
      (fun hadj ↦ by
        rcases hNv2 b₂ hadj with rfl | rfl
        · exact Finset.disjoint_left.mp hXY hvX hb2Y
        · exact Finset.disjoint_left.mp hYV hb2Y (by simp))
      (fun z hv2z hzb2 ↦ by
        rcases hNv2 z hv2z with rfl | rfl
        · exact not_mem_nbhd3_of_adj hzb2 hb2Y
        · rw [SimpleGraph.edist_eq_one_iff_adj.mpr hzb2] at hv1b2; exact absurd hv1b2 (by decide))
  have hb2_Y3 : b₂ ∈ Y₃ := hY2sub3 <| mem_inter.mpr
    ⟨((G.distGraph 3).mem_neighborFinset v₂ b₂).mpr
      (SimpleGraph.distGraph_adj.mpr ⟨ne_of_edist_eq_three hv2b2_3, hv2b2_3⟩), hb2Y⟩
  have ha2_nb2 : ¬ (G.distGraph 3).Adj a₂ b₂ :=
    not_adj_distGraph_three_of_common_adj ha2x hb2x.symm
  have ha2X : a₂ ∈ X := by
    rcases mem_part_cases hcov a₂ with ha2X | ha2Y | rfl | rfl | ha23
    · exact ha2X
    · exact absurd ha2Y (not_mem_nbhd3_of_adj ha1a2)
    · rw [SimpleGraph.edist_eq_one_iff_adj.mpr ha2x] at hx1; exact absurd hx1 (by decide)
    · exact absurd rfl (ne_of_edist_eq_two hv2a2)
    · exact absurd (((G.distGraph 3).mem_neighborFinset v₃ b₂).mp (mem_inter.mp hb2_Y3).1)
        (ha23 ▸ ha2_nb2)
  have ha2v : a₂ ≠ v := ha1a2.ne.symm
  have ha21a : (G.distGraph 3).Adj v₁ a₂ := SimpleGraph.distGraph_adj.mpr
    ⟨ne_of_edist_eq_three (hmem_X1 a₂ ha2X ha2v), hmem_X1 a₂ ha2X ha2v⟩
  obtain ⟨p, c₁, ha2p, hpc1, hc1u, _, ha2c1, hpu, _⟩ := exists_path_of_edist_eq_three
    (by rw [SimpleGraph.edist_comm]; exact edist_eq_three_of_mem_nbhd3 ha2X)
  have hp_eq_v3 : p = v₃ := by
    rcases mem_part_cases hcov p with hpX | hpY | rfl | rfl | rfl
    · exact absurd hpX (not_mem_nbhd3_of_edist_le_two (by rw [SimpleGraph.edist_comm, hpu]))
    · exact absurd hpY (not_mem_nbhd3_of_common_adj ha1a2 ha2p)
    · exact absurd ha21a (not_adj_distGraph_three_of_adj ha2p.symm)
    · rcases hNv2 a₂ ha2p.symm with h | h
      · exact absurd h ha2v
      · exact absurd h.symm ha21a.ne
    · rfl
  subst p
  have hc1Y : c₁ ∈ Y := by
    rcases mem_part_cases hcov c₁ with hc1X | hc1Y | rfl | rfl | rfl
    · exact absurd hc1X (not_mem_nbhd3_of_adj hc1u.symm)
    · exact hc1Y
    · exact absurd h13a (not_adj_distGraph_three_of_adj hpc1.symm)
    · exact absurd h13a (not_adj_distGraph_three_of_common_adj hv2v1.symm hpc1.symm)
    · exact absurd rfl hpc1.ne
  have hc1_not_Y3 : c₁ ∉ Y₃ := fun h ↦ not_mem_nbhd3_of_adj hpc1 (mem_inter.mp h).1
  have hu_not_Y3 : u ∉ Y₃ := fun h ↦
    Finset.disjoint_left.mp hXV (((G.distGraph 3).mem_neighborFinset u v₃).mpr
      (((G.distGraph 3).mem_neighborFinset v₃ u).mp (mem_inter.mp h).1).symm) (by simp)
  have hc1_ne_b2 : c₁ ≠ b₂ := fun heq ↦ hc1_not_Y3 (heq ▸ hb2_Y3)
  have ha2_n2 : ¬ (G.distGraph 3).Adj a₂ v₂ :=
    fun h ↦ not_adj_distGraph_three_of_edist_le_two hv2a2.le h.symm
  have ha2_n3 : ¬ (G.distGraph 3).Adj a₂ v₃ := fun h ↦ Finset.notMem_empty a₂
    (hX3e ▸ mem_inter.mpr ⟨((G.distGraph 3).mem_neighborFinset v₃ a₂).mpr h.symm, ha2X⟩)
  have ha2_mask : nbhdMask (G.distGraph 3) v₁ v₂ v₃ a₂ = {0} :=
    nbhdMask_eq_of_iff (iff_of_true ha21a.symm (by decide))
      (iff_of_false ha2_n2 (by decide)) (iff_of_false ha2_n3 (by decide))
  have ha2_deg : (G.distGraph 3).degree a₂ + 1 ≤ #Y := by
    have hsub : (G.distGraph 3).neighborFinset a₂ ⊆ insert v₁ ((Y.erase b₂).erase c₁) :=
      fun z hz ↦ by
        have ha2z := ((G.distGraph 3).mem_neighborFinset a₂ z).mp hz
        rcases mem_part_cases hcov z with hzX | hzY | hz1 | hz2 | hz3
        · exact absurd ha2z (hXind a₂ ha2X z hzX)
        · exact mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨fun heq ↦ not_adj_distGraph_three_of_edist_le_two ha2c1.le (heq ▸ ha2z),
              Finset.mem_erase.mpr ⟨fun heq ↦ ha2_nb2 (heq ▸ ha2z), hzY⟩⟩)
        · rw [hz1]; exact mem_insert_self v₁ _
        · exact absurd (hz2 ▸ ha2z) ha2_n2
        · exact absurd (hz3 ▸ ha2z) ha2_n3
    have hc := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
    have hins := Finset.card_insert_le v₁ ((Y.erase b₂).erase c₁)
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc1_ne_b2, hc1Y⟩),
      Finset.card_erase_of_mem hb2Y] at hins; omega
  have hdef : ((G.distGraph 3).degree a₂ : ℤ) + 1 ≤ (#Y : ℤ) +
      claimBound Y₁ ((G.distGraph 3).neighborFinset v₂ ∩ Y) Y₃
        (nbhdMask (G.distGraph 3) v₁ v₂ v₃ a₂) := by
    rw [ha2_mask, claimBound_def, Finset.singleton_biUnion, tripleVert_zero, Finset.card_singleton,
      hY1e, Finset.card_empty]
    simp only [Nat.cast_zero, neg_zero, Nat.cast_one, zero_add]
    rw [min_eq_right (by omega : (0 : ℤ) ≤ 1)]; omega
  have hbd := claim_X_keep_zeroone_def (G.distGraph 3) hcf h12 h13 h23 hXY hXV hYV hcov hXind hYind
    hXdeg hY1 hx12 ha2X 1 hdef
  change #(G.distGraph 3).edgeFinset + 1 ≤ #Y * #X + #Y₃ + 2 + remEdges (G.distGraph 3) v₁ v₂ v₃
    at hbd
  rw [hYeq, hXeq, hell] at hbd
  have hY3_le : #Y₃ ≤ k - 3 := by
    have hsub : Y₃ ⊆ (Y.erase u).erase c₁ := fun z hz ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ hc1_not_Y3 (heq ▸ hz),
        Finset.mem_erase.mpr ⟨fun heq ↦ hu_not_Y3 (heq ▸ hz), (mem_inter.mp hz).2⟩⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc1u.ne, hc1Y⟩),
      Finset.card_erase_of_mem huY] at hc; omega
  have : (k - 1) * (k - 2) + (k - 3) + 3 = (k - 1) ^ 2 + 1 := by
    zify [show 3 ≤ k by omega, show 2 ≤ k by omega, show 1 ≤ k by omega]; ring
  omega

private theorem even_case21_ell_one_path_iv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ : V} {k : ℕ}
    (hcf : (G.distGraph 3).CliqueFree 3) (hk : 9 ≤ k)
    (he' : (k - 1) ^ 2 + 1 ≤ #(G.distGraph 3).edgeFinset)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXY : Disjoint ((G.distGraph 3).neighborFinset u) ((G.distGraph 3).neighborFinset v))
    (hXV : Disjoint ((G.distGraph 3).neighborFinset u) {v₁, v₂, v₃})
    (hYV : Disjoint ((G.distGraph 3).neighborFinset v) {v₁, v₂, v₃})
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₁, v₂, v₃} = Finset.univ)
    (hXind : ∀ x₁ ∈ (G.distGraph 3).neighborFinset u, ∀ x₂ ∈ (G.distGraph 3).neighborFinset u,
      ¬ (G.distGraph 3).Adj x₁ x₂)
    (hYind : ∀ y₁ ∈ (G.distGraph 3).neighborFinset v, ∀ y₂ ∈ (G.distGraph 3).neighborFinset v,
      ¬ (G.distGraph 3).Adj y₁ y₂)
    (hYdeg : ∀ y ∈ (G.distGraph 3).neighborFinset v,
      (G.distGraph 3).degree y ≤ #((G.distGraph 3).neighborFinset u))
    (hYeq : #((G.distGraph 3).neighborFinset v) = k - 1)
    (hXeq : #((G.distGraph 3).neighborFinset u) = k - 2)
    (hX1eq : #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset u) = k - 3)
    (hX3 : #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) = 0)
    (hY1 : #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset v) = 0)
    (hY3lo : k - 3 ≤ #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset v))
    (hy23 : 1 ≤ countExact (G.distGraph 3) ((G.distGraph 3).neighborFinset v) v₁ v₂ v₃ {1, 2})
    (h13a : (G.distGraph 3).Adj v₁ v₃) (hell : remEdges (G.distGraph 3) v₁ v₂ v₃ = 1)
    (hmem_X1 : ∀ z ∈ (G.distGraph 3).neighborFinset u, z ≠ v → G.edist v₁ z = 3)
    (hvv3 : G.Adj v v₃) (hv3v2 : G.Adj v₃ v₂) (hv2u : G.Adj v₂ u)
    (hv3u_2 : G.edist v₃ u = 2) : False := by
  set X := (G.distGraph 3).neighborFinset u
  set Y := (G.distGraph 3).neighborFinset v
  set Y₁ := (G.distGraph 3).neighborFinset v₁ ∩ Y
  set Y₃ := (G.distGraph 3).neighborFinset v₃ ∩ Y
  have hY1e : Y₁ = ∅ := Finset.card_eq_zero.mp hY1
  have hno_common_v_v1 : ∀ z, G.Adj v z → ¬ G.Adj z v₁ := fun z hvz hzv1 ↦ by
    rcases mem_part_cases hcov z with hzX | hzY | rfl | rfl | rfl
    · by_cases hzv : z = v
      · exact hvz.ne hzv.symm
      · have h3 := hmem_X1 z hzX hzv
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr hzv1.symm] at h3; exact absurd h3 (by decide)
    · exact not_mem_nbhd3_of_adj hvz hzY
    · exact hzv1.ne rfl
    · exact not_adj_distGraph_three_of_common_adj hzv1.symm hv3v2.symm h13a
    · exact not_adj_distGraph_three_of_adj hzv1.symm h13a
  have hcontra_of_v2_adj : ∀ y ∈ Y, ∀ a ∈ X, G.Adj v₂ y → ¬ (G.distGraph 3).Adj y a → False :=
    fun y hyY a haX hv2y hnya ↦ by
      have hy1na : ¬ (G.distGraph 3).Adj y v₁ := fun h ↦ Finset.notMem_empty y
        (hY1e ▸ mem_inter.mpr ⟨((G.distGraph 3).mem_neighborFinset v₁ y).mpr h.symm, hyY⟩)
      have hy2na : ¬ (G.distGraph 3).Adj y v₂ := fun h ↦ not_adj_distGraph_three_of_adj hv2y h.symm
      have hy3na : ¬ (G.distGraph 3).Adj y v₃ :=
        fun h ↦ not_adj_distGraph_three_of_common_adj hv3v2 hv2y h.symm
      have hymask : nbhdMask (G.distGraph 3) v₁ v₂ v₃ y = ∅ :=
        nbhdMask_eq_of_iff (iff_of_false hy1na (by decide))
          (iff_of_false hy2na (by decide)) (iff_of_false hy3na (by decide))
      have hydeg : (G.distGraph 3).degree y + 1 ≤ #X := by
        have hsub : (G.distGraph 3).neighborFinset y ⊆ X.erase a := fun z hz ↦ by
          have hyz := ((G.distGraph 3).mem_neighborFinset y z).mp hz
          refine Finset.mem_erase.mpr ⟨fun heq ↦ hnya (heq ▸ hyz), ?_⟩
          rcases mem_part_cases hcov z with hzX | hzY | hz1 | hz2 | hz3
          · exact hzX
          · exact absurd hyz (hYind y hyY z hzY)
          · exact absurd (hz1 ▸ hyz) hy1na
          · exact absurd (hz2 ▸ hyz) hy2na
          · exact absurd (hz3 ▸ hyz) hy3na
        have hc := Finset.card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem haX] at hc; omega
      have hdef : ((G.distGraph 3).degree y : ℤ) + 1 ≤ (#X : ℤ) +
          claimBound ((G.distGraph 3).neighborFinset v₁ ∩ X) ((G.distGraph 3).neighborFinset v₂ ∩ X)
            ((G.distGraph 3).neighborFinset v₃ ∩ X) (nbhdMask (G.distGraph 3) v₁ v₂ v₃ y) := by
        rw [hymask, claimBound_empty, add_zero]; exact_mod_cast hydeg
      have hbd := claim_Y_keep_onetwo_def (G.distGraph 3) hcf h12 h13 h23 hXY hXV hYV hcov hXind
        hYind hYdeg hX3 hy23 hyY 1 hdef
      rw [hYeq, hXeq, hX1eq, hell] at hbd
      have : (k - 1) * (k - 2) + (k - 3) + 3 = (k - 1) ^ 2 + 1 := by
        zify [show 3 ≤ k by omega, show 2 ≤ k by omega, show 1 ≤ k by omega]; ring
      omega
  by_cases hall : ∀ a ∈ X, G.Adj v₃ a
  · obtain ⟨y', hy'⟩ := Finset.card_pos.mp (by omega : 0 < #Y₃)
    have hy'Y : y' ∈ Y := (mem_inter.mp hy').2
    have hy'3a : (G.distGraph 3).Adj v₃ y' :=
      ((G.distGraph 3).mem_neighborFinset v₃ y').mp (mem_inter.mp hy').1
    obtain ⟨a₁, a₂, hy'a1, ha1a2, ha2v, _, _, ha1v, _⟩ := exists_path_of_edist_eq_three
      (by rw [SimpleGraph.edist_comm]; exact edist_eq_three_of_mem_nbhd3 hy'Y)
    rcases mem_part_cases hcov a₁ with ha1X | ha1Y | rfl | rfl | rfl
    · exact not_adj_distGraph_three_of_common_adj (hall a₁ ha1X) hy'a1.symm hy'3a
    · exact not_mem_nbhd3_of_edist_le_two (by rw [SimpleGraph.edist_comm, ha1v]) ha1Y
    · exact hno_common_v_v1 a₂ ha2v.symm ha1a2.symm
    · exact not_adj_distGraph_three_of_common_adj hv3v2 hy'a1.symm hy'3a
    · exact not_adj_distGraph_three_of_adj hy'a1.symm hy'3a
  · push Not at hall
    obtain ⟨a₁, ha1X, ha1_nadj⟩ := hall
    have ha1v : a₁ ≠ v := fun heq ↦ ha1_nadj (heq ▸ hvv3.symm)
    have ha1_X1 : G.edist v₁ a₁ = 3 := hmem_X1 a₁ ha1X ha1v
    obtain ⟨y₁, y₂, huy1, hy1y2, hy2a1, _, huy2, hy1a1, _⟩ :=
      exists_path_of_edist_eq_three (edist_eq_three_of_mem_nbhd3 ha1X)
    by_cases hy1v2 : y₁ = v₂
    · subst hy1v2
      have hy2Y : y₂ ∈ Y := by
        rcases mem_part_cases hcov y₂ with hy2X | hy2Y | rfl | rfl | rfl
        · exact absurd hy2X (not_mem_nbhd3_of_edist_le_two huy2.le)
        · exact hy2Y
        · rw [SimpleGraph.edist_eq_one_iff_adj.mpr hy2a1] at ha1_X1; exact absurd ha1_X1 (by decide)
        · exact absurd rfl hy1y2.ne
        · exact absurd hy2a1 ha1_nadj
      exact hcontra_of_v2_adj y₂ hy2Y a₁ ha1X hy1y2 (not_adj_distGraph_three_of_adj hy2a1)
    · have hy1Y : y₁ ∈ Y := by
        rcases mem_part_cases hcov y₁ with hy1X | hy1Y | rfl | rfl | rfl
        · exact absurd hy1X (not_mem_nbhd3_of_adj huy1)
        · exact hy1Y
        · rw [ha1_X1] at hy1a1; exact absurd hy1a1 (by decide)
        · exact absurd rfl hy1v2
        · rw [SimpleGraph.edist_eq_one_iff_adj.mpr huy1.symm] at hv3u_2
          exact absurd hv3u_2 (by decide)
      obtain ⟨p, q, hvp, hpq, hqy1, _, hvq2, _, _⟩ :=
        exists_path_of_edist_eq_three (edist_eq_three_of_mem_nbhd3 hy1Y)
      have hq_eq_v2 : q = v₂ := by
        rcases mem_part_cases hcov q with hqX | hqY | rfl | rfl | rfl
        · exact absurd hqX (not_mem_nbhd3_of_common_adj huy1 hqy1.symm)
        · exact absurd hqY (not_mem_nbhd3_of_edist_le_two hvq2.le)
        · exact absurd hpq (hno_common_v_v1 p hvp)
        · rfl
        · rw [SimpleGraph.edist_eq_one_iff_adj.mpr hvv3] at hvq2; exact absurd hvq2 (by decide)
      subst hq_eq_v2
      exact hcontra_of_v2_adj y₁ hy1Y a₁ ha1X hqy1
        (not_adj_distGraph_three_of_edist_le_two hy1a1.le)

private theorem even_case21_ell_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (G.distGraph 3).Adj] {v u v₁ v₂ v₃ : V} {k : ℕ}
    (hcf : (G.distGraph 3).CliqueFree 3) (hk : 9 ≤ k) (hcardV : Fintype.card V = k + k)
    (he : (Fintype.card V - 2) ^ 2 / 4 + 1 ≤ #(G.distGraph 3).edgeFinset)
    (hmax : ∀ w, (G.distGraph 3).degree w ≤ (G.distGraph 3).degree v)
    (huY : u ∈ (G.distGraph 3).neighborFinset v)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hXV : Disjoint ((G.distGraph 3).neighborFinset u) {v₁, v₂, v₃})
    (hYV : Disjoint ((G.distGraph 3).neighborFinset v) {v₁, v₂, v₃})
    (hcov : (G.distGraph 3).neighborFinset u ∪ (G.distGraph 3).neighborFinset v ∪
      {v₁, v₂, v₃} = Finset.univ)
    (hX2pos : 1 ≤ #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset u))
    (hX3 : #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) = 0)
    (h12n : ¬ (G.distGraph 3).Adj v₁ v₂)
    (hY2pos : 1 ≤ #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset v))
    (hY1 : #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset v) = 0)
    (hell : remEdges (G.distGraph 3) v₁ v₂ v₃ ≤ 1) : False := by
  obtain ⟨hvX, hXY, hXind, hYind, hpart, hYdeg, hXdeg, hΔlo, hv_not⟩ :=
    even_partition_facts G hcf hk hcardV he hmax huY h12 h13 h23 hXV hYV hcov
  set X := (G.distGraph 3).neighborFinset u
  set Y := (G.distGraph 3).neighborFinset v
  set X₁ := (G.distGraph 3).neighborFinset v₁ ∩ X
  set X₂ := (G.distGraph 3).neighborFinset v₂ ∩ X
  set X₃ := (G.distGraph 3).neighborFinset v₃ ∩ X
  set Y₁ := (G.distGraph 3).neighborFinset v₁ ∩ Y
  set Y₂ := (G.distGraph 3).neighborFinset v₂ ∩ Y
  set Y₃ := (G.distGraph 3).neighborFinset v₃ ∩ Y
  have hX1_sub : X₁ ⊆ X.erase v := fun x hx ↦ Finset.mem_erase.mpr
    ⟨fun heq ↦ hv_not v₁ (by simp)
      (((G.distGraph 3).mem_neighborFinset v₁ x).mp (mem_inter.mp hx).1 |> (heq ▸ ·)),
      (mem_inter.mp hx).2⟩
  have hX1_le : #X₁ + 1 ≤ #X := by
    have := Finset.card_le_card hX1_sub
    have := Finset.card_pos.mpr ⟨v, hvX⟩
    rw [Finset.card_erase_of_mem hvX] at *; omega
  have he' : (k - 1) ^ 2 + 1 ≤ #(G.distGraph 3).edgeFinset := by
    rw [hcardV, even_sq_div_four (by omega)] at he; exact he
  by_cases hy2 : 1 ≤ countExact (G.distGraph 3) Y v₁ v₂ v₃ {1}
  · have hbd := claim_Y_keep_one (G.distGraph 3) hcf h12 h13 h23 hXY hXV hYV hcov hXind hYind
      hYdeg hX3 hy2
    change #(G.distGraph 3).edgeFinset ≤ #Y * #X + #X₁ + 1 + remEdges (G.distGraph 3) v₁ v₂ v₃
      at hbd
    obtain ⟨_, _, _, hc3⟩ := even_quad_forces_eq (by omega) hΔlo (by omega) hX1_le
      (by omega : 1 + remEdges (G.distGraph 3) v₁ v₂ v₃ ≤ 3)
      (by omega : (k - 1) ^ 2 + 1 ≤ #Y * #X + #X₁ + (1 + remEdges (G.distGraph 3) v₁ v₂ v₃))
    omega
  · have hY1e : Y₁ = ∅ := Finset.card_eq_zero.mp hY1
    have hX3e : X₃ = ∅ := Finset.card_eq_zero.mp hX3
    have hy2_zero : countExact (G.distGraph 3) Y v₁ v₂ v₃ {1} = 0 := by omega
    have hmask_Y2 : ∀ y ∈ Y₂, nbhdMask (G.distGraph 3) v₁ v₂ v₃ y = {1, 2} := fun y hy ↦ by
      have hyY : y ∈ Y := (mem_inter.mp hy).2
      have hy2a : (G.distGraph 3).Adj y v₂ :=
        (((G.distGraph 3).mem_neighborFinset v₂ y).mp (mem_inter.mp hy).1).symm
      have hy1na : ¬ (G.distGraph 3).Adj y v₁ := fun h1 ↦ Finset.notMem_empty y
        (hY1e ▸ mem_inter.mpr ⟨((G.distGraph 3).mem_neighborFinset v₁ y).mpr h1.symm, hyY⟩)
      have hy3a : (G.distGraph 3).Adj y v₃ := by
        by_contra h3
        have hmeq : nbhdMask (G.distGraph 3) v₁ v₂ v₃ y = {1} :=
          nbhdMask_eq_of_iff (iff_of_false hy1na (by decide))
            (iff_of_true hy2a (by decide)) (iff_of_false h3 (by decide))
        have hpos : 0 < countExact (G.distGraph 3) Y v₁ v₂ v₃ {1} :=
          Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyY, hmeq⟩⟩
        omega
      exact nbhdMask_eq_of_iff (iff_of_false hy1na (by decide))
        (iff_of_true hy2a (by decide)) (iff_of_true hy3a (by decide))
    have hY2sub3 : Y₂ ⊆ Y₃ := fun y hy ↦ mem_inter.mpr
      ⟨((G.distGraph 3).mem_neighborFinset v₃ y).mpr
        ((mem_nbhdMask (i := 2)).mp (by rw [hmask_Y2 y hy]; decide)).symm, (mem_inter.mp hy).2⟩
    have hy23 : 1 ≤ countExact (G.distGraph 3) Y v₁ v₂ v₃ {1, 2} := by
      obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < #Y₂)
      exact Finset.card_pos.mpr ⟨y₀, Finset.mem_filter.mpr ⟨(mem_inter.mp hy₀).2, hmask_Y2 y₀ hy₀⟩⟩
    have hbd := claim_Y_keep_onetwo (G.distGraph 3) hcf h12 h13 h23 hXY hXV hYV hcov hXind hYind
      hYdeg hX3 hy23
    change #(G.distGraph 3).edgeFinset ≤ #Y * #X + #X₁ + 2 + remEdges (G.distGraph 3) v₁ v₂ v₃
      at hbd
    obtain ⟨hYeq, hXeq, hX1eq, hc3⟩ := even_quad_forces_eq (by omega) hΔlo (by omega) hX1_le
      (by omega : 2 + remEdges (G.distGraph 3) v₁ v₂ v₃ ≤ 3)
      (by omega : (k - 1) ^ 2 + 1 ≤ #Y * #X + #X₁ + (2 + remEdges (G.distGraph 3) v₁ v₂ v₃))
    have hell1 : remEdges (G.distGraph 3) v₁ v₂ v₃ = 1 := by omega
    have h23n : ¬ (G.distGraph 3).Adj v₂ v₃ := by
      obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < #Y₂)
      exact not_adj_of_cliqueFree_three hcf
        (((G.distGraph 3).mem_neighborFinset v₂ y₀).mp (mem_inter.mp hy₀).1).symm
        (((G.distGraph 3).mem_neighborFinset v₃ y₀).mp (mem_inter.mp (hY2sub3 hy₀)).1).symm
    have h13a : (G.distGraph 3).Adj v₁ v₃ := by
      rw [remEdges_def] at hell1; by_contra h; split_ifs at hell1; omega
    have hX1_eq : X₁ = X.erase v :=
      Finset.eq_of_subset_of_card_le hX1_sub (by rw [Finset.card_erase_of_mem hvX]; omega)
    have hmem_X1 : ∀ z ∈ X, z ≠ v → G.edist v₁ z = 3 := fun z hzX hzv ↦
      edist_eq_three_of_mem_nbhd3 (mem_inter.mp (hX1_eq ▸ Finset.mem_erase.mpr ⟨hzv, hzX⟩)).1
    have hx12 : 1 ≤ countExact (G.distGraph 3) X v₁ v₂ v₃ {0, 1} := by
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < #X₂)
      have hx₀X : x₀ ∈ X := (mem_inter.mp hx₀).2
      have hx₀2 : (G.distGraph 3).Adj x₀ v₂ :=
        (((G.distGraph 3).mem_neighborFinset v₂ x₀).mp (mem_inter.mp hx₀).1).symm
      have hx₀v : x₀ ≠ v := fun heq ↦ hv_not v₂ (by simp) (heq ▸ hx₀2.symm)
      have hx₀1 : (G.distGraph 3).Adj x₀ v₁ :=
        (((G.distGraph 3).mem_neighborFinset v₁ x₀).mp (mem_inter.mp (hX1_eq ▸ Finset.mem_erase.mpr
          ⟨hx₀v, hx₀X⟩)).1).symm
      have hx₀3 : ¬ (G.distGraph 3).Adj x₀ v₃ := fun h3 ↦ Finset.notMem_empty x₀
        (hX3e ▸ mem_inter.mpr ⟨((G.distGraph 3).mem_neighborFinset v₃ x₀).mpr h3.symm, hx₀X⟩)
      exact Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨hx₀X,
        nbhdMask_eq_of_iff (iff_of_true hx₀1 (by decide))
          (iff_of_true hx₀2 (by decide)) (iff_of_false hx₀3 (by decide))⟩⟩
    have hbdX := claim_X_keep_zeroone (G.distGraph 3) hcf h12 h13 h23 hXY hXV hYV hcov hXind hYind
      hXdeg hY1 hx12
    change #(G.distGraph 3).edgeFinset ≤ #Y * #X + #Y₃ + 2 + remEdges (G.distGraph 3) v₁ v₂ v₃
      at hbdX
    rw [hYeq, hXeq, hell1] at hbdX
    have hY3lo : k - 3 ≤ #Y₃ := by
      have : (k - 1) * (k - 2) + (k - 3) + 3 = (k - 1) ^ 2 + 1 := by
        zify [show 3 ≤ k by omega, show 2 ≤ k by omega, show 1 ≤ k by omega]; ring
      omega
    obtain ⟨p, q, hvp, hpq, hqu, _, hvq2, hpu2, _, hpqne, hpV, hqV⟩ :=
      shortest_vu_path_in_V huY hcov
    rcases hpV with rfl | rfl | rfl <;> rcases hqV with rfl | rfl | rfl
    · exact hpqne rfl
    · exact even_case21_ell_one_path_i h13a hcov hmem_X1 hY2pos hvp hpq hvq2
    · exact not_adj_distGraph_three_of_adj hpq h13a
    · exact even_case21_ell_one_path_iii G hcf hk he' h12 h13 h23 hXY hXV hYV hcov hXind hYind
        hXdeg huY hYeq hXeq hX2pos hX3 hY1 hY2sub3 h13a hell1 hmem_X1 hx12 hvp hpq hqu
    · exact hpqne rfl
    · exact even_case21_ell_one_path_ii h13a hcov hXV huY hYeq hY3lo hmem_X1 hY2pos hvp hpq hqu
        hvq2
    · exact not_adj_distGraph_three_of_adj hpq.symm h13a
    · exact even_case21_ell_one_path_iv G hcf hk he' h12 h13 h23 hXY hXV hYV hcov hXind hYind
        hYdeg hYeq hXeq hX1eq hX3 hY1 hY3lo hy23 h13a hell1 hmem_X1 hvp hpq hqu hpu2
    · exact hpqne rfl

/-! ## Section 5: Main Case 2.1 Theorems -/

/-- Case 2.1 (`|X₂| ≥ 1`, `|X₃| = 0`, `¬ G₃.Adj v₁ v₂`, `|Y₂| ≥ 1`, `|Y₁| = 0`) for even order
`n ≥ 18`: derives a contradiction without assuming `|X₁| ≥ |X₂|`. -/
theorem even_case21_contradiction {V : Type*} [Fintype V] [DecidableEq V]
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
    (hX2pos : 1 ≤ #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset u))
    (hX3 : #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) = 0)
    (h12n : ¬ (G.distGraph 3).Adj v₁ v₂)
    (hY2pos : 1 ≤ #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset v))
    (hY1 : #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset v) = 0) :
    False := by
  obtain ⟨k, hk⟩ := heven
  have hell2 := remEdges_le_two_of_cliqueFree_three hcf v₁ v₂ v₃
  by_cases h2 : remEdges (G.distGraph 3) v₁ v₂ v₃ = 2
  · exact even_case21_ell_two G hcf (by omega) hk he hmax huY h12 h13 h23 hXV hYV hcov hX2pos
      hX3 h12n hY2pos hY1 h2
  · exact even_case21_ell_le_one G hcf (by omega) hk he hmax huY h12 h13 h23 hXV hYV hcov hX2pos
      hX3 h12n hY2pos hY1 (by omega)

/-- Symmetric Case 2.1 (`|X₁| ≥ 1`, `|X₃| = 0`, `¬ G₃.Adj v₁ v₂`, `|Y₁| ≥ 1`, `|Y₂| = 0`) for even
order `n ≥ 18`, obtained by swapping `v₁` and `v₂` in `even_case21_contradiction`. -/
theorem even_case21_symm_contradiction {V : Type*} [Fintype V] [DecidableEq V]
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
    (hX1pos : 1 ≤ #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset u))
    (hX3 : #((G.distGraph 3).neighborFinset v₃ ∩ (G.distGraph 3).neighborFinset u) = 0)
    (h12n : ¬ (G.distGraph 3).Adj v₁ v₂)
    (hY1pos : 1 ≤ #((G.distGraph 3).neighborFinset v₁ ∩ (G.distGraph 3).neighborFinset v))
    (hY2 : #((G.distGraph 3).neighborFinset v₂ ∩ (G.distGraph 3).neighborFinset v) = 0) :
    False := by
  have hswap : ({v₂, v₁, v₃} : Finset V) = {v₁, v₂, v₃} := by ext z; simp; tauto
  exact even_case21_contradiction G hcf hn heven he hmax huY h12.symm h23 h13
    (hswap.symm ▸ hXV) (hswap.symm ▸ hYV) (hswap.symm ▸ hcov) hX1pos hX3
    (fun h ↦ h12n h.symm) hY1pos hY2

end Papers.arxiv_2604_28060
