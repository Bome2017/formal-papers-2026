/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiwei Guo, Nanxi Pan, Li Li, Yangyang
   Chen, "Signless Laplacian spectral conditions for rainbow matchings in a collection of
   bipartite graphs", arXiv:2608.26712, https://arxiv.org/abs/2608.26712. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26712.Defs

/-!
# Connectedness, Vertex Degrees, and Cell Sizes of $H_r$ (`arXiv:2608.26712`)

This module proves connectedness, the four-part vertex partition `partitionHr`, vertex degrees, and
cell cardinalities of the comparison graphs $H_r$ ($2 \le r \le k - 1$) from Section 4 of
Guo, Pan, Li, and Chen, *Signless Laplacian spectral conditions for rainbow matchings in a
collection of bipartite graphs* (`arXiv:2608.26712`, v2; `Main.tex:299-309`), under standard Lean
axioms.
-/

namespace Papers.arxiv_2608_26712

open SimpleGraph
open scoped Papers.arxiv_2608_26712

public section

/-- For `2 ≤ r ≤ k - 1` and `k ≤ a, b`, the comparison graph $H_r$ is connected. -/
theorem graphHr_connected {k a b r : ℕ} (hka : k ≤ a) (hkb : k ≤ b)
    (hr1 : 2 ≤ r) (hr2 : r ≤ k - 1) :
    (graphHr k a b r).Connected := by
  let u₀ : Fin a := ⟨0, by omega⟩
  let v₀ : Fin b := ⟨0, by omega⟩
  have : Nonempty (Fin a ⊕ Fin b) := ⟨.inl u₀⟩
  have huv : (graphHr k a b r).Adj (.inl u₀) (.inr v₀) := by
    rw [graphHr_adj_inl_inr]
    exact Or.inl (by dsimp [u₀]; omega)
  have hreach_inl : ∀ u : Fin a, (graphHr k a b r).Reachable (.inl u) (.inr v₀) := fun u ↦
    SimpleGraph.Adj.reachable (by rw [graphHr_adj_inl_inr]; exact Or.inr (by dsimp [v₀]; omega))
  have hreach_inr : ∀ v : Fin b, (graphHr k a b r).Reachable (.inr v) (.inl u₀) := fun v ↦
    SimpleGraph.Adj.reachable (by rw [graphHr_adj_inr_inl]; exact Or.inl (by dsimp [u₀]; omega))
  refine ⟨fun x y ↦ ?_⟩
  rcases x with u | v <;> rcases y with u' | v'
  · exact (hreach_inl u).trans (hreach_inl u').symm
  · exact (hreach_inl u).trans (huv.symm.reachable.trans (hreach_inr v').symm)
  · exact (hreach_inr v).trans (huv.reachable.trans (hreach_inl u').symm)
  · exact (hreach_inr v).trans (hreach_inr v').symm

/-- The four-part equitable vertex partition of $H_r$:
$V_1 = [r - 1] \mapsto 0$, $V_2 = [r, a] \mapsto 1$,
$V_3 = [(k - r)'] \mapsto 2$, $V_4 = [(k - r + 1)', b'] \mapsto 3$. -/
def partitionHr (k a b r : ℕ) : Fin a ⊕ Fin b → Fin 4
  | .inl u => if u.val < r - 1 then 0 else 1
  | .inr v => if v.val < k - r then 2 else 3

theorem partitionHr_def (k a b r : ℕ) :
    partitionHr k a b r = fun x ↦
      match x with
      | .inl u => if u.val < r - 1 then 0 else 1
      | .inr v => if v.val < k - r then 2 else 3 := by
  rfl

@[simp]
theorem partitionHr_inl (k a b r : ℕ) (u : Fin a) :
    partitionHr k a b r (.inl u) = if u.val < r - 1 then 0 else 1 := by
  rfl

@[simp]
theorem partitionHr_inr (k a b r : ℕ) (v : Fin b) :
    partitionHr k a b r (.inr v) = if v.val < k - r then 2 else 3 := by
  rfl

/-- All four cells of `partitionHr k a b r` are nonempty when `2 ≤ r ≤ k - 1` and `k ≤ a, b`. -/
theorem partitionHr_surjective {k a b r : ℕ} (hka : k ≤ a) (hkb : k ≤ b)
    (hr1 : 2 ≤ r) (hr2 : r ≤ k - 1) :
    Function.Surjective (partitionHr k a b r) := by
  rintro ⟨c, hc⟩
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl
  · refine ⟨.inl ⟨0, by omega⟩, ?_⟩
    simp only [partitionHr_inl]
    split_ifs with h
    · rfl
    · exfalso; omega
  · refine ⟨.inl ⟨r - 1, by omega⟩, ?_⟩
    simp only [partitionHr_inl]
    split_ifs with h
    · exfalso; omega
    · rfl
  · refine ⟨.inr ⟨0, by omega⟩, ?_⟩
    simp only [partitionHr_inr]
    split_ifs with h
    · rfl
    · exfalso; omega
  · refine ⟨.inr ⟨k - r, by omega⟩, ?_⟩
    simp only [partitionHr_inr]
    split_ifs with h
    · exfalso; omega
    · rfl

private theorem card_filter_lt_fin {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter fun u : Fin n ↦ u.val < m).card = m := by
  let f : Fin m ↪ Fin n :=
    ⟨fun i ↦ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩, fun i j h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hset : (Finset.univ.filter fun u : Fin n ↦ u.val < m) = Finset.univ.map f := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
    constructor
    · intro hu
      exact ⟨⟨u.val, hu⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem card_filter_not_lt_fin {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter fun u : Fin n ↦ ¬ u.val < m).card = n - m := by
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun u : Fin n ↦ u.val < m)
  rw [card_filter_lt_fin hm, Finset.card_univ, Fintype.card_fin] at htot
  omega

theorem degree_graphHr_inl_lt {k a b r : ℕ} (u : Fin a) (hu : u.val < r - 1) :
    (graphHr k a b r).degree (.inl u) = b := by
  have hnb : (graphHr k a b r).neighborFinset (.inl u) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and]
    rcases x with u' | v
    · simp only [graphHr_adj_inl_inl, reduceCtorEq, exists_false]
    · exact ⟨fun _ ↦ ⟨v, rfl⟩, fun _ ↦ (graphHr_adj_inl_inr k a b r u v).mpr (Or.inl hu)⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_map, Finset.card_univ,
    Fintype.card_fin]

theorem degree_graphHr_inl_ge {k a b r : ℕ} (hkb : k ≤ b) (u : Fin a)
    (hu : ¬ u.val < r - 1) :
    (graphHr k a b r).degree (.inl u) = k - r := by
  have hnb : (graphHr k a b r).neighborFinset (.inl u) =
      (Finset.univ.filter fun v : Fin b ↦ v.val < k - r).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    rcases x with u' | v
    · simp only [graphHr_adj_inl_inl, reduceCtorEq, and_false, exists_false]
    · constructor
      · intro h
        exact ⟨v, ((graphHr_adj_inl_inr k a b r u v).mp h).resolve_left hu, rfl⟩
      · rintro ⟨v', hv', hEq⟩
        cases Sum.inr.inj hEq
        exact (graphHr_adj_inl_inr k a b r u v).mpr (Or.inr hv')
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_map,
    card_filter_lt_fin (by omega)]

theorem degree_graphHr_inr_lt {k a b r : ℕ} (v : Fin b) (hv : v.val < k - r) :
    (graphHr k a b r).degree (.inr v) = a := by
  have hnb : (graphHr k a b r).neighborFinset (.inr v) =
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Finset.mem_univ,
      Function.Embedding.coeFn_mk, true_and]
    rcases x with u | v'
    · exact ⟨fun _ ↦ ⟨u, rfl⟩, fun _ ↦ (graphHr_adj_inr_inl k a b r v u).mpr (Or.inr hv)⟩
    · simp only [graphHr_adj_inr_inr, reduceCtorEq, exists_false]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_map, Finset.card_univ,
    Fintype.card_fin]

theorem degree_graphHr_inr_ge {k a b r : ℕ} (hka : k ≤ a) (hr2 : r ≤ k - 1) (v : Fin b)
    (hv : ¬ v.val < k - r) :
    (graphHr k a b r).degree (.inr v) = r - 1 := by
  have hnb : (graphHr k a b r).neighborFinset (.inr v) =
      (Finset.univ.filter fun u : Fin a ↦ u.val < r - 1).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    rcases x with u | v'
    · constructor
      · intro h
        exact ⟨u, ((graphHr_adj_inr_inl k a b r v u).mp h).resolve_right hv, rfl⟩
      · rintro ⟨u', hu', hEq⟩
        cases Sum.inl.inj hEq
        exact (graphHr_adj_inr_inl k a b r v u).mpr (Or.inl hu')
    · simp only [graphHr_adj_inr_inr, reduceCtorEq, and_false, exists_false]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_map,
    card_filter_lt_fin (by omega)]

theorem mem_partitionHr_cases {k a b r : ℕ} (x : Fin a ⊕ Fin b) :
    (partitionHr k a b r x = 0 ↔ ∃ u, x = .inl u ∧ u.val < r - 1) ∧
    (partitionHr k a b r x = 1 ↔ ∃ u, x = .inl u ∧ ¬ u.val < r - 1) ∧
    (partitionHr k a b r x = 2 ↔ ∃ v, x = .inr v ∧ v.val < k - r) ∧
    (partitionHr k a b r x = 3 ↔ ∃ v, x = .inr v ∧ ¬ v.val < k - r) := by
  rcases x with u | v
  · by_cases hu : u.val < r - 1
    · refine ⟨⟨fun _ ↦ ⟨u, rfl, hu⟩, fun _ ↦ by simp only [partitionHr_inl, hu, ↓reduceIte]⟩,
        ⟨fun h ↦ by simp only [partitionHr_inl, hu, ↓reduceIte] at h; exact absurd h (by decide),
          fun ⟨u', hEq, hnot⟩ ↦ (hnot (Sum.inl.inj hEq ▸ hu)).elim⟩,
        ⟨fun h ↦ by simp only [partitionHr_inl, hu, ↓reduceIte] at h; exact absurd h (by decide),
          fun ⟨v', hEq, _⟩ ↦ (Sum.inl_ne_inr hEq).elim⟩,
        ⟨fun h ↦ by simp only [partitionHr_inl, hu, ↓reduceIte] at h; exact absurd h (by decide),
          fun ⟨v', hEq, _⟩ ↦ (Sum.inl_ne_inr hEq).elim⟩⟩
    · refine ⟨⟨fun h ↦ by
          simp only [partitionHr_inl, hu, ↓reduceIte] at h; exact absurd h (by decide),
          fun ⟨u', hEq, hlt⟩ ↦ (hu (Sum.inl.inj hEq ▸ hlt)).elim⟩,
        ⟨fun _ ↦ ⟨u, rfl, hu⟩, fun _ ↦ by simp only [partitionHr_inl, hu, ↓reduceIte]⟩,
        ⟨fun h ↦ by simp only [partitionHr_inl, hu, ↓reduceIte] at h; exact absurd h (by decide),
          fun ⟨v', hEq, _⟩ ↦ (Sum.inl_ne_inr hEq).elim⟩,
        ⟨fun h ↦ by simp only [partitionHr_inl, hu, ↓reduceIte] at h; exact absurd h (by decide),
          fun ⟨v', hEq, _⟩ ↦ (Sum.inl_ne_inr hEq).elim⟩⟩
  · by_cases hv : v.val < k - r
    · refine ⟨⟨fun h ↦ by
          simp only [partitionHr_inr, hv, ↓reduceIte] at h; exact absurd h (by decide),
          fun ⟨u', hEq, _⟩ ↦ (Sum.inr_ne_inl hEq).elim⟩,
        ⟨fun h ↦ by simp only [partitionHr_inr, hv, ↓reduceIte] at h; exact absurd h (by decide),
          fun ⟨u', hEq, _⟩ ↦ (Sum.inr_ne_inl hEq).elim⟩,
        ⟨fun _ ↦ ⟨v, rfl, hv⟩, fun _ ↦ by simp only [partitionHr_inr, hv, ↓reduceIte]⟩,
        ⟨fun h ↦ by simp only [partitionHr_inr, hv, ↓reduceIte] at h; exact absurd h (by decide),
          fun ⟨v', hEq, hnot⟩ ↦ (hnot (Sum.inr.inj hEq ▸ hv)).elim⟩⟩
    · refine ⟨⟨fun h ↦ by
          simp only [partitionHr_inr, hv, ↓reduceIte] at h; exact absurd h (by decide),
          fun ⟨u', hEq, _⟩ ↦ (Sum.inr_ne_inl hEq).elim⟩,
        ⟨fun h ↦ by simp only [partitionHr_inr, hv, ↓reduceIte] at h; exact absurd h (by decide),
          fun ⟨u', hEq, _⟩ ↦ (Sum.inr_ne_inl hEq).elim⟩,
        ⟨fun h ↦ by simp only [partitionHr_inr, hv, ↓reduceIte] at h; exact absurd h (by decide),
          fun ⟨v', hEq, hlt⟩ ↦ (hv (Sum.inr.inj hEq ▸ hlt)).elim⟩,
        ⟨fun _ ↦ ⟨v, rfl, hv⟩, fun _ ↦ by simp only [partitionHr_inr, hv, ↓reduceIte]⟩⟩

theorem card_filter_partitionHr_zero {k a b r : ℕ} (hka : k ≤ a) (hr2 : r ≤ k - 1) :
    (Finset.univ.filter fun j : Fin a ⊕ Fin b ↦ partitionHr k a b r j = 0).card = r - 1 := by
  have hset : Finset.univ.filter (fun j : Fin a ⊕ Fin b ↦ partitionHr k a b r j = 0) =
      (Finset.univ.filter fun u : Fin a ↦ u.val < r - 1).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    rw [(mem_partitionHr_cases x).1]
    exact ⟨fun ⟨u, hx, hu⟩ ↦ ⟨u, hu, hx.symm⟩, fun ⟨u, hu, hx⟩ ↦ ⟨u, hx.symm, hu⟩⟩
  rw [hset, Finset.card_map, card_filter_lt_fin (by omega)]

theorem card_filter_partitionHr_one {k a b r : ℕ} (hka : k ≤ a) (hr2 : r ≤ k - 1) :
    (Finset.univ.filter fun j : Fin a ⊕ Fin b ↦ partitionHr k a b r j = 1).card =
      a - (r - 1) := by
  have hset : Finset.univ.filter (fun j : Fin a ⊕ Fin b ↦ partitionHr k a b r j = 1) =
      (Finset.univ.filter fun u : Fin a ↦ ¬ u.val < r - 1).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    rw [(mem_partitionHr_cases x).2.1]
    exact ⟨fun ⟨u, hx, hu⟩ ↦ ⟨u, hu, hx.symm⟩, fun ⟨u, hu, hx⟩ ↦ ⟨u, hx.symm, hu⟩⟩
  rw [hset, Finset.card_map, card_filter_not_lt_fin (by omega)]

theorem card_filter_partitionHr_two {k a b r : ℕ} (hkb : k ≤ b) :
    (Finset.univ.filter fun j : Fin a ⊕ Fin b ↦ partitionHr k a b r j = 2).card = k - r := by
  have hset : Finset.univ.filter (fun j : Fin a ⊕ Fin b ↦ partitionHr k a b r j = 2) =
      (Finset.univ.filter fun v : Fin b ↦ v.val < k - r).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    rw [(mem_partitionHr_cases x).2.2.1]
    exact ⟨fun ⟨v, hx, hv⟩ ↦ ⟨v, hv, hx.symm⟩, fun ⟨v, hv, hx⟩ ↦ ⟨v, hx.symm, hv⟩⟩
  rw [hset, Finset.card_map, card_filter_lt_fin (by omega)]

theorem card_filter_partitionHr_three {k a b r : ℕ} (hkb : k ≤ b) :
    (Finset.univ.filter fun j : Fin a ⊕ Fin b ↦ partitionHr k a b r j = 3).card =
      b - (k - r) := by
  have hset : Finset.univ.filter (fun j : Fin a ⊕ Fin b ↦ partitionHr k a b r j = 3) =
      (Finset.univ.filter fun v : Fin b ↦ ¬ v.val < k - r).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    rw [(mem_partitionHr_cases x).2.2.2]
    exact ⟨fun ⟨v, hx, hv⟩ ↦ ⟨v, hv, hx.symm⟩, fun ⟨v, hv, hx⟩ ↦ ⟨v, hx.symm, hv⟩⟩
  rw [hset, Finset.card_map, card_filter_not_lt_fin (by omega)]

end

end Papers.arxiv_2608_26712
