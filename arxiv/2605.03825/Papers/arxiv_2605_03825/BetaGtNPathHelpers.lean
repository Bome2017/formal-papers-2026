module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiamiao Zhao, Yichen Wang, Mei Lu, "A
   generalization of Erdős-Hajnal problem on paths with equal-degree endpoints",
   arXiv:2605.03825, https://arxiv.org/abs/2605.03825. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03825.BetaGtNMissing

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 (`β > n`): Alternating-Path Construction Helpers

This module provides reusable inductive alternating-path construction helpers used in Section 3
(`main.tex` L383–617) for `BetaGtNGammaY.lean` and `BetaGtNClaims.lean`.

## Main declarations

* `Papers.arxiv_2605_03825.exists_alternating_path_of_common_nbrs`: reusable inductive
  alternating-path builder.
* `Papers.arxiv_2605_03825.card_inter_ge_of_subset`,
  `Papers.arxiv_2605_03825.common_nbr_of_half_plus_two_ell`,
  `Papers.arxiv_2605_03825.exists_inj_seq_of_card_ge`,
  `Papers.arxiv_2605_03825.extend_path_two_steps_each_end`: path-construction and vertex-choice
  helpers.

## Source correspondence

Supports `main.tex` (`arXiv:2605.03825`), Section 3:
* L383–487 (`claim: lower bound of gamma y`, `fig: Z2`): `BetaGtNGammaY.lean`.
* L564–617 (`claim: empty sets`): `BetaGtNClaims.lean`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_03825

open Finset

/-! ### 1. Inductive Alternating-Path Helper -/

section AlternatingPathHelper

variable {V : Type*}

/-- Given `j + 1` distinct vertices `w 0, ..., w j` inside `W` (disjoint from `T`) and an
initially forbidden finset `avoidT ⊆ T` such that each consecutive pair `(w i, w (i + 1))` has a
common neighbor in `T \ (avoidT ∪ S)` whenever `#S ≤ i`, constructs a simple path
`p : G.Walk (w 0) (w j)` of length `2 * j` whose support lies in `usedT ∪ {w 0, ..., w j}`
with `#usedT ≤ j` and `usedT ⊆ T \ avoidT`. -/
theorem exists_alternating_path_of_common_nbrs {G : SimpleGraph V}
    {W T : Finset V} (hdisj : Disjoint W T) (w : ℕ → V) (avoidT : Finset V)
    (j : ℕ)
    (hw_mem : ∀ i ≤ j, w i ∈ W)
    (hw_inj : ∀ a ≤ j, ∀ b ≤ j, w a = w b → a = b)
    (hcommon : ∀ i < j, ∀ S : Finset V, #S ≤ i →
      ∃ t ∈ T, t ∉ avoidT ∧ t ∉ S ∧ G.Adj (w i) t ∧ G.Adj t (w (i + 1))) :
    ∃ (p : G.Walk (w 0) (w j)) (usedT : Finset V),
      p.IsPath ∧ p.length = 2 * j ∧ #usedT ≤ j ∧
      (∀ t ∈ usedT, t ∈ T ∧ t ∉ avoidT) ∧
      (∀ z ∈ p.support, z ∈ usedT ∨ ∃ i ≤ j, z = w i) := by
  classical
  induction j with
  | zero =>
    refine ⟨SimpleGraph.Walk.nil, ∅, SimpleGraph.Walk.IsPath.nil, rfl, by simp, ?_, ?_⟩
    · intro t ht; exact absurd ht (Finset.notMem_empty t)
    · intro z hz
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      exact Or.inr ⟨0, le_refl 0, hz⟩
  | succ k ih =>
    obtain ⟨p, usedT, hp, hlen, hcard, hused_spec, hsupp⟩ := ih
      (fun i hi ↦ hw_mem i (Nat.le_succ_of_le hi))
      (fun a ha b hb h ↦ hw_inj a (Nat.le_succ_of_le ha) b (Nat.le_succ_of_le hb) h)
      (fun i hi S hS ↦ hcommon i (Nat.lt_succ_of_lt hi) S hS)
    obtain ⟨t, htT, ht_av, ht_used, hadj1, hadj2⟩ :=
      hcommon k (Nat.lt_succ_self k) usedT hcard
    have ht_not_p : t ∉ p.support := fun hm ↦ by
      rcases hsupp t hm with hmU | ⟨i, _, hti⟩
      · exact ht_used hmU
      · exact Finset.disjoint_right.mp hdisj htT (hti ▸ hw_mem i (by omega))
    have hwk1_not_p : w (k + 1) ∉ p.support := fun hm ↦ by
      rcases hsupp (w (k + 1)) hm with hmU | ⟨i, hi, hwi⟩
      · exact Finset.disjoint_left.mp hdisj (hw_mem (k + 1) (le_refl _)) (hused_spec _ hmU).1
      · have heq := hw_inj (k + 1) (le_refl _) i (by omega) hwi
        omega
    have htw_ne : t ≠ w (k + 1) := fun h ↦
      Finset.disjoint_right.mp hdisj htT (h ▸ hw_mem (k + 1) (le_refl _))
    let p1 : G.Walk (w 0) t := (SimpleGraph.Walk.cons hadj1.symm p.reverse).reverse
    have hp1 : p1.IsPath := by
      have hp_rev : p.reverse.IsPath := hp.reverse
      have ht_rev : t ∉ p.reverse.support := by
        simpa [SimpleGraph.Walk.support_reverse] using ht_not_p
      exact (SimpleGraph.Walk.IsPath.cons hp_rev ht_rev).reverse
    let p2 : G.Walk (w 0) (w (k + 1)) :=
      (SimpleGraph.Walk.cons hadj2.symm p1.reverse).reverse
    have hwk1_not_p1 : w (k + 1) ∉ p1.support := by
      simp only [p1, SimpleGraph.Walk.support_reverse, List.mem_reverse,
        SimpleGraph.Walk.support_cons, List.mem_cons]
      rintro (h | hm)
      · exact htw_ne.symm h
      · exact hwk1_not_p hm
    have hp2 : p2.IsPath := by
      have hcons : (SimpleGraph.Walk.cons hadj2.symm p1.reverse).IsPath :=
        SimpleGraph.Walk.IsPath.cons hp1.reverse
          (by simpa [SimpleGraph.Walk.support_reverse] using hwk1_not_p1)
      exact hcons.reverse
    refine ⟨p2, insert t usedT, hp2, ?_, ?_, ?_, ?_⟩
    · simp [p2, p1, hlen]
      ring
    · calc #(insert t usedT) ≤ #usedT + 1 := Finset.card_insert_le _ _
        _ ≤ k + 1 := by omega
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ⟨htT, ht_av⟩
      · exact hused_spec x hx'
    · intro z hz
      simp only [p2, SimpleGraph.Walk.support_reverse, List.mem_reverse,
        SimpleGraph.Walk.support_cons, List.mem_cons, p1] at hz
      rcases hz with rfl | hz_t | hm
      · exact Or.inr ⟨k + 1, le_refl _, rfl⟩
      · exact Or.inl (hz_t ▸ Finset.mem_insert_self t usedT)
      · rcases hsupp z hm with hmU | ⟨i, hi, hzi⟩
        · exact Or.inl (Finset.mem_insert_of_mem hmU)
        · exact Or.inr ⟨i, Nat.le_succ_of_le hi, hzi⟩

/-- Common-neighbor count lower bound inside `T`: if `S₁, S₂ ⊆ T` and `#S₁ + #S₂ ≥ #T + m`,
then `#(S₁ ∩ S₂) ≥ m`. -/
theorem card_inter_ge_of_subset {V : Type*} [DecidableEq V] {S₁ S₂ T : Finset V} {m : ℕ}
    (h1 : S₁ ⊆ T) (h2 : S₂ ⊆ T) (hsum : #T + m ≤ #S₁ + #S₂) :
    m ≤ #(S₁ ∩ S₂) := by
  have hu : #(S₁ ∪ S₂) ≤ #T := Finset.card_le_card (Finset.union_subset h1 h2)
  have hiu := Finset.card_inter_add_card_union S₁ S₂
  omega

/-- Common-neighbor selector helper: if every `w i` (`i ≤ j`) has `2 * degOn G T (w i) ≥ #T + 4 * ℓ`
and `j + #avoidT ≤ 4 * ℓ`, then the `hcommon` hypothesis of `exists_alternating_path_of_common_nbrs`
holds. -/
theorem common_nbr_of_half_plus_two_ell [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {T : Finset V} {w : ℕ → V} {avoidT : Finset V} {j ℓ : ℕ}
    (hdeg : ∀ i ≤ j, #T + 4 * ℓ ≤ 2 * degOn G T (w i))
    (hj : j + #avoidT ≤ 4 * ℓ) :
    ∀ i < j, ∀ S : Finset V, #S ≤ i →
      ∃ t ∈ T, t ∉ avoidT ∧ t ∉ S ∧ G.Adj (w i) t ∧ G.Adj t (w (i + 1)) := by
  intro i hi S hS
  have hd1 := hdeg i (Nat.le_of_lt hi)
  have hd2 := hdeg (i + 1) hi
  rw [degOn_def] at hd1 hd2
  have hinter : 4 * ℓ ≤
      #((G.neighborFinset (w i) ∩ T) ∩ (G.neighborFinset (w (i + 1)) ∩ T)) :=
    card_inter_ge_of_subset Finset.inter_subset_right Finset.inter_subset_right (by omega)
  have hsub_pos :
      0 < #(((G.neighborFinset (w i) ∩ T) ∩ (G.neighborFinset (w (i + 1)) ∩ T)) \
        (avoidT ∪ S)) := by
    have h1 := Finset.card_sdiff_add_card_inter
      ((G.neighborFinset (w i) ∩ T) ∩ (G.neighborFinset (w (i + 1)) ∩ T)) (avoidT ∪ S)
    have h2 : #(((G.neighborFinset (w i) ∩ T) ∩ (G.neighborFinset (w (i + 1)) ∩ T)) ∩
        (avoidT ∪ S)) ≤ #(avoidT ∪ S) :=
      Finset.card_le_card Finset.inter_subset_right
    have h3 : #(avoidT ∪ S) ≤ #avoidT + #S := Finset.card_union_le avoidT S
    omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hsub_pos
  have ht1 := Finset.mem_sdiff.mp ht
  have htN1 := Finset.mem_inter.mp (Finset.mem_inter.mp ht1.1).1
  have htN2 := Finset.mem_inter.mp (Finset.mem_inter.mp ht1.1).2
  have ht_not : t ∉ avoidT ∧ t ∉ S := by simpa [Finset.mem_union] using ht1.2
  exact ⟨t, htN1.2, ht_not.1, ht_not.2,
    (SimpleGraph.mem_neighborFinset _ _ _).mp htN1.1,
    ((SimpleGraph.mem_neighborFinset _ _ _).mp htN2.1).symm⟩

/-- Choosing `k` distinct elements from a finset `F` with `k ≤ #F`. -/
theorem exists_inj_seq_of_card_ge {V : Type*} [Nonempty V] {F : Finset V} {k : ℕ}
    (hk : k ≤ #F) :
    ∃ f : ℕ → V, (∀ i < k, f i ∈ F) ∧ (∀ a < k, ∀ b < k, f a = f b → a = b) := by
  classical
  induction k generalizing F with
  | zero =>
    exact ⟨fun _ ↦ Classical.arbitrary V, fun _ h ↦ by omega, fun _ h ↦ by omega⟩
  | succ m ih =>
    have hpos : 0 < #F := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    have hcard_er : m ≤ #(F.erase x) := by rw [Finset.card_erase_of_mem hx]; omega
    obtain ⟨g, hg_mem, hg_inj⟩ := ih hcard_er
    refine ⟨fun i ↦ if i = m then x else g i, ?_, ?_⟩
    · intro i hi
      by_cases him : i = m
      · simp [him, hx]
      · have hmem := hg_mem i (by omega)
        simp [him, Finset.mem_of_mem_erase hmem]
    · intro a ha b hb heq
      by_cases ham : a = m <;> by_cases hbm : b = m
      · rw [ham, hbm]
      · simp only [ham, ↓reduceIte, hbm] at heq
        have hmem := hg_mem b (by omega)
        exact absurd heq.symm (Finset.mem_erase.mp hmem).1
      · simp only [ham, ↓reduceIte, hbm] at heq
        have hmem := hg_mem a (by omega)
        exact absurd heq (Finset.mem_erase.mp hmem).1
      · simp only [ham, ↓reduceIte, hbm] at heq
        exact hg_inj a (by omega) b (by omega) heq

/-- Joining a single edge `u₁ - t₁`, an edge `t₁ - x`, a path `p : x → y`, and edges
`y - t₂`, `t₂ - u₂` produces a path between `u₁` and `u₂` of length `p.length + 4`. -/
theorem extend_path_two_steps_each_end {G : SimpleGraph V}
    {u₁ t₁ x y t₂ u₂ : V} (p : G.Walk x y) (hp : p.IsPath)
    (hu₁t₁ : G.Adj u₁ t₁) (ht₁x : G.Adj t₁ x) (hyt₂ : G.Adj y t₂) (ht₂u₂ : G.Adj t₂ u₂)
    (hu₁u₂ : u₁ ≠ u₂) (ht₁t₂ : t₁ ≠ t₂) (hu₁t₂ : u₁ ≠ t₂) (hu₂t₁ : u₂ ≠ t₁)
    (hu₁p : u₁ ∉ p.support) (hu₂p : u₂ ∉ p.support)
    (ht₁p : t₁ ∉ p.support) (ht₂p : t₂ ∉ p.support) :
    ∃ q : G.Walk u₁ u₂, q.IsPath ∧ q.length = p.length + 4 := by
  obtain ⟨q1, hq1, hq1len, hq1s⟩ :=
    extend_path_both_ends p hp ht₁x hyt₂ ht₁t₂ ht₁p ht₂p
  have hu₁q1 : u₁ ∉ q1.support := fun hm ↦ by
    rcases hq1s u₁ hm with rfl | rfl | hp'
    · exact hu₁t₁.ne rfl
    · exact hu₁t₂ rfl
    · exact hu₁p hp'
  have hu₂q1 : u₂ ∉ q1.support := fun hm ↦ by
    rcases hq1s u₂ hm with rfl | rfl | hp'
    · exact hu₂t₁ rfl
    · exact ht₂u₂.ne rfl
    · exact hu₂p hp'
  obtain ⟨q2, hq2, hq2len, _⟩ :=
    extend_path_both_ends q1 hq1 hu₁t₁ ht₂u₂ hu₁u₂ hu₁q1 hu₂q1
  exact ⟨q2, hq2, by omega⟩

end AlternatingPathHelper

end Papers.arxiv_2605_03825
