module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Ghannam, Ambros Gleixner, Gioni
   Mexi, Edward Lam, "A Numerically-safe Branch-Price-and-Cut Algorithm for the
   Length-Constrained Cycle Partition Problem", arXiv:2607.15837 (v1),
   https://arxiv.org/abs/2607.15837v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15837.Labeling

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bidirectional Label Merging and Optimality (Theorem 2)

Formalizes bidirectional label search and label merging for LCPCCP from Section 2.1 of Ghannam,
Gleixner, Mexi, and Lam, `arXiv:2607.15837v1`, including
merge compatibility, merged cycle identities, dominance-closed bidirectional search pools,
Theorem 2 in both strict (`< q / 2` for positive travel times) and
non-strict (`≤ q / 2` for general nonnegative travel times) forms, and sharpness counterexamples
for zero-time edges and singleton cycles, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2607_15837.CanMerge`, `canMerge_iff`, `singleton_cannot_merge`.
- `Papers.arxiv_2607_15837.mergeLabels`, `nodes_mergeLabels`, `travelTime_mergeLabels`,
  `critTime_mergeLabels`, `reducedCost_mergeLabels`, `isLengthFeasible_mergeLabels`.
- `Papers.arxiv_2607_15837.IsBidirDominancePool`, `BidirGenerated`,
  `bidirGenerated_isBidirDominancePool`.
- `Papers.arxiv_2607_15837.bidirectional_search_complete_of_pos`,
  `bidirectional_search_complete_le`, `bidir_strict_lt_unsound_of_zero_edge`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2607.15837v1`, lines 375–485):
- Lines 391–399: `CanMerge`, `mergeLabels`, `nodes_mergeLabels`, `travelTime_mergeLabels`,
  `critTime_mergeLabels`, `reducedCost_mergeLabels`, `isLengthFeasible_mergeLabels`.
- Theorem 2 (`\label{lemma:merge}`, lines 451–481): `IsBidirDominancePool`, `BidirGenerated`,
  `bidirGenerated_isBidirDominancePool`, `bidirectional_search_complete_of_pos`,
  `bidirectional_search_complete_le`, `bidir_strict_lt_unsound_of_zero_edge`,
  `singleton_cannot_merge`.
-/

public section

namespace Papers.arxiv_2607_15837

open scoped List

/-! ### 1. Bidirectional Merge Compatibility and Merged Cycle Identities -/

section BidirectionalSearch
variable {V : Type*}

private lemma getLastD_eq_getLast' {α : Type*} :
    ∀ (l : List α) (d : α) (hne : l ≠ []), l.getLastD d = l.getLast hne
  | [], _, hne => absurd rfl hne
  | [_], _, _ => rfl
  | _ :: b :: r, d, _ => by
    have hne' := List.cons_ne_nil b r
    simp [List.getLastD, List.getLast_cons hne']

private lemma finset_inf'_congr' {α : Type*} {s₁ s₂ : Finset α} (h : s₁ = s₂)
    (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty) (f : α → ℝ) : s₁.inf' h₁ f = s₂.inf' h₂ f := by
  subst h; rfl

private lemma finset_inf'_mono'' {α : Type*} {s₁ s₂ : Finset α} (h : s₁ ⊆ s₂)
    (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty) (f : α → ℝ) : s₂.inf' h₂ f ≤ s₁.inf' h₁ f := by
  rw [Finset.le_inf'_iff]; exact fun x hx ↦ Finset.inf'_le f (h hx)

/-- Bidirectional merge compatibility predicate (`main.tex:391–399`). -/
def CanMerge [DecidableEq V] (s : V) (ℓ_a ℓ_b : PathLabel V) : Prop :=
  ℓ_a.last = ℓ_b.last ∧ ℓ_a.last ≠ s ∧
    ℓ_a.nodes ∩ ℓ_b.nodes = {ℓ_a.last} ∧
    ℓ_a.time + ℓ_b.time ≤ min ℓ_a.minCrit ℓ_b.minCrit

@[simp, grind =] lemma canMerge_iff [DecidableEq V] {s : V} {ℓ_a ℓ_b : PathLabel V} :
    CanMerge s ℓ_a ℓ_b ↔ ℓ_a.last = ℓ_b.last ∧ ℓ_a.last ≠ s ∧
      ℓ_a.nodes ∩ ℓ_b.nodes = {ℓ_a.last} ∧
      ℓ_a.time + ℓ_b.time ≤ min ℓ_a.minCrit ℓ_b.minCrit := by rfl

/-- Singleton boundary (`L298–299`): singleton cycles `(s)` cannot be formed by `CanMerge`. -/
theorem singleton_cannot_merge [DecidableEq V] (q π : V → ℝ) (s : V) :
    ¬ CanMerge s (initialLabel q s) (singletonLabel q π s) ∧
      ¬ CanMerge s (singletonLabel q π s) (singletonLabel q π s) :=
  ⟨fun h ↦ h.2.1 initialLabel_last, fun h ↦ h.2.1 singletonLabel_last⟩

private lemma merge_walk_split (s v : V) (ta tb : List V)
    (hcat_a : (s :: ta).dropLast ++ [v] = s :: ta) :
    (s :: (ta ++ tb)) ++ [s] = (s :: ta).dropLast ++ v :: (tb ++ [s]) := by
  calc (s :: (ta ++ tb)) ++ [s]
      = (s :: ta) ++ (tb ++ [s]) := by simp
    _ = ((s :: ta).dropLast ++ [v]) ++ (tb ++ [s]) := by rw [hcat_a]
    _ = (s :: ta).dropLast ++ v :: (tb ++ [s]) := by simp

section DecBidir
variable [DecidableEq V]

private lemma ValidLabel.split_merge {G : SimpleGraph V} {t : V → V → ℝ} {q π : V → ℝ} {s : V}
    {ℓ_a ℓ_b : PathLabel V} (hva : ValidLabel G t q π s ℓ_a) (hvb : ValidLabel G t q π s ℓ_b)
    (hm : CanMerge s ℓ_a ℓ_b) :
    ℓ_a.tail ≠ [] ∧ ℓ_b.tail ≠ [] ∧
    (s :: ℓ_a.tail).dropLast ++ [ℓ_a.last] = s :: ℓ_a.tail ∧
    ℓ_b.tail = ℓ_b.tail.dropLast ++ [ℓ_a.last] ∧
    (s :: ℓ_b.tail).reverse = ℓ_a.last :: (ℓ_b.tail.dropLast.reverse ++ [s]) := by
  have hne_a : ℓ_a.tail ≠ [] := fun ha ↦ hm.2.1 (by rw [hva.last_eq, ha]; rfl)
  have hne_b : ℓ_b.tail ≠ [] := fun hb ↦ hm.2.1 (by rw [hm.1, hvb.last_eq, hb]; rfl)
  have hlast_a : (s :: ℓ_a.tail).getLast (List.cons_ne_nil _ _) = ℓ_a.last := by
    rw [hva.last_eq, List.getLast_cons hne_a, getLastD_eq_getLast' _ s hne_a]
  have hcat_a : (s :: ℓ_a.tail).dropLast ++ [ℓ_a.last] = s :: ℓ_a.tail := by
    rw [← hlast_a]; exact List.dropLast_append_getLast (List.cons_ne_nil _ _)
  have hlast_b : ℓ_b.tail.getLast hne_b = ℓ_a.last := by
    rw [hm.1, hvb.last_eq, getLastD_eq_getLast' _ s hne_b]
  have hcat_b : ℓ_b.tail = ℓ_b.tail.dropLast ++ [ℓ_a.last] := by
    conv_lhs => rw [← List.dropLast_append_getLast hne_b, hlast_b]
  have hrev_b : (s :: ℓ_b.tail).reverse = ℓ_a.last :: (ℓ_b.tail.dropLast.reverse ++ [s]) := by
    conv_lhs => rw [hcat_b, List.reverse_cons, List.reverse_append, List.reverse_singleton]
    simp
  exact ⟨hne_a, hne_b, hcat_a, hcat_b, hrev_b⟩

/-- Merge compatible valid labels `ℓ_a, ℓ_b` into an undirected `ElementaryCycle G`. -/
def mergeLabels {G : SimpleGraph V} {t : V → V → ℝ} {q π : V → ℝ} {s : V}
    {ℓ_a ℓ_b : PathLabel V} (hva : ValidLabel G t q π s ℓ_a) (hvb : ValidLabel G t q π s ℓ_b)
    (hm : CanMerge s ℓ_a ℓ_b) : ElementaryCycle G :=
  let ⟨_, _, hcat_a, hcat_b, hrev_b⟩ := hva.split_merge hvb hm
  let verts := s :: (ℓ_a.tail ++ ℓ_b.tail.dropLast.reverse)
  have hdisj : ∀ x ∈ ℓ_a.tail, ∀ y ∈ ℓ_b.tail.dropLast.reverse, x ≠ y := by
    rintro x hxa y hyb rfl
    rw [List.mem_reverse] at hyb
    have hmem : x ∈ ℓ_a.nodes ∩ ℓ_b.nodes := by
      rw [Finset.mem_inter, hva.nodes_eq, hvb.nodes_eq, List.mem_toFinset, List.mem_toFinset]
      exact ⟨hxa, List.mem_of_mem_dropLast hyb⟩
    rw [hm.2.2.1, Finset.mem_singleton] at hmem
    have hnd_b := hvb.tail_nodup; rw [hcat_b, List.nodup_append] at hnd_b
    exact hnd_b.2.2 x hyb ℓ_a.last (List.mem_singleton_self _) hmem
  have hnodup : verts.Nodup := List.nodup_cons.mpr ⟨fun hs ↦ (List.mem_append.mp hs).elim
    (hva.start_notMem_tail_of_last_ne hm.2.1)
    fun hs' ↦ (hvb.start_notMem_tail_of_last_ne (hm.1 ▸ hm.2.1))
      (List.mem_of_mem_dropLast (List.mem_reverse.mp hs')),
    List.nodup_append.mpr ⟨hva.tail_nodup,
      List.nodup_reverse.mpr (hvb.tail_nodup.sublist (List.dropLast_prefix _).sublist), hdisj⟩⟩
  ElementaryCycle.mk <| preCycleOfChain (List.cons_ne_nil _ _) hnodup fun _ ↦ by
    have hcb_rev : (s :: ℓ_b.tail).reverse.IsChain G.Adj :=
      (List.isChain_reverse.mpr (hvb.isChain_of_last_ne (hm.1 ▸ hm.2.1))).imp fun _ _ h ↦ h.symm
    have hsplit : verts ++ [s] =
        (s :: ℓ_a.tail).dropLast ++ ℓ_a.last :: (ℓ_b.tail.dropLast.reverse ++ [s]) :=
      merge_walk_split s ℓ_a.last ℓ_a.tail ℓ_b.tail.dropLast.reverse hcat_a
    rw [List.getElem_cons_zero, hsplit]
    exact List.isChain_split.mpr ⟨hcat_a.symm ▸ hva.isChain_of_last_ne hm.2.1, hrev_b ▸ hcb_rev⟩

theorem nodes_mergeLabels {G : SimpleGraph V} {t : V → V → ℝ} {q π : V → ℝ} {s : V}
    {ℓ_a ℓ_b : PathLabel V} (hva : ValidLabel G t q π s ℓ_a) (hvb : ValidLabel G t q π s ℓ_b)
    (hm : CanMerge s ℓ_a ℓ_b) : (mergeLabels hva hvb hm).nodes = ℓ_a.nodes ∪ ℓ_b.nodes ∪ {s} := by
  obtain ⟨_, _, _, hcat_b, _⟩ := hva.split_merge hvb hm
  have hva_mem : ℓ_a.last ∈ ℓ_a.tail := List.mem_toFinset.mp <| by
    rw [← hva.nodes_eq]
    exact (Finset.mem_inter.mp (hm.2.2.1 ▸ Finset.mem_singleton_self ℓ_a.last)).1
  rw [mergeLabels, ElementaryCycle.nodes_mk, preCycleOfChain_verts, hva.nodes_eq, hvb.nodes_eq]
  conv_rhs => rw [hcat_b]
  ext x
  simp only [List.toFinset_cons, List.toFinset_append, List.toFinset_reverse, List.toFinset_nil,
    Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false,
    List.mem_toFinset]
  constructor
  · rintro (rfl | h | h)
    · exact Or.inr rfl
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
  · rintro ((h | (h | rfl)) | rfl)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl hva_mem)
    · exact Or.inl rfl

theorem travelTime_mergeLabels {G : SimpleGraph V} {t : V → V → ℝ} (ht : ∀ u v, t u v = t v u)
    {q π : V → ℝ} {s : V} {ℓ_a ℓ_b : PathLabel V} (hva : ValidLabel G t q π s ℓ_a)
    (hvb : ValidLabel G t q π s ℓ_b) (hm : CanMerge s ℓ_a ℓ_b) :
    (mergeLabels hva hvb hm).travelTime t = ℓ_a.time + ℓ_b.time := by
  obtain ⟨hne_a, _, hcat_a, _, hrev_b⟩ := hva.split_merge hvb hm
  have hns_a : ℓ_a.tail ≠ [s] := fun ha ↦ hm.2.1 (by rw [hva.last_eq, ha]; rfl)
  have hns_b : ℓ_b.tail ≠ [s] := fun hb ↦ hm.2.1 (by rw [hm.1, hvb.last_eq, hb]; rfl)
  rw [mergeLabels, symmTravelTime_mk_preCycleOfChain ht _ _ _ (by
    have := List.length_pos_iff.mpr hne_a; simp; omega)]
  rw [List.getElem_cons_zero, merge_walk_split s ℓ_a.last ℓ_a.tail ℓ_b.tail.dropLast.reverse hcat_a,
    walkTime_append_cons, hcat_a, ← hrev_b, walkTime_reverse t ht, hva.time_eq, hvb.time_eq,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hns_a),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hns_b)]

theorem critTime_mergeLabels {G : SimpleGraph V} {t : V → V → ℝ} {q π : V → ℝ} {s : V}
    {ℓ_a ℓ_b : PathLabel V} (hva : ValidLabel G t q π s ℓ_a) (hvb : ValidLabel G t q π s ℓ_b)
    (hm : CanMerge s ℓ_a ℓ_b) :
    (mergeLabels hva hvb hm).critTime q = min ℓ_a.minCrit ℓ_b.minCrit := by
  rw [ElementaryCycle.critTime_def, hva.minCrit_eq, hvb.minCrit_eq, ← hva.nodes_eq, ← hvb.nodes_eq]
  have heq : (mergeLabels hva hvb hm).nodes = insert s ℓ_a.nodes ∪ insert s ℓ_b.nodes := by
    rw [nodes_mergeLabels hva hvb hm]; ext x; simp [Finset.mem_insert, Finset.mem_union]
  rw [finset_inf'_congr' heq (ElementaryCycle.nodes_nonempty _)
    (Finset.union_nonempty.mpr (Or.inl (Finset.insert_nonempty _ _))) q]
  exact Finset.inf'_union
    (Finset.insert_nonempty s ℓ_a.nodes) (Finset.insert_nonempty s ℓ_b.nodes) q

theorem reducedCost_mergeLabels {G : SimpleGraph V} {t : V → V → ℝ} {q π : V → ℝ} {s : V}
    {ℓ_a ℓ_b : PathLabel V} (hva : ValidLabel G t q π s ℓ_a) (hvb : ValidLabel G t q π s ℓ_b)
    (hm : CanMerge s ℓ_a ℓ_b) :
    reducedCost π (mergeLabels hva hvb hm) =
      ℓ_a.redCost + ℓ_b.redCost - π s + π ℓ_a.last - 1 := by
  have hsa : s ∉ ℓ_a.nodes := hva.nodes_eq ▸ by
    simpa [List.mem_toFinset] using hva.start_notMem_tail_of_last_ne hm.2.1
  have hsb : s ∉ ℓ_b.nodes := hvb.nodes_eq ▸ by
    simpa [List.mem_toFinset] using hvb.start_notMem_tail_of_last_ne (hm.1 ▸ hm.2.1)
  have hsu : s ∉ ℓ_a.nodes ∪ ℓ_b.nodes := fun h ↦ (Finset.mem_union.mp h).elim hsa hsb
  rw [reducedCost_apply, nodes_mergeLabels hva hvb hm, Finset.union_comm _ {s},
    Finset.singleton_union, Finset.sum_insert hsu]
  have hui := Finset.sum_union_inter (s₁ := ℓ_a.nodes) (s₂ := ℓ_b.nodes) (f := π)
  rw [hm.2.2.1, Finset.sum_singleton] at hui
  rw [hva.redCost_eq, hvb.redCost_eq, ← hva.nodes_eq, ← hvb.nodes_eq]; linarith

theorem isLengthFeasible_mergeLabels {G : SimpleGraph V} {t : V → V → ℝ} (ht : ∀ u v, t u v = t v u)
    {q π : V → ℝ} {s : V} {ℓ_a ℓ_b : PathLabel V} (hva : ValidLabel G t q π s ℓ_a)
    (hvb : ValidLabel G t q π s ℓ_b) (hm : CanMerge s ℓ_a ℓ_b) :
    (mergeLabels hva hvb hm).IsLengthFeasible t q := by
  rw [ElementaryCycle.isLengthFeasible_iff, travelTime_mergeLabels ht hva hvb hm,
    critTime_mergeLabels hva hvb hm]
  exact hm.2.2.2

/-! ### 2. Bidirectional Dominance Pools and Theorem 2 (`lemma:merge`) -/

/-- Dominance-closed bidirectional search pool under extension cutoff `extCond`. -/
structure IsBidirDominancePool (G : SimpleGraph V) (t : V → V → ℝ) (q π : V → ℝ) (s : V)
    (extCond : PathLabel V → Prop) (Pool : PathLabel V → Prop) : Prop where
  valid : ∀ ⦃ℓ⦄, Pool ℓ → ValidLabel G t q π s ℓ
  init_covered : 0 ≤ q s → ∃ ℓ, Pool ℓ ∧ Dominates ℓ (initialLabel q s)
  step_covered : ∀ ⦃ℓ j⦄, Pool ℓ → extCond ℓ → s ∉ ℓ.nodes → G.Adj ℓ.last j → j ∉ ℓ.nodes →
    (extendLabel t q π ℓ j).time ≤ (extendLabel t q π ℓ j).minCrit →
    ∃ ℓ', Pool ℓ' ∧ Dominates ℓ' (extendLabel t q π ℓ j)

/-- Unpruned bidirectional search pool inductively generated under `extCond`. -/
inductive BidirGenerated (G : SimpleGraph V) (t : V → V → ℝ) (q π : V → ℝ) (s : V)
    (extCond : PathLabel V → Prop) : PathLabel V → Prop
  | init : 0 ≤ q s → BidirGenerated G t q π s extCond (initialLabel q s)
  | step {ℓ j} : BidirGenerated G t q π s extCond ℓ → extCond ℓ → s ∉ ℓ.nodes →
      G.Adj ℓ.last j → j ∉ ℓ.nodes →
      (extendLabel t q π ℓ j).time ≤ (extendLabel t q π ℓ j).minCrit →
      BidirGenerated G t q π s extCond (extendLabel t q π ℓ j)

theorem bidirGenerated_isBidirDominancePool (G : SimpleGraph V) (t : V → V → ℝ) (q π : V → ℝ)
    (s : V) (extCond : PathLabel V → Prop) :
    IsBidirDominancePool G t q π s extCond (BidirGenerated G t q π s extCond) where
  valid := fun _ h ↦ by
    induction h with
    | init _ => exact validLabel_initialLabel G
    | step _ _ hs hadj hj _ ih => exact validLabel_extendLabel ih hs hadj hj
  init_covered := fun hq ↦ ⟨initialLabel q s, BidirGenerated.init hq, Dominates.refl _⟩
  step_covered := fun _ _ hℓ hcond hs hadj hj hf ↦
    ⟨_, BidirGenerated.step hℓ hcond hs hadj hj hf, Dominates.refl _⟩

private lemma pool_covers_prefix {G : SimpleGraph V} {t : V → V → ℝ} {q π : V → ℝ} {s : V}
    {extCond : PathLabel V → Prop} {Pool : PathLabel V → Prop}
    (hPool : IsBidirDominancePool G t q π s extCond Pool)
    (hmono : ∀ ⦃a b⦄, ValidLabel G t q π s a → ValidLabel G t q π s b →
      Dominates a b → extCond b → extCond a)
    (hq : 0 ≤ q s) (w : List V) (hnd : w.Nodup) (hs_w : s ∉ w)
    (hchain : (s :: w).IsChain G.Adj)
    (hfeas : ∀ m ≤ w.length, (extendWalk t q π (initialLabel q s) (w.take m)).time ≤
      (extendWalk t q π (initialLabel q s) (w.take m)).minCrit)
    (hcond : ∀ m < w.length, extCond (extendWalk t q π (initialLabel q s) (w.take m))) :
    ∃ p, Pool p ∧ Dominates p (extendWalk t q π (initialLabel q s) w) := by
  suffices h : ∀ m ≤ w.length,
      ∃ p, Pool p ∧ Dominates p (extendWalk t q π (initialLabel q s) (w.take m)) by
    simpa [List.take_length] using h w.length le_rfl
  intro m hm; induction m with
  | zero => simpa using hPool.init_covered hq
  | succ m ih =>
    obtain ⟨p, hp_pool, hp_dom⟩ := ih (Nat.le_of_lt hm)
    let pref := extendWalk t q π (initialLabel q s) (w.take m)
    have hpref_valid : ValidLabel G t q π s pref :=
      validLabel_extendWalk (validLabel_initialLabel G) (by simp)
        (hnd.sublist (List.take_prefix m w).sublist) (by simp)
        (fun hs ↦ hs_w (((List.dropLast_prefix (w.take m)).trans (List.take_prefix m w)).mem hs))
        (by simpa [List.take_cons] using hchain.take (m + 1))
    have hp_valid := hPool.valid hp_pool
    have hs_pref : s ∉ pref.nodes := by
      simp only [pref, extendWalk_nodes, initialLabel_nodes, Finset.empty_union, List.mem_toFinset]
      exact fun hs ↦ hs_w (List.mem_of_mem_take hs)
    have hwm_not : w[m] ∉ pref.nodes := by
      simp only [pref, extendWalk_nodes, initialLabel_nodes, Finset.empty_union, List.mem_toFinset]
      intro hmem; obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem
      have hj_lt : j < m := by simp [List.length_take] at hj; omega
      rw [List.getElem_take] at hj_eq
      have hlt_j : j < w.length := hj_lt.trans hm
      exact absurd (Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd)
        (by simpa using hj_eq : (⟨j, hlt_j⟩ : Fin w.length) = ⟨m, hm⟩ |> fun _ ↦
          w[(⟨j, hlt_j⟩ : Fin w.length).1] = w[(⟨m, hm⟩ : Fin w.length).1]))) (by omega)
    have hadj_pref : G.Adj pref.last w[m] := by
      have hct : (s :: w.take (m + 1)).IsChain G.Adj := by
        simpa [List.take_cons] using hchain.take (m + 2)
      rw [List.take_succ_eq_append_getElem hm] at hct
      cases m with
      | zero =>
        simp only [pref, List.take_zero, extendWalk_nil, initialLabel_last]
        simpa using (List.isChain_cons_cons.mp hct).1
      | succ k =>
        have hlast_eq : pref.last = w[k] := by
          simp only [pref, extendWalk_last, initialLabel_last]
          rw [getLastD_eq_getLast' _ s (by rw [← List.length_pos_iff, List.length_take]; omega),
            List.getLast_eq_getElem]
          simp [List.getElem_take, Nat.min_eq_left (Nat.le_of_lt hm)]
        rw [hlast_eq]
        have hk2 : k + 1 + 1 < (s :: (w.take (k + 1) ++ [w[k + 1]])).length := by simp; omega
        have hch_step := (List.isChain_iff_getElem.mp hct) (k + 1) hk2
        simpa [List.getElem_take, List.getElem_append_left, List.getElem_append_right]
          using hch_step
    have hstep_eq : extendLabel t q π pref w[m] =
        extendWalk t q π (initialLabel q s) (w.take (m + 1)) := by
      rw [List.take_succ_eq_append_getElem hm, extendWalk_append, extendWalk_cons, extendWalk_nil]
    have hp_dom' := dominates_iff.mp hp_dom
    have hfeas_p : (extendLabel t q π p w[m]).time ≤ (extendLabel t q π p w[m]).minCrit := by
      have hdom1 := dominates_iff.mp (dominates_extendLabel t q π w[m] hp_dom)
      have hcrit1 : (extendLabel t q π pref w[m]).minCrit ≤ (extendLabel t q π p w[m]).minCrit := by
        simp only [extendLabel_minCrit]
        exact min_le_min (minCrit_ge_of_subset hp_valid hpref_valid hp_dom'.2.2.2) le_rfl
      exact hdom1.2.2.1.trans ((hstep_eq ▸ hfeas (m + 1) hm).trans hcrit1)
    obtain ⟨p', hp'_pool, hp'_dom⟩ := hPool.step_covered hp_pool
      (hmono hp_valid hpref_valid hp_dom (hcond m hm))
      (fun hs ↦ hs_pref (hp_dom'.2.2.2 hs)) (hp_dom'.1 ▸ hadj_pref)
      (fun h ↦ hwm_not (hp_dom'.2.2.2 h)) hfeas_p
    exact ⟨p', hp'_pool, hstep_eq ▸ hp'_dom.trans (dominates_extendLabel t q π w[m] hp_dom)⟩

section CyclePrefixes
variable {G : SimpleGraph V}

private noncomputable def cycFwd (t : V → V → ℝ) (q π : V → ℝ) (s : V) (rest : List V)
    (k : ℕ) : PathLabel V := extendWalk t q π (initialLabel q s) (rest.take k)

private noncomputable def cycBwd (t : V → V → ℝ) (q π : V → ℝ) (s : V) (rest : List V)
    (k : ℕ) : PathLabel V :=
  extendWalk t q π (initialLabel q s) (rest.reverse.take (rest.length + 1 - k))

private lemma cycFwd_valid {t : V → V → ℝ} {q π : V → ℝ} {s : V} {rest : List V}
    (hnd : (s :: rest).Nodup) (hch : ((s :: rest) ++ [s]).IsChain G.Adj) (k : ℕ) :
    ValidLabel G t q π s (cycFwd t q π s rest k) :=
  validLabel_extendWalk (validLabel_initialLabel G) (by simp)
    ((List.nodup_cons.mp hnd).2.sublist (List.take_prefix k rest).sublist) (by simp)
    (fun hs ↦ (List.nodup_cons.mp hnd).1 (((List.dropLast_prefix (rest.take k)).trans
      (List.take_prefix k rest)).mem hs))
    (by
      rw [initialLabel_last]
      exact hch.prefix ((List.cons_prefix_cons.mpr ⟨rfl, List.take_prefix k rest⟩).trans
        (List.prefix_append _ _)))

private lemma cycBwd_valid {t : V → V → ℝ} {q π : V → ℝ} {s : V} {rest : List V}
    (hnd : (s :: rest).Nodup) (hch : ((s :: rest) ++ [s]).IsChain G.Adj) (m : ℕ) :
    ValidLabel G t q π s (extendWalk t q π (initialLabel q s) (rest.reverse.take m)) := by
  have hrc : (s :: (rest.reverse ++ [s])).IsChain G.Adj := by
    have hr := (List.isChain_reverse.mpr hch).imp fun _ _ h ↦ h.symm
    simpa [List.reverse_append] using hr
  exact validLabel_extendWalk (validLabel_initialLabel G) (by simp)
    ((List.nodup_reverse.mpr (List.nodup_cons.mp hnd).2).sublist (List.take_prefix _ _).sublist)
    (by simp) (fun hs ↦ (List.nodup_cons.mp hnd).1 (by
      simpa using ((List.dropLast_prefix _).trans (List.take_prefix m rest.reverse)).mem hs))
    (by
      rw [initialLabel_last]
      exact hrc.prefix (List.cons_prefix_cons.mpr ⟨rfl, (List.take_prefix _ _).trans
        (List.prefix_append _ _)⟩))

private lemma cycFwd_minCrit_ge {t : V → V → ℝ} {q π : V → ℝ} {s : V} {rest : List V}
    (hnd : (s :: rest).Nodup) (hch : ((s :: rest) ++ [s]).IsChain G.Adj) (k : ℕ) :
    (insert s rest.toFinset).inf' (Finset.insert_nonempty _ _) q ≤
      (cycFwd t q π s rest k).minCrit := by
  rw [(cycFwd_valid hnd hch k).minCrit_eq]
  refine finset_inf'_mono'' (Finset.insert_subset_insert s fun x hx ↦ ?_)
    (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _) q
  rw [cycFwd, extendWalk_tail, initialLabel_tail, List.nil_append, List.mem_toFinset] at hx
  exact List.mem_toFinset.mpr (List.mem_of_mem_take hx)

private lemma cycBwd_minCrit_ge {t : V → V → ℝ} {q π : V → ℝ} {s : V} {rest : List V}
    (hnd : (s :: rest).Nodup) (hch : ((s :: rest) ++ [s]).IsChain G.Adj) (m : ℕ) :
    (insert s rest.toFinset).inf' (Finset.insert_nonempty _ _) q ≤
      (extendWalk t q π (initialLabel q s) (rest.reverse.take m)).minCrit := by
  rw [(cycBwd_valid hnd hch m).minCrit_eq]
  refine finset_inf'_mono'' (Finset.insert_subset_insert s fun x hx ↦ ?_)
    (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _) q
  rw [extendWalk_tail, initialLabel_tail, List.nil_append, List.mem_toFinset] at hx
  exact List.mem_toFinset.mpr (List.mem_reverse.mp (List.mem_of_mem_take hx))

private lemma cycFwd_minCrit_mono {t : V → V → ℝ} {q π : V → ℝ} {s : V} {rest : List V}
    (hnd : (s :: rest).Nodup) (hch : ((s :: rest) ++ [s]).IsChain G.Adj) {a b : ℕ} (hab : a ≤ b) :
    (cycFwd t q π s rest b).minCrit ≤ (cycFwd t q π s rest a).minCrit := by
  refine minCrit_ge_of_subset (cycFwd_valid hnd hch a) (cycFwd_valid hnd hch b) ?_
  simp only [cycFwd, extendWalk_nodes, initialLabel_nodes, Finset.empty_union]
  intro x hx; rw [List.mem_toFinset] at hx ⊢
  rw [← Nat.add_sub_cancel' hab, List.take_add]; exact List.mem_append_left _ hx

private lemma cycFwd_time_mono {t : V → V → ℝ} {q π : V → ℝ} {s : V} {rest : List V}
    (ht : ∀ u v, G.Adj u v → 0 ≤ t u v) (hch : ((s :: rest) ++ [s]).IsChain G.Adj)
    {a b : ℕ} (hab : a ≤ b) :
    (cycFwd t q π s rest a).time ≤ (cycFwd t q π s rest b).time := by
  simp only [cycFwd, extendWalk_time, initialLabel_time, zero_add, initialLabel_last]
  have htake : rest.take b = rest.take a ++ (rest.drop a).take (b - a) := by
    conv_lhs => rw [← Nat.add_sub_cancel' hab, List.take_add]
  rw [htake]; exact walkTime_take_le ht s (rest.take a) ((rest.drop a).take (b - a))
    (by rw [← htake]; exact hch.prefix ((List.cons_prefix_cons.mpr
      ⟨rfl, List.take_prefix b rest⟩).trans (List.prefix_append _ _)))

private lemma cycFwd_bwd_split {t : V → V → ℝ} (ht_symm : ∀ u v, t u v = t v u)
    {q π : V → ℝ} {s : V} {rest : List V} (_hrest_ne : rest ≠ []) (hnd : (s :: rest).Nodup)
    {k : ℕ} (hk1 : 1 ≤ k) (hk_le : k ≤ rest.length) :
    (cycFwd t q π s rest k).last = rest[k - 1]'(by omega) ∧
    (cycBwd t q π s rest k).last = rest[k - 1]'(by omega) ∧
    (cycFwd t q π s rest k).nodes ∩ (cycBwd t q π s rest k).nodes = {rest[k - 1]'(by omega)} ∧
    (cycFwd t q π s rest k).time + (cycBwd t q π s rest k).time = walkTime t ((s :: rest) ++ [s]) ∧
    (rest.take k).toFinset ∪ (rest.drop (k - 1)).toFinset = rest.toFinset ∧
    (cycBwd t q π s rest k).tail = (rest.drop (k - 1)).reverse := by
  let wf := rest.take k; let wb := rest.reverse.take (rest.length + 1 - k)
  have hwf_ne : wf ≠ [] := List.ne_nil_of_length_pos (by simp only [wf, List.length_take]; omega)
  have hwb_ne : wb ≠ [] := List.ne_nil_of_length_pos
    (by simp only [wb, List.length_take, List.length_reverse]; omega)
  have hnd_rest := (List.nodup_cons.mp hnd).2
  have hwb_eq : wb = (rest.drop (k - 1)).reverse := by
    simp only [wb, List.take_reverse]; congr 2; omega
  have hfl : (cycFwd t q π s rest k).last = rest[k - 1]'(by omega) := by
    simp only [cycFwd, wf, extendWalk_last, initialLabel_last, getLastD_eq_getLast' _ s hwf_ne,
      List.getLast_eq_getElem, List.getElem_take]
    congr 1; simp [List.length_take]; omega
  have hbl : (cycBwd t q π s rest k).last = rest[k - 1]'(by omega) := by
    simp only [cycBwd, wb, extendWalk_last, initialLabel_last, getLastD_eq_getLast' _ s hwb_ne,
      List.getLast_eq_getElem, List.getElem_take, List.getElem_reverse]
    congr 1; simp [List.length_take]; omega
  have hinter : (cycFwd t q π s rest k).nodes ∩ (cycBwd t q π s rest k).nodes =
      {rest[k - 1]'(by omega)} := by
    ext x
    simp only [cycFwd, cycBwd, show rest.reverse.take (rest.length + 1 - k) = wb from rfl,
      hwb_eq, extendWalk_nodes, initialLabel_nodes, Finset.empty_union, Finset.mem_inter,
      List.mem_toFinset, List.mem_reverse, Finset.mem_singleton]
    refine ⟨fun ⟨hx1, hx2⟩ ↦ ?_, fun h ↦ h ▸ ⟨List.mem_iff_getElem.mpr
      ⟨k - 1, by simp [List.length_take]; omega, by rw [List.getElem_take]⟩,
      List.mem_iff_getElem.mpr ⟨0, by simp; omega, by simp⟩⟩⟩
    obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hx1; rw [List.getElem_take] at hi_eq
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hx2; rw [List.getElem_drop] at hj_eq
    have hi_lt : i < k := by simp [List.length_take] at hi; omega
    have hj_lt : k - 1 + j < rest.length := by simp at hj; omega
    have hidx_eq : (⟨k - 1 + j, hj_lt⟩ : Fin rest.length) = ⟨i, hi_lt.trans_le hk_le⟩ :=
      (List.nodup_iff_injective_getElem.mp hnd_rest) (by simpa using hj_eq.trans hi_eq.symm)
    have hij := Fin.mk.inj hidx_eq
    subst hi_eq; congr 1; omega
  have htot : (rest.take k).toFinset ∪ (rest.drop (k - 1)).toFinset = rest.toFinset := by
    ext x; simp only [Finset.mem_union, List.mem_toFinset]
    refine ⟨fun h ↦ h.elim List.mem_of_mem_take List.mem_of_mem_drop, fun hx ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases hik : i < k
    · exact Or.inl (List.mem_iff_getElem.mpr ⟨i, by simp [List.length_take]; omega,
        by rw [List.getElem_take]⟩)
    · refine Or.inr (List.mem_iff_getElem.mpr ⟨i - (k - 1), by simp; omega, ?_⟩)
      rw [List.getElem_drop]; congr 1; omega
  have htime : (cycFwd t q π s rest k).time + (cycBwd t q π s rest k).time =
      walkTime t ((s :: rest) ++ [s]) := by
    have htake_k : rest.take k = rest.take (k - 1) ++ [rest[k - 1]'(by omega)] := by
      have hk_eq : k - 1 + 1 = k := by omega
      conv_lhs => rw [← hk_eq, List.take_succ_eq_append_getElem (by omega)]
    have hdrop_k : rest.drop (k - 1) = rest[k - 1]'(by omega) :: rest.drop k := by
      rw [List.drop_eq_getElem_cons (by omega)]; congr 2; omega
    have hsplit : (s :: rest) ++ [s] =
        (s :: rest.take (k - 1)) ++ (rest[k - 1]'(by omega) :: (rest.drop k ++ [s])) := by
      rw [List.cons_append]; congr 1
      calc rest ++ [s] = (rest.take k ++ rest.drop k) ++ [s] := by rw [List.take_append_drop]
        _ = (rest.take (k - 1) ++ [rest[k - 1]'(by omega)]) ++ (rest.drop k ++ [s]) := by
          rw [htake_k, List.append_assoc]
        _ = rest.take (k - 1) ++ (rest[k - 1]'(by omega) :: (rest.drop k ++ [s])) := by
          rw [List.append_assoc, List.singleton_append]
    have heq_f : (s :: rest.take (k - 1)) ++ [rest[k - 1]'(by omega)] = s :: wf := by
      rw [List.cons_append, ← htake_k]
    have heq_b : (rest[k - 1]'(by omega) :: (rest.drop k ++ [s])) = (s :: wb).reverse := by
      rw [hwb_eq, List.reverse_cons, List.reverse_reverse, hdrop_k, List.cons_append]
    rw [hsplit, walkTime_append_cons, heq_f, heq_b, walkTime_reverse t ht_symm]
    simp [cycFwd, cycBwd, wf, wb]
  refine ⟨hfl, hbl, hinter, htime, htot, ?_⟩
  rw [cycBwd, extendWalk_tail, initialLabel_tail, List.nil_append]; exact hwb_eq

end CyclePrefixes

private theorem bidirectional_search_complete_aux {G : SimpleGraph V} {t : V → V → ℝ}
    (ht_symm : ∀ u v, t u v = t v u) (ht_nonneg : ∀ u v, G.Adj u v → 0 ≤ t u v)
    {q π : V → ℝ} (hq_pos : ∀ i, 0 < q i) {s : V} {extCond : PathLabel V → Prop}
    (hmono : ∀ ⦃a b⦄, ValidLabel G t q π s a → ValidLabel G t q π s b →
      Dominates a b → extCond b → extCond a)
    (hcover : ∀ (rest : List V), rest ≠ [] → (s :: rest).Nodup →
      ((s :: rest) ++ [s]).IsChain G.Adj →
      walkTime t ((s :: rest) ++ [s]) ≤
        (insert s rest.toFinset).inf' (Finset.insert_nonempty _ _) q →
      ∃ k, 1 ≤ k ∧ k ≤ rest.length ∧
        (∀ m < k, extCond (cycFwd t q π s rest m)) ∧
        (∀ m < rest.length + 1 - k,
          extCond (extendWalk t q π (initialLabel q s) (rest.reverse.take m))))
    {Pool : PathLabel V → Prop} (hPool : IsBidirDominancePool G t q π s extCond Pool)
    (C : FeasibleCycle G t q) (h2 : 2 ≤ C.1.nodes.card) (hs : s ∈ C.1.nodes) :
    ∃ (ℓ_a ℓ_b : PathLabel V) (hva : ValidLabel G t q π s ℓ_a)
      (hvb : ValidLabel G t q π s ℓ_b) (hm : CanMerge s ℓ_a ℓ_b),
      Pool ℓ_a ∧ Pool ℓ_b ∧ (mergeLabels hva hvb hm).IsLengthFeasible t q ∧
      reducedCost π (mergeLabels hva hvb hm) ≤ reducedCost π C.1 := by
  obtain ⟨rest, hrest_ne, hnd, hchain, _, htime_C, hcrit_C, hrc_C⟩ :=
    exists_rooted_cycle_list ht_symm q π C.1 h2 hs
  have hC_feas := ElementaryCycle.isLengthFeasible_iff.mp C.2
  have hfeas_list : walkTime t ((s :: rest) ++ [s]) ≤
      (insert s rest.toFinset).inf' (Finset.insert_nonempty _ _) q := by
    rw [← htime_C, ← hcrit_C]; exact hC_feas
  obtain ⟨k, hk1, hk_le, hcond_f, hcond_b⟩ := hcover rest hrest_ne hnd hchain hfeas_list
  let wf := rest.take k; let wb := rest.reverse.take (rest.length + 1 - k)
  have hnd_rest := (List.nodup_cons.mp hnd).2; have hs_rest := (List.nodup_cons.mp hnd).1
  have hchain_f : (s :: wf).IsChain G.Adj :=
    hchain.prefix ((List.cons_prefix_cons.mpr ⟨rfl, List.take_prefix k rest⟩).trans
      (List.prefix_append _ _))
  have hrev_eq : ((s :: rest) ++ [s]).reverse = s :: (rest.reverse ++ [s]) := by
    simp [List.reverse_append]
  have hrev_chain : (s :: (rest.reverse ++ [s])).IsChain G.Adj := by
    rw [← hrev_eq]; exact (List.isChain_reverse.mpr hchain).imp fun _ _ h ↦ h.symm
  have hchain_b : (s :: wb).IsChain G.Adj :=
    hrev_chain.prefix (List.cons_prefix_cons.mpr ⟨rfl,
      (List.take_prefix _ _).trans (List.prefix_append _ _)⟩)
  have hfeas_f : ∀ m ≤ wf.length, (extendWalk t q π (initialLabel q s) (wf.take m)).time ≤
      (extendWalk t q π (initialLabel q s) (wf.take m)).minCrit := fun m _ ↦ by
    obtain ⟨suf, hsuf⟩ := (List.take_prefix m wf).trans (List.take_prefix k rest)
    have ht_le : (extendWalk t q π (initialLabel q s) (wf.take m)).time ≤
        walkTime t ((s :: rest) ++ [s]) := by
      rw [extendWalk_time, initialLabel_time, zero_add, initialLabel_last,
        show (s :: rest) ++ [s] = s :: (wf.take m ++ (suf ++ [s])) by simp [← hsuf]]
      exact walkTime_take_le ht_nonneg s (wf.take m) (suf ++ [s]) (by simpa [← hsuf] using hchain)
    have htake_eq : wf.take m = rest.take (min m k) := by simp [wf, List.take_take]
    exact ht_le.trans (hfeas_list.trans (htake_eq ▸
      cycFwd_minCrit_ge hnd hchain (min m k) (t := t) (q := q) (π := π)))
  have hfeas_b : ∀ m ≤ wb.length, (extendWalk t q π (initialLabel q s) (wb.take m)).time ≤
      (extendWalk t q π (initialLabel q s) (wb.take m)).minCrit := fun m _ ↦ by
    obtain ⟨suf, hsuf⟩ := (List.take_prefix m wb).trans (List.take_prefix _ rest.reverse)
    have ht_le : (extendWalk t q π (initialLabel q s) (wb.take m)).time ≤
        walkTime t ((s :: rest) ++ [s]) := by
      rw [extendWalk_time, initialLabel_time, zero_add, initialLabel_last,
        ← walkTime_reverse t ht_symm ((s :: rest) ++ [s]), hrev_eq,
        show s :: (rest.reverse ++ [s]) = s :: (wb.take m ++ (suf ++ [s])) by simp [← hsuf]]
      exact walkTime_take_le ht_nonneg s (wb.take m) (suf ++ [s])
        (by simpa [← hsuf] using hrev_chain)
    have htake_eq : wb.take m = rest.reverse.take (min m (rest.length + 1 - k)) := by
      simp [wb, List.take_take]
    exact ht_le.trans (hfeas_list.trans (htake_eq ▸
      cycBwd_minCrit_ge hnd hchain (min m (rest.length + 1 - k)) (t := t) (q := q) (π := π)))
  obtain ⟨ℓ_a, hPool_a, hdom_a⟩ := pool_covers_prefix hPool hmono (hq_pos s).le wf
    (hnd_rest.sublist (List.take_prefix _ _).sublist) (fun hs' ↦ hs_rest (List.mem_of_mem_take hs'))
    hchain_f hfeas_f fun m hm ↦ by
      have hlt : m < k := by simp [wf, List.length_take] at hm; omega
      rw [List.take_take, Nat.min_eq_left hlt.le]; exact hcond_f m hlt
  obtain ⟨ℓ_b, hPool_b, hdom_b⟩ := pool_covers_prefix hPool hmono (hq_pos s).le wb
    ((List.nodup_reverse.mpr hnd_rest).sublist (List.take_prefix _ _).sublist)
    (fun hs' ↦ hs_rest (by simpa using List.mem_of_mem_take hs')) hchain_b hfeas_b fun m hm ↦ by
      have hlt : m < rest.length + 1 - k := by simp [wb, List.length_take] at hm; omega
      rw [List.take_take, Nat.min_eq_left hlt.le]; exact hcond_b m hlt
  change Dominates ℓ_a (cycFwd t q π s rest k) at hdom_a
  change Dominates ℓ_b (cycBwd t q π s rest k) at hdom_b
  obtain ⟨hfl, hbl, hinter_fb, htime_fb, htot, hbt⟩ :=
    cycFwd_bwd_split ht_symm hrest_ne hnd hk1 hk_le (t := t) (q := q) (π := π)
  have hvf := cycFwd_valid hnd hchain k (t := t) (q := q) (π := π)
  have hvb_ex : ValidLabel G t q π s (cycBwd t q π s rest k) :=
    cycBwd_valid hnd hchain (rest.length + 1 - k)
  have hcrit_fb : C.1.critTime q = min (cycFwd t q π s rest k).minCrit
      (cycBwd t q π s rest k).minCrit := by
    rw [hcrit_C, hvf.minCrit_eq, hvb_ex.minCrit_eq]
    have hset : insert s rest.toFinset =
        insert s (cycFwd t q π s rest k).tail.toFinset ∪
          insert s (cycBwd t q π s rest k).tail.toFinset := by
      simp only [cycFwd, extendWalk_tail, initialLabel_tail, List.nil_append, hbt,
        List.toFinset_reverse]
      rw [← htot]; ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
    rw [finset_inf'_congr' hset (Finset.insert_nonempty _ _)
      (Finset.union_nonempty.mpr (Or.inl (Finset.insert_nonempty _ _))) q]
    exact Finset.inf'_union (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _) q
  have hva := hPool.valid hPool_a; have hvb := hPool.valid hPool_b
  have hdom_a' := dominates_iff.mp hdom_a
  have hdom_b' := dominates_iff.mp hdom_b
  have hlast_a : ℓ_a.last = rest[k - 1]'(by omega) := hdom_a'.1.trans hfl
  have hlast_b : ℓ_b.last = rest[k - 1]'(by omega) := hdom_b'.1.trans hbl
  have hlast_ne : ℓ_a.last ≠ s := hlast_a ▸ fun h ↦ hs_rest (h ▸ List.getElem_mem _)
  have hlast_ne_b : ℓ_b.last ≠ s := hlast_b.symm ▸ hlast_a.symm ▸ hlast_ne
  have hm : CanMerge s ℓ_a ℓ_b := by
    refine ⟨hlast_a.trans hlast_b.symm, hlast_ne, Finset.Subset.antisymm
      ((Finset.inter_subset_inter hdom_a'.2.2.2 hdom_b'.2.2.2).trans
        (by rw [hinter_fb, hlast_a])) ?_, ?_⟩
    · rw [Finset.singleton_subset_iff, Finset.mem_inter, hva.nodes_eq, hvb.nodes_eq,
        List.mem_toFinset, List.mem_toFinset]
      have hne_la : ℓ_a.tail ≠ [] := fun ha ↦ hlast_ne (by rw [hva.last_eq, ha]; rfl)
      have hne_lb : ℓ_b.tail ≠ [] := fun hb ↦ hlast_ne_b (by rw [hvb.last_eq, hb]; rfl)
      have ha_last : ℓ_a.tail.getLast hne_la = ℓ_a.last := by
        rw [hva.last_eq, getLastD_eq_getLast' _ s hne_la]
      have hb_last : ℓ_b.tail.getLast hne_lb = ℓ_a.last :=
        (by rw [hvb.last_eq, getLastD_eq_getLast' _ s hne_lb] :
          ℓ_b.tail.getLast hne_lb = ℓ_b.last).trans (hlast_b.trans hlast_a.symm)
      exact ⟨ha_last ▸ List.getLast_mem hne_la, hb_last ▸ List.getLast_mem hne_lb⟩
    · have hcrit1 := min_le_min (minCrit_ge_of_subset hva hvf hdom_a'.2.2.2)
        (minCrit_ge_of_subset hvb hvb_ex hdom_b'.2.2.2)
      have hta : ℓ_a.time ≤ (cycFwd t q π s rest k).time := hdom_a'.2.2.1
      have htb : ℓ_b.time ≤ (cycBwd t q π s rest k).time := hdom_b'.2.2.1
      linarith [htime_fb, htime_C, hC_feas, hcrit_fb]
  refine ⟨ℓ_a, ℓ_b, hva, hvb, hm, hPool_a, hPool_b,
    isLengthFeasible_mergeLabels ht_symm hva hvb hm, ?_⟩
  rw [reducedCost_mergeLabels hva hvb hm]
  have hrc_fb : reducedCost π C.1 = (cycFwd t q π s rest k).redCost +
      (cycBwd t q π s rest k).redCost - π s + π (rest[k - 1]'(by omega)) - 1 := by
    rw [hrc_C, hvf.redCost_eq, hvb_ex.redCost_eq]
    simp only [cycFwd, cycBwd, extendWalk_tail, initialLabel_tail, List.nil_append]
    have hwb' : rest.reverse.take (rest.length + 1 - k) = (rest.drop (k - 1)).reverse := by
      simp only [List.take_reverse]; congr 2; omega
    rw [hwb', List.toFinset_reverse]
    have hui := Finset.sum_union_inter (s₁ := (rest.take k).toFinset)
      (s₂ := (rest.drop (k - 1)).toFinset) (f := π)
    have hinter_s : (rest.take k).toFinset ∩ (rest.drop (k - 1)).toFinset =
        {rest[k - 1]'(by omega)} := by
      have h' := hinter_fb
      simpa [cycFwd, cycBwd, hwb', extendWalk_nodes, initialLabel_nodes] using h'
    rw [htot, hinter_s, Finset.sum_singleton] at hui; linarith
  have hdom_a_rc : ℓ_a.redCost ≤ (cycFwd t q π s rest k).redCost := hdom_a'.2.1
  have hdom_b_rc : ℓ_b.redCost ≤ (cycBwd t q π s rest k).redCost := hdom_b'.2.1
  rw [hlast_a]; linarith [hrc_fb]

/-- **Theorem 2 (`lemma:merge`, strict `< q/2` under positive travel times)**. -/
theorem bidirectional_search_complete_of_pos {G : SimpleGraph V} {t : V → V → ℝ}
    (ht_symm : ∀ u v, t u v = t v u) (ht_pos : ∀ u v, G.Adj u v → 0 < t u v)
    {q π : V → ℝ} (hq_pos : ∀ i, 0 < q i) {s : V} {Pool : PathLabel V → Prop}
    (hPool : IsBidirDominancePool G t q π s (fun ℓ ↦ ℓ.time < ℓ.minCrit / 2) Pool)
    (C : FeasibleCycle G t q) (h2 : 2 ≤ C.1.nodes.card) (hs : s ∈ C.1.nodes) :
    ∃ (ℓ_a ℓ_b : PathLabel V) (hva : ValidLabel G t q π s ℓ_a)
      (hvb : ValidLabel G t q π s ℓ_b) (hm : CanMerge s ℓ_a ℓ_b),
      Pool ℓ_a ∧ Pool ℓ_b ∧ (mergeLabels hva hvb hm).IsLengthFeasible t q ∧
      reducedCost π (mergeLabels hva hvb hm) ≤ reducedCost π C.1 := by
  refine bidirectional_search_complete_aux ht_symm (fun u v h ↦ (ht_pos u v h).le) hq_pos
    (fun a b hva hvb hdom hcond ↦ by
      have hdom' := dominates_iff.mp hdom
      linarith [hdom'.2.2.1, minCrit_ge_of_subset hva hvb hdom'.2.2.2])
    (fun rest hne hnd hch hf ↦ ?_) hPool C h2 hs
  let fl := cycFwd t q π s rest
  have hht : ∀ u v, G.Adj u v → 0 ≤ t u v := fun u v h ↦ (ht_pos u v h).le
  by_cases hpen : (fl rest.length).time < (fl rest.length).minCrit / 2
  · refine ⟨rest.length, List.length_pos_iff.mpr hne, le_rfl, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · have := cycFwd_time_mono hht hch hm.le (t := t) (q := q) (π := π)
      have := cycFwd_minCrit_mono hnd hch hm.le (t := t) (q := q) (π := π)
      linarith
    · have hm0 : m = 0 := by omega
      subst hm0; simp; linarith [hq_pos s]
  · push Not at hpen
    let S := (Finset.range (rest.length + 1)).filter fun m ↦ (fl m).minCrit / 2 ≤ (fl m).time
    have hmem_len : rest.length ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpen⟩
    let k := S.min' ⟨rest.length, hmem_len⟩
    have hkS := S.min'_mem ⟨rest.length, hmem_len⟩
    rw [Finset.mem_filter, Finset.mem_range] at hkS
    have hk0 : k ≠ 0 := fun hk0 ↦ by
      have hk_min : S.min' ⟨rest.length, hmem_len⟩ = 0 := hk0
      rw [hk_min] at hkS
      simp [fl, cycFwd] at hkS; linarith [hq_pos s]
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hkle : k ≤ rest.length := Nat.lt_succ_iff.mp hkS.1
    refine ⟨k, hk1, hkle, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · by_contra hge; push Not at hge
      exact absurd (S.min'_le m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩))
        (by omega)
    · by_cases hm0 : m = 0
      · subst hm0; simp; linarith [hq_pos s]
      · obtain ⟨_, _, _, htot, _, _⟩ :=
          cycFwd_bwd_split ht_symm hne hnd hk1 hkle (t := t) (q := q) (π := π)
        have hqC_f := cycFwd_minCrit_ge hnd hch k (t := t) (q := q) (π := π)
        have hqC_b := cycBwd_minCrit_ge hnd hch (rest.length + 1 - k) (t := t) (q := q) (π := π)
        have hsplit_m : rest.reverse.take (rest.length + 1 - k) =
            rest.reverse.take m ++ (rest.reverse.drop m).take (rest.length + 1 - k - m) := by
          conv_lhs => rw [← Nat.add_sub_cancel' hm.le, List.take_add]
        let suf := (rest.reverse.drop m).take (rest.length + 1 - k - m)
        let pm := rest.reverse.take m
        have hm_ne : pm ≠ [] := List.ne_nil_of_length_pos
          (by simp only [pm, List.length_take, List.length_reverse]; omega)
        have hsuf_ne : suf ≠ [] := List.ne_nil_of_length_pos
          (by simp only [suf, List.length_take, List.length_drop, List.length_reverse]; omega)
        have hrc : (s :: (rest.reverse ++ [s])).IsChain G.Adj := by
          have hr := (List.isChain_reverse.mpr hch).imp fun _ _ h ↦ h.symm
          simpa [List.reverse_append] using hr
        have hch_k : (s :: rest.reverse.take (rest.length + 1 - k)).IsChain G.Adj :=
          hrc.prefix (List.cons_prefix_cons.mpr ⟨rfl,
            (List.take_prefix _ _).trans (List.prefix_append _ _)⟩)
        have hsplit_ch : s :: rest.reverse.take (rest.length + 1 - k) =
            (s :: pm.dropLast) ++ (pm.getLast hm_ne :: suf) := by
          have h_pm : pm = pm.dropLast ++ [pm.getLast hm_ne] :=
            (List.dropLast_append_getLast hm_ne).symm
          rw [hsplit_m]; change s :: (pm ++ suf) = _
          conv_lhs => rw [h_pm]
          simp [List.cons_append, List.append_assoc]
        have hpos_suf : 0 < walkTime t (pm.getLast hm_ne :: suf) :=
          walkTime_pos_of_two_le ht_pos (List.isChain_split.mp (hsplit_ch ▸ hch_k)).2
            (by cases hsuf : suf with | nil => exact absurd hsuf hsuf_ne | cons _ _ => simp)
        have htime_lt : (extendWalk t q π (initialLabel q s) (rest.reverse.take m)).time <
            (cycBwd t q π s rest k).time := by
          simp only [cycBwd, extendWalk_time, initialLabel_time, zero_add, initialLabel_last]
          have hwt := walkTime_append_cons t (s :: pm.dropLast) (pm.getLast hm_ne) suf
          have heq_p : (s :: pm.dropLast) ++ [pm.getLast hm_ne] = s :: pm := by
            rw [List.cons_append, List.dropLast_append_getLast hm_ne]
          have heq_all : (s :: pm.dropLast) ++ (pm.getLast hm_ne :: suf) = s :: (pm ++ suf) := by
            have h_pm : pm = pm.dropLast ++ [pm.getLast hm_ne] :=
              (List.dropLast_append_getLast hm_ne).symm
            conv_rhs => rw [h_pm]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          rw [hsplit_m]; change walkTime t (s :: pm) < walkTime t (s :: (pm ++ suf))
          rw [← heq_all, hwt, heq_p]; linarith
        have hcrit_m : (cycBwd t q π s rest k).minCrit ≤
            (extendWalk t q π (initialLabel q s) (rest.reverse.take m)).minCrit := by
          rw [cycBwd, (cycBwd_valid hnd hch (rest.length + 1 - k)).minCrit_eq,
            (cycBwd_valid hnd hch m).minCrit_eq]
          refine finset_inf'_mono'' (Finset.insert_subset_insert s fun x hx ↦ ?_)
            (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _) q
          rw [extendWalk_tail, initialLabel_tail, List.nil_append, List.mem_toFinset] at hx ⊢
          rw [hsplit_m]; exact List.mem_append_left _ hx
        have hk_ge : (cycFwd t q π s rest k).minCrit / 2 ≤ (cycFwd t q π s rest k).time := hkS.2
        change (cycBwd t q π s rest k).minCrit ≤ _ at hcrit_m
        change _ ≤ (cycBwd t q π s rest k).minCrit at hqC_b
        linarith

/-- **Theorem 2 (`lemma:merge`, non-strict `≤ q/2` under general nonnegative travel times)**. -/
theorem bidirectional_search_complete_le {G : SimpleGraph V} {t : V → V → ℝ}
    (ht_symm : ∀ u v, t u v = t v u) (ht_nonneg : ∀ u v, G.Adj u v → 0 ≤ t u v)
    {q π : V → ℝ} (hq_pos : ∀ i, 0 < q i) {s : V} {Pool : PathLabel V → Prop}
    (hPool : IsBidirDominancePool G t q π s (fun ℓ ↦ ℓ.time ≤ ℓ.minCrit / 2) Pool)
    (C : FeasibleCycle G t q) (h2 : 2 ≤ C.1.nodes.card) (hs : s ∈ C.1.nodes) :
    ∃ (ℓ_a ℓ_b : PathLabel V) (hva : ValidLabel G t q π s ℓ_a)
      (hvb : ValidLabel G t q π s ℓ_b) (hm : CanMerge s ℓ_a ℓ_b),
      Pool ℓ_a ∧ Pool ℓ_b ∧ (mergeLabels hva hvb hm).IsLengthFeasible t q ∧
      reducedCost π (mergeLabels hva hvb hm) ≤ reducedCost π C.1 := by
  refine bidirectional_search_complete_aux ht_symm ht_nonneg hq_pos
    (fun a b hva hvb hdom hcond ↦ by
      have hdom' := dominates_iff.mp hdom
      linarith [hdom'.2.2.1, minCrit_ge_of_subset hva hvb hdom'.2.2.2])
    (fun rest hne hnd hch hf ↦ ?_) hPool C h2 hs
  let fl := cycFwd t q π s rest
  by_cases hpen : (fl rest.length).time ≤ (fl rest.length).minCrit / 2
  · refine ⟨rest.length, List.length_pos_iff.mpr hne, le_rfl, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · have := cycFwd_time_mono ht_nonneg hch hm.le (t := t) (q := q) (π := π)
      have := cycFwd_minCrit_mono hnd hch hm.le (t := t) (q := q) (π := π)
      linarith
    · have hm0 : m = 0 := by omega
      subst hm0; simp; linarith [hq_pos s]
  · push Not at hpen
    let S := (Finset.range (rest.length + 1)).filter fun m ↦ (fl m).minCrit / 2 < (fl m).time
    have hmem_len : rest.length ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpen⟩
    let k := S.min' ⟨rest.length, hmem_len⟩
    have hkS := S.min'_mem ⟨rest.length, hmem_len⟩
    rw [Finset.mem_filter, Finset.mem_range] at hkS
    have hk0 : k ≠ 0 := fun hk0 ↦ by
      have hk_min : S.min' ⟨rest.length, hmem_len⟩ = 0 := hk0
      rw [hk_min] at hkS
      simp [fl, cycFwd] at hkS; linarith [hq_pos s]
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hkle : k ≤ rest.length := Nat.lt_succ_iff.mp hkS.1
    refine ⟨k, hk1, hkle, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · by_contra hlt; push Not at hlt
      exact absurd (S.min'_le m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt⟩))
        (by omega)
    · obtain ⟨_, _, _, htot, _, _⟩ :=
        cycFwd_bwd_split ht_symm hne hnd hk1 hkle (t := t) (q := q) (π := π)
      have hqC_f := cycFwd_minCrit_ge hnd hch k (t := t) (q := q) (π := π)
      have hqC_b := cycBwd_minCrit_ge hnd hch (rest.length + 1 - k) (t := t) (q := q) (π := π)
      have hsplit_m : rest.reverse.take (rest.length + 1 - k) =
          rest.reverse.take m ++ (rest.reverse.drop m).take (rest.length + 1 - k - m) := by
        conv_lhs => rw [← Nat.add_sub_cancel' hm.le, List.take_add]
      have hrc : (s :: (rest.reverse ++ [s])).IsChain G.Adj := by
        have hr := (List.isChain_reverse.mpr hch).imp fun _ _ h ↦ h.symm
        simpa [List.reverse_append] using hr
      have hch_k : (s :: rest.reverse.take (rest.length + 1 - k)).IsChain G.Adj :=
        hrc.prefix (List.cons_prefix_cons.mpr ⟨rfl,
          (List.take_prefix _ _).trans (List.prefix_append _ _)⟩)
      have htime_m : (extendWalk t q π (initialLabel q s) (rest.reverse.take m)).time ≤
          (cycBwd t q π s rest k).time := by
        simp only [cycBwd, extendWalk_time, initialLabel_time, zero_add, initialLabel_last]
        rw [hsplit_m]; exact walkTime_take_le ht_nonneg s _ _ (hsplit_m ▸ hch_k)
      have hcrit_m : (cycBwd t q π s rest k).minCrit ≤
          (extendWalk t q π (initialLabel q s) (rest.reverse.take m)).minCrit := by
        rw [cycBwd, (cycBwd_valid hnd hch (rest.length + 1 - k)).minCrit_eq,
          (cycBwd_valid hnd hch m).minCrit_eq]
        refine finset_inf'_mono'' (Finset.insert_subset_insert s fun x hx ↦ ?_)
          (Finset.insert_nonempty _ _) (Finset.insert_nonempty _ _) q
        rw [extendWalk_tail, initialLabel_tail, List.nil_append, List.mem_toFinset] at hx ⊢
        rw [hsplit_m]; exact List.mem_append_left _ hx
      have hk_gt : (cycFwd t q π s rest k).minCrit / 2 < (cycFwd t q π s rest k).time := hkS.2
      change (cycBwd t q π s rest k).minCrit ≤ _ at hcrit_m
      change _ ≤ (cycBwd t q π s rest k).minCrit at hqC_b
      linarith

/-- Counterexample showing strict `< q/2` fails when `t = 0` edges exist (`t(0,1)=t(3,0)=5`,
`t(1,2)=t(2,3)=0`, `q ≡ 10`, `π ≡ 1`). -/
theorem bidir_strict_lt_unsound_of_zero_edge :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (t : V → V → ℝ)
      (q π : V → ℝ) (s : V) (C : FeasibleCycle G t q),
      (∀ u v, t u v = t v u) ∧ (∀ u v, G.Adj u v → 0 ≤ t u v) ∧ (∀ i, 0 < q i) ∧
      2 ≤ C.1.nodes.card ∧ s ∈ C.1.nodes ∧
      ∀ ℓ_a ℓ_b, BidirGenerated G t q π s (fun ℓ ↦ ℓ.time < ℓ.minCrit / 2) ℓ_a →
        BidirGenerated G t q π s (fun ℓ ↦ ℓ.time < ℓ.minCrit / 2) ℓ_b →
        ∀ (hva : ValidLabel G t q π s ℓ_a) (hvb : ValidLabel G t q π s ℓ_b)
          (hm : CanMerge s ℓ_a ℓ_b),
          reducedCost π C.1 < reducedCost π (mergeLabels hva hvb hm) := by
  let t : Fin 4 → Fin 4 → ℝ := fun u v ↦
    if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) then 5 else 0
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3)
      symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h | h | h | h <;> simp [h]⟩
      loopless := ⟨fun u h ↦ by match u with | 0 | 1 | 2 | 3 => simp at h⟩ }
  let q : Fin 4 → ℝ := fun _ ↦ 10; let π : Fin 4 → ℝ := fun _ ↦ 1
  let pc : PreCycle G := ⟨[0, 1, 2, 3], by simp, by decide, fun _ ⟨k, hk⟩ ↦ by
    match k with | 0 | 1 | 2 | 3 => simp [G] | k + 4 => simp at hk⟩
  have hfeas : (ElementaryCycle.mk pc).IsLengthFeasible t q := by
    rw [ElementaryCycle.isLengthFeasible_iff, ElementaryCycle.travelTime_mk_of_symm
      (fun u v ↦ by dsimp [t]; split_ifs <;> first | rfl | omega)]
    rw [ite_eq_right_iff.mpr (by decide)]; dsimp [pc]; rw [Fin.sum_univ_four]
    have hq4 : (ElementaryCycle.mk pc).critTime q = 10 := by
      apply le_antisymm
        ((ElementaryCycle.critTime_le_of_mem q (i := 0) (by simp [pc])).trans_eq rfl)
      rw [ElementaryCycle.le_critTime_iff]; intro x _; rfl
    rw [hq4]; norm_num [t]
  have hgen : ∀ ℓ, BidirGenerated G t q π 0 (fun ℓ ↦ ℓ.time < ℓ.minCrit / 2) ℓ →
      ℓ = initialLabel q 0 ∨ ℓ = extendLabel t q π (initialLabel q 0) 1 ∨
        ℓ = extendLabel t q π (initialLabel q 0) 3 := by
    intro ℓ h; induction h with
    | init _ => exact Or.inl rfl
    | @step ℓ j _ hcond _ hadj _ _ ih =>
      rcases ih with rfl | rfl | rfl
      · rcases j with ⟨j, hj⟩; match j with
        | 0 => simp [G] at hadj | 1 => exact Or.inr (Or.inl rfl)
        | 2 => simp [G] at hadj | 3 => exact Or.inr (Or.inr rfl)
      · simp only [extendLabel_time, extendLabel_minCrit, initialLabel_time, initialLabel_last,
          initialLabel_minCrit, q, t] at hcond; norm_num at hcond
      · simp only [extendLabel_time, extendLabel_minCrit, initialLabel_time, initialLabel_last,
          initialLabel_minCrit, q, t] at hcond; norm_num at hcond
  refine ⟨Fin 4, inferInstance, inferInstance, G, t, q, π, 0, ⟨ElementaryCycle.mk pc, hfeas⟩,
    (fun u v ↦ by dsimp [t]; split_ifs <;> first | rfl | omega),
    (fun u v _ ↦ by dsimp [t]; split_ifs <;> norm_num), (fun _ ↦ by norm_num [q]),
    (by rw [ElementaryCycle.card_nodes_mk]; decide), (by simp [pc]),
    fun ℓ_a ℓ_b ha hb hva hvb hm ↦ ?_⟩
  have hrcC : reducedCost π (ElementaryCycle.mk pc) = -3 := by
    rw [reducedCost_apply, ElementaryCycle.nodes_mk]
    have : pc.verts.toFinset = Finset.univ := by
      ext x; rcases x with ⟨x, hx⟩; match x with | 0 | 1 | 2 | 3 => simp [pc]
    rw [this]; norm_num [π]
  rw [reducedCost_mergeLabels hva hvb hm, hrcC]
  rcases hgen ℓ_a ha with rfl | rfl | rfl <;> rcases hgen ℓ_b hb with rfl | rfl | rfl <;>
    simp only [canMerge_iff, initialLabel_last, extendLabel_last, initialLabel_redCost,
      extendLabel_redCost, π] at hm ⊢
  all_goals first | (norm_num at hm; done) | norm_num

end DecBidir
end BidirectionalSearch

end Papers.arxiv_2607_15837
