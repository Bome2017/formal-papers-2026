module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vanessa Dan and Alexis Metz-Donnadieu,
   "Probabilistic counting of labelled trees with prescribed vertical edge profile",
   arXiv:2611.12525 (v1), https://arxiv.org/abs/2611.12525v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2611_12525.PathProbabilities
public import Papers.arxiv_2611_12525.CayleyFiber
public import Papers.arxiv_2611_12525.EnumerationModels

import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Enumeration of $\mathcal{S}$-Embedded $\mathcal{A}$-ary, Plane, $d$-ary, and Cayley Trees

This module formalizes Section 2.4.1 and Section 5 (parts 1–2) of `arXiv:2611.12525v1` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Common bridge lemmas**: `treeDegFact_eq_treeOutDegFactProd`, `hasEdgeProfile_iff_delta`,
   `tsum_profile_eq_sum_outEdgeCount`, `tsum_profile_add_one_eq_sum_vertexCount`,
   `prod_factorial_profile_eq`, and `bgwLaw_profile_prob_eq_tsum`.
2. **Theorem `\ref{theorem_embeded}` (`\eqref{EnumAary}`, `\eqref{EnumCayley}`)**:
   - `card_sEmbeddedAaryTrees_eq`: exact enumeration of $\mathcal{S}$-embedded $\mathcal{A}$-ary
     trees with prescribed vertical edge profile `x`.
   - `card_sEmbeddedCayleyTrees_eq`: exact enumeration of $\mathcal{S}$-embedded rooted Cayley
     trees with prescribed vertical edge profile `x`.
3. **Corollary `\ref{corollaryPlanedAry}` (`\eqref{EnumPlane}`, `\eqref{Enumdary}`)**:
   - `card_sEmbeddedPlaneTrees_eq`: exact enumeration of $\mathcal{S}$-embedded plane trees.
   - `card_sEmbeddedDAryTrees_eq`, `isEmpty_sEmbeddedDAryTrees_of_not_dvd`,
     `card_sEmbeddedDAryTrees_eq_zero`: exact enumeration and emptiness criterion for
     $\mathcal{S}$-embedded $d$-ary trees.
4. **Non-vacuity concrete example (`figureEnumPlane_card_eq_twelve`)**: verifies all twelve
   $\{-1, 1\}$-embedded plane trees with the vertical edge profile of Figure `\ref{EnumPlane}`.
-/

public section

namespace Papers.arxiv_2611_12525

open Finset
open scoped BigOperators ENNReal

/-! ### 1. Common profile and tree-degree bridge lemmas -/

/-- `treeDegFact` and `treeOutDegFactProd` agree on all `OrderedTree ℤ`. -/
theorem treeDegFact_eq_treeOutDegFactProd (t : OrderedTree ℤ) :
    treeDegFact t = treeOutDegFactProd t := by
  induction t using OrderedTree.ind with
  | node l cs ih =>
    rw [treeDegFact_node, treeOutDegFactProd_node]
    congr 1
    exact congrArg List.prod (List.map_congr_left ih)

/-- On a well-labelled tree, `HasEdgeProfile x t.1` reduces to edge-count agreement on pairs
with `|j - i| ≤ 1` whenever `x` vanishes for `1 < |j - i|`. -/
theorem hasEdgeProfile_iff_delta (x : ℤ → ℤ → ℕ)
    (hxΔ : ∀ i j : ℤ, 1 < |j - i| → x i j = 0) (t : WellLabelledTree 0) :
    HasEdgeProfile x t.1 ↔ ∀ i j : ℤ, |j - i| ≤ 1 → edgeCount i j t.1 = x i j := by
  constructor
  · intro h i j _
    exact h i j
  · intro h i j
    by_cases hij : |j - i| ≤ 1
    · exact h i j hij
    · have hlt : 1 < |j - i| := lt_of_not_ge hij
      have hwt : IsWellIncrement t.1 := ((isWellLabelled_iff 0 t.1).mp t.2).2
      have huniv : HasStepIncrements Set.univ t.1 := (hasStepIncrements_univ_iff t.1).mpr hwt
      have h0 : edgeCount i j t.1 = 0 :=
        edgeCount_eq_zero_of_notMem_steps huniv fun s _ heq ↦ by
          have hs : |s.1| ≤ 1 := (step_mem_iff s.1).mp s.2
          rw [← heq] at hs
          omega
      rw [h0, hxΔ i j hlt]

theorem hxΔ_of_hxS {S : Set Step} {x : ℤ → ℤ → ℕ}
    (hxS : ∀ i j : ℤ, (∀ s ∈ S, j - i ≠ (s : ℤ)) → x i j = 0) :
    ∀ i j : ℤ, 1 < |j - i| → x i j = 0 := fun i j hij ↦
  hxS i j fun s _ heq ↦ by
    have hs : |s.1| ≤ 1 := (step_mem_iff s.1).mp s.2
    rw [← heq] at hs
    omega

theorem step_cond_of_hxS {S : Finset Step} {x : ℤ → ℤ → ℕ}
    (hxS : ∀ i j : ℤ, (∀ s ∈ S, j - i ≠ (s : ℤ)) → x i j = 0) (k : ℤ) :
    (0 < x k (k - 1) → stepNegOne ∈ S) ∧
      (0 < x k k → stepZero ∈ S) ∧
      (0 < x k (k + 1) → stepPosOne ∈ S) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro hpos <;> by_contra hnot
  · have h0 : x k (k - 1) = 0 := hxS k (k - 1) fun s hs heq ↦ by
      have hseq : s = stepNegOne := Subtype.ext (by rw [stepNegOne_val]; omega)
      exact hnot (hseq ▸ hs)
    omega
  · have h0 : x k k = 0 := hxS k k fun s hs heq ↦ by
      have hseq : s = stepZero := Subtype.ext (by rw [stepZero_val]; omega)
      exact hnot (hseq ▸ hs)
    omega
  · have h0 : x k (k + 1) = 0 := hxS k (k + 1) fun s hs heq ↦ by
      have hseq : s = stepPosOne := Subtype.ext (by rw [stepPosOne_val]; omega)
      exact hnot (hseq ▸ hs)
    omega

private theorem profile_activeLevel_bounds (x : ℤ → ℤ → ℕ)
    (hfin : {p : ℤ × ℤ | x p.1 p.2 ≠ 0}.Finite)
    (hpos_src : ∀ i j : ℤ, 0 < x i j → 0 < levelVertexCount x i) :
    0 ≤ maxActiveLevel x ∧ minActiveLevel x ≤ 0 ∧
      0 < levelVertexCount x (maxActiveLevel x) ∧
      0 < levelVertexCount x (minActiveLevel x) ∧
      (∀ k : ℤ, maxActiveLevel x < k →
        levelVertexCount x k = 0 ∧ ∀ j : ℤ, x k j = 0) ∧
      (∀ k : ℤ, k < minActiveLevel x →
        levelVertexCount x k = 0 ∧ ∀ j : ℤ, x k j = 0) ∧
      x (maxActiveLevel x) (maxActiveLevel x + 1) = 0 ∧
      x (minActiveLevel x) (minActiveLevel x - 1) = 0 := by
  have hfin_pos : {k : ℤ | 0 ≤ k ∧ 0 < levelVertexCount x k}.Finite := by
    refine Set.Finite.subset (Set.Finite.union (Set.finite_singleton 0)
      (hfin.image (fun p : ℤ × ℤ ↦ p.2))) fun k hk ↦ ?_
    rcases hk with ⟨_, hlt⟩
    rw [levelVertexCount_def] at hlt
    by_cases hk0 : k = 0
    · exact Or.inl hk0
    · right
      simp only [hk0, ↓reduceIte, zero_add] at hlt
      rcases (by omega : 0 < x (k - 1) k ∨ 0 < x k k ∨ 0 < x (k + 1) k) with h | h | h
      · exact ⟨(k - 1, k), h.ne', rfl⟩
      · exact ⟨(k, k), h.ne', rfl⟩
      · exact ⟨(k + 1, k), h.ne', rfl⟩
  have hfin_neg : {k : ℤ | k ≤ 0 ∧ 0 < levelVertexCount x k}.Finite := by
    refine Set.Finite.subset (Set.Finite.union (Set.finite_singleton 0)
      (hfin.image (fun p : ℤ × ℤ ↦ p.2))) fun k hk ↦ ?_
    rcases hk with ⟨_, hlt⟩
    rw [levelVertexCount_def] at hlt
    by_cases hk0 : k = 0
    · exact Or.inl hk0
    · right
      simp only [hk0, ↓reduceIte, zero_add] at hlt
      rcases (by omega : 0 < x (k - 1) k ∨ 0 < x k k ∨ 0 < x (k + 1) k) with h | h | h
      · exact ⟨(k - 1, k), h.ne', rfl⟩
      · exact ⟨(k, k), h.ne', rfl⟩
      · exact ⟨(k + 1, k), h.ne', rfl⟩
  have h0_pos : (0 : ℤ) ∈ {k : ℤ | 0 ≤ k ∧ 0 < levelVertexCount x k} :=
    ⟨le_rfl, by rw [levelVertexCount_def]; simp⟩
  have h0_neg : (0 : ℤ) ∈ {k : ℤ | k ≤ 0 ∧ 0 < levelVertexCount x k} :=
    ⟨le_rfl, by rw [levelVertexCount_def]; simp⟩
  have hbdd_above : BddAbove {k : ℤ | 0 ≤ k ∧ 0 < levelVertexCount x k} := hfin_pos.bddAbove
  have hbdd_below : BddBelow {k : ℤ | k ≤ 0 ∧ 0 < levelVertexCount x k} := hfin_neg.bddBelow
  have hmax_mem : maxActiveLevel x ∈ {k : ℤ | 0 ≤ k ∧ 0 < levelVertexCount x k} := by
    rw [maxActiveLevel_def]; exact Int.csSup_mem ⟨0, h0_pos⟩ hbdd_above
  have hmin_mem : minActiveLevel x ∈ {k : ℤ | k ≤ 0 ∧ 0 < levelVertexCount x k} := by
    rw [minActiveLevel_def]; exact Int.csInf_mem ⟨0, h0_neg⟩ hbdd_below
  have hgt_max : ∀ k : ℤ, maxActiveLevel x < k →
      levelVertexCount x k = 0 ∧ ∀ j : ℤ, x k j = 0 := by
    intro k hk
    have hnk0 : levelVertexCount x k = 0 := by
      by_contra hne
      have hmem : k ∈ {k : ℤ | 0 ≤ k ∧ 0 < levelVertexCount x k} :=
        ⟨by linarith [hmax_mem.1], Nat.pos_of_ne_zero hne⟩
      have hle : k ≤ maxActiveLevel x := by
        rw [maxActiveLevel_def]; exact le_csSup hbdd_above hmem
      omega
    refine ⟨hnk0, fun j ↦ ?_⟩
    by_contra hne
    have := hpos_src k j (Nat.pos_of_ne_zero hne)
    omega
  have hlt_min : ∀ k : ℤ, k < minActiveLevel x →
      levelVertexCount x k = 0 ∧ ∀ j : ℤ, x k j = 0 := by
    intro k hk
    have hnk0 : levelVertexCount x k = 0 := by
      by_contra hne
      have hmem : k ∈ {k : ℤ | k ≤ 0 ∧ 0 < levelVertexCount x k} :=
        ⟨by linarith [hmin_mem.1], Nat.pos_of_ne_zero hne⟩
      have hle : minActiveLevel x ≤ k := by
        rw [minActiveLevel_def]; exact csInf_le hbdd_below hmem
      omega
    refine ⟨hnk0, fun j ↦ ?_⟩
    by_contra hne
    have := hpos_src k j (Nat.pos_of_ne_zero hne)
    omega
  have hmax_top : x (maxActiveLevel x) (maxActiveLevel x + 1) = 0 := by
    have h0 := (hgt_max (maxActiveLevel x + 1) (by omega)).1
    rw [levelVertexCount_def] at h0
    simp only [add_sub_cancel_right] at h0
    omega
  have hmin_bot : x (minActiveLevel x) (minActiveLevel x - 1) = 0 := by
    have h0 := (hlt_min (minActiveLevel x - 1) (by omega)).1
    rw [levelVertexCount_def] at h0
    simp only [sub_add_cancel] at h0
    omega
  exact ⟨hmax_mem.1, hmin_mem.1, hmax_mem.2, hmin_mem.2, hgt_max, hlt_min, hmax_top, hmin_bot⟩

private noncomputable def profileBox (x : ℤ → ℤ → ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (minActiveLevel x) (maxActiveLevel x)).biUnion fun k ↦
    ({(k, k - 1), (k, k), (k, k + 1)} : Finset (ℤ × ℤ))

private theorem subset_profileBox (x : ℤ → ℤ → ℕ)
    (hfin : {p : ℤ × ℤ | x p.1 p.2 ≠ 0}.Finite)
    (hxΔ : ∀ i j : ℤ, 1 < |j - i| → x i j = 0)
    (hpos_src : ∀ i j : ℤ, 0 < x i j → 0 < levelVertexCount x i) :
    hfin.toFinset ⊆ profileBox x := by
  have hb := profile_activeLevel_bounds x hfin hpos_src
  intro ⟨i, j⟩ hp
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp
  have hij : |j - i| ≤ 1 := by
    by_contra hnot
    exact hp (hxΔ i j (lt_of_not_ge hnot))
  have hi_lo : minActiveLevel x ≤ i := by
    by_contra hlt
    exact hp ((hb.2.2.2.2.2.1 i (lt_of_not_ge hlt)).2 j)
  have hi_hi : i ≤ maxActiveLevel x := by
    by_contra hgt
    exact hp ((hb.2.2.2.2.1 i (lt_of_not_ge hgt)).2 j)
  rw [profileBox, Finset.mem_biUnion]
  refine ⟨i, Finset.mem_Icc.mpr ⟨hi_lo, hi_hi⟩, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and]
  rcases abs_le.mp hij with ⟨h1, h2⟩
  omega

private theorem profileBox_sum {β : Type*} [AddCommMonoid β]
    (x : ℤ → ℤ → ℕ) (f : ℕ → β) :
    ∑ p ∈ profileBox x, f (x p.1 p.2) =
      ∑ k ∈ Finset.Icc (minActiveLevel x) (maxActiveLevel x),
        (f (x k (k - 1)) + f (x k k) + f (x k (k + 1))) := by
  rw [profileBox, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : (k, k - 1) ∉ ({(k, k), (k, k + 1)} : Finset (ℤ × ℤ)) := by
      simp [Prod.mk.injEq]; omega
    have h2 : (k, k) ∉ ({(k, k + 1)} : Finset (ℤ × ℤ)) := by
      simp [Prod.mk.injEq]
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton, add_assoc]
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
    rcases hp1 with rfl | rfl | rfl <;> rcases hp2 with h | h | h <;>
      exact hne (congrArg Prod.fst h)

private theorem profileBox_prod {β : Type*} [CommMonoid β]
    (x : ℤ → ℤ → ℕ) (f : ℕ → β) :
    ∏ p ∈ profileBox x, f (x p.1 p.2) =
      ∏ k ∈ Finset.Icc (minActiveLevel x) (maxActiveLevel x),
        (f (x k (k - 1)) * f (x k k) * f (x k (k + 1))) := by
  rw [profileBox, Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    have h1 : (k, k - 1) ∉ ({(k, k), (k, k + 1)} : Finset (ℤ × ℤ)) := by
      simp [Prod.mk.injEq]; omega
    have h2 : (k, k) ∉ ({(k, k + 1)} : Finset (ℤ × ℤ)) := by
      simp [Prod.mk.injEq]
    rw [Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_singleton, mul_assoc]
  · intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
    rcases hp1 with rfl | rfl | rfl <;> rcases hp2 with h | h | h <;>
      exact hne (congrArg Prod.fst h)

/-- Total edge count `∑' p, x p.1 p.2` equals the sum of `levelOutEdgeCount x k` across
`minActiveLevel x ≤ k ≤ maxActiveLevel x`. -/
theorem tsum_profile_eq_sum_outEdgeCount (x : ℤ → ℤ → ℕ)
    (hfin : {p : ℤ × ℤ | x p.1 p.2 ≠ 0}.Finite)
    (hxΔ : ∀ i j : ℤ, 1 < |j - i| → x i j = 0)
    (hpos_src : ∀ i j : ℤ, 0 < x i j → 0 < levelVertexCount x i) :
    ∑' p : ℤ × ℤ, x p.1 p.2 =
      ∑ k ∈ Finset.Icc (minActiveLevel x) (maxActiveLevel x), levelOutEdgeCount x k := by
  have hsub := subset_profileBox x hfin hxΔ hpos_src
  rw [tsum_eq_sum (s := profileBox x)]
  · simpa only [id_eq] using (profileBox_sum x id).trans (Finset.sum_congr rfl fun k _ ↦ by
      rw [levelOutEdgeCount_def]; rfl)
  · intro p hp
    by_contra hne
    exact hp (hsub (hfin.mem_toFinset.mpr hne))

/-- `(∑' p, x p.1 p.2) + 1` equals the sum of `levelVertexCount x k` across
`minActiveLevel x ≤ k ≤ maxActiveLevel x`. -/
theorem tsum_profile_add_one_eq_sum_vertexCount (x : ℤ → ℤ → ℕ)
    (hfin : {p : ℤ × ℤ | x p.1 p.2 ≠ 0}.Finite)
    (hxΔ : ∀ i j : ℤ, 1 < |j - i| → x i j = 0)
    (hpos_src : ∀ i j : ℤ, 0 < x i j → 0 < levelVertexCount x i) :
    (∑' p : ℤ × ℤ, x p.1 p.2) + 1 =
      ∑ k ∈ Finset.Icc (minActiveLevel x) (maxActiveLevel x), levelVertexCount x k := by
  have hb := profile_activeLevel_bounds x hfin hpos_src
  rcases hb with ⟨hmax0, hmin0, _, _, hgt_max, hlt_min, hmax_top, hmin_bot⟩
  let I := Finset.Icc (minActiveLevel x) (maxActiveLevel x)
  have h0_mem : (0 : ℤ) ∈ I := Finset.mem_Icc.mpr ⟨hmin0, hmax0⟩
  have hsum_ind : (∑ k ∈ I, if k = 0 then (1 : ℕ) else 0) = 1 := by
    simp [h0_mem]
  have hshift_up :
      (∑ k ∈ I, x (k - 1) k) = ∑ k ∈ I, x k (k + 1) := by
    have h1 : (∑ k ∈ I, x (k - 1) k) =
        ∑ k ∈ Finset.Icc (minActiveLevel x) (maxActiveLevel x + 1), x (k - 1) k := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun k hk hnot ↦ ?_
      simp only [I, Finset.mem_Icc] at hk hnot
      have hkeq : k = maxActiveLevel x + 1 := by omega
      subst hkeq
      simpa using hmax_top
    have h2 :
        (∑ k ∈ Finset.Icc (minActiveLevel x) (maxActiveLevel x + 1), x (k - 1) k) =
          ∑ j ∈ Finset.Icc (minActiveLevel x - 1) (maxActiveLevel x), x j (j + 1) := by
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ _ k₂ _ heq; omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k _; simp [sub_add_cancel]
    have h3 : (∑ j ∈ I, x j (j + 1)) =
        ∑ j ∈ Finset.Icc (minActiveLevel x - 1) (maxActiveLevel x), x j (j + 1) := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega)) fun j hj hnot ↦ ?_
      simp only [I, Finset.mem_Icc] at hj hnot
      exact (hlt_min j (by omega)).2 (j + 1)
    exact h1.trans (h2.trans h3.symm)
  have hshift_down :
      (∑ k ∈ I, x (k + 1) k) = ∑ k ∈ I, x k (k - 1) := by
    have h1 : (∑ k ∈ I, x (k + 1) k) =
        ∑ k ∈ Finset.Icc (minActiveLevel x - 1) (maxActiveLevel x), x (k + 1) k := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega)) fun k hk hnot ↦ ?_
      simp only [I, Finset.mem_Icc] at hk hnot
      have hkeq : k = minActiveLevel x - 1 := by omega
      subst hkeq
      simpa using hmin_bot
    have h2 :
        (∑ k ∈ Finset.Icc (minActiveLevel x - 1) (maxActiveLevel x), x (k + 1) k) =
          ∑ j ∈ Finset.Icc (minActiveLevel x) (maxActiveLevel x + 1), x j (j - 1) := by
      refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ _ k₂ _ heq; omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k _; simp [add_sub_cancel_right]
    have h3 : (∑ j ∈ I, x j (j - 1)) =
        ∑ j ∈ Finset.Icc (minActiveLevel x) (maxActiveLevel x + 1), x j (j - 1) := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun j hj hnot ↦ ?_
      simp only [I, Finset.mem_Icc] at hj hnot
      exact (hgt_max j (by omega)).2 (j - 1)
    exact h1.trans (h2.trans h3.symm)
  rw [tsum_profile_eq_sum_outEdgeCount x hfin hxΔ hpos_src]
  have hL : (∑ k ∈ I, levelOutEdgeCount x k) + 1 =
      1 + (∑ k ∈ I, x k (k - 1)) + (∑ k ∈ I, x k k) + ∑ k ∈ I, x k (k + 1) := by
    simp only [levelOutEdgeCount_def, Finset.sum_add_distrib]; omega
  have hR : ∑ k ∈ I, levelVertexCount x k =
      (∑ k ∈ I, if k = 0 then (1 : ℕ) else 0) + (∑ k ∈ I, x (k - 1) k) +
        (∑ k ∈ I, x k k) + ∑ k ∈ I, x (k + 1) k := by
    simp only [levelVertexCount_def, Finset.sum_add_distrib]
  rw [hL, hR, hsum_ind, hshift_up, hshift_down]; omega

/-- Product of `x p.1 p.2 !` over the finite support `hfin.toFinset` splits by source level
`minActiveLevel x ≤ k ≤ maxActiveLevel x`. -/
theorem prod_factorial_profile_eq (x : ℤ → ℤ → ℕ)
    (hfin : {p : ℤ × ℤ | x p.1 p.2 ≠ 0}.Finite)
    (hxΔ : ∀ i j : ℤ, 1 < |j - i| → x i j = 0)
    (hpos_src : ∀ i j : ℤ, 0 < x i j → 0 < levelVertexCount x i) :
    (∏ p ∈ hfin.toFinset, ((x p.1 p.2).factorial : ℝ≥0∞)) =
      ∏ k ∈ Finset.Icc (minActiveLevel x) (maxActiveLevel x),
        ((x k (k - 1)).factorial * (x k k).factorial * (x k (k + 1)).factorial : ℝ≥0∞) := by
  have hsub := subset_profileBox x hfin hxΔ hpos_src
  have h1 :
      (∏ p ∈ hfin.toFinset, ((x p.1 p.2).factorial : ℝ≥0∞)) =
        ∏ p ∈ profileBox x, ((x p.1 p.2).factorial : ℝ≥0∞) := by
    refine Finset.prod_subset hsub fun p _ hpnot ↦ ?_
    have h0 : x p.1 p.2 = 0 := by
      by_contra hne
      exact hpnot (hfin.mem_toFinset.mpr hne)
    simp [h0]
  rw [h1, profileBox_prod x (fun n ↦ (n.factorial : ℝ≥0∞))]

/-- Expresses the `bgwLaw` outer measure of `{t | HasEdgeProfile x t.1}` as a finite `tsum`
over `{t : WellLabelledTree 0 // HasEdgeProfile x t.1}`. -/
theorem bgwLaw_profile_prob_eq_tsum (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    (x : ℤ → ℤ → ℕ) :
    (bgwLaw ξ η hξ₁ hξm 0).toOuterMeasure {t | HasEdgeProfile x t.1} =
      ∑' t : {t : WellLabelledTree 0 // HasEdgeProfile x t.1},
        (bgwLaw ξ η hξ₁ hξm 0) t.1 := by
  rw [PMF.toOuterMeasure_apply]
  exact (tsum_subtype {t : WellLabelledTree 0 | HasEdgeProfile x t.1}
    (bgwLaw ξ η hξ₁ hξm 0)).symm

private theorem finite_wellLabelledTree_hasEdgeProfile (x : ℤ → ℤ → ℕ) :
    Finite {t : WellLabelledTree 0 // HasEdgeProfile x t.1} := by
  let N := ∑' p : ℤ × ℤ, x p.1 p.2
  let _ : Finite {t : WellLabelledTree 0 // numVertices t.1 = N + 1} :=
    finite_wellLabelledTree_numVertices 0 (N + 1)
  exact Finite.of_injective
    (fun t : {t : WellLabelledTree 0 // HasEdgeProfile x t.1} ↦
      (⟨t.1, numVertices_eq_of_hasEdgeProfile t.2⟩ :
        {t : WellLabelledTree 0 // numVertices t.1 = N + 1}))
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦
      Subtype.ext
        (congrArg (fun z : {t : WellLabelledTree 0 // numVertices t.1 = N + 1} ↦ z.1) h)

private theorem bgwLaw_profile_eq_vertical_prob
    (ξ : PMF ℕ) (η : ∀ k : ℕ, PMF (Fin k → Step))
    (hξ₁ : ξ 1 < 1) (hξm : ∑' k : ℕ, (k : ℝ≥0∞) * ξ k ≤ 1)
    (x : ℤ → ℤ → ℕ) (hfin : {p : ℤ × ℤ | x p.1 p.2 ≠ 0}.Finite)
    (hxΔ : ∀ i j : ℤ, 1 < |j - i| → x i j = 0)
    (hpos_src : ∀ i j : ℤ, 0 < x i j → 0 < levelVertexCount x i)
    (hcont : ∀ k : ℤ,
      minActiveLevel x ≤ k → k ≤ maxActiveLevel x → 0 < levelVertexCount x k) :
    (∑' t : {t : WellLabelledTree 0 // HasEdgeProfile x t.1},
        (bgwLaw ξ η hξ₁ hξm 0) t.1) =
      (∏ k ∈ Finset.Icc (minActiveLevel x) (maxActiveLevel x),
          (1 / (levelVertexCount x k : ℝ≥0∞)) *
            pmfConvPower (etaStarPMF ξ η) (levelVertexCount x k)
              (x k (k - 1), x k k, x k (k + 1))) *
        (∏ k ∈ Finset.Icc (1 : ℤ) (maxActiveLevel x), (x (k - 1) k : ℝ≥0∞)) *
        (∏ k ∈ Finset.Icc (minActiveLevel x) (-1 : ℤ), (x (k + 1) k : ℝ≥0∞)) := by
  rw [← bgwLaw_profile_prob_eq_tsum ξ η hξ₁ hξm x]
  have hset :
      ({t : WellLabelledTree 0 | HasEdgeProfile x t.1} : Set (WellLabelledTree 0)) =
        {t : WellLabelledTree 0 |
          ∀ i j : ℤ, |j - i| ≤ 1 → edgeCount i j t.1 = x i j} := by
    ext t; exact hasEdgeProfile_iff_delta x hxΔ t
  rw [hset]
  exact bgwLaw_vertical_profile_prob ξ η hξ₁ hξm x hfin hxΔ
    (fun i j _ h ↦ hpos_src i j h) hcont

/-! ### 2. Theorem `\ref{theorem_embeded}`: $\mathcal{A}$-ary and Cayley Enumeration -/

/-- **Theorem `\ref{theorem_embeded}` Part 1 (`\eqref{EnumAary}`)**: exact cardinality of
$\mathcal{S}$-embedded $\mathcal{A}$-ary trees with vertical edge profile `x`. -/
theorem card_sEmbeddedAaryTrees_eq (S : Finset Step) (hS : S.Nonempty)
    (A : Set ℕ) (hA0 : 0 ∈ A) (_hAne : A ≠ {0}) (x : ℤ → ℤ → ℕ)
    (hfin : {p : ℤ × ℤ | x p.1 p.2 ≠ 0}.Finite)
    (hxS : ∀ i j : ℤ, (∀ s ∈ S, j - i ≠ (s : ℤ)) → x i j = 0)
    (hpos_src : ∀ i j : ℤ, 0 < x i j → 0 < levelVertexCount x i)
    (hcont : ∀ k : ℤ,
      minActiveLevel x ≤ k → k ≤ maxActiveLevel x → 0 < levelVertexCount x k) :
    (Nat.card (SEmbeddedAaryTrees (S : Set Step) A x) : ℝ) =
      ((∏ k ∈ Finset.Icc 1 (maxActiveLevel x), (x (k - 1) k : ℝ)) *
        (∏ k ∈ Finset.Icc (minActiveLevel x) (-1), (x (k + 1) k : ℝ)) /
        ∏ p ∈ hfin.toFinset, ((x p.1 p.2).factorial : ℝ)) *
      ∏ k ∈ Finset.Icc (minActiveLevel x) (maxActiveLevel x),
        (((levelOutEdgeCount x k).factorial : ℝ) / (levelVertexCount x k : ℝ)) *
          (countOrderedSum A (levelVertexCount x k) (levelOutEdgeCount x k) : ℝ) := by
  classical
  let N := ∑' p : ℤ × ℤ, x p.1 p.2
  let I := Finset.Icc (minActiveLevel x) (maxActiveLevel x)
  have hxΔ : ∀ i j : ℤ, 1 < |j - i| → x i j = 0 := hxΔ_of_hxS hxS
  have hsum_k : N = ∑ k ∈ I, levelOutEdgeCount x k :=
    tsum_profile_eq_sum_outEdgeCount x hfin hxΔ hpos_src
  have hsum_n : N + 1 = ∑ k ∈ I, levelVertexCount x k :=
    tsum_profile_add_one_eq_sum_vertexCount x hfin hxΔ hpos_src
  have hfact_prod := prod_factorial_profile_eq x hfin hxΔ hpos_src
  let C : ℝ≥0∞ :=
    (S.card : ℝ≥0∞)⁻¹ ^ N * (aaryNorm A)⁻¹ ^ (N + 1) * (2 : ℝ≥0∞)⁻¹ ^ N
  have hC_ne0 : C ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_)) (pow_ne_zero _ ?_)
    · exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    · exact ENNReal.inv_ne_zero.mpr (aaryNorm_ne_top A)
    · exact ENNReal.inv_ne_zero.mpr (by norm_num)
  have hC_neTop : C ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ?_) (ENNReal.pow_ne_top ?_))
      (ENNReal.pow_ne_top ?_)
    · exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hS.card_pos.ne')
    · exact ENNReal.inv_ne_top.mpr (aaryNorm_ne_zero A hA0)
    · norm_num
  let _ : Finite {t : WellLabelledTree 0 // HasEdgeProfile x t.1} :=
    finite_wellLabelledTree_hasEdgeProfile x
  let _ : Fintype {t : WellLabelledTree 0 // HasEdgeProfile x t.1} := Fintype.ofFinite _
  let _ : Finite (SEmbeddedAaryTrees (S : Set Step) A x) :=
    finite_sEmbeddedAaryTrees (S : Set Step) A x
  let _ : Fintype (SEmbeddedAaryTrees (S : Set Step) A x) := Fintype.ofFinite _
  have hlhs_tsum :
      (∑' t : {t : WellLabelledTree 0 // HasEdgeProfile x t.1},
          (bgwLaw (aaryXi A hA0) (unifStepEta S hS)
            (aaryXi_one_lt_one A hA0) (aaryXi_mean_le_one A hA0) 0) t.1) =
        (Nat.card (SEmbeddedAaryTrees (S : Set Step) A x) : ℝ≥0∞) * C := by
    let e : {t : {t : WellLabelledTree 0 // HasEdgeProfile x t.1} // AllOutDegIn A t.1.1} ≃
        SEmbeddedAaryTrees (S : Set Step) A x :=
      { toFun := fun ⟨⟨t, hprof⟩, ha⟩ ↦
          ⟨t, hasStepIncrements_of_hasEdgeProfile hxS
            ((isWellLabelled_iff 0 t.1).mp t.2).2 hprof, ha, hprof⟩
        invFun := fun ⟨t, _, ha, hprof⟩ ↦ ⟨⟨t, hprof⟩, ha⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
    have hterm :
        ∀ t : {t : WellLabelledTree 0 // HasEdgeProfile x t.1},
          (bgwLaw (aaryXi A hA0) (unifStepEta S hS)
              (aaryXi_one_lt_one A hA0) (aaryXi_mean_le_one A hA0) 0) t.1 =
            if AllOutDegIn A t.1.1 then C else 0 := fun ⟨t, hprof⟩ ↦ by
      have hs : HasStepIncrements (S : Set Step) t.1 :=
        hasStepIncrements_of_hasEdgeProfile hxS ((isWellLabelled_iff 0 t.1).mp t.2).2 hprof
      rw [bgwLaw_aary_eq A hA0 S hS hprof]
      by_cases ha : AllOutDegIn A t.1
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hs, ha⟩ hn,
          ite_eq_left_iff.mpr fun hn ↦ absurd ha hn]
      · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp.2 ha,
          ite_eq_right_iff.mpr fun hp ↦ absurd hp ha]
    simp_rw [hterm, tsum_fintype, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard_eq :
        (Finset.univ.filter fun t : {t : WellLabelledTree 0 // HasEdgeProfile x t.1} ↦
            AllOutDegIn A t.1.1).card =
          Nat.card (SEmbeddedAaryTrees (S : Set Step) A x) := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr e
    rw [hcard_eq]
  have hfactor : ∀ k ∈ I,
      (1 / (levelVertexCount x k : ℝ≥0∞)) *
          pmfConvPower (etaStarPMF (aaryXi A hA0) (unifStepEta S hS))
            (levelVertexCount x k) (x k (k - 1), x k k, x k (k + 1)) =
        ((aaryNorm A)⁻¹ ^ levelVertexCount x k *
            (2 : ℝ≥0∞)⁻¹ ^ levelOutEdgeCount x k *
            (S.card : ℝ≥0∞)⁻¹ ^ levelOutEdgeCount x k) *
          ((((levelOutEdgeCount x k).factorial : ℝ≥0∞) /
              (levelVertexCount x k : ℝ≥0∞)) *
            (countOrderedSum A (levelVertexCount x k) (levelOutEdgeCount x k) : ℝ≥0∞) /
            ((x k (k - 1)).factorial *
              (x k k).factorial * (x k (k + 1)).factorial : ℝ≥0∞)) := by
    intro k _
    rw [pmfConvPower_etaStar_unifStep,
      ite_eq_left_iff.mpr fun hn ↦ absurd (step_cond_of_hxS hxS k) hn,
      pmfConvPower_aaryXi]
    have hk_eq : x k (k - 1) + x k k + x k (k + 1) = levelOutEdgeCount x k := by
      rw [levelOutEdgeCount_def]
    rw [hk_eq, one_div]
    simp only [ENNReal.div_eq_inv_mul]
    ring
  have hprod_eq :
      (∏ k ∈ I,
          (1 / (levelVertexCount x k : ℝ≥0∞)) *
            pmfConvPower (etaStarPMF (aaryXi A hA0) (unifStepEta S hS))
              (levelVertexCount x k) (x k (k - 1), x k k, x k (k + 1))) =
        C * ((∏ k ∈ I,
            (((levelOutEdgeCount x k).factorial : ℝ≥0∞) /
                (levelVertexCount x k : ℝ≥0∞)) *
              (countOrderedSum A (levelVertexCount x k) (levelOutEdgeCount x k) : ℝ≥0∞)) /
          ∏ p ∈ hfin.toFinset, ((x p.1 p.2).factorial : ℝ≥0∞)) := by
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
    have hC_prod :
        (∏ k ∈ I, ((aaryNorm A)⁻¹ ^ levelVertexCount x k *
            (2 : ℝ≥0∞)⁻¹ ^ levelOutEdgeCount x k *
            (S.card : ℝ≥0∞)⁻¹ ^ levelOutEdgeCount x k)) = C := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← hsum_n, ← hsum_k]
      dsimp only [C]; ring
    rw [hC_prod]
    congr 1
    have hne0_f : ∀ k ∈ I,
        ((x k (k - 1)).factorial * (x k k).factorial *
          (x k (k + 1)).factorial : ℝ≥0∞) ≠ 0 :=
      fun k _ ↦ by
        simp only [mul_ne_zero_iff, Nat.cast_ne_zero]
        refine ⟨⟨Nat.factorial_ne_zero _, Nat.factorial_ne_zero _⟩,
          Nat.factorial_ne_zero _⟩
    simp_rw [ENNReal.div_eq_inv_mul]
    rw [Finset.prod_mul_distrib, hfact_prod]
    congr 1
    exact (ENNReal.prod_inv_distrib fun k hk _ _ _ ↦ Or.inl (hne0_f k hk)).symm
  have hrhs_vert := bgwLaw_profile_eq_vertical_prob (aaryXi A hA0) (unifStepEta S hS)
    (aaryXi_one_lt_one A hA0) (aaryXi_mean_le_one A hA0) x hfin hxΔ hpos_src hcont
  rw [hlhs_tsum, hprod_eq] at hrhs_vert
  have hmulC :
      (Nat.card (SEmbeddedAaryTrees (S : Set Step) A x) : ℝ≥0∞) * C =
        ((∏ k ∈ Finset.Icc 1 (maxActiveLevel x), (x (k - 1) k : ℝ≥0∞)) *
          (∏ k ∈ Finset.Icc (minActiveLevel x) (-1), (x (k + 1) k : ℝ≥0∞)) /
          ∏ p ∈ hfin.toFinset, ((x p.1 p.2).factorial : ℝ≥0∞)) *
        (∏ k ∈ I, (((levelOutEdgeCount x k).factorial : ℝ≥0∞) /
            (levelVertexCount x k : ℝ≥0∞)) *
          (countOrderedSum A (levelVertexCount x k)
            (levelOutEdgeCount x k) : ℝ≥0∞)) * C := by
    rw [hrhs_vert]
    simp only [ENNReal.div_eq_inv_mul]
    ring
  have henn :
      (Nat.card (SEmbeddedAaryTrees (S : Set Step) A x) : ℝ≥0∞) =
        ((∏ k ∈ Finset.Icc 1 (maxActiveLevel x), (x (k - 1) k : ℝ≥0∞)) *
          (∏ k ∈ Finset.Icc (minActiveLevel x) (-1), (x (k + 1) k : ℝ≥0∞)) /
          ∏ p ∈ hfin.toFinset, ((x p.1 p.2).factorial : ℝ≥0∞)) *
        ∏ k ∈ I, (((levelOutEdgeCount x k).factorial : ℝ≥0∞) /
            (levelVertexCount x k : ℝ≥0∞)) *
          (countOrderedSum A (levelVertexCount x k) (levelOutEdgeCount x k) : ℝ≥0∞) :=
    (ENNReal.mul_left_inj hC_ne0 hC_neTop).mp hmulC
  have hreal := congrArg ENNReal.toReal henn
  simpa only [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_prod,
    I] using hreal

/-- **Theorem `\ref{theorem_embeded}` Part 2 (`\eqref{EnumCayley}`)**: exact cardinality of
$\mathcal{S}$-embedded rooted Cayley trees with `N + 1` vertices and vertical edge profile `x`. -/
theorem card_sEmbeddedCayleyTrees_eq (S : Finset Step) (hS : S.Nonempty)
    (x : ℤ → ℤ → ℕ) (hfin : {p : ℤ × ℤ | x p.1 p.2 ≠ 0}.Finite)
    (hxS : ∀ i j : ℤ, (∀ s ∈ S, j - i ≠ (s : ℤ)) → x i j = 0)
    (hpos_src : ∀ i j : ℤ, 0 < x i j → 0 < levelVertexCount x i)
    (hcont : ∀ k : ℤ,
      minActiveLevel x ≤ k → k ≤ maxActiveLevel x → 0 < levelVertexCount x k) :
    (Nat.card
        (SEmbeddedCayleyTrees (S : Set Step) ((∑' p : ℤ × ℤ, x p.1 p.2) + 1) x) : ℝ) =
      ((∏ k ∈ Finset.Icc 1 (maxActiveLevel x), (x (k - 1) k : ℝ)) *
        (∏ k ∈ Finset.Icc (minActiveLevel x) (-1), (x (k + 1) k : ℝ)) /
        ∏ p ∈ hfin.toFinset, ((x p.1 p.2).factorial : ℝ)) *
      (((∑' p : ℤ × ℤ, x p.1 p.2) + 1).factorial : ℝ) *
      ∏ k ∈ Finset.Icc (minActiveLevel x) (maxActiveLevel x),
        (levelVertexCount x k : ℝ) ^ ((levelOutEdgeCount x k : ℤ) - 1) := by
  classical
  let N := ∑' p : ℤ × ℤ, x p.1 p.2
  let I := Finset.Icc (minActiveLevel x) (maxActiveLevel x)
  have hxΔ : ∀ i j : ℤ, 1 < |j - i| → x i j = 0 := hxΔ_of_hxS hxS
  have hsum_k : N = ∑ k ∈ I, levelOutEdgeCount x k :=
    tsum_profile_eq_sum_outEdgeCount x hfin hxΔ hpos_src
  have hsum_n : N + 1 = ∑ k ∈ I, levelVertexCount x k :=
    tsum_profile_add_one_eq_sum_vertexCount x hfin hxΔ hpos_src
  have hfact_prod := prod_factorial_profile_eq x hfin hxΔ hpos_src
  let C : ℝ≥0∞ :=
    (S.card : ℝ≥0∞)⁻¹ ^ N * ENNReal.ofReal (Real.exp (-((N + 1 : ℕ) : ℝ)))
  have hC_ne0 : C ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))) ?_
    exact ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
  have hC_neTop : C ≠ ⊤ := by
    refine ENNReal.mul_ne_top
      (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hS.card_pos.ne')))
      ENNReal.ofReal_ne_top
  let _ : Finite {t : WellLabelledTree 0 // HasEdgeProfile x t.1} :=
    finite_wellLabelledTree_hasEdgeProfile x
  let _ : Fintype {t : WellLabelledTree 0 // HasEdgeProfile x t.1} := Fintype.ofFinite _
  let _ : Finite (SEmbeddedPlaneTrees (S : Set Step) x) :=
    finite_sEmbeddedAaryTrees (S : Set Step) Set.univ x
  let _ : Fintype (SEmbeddedPlaneTrees (S : Set Step) x) := Fintype.ofFinite _
  have hlhs_tsum :
      (∑' t : {t : WellLabelledTree 0 // HasEdgeProfile x t.1},
          (bgwLaw poissonOneXi (unifStepEta S hS)
            poissonOneXi_one_lt_one poissonOneXi_mean_le_one 0) t.1) =
        ((Nat.card (SEmbeddedCayleyTrees (S : Set Step) (N + 1) x) : ℝ≥0∞) /
          ((N + 1).factorial : ℝ≥0∞)) * C := by
    let e : SEmbeddedPlaneTrees (S : Set Step) x ≃
        {t : WellLabelledTree 0 // HasEdgeProfile x t.1} :=
      { toFun := fun t ↦ ⟨t.1, t.2.2.2⟩
        invFun := fun t ↦ ⟨t.1,
          hasStepIncrements_of_hasEdgeProfile hxS ((isWellLabelled_iff 0 t.1.1).mp t.1.2).2 t.2,
          allOutDegIn_univ t.1.1, t.2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hterm :
        ∀ t : {t : WellLabelledTree 0 // HasEdgeProfile x t.1},
          (bgwLaw poissonOneXi (unifStepEta S hS)
              poissonOneXi_one_lt_one poissonOneXi_mean_le_one 0) t.1 =
            C * (treeOutDegFactProd t.1.1 : ℝ≥0∞)⁻¹ := fun ⟨t, hprof⟩ ↦ by
      have hs : HasStepIncrements (S : Set Step) t.1 :=
        hasStepIncrements_of_hasEdgeProfile hxS ((isWellLabelled_iff 0 t.1).mp t.2).2 hprof
      rw [bgwLaw_poissonOne_eq S hS hprof, ite_eq_left_iff.mpr fun hn ↦ absurd hs hn,
        treeDegFact_eq_treeOutDegFactProd t.1]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left, ← e.tsum_eq]
    have hsum_plane := sum_plane_outDegFact_inv_eq_cayley_ennreal (S : Set Step) x
    change C * ∑' t : SEmbeddedPlaneTrees (S : Set Step) x,
        (treeOutDegFactProd t.1.1 : ℝ≥0∞)⁻¹ = _
    rw [hsum_plane, mul_comm]
  have hfactor : ∀ k ∈ I,
      (1 / (levelVertexCount x k : ℝ≥0∞)) *
          pmfConvPower (etaStarPMF poissonOneXi (unifStepEta S hS))
            (levelVertexCount x k) (x k (k - 1), x k k, x k (k + 1)) =
        (ENNReal.ofReal (Real.exp (-((levelVertexCount x k : ℕ) : ℝ))) *
            (S.card : ℝ≥0∞)⁻¹ ^ levelOutEdgeCount x k) *
          (((levelVertexCount x k : ℝ≥0∞)⁻¹ *
              (levelVertexCount x k : ℝ≥0∞) ^ levelOutEdgeCount x k) /
            ((x k (k - 1)).factorial *
              (x k k).factorial * (x k (k + 1)).factorial : ℝ≥0∞)) := by
    intro k hk
    rw [pmfConvPower_etaStar_unifStep,
      ite_eq_left_iff.mpr fun hn ↦ absurd (step_cond_of_hxS hxS k) hn,
      pmfConvPower_poissonOneXi]
    have hk_eq : x k (k - 1) + x k k + x k (k + 1) = levelOutEdgeCount x k := by
      rw [levelOutEdgeCount_def]
    rw [hk_eq]
    have hk_fact_ne0 : ((levelOutEdgeCount x k).factorial : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk_fact_neTop : ((levelOutEdgeCount x k).factorial : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.natCast_ne_top _
    have hexp_split :
        ENNReal.ofReal (Real.exp (-((levelVertexCount x k : ℕ) : ℝ)) *
            ((levelVertexCount x k : ℕ) : ℝ) ^ levelOutEdgeCount x k /
            ((levelOutEdgeCount x k).factorial : ℝ)) =
          ENNReal.ofReal (Real.exp (-((levelVertexCount x k : ℕ) : ℝ))) *
            (levelVertexCount x k : ℝ≥0∞) ^ levelOutEdgeCount x k /
            ((levelOutEdgeCount x k).factorial : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)),
        ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    rw [hexp_split, one_div]
    simp only [ENNReal.div_eq_inv_mul]
    have hcancel :
        ((levelOutEdgeCount x k).factorial : ℝ≥0∞)⁻¹ *
          ((levelOutEdgeCount x k).factorial : ℝ≥0∞) = 1 :=
      ENNReal.inv_mul_cancel hk_fact_ne0 hk_fact_neTop
    calc (levelVertexCount x k : ℝ≥0∞)⁻¹ *
            (((levelOutEdgeCount x k).factorial : ℝ≥0∞)⁻¹ *
              (ENNReal.ofReal (Real.exp (-((levelVertexCount x k : ℕ) : ℝ))) *
                (levelVertexCount x k : ℝ≥0∞) ^ levelOutEdgeCount x k) *
              (S.card : ℝ≥0∞)⁻¹ ^ levelOutEdgeCount x k *
              (((x k (k - 1)).factorial *
                  (x k k).factorial * (x k (k + 1)).factorial : ℝ≥0∞)⁻¹ *
                ((levelOutEdgeCount x k).factorial : ℝ≥0∞)))
        = (ENNReal.ofReal (Real.exp (-((levelVertexCount x k : ℕ) : ℝ))) *
              (S.card : ℝ≥0∞)⁻¹ ^ levelOutEdgeCount x k) *
            (((x k (k - 1)).factorial *
                (x k k).factorial * (x k (k + 1)).factorial : ℝ≥0∞)⁻¹ *
              ((levelVertexCount x k : ℝ≥0∞)⁻¹ *
                (levelVertexCount x k : ℝ≥0∞) ^ levelOutEdgeCount x k)) *
            (((levelOutEdgeCount x k).factorial : ℝ≥0∞)⁻¹ *
              ((levelOutEdgeCount x k).factorial : ℝ≥0∞)) := by ring
      _ = _ := by rw [hcancel, mul_one]
  have hprod_eq :
      (∏ k ∈ I,
          (1 / (levelVertexCount x k : ℝ≥0∞)) *
            pmfConvPower (etaStarPMF poissonOneXi (unifStepEta S hS))
              (levelVertexCount x k) (x k (k - 1), x k k, x k (k + 1))) =
        C * ((∏ k ∈ I,
            ((levelVertexCount x k : ℝ≥0∞)⁻¹ *
              (levelVertexCount x k : ℝ≥0∞) ^ levelOutEdgeCount x k)) /
          ∏ p ∈ hfin.toFinset, ((x p.1 p.2).factorial : ℝ≥0∞)) := by
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
    have hC_prod :
        (∏ k ∈ I, (ENNReal.ofReal (Real.exp (-((levelVertexCount x k : ℕ) : ℝ))) *
            (S.card : ℝ≥0∞)⁻¹ ^ levelOutEdgeCount x k)) = C := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hsum_k,
        ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le), ← Real.exp_sum,
        Finset.sum_neg_distrib]
      have hexp_sum :
          -(∑ k ∈ I, ((levelVertexCount x k : ℕ) : ℝ)) = -((N + 1 : ℕ) : ℝ) := by
        exact_mod_cast congrArg (fun m : ℕ ↦ -(m : ℝ)) hsum_n.symm
      rw [hexp_sum]
      dsimp only [C]; ring
    rw [hC_prod]
    congr 1
    have hne0_f : ∀ k ∈ I,
        ((x k (k - 1)).factorial * (x k k).factorial *
          (x k (k + 1)).factorial : ℝ≥0∞) ≠ 0 :=
      fun k _ ↦ by
        simp only [mul_ne_zero_iff, Nat.cast_ne_zero]
        refine ⟨⟨Nat.factorial_ne_zero _, Nat.factorial_ne_zero _⟩,
          Nat.factorial_ne_zero _⟩
    simp_rw [ENNReal.div_eq_inv_mul]
    rw [Finset.prod_mul_distrib, hfact_prod]
    congr 1
    exact (ENNReal.prod_inv_distrib fun k hk _ _ _ ↦ Or.inl (hne0_f k hk)).symm
  have hrhs_vert := bgwLaw_profile_eq_vertical_prob poissonOneXi (unifStepEta S hS)
    poissonOneXi_one_lt_one poissonOneXi_mean_le_one x hfin hxΔ hpos_src hcont
  rw [hlhs_tsum, hprod_eq] at hrhs_vert
  have hmulC :
      ((Nat.card (SEmbeddedCayleyTrees (S : Set Step) (N + 1) x) : ℝ≥0∞) /
          ((N + 1).factorial : ℝ≥0∞)) * C =
        ((∏ k ∈ Finset.Icc 1 (maxActiveLevel x), (x (k - 1) k : ℝ≥0∞)) *
          (∏ k ∈ Finset.Icc (minActiveLevel x) (-1), (x (k + 1) k : ℝ≥0∞)) /
          ∏ p ∈ hfin.toFinset, ((x p.1 p.2).factorial : ℝ≥0∞)) *
        (∏ k ∈ I, ((levelVertexCount x k : ℝ≥0∞)⁻¹ *
          (levelVertexCount x k : ℝ≥0∞) ^ levelOutEdgeCount x k)) * C := by
    rw [hrhs_vert]
    simp only [ENNReal.div_eq_inv_mul]
    ring
  have henn_div := (ENNReal.mul_left_inj hC_ne0 hC_neTop).mp hmulC
  have hdiv_to_mul := congrArg (· * ((N + 1).factorial : ℝ≥0∞)) henn_div
  have hN1_ne0 : ((N + 1).factorial : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hN1_neTop : ((N + 1).factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.div_mul_cancel hN1_ne0 hN1_neTop] at hdiv_to_mul
  have hreal := congrArg ENNReal.toReal hdiv_to_mul
  simp only [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_prod, ENNReal.toReal_inv, ENNReal.toReal_pow] at hreal
  rw [hreal]
  have hzpow :
      (∏ k ∈ I, (levelVertexCount x k : ℝ)⁻¹ *
          (levelVertexCount x k : ℝ) ^ levelOutEdgeCount x k) =
        ∏ k ∈ I, (levelVertexCount x k : ℝ) ^ ((levelOutEdgeCount x k : ℤ) - 1) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hn_ne0 : (levelVertexCount x k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (hcont k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2).ne'
    rw [zpow_sub_one₀ hn_ne0, zpow_natCast, mul_comm]
  rw [hzpow]
  dsimp only [N, I]
  ring

/-! ### 3. Corollary `\ref{corollaryPlanedAry}`: Plane and $d$-ary Trees -/

/-- **Corollary `\ref{corollaryPlanedAry}` Part 1 (`\eqref{EnumPlane}`)**: exact cardinality of
$\mathcal{S}$-embedded plane trees with vertical edge profile `x`. -/
theorem card_sEmbeddedPlaneTrees_eq (S : Finset Step) (hS : S.Nonempty)
    (x : ℤ → ℤ → ℕ) (hfin : {p : ℤ × ℤ | x p.1 p.2 ≠ 0}.Finite)
    (hxS : ∀ i j : ℤ, (∀ s ∈ S, j - i ≠ (s : ℤ)) → x i j = 0)
    (hpos_src : ∀ i j : ℤ, 0 < x i j → 0 < levelVertexCount x i)
    (hcont : ∀ k : ℤ,
      minActiveLevel x ≤ k → k ≤ maxActiveLevel x → 0 < levelVertexCount x k) :
    (Nat.card (SEmbeddedPlaneTrees (S : Set Step) x) : ℝ) =
      ((∏ k ∈ Finset.Icc 1 (maxActiveLevel x), (x (k - 1) k : ℝ)) *
        (∏ k ∈ Finset.Icc (minActiveLevel x) (-1), (x (k + 1) k : ℝ)) /
        ∏ p ∈ hfin.toFinset, ((x p.1 p.2).factorial : ℝ)) *
      ∏ k ∈ Finset.Icc (minActiveLevel x) (maxActiveLevel x),
        (((levelOutEdgeCount x k + levelVertexCount x k - 1).factorial : ℝ) /
          ((levelVertexCount x k).factorial : ℝ)) := by
  have hAne : (Set.univ : Set ℕ) ≠ {0} := by
    intro heq
    have h1 : (1 : ℕ) ∈ ({0} : Set ℕ) := heq ▸ Set.mem_univ 1
    simp at h1
  rw [show SEmbeddedPlaneTrees (S : Set Step) x = SEmbeddedAaryTrees (S : Set Step) Set.univ x
      from rfl,
    card_sEmbeddedAaryTrees_eq S hS Set.univ (Set.mem_univ 0) hAne x hfin hxS hpos_src hcont]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hn : 1 ≤ levelVertexCount x k :=
    hcont k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  rw [countOrderedSum_univ hn]
  have hbin := Nat.choose_mul_factorial_mul_factorial
    (show levelVertexCount x k - 1 ≤ levelVertexCount x k + levelOutEdgeCount x k - 1 by omega)
  have hsub : levelVertexCount x k + levelOutEdgeCount x k - 1 - (levelVertexCount x k - 1) =
      levelOutEdgeCount x k := by omega
  rw [hsub] at hbin
  have hbin_r :
      ((levelVertexCount x k + levelOutEdgeCount x k - 1).choose
            (levelVertexCount x k - 1) : ℝ) *
          ((levelVertexCount x k - 1).factorial : ℝ) *
          ((levelOutEdgeCount x k).factorial : ℝ) =
        ((levelOutEdgeCount x k + levelVertexCount x k - 1).factorial : ℝ) := by
    have hcomm : levelVertexCount x k + levelOutEdgeCount x k - 1 =
        levelOutEdgeCount x k + levelVertexCount x k - 1 := by omega
    rw [← hcomm]
    exact_mod_cast hbin
  have hfact_n : (levelVertexCount x k : ℝ) * ((levelVertexCount x k - 1).factorial : ℝ) =
      ((levelVertexCount x k).factorial : ℝ) := by
    have hnat : levelVertexCount x k * (levelVertexCount x k - 1).factorial =
        (levelVertexCount x k).factorial := by
      cases hn_val : levelVertexCount x k with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    exact_mod_cast hnat
  have hn0 : (levelVertexCount x k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnf0 : ((levelVertexCount x k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnm1f0 : ((levelVertexCount x k - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hn0, hnf0, hnm1f0]
  calc ((levelOutEdgeCount x k).factorial : ℝ) *
          ((levelVertexCount x k + levelOutEdgeCount x k - 1).choose
            (levelVertexCount x k - 1) : ℝ) *
          ((levelVertexCount x k).factorial : ℝ)
      = ((levelOutEdgeCount x k).factorial : ℝ) *
          ((levelVertexCount x k + levelOutEdgeCount x k - 1).choose
            (levelVertexCount x k - 1) : ℝ) *
          ((levelVertexCount x k : ℝ) * ((levelVertexCount x k - 1).factorial : ℝ)) := by
        rw [hfact_n]
    _ = (((levelVertexCount x k + levelOutEdgeCount x k - 1).choose
            (levelVertexCount x k - 1) : ℝ) *
          ((levelVertexCount x k - 1).factorial : ℝ) *
          ((levelOutEdgeCount x k).factorial : ℝ)) *
          (levelVertexCount x k : ℝ) := by ring
    _ = ((levelOutEdgeCount x k + levelVertexCount x k - 1).factorial : ℝ) *
          (levelVertexCount x k : ℝ) := by rw [hbin_r]
    _ = (levelVertexCount x k : ℝ) *
          ((levelOutEdgeCount x k + levelVertexCount x k - 1).factorial : ℝ) := by rw [mul_comm]

/-- **Corollary `\ref{corollaryPlanedAry}` Part 2a (`\eqref{Enumdary}`)**: exact cardinality of
$\mathcal{S}$-embedded $d$-ary trees when `d ∣ levelOutEdgeCount x k` for all `k`. -/
theorem card_sEmbeddedDAryTrees_eq (S : Finset Step) (hS : S.Nonempty)
    {d : ℕ} (hd : 1 ≤ d) (x : ℤ → ℤ → ℕ)
    (hfin : {p : ℤ × ℤ | x p.1 p.2 ≠ 0}.Finite)
    (hxS : ∀ i j : ℤ, (∀ s ∈ S, j - i ≠ (s : ℤ)) → x i j = 0)
    (hpos_src : ∀ i j : ℤ, 0 < x i j → 0 < levelVertexCount x i)
    (hcont : ∀ k : ℤ,
      minActiveLevel x ≤ k → k ≤ maxActiveLevel x → 0 < levelVertexCount x k)
    (hdvd : ∀ k : ℤ, d ∣ levelOutEdgeCount x k) :
    (Nat.card (SEmbeddedDAryTrees (S : Set Step) d x) : ℝ) =
      ((∏ k ∈ Finset.Icc 1 (maxActiveLevel x), (x (k - 1) k : ℝ)) *
        (∏ k ∈ Finset.Icc (minActiveLevel x) (-1), (x (k + 1) k : ℝ)) /
        ∏ p ∈ hfin.toFinset, ((x p.1 p.2).factorial : ℝ)) *
      ∏ k ∈ Finset.Icc (minActiveLevel x) (maxActiveLevel x),
        (((levelOutEdgeCount x k).factorial : ℝ) / (levelVertexCount x k : ℝ)) *
          (((levelVertexCount x k).choose (levelOutEdgeCount x k / d) : ℕ) : ℝ) := by
  have hAne : ({0, d} : Set ℕ) ≠ {0} := by
    intro heq
    have hd_mem : d ∈ ({0} : Set ℕ) := heq ▸ Set.mem_insert_of_mem 0 (Set.mem_singleton d)
    simp only [Set.mem_singleton_iff] at hd_mem
    omega
  rw [show SEmbeddedDAryTrees (S : Set Step) d x = SEmbeddedAaryTrees (S : Set Step) {0, d} x
      from rfl,
    card_sEmbeddedAaryTrees_eq S hS {0, d} (Set.mem_insert 0 {d}) hAne x hfin hxS hpos_src hcont]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [countOrderedSum_zero_d hd]
  split_ifs with hcond
  · rfl
  · have hlt : levelVertexCount x k < levelOutEdgeCount x k / d := by
      have := hdvd k
      omega
    rw [Nat.choose_eq_zero_of_lt hlt]

/-- **Corollary `\ref{corollaryPlanedAry}` Part 2b**: `SEmbeddedDAryTrees (S : Set Step) d x` is
empty whenever `d` fails to divide `levelOutEdgeCount x k` for some `k : ℤ`. -/
theorem isEmpty_sEmbeddedDAryTrees_of_not_dvd (S : Finset Step) (hS : S.Nonempty)
    {d : ℕ} (hd : 1 ≤ d) (x : ℤ → ℤ → ℕ)
    (hfin : {p : ℤ × ℤ | x p.1 p.2 ≠ 0}.Finite)
    (hxS : ∀ i j : ℤ, (∀ s ∈ S, j - i ≠ (s : ℤ)) → x i j = 0)
    (hpos_src : ∀ i j : ℤ, 0 < x i j → 0 < levelVertexCount x i)
    (hcont : ∀ k : ℤ,
      minActiveLevel x ≤ k → k ≤ maxActiveLevel x → 0 < levelVertexCount x k)
    (hndvd : ∃ k : ℤ, ¬ d ∣ levelOutEdgeCount x k) :
    IsEmpty (SEmbeddedDAryTrees (S : Set Step) d x) := by
  have hb := profile_activeLevel_bounds x hfin hpos_src
  obtain ⟨k₀, hk₀⟩ := hndvd
  have hk₀_mem : k₀ ∈ Finset.Icc (minActiveLevel x) (maxActiveLevel x) := by
    rw [Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have h0 := (hb.2.2.2.2.2.1 k₀ (lt_of_not_ge hlt)).2
      have hk0 : levelOutEdgeCount x k₀ = 0 := by
        rw [levelOutEdgeCount_def, h0 (k₀ - 1), h0 k₀, h0 (k₀ + 1)]
      exact hk₀ (hk0 ▸ dvd_zero d)
    · by_contra hgt
      have h0 := (hb.2.2.2.2.1 k₀ (lt_of_not_ge hgt)).2
      have hk0 : levelOutEdgeCount x k₀ = 0 := by
        rw [levelOutEdgeCount_def, h0 (k₀ - 1), h0 k₀, h0 (k₀ + 1)]
      exact hk₀ (hk0 ▸ dvd_zero d)
  have hAne : ({0, d} : Set ℕ) ≠ {0} := by
    intro heq
    have hd_mem : d ∈ ({0} : Set ℕ) := heq ▸ Set.mem_insert_of_mem 0 (Set.mem_singleton d)
    simp only [Set.mem_singleton_iff] at hd_mem
    omega
  have hcard_eq := card_sEmbeddedAaryTrees_eq S hS {0, d} (Set.mem_insert 0 {d}) hAne x
    hfin hxS hpos_src hcont
  have hcount0 :
      countOrderedSum {0, d} (levelVertexCount x k₀) (levelOutEdgeCount x k₀) = 0 := by
    rw [countOrderedSum_zero_d hd]
    simp [hk₀]
  have hprod0 :
      (∏ k ∈ Finset.Icc (minActiveLevel x) (maxActiveLevel x),
        (((levelOutEdgeCount x k).factorial : ℝ) / (levelVertexCount x k : ℝ)) *
          (countOrderedSum {0, d} (levelVertexCount x k) (levelOutEdgeCount x k) : ℝ)) = 0 :=
    Finset.prod_eq_zero hk₀_mem (by simp [hcount0])
  rw [hprod0, mul_zero] at hcard_eq
  have hnat0 : Nat.card (SEmbeddedDAryTrees (S : Set Step) d x) = 0 :=
    Nat.cast_injective (R := ℝ) (by simpa using hcard_eq)
  let _ : Finite (SEmbeddedDAryTrees (S : Set Step) d x) :=
    finite_sEmbeddedAaryTrees (S : Set Step) {0, d} x
  by_contra hne
  rw [not_isEmpty_iff] at hne
  exact absurd hnat0 Nat.card_pos.ne'

/-- Corollary of `isEmpty_sEmbeddedDAryTrees_of_not_dvd`: `Nat.card` is `0` when
`¬ d ∣ levelOutEdgeCount x k`. -/
theorem card_sEmbeddedDAryTrees_eq_zero (S : Finset Step) (hS : S.Nonempty)
    {d : ℕ} (hd : 1 ≤ d) (x : ℤ → ℤ → ℕ)
    (hfin : {p : ℤ × ℤ | x p.1 p.2 ≠ 0}.Finite)
    (hxS : ∀ i j : ℤ, (∀ s ∈ S, j - i ≠ (s : ℤ)) → x i j = 0)
    (hpos_src : ∀ i j : ℤ, 0 < x i j → 0 < levelVertexCount x i)
    (hcont : ∀ k : ℤ,
      minActiveLevel x ≤ k → k ≤ maxActiveLevel x → 0 < levelVertexCount x k)
    (hndvd : ∃ k : ℤ, ¬ d ∣ levelOutEdgeCount x k) :
    Nat.card (SEmbeddedDAryTrees (S : Set Step) d x) = 0 := by
  have hEmpty : IsEmpty (SEmbeddedDAryTrees (S : Set Step) d x) :=
    isEmpty_sEmbeddedDAryTrees_of_not_dvd S hS hd x hfin hxS hpos_src hcont hndvd
  exact @Nat.card_of_isEmpty _ hEmpty

/-! ### 4. Concrete Non-Vacuity Example (Figure `\ref{EnumPlane}`) -/

/-- The vertical edge profile from Figure `\ref{EnumPlane}`:
$x_{0,1} = 1$, $x_{0,-1} = 2$, $x_{-1,0} = 1$, and $x_{i,j} = 0$ elsewhere. -/
def figureEnumProfile (i j : ℤ) : ℕ :=
  if (i, j) = (0, 1) then 1 else if (i, j) = (0, -1) then 2 else if (i, j) = (-1, 0) then 1 else 0

/-- Definitional unfolding of `figureEnumProfile`. -/
theorem figureEnumProfile_def (i j : ℤ) :
    figureEnumProfile i j =
      if (i, j) = (0, 1) then 1
      else if (i, j) = (0, -1) then 2
      else if (i, j) = (-1, 0) then 1
      else 0 := by
  rw [figureEnumProfile]

/-- Non-vacuity check from Figure `\ref{EnumPlane}`: there are exactly `12`
`{-1, 1}`-embedded plane trees with vertical edge profile `figureEnumProfile`. -/
theorem figureEnumPlane_card_eq_twelve :
    Nat.card
      (SEmbeddedPlaneTrees ({stepNegOne, stepPosOne} : Set Step) figureEnumProfile) = 12 := by
  let S : Finset Step := {stepNegOne, stepPosOne}
  have hS : S.Nonempty := ⟨stepNegOne, by simp [S]⟩
  have hS_coe : (S : Set Step) = ({stepNegOne, stepPosOne} : Set Step) := by
    simp [S]
  let supp : Finset (ℤ × ℤ) := {(0, 1), (0, -1), (-1, 0)}
  have hfin : {p : ℤ × ℤ | figureEnumProfile p.1 p.2 ≠ 0}.Finite := by
    refine Set.Finite.subset supp.finite_toSet fun p hp ↦ ?_
    simp only [Set.mem_ofPred_eq, figureEnumProfile_def] at hp
    simp only [Finset.mem_coe, supp, Finset.mem_insert, Finset.mem_singleton]
    split_ifs at hp with h1 h2 h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
    · contradiction
  have hsupp_eq : hfin.toFinset = supp := by
    ext ⟨i, j⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, figureEnumProfile_def,
      supp, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    split_ifs with h1 h2 h3
    · simp [h1]
    · simp [h2]
    · simp [h3]
    · simp_all
  have hlv_m1 : levelVertexCount figureEnumProfile (-1) = 2 := by
    simp [levelVertexCount_def, figureEnumProfile_def]
  have hlv_0 : levelVertexCount figureEnumProfile 0 = 2 := by
    simp [levelVertexCount_def, figureEnumProfile_def]
  have hlv_1 : levelVertexCount figureEnumProfile 1 = 1 := by
    simp [levelVertexCount_def, figureEnumProfile_def]
  have hlv_other : ∀ k : ℤ, k ≠ -1 → k ≠ 0 → k ≠ 1 →
      levelVertexCount figureEnumProfile k = 0 := fun k hm1 h0 h1 ↦ by
    rw [levelVertexCount_def, ite_eq_right_iff.mpr fun hp ↦ absurd hp h0]
    simp only [figureEnumProfile_def]
    split_ifs <;> simp_all
  have hxS : ∀ i j : ℤ, (∀ s ∈ S, j - i ≠ (s : ℤ)) → figureEnumProfile i j = 0 := by
    intro i j hij
    have hm1 := hij stepNegOne (by simp [S])
    have hp1 := hij stepPosOne (by simp [S])
    rw [stepNegOne_val] at hm1
    rw [stepPosOne_val] at hp1
    simp only [figureEnumProfile_def]
    split_ifs with h1 h2 h3
    · simp only [Prod.mk.injEq] at h1; omega
    · simp only [Prod.mk.injEq] at h2; omega
    · simp only [Prod.mk.injEq] at h3; omega
    · rfl
  have hpos_src :
      ∀ i j : ℤ, 0 < figureEnumProfile i j → 0 < levelVertexCount figureEnumProfile i := by
    intro i j hij
    simp only [figureEnumProfile_def] at hij
    split_ifs at hij with h1 h2 h3
    · simp only [Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, _⟩; simp [hlv_0]
    · simp only [Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, _⟩; simp [hlv_0]
    · simp only [Prod.mk.injEq] at h3; rcases h3 with ⟨rfl, _⟩; simp [hlv_m1]
    · omega
  have hmax : maxActiveLevel figureEnumProfile = 1 := by
    rw [maxActiveLevel_def]
    refine le_antisymm (csSup_le ⟨0, by simp [hlv_0]⟩ fun k ⟨_, hk2⟩ ↦ ?_)
      (le_csSup ?_ (by simp [hlv_1]))
    · by_contra hgt
      have hne0 : k ≠ 0 := by omega
      have hne1 : k ≠ 1 := by omega
      have hnem1 : k ≠ -1 := by omega
      have := hlv_other k hnem1 hne0 hne1
      omega
    · refine Set.Finite.bddAbove (Set.Finite.subset (({-1, 0, 1} : Finset ℤ).finite_toSet)
        fun k ⟨_, hk2⟩ ↦ ?_)
      by_contra hnot
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have := hlv_other k hnot.1 hnot.2.1 hnot.2.2
      omega
  have hmin : minActiveLevel figureEnumProfile = -1 := by
    rw [minActiveLevel_def]
    refine le_antisymm (csInf_le ?_ (by simp [hlv_m1]))
      (le_csInf ⟨0, by simp [hlv_0]⟩ fun k ⟨_, hk2⟩ ↦ ?_)
    · refine Set.Finite.bddBelow (Set.Finite.subset (({-1, 0, 1} : Finset ℤ).finite_toSet)
        fun k ⟨_, hk2⟩ ↦ ?_)
      by_contra hnot
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have := hlv_other k hnot.1 hnot.2.1 hnot.2.2
      omega
    · by_contra hlt
      have hne0 : k ≠ 0 := by omega
      have hne1 : k ≠ 1 := by omega
      have hnem1 : k ≠ -1 := by omega
      have := hlv_other k hnem1 hne0 hne1
      omega
  have hcont : ∀ k : ℤ, minActiveLevel figureEnumProfile ≤ k →
      k ≤ maxActiveLevel figureEnumProfile → 0 < levelVertexCount figureEnumProfile k := by
    intro k hk1 hk2
    rw [hmin] at hk1; rw [hmax] at hk2
    have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · omega
    · omega
    · omega
  have hIcc1 : Finset.Icc (1 : ℤ) 1 = {1} := by decide
  have hIccm1 : Finset.Icc (-1 : ℤ) (-1) = {-1} := by decide
  have hIcc_full : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
  have hk_m1 : levelOutEdgeCount figureEnumProfile (-1) = 1 := by
    simp [levelOutEdgeCount_def, figureEnumProfile_def]
  have hk_0 : levelOutEdgeCount figureEnumProfile 0 = 3 := by
    simp [levelOutEdgeCount_def, figureEnumProfile_def]
  have hk_1 : levelOutEdgeCount figureEnumProfile 1 = 0 := by
    simp [levelOutEdgeCount_def, figureEnumProfile_def]
  have hp1 : ((0 : ℤ), (1 : ℤ)) ∉
      ({((0 : ℤ), (-1 : ℤ)), ((-1 : ℤ), (0 : ℤ))} : Finset (ℤ × ℤ)) := by decide
  have hp2 : ((0 : ℤ), (-1 : ℤ)) ∉
      ({((-1 : ℤ), (0 : ℤ))} : Finset (ℤ × ℤ)) := by decide
  have hm1_not : (-1 : ℤ) ∉ ({(0 : ℤ), (1 : ℤ)} : Finset ℤ) := by decide
  have h0_not : (0 : ℤ) ∉ ({(1 : ℤ)} : Finset ℤ) := by decide
  have hcard_12 : (Nat.card (SEmbeddedPlaneTrees ({stepNegOne, stepPosOne} : Set Step)
      figureEnumProfile) : ℝ) = (12 : ℕ) := by
    have hcalc := card_sEmbeddedPlaneTrees_eq S hS figureEnumProfile hfin hxS hpos_src hcont
    rw [hS_coe, hmax, hmin, hsupp_eq, hIcc1, hIccm1, hIcc_full] at hcalc
    rw [Finset.prod_singleton, Finset.prod_singleton,
      Finset.prod_insert hp1, Finset.prod_insert hp2, Finset.prod_singleton,
      Finset.prod_insert hm1_not, Finset.prod_insert h0_not, Finset.prod_singleton,
      hk_m1, hk_0, hk_1, hlv_m1, hlv_0, hlv_1] at hcalc
    norm_num at hcalc
    have hx01 : figureEnumProfile 0 1 = 1 := by simp [figureEnumProfile_def]
    have hx0m1 : figureEnumProfile 0 (-1) = 2 := by simp [figureEnumProfile_def]
    have hxm10 : figureEnumProfile (-1) 0 = 1 := by simp [figureEnumProfile_def]
    rw [hx01, hx0m1, hxm10] at hcalc
    norm_num [Nat.factorial] at hcalc
    exact hcalc
  exact Nat.cast_injective (R := ℝ) hcard_12

end Papers.arxiv_2611_12525
