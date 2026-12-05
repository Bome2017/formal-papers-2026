module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanfang Chen, Jianfeng Hou, Xizhi Liu,
   Yixiao Zhang, Hongbin Zhao, "Turán numbers of $4$-uniform tight even cycles minus one edge",
   arXiv:2606.22828, https://arxiv.org/abs/2606.22828. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22828.ColoredThreeGraphs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability of $\mathcal{J}$-Free Dense Balanced Two-Colored 3-Graphs

This module proves the local link stability theorem for $\mathcal{J}$-free dense balanced
two-colored `3`-uniform hypergraphs in Lean with standard axioms for `arXiv:2606.22828`:

1. **Good pairs and double counting**: `goodPairs`, `badPairs`, `pairLabel`, and the codegree
   double-counting upper bound `card_badPairs_le`.
2. **Label propagation across good pairs**: `pairLabel_mixed_ne_of_good`, showing that any good
   monochromatic pair and good mixed pair sharing a vertex carry opposite pair-link color labels.
3. **Monochromatic core extraction**: `exists_same_color_common_label_cores`, extracting large
   cores `A₀ ⊆ L.partA` and `B₀ ⊆ L.partB` on which good monochromatic pairs have uniform labels.
4. **Template alignment and $\mathcal{J}$-free stability**: `exists_common_label_and_editDist_le`
   and `jFree_local_link_stability`, bounding the hypergraph edit distance to `oddTriples` or
   `evenTriples`.

## Main declarations

- `Papers.arxiv_2606_22828.goodPairs`, `Papers.arxiv_2606_22828.badPairs`,
  `Papers.arxiv_2606_22828.pairLabel`
- `Papers.arxiv_2606_22828.card_badPairs_le`
- `Papers.arxiv_2606_22828.pairLabel_mixed_ne_of_good`
- `Papers.arxiv_2606_22828.exists_same_color_common_label_cores`
- `Papers.arxiv_2606_22828.exists_common_label_and_editDist_le`
- `Papers.arxiv_2606_22828.jFree_local_link_stability`

## Source correspondence

- `main.tex`:
  - `\label{clm:many-good-pairs}`: `goodPairs`, `badPairs`, `card_badPairs_le`.
  - `\label{clm:label-propagation}`: `pairLabel`, `pairLabel_mixed_ne_of_good`.
  - `\label{clm:same-color-common-label}`: `exists_same_color_common_label_cores`.
  - `\label{clm:mixed-labels-and-template}`: `exists_common_label_and_editDist_le`.
  - `\label{lem:J-free-local-link-stability}`: `jFree_local_link_stability`.

## Formalization Notes

None.
-/

public section

open Finset
open scoped symmDiff

namespace Papers.arxiv_2606_22828

/-! ### 1. Binomial and codegree preliminaries -/

private lemma notMem_of_insert_mem_edges {V : Type*} [DecidableEq V]
    {H : TauCeti.UniformHypergraph 3 V} {p : Finset V} {w : V} (hp : #p = 2)
    (he : insert w p ∈ H.edges) : w ∉ p := by
  intro hwp
  have hcard := H.edge_card (insert w p) he
  rw [insert_eq_of_mem hwp, hp] at hcard
  omega

private lemma fin4_injective_of_pairwise_ne {V : Type*} {v₀ v₁ v₂ v₃ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) :
    Function.Injective ![v₀, v₁, v₂, v₃] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private lemma sum_codegree_pairs_eq_three_mul_card_edges {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph 3 V) :
    ∑ p ∈ (Finset.univ : Finset V).powersetCard 2, H.codegree p = 3 * #H.edges := by
  have h1 : ∀ p ∈ (Finset.univ : Finset V).powersetCard 2,
      H.codegree p = ∑ e ∈ H.edges, if p ⊆ e then 1 else 0 := fun p _ ↦ by
    rw [TauCeti.UniformHypergraph.codegree_def, card_eq_sum_ones, sum_filter]
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ e ∈ H.edges,
      (∑ p ∈ (Finset.univ : Finset V).powersetCard 2, if p ⊆ e then 1 else 0) = 3 := fun e he ↦ by
    rw [← sum_filter, ← card_eq_sum_ones]
    have hfilt : ((Finset.univ : Finset V).powersetCard 2).filter (· ⊆ e) = e.powersetCard 2 := by
      ext p; simp [mem_powersetCard, and_comm]
    rw [hfilt, card_powersetCard, H.edge_card e he]; decide
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]

private lemma two_mul_choose_two {n : ℕ} : 2 * n.choose 2 = n * (n - 1) :=
  Nat.choose_two_right n ▸ (Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd)

private lemma six_mul_choose_three {n : ℕ} : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  rcases n with _ | _ | _ | m
  · decide
  · decide
  · decide
  · have h := Nat.choose_mul_factorial_mul_factorial (n := m + 3) (k := 3) (by omega)
    have hf3 : Nat.factorial 3 = 6 := by decide
    have hsub : m + 3 - 3 = m := by omega
    rw [hf3, hsub] at h
    have hprod : (m + 3) * (m + 2) * (m + 1) * Nat.factorial m = Nat.factorial (m + 3) := by
      simp only [Nat.factorial_succ]; ring
    have h' : (m + 3).choose 3 * 6 * Nat.factorial m =
        (m + 3) * (m + 2) * (m + 1) * Nat.factorial m := by
      calc (m + 3).choose 3 * 6 * Nat.factorial m
          = (m + 3).choose 3 * 6 * m.factorial := rfl
        _ = (m + 3).factorial := h
        _ = (m + 3) * (m + 2) * (m + 1) * m.factorial := hprod.symm
    have h1 := Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos m) h'
    calc 6 * (m + 3).choose 3 = (m + 3).choose 3 * 6 := Nat.mul_comm _ _
      _ = (m + 3) * (m + 2) * (m + 1) := h1
      _ = (m + 3) * (m + 3 - 1) * (m + 3 - 2) := by rfl

private lemma cast_choose_two_eq {n : ℕ} (hn : 1 ≤ n) :
    (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have h : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hnat : (2 * n.choose 2 : ℕ) = n * (n - 1) := two_mul_choose_two
    have hR : ((2 * n.choose 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := congrArg Nat.cast hnat
    push_cast [hn] at hR
    exact hR
  linarith

private lemma cast_choose_three_eq {n : ℕ} (hn : 2 ≤ n) :
    (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
  have h : (6 : ℝ) * (n.choose 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    have hnat : (6 * n.choose 3 : ℕ) = n * (n - 1) * (n - 2) := six_mul_choose_three
    have hR : ((6 * n.choose 3 : ℕ) : ℝ) = ((n * (n - 1) * (n - 2) : ℕ) : ℝ) :=
      congrArg Nat.cast hnat
    have hn1 : 1 ≤ n := by omega
    push_cast [hn1, hn] at hR
    exact hR
  linarith

private lemma choose_two_le_sq_div_two (n : ℕ) : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  have h2 : n.choose 2 * 2 ≤ n * n := by
    rw [Nat.choose_two_right]
    exact (Nat.div_mul_le_self _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
  have h2R : (n.choose 2 : ℝ) * 2 ≤ (n : ℝ) ^ 2 := by
    have hcast : ((n.choose 2 * 2 : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ← sq] at hcast
    exact hcast
  exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr h2R

private lemma card_part_bounds {V : Type*} [Fintype V] (L : TwoColoredThreeGraph V) {β : ℝ}
    (hbal : |(#L.partA : ℝ) - (#L.partB : ℝ)| ≤ β * (Fintype.card V : ℝ)) :
    (1 / 2 - β / 2) * (Fintype.card V : ℝ) ≤ (#L.partA : ℝ) ∧
      (#L.partA : ℝ) ≤ (1 / 2 + β / 2) * (Fintype.card V : ℝ) ∧
      (1 / 2 - β / 2) * (Fintype.card V : ℝ) ≤ (#L.partB : ℝ) ∧
      (#L.partB : ℝ) ≤ (1 / 2 + β / 2) * (Fintype.card V : ℝ) := by
  have hsum : (#L.partA : ℝ) + (#L.partB : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast L.card_partA_add_card_partB
  rw [abs_le] at hbal
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma card_product_le_of_disjoint_pairs_mem {V : Type*} [DecidableEq V]
    {X Y : Finset V} (hdisj : Disjoint X Y) {P : Finset (Finset V)}
    (hmem : ∀ x ∈ X, ∀ y ∈ Y, ({x, y} : Finset V) ∈ P) :
    #(X ×ˢ Y) ≤ #P := by
  refine card_le_card_of_injOn (fun xy ↦ ({xy.1, xy.2} : Finset V))
    (fun xy hxy ↦ ?_) (fun xy₁ h₁ xy₂ h₂ heq ↦ ?_)
  · rw [mem_coe, mem_product] at hxy
    exact mem_coe.mpr (hmem xy.1 hxy.1 xy.2 hxy.2)
  · rw [mem_coe, mem_product] at h₁ h₂
    have heq' : ({xy₁.1, xy₁.2} : Finset V) = {xy₂.1, xy₂.2} := heq
    have hm1 : xy₁.1 ∈ ({xy₂.1, xy₂.2} : Finset V) := heq' ▸ mem_insert_self xy₁.1 {xy₁.2}
    have hm2 : xy₁.2 ∈ ({xy₂.1, xy₂.2} : Finset V) :=
      heq' ▸ mem_insert_of_mem (mem_singleton_self xy₁.2)
    have hfst : xy₁.1 = xy₂.1 := by
      rcases mem_insert.mp hm1 with h | h
      · exact h
      · exact absurd (mem_singleton.mp h ▸ h₂.2) (Finset.disjoint_left.mp hdisj h₁.1)
    have hsnd : xy₁.2 = xy₂.2 := by
      rcases mem_insert.mp hm2 with h | h
      · exact absurd (h ▸ h₁.2) (Finset.disjoint_left.mp hdisj h₂.1)
      · exact mem_singleton.mp h
    exact Prod.ext hfst hsnd

/-! ### 2. Good pairs, pair labels, and double counting -/

/-- The **good vertex pairs** of `L` at threshold `η`: `2`-element vertex subsets `p` whose
codegree `L.graph.codegree p` is at least `(1 / 2 - η) * |V|`. -/
noncomputable def goodPairs {V : Type*} [Fintype V] [DecidableEq V]
    (L : TwoColoredThreeGraph V) (η : ℝ) : Finset (Finset V) :=
  ((Finset.univ : Finset V).powersetCard 2).filter fun p ↦
    (1 / 2 - η) * (Fintype.card V : ℝ) ≤ (L.graph.codegree p : ℝ)

/-- Definitional unfolding of `goodPairs L η`. -/
lemma goodPairs_def {V : Type*} [Fintype V] [DecidableEq V]
    (L : TwoColoredThreeGraph V) (η : ℝ) :
    goodPairs L η = ((Finset.univ : Finset V).powersetCard 2).filter fun p ↦
      (1 / 2 - η) * (Fintype.card V : ℝ) ≤ (L.graph.codegree p : ℝ) := by rfl

/-- The **non-good vertex pairs** of `L` at threshold `η`: `2`-element vertex subsets `p` whose
codegree `L.graph.codegree p` is strictly below `(1 / 2 - η) * |V|`. -/
noncomputable def badPairs {V : Type*} [Fintype V] [DecidableEq V]
    (L : TwoColoredThreeGraph V) (η : ℝ) : Finset (Finset V) :=
  ((Finset.univ : Finset V).powersetCard 2).filter fun p ↦
    ¬ (1 / 2 - η) * (Fintype.card V : ℝ) ≤ (L.graph.codegree p : ℝ)

/-- Definitional unfolding of `badPairs L η`. -/
lemma badPairs_def {V : Type*} [Fintype V] [DecidableEq V]
    (L : TwoColoredThreeGraph V) (η : ℝ) :
    badPairs L η = ((Finset.univ : Finset V).powersetCard 2).filter fun p ↦
      ¬ (1 / 2 - η) * (Fintype.card V : ℝ) ≤ (L.graph.codegree p : ℝ) := by rfl

/-- Complement identity: `(univ.powersetCard 2) \ goodPairs L η = badPairs L η`. -/
@[simp] lemma powersetCard_two_sdiff_goodPairs {V : Type*} [Fintype V] [DecidableEq V]
    (L : TwoColoredThreeGraph V) (η : ℝ) :
    ((Finset.univ : Finset V).powersetCard 2) \ goodPairs L η = badPairs L η := by
  ext p; by_cases hp : p ∈ (Finset.univ : Finset V).powersetCard 2 <;>
    simp [goodPairs_def, badPairs_def, hp]

@[simp] lemma goodPairs_swapColors {V : Type*} [Fintype V] [DecidableEq V]
    (L : TwoColoredThreeGraph V) (η : ℝ) :
    goodPairs L.swapColors η = goodPairs L η := by
  simp [goodPairs_def]

@[simp] lemma badPairs_swapColors {V : Type*} [Fintype V] [DecidableEq V]
    (L : TwoColoredThreeGraph V) (η : ℝ) :
    badPairs L.swapColors η = badPairs L η := by
  simp [badPairs_def]

/-- The **pair-link color label** `τ(p) ∈ Bool` of a vertex subset `p`, equal to `true` when
`linkB L p` is nonempty (representing color `B`) and `false` otherwise (representing color `A`). -/
def pairLabel {V : Type*} [DecidableEq V] (L : TwoColoredThreeGraph V) (p : Finset V) : Bool :=
  decide ((linkB L p).Nonempty)

/-- Definitional unfolding of `pairLabel L p`. -/
lemma pairLabel_def {V : Type*} [DecidableEq V] (L : TwoColoredThreeGraph V) (p : Finset V) :
    pairLabel L p = decide ((linkB L p).Nonempty) := by rfl

private lemma link_subset_part_of_jFree {V : Type*} [DecidableEq V] (L : TwoColoredThreeGraph V)
    (hfree : ∀ i : Fin 4, IsColorFree (configJ i) L) {p : Finset V} (hp : #p = 2)
    (hcodeg : 0 < L.graph.codegree p) :
    (pairLabel L p = false ∧ linkB L p = ∅ ∧ linkAll L p = linkA L p ∧ linkAll L p ⊆ L.partA) ∨
      (pairLabel L p = true ∧ linkA L p = ∅ ∧ linkAll L p = linkB L p ∧ linkAll L p ⊆ L.partB) := by
  have hlink := (jFree_iff_linkA_or_linkB_eq_empty L).mp hfree p hp
  have hpos : 0 < #(linkAll L p) := by rwa [card_linkAll_eq_codegree L hp]
  rcases hlink with hA0 | hB0
  · right
    have hBne : (linkB L p).Nonempty := by
      rw [card_linkAll_eq_add, hA0, card_empty, zero_add] at hpos
      exact card_pos.mp hpos
    refine ⟨decide_eq_true hBne, hA0, by simp [linkAll_eq_union, hA0], ?_⟩
    rw [linkAll_eq_union, hA0, empty_union]
    exact linkB_subset_partB L p
  · left
    have hBn : ¬ (linkB L p).Nonempty := by simp [hB0]
    refine ⟨decide_eq_false hBn, hB0, by simp [linkAll_eq_union, hB0], ?_⟩
    rw [linkAll_eq_union, hB0, union_empty]
    exact linkA_subset_partA L p

private lemma codegree_le_of_jFree {V : Type*} [Fintype V] [DecidableEq V]
    (L : TwoColoredThreeGraph V) (hfree : ∀ i : Fin 4, IsColorFree (configJ i) L)
    {β : ℝ} (hbal : |(#L.partA : ℝ) - (#L.partB : ℝ)| ≤ β * (Fintype.card V : ℝ))
    {p : Finset V} (hp : #p = 2) :
    (L.graph.codegree p : ℝ) ≤ (1 / 2 + β) * (Fintype.card V : ℝ) := by
  have hb := card_part_bounds L hbal
  have hlink := (jFree_iff_linkA_or_linkB_eq_empty L).mp hfree p hp
  rw [← card_linkAll_eq_codegree L hp, card_linkAll_eq_add]
  rcases hlink with hA0 | hB0
  · rw [hA0, card_empty, zero_add]
    have hle : (#(linkB L p) : ℝ) ≤ (#L.partB : ℝ) :=
      Nat.cast_le.mpr (card_le_card (linkB_subset_partB L p))
    have hnonneg : (0 : ℝ) ≤ β * (Fintype.card V : ℝ) := by
      have := abs_nonneg ((#L.partA : ℝ) - (#L.partB : ℝ)); linarith
    linarith [hb.2.2.2]
  · rw [hB0, card_empty, add_zero]
    have hle : (#(linkA L p) : ℝ) ≤ (#L.partA : ℝ) :=
      Nat.cast_le.mpr (card_le_card (linkA_subset_partA L p))
    have hnonneg : (0 : ℝ) ≤ β * (Fintype.card V : ℝ) := by
      have := abs_nonneg ((#L.partA : ℝ) - (#L.partB : ℝ)); linarith
    linarith [hb.2.1]

/-- Double-counting bound on non-good vertex pairs: in a $\mathcal{J}$-free `β`-balanced
two-colored `3`-graph `L` on `n` vertices (`1 ≤ β * n`) with
`#L.graph.edges ≥ (1/2 - β) * n.choose 3`, at most `2 * β * η⁻¹ * n^2` pairs have codegree
strictly below `(1 / 2 - η) * n`. -/
theorem card_badPairs_le {V : Type*} [Fintype V] [DecidableEq V]
    (L : TwoColoredThreeGraph V) (hfree : ∀ i : Fin 4, IsColorFree (configJ i) L)
    {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) (hn : (1 : ℝ) ≤ β * (Fintype.card V : ℝ))
    (hbal : |(#L.partA : ℝ) - (#L.partB : ℝ)| ≤ β * (Fintype.card V : ℝ))
    (hedges : (1 / 2 - β) * ((Fintype.card V).choose 3 : ℝ) ≤ (#L.graph.edges : ℝ)) :
    (#(badPairs L η) : ℝ) ≤ 2 * β * η⁻¹ * (Fintype.card V : ℝ) ^ 2 := by
  set n : ℕ := Fintype.card V
  by_cases hn2 : n < 2
  · have hemp : badPairs L η = ∅ := by
      ext p; simp only [badPairs_def, mem_filter, mem_powersetCard, notMem_empty, iff_false,
        not_and]
      rintro ⟨hsub, hcard⟩ _
      have hle := (card_le_card hsub).trans_eq (card_univ (α := V))
      omega
    rw [hemp, card_empty, Nat.cast_zero]; positivity
  · push Not at hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    let P2 : Finset (Finset V) := (Finset.univ : Finset V).powersetCard 2
    have hnonneg : ∀ p ∈ P2, 0 ≤ (1 / 2 + β) * (n : ℝ) - (L.graph.codegree p : ℝ) := by
      intro p hp
      have h := codegree_le_of_jFree L hfree hbal (mem_powersetCard.mp hp).2
      linarith
    have hbad_sub : badPairs L η ⊆ P2 := filter_subset _ _
    have hbad_term : ∀ p ∈ badPairs L η,
        (β + η) * (n : ℝ) ≤ (1 / 2 + β) * (n : ℝ) - (L.graph.codegree p : ℝ) := by
      intro p hp
      have hlt : (L.graph.codegree p : ℝ) < (1 / 2 - η) * (n : ℝ) :=
        lt_of_not_ge (mem_filter.mp hp).2
      linarith
    have hsum_ge : (#(badPairs L η) : ℝ) * ((β + η) * (n : ℝ)) ≤
        ∑ p ∈ P2, ((1 / 2 + β) * (n : ℝ) - (L.graph.codegree p : ℝ)) := by
      calc (#(badPairs L η) : ℝ) * ((β + η) * (n : ℝ))
          = ∑ _p ∈ badPairs L η, (β + η) * (n : ℝ) := by simp [nsmul_eq_mul]
        _ ≤ ∑ p ∈ badPairs L η, ((1 / 2 + β) * (n : ℝ) - (L.graph.codegree p : ℝ)) :=
            sum_le_sum hbad_term
        _ ≤ ∑ p ∈ P2, ((1 / 2 + β) * (n : ℝ) - (L.graph.codegree p : ℝ)) :=
            sum_le_sum_of_subset_of_nonneg hbad_sub fun p hp _ ↦ hnonneg p hp
    have hsum_eq : ∑ p ∈ P2, ((1 / 2 + β) * (n : ℝ) - (L.graph.codegree p : ℝ)) =
        (1 / 2 + β) * (n : ℝ) * (n.choose 2 : ℝ) - 3 * (#L.graph.edges : ℝ) := by
      rw [sum_sub_distrib, sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
      have hcod : (∑ p ∈ P2, (L.graph.codegree p : ℝ)) = 3 * (#L.graph.edges : ℝ) := by
        rw [← Nat.cast_sum, sum_codegree_pairs_eq_three_mul_card_edges L.graph, Nat.cast_mul,
          Nat.cast_ofNat]
      rw [hcod]; ring
    have hsum_le : (1 / 2 + β) * (n : ℝ) * (n.choose 2 : ℝ) - 3 * (#L.graph.edges : ℝ) ≤
        2 * β * (n : ℝ) ^ 3 := by
      have hc2 := cast_choose_two_eq (by omega : 1 ≤ n)
      have hc3 := cast_choose_three_eq hn2
      have he3 : 3 * (1 / 2 - β) * (n.choose 3 : ℝ) ≤ 3 * (#L.graph.edges : ℝ) := by linarith
      rw [hc2]
      rw [hc3] at he3
      have hpoly : (1 / 2 + β) * (n : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) / 2) -
          3 * (1 / 2 - β) * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6) =
          β * (n : ℝ) ^ 3 + (n : ℝ) * ((n : ℝ) - 1) * (1 / 2 - 2 * β) - β * (n : ℝ) := by ring
      have hrem : (n : ℝ) * ((n : ℝ) - 1) * (1 / 2 - 2 * β) - β * (n : ℝ) ≤ β * (n : ℝ) ^ 3 := by
        by_cases hβ4 : 1 / 2 - 2 * β ≤ 0
        · have hn1 : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
            nlinarith
          have hle0 : (n : ℝ) * ((n : ℝ) - 1) * (1 / 2 - 2 * β) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hn1 hβ4
          have hbn : 0 ≤ β * (n : ℝ) := by positivity
          have hpos3 : 0 ≤ β * (n : ℝ) ^ 3 := by positivity
          linarith
        · push Not at hβ4
          have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          have h1 : (n : ℝ) * ((n : ℝ) - 1) * (1 / 2 - 2 * β) - β * (n : ℝ) ≤
              (n : ℝ) ^ 2 * (1 / 2) := by
            nlinarith
          have h2 : (n : ℝ) ^ 2 * (1 / 2) ≤ (n : ℝ) ^ 2 * (β * (n : ℝ)) := by
            gcongr; linarith
          linarith [show (n : ℝ) ^ 2 * (β * (n : ℝ)) = β * (n : ℝ) ^ 3 by ring]
      linarith
    have hM : (#(badPairs L η) : ℝ) * (η * (n : ℝ)) ≤ 2 * β * (n : ℝ) ^ 3 := by
      have h1 : (#(badPairs L η) : ℝ) * (η * (n : ℝ)) ≤
          (#(badPairs L η) : ℝ) * ((β + η) * (n : ℝ)) := by gcongr; linarith
      linarith
    have hηn_pos : 0 < η * (n : ℝ) := mul_pos hη hn_pos
    have hdiv : (#(badPairs L η) : ℝ) ≤ 2 * β * (n : ℝ) ^ 3 / (η * (n : ℝ)) :=
      (le_div_iff₀ hηn_pos).mpr hM
    calc (#(badPairs L η) : ℝ)
        ≤ 2 * β * (n : ℝ) ^ 3 / (η * (n : ℝ)) := hdiv
      _ = 2 * β * η⁻¹ * (n : ℝ) ^ 2 := by
          field_simp [hn_pos.ne', hη.ne']

/-! ### 3. Label propagation across good pairs -/

private lemma isColorEmbed_J0_of_edges {V : Type*} [DecidableEq V] {L : TwoColoredThreeGraph V}
    {x y a b : V} (hxA : x ∈ L.partA) (hyA : y ∈ L.partA) (haA : a ∈ L.partA) (hbB : b ∈ L.partB)
    (hxa : x ≠ a) (hxy : x ≠ y) (hxb : x ≠ b) (hay : y ≠ a) (hab : b ≠ a) (hyb : y ≠ b)
    (he1 : insert a {x, y} ∈ L.graph.edges) (he2 : insert a {x, b} ∈ L.graph.edges) :
    IsColorEmbed (configJ 0) L ![x, a, y, b] := by
  rw [isColorEmbed_iff, isColorHom_iff]
  refine ⟨fin4_injective_of_pairwise_ne hxa hxy hxb hay.symm hab.symm hyb, ?_, ?_, ?_⟩
  · intro u hu; fin_cases u <;> simp_all
  · intro u hu; fin_cases u <;> simp_all
  · rw [TauCeti.UniformHypergraph.isHom_iff]
    intro e he; simp only [configJ_zero, configJ1_edges, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · convert he1 using 1; ext z; simp [or_left_comm]
    · convert he2 using 1; ext z; simp [or_left_comm]

private lemma isColorEmbed_J1_of_edges_A {V : Type*} [DecidableEq V] {L : TwoColoredThreeGraph V}
    {a b x y : V} (haA : a ∈ L.partA) (hbA : b ∈ L.partA) (hxB : x ∈ L.partB) (hyB : y ∈ L.partB)
    (hab : b ≠ a) (hax : x ≠ a) (hay : y ≠ a) (hbx : x ≠ b) (hby : y ≠ b) (hxy : x ≠ y)
    (he1 : insert a {x, b} ∈ L.graph.edges) (he2 : insert a {x, y} ∈ L.graph.edges) :
    IsColorEmbed (configJ 1) L ![a, b, x, y] := by
  rw [isColorEmbed_iff, isColorHom_iff]
  refine ⟨fin4_injective_of_pairwise_ne hab.symm hax.symm hay.symm hbx.symm hby.symm hxy,
    ?_, ?_, ?_⟩
  · intro u hu; fin_cases u <;> simp_all
  · intro u hu; fin_cases u <;> simp_all
  · rw [TauCeti.UniformHypergraph.isHom_iff]
    intro e he; simp only [configJ_one, configJ2_edges, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · convert he1 using 1; ext z; simp only [mem_image, mem_insert, mem_singleton,
        Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
        IsEmpty.exists_iff, or_false]; tauto
    · convert he2 using 1; ext z; simp only [mem_image, mem_insert, mem_singleton,
        Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
        IsEmpty.exists_iff, or_false]; tauto

private lemma isColorEmbed_J1_of_edges_B {V : Type*} [DecidableEq V] {L : TwoColoredThreeGraph V}
    {x y c b : V} (hxA : x ∈ L.partA) (hyA : y ∈ L.partA) (hcB : c ∈ L.partB) (hbB : b ∈ L.partB)
    (hxy : x ≠ y) (hcx : x ≠ c) (hxb : x ≠ b) (hcy : y ≠ c) (hyb : y ≠ b) (hcb : b ≠ c)
    (he1 : insert c {x, y} ∈ L.graph.edges) (he2 : insert c {x, b} ∈ L.graph.edges) :
    IsColorEmbed (configJ 1) L ![x, y, c, b] := by
  rw [isColorEmbed_iff, isColorHom_iff]
  refine ⟨fin4_injective_of_pairwise_ne hxy hcx hxb hcy hyb hcb.symm, ?_, ?_, ?_⟩
  · intro u hu; fin_cases u <;> simp_all
  · intro u hu; fin_cases u <;> simp_all
  · rw [TauCeti.UniformHypergraph.isHom_iff]
    intro e he; simp only [configJ_one, configJ2_edges, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · convert he1 using 1; ext z; simp only [mem_image, mem_insert, mem_singleton,
        Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
        IsEmpty.exists_iff, or_false]; tauto
    · convert he2 using 1; ext z; simp only [mem_image, mem_insert, mem_singleton,
        Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
        IsEmpty.exists_iff, or_false]; tauto

private lemma isColorEmbed_J2_of_edges {V : Type*} [DecidableEq V] {L : TwoColoredThreeGraph V}
    {x c y b : V} (hxB : x ∈ L.partB) (hcB : c ∈ L.partB) (hyB : y ∈ L.partB) (hbA : b ∈ L.partA)
    (hcx : x ≠ c) (hxy : x ≠ y) (hxb : x ≠ b) (hcy : y ≠ c) (hcb : b ≠ c) (hyb : y ≠ b)
    (he1 : insert c {x, y} ∈ L.graph.edges) (he2 : insert c {x, b} ∈ L.graph.edges) :
    IsColorEmbed (configJ 2) L ![x, c, y, b] := by
  rw [isColorEmbed_iff, isColorHom_iff]
  refine ⟨fin4_injective_of_pairwise_ne hcx hxy hxb hcy.symm hcb.symm hyb, ?_, ?_, ?_⟩
  · intro u hu; fin_cases u <;> simp_all
  · intro u hu; fin_cases u <;> simp_all
  · rw [TauCeti.UniformHypergraph.isHom_iff]
    intro e he
    simp only [configJ_two, configJ1Sw_eq, TwoColoredThreeGraph.swapColors_graph, configJ1_edges,
      mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · convert he1 using 1; ext z; simp [or_left_comm]
    · convert he2 using 1; ext z; simp [or_left_comm]

/-- Label propagation across good pairs: in a $\mathcal{J}$-free `β`-balanced two-colored `3`-graph
`L` (`β / 2 + 2 * η < 1 / 2`), any good monochromatic pair `{x, y}` and good mixed pair `{x, b}`
sharing `x` carry opposite pair labels. -/
theorem pairLabel_mixed_ne_of_good {V : Type*} [Fintype V] [DecidableEq V]
    (L : TwoColoredThreeGraph V) (hfree : ∀ i : Fin 4, IsColorFree (configJ i) L)
    {β η : ℝ} (hη : 0 < η) (hβη : β / 2 + 2 * η < 1 / 2)
    (hbal : |(#L.partA : ℝ) - (#L.partB : ℝ)| ≤ β * (Fintype.card V : ℝ))
    {x y b : V} (hxy_good : {x, y} ∈ goodPairs L η) (hxb_good : {x, b} ∈ goodPairs L η)
    (hsame : (x ∈ L.partA ∧ y ∈ L.partA ∧ b ∈ L.partB) ∨
      (x ∈ L.partB ∧ y ∈ L.partB ∧ b ∈ L.partA)) :
    pairLabel L {x, b} ≠ pairLabel L {x, y} := by
  set n : ℕ := Fintype.card V
  have hxy2 : #({x, y} : Finset V) = 2 := (mem_powersetCard.mp (mem_filter.mp hxy_good).1).2
  have hxb2 : #({x, b} : Finset V) = 2 := (mem_powersetCard.mp (mem_filter.mp hxb_good).1).2
  have hxy_ne : x ≠ y := by intro h; simp [h] at hxy2
  have hxb_ne : x ≠ b := by intro h; simp [h] at hxb2
  have hyb_ne : y ≠ b := by
    rcases hsame with ⟨_, hyA, hbB⟩ | ⟨_, hyB, hbA⟩
    · exact fun h ↦ L.not_mem_partB_of_mem_partA hyA (h ▸ hbB)
    · exact fun h ↦ L.not_mem_partA_of_mem_partB hyB (h ▸ hbA)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 2 ≤ n := by
      have := (card_le_card (subset_univ ({x, y} : Finset V))).trans_eq (card_univ (α := V))
      omega
    exact_mod_cast (by omega : 0 < n)
  have hdeg_xy : (1 / 2 - η) * (n : ℝ) ≤ (L.graph.codegree {x, y} : ℝ) :=
    (mem_filter.mp hxy_good).2
  have hdeg_xb : (1 / 2 - η) * (n : ℝ) ≤ (L.graph.codegree {x, b} : ℝ) :=
    (mem_filter.mp hxb_good).2
  have hη_lt : η < 1 / 2 := by
    have : 0 ≤ β * (n : ℝ) := (abs_nonneg _).trans hbal
    have hβ0 : 0 ≤ β := nonneg_of_mul_nonneg_left this hn_pos
    linarith
  have hpos_xy : 0 < L.graph.codegree {x, y} := by
    have : (0 : ℝ) < (1 / 2 - η) * (n : ℝ) := mul_pos (by linarith) hn_pos
    exact_mod_cast (this.trans_le hdeg_xy)
  have hpos_xb : 0 < L.graph.codegree {x, b} := by
    have : (0 : ℝ) < (1 / 2 - η) * (n : ℝ) := mul_pos (by linarith) hn_pos
    exact_mod_cast (this.trans_le hdeg_xb)
  have hbnd := card_part_bounds L hbal
  intro hEq
  rcases link_subset_part_of_jFree L hfree hxy2 hpos_xy with
    ⟨hl_xy, _, hall_xy, _⟩ | ⟨hl_xy, _, hall_xy, _⟩
  · have hl_xb : pairLabel L {x, b} = false := hEq.trans hl_xy
    rcases link_subset_part_of_jFree L hfree hxb2 hpos_xb with
      ⟨_, _, hall_xb, _⟩ | ⟨ht, _⟩
    · have hc_xy : (#(linkA L {x, y}) : ℝ) = (L.graph.codegree {x, y} : ℝ) := by
        rw [← hall_xy, card_linkAll_eq_codegree L hxy2]
      have hc_xb : (#(linkA L {x, b}) : ℝ) = (L.graph.codegree {x, b} : ℝ) := by
        rw [← hall_xb, card_linkAll_eq_codegree L hxb2]
      have hgt : #L.partA < #(linkA L {x, y}) + #(linkA L {x, b}) := by
        have hltR : (#L.partA : ℝ) < (#(linkA L {x, y}) : ℝ) + (#(linkA L {x, b}) : ℝ) := by
          have : (1 / 2 + β / 2) * (n : ℝ) < 2 * ((1 / 2 - η) * (n : ℝ)) := by nlinarith
          linarith [hbnd.2.1]
        exact_mod_cast hltR
      have hunion : linkA L {x, y} ∪ linkA L {x, b} ⊆ L.partA :=
        union_subset (linkA_subset_partA L _) (linkA_subset_partA L _)
      have hinter_pos : 0 < #(linkA L {x, y} ∩ linkA L {x, b}) := by
        have h1 := card_union_add_card_inter (linkA L {x, y}) (linkA L {x, b})
        have h2 := card_le_card hunion
        omega
      rcases card_pos.mp hinter_pos with ⟨a, ha⟩
      rcases mem_inter.mp ha with ⟨ha_xy, ha_xb⟩
      rcases mem_linkA_iff.mp ha_xy with ⟨haA, he_xya⟩
      rcases mem_linkA_iff.mp ha_xb with ⟨_, he_xba⟩
      have hax : x ≠ a := fun h ↦ notMem_of_insert_mem_edges hxy2 he_xya (by simp [h])
      have hay : y ≠ a := fun h ↦ notMem_of_insert_mem_edges hxy2 he_xya (by simp [h])
      have hab : b ≠ a := fun h ↦ notMem_of_insert_mem_edges hxb2 he_xba (by simp [h])
      rcases hsame with ⟨hxA, hyA, hbB⟩ | ⟨hxB, hyB, hbA⟩
      · exact isColorFree_iff.mp (hfree 0) ⟨_, isColorEmbed_J0_of_edges hxA hyA haA hbB hax
          hxy_ne hxb_ne hay hab hyb_ne he_xya he_xba⟩
      · exact isColorFree_iff.mp (hfree 1) ⟨_, isColorEmbed_J1_of_edges_A haA hbA hxB hyB hab
          hax hay hxb_ne hyb_ne hxy_ne he_xba he_xya⟩
    · exact Bool.false_ne_true (hl_xb.symm.trans ht)
  · have hl_xb : pairLabel L {x, b} = true := hEq.trans hl_xy
    rcases link_subset_part_of_jFree L hfree hxb2 hpos_xb with
      ⟨hf, _⟩ | ⟨_, _, hall_xb, _⟩
    · exact Bool.false_ne_true (hf.symm.trans hl_xb)
    · have hc_xy : (#(linkB L {x, y}) : ℝ) = (L.graph.codegree {x, y} : ℝ) := by
        rw [← hall_xy, card_linkAll_eq_codegree L hxy2]
      have hc_xb : (#(linkB L {x, b}) : ℝ) = (L.graph.codegree {x, b} : ℝ) := by
        rw [← hall_xb, card_linkAll_eq_codegree L hxb2]
      have hgt : #L.partB < #(linkB L {x, y}) + #(linkB L {x, b}) := by
        have hltR : (#L.partB : ℝ) < (#(linkB L {x, y}) : ℝ) + (#(linkB L {x, b}) : ℝ) := by
          have : (1 / 2 + β / 2) * (n : ℝ) < 2 * ((1 / 2 - η) * (n : ℝ)) := by nlinarith
          linarith [hbnd.2.2.2]
        exact_mod_cast hltR
      have hunion : linkB L {x, y} ∪ linkB L {x, b} ⊆ L.partB :=
        union_subset (linkB_subset_partB L _) (linkB_subset_partB L _)
      have hinter_pos : 0 < #(linkB L {x, y} ∩ linkB L {x, b}) := by
        have h1 := card_union_add_card_inter (linkB L {x, y}) (linkB L {x, b})
        have h2 := card_le_card hunion
        omega
      rcases card_pos.mp hinter_pos with ⟨c, hc⟩
      rcases mem_inter.mp hc with ⟨hc_xy, hc_xb⟩
      rcases mem_linkB_iff.mp hc_xy with ⟨hcB, he_xyc⟩
      rcases mem_linkB_iff.mp hc_xb with ⟨_, he_xbc⟩
      have hcx : x ≠ c := fun h ↦ notMem_of_insert_mem_edges hxy2 he_xyc (by simp [h])
      have hcy : y ≠ c := fun h ↦ notMem_of_insert_mem_edges hxy2 he_xyc (by simp [h])
      have hcb : b ≠ c := fun h ↦ notMem_of_insert_mem_edges hxb2 he_xbc (by simp [h])
      rcases hsame with ⟨hxA, hyA, hbB⟩ | ⟨hxB, hyB, hbA⟩
      · exact isColorFree_iff.mp (hfree 1) ⟨_, isColorEmbed_J1_of_edges_B hxA hyA hcB hbB hxy_ne
          hcx hxb_ne hcy hyb_ne hcb he_xyc he_xbc⟩
      · exact isColorFree_iff.mp (hfree 2) ⟨_, isColorEmbed_J2_of_edges hxB hcB hyB hbA hcx
          hxy_ne hxb_ne hcy hcb hyb_ne he_xyc he_xbc⟩

/-! ### 4. Monochromatic core extraction -/

private lemma exists_low_badDeg_subset_partA {V : Type*} [Fintype V] [DecidableEq V]
    (L : TwoColoredThreeGraph V) {β η : ℝ} (hβ : 0 < β) (hη : 0 < η)
    (hη_small : η ≤ 1 / 10) (hβ_small : 2 * β < η ^ 3) (hn : 4 ≤ (Fintype.card V : ℝ))
    (hbad : (#(badPairs L η) : ℝ) ≤ 2 * β * η⁻¹ * (Fintype.card V : ℝ) ^ 2)
    (hbal : |(#L.partA : ℝ) - (#L.partB : ℝ)| ≤ β * (Fintype.card V : ℝ)) :
    ∃ A' : Finset V, A' ⊆ L.partA ∧
      (#(L.partA \ A') : ℝ) ≤ 4 * β * (η ^ 2)⁻¹ * (Fintype.card V : ℝ) ∧
      ∀ x ∈ A', ∃ y ∈ L.partA, {x, y} ∈ goodPairs L η := by
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hβ_le : β < 1 / 2000 := by
    have : η ^ 3 ≤ (1 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ hη.le hη_small 3
    linarith
  have hbnd := card_part_bounds L hbal
  let badDegA (x : V) : ℕ := #(L.partA.filter fun y ↦ y ≠ x ∧ {x, y} ∈ badPairs L η)
  let A' : Finset V := L.partA.filter fun x ↦ (badDegA x : ℝ) ≤ η * (n : ℝ)
  have hsum_badA : ∑ x ∈ L.partA, badDegA x ≤ 2 * #(badPairs L η) := by
    let S := (L.partA ×ˢ L.partA).filter fun xy ↦ xy.1 ≠ xy.2 ∧ {xy.1, xy.2} ∈ badPairs L η
    have hsum_eq : ∑ x ∈ L.partA, badDegA x = #S := by
      rw [card_filter, sum_product]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← card_filter]
      exact congrArg Finset.card (Finset.filter_congr fun _ _ ↦ by rw [ne_comm])
    rw [hsum_eq]
    have hfib : ∀ p ∈ badPairs L η,
        #(S.filter fun xy ↦ ({xy.1, xy.2} : Finset V) = p) ≤ 2 := by
      intro p hp
      have hp2 : #p = 2 := (mem_powersetCard.mp (mem_filter.mp hp).1).2
      rcases card_eq_two.mp hp2 with ⟨u, v, _, rfl⟩
      have hsub : (S.filter fun xy ↦ ({xy.1, xy.2} : Finset V) = {u, v}) ⊆
          ({(u, v)} ∪ {(v, u)} : Finset (V × V)) := by
        intro xy hxy
        rcases xy with ⟨x, y⟩
        have heq : ({x, y} : Finset V) = {u, v} := (mem_filter.mp hxy).2
        have hne : x ≠ y := (mem_filter.mp (mem_filter.mp hxy).1).2.1
        have hx : x ∈ ({u, v} : Finset V) := heq ▸ mem_insert_self x ({y} : Finset V)
        have hy : y ∈ ({u, v} : Finset V) := heq ▸ mem_insert_of_mem (mem_singleton_self y)
        simp only [mem_insert, mem_singleton] at hx hy
        simp only [mem_union, mem_singleton, Prod.mk.injEq]
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hne
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd rfl hne
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (by simp))
    have hcov : S ⊆ (badPairs L η).biUnion fun p ↦
        S.filter fun xy ↦ ({xy.1, xy.2} : Finset V) = p := by
      intro xy hxy
      exact mem_biUnion.mpr ⟨{xy.1, xy.2}, (mem_filter.mp hxy).2.2, mem_filter.mpr ⟨hxy, rfl⟩⟩
    calc #S ≤ #((badPairs L η).biUnion fun p ↦
          S.filter fun xy ↦ ({xy.1, xy.2} : Finset V) = p) := card_le_card hcov
      _ ≤ ∑ p ∈ badPairs L η, #(S.filter fun xy ↦ ({xy.1, xy.2} : Finset V) = p) :=
          card_biUnion_le
      _ ≤ ∑ _p ∈ badPairs L η, 2 := sum_le_sum hfib
      _ = 2 * #(badPairs L η) := by rw [sum_const, smul_eq_mul, mul_comm]
  have hdiff1 : (#(L.partA \ A') : ℝ) ≤ 4 * β * (η ^ 2)⁻¹ * (n : ℝ) := by
    have hs : L.partA \ A' = L.partA.filter fun x ↦ ¬ (badDegA x : ℝ) ≤ η * (n : ℝ) := by
      ext x
      simp only [A', mem_sdiff, mem_filter]
      exact ⟨fun ⟨hx, hnot⟩ ↦ ⟨hx, fun hle ↦ hnot ⟨hx, hle⟩⟩,
        fun ⟨hx, hnot⟩ ↦ ⟨hx, fun ⟨_, hle⟩ ↦ hnot hle⟩⟩
    have hle : (#(L.partA \ A') : ℝ) * (η * (n : ℝ)) ≤ ∑ x ∈ L.partA, (badDegA x : ℝ) := by
      calc (#(L.partA \ A') : ℝ) * (η * (n : ℝ))
          = ∑ _x ∈ L.partA \ A', η * (n : ℝ) := by simp [nsmul_eq_mul]
        _ ≤ ∑ x ∈ L.partA \ A', (badDegA x : ℝ) := by
            refine sum_le_sum fun x hx ↦ ?_
            rw [hs, mem_filter] at hx; linarith
        _ ≤ ∑ x ∈ L.partA, (badDegA x : ℝ) :=
            sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ ↦ Nat.cast_nonneg _
    have hsumR : (∑ x ∈ L.partA, (badDegA x : ℝ)) ≤ 4 * β * η⁻¹ * (n : ℝ) ^ 2 := by
      have hcast : (∑ x ∈ L.partA, (badDegA x : ℝ)) ≤ 2 * (#(badPairs L η) : ℝ) := by
        rw [← Nat.cast_sum, ← Nat.cast_ofNat, ← Nat.cast_mul]
        exact Nat.cast_le.mpr hsum_badA
      linarith
    have hηn : 0 < η * (n : ℝ) := mul_pos hη hn_pos
    calc (#(L.partA \ A') : ℝ)
        ≤ 4 * β * η⁻¹ * (n : ℝ) ^ 2 / (η * (n : ℝ)) := (le_div_iff₀ hηn).mpr (hle.trans hsumR)
      _ = 4 * β * (η ^ 2)⁻¹ * (n : ℝ) := by field_simp [hn_pos.ne', hη.ne']
  refine ⟨A', filter_subset _ _, hdiff1, ?_⟩
  intro x hx
  rcases mem_filter.mp hx with ⟨hxA, hdeg⟩
  let badX : Finset V := L.partA.filter fun y ↦ y ≠ x ∧ {x, y} ∈ badPairs L η
  have hA_low : (1 / 2 - β / 2) * (n : ℝ) ≤ (#L.partA : ℝ) := hbnd.1
  have hcA : (0 : ℝ) < (#L.partA : ℝ) - 1 - η * (n : ℝ) := by
    have hcoef : (1 / 2 - 1 / 2000 / 2 - 1 / 10 : ℝ) ≤ 1 / 2 - β / 2 - η := by linarith
    have hpos_coef : (0 : ℝ) ≤ 1 / 2 - 1 / 2000 / 2 - 1 / 10 := by norm_num
    have hlow : (1 / 2 - 1 / 2000 / 2 - 1 / 10) * 4 ≤ (1 / 2 - β / 2 - η) * (n : ℝ) :=
      mul_le_mul hcoef hn (by norm_num) (by linarith [hcoef, hpos_coef])
    have hnum : (0 : ℝ) < (1 / 2 - 1 / 2000 / 2 - 1 / 10) * 4 - 1 := by norm_num
    have halg : (1 / 2 - β / 2 - η) * (n : ℝ) = (1 / 2 - β / 2) * (n : ℝ) - η * (n : ℝ) := by
      ring
    have hsub1 : (1 / 2 - β / 2) * (n : ℝ) - η * (n : ℝ) ≤ (#L.partA : ℝ) - η * (n : ℝ) :=
      sub_le_sub_right hA_low _
    have h1 : (1 / 2 - 1 / 2000 / 2 - 1 / 10) * 4 ≤ (#L.partA : ℝ) - η * (n : ℝ) :=
      hlow.trans (halg ▸ hsub1)
    linarith [hnum, h1]
  have herase : #(L.partA.erase x) = #L.partA - 1 := card_erase_of_mem hxA
  have hApos : 1 ≤ #L.partA := by
    have h1lt : (1 : ℝ) < (#L.partA : ℝ) := by
      have : 0 ≤ η * (n : ℝ) := by positivity
      linarith
    exact_mod_cast h1lt.le
  have hlt_nat : #badX < #(L.partA.erase x) := by
    have hR : (#badX : ℝ) < (#(L.partA.erase x) : ℝ) := by
      have hbad_eq : (#badX : ℝ) = (badDegA x : ℝ) := rfl
      have hdeg' : (badDegA x : ℝ) ≤ η * (n : ℝ) := hdeg
      rw [hbad_eq, herase, Nat.cast_sub hApos, Nat.cast_one]
      linarith
    exact_mod_cast hR
  have hsd := le_card_sdiff badX (L.partA.erase x)
  have hcard_cand : 0 < #(L.partA.erase x \ badX) := by omega
  rcases card_pos.mp hcard_cand with ⟨y, hy⟩
  rcases mem_sdiff.mp hy with ⟨hy_er, hy_not_bad⟩
  rcases mem_erase.mp hy_er with ⟨hyx, hyA⟩
  have hp2 : ({x, y} : Finset V) ∈ (Finset.univ : Finset V).powersetCard 2 :=
    mem_powersetCard.mpr ⟨subset_univ _, card_pair hyx.symm⟩
  have hnot_bad : {x, y} ∉ badPairs L η := fun hb ↦
    hy_not_bad (mem_filter.mpr ⟨hyA, hyx, hb⟩)
  refine ⟨y, hyA, mem_filter.mpr ⟨hp2, ?_⟩⟩
  by_contra hng
  exact hnot_bad (mem_filter.mpr ⟨hp2, hng⟩)

private lemma exists_monochromatic_core_partA {V : Type*} [Fintype V] [DecidableEq V]
    (L : TwoColoredThreeGraph V) (hfree : ∀ i : Fin 4, IsColorFree (configJ i) L)
    {β η : ℝ} (hβ : 0 < β) (hη : 0 < η)
    (hη_small : η ≤ 1 / 10) (hβ_small : 2 * β < η ^ 3)
    (hn : 4 ≤ (Fintype.card V : ℝ))
    (hbad : (#(badPairs L η) : ℝ) ≤ 2 * β * η⁻¹ * (Fintype.card V : ℝ) ^ 2)
    (hbal : |(#L.partA : ℝ) - (#L.partB : ℝ)| ≤ β * (Fintype.card V : ℝ)) :
    ∃ (A₀ : Finset V) (sA : Bool), A₀ ⊆ L.partA ∧
      (#(L.partA \ A₀) : ℝ) ≤ (6 * β * (η ^ 2)⁻¹ + η) * (Fintype.card V : ℝ) ∧
      (∀ x ∈ A₀, ∃ y ∈ L.partA, {x, y} ∈ goodPairs L η ∧ pairLabel L {x, y} = sA) ∧
      (∀ x ∈ A₀, ∀ y ∈ A₀, {x, y} ∈ goodPairs L η → pairLabel L {x, y} = sA) := by
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hβ_le : β < 1 / 2000 := by
    have : η ^ 3 ≤ (1 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ hη.le hη_small 3
    linarith
  have hβη : β / 2 + 2 * η < 1 / 2 := by linarith
  have hbnd := card_part_bounds L hbal
  obtain ⟨A', hA'_sub, hdiff1, hex_good⟩ :=
    exists_low_badDeg_subset_partA L hβ hη hη_small hβ_small hn hbad hbal
  let conflict (x : V) : Prop :=
    (∃ y₁ ∈ L.partA, {x, y₁} ∈ goodPairs L η ∧ pairLabel L {x, y₁} = false) ∧
      (∃ y₂ ∈ L.partA, {x, y₂} ∈ goodPairs L η ∧ pairLabel L {x, y₂} = true)
  classical
  let C : Finset V := A'.filter conflict
  have hC_sub : C ⊆ L.partA := (filter_subset _ _).trans hA'_sub
  have hC_bad : ∀ x ∈ C, ∀ b ∈ L.partB, ({x, b} : Finset V) ∈ badPairs L η := by
    intro x hx b hbB
    rcases mem_filter.mp hx with ⟨hxA', ⟨y₁, hy₁A, hg₁, hl₁⟩, ⟨y₂, hy₂A, hg₂, hl₂⟩⟩
    have hxA : x ∈ L.partA := hA'_sub hxA'
    have hxb_ne : x ≠ b := fun h ↦ L.not_mem_partB_of_mem_partA hxA (h ▸ hbB)
    have hp2 : ({x, b} : Finset V) ∈ (Finset.univ : Finset V).powersetCard 2 :=
      mem_powersetCard.mpr ⟨subset_univ _, card_pair hxb_ne⟩
    refine mem_filter.mpr ⟨hp2, fun hge ↦ ?_⟩
    have hg_xb : {x, b} ∈ goodPairs L η := mem_filter.mpr ⟨hp2, hge⟩
    have hne1 := pairLabel_mixed_ne_of_good L hfree hη hβη hbal hg₁ hg_xb (Or.inl ⟨hxA, hy₁A, hbB⟩)
    have hne2 := pairLabel_mixed_ne_of_good L hfree hη hβη hbal hg₂ hg_xb (Or.inl ⟨hxA, hy₂A, hbB⟩)
    rw [hl₁] at hne1; rw [hl₂] at hne2
    cases hpl : pairLabel L {x, b} <;> simp [hpl] at hne1 hne2
  have hcard_C : (#C : ℝ) ≤ 6 * β * η⁻¹ * (n : ℝ) := by
    have hprod_inj : #(C ×ˢ L.partB) ≤ #(badPairs L η) :=
      card_product_le_of_disjoint_pairs_mem (L.disjoint_parts.mono_left hC_sub) hC_bad
    have hB_ge : (1 / 3 : ℝ) * (n : ℝ) ≤ (#L.partB : ℝ) := by
      have h1 : (1 / 3 : ℝ) * (n : ℝ) ≤ (1 / 2 - β / 2) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
      linarith [hbnd.2.2.1]
    have hB_pos : 0 < (1 / 3 : ℝ) * (n : ℝ) := by positivity
    have hmul : (#C : ℝ) * ((1 / 3 : ℝ) * (n : ℝ)) ≤ 2 * β * η⁻¹ * (n : ℝ) ^ 2 := by
      calc (#C : ℝ) * ((1 / 3 : ℝ) * (n : ℝ))
          ≤ (#C : ℝ) * (#L.partB : ℝ) := by gcongr
        _ = (#(C ×ˢ L.partB) : ℝ) := by rw [card_product, Nat.cast_mul]
        _ ≤ (#(badPairs L η) : ℝ) := by exact_mod_cast hprod_inj
        _ ≤ 2 * β * η⁻¹ * (n : ℝ) ^ 2 := hbad
    calc (#C : ℝ) ≤ 2 * β * η⁻¹ * (n : ℝ) ^ 2 / ((1 / 3 : ℝ) * (n : ℝ)) :=
          (le_div_iff₀ hB_pos).mpr hmul
      _ = 6 * β * η⁻¹ * (n : ℝ) := by field_simp [hn_pos.ne', hη.ne']; ring
  let A'' : Finset V := A' \ C
  let A_false : Finset V := A''.filter fun x ↦
    ∃ y ∈ L.partA, {x, y} ∈ goodPairs L η ∧ pairLabel L {x, y} = false
  let A_true : Finset V := A''.filter fun x ↦
    ∃ y ∈ L.partA, {x, y} ∈ goodPairs L η ∧ pairLabel L {x, y} = true
  have hA''_part : A_false ∪ A_true = A'' ∧ Disjoint A_false A_true := by
    refine ⟨?_, disjoint_iff_ne.mpr ?_⟩
    · ext x; simp only [mem_union, A_false, A_true, mem_filter]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
      rcases hex_good x (mem_sdiff.mp hx).1 with ⟨y, hyA, hg⟩
      cases hl : pairLabel L {x, y}
      · exact Or.inl ⟨hx, y, hyA, hg, hl⟩
      · exact Or.inr ⟨hx, y, hyA, hg, hl⟩
    · rintro x hx z hz rfl
      rcases mem_filter.mp hx with ⟨hxA'', hfalse⟩
      rcases mem_filter.mp hz with ⟨_, htrue⟩
      exact (mem_sdiff.mp hxA'').2 (mem_filter.mpr ⟨(mem_sdiff.mp hxA'').1, hfalse, htrue⟩)
  have hcross_bad : ∀ x ∈ A_false, ∀ y ∈ A_true, ({x, y} : Finset V) ∈ badPairs L η := by
    intro x hx y hy
    have hxy_ne : x ≠ y := disjoint_iff_ne.mp hA''_part.2 x hx y hy
    have hp2 : ({x, y} : Finset V) ∈ (Finset.univ : Finset V).powersetCard 2 :=
      mem_powersetCard.mpr ⟨subset_univ _, card_pair hxy_ne⟩
    refine mem_filter.mpr ⟨hp2, fun hge ↦ ?_⟩
    have hg : {x, y} ∈ goodPairs L η := mem_filter.mpr ⟨hp2, hge⟩
    have hxA : x ∈ L.partA := hA'_sub (mem_sdiff.mp (mem_filter.mp hx).1).1
    have hyA : y ∈ L.partA := hA'_sub (mem_sdiff.mp (mem_filter.mp hy).1).1
    cases hl : pairLabel L {x, y}
    · have hyA'' := (mem_filter.mp hy).1
      have hcomm : ({y, x} : Finset V) = {x, y} := pair_comm y x
      exact (mem_sdiff.mp hyA'').2 (mem_filter.mpr ⟨(mem_sdiff.mp hyA'').1,
        ⟨x, hxA, hcomm ▸ hg, hcomm ▸ hl⟩, (mem_filter.mp hy).2⟩)
    · have hxA'' := (mem_filter.mp hx).1
      exact (mem_sdiff.mp hxA'').2 (mem_filter.mpr ⟨(mem_sdiff.mp hxA'').1,
        (mem_filter.mp hx).2, ⟨y, hyA, hg, hl⟩⟩)
  have hmin_lt : (#A_false : ℝ) < η * (n : ℝ) ∨ (#A_true : ℝ) < η * (n : ℝ) := by
    by_contra hboth; push Not at hboth
    have hprod_le : #(A_false ×ˢ A_true) ≤ #(badPairs L η) :=
      card_product_le_of_disjoint_pairs_mem hA''_part.2 hcross_bad
    have hge : η ^ 2 * (n : ℝ) ^ 2 ≤ (#(badPairs L η) : ℝ) := by
      calc η ^ 2 * (n : ℝ) ^ 2 = (η * (n : ℝ)) * (η * (n : ℝ)) := by ring
        _ ≤ (#A_false : ℝ) * (#A_true : ℝ) := mul_le_mul hboth.1 hboth.2 (by positivity)
            (le_trans (by positivity) hboth.1)
        _ = (#(A_false ×ˢ A_true) : ℝ) := by rw [card_product, Nat.cast_mul]
        _ ≤ (#(badPairs L η) : ℝ) := by exact_mod_cast hprod_le
    have hlt : 2 * β * η⁻¹ * (n : ℝ) ^ 2 < η ^ 2 * (n : ℝ) ^ 2 := by
      have h1 : 2 * β * η⁻¹ < η ^ 2 := by
        rw [mul_inv_lt_iff₀ hη]; linarith [show η ^ 2 * η = η ^ 3 by ring]
      exact mul_lt_mul_of_pos_right h1 (by positivity)
    linarith
  have hC_bound2 : 6 * β * η⁻¹ * (n : ℝ) ≤ 2 * β * (η ^ 2)⁻¹ * (n : ℝ) := by
    have h1 : 6 * η⁻¹ ≤ 2 * (η ^ 2)⁻¹ := by
      rw [show 6 * η⁻¹ = 6 / η by ring, show 2 * (η ^ 2)⁻¹ = 2 / η ^ 2 by ring,
        div_le_div_iff₀ hη (pow_pos hη 2)]
      nlinarith
    calc 6 * β * η⁻¹ * (n : ℝ) = β * (n : ℝ) * (6 * η⁻¹) := by ring
      _ ≤ β * (n : ℝ) * (2 * (η ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * β * (η ^ 2)⁻¹ * (n : ℝ) := by ring
  rcases hmin_lt with hfalse_lt | htrue_lt
  · refine ⟨A_true, true, (filter_subset _ _).trans (sdiff_subset.trans hA'_sub), ?_,
      fun _ hx ↦ (mem_filter.mp hx).2, ?_⟩
    · have hsub : L.partA \ A_true ⊆ (L.partA \ A') ∪ C ∪ A_false := by
        intro x hx
        rcases mem_sdiff.mp hx with ⟨hxA, hnx⟩
        by_cases hxA' : x ∈ A'
        · by_cases hxC : x ∈ C
          · exact mem_union_left _ (mem_union_right _ hxC)
          · have hxA'' : x ∈ A'' := mem_sdiff.mpr ⟨hxA', hxC⟩
            rw [← hA''_part.1, mem_union] at hxA''
            exact mem_union_right _ (hxA''.resolve_right hnx)
        · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hxA, hxA'⟩))
      have hcard_u : #(L.partA \ A_true) ≤ #(L.partA \ A') + #C + #A_false :=
        (card_le_card hsub).trans ((card_union_le _ _).trans
          (Nat.add_le_add_right (card_union_le _ _) _))
      have hR : (#(L.partA \ A_true) : ℝ) ≤ (#(L.partA \ A') : ℝ) + (#C : ℝ) + (#A_false : ℝ) := by
        exact_mod_cast hcard_u
      linarith
    · intro x hx y hy hg
      cases hl : pairLabel L {x, y}
      · exfalso
        have hxA'' := (mem_filter.mp hx).1
        have hyA : y ∈ L.partA := hA'_sub (mem_sdiff.mp (mem_filter.mp hy).1).1
        exact (mem_sdiff.mp hxA'').2 (mem_filter.mpr ⟨(mem_sdiff.mp hxA'').1,
          ⟨y, hyA, hg, hl⟩, (mem_filter.mp hx).2⟩)
      · rfl
  · refine ⟨A_false, false, (filter_subset _ _).trans (sdiff_subset.trans hA'_sub), ?_,
      fun _ hx ↦ (mem_filter.mp hx).2, ?_⟩
    · have hsub : L.partA \ A_false ⊆ (L.partA \ A') ∪ C ∪ A_true := by
        intro x hx
        rcases mem_sdiff.mp hx with ⟨hxA, hnx⟩
        by_cases hxA' : x ∈ A'
        · by_cases hxC : x ∈ C
          · exact mem_union_left _ (mem_union_right _ hxC)
          · have hxA'' : x ∈ A'' := mem_sdiff.mpr ⟨hxA', hxC⟩
            rw [← hA''_part.1, mem_union] at hxA''
            exact mem_union_right _ (hxA''.resolve_left hnx)
        · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hxA, hxA'⟩))
      have hcard_u : #(L.partA \ A_false) ≤ #(L.partA \ A') + #C + #A_true :=
        (card_le_card hsub).trans ((card_union_le _ _).trans
          (Nat.add_le_add_right (card_union_le _ _) _))
      have hR : (#(L.partA \ A_false) : ℝ) ≤ (#(L.partA \ A') : ℝ) + (#C : ℝ) + (#A_true : ℝ) := by
        exact_mod_cast hcard_u
      linarith
    · intro x hx y hy hg
      cases hl : pairLabel L {x, y}
      · rfl
      · exfalso
        have hxA'' := (mem_filter.mp hx).1
        have hyA : y ∈ L.partA := hA'_sub (mem_sdiff.mp (mem_filter.mp hy).1).1
        exact (mem_sdiff.mp hxA'').2 (mem_filter.mpr ⟨(mem_sdiff.mp hxA'').1,
          (mem_filter.mp hx).2, ⟨y, hyA, hg, hl⟩⟩)

private lemma pairLabel_swapColors_of_good {V : Type*} [Fintype V] [DecidableEq V]
    (L : TwoColoredThreeGraph V) (hfree : ∀ i : Fin 4, IsColorFree (configJ i) L)
    {η : ℝ} (hη : η < 1 / 2) {p : Finset V} (hg : p ∈ goodPairs L η) :
    pairLabel L.swapColors p = !(pairLabel L p) := by
  have hp2 : #p = 2 := (mem_powersetCard.mp (mem_filter.mp hg).1).2
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have := (card_le_card (mem_powersetCard.mp (mem_filter.mp hg).1).1).trans_eq
      (card_univ (α := V))
    exact_mod_cast (by omega : 0 < Fintype.card V)
  have hpos : 0 < L.graph.codegree p := by
    have : (0 : ℝ) < (1 / 2 - η) * (Fintype.card V : ℝ) := mul_pos (by linarith) hn_pos
    exact_mod_cast (this.trans_le (mem_filter.mp hg).2)
  rcases link_subset_part_of_jFree L hfree hp2 hpos with
    ⟨hl, _, hall, _⟩ | ⟨hl, hA0, _, _⟩
  · have hAne : (linkA L p).Nonempty := by
      apply card_pos.mp
      rwa [← hall, card_linkAll_eq_codegree L hp2]
    rw [pairLabel_def, linkB_swapColors, decide_eq_true hAne, hl]; rfl
  · have hAn : ¬ (linkA L p).Nonempty := by simp [hA0]
    rw [pairLabel_def, linkB_swapColors, decide_eq_false hAn, hl]; rfl

/-- Monochromatic core extraction in both color classes: in a $\mathcal{J}$-free dense `β`-balanced
two-colored `3`-graph `L` (`0 < η ≤ 1 / 10`, `2 * β < η ^ 3`, `1 ≤ β * n`, `4 ≤ n`), there exist
subsets `A₀ ⊆ L.partA`, `B₀ ⊆ L.partB` and labels `sA, sB : Bool` with
`#(L.partA \ A₀) + #(L.partB \ B₀) ≤ (12 * β * (η ^ 2)⁻¹ + 2 * η) * n` such that every vertex in
`A₀` (resp. `B₀`) is incident to a good `partA`-pair of label `sA` (resp. good `partB`-pair of
label `sB`) and all good pairs inside `A₀` (resp. `B₀`) carry label `sA` (resp. `sB`). -/
theorem exists_same_color_common_label_cores {V : Type*} [Fintype V] [DecidableEq V]
    (L : TwoColoredThreeGraph V) (hfree : ∀ i : Fin 4, IsColorFree (configJ i) L)
    {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) (hη_small : η ≤ 1 / 10) (hβ_small : 2 * β < η ^ 3)
    (hnβ : (1 : ℝ) ≤ β * (Fintype.card V : ℝ)) (hn4 : 4 ≤ (Fintype.card V : ℝ))
    (hbal : |(#L.partA : ℝ) - (#L.partB : ℝ)| ≤ β * (Fintype.card V : ℝ))
    (hedges : (1 / 2 - β) * ((Fintype.card V).choose 3 : ℝ) ≤ (#L.graph.edges : ℝ)) :
    ∃ (A₀ B₀ : Finset V) (sA sB : Bool),
      A₀ ⊆ L.partA ∧ B₀ ⊆ L.partB ∧
      (#(L.partA \ A₀) : ℝ) ≤ (6 * β * (η ^ 2)⁻¹ + η) * (Fintype.card V : ℝ) ∧
      (#(L.partB \ B₀) : ℝ) ≤ (6 * β * (η ^ 2)⁻¹ + η) * (Fintype.card V : ℝ) ∧
      (#(L.partA \ A₀) : ℝ) + (#(L.partB \ B₀) : ℝ) ≤
        (12 * β * (η ^ 2)⁻¹ + 2 * η) * (Fintype.card V : ℝ) ∧
      (∀ x ∈ A₀, ∃ y ∈ L.partA, {x, y} ∈ goodPairs L η ∧ pairLabel L {x, y} = sA) ∧
      (∀ x ∈ A₀, ∀ y ∈ A₀, {x, y} ∈ goodPairs L η → pairLabel L {x, y} = sA) ∧
      (∀ x ∈ B₀, ∃ y ∈ L.partB, {x, y} ∈ goodPairs L η ∧ pairLabel L {x, y} = sB) ∧
      (∀ x ∈ B₀, ∀ y ∈ B₀, {x, y} ∈ goodPairs L η → pairLabel L {x, y} = sB) := by
  have hbad := card_badPairs_le L hfree hβ hη hnβ hbal hedges
  obtain ⟨A₀, sA, hA₀_sub, hA₀_diff, hA₀_ex, hA₀_good⟩ :=
    exists_monochromatic_core_partA L hfree hβ hη hη_small hβ_small hn4 hbad hbal
  have hfree_sw := isColorFree_swapColors_configJ hfree
  have hbal_sw :
      |(#L.swapColors.partA : ℝ) - (#L.swapColors.partB : ℝ)| ≤ β * (Fintype.card V : ℝ) := by
    simpa [abs_sub_comm] using hbal
  have hbad_sw : (#(badPairs L.swapColors η) : ℝ) ≤ 2 * β * η⁻¹ * (Fintype.card V : ℝ) ^ 2 := by
    simpa using hbad
  obtain ⟨B₀, sB_sw, hB₀_sub, hB₀_diff, hB₀_ex_sw, hB₀_good_sw⟩ :=
    exists_monochromatic_core_partA L.swapColors hfree_sw hβ hη hη_small hβ_small hn4 hbad_sw
      hbal_sw
  have hB₀_sub' : B₀ ⊆ L.partB := by simpa using hB₀_sub
  have hB₀_diff' : (#(L.partB \ B₀) : ℝ) ≤ (6 * β * (η ^ 2)⁻¹ + η) * (Fintype.card V : ℝ) := by
    simpa using hB₀_diff
  let sB : Bool := !sB_sw
  have hB₀_ex : ∀ x ∈ B₀, ∃ y ∈ L.partB, {x, y} ∈ goodPairs L η ∧ pairLabel L {x, y} = sB := by
    intro x hx
    rcases hB₀_ex_sw x hx with ⟨y, hyB, hg, hl⟩
    have hg' : {x, y} ∈ goodPairs L η := by simpa using hg
    refine ⟨y, by simpa using hyB, hg', ?_⟩
    have hsw := pairLabel_swapColors_of_good L hfree (by linarith) hg'
    rw [hsw] at hl
    simpa [sB] using congrArg not hl
  have hB₀_good : ∀ x ∈ B₀, ∀ y ∈ B₀, {x, y} ∈ goodPairs L η → pairLabel L {x, y} = sB := by
    intro x hx y hy hg
    have hl := hB₀_good_sw x hx y hy (by simpa using hg)
    have hsw := pairLabel_swapColors_of_good L hfree (by linarith) hg
    rw [hsw] at hl
    simpa [sB] using congrArg not hl
  refine ⟨A₀, B₀, sA, sB, hA₀_sub, hB₀_sub', hA₀_diff, hB₀_diff', by linarith,
    hA₀_ex, hA₀_good, hB₀_ex, hB₀_good⟩

/-! ### 5. Template alignment and $\mathcal{J}$-free stability -/

private lemma card_pairs_meeting_le {V : Type*} [Fintype V] [DecidableEq V] (D : Finset V) :
    #(((Finset.univ : Finset V).powersetCard 2).filter fun p ↦ ¬ Disjoint p D) ≤
      #D * Fintype.card V := by
  have hcov : (((Finset.univ : Finset V).powersetCard 2).filter fun p ↦ ¬ Disjoint p D) ⊆
      D.biUnion fun v ↦ (Finset.univ : Finset V).image (fun w ↦ ({v, w} : Finset V)) := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpP2, hnd⟩
    rcases Finset.not_disjoint_iff.mp hnd with ⟨v, hvp, hvD⟩
    have hc1 : #(p.erase v) = 1 := by
      rw [card_erase_of_mem hvp, (mem_powersetCard.mp hpP2).2]
    rcases card_eq_one.mp hc1 with ⟨w, hw⟩
    refine mem_biUnion.mpr ⟨v, hvD, mem_image.mpr ⟨w, mem_univ w, ?_⟩⟩
    calc ({v, w} : Finset V) = insert v {w} := rfl
      _ = insert v (p.erase v) := by rw [hw]
      _ = p := insert_erase hvp
  calc #(((Finset.univ : Finset V).powersetCard 2).filter fun p ↦ ¬ Disjoint p D)
      ≤ #(D.biUnion fun v ↦ (Finset.univ : Finset V).image (fun w ↦ ({v, w} : Finset V))) :=
          card_le_card hcov
    _ ≤ ∑ v ∈ D, #((Finset.univ : Finset V).image (fun w ↦ ({v, w} : Finset V))) := card_biUnion_le
    _ ≤ ∑ _v ∈ D, Fintype.card V := sum_le_sum fun _ _ ↦ card_image_le.trans_eq card_univ
    _ = #D * Fintype.card V := by rw [sum_const, smul_eq_mul]

private lemma card_triples_meeting_le {V : Type*} [Fintype V] [DecidableEq V] (D : Finset V) :
    #(((Finset.univ : Finset V).powersetCard 3).filter fun e ↦ ¬ Disjoint e D) ≤
      #D * (Fintype.card V).choose 2 := by
  have hcov : (((Finset.univ : Finset V).powersetCard 3).filter fun e ↦ ¬ Disjoint e D) ⊆
      D.biUnion fun v ↦ ((Finset.univ : Finset V).powersetCard 2).image (insert v) := by
    intro e he
    rcases mem_filter.mp he with ⟨heP3, hnd⟩
    rcases Finset.not_disjoint_iff.mp hnd with ⟨v, hve, hvD⟩
    refine mem_biUnion.mpr ⟨v, hvD, mem_image.mpr ⟨e.erase v, ?_, insert_erase hve⟩⟩
    exact mem_powersetCard.mpr ⟨subset_univ _, by
      rw [card_erase_of_mem hve, (mem_powersetCard.mp heP3).2]⟩
  calc #(((Finset.univ : Finset V).powersetCard 3).filter fun e ↦ ¬ Disjoint e D)
      ≤ #(D.biUnion fun v ↦
          ((Finset.univ : Finset V).powersetCard 2).image (insert v)) := card_le_card hcov
    _ ≤ ∑ v ∈ D, #(((Finset.univ : Finset V).powersetCard 2).image (insert v)) := card_biUnion_le
    _ ≤ ∑ _v ∈ D, (Fintype.card V).choose 2 := sum_le_sum fun _ _ ↦
        card_image_le.trans_eq (by rw [card_powersetCard, card_univ])
    _ = #D * (Fintype.card V).choose 2 := by rw [sum_const, smul_eq_mul]

private lemma card_triples_containing_bad_le {V : Type*} [Fintype V] [DecidableEq V]
    (B : Finset (Finset V)) (hB : ∀ p ∈ B, #p = 2) :
    #(((Finset.univ : Finset V).powersetCard 3).filter fun e ↦ ∃ p ∈ B, p ⊆ e) ≤
      #B * Fintype.card V := by
  have hcov : (((Finset.univ : Finset V).powersetCard 3).filter fun e ↦ ∃ p ∈ B, p ⊆ e) ⊆
      B.biUnion fun p ↦ (Finset.univ : Finset V).image (insert · p) := by
    intro e he
    rcases mem_filter.mp he with ⟨heP3, p, hp, hpe⟩
    have hdiff : #(e \ p) = 1 := by
      rw [card_sdiff_of_subset hpe, (mem_powersetCard.mp heP3).2, hB p hp]
    rcases card_eq_one.mp hdiff with ⟨w, hw⟩
    have heq : insert w p = e := by
      calc insert w p = {w} ∪ p := by ext z; simp
        _ = (e \ p) ∪ p := by rw [hw]
        _ = e := sdiff_union_of_subset hpe
    exact mem_biUnion.mpr ⟨p, hp, mem_image.mpr ⟨w, mem_univ w, heq⟩⟩
  calc #(((Finset.univ : Finset V).powersetCard 3).filter fun e ↦ ∃ p ∈ B, p ⊆ e)
      ≤ #(B.biUnion fun p ↦ (Finset.univ : Finset V).image (insert · p)) := card_le_card hcov
    _ ≤ ∑ p ∈ B, #((Finset.univ : Finset V).image (insert · p)) := card_biUnion_le
    _ ≤ ∑ _p ∈ B, Fintype.card V := sum_le_sum fun _ _ ↦ card_image_le.trans_eq card_univ
    _ = #B * Fintype.card V := by rw [sum_const, smul_eq_mul]

private lemma core_triple_mem_template_iff {V : Type*} [DecidableEq V]
    (L : TwoColoredThreeGraph V) {s : Bool} {A₀ B₀ : Finset V}
    (hA₀_sub : A₀ ⊆ L.partA) (hB₀_sub : B₀ ⊆ L.partB)
    {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx0 : x ∈ A₀ ∨ x ∈ B₀) (hy0 : y ∈ A₀ ∨ y ∈ B₀) (hz0 : z ∈ A₀ ∨ z ∈ B₀) :
    ({x, y, z} : Finset V) ∈
        (if s = true then oddTriples L.partA L.partB else evenTriples L.partA L.partB).edges ↔
      xor (xor (decide (x ∈ B₀)) (decide (y ∈ B₀))) (decide (z ∈ B₀)) = s := by
  have hsubU : ({x, y, z} : Finset V) ⊆ L.partA ∪ L.partB := fun w _ ↦
    mem_union.mpr (L.mem_parts w)
  have hcB : #(({x, y, z} : Finset V) ∩ L.partB) =
      (if x ∈ B₀ then 1 else 0) + (if y ∈ B₀ then 1 else 0) + (if z ∈ B₀ then 1 else 0) := by
    have h1 : ({x, y, z} : Finset V) ∩ L.partB = ({x, y, z} : Finset V).filter (· ∈ L.partB) := by
      ext w; simp
    rw [h1, card_eq_sum_ones, sum_filter, sum_insert (by simp [hxy, hxz]),
      sum_insert (by simp [hyz]), sum_singleton]
    have hx : (if x ∈ L.partB then 1 else 0) = if x ∈ B₀ then 1 else 0 := by
      rcases hx0 with hxA | hxB
      · have hnxB : x ∉ L.partB := L.not_mem_partB_of_mem_partA (hA₀_sub hxA)
        have hnx0 : x ∉ B₀ := fun h ↦ hnxB (hB₀_sub h)
        simp [hnxB, hnx0]
      · simp [hB₀_sub hxB, hxB]
    have hy : (if y ∈ L.partB then 1 else 0) = if y ∈ B₀ then 1 else 0 := by
      rcases hy0 with hyA | hyB
      · have hnyB : y ∉ L.partB := L.not_mem_partB_of_mem_partA (hA₀_sub hyA)
        have hny0 : y ∉ B₀ := fun h ↦ hnyB (hB₀_sub h)
        simp [hnyB, hny0]
      · simp [hB₀_sub hyB, hyB]
    have hz : (if z ∈ L.partB then 1 else 0) = if z ∈ B₀ then 1 else 0 := by
      rcases hz0 with hzA | hzB
      · have hnzB : z ∉ L.partB := L.not_mem_partB_of_mem_partA (hA₀_sub hzA)
        have hnz0 : z ∉ B₀ := fun h ↦ hnzB (hB₀_sub h)
        simp [hnzB, hnz0]
      · simp [hB₀_sub hzB, hzB]
    omega
  have he3 : #({x, y, z} : Finset V) = 3 := by
    rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]
  have hodd3 : Odd 3 := ⟨1, rfl⟩
  have hodd1 : Odd 1 := ⟨0, rfl⟩
  have heven2 : Even 2 := ⟨1, rfl⟩
  have heven0 : Even 0 := ⟨0, rfl⟩
  cases s
  · have hite : (if false = true then oddTriples L.partA L.partB else evenTriples L.partA L.partB) =
        evenTriples L.partA L.partB := by simp
    rw [hite, mem_evenTriples_edges_iff, and_iff_right hsubU, and_iff_right he3, hcB]
    by_cases hxB : x ∈ B₀ <;> by_cases hyB : y ∈ B₀ <;> by_cases hzB : z ∈ B₀ <;>
      simp [hxB, hyB, hzB, heven0, heven2, Nat.not_even_iff_odd.mpr hodd1,
        Nat.not_even_iff_odd.mpr hodd3]
  · have hite : (if true = true then oddTriples L.partA L.partB else evenTriples L.partA L.partB) =
        oddTriples L.partA L.partB := by simp
    rw [hite, mem_oddTriples_edges_iff, and_iff_right hsubU, and_iff_right he3, hcB]
    by_cases hxB : x ∈ B₀ <;> by_cases hyB : y ∈ B₀ <;> by_cases hzB : z ∈ B₀ <;>
      simp [hxB, hyB, hzB, hodd1, hodd3, Nat.not_odd_iff_even.mpr heven0,
        Nat.not_odd_iff_even.mpr heven2]

private lemma core_pair_label_xor {V : Type*} [Fintype V] [DecidableEq V]
    (L : TwoColoredThreeGraph V) {η : ℝ} {s : Bool} {A₀ B₀ : Finset V}
    (hA₀_sub : A₀ ⊆ L.partA) (hB₀_sub : B₀ ⊆ L.partB)
    (hA₀_good : ∀ x ∈ A₀, ∀ y ∈ A₀, {x, y} ∈ goodPairs L η → pairLabel L {x, y} = s)
    (hB₀_good : ∀ x ∈ B₀, ∀ y ∈ B₀, {x, y} ∈ goodPairs L η → pairLabel L {x, y} = s)
    (hmixed : ∀ a ∈ A₀, ∀ b ∈ B₀, {a, b} ∈ goodPairs L η → pairLabel L {a, b} = !s)
    {x y : V} (hx0 : x ∈ A₀ ∨ x ∈ B₀) (hy0 : y ∈ A₀ ∨ y ∈ B₀) (hg : {x, y} ∈ goodPairs L η) :
    pairLabel L {x, y} = xor (decide (x ∈ B₀)) (xor (decide (y ∈ B₀)) s) := by
  rcases hx0 with hxA | hxB <;> rcases hy0 with hyA | hyB
  · have hnx : x ∉ B₀ := fun h ↦ L.not_mem_partB_of_mem_partA (hA₀_sub hxA) (hB₀_sub h)
    have hny : y ∉ B₀ := fun h ↦ L.not_mem_partB_of_mem_partA (hA₀_sub hyA) (hB₀_sub h)
    rw [hA₀_good x hxA y hyA hg, decide_eq_false hnx, decide_eq_false hny]; cases s <;> rfl
  · have hnx : x ∉ B₀ := fun h ↦ L.not_mem_partB_of_mem_partA (hA₀_sub hxA) (hB₀_sub h)
    rw [hmixed x hxA y hyB hg, decide_eq_false hnx, decide_eq_true hyB]; cases s <;> rfl
  · have hny : y ∉ B₀ := fun h ↦ L.not_mem_partB_of_mem_partA (hA₀_sub hyA) (hB₀_sub h)
    have hm := hmixed y hyA x hxB (pair_comm x y ▸ hg)
    rw [pair_comm] at hm
    rw [hm, decide_eq_true hxB, decide_eq_false hny]; cases s <;> rfl
  · rw [hB₀_good x hxB y hyB hg, decide_eq_true hxB, decide_eq_true hyB]; cases s <;> rfl

private lemma editDist_template_le_of_core {V : Type*} [Fintype V] [DecidableEq V]
    (L : TwoColoredThreeGraph V) (hfree : ∀ i : Fin 4, IsColorFree (configJ i) L)
    {β η : ℝ} (hη : 0 < η) (hη20 : η ≤ 1 / 20) (hβ_le_η : β ≤ η)
    (hn_pos : 0 < (Fintype.card V : ℝ))
    (hbal : |(#L.partA : ℝ) - (#L.partB : ℝ)| ≤ β * (Fintype.card V : ℝ))
    (hbad_bound : (#(badPairs L η) : ℝ) ≤ (1 / 2) * η ^ 2 * (Fintype.card V : ℝ) ^ 2)
    {A₀ B₀ : Finset V} {s : Bool}
    (hA₀_sub : A₀ ⊆ L.partA) (hB₀_sub : B₀ ⊆ L.partB)
    (hD_card : (#((L.partA \ A₀) ∪ (L.partB \ B₀)) : ℝ) ≤ 5 * η * (Fintype.card V : ℝ))
    (hA₀_good : ∀ x ∈ A₀, ∀ y ∈ A₀, {x, y} ∈ goodPairs L η → pairLabel L {x, y} = s)
    (hB₀_good : ∀ x ∈ B₀, ∀ y ∈ B₀, {x, y} ∈ goodPairs L η → pairLabel L {x, y} = s)
    (hmixed : ∀ a ∈ A₀, ∀ b ∈ B₀, {a, b} ∈ goodPairs L η → pairLabel L {a, b} = !s) :
    (min (L.graph.editDist (oddTriples L.partA L.partB))
      (L.graph.editDist (evenTriples L.partA L.partB)) : ℝ) ≤
      16 * η * (Fintype.card V : ℝ) ^ 3 := by
  set n : ℕ := Fintype.card V
  have hbnd := card_part_bounds L hbal
  let T := if s = true then oddTriples L.partA L.partB else evenTriples L.partA L.partB
  let D : Finset V := (L.partA \ A₀) ∪ (L.partB \ B₀)
  let E₁ := ((Finset.univ : Finset V).powersetCard 3).filter fun e ↦ ¬ Disjoint e D
  let E₂ := ((Finset.univ : Finset V).powersetCard 3).filter fun e ↦ ∃ p ∈ badPairs L η, p ⊆ e
  let missSet (p : Finset V) : Finset V :=
    (if pairLabel L p = true then L.partB else L.partA) \ linkAll L p
  let E₃ := (goodPairs L η).biUnion fun p ↦ (missSet p).image (insert · p)
  have hcore_cover : ∀ v : V, v ∉ D → v ∈ A₀ ∨ v ∈ B₀ := fun v hv ↦ by
    rcases L.mem_parts v with hvA | hvB
    · exact Or.inl (by_contra fun h ↦ hv (mem_union_left _ (mem_sdiff.mpr ⟨hvA, h⟩)))
    · exact Or.inr (by_contra fun h ↦ hv (mem_union_right _ (mem_sdiff.mpr ⟨hvB, h⟩)))
  have hgood_of_no_bad : ∀ {e : Finset V}, (∀ p ∈ badPairs L η, ¬ p ⊆ e) →
      ∀ x ∈ e, ∀ y ∈ e, x ≠ y → {x, y} ∈ goodPairs L η := fun {e} hnb x hx y hy hxy ↦ by
    have hp2 : ({x, y} : Finset V) ∈ (Finset.univ : Finset V).powersetCard 2 :=
      mem_powersetCard.mpr ⟨subset_univ _, card_pair hxy⟩
    have hps : ({x, y} : Finset V) ⊆ e := insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩
    exact mem_filter.mpr ⟨hp2, by by_contra hng; exact hnb {x, y} (mem_filter.mpr ⟨hp2, hng⟩) hps⟩
  have hc2_le := choose_two_le_sq_div_two n
  have hE₁R : (#E₁ : ℝ) ≤ (5 / 2) * η * (n : ℝ) ^ 3 := by
    have hE₁ : (#E₁ : ℝ) ≤ (#D : ℝ) * (n.choose 2 : ℝ) := by
      exact_mod_cast card_triples_meeting_le D
    calc (#E₁ : ℝ) ≤ (#D : ℝ) * (n.choose 2 : ℝ) := hE₁
      _ ≤ (5 * η * (n : ℝ)) * ((n : ℝ) ^ 2 / 2) :=
          mul_le_mul hD_card hc2_le (Nat.cast_nonneg _) (by positivity)
      _ = (5 / 2) * η * (n : ℝ) ^ 3 := by ring
  have hE₂R : (#E₂ : ℝ) ≤ η * (n : ℝ) ^ 3 := by
    have hE₂ : (#E₂ : ℝ) ≤ (#(badPairs L η) : ℝ) * (n : ℝ) := by
      exact_mod_cast card_triples_containing_bad_le (badPairs L η) fun p hp ↦
        (mem_powersetCard.mp (mem_filter.mp hp).1).2
    have hη_le_one : η ^ 2 / 2 ≤ η := by
      have hsq : η ^ 2 ≤ η * 1 := by rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hη.le
      linarith
    calc (#E₂ : ℝ) ≤ (#(badPairs L η) : ℝ) * (n : ℝ) := hE₂
      _ ≤ ((1 / 2) * η ^ 2 * (n : ℝ) ^ 2) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hbad_bound hn_pos.le
      _ = (η ^ 2 / 2) * (n : ℝ) ^ 3 := by ring
      _ ≤ η * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hη_le_one (by positivity)
  have hsub1 : L.graph.edges \ T.edges ⊆ E₁ ∪ E₂ := by
    intro e he
    rcases mem_sdiff.mp he with ⟨heL, heT⟩
    have he3 : #e = 3 := L.graph.edge_card e heL
    have heP3 : e ∈ (Finset.univ : Finset V).powersetCard 3 :=
      mem_powersetCard.mpr ⟨subset_univ _, he3⟩
    by_cases hdisj : Disjoint e D
    · refine mem_union_right _ (mem_filter.mpr ⟨heP3, ?_⟩)
      by_contra hno_bad; push Not at hno_bad
      have he_core : ∀ v ∈ e, v ∈ A₀ ∨ v ∈ B₀ := fun v hv ↦
        hcore_cover v (Finset.disjoint_left.mp hdisj hv)
      rcases Finset.card_eq_three.mp he3 with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
      have hx0 := he_core x (by simp); have hy0 := he_core y (by simp)
      have hz0 := he_core z (by simp)
      have hg_xy := hgood_of_no_bad hno_bad x (by simp) y (by simp) hxy
      have he_ins_z : insert z {x, y} ∈ L.graph.edges := by
        convert heL using 1; ext w; simp [or_comm, or_left_comm]
      have hp2 : #({x, y} : Finset V) = 2 := card_pair hxy
      have hpos : 0 < L.graph.codegree {x, y} := by
        rw [TauCeti.UniformHypergraph.codegree_def]
        exact card_pos.mpr ⟨insert z {x, y}, mem_filter.mpr ⟨he_ins_z, subset_insert z _⟩⟩
      have hz_all : z ∈ linkAll L {x, y} := mem_linkAll_iff.mpr he_ins_z
      have hz_side : decide (z ∈ B₀) = pairLabel L {x, y} := by
        rcases link_subset_part_of_jFree L hfree hp2 hpos with
          ⟨hl, _, _, hsubA⟩ | ⟨hl, _, _, hsubB⟩
        · have hnz : z ∉ B₀ := fun h ↦ L.not_mem_partB_of_mem_partA (hsubA hz_all) (hB₀_sub h)
          simp [hl, hnz]
        · have hzB : z ∈ B₀ :=
            hz0.resolve_left fun h ↦ L.not_mem_partB_of_mem_partA (hA₀_sub h) (hsubB hz_all)
          simp [hl, hzB]
      have hl_xy := core_pair_label_xor L hA₀_sub hB₀_sub hA₀_good hB₀_good hmixed hx0 hy0 hg_xy
      have hxor : xor (xor (decide (x ∈ B₀)) (decide (y ∈ B₀))) (decide (z ∈ B₀)) = s := by
        rw [hz_side, hl_xy]; cases decide (x ∈ B₀) <;> cases decide (y ∈ B₀) <;> cases s <;> decide
      exact heT ((core_triple_mem_template_iff L hA₀_sub hB₀_sub hxy hxz hyz hx0 hy0 hz0).mpr hxor)
    · exact mem_union_left _ (mem_filter.mpr ⟨heP3, hdisj⟩)
  have hsub2 : T.edges \ L.graph.edges ⊆ E₁ ∪ E₂ ∪ E₃ := by
    intro e he
    rcases mem_sdiff.mp he with ⟨heT, heL⟩
    have he3 : #e = 3 := T.edge_card e heT
    have heP3 : e ∈ (Finset.univ : Finset V).powersetCard 3 :=
      mem_powersetCard.mpr ⟨subset_univ _, he3⟩
    by_cases hdisj : Disjoint e D
    · by_cases hex_bad : ∃ p ∈ badPairs L η, p ⊆ e
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨heP3, hex_bad⟩))
      · push Not at hex_bad; refine mem_union_right _ ?_
        have he_core : ∀ v ∈ e, v ∈ A₀ ∨ v ∈ B₀ := fun v hv ↦
          hcore_cover v (Finset.disjoint_left.mp hdisj hv)
        rcases Finset.card_eq_three.mp he3 with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
        have hx0 := he_core x (by simp); have hy0 := he_core y (by simp)
        have hz0 := he_core z (by simp)
        have hg_xy := hgood_of_no_bad hex_bad x (by simp) y (by simp) hxy
        have hxor := (core_triple_mem_template_iff L hA₀_sub hB₀_sub hxy hxz hyz hx0 hy0 hz0).mp heT
        have hl_xy := core_pair_label_xor L hA₀_sub hB₀_sub hA₀_good hB₀_good hmixed hx0 hy0 hg_xy
        have hz_lbl : pairLabel L {x, y} = decide (z ∈ B₀) := by
          rw [hl_xy, ← hxor]
          cases decide (x ∈ B₀) <;> cases decide (y ∈ B₀) <;> cases decide (z ∈ B₀) <;> decide
        have hz_not_link : z ∉ linkAll L {x, y} := fun hz_in ↦ by
          have hins : insert z {x, y} ∈ L.graph.edges := mem_linkAll_iff.mp hz_in
          have heq : insert z ({x, y} : Finset V) = ({x, y, z} : Finset V) := by
            ext w; simp [or_comm, or_left_comm]
          exact heL (heq ▸ hins)
        refine mem_biUnion.mpr ⟨{x, y}, hg_xy, mem_image.mpr ⟨z, mem_sdiff.mpr ⟨?_, hz_not_link⟩,
          by ext w; simp [or_comm, or_left_comm]⟩⟩
        rw [hz_lbl]
        rcases hz0 with hzA | hzB
        · have hnz : z ∉ B₀ := fun h ↦ L.not_mem_partB_of_mem_partA (hA₀_sub hzA) (hB₀_sub h)
          simp [hnz, hA₀_sub hzA]
        · simp [hzB, hB₀_sub hzB]
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨heP3, hdisj⟩))
  have hmiss_card : ∀ p ∈ goodPairs L η, (#(missSet p) : ℝ) ≤ (β + η) * (n : ℝ) := by
    intro p hp
    have hp2 : #p = 2 := (mem_powersetCard.mp (mem_filter.mp hp).1).2
    have hdeg : (1 / 2 - η) * (n : ℝ) ≤ (L.graph.codegree p : ℝ) := (mem_filter.mp hp).2
    have hpos : 0 < L.graph.codegree p := by
      have : (0 : ℝ) < (1 / 2 - η) * (n : ℝ) := mul_pos (by linarith) hn_pos
      exact_mod_cast (this.trans_le hdeg)
    rcases link_subset_part_of_jFree L hfree hp2 hpos with
      ⟨hl, _, _, hsubA⟩ | ⟨hl, _, _, hsubB⟩
    · have hm : missSet p = L.partA \ linkAll L p := by simp [missSet, hl]
      rw [hm, card_sdiff_of_subset hsubA, Nat.cast_sub (card_le_card hsubA),
        card_linkAll_eq_codegree L hp2]; linarith [hbnd.2.1]
    · have hm : missSet p = L.partB \ linkAll L p := by simp [missSet, hl]
      rw [hm, card_sdiff_of_subset hsubB, Nat.cast_sub (card_le_card hsubB),
        card_linkAll_eq_codegree L hp2]; linarith [hbnd.2.2.2]
  have hE₃R : (#E₃ : ℝ) ≤ η * (n : ℝ) ^ 3 := by
    have h1 : (#E₃ : ℝ) ≤ ∑ p ∈ goodPairs L η, (#(missSet p) : ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_image_le))
    have hgood_card : (#(goodPairs L η) : ℝ) ≤ (n : ℝ) ^ 2 / 2 :=
      (Nat.cast_le.mpr ((card_le_card (filter_subset _ _)).trans_eq
        (by rw [card_powersetCard, card_univ]))).trans hc2_le
    have h2η : (β + η) * (n : ℝ) ≤ 2 * η * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hn_pos.le
    have hnn : (0 : ℝ) ≤ (β + η) * (n : ℝ) := by
      have hβnn : 0 ≤ β := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hbal) hn_pos
      positivity
    calc (#E₃ : ℝ) ≤ ∑ p ∈ goodPairs L η, (#(missSet p) : ℝ) := h1
      _ ≤ ∑ _p ∈ goodPairs L η, (β + η) * (n : ℝ) := sum_le_sum hmiss_card
      _ = (#(goodPairs L η) : ℝ) * ((β + η) * (n : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ ((n : ℝ) ^ 2 / 2) * ((2 * η) * (n : ℝ)) :=
          mul_le_mul hgood_card h2η hnn (by positivity)
      _ = η * (n : ℝ) ^ 3 := by ring
  have hu1 : (#(L.graph.edges \ T.edges) : ℝ) ≤ (#E₁ : ℝ) + (#E₂ : ℝ) := by
    exact_mod_cast (card_le_card hsub1).trans (card_union_le E₁ E₂)
  have hu2 : (#(T.edges \ L.graph.edges) : ℝ) ≤ (#E₁ : ℝ) + (#E₂ : ℝ) + (#E₃ : ℝ) := by
    exact_mod_cast (card_le_card hsub2).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hsymm : (L.graph.editDist T : ℝ) =
      (#(L.graph.edges \ T.edges) : ℝ) + (#(T.edges \ L.graph.edges) : ℝ) := by
    have hnat : L.graph.editDist T = #(L.graph.edges \ T.edges) + #(T.edges \ L.graph.edges) := by
      rw [TauCeti.UniformHypergraph.editDist_def, Finset.symmDiff_def,
        card_union_of_disjoint disjoint_sdiff_sdiff]
    exact_mod_cast hnat
  have hedit_T : (L.graph.editDist T : ℝ) ≤ 16 * η * (n : ℝ) ^ 3 := by nlinarith
  have hmin_le : (min (L.graph.editDist (oddTriples L.partA L.partB))
      (L.graph.editDist (evenTriples L.partA L.partB)) : ℝ) ≤ (L.graph.editDist T : ℝ) := by
    dsimp [T]; split_ifs
    · exact min_le_left _ _
    · exact min_le_right _ _
  exact hmin_le.trans hedit_T

/-- Mixed-pair label alignment and template edit-distance bound: when `0 < η ≤ 1 / 20`,
`4 * β ≤ η ^ 3`, `1 ≤ β * n`, and `4 ≤ n`, there exists `s : Bool` such that all `2`-subsets
except at most `6 * η * n^2` carry label `s` on monochromatic pairs and `!s` on mixed pairs, and
`min (L.graph.editDist (oddTriples ...)) (L.graph.editDist (evenTriples ...)) ≤ 16 * η * n^3`. -/
theorem exists_common_label_and_editDist_le {V : Type*} [Fintype V] [DecidableEq V]
    (L : TwoColoredThreeGraph V) (hfree : ∀ i : Fin 4, IsColorFree (configJ i) L)
    {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) (hη20 : η ≤ 1 / 20) (hβ4 : 4 * β ≤ η ^ 3)
    (hnβ : (1 : ℝ) ≤ β * (Fintype.card V : ℝ)) (hn4 : 4 ≤ (Fintype.card V : ℝ))
    (hbal : |(#L.partA : ℝ) - (#L.partB : ℝ)| ≤ β * (Fintype.card V : ℝ))
    (hedges : (1 / 2 - β) * ((Fintype.card V).choose 3 : ℝ) ≤ (#L.graph.edges : ℝ)) :
    ∃ s : Bool,
      (#(((Finset.univ : Finset V).powersetCard 2).filter fun p ↦
        ¬ (if p ⊆ L.partA ∨ p ⊆ L.partB then pairLabel L p = s
           else pairLabel L p = !s)) : ℝ) ≤
        6 * η * (Fintype.card V : ℝ) ^ 2 ∧
      (min (L.graph.editDist (oddTriples L.partA L.partB))
        (L.graph.editDist (evenTriples L.partA L.partB)) : ℝ) ≤
        16 * η * (Fintype.card V : ℝ) ^ 3 := by
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hη10 : η ≤ 1 / 10 := by linarith
  have hβ_small : 2 * β < η ^ 3 := by linarith [pow_pos hη 3]
  have hβ_le_η : β ≤ η := by
    have : η ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := pow_le_pow_left₀ hη.le hη20 2
    nlinarith
  have hbad := card_badPairs_le L hfree hβ hη hnβ hbal hedges
  obtain ⟨A₀, B₀, sA, sB, hA₀_sub, hB₀_sub, hA₀_diff, hB₀_diff, _, hA₀_ex, hA₀_good, hB₀_ex,
    hB₀_good⟩ := exists_same_color_common_label_cores L hfree hβ hη hη10 hβ_small hnβ hn4 hbal
      hedges
  have h6βη2 : 6 * β * (η ^ 2)⁻¹ ≤ (3 / 2) * η := by
    have hmul : 6 * β * (η ^ 2)⁻¹ ≤ (3 / 2) * η ^ 3 * (η ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) (inv_pos.mpr (pow_pos hη 2)).le
    have hsimp : (3 / 2) * η ^ 3 * (η ^ 2)⁻¹ = (3 / 2) * η := by field_simp [hη.ne']
    linarith
  have hA₀_rem : (#(L.partA \ A₀) : ℝ) ≤ (5 / 2) * η * (n : ℝ) :=
    hA₀_diff.trans (mul_le_mul_of_nonneg_right (by linarith) hn_pos.le)
  have hB₀_rem : (#(L.partB \ B₀) : ℝ) ≤ (5 / 2) * η * (n : ℝ) :=
    hB₀_diff.trans (mul_le_mul_of_nonneg_right (by linarith) hn_pos.le)
  have hbnd := card_part_bounds L hbal
  have hcore_ge : ∀ {X X₀ : Finset V}, X₀ ⊆ X → (1 / 2 - β / 2) * (n : ℝ) ≤ (#X : ℝ) →
      (#(X \ X₀) : ℝ) ≤ (5 / 2) * η * (n : ℝ) → (1 / 3 : ℝ) * (n : ℝ) ≤ (#X₀ : ℝ) :=
    fun {X X₀} hsub hlow hrem ↦ by
      have hu : X = X₀ ∪ (X \ X₀) := (union_sdiff_of_subset hsub).symm
      have hc : (#X : ℝ) ≤ (#X₀ : ℝ) + (#(X \ X₀) : ℝ) := by
        exact_mod_cast (card_le_card (subset_of_eq hu)).trans (card_union_le _ _)
      have h13 : (1 / 3 : ℝ) * (n : ℝ) ≤ (1 / 2 - β / 2) * (n : ℝ) - (5 / 2) * η * (n : ℝ) := by
        have : (1 / 3 : ℝ) ≤ 1 / 2 - β / 2 - (5 / 2) * η := by linarith
        nlinarith
      linarith
  have hA₀_ge := hcore_ge hA₀_sub hbnd.1 hA₀_rem
  have hB₀_ge := hcore_ge hB₀_sub hbnd.2.2.1 hB₀_rem
  have hbad_bound : (#(badPairs L η) : ℝ) ≤ (1 / 2) * η ^ 2 * (n : ℝ) ^ 2 := by
    have h2b : 2 * β * η⁻¹ ≤ (1 / 2) * η ^ 2 := by
      have hmul : 2 * β * η⁻¹ ≤ (1 / 2) * η ^ 3 * η⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith) (inv_pos.mpr hη).le
      have hsimp : (1 / 2) * η ^ 3 * η⁻¹ = (1 / 2) * η ^ 2 := by field_simp [hη.ne']
      linarith
    exact hbad.trans (mul_le_mul_of_nonneg_right h2b (by positivity))
  have hex_mixed_good : ∃ a ∈ A₀, ∃ b ∈ B₀, {a, b} ∈ goodPairs L η := by
    by_contra hall_bad; push Not at hall_bad
    have hprod_le : #(A₀ ×ˢ B₀) ≤ #(badPairs L η) := by
      refine card_product_le_of_disjoint_pairs_mem (L.disjoint_parts.mono hA₀_sub hB₀_sub)
        fun a ha b hb ↦ ?_
      have hne : a ≠ b := fun h ↦ L.not_mem_partB_of_mem_partA (hA₀_sub ha) (h ▸ hB₀_sub hb)
      have hp2 : ({a, b} : Finset V) ∈ (Finset.univ : Finset V).powersetCard 2 :=
        mem_powersetCard.mpr ⟨subset_univ _, card_pair hne⟩
      exact mem_filter.mpr ⟨hp2, fun hge ↦ hall_bad a ha b hb (mem_filter.mpr ⟨hp2, hge⟩)⟩
    have hge : (1 / 9 : ℝ) * (n : ℝ) ^ 2 ≤ (#(badPairs L η) : ℝ) := by
      calc (1 / 9 : ℝ) * (n : ℝ) ^ 2 = ((1 / 3 : ℝ) * (n : ℝ)) * ((1 / 3 : ℝ) * (n : ℝ)) := by ring
        _ ≤ (#A₀ : ℝ) * (#B₀ : ℝ) := mul_le_mul hA₀_ge hB₀_ge (by positivity) (by positivity)
        _ = (#(A₀ ×ˢ B₀) : ℝ) := by rw [card_product, Nat.cast_mul]
        _ ≤ (#(badPairs L η) : ℝ) := by exact_mod_cast hprod_le
    have hlt : (1 / 2) * η ^ 2 * (n : ℝ) ^ 2 < (1 / 9 : ℝ) * (n : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right (by nlinarith [pow_le_pow_left₀ hη.le hη20 2]) (by positivity)
    linarith
  have hβη : β / 2 + 2 * η < 1 / 2 := by linarith
  have hmixed_label : ∀ a ∈ A₀, ∀ b ∈ B₀, {a, b} ∈ goodPairs L η →
      pairLabel L {a, b} = !sA ∧ pairLabel L {a, b} = !sB := by
    intro a ha b hb hg
    rcases hA₀_ex a ha with ⟨yA, hyA, hgA, hlA⟩
    rcases hB₀_ex b hb with ⟨yB, hyB, hgB, hlB⟩
    have hneA := pairLabel_mixed_ne_of_good L hfree hη hβη hbal hgA hg
      (Or.inl ⟨hA₀_sub ha, hyA, hB₀_sub hb⟩)
    have hneB := pairLabel_mixed_ne_of_good L hfree hη hβη hbal hgB (pair_comm a b ▸ hg)
      (Or.inr ⟨hB₀_sub hb, hyB, hA₀_sub ha⟩)
    rw [pair_comm b a] at hneB; rw [hlA] at hneA; rw [hlB] at hneB
    have hbool : ∀ x y : Bool, x ≠ y → x = !y := by decide
    exact ⟨hbool _ _ hneA, hbool _ _ hneB⟩
  obtain ⟨a₀, ha₀, b₀, hb₀, hg₀⟩ := hex_mixed_good
  have hsAB : sA = sB := by
    have hm := hmixed_label a₀ ha₀ b₀ hb₀ hg₀
    simpa using congrArg not (hm.1.symm.trans hm.2)
  have hB₀_good' : ∀ x ∈ B₀, ∀ y ∈ B₀, {x, y} ∈ goodPairs L η → pairLabel L {x, y} = sA :=
    fun x hx y hy hg ↦ (hB₀_good x hx y hy hg).trans hsAB.symm
  have hmixed' : ∀ a ∈ A₀, ∀ b ∈ B₀, {a, b} ∈ goodPairs L η → pairLabel L {a, b} = !sA :=
    fun a ha b hb hg ↦ (hmixed_label a ha b hb hg).1
  let D : Finset V := (L.partA \ A₀) ∪ (L.partB \ B₀)
  have hD_card : (#D : ℝ) ≤ 5 * η * (n : ℝ) := by
    have hc : (#D : ℝ) ≤ (#(L.partA \ A₀) : ℝ) + (#(L.partB \ B₀) : ℝ) := by
      exact_mod_cast card_union_le (L.partA \ A₀) (L.partB \ B₀)
    linarith
  refine ⟨sA, ?_, editDist_template_le_of_core L hfree hη hη20 hβ_le_η hn_pos hbal hbad_bound
    hA₀_sub hB₀_sub hD_card hA₀_good hB₀_good' hmixed'⟩
  let W := ((Finset.univ : Finset V).powersetCard 2).filter fun p ↦
    ¬ (if p ⊆ L.partA ∨ p ⊆ L.partB then pairLabel L p = sA else pairLabel L p = !sA)
  let M := ((Finset.univ : Finset V).powersetCard 2).filter fun p ↦ ¬ Disjoint p D
  have hW_sub : W ⊆ M ∪ badPairs L η := by
    intro p hp
    rcases mem_filter.mp hp with ⟨hpP2, hwrong⟩
    by_cases hdisj : Disjoint p D
    · by_cases hbp : p ∈ badPairs L η
      · exact mem_union_right _ hbp
      · exfalso; apply hwrong
        have hg : p ∈ goodPairs L η := mem_filter.mpr ⟨hpP2, by
          by_contra hng; exact hbp (mem_filter.mpr ⟨hpP2, hng⟩)⟩
        rcases card_eq_two.mp (mem_powersetCard.mp hpP2).2 with ⟨x, y, _, rfl⟩
        have hxD : x ∉ D := Finset.disjoint_left.mp hdisj (mem_insert_self x {y})
        have hyD : y ∉ D := Finset.disjoint_left.mp hdisj
          (mem_insert_of_mem (mem_singleton_self y))
        have hx0 : x ∈ A₀ ∨ x ∈ B₀ := by
          rcases L.mem_parts x with hxA | hxB
          · exact Or.inl (by_contra fun h ↦ hxD (mem_union_left _ (mem_sdiff.mpr ⟨hxA, h⟩)))
          · exact Or.inr (by_contra fun h ↦ hxD (mem_union_right _ (mem_sdiff.mpr ⟨hxB, h⟩)))
        have hy0 : y ∈ A₀ ∨ y ∈ B₀ := by
          rcases L.mem_parts y with hyA | hyB
          · exact Or.inl (by_contra fun h ↦ hyD (mem_union_left _ (mem_sdiff.mpr ⟨hyA, h⟩)))
          · exact Or.inr (by_contra fun h ↦ hyD (mem_union_right _ (mem_sdiff.mpr ⟨hyB, h⟩)))
        rcases hx0 with hxA | hxB <;> rcases hy0 with hyA | hyB
        · have hsubA : ({x, y} : Finset V) ⊆ L.partA :=
            insert_subset_iff.mpr ⟨hA₀_sub hxA, singleton_subset_iff.mpr (hA₀_sub hyA)⟩
          simp [Or.inl hsubA, hA₀_good x hxA y hyA hg]
        · have hnA : ¬ ({x, y} : Finset V) ⊆ L.partA := fun h ↦
            L.not_mem_partA_of_mem_partB (hB₀_sub hyB) (h (by simp))
          have hnB : ¬ ({x, y} : Finset V) ⊆ L.partB := fun h ↦
            L.not_mem_partB_of_mem_partA (hA₀_sub hxA) (h (by simp))
          simp [hnA, hnB, hmixed' x hxA y hyB hg]
        · have hnA : ¬ ({x, y} : Finset V) ⊆ L.partA := fun h ↦
            L.not_mem_partA_of_mem_partB (hB₀_sub hxB) (h (by simp))
          have hnB : ¬ ({x, y} : Finset V) ⊆ L.partB := fun h ↦
            L.not_mem_partB_of_mem_partA (hA₀_sub hyA) (h (by simp))
          have hm := hmixed' y hyA x hxB (pair_comm x y ▸ hg)
          rw [pair_comm] at hm; simp [hnA, hnB, hm]
        · have hsubB : ({x, y} : Finset V) ⊆ L.partB :=
            insert_subset_iff.mpr ⟨hB₀_sub hxB, singleton_subset_iff.mpr (hB₀_sub hyB)⟩
          simp [Or.inr hsubB, hB₀_good' x hxB y hyB hg]
    · exact mem_union_left _ (mem_filter.mpr ⟨hpP2, hdisj⟩)
  have hM_le : (#M : ℝ) ≤ 5 * η * (n : ℝ) ^ 2 := by
    have h1 : (#M : ℝ) ≤ (#D : ℝ) * (n : ℝ) := by exact_mod_cast card_pairs_meeting_le D
    calc (#M : ℝ) ≤ (#D : ℝ) * (n : ℝ) := h1
      _ ≤ (5 * η * (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_right hD_card hn_pos.le
      _ = 5 * η * (n : ℝ) ^ 2 := by ring
  have hbad_η : (#(badPairs L η) : ℝ) ≤ η * (n : ℝ) ^ 2 := by
    have h1 : (1 / 2) * η ^ 2 ≤ η := by
      have hsq : η ^ 2 ≤ η * 1 := by rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) hη.le
      linarith
    exact hbad_bound.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
  have hu : (#W : ℝ) ≤ (#M : ℝ) + (#(badPairs L η) : ℝ) := by
    exact_mod_cast (card_le_card hW_sub).trans (card_union_le M (badPairs L η))
  linarith

/-- Stability of `\mathcal{J}`-free dense balanced two-colored `3`-graphs: for every `ξ₀ > 0`,
there exist `β > 0` and `nJ : ℕ` such that every `\mathcal{J}`-free two-colored `3`-graph `L` on
`n ≥ nJ` vertices with `||A| - |B|| ≤ β n` and `#L.graph.edges ≥ (1/2 - β) n.choose 3` has
edit distance at most `ξ₀ n^3` to `oddTriples L.partA L.partB` or `evenTriples L.partA L.partB`. -/
theorem jFree_local_link_stability {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) :
    ∃ β : ℝ, 0 < β ∧ ∃ nJ : ℕ,
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (L : TwoColoredThreeGraph V),
        nJ ≤ Fintype.card V →
        (∀ i : Fin 4, IsColorFree (configJ i) L) →
        |(#L.partA : ℝ) - (#L.partB : ℝ)| ≤ β * (Fintype.card V : ℝ) →
        (1 / 2 - β) * ((Fintype.card V).choose 3 : ℝ) ≤ (#L.graph.edges : ℝ) →
        (min (L.graph.editDist (oddTriples L.partA L.partB))
          (L.graph.editDist (evenTriples L.partA L.partB)) : ℝ) ≤
          ξ₀ * (Fintype.card V : ℝ) ^ 3 := by
  let η : ℝ := min (1 / 20) (ξ₀ / 30)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη20 : η ≤ 1 / 20 := min_le_left _ _
  have h16 : 16 * η ≤ ξ₀ := by have := min_le_right (1 / 20) (ξ₀ / 30); linarith
  let β : ℝ := η ^ 3 / 4
  have hβ : 0 < β := by positivity
  have hβ4 : 4 * β ≤ η ^ 3 := by dsimp [β]; linarith
  let nJ : ℕ := max 4 ⌈β⁻¹⌉₊
  refine ⟨β, hβ, nJ, ?_⟩
  intro V _ _ L hnJ hfree hbal hedges
  have hn4 : 4 ≤ (Fintype.card V : ℝ) := by exact_mod_cast (le_max_left 4 ⌈β⁻¹⌉₊).trans hnJ
  have hnβ : (1 : ℝ) ≤ β * (Fintype.card V : ℝ) := by
    have hceil : β⁻¹ ≤ (Fintype.card V : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hnJ))
    calc (1 : ℝ) = β * β⁻¹ := (mul_inv_cancel₀ hβ.ne').symm
      _ ≤ β * (Fintype.card V : ℝ) := mul_le_mul_of_nonneg_left hceil hβ.le
  obtain ⟨_, _, hedit⟩ := exists_common_label_and_editDist_le L hfree hβ hη hη20 hβ4 hnβ hn4 hbal
    hedges
  exact hedit.trans (mul_le_mul_of_nonneg_right h16 (by positivity))

end Papers.arxiv_2606_22828
