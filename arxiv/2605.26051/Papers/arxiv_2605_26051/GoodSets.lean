module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pitchayut Saengrungkongka, "Extremal t-intersecting Families of Permutations for Large t",
arXiv:2605.26051 (v1), https://arxiv.org/abs/2605.26051v1. Original paper copyright (c) 2026 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2605_26051.Defs
public import Mathlib.Combinatorics.Derangements.Finite

import PaperLib.Combinatorics.Derangements.Analytic
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2605_26051.Estimates

/-!
# Good Tuples of Large Layers and the Derangement Stability Bound

Formalizes Section 5.1 (`\label{lem:good_A}` and structural consequences on $A_1, \dots, A_r$)
and the Section 6 derangement stability bound from
`permutations_paper_57.tex` (`arXiv:2605.26051v1`) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_26051.inf'_univ_eq_inf`
- `Papers.arxiv_2605_26051.le_card_inf_of_card_eq_add`
- `Papers.arxiv_2605_26051.good_tuple_structure`
- `Papers.arxiv_2605_26051.exists_r_ge_and_lt`
- `Papers.arxiv_2605_26051.exists_good_tuple`
- `Papers.arxiv_2605_26051.card_inter_akPermFamily_add_le`
- `Papers.arxiv_2605_26051.card_inter_akPermFamily_le_of_not_subset`

## Source correspondence

From `permutations_paper_57.tex` (`arXiv:2605.26051v1`):
- `\label{eq:cond_r}`: `exists_r_ge_and_lt`.
- `\label{lem:good_A}`: `exists_good_tuple` (using the repaired `k + 1` link bound from
  `\label{prop:peeling_properties}` (d)).
- Section 5.1–5.2 structural consequences: `le_card_inf_of_card_eq_add`, `good_tuple_structure`.
- Section 6 derangement stability: `card_inter_akPermFamily_add_le`,
  `card_inter_akPermFamily_le_of_not_subset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_26051

open Finset

/-! ### 1. Structural Consequences of a Good Tuple -/

section GoodTupleStructure

/-- On any finite ground type `[Fintype α]`, `Finset.univ.inf' hne A` coincides with
`Finset.univ.inf A`. -/
theorem inf'_univ_eq_inf {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (hne : (Finset.univ : Finset (Fin r)).Nonempty) (A : Fin r → Finset α) :
    Finset.univ.inf' hne A = Finset.univ.inf A := by
  ext x; simp [Finset.mem_inf', Finset.mem_inf]

/-- Lower bound on the intersection of `r ≥ 1` sets of size `t + k` that pairwise intersect in
at least `t` elements: `t - (r - 2) * k ≤ #(⋂ i, A i)`. -/
theorem le_card_inf_of_card_eq_add {α : Type*} [DecidableEq α] {r t k : ℕ} (hr : 1 ≤ r)
    {A : Fin r → Finset α} (hcard : ∀ i, #(A i) = t + k)
    (hint : ∀ i j, t ≤ #(A i ∩ A j)) :
    t - (r - 2) * k ≤ #(univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩) A) := by
  let hne : (univ : Finset (Fin r)).Nonempty := univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩
  let U := univ.inf' hne A; let i₀ : Fin r := ⟨0, hr⟩
  have hUsub : U ⊆ A i₀ := inf'_le A (mem_univ i₀)
  have hdiff_eq : A i₀ \ U = (univ.erase i₀).biUnion fun j ↦ A i₀ \ A j := by
    ext z; simp only [U, mem_sdiff, mem_inf', mem_univ, forall_true_left, mem_biUnion,
      mem_erase, ne_eq, not_forall, and_true]
    exact ⟨fun ⟨hz, j, hnj⟩ ↦ ⟨j, fun hij ↦ hnj (hij ▸ hz), hz, hnj⟩,
      fun ⟨j, _, hz, hnj⟩ ↦ ⟨hz, j, hnj⟩⟩
  have hdiff_le : #(A i₀ \ U) ≤ (r - 1) * k := by
    rw [hdiff_eq]
    calc #((univ.erase i₀).biUnion fun j ↦ A i₀ \ A j)
        ≤ ∑ j ∈ univ.erase i₀, #(A i₀ \ A j) := card_biUnion_le
      _ ≤ ∑ _j ∈ univ.erase i₀, k := sum_le_sum fun j _ ↦ by
          have := card_inter_add_card_sdiff (A i₀) (A j)
          have := hint i₀ j; have := hcard i₀; omega
      _ = (r - 1) * k := by simp [card_erase_of_mem]
  have := card_sdiff_of_subset hUsub; have := hcard i₀
  have := (card_le_card hUsub).trans_eq (hcard i₀)
  have hk_add : t + k ≤ #U + (r - 1) * k := by omega
  change t - (r - 2) * k ≤ #U
  rcases r with _ | _ | r''
  · omega
  · simp; omega
  · rw [show (r'' + 1 + 1 - 1) * k = r'' * k + k by
      rw [show r'' + 1 + 1 - 1 = r'' + 1 by omega, add_mul, one_mul]] at hk_add
    rw [show r'' + 1 + 1 - 2 = r'' by omega]
    exact Nat.sub_le_of_le_add (by omega)

/-- Structural consequences of a good `r`-tuple (`2 ≤ r`, `(r - 2) * k ≤ t`, `∀ i, #A_i = t + k`,
`∀ i j, t ≤ #(A_i ∩ A_j)`, and `#(⋂ i, A_i) = t - (r - 2) * k`): every pairwise intersection has
size `t`, every element of `⋃ i, A_i` lies in at least `r - 1` of the sets `A_i`, the complement
`V := (⋃ i, A_i) \ (⋂ i, A_i)` consists of elements lying in exactly `r - 1` sets and has size
`r * k`, and `|⋃ i, A_i| = t + 2 * k`. -/
theorem good_tuple_structure {α : Type*} [DecidableEq α] {r t k : ℕ} (hr : 2 ≤ r)
    (htk : (r - 2) * k ≤ t) {A : Fin r → Finset α} (hcard : ∀ i, #(A i) = t + k)
    (hint : ∀ i j, t ≤ #(A i ∩ A j))
    (heq : #(univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) A) = t - (r - 2) * k) :
    let U := univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) A
    let V := univ.sup A \ U
    (∀ i j, i ≠ j → #(A i ∩ A j) = t) ∧
    (∀ x ∈ univ.sup A, r - 1 ≤ (univ.filter fun i ↦ x ∈ A i).card) ∧
    (∀ x ∈ V, (univ.filter fun i ↦ x ∈ A i).card = r - 1) ∧
    #U = t - (r - 2) * k ∧ #V = r * k ∧ #(univ.sup A) = t + 2 * k := by
  intro U V
  have hne : (univ : Finset (Fin r)).Nonempty := univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  have hU_card : #U = t - (r - 2) * k := heq
  have hr_sub : (r - 1) * k = (r - 2) * k + k := by
    rw [show r - 1 = (r - 2) + 1 by omega, add_mul, one_mul]
  have h_sdiff_eq : ∀ i : Fin r, #(A i \ U) = (r - 1) * k := fun i ↦ by
    rw [card_sdiff_of_subset (inf'_le A (mem_univ i)), hcard i, hU_card]; omega
  have h_sum_diff : ∀ i : Fin r, ∑ j ∈ univ.erase i, #(A i \ A j) =
      ∑ x ∈ A i \ U, ((univ.erase i).filter fun j ↦ x ∉ A j).card := fun i ↦ by
    have h1 : ∀ j ∈ univ.erase i, #(A i \ A j) = ∑ x ∈ A i \ U, if x ∉ A j then 1 else 0 :=
      fun j _ ↦ by
        have hsub : A i \ A j = (A i \ U).filter fun x ↦ x ∉ A j := by
          ext x; simp only [mem_sdiff, mem_filter, U, mem_inf', mem_univ, forall_true_left]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun hall ↦ h2 (hall j)⟩, h2⟩,
            fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
        rw [hsub, card_filter]
    rw [sum_congr rfl h1, sum_comm]
    exact sum_congr rfl fun x _ ↦ (card_filter _ _).symm
  have h_miss_ge : ∀ i : Fin r, ∀ x ∈ A i \ U,
      1 ≤ ((univ.erase i).filter fun j ↦ x ∉ A j).card := fun i x hx ↦ by
    rw [mem_sdiff] at hx
    have hnot : ¬ (∀ j, x ∈ A j) := by simpa [U, mem_inf'] using hx.2
    push Not at hnot; obtain ⟨j, hj⟩ := hnot
    exact card_pos.mpr ⟨j, mem_filter.mpr
      ⟨mem_erase.mpr ⟨fun hji ↦ hj (hji ▸ hx.1), mem_univ j⟩, hj⟩⟩
  have h_diff_le_k : ∀ i j : Fin r, #(A i \ A j) ≤ k := fun i j ↦ by
    have := card_inter_add_card_sdiff (A i) (A j); have := hint i j; have := hcard i; omega
  have h_chain_eq : ∀ i : Fin r, ∑ j ∈ univ.erase i, #(A i \ A j) = (r - 1) * k ∧
      ∑ x ∈ A i \ U, ((univ.erase i).filter fun j ↦ x ∉ A j).card = #(A i \ U) := fun i ↦ by
    have h_low : #(A i \ U) ≤ ∑ x ∈ A i \ U, ((univ.erase i).filter fun j ↦ x ∉ A j).card :=
      (by simp : #(A i \ U) = ∑ _x ∈ A i \ U, 1).trans_le (sum_le_sum fun x hx ↦ h_miss_ge i x hx)
    have h_high : ∑ j ∈ univ.erase i, #(A i \ A j) ≤ (r - 1) * k :=
      (sum_le_sum fun j _ ↦ h_diff_le_k i j).trans_eq (by simp [card_erase_of_mem])
    have := h_sum_diff i; have := h_sdiff_eq i; omega
  have hinter : ∀ i j : Fin r, i ≠ j → #(A i ∩ A j) = t := fun i j hij ↦ by
    have hsum_eq : ∑ l ∈ univ.erase i, #(A i \ A l) = ∑ _l ∈ univ.erase i, k := by
      rw [(h_chain_eq i).1]; simp [card_erase_of_mem]
    have hdiff_k : #(A i \ A j) = k :=
      (sum_eq_sum_iff_of_le fun l _ ↦ h_diff_le_k i l).mp hsum_eq j
        (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)
    have := card_inter_add_card_sdiff (A i) (A j); have := hcard i; omega
  have h_V_card_eq : ∀ x ∈ V, (univ.filter fun i ↦ x ∈ A i).card = r - 1 := fun x hx ↦ by
    rw [mem_sdiff, mem_sup] at hx; obtain ⟨⟨i, _, hxi⟩, hxU⟩ := hx
    have hsum_ones : ∑ y ∈ A i \ U, 1 =
        ∑ y ∈ A i \ U, ((univ.erase i).filter fun j ↦ y ∉ A j).card := by
      simpa using (h_chain_eq i).2.symm
    have hmiss_one : ((univ.erase i).filter fun j ↦ x ∉ A j).card = 1 :=
      ((sum_eq_sum_iff_of_le fun y hy ↦ h_miss_ge i y hy).mp hsum_ones x
        (mem_sdiff.mpr ⟨hxi, hxU⟩)).symm
    have hfilt_eq : univ.filter (fun j : Fin r ↦ x ∉ A j) =
        (univ.erase i).filter fun j ↦ x ∉ A j := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, and_true]
      exact ⟨fun hj ↦ ⟨fun hji ↦ hj (hji ▸ hxi), hj⟩, fun ⟨_, hj⟩ ↦ hj⟩
    have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin r))) (fun j ↦ x ∈ A j)
    rw [card_fin, hfilt_eq, hmiss_one] at htot; omega
  have h_sup_ge : ∀ x ∈ univ.sup A, r - 1 ≤ (univ.filter fun i ↦ x ∈ A i).card := fun x hx ↦ by
    by_cases hxU : x ∈ U
    · have hfilt : univ.filter (fun i : Fin r ↦ x ∈ A i) = univ := by
        ext i; simp only [mem_filter, mem_univ, true_and, iff_true]
        exact (mem_inf' hne).mp hxU i (mem_univ i)
      rw [hfilt, card_fin]; omega
    · rw [h_V_card_eq x (mem_sdiff.mpr ⟨hx, hxU⟩)]
  have hU_sub_sup : U ⊆ univ.sup A :=
    (inf'_le A (mem_univ (⟨0, by omega⟩ : Fin r))).trans (le_sup (f := A) (mem_univ _))
  have h_double : ∑ i : Fin r, #(A i) = ∑ x ∈ univ.sup A, (univ.filter fun i ↦ x ∈ A i).card := by
    have h1 : ∀ i : Fin r, #(A i) = ∑ x ∈ univ.sup A, if x ∈ A i then 1 else 0 := fun i ↦ by
      have hsub : A i = (univ.sup A).filter fun x ↦ x ∈ A i := by
        ext x; simp only [mem_filter, mem_sup, mem_univ, true_and]
        exact ⟨fun hxi ↦ ⟨⟨i, hxi⟩, hxi⟩, fun ⟨_, hxi⟩ ↦ hxi⟩
      nth_rw 1 [hsub]; rw [card_filter]
    rw [sum_congr rfl fun i _ ↦ h1 i, sum_comm]
    exact sum_congr rfl fun x _ ↦ (card_filter _ _).symm
  have h_split :
      ∑ x ∈ univ.sup A, (univ.filter fun i ↦ x ∈ A i).card = r * #U + (r - 1) * #V := by
    rw [← union_sdiff_of_subset hU_sub_sup, sum_union _root_.disjoint_sdiff_self_right]
    have hU_sum : ∑ x ∈ U, (univ.filter fun i ↦ x ∈ A i).card = r * #U := by
      have hpt : ∀ x ∈ U, (univ.filter fun i : Fin r ↦ x ∈ A i).card = r := fun x hx ↦ by
        have hfilt : univ.filter (fun i : Fin r ↦ x ∈ A i) = univ := by
          ext i; simp only [mem_filter, mem_univ, true_and, iff_true]
          exact (mem_inf' hne).mp hx i (mem_univ i)
        rw [hfilt, card_fin]
      rw [sum_congr rfl hpt, sum_const, smul_eq_mul, mul_comm]
    have hV_sum : ∑ x ∈ V, (univ.filter fun i ↦ x ∈ A i).card = (r - 1) * #V := by
      rw [sum_congr rfl h_V_card_eq, sum_const, smul_eq_mul, mul_comm]
    rw [hU_sum, hV_sum]
  have h_lhs : ∑ i : Fin r, #(A i) = r * (t + k) := by
    rw [sum_congr rfl fun i _ ↦ hcard i, sum_const, card_fin, smul_eq_mul]
  have hV_mul : (r - 1) * #V = (r - 1) * (r * k) := by
    have : r * (t + k) = r * (t - (r - 2) * k) + (r - 1) * #V := by
      rw [← h_lhs, h_double, h_split, hU_card]
    have : r * (t + k) = r * (t - (r - 2) * k) + (r - 1) * (r * k) := by
      conv_lhs => rw [(Nat.sub_add_cancel htk).symm]
      calc r * ((t - (r - 2) * k) + (r - 2) * k + k)
          = r * (t - (r - 2) * k) + r * ((r - 2) * k + k) := by ring
        _ = r * (t - (r - 2) * k) + (r - 1) * (r * k) := by rw [← hr_sub]; ring
    omega
  have hV_card : #V = r * k := Nat.eq_of_mul_eq_mul_left (by omega : 0 < r - 1) hV_mul
  have hsup_card : #(univ.sup A) = t + 2 * k := by
    have : #U + #V = #(univ.sup A) := by
      rw [card_sdiff_of_subset hU_sub_sup]; have := card_le_card hU_sub_sup; omega
    have : (r - 2) * k + 2 * k = r * k := by
      conv_rhs => rw [show r = (r - 2) + 2 by omega, add_mul]
    omega
  exact ⟨hinter, h_sup_ge, h_V_card_eq, hU_card, hV_card, hsup_card⟩

end GoodTupleStructure

/-! ### 2. Existence of the Parameter `r` and Good Tuples -/

section ExistsGoodTuple

/-- For any `0 < ε < 1 / 2`, there exists an integer `r ≥ 100` such that
`((3r - 1) / (r - 1)) * (2 / 7 - ε / 2) < 6 / 7 - ε`. -/
theorem exists_r_ge_and_lt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ r : ℕ, 100 ≤ r ∧
      ((3 * (r : ℝ) - 1) / ((r : ℝ) - 1)) * (2 / 7 - ε / 2) < 6 / 7 - ε := by
  refine ⟨max 100 (Nat.ceil (4 / ε) + 2), le_max_left _ _, ?_⟩
  set r : ℕ := max 100 (Nat.ceil (4 / ε) + 2)
  have hr_sub_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (100 : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_max_left 100 (Nat.ceil (4 / ε) + 2)
    linarith
  have hr_gt : 4 / ε < (r : ℝ) - 1 := by
    have := Nat.le_ceil (4 / ε)
    have : (Nat.ceil (4 / ε) : ℝ) + 2 ≤ (r : ℝ) := by
      exact_mod_cast le_max_right 100 (Nat.ceil (4 / ε) + 2)
    linarith
  have hinv_lt : 2 / ((r : ℝ) - 1) < ε / 2 := by
    have h1 : ((r : ℝ) - 1)⁻¹ < (4 / ε)⁻¹ := inv_strictAnti₀ (by positivity) hr_gt
    have h2 : (4 / ε)⁻¹ = ε / 4 := by field_simp
    rw [div_eq_mul_inv]; linarith
  rw [show (3 * (r : ℝ) - 1) / ((r : ℝ) - 1) = 3 + 2 / ((r : ℝ) - 1) by field_simp; ring, add_mul]
  have : (2 / ((r : ℝ) - 1)) * (2 / 7 - ε / 2) < (ε / 2) * 1 :=
    mul_lt_mul' hinv_lt.le (by linarith) (by linarith) (by positivity)
  linarith

private lemma sum_Icc_top {M : Type*} [AddCommMonoid M] (n : ℕ) (hn : 1 ≤ n) (f : ℕ → M) :
    ∑ i ∈ Finset.Icc 1 n, f i = (∑ i ∈ Finset.Icc 1 (n - 1), f i) + f n := by
  cases n with
  | zero => omega
  | succ m => simpa using Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1) f

private lemma eventually_rpow_neg_le {η c₀ : ℝ} (hη : 0 < η) (hc : 0 < c₀) :
    ∃ T₀ : ℕ, ∀ t : ℕ, T₀ ≤ t → (t : ℝ) ^ (-η) ≤ c₀ := by
  let M : ℕ := Nat.ceil c₀⁻¹ + 1
  have hM1 : 1 ≤ M := Nat.le_add_left 1 _
  have hM_inv : (M : ℝ)⁻¹ ≤ c₀ := by
    simpa using inv_anti₀ (by positivity)
      ((Nat.le_ceil c₀⁻¹).trans (by exact_mod_cast Nat.le_succ _))
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hN1 : 1 ≤ N := by
    by_contra hN0; have h0 : N = 0 := by omega
    rw [h0, Nat.cast_zero] at hN; linarith [show (0 : ℝ) < 1 / η by positivity]
  refine ⟨M ^ N, fun t ht ↦ ?_⟩
  have ht_pos : (0 : ℝ) < t := by
    exact_mod_cast (hM1.trans (Nat.le_self_pow (by omega : N ≠ 0) M)).trans ht
  have h_pow_le : (M : ℝ) ≤ (t : ℝ) ^ η :=
    calc (M : ℝ) = (M : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (M : ℝ) ^ ((N : ℝ) * η) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM1) (((div_lt_iff₀ hη).mp hN).le)
      _ = ((M : ℝ) ^ (N : ℝ)) ^ η := Real.rpow_mul (by positivity) _ _
      _ ≤ (t : ℝ) ^ η := Real.rpow_le_rpow (by positivity)
          (by rw [Real.rpow_natCast]; exact_mod_cast ht) hη.le
  exact (Real.rpow_neg ht_pos.le η).symm ▸ (inv_anti₀ (by positivity) h_pow_le).trans hM_inv

private lemma sum_geom_Icc_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) (k : ℕ) :
    ∑ m ∈ Finset.Icc 1 k, q ^ m ≤ 2 * q := by
  have hshift : ∑ m ∈ Finset.Icc 1 k, q ^ m = ∑ j ∈ Finset.range k, q ^ (j + 1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), Finset.sum_range_succ, ih]
  have hhalf : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j = 2 * (1 - (1 / 2 : ℝ) ^ n) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [hshift]
  calc ∑ j ∈ Finset.range k, q ^ (j + 1)
      = q * ∑ j ∈ Finset.range k, q ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ q * ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ j :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ hq0 hq1 j) hq0
    _ = 2 * q * (1 - (1 / 2 : ℝ) ^ k) := by rw [hhalf k]; ring
    _ ≤ 2 * q := by
        have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
        nlinarith

private noncomputable def tupleDegSet {α : Type*} [DecidableEq α] {r : ℕ} (A : Fin r → Finset α)
    (i : ℕ) : Finset α :=
  (univ.sup A).filter fun z ↦ (univ.filter fun j : Fin r ↦ z ∈ A j).card = i

private lemma tupleDegSet_subset {α : Type*} [DecidableEq α] {r : ℕ} (A : Fin r → Finset α)
    (i : ℕ) : tupleDegSet A i ⊆ univ.sup A := filter_subset _ _

private lemma tupleDegSet_r_eq_inf' {α : Type*} [DecidableEq α] {r : ℕ} (hr : 1 ≤ r)
    (A : Fin r → Finset α) :
    tupleDegSet A r = univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩) A := by
  ext z; rw [tupleDegSet, mem_filter, mem_inf']
  refine ⟨fun ⟨_, hc⟩ j _ ↦ ?_,
    fun hall ↦ ⟨mem_sup.mpr ⟨⟨0, hr⟩, mem_univ _, hall _ (mem_univ _)⟩, ?_⟩⟩
  · have hfilt : univ.filter (fun l : Fin r ↦ z ∈ A l) = univ :=
      eq_univ_of_card _ (by simpa [card_fin] using hc)
    exact (mem_filter.mp (hfilt.symm ▸ mem_univ j : j ∈ univ.filter (z ∈ A ·))).2
  · have hfilt : univ.filter (fun l : Fin r ↦ z ∈ A l) = univ := by
      ext l; simp [hall l (mem_univ l)]
    rw [hfilt, card_fin]

private lemma inter_sup_eq_biUnion_tupleDegSet {α : Type*} [DecidableEq α] {r : ℕ}
    (A : Fin r → Finset α) (B : Finset α) :
    B ∩ univ.sup A = (Icc 1 r).biUnion (fun i ↦ B ∩ tupleDegSet A i) ∧
      ((Icc 1 r : Finset ℕ) : Set ℕ).PairwiseDisjoint fun i ↦ B ∩ tupleDegSet A i := by
  refine ⟨?_, fun i _ j _ hij ↦ disjoint_left.mpr fun z hzi hzj ↦ hij
    ((mem_filter.mp (mem_inter.mp hzi).2).2.symm.trans (mem_filter.mp (mem_inter.mp hzj).2).2)⟩
  ext z; simp only [mem_inter, mem_biUnion, mem_Icc, tupleDegSet, mem_filter]
  refine ⟨fun ⟨hzB, hzU⟩ ↦ ?_, fun ⟨i, _, hzB, hzU, _⟩ ↦ ⟨hzB, hzU⟩⟩
  obtain ⟨j₀, _, hj₀⟩ := mem_sup.mp hzU
  exact ⟨(univ.filter fun j : Fin r ↦ z ∈ A j).card,
    ⟨card_pos.mpr ⟨j₀, mem_filter.mpr ⟨mem_univ _, hj₀⟩⟩,
      by simpa [card_fin] using card_filter_le (univ : Finset (Fin r)) (z ∈ A ·)⟩,
    hzB, hzU, rfl⟩

private lemma card_inter_sup_eq_sum_tupleDegSet {α : Type*} [DecidableEq α] {r : ℕ}
    (A : Fin r → Finset α) (B : Finset α) :
    #(B ∩ univ.sup A) = ∑ i ∈ Icc 1 r, #(B ∩ tupleDegSet A i) := by
  obtain ⟨hpart, hdisj⟩ := inter_sup_eq_biUnion_tupleDegSet A B; rw [hpart, card_biUnion hdisj]

private lemma card_inter_sup_eq_split {α : Type*} [DecidableEq α] {r : ℕ} (hr : 1 ≤ r)
    (A : Fin r → Finset α) (B : Finset α) :
    #(B ∩ univ.sup A) =
      #(B ∩ tupleDegSet A r) + ∑ j : Fin (r - 1), #(B ∩ tupleDegSet A (j + 1)) := by
  rw [card_inter_sup_eq_sum_tupleDegSet, sum_Icc_top r hr, add_comm]; congr 1
  have hshift : ∀ m : ℕ, ∑ i ∈ Icc 1 m, #(B ∩ tupleDegSet A i) =
      ∑ j ∈ range m, #(B ∩ tupleDegSet A (j + 1)) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1), sum_range_succ, ih]
  rw [hshift (r - 1), ← Fin.sum_univ_eq_sum_range (fun j ↦ #(B ∩ tupleDegSet A (j + 1)))]

private lemma sum_mul_card_inter_S {α : Type*} [DecidableEq α] {r : ℕ} (A : Fin r → Finset α)
    (B : Finset α) : ∑ i ∈ Icc 1 r, i * #(B ∩ tupleDegSet A i) = ∑ j : Fin r, #(B ∩ A j) := by
  obtain ⟨hpart, hdisj⟩ := inter_sup_eq_biUnion_tupleDegSet A B
  have h1 : ∑ i ∈ Icc 1 r, i * #(B ∩ tupleDegSet A i) =
      ∑ z ∈ B ∩ univ.sup A, (univ.filter fun j : Fin r ↦ z ∈ A j).card := by
    calc ∑ i ∈ Icc 1 r, i * #(B ∩ tupleDegSet A i)
        = ∑ i ∈ Icc 1 r, ∑ z ∈ B ∩ tupleDegSet A i, (univ.filter fun j : Fin r ↦ z ∈ A j).card :=
          sum_congr rfl fun i _ ↦ by
            have hc : ∑ z ∈ B ∩ tupleDegSet A i, (univ.filter fun j : Fin r ↦ z ∈ A j).card =
                ∑ _z ∈ B ∩ tupleDegSet A i, i :=
              sum_congr rfl fun z hz ↦ (mem_filter.mp (mem_inter.mp hz).2).2
            rw [hc, sum_const, smul_eq_mul, mul_comm]
      _ = ∑ z ∈ (Icc 1 r).biUnion (fun i ↦ B ∩ tupleDegSet A i),
            (univ.filter fun j : Fin r ↦ z ∈ A j).card := (sum_biUnion hdisj).symm
      _ = _ := by rw [hpart]
  have h2 : ∑ z ∈ B ∩ univ.sup A, (univ.filter fun j : Fin r ↦ z ∈ A j).card =
      ∑ z ∈ B, (univ.filter fun j : Fin r ↦ z ∈ A j).card := by
    have hsplit := sum_filter_add_sum_filter_not B (· ∈ univ.sup A)
      (fun z ↦ (univ.filter fun j : Fin r ↦ z ∈ A j).card)
    have hzero : ∑ z ∈ B.filter (· ∉ univ.sup A),
        (univ.filter fun j : Fin r ↦ z ∈ A j).card = 0 :=
      sum_eq_zero fun z hz ↦ by
        have hnot : ∀ j : Fin r, z ∉ A j := by simpa [mem_sup] using (mem_filter.mp hz).2
        simp [filter_eq_empty_iff.mpr fun j _ ↦ hnot j]
    rw [show B.filter (· ∈ univ.sup A) = B ∩ univ.sup A by ext z; simp, hzero, add_zero] at hsplit
    exact hsplit
  rw [h1, h2, sum_congr rfl fun z _ ↦ card_filter _ _, sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  have hinter : B ∩ A j = B.filter fun z ↦ z ∈ A j := by ext z; simp
  nth_rw 1 [hinter]; rw [card_filter]

private lemma sum_mul_sub_one_card_S {α : Type*} [DecidableEq α] {r t : ℕ} (A : Fin r → Finset α)
    (hint : ∀ i j, t ≤ #(A i ∩ A j)) :
    r * (r - 1) * t ≤ ∑ i ∈ Icc 1 r, i * (i - 1) * #(tupleDegSet A i) := by
  obtain ⟨hpart, hdisj⟩ := inter_sup_eq_biUnion_tupleDegSet A (univ.sup A)
  rw [inter_self] at hpart
  have hinter_eq : ∀ i, univ.sup A ∩ tupleDegSet A i = tupleDegSet A i :=
    fun i ↦ inter_eq_right.mpr (tupleDegSet_subset A i)
  have hpart' : univ.sup A = (Icc 1 r).biUnion (tupleDegSet A) :=
    hpart.trans (biUnion_congr rfl fun i _ ↦ hinter_eq i)
  have hdisj' : ((Icc 1 r : Finset ℕ) : Set ℕ).PairwiseDisjoint (tupleDegSet A) :=
    fun _ hi _ hj hij ↦ by simpa [hinter_eq] using hdisj hi hj hij
  have h1 : ∑ i ∈ Icc 1 r, i * (i - 1) * #(tupleDegSet A i) =
      ∑ z ∈ univ.sup A, ((univ.filter fun j : Fin r ↦ z ∈ A j).offDiag).card :=
    calc ∑ i ∈ Icc 1 r, i * (i - 1) * #(tupleDegSet A i)
        = ∑ i ∈ Icc 1 r, ∑ z ∈ tupleDegSet A i,
            ((univ.filter fun j : Fin r ↦ z ∈ A j).offDiag).card :=
          sum_congr rfl fun i _ ↦ by
            have hc : ∑ z ∈ tupleDegSet A i,
                ((univ.filter fun j : Fin r ↦ z ∈ A j).offDiag).card =
                  ∑ _z ∈ tupleDegSet A i, i * (i - 1) := sum_congr rfl fun z hz ↦ by
              rw [offDiag_card, (mem_filter.mp hz).2, Nat.mul_sub_one]
            rw [hc, sum_const, smul_eq_mul, mul_comm]
      _ = ∑ z ∈ (Icc 1 r).biUnion (tupleDegSet A),
            ((univ.filter fun j : Fin r ↦ z ∈ A j).offDiag).card := (sum_biUnion hdisj').symm
      _ = _ := by rw [← hpart']
  have h2 : ∑ z ∈ univ.sup A, ((univ.filter fun j : Fin r ↦ z ∈ A j).offDiag).card =
      ∑ p ∈ (univ : Finset (Fin r)).offDiag, #(A p.1 ∩ A p.2) := by
    have hpt : ∀ z ∈ univ.sup A, ((univ.filter fun j : Fin r ↦ z ∈ A j).offDiag).card =
        ∑ p ∈ (univ : Finset (Fin r)).offDiag, if z ∈ A p.1 ∩ A p.2 then 1 else 0 := fun z _ ↦ by
      have heq : (univ.filter fun j : Fin r ↦ z ∈ A j).offDiag =
          (univ : Finset (Fin r)).offDiag.filter fun p ↦ z ∈ A p.1 ∩ A p.2 := by
        ext p; simp only [mem_offDiag, mem_filter, mem_univ, mem_inter]; tauto
      rw [heq, card_filter]
    rw [sum_congr rfl hpt, sum_comm]; refine sum_congr rfl fun p _ ↦ ?_
    rw [← card_filter]; congr 1; ext z
    simp only [mem_filter, mem_sup, mem_univ, true_and, mem_inter]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨p.1, h1⟩, h1, h2⟩⟩
  rw [h1, h2]
  calc r * (r - 1) * t
      = ∑ _p ∈ (univ : Finset (Fin r)).offDiag, t := by
        rw [sum_const, offDiag_card, card_fin, Nat.mul_sub_one, smul_eq_mul]
    _ ≤ _ := sum_le_sum fun p _ ↦ hint p.1 p.2

private lemma tuple_small_a_le {α : Type*} [DecidableEq α] {r t k x : ℕ} (hr : 4 ≤ r)
    (hr2k : (r - 2) * k ≤ t) {A : Fin r → Finset α} (hcard : ∀ i, #(A i) = t + k)
    (hint : ∀ i j, t ≤ #(A i ∩ A j)) (har_eq : #(tupleDegSet A r) = t - (r - 2) * k + x) :
    (r - 1) * #(tupleDegSet A (r - 1)) + r * x ≤ r * (r - 1) * k ∧
      #(tupleDegSet A (r - 1)) ≤ r * k ∧
      ∑ i ∈ Icc 1 (r - 2), #(tupleDegSet A i) ≤ 3 * x ∧
      ∑ i ∈ Icc 1 r, i * #(tupleDegSet A i) = r * (t + k) := by
  let a : ℕ → ℕ := fun i ↦ #(tupleDegSet A i)
  have hsum_a1 : ∑ i ∈ Icc 1 r, i * a i = r * (t + k) := by
    have h := sum_mul_card_inter_S A (univ.sup A)
    have hleft : ∑ i ∈ Icc 1 r, i * #(univ.sup A ∩ tupleDegSet A i) = ∑ i ∈ Icc 1 r, i * a i :=
      sum_congr rfl fun i _ ↦ by dsimp [a]; rw [inter_eq_right.mpr (tupleDegSet_subset A i)]
    have hright : ∑ j : Fin r, #(univ.sup A ∩ A j) = r * (t + k) := by
      have hterm : ∀ j : Fin r, #(univ.sup A ∩ A j) = t + k := fun j ↦ by
        rw [inter_eq_right.mpr (le_sup (f := A) (mem_univ j))]; exact hcard j
      rw [sum_congr rfl fun j _ ↦ hterm j, sum_const, card_fin, smul_eq_mul]
    rw [← hleft, h, hright]
  have hsum_a2 := sum_mul_sub_one_card_S A hint
  have har1_mul_le : (r - 1) * a (r - 1) + r * x ≤ r * (r - 1) * k := by
    have hle_sum : (r - 1) * a (r - 1) + r * a r ≤ r * (t + k) := by
      rw [← hsum_a1, sum_Icc_top r (by omega), sum_Icc_top (r - 1) (by omega)]; omega
    have h_ar_rw : r * a r + r * ((r - 2) * k) = r * t + r * x := by
      change r * #(tupleDegSet A r) + r * ((r - 2) * k) = r * t + r * x; rw [har_eq]
      calc r * (t - (r - 2) * k + x) + r * ((r - 2) * k)
          = r * (t - (r - 2) * k + (r - 2) * k) + r * x := by ring
        _ = r * t + r * x := by rw [Nat.sub_add_cancel hr2k]
    have h_rhs_rw : r * (t + k) + r * ((r - 2) * k) = r * t + r * (r - 1) * k := by
      have hr1 : r - 1 = (r - 2) + 1 := by omega
      calc r * (t + k) + r * ((r - 2) * k) = r * t + r * (((r - 2) + 1) * k) := by ring
        _ = r * t + r * (r - 1) * k := by rw [← hr1]; ring
    omega
  have har1_le : a (r - 1) ≤ r * k :=
    Nat.le_of_mul_le_mul_left (by nlinarith : (r - 1) * a (r - 1) ≤ (r - 1) * (r * k)) (by omega)
  have hsum_small : ∑ i ∈ Icc 1 (r - 2), a i ≤ 3 * x := by
    have hZ_sum1 : ∑ i ∈ Icc 1 r, (i : ℤ) * (a i : ℤ) = (r : ℤ) * ((t : ℤ) + k) := by
      exact_mod_cast hsum_a1
    have hZ_sum2 : (r : ℤ) * ((r : ℤ) - 1) * t ≤
        ∑ i ∈ Icc 1 r, (i : ℤ) * ((i : ℤ) - 1) * (a i : ℤ) := by
      have hz := Int.ofNat_le.mpr hsum_a2
      have hl : ((r * (r - 1) * t : ℕ) : ℤ) = (r : ℤ) * ((r : ℤ) - 1) * t := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      have hr' : ((∑ i ∈ Icc 1 r, i * (i - 1) * #(tupleDegSet A i) : ℕ) : ℤ) =
          ∑ i ∈ Icc 1 r, (i : ℤ) * ((i : ℤ) - 1) * (a i : ℤ) := by
        rw [Nat.cast_sum]; refine sum_congr rfl fun i hi ↦ ?_
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (mem_Icc.mp hi).1, Nat.cast_one]
      rwa [hl, hr'] at hz
    have hZ_comb : ∑ i ∈ Icc 1 r, (i : ℤ) * ((r : ℤ) - 1 - i) * (a i : ℤ) ≤
        ((r : ℤ) - 2) * ((r : ℤ) * ((t : ℤ) + k)) - (r : ℤ) * ((r : ℤ) - 1) * t := by
      have hid : ∑ i ∈ Icc 1 r, (i : ℤ) * ((r : ℤ) - 1 - i) * (a i : ℤ) =
          ((r : ℤ) - 2) * ∑ i ∈ Icc 1 r, (i : ℤ) * (a i : ℤ) -
            ∑ i ∈ Icc 1 r, (i : ℤ) * ((i : ℤ) - 1) * (a i : ℤ) := by
        rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ ↦ by ring
      rw [hid, hZ_sum1]; linarith
    have hZ_split : ∑ i ∈ Icc 1 r, (i : ℤ) * ((r : ℤ) - 1 - i) * (a i : ℤ) =
        (∑ i ∈ Icc 1 (r - 2), (i : ℤ) * ((r : ℤ) - 1 - i) * (a i : ℤ)) - (r : ℤ) * (a r : ℤ) := by
      rw [sum_Icc_top r (by omega), sum_Icc_top (r - 1) (by omega),
        show ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 by omega, show r - 1 - 1 = r - 2 by omega]; ring
    have hZ_ar : (a r : ℤ) = (t : ℤ) - ((r : ℤ) - 2) * k + x := by
      have hc : ((a r : ℕ) : ℤ) = ((t - (r - 2) * k + x : ℕ) : ℤ) := by exact_mod_cast har_eq
      rw [Nat.cast_add, Nat.cast_sub hr2k, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ r)] at hc
      push_cast at hc ⊢; exact hc
    have hZ_bound : ∑ i ∈ Icc 1 (r - 2), (i : ℤ) * ((r : ℤ) - 1 - i) * (a i : ℤ) ≤
        (r : ℤ) * (x : ℤ) := by
      rw [hZ_split] at hZ_comb
      have : ((r : ℤ) - 2) * ((r : ℤ) * ((t : ℤ) + k)) -
          (r : ℤ) * ((r : ℤ) - 1) * t + (r : ℤ) * (a r : ℤ) = (r : ℤ) * (x : ℤ) := by
        rw [hZ_ar]; ring
      linarith
    have hZ_term_lb : ((r : ℤ) - 2) * ∑ i ∈ Icc 1 (r - 2), (a i : ℤ) ≤
        ∑ i ∈ Icc 1 (r - 2), (i : ℤ) * ((r : ℤ) - 1 - i) * (a i : ℤ) := by
      rw [mul_sum]; refine sum_le_sum fun i hi ↦ ?_
      have hi1 : (1 : ℤ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
      have hir : (i : ℤ) ≤ (r : ℤ) - 2 := by have := (mem_Icc.mp hi).2; omega
      have hfac : 0 ≤ ((i : ℤ) - 1) * ((r : ℤ) - 2 - i) := mul_nonneg (by linarith) (by linarith)
      exact mul_le_mul_of_nonneg_right (by nlinarith) (Int.natCast_nonneg _)
    have h3 : ((r : ℤ) - 2) * ∑ i ∈ Icc 1 (r - 2), (a i : ℤ) ≤ ((r : ℤ) - 2) * (3 * (x : ℤ)) :=
      calc ((r : ℤ) - 2) * ∑ i ∈ Icc 1 (r - 2), (a i : ℤ) ≤ (r : ℤ) * (x : ℤ) :=
            hZ_term_lb.trans hZ_bound
        _ ≤ (3 * ((r : ℤ) - 2)) * (x : ℤ) :=
            mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
        _ = ((r : ℤ) - 2) * (3 * (x : ℤ)) := by ring
    exact_mod_cast le_of_mul_le_mul_left h3 (by omega : (0 : ℤ) < (r : ℤ) - 2)
  exact ⟨har1_mul_le, har1_le, hsum_small, hsum_a1⟩

private lemma B_layer_bounds {α : Type*} [DecidableEq α] {r t k x : ℕ} (hr : 4 ≤ r)
    (hr2k : (r - 2) * k ≤ t) (hx1 : 1 ≤ x) {𝒲 : Finset (Finset α)}
    (h𝒲_int : (𝒲 : Set (Finset α)).IsTIntersecting t) (h𝒲_card : ∀ B ∈ 𝒲, #B = t + k)
    {A : Fin r → Finset α} (hA_mem : ∀ i, A i ∈ 𝒲)
    (hA_min : ∀ B_tup : Fin r → Finset α, (∀ i, B_tup i ∈ 𝒲) →
      #(univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) A) ≤
        #(univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) B_tup))
    (har_eq : #(tupleDegSet A r) = t - (r - 2) * k + x)
    (har1_mul_le : (r - 1) * #(tupleDegSet A (r - 1)) + r * x ≤ r * (r - 1) * k)
    (hsum_a1 : ∑ i ∈ Icc 1 r, i * #(tupleDegSet A i) = r * (t + k)) :
    ∀ B ∈ 𝒲,
      let b : ℕ → ℕ := fun i ↦ #(B ∩ tupleDegSet A i)
      let a : ℕ → ℕ := fun i ↦ #(tupleDegSet A i)
      let m : ℕ := k - (a r - b r)
      1 ≤ m ∧ m ≤ k ∧ a r - b r = k - m ∧ x ≤ (r - 1) * m ∧
        (r - 1) * (a (r - 1) - b (r - 1)) ≤ r * m ∧ (∀ i ∈ Icc 1 (r - 1), a i - b i ≤ r * m) ∧
        (r - 1) * (t + k - #(B ∩ univ.sup A)) ≤ x + m := by
  intro B hB b a m
  have hne : (univ : Finset (Fin r)).Nonempty := univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  have hSr_eq : tupleDegSet A r = univ.inf' hne A := tupleDegSet_r_eq_inf' (by omega) A
  have hb_le_a : ∀ i, b i ≤ a i := fun i ↦ card_le_card inter_subset_right
  have hne_erase : ∀ j : Fin r, (univ.erase j).Nonempty := fun j ↦ by
    rw [← card_pos, card_erase_of_mem (mem_univ j), card_fin]; omega
  have hTj_le : ∀ j : Fin r, a r ≤ #(B ∩ (univ.erase j).inf' (hne_erase j) A) := fun j ↦ by
    let A' : Fin r → Finset α := Function.update A j B
    have hA'_mem : ∀ l, A' l ∈ 𝒲 := fun l ↦ by
      by_cases hlj : l = j
      · subst hlj; simpa [A'] using hB
      · simpa [A', hlj] using hA_mem l
    have hinf_eq : univ.inf' hne A' = B ∩ (univ.erase j).inf' (hne_erase j) A := by
      ext z; simp only [mem_inf', mem_univ, forall_true_left, mem_inter, mem_erase, ne_eq,
        and_true, A']
      exact ⟨fun hall ↦ ⟨by simpa using hall j, fun l hlj ↦ by simpa [hlj] using hall l⟩,
        fun ⟨hzB, hall⟩ l ↦ if hlj : l = j then by subst hlj; simpa using hzB else by
          simpa [hlj] using hall l hlj⟩
    have hmin := hA_min A' hA'_mem; rwa [hinf_eq, ← hSr_eq] at hmin
  have har_sub_br : a r - b r ≤ k := by
    let j₀ : Fin r := ⟨0, by omega⟩; let j₁ : Fin r := ⟨1, by omega⟩
    let T₀ := (univ.erase j₀).inf' (hne_erase j₀) A
    have hSr_inter : tupleDegSet A r = A j₀ ∩ T₀ := by
      ext z; simp only [hSr_eq, T₀, mem_inf', mem_univ, forall_true_left, mem_inter, mem_erase,
        ne_eq, and_true]
      exact ⟨fun hall ↦ ⟨hall j₀, fun l _ ↦ hall l⟩,
        fun ⟨hj₀, hall⟩ l ↦ if hlj : l = j₀ then hlj ▸ hj₀ else hall l hlj⟩
    have hsub_BT : B ∩ tupleDegSet A r ⊆ B ∩ T₀ :=
      hSr_inter ▸ inter_subset_inter Subset.rfl inter_subset_right
    have hT₀_sub : T₀ ⊆ A j₁ :=
      inf'_le A (mem_erase.mpr ⟨by simp [j₁, j₀, Fin.ext_iff], mem_univ _⟩)
    have hsdiff_sub : (B ∩ T₀) \ (B ∩ tupleDegSet A r) ⊆ A j₁ \ A j₀ := fun z hz ↦ by
      rw [mem_sdiff] at hz; have hzBT := mem_inter.mp hz.1
      have hnz : z ∉ A j₀ := fun hzj₀ ↦
        hz.2 (mem_inter.mpr ⟨hzBT.1, hSr_inter ▸ mem_inter.mpr ⟨hzj₀, hzBT.2⟩⟩)
      exact mem_sdiff.mpr ⟨hT₀_sub hzBT.2, hnz⟩
    have hcard_diff : #(B ∩ T₀) - b r ≤ k := by
      rw [← card_sdiff_of_subset hsub_BT]
      have := card_inter_add_card_sdiff (A j₁) (A j₀)
      have := h𝒲_int (hA_mem j₁) (hA_mem j₀); have := h𝒲_card (A j₁) (hA_mem j₁)
      exact (card_le_card hsdiff_sub).trans (by omega)
    exact (Nat.sub_le_sub_right (hTj_le j₀) (b r)).trans hcard_diff
  have hm_le : m ≤ k := Nat.sub_le _ _
  have har_br_eq : a r - b r = k - m := by dsimp [m]; omega
  have hsum_Tj : ∑ j : Fin r, #(B ∩ (univ.erase j).inf' (hne_erase j) A) =
      b (r - 1) + r * b r := by
    have h1 : ∀ j : Fin r, #(B ∩ (univ.erase j).inf' (hne_erase j) A) =
        ∑ z ∈ B, if ∀ l : Fin r, l ≠ j → z ∈ A l then 1 else 0 := fun j ↦ by
      rw [show B ∩ (univ.erase j).inf' (hne_erase j) A =
        B.filter fun z ↦ ∀ l : Fin r, l ≠ j → z ∈ A l by
          ext z; simp [mem_inter, mem_filter, mem_inf', mem_erase], card_filter]
    rw [sum_congr rfl fun j _ ↦ h1 j, sum_comm]
    have hpt : ∀ z ∈ B, (∑ j : Fin r, if ∀ l : Fin r, l ≠ j → z ∈ A l then 1 else 0) =
        (if z ∈ tupleDegSet A (r - 1) then 1 else 0) +
          r * (if z ∈ tupleDegSet A r then 1 else 0) :=
      fun z _ ↦ by
        let S := univ.filter fun l : Fin r ↦ z ∈ A l
        have htot : S.card + (univ.filter fun l : Fin r ↦ z ∉ A l).card = r := by
          simpa [S, card_fin] using card_filter_add_card_filter_not (s := (univ : Finset (Fin r)))
            (fun l ↦ z ∈ A l)
        have hS_le : S.card ≤ r := by
          simpa [S, card_fin] using card_filter_le (univ : Finset (Fin r)) (fun l ↦ z ∈ A l)
        have hS_sup : 1 ≤ S.card → z ∈ univ.sup A := fun h1 ↦ by
          obtain ⟨l, hl⟩ := card_pos.mp h1
          exact mem_sup.mpr ⟨l, mem_univ _, (mem_filter.mp hl).2⟩
        rcases Nat.lt_or_eq_of_le hS_le with _ | heq
        · rcases Nat.lt_or_eq_of_le (by omega : S.card ≤ r - 1) with _ | heq1
          · have h0 : ∀ j : Fin r, ¬ ∀ l : Fin r, l ≠ j → z ∈ A l := fun j hall ↦ by
              have hsub : (univ.filter fun l : Fin r ↦ z ∉ A l) ⊆ {j} := fun l hl ↦ by
                rw [mem_singleton]; by_contra hlj; exact (mem_filter.mp hl).2 (hall l hlj)
              have := (card_le_card hsub).trans_eq (card_singleton j); omega
            have hns1 : z ∉ tupleDegSet A (r - 1) := fun h ↦ by
              have := (mem_filter.mp h).2; change S.card = r - 1 at this; omega
            have hnsr : z ∉ tupleDegSet A r := fun h ↦ by
              have := (mem_filter.mp h).2; change S.card = r at this; omega
            simp [h0, hns1, hnsr]
          · obtain ⟨j₀, hj₀⟩ := card_eq_one.mp (by omega :
              (univ.filter fun l : Fin r ↦ z ∉ A l).card = 1)
            have hiff : ∀ j : Fin r, (∀ l : Fin r, l ≠ j → z ∈ A l) ↔ j = j₀ := fun j ↦ by
              refine ⟨fun hall ↦ ?_, fun hj l hlj ↦ ?_⟩
              · have hmem : j₀ ∈ univ.filter (fun l : Fin r ↦ z ∉ A l) := by
                  rw [hj₀]; exact mem_singleton_self j₀
                by_contra hne_j; exact (mem_filter.mp hmem).2 (hall j₀ (Ne.symm hne_j))
              · rw [hj] at hlj; by_contra hnl
                have hmem : l ∈ ({j₀} : Finset (Fin r)) := by
                  rw [← hj₀]; exact mem_filter.mpr ⟨mem_univ _, hnl⟩
                exact hlj (mem_singleton.mp hmem)
            have hs1 : z ∈ tupleDegSet A (r - 1) := mem_filter.mpr ⟨hS_sup (by omega), heq1⟩
            have hnsr : z ∉ tupleDegSet A r := fun h ↦ by
              have := (mem_filter.mp h).2; change S.card = r at this; omega
            simp only [hiff, sum_boole]
            rw [show (univ.filter fun j : Fin r ↦ j = j₀) = {j₀} by ext j; simp, card_singleton]
            split_ifs; omega
        · have hfilt_u : univ.filter (fun l : Fin r ↦ z ∈ A l) = univ :=
            eq_univ_of_card S (by simpa [card_fin] using heq)
          have hall : ∀ l : Fin r, z ∈ A l := fun l ↦
            (mem_filter.mp (hfilt_u.symm ▸ mem_univ l : l ∈ univ.filter (z ∈ A ·))).2
          have hs_r : z ∈ tupleDegSet A r := mem_filter.mpr ⟨hS_sup (by omega), heq⟩
          have hns1 : z ∉ tupleDegSet A (r - 1) := fun h ↦ by
            have := (mem_filter.mp h).2; change S.card = r - 1 at this; omega
          simp [hall, hs_r, hns1]
    rw [sum_congr rfl hpt, sum_add_distrib, ← mul_sum]
    have hs1 : ∑ z ∈ B, (if z ∈ tupleDegSet A (r - 1) then 1 else 0) = b (r - 1) := by
      rw [(show b (r - 1) = (B.filter (· ∈ tupleDegSet A (r - 1))).card by rfl), card_filter]
    have hs2 : ∑ z ∈ B, (if z ∈ tupleDegSet A r then 1 else 0) = b r := by
      rw [(show b r = (B.filter (· ∈ tupleDegSet A r)).card by rfl), card_filter]
    rw [hs1, hs2]
  have hbr_lb : r * a r ≤ b (r - 1) + r * b r :=
    (by simp : r * a r = ∑ _j : Fin r, a r).symm ▸
      (sum_le_sum fun j _ ↦ hTj_le j).trans_eq hsum_Tj
  have h_rk_m : r * (k - m) ≤ b (r - 1) := by
    have : r * a r = r * (k - m) + r * b r := by
      rw [← har_br_eq, ← mul_add, Nat.sub_add_cancel (hb_le_a r)]
    omega
  have hx_le : x ≤ (r - 1) * m := by
    have h1 : (r - 1) * (r * (k - m)) ≤ (r - 1) * a (r - 1) :=
      Nat.mul_le_mul_left (r - 1) (h_rk_m.trans (hb_le_a (r - 1)))
    have h2 : (r - 1) * (r * k) = (r - 1) * (r * (k - m)) + r * ((r - 1) * m) := by
      conv_lhs => rw [(Nat.sub_add_cancel hm_le).symm]
      ring
    exact Nat.le_of_mul_le_mul_left (by linarith : r * x ≤ r * ((r - 1) * m)) (by omega)
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have : m = 0 := by omega
    rw [this, mul_zero] at hx_le; omega
  have hsum_b1 : r * t ≤ ∑ i ∈ Icc 1 r, i * b i :=
    calc r * t = ∑ _j : Fin r, t := by simp
      _ ≤ ∑ j : Fin r, #(B ∩ A j) := sum_le_sum fun j _ ↦ h𝒲_int hB (hA_mem j)
      _ = ∑ i ∈ Icc 1 r, i * b i := (sum_mul_card_inter_S A B).symm
  have hdiff_sum : ∑ i ∈ Icc 1 (r - 1), i * (a i - b i) ≤ r * m := by
    have h1 : ∑ i ∈ Icc 1 (r - 1), i * (a i - b i) + ∑ i ∈ Icc 1 (r - 1), i * b i =
        ∑ i ∈ Icc 1 (r - 1), i * a i := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by rw [← mul_add, Nat.sub_add_cancel (hb_le_a i)]
    have h2 := sum_Icc_top r (by omega) (fun i ↦ i * a i)
    have h3 := sum_Icc_top r (by omega) (fun i ↦ i * b i)
    have h4 : ∑ i ∈ Icc 1 r, i * a i = r * t + r * k := by
      change ∑ i ∈ Icc 1 r, i * #(tupleDegSet A i) = r * t + r * k; rw [hsum_a1, mul_add]
    have h5 : r * (a r - b r) = r * (k - m) := congrArg (r * ·) har_br_eq
    have h6 : r * k = r * (k - m) + r * m := by rw [← mul_add, Nat.sub_add_cancel hm_le]
    have h7 : r * (a r - b r) + r * b r = r * a r := by
      rw [← mul_add, Nat.sub_add_cancel (hb_le_a r)]
    omega
  have har1_diff : (r - 1) * (a (r - 1) - b (r - 1)) ≤ r * m :=
    (single_le_sum (f := fun i ↦ i * (a i - b i))
      (fun _ _ ↦ Nat.zero_le _) (mem_Icc.mpr ⟨by omega, le_rfl⟩)).trans hdiff_sum
  have hai_diff : ∀ i ∈ Icc 1 (r - 1), a i - b i ≤ r * m := fun i hi ↦
    (Nat.le_mul_of_pos_left _ (mem_Icc.mp hi).1).trans
      ((single_le_sum (fun _ _ ↦ Nat.zero_le _) hi).trans hdiff_sum)
  have he_bound : (r - 1) * (t + k - #(B ∩ univ.sup A)) ≤ x + m := by
    have hsum_b_eq : ∑ i ∈ Icc 1 r, b i = #(B ∩ univ.sup A) :=
      (card_inter_sup_eq_sum_tupleDegSet A B).symm
    have h1 : ∑ i ∈ Icc 1 r, i * b i ≤ (r - 1) * #(B ∩ univ.sup A) + b r := by
      rw [← hsum_b_eq, sum_Icc_top r (by omega) (fun i ↦ i * b i), sum_Icc_top r (by omega) b]
      have h2 : ∑ i ∈ Icc 1 (r - 1), i * b i ≤ (r - 1) * ∑ i ∈ Icc 1 (r - 1), b i := by
        rw [mul_sum]; exact sum_le_sum fun i hi ↦ Nat.mul_le_mul_right _ (mem_Icc.mp hi).2
      have h_mul : (r - 1) * (∑ i ∈ Icc 1 (r - 1), b i + b r) =
          (r - 1) * ∑ i ∈ Icc 1 (r - 1), b i + (r - 1) * b r := mul_add _ _ _
      have h_r : (r - 1) * b r + b r = r * b r := by
        calc (r - 1) * b r + b r = ((r - 1) + 1) * b r := by ring
          _ = r * b r := by rw [show r - 1 + 1 = r by omega]
      omega
    have hbr_eq : b r + (r - 1) * k = t + x + m := by
      have h3 : b r + (k - m) = t - (r - 2) * k + x := by
        rw [← har_eq, ← har_br_eq]; exact Nat.add_sub_cancel' (hb_le_a r)
      have := Nat.sub_add_cancel hr2k
      have : (r - 1) * k = (r - 2) * k + k := by
        rw [show r - 1 = (r - 2) + 1 by omega, add_mul, one_mul]
      have := (Nat.sub_add_cancel hm_le).symm; omega
    have hBU_le : #(B ∩ univ.sup A) ≤ t + k :=
      (card_le_card inter_subset_left).trans_eq (h𝒲_card B hB)
    have h4 : (r - 1) * (t + k) + b r = r * t + x + m := by
      calc (r - 1) * (t + k) + b r = (r - 1) * t + (b r + (r - 1) * k) := by ring
        _ = (r - 1) * t + (t + x + m) := by rw [hbr_eq]
        _ = ((r - 1) + 1) * t + x + m := by ring
        _ = r * t + x + m := by rw [show r - 1 + 1 = r by omega]
    have h3 : (r - 1) * #(B ∩ univ.sup A) + (r - 1) * (t + k - #(B ∩ univ.sup A)) =
        (r - 1) * (t + k) := by rw [← mul_add, Nat.add_sub_cancel' hBU_le]
    omega
  exact ⟨hm1, hm_le, har_br_eq, hx_le, har1_diff, hai_diff, he_bound⟩

private lemma piece_card_bound {α : Type*} [DecidableEq α] {ε : ℝ} {r t k x m : ℕ}
    (hr100 : 100 ≤ r) (ht1 : 1 ≤ t) (hk1 : 1 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hk_lt_t : k < t) (h2k_le_t : 2 * k ≤ t) (hk_sq_le : (k : ℝ) ^ 2 ≤ (t : ℝ) / 2)
    (hk_le : (k : ℝ) ≤ (t : ℝ) ^ (2 / 7 - ε / 2))
    {A : Fin r → Finset α} {𝒲 : Finset (Finset α)}
    (h𝒲_link : ∀ X : Finset α, #(𝒲.linkAt X) ≤ (k + 1) ^ (t + k - #X))
    (har_le : #(tupleDegSet A r) ≤ t + k) (har1_le : #(tupleDegSet A (r - 1)) ≤ r * k)
    (hsum_small : ∑ i ∈ Icc 1 (r - 2), #(tupleDegSet A i) ≤ 3 * x)
    (d : Fin (r - 1) → ℕ) (P : Finset (Finset α))
    (hP_sub : ∀ B ∈ P, B ∈ 𝒲 ∧ #(tupleDegSet A r) - #(B ∩ tupleDegSet A r) = k - m ∧
      (∀ j : Fin (r - 1), #(tupleDegSet A (j + 1)) - #(B ∩ tupleDegSet A (j + 1)) = d j) ∧
      x ≤ (r - 1) * m ∧
      (r - 1) * (#(tupleDegSet A (r - 1)) - #(B ∩ tupleDegSet A (r - 1))) ≤ r * m ∧
      (r - 1) * (t + k - #(B ∩ univ.sup A)) ≤ x + m) :
    (#P : ℝ) ≤ 3 * (t.choose k : ℝ) *
      (4 * (r : ℝ) ^ 2 * (2 : ℝ) ^ (3 * (r - 1)) *
        (t : ℝ) ^ (-(1 - ((3 * (r : ℝ) - 1) / ((r : ℝ) - 1)) * (2 / 7 - ε / 2)))) ^ m := by
  let α₀ : ℝ := 2 / 7 - ε / 2
  let β₀ : ℝ := ((3 * (r : ℝ) - 1) / ((r : ℝ) - 1)) * α₀
  let γ : ℝ := 1 - β₀
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht1
  have hk_real_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  by_cases hne_P : P.Nonempty
  · obtain ⟨B₀, hB₀_P⟩ := hne_P
    obtain ⟨_, hB₀_m, hB₀_d, hx_le, har1_diff_B₀, he_bound_B₀⟩ := hP_sub B₀ hB₀_P
    let j_last : Fin (r - 1) := ⟨r - 2, by omega⟩
    have hj_last_val : (j_last : ℕ) + 1 = r - 1 := by simp [j_last]; omega
    have hd_last_eq : d j_last = #(tupleDegSet A (r - 1)) - #(B₀ ∩ tupleDegSet A (r - 1)) := by
      simpa [hj_last_val] using (hB₀_d j_last).symm
    have hd_last_le : (r - 1) * d j_last ≤ r * m := hd_last_eq ▸ har1_diff_B₀
    have hkm_le_ar : k - m ≤ #(tupleDegSet A r) := hB₀_m ▸ Nat.sub_le _ _
    have hd_last_le_ar1 : d j_last ≤ #(tupleDegSet A (r - 1)) := hd_last_eq ▸ Nat.sub_le _ _
    let s₀ := #(B₀ ∩ univ.sup A)
    have hs₀_eq : ∀ B ∈ P, #(B ∩ univ.sup A) = s₀ := fun B hB ↦ by
      obtain ⟨_, hBm, hBd, _⟩ := hP_sub B hB
      have hBr : #(B ∩ tupleDegSet A r) = #(B₀ ∩ tupleDegSet A r) := by
        have := card_le_card (inter_subset_right (s₁ := B) (s₂ := tupleDegSet A r))
        have := card_le_card (inter_subset_right (s₁ := B₀) (s₂ := tupleDegSet A r)); omega
      have hBj : ∀ j : Fin (r - 1),
          #(B ∩ tupleDegSet A (j + 1)) = #(B₀ ∩ tupleDegSet A (j + 1)) := fun j ↦ by
          have := card_le_card (inter_subset_right (s₁ := B) (s₂ := tupleDegSet A (j + 1)))
          have := card_le_card (inter_subset_right (s₁ := B₀) (s₂ := tupleDegSet A (j + 1)))
          have := hBd j; have := hB₀_d j; omega
      change #(B ∩ univ.sup A) = #(B₀ ∩ univ.sup A)
      rw [card_inter_sup_eq_split (by omega) A B, card_inter_sup_eq_split (by omega) A B₀, hBr,
        sum_congr rfl fun j _ ↦ hBj j]
    let e := t + k - s₀
    have he_bound : (r - 1) * e ≤ x + m := he_bound_B₀
    let U_rest := (Icc 1 (r - 2)).biUnion (tupleDegSet A)
    have hU_rest_card : #U_rest ≤ 3 * x := card_biUnion_le.trans hsum_small
    have hUA_eq : univ.sup A = tupleDegSet A r ∪ (tupleDegSet A (r - 1) ∪ U_rest) := by
      ext z; simp only [mem_sup, mem_univ, true_and, mem_union, mem_biUnion, mem_Icc,
        tupleDegSet, mem_filter, U_rest]
      refine ⟨fun ⟨j₀, hj₀⟩ ↦ ?_,
        fun h ↦ by rcases h with ⟨hU, _⟩ | ⟨hU, _⟩ | ⟨_, _, hU, _⟩ <;> exact hU⟩
      let c := (univ.filter fun j : Fin r ↦ z ∈ A j).card
      have hc1 : 1 ≤ c := card_pos.mpr ⟨j₀, mem_filter.mpr ⟨mem_univ _, hj₀⟩⟩
      have hcr : c ≤ r := by
        simpa [card_fin] using card_filter_le (univ : Finset (Fin r)) (z ∈ A ·)
      rcases Nat.lt_or_eq_of_le hcr with _ | heq
      · rcases Nat.lt_or_eq_of_le (by omega : c ≤ r - 1) with _ | heq2
        · exact Or.inr (Or.inr ⟨c, ⟨hc1, by omega⟩, ⟨j₀, hj₀⟩, rfl⟩)
        · exact Or.inr (Or.inl ⟨⟨j₀, hj₀⟩, heq2⟩)
      · exact Or.inl ⟨⟨j₀, hj₀⟩, heq⟩
    let Choices := (tupleDegSet A r).powersetCard (#(tupleDegSet A r) - (k - m)) ×ˢ
      ((tupleDegSet A (r - 1)).powersetCard (#(tupleDegSet A (r - 1)) - d j_last) ×ˢ
        U_rest.powerset)
    let toTriple : Finset α → Finset α × Finset α × Finset α :=
      fun B ↦ (B ∩ tupleDegSet A r, B ∩ tupleDegSet A (r - 1), B ∩ U_rest)
    have hcover_P : P ⊆ Choices.biUnion fun T ↦ P.filter fun B ↦ toTriple B = T := fun B hB ↦ by
      obtain ⟨_, hBm, hBd, _⟩ := hP_sub B hB
      have hT1 : B ∩ tupleDegSet A r ∈
          (tupleDegSet A r).powersetCard (#(tupleDegSet A r) - (k - m)) :=
        mem_powersetCard.mpr ⟨inter_subset_right, by
          have := card_le_card (inter_subset_right (s₁ := B) (s₂ := tupleDegSet A r)); omega⟩
      have hT2 : B ∩ tupleDegSet A (r - 1) ∈
          (tupleDegSet A (r - 1)).powersetCard (#(tupleDegSet A (r - 1)) - d j_last) :=
        mem_powersetCard.mpr ⟨inter_subset_right, by
          have := card_le_card (inter_subset_right (s₁ := B) (s₂ := tupleDegSet A (r - 1)))
          have h2 := hBd j_last; rw [hj_last_val] at h2; omega⟩
      exact mem_biUnion.mpr ⟨toTriple B, mem_product.mpr ⟨hT1, mem_product.mpr ⟨hT2,
        mem_powerset.mpr inter_subset_right⟩⟩, mem_filter.mpr ⟨hB, rfl⟩⟩
    have hfiber_le : ∀ T ∈ Choices, (P.filter fun B ↦ toTriple B = T).card ≤ (k + 1) ^ e := by
      intro T _
      by_cases hne_f : (P.filter fun B ↦ toTriple B = T).Nonempty
      · obtain ⟨B₁, hB₁⟩ := hne_f; obtain ⟨hB₁_p, hT_eq⟩ := mem_filter.mp hB₁
        let S_T := T.1 ∪ (T.2.1 ∪ T.2.2)
        have hST_eq : ∀ B : Finset α, toTriple B = T → S_T = B ∩ univ.sup A := fun B hTB ↦ by
          dsimp [S_T]; rw [← hTB, hUA_eq, inter_union_distrib_left, inter_union_distrib_left]
        have hST_card : #S_T = s₀ := by rw [hST_eq B₁ hT_eq]; exact hs₀_eq B₁ hB₁_p
        have h_inj : Set.InjOn (fun B ↦ B \ S_T)
            ((P.filter fun B ↦ toTriple B = T : Finset (Finset α)) : Set (Finset α)) := by
          intro B₂ hB₂ B₃ hB₃ hdiff; dsimp only at hdiff
          obtain ⟨_, hT₂⟩ := mem_filter.mp (Finset.mem_coe.mp hB₂)
          obtain ⟨_, hT₃⟩ := mem_filter.mp (Finset.mem_coe.mp hB₃)
          have hsub₂ : S_T ⊆ B₂ := (hST_eq B₂ hT₂).symm ▸ inter_subset_left
          have hsub₃ : S_T ⊆ B₃ := (hST_eq B₃ hT₃).symm ▸ inter_subset_left
          calc B₂ = (B₂ \ S_T) ∪ S_T := (sdiff_union_of_subset hsub₂).symm
            _ = (B₃ \ S_T) ∪ S_T := by rw [hdiff]
            _ = B₃ := sdiff_union_of_subset hsub₃
        have himage : (P.filter fun B ↦ toTriple B = T).image (· \ S_T) ⊆ 𝒲.linkAt S_T := by
          intro Q hQ; obtain ⟨B₂, hB₂, rfl⟩ := mem_image.mp hQ
          obtain ⟨hB₂_p, hT₂⟩ := mem_filter.mp hB₂
          have hsub₂ : S_T ⊆ B₂ := (hST_eq B₂ hT₂).symm ▸ inter_subset_left
          exact mem_linkAt.mpr ⟨disjoint_sdiff_self_left,
            by simpa [sdiff_union_of_subset hsub₂] using (hP_sub B₂ hB₂_p).1⟩
        calc (P.filter fun B ↦ toTriple B = T).card
            = ((P.filter fun B ↦ toTriple B = T).image (· \ S_T)).card :=
              (card_image_of_injOn h_inj).symm
          _ ≤ #(𝒲.linkAt S_T) := card_le_card himage
          _ ≤ (k + 1) ^ (t + k - #S_T) := h𝒲_link S_T
          _ = (k + 1) ^ e := by rw [hST_card]
      · rw [not_nonempty_iff_eq_empty.mp hne_f, card_empty]; exact Nat.zero_le _
    have hP_nat : #P ≤ (#(tupleDegSet A r)).choose (k - m) *
        (#(tupleDegSet A (r - 1))).choose (d j_last) * 2 ^ #U_rest * (k + 1) ^ e :=
      calc #P ≤ ∑ T ∈ Choices, (P.filter fun B ↦ toTriple B = T).card :=
            (card_le_card hcover_P).trans card_biUnion_le
        _ ≤ ∑ _T ∈ Choices, (k + 1) ^ e := sum_le_sum hfiber_le
        _ = #Choices * (k + 1) ^ e := by rw [sum_const, smul_eq_mul]
        _ = ((#(tupleDegSet A r)).choose (#(tupleDegSet A r) - (k - m)) *
              ((#(tupleDegSet A (r - 1))).choose (#(tupleDegSet A (r - 1)) - d j_last) *
                2 ^ #U_rest)) * (k + 1) ^ e := by
            simp [Choices, card_product, card_powersetCard, card_powerset]
        _ = (#(tupleDegSet A r)).choose (k - m) *
              (#(tupleDegSet A (r - 1))).choose (d j_last) * 2 ^ #U_rest * (k + 1) ^ e := by
            rw [Nat.choose_symm hkm_le_ar, Nat.choose_symm hd_last_le_ar1]; ring
    have hP_real : (#P : ℝ) ≤ ((#(tupleDegSet A r)).choose (k - m) : ℝ) *
        ((#(tupleDegSet A (r - 1))).choose (d j_last) : ℝ) * (2 : ℝ) ^ #U_rest *
        ((k + 1 : ℕ) : ℝ) ^ e := by exact_mod_cast hP_nat
    have h_ch1 : ((#(tupleDegSet A r)).choose (k - m) : ℝ) ≤
        3 * ((k : ℝ) / (t : ℝ)) ^ m * (t.choose k : ℝ) := by
      have hle2 := choose_le_inv_div_sub_one_pow_mul_choose (a := k) (b := k - m) (x := t + k)
        (Nat.sub_le k m) (by omega)
      have hbase : (((t + k : ℕ) : ℝ) / (k : ℝ) - 1)⁻¹ = (k : ℝ) / (t : ℝ) := by
        have : (k : ℝ) ≠ 0 := by positivity
        have : (t : ℝ) ≠ 0 := by positivity
        push_cast; rw [show ((t : ℝ) + k) / k - 1 = (t : ℝ) / k by field_simp; ring, inv_div]
      rw [hbase, Nat.sub_sub_self hmk] at hle2
      have hle3 := choose_add_le_exp_mul (a := t) (b := k) hk_lt_t.le
      have hexp_le1 : (k : ℝ) ^ 2 / ((t : ℝ) - k + 1) ≤ 1 := by
        have : (2 * k : ℝ) ≤ (t : ℝ) := by exact_mod_cast h2k_le_t
        rw [div_le_one (by linarith)]; linarith
      have hexp_le3 : Real.exp ((k : ℝ) ^ 2 / ((t : ℝ) - k + 1)) ≤ 3 :=
        (Real.exp_le_exp.mpr hexp_le1).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
      calc ((#(tupleDegSet A r)).choose (k - m) : ℝ)
          ≤ ((t + k).choose (k - m) : ℝ) := by exact_mod_cast Nat.choose_le_choose _ har_le
        _ ≤ ((k : ℝ) / (t : ℝ)) ^ m * ((t + k).choose k : ℝ) := hle2
        _ ≤ ((k : ℝ) / (t : ℝ)) ^ m * (3 * (t.choose k : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (hle3.trans (mul_le_mul_of_nonneg_right hexp_le3 (by positivity))) (by positivity)
        _ = 3 * ((k : ℝ) / (t : ℝ)) ^ m * (t.choose k : ℝ) := by ring
    have h_ch2 : ((#(tupleDegSet A (r - 1))).choose (d j_last) : ℝ) ≤
        ((r : ℝ) * (k : ℝ)) ^ (d j_last) := by
      exact_mod_cast (Nat.choose_le_choose (d j_last) har1_le).trans (Nat.choose_le_pow _ _)
    have h_pow2 : (2 : ℝ) ^ #U_rest ≤ ((2 : ℝ) ^ (3 * (r - 1))) ^ m := by
      have h1 : #U_rest ≤ 3 * (r - 1) * m := hU_rest_card.trans (by
        rw [show 3 * (r - 1) * m = 3 * ((r - 1) * m) by ring]; exact Nat.mul_le_mul_left 3 hx_le)
      calc (2 : ℝ) ^ #U_rest ≤ (2 : ℝ) ^ (3 * (r - 1) * m) := pow_le_pow_right₀ (by norm_num) h1
        _ = ((2 : ℝ) ^ (3 * (r - 1))) ^ m := by rw [pow_mul]
    have hd_le_2m : d j_last ≤ 2 * m := Nat.le_of_mul_le_mul_left (hd_last_le.trans
      (Nat.mul_le_mul_right m (by omega : r ≤ (r - 1) * 2) |>.trans_eq (by ring)))
      (by omega : 0 < r - 1)
    have he_le_2m : e ≤ 2 * m := by
      have h1 : (r - 1) * e ≤ (r - 1) * m + m := he_bound.trans (Nat.add_le_add_right hx_le m)
      have h2 : (r - 1) * m + m ≤ (r - 1) * (2 * m) := by
        have := Nat.le_mul_of_pos_left m (by omega : 0 < r - 1)
        calc (r - 1) * m + m ≤ (r - 1) * m + (r - 1) * m := Nat.add_le_add_left this _
          _ = (r - 1) * (2 * m) := by ring
      exact Nat.le_of_mul_le_mul_left (h1.trans h2) (by omega : 0 < r - 1)
    have h_k1 : ((k + 1 : ℕ) : ℝ) ^ e ≤ (4 : ℝ) ^ m * (k : ℝ) ^ e := by
      have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by push_cast; linarith
      calc ((k + 1 : ℕ) : ℝ) ^ e ≤ (2 * (k : ℝ)) ^ e := pow_le_pow_left₀ (by positivity) hk1_le e
        _ = (2 : ℝ) ^ e * (k : ℝ) ^ e := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ (2 * m) * (k : ℝ) ^ e :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) he_le_2m) (by positivity)
        _ = (4 : ℝ) ^ m * (k : ℝ) ^ e := by rw [pow_mul]; norm_num
    have hr_pow : (r : ℝ) ^ d j_last ≤ ((r : ℝ) ^ 2) ^ m := by
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
      calc (r : ℝ) ^ d j_last ≤ (r : ℝ) ^ (2 * m) := pow_le_pow_right₀ hr1 hd_le_2m
        _ = ((r : ℝ) ^ 2) ^ m := by rw [pow_mul]
    have hr100_real : (100 : ℝ) ≤ r := by exact_mod_cast hr100
    have hr1_real : (0 : ℝ) < (r : ℝ) - 1 := by linarith
    have hexp_sum : ((m + d j_last + e : ℕ) : ℝ) ≤
        (m : ℝ) * ((3 * (r : ℝ) - 1) / ((r : ℝ) - 1)) := by
      have hr_sub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      have h_d_real : (d j_last : ℝ) ≤ (r : ℝ) * m / ((r : ℝ) - 1) := by
        rw [le_div_iff₀ hr1_real]
        have h1 : ((r - 1 : ℕ) : ℝ) * (d j_last : ℝ) ≤ (r : ℝ) * m := by exact_mod_cast hd_last_le
        rw [hr_sub] at h1; linarith
      have h_e_real : (e : ℝ) ≤ (r : ℝ) * m / ((r : ℝ) - 1) := by
        rw [le_div_iff₀ hr1_real]
        have h1 : ((r - 1 : ℕ) : ℝ) * (e : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * (m : ℝ) + m := by
          exact_mod_cast he_bound.trans (Nat.add_le_add_right hx_le m)
        rw [hr_sub] at h1; linarith
      push_cast
      have hid : (m : ℝ) + (r : ℝ) * m / ((r : ℝ) - 1) + (r : ℝ) * m / ((r : ℝ) - 1) =
          (m : ℝ) * ((3 * (r : ℝ) - 1) / ((r : ℝ) - 1)) := by field_simp; ring
      linarith
    have hk_pow_le : (k : ℝ) ^ (m + d j_last + e) ≤ ((t : ℝ) ^ β₀) ^ m := by
      have hexp_nn : 0 ≤ (m : ℝ) * ((3 * (r : ℝ) - 1) / ((r : ℝ) - 1)) :=
        mul_nonneg (Nat.cast_nonneg m) (div_nonneg (by linarith) hr1_real.le)
      calc (k : ℝ) ^ (m + d j_last + e)
          = (k : ℝ) ^ (((m + d j_last + e : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
        _ ≤ (k : ℝ) ^ ((m : ℝ) * ((3 * (r : ℝ) - 1) / ((r : ℝ) - 1))) :=
            Real.rpow_le_rpow_of_exponent_le hk_real_ge1 hexp_sum
        _ ≤ ((t : ℝ) ^ α₀) ^ ((m : ℝ) * ((3 * (r : ℝ) - 1) / ((r : ℝ) - 1))) :=
            Real.rpow_le_rpow (by positivity) hk_le hexp_nn
        _ = (t : ℝ) ^ (α₀ * ((m : ℝ) * ((3 * (r : ℝ) - 1) / ((r : ℝ) - 1)))) :=
            (Real.rpow_mul ht_pos.le _ _).symm
        _ = (t : ℝ) ^ (β₀ * (m : ℝ)) := by congr 1; dsimp [β₀]; ring
        _ = ((t : ℝ) ^ β₀) ^ (m : ℝ) := Real.rpow_mul ht_pos.le _ _
        _ = ((t : ℝ) ^ β₀) ^ m := Real.rpow_natCast _ _
    have ht_pow_div : ((t : ℝ) ^ β₀) ^ m / (t : ℝ) ^ m = ((t : ℝ) ^ (-γ)) ^ m := by
      rw [← div_pow]; congr 1; dsimp [γ]
      rw [show -(1 - β₀) = β₀ - 1 by ring, Real.rpow_sub ht_pos, Real.rpow_one]
    calc (#P : ℝ)
        ≤ (3 * ((k : ℝ) / (t : ℝ)) ^ m * (t.choose k : ℝ)) *
            (((r : ℝ) * (k : ℝ)) ^ (d j_last)) * ((2 : ℝ) ^ (3 * (r - 1))) ^ m *
            ((4 : ℝ) ^ m * (k : ℝ) ^ e) := by refine hP_real.trans ?_; gcongr
      _ = 3 * (t.choose k : ℝ) * ((4 * (2 : ℝ) ^ (3 * (r - 1))) ^ m * (r : ℝ) ^ (d j_last)) *
            ((k : ℝ) ^ (m + d j_last + e) / (t : ℝ) ^ m) := by
          rw [div_pow, mul_pow, pow_add, pow_add]; ring
      _ ≤ 3 * (t.choose k : ℝ) * ((4 * (2 : ℝ) ^ (3 * (r - 1))) ^ m * ((r : ℝ) ^ 2) ^ m) *
            (((t : ℝ) ^ β₀) ^ m / (t : ℝ) ^ m) := by gcongr
      _ = 3 * (t.choose k : ℝ) *
            (4 * (r : ℝ) ^ 2 * (2 : ℝ) ^ (3 * (r - 1)) * (t : ℝ) ^ (-γ)) ^ m := by
          rw [ht_pow_div, mul_assoc (3 * (t.choose k : ℝ))]
          congr 1; rw [← mul_pow, ← mul_pow]; congr 1; ring
  · rw [not_nonempty_iff_eq_empty.mp hne_P, card_empty, Nat.cast_zero]; positivity

private lemma good_tuple_contradiction {α : Type*} [DecidableEq α] {ε : ℝ} {r t k : ℕ}
    (hr100 : 100 ≤ r) (ht10 : 10 ≤ t)
    (ht_rk : (r : ℝ) * (t : ℝ) ^ (2 / 7 - ε / 2) ≤ (t : ℝ) / 2)
    (ht_k2 : (t : ℝ) ^ (2 * (2 / 7 - ε / 2)) ≤ (t : ℝ) / 2)
    (ht_q : (4 * (r : ℝ) ^ 2 * (2 : ℝ) ^ (3 * (r - 1)) * (2 : ℝ) ^ r) *
        (t : ℝ) ^ (-(1 - ((3 * (r : ℝ) - 1) / ((r : ℝ) - 1)) * (2 / 7 - ε / 2))) ≤ 1 / 2)
    (ht_all : (6 * (2 * (r : ℝ)) ^ r *
        (4 * (r : ℝ) ^ 2 * (2 : ℝ) ^ (3 * (r - 1)) * (2 : ℝ) ^ r)) *
        (t : ℝ) ^ (-((1 - ((3 * (r : ℝ) - 1) / ((r : ℝ) - 1)) * (2 / 7 - ε / 2)) - 1 / 7)) ≤
        1 / 2)
    (hk1 : 1 ≤ k) (hk_le : (k : ℝ) ≤ (t : ℝ) ^ (2 / 7 - ε / 2))
    {𝒲 : Finset (Finset α)} (h𝒲_int : (𝒲 : Set (Finset α)).IsTIntersecting t)
    (h𝒲_card : ∀ A ∈ 𝒲, #A = t + k)
    (h𝒲_link : ∀ X : Finset α, #(𝒲.linkAt X) ≤ (k + 1) ^ (t + k - #X))
    (h𝒲_lb : (t : ℝ) ^ (-(1 / 7 : ℝ)) * (t.choose k : ℝ) < (#𝒲 : ℝ))
    (hno : ∀ A : Fin r → Finset α, (∀ i, A i ∈ 𝒲) →
      #(univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) A) ≠ t - (r - 2) * k) : False := by
  have hne : (univ : Finset (Fin r)).Nonempty := univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have h𝒲_ne : 𝒲.Nonempty := by
    rw [← card_pos]
    exact_mod_cast (show (0 : ℝ) ≤ (t : ℝ) ^ (-(1 / 7 : ℝ)) * (t.choose k : ℝ) by
      positivity).trans_lt h𝒲_lb
  have hrk_le_t : r * k ≤ t := by
    have h1 := (mul_le_mul_of_nonneg_left hk_le (by positivity)).trans ht_rk
    exact_mod_cast (show ((r * k : ℕ) : ℝ) ≤ t by push_cast; linarith)
  have hr2k_le_t : (r - 2) * k ≤ t :=
    (Nat.mul_le_mul_right k (by omega : r - 2 ≤ r)).trans hrk_le_t
  have h2k_le_t : 2 * k ≤ t := (Nat.mul_le_mul_right k (by omega : 2 ≤ r)).trans hrk_le_t
  have hk_lt_t : k < t := by omega
  have hk_sq_le : (k : ℝ) ^ 2 ≤ (t : ℝ) / 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hk_le 2
    have h2 : ((t : ℝ) ^ (2 / 7 - ε / 2)) ^ 2 = (t : ℝ) ^ (2 * (2 / 7 - ε / 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; congr 1; ring
    linarith
  let Tuples := Fintype.piFinset fun _ : Fin r ↦ 𝒲
  have hT_ne : Tuples.Nonempty := by
    obtain ⟨A₀, hA₀⟩ := h𝒲_ne; exact ⟨fun _ ↦ A₀, Fintype.mem_piFinset.mpr fun _ ↦ hA₀⟩
  obtain ⟨A, hA_T, hA_min⟩ := exists_min_image Tuples (fun B ↦ #(univ.inf' hne B)) hT_ne
  have hA_mem : ∀ i, A i ∈ 𝒲 := fun i ↦ Fintype.mem_piFinset.mp hA_T i
  have hA_card : ∀ i, #(A i) = t + k := fun i ↦ h𝒲_card (A i) (hA_mem i)
  have hA_int : ∀ i j, t ≤ #(A i ∩ A j) := fun i j ↦ h𝒲_int (hA_mem i) (hA_mem j)
  have hinf_ge := le_card_inf_of_card_eq_add (by omega : 1 ≤ r) hA_card hA_int
  have hinf_gt : t - (r - 2) * k < #(univ.inf' hne A) :=
    lt_of_le_of_ne hinf_ge (Ne.symm (hno A hA_mem))
  let x : ℕ := #(univ.inf' hne A) - (t - (r - 2) * k)
  have hx1 : 1 ≤ x := by omega
  have hSr_eq : tupleDegSet A r = univ.inf' hne A := tupleDegSet_r_eq_inf' (by omega) A
  have har_eq : #(tupleDegSet A r) = t - (r - 2) * k + x := by rw [hSr_eq]; omega
  have har_le : #(tupleDegSet A r) ≤ t + k :=
    hSr_eq ▸ (card_le_card (inf'_le A (mem_univ ⟨0, by omega⟩))).trans_eq (hA_card _)
  obtain ⟨har1_mul_le, har1_le, hsum_small, hsum_a1⟩ :=
    tuple_small_a_le (by omega) hr2k_le_t hA_card hA_int har_eq
  have hB_props := B_layer_bounds (by omega : 4 ≤ r) hr2k_le_t hx1 h𝒲_int h𝒲_card hA_mem
    (fun B_tup hB_tup ↦ hA_min B_tup (Fintype.mem_piFinset.mpr hB_tup)) har_eq har1_mul_le hsum_a1
  let D : ℕ → Finset (Fin (r - 1) → ℕ) :=
    fun m ↦ Fintype.piFinset fun _ ↦ range (r * m + 1)
  let piece : ℕ → (Fin (r - 1) → ℕ) → Finset (Finset α) := fun m d ↦
    𝒲.filter fun B ↦ #(tupleDegSet A r) - #(B ∩ tupleDegSet A r) = k - m ∧
      ∀ j : Fin (r - 1), #(tupleDegSet A (j + 1)) - #(B ∩ tupleDegSet A (j + 1)) = d j
  have hW_cover : 𝒲 ⊆ (Icc 1 k).biUnion fun m ↦ (D m).biUnion fun d ↦ piece m d := fun B hB ↦ by
    obtain ⟨hm1, hm_le, har_br, _, _, hai_diff, _⟩ := hB_props B hB
    exact mem_biUnion.mpr ⟨k - (#(tupleDegSet A r) - #(B ∩ tupleDegSet A r)),
      mem_Icc.mpr ⟨hm1, hm_le⟩, mem_biUnion.mpr
      ⟨fun j ↦ #(tupleDegSet A (j + 1)) - #(B ∩ tupleDegSet A (j + 1)),
        Fintype.mem_piFinset.mpr fun j ↦ mem_range.mpr
          (Nat.lt_succ_of_le (hai_diff (j + 1) (mem_Icc.mpr ⟨by omega, by omega⟩))),
        mem_filter.mpr ⟨hB, har_br, fun _ ↦ rfl⟩⟩⟩
  let γ : ℝ := 1 - ((3 * (r : ℝ) - 1) / ((r : ℝ) - 1)) * (2 / 7 - ε / 2)
  let C₀ : ℝ := 4 * (r : ℝ) ^ 2 * (2 : ℝ) ^ (3 * (r - 1)) * (2 : ℝ) ^ r
  let q : ℝ := C₀ * (t : ℝ) ^ (-γ)
  have hpiece_bound : ∀ m ∈ Icc 1 k, ∀ d ∈ D m, (#(piece m d) : ℝ) ≤ 3 * (t.choose k : ℝ) *
      (4 * (r : ℝ) ^ 2 * (2 : ℝ) ^ (3 * (r - 1)) * (t : ℝ) ^ (-γ)) ^ m := fun m hm d _ ↦
    piece_card_bound hr100 (by omega) hk1 (mem_Icc.mp hm).1 (mem_Icc.mp hm).2 hk_lt_t h2k_le_t
      hk_sq_le hk_le h𝒲_link har_le har1_le hsum_small d (piece m d) fun B hB ↦ by
      obtain ⟨hBW, hBm, hBd⟩ := mem_filter.mp hB
      obtain ⟨_, _, _, hx_le_B, har1_diff_B, _, he_bound_B⟩ := hB_props B hBW
      have hm_eq : k - (#(tupleDegSet A r) - #(B ∩ tupleDegSet A r)) = m := by
        have := (mem_Icc.mp hm).1; have := (mem_Icc.mp hm).2; omega
      exact ⟨hBW, hBm, hBd, hm_eq ▸ hx_le_B, hm_eq ▸ har1_diff_B, hm_eq ▸ he_bound_B⟩
  have hD_card : ∀ m : ℕ, (#(D m) : ℝ) ≤ (2 * (r : ℝ)) ^ r * ((2 : ℝ) ^ r) ^ m := fun m ↦ by
    rw [show #(D m) = (r * m + 1) ^ (r - 1) by simp [D, Fintype.card_piFinset, prod_const]]
    by_cases hm0 : m = 0
    · subst hm0; simp only [mul_zero, zero_add, one_pow, Nat.cast_one, pow_zero, mul_one]
      have : (100 : ℝ) ≤ r := by exact_mod_cast hr100
      exact one_le_pow₀ (by linarith)
    · have hm1 : 1 ≤ m := by omega
      have hm_pow : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
      have hbase : ((r * m + 1 : ℕ) : ℝ) ≤ 2 * (r : ℝ) * (m : ℝ) := by
        push_cast
        have : (1 : ℝ) ≤ (r : ℝ) * (m : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) hm1
        linarith
      calc (((r * m + 1) ^ (r - 1) : ℕ) : ℝ) ≤ ((r * m + 1 : ℕ) : ℝ) ^ r := by
            push_cast
            exact pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ r * m by positivity]) (by omega)
        _ ≤ (2 * (r : ℝ) * (m : ℝ)) ^ r := pow_le_pow_left₀ (by positivity) hbase r
        _ = (2 * (r : ℝ)) ^ r * (m : ℝ) ^ r := mul_pow _ _ _
        _ ≤ (2 * (r : ℝ)) ^ r * ((2 : ℝ) ^ m) ^ r :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm_pow r) (by positivity)
        _ = (2 * (r : ℝ)) ^ r * ((2 : ℝ) ^ r) ^ m := by rw [← pow_mul, mul_comm m r, pow_mul]
  have hW_sum_bound : (#𝒲 : ℝ) ≤ 6 * (2 * (r : ℝ)) ^ r * (t.choose k : ℝ) * q := by
    have hreal : (#𝒲 : ℝ) ≤ ∑ m ∈ Icc 1 k, ∑ d ∈ D m, (#(piece m d) : ℝ) := by
      exact_mod_cast (card_le_card hW_cover).trans
        (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_biUnion_le))
    have hgeom := sum_geom_Icc_le (q := q) (by positivity) ht_q k
    calc (#𝒲 : ℝ)
        ≤ ∑ m ∈ Icc 1 k, ∑ _d ∈ D m, (3 * (t.choose k : ℝ) *
            (4 * (r : ℝ) ^ 2 * (2 : ℝ) ^ (3 * (r - 1)) * (t : ℝ) ^ (-γ)) ^ m) :=
          hreal.trans (sum_le_sum fun m hm ↦ sum_le_sum fun d hd ↦ hpiece_bound m hm d hd)
      _ = ∑ m ∈ Icc 1 k, (#(D m) : ℝ) * (3 * (t.choose k : ℝ) *
            (4 * (r : ℝ) ^ 2 * (2 : ℝ) ^ (3 * (r - 1)) * (t : ℝ) ^ (-γ)) ^ m) :=
          sum_congr rfl fun m _ ↦ by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Icc 1 k, ((2 * (r : ℝ)) ^ r * ((2 : ℝ) ^ r) ^ m) * (3 * (t.choose k : ℝ) *
            (4 * (r : ℝ) ^ 2 * (2 : ℝ) ^ (3 * (r - 1)) * (t : ℝ) ^ (-γ)) ^ m) :=
          sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right (hD_card m) (by positivity)
      _ = (3 * (2 * (r : ℝ)) ^ r * (t.choose k : ℝ)) * ∑ m ∈ Icc 1 k, q ^ m := by
          rw [mul_sum]; refine sum_congr rfl fun m _ ↦ ?_
          dsimp [q, C₀]; rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring
      _ ≤ (3 * (2 * (r : ℝ)) ^ r * (t.choose k : ℝ)) * (2 * q) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 6 * (2 * (r : ℝ)) ^ r * (t.choose k : ℝ) * q := by ring
  have hfinal : (#𝒲 : ℝ) ≤ (1 / 2) * ((t : ℝ) ^ (-(1 / 7 : ℝ)) * (t.choose k : ℝ)) := by
    have h_split : (t : ℝ) ^ (-γ) = (t : ℝ) ^ (-(γ - 1 / 7)) * (t : ℝ) ^ (-(1 / 7 : ℝ)) := by
      rw [← Real.rpow_add ht_pos]; congr 1; ring
    calc (#𝒲 : ℝ) ≤ 6 * (2 * (r : ℝ)) ^ r * (t.choose k : ℝ) * (C₀ * (t : ℝ) ^ (-γ)) :=
          hW_sum_bound
      _ = (6 * (2 * (r : ℝ)) ^ r * C₀ * (t : ℝ) ^ (-(γ - 1 / 7))) *
            ((t : ℝ) ^ (-(1 / 7 : ℝ)) * (t.choose k : ℝ)) := by rw [h_split]; ring
      _ ≤ (1 / 2) * ((t : ℝ) ^ (-(1 / 7 : ℝ)) * (t.choose k : ℝ)) :=
          mul_le_mul_of_nonneg_right ht_all (by positivity)
  have hpos_rhs : (0 : ℝ) < (t : ℝ) ^ (-(1 / 7 : ℝ)) * (t.choose k : ℝ) := by
    have : 0 < t.choose k := Nat.choose_pos hk_lt_t.le; positivity
  linarith

/-- `\label{lem:good_A}`: Given `ε ∈ (0, 1 / 2)` and `r ≥ 100` satisfying
`((3r - 1) / (r - 1)) * (2 / 7 - ε / 2) < 6 / 7 - ε`, there exists a threshold `T₀ : ℕ`
(depending only on `ε` and `r`) such that for every ground type `α`, every `t ≥ T₀`,
`k ≤ t ^ (2 / 7 - ε / 2)`, and every `t`-intersecting `(t + k)`-uniform family `𝒲` on `α`
satisfying `#(𝒲.linkAt X) ≤ (k + 1) ^ (t + k - #X)` and `#𝒲 > t ^ (-1 / 7) * t.choose k`,
there exists a tuple `A : Fin r → Finset α` in `𝒲` with `#(⋂ i, A i) = t - (r - 2) * k`. -/
theorem exists_good_tuple {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) {r : ℕ} (hr100 : 100 ≤ r)
    (hr_lt : ((3 * (r : ℝ) - 1) / ((r : ℝ) - 1)) * (2 / 7 - ε / 2) < 6 / 7 - ε) :
    ∃ T₀ : ℕ, ∀ {α : Type*} [DecidableEq α] {t k : ℕ} {𝒲 : Finset (Finset α)},
      T₀ ≤ t → (k : ℝ) ≤ (t : ℝ) ^ (2 / 7 - ε / 2) →
      (𝒲 : Set (Finset α)).IsTIntersecting t → (∀ A ∈ 𝒲, #A = t + k) →
      (∀ X : Finset α, #(𝒲.linkAt X) ≤ (k + 1) ^ (t + k - #X)) →
      (t : ℝ) ^ (-(1 / 7 : ℝ)) * (t.choose k : ℝ) < (#𝒲 : ℝ) →
      ∃ A : Fin r → Finset α, (∀ i, A i ∈ 𝒲) ∧
        #(univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) A) = t - (r - 2) * k := by
  let α₀ : ℝ := 2 / 7 - ε / 2
  let β₀ : ℝ := ((3 * (r : ℝ) - 1) / ((r : ℝ) - 1)) * α₀
  let γ : ℝ := 1 - β₀
  let C₀ : ℝ := 4 * (r : ℝ) ^ 2 * (2 : ℝ) ^ (3 * (r - 1)) * (2 : ℝ) ^ r
  let C_all : ℝ := 6 * (2 * (r : ℝ)) ^ r * C₀
  have hα₀_lt : α₀ < 2 / 7 := by dsimp [α₀]; linarith
  have h2α₀_lt : 2 * α₀ < 4 / 7 := by dsimp [α₀]; linarith
  have hγ_gt : 1 / 7 + ε < γ := by dsimp [γ, β₀, α₀]; linarith
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hC₀_pos : 0 < C₀ := by positivity
  have hC_all_pos : 0 < C_all := by positivity
  obtain ⟨T₁, hT₁⟩ := eventually_rpow_neg_le (η := 1 - α₀) (c₀ := 1 / (2 * r)) (by linarith)
    (by positivity)
  obtain ⟨T₂, hT₂⟩ := eventually_rpow_neg_le (η := 1 - 2 * α₀) (c₀ := 1 / 2) (by linarith)
    (by norm_num)
  obtain ⟨T₃, hT₃⟩ := eventually_rpow_neg_le (η := γ) (c₀ := 1 / (2 * C₀)) (by linarith)
    (by positivity)
  obtain ⟨T₄, hT₄⟩ := eventually_rpow_neg_le (η := γ - 1 / 7) (c₀ := 1 / (2 * C_all))
    (by linarith) (by positivity)
  refine ⟨max 10 (max T₁ (max T₂ (max T₃ T₄))),
    fun {α} _ {t k 𝒲} ht hk_le h𝒲_int h𝒲_card h𝒲_link h𝒲_lb ↦ ?_⟩
  have ht10 : 10 ≤ t := (le_max_left _ _).trans ht
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  by_cases hk0 : k = 0
  · subst hk0
    have h𝒲_ne : 𝒲.Nonempty := by
      rw [← card_pos]
      exact_mod_cast (show (0 : ℝ) ≤ (t : ℝ) ^ (-(1 / 7 : ℝ)) * (t.choose 0 : ℝ) by
        positivity).trans_lt h𝒲_lb
    obtain ⟨A₀, hA₀⟩ := h𝒲_ne
    refine ⟨fun _ ↦ A₀, fun _ ↦ hA₀, ?_⟩
    have hinf : univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun _ : Fin r ↦ A₀) = A₀ := by
      ext z; simp
    rw [hinf, h𝒲_card A₀ hA₀, Nat.add_zero, mul_zero, Nat.sub_zero]
  · have hk1 : 1 ≤ k := by omega
    by_contra hno; push Not at hno
    have ht1 : (r : ℝ) * (t : ℝ) ^ α₀ ≤ (t : ℝ) / 2 := by
      have h1 := hT₁ t ((le_max_left _ _).trans ((le_max_right _ _).trans ht))
      have h2 : (t : ℝ) ^ α₀ = (t : ℝ) ^ (-(1 - α₀)) * (t : ℝ) := by
        nth_rw 1 [show α₀ = -(1 - α₀) + 1 by ring]; rw [Real.rpow_add ht_pos, Real.rpow_one]
      have h3 : (r : ℝ) * (t : ℝ) ^ (-(1 - α₀)) ≤ (r : ℝ) * (1 / (2 * (r : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 hr_pos.le
      have h4 : (r : ℝ) * (1 / (2 * (r : ℝ))) = 1 / 2 := by field_simp
      rw [h2]; nlinarith
    have ht2 : (t : ℝ) ^ (2 * α₀) ≤ (t : ℝ) / 2 := by
      have h1 := hT₂ t ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ht)))
      have h2 : (t : ℝ) ^ (2 * α₀) = (t : ℝ) ^ (-(1 - 2 * α₀)) * (t : ℝ) := by
        nth_rw 1 [show 2 * α₀ = -(1 - 2 * α₀) + 1 by ring]
        rw [Real.rpow_add ht_pos, Real.rpow_one]
      rw [h2]; nlinarith
    have ht3 : C₀ * (t : ℝ) ^ (-γ) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (hT₃ t ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ht))))) hC₀_pos.le).trans_eq
        (by field_simp)
    have ht4 : C_all * (t : ℝ) ^ (-(γ - 1 / 7)) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (hT₄ t ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ht))))) hC_all_pos.le).trans_eq
        (by field_simp)
    exact good_tuple_contradiction hr100 ht10 ht1 ht2 ht3 ht4 hk1 hk_le h𝒲_int
      h𝒲_card h𝒲_link h𝒲_lb hno

end ExistsGoodTuple

/-! ### 3. Exact Integer and Analytic Derangement Stability Bounds -/

section DerangementStability

private def equivPermComplFin (n : ℕ) (D : Finset (Fin n)) :
    {σ : Equiv.Perm (Fin n) // ∀ i ∈ D, σ i = i} ≃ Equiv.Perm {i : Fin n // i ∉ D} where
  toFun τ :=
    have hFix : ∀ i ∈ D, τ.1 i = i := τ.2
    have hFixI : ∀ i ∈ D, τ.1⁻¹ i = i := fun i hi ↦ τ.1.inv_eq_iff_eq.mpr (hFix i hi).symm
    ⟨fun x ↦ ⟨τ.1 x.1, fun hM ↦ x.2 (τ.1.injective (hFix (τ.1 x.1) hM) ▸ hM)⟩,
     fun x ↦ ⟨τ.1⁻¹ x.1, fun hM ↦ x.2 (τ.1⁻¹.injective (hFixI (τ.1⁻¹ x.1) hM) ▸ hM)⟩,
     fun x ↦ Subtype.ext (τ.1.symm_apply_apply x.1),
     fun x ↦ Subtype.ext (τ.1.apply_symm_apply x.1)⟩
  invFun ρ :=
    ⟨⟨fun i ↦ if hi : i ∈ D then i else (ρ ⟨i, hi⟩).1,
      fun i ↦ if hi : i ∈ D then i else (ρ.symm ⟨i, hi⟩).1,
      fun i ↦ by by_cases hi : i ∈ D <;> simp [hi, (ρ _).2],
      fun i ↦ by by_cases hi : i ∈ D <;> simp [hi, (ρ.symm _).2]⟩, fun i hi ↦ by simp [hi]⟩
  left_inv τ := Subtype.ext (Equiv.ext fun i ↦ by
    dsimp; split_ifs with hi
    · exact (τ.2 i hi).symm
    · rfl)
  right_inv ρ := Equiv.ext fun ⟨i, hi⟩ ↦ Subtype.ext (by dsimp; split_ifs; rfl)

private lemma card_perm_fix_fin {n : ℕ} (D : Finset (Fin n)) :
    (univ.filter fun π : Equiv.Perm (Fin n) ↦ ∀ i ∈ D, π i = i).card =
      (n - D.card).factorial := by
  rw [← Fintype.card_subtype, Fintype.card_congr (equivPermComplFin n D), Fintype.card_perm,
    Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]

private lemma card_filter_lt_fin (n m : ℕ) (hm : m ≤ n) :
    (univ.filter fun i : Fin n ↦ (i : ℕ) < m).card = m := by
  have hImg : (univ.filter fun i : Fin n ↦ (i : ℕ) < m).image Fin.val = range m := by
    ext a; simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
    exact ⟨fun ⟨i, hi, hEq⟩ ↦ hEq ▸ hi, fun ha ↦ ⟨⟨a, lt_of_lt_of_le ha hm⟩, ha, rfl⟩⟩
  rw [← card_image_of_injOn (fun _ _ _ _ h ↦ Fin.ext h : Set.InjOn Fin.val _), hImg, card_range]

private lemma exists_perm_compl_extending {n : ℕ} (Y : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    ∃ ρ : Equiv.Perm {i : Fin n // i ∉ Y},
      ∀ x : {i : Fin n // i ∉ Y}, σ x.1 ∉ Y → (ρ x).1 = σ x.1 := by
  classical
  let Yc := {i : Fin n // i ∉ Y}
  let Adom : Finset Yc := univ.filter fun x : Yc ↦ σ x.1 ∉ Y
  let Bimg : Finset Yc := univ.filter fun y : Yc ↦ σ.symm y.1 ∉ Y
  let iFun : Yc → Yc := fun x ↦ if hx : σ x.1 ∉ Y then ⟨σ x.1, hx⟩ else x
  let jFun : Yc → Yc := fun y ↦ if hy : σ.symm y.1 ∉ Y then ⟨σ.symm y.1, hy⟩ else y
  have hi_eq : ∀ (x : Yc) (hx : σ x.1 ∉ Y), iFun x = ⟨σ x.1, hx⟩ :=
    fun x hx ↦ by dsimp [iFun]; split_ifs; rfl
  have hj_eq : ∀ (y : Yc) (hy : σ.symm y.1 ∉ Y), jFun y = ⟨σ.symm y.1, hy⟩ :=
    fun y hy ↦ by dsimp [jFun]; split_ifs; rfl
  have hcard_eq : Adom.card = Bimg.card := by
    refine card_nbij' iFun jFun ?_ ?_ ?_ ?_
    · intro x hx; rw [hi_eq x (mem_filter.mp (Finset.mem_coe.mp hx)).2]; simp [Bimg, x.2]
    · intro y hy; rw [hj_eq y (mem_filter.mp (Finset.mem_coe.mp hy)).2]; simp [Adom, y.2]
    · intro x hx; have hσ := (mem_filter.mp (Finset.mem_coe.mp hx)).2
      rw [hi_eq x hσ, hj_eq ⟨σ x.1, hσ⟩ (by simpa using x.2)]; ext; simp
    · intro y hy; have hσi := (mem_filter.mp (Finset.mem_coe.mp hy)).2
      rw [hj_eq y hσi, hi_eq ⟨σ.symm y.1, hσi⟩ (by simpa using y.2)]; ext; simp
  have hcompl_eq : Fintype.card {x : Yc // x ∉ Adom} = Fintype.card {y : Yc // y ∉ Bimg} := by
    rw [Fintype.card_subtype_compl (· ∈ Adom), Fintype.card_subtype_compl (· ∈ Bimg),
      Fintype.card_coe, Fintype.card_coe, hcard_eq]
  let e : {x : Yc // x ∉ Adom} ≃ {y : Yc // y ∉ Bimg} := Fintype.equivOfCardEq hcompl_eq
  let f : Yc → Yc := fun x ↦ if hx : σ x.1 ∉ Y then ⟨σ x.1, hx⟩ else
    (e ⟨x, fun h ↦ hx (mem_filter.mp h).2⟩).1
  let g : Yc → Yc := fun y ↦ if hy : σ.symm y.1 ∉ Y then ⟨σ.symm y.1, hy⟩ else
    (e.symm ⟨y, fun h ↦ hy (mem_filter.mp h).2⟩).1
  have hf_pos : ∀ (x : Yc) (hx : σ x.1 ∉ Y), f x = ⟨σ x.1, hx⟩ :=
    fun x hx ↦ by dsimp [f]; split_ifs; rfl
  have hf_neg : ∀ (x : Yc) (hx : ¬ σ x.1 ∉ Y),
      f x = (e ⟨x, fun h ↦ hx (mem_filter.mp h).2⟩).1 :=
    fun x hx ↦ by dsimp [f]; split_ifs <;> first | rfl | contradiction
  have hg_pos : ∀ (y : Yc) (hy : σ.symm y.1 ∉ Y), g y = ⟨σ.symm y.1, hy⟩ :=
    fun y hy ↦ by dsimp [g]; split_ifs; rfl
  have hg_neg : ∀ (y : Yc) (hy : ¬ σ.symm y.1 ∉ Y),
      g y = (e.symm ⟨y, fun h ↦ hy (mem_filter.mp h).2⟩).1 :=
    fun y hy ↦ by dsimp [g]; split_ifs <;> first | rfl | contradiction
  refine ⟨⟨f, g, fun x ↦ ?_, fun y ↦ ?_⟩, fun x hx ↦ ?_⟩
  · by_cases hx : σ x.1 ∉ Y
    · rw [hf_pos x hx, hg_pos _ (by simpa using x.2)]; ext; simp
    · rw [hf_neg x hx]
      have hy : ¬ σ.symm (e ⟨x, fun h ↦ hx (mem_filter.mp h).2⟩).1.1 ∉ Y := by
        simpa [Bimg] using (e ⟨x, fun h ↦ hx (mem_filter.mp h).2⟩).2
      rw [hg_neg _ hy]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x, fun h ↦ hx (mem_filter.mp h).2⟩)
  · by_cases hy : σ.symm y.1 ∉ Y
    · rw [hg_pos y hy, hf_pos _ (by simpa using y.2)]; ext; simp
    · rw [hg_neg y hy]
      have hx : ¬ σ (e.symm ⟨y, fun h ↦ hy (mem_filter.mp h).2⟩).1.1 ∉ Y := by
        simpa [Adom] using (e.symm ⟨y, fun h ↦ hy (mem_filter.mp h).2⟩).2
      rw [hf_neg _ hx]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y, fun h ↦ hy (mem_filter.mp h).2⟩)
  · change (f x).1 = σ x.1; rw [hf_pos x hx]

/-- Exact integer derangement / Hilton–Milner stability bound from Section 6: if `1 ≤ t`, `k ≤ t`,
`t + 2 * k ≤ n`, `t + k < n`, `ℱ` is `t`-intersecting, and `¬ ℱ ⊆ Equiv.Perm.akPermFamily n t k`,
then `#(ℱ ∩ akPermFamily n t k) + t.choose k * numDerangements (n - t - k) ≤`
`(akPermFamily n t k).card + t.choose k * (k * (n - t - k - 1)!)`. -/
theorem card_inter_akPermFamily_add_le {n t k : ℕ} (ht : 1 ≤ t) (hkt : k ≤ t)
    (htkn : t + 2 * k ≤ n) (htk_lt : t + k < n)
    {ℱ : Finset (Equiv.Perm (Fin n))} (hℱ : Equiv.Perm.IsPermTIntersecting t ℱ)
    (hnot : ¬ ℱ ⊆ Equiv.Perm.akPermFamily n t k) :
    #(ℱ ∩ Equiv.Perm.akPermFamily n t k) + t.choose k * numDerangements (n - t - k) ≤
      (Equiv.Perm.akPermFamily n t k).card +
        t.choose k * (k * (n - t - k - 1).factorial) := by
  classical
  obtain ⟨σ, hσℱ, hσnot⟩ := not_subset.mp hnot
  let I : Finset (Fin n) := univ.filter fun i : Fin n ↦ (i : ℕ) < t + 2 * k
  have hI_card : #I = t + 2 * k := card_filter_lt_fin n (t + 2 * k) htkn
  let X : Finset (Fin n) := I.filter fun i ↦ σ i = i
  have hX_sub : X ⊆ I := filter_subset _ _
  have hX_lt : #X < t + k := by
    by_contra hge; apply hσnot; rw [Equiv.Perm.mem_akPermFamily_iff]
    have heq : (univ.filter fun i : Fin n ↦ (i : ℕ) < t + 2 * k ∧ σ i = i) = X := by
      ext i; simp [X, I, mem_filter]
    rw [heq]; omega
  let 𝒴 : Finset (Finset (Fin n)) := (I.powersetCard (t + k)).filter fun Y ↦ #(X ∩ Y) ≤ t - 1
  have h𝒴_ge : t.choose k ≤ #𝒴 := by
    by_cases hX_le : #X ≤ t - 1
    · have h𝒴_eq : 𝒴 = I.powersetCard (t + k) := by
        ext Y; simp only [𝒴, mem_filter, and_iff_left_iff_imp]
        intro _; exact (card_le_card inter_subset_left).trans hX_le
      rw [h𝒴_eq, card_powersetCard, hI_card, ← Nat.choose_symm (by omega : t + k ≤ t + 2 * k),
        show t + 2 * k - (t + k) = k by omega]
      exact Nat.choose_le_choose k (by omega : t ≤ t + 2 * k)
    · have ht_le_X : t ≤ #X := by omega
      have hk_le_X : k ≤ #X := hkt.trans ht_le_X
      let f : Finset (Fin n) → Finset (Fin n) := fun S ↦ S ∪ (I \ X)
      have hX_inter_eq : ∀ S ⊆ X, X ∩ f S = S := fun S hSX ↦ by
        ext z; simp only [f, mem_inter, mem_union, mem_sdiff]
        exact ⟨fun ⟨hzX, hz⟩ ↦ hz.elim id (fun h ↦ absurd hzX h.2),
          fun hzS ↦ ⟨hSX hzS, Or.inl hzS⟩⟩
      have himage : (X.powersetCard (#X - k)).image f ⊆ 𝒴 := fun Y hY ↦ by
        obtain ⟨S, hS, rfl⟩ := mem_image.mp hY
        obtain ⟨hSX, hScard⟩ := mem_powersetCard.mp hS
        have hdisj : Disjoint S (I \ X) :=
          (_root_.disjoint_sdiff_self_right : Disjoint X (I \ X)).mono_left hSX
        have hIX_card : #(I \ X) = t + 2 * k - #X := by rw [card_sdiff_of_subset hX_sub, hI_card]
        have hf_card : #(f S) = t + k := by
          dsimp [f]; rw [card_union_of_disjoint hdisj, hScard, hIX_card]
          have : #X ≤ t + 2 * k := hI_card ▸ card_le_card hX_sub; omega
        refine mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨union_subset (hSX.trans hX_sub) sdiff_subset, hf_card⟩, ?_⟩
        rw [hX_inter_eq S hSX, hScard]; omega
      have hinj : Set.InjOn f ((X.powersetCard (#X - k) : Finset (Finset (Fin n))) :
          Set (Finset (Fin n))) := fun S₁ hS₁ S₂ hS₂ hEq ↦ by
        have hSX₁ := (mem_powersetCard.mp (Finset.mem_coe.mp hS₁)).1
        have hSX₂ := (mem_powersetCard.mp (Finset.mem_coe.mp hS₂)).1
        rw [← hX_inter_eq S₁ hSX₁, hEq, hX_inter_eq S₂ hSX₂]
      calc t.choose k ≤ (#X).choose k := Nat.choose_le_choose k ht_le_X
        _ = (#X).choose (#X - k) := (Nat.choose_symm hk_le_X).symm
        _ = (X.powersetCard (#X - k)).card := (card_powersetCard _ _).symm
        _ = ((X.powersetCard (#X - k)).image f).card := (card_image_of_injOn hinj).symm
        _ ≤ #𝒴 := card_le_card himage
  obtain ⟨𝒴₀, h𝒴₀_sub, h𝒴₀_card⟩ := exists_subset_card_eq h𝒴_ge
  let badSet : Finset (Fin n) → Finset (Equiv.Perm (Fin n)) := fun Y ↦
    (Equiv.Perm.akPermFamily n t k \ ℱ).filter fun π ↦ I.filter (fun i ↦ π i = i) = Y
  let avoidSet : Finset (Fin n) → Finset (Equiv.Perm (Fin n)) := fun Y ↦
    (univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦
      (∀ i ∈ Y, π i = i) ∧ ∀ i, i ∉ Y → π i ≠ σ i
  have h_derang_le : ∀ Y ∈ 𝒴, numDerangements (n - t - k) ≤ #(avoidSet Y) := fun Y hY ↦ by
    obtain ⟨_, hYcard⟩ := mem_powersetCard.mp (mem_filter.mp hY).1
    obtain ⟨ρ, hρ⟩ := exists_perm_compl_extending Y σ
    let Yc := {i : Fin n // i ∉ Y}
    have hYc_card : Fintype.card Yc = n - t - k := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hYcard]; omega
    have hder_eq : numDerangements (n - t - k) = Fintype.card (derangements Yc) := by
      rw [← hYc_card, card_derangements_eq_numDerangements]
    let φ : derangements Yc → Equiv.Perm (Fin n) :=
      fun τ ↦ ((equivPermComplFin n Y).symm (ρ * τ.1)).1
    have hφ_inj : Function.Injective φ := fun τ₁ τ₂ hEq ↦
      Subtype.ext (mul_left_cancel
        ((equivPermComplFin n Y).symm.injective (Subtype.ext_iff.mpr hEq)))
    have hφ_mem : ∀ τ : derangements Yc, φ τ ∈ avoidSet Y := fun τ ↦ by
      refine mem_filter.mpr
        ⟨mem_univ _, ((equivPermComplFin n Y).symm (ρ * τ.1)).2, fun i hi hEq ↦ ?_⟩
      have hτ_fix : τ.1 ⟨i, hi⟩ ≠ ⟨i, hi⟩ := fun hfix ↦ by
        have hmem : ⟨i, hi⟩ ∈ Function.fixedPoints τ.1 := Function.mem_fixedPoints_iff.mpr hfix
        rw [mem_derangements_iff_fixedPoints_eq_empty.mp τ.2] at hmem; exact hmem
      have hval : φ τ i = (ρ (τ.1 ⟨i, hi⟩)).1 := by
        change (if hi' : i ∈ Y then i else (ρ (τ.1 ⟨i, hi'⟩)).1) = _; split_ifs; rfl
      rw [hEq] at hval
      by_cases hσY : σ i ∈ Y
      · exact (hval ▸ (ρ (τ.1 ⟨i, hi⟩)).2) hσY
      · exact hτ_fix (ρ.injective (Subtype.ext (hval.symm.trans (hρ ⟨i, hi⟩ hσY).symm)))
    rw [hder_eq, ← card_univ]
    calc (univ : Finset (derangements Yc)).card
        = ((univ : Finset (derangements Yc)).image φ).card :=
          (card_image_of_injective _ hφ_inj).symm
      _ ≤ #(avoidSet Y) := card_le_card (image_subset_iff.mpr fun τ _ ↦ hφ_mem τ)
  have h_avoid_le : ∀ Y ∈ 𝒴, #(avoidSet Y) ≤ #(badSet Y) + k * (n - t - k - 1).factorial :=
    fun Y hY ↦ by
      obtain ⟨hYI_pow, hXY⟩ := mem_filter.mp hY
      obtain ⟨hYI, hYcard⟩ := mem_powersetCard.mp hYI_pow
      let hit := (avoidSet Y).filter fun π ↦ ∃ j ∈ I \ Y, π j = j
      have hsdiff_sub : avoidSet Y \ hit ⊆ badSet Y := fun π hπ ↦ by
        obtain ⟨hπ_av, hπ_nhit⟩ := mem_sdiff.mp hπ
        obtain ⟨_, hfixY, havoid⟩ := mem_filter.mp hπ_av
        have hno_fix : ∀ j ∈ I \ Y, π j ≠ j := fun j hj hjj ↦
          hπ_nhit (mem_filter.mpr ⟨hπ_av, j, hj, hjj⟩)
        have hI_fix : I.filter (fun i ↦ π i = i) = Y := by
          ext i; simp only [mem_filter]
          exact ⟨fun ⟨hI, hp⟩ ↦ by_contra fun hY ↦ hno_fix i (mem_sdiff.mpr ⟨hI, hY⟩) hp,
            fun hiY ↦ ⟨hYI hiY, hfixY i hiY⟩⟩
        have hπ_ak : π ∈ Equiv.Perm.akPermFamily n t k := by
          rw [Equiv.Perm.mem_akPermFamily_iff]
          have heq : (univ.filter fun i : Fin n ↦ (i : ℕ) < t + 2 * k ∧ π i = i) =
              I.filter (fun i ↦ π i = i) := by ext i; simp [I, mem_filter]
          rw [heq, hI_fix, hYcard]
        have hπ_notF : π ∉ ℱ := fun hπℱ ↦ by
          have hinter_ge := Equiv.Perm.isPermTIntersecting_iff.mp hℱ π hπℱ σ hσℱ
          have hsub_XY : (univ.filter fun i : Fin n ↦ π i = σ i) ⊆ X ∩ Y := fun i hi ↦ by
            have hpii : π i = σ i := (mem_filter.mp hi).2
            have hiY : i ∈ Y := by by_contra hiY; exact havoid i hiY hpii
            exact mem_inter.mpr ⟨mem_filter.mpr ⟨hYI hiY, hpii.symm.trans (hfixY i hiY)⟩, hiY⟩
          have hle := (hinter_ge.trans (card_le_card hsub_XY)).trans hXY; omega
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hπ_ak, hπ_notF⟩, hI_fix⟩
      have hhit_le : #hit ≤ k * (n - t - k - 1).factorial := by
        have hhit_sub : hit ⊆ (I \ Y).biUnion fun j ↦
            (univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦ ∀ i ∈ insert j Y, π i = i :=
          fun π hπ ↦ by
            obtain ⟨hπ_av, j, hj, hjj⟩ := mem_filter.mp hπ
            have hfixY := (mem_filter.mp hπ_av).2.1
            refine mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨mem_univ _, fun i hi ↦ ?_⟩⟩
            rcases mem_insert.mp hi with rfl | hiY
            · exact hjj
            · exact hfixY i hiY
        calc #hit ≤ #((I \ Y).biUnion fun j ↦ (univ : Finset (Equiv.Perm (Fin n))).filter
                fun π ↦ ∀ i ∈ insert j Y, π i = i) := card_le_card hhit_sub
          _ ≤ ∑ j ∈ I \ Y, ((univ : Finset (Equiv.Perm (Fin n))).filter fun π ↦
                ∀ i ∈ insert j Y, π i = i).card := card_biUnion_le
          _ = ∑ _j ∈ I \ Y, (n - t - k - 1).factorial := sum_congr rfl fun j hj ↦ by
              rw [card_perm_fix_fin (insert j Y),
                card_insert_of_notMem (mem_sdiff.mp hj).2, hYcard]; congr 1; omega
          _ = k * (n - t - k - 1).factorial := by
              rw [sum_const, card_sdiff_of_subset hYI, hI_card, hYcard, smul_eq_mul]
              congr 1; omega
      have hsplit : #(avoidSet Y) ≤ #(avoidSet Y \ hit) + #hit := by
        have hsub : hit ⊆ avoidSet Y := filter_subset _ _
        rw [card_sdiff_of_subset hsub]; have := card_le_card hsub; omega
      exact hsplit.trans (Nat.add_le_add (card_le_card hsdiff_sub) hhit_le)
  have hbad_disj : (𝒴₀ : Set (Finset (Fin n))).PairwiseDisjoint badSet := fun _ _ _ _ hne ↦
    disjoint_left.mpr fun π hπ₁ hπ₂ ↦ hne ((mem_filter.mp hπ₁).2.symm.trans (mem_filter.mp hπ₂).2)
  have hbad_sum_le : ∑ Y ∈ 𝒴₀, #(badSet Y) ≤ #(Equiv.Perm.akPermFamily n t k \ ℱ) := by
    rw [← card_biUnion hbad_disj]
    exact card_le_card (biUnion_subset.mpr fun Y _ ↦ filter_subset _ _)
  have hsum_ineq : t.choose k * numDerangements (n - t - k) ≤
      #(Equiv.Perm.akPermFamily n t k \ ℱ) + t.choose k * (k * (n - t - k - 1).factorial) :=
    calc t.choose k * numDerangements (n - t - k)
        = ∑ _Y ∈ 𝒴₀, numDerangements (n - t - k) := by rw [sum_const, h𝒴₀_card, smul_eq_mul]
      _ ≤ ∑ Y ∈ 𝒴₀, (#(badSet Y) + k * (n - t - k - 1).factorial) :=
          sum_le_sum fun Y hY ↦ (h_derang_le Y (h𝒴₀_sub hY)).trans (h_avoid_le Y (h𝒴₀_sub hY))
      _ = (∑ Y ∈ 𝒴₀, #(badSet Y)) + t.choose k * (k * (n - t - k - 1).factorial) := by
          rw [sum_add_distrib, sum_const, h𝒴₀_card, smul_eq_mul]
      _ ≤ #(Equiv.Perm.akPermFamily n t k \ ℱ) + t.choose k * (k * (n - t - k - 1).factorial) :=
          Nat.add_le_add_right hbad_sum_le _
  have hpart_ak : #(ℱ ∩ Equiv.Perm.akPermFamily n t k) + #(Equiv.Perm.akPermFamily n t k \ ℱ) =
      (Equiv.Perm.akPermFamily n t k).card := by
    rw [inter_comm]; exact card_inter_add_card_sdiff _ _
  omega

/-- Analytic derangement / Hilton–Milner stability bound: under the hypotheses of
`card_inter_akPermFamily_add_le`, `#(ℱ ∩ akPermFamily n t k)` is bounded above by
`(1 - (exp (-1) - 1 / (n - t - k + 1) - k / (n - t - k)) * (t.choose k / (t + 2k).choose k))`
times `(t + 2k).choose k * (n - t - k)!`. -/
theorem card_inter_akPermFamily_le_of_not_subset {n t k : ℕ} (ht : 1 ≤ t) (hkt : k ≤ t)
    (htkn : t + 2 * k ≤ n) (htk_lt : t + k < n)
    {ℱ : Finset (Equiv.Perm (Fin n))} (hℱ : Equiv.Perm.IsPermTIntersecting t ℱ)
    (hnot : ¬ ℱ ⊆ Equiv.Perm.akPermFamily n t k) :
    ((ℱ ∩ Equiv.Perm.akPermFamily n t k).card : ℝ) ≤
      (1 - (Real.exp (-1) - 1 / ((n - t - k + 1 : ℕ) : ℝ) -
        (k : ℝ) / ((n - t - k : ℕ) : ℝ)) *
          ((t.choose k : ℝ) / ((t + 2 * k).choose k : ℝ))) *
        ((t + 2 * k).choose k : ℝ) * ((n - t - k).factorial : ℝ) := by
  have hReal : ((ℱ ∩ Equiv.Perm.akPermFamily n t k).card : ℝ) +
      (t.choose k : ℝ) * (numDerangements (n - t - k) : ℝ) ≤
      ((Equiv.Perm.akPermFamily n t k).card : ℝ) +
        (t.choose k : ℝ) * ((k : ℝ) * ((n - t - k - 1).factorial : ℝ)) := by
    exact_mod_cast card_inter_akPermFamily_add_le ht hkt htkn htk_lt hℱ hnot
  let m : ℕ := n - t - k
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hm_fac_pos : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hder_lb : (Real.exp (-1) - 1 / ((m + 1 : ℕ) : ℝ)) * (m.factorial : ℝ) ≤
      (numDerangements m : ℝ) := by
    have h1 : (m.factorial : ℝ) / Real.exp 1 - (numDerangements m : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) :=
      lt_of_abs_lt (Nat.abs_factorial_div_exp_sub_numDerangements_lt_one_div_succ m)
    have hexp : (m.factorial : ℝ) / Real.exp 1 = Real.exp (-1) * (m.factorial : ℝ) := by
      rw [Real.exp_neg, inv_eq_one_div]; ring
    have h2 : (1 / ((m + 1 : ℕ) : ℝ)) * 1 ≤ (1 / ((m + 1 : ℕ) : ℝ)) * (m.factorial : ℝ) :=
      mul_le_mul_of_nonneg_left hm_fac_pos (by positivity)
    linarith
  have hfac_eq : ((m - 1).factorial : ℝ) = (m.factorial : ℝ) / (m : ℝ) := by
    have heq : m = (m - 1) + 1 := by omega
    have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast heq.symm
    conv_rhs => rw [heq, Nat.factorial_succ]
    push_cast; rw [hcast]; field_simp
  have hk_fac : (k : ℝ) * ((m - 1).factorial : ℝ) = ((k : ℝ) / (m : ℝ)) * (m.factorial : ℝ) := by
    rw [hfac_eq]; ring
  have hak_le : ((Equiv.Perm.akPermFamily n t k).card : ℝ) ≤
      ((t + 2 * k).choose k : ℝ) * (m.factorial : ℝ) := by
    exact_mod_cast Equiv.Perm.card_akPermFamily_le n t k
  have hch_ne : ((t + 2 * k).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k ≤ t + 2 * k)).ne'
  have hder_scaled :
      (t.choose k : ℝ) * ((Real.exp (-1) - 1 / ((m + 1 : ℕ) : ℝ)) * (m.factorial : ℝ)) ≤
        (t.choose k : ℝ) * (numDerangements m : ℝ) :=
    mul_le_mul_of_nonneg_left hder_lb (by positivity)
  have hfin : ((ℱ ∩ Equiv.Perm.akPermFamily n t k).card : ℝ) ≤
      ((t + 2 * k).choose k : ℝ) * (m.factorial : ℝ) -
        (t.choose k : ℝ) * (Real.exp (-1) - 1 / ((m + 1 : ℕ) : ℝ) - (k : ℝ) / (m : ℝ)) *
          (m.factorial : ℝ) := by
    change ((ℱ ∩ Equiv.Perm.akPermFamily n t k).card : ℝ) +
        (t.choose k : ℝ) * (numDerangements m : ℝ) ≤
        ((Equiv.Perm.akPermFamily n t k).card : ℝ) +
          (t.choose k : ℝ) * ((k : ℝ) * ((m - 1).factorial : ℝ)) at hReal
    rw [hk_fac] at hReal; linarith
  change ((ℱ ∩ Equiv.Perm.akPermFamily n t k).card : ℝ) ≤
    (1 - (Real.exp (-1) - 1 / ((m + 1 : ℕ) : ℝ) - (k : ℝ) / (m : ℝ)) *
      ((t.choose k : ℝ) / ((t + 2 * k).choose k : ℝ))) *
      ((t + 2 * k).choose k : ℝ) * (m.factorial : ℝ)
  refine hfin.trans_eq ?_; field_simp

end DerangementStability

end Papers.arxiv_2605_26051

end
