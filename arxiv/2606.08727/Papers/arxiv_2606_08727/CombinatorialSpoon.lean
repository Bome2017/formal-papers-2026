module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Elbrächter, Philipp Petersen,
   "Compositional Approximation Can Strictly Outperform Superpositional Approximation",
   arXiv:2606.08727, https://arxiv.org/abs/2606.08727. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Positivity

/-!
# Combinatorial Extraction and Almost-Disjoint Set Packing

This module develops the finite combinatorial extraction and set-packing estimates needed to
construct superpolynomially growing almost orthogonal families of iterated hat compositions:

1. **Greedy independent-subset extraction** (`exists_subset_pairwise_not_rel`): given a finite
   set `s`, a degree bound `K`, and a relation `R` such that every `x ∈ s` interacts with at most
   `K` other elements `y ∈ s` via `R x y ∨ R y x`, any target size `n` with `n * (K + 1) ≤ s.card`
   yields a subset `Y ⊆ s` of size `n` whose distinct elements are pairwise `R`-unrelated.
2. **Almost-disjoint uniform set packing** (`exists_packing_subset_Q`): for `α ∈ (0, 1/2)` and
   `β ∈ (0, α)`, all sufficiently large `m` admit a family `Q ⊆ Finset (Fin m)` of
   `⌊m ^ α⌋`-element subsets with pairwise intersection size at most `m ^ β` and cardinality at
   least `m ^ ((1 / 2 - α) * m ^ β)`.
3. **Tuple extraction with pairwise distinct coordinates** (`exists_disjoint_coord_tuple_family`):
   from any nonempty finite set `Q` and `k ≥ 1`, greedy extraction extracts at least `|Q| / (2 * k)`
   tuples in `Q ^ k` that differ in every coordinate.

## Main declarations

- `Papers.arxiv_2606_08727.exists_subset_pairwise_not_rel`: greedy independent-subset extraction
  under bounded undirected degree.
- `Papers.arxiv_2606_08727.exists_packing_subset_Q`: almost-disjoint `⌊m ^ α⌋`-subset packing in
  `Finset (Fin m)` with superpolynomial cardinality `m ^ ((1 / 2 - α) * m ^ β)`.
- `Papers.arxiv_2606_08727.exists_disjoint_coord_tuple_family`: extraction of tuples in
  `Fin k → γ` with coordinates in `Q` that differ in every coordinate.

## Source correspondence

- `arxiv_version.tex`:
  - Section 3 proof of `\label{thm:main}` (greedy extraction footnote) and Section 4
    `\label{lem:WSet}`: `Papers.arxiv_2606_08727.exists_subset_pairwise_not_rel`.
  - `\label{lem:Qset}`: `Papers.arxiv_2606_08727.exists_packing_subset_Q`.
  - `\label{lem:WSet}` combinatorial tuple step:
    `Papers.arxiv_2606_08727.exists_disjoint_coord_tuple_family`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Nat symmDiff

namespace Papers.arxiv_2606_08727

section GreedyExtraction

/-- Greedy extraction of an `n`-element pairwise `R`-unrelated subset `Y ⊆ s` whenever every
element `x ∈ s` has at most `K` neighbors `y ∈ s` (`y ≠ x`) satisfying `R x y ∨ R y x` and
`n * (K + 1) ≤ s.card`. -/
theorem exists_subset_pairwise_not_rel {α : Type*} [DecidableEq α] (s : Finset α)
    (R : α → α → Prop) [DecidableRel R] (K n : ℕ)
    (hdeg : ∀ x ∈ s, (s.filter fun y ↦ y ≠ x ∧ (R x y ∨ R y x)).card ≤ K)
    (hcard : n * (K + 1) ≤ s.card) :
    ∃ Y ⊆ s, Y.card = n ∧ ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ¬ R x y := by
  induction n generalizing s with
  | zero =>
    exact ⟨∅, Finset.empty_subset s, Finset.card_empty, fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩
  | succ n ih =>
    have hs_pos : 0 < s.card := by
      have h1 : 1 ≤ (n + 1) * (K + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos K)
      exact lt_of_lt_of_le h1 hcard
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hs_pos
    let bad : Finset α := insert x (s.filter fun y ↦ y ≠ x ∧ (R x y ∨ R y x))
    have hbad_card : bad.card ≤ K + 1 := by
      have hx_not : x ∉ s.filter fun y ↦ y ≠ x ∧ (R x y ∨ R y x) := by
        simp only [Finset.mem_filter, ne_eq, not_true_eq_false, false_and, and_false,
          not_false_eq_true]
      rw [Finset.card_insert_of_notMem hx_not]
      exact Nat.add_le_add_right (hdeg x hx) 1
    let s' : Finset α := s \ bad
    have hs'_sub : s' ⊆ s := Finset.sdiff_subset
    have hs'_deg : ∀ z ∈ s', (s'.filter fun y ↦ y ≠ z ∧ (R z y ∨ R y z)).card ≤ K := by
      intro z hz
      have hz_s : z ∈ s := hs'_sub hz
      refine (Finset.card_le_card ?_).trans (hdeg z hz_s)
      intro y hy
      simp only [Finset.mem_filter] at hy ⊢
      exact ⟨hs'_sub hy.1, hy.2⟩
    have hs'_card : n * (K + 1) ≤ s'.card := by
      have hs_le : s.card ≤ s'.card + bad.card := Finset.card_le_card_sdiff_add_card
      have hmul : (n + 1) * (K + 1) = n * (K + 1) + (K + 1) := by ring
      omega
    obtain ⟨Y', hY's', hY'card, hY'rel⟩ := ih s' hs'_deg hs'_card
    have hx_not_Y' : x ∉ Y' := by
      intro hxY'
      have hx_s' : x ∈ s' := hY's' hxY'
      simp only [s', Finset.mem_sdiff, bad, Finset.mem_insert, true_or, not_true_eq_false,
        and_false] at hx_s'
    refine ⟨insert x Y', Finset.insert_subset hx (hY's'.trans hs'_sub), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hx_not_Y', hY'card]
    · intro u hu v hv huv
      rw [Finset.mem_insert] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact (huv rfl).elim
      · have hv_s' : v ∈ s' := hY's' hv
        simp only [s', Finset.mem_sdiff, bad, Finset.mem_insert, Finset.mem_filter, not_or,
          not_and] at hv_s'
        exact (hv_s'.2.2 hv_s'.1 huv.symm).1
      · have hu_s' : u ∈ s' := hY's' hu
        simp only [s', Finset.mem_sdiff, bad, Finset.mem_insert, Finset.mem_filter, not_or,
          not_and] at hu_s'
        exact (hu_s'.2.2 hu_s'.1 huv).2
      · exact hY'rel u hu v hv huv

end GreedyExtraction

section TupleExtraction

/-- Extraction of a family of `k`-tuples in `Q ^ k` with pairwise distinct coordinates in all `k`
positions (`lem:WSet` tuple extraction). Given a nonempty finite set `Q : Finset γ` and `k ≥ 1`,
there exists `Astar : Finset (Fin k → γ)` of cardinality `≥ Q.card / (2 * k)` (specifically, with
`Astar.card * (2 * k) ≥ Q.card`) such that every tuple in `Astar` takes values in `Q` and any two
distinct tuples in `Astar` differ at every coordinate `j : Fin k`. -/
theorem exists_disjoint_coord_tuple_family {γ : Type*} (Q : Finset γ)
    (hQ : Q.Nonempty) {k : ℕ} (hk : 1 ≤ k) :
    ∃ Astar : Finset (Fin k → γ),
      (∀ a ∈ Astar, ∀ j, a j ∈ Q) ∧
      (∀ a ∈ Astar, ∀ b ∈ Astar, a ≠ b → ∀ j : Fin k, a j ≠ b j) ∧
      Q.card ≤ Astar.card * (2 * k) := by
  classical
  let U : Finset (Fin k → γ) := Fintype.piFinset fun _ : Fin k ↦ Q
  have hU_mem : ∀ a ∈ U, ∀ j : Fin k, a j ∈ Q := fun _ ha j ↦ (Fintype.mem_piFinset.mp ha) j
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨U, hU_mem, ?_, ?_⟩
    · intro a _ b _ hab j
      have hj0 : j = 0 := Fin.eq_zero j
      subst hj0
      intro h0
      apply hab
      ext i
      rw [Fin.eq_zero i]
      exact h0
    · simp only [U, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        pow_one, mul_one]
      exact Nat.le_mul_of_pos_right Q.card (by omega)
  have hk2 : 2 ≤ k := by omega
  by_cases hQ_small : Q.card ≤ 2 * k
  · obtain ⟨q₀, hq₀⟩ := hQ
    let a₀ : Fin k → γ := fun _ ↦ q₀
    refine ⟨{a₀}, ?_, ?_, ?_⟩
    · intro a ha j
      rw [Finset.mem_singleton.mp ha]
      exact hq₀
    · intro a ha b hb hab
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
      exact (hab rfl).elim
    · simpa only [Finset.card_singleton, one_mul] using hQ_small
  have h2k_le_Q : 2 * k ≤ Q.card := by omega
  have hU_card : U.card = Q.card ^ k := by simp [U]
  let R : (Fin k → γ) → (Fin k → γ) → Prop := fun a b ↦ ∃ j : Fin k, a j = b j
  let K : ℕ := k * Q.card ^ (k - 1)
  have hdeg : ∀ a ∈ U, (U.filter fun b ↦ b ≠ a ∧ (R a b ∨ R b a)).card ≤ K := by
    intro a _
    let fiber : Fin k → Finset (Fin k → γ) := fun j ↦ U.filter fun b ↦ b j = a j
    have hsub : (U.filter fun b ↦ b ≠ a ∧ (R a b ∨ R b a)) ⊆ Finset.univ.biUnion fiber := by
      intro b hb
      simp only [Finset.mem_filter] at hb
      rcases hb.2.2 with ⟨j, hj⟩ | ⟨j, hj⟩
      · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
          Finset.mem_filter.mpr ⟨hb.1, hj.symm⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
          Finset.mem_filter.mpr ⟨hb.1, hj⟩⟩
    have hfib_card : ∀ j : Fin k, (fiber j).card ≤ Q.card ^ (k - 1) := by
      intro j
      let f : Finset (Fin k → γ) := Fintype.piFinset fun i ↦ if i = j then {a j} else Q
      have hfib_sub : fiber j ⊆ f := by
        intro b hb
        simp only [fiber, Finset.mem_filter, U, Fintype.mem_piFinset] at hb
        simp only [f, Fintype.mem_piFinset]
        intro i
        by_cases hi : i = j
        · subst hi; simp [hb.2]
        · simp [hi, hb.1 i]
      refine (Finset.card_le_card hfib_sub).trans_eq ?_
      simp only [f, Fintype.card_piFinset]
      have h1 : ∀ i : Fin k, (if i = j then ({a j} : Finset γ) else Q).card =
          if i = j then 1 else Q.card := fun i ↦ by split_ifs <;> simp
      simp_rw [h1]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [↓reduceIte, one_mul]
      have hprod_erase : (∏ i ∈ Finset.univ.erase j, if i = j then 1 else Q.card) =
          ∏ _ ∈ Finset.univ.erase j, Q.card := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        simp [Finset.ne_of_mem_erase hi]
      rw [hprod_erase, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fin]
    calc
      (U.filter fun b ↦ b ≠ a ∧ (R a b ∨ R b a)).card
          ≤ (Finset.univ.biUnion fiber).card := Finset.card_le_card hsub
      _ ≤ ∑ j : Fin k, (fiber j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin k, Q.card ^ (k - 1) := Finset.sum_le_sum fun j _ ↦ hfib_card j
      _ = K := by simp [K]
  let n : ℕ := (Q.card + 2 * k - 1) / (2 * k)
  have h2k_pos : 0 < 2 * k := by omega
  have hn_mul : n * (2 * k) ≤ Q.card + 2 * k - 1 := Nat.div_mul_le_self _ (2 * k)
  have hQ_le_mul : Q.card ≤ n * (2 * k) := by
    have hlt : Q.card + 2 * k - 1 < n * (2 * k) + 2 * k := by
      simpa [n] using Nat.lt_div_mul_add (a := Q.card + 2 * k - 1) h2k_pos
    omega
  have hQ_pos : 1 ≤ Q.card := hQ.card_pos
  have hpow_ge_Q : Q.card ≤ Q.card ^ (k - 1) := by
    calc
      Q.card = Q.card ^ 1 := (pow_one _).symm
      _ ≤ Q.card ^ (k - 1) := Nat.pow_le_pow_right hQ_pos (by omega)
  have hkQ_ge : 2 * Q.card ≤ K := by
    calc
      2 * Q.card ≤ k * Q.card := Nat.mul_le_mul_right Q.card hk2
      _ ≤ k * Q.card ^ (k - 1) := Nat.mul_le_mul_left k hpow_ge_Q
  have hpow_eq : Q.card ^ k = Q.card * Q.card ^ (k - 1) := by
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_lhs => rw [hk1, pow_succ']
  have hmul_bound : (Q.card + 2 * k - 1) * (K + 1) ≤ 2 * k * Q.card ^ k := by
    have h1 : Q.card + 2 * k - 1 ≤ 2 * Q.card := by omega
    have hRHS_eq : 2 * k * Q.card ^ k = K * (2 * Q.card) := by
      simp only [K]; rw [hpow_eq]; ring
    have hadd_id : (Q.card + 2 * k - 1) * (K + 1) + K * (Q.card - 2 * k + 1) =
        2 * k * Q.card ^ k + (Q.card + 2 * k - 1) := by
      have hQ_sub : Q.card - 2 * k + 1 + (2 * k - 1) = Q.card := by omega
      have hQ_add : Q.card + 2 * k - 1 = Q.card + (2 * k - 1) := by omega
      rw [hRHS_eq, hQ_add]
      calc
        (Q.card + (2 * k - 1)) * (K + 1) + K * (Q.card - 2 * k + 1)
            = K * (Q.card + ((Q.card - 2 * k + 1) + (2 * k - 1))) + (Q.card + (2 * k - 1)) := by
              ring
        _ = K * (Q.card + Q.card) + (Q.card + (2 * k - 1)) := by rw [hQ_sub]
        _ = K * (2 * Q.card) + (Q.card + (2 * k - 1)) := by ring
    have hcancel : Q.card + 2 * k - 1 ≤ K * (Q.card - 2 * k + 1) := by
      have hge1 : 1 ≤ Q.card - 2 * k + 1 := by omega
      calc
        Q.card + 2 * k - 1 ≤ 2 * Q.card := h1
        _ ≤ K := hkQ_ge
        _ = K * 1 := (Nat.mul_one K).symm
        _ ≤ K * (Q.card - 2 * k + 1) := Nat.mul_le_mul_left K hge1
    omega
  have hcard_bound : n * (K + 1) ≤ U.card := by
    rw [hU_card]
    have h_step : n * (2 * k) * (K + 1) ≤ 2 * k * Q.card ^ k := by
      calc
        n * (2 * k) * (K + 1) ≤ (Q.card + 2 * k - 1) * (K + 1) :=
          Nat.mul_le_mul_right (K + 1) hn_mul
        _ ≤ 2 * k * Q.card ^ k := hmul_bound
    have h_mul : 2 * k * (n * (K + 1)) ≤ 2 * k * Q.card ^ k := by
      calc
        2 * k * (n * (K + 1)) = n * (2 * k) * (K + 1) := by ring
        _ ≤ 2 * k * Q.card ^ k := h_step
    exact Nat.le_of_mul_le_mul_left h_mul h2k_pos
  obtain ⟨Astar, hAstar_sub, hAstar_card, hAstar_rel⟩ :=
    exists_subset_pairwise_not_rel U R K n hdeg hcard_bound
  refine ⟨Astar, fun a ha ↦ hU_mem a (hAstar_sub ha), ?_, ?_⟩
  · intro a ha b hb hab j hj
    exact hAstar_rel a ha b hb hab ⟨j, hj⟩
  · rwa [hAstar_card]

end TupleExtraction

section SetPacking

private lemma card_symmDiff_filter_le {m a t : ℕ} (I : Finset (Fin m)) (hIa : I.card = a) :
    (((Finset.univ : Finset (Fin m)).powersetCard a).filter fun J ↦
      (I ∆ J).card ≤ 2 * t).card ≤
      ∑ j ∈ Finset.range (t + 1), a.choose j * (m - a).choose j := by
  classical
  let U : Finset (Fin m) := Finset.univ
  let B := (U.powersetCard a).filter fun J ↦ (I ∆ J).card ≤ 2 * t
  let g : ℕ → Finset (Finset (Fin m)) := fun j ↦
    ((I.powersetCard j) ×ˢ ((U \ I).powersetCard j)).image fun p ↦ (I \ p.1) ∪ p.2
  have hB_sub : B ⊆ (Finset.range (t + 1)).biUnion g := by
    intro J hJ
    simp only [B, Finset.mem_filter, Finset.mem_powersetCard] at hJ
    have hJ_card : J.card = a := hJ.1.2
    have hIJ_sdiff : (I \ J).card = (J \ I).card := by
      have h1 : (I \ J).card + (I ∩ J).card = I.card := Finset.card_sdiff_add_card_inter I J
      have h2 : (J \ I).card + (J ∩ I).card = J.card := Finset.card_sdiff_add_card_inter J I
      rw [Finset.inter_comm] at h2
      omega
    have hsymm : (I ∆ J).card = 2 * (I \ J).card := by
      rw [Finset.symmDiff_def, Finset.card_union_of_disjoint]
      · omega
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
    have hj_le : (I \ J).card ≤ t := by omega
    refine Finset.mem_biUnion.mpr ⟨(I \ J).card, Finset.mem_range.mpr (by omega), ?_⟩
    refine Finset.mem_image.mpr ⟨(I \ J, J \ I), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, rfl⟩
    · refine Finset.mem_powersetCard.mpr ⟨?_, hIJ_sdiff.symm⟩
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
    · ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      by_cases hxI : x ∈ I <;> by_cases hxJ : x ∈ J <;> simp [hxI, hxJ]
  have hg_card : ∀ j : ℕ, (g j).card ≤ a.choose j * (m - a).choose j := by
    intro j
    calc
      (g j).card ≤ ((I.powersetCard j) ×ˢ ((U \ I).powersetCard j)).card :=
        Finset.card_image_le
      _ = (I.powersetCard j).card * ((U \ I).powersetCard j).card := Finset.card_product _ _
      _ = I.card.choose j * (U \ I).card.choose j := by
        rw [Finset.card_powersetCard, Finset.card_powersetCard]
      _ = a.choose j * (m - a).choose j := by
        rw [hIa, Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
          Fintype.card_fin, hIa]
  calc
    B.card ≤ ((Finset.range (t + 1)).biUnion g).card := Finset.card_le_card hB_sub
    _ ≤ ∑ j ∈ Finset.range (t + 1), (g j).card := Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range (t + 1), a.choose j * (m - a).choose j :=
      Finset.sum_le_sum fun j _ ↦ hg_card j

private lemma sum_choose_mul_choose_le {m a b t : ℕ} (htb : t + b = a) (hb1 : 1 ≤ b)
    (ha2 : 2 * a ≤ m / 2) (hasq : a ^ 2 ≤ m / 2) :
    ∑ j ∈ Finset.range (t + 1), a.choose j * (m - a).choose j ≤
      (t + 1) * (a.choose t * (m - a).choose t) := by
  let f : ℕ → ℕ := fun j ↦ a.choose j * (m - a).choose j
  have hstep : ∀ j < t, f j ≤ f (j + 1) := by
    intro j hj
    have hj_le_a : j + 1 ≤ a := by omega
    have hj_sq : (j + 1) ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hj_le_a 2
    have h4a : 4 * a ≤ m := by omega
    have hm_half : m / 2 ≤ m - 2 * a := by omega
    have hma_ge : m - 2 * a ≤ m - a - j := by omega
    have haj_ge : 1 ≤ a - j := by omega
    have hprod_le : (j + 1) ^ 2 ≤ (a - j) * (m - a - j) := by
      calc
        (j + 1) ^ 2 ≤ a ^ 2 := hj_sq
        _ ≤ m / 2 := hasq
        _ ≤ m - 2 * a := hm_half
        _ ≤ m - a - j := hma_ge
        _ = 1 * (m - a - j) := (Nat.one_mul _).symm
        _ ≤ (a - j) * (m - a - j) := Nat.mul_le_mul_right _ haj_ge
    have hch1 : a.choose (j + 1) * (j + 1) = a.choose j * (a - j) :=
      Nat.choose_succ_right_eq a j
    have hch2 : (m - a).choose (j + 1) * (j + 1) = (m - a).choose j * (m - a - j) :=
      Nat.choose_succ_right_eq (m - a) j
    have hmul_eq : (j + 1) ^ 2 * f (j + 1) = (a - j) * (m - a - j) * f j := by
      simp only [f]
      calc
        (j + 1) ^ 2 * (a.choose (j + 1) * (m - a).choose (j + 1))
            = (a.choose (j + 1) * (j + 1)) * ((m - a).choose (j + 1) * (j + 1)) := by ring
        _ = (a.choose j * (a - j)) * ((m - a).choose j * (m - a - j)) := by rw [hch1, hch2]
        _ = (a - j) * (m - a - j) * (a.choose j * (m - a).choose j) := by ring
    have hmul_le : (j + 1) ^ 2 * f j ≤ (j + 1) ^ 2 * f (j + 1) := by
      rw [hmul_eq]
      exact Nat.mul_le_mul_right (f j) hprod_le
    exact Nat.le_of_mul_le_mul_left hmul_le (Nat.pow_pos (Nat.succ_pos j))
  have hmono : ∀ j ≤ t, f j ≤ f t := by
    intro j hj
    induction k : t - j generalizing j with
    | zero =>
      have hjt : j = t := by omega
      subst hjt; exact le_rfl
    | succ d ih =>
      have hj_lt : j < t := by omega
      have hsucc : f (j + 1) ≤ f t := ih (j + 1) (by omega) (by omega)
      exact (hstep j hj_lt).trans hsucc
  calc
    ∑ j ∈ Finset.range (t + 1), f j
        ≤ ∑ _j ∈ Finset.range (t + 1), f t :=
          Finset.sum_le_sum fun j hj ↦ hmono j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = (t + 1) * f t := by simp

private lemma packing_mul_choose_le {m a b t n : ℕ} (htb : t + b = a) (hma : 2 * a ≤ m)
    (hfac : n * (t + 1) * a ^ (2 * b) ≤ b ! * (m - a) ^ b) :
    n * ((t + 1) * (a.choose t * (m - a).choose t)) ≤ m.choose a := by
  have hba : b ≤ a := by omega
  have hta : t ≤ a := by omega
  have htam : t ≤ m - a := by omega
  have ham : a ≤ m := by omega
  have hch_symm : a.choose t = a.choose b := by
    have h1 : t = a - b := by omega
    rw [h1, Nat.choose_symm hba]
  have h1 : b ! * a.choose t = a.descFactorial b := by
    rw [hch_symm, ← Nat.descFactorial_eq_factorial_mul_choose]
  have h2 : t ! * a.descFactorial b = a ! := by
    have ht_eq : a - b = t := by omega
    rw [← ht_eq]
    exact Nat.factorial_mul_descFactorial hba
  have h3 : t ! * (m - a).choose t = (m - a).descFactorial t :=
    (Nat.descFactorial_eq_factorial_mul_choose (m - a) t).symm
  have h4 : a ! * m.choose a = m.descFactorial a :=
    (Nat.descFactorial_eq_factorial_mul_choose m a).symm
  have h5 : a.descFactorial b ≤ a ^ b := Nat.descFactorial_le_pow a b
  have h6 : (m - a).descFactorial t ≤ (m - a) ^ t := Nat.descFactorial_le_pow (m - a) t
  have h7 : (m - a) ^ a ≤ m.descFactorial a := by
    have hle : m - a ≤ m + 1 - a := by omega
    exact (Nat.pow_le_pow_left hle a).trans (Nat.pow_sub_le_descFactorial m a)
  have hpos : 0 < b ! * a ! := Nat.mul_pos (Nat.factorial_pos b) (Nat.factorial_pos a)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc
    n * ((t + 1) * (a.choose t * (m - a).choose t)) * (b ! * a !)
        = n * (t + 1) * (b ! * a.choose t) * (a ! * (m - a).choose t) := by ring
    _ = n * (t + 1) * a.descFactorial b * (t ! * a.descFactorial b * (m - a).choose t) := by
          rw [h1, ← h2]
    _ = n * (t + 1) * (a.descFactorial b) ^ 2 * (t ! * (m - a).choose t) := by ring
    _ = n * (t + 1) * (a.descFactorial b) ^ 2 * (m - a).descFactorial t := by rw [h3]
    _ ≤ n * (t + 1) * (a ^ b) ^ 2 * (m - a) ^ t := by
          gcongr
    _ = (n * (t + 1) * a ^ (2 * b)) * (m - a) ^ t := by
          rw [← pow_mul, mul_comm b 2]
    _ ≤ (b ! * (m - a) ^ b) * (m - a) ^ t := Nat.mul_le_mul_right _ hfac
    _ = b ! * ((m - a) ^ t * (m - a) ^ b) := by ring
    _ = b ! * (m - a) ^ a := by rw [← pow_add, htb]
    _ ≤ b ! * m.descFactorial a := Nat.mul_le_mul_left _ h7
    _ = b ! * (a ! * m.choose a) := by rw [h4]
    _ = m.choose a * (b ! * a !) := by ring

private lemma eventually_rpow_le_nat_mul {r : ℝ} (hr : r < 1) (c : ℝ) :
    ∀ᶠ m : ℕ in Filter.atTop, c * (m : ℝ) ^ r ≤ (m : ℝ) := by
  have hlim : Filter.Tendsto (fun x : ℝ ↦ c * x ^ (r - 1)) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun x : ℝ ↦ x ^ (-(1 - r))) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    have h1 : Filter.Tendsto (fun x : ℝ ↦ c * x ^ (-(1 - r))) Filter.atTop (nhds (c * 0)) :=
      h0.const_mul c
    simpa [sub_eq_add_neg, neg_sub] using h1
  have hlimN : Filter.Tendsto (fun m : ℕ ↦ c * (m : ℝ) ^ (r - 1)) Filter.atTop (nhds 0) :=
    hlim.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ m : ℕ in Filter.atTop, c * (m : ℝ) ^ (r - 1) ≤ 1 :=
    hlimN.eventually (Iic_mem_nhds one_pos)
  filter_upwards [hev, Filter.eventually_ge_atTop (1 : ℕ)] with m hm hm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  calc
    c * (m : ℝ) ^ r = c * ((m : ℝ) ^ (r - 1) * (m : ℝ) ^ (1 : ℝ)) := by
          rw [← Real.rpow_add hm_pos]; ring_nf
    _ = (c * (m : ℝ) ^ (r - 1)) * (m : ℝ) := by rw [Real.rpow_one]; ring
    _ ≤ 1 * (m : ℝ) := mul_le_mul_of_nonneg_right hm hm_pos.le
    _ = (m : ℝ) := one_mul _

/-- **Almost-disjoint uniform set packing** (`lem:Qset`): for any `α ∈ (0, 1/2)` and `β ∈ (0, α)`,
there exists `m₀ ≥ 1` such that every `m ≥ m₀` admits a family `Q : Finset (Finset (Fin m))` whose
members all have cardinality `⌊(m : ℝ) ^ α⌋`, whose distinct members satisfy
`((q ∩ q').card : ℝ) ≤ (m : ℝ) ^ β`, and whose cardinality is at least
`(m : ℝ) ^ ((1 / 2 - α) * (m : ℝ) ^ β)`. -/
theorem exists_packing_subset_Q {α β : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hβ : β ∈ Set.Ioo (0 : ℝ) α) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀, ∃ Q : Finset (Finset (Fin m)),
      (∀ q ∈ Q, q.card = Nat.floor ((m : ℝ) ^ α)) ∧
      (∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → ((q ∩ q').card : ℝ) ≤ (m : ℝ) ^ β) ∧
      (m : ℝ) ^ ((1 / 2 - α) * (m : ℝ) ^ β) ≤ (Q.card : ℝ) := by
  classical
  have hα0 : 0 < α := hα.1
  have hα12 : α < 1 / 2 := hα.2
  have hβ0 : 0 < β := hβ.1
  have hβα : β < α := hβ.2
  let aFn : ℕ → ℕ := fun m ↦ Nat.floor ((m : ℝ) ^ α)
  let bFn : ℕ → ℕ := fun m ↦ Nat.ceil ((m : ℝ) ^ β / 2)
  let K : ℕ := Nat.ceil (1 / β) + 1
  have hK_ge : 1 / β ≤ (K : ℝ) := by
    have h1 : 1 / β ≤ (Nat.ceil (1 / β) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (1 / β) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.le_succ _
    exact h1.trans h2
  -- Asymptotic bounds on `m`
  have hev_m4 : ∀ᶠ m : ℕ in Filter.atTop, 4 ≤ m := Filter.eventually_ge_atTop 4
  have hev_4a : ∀ᶠ m : ℕ in Filter.atTop, (8 : ℝ) * (m : ℝ) ^ α ≤ (m : ℝ) :=
    eventually_rpow_le_nat_mul (by linarith) 8
  have hev_asq : ∀ᶠ m : ℕ in Filter.atTop, (4 : ℝ) * (m : ℝ) ^ (2 * α) ≤ (m : ℝ) :=
    eventually_rpow_le_nat_mul (by linarith) 4
  have hm_alpha_top : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ α) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hα0).comp tendsto_natCast_atTop_atTop
  have hm_beta_top : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ β) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hβ0).comp tendsto_natCast_atTop_atTop
  have hm_beta_alpha_zero :
      Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (β - α)) Filter.atTop (nhds 0) := by
    have h0 := (tendsto_rpow_neg_atTop (sub_pos.mpr hβα)).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, neg_sub] using h0
  have hev_ba_ratio : ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) ^ (β - α) ≤ 1 / 4 :=
    hm_beta_alpha_zero.eventually (Iic_mem_nhds (by norm_num))
  have hev_alpha_ge4 : ∀ᶠ m : ℕ in Filter.atTop, (4 : ℝ) ≤ (m : ℝ) ^ α :=
    hm_alpha_top.eventually (Filter.eventually_ge_atTop 4)
  have hev_beta_ge16 : ∀ᶠ m : ℕ in Filter.atTop, (16 : ℝ) ≤ (m : ℝ) ^ β :=
    hm_beta_top.eventually (Filter.eventually_ge_atTop 16)
  have hb_top : Filter.Tendsto bFn Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    have hB : ∀ᶠ m : ℕ in Filter.atTop, (2 * (B : ℝ)) ≤ (m : ℝ) ^ β :=
      hm_beta_top.eventually (Filter.eventually_ge_atTop (2 * (B : ℝ)))
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hB
    refine ⟨M, fun m hm ↦ ?_⟩
    have h1 : (B : ℝ) ≤ (m : ℝ) ^ β / 2 := by linarith [hM m hm]
    exact Nat.cast_le.mp (h1.trans (Nat.le_ceil ((m : ℝ) ^ β / 2)))
  have hev_fac : ∀ᶠ m : ℕ in Filter.atTop, 2 ^ bFn m * m ^ 2 ≤ (bFn m)! := by
    let L : ℕ := 2 * K
    have h1 : ∀ᶠ k : ℕ in Filter.atTop, 2 ^ k * (2 * k) ^ L ≤ k ! := by
      rw [Filter.eventually_atTop]
      refine ⟨4 * L + 2 * 8 ^ L + 16, fun k hk ↦ ?_⟩
      let j : ℕ := k / 2
      have hj_ge : 2 * L + 8 ^ L + 8 ≤ j := by omega
      have hL_le_j : L ≤ j := by omega
      have hj_sub_ge : 8 ^ L ≤ j - L := by omega
      have hj_fac_ge : 8 ^ L ≤ (j - L)! := hj_sub_ge.trans (Nat.self_le_factorial _)
      have hdesc_ge : (j + 1 - L) ^ L ≤ j.descFactorial L := Nat.pow_sub_le_descFactorial j L
      have h2k_le : 2 * k ≤ 8 * (j + 1 - L) := by omega
      have hpow2k_le : (2 * k) ^ L ≤ j ! := by
        calc
          (2 * k) ^ L ≤ (8 * (j + 1 - L)) ^ L := Nat.pow_le_pow_left h2k_le L
          _ = 8 ^ L * (j + 1 - L) ^ L := Nat.mul_pow _ _ _
          _ ≤ (j - L)! * j.descFactorial L := Nat.mul_le_mul hj_fac_ge hdesc_ge
          _ = j ! := Nat.factorial_mul_descFactorial hL_le_j
      have h4_le_j1 : 4 ≤ j + 1 := by omega
      have hk_le_2sub : k ≤ 2 * (k - j) := by omega
      have hpow2_le : 2 ^ k ≤ (j + 1) ^ (k - j) := by
        calc
          2 ^ k ≤ 2 ^ (2 * (k - j)) := Nat.pow_le_pow_right (by norm_num) hk_le_2sub
          _ = (2 ^ 2) ^ (k - j) := by rw [pow_mul]
          _ = 4 ^ (k - j) := by norm_num
          _ ≤ (j + 1) ^ (k - j) := Nat.pow_le_pow_left h4_le_j1 (k - j)
      have hj_add : j + (k - j) = k := by omega
      calc
        2 ^ k * (2 * k) ^ L = (2 * k) ^ L * 2 ^ k := by ring
        _ ≤ j ! * (j + 1) ^ (k - j) := Nat.mul_le_mul hpow2k_le hpow2_le
        _ ≤ (j + (k - j))! := Nat.factorial_mul_pow_le_factorial
        _ = k ! := by rw [hj_add]
    have h2 : ∀ᶠ m : ℕ in Filter.atTop, 2 ^ bFn m * (2 * bFn m) ^ L ≤ (bFn m)! :=
      hb_top.eventually h1
    filter_upwards [h2, hev_m4] with m hm hm4
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hm_pow_le : (m : ℝ) ^ (1 : ℝ) ≤ ((m : ℝ) ^ β) ^ (K : ℝ) := by
      calc
        (m : ℝ) ^ (1 : ℝ) = ((m : ℝ) ^ β) ^ (1 / β) := by
              rw [← Real.rpow_mul hm_pos.le, mul_one_div_cancel hβ0.ne', Real.rpow_one]
        _ ≤ ((m : ℝ) ^ β) ^ (K : ℝ) := by
              have hmb_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ β := Real.one_le_rpow hm_ge1 hβ0.le
              exact Real.rpow_le_rpow_of_exponent_le hmb_ge1 hK_ge
    have hmb_le_2b : (m : ℝ) ^ β ≤ (2 * bFn m : ℝ) := by
      have hceil : (m : ℝ) ^ β / 2 ≤ (bFn m : ℝ) := Nat.le_ceil _
      linarith
    have hm_le_powK : m ≤ (2 * bFn m) ^ K := by
      have hreal : (m : ℝ) ≤ ((2 * bFn m : ℕ) : ℝ) ^ K := by
        calc
          (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ ((m : ℝ) ^ β) ^ (K : ℝ) := hm_pow_le
          _ ≤ (2 * (bFn m : ℝ)) ^ (K : ℝ) :=
                Real.rpow_le_rpow (Real.rpow_nonneg hm_pos.le _) hmb_le_2b (Nat.cast_nonneg K)
          _ = ((2 * bFn m : ℕ) : ℝ) ^ K := by
                rw [Real.rpow_natCast]; push_cast; rfl
      exact_mod_cast hreal
    have hm2_le : m ^ 2 ≤ (2 * bFn m) ^ L := by
      calc
        m ^ 2 ≤ ((2 * bFn m) ^ K) ^ 2 := Nat.pow_le_pow_left hm_le_powK 2
        _ = (2 * bFn m) ^ (K * 2) := by rw [← pow_mul]
        _ = (2 * bFn m) ^ L := by simp only [L, mul_comm]
    calc
      2 ^ bFn m * m ^ 2 ≤ 2 ^ bFn m * (2 * bFn m) ^ L := Nat.mul_le_mul_left _ hm2_le
      _ ≤ (bFn m)! := hm
  have hev_all : ∀ᶠ m : ℕ in Filter.atTop,
      4 ≤ m ∧
      (8 : ℝ) * (m : ℝ) ^ α ≤ (m : ℝ) ∧
      (4 : ℝ) * (m : ℝ) ^ (2 * α) ≤ (m : ℝ) ∧
      (m : ℝ) ^ (β - α) ≤ 1 / 4 ∧
      (4 : ℝ) ≤ (m : ℝ) ^ α ∧
      (16 : ℝ) ≤ (m : ℝ) ^ β ∧
      2 ^ bFn m * m ^ 2 ≤ (bFn m)! :=
    hev_m4.and (hev_4a.and (hev_asq.and (hev_ba_ratio.and
      (hev_alpha_ge4.and (hev_beta_ge16.and hev_fac)))))
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev_all
  refine ⟨max 1 M₀, le_max_left 1 M₀, fun m hm ↦ ?_⟩
  have hm_ge_M₀ : M₀ ≤ m := (le_max_right 1 M₀).trans hm
  obtain ⟨hm4, h8a, h4asq, hba, ha4, hb16, hfac⟩ := hM₀ m hm_ge_M₀
  let a : ℕ := aFn m
  let b : ℕ := bFn m
  let t : ℕ := a - b
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (by omega)
  have ha_real_le : (a : ℝ) ≤ (m : ℝ) ^ α := Nat.floor_le (Real.rpow_nonneg hm_pos.le α)
  have ha_gt : (m : ℝ) ^ α - 1 < (a : ℝ) := Nat.sub_one_lt_floor _
  have ha_ge3 : 3 ≤ a := by
    have h1 : (3 : ℝ) < (a : ℝ) := by linarith
    exact_mod_cast h1.le
  have ha_pos : 1 ≤ a := by omega
  have hb_real_le : (b : ℝ) < (m : ℝ) ^ β / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hb_real_ge : (m : ℝ) ^ β / 2 ≤ (b : ℝ) := Nat.le_ceil _
  have hb_ge8 : 8 ≤ b := by
    have h1 : (8 : ℝ) ≤ (b : ℝ) := by linarith
    exact_mod_cast h1
  have hb_ge1 : 1 ≤ b := by omega
  have hba_real : (b : ℝ) < (a : ℝ) := by
    have hdiv : (m : ℝ) ^ β = (m : ℝ) ^ α * (m : ℝ) ^ (β - α) := by
      rw [← Real.rpow_add hm_pos]
      ring_nf
    have hprod : (m : ℝ) ^ β ≤ (m : ℝ) ^ α / 4 := by
      calc
        (m : ℝ) ^ β = (m : ℝ) ^ α * (m : ℝ) ^ (β - α) := hdiv
        _ ≤ (m : ℝ) ^ α * (1 / 4) :=
              mul_le_mul_of_nonneg_left hba (Real.rpow_nonneg hm_pos.le α)
        _ = (m : ℝ) ^ α / 4 := by ring
    linarith
  have hba_nat : b < a := by exact_mod_cast hba_real
  have htb : t + b = a := by omega
  have ha2 : 2 * a ≤ m / 2 := by
    have h1 : (4 : ℝ) * (a : ℝ) ≤ (m : ℝ) := by linarith
    have h2 : 4 * a ≤ m := by exact_mod_cast h1
    omega
  have hasq : a ^ 2 ≤ m / 2 := by
    have h1 : (a : ℝ) ^ 2 ≤ ((m : ℝ) ^ α) ^ 2 := by gcongr
    have h2 : ((m : ℝ) ^ α) ^ 2 = (m : ℝ) ^ (2 * α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; ring_nf
    have h3 : (2 : ℝ) * (a : ℝ) ^ 2 ≤ (m : ℝ) := by linarith
    have h4 : 2 * a ^ 2 ≤ m := by exact_mod_cast h3
    omega
  have hma_ge : m / 2 ≤ m - a := by omega
  have h2a_le_m : 2 * a ≤ m := by omega
  let S : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard a
  let R : Finset (Fin m) → Finset (Fin m) → Prop := fun I J ↦ (I ∆ J).card ≤ 2 * t
  let Kdeg : ℕ := (t + 1) * (a.choose t * (m - a).choose t)
  have hdeg : ∀ I ∈ S, (S.filter fun J ↦ J ≠ I ∧ (R I J ∨ R J I)).card ≤ Kdeg := by
    intro I hI
    have hIa : I.card = a := (Finset.mem_powersetCard.mp hI).2
    have hsub_f :
        (S.filter fun J ↦ J ≠ I ∧ (R I J ∨ R J I)) ⊆ S.filter fun J ↦ (I ∆ J).card ≤ 2 * t := by
      intro J hJ
      simp only [Finset.mem_filter] at hJ ⊢
      refine ⟨hJ.1, ?_⟩
      rcases hJ.2.2 with hR | hR
      · exact hR
      · dsimp only [R] at hR
        rwa [symmDiff_comm]
    calc
      (S.filter fun J ↦ J ≠ I ∧ (R I J ∨ R J I)).card
          ≤ (S.filter fun J ↦ (I ∆ J).card ≤ 2 * t).card := Finset.card_le_card hsub_f
      _ ≤ ∑ j ∈ Finset.range (t + 1), a.choose j * (m - a).choose j :=
            card_symmDiff_filter_le I hIa
      _ ≤ Kdeg := sum_choose_mul_choose_le htb hb_ge1 ha2 hasq
  let n : ℕ := Nat.ceil ((m : ℝ) ^ ((1 / 2 - α) * (m : ℝ) ^ β))
  have hn_ge_rpow : (m : ℝ) ^ ((1 / 2 - α) * (m : ℝ) ^ β) ≤ (n : ℝ) := Nat.le_ceil _
  have hpow_ge_1 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 / 2 - α) * (m : ℝ) ^ β) :=
    Real.one_le_rpow hm_ge1 (by positivity)
  have hn_lt : (n : ℝ) < (m : ℝ) ^ ((1 / 2 - α) * (m : ℝ) ^ β) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hn_le_2rpow : (n : ℝ) ≤ 2 * (m : ℝ) ^ ((1 / 2 - α) * (m : ℝ) ^ β) := by linarith
  have h_rpow_le_mb :
      (m : ℝ) ^ ((1 / 2 - α) * (m : ℝ) ^ β) ≤ (m : ℝ) ^ ((1 - 2 * α) * (b : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le hm_ge1
    have h12 : 0 ≤ 1 / 2 - α := by linarith
    have heq : (1 - 2 * α) * (b : ℝ) = (1 / 2 - α) * (2 * (b : ℝ)) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (by linarith) h12
  have h2n_mul_bound : (2 * n) * (t + 1) * a ^ (2 * b) ≤ b ! * (m - a) ^ b := by
    have ht1_le_m : ((t + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
      have ht_le : t + 1 ≤ a := by omega
      have h1 : (a : ℝ) ≤ (m : ℝ) := by linarith
      exact (Nat.cast_le.mpr ht_le).trans h1
    have ha_rpow : (a : ℝ) ^ (2 * b) ≤ ((m : ℝ) ^ α) ^ (2 * b) := by gcongr
    have ha_rpow2 : ((m : ℝ) ^ α) ^ (2 * b) = (m : ℝ) ^ (2 * α * (b : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
      push_cast; ring_nf
    have hm_sub_a : (m : ℝ) / 2 ≤ ((m - a : ℕ) : ℝ) := by
      have h1 : (m : ℝ) / 2 ≤ (m : ℝ) - (a : ℝ) := by linarith
      have h2 : a ≤ m := by omega
      rwa [← Nat.cast_sub h2] at h1
    have hreal : (((2 * n) * (t + 1) * a ^ (2 * b) : ℕ) : ℝ) ≤ ((b ! * (m - a) ^ b : ℕ) : ℝ) := by
      push_cast
      calc
        2 * (n : ℝ) * ((t : ℝ) + 1) * (a : ℝ) ^ (2 * b)
            ≤ (4 * (m : ℝ) ^ ((1 - 2 * α) * (b : ℝ))) * (m : ℝ) * (m : ℝ) ^ (2 * α * (b : ℝ)) := by
              have hmul1 : 2 * (n : ℝ) ≤ 4 * (m : ℝ) ^ ((1 - 2 * α) * (b : ℝ)) := by linarith
              have hmul2 : (t : ℝ) + 1 ≤ (m : ℝ) := by simpa using ht1_le_m
              have hmul3 : (a : ℝ) ^ (2 * b) ≤ (m : ℝ) ^ (2 * α * (b : ℝ)) := ha_rpow2 ▸ ha_rpow
              gcongr
        _ = 4 * (m : ℝ) *
              ((m : ℝ) ^ ((1 - 2 * α) * (b : ℝ)) * (m : ℝ) ^ (2 * α * (b : ℝ))) := by ring
        _ = 4 * (m : ℝ) * (m : ℝ) ^ ((b : ℝ)) := by
              rw [← Real.rpow_add hm_pos]
              have hexp : (1 - 2 * α) * (b : ℝ) + 2 * α * (b : ℝ) = (b : ℝ) := by ring
              rw [hexp]
        _ = 4 * (m : ℝ) * (m : ℝ) ^ b := by rw [Real.rpow_natCast]
        _ ≤ (m : ℝ) ^ 2 * (m : ℝ) ^ b := by
              have h4m : 4 * (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
              gcongr
        _ = ((m ^ 2 : ℕ) : ℝ) * (m : ℝ) ^ b := by push_cast; ring
        _ = ((m ^ 2 * 2 ^ b : ℕ) : ℝ) * ((m : ℝ) / 2) ^ b := by
              push_cast
              rw [div_pow, mul_assoc, mul_div_cancel₀ _ (by positivity)]
        _ ≤ ((b ! : ℕ) : ℝ) * ((m : ℝ) / 2) ^ b := by
              have hfacR : ((2 ^ b * m ^ 2 : ℕ) : ℝ) ≤ (b ! : ℝ) := Nat.cast_le.mpr hfac
              have hfacR' : ((m ^ 2 * 2 ^ b : ℕ) : ℝ) ≤ (b ! : ℝ) := by
                simpa [mul_comm] using hfacR
              gcongr
        _ ≤ (b ! : ℝ) * ((m - a : ℕ) : ℝ) ^ b := by gcongr
    exact_mod_cast hreal
  have hS_card : S.card = m.choose a := by
    simp [S]
  have hKdeg_pos : 1 ≤ Kdeg := by
    have ht1 : 1 ≤ t + 1 := Nat.succ_pos t
    have hch1 : 1 ≤ a.choose t := Nat.choose_pos (by omega)
    have hch2 : 1 ≤ (m - a).choose t := Nat.choose_pos (by omega)
    exact Nat.mul_pos ht1 (Nat.mul_pos hch1 hch2)
  have hKdeg_le : n * (Kdeg + 1) ≤ S.card := by
    rw [hS_card]
    have hchoose_2n : (2 * n) * Kdeg ≤ m.choose a :=
      packing_mul_choose_le htb h2a_le_m h2n_mul_bound
    have hle : n * (Kdeg + 1) ≤ (2 * n) * Kdeg := by
      have h1 : Kdeg + 1 ≤ 2 * Kdeg := by omega
      calc
        n * (Kdeg + 1) ≤ n * (2 * Kdeg) := Nat.mul_le_mul_left n h1
        _ = (2 * n) * Kdeg := by ring
    exact hle.trans hchoose_2n
  obtain ⟨Q, hQS, hQcard, hQrel⟩ := exists_subset_pairwise_not_rel S R Kdeg n hdeg hKdeg_le
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro q hq
    exact (Finset.mem_powersetCard.mp (hQS hq)).2
  · intro q hq q' hq' hne
    have hnot : ¬ (q ∆ q').card ≤ 2 * t := hQrel q hq q' hq' hne
    have hgt : 2 * t < (q ∆ q').card := Nat.lt_of_not_ge hnot
    have hq_card : q.card = a := (Finset.mem_powersetCard.mp (hQS hq)).2
    have hq'_card : q'.card = a := (Finset.mem_powersetCard.mp (hQS hq')).2
    have hsymm_eq : (q ∆ q').card + 2 * (q ∩ q').card = 2 * a := by
      have h1 : (q \ q').card + (q ∩ q').card = q.card := Finset.card_sdiff_add_card_inter q q'
      have h2 : (q' \ q).card + (q' ∩ q).card = q'.card := Finset.card_sdiff_add_card_inter q' q
      have h3 : (q ∆ q').card = (q \ q').card + (q' \ q).card := by
        rw [Finset.symmDiff_def, Finset.card_union_of_disjoint]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
      rw [Finset.inter_comm] at h2
      omega
    have hinter_lt : (q ∩ q').card < b := by omega
    have hinter_le : (q ∩ q').card ≤ b - 1 := by omega
    have hb_sub : ((b - 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ β / 2 := by
      have h1 : (b : ℝ) - 1 < (m : ℝ) ^ β / 2 := by linarith
      have h2 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub hb_ge1, Nat.cast_one]
      linarith
    have hm_beta_nonneg : 0 ≤ (m : ℝ) ^ β := Real.rpow_nonneg hm_pos.le β
    calc
      ((q ∩ q').card : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hinter_le
      _ ≤ (m : ℝ) ^ β / 2 := hb_sub
      _ ≤ (m : ℝ) ^ β := by linarith
  · rw [hQcard]
    exact hn_ge_rpow

end SetPacking

end Papers.arxiv_2606_08727
