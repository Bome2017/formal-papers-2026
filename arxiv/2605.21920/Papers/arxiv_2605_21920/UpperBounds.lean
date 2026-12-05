module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyi Zhang, Yixin Cao, "Minimum Sum Set
   Cover: Structures and Algorithm", arXiv:2605.21920, https://arxiv.org/abs/2605.21920.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2605_21920.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: Structural Lemmas and Upper Bounds (Theorem 1.1)

This module formalizes Section 2 of Zhongyi Zhang and Yixin Cao, *"Minimum Sum Set Cover:
Structures and Algorithm"* (`arXiv:2605.21920`), covering:

- `Papers.«arxiv-2605.21920».weighted_sum_ge_of_prefix_le_suffix_ge` (Proposition 2.4 /
  `lem:bettersort`, generalized without monotonicity of sequences),
- `Papers.«arxiv-2605.21920».isMinSumSetCover_tailOrdering` (Observation 2.1 / `lem:remaining`),
- `Papers.«arxiv-2605.21920».sumCoverCost_swap_lt` (Corollary 2.5 / `cor:switching`),
- `Papers.«arxiv-2605.21920».effCov_antitone_of_isMinSumSetCover` (Lemma 2.2 / `lem:fix position`),
- `Papers.«arxiv-2605.21920».size_le_tau_mul_effCov_zero` and
  `Papers.«arxiv-2605.21920».div_tau_le_effCov_zero` (Lemma 2.3 / `lem:initial`),
- `Papers.«arxiv-2605.21920».thm_mssc_rank_hypergraph_le`,
  `Papers.«arxiv-2605.21920».thm_mssc_rank_hypergraph_lt`,
  `Papers.«arxiv-2605.21920».thm_mssc_rank_hypergraph_strict_counterexample`, and
  `Papers.«arxiv-2605.21920».thm_mssc_rank_graph` (Theorem 1.1 / `thm:mssc-rank`, including the
  Case-1 counterexample at `|E(H)| = 2` for the strict inequality and sharp repairs).
-/

public section

namespace Papers.arxiv_2605_21920

open Finset
open scoped Hypergraph

section AbelSummation

/-- Abel summation identity in `ℤ` for weighted sums `∑ i, (i + 1) * d i`. -/
private theorem sum_weighted_int_eq_neg_partialSums {n : ℕ} (d : Fin n → ℤ)
    (hsum : ∑ i : Fin n, d i = 0) :
    ∑ i : Fin n, ((i.1 : ℤ) + 1) * d i =
      - ∑ k : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k.1), d i := by
  have h1 : ∀ i : Fin n, ((i.1 : ℤ) + 1) * d i =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 ≤ i.1), d i := by
    intro i
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter (fun k : Fin n => k.1 ≤ i.1)).card = i.1 + 1 := by
      have hbij : Finset.univ.filter (fun k : Fin n => k.1 ≤ i.1) =
          (Finset.range (i.1 + 1)).attach.image
            (fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) i.2⟩) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hk; exact ⟨k.1, by omega, rfl⟩
        · rintro ⟨a, ha, hka⟩
          have : a = k.1 := congrArg Fin.val hka
          omega
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        exact Subtype.ext (congrArg Fin.val hab)
    rw [hcard]
    push_cast
    ring
  calc ∑ i : Fin n, ((i.1 : ℤ) + 1) * d i
      = ∑ i : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 ≤ i.1), d i :=
        Finset.sum_congr rfl fun i _ => h1 i
    _ = ∑ i : Fin n, ∑ k : Fin n, if k.1 ≤ i.1 then d i else 0 :=
        Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
    _ = ∑ k : Fin n, ∑ i : Fin n, if k.1 ≤ i.1 then d i else 0 := Finset.sum_comm
    _ = ∑ k : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n => k.1 ≤ i.1), d i :=
        Finset.sum_congr rfl fun k _ => by rw [Finset.sum_filter]
    _ = ∑ k : Fin n, (- ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k.1), d i) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
          (p := fun i : Fin n => i.1 < k.1) (f := d)
        have hnot : Finset.univ.filter (fun i : Fin n => ¬ i.1 < k.1) =
            Finset.univ.filter (fun i : Fin n => k.1 ≤ i.1) := by
          ext i; simp
        rw [hnot, hsum] at hpart
        linarith
    _ = - ∑ k : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k.1), d i :=
        Finset.sum_neg_distrib _

/-- **Majorization inequality for weighted sums**: if every prefix sum of `a` is at least the
corresponding prefix sum of `b` and their total sums agree, then `∑ (i + 1) a_i ≤ ∑ (i + 1) b_i`. -/
theorem weighted_sum_le_of_prefix_sum_ge {n : ℕ} (a b : Fin n → ℕ)
    (hsum : ∑ i : Fin n, a i = ∑ i : Fin n, b i)
    (hpref : ∀ k : Fin n,
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k.1), b i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k.1), a i) :
    ∑ i : Fin n, (i.1 + 1) * a i ≤ ∑ i : Fin n, (i.1 + 1) * b i := by
  have hcast : (∑ i : Fin n, ((i.1 : ℤ) + 1) * (a i : ℤ)) ≤
      ∑ i : Fin n, ((i.1 : ℤ) + 1) * (b i : ℤ) := by
    let d : Fin n → ℤ := fun i => (b i : ℤ) - (a i : ℤ)
    have hdsum : ∑ i : Fin n, d i = 0 := by
      simp only [d, Finset.sum_sub_distrib]
      have : (∑ i : Fin n, (a i : ℤ)) = ∑ i : Fin n, (b i : ℤ) := by exact_mod_cast hsum
      linarith
    have hdiff : ∑ i : Fin n, ((i.1 : ℤ) + 1) * (b i : ℤ) -
        ∑ i : Fin n, ((i.1 : ℤ) + 1) * (a i : ℤ) =
        ∑ i : Fin n, ((i.1 : ℤ) + 1) * d i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [d]; ring
    have hnonneg : 0 ≤ ∑ i : Fin n, ((i.1 : ℤ) + 1) * d i := by
      rw [sum_weighted_int_eq_neg_partialSums d hdsum, neg_nonneg]
      refine Finset.sum_nonpos fun k _ => ?_
      simp only [d, Finset.sum_sub_distrib, sub_nonpos]
      exact_mod_cast hpref k
    linarith
  exact_mod_cast hcast

/-- **Proposition 2.4 (`lem:bettersort`)**: if `s` and `s'` have the same total sum, with
`s i ≤ s' i` for `i < t` and `s' i ≤ s i` for `t ≤ i`, then
`∑ (i + 1) * s' i ≤ ∑ (i + 1) * s i`, with equality if and only if `s = s'`.
Note that the proof requires neither monotonicity nor nonnegativity beyond `ℕ`. -/
theorem weighted_sum_ge_of_prefix_le_suffix_ge {n : ℕ} (s s' : Fin n → ℕ)
    (hsum : ∑ i : Fin n, s i = ∑ i : Fin n, s' i) (t : ℕ)
    (hle : ∀ i : Fin n, i.1 < t → s i ≤ s' i)
    (hge : ∀ i : Fin n, t ≤ i.1 → s' i ≤ s i) :
    ∑ i : Fin n, (i.1 + 1) * s' i ≤ ∑ i : Fin n, (i.1 + 1) * s i ∧
      (∑ i : Fin n, (i.1 + 1) * s' i = ∑ i : Fin n, (i.1 + 1) * s i ↔
        ∀ i : Fin n, s i = s' i) := by
  let d : Fin n → ℤ := fun i => (s i : ℤ) - (s' i : ℤ)
  have hdsum : ∑ i : Fin n, d i = 0 := by
    simp only [d, Finset.sum_sub_distrib]
    have : (∑ i : Fin n, (s i : ℤ)) = ∑ i : Fin n, (s' i : ℤ) := by exact_mod_cast hsum
    linarith
  have hDnonpos : ∀ k : Fin n,
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k.1), d i ≤ 0 := by
    intro k
    by_cases hkt : k.1 ≤ t
    · refine Finset.sum_nonpos fun i hi => ?_
      have hik : i.1 < t := lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hkt
      simp only [d, sub_nonpos]
      exact_mod_cast hle i hik
    · have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i : Fin n => i.1 < k.1) (f := d)
      rw [hdsum] at hpart
      have hsuf : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.1 < k.1), d i := by
        refine Finset.sum_nonneg fun i hi => ?_
        have hik : t ≤ i.1 := by have := (Finset.mem_filter.mp hi).2; omega
        simp only [d, sub_nonneg]
        exact_mod_cast hge i hik
      linarith
  have hdiff_eq : (∑ i : Fin n, ((i.1 : ℤ) + 1) * (s i : ℤ)) -
      ∑ i : Fin n, ((i.1 : ℤ) + 1) * (s' i : ℤ) =
      - ∑ k : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k.1), d i := by
    rw [← sum_weighted_int_eq_neg_partialSums d hdsum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [d]; ring
  have hmain_int : (∑ i : Fin n, ((i.1 : ℤ) + 1) * (s' i : ℤ)) ≤
      ∑ i : Fin n, ((i.1 : ℤ) + 1) * (s i : ℤ) := by
    have hnonpos : ∑ k : Fin n,
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k.1), d i ≤ 0 :=
      Finset.sum_nonpos fun k _ => hDnonpos k
    linarith
  refine ⟨by exact_mod_cast hmain_int, ?_⟩
  constructor
  · intro heq
    have heq_int : (∑ i : Fin n, ((i.1 : ℤ) + 1) * (s' i : ℤ)) =
        ∑ i : Fin n, ((i.1 : ℤ) + 1) * (s i : ℤ) := by exact_mod_cast heq
    have hsumD : ∑ k : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k.1), d i = 0 := by
      linarith
    have hDzero : ∀ k : Fin n,
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k.1), d i = 0 := by
      intro k
      have hneg_zero : ∑ j : Fin n,
          (- ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < j.1), d i) = 0 := by
        rw [Finset.sum_neg_distrib, hsumD, neg_zero]
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => neg_nonneg.mpr (hDnonpos j))).mp hneg_zero k (Finset.mem_univ k)
      linarith
    have hdzero : ∀ i : Fin n, d i = 0 := by
      intro i
      by_cases hi : i.1 + 1 < n
      · have h1 := hDzero i
        have h2 := hDzero ⟨i.1 + 1, hi⟩
        have hfilt : Finset.univ.filter (fun j : Fin n => j.1 < i.1 + 1) =
            insert i (Finset.univ.filter (fun j : Fin n => j.1 < i.1)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : i ∉ Finset.univ.filter (fun j : Fin n => j.1 < i.1) := by simp
        rw [hfilt, Finset.sum_insert hnotmem, h1, add_zero] at h2
        exact h2
      · have hfilt : Finset.univ =
            insert i (Finset.univ.filter (fun j : Fin n => j.1 < i.1)) := by
          ext j
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff,
            true_iff]
          have := j.2
          omega
        have hnotmem : i ∉ Finset.univ.filter (fun j : Fin n => j.1 < i.1) := by simp
        have h1 := hDzero i
        rw [hfilt, Finset.sum_insert hnotmem, h1, add_zero] at hdsum
        exact hdsum
    intro i
    have hdi := hdzero i
    simp only [d] at hdi
    omega
  · intro hall
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hall i]

/-- Strict form of Proposition 2.4 (`lem:bettersort`): if at least one inequality is strict,
then `∑ (i + 1) * s' i < ∑ (i + 1) * s i`. -/
theorem weighted_sum_gt_of_prefix_le_suffix_ge_of_ne {n : ℕ} (s s' : Fin n → ℕ)
    (hsum : ∑ i : Fin n, s i = ∑ i : Fin n, s' i) (t : ℕ)
    (hle : ∀ i : Fin n, i.1 < t → s i ≤ s' i)
    (hge : ∀ i : Fin n, t ≤ i.1 → s' i ≤ s i)
    (hne : ∃ i : Fin n, s i ≠ s' i) :
    ∑ i : Fin n, (i.1 + 1) * s' i < ∑ i : Fin n, (i.1 + 1) * s i := by
  have ⟨h1, h2⟩ := weighted_sum_ge_of_prefix_le_suffix_ge s s' hsum t hle hge
  refine lt_of_le_of_ne h1 fun heq => ?_
  obtain ⟨i, hi⟩ := hne
  exact hi (h2.mp heq i)

end AbelSummation

section StructuralLemmas

variable {V : Type*}

/-- **Observation 2.1 (`lem:remaining`)**: every suffix of a minimum sum set cover `σ` of `H` is
a minimum sum set cover of the remaining subhypergraph `H - {v_1, ..., v_k}`. -/
theorem isMinSumSetCover_tailOrdering {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) {σ : VertexOrdering H} (hσ : IsMinSumSetCover H σ)
    {k : ℕ} (hk : k ≤ H.order) :
    IsMinSumSetCover (deleteVertices H (prefixSet H σ k)) (tailOrdering hV σ hk) := by
  rw [isMinSumSetCover_iff_le]
  intro τ
  have hle := hσ.le (concatTailOrdering hV σ hk τ)
  rw [sumCoverCost_split hV hne σ hk, sumCoverCost_concatTailOrdering hV hne σ hk τ] at hle
  omega

/-- **Corollary 2.5 (`cor:switching`)**: swapping two positions `p < q` in `σ` strictly reduces
total cost if `r_{σ'}(p) > r_σ(p)` and `r_{σ'}(i) ≤ r_σ(i)` for all `p < i ≤ q`. -/
theorem sumCoverCost_swap_lt {H : Hypergraph V} (hV : V(H).Finite) (hne : H.HasNonemptyEdges)
    (σ : VertexOrdering H) {p q : Fin H.order} (hpq : p < q)
    (hgt : effCov H σ p < effCov H (σ.trans (Equiv.swap p q)) p)
    (hle : ∀ i : Fin H.order, p < i → i ≤ q →
      effCov H (σ.trans (Equiv.swap p q)) i ≤ effCov H σ i) :
    sumCoverCost H (σ.trans (Equiv.swap p q)) < sumCoverCost H σ := by
  set σ' := σ.trans (Equiv.swap p q)
  have heq_lt : ∀ i : Fin H.order, i < p → effCov H σ' i = effCov H σ i := by
    intro i hi
    rw [effCov_eq_ncard_coveredAt, effCov_eq_ncard_coveredAt]
    congr 1
    ext e
    rw [mem_coveredAt_iff hne σ', mem_coveredAt_iff hne σ]
    have hsymm : ∀ j : Fin H.order, j < p → (σ'.symm j : V) = (σ.symm j : V) := by
      intro j hj
      have hjp : j ≠ p := ne_of_lt hj
      have hjq : j ≠ q := ne_of_lt (lt_trans hj hpq)
      simp [σ', Equiv.swap_apply_of_ne_of_ne hjp hjq]
    rw [hsymm i hi]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    refine forall_congr' fun j => imp_congr_right fun hj => ?_
    rw [hsymm j (lt_trans hj hi)]
  have heq_gt : ∀ i : Fin H.order, q < i → effCov H σ' i = effCov H σ i := by
    intro i hi
    rw [effCov_eq_ncard_coveredAt, effCov_eq_ncard_coveredAt]
    congr 1
    ext e
    rw [mem_coveredAt_iff hne σ', mem_coveredAt_iff hne σ]
    have hip : i ≠ p := ne_of_gt (lt_trans hpq hi)
    have hiq : i ≠ q := ne_of_gt hi
    have hsymm_i : (σ'.symm i : V) = (σ.symm i : V) := by
      simp [σ', Equiv.swap_apply_of_ne_of_ne hip hiq]
    rw [hsymm_i]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · intro h j hj hje
      by_cases hjp : j = p
      · subst hjp
        have := h q hi
        simp only [σ', Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_right] at this
        exact this hje
      · by_cases hjq : j = q
        · subst hjq
          have := h p (lt_trans hpq hi)
          simp only [σ', Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_left] at this
          exact this hje
        · have := h j hj
          simp only [σ', Equiv.symm_trans_apply, Equiv.symm_swap,
            Equiv.swap_apply_of_ne_of_ne hjp hjq] at this
          exact this hje
    · intro h j hj hje
      by_cases hjp : j = p
      · subst hjp
        simp only [σ', Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_left] at hje
        exact h q hi hje
      · by_cases hjq : j = q
        · subst hjq
          simp only [σ', Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_right] at hje
          exact h p (lt_trans hpq hi) hje
        · simp only [σ', Equiv.symm_trans_apply, Equiv.symm_swap,
            Equiv.swap_apply_of_ne_of_ne hjp hjq] at hje
          exact h j hj hje
  rw [sumCoverCost_eq_sum_effCov, sumCoverCost_eq_sum_effCov]
  refine weighted_sum_gt_of_prefix_le_suffix_ge_of_ne (effCov H σ) (effCov H σ') ?_ (p.1 + 1)
    ?_ ?_ ⟨p, ne_of_lt hgt⟩
  · rw [sum_effCov_eq_size hV hne σ, sum_effCov_eq_size hV hne σ']
  · intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
    · rw [heq_lt i hlt]
    · have : i = p := Fin.ext heq
      subst this
      exact le_of_lt hgt
  · intro i hi
    have hpi : p < i := hi
    by_cases hiq : i ≤ q
    · exact hle i hpi hiq
    · rw [heq_gt i (lt_of_not_ge hiq)]

/-- Helper for Lemma 2.2: in any optimal solution, `r_σ(0) ≥ r_σ(1)`. -/
private theorem effCov_one_le_effCov_zero {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) {σ : VertexOrdering H} (hσ : IsMinSumSetCover H σ)
    (h1 : 1 < H.order) :
    effCov H σ ⟨1, h1⟩ ≤ effCov H σ ⟨0, lt_trans Nat.zero_lt_one h1⟩ := by
  have h0 : 0 < H.order := lt_trans Nat.zero_lt_one h1
  set p0 : Fin H.order := ⟨0, h0⟩
  set p1 : Fin H.order := ⟨1, h1⟩
  set σ' := σ.trans (Equiv.swap p0 p1)
  have hEfin := H.finite_edgeSet_of_finite_vertexSet hV
  set u : V := (σ.symm p0 : V)
  set v : V := (σ.symm p1 : V)
  set A : Set (Set V) := { e ∈ E(H) | u ∈ e ∧ v ∉ e }
  set B : Set (Set V) := { e ∈ E(H) | v ∈ e ∧ u ∉ e }
  set C : Set (Set V) := { e ∈ E(H) | u ∈ e ∧ v ∈ e }
  have hcov0 : coveredAt H σ p0 = A ∪ C := by
    ext e
    rw [mem_coveredAt_iff hne σ]
    simp only [A, C, u, v, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨he, hu, -⟩
      by_cases hv : (σ.symm p1 : V) ∈ e
      · exact Or.inr ⟨he, hu, hv⟩
      · exact Or.inl ⟨he, hu, hv⟩
    · rintro (⟨he, hu, -⟩ | ⟨he, hu, -⟩)
      · exact ⟨he, hu, fun j hj => absurd hj (Nat.not_lt_zero j.1)⟩
      · exact ⟨he, hu, fun j hj => absurd hj (Nat.not_lt_zero j.1)⟩
  have hcov1 : coveredAt H σ p1 = B := by
    ext e
    rw [mem_coveredAt_iff hne σ]
    simp only [B, u, v, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨he, hv, hmin⟩
      exact ⟨he, hv, hmin p0 (show p0 < p1 from Nat.zero_lt_one)⟩
    · rintro ⟨he, hv, hu⟩
      refine ⟨he, hv, fun j hj => ?_⟩
      have hj_val : j.1 < 1 := hj
      have hj0 : j = p0 := Fin.ext (by dsimp [p0]; omega)
      exact hj0 ▸ hu
  have hcov0' : coveredAt H σ' p0 = B ∪ C := by
    ext e
    rw [mem_coveredAt_iff hne σ']
    have hs0 : (σ'.symm p0 : V) = v := by simp [σ', v]
    rw [hs0]
    simp only [B, C, u, v, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨he, hv, -⟩
      by_cases hu : (σ.symm p0 : V) ∈ e
      · exact Or.inr ⟨he, hu, hv⟩
      · exact Or.inl ⟨he, hv, hu⟩
    · rintro (⟨he, hv, -⟩ | ⟨he, -, hv⟩)
      · exact ⟨he, hv, fun j hj => absurd hj (Nat.not_lt_zero j.1)⟩
      · exact ⟨he, hv, fun j hj => absurd hj (Nat.not_lt_zero j.1)⟩
  have hcov1' : coveredAt H σ' p1 = A := by
    ext e
    rw [mem_coveredAt_iff hne σ']
    have hs0 : (σ'.symm p0 : V) = v := by simp [σ', v]
    have hs1 : (σ'.symm p1 : V) = u := by simp [σ', u]
    rw [hs1]
    simp only [A, u, v, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨he, hu, hmin⟩
      have := hmin p0 (show p0 < p1 from Nat.zero_lt_one)
      rw [hs0] at this
      exact ⟨he, hu, this⟩
    · rintro ⟨he, hu, hv⟩
      refine ⟨he, hu, fun j hj => ?_⟩
      have hj_val : j.1 < 1 := hj
      have hj0 : j = p0 := Fin.ext (by dsimp [p0]; omega)
      rw [hj0, hs0]
      exact hv
  have hdisjAC : Disjoint A C := Set.disjoint_left.mpr fun _ hA hC => hA.2.2 hC.2.2
  have hdisjBC : Disjoint B C := Set.disjoint_left.mpr fun _ hB hC => hB.2.2 hC.2.1
  have hAfin : A.Finite := hEfin.subset fun _ h => h.1
  have hBfin : B.Finite := hEfin.subset fun _ h => h.1
  have hCfin : C.Finite := hEfin.subset fun _ h => h.1
  have hr0 : effCov H σ p0 = A.ncard + C.ncard := by
    rw [effCov_eq_ncard_coveredAt, hcov0, Set.ncard_union_eq hdisjAC hAfin hCfin]
  have hr1 : effCov H σ p1 = B.ncard := by rw [effCov_eq_ncard_coveredAt, hcov1]
  have hr0' : effCov H σ' p0 = B.ncard + C.ncard := by
    rw [effCov_eq_ncard_coveredAt, hcov0', Set.ncard_union_eq hdisjBC hBfin hCfin]
  have hr1' : effCov H σ' p1 = A.ncard := by rw [effCov_eq_ncard_coveredAt, hcov1']
  by_contra hlt
  push Not at hlt
  have hlt_p : effCov H σ p0 < effCov H σ p1 := hlt
  have hBA : A.ncard < B.ncard := by omega
  have hswap := sumCoverCost_swap_lt hV hne σ (p := p0) (q := p1) Nat.zero_lt_one
    (show effCov H σ p0 < effCov H σ' p0 by omega)
    (fun i hpi hiq => by
      have hi1 : i = p1 := Fin.ext (by
        have h1' : 0 < i.1 := hpi
        have h2' : i.1 ≤ 1 := hiq
        dsimp [p1]; omega)
      subst hi1
      change effCov H σ' p1 ≤ effCov H σ p1
      omega)
  exact absurd (hσ.le σ') (not_le_of_gt hswap)

/-- **Lemma 2.2 (`lem:fix position`)**: in any optimal solution `σ` of `H`, the effective
coverage sequence `r_σ(0) ≥ r_σ(1) ≥ ...` is non-increasing. -/
theorem effCov_antitone_of_isMinSumSetCover {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) {σ : VertexOrdering H} (hσ : IsMinSumSetCover H σ) :
    Antitone (effCov H σ) := by
  have hstep : ∀ (k : ℕ) (hk1 : k + 1 < H.order),
      effCov H σ ⟨k + 1, hk1⟩ ≤ effCov H σ ⟨k, lt_trans (Nat.lt_succ_self k) hk1⟩ := by
    intro k hk1
    have hk : k ≤ H.order := by omega
    have htail := isMinSumSetCover_tailOrdering hV hne hσ hk
    have hord := deletePrefix_order hV σ hk
    have h1 : 1 < (deleteVertices H (prefixSet H σ k)).order := by omega
    have h01 := effCov_one_le_effCov_zero (deleteVertices_finite_vertexSet hV _)
      (deleteVertices_hasNonemptyEdges hne _) htail h1
    have he0 := effCov_tailOrdering hV hne σ hk ⟨0, lt_trans Nat.zero_lt_one h1⟩
    have he1 := effCov_tailOrdering hV hne σ hk ⟨1, h1⟩
    have hfin0 : (⟨k + 0, by omega⟩ : Fin H.order) = ⟨k, by omega⟩ := Fin.ext (by simp)
    have hfin1 : (⟨k + 1, by omega⟩ : Fin H.order) = ⟨k + 1, hk1⟩ := Fin.ext rfl
    rw [hfin0] at he0
    rw [hfin1] at he1
    omega
  intro i j hij
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show i.1 ≤ j.1 from hij)
  clear hij
  induction d generalizing j with
  | zero =>
    have : i = j := Fin.ext (by omega)
    subst this
    exact le_rfl
  | succ d ih =>
    have hj_prev : i.1 + d < H.order := by have := j.2; omega
    have hle1 : effCov H σ ⟨i.1 + d, hj_prev⟩ ≤ effCov H σ i :=
      ih (j := ⟨i.1 + d, hj_prev⟩) rfl
    have hle2 := hstep (i.1 + d) (by have := j.2; omega)
    have hfin : (⟨i.1 + d + 1, by have := j.2; omega⟩ : Fin H.order) = j :=
      Fin.ext (by dsimp; omega)
    rw [hfin] at hle2
    exact le_trans hle2 hle1

/-- Build a greedy ordering of a subset `T ⊆ V(H)`, placing `T` in the first `T.ncard` positions
in non-increasing effective coverage order, followed by `V(H) \ T` with effective coverage `0`. -/
private theorem exists_greedy_ordering_of_cover {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) {T : Set V} (hTV : T ⊆ V(H)) (hTcov : H.IsVertexCover T) :
    ∃ π : VertexOrdering H,
      (∀ i : Fin H.order, i.1 < T.ncard → (π.symm i : V) ∈ T) ∧
      (∀ i j : Fin H.order, i ≤ j → j.1 < T.ncard → effCov H π j ≤ effCov H π i) ∧
      (∀ i : Fin H.order, T.ncard ≤ i.1 → effCov H π i = 0) := by
  classical
  suffices hgen : ∀ (m : ℕ) (H' : Hypergraph V), V(H').Finite → H'.HasNonemptyEdges →
      ∀ (S : Set V), S ⊆ V(H') → H'.IsVertexCover S → S.ncard = m →
      ∃ π : VertexOrdering H',
        (∀ i : Fin H'.order, i.1 < m → (π.symm i : V) ∈ S) ∧
        (∀ i j : Fin H'.order, i ≤ j → j.1 < m → effCov H' π j ≤ effCov H' π i) ∧
        (∀ i : Fin H'.order, m ≤ i.1 → effCov H' π i = 0) from
    hgen T.ncard H hV hne T hTV hTcov rfl
  intro m
  induction m with
  | zero =>
    intro H' hV' hne' S hSV hScov hScard
    obtain ⟨π⟩ := nonempty_vertexOrdering hV'
    refine ⟨π, fun _ hi => absurd hi (Nat.not_lt_zero _),
      fun _ _ _ hj => absurd hj (Nat.not_lt_zero _), fun i _ => ?_⟩
    have hSempty : S = ∅ := (Set.ncard_eq_zero (hV'.subset hSV)).mp hScard
    have hEempty : E(H') = ∅ := by
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      intro he
      obtain ⟨x, -, hxS⟩ := hScov e he
      rw [hSempty] at hxS
      exact hxS
    rw [effCov_eq_ncard_coveredAt, Set.ncard_eq_zero
      ((H'.finite_edgeSet_of_finite_vertexSet hV').subset (coveredAt_subset_edgeSet H' π i))]
    ext e
    rw [mem_coveredAt_iff hne' π]
    simp [hEempty]
  | succ m ih =>
    intro H' hV' hne' S hSV hScov hScard
    have hSf : S.Finite := hV'.subset hSV
    have hSne : S.Nonempty := (Set.ncard_pos hSf).mp (by omega)
    have hFinS : hSf.toFinset.Nonempty := hSf.toFinset_nonempty.mpr hSne
    obtain ⟨v₀, hv₀_mem, hv₀_max⟩ := Finset.exists_max_image hSf.toFinset H'.degree hFinS
    have hv₀S : v₀ ∈ S := (Set.Finite.mem_toFinset hSf).mp hv₀_mem
    have hv₀V : v₀ ∈ V(H') := hSV hv₀S
    have hord_pos : 0 < H'.order := by
      rw [Hypergraph.order_def]
      exact (Set.ncard_pos hV').mpr ⟨v₀, hv₀V⟩
    obtain ⟨σ₀⟩ := nonempty_vertexOrdering hV'
    set σ1 : VertexOrdering H' :=
      σ₀.trans (Equiv.swap (σ₀ ⟨v₀, hv₀V⟩) ⟨0, hord_pos⟩)
    have hσ1_zero : (σ1.symm ⟨0, hord_pos⟩ : V) = v₀ := by
      simp [σ1]
    have hpref1 : prefixSet H' σ1 1 = {v₀} := by
      rw [prefixSet_one H' σ1 hord_pos, hσ1_zero]
    set H1 := deleteVertices H' (prefixSet H' σ1 1)
    set S1 := S \ {v₀}
    have hS1sub : S1 ⊆ V(H1) := by
      intro x hx
      rw [deleteVertices_vertexSet, hpref1]
      exact ⟨hSV hx.1, hx.2⟩
    have hS1cov : H1.IsVertexCover S1 := by
      intro e he
      rw [mem_deleteVertices_edgeSet_iff, hpref1] at he
      obtain ⟨x, hxe, hxS⟩ := hScov e he.1
      have hxv : x ≠ v₀ := fun h => Set.disjoint_left.mp he.2 (h ▸ hxe) rfl
      exact ⟨x, hxe, hxS, hxv⟩
    have hS1card : S1.ncard = m := by
      have hsub_s : {v₀} ⊆ S := Set.singleton_subset_iff.mpr hv₀S
      rw [show S1 = S \ {v₀} from rfl, Set.ncard_sdiff hsub_s (Set.finite_singleton v₀),
        Set.ncard_singleton, hScard]
      simp
    obtain ⟨τ, hτ_mem, hτ_anti, hτ_zero⟩ := ih H1 (deleteVertices_finite_vertexSet hV' _)
      (deleteVertices_hasNonemptyEdges hne' _) S1 hS1sub hS1cov hS1card
    have hk1 : 1 ≤ H'.order := hord_pos
    have hord1 : H1.order = H'.order - 1 := deletePrefix_order hV' σ1 hk1
    set π := concatTailOrdering hV' σ1 hk1 τ
    refine ⟨π, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = ⟨0, hord_pos⟩ := Fin.ext hi0
        rw [hi_eq, concatTailOrdering_symm_lt hV' σ1 hk1 τ Nat.zero_lt_one, hσ1_zero]
        exact hv₀S
      · have hi1 : 1 ≤ i.1 := by omega
        rw [concatTailOrdering_symm_ge hV' σ1 hk1 τ hi1]
        exact (hτ_mem ⟨i.1 - 1, by have := i.2; omega⟩ (by dsimp; omega)).1
    · intro i j hij hj
      by_cases hi0 : i.1 = 0
      · by_cases hj0 : j.1 = 0
        · have : i = j := Fin.ext (by omega)
          subst this; exact le_rfl
        · have hi_eq : i = ⟨0, hord_pos⟩ := Fin.ext hi0
          rw [hi_eq]
          have hcov0 : effCov H' π ⟨0, hord_pos⟩ = H'.degree v₀ := by
            rw [effCov_concatTailOrdering_lt hV' hne' σ1 hk1 τ Nat.zero_lt_one,
              effCov_zero_eq_degree hne' σ1 hord_pos, hσ1_zero]
          set j' : Fin H1.order := ⟨j.1 - 1, by have := j.2; omega⟩
          have hj_eq : (⟨1 + j'.1, by have := j'.2; omega⟩ : Fin H'.order) = j :=
            Fin.ext (by dsimp [j']; omega)
          have hcovj : effCov H' π j = effCov H1 τ j' := by
            have := effCov_concatTailOrdering_ge hV' hne' σ1 hk1 τ j'
            rwa [hj_eq] at this
          rw [hcov0, hcovj]
          have hdeg_le : effCov H1 τ j' ≤ H1.degree (τ.symm j') :=
            effCov_le_degree (deleteVertices_finite_vertexSet hV' _)
              (deleteVertices_hasNonemptyEdges hne' _) τ j'
          have hsub_deg : H1.degree (τ.symm j') ≤ H'.degree (τ.symm j') := by
            rw [Hypergraph.degree_def, Hypergraph.degree_def]
            refine Set.ncard_le_ncard ?_ (H'.finite_incEdges hV' _)
            intro e he
            exact ⟨(mem_deleteVertices_edgeSet_iff.mp he.1).1, he.2⟩
          have hjS : (τ.symm j' : V) ∈ S := (hτ_mem j' (by dsimp [j']; omega)).1
          have hmax := hv₀_max (τ.symm j' : V) ((Set.Finite.mem_toFinset hSf).mpr hjS)
          exact le_trans (le_trans hdeg_le hsub_deg) hmax
      · set i' : Fin H1.order := ⟨i.1 - 1, by have := i.2; omega⟩
        set j' : Fin H1.order := ⟨j.1 - 1, by have := j.2; omega⟩
        have hi_eq : (⟨1 + i'.1, by have := i'.2; omega⟩ : Fin H'.order) = i :=
          Fin.ext (by dsimp [i']; omega)
        have hj_eq : (⟨1 + j'.1, by have := j'.2; omega⟩ : Fin H'.order) = j :=
          Fin.ext (by dsimp [j']; omega)
        have hcovi := effCov_concatTailOrdering_ge hV' hne' σ1 hk1 τ i'
        have hcovj := effCov_concatTailOrdering_ge hV' hne' σ1 hk1 τ j'
        rw [hi_eq] at hcovi; rw [hj_eq] at hcovj
        rw [hcovi, hcovj]
        exact hτ_anti i' j' (by change i.1 - 1 ≤ j.1 - 1; omega) (by dsimp [j']; omega)
    · intro i hi
      set i' : Fin H1.order := ⟨i.1 - 1, by have := i.2; omega⟩
      have hi_eq : (⟨1 + i'.1, by have := i'.2; omega⟩ : Fin H'.order) = i :=
        Fin.ext (by dsimp [i']; omega)
      have hcovi := effCov_concatTailOrdering_ge hV' hne' σ1 hk1 τ i'
      rw [hi_eq] at hcovi
      rw [hcovi]
      exact hτ_zero i' (by dsimp [i']; omega)

/-- Majorization property of the balanced sequence of length `t` summing to `m`: any non-increasing
sequence of length `t` summing to `m` has prefix sums at least those of the balanced sequence. -/
private theorem prefix_sum_balanced_le {n t m : ℕ} (ht : 0 < t) (htn : t ≤ n) (x : Fin n → ℕ)
    (hanti : ∀ i j : Fin n, i ≤ j → j.1 < t → x j ≤ x i)
    (hzero : ∀ i : Fin n, t ≤ i.1 → x i = 0)
    (hsum : ∑ i : Fin n, x i = m) :
    let q := m / t
    let a := m % t
    let b : Fin n → ℕ := fun i => if i.1 < a then q + 1 else if i.1 < t then q else 0
    (∑ i : Fin n, b i = m) ∧
    ∀ k : Fin n,
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k.1), b i ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k.1), x i := by
  intro q a b
  have ha : a < t := Nat.mod_lt m ht
  have hdiv : q * t + a = m := by
    dsimp only [q, a]
    have := Nat.div_add_mod m t
    have hcomm : t * (m / t) = (m / t) * t := mul_comm t (m / t)
    omega
  have hcard_lt : ∀ c ≤ n, (Finset.univ.filter (fun i : Fin n => i.1 < c)).card = c := by
    intro c hc
    have hbij : Finset.univ.filter (fun i : Fin n => i.1 < c) =
        (Finset.range c).attach.image
          (fun y => ⟨y.1, lt_of_lt_of_le (Finset.mem_range.mp y.2) hc⟩) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      constructor
      · intro hi; exact ⟨i.1, hi, rfl⟩
      · rintro ⟨y, hy, hyi⟩
        have : y = i.1 := congrArg Fin.val hyi
        omega
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro u v huv; exact Subtype.ext (congrArg Fin.val huv)
  have hsum_b_pref : ∀ c ≤ t,
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < c), b i =
        c * q + min c a := by
    intro c hc
    have hsplit := Finset.sum_filter_add_sum_filter_not
      (s := Finset.univ.filter (fun i : Fin n => i.1 < c))
      (p := fun i : Fin n => i.1 < a) (f := b)
    have hf1 : (Finset.univ.filter (fun i : Fin n => i.1 < c)).filter (fun i => i.1 < a) =
        Finset.univ.filter (fun i : Fin n => i.1 < min c a) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_min_iff]
    have hs1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < min c a), b i =
        min c a * (q + 1) := by
      have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < min c a), b i =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin n => i.1 < min c a), (q + 1) :=
        Finset.sum_congr rfl fun i hi => by
          have := (Finset.mem_filter.mp hi).2
          simp only [b, lt_min_iff.mp this |>.2, ↓reduceIte]
      rw [hcongr, Finset.sum_const, smul_eq_mul, hcard_lt (min c a) (by omega)]
    have hf2_card : ((Finset.univ.filter (fun i : Fin n => i.1 < c)).filter
        (fun i => ¬ i.1 < a)).card = c - min c a := by
      have hpart := Finset.card_filter_add_card_filter_not (p := fun i : Fin n => i.1 < a)
        (s := Finset.univ.filter (fun i : Fin n => i.1 < c))
      rw [hf1, hcard_lt c (le_trans hc htn), hcard_lt (min c a) (by omega)] at hpart
      omega
    have hs2 : ∑ i ∈ (Finset.univ.filter (fun i : Fin n => i.1 < c)).filter
        (fun i => ¬ i.1 < a), b i = (c - min c a) * q := by
      have hcongr : ∑ i ∈ (Finset.univ.filter (fun i : Fin n => i.1 < c)).filter
          (fun i => ¬ i.1 < a), b i =
          ∑ _i ∈ (Finset.univ.filter (fun i : Fin n => i.1 < c)).filter
            (fun i => ¬ i.1 < a), q :=
        Finset.sum_congr rfl fun i hi => by
          have hi1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          have hi2 := (Finset.mem_filter.mp hi).2
          have hit : i.1 < t := lt_of_lt_of_le hi1 hc
          simp only [b, hi2, ↓reduceIte, hit]
      rw [hcongr, Finset.sum_const, smul_eq_mul, hf2_card]
    rw [hf1, hs1, hs2] at hsplit
    have hmin_le : min c a ≤ c := min_le_left c a
    zify [hmin_le] at hsplit ⊢
    linarith
  have hsum_b : ∑ i : Fin n, b i = m := by
    have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n => i.1 < t) (f := b)
    have hzero_b : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.1 < t), b i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hnot := (Finset.mem_filter.mp hi).2
        have hna : ¬ i.1 < a := by omega
        simp [b, hnot, hna]
    rw [hsum_b_pref t le_rfl, min_eq_right (le_of_lt ha), hzero_b, add_zero] at hpart
    have hcomm : t * q = q * t := mul_comm t q
    omega
  refine ⟨hsum_b, fun k => ?_⟩
  by_cases hkt : t ≤ k.1
  · have hrest_x : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.1 < k.1), x i = 0 :=
      Finset.sum_eq_zero fun i hi => hzero i (by have := (Finset.mem_filter.mp hi).2; omega)
    have hrest_b : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.1 < k.1), b i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have := (Finset.mem_filter.mp hi).2
        have hnt : ¬ i.1 < t := by omega
        have hna : ¬ i.1 < a := by omega
        simp [b, hnt, hna]
    have hpx := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n => i.1 < k.1) (f := x)
    have hpb := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n => i.1 < k.1) (f := b)
    omega
  · push Not at hkt
    rw [hsum_b_pref k.1 (le_of_lt hkt)]
    by_contra hlt
    push Not at hlt
    have hcard_mid : (Finset.univ.filter (fun i : Fin n => k.1 ≤ i.1 ∧ i.1 < t)).card =
        t - k.1 := by
      have hpart := Finset.card_filter_add_card_filter_not (p := fun i : Fin n => i.1 < k.1)
        (s := Finset.univ.filter (fun i : Fin n => i.1 < t))
      have h1 : (Finset.univ.filter (fun i : Fin n => i.1 < t)).filter
          (fun i : Fin n => i.1 < k.1) = Finset.univ.filter (fun i : Fin n => i.1 < k.1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have h2 : (Finset.univ.filter (fun i : Fin n => i.1 < t)).filter
          (fun i : Fin n => ¬ i.1 < k.1) =
          Finset.univ.filter (fun i : Fin n => k.1 ≤ i.1 ∧ i.1 < t) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [h1, h2, hcard_lt t htn, hcard_lt k.1 (le_of_lt k.2)] at hpart
      omega
    have htot : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k.1), x i +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => k.1 ≤ i.1 ∧ i.1 < t), x i = m := by
      have h1 := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i : Fin n => i.1 < t) (f := x)
      have hz : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.1 < t), x i = 0 :=
        Finset.sum_eq_zero fun i hi => hzero i (by have := (Finset.mem_filter.mp hi).2; omega)
      rw [hz, add_zero, hsum] at h1
      have h2 := Finset.sum_filter_add_sum_filter_not
        (s := Finset.univ.filter (fun i : Fin n => i.1 < t))
        (p := fun i : Fin n => i.1 < k.1) (f := x)
      have hf1 : (Finset.univ.filter (fun i : Fin n => i.1 < t)).filter
          (fun i : Fin n => i.1 < k.1) = Finset.univ.filter (fun i : Fin n => i.1 < k.1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hf2 : (Finset.univ.filter (fun i : Fin n => i.1 < t)).filter
          (fun i : Fin n => ¬ i.1 < k.1) =
          Finset.univ.filter (fun i : Fin n => k.1 ≤ i.1 ∧ i.1 < t) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hf1, hf2, h1] at h2
      exact h2
    have hmul : k.1 * q + (t - k.1) * q = q * t := by
      have : k.1 + (t - k.1) = t := by omega
      calc k.1 * q + (t - k.1) * q = (k.1 + (t - k.1)) * q := by ring
        _ = t * q := by rw [this]
        _ = q * t := mul_comm t q
    by_cases hka : k.1 ≤ a
    · rw [min_eq_left hka] at hlt
      have hkpos : 0 < k.1 := by
        by_contra h0
        have : k.1 = 0 := by omega
        simp [this] at hlt
      have hxk_le : x ⟨k.1 - 1, by omega⟩ ≤ q := by
        by_contra hgt
        push Not at hgt
        have hge : ∑ _i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k.1), (q + 1) ≤
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k.1), x i :=
          Finset.sum_le_sum fun i hi => by
            have hik := (Finset.mem_filter.mp hi).2
            exact le_trans hgt (hanti i ⟨k.1 - 1, by omega⟩ (by change i.1 ≤ k.1 - 1; omega)
              (by dsimp; omega))
        rw [Finset.sum_const, smul_eq_mul, hcard_lt k.1 (le_of_lt k.2)] at hge
        have : k.1 * (q + 1) = k.1 * q + k.1 := by ring
        omega
      have hsuf_le : ∑ i ∈ Finset.univ.filter (fun i : Fin n => k.1 ≤ i.1 ∧ i.1 < t), x i ≤
          (t - k.1) * q := by
        have hle1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => k.1 ≤ i.1 ∧ i.1 < t), x i ≤
            ∑ _i ∈ Finset.univ.filter (fun i : Fin n => k.1 ≤ i.1 ∧ i.1 < t), q :=
          Finset.sum_le_sum fun i hi => by
            have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
            exact le_trans (hanti ⟨k.1 - 1, by omega⟩ i (by change k.1 - 1 ≤ i.1; omega) h2) hxk_le
        rw [Finset.sum_const, smul_eq_mul, hcard_mid] at hle1
        exact hle1
      omega
    · push Not at hka
      rw [min_eq_right (le_of_lt hka)] at hlt
      have hxk_ge : q + 1 ≤ x k := by
        by_contra hle
        push Not at hle
        have hsuf_le : ∑ i ∈ Finset.univ.filter (fun i : Fin n => k.1 ≤ i.1 ∧ i.1 < t), x i ≤
            (t - k.1) * q := by
          have hle1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => k.1 ≤ i.1 ∧ i.1 < t), x i ≤
              ∑ _i ∈ Finset.univ.filter (fun i : Fin n => k.1 ≤ i.1 ∧ i.1 < t), q :=
            Finset.sum_le_sum fun i hi => by
              have ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
              exact le_trans (hanti k i h1 h2) (by omega)
          rw [Finset.sum_const, smul_eq_mul, hcard_mid] at hle1
          exact hle1
        omega
      have hpref_ge : k.1 * (q + 1) ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k.1), x i := by
        have hle1 : ∑ _i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k.1), (q + 1) ≤
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k.1), x i :=
          Finset.sum_le_sum fun i hi => by
            have hik := (Finset.mem_filter.mp hi).2
            exact le_trans hxk_ge (hanti i k (le_of_lt hik) hkt)
        rw [Finset.sum_const, smul_eq_mul, hcard_lt k.1 (le_of_lt k.2)] at hle1
        exact hle1
      have : k.1 * (q + 1) = k.1 * q + k.1 := by ring
      omega

/-- **Lemma 2.3 (`lem:initial`, multiplicative form)**: in any optimal solution `σ` of a finite
hypergraph `H` with nonempty edges, `|E(H)| ≤ τ(H) * r_σ(0)`. -/
theorem size_le_tau_mul_effCov_zero {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) {σ : VertexOrdering H} (hσ : IsMinSumSetCover H σ)
    (h0 : 0 < H.order) :
    H.size ≤ tau H * effCov H σ ⟨0, h0⟩ := by
  by_cases hE : E(H) = ∅
  · simp [Hypergraph.size_def, hE]
  · have hEne : E(H).Nonempty := Set.nonempty_iff_ne_empty.mpr hE
    have htpos : 0 < tau H := tau_pos_of_nonempty_edgeSet hV hne hEne
    obtain ⟨T, hTV, hTf, hTcov, hTcard⟩ := exists_min_isVertexCover hV hne
    have htn : tau H ≤ H.order := by
      rw [← hTcard, Hypergraph.order_def]
      exact Set.ncard_le_ncard hTV hV
    obtain ⟨π, -, hπ_anti, hπ_zero⟩ := exists_greedy_ordering_of_cover hV hne hTV hTcov
    rw [hTcard] at hπ_anti hπ_zero
    have hbal := prefix_sum_balanced_le htpos htn (effCov H π) hπ_anti hπ_zero
      (sum_effCov_eq_size hV hne π)
    dsimp only at hbal
    set q := H.size / tau H
    set a := H.size % tau H
    set b : Fin H.order → ℕ := fun i =>
      if i.1 < a then q + 1 else if i.1 < tau H then q else 0
    have hπ_le_b : sumCoverCost H π ≤ ∑ i : Fin H.order, (i.1 + 1) * b i := by
      rw [sumCoverCost_eq_sum_effCov]
      exact weighted_sum_le_of_prefix_sum_ge (effCov H π) b
        (by rw [sum_effCov_eq_size hV hne π, hbal.1]) hbal.2
    by_contra hlt
    push Not at hlt
    have hanti_σ := effCov_antitone_of_isMinSumSetCover hV hne hσ
    have hdiv : q * tau H + a = H.size := by
      have := Nat.div_add_mod H.size (tau H)
      have hcomm : tau H * (H.size / tau H) = (H.size / tau H) * tau H := mul_comm _ _
      dsimp only [q, a]
      omega
    have ha_lt : a < tau H := Nat.mod_lt H.size htpos
    have hσ0_le : effCov H σ ⟨0, h0⟩ < b ⟨0, h0⟩ := by
      by_cases ha0 : a = 0
      · have hq : effCov H σ ⟨0, h0⟩ < q := by
          by_contra hge
          push Not at hge
          have : q * tau H ≤ tau H * effCov H σ ⟨0, h0⟩ := by nlinarith
          omega
        simp only [b, ha0, Nat.not_lt_zero, ↓reduceIte, htpos]
        exact hq
      · have hq : effCov H σ ⟨0, h0⟩ ≤ q := by
          by_contra hgt
          push Not at hgt
          have : (q + 1) * tau H ≤ tau H * effCov H σ ⟨0, h0⟩ := by nlinarith
          have : q * tau H + tau H = (q + 1) * tau H := by ring
          omega
        have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
        simp only [b, ha_pos, ↓reduceIte]
        omega
    have hσ_le_b : ∀ i : Fin H.order, i.1 < tau H → effCov H σ i ≤ b i := by
      intro i hi
      have hi0 : effCov H σ i ≤ effCov H σ ⟨0, h0⟩ := hanti_σ (Nat.zero_le i.1)
      by_cases hia : i.1 < a
      · have : b i = q + 1 := by simp [b, hia]
        rw [this]
        have ha_pos : 0 < a := lt_of_le_of_lt (Nat.zero_le _) hia
        have hb0 : b ⟨0, h0⟩ = q + 1 := by simp [b, ha_pos]
        omega
      · have : b i = q := by simp [b, hia, hi]
        rw [this]
        by_cases ha0 : a = 0
        · have hb0 : b ⟨0, h0⟩ = q := by simp [b, ha0, htpos]
          omega
        · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
          have hb0 : b ⟨0, h0⟩ = q + 1 := by simp [b, ha_pos]
          omega
    have hσ_ge_b : ∀ i : Fin H.order, tau H ≤ i.1 → b i ≤ effCov H σ i := by
      intro i hi
      have hnt : ¬ i.1 < tau H := by omega
      have hna : ¬ i.1 < a := by omega
      simp [b, hnt, hna]
    have hgt_cost : ∑ i : Fin H.order, (i.1 + 1) * b i < sumCoverCost H σ := by
      rw [sumCoverCost_eq_sum_effCov]
      exact weighted_sum_gt_of_prefix_le_suffix_ge_of_ne (effCov H σ) b
        (by rw [sum_effCov_eq_size hV hne σ, hbal.1]) (tau H) hσ_le_b hσ_ge_b
        ⟨⟨0, h0⟩, ne_of_lt hσ0_le⟩
    have hopt := hσ.le π
    omega

/-- **Lemma 2.3 (`lem:initial`, real division form)**: when `E(H)` is nonempty,
`|E(H)| / τ(H) ≤ r_σ(0)` in `ℝ`. -/
theorem div_tau_le_effCov_zero {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (hE : E(H).Nonempty) {σ : VertexOrdering H}
    (hσ : IsMinSumSetCover H σ) (h0 : 0 < H.order) :
    (H.size : ℝ) / (tau H : ℝ) ≤ (effCov H σ ⟨0, h0⟩ : ℝ) := by
  have htpos : (0 : ℝ) < (tau H : ℝ) :=
    Nat.cast_pos.mpr (tau_pos_of_nonempty_edgeSet hV hne hE)
  rw [div_le_iff₀ htpos]
  have hnat := size_le_tau_mul_effCov_zero hV hne hσ h0
  have hcast : (H.size : ℝ) ≤ (tau H : ℝ) * (effCov H σ ⟨0, h0⟩ : ℝ) := by exact_mod_cast hnat
  linarith

end StructuralLemmas

section UpperBoundTheorems

variable {V : Type*}

/-- Every finite hypergraph `H` with nonempty edges satisfies `|E(H)| ≤ |V(H)|^{r(H)}`. -/
theorem size_le_order_pow_maxRank {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) : H.size ≤ H.order ^ H.maxRank := by
  classical
  by_cases hE : E(H) = ∅
  · simp [Hypergraph.size_def, hE]
  · have hEfin := H.finite_edgeSet_of_finite_vertexSet hV
    have : Fintype ↥V(H) := hV.fintype
    have hcardV : Fintype.card ↥V(H) = H.order := by
      rw [Hypergraph.order_def, Set.ncard_def, ← Nat.card_eq_fintype_card]; rfl
    have hex_surj : ∀ e ∈ E(H), ∃ f : Fin H.maxRank → ↥V(H),
        (fun x : ↥V(H) => (x : V)) '' Set.range f = e := by
      intro e he
      have hef : e.Finite := H.finite_of_mem_edgeSet hV he
      have hene : e.Nonempty := hne e he
      have hecard : e.ncard ≤ H.maxRank := H.le_maxRank_of_mem hEfin he
      have hepos : 0 < e.ncard := (Set.ncard_pos hef).mpr hene
      have : Fintype ↥e := hef.fintype
      have hcarde : Fintype.card ↥e = e.ncard := by
        rw [Set.ncard_def, ← Nat.card_eq_fintype_card]; rfl
      let eqe' : Fin e.ncard ≃ ↥e := (Fintype.equivFinOfCardEq hcarde).symm
      let f : Fin H.maxRank → ↥V(H) := fun i =>
        if hi : i.1 < e.ncard then
          ⟨(eqe' ⟨i.1, hi⟩ : V), H.mem_vertexSet_of_mem_edgeSet he (eqe' ⟨i.1, hi⟩).2⟩
        else
          ⟨(eqe' ⟨0, hepos⟩ : V), H.mem_vertexSet_of_mem_edgeSet he (eqe' ⟨0, hepos⟩).2⟩
      refine ⟨f, ?_⟩
      ext x
      simp only [Set.mem_image, Set.mem_range, f]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        by_cases hi : i.1 < e.ncard
        · simp only [hi, ↓reduceDIte]; exact (eqe' ⟨i.1, hi⟩).2
        · simp only [hi, ↓reduceDIte]; exact (eqe' ⟨0, hepos⟩).2
      · intro hxe
        let j : Fin e.ncard := eqe'.symm ⟨x, hxe⟩
        have hjlt : j.1 < H.maxRank := lt_of_lt_of_le j.2 hecard
        refine ⟨f ⟨j.1, hjlt⟩, ⟨⟨j.1, hjlt⟩, rfl⟩, ?_⟩
        simp only [f, j.2, ↓reduceDIte]
        have hfin : (⟨j.1, j.2⟩ : Fin e.ncard) = j := rfl
        rw [hfin]
        simp [j]
    let g : ↥E(H) → (Fin H.maxRank → ↥V(H)) := fun e => Classical.choose (hex_surj e.1 e.2)
    have hginj : Function.Injective g := by
      intro e₁ e₂ heq
      apply Subtype.ext
      have h1 := Classical.choose_spec (hex_surj e₁.1 e₁.2)
      have h2 := Classical.choose_spec (hex_surj e₂.1 e₂.2)
      rw [← h1, ← h2]
      exact congrArg (fun f => (fun x : ↥V(H) => (x : V)) '' Set.range f) heq
    have : Fintype ↥E(H) := hEfin.fintype
    have hcardE : Fintype.card ↥E(H) = H.size := by
      rw [Hypergraph.size_def, Set.ncard_def, ← Nat.card_eq_fintype_card]; rfl
    have hle := Fintype.card_le_of_injective g hginj
    rw [hcardE, Fintype.card_fun, Fintype.card_fin, hcardV] at hle
    exact hle

/-- Elementary Bernoulli bound: for every integer `k ≥ 1`, `2 ≤ (1 + 1 / k) ^ k`. -/
private theorem two_le_one_add_inv_pow {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℝ) ≤ (1 + (1 : ℝ) / (k : ℝ)) ^ k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnonneg : (0 : ℝ) ≤ (1 : ℝ) / (k : ℝ) := by positivity
  have hbern := one_add_mul_le_pow (a := (1 : ℝ) / (k : ℝ)) (by linarith) k
  have hmul : (k : ℝ) * ((1 : ℝ) / (k : ℝ)) = 1 := by field_simp
  linarith

/-- Core exponential-decay bound (Equation `(eq:8)` in `main.tex:286`):
for every finite hypergraph `H` with nonempty edges and `τ(H) ≥ 2`,
`\overrightarrow{τ}(H) ≤ (τ(H) - 1) * log₂ |E(H)| + 1`. -/
theorem tauPlus_le_sub_one_mul_logb_add_one {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (hτ : 2 ≤ tau H) :
    (tauPlus H : ℝ) ≤ ((tau H : ℝ) - 1) * Real.logb 2 (H.size : ℝ) + 1 := by
  obtain ⟨σ, hσ, hσ_size⟩ := exists_isMinSumSetCover_coverSize_eq_tauPlus hV hne
  have hτ_le_tp : tau H ≤ tauPlus H := tau_le_tauPlus hV hne
  have htp_le_ord : tauPlus H ≤ H.order := tauPlus_le_order hV hne
  have hEne : E(H).Nonempty := by
    by_contra hE
    rw [Set.not_nonempty_iff_eq_empty] at hE
    have := (tau_eq_zero_iff hV hne).mpr hE
    omega
  set m : ℕ → ℕ := fun k => (deleteVertices H (prefixSet H σ k)).size
  have hm0 : m 0 = H.size := by simp [m, prefixSet_zero]
  have hstep : ∀ k < tauPlus H, tau H * m (k + 1) ≤ (tau H - 1) * m k := by
    intro k hk
    have hk_ord : k ≤ H.order := le_trans (le_of_lt hk) htp_le_ord
    have hordk := deletePrefix_order hV σ hk_ord
    set Hk := deleteVertices H (prefixSet H σ k)
    have hVk := deleteVertices_finite_vertexSet hV (prefixSet H σ k)
    have hnek := deleteVertices_hasNonemptyEdges hne (prefixSet H σ k)
    have htail := isMinSumSetCover_tailOrdering hV hne hσ hk_ord
    have h0k : 0 < Hk.order := by omega
    have hinit := size_le_tau_mul_effCov_zero hVk hnek htail h0k
    have hτk_le : tau Hk ≤ tau H := tau_deleteVertices_le hV hne (prefixSet H σ k)
    have hinit' : m k ≤ tau H * effCov Hk (tailOrdering hV σ hk_ord) ⟨0, h0k⟩ :=
      le_trans hinit (Nat.mul_le_mul_right _ hτk_le)
    have hcov_eq : effCov Hk (tailOrdering hV σ hk_ord) ⟨0, h0k⟩ =
        effCov H σ ⟨k, lt_of_lt_of_le hk htp_le_ord⟩ := by
      have := effCov_tailOrdering hV hne σ hk_ord ⟨0, h0k⟩
      have hfin : (⟨k + 0, by omega⟩ : Fin H.order) = ⟨k, lt_of_lt_of_le hk htp_le_ord⟩ :=
        Fin.ext (by simp)
      rwa [hfin] at this
    have hpart_edges : E(deleteVertices H (prefixSet H σ k)) =
        E(deleteVertices H (prefixSet H σ (k + 1))) ∪
        coveredAt H σ ⟨k, lt_of_lt_of_le hk htp_le_ord⟩ := by
      ext e
      rw [Set.mem_union, mem_deleteVertices_edgeSet_iff, mem_deleteVertices_edgeSet_iff,
        mem_coveredAt_iff hne σ]
      constructor
      · rintro ⟨he, hdisj⟩
        by_cases hmem : (σ.symm ⟨k, lt_of_lt_of_le hk htp_le_ord⟩ : V) ∈ e
        · right
          refine ⟨he, hmem, fun j hj hje => ?_⟩
          exact Set.disjoint_left.mp hdisj hje (mem_prefixSet_val_iff.mpr ⟨j, hj, rfl⟩)
        · left
          refine ⟨he, Set.disjoint_left.mpr ?_⟩
          intro x hxe hxpref
          rcases mem_prefixSet_val_iff.mp hxpref with ⟨j, hj, rfl⟩
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
          · exact Set.disjoint_left.mp hdisj hxe (mem_prefixSet_val_iff.mpr ⟨j, hlt, rfl⟩)
          · have : j = ⟨k, lt_of_lt_of_le hk htp_le_ord⟩ := Fin.ext heq
            exact hmem (this ▸ hxe)
      · rintro (⟨he, hdisj⟩ | ⟨he, -, hmin⟩)
        · refine ⟨he, Set.disjoint_left.mpr ?_⟩
          intro x hxe hxpref
          rcases mem_prefixSet_val_iff.mp hxpref with ⟨j, hj, rfl⟩
          exact Set.disjoint_left.mp hdisj hxe
            (mem_prefixSet_val_iff.mpr ⟨j, Nat.lt_succ_of_lt hj, rfl⟩)
        · refine ⟨he, Set.disjoint_left.mpr ?_⟩
          intro x hxe hxpref
          rcases mem_prefixSet_val_iff.mp hxpref with ⟨j, hj, rfl⟩
          exact hmin j hj hxe
    have hdisj_e : Disjoint E(deleteVertices H (prefixSet H σ (k + 1)))
        (coveredAt H σ ⟨k, lt_of_lt_of_le hk htp_le_ord⟩) := by
      rw [Set.disjoint_left]
      intro e he1 he2
      rw [mem_deleteVertices_edgeSet_iff] at he1
      rw [mem_coveredAt_iff hne σ] at he2
      exact Set.disjoint_left.mp he1.2 he2.2.1
        (mem_prefixSet_val_iff.mpr ⟨⟨k, lt_of_lt_of_le hk htp_le_ord⟩, Nat.lt_succ_self k, rfl⟩)
    have hEfin := H.finite_edgeSet_of_finite_vertexSet hV
    have hm_split : m k = m (k + 1) + effCov H σ ⟨k, lt_of_lt_of_le hk htp_le_ord⟩ := by
      simp only [m, Hypergraph.size_def, effCov_eq_ncard_coveredAt]
      rw [hpart_edges, Set.ncard_union_eq hdisj_e
        (hEfin.subset fun _ h => (mem_deleteVertices_edgeSet_iff.mp h).1)
        (hEfin.subset (coveredAt_subset_edgeSet H σ _))]
    rw [hcov_eq] at hinit'
    have hsub : tau H * m (k + 1) + tau H * effCov H σ ⟨k, lt_of_lt_of_le hk htp_le_ord⟩ =
        tau H * m k := by rw [← Nat.mul_add, hm_split]
    have hsub2 : (tau H - 1) * m k + m k = tau H * m k := by
      have : (tau H - 1) + 1 = tau H := by omega
      calc (tau H - 1) * m k + m k = ((tau H - 1) + 1) * m k := by ring
        _ = tau H * m k := by rw [this]
    omega
  have hdecay : ∀ j ≤ tauPlus H,
      (tau H) ^ j * m j ≤ (tau H - 1) ^ j * H.size := by
    intro j hj
    induction j with
    | zero => simp [hm0]
    | succ j ih =>
      have hjlt : j < tauPlus H := hj
      have h1 := hstep j hjlt
      have h2 := ih (le_of_lt hjlt)
      calc (tau H) ^ (j + 1) * m (j + 1)
          = (tau H) ^ j * (tau H * m (j + 1)) := by ring
        _ ≤ (tau H) ^ j * ((tau H - 1) * m j) := Nat.mul_le_mul_left _ h1
        _ = (tau H - 1) * ((tau H) ^ j * m j) := by ring
        _ ≤ (tau H - 1) * ((tau H - 1) ^ j * H.size) := Nat.mul_le_mul_left _ h2
        _ = (tau H - 1) ^ (j + 1) * H.size := by ring
  have hm_last_pos : 1 ≤ m (tauPlus H - 1) := by
    have hpos_cov := effCov_pos_at_coverSize_sub_one hV hne hEne σ
    have hpos_tp : 0 < effCov H σ ⟨tauPlus H - 1, by omega⟩ := by
      convert hpos_cov using 2
      exact Fin.ext (by dsimp; omega)
    have hsub : coveredAt H σ ⟨tauPlus H - 1, by omega⟩ ⊆
        E(deleteVertices H (prefixSet H σ (tauPlus H - 1))) := by
      intro e he
      rw [mem_coveredAt_iff hne σ] at he
      rw [mem_deleteVertices_edgeSet_iff]
      refine ⟨he.1, Set.disjoint_left.mpr ?_⟩
      intro x hxe hxpref
      rcases mem_prefixSet_val_iff.mp hxpref with ⟨j, hj, rfl⟩
      exact he.2.2 j hj hxe
    have hEfin := H.finite_edgeSet_of_finite_vertexSet hV
    have hle := Set.ncard_le_ncard hsub
      (hEfin.subset fun _ h => (mem_deleteVertices_edgeSet_iff.mp h).1)
    rw [← effCov_eq_ncard_coveredAt] at hle
    change effCov H σ ⟨tauPlus H - 1, by omega⟩ ≤ m (tauPlus H - 1) at hle
    omega
  have hdec := hdecay (tauPlus H - 1) (Nat.sub_le _ _)
  have hpow_nat : (tau H) ^ (tauPlus H - 1) ≤ (tau H - 1) ^ (tauPlus H - 1) * H.size :=
    le_trans (Nat.le_mul_of_pos_right _ hm_last_pos) hdec
  have hτ_sub_pos : (0 : ℝ) < ((tau H - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < tau H - 1 by omega)
  have hpow_real : ((tau H : ℝ) / ((tau H - 1 : ℕ) : ℝ)) ^ (tauPlus H - 1) ≤ (H.size : ℝ) := by
    rw [div_pow, div_le_iff₀ (pow_pos hτ_sub_pos _)]
    have hcast : ((tau H : ℝ) ^ (tauPlus H - 1)) ≤
        (((tau H - 1 : ℕ) : ℝ) ^ (tauPlus H - 1)) * (H.size : ℝ) := by exact_mod_cast hpow_nat
    linarith
  have hdiv_eq : (tau H : ℝ) / ((tau H - 1 : ℕ) : ℝ) = 1 + 1 / ((tau H - 1 : ℕ) : ℝ) := by
    have h1 : (tau H : ℝ) = ((tau H - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : tau H = tau H - 1 + 1)
    rw [h1, add_div, div_self hτ_sub_pos.ne']
  have hbern : (2 : ℝ) ≤ (1 + 1 / ((tau H - 1 : ℕ) : ℝ)) ^ (tau H - 1) :=
    two_le_one_add_inv_pow (by omega)
  have h2pow : (2 : ℝ) ^ (tauPlus H - 1) ≤ (H.size : ℝ) ^ (tau H - 1) := by
    calc (2 : ℝ) ^ (tauPlus H - 1)
        ≤ ((1 + 1 / ((tau H - 1 : ℕ) : ℝ)) ^ (tau H - 1)) ^ (tauPlus H - 1) :=
          pow_le_pow_left₀ (by norm_num) hbern _
      _ = ((1 + 1 / ((tau H - 1 : ℕ) : ℝ)) ^ (tauPlus H - 1)) ^ (tau H - 1) := by
          rw [← pow_mul, mul_comm, pow_mul]
      _ = (((tau H : ℝ) / ((tau H - 1 : ℕ) : ℝ)) ^ (tauPlus H - 1)) ^ (tau H - 1) := by
          rw [hdiv_eq]
      _ ≤ (H.size : ℝ) ^ (tau H - 1) :=
          pow_le_pow_left₀ (by positivity) hpow_real _
  have hlog : Real.logb 2 ((2 : ℝ) ^ (tauPlus H - 1)) ≤
      Real.logb 2 ((H.size : ℝ) ^ (tau H - 1)) :=
    Real.logb_le_logb_of_le (by norm_num) (pow_pos (by norm_num) _) h2pow
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_pow] at hlog
  have hcast_tp : ((tauPlus H - 1 : ℕ) : ℝ) = (tauPlus H : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ tauPlus H), Nat.cast_one]
  have hcast_τ : ((tau H - 1 : ℕ) : ℝ) = (tau H : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ tau H), Nat.cast_one]
  rw [hcast_tp, hcast_τ] at hlog
  linarith

/-- **Theorem 1.1 (hypergraph part, non-strict sharp repair matching the Abstract)**:
for every finite hypergraph `H` with nonempty edges and `τ(H) ≥ 2`,
`\overrightarrow{τ}(H) ≤ τ(H) log₂ |E(H)| ≤ r(H) τ(H) log₂ |V(H)|`. -/
theorem thm_mssc_rank_hypergraph_le {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (hτ : 2 ≤ tau H) :
    (tauPlus H : ℝ) ≤ (tau H : ℝ) * Real.logb 2 (H.size : ℝ) ∧
    (tau H : ℝ) * Real.logb 2 (H.size : ℝ) ≤
      (H.maxRank : ℝ) * (tau H : ℝ) * Real.logb 2 (H.order : ℝ) := by
  have hm2 : 2 ≤ H.size := by
    by_contra hlt
    push Not at hlt
    have hEfin := H.finite_edgeSet_of_finite_vertexSet hV
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : H.size ≤ 1) with h0 | h1
    · have hE : E(H) = ∅ := (Set.ncard_eq_zero hEfin).mp h0
      have := (tau_eq_zero_iff hV hne).mpr hE
      omega
    · obtain ⟨e, he⟩ := Set.ncard_eq_one.mp h1
      have hmem : e ∈ E(H) := by rw [he]; exact Set.mem_singleton e
      obtain ⟨x, hx⟩ := hne e hmem
      have hcov : H.IsVertexCover {x} := by
        intro e' he'
        rw [he, Set.mem_singleton_iff] at he'
        exact ⟨x, he' ▸ hx, rfl⟩
      have hle := tau_le_ncard_of_isVertexCover hV hne hcov (Set.finite_singleton x)
      rw [Set.ncard_singleton] at hle
      omega
  have hlog_ge_one : (1 : ℝ) ≤ Real.logb 2 (H.size : ℝ) := by
    have h1 : Real.logb 2 (2 : ℝ) ≤ Real.logb 2 (H.size : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hm2)
    rwa [Real.logb_self_eq_one (by norm_num)] at h1
  have h1 := tauPlus_le_sub_one_mul_logb_add_one hV hne hτ
  constructor
  · linarith
  · have hpow := size_le_order_pow_maxRank hV hne
    have hlog2 : Real.logb 2 (H.size : ℝ) ≤ Real.logb 2 ((H.order : ℝ) ^ H.maxRank) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < H.size))
        (by exact_mod_cast hpow)
    rw [Real.logb_pow] at hlog2
    have hτ_nonneg : (0 : ℝ) ≤ (tau H : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- **Theorem 1.1 (hypergraph part, strict sharp repair)**: when `τ(H) ≥ 2` and `|E(H)| ≥ 3`,
the strict inequality `\overrightarrow{τ}(H) < τ(H) log₂ |E(H)|` holds. -/
theorem thm_mssc_rank_hypergraph_lt {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (hτ : 2 ≤ tau H) (hm3 : 3 ≤ H.size) :
    (tauPlus H : ℝ) < (tau H : ℝ) * Real.logb 2 (H.size : ℝ) := by
  have hlog_gt_one : (1 : ℝ) < Real.logb 2 (H.size : ℝ) := by
    have h1 : Real.logb 2 (2 : ℝ) < Real.logb 2 (H.size : ℝ) :=
      Real.logb_lt_logb (by norm_num) (by norm_num) (by exact_mod_cast (by omega : 2 < H.size))
    rwa [Real.logb_self_eq_one (by norm_num)] at h1
  have h1 := tauPlus_le_sub_one_mul_logb_add_one hV hne hτ
  linarith

/-- **Case-1 counterexample for the strict inequality in Theorem 1.1 (`thm:mssc-rank`,
`main.tex:118`)**: on the `2`-uniform matching `2K_2` on `Fin 4` (with `2` disjoint edges),
`τ(H) = 2 ≥ 2`, `|E(H)| = 2`, and `\overrightarrow{τ}(H) = 2 = τ(H) log₂ |E(H)|`, so the strict
inequality `\overrightarrow{τ}(H) < τ(H) log₂ |E(H)|` fails at equality. -/
theorem thm_mssc_rank_hypergraph_strict_counterexample :
    ∃ (H : Hypergraph (Fin 4)), V(H).Finite ∧ H.HasNonemptyEdges ∧
      2 ≤ tau H ∧ tau H = 2 ∧ H.size = 2 ∧ tauPlus H = 2 ∧
      ¬ ((tauPlus H : ℝ) < (tau H : ℝ) * Real.logb 2 (H.size : ℝ)) := by
  let e1 : Set (Fin 4) := {0, 1}
  let e2 : Set (Fin 4) := {2, 3}
  let H : Hypergraph (Fin 4) :=
    { vertexSet := Set.univ
      edgeSet := {e1, e2}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ => Set.subset_univ _ }
  have hV : V(H).Finite := Set.toFinite _
  have hne : H.HasNonemptyEdges := by
    rintro e (rfl | rfl)
    · exact ⟨0, Set.mem_insert 0 {1}⟩
    · exact ⟨2, Set.mem_insert 2 {3}⟩
  have he12 : e1 ≠ e2 := by
    intro h
    have h0 : (0 : Fin 4) ∈ e2 := h ▸ Set.mem_insert 0 {1}
    rcases h0 with h0 | h0 <;> exact absurd h0 (by decide)
  have hsize : H.size = 2 := by
    rw [Hypergraph.size_def]
    exact Set.ncard_pair he12
  have hτ : tau H = 2 := by
    apply le_antisymm
    · have hcov : H.IsVertexCover ({0, 2} : Set (Fin 4)) := by
        rintro e (rfl | rfl)
        · exact ⟨0, Set.mem_insert 0 {1}, Set.mem_insert 0 {2}⟩
        · exact ⟨2, Set.mem_insert 2 {3}, Set.mem_insert_of_mem 0 rfl⟩
      have hle := tau_le_ncard_of_isVertexCover hV hne hcov (Set.toFinite _)
      rwa [Set.ncard_pair (by decide : (0 : Fin 4) ≠ 2)] at hle
    · obtain ⟨T, -, hTf, hTcov, hTcard⟩ := exists_min_isVertexCover hV hne
      obtain ⟨x, hx1, hxT⟩ := hTcov e1 (Set.mem_insert e1 {e2})
      obtain ⟨y, hy2, hyT⟩ := hTcov e2 (Set.mem_insert_of_mem e1 rfl)
      have hxy : x ≠ y := by
        rintro rfl
        rcases hx1 with rfl | rfl <;> rcases hy2 with h | h <;> exact absurd h (by decide)
      have hsub : ({x, y} : Set (Fin 4)) ⊆ T := by
        rintro z (rfl | rfl) <;> assumption
      have hle := Set.ncard_le_ncard hsub hTf
      rw [Set.ncard_pair hxy, hTcard] at hle
      exact hle
  have htp : tauPlus H = 2 := by
    have hge : 2 ≤ tauPlus H := hτ ▸ tau_le_tauPlus hV hne
    have hle_real : (tauPlus H : ℝ) ≤ (tau H : ℝ) * Real.logb 2 (H.size : ℝ) :=
      (thm_mssc_rank_hypergraph_le hV hne (by omega)).1
    rw [hτ, hsize] at hle_real
    simp only [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      mul_one] at hle_real
    have hle : tauPlus H ≤ 2 := by exact_mod_cast hle_real
    omega
  refine ⟨H, hV, hne, by omega, hτ, hsize, htp, ?_⟩
  rw [htp, hτ, hsize]
  simp only [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
    mul_one, lt_self_iff_false, not_false_eq_true]

/-- If `τ(H) = 1`, then every optimal ordering covers all hyperedges at position `1`, so
`\overrightarrow{τ}(H) = 1`. -/
private theorem tauPlus_eq_one_of_tau_eq_one {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) (hτ : tau H = 1) : tauPlus H = 1 := by
  obtain ⟨σ, hσ, hσ_size⟩ := exists_isMinSumSetCover_coverSize_eq_tauPlus hV hne
  have hEne : E(H).Nonempty := by
    by_contra hE
    rw [Set.not_nonempty_iff_eq_empty] at hE
    have := (tau_eq_zero_iff hV hne).mpr hE
    omega
  have hord_pos : 0 < H.order := by
    have := coverSize_pos_of_nonempty_edgeSet hV hne hEne σ
    have := coverSize_le_order hne σ
    omega
  have hinit := size_le_tau_mul_effCov_zero hV hne hσ hord_pos
  rw [hτ, one_mul, Hypergraph.size_def, effCov_eq_ncard_coveredAt] at hinit
  have hcov_all : coveredAt H σ ⟨0, hord_pos⟩ = E(H) := by
    have hEfin := H.finite_edgeSet_of_finite_vertexSet hV
    exact Set.eq_of_subset_of_ncard_le (coveredAt_subset_edgeSet H σ ⟨0, hord_pos⟩) hinit hEfin
  have hle1 : coverSize H σ ≤ 1 := by
    refine coverSize_le_of_forall σ fun e he => ?_
    rw [← hcov_all] at he
    exact le_of_eq (edgeCoverPos_eq_of_mem_coveredAt he)
  have hge1 : 1 ≤ coverSize H σ := coverSize_pos_of_nonempty_edgeSet hV hne hEne σ
  omega

/-- Deleting a vertex from a minimum vertex cover reduces `τ(H)` by exactly `1`. -/
private theorem tau_delete_mem_minCover {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) {S : Set V} (hSV : S ⊆ V(H)) (hScov : H.IsVertexCover S)
    (hScard : S.ncard = tau H) {v : V} (hvS : v ∈ S) :
    tau (deleteVertices H {v}) = tau H - 1 := by
  have hSf : S.Finite := hV.subset hSV
  have hV' := deleteVertices_finite_vertexSet hV {v}
  have hne' := deleteVertices_hasNonemptyEdges hne {v}
  have hcov' : (deleteVertices H {v}).IsVertexCover (S \ {v}) := by
    intro e he
    rw [mem_deleteVertices_edgeSet_iff] at he
    obtain ⟨x, hxe, hxS⟩ := hScov e he.1
    have hxv : x ≠ v := fun h => Set.disjoint_left.mp he.2 (h ▸ hxe) rfl
    exact ⟨x, hxe, hxS, hxv⟩
  have hle : tau (deleteVertices H {v}) ≤ tau H - 1 := by
    have h1 := tau_le_ncard_of_isVertexCover hV' hne' hcov' hSf.sdiff
    have hsub_s : {v} ⊆ S := Set.singleton_subset_iff.mpr hvS
    rwa [Set.ncard_sdiff hsub_s (Set.finite_singleton v), Set.ncard_singleton, hScard] at h1
  have hge : tau H ≤ tau (deleteVertices H {v}) + 1 := by
    obtain ⟨T, -, hTf, hTcov, hTcard⟩ := exists_min_isVertexCover hV' hne'
    have hcov_full : H.IsVertexCover (insert v T) := by
      intro e he
      by_cases hve : v ∈ e
      · exact ⟨v, hve, Set.mem_insert v T⟩
      · have he' : e ∈ E(deleteVertices H {v}) := by
          rw [mem_deleteVertices_edgeSet_iff]
          exact ⟨he, Set.disjoint_singleton_right.mpr hve⟩
        obtain ⟨x, hxe, hxT⟩ := hTcov e he'
        exact ⟨x, hxe, Set.mem_insert_of_mem v hxT⟩
    have hle2 := tau_le_ncard_of_isVertexCover hV hne hcov_full (hTf.insert v)
    have hcard_ins : (insert v T).ncard ≤ T.ncard + 1 := Set.ncard_insert_le v T
    omega
  omega

/-- **Theorem 1.1 (graph part, `thm:mssc-rank`, `main.tex:117`)**:
for any finite simple graph `G` with `τ(G) ≥ 2`,
`\overrightarrow{τ}(G) ≤ 2 τ(G) log₂ τ(G)`. -/
theorem thm_mssc_rank_graph {V : Type*} [Finite V] (G : SimpleGraph V)
    (hτ : 2 ≤ tau G.toHypergraph) :
    (tauPlus G.toHypergraph : ℝ) ≤
      2 * (tau G.toHypergraph : ℝ) * Real.logb 2 (tau G.toHypergraph : ℝ) := by
  classical
  suffices hgen : ∀ (t : ℕ), 2 ≤ t → ∀ {W : Type _} [Finite W] (G' : SimpleGraph W),
      tau G'.toHypergraph = t →
      (tauPlus G'.toHypergraph : ℝ) ≤ 2 * (t : ℝ) * Real.logb 2 (t : ℝ) from
    hgen (tau G.toHypergraph) hτ G rfl
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht W _ G' hτ'
    have : Fintype W := Fintype.ofFinite W
    have hV : V(G'.toHypergraph).Finite := toHypergraph_finite_vertexSet G'
    have hne : G'.toHypergraph.HasNonemptyEdges := toHypergraph_hasNonemptyEdges G'
    obtain ⟨σ, hσ, hσ_size⟩ := exists_isMinSumSetCover_coverSize_eq_tauPlus hV hne
    obtain ⟨S, hSV, hSf, hScov, hScard⟩ := exists_min_isVertexCover hV hne
    have hEne : E(G'.toHypergraph).Nonempty := by
      by_contra hE
      rw [Set.not_nonempty_iff_eq_empty] at hE
      have := (tau_eq_zero_iff hV hne).mpr hE
      omega
    have hord_pos : 0 < G'.toHypergraph.order := by
      have := coverSize_pos_of_nonempty_edgeSet hV hne hEne σ
      have := coverSize_le_order hne σ
      omega
    set v : W := (σ.symm ⟨0, hord_pos⟩ : W)
    by_cases hvS : v ∈ S
    · have hpref1 : prefixSet G'.toHypergraph σ 1 = {v} :=
        prefixSet_one G'.toHypergraph σ hord_pos
      set H1 := deleteVertices G'.toHypergraph {v}
      have hH_eq : deleteVertices G'.toHypergraph (prefixSet G'.toHypergraph σ 1) = H1 := by
        rw [hpref1]
      have hV1 := deleteVertices_finite_vertexSet hV {v}
      have hne1 := deleteVertices_hasNonemptyEdges hne {v}
      have hτ1 : tau H1 = t - 1 := by
        rw [← hτ']
        exact tau_delete_mem_minCover hV hne hSV hScov hScard hvS
      have hE1ne : E(H1).Nonempty := by
        by_contra hE1
        rw [Set.not_nonempty_iff_eq_empty] at hE1
        have h0 : tau H1 = 0 := (tau_eq_zero_iff hV1 hne1).mpr hE1
        omega
      have htail : IsMinSumSetCover (deleteVertices G'.toHypergraph (prefixSet G'.toHypergraph σ 1))
          (tailOrdering hV σ hord_pos) :=
        isMinSumSetCover_tailOrdering hV hne hσ hord_pos
      have hcov_split : coverSize G'.toHypergraph σ =
          1 + coverSize (deleteVertices G'.toHypergraph (prefixSet G'.toHypergraph σ 1))
            (tailOrdering hV σ hord_pos) :=
        coverSize_tailOrdering hV hne σ hord_pos (hH_eq.symm ▸ hE1ne)
      have htp_le : tauPlus G'.toHypergraph ≤ 1 + tauPlus H1 := by
        rw [← hσ_size, hcov_split]
        have hle1 : coverSize (deleteVertices G'.toHypergraph (prefixSet G'.toHypergraph σ 1))
            (tailOrdering hV σ hord_pos) ≤
            tauPlus (deleteVertices G'.toHypergraph (prefixSet G'.toHypergraph σ 1)) :=
          coverSize_le_tauPlus (deleteVertices_hasNonemptyEdges hne _) htail
        have htp_eq : tauPlus (deleteVertices G'.toHypergraph (prefixSet G'.toHypergraph σ 1)) =
            tauPlus H1 := congrArg tauPlus hH_eq
        omega
      by_cases ht2 : t = 2
      · subst ht2
        have htp1 : tauPlus H1 = 1 := tauPlus_eq_one_of_tau_eq_one hV1 hne1 hτ1
        have htp2 : tauPlus G'.toHypergraph ≤ 2 := by omega
        have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
        have hcast : (tauPlus G'.toHypergraph : ℝ) ≤ 2 := by exact_mod_cast htp2
        rw [Nat.cast_ofNat, hlog2]
        linarith
      · have ht3 : 3 ≤ t := by omega
        have hiso := deleteVerticesToHypergraphIso G' ({v} : Set W)
        have hτ_ind : tau (G'.induce ({v} : Set W)ᶜ).toHypergraph = t - 1 := by
          rw [← hiso.tau_eq]
          exact hτ1
        have htp_ind : tauPlus (G'.induce ({v} : Set W)ᶜ).toHypergraph = tauPlus H1 :=
          hiso.tauPlus_eq.symm
        have hIH := ih (t - 1) (by omega) (by omega) (G'.induce ({v} : Set W)ᶜ) hτ_ind
        rw [htp_ind] at hIH
        have hlog_mono : Real.logb 2 ((t - 1 : ℕ) : ℝ) ≤ Real.logb 2 (t : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < t - 1))
            (by exact_mod_cast (by omega : t - 1 ≤ t))
        have hlog_ge_one : (1 : ℝ) ≤ Real.logb 2 (t : ℝ) := by
          have h1 : Real.logb 2 (2 : ℝ) ≤ Real.logb 2 (t : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast ht)
          rwa [Real.logb_self_eq_one (by norm_num)] at h1
        have hcast_tp : (tauPlus G'.toHypergraph : ℝ) ≤ 1 + (tauPlus H1 : ℝ) := by
          exact_mod_cast htp_le
        have hcast_t1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
        rw [hcast_t1] at hIH hlog_mono
        have hnonneg : (0 : ℝ) ≤ (t : ℝ) - 1 := by
          linarith [show (3 : ℝ) ≤ (t : ℝ) by exact_mod_cast ht3]
        nlinarith
    · have hN_sub : (G'.neighborFinset v : Set W) ⊆ S := by
        intro w hw
        have hadj : G'.Adj v w := (SimpleGraph.mem_neighborFinset G' v w).mp (Finset.mem_coe.mp hw)
        have hcovG := (toHypergraph_isVertexCover_iff G' S).mp hScov
        rcases hcovG hadj with hv' | hw'
        · exact absurd hv' hvS
        · exact hw'
      have hdeg_le : effCov G'.toHypergraph σ ⟨0, hord_pos⟩ ≤ t := by
        rw [effCov_zero_eq_degree hne σ hord_pos, toHypergraph_degree_eq G' v,
          SimpleGraph.degree, ← Set.ncard_coe_finset]
        have hle := Set.ncard_le_ncard hN_sub hSf
        omega
      have hsize_le : G'.toHypergraph.size ≤ t * t := by
        have hinit := size_le_tau_mul_effCov_zero hV hne hσ hord_pos
        rw [hτ'] at hinit
        exact le_trans hinit (Nat.mul_le_mul_left t hdeg_le)
      have hhyp := (thm_mssc_rank_hypergraph_le hV hne (by omega)).1
      rw [hτ'] at hhyp
      have hm_pos : (0 : ℝ) < (G'.toHypergraph.size : ℝ) := by
        have : 0 < G'.toHypergraph.size :=
          (Set.ncard_pos (G'.toHypergraph.finite_edgeSet_of_finite_vertexSet hV)).mpr hEne
        exact Nat.cast_pos.mpr this
      have hlog_le : Real.logb 2 (G'.toHypergraph.size : ℝ) ≤ Real.logb 2 ((t : ℝ) ^ 2) := by
        refine Real.logb_le_logb_of_le (by norm_num) hm_pos ?_
        have hcast : (G'.toHypergraph.size : ℝ) ≤ (t : ℝ) * (t : ℝ) := by exact_mod_cast hsize_le
        linarith [sq (t : ℝ)]
      rw [Real.logb_pow] at hlog_le
      push_cast at hlog_le
      have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      nlinarith

end UpperBoundTheorems

end Papers.arxiv_2605_21920
