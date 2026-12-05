module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Luka Radić, Vikrant Singhal, Amartya Sanyal,
"Why Forget-Only Unlearning Needs Memorization", arXiv:2610.10519 (v1),
https://arxiv.org/abs/2610.10519. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2610.10519/README.md.
-/

public import Papers.arxiv_2610_10519.ExampleMedian

/-!
# Example 3 Tightness: Sharp Maximum Shared-Deletion Gaps for Empirical Median

This module formalizes the tightness proofs for Example 3 (`\label{ex:median}`,
`appendix_impossibility_proofs.tex` lines 338–450) from Radić, Singhal, and Sanyal,
*Why Forget-Only Unlearning Needs Memorization* (`arXiv:2610.10519`):

1. **General range bound (`Papers.«arxiv-2610.10519».empiricalMedian_sde_gap_le_two_mul`)**:
   Every shared-deletion example on $[-c, c]$ satisfies $\Delta \le 2c$.
2. **Odd sample size $n = 2r - 1$ ($r \ge 2$), $m \le 1$
   (`Papers.«arxiv-2610.10519».empiricalMedian_odd_sde_gap_le`)**:
   Every $(2, m, \Delta, |\cdot|; 0, 0)$-shared-deletion example satisfies $\Delta \le c$.
3. **Even sample size $n = 2r$ ($r \ge 2$), $m \le 2$
   (`Papers.«arxiv-2610.10519».empiricalMedian_even_sde_gap_le`)**:
   Every $(2, m, \Delta, |\cdot|; 0, 0)$-shared-deletion example satisfies $\Delta \le c$.

## Main declarations

* `Papers.«arxiv-2610.10519».empiricalMedian_sde_gap_le_two_mul`: general upper bound $\Delta \le
  2c$.
* `Papers.«arxiv-2610.10519».empiricalMedian_odd_sde_gap_le`: sharp upper bound $\Delta \le c$ for
  $n = 2r - 1$, $m \le 1$.
* `Papers.«arxiv-2610.10519».empiricalMedian_even_sde_gap_le`: sharp upper bound $\Delta \le c$ for
  $n = 2r$, $m \le 2$.

## Source correspondence

* `appendix_impossibility_proofs.tex`:
  - Proof of Example 3 tightness (lines 338–450).

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_10519

section EmpiricalMedianTightness

/-- Order-statistic bracketing and exact shift when deleting a single element `u` from a sorted
list `xs` of length `n` to produce a sorted list `ys` of length `n - 1`. -/
private lemma sorted_single_delete_props {xs ys : List ℝ} (hxs : xs.Pairwise (· ≤ ·))
    (hys : ys.Pairwise (· ≤ ·)) {u : ℝ} (hmult : Multiset.ofList ys + {u} = Multiset.ofList xs)
    {j : ℕ} (hj : j + 1 < xs.length) :
    xs[j] ≤ ys[j]'(by
      have hlen : ys.length + 1 = xs.length := by
        have := congrArg Multiset.card hmult; simpa using this
      omega) ∧
    ys[j]'(by
      have hlen : ys.length + 1 = xs.length := by
        have := congrArg Multiset.card hmult; simpa using this
      omega) ≤ xs[j + 1] ∧
    (u < xs[j + 1] → ys[j]'(by
      have hlen : ys.length + 1 = xs.length := by
        have := congrArg Multiset.card hmult; simpa using this
      omega) = xs[j + 1]) ∧
    (xs[j] < u → ys[j]'(by
      have hlen : ys.length + 1 = xs.length := by
        have := congrArg Multiset.card hmult; simpa using this
      omega) = xs[j]) := by
  have hcons : ∀ (a : ℝ) (l : List ℝ), Multiset.ofList (a :: l) = a ::ₘ Multiset.ofList l :=
    fun _ _ ↦ rfl
  have hlen : ys.length + 1 = xs.length := by
    have := congrArg Multiset.card hmult; simpa using this
  induction xs generalizing ys j with
  | nil => simp at hj
  | cons x xs' ih =>
    cases ys with
    | nil =>
      simp only [List.length_nil, zero_add] at hlen
      omega
    | cons y ys' =>
      rw [List.pairwise_cons] at hxs hys
      by_cases hxy : x = y
      · subst hxy
        have hmult' : Multiset.ofList ys' + {u} = Multiset.ofList xs' := by
          rw [hcons, hcons, Multiset.cons_add] at hmult
          exact (Multiset.cons_inj_right x).1 hmult
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, le_refl, true_and]
          simp only [List.length_cons] at hj hlen
          have hxs_pos : 0 < xs'.length := by omega
          refine ⟨hxs.1 _ (List.getElem_mem hxs_pos), fun hu ↦ ?_, fun _ ↦ trivial⟩
          exfalso
          have hu_mem : u ∈ xs' := Multiset.mem_coe.1
            (by rw [← hmult']; exact Multiset.mem_add.2 (Or.inr (Multiset.mem_singleton_self u)))
          obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.1 hu_mem
          have hle : xs'[0] ≤ u :=
            hxk ▸ hxs.2.rel_get_of_le (Fin.mk_le_mk.2 (Nat.zero_le k))
          linarith
        | succ j' =>
          simp only [List.getElem_cons_succ]
          exact ih hxs.2 hys.2 hmult' (by simpa using hj) (by simpa using hlen)
      · have hx_mem : x ∈ Multiset.ofList (y :: ys') + {u} := by
          rw [hmult]; exact Multiset.mem_coe.2 List.mem_cons_self
        have hy_mem : y ∈ Multiset.ofList (x :: xs') := by
          rw [← hmult]; exact Multiset.mem_add.2 (Or.inl (Multiset.mem_coe.2 List.mem_cons_self))
        rw [hcons] at hy_mem
        simp only [Multiset.mem_cons] at hy_mem
        have hxy_le : x ≤ y := hxs.1 y (hy_mem.resolve_left (Ne.symm hxy))
        rw [hcons] at hx_mem
        simp only [Multiset.cons_add, Multiset.mem_cons] at hx_mem
        rcases hx_mem with hxy' | hx_rest
        · exact absurd hxy' hxy
        · simp only [Multiset.mem_add, Multiset.mem_singleton] at hx_rest
          rcases hx_rest with hx_ys' | hxu
          · exact absurd (le_antisymm hxy_le (hys.1 x (Multiset.mem_coe.1 hx_ys'))) hxy
          · have heq_mult : Multiset.ofList (y :: ys') = Multiset.ofList xs' := by
              rw [hxu, Multiset.add_comm, Multiset.singleton_add, hcons] at hmult
              exact (Multiset.cons_inj_right u).1 hmult
            have hsort_y : (Multiset.ofList (y :: ys')).sort (· ≤ ·) = y :: ys' := by
              rw [Multiset.coe_sort]
              exact List.mergeSort_eq_self (· ≤ ·) (List.pairwise_cons.2 hys)
            have hsort_x : (Multiset.ofList xs').sort (· ≤ ·) = xs' := by
              rw [Multiset.coe_sort]
              exact List.mergeSort_eq_self (· ≤ ·) hxs.2
            have heq_list : y :: ys' = xs' := by rw [← hsort_y, ← hsort_x, heq_mult]
            rcases xs' with _ | ⟨z, zs'⟩
            · simp at heq_list
            · injection heq_list with hy_eq hys'_eq
              subst hy_eq hys'_eq
              cases j with
              | zero =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ]
                have hx0 : x ≤ (y :: ys')[0] := hxs.1 _ (List.getElem_mem (by simp))
                exact ⟨hx0, le_refl _, fun _ ↦ trivial,
                  fun hx_lt ↦ absurd (hxu ▸ hx_lt) (lt_irrefl x)⟩
              | succ j' =>
                simp only [List.getElem_cons_succ]
                have hj'_lt : j' < (y :: ys').length := by
                  simp only [List.length_cons] at hj ⊢; omega
                have hrel : (y :: ys')[j'] ≤ (y :: ys')[j' + 1] :=
                  hxs.2.rel_get_of_le (Nat.le_succ j')
                have hle : x ≤ (y :: ys')[j'] := hxs.1 _ (List.getElem_mem hj'_lt)
                exact ⟨hrel, le_refl _, fun _ ↦ trivial, fun hx_lt ↦ by linarith⟩

/-- Shared unpacking of a deterministic `empiricalMedian` shared-deletion example. -/
private lemma empiricalMedian_sde_gap_sep {n m : ℕ} {α Δ : ℝ}
    {S : Fin 2 → Multiset ℝ} {U : Multiset ℝ}
    (hsde : IsSharedDeletionExample n 2 m α Δ 0 0 (deterministicLearner empiricalMedian) S U) :
    (∀ i : Fin 2, (S i).card = n) ∧ (∀ i : Fin 2, U ≤ S i) ∧ U.card ≤ m ∧
    Δ ≤ |empiricalMedian (retainedDataset (S 1) U) -
      empiricalMedian (retainedDataset (S 0) U)| ∧
    empiricalMedian (S 0) = empiricalMedian (S 1) := by
  rw [isSharedDeletionExample_iff] at hsde
  obtain ⟨_, hα, _, _, _, ⟨hcard, hUS, hUm⟩, hcoll, E, hEmeas, hEsep, hEmass⟩ := hsde
  have hE_mem : ∀ i : Fin 2, empiricalMedian (retainedDataset (S i) U) ∈ E i := by
    intro i
    have hm := hEmass i
    rw [deterministicLearner_apply, Measure.real_def, Measure.dirac_apply' _ (hEmeas i)] at hm
    by_contra hnot
    rw [Set.indicator_of_notMem hnot] at hm
    norm_num at hm
  have hsep : Δ ≤ |empiricalMedian (retainedDataset (S 1) U) -
      empiricalMedian (retainedDataset (S 0) U)| := by
    simpa [Real.norm_eq_abs] using hEsep 1 0 (by decide) _ (hE_mem 1) _ (hE_mem 0)
  have hcoll_eq : empiricalMedian (S 0) = empiricalMedian (S 1) := by
    have h0 := hcoll 0 1 (by decide)
    rw [deterministicLearner_apply, deterministicLearner_apply, symMaxRenyiDiv_le_iff,
      ENNReal.ofReal_zero] at h0
    have hdirac := (renyiDiv_eq_zero_iff (ne_of_gt (ENNReal.ofReal_pos.2 (by linarith)))).1
      (le_antisymm h0.1 bot_le)
    have ha := congrArg (fun μ : Measure ℝ ↦ μ {empiricalMedian (S 0)}) hdirac
    rw [Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)] at ha
    by_contra hne
    simp [Ne.symm hne] at ha
  exact ⟨hcard, hUS, hUm, hsep, hcoll_eq⟩

/-- **Tightness of Example 3 (general range bound)**:
any shared-deletion example $(S_1, S_2, U)$ of `empiricalMedian` supported on $[-c, c]$
satisfies $\Delta \le 2c$. -/
theorem empiricalMedian_sde_gap_le_two_mul {c : ℝ} (hc : 0 < c) {n m : ℕ}
    {α Δ : ℝ} {S : Fin 2 → Multiset ℝ} {U : Multiset ℝ}
    (hsde : IsSharedDeletionExample n 2 m α Δ 0 0 (deterministicLearner empiricalMedian) S U)
    (hsupp : ∀ i : Fin 2, ∀ x ∈ S i, x ∈ Set.Icc (-c) c) :
    Δ ≤ 2 * c := by
  obtain ⟨_, _, _, hsep, _⟩ := empiricalMedian_sde_gap_sep hsde
  have hbounds : ∀ i : Fin 2, empiricalMedian (retainedDataset (S i) U) ∈ Set.Icc (-c) c := by
    intro i
    let ys := (retainedDataset (S i) U).sort (· ≤ ·)
    have hmem_ys : ∀ z ∈ ys, z ∈ Set.Icc (-c) c := fun z hz ↦
      hsupp i z (Multiset.mem_of_le (by rw [retainedDataset_eq_sub]; exact Multiset.sub_le_self _ _)
        ((Multiset.mem_sort _).1 hz))
    rw [empiricalMedian_def]
    dsimp only
    split_ifs with hk hodd
    · exact ⟨by linarith, by linarith⟩
    · have hk' : 0 < ys.length := Nat.pos_of_ne_zero hk
      exact hmem_ys _ (List.getElem_mem (by omega : ys.length / 2 < ys.length))
    · have hk' : 0 < ys.length := Nat.pos_of_ne_zero hk
      have h1 := hmem_ys _ (List.getElem_mem (by omega : ys.length / 2 - 1 < ys.length))
      have h2 := hmem_ys _ (List.getElem_mem (by omega : ys.length / 2 < ys.length))
      exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  rcases le_abs.1 hsep with h | h <;>
    linarith [h, (hbounds 0).1, (hbounds 0).2, (hbounds 1).1, (hbounds 1).2]

/-- **Tightness of Example 3 for odd $n = 2r - 1$ and $m \le 1$**:
any $(2, m, \Delta, |\cdot|; 0, 0)$-shared-deletion example for `empiricalMedian` on $[-c, c]$ with
$n = 2r - 1$ ($r \ge 2$) and $m \le 1$ satisfies $\Delta \le c$. -/
theorem empiricalMedian_odd_sde_gap_le {c : ℝ} (hc : 0 < c) {r m : ℕ} (hr : 2 ≤ r) (hm1 : m ≤ 1)
    {α Δ : ℝ} {S : Fin 2 → Multiset ℝ} {U : Multiset ℝ}
    (hsde : IsSharedDeletionExample (2 * r - 1) 2 m α Δ 0 0 (deterministicLearner empiricalMedian) S
    U)
    (hsupp : ∀ i : Fin 2, ∀ x ∈ S i, x ∈ Set.Icc (-c) c) :
    Δ ≤ c := by
  obtain ⟨hcard, hUS, hUm, hsep, hcoll_eq⟩ := empiricalMedian_sde_gap_sep hsde
  by_cases hU0 : U = 0
  · subst hU0
    simp only [retainedDataset_zero, hcoll_eq, sub_self, abs_zero] at hsep
    linarith
  · obtain ⟨u, huU⟩ := Multiset.exists_mem_of_ne_zero hU0
    have hU_eq : U = {u} := by
      have hle : {u} ≤ U := Multiset.singleton_le.2 huU
      have hcardU : U.card = 1 := by
        have : 1 ≤ U.card := Multiset.card_pos.2 hU0
        omega
      exact (Multiset.eq_of_le_of_card_le hle (by simp [hcardU])).symm
    let xs : Fin 2 → List ℝ := fun i ↦ (S i).sort (· ≤ ·)
    let ys : Fin 2 → List ℝ := fun i ↦ (retainedDataset (S i) U).sort (· ≤ ·)
    have hxs_len : ∀ i, (xs i).length = 2 * r - 1 := fun i ↦ by simp [xs, hcard i]
    have hys_len : ∀ i, (ys i).length = 2 * r - 2 := fun i ↦ by
      have hsub : (retainedDataset (S i) U).card + 1 = (S i).card := by
        have := congrArg Multiset.card (retainedDataset_add_cancel (hUS i))
        simpa [hU_eq] using this
      simp only [ys, Multiset.length_sort]; have := hcard i; omega
    have hmed_orig : ∀ i, empiricalMedian (S i) = (xs i)[r - 1]'(by rw [hxs_len]; omega) := by
      intro i
      have hsort : Multiset.ofList (xs i) = S i := Multiset.sort_eq (S i) (· ≤ ·)
      rw [← hsort, empiricalMedian_ofList_odd (Multiset.pairwise_sort _ _) (by omega) (hxs_len i)]
    have hmed_ret : ∀ i, empiricalMedian (retainedDataset (S i) U) =
        ((ys i)[r - 2]'(by rw [hys_len]; omega) + (ys i)[r - 1]'(by rw [hys_len]; omega)) / 2 := by
      intro i
      have hsort : Multiset.ofList (ys i) = retainedDataset (S i) U :=
        Multiset.sort_eq (retainedDataset (S i) U) (· ≤ ·)
      rw [← hsort]
      have hmed_ys := empiricalMedian_ofList_even
        (Multiset.pairwise_sort (retainedDataset (S i) U) (· ≤ ·))
        (r := r - 1) (by omega) (by rw [hys_len i]; omega)
      have getElem_idx_eq : ∀ (l : List ℝ) (a b : ℕ) (ha : a < l.length) (hb : b < l.length),
          a = b → l[a]'ha = l[b]'hb := by rintro l a _ ha hb rfl; rfl
      exact hmed_ys.trans (congrArg (· / 2) (congrArg (· + (ys i)[r - 1]'(by rw [hys_len i]; omega))
        (getElem_idx_eq (ys i) (r - 1 - 1) (r - 2) (by rw [hys_len i]; omega)
          (by rw [hys_len i]; omega) (by omega))))
    set M := empiricalMedian (S 0)
    have hM_eq : ∀ i, (xs i)[r - 1]'(by rw [hxs_len]; omega) = M := fun i ↦ by
      fin_cases i
      · exact (hmed_orig 0).symm
      · exact (hmed_orig 1).symm.trans hcoll_eq.symm
    have hmult : ∀ i, Multiset.ofList (ys i) + {u} = Multiset.ofList (xs i) := fun i ↦ by
      have h1 : Multiset.ofList (ys i) = retainedDataset (S i) U := Multiset.sort_eq _ _
      have h2 : Multiset.ofList (xs i) = S i := Multiset.sort_eq _ _
      rw [h1, h2, ← hU_eq]
      exact retainedDataset_add_cancel (hUS i)
    have hxs_bounds : ∀ i k (hk : k < (xs i).length), (xs i)[k] ∈ Set.Icc (-c) c := fun i k hk ↦
      hsupp i _ ((Multiset.mem_sort _).1 (List.getElem_mem hk))
    have hys_bounds : ∀ i k (hk : k < (ys i).length), (ys i)[k] ∈ Set.Icc (-c) c := fun i k hk ↦
      hsupp i _ (Multiset.mem_of_le (by rw [retainedDataset_eq_sub]; exact Multiset.sub_le_self _ _)
        ((Multiset.mem_sort _).1 (List.getElem_mem hk)))
    have hret_interval : ∀ i, empiricalMedian (retainedDataset (S i) U) ∈
        Set.Icc ((M - c) / 2) ((M + c) / 2) := by
      intro i
      have hdel_lo := sorted_single_delete_props (Multiset.pairwise_sort _ _)
        (Multiset.pairwise_sort _ _) (hmult i) (j := r - 2) (by rw [hxs_len]; omega)
      have hdel_hi := sorted_single_delete_props (Multiset.pairwise_sort _ _)
        (Multiset.pairwise_sort _ _) (hmult i) (j := r - 1) (by rw [hxs_len]; omega)
      have hr_idx : r - 2 + 1 = r - 1 := by omega
      simp only [hr_idx] at hdel_lo
      change (xs i)[r - 2]'(by rw [hxs_len]; omega) ≤ (ys i)[r - 2]'(by rw [hys_len]; omega) ∧
        (ys i)[r - 2]'(by rw [hys_len]; omega) ≤ (xs i)[r - 1]'(by rw [hxs_len]; omega) ∧
        (u < (xs i)[r - 1]'(by rw [hxs_len]; omega) →
          (ys i)[r - 2]'(by rw [hys_len]; omega) = (xs i)[r - 1]'(by rw [hxs_len]; omega)) ∧
        ((xs i)[r - 2]'(by rw [hxs_len]; omega) < u →
          (ys i)[r - 2]'(by rw [hys_len]; omega) =
            (xs i)[r - 2]'(by rw [hxs_len]; omega)) at hdel_lo
      change (xs i)[r - 1]'(by rw [hxs_len]; omega) ≤ (ys i)[r - 1]'(by rw [hys_len]; omega) ∧
        (ys i)[r - 1]'(by rw [hys_len]; omega) ≤ (xs i)[r - 1 + 1]'(by rw [hxs_len]; omega) ∧
        (u < (xs i)[r - 1 + 1]'(by rw [hxs_len]; omega) →
          (ys i)[r - 1]'(by rw [hys_len]; omega) = (xs i)[r - 1 + 1]'(by rw [hxs_len]; omega)) ∧
        ((xs i)[r - 1]'(by rw [hxs_len]; omega) < u →
          (ys i)[r - 1]'(by rw [hys_len]; omega) =
            (xs i)[r - 1]'(by rw [hxs_len]; omega)) at hdel_hi
      rw [hmed_ret i]
      have hy0_lo : -c ≤ (ys i)[r - 2]'(by rw [hys_len]; omega) := (hys_bounds i _ _).1
      have hy1_hi : (ys i)[r - 1]'(by rw [hys_len]; omega) ≤ c := (hys_bounds i _ _).2
      have hM_bound : -c ≤ M ∧ M ≤ c := by
        rw [← hM_eq i]; exact hxs_bounds i _ _
      rcases lt_trichotomy u M with hu_lt | hu_eq | hu_gt
      · have hy0_eq : (ys i)[r - 2]'(by rw [hys_len]; omega) =
            (xs i)[r - 1]'(by rw [hxs_len]; omega) :=
          hdel_lo.2.2.1 (by rw [hM_eq i]; exact hu_lt)
        have hy1_ge : (xs i)[r - 1]'(by rw [hxs_len]; omega) ≤
            (ys i)[r - 1]'(by rw [hys_len]; omega) := hdel_hi.1
        rw [hy0_eq, hM_eq i] at *
        exact ⟨by linarith, by linarith⟩
      · subst hu_eq
        have hy0_le : (ys i)[r - 2]'(by rw [hys_len]; omega) ≤ M :=
          hdel_lo.2.1.trans_eq (hM_eq i)
        have hy1_ge : M ≤ (ys i)[r - 1]'(by rw [hys_len]; omega) :=
          (hM_eq i).symm.trans_le hdel_hi.1
        exact ⟨by linarith, by linarith⟩
      · have hy0_le : (ys i)[r - 2]'(by rw [hys_len]; omega) ≤ M :=
          hdel_lo.2.1.trans_eq (hM_eq i)
        have hy1_eq : (ys i)[r - 1]'(by rw [hys_len]; omega) = M :=
          (hdel_hi.2.2.2 (by rw [hM_eq i]; exact hu_gt)).trans (hM_eq i)
        rw [hy1_eq]
        exact ⟨by linarith, by linarith⟩
    rcases le_abs.1 hsep with h | h <;>
      linarith [h, (hret_interval 0).1, (hret_interval 0).2, (hret_interval 1).1,
        (hret_interval 1).2]

/-- **Tightness of Example 3 for even $n = 2r$ and $m \le 2$**:
any $(2, m, \Delta, |\cdot|; 0, 0)$-shared-deletion example for `empiricalMedian` on $[-c, c]$ with
$n = 2r$ ($r \ge 2$) and $m \le 2$ satisfies $\Delta \le c$. -/
theorem empiricalMedian_even_sde_gap_le {c : ℝ} (hc : 0 < c) {r m : ℕ} (hr : 2 ≤ r) (hm2 : m ≤ 2)
    {α Δ : ℝ} {S : Fin 2 → Multiset ℝ} {U : Multiset ℝ}
    (hsde : IsSharedDeletionExample (2 * r) 2 m α Δ 0 0 (deterministicLearner empiricalMedian) S U)
    (hsupp : ∀ i : Fin 2, ∀ x ∈ S i, x ∈ Set.Icc (-c) c) :
    Δ ≤ c := by
  obtain ⟨hcard, hUS, hUm, hsep, hcoll_eq⟩ := empiricalMedian_sde_gap_sep hsde
  let xs : Fin 2 → List ℝ := fun i ↦ (S i).sort (· ≤ ·)
  have hxs_len : ∀ i, (xs i).length = 2 * r := fun i ↦ by simp [xs, hcard i]
  have hmed_orig : ∀ i, empiricalMedian (S i) =
      ((xs i)[r - 1]'(by rw [hxs_len]; omega) + (xs i)[r]'(by rw [hxs_len]; omega)) / 2 := by
    intro i
    have hsort : Multiset.ofList (xs i) = S i := Multiset.sort_eq (S i) (· ≤ ·)
    rw [← hsort, empiricalMedian_ofList_even (Multiset.pairwise_sort _ _) (by omega) (hxs_len i)]
  set M := empiricalMedian (S 0)
  have hM_avg : ∀ i, ((xs i)[r - 1]'(by rw [hxs_len]; omega) +
      (xs i)[r]'(by rw [hxs_len]; omega)) / 2 = M := fun i ↦ by
    fin_cases i
    · exact (hmed_orig 0).symm
    · exact (hmed_orig 1).symm.trans hcoll_eq.symm
  have hxs_le : ∀ i, (xs i)[r - 1]'(by rw [hxs_len]; omega) ≤ (xs i)[r]'(by rw [hxs_len]; omega) :=
    fun i ↦ (Multiset.pairwise_sort _ _).rel_get_of_le (Fin.mk_le_mk.2 (by omega))
  have hM_bracket : ∀ i, (xs i)[r - 1]'(by rw [hxs_len]; omega) ≤ M ∧
      M ≤ (xs i)[r]'(by rw [hxs_len]; omega) := fun i ↦ by
    have := hM_avg i; have := hxs_le i; exact ⟨by linarith, by linarith⟩
  have hxs_bounds : ∀ i k (hk : k < (xs i).length), (xs i)[k] ∈ Set.Icc (-c) c := fun i k hk ↦
    hsupp i _ ((Multiset.mem_sort _).1 (List.getElem_mem hk))
  have hM_bound : -c ≤ M ∧ M ≤ c := by
    have h0 := hxs_bounds 0 (r - 1) (by rw [hxs_len]; omega)
    have h1 := hxs_bounds 0 r (by rw [hxs_len]; omega)
    have := hM_bracket 0
    exact ⟨by linarith [h0.1], by linarith [h1.2]⟩
  have hU_card : U.card ≤ 2 := hUm.trans hm2
  interval_cases hUc : U.card
  · have hU0 : U = 0 := Multiset.card_eq_zero.1 hUc
    have hret0 : retainedDataset (S 0) U = S 0 := by rw [hU0]; exact retainedDataset_zero (S 0)
    have hret1 : retainedDataset (S 1) U = S 1 := by rw [hU0]; exact retainedDataset_zero (S 1)
    have hM0 : empiricalMedian (S 0) = M := rfl
    rw [hret0, hret1, ← hcoll_eq, hM0, sub_self, abs_zero] at hsep
    linarith
  · obtain ⟨u, huU⟩ := Multiset.card_eq_one.1 hUc
    let ys : Fin 2 → List ℝ := fun i ↦ (retainedDataset (S i) U).sort (· ≤ ·)
    have hys_len : ∀ i, (ys i).length = 2 * r - 1 := fun i ↦ by
      have hsub : (retainedDataset (S i) U).card + 1 = (S i).card := by
        have := congrArg Multiset.card (retainedDataset_add_cancel (hUS i))
        simpa [huU] using this
      simp only [ys, Multiset.length_sort]; have := hcard i; omega
    have hmed_ret : ∀ i, empiricalMedian (retainedDataset (S i) U) =
        (ys i)[r - 1]'(by rw [hys_len]; omega) := fun i ↦ by
      have hsort : Multiset.ofList (ys i) = retainedDataset (S i) U :=
        Multiset.sort_eq (retainedDataset (S i) U) (· ≤ ·)
      rw [← hsort, empiricalMedian_ofList_odd (Multiset.pairwise_sort _ _) (by omega) (hys_len i)]
    have hmult : ∀ i, Multiset.ofList (ys i) + {u} = Multiset.ofList (xs i) := fun i ↦ by
      have h1 : Multiset.ofList (ys i) = retainedDataset (S i) U := Multiset.sort_eq _ _
      have h2 : Multiset.ofList (xs i) = S i := Multiset.sort_eq _ _
      rw [h1, h2, ← huU]
      exact retainedDataset_add_cancel (hUS i)
    rcases lt_trichotomy u M with hu_lt | hu_eq | hu_gt
    · have hret_in : ∀ i, empiricalMedian (retainedDataset (S i) U) ∈
          Set.Icc M (min c (2 * M + c)) := fun i ↦ by
        have hdel := sorted_single_delete_props (Multiset.pairwise_sort _ _)
          (Multiset.pairwise_sort _ _) (hmult i) (j := r - 1) (by rw [hxs_len]; omega)
        have hy_eq : (ys i)[r - 1]'(by rw [hys_len]; omega) =
            (xs i)[r]'(by rw [hxs_len]; omega) := by
          have h := hdel.2.2.1 (by
            have : (xs i)[r - 1 + 1]'(by rw [hxs_len]; omega) =
                (xs i)[r]'(by rw [hxs_len]; omega) := by
              congr 1; omega
            rw [this]; exact hu_lt.trans_le (hM_bracket i).2)
          exact h.trans (by congr 1; omega)
        rw [hmed_ret i, hy_eq]
        have hx0 := (hxs_bounds i (r - 1) (by rw [hxs_len]; omega)).1
        have hx1 := (hxs_bounds i r (by rw [hxs_len]; omega)).2
        have havg := hM_avg i
        exact ⟨(hM_bracket i).2, le_min hx1 (by linarith)⟩
      have hmin1 : min c (2 * M + c) ≤ c := min_le_left _ _
      have hmin2 : min c (2 * M + c) ≤ 2 * M + c := min_le_right _ _
      rcases le_abs.1 hsep with h | h <;>
        linarith [h, (hret_in 0).1, (hret_in 0).2, (hret_in 1).1, (hret_in 1).2]
    · subst hu_eq
      have hret_eq : ∀ i, empiricalMedian (retainedDataset (S i) U) = M := fun i ↦ by
        have hdel := sorted_single_delete_props (Multiset.pairwise_sort _ _)
          (Multiset.pairwise_sort _ _) (hmult i) (j := r - 1) (by rw [hxs_len]; omega)
        have hy_lo : (xs i)[r - 1]'(by rw [hxs_len]; omega) ≤
            (ys i)[r - 1]'(by rw [hys_len]; omega) := hdel.1
        have hy_hi : (ys i)[r - 1]'(by rw [hys_len]; omega) ≤
            (xs i)[r]'(by rw [hxs_len]; omega) :=
          hdel.2.1.trans_eq (by congr 1; omega)
        have hu_mem : M ∈ xs i := (Multiset.mem_sort _).2
          (Multiset.mem_of_le (hUS i) (huU ▸ Multiset.mem_singleton_self M))
        obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.1 hu_mem
        have hxr : (xs i)[r - 1]'(by rw [hxs_len]; omega) = M ∧
            (xs i)[r]'(by rw [hxs_len]; omega) = M := by
          by_cases hkr : k ≤ r - 1
          · have h1 : M ≤ (xs i)[r - 1]'(by rw [hxs_len]; omega) := by
              rw [← hxk]
              exact (Multiset.pairwise_sort _ _).rel_get_of_le (Fin.mk_le_mk.2 hkr)
            have h2 := le_antisymm (hM_bracket i).1 h1
            have := hM_avg i
            exact ⟨h2, by linarith⟩
          · have h1 : (xs i)[r]'(by rw [hxs_len]; omega) ≤ M := by
              rw [← hxk]
              exact (Multiset.pairwise_sort _ _).rel_get_of_le (Fin.mk_le_mk.2 (by omega))
            have h2 := le_antisymm h1 (hM_bracket i).2
            have := hM_avg i
            exact ⟨by linarith, h2⟩
        rw [hmed_ret i]; linarith [hxr.1, hxr.2]
      rw [hret_eq 1, hret_eq 0, sub_self, abs_zero] at hsep
      linarith
    · have hret_in : ∀ i, empiricalMedian (retainedDataset (S i) U) ∈
          Set.Icc (max (-c) (2 * M - c)) M := fun i ↦ by
        have hdel := sorted_single_delete_props (Multiset.pairwise_sort _ _)
          (Multiset.pairwise_sort _ _) (hmult i) (j := r - 1) (by rw [hxs_len]; omega)
        have hy_eq : (ys i)[r - 1]'(by rw [hys_len]; omega) =
            (xs i)[r - 1]'(by rw [hxs_len]; omega) :=
          hdel.2.2.2 ((hM_bracket i).1.trans_lt hu_gt)
        rw [hmed_ret i, hy_eq]
        have hx0 := (hxs_bounds i (r - 1) (by rw [hxs_len]; omega)).1
        have hx1 := (hxs_bounds i r (by rw [hxs_len]; omega)).2
        have havg := hM_avg i
        exact ⟨max_le hx0 (by linarith), (hM_bracket i).1⟩
      have hmax1 : -c ≤ max (-c) (2 * M - c) := le_max_left _ _
      have hmax2 : 2 * M - c ≤ max (-c) (2 * M - c) := le_max_right _ _
      rcases le_abs.1 hsep with h | h <;>
        linarith [h, (hret_in 0).1, (hret_in 0).2, (hret_in 1).1, (hret_in 1).2]
  · obtain ⟨u, v, hU_eq⟩ := Multiset.card_eq_two.1 hUc
    wlog huv : u ≤ v generalizing u v
    · exact this v u (by rw [hU_eq, Multiset.pair_comm]) (le_of_not_ge huv)
    let zs : Fin 2 → List ℝ := fun i ↦ (retainedDataset (S i) {u}).sort (· ≤ ·)
    let ys : Fin 2 → List ℝ := fun i ↦ (retainedDataset (S i) U).sort (· ≤ ·)
    have hzs_len : ∀ i, (zs i).length = 2 * r - 1 := fun i ↦ by
      have hu_le : {u} ≤ S i := (Multiset.singleton_le.2 (by simp [hU_eq])).trans (hUS i)
      have hsub : (retainedDataset (S i) {u}).card + 1 = (S i).card := by
        have := congrArg Multiset.card (retainedDataset_add_cancel hu_le)
        simpa using this
      simp only [zs, Multiset.length_sort]; have := hcard i; omega
    have hys_len : ∀ i, (ys i).length = 2 * r - 2 := fun i ↦ by
      have hsub : (retainedDataset (S i) U).card + 2 = (S i).card := by
        have := congrArg Multiset.card (retainedDataset_add_cancel (hUS i))
        simpa [hU_eq] using this
      simp only [ys, Multiset.length_sort]; have := hcard i; omega
    have hmed_ret : ∀ i, empiricalMedian (retainedDataset (S i) U) =
        ((ys i)[r - 2]'(by rw [hys_len]; omega) + (ys i)[r - 1]'(by rw [hys_len]; omega)) / 2 := fun
        i ↦ by
      have hsort : Multiset.ofList (ys i) = retainedDataset (S i) U :=
        Multiset.sort_eq (retainedDataset (S i) U) (· ≤ ·)
      rw [← hsort]
      have hmed_ys := empiricalMedian_ofList_even
        (Multiset.pairwise_sort (retainedDataset (S i) U) (· ≤ ·))
        (r := r - 1) (by omega) (by rw [hys_len i]; omega)
      have getElem_idx_eq : ∀ (l : List ℝ) (a b : ℕ) (ha : a < l.length) (hb : b < l.length),
          a = b → l[a]'ha = l[b]'hb := by rintro l a _ ha hb rfl; rfl
      exact hmed_ys.trans (congrArg (· / 2) (congrArg (· + (ys i)[r - 1]'(by rw [hys_len i]; omega))
        (getElem_idx_eq (ys i) (r - 1 - 1) (r - 2) (by rw [hys_len i]; omega)
          (by rw [hys_len i]; omega) (by omega))))
    have hmult1 : ∀ i, Multiset.ofList (zs i) + {u} = Multiset.ofList (xs i) := fun i ↦ by
      have hu_le : {u} ≤ S i := (Multiset.singleton_le.2 (by simp [hU_eq])).trans (hUS i)
      have h1 : Multiset.ofList (zs i) = retainedDataset (S i) {u} := Multiset.sort_eq _ _
      have h2 : Multiset.ofList (xs i) = S i := Multiset.sort_eq _ _
      rw [h1, h2]
      exact retainedDataset_add_cancel hu_le
    have hmult2 : ∀ i, Multiset.ofList (ys i) + {v} = Multiset.ofList (zs i) := fun i ↦ by
      have hv_le : {v} ≤ S i - {u} := by
        rw [Multiset.le_iff_count]
        intro a
        have h := Multiset.le_iff_count.1 (hUS i) a
        have hpair : ({u, v} : Multiset ℝ) = {u} + {v} := by simp
        rw [hU_eq, hpair, Multiset.count_add] at h
        simp only [Multiset.count_sub, Multiset.count_singleton] at h ⊢
        split_ifs at h ⊢ <;> omega
      have hret_step : retainedDataset (S i) U = (S i - {u}) - {v} := by
        have hpair : ({u, v} : Multiset ℝ) = {u} + {v} := by simp
        rw [retainedDataset_eq_sub, hU_eq, hpair, Multiset.sub_add_eq_sub_sub]
      have h1 : Multiset.ofList (ys i) = retainedDataset (S i) U := Multiset.sort_eq _ _
      have h2 : Multiset.ofList (zs i) = retainedDataset (S i) {u} := Multiset.sort_eq _ _
      rw [h1, h2, hret_step, retainedDataset_eq_sub]
      exact Multiset.sub_add_cancel hv_le
    have hys_bounds : ∀ i k (hk : k < (ys i).length), (ys i)[k] ∈ Set.Icc (-c) c := fun i k hk ↦
      hsupp i _ (Multiset.mem_of_le (by rw [retainedDataset_eq_sub]; exact Multiset.sub_le_self _ _)
        ((Multiset.mem_sort _).1 (List.getElem_mem hk)))
    by_cases hv_lt_M : v < M
    · have hu_lt_M : u < M := huv.trans_lt hv_lt_M
      have hret_in : ∀ i, empiricalMedian (retainedDataset (S i) U) ∈
          Set.Icc M (min c (M + c)) := fun i ↦ by
        have h1_lo := sorted_single_delete_props (Multiset.pairwise_sort _ _)
          (Multiset.pairwise_sort _ _) (hmult1 i) (j := r - 1) (by rw [hxs_len]; omega)
        have h1_hi := sorted_single_delete_props (Multiset.pairwise_sort _ _)
          (Multiset.pairwise_sort _ _) (hmult1 i) (j := r) (by rw [hxs_len]; omega)
        have h2_lo := sorted_single_delete_props (Multiset.pairwise_sort _ _)
          (Multiset.pairwise_sort _ _) (hmult2 i) (j := r - 2) (by rw [hzs_len]; omega)
        have h2_hi := sorted_single_delete_props (Multiset.pairwise_sort _ _)
          (Multiset.pairwise_sort _ _) (hmult2 i) (j := r - 1) (by rw [hzs_len]; omega)
        have hxr_le_xr1 : (xs i)[r]'(by rw [hxs_len]; omega) ≤
            (xs i)[r + 1]'(by rw [hxs_len]; omega) :=
          (Multiset.pairwise_sort _ _).rel_get_of_le (Fin.mk_le_mk.2 (Nat.le_succ r))
        have hz_r1 : (zs i)[r - 1]'(by rw [hzs_len]; omega) =
            (xs i)[r]'(by rw [hxs_len]; omega) := by
          have h := h1_lo.2.2.1 (by
            have : (xs i)[r - 1 + 1]'(by rw [hxs_len]; omega) =
                (xs i)[r]'(by rw [hxs_len]; omega) := by
              congr 1; omega
            rw [this]; exact hu_lt_M.trans_le (hM_bracket i).2)
          exact h.trans (by congr 1; omega)
        have hz_r : (zs i)[r]'(by rw [hzs_len]; omega) = (xs i)[r + 1]'(by rw [hxs_len]; omega) :=
          h1_hi.2.2.1 (hu_lt_M.trans_le ((hM_bracket i).2.trans hxr_le_xr1))
        have hy_r2 : (ys i)[r - 2]'(by rw [hys_len]; omega) =
            (xs i)[r]'(by rw [hxs_len]; omega) := by
          have h := h2_lo.2.2.1 (by
            have : (zs i)[r - 2 + 1]'(by rw [hzs_len]; omega) =
                (zs i)[r - 1]'(by rw [hzs_len]; omega) := by congr 1; omega
            rw [this, hz_r1]; exact hv_lt_M.trans_le (hM_bracket i).2)
          exact (h.trans (by congr 1; omega)).trans hz_r1
        have hy_r1 : (ys i)[r - 1]'(by rw [hys_len]; omega) =
            (xs i)[r + 1]'(by rw [hxs_len]; omega) := by
          have h := h2_hi.2.2.1 (by
            have : (zs i)[r - 1 + 1]'(by rw [hzs_len]; omega) =
                (zs i)[r]'(by rw [hzs_len]; omega) := by congr 1; omega
            rw [this, hz_r]; exact hv_lt_M.trans_le ((hM_bracket i).2.trans hxr_le_xr1))
          exact (h.trans (by congr 1; omega)).trans hz_r
        rw [hmed_ret i, hy_r2, hy_r1]
        have hy0_lo : -c ≤ (ys i)[r - 2]'(by rw [hys_len]; omega) := (hys_bounds i _ _).1
        have hy1_hi : (ys i)[r - 1]'(by rw [hys_len]; omega) ≤ c := (hys_bounds i _ _).2
        rw [hy_r2] at hy0_lo; rw [hy_r1] at hy1_hi
        have hx_lo : -c ≤ (xs i)[r - 1]'(by rw [hxs_len]; omega) := (hxs_bounds i _ _).1
        have havg := hM_avg i
        exact ⟨by linarith [(hM_bracket i).2, hxr_le_xr1], le_min (by linarith) (by linarith)⟩
      have hmin1 : min c (M + c) ≤ c := min_le_left _ _
      have hmin2 : min c (M + c) ≤ M + c := min_le_right _ _
      rcases le_abs.1 hsep with h | h <;>
        linarith [h, (hret_in 0).1, (hret_in 0).2, (hret_in 1).1, (hret_in 1).2]
    · by_cases hM_lt_u : M < u
      · have hM_lt_v : M < v := hM_lt_u.trans_le huv
        have hret_in : ∀ i, empiricalMedian (retainedDataset (S i) U) ∈
            Set.Icc (max (-c) (M - c)) M := fun i ↦ by
          have h1_lo := sorted_single_delete_props (Multiset.pairwise_sort _ _)
            (Multiset.pairwise_sort _ _) (hmult1 i) (j := r - 2) (by rw [hxs_len]; omega)
          have h1_hi := sorted_single_delete_props (Multiset.pairwise_sort _ _)
            (Multiset.pairwise_sort _ _) (hmult1 i) (j := r - 1) (by rw [hxs_len]; omega)
          have h2_lo := sorted_single_delete_props (Multiset.pairwise_sort _ _)
            (Multiset.pairwise_sort _ _) (hmult2 i) (j := r - 2) (by rw [hzs_len]; omega)
          have h2_hi := sorted_single_delete_props (Multiset.pairwise_sort _ _)
            (Multiset.pairwise_sort _ _) (hmult2 i) (j := r - 1) (by rw [hzs_len]; omega)
          have hxr2_le_xr1 : (xs i)[r - 2]'(by rw [hxs_len]; omega) ≤
              (xs i)[r - 1]'(by rw [hxs_len]; omega) :=
            (Multiset.pairwise_sort _ _).rel_get_of_le (Fin.mk_le_mk.2 (by omega))
          have hz_r2 : (zs i)[r - 2]'(by rw [hzs_len]; omega) =
              (xs i)[r - 2]'(by rw [hxs_len]; omega) :=
            h1_lo.2.2.2 ((hxr2_le_xr1.trans (hM_bracket i).1).trans_lt hM_lt_u)
          have hz_r1 : (zs i)[r - 1]'(by rw [hzs_len]; omega) =
              (xs i)[r - 1]'(by rw [hxs_len]; omega) :=
            h1_hi.2.2.2 ((hM_bracket i).1.trans_lt hM_lt_u)
          have hy_r2 : (ys i)[r - 2]'(by rw [hys_len]; omega) =
              (xs i)[r - 2]'(by rw [hxs_len]; omega) :=
            (h2_lo.2.2.2 (hz_r2.trans_lt ((hxr2_le_xr1.trans (hM_bracket i).1).trans_lt
              hM_lt_v))).trans hz_r2
          have hy_r1 : (ys i)[r - 1]'(by rw [hys_len]; omega) =
              (xs i)[r - 1]'(by rw [hxs_len]; omega) :=
            (h2_hi.2.2.2 (hz_r1.trans_lt ((hM_bracket i).1.trans_lt hM_lt_v))).trans hz_r1
          rw [hmed_ret i, hy_r2, hy_r1]
          have hy0_lo : -c ≤ (ys i)[r - 2]'(by rw [hys_len]; omega) := (hys_bounds i _ _).1
          rw [hy_r2] at hy0_lo
          have hx_hi : (xs i)[r]'(by rw [hxs_len]; omega) ≤ c := (hxs_bounds i _ _).2
          have havg := hM_avg i
          exact ⟨max_le (by linarith) (by linarith), by linarith [(hM_bracket i).1, hxr2_le_xr1]⟩
        have hmax1 : -c ≤ max (-c) (M - c) := le_max_left _ _
        have hmax2 : M - c ≤ max (-c) (M - c) := le_max_right _ _
        rcases le_abs.1 hsep with h | h <;>
          linarith [h, (hret_in 0).1, (hret_in 0).2, (hret_in 1).1, (hret_in 1).2]
      · push Not at hv_lt_M hM_lt_u
        have hret_in : ∀ i, empiricalMedian (retainedDataset (S i) U) ∈
            Set.Icc ((M - c) / 2) ((M + c) / 2) := fun i ↦ by
          have h1_lo := sorted_single_delete_props (Multiset.pairwise_sort _ _)
            (Multiset.pairwise_sort _ _) (hmult1 i) (j := r - 2) (by rw [hxs_len]; omega)
          have h1_hi := sorted_single_delete_props (Multiset.pairwise_sort _ _)
            (Multiset.pairwise_sort _ _) (hmult1 i) (j := r - 1) (by rw [hxs_len]; omega)
          have h2_lo := sorted_single_delete_props (Multiset.pairwise_sort _ _)
            (Multiset.pairwise_sort _ _) (hmult2 i) (j := r - 2) (by rw [hzs_len]; omega)
          have h2_hi := sorted_single_delete_props (Multiset.pairwise_sort _ _)
            (Multiset.pairwise_sort _ _) (hmult2 i) (j := r - 1) (by rw [hzs_len]; omega)
          have hy_r2_le_M : (ys i)[r - 2]'(by rw [hys_len]; omega) ≤ M := by
            have hz_le : (zs i)[r - 2]'(by rw [hzs_len]; omega) ≤ M :=
              (h1_lo.2.1.trans_eq (by congr 1; omega)).trans (hM_bracket i).1
            by_cases hv_gt : (zs i)[r - 2]'(by rw [hzs_len]; omega) < v
            · rw [h2_lo.2.2.2 hv_gt]; exact hz_le
            · push Not at hv_gt
              have hvM : v = M := le_antisymm (hv_gt.trans hz_le) hv_lt_M
              have hy_le_zr1 : (ys i)[r - 2]'(by rw [hys_len]; omega) ≤
                  (zs i)[r - 1]'(by rw [hzs_len]; omega) :=
                h2_lo.2.1.trans_eq (by congr 1; omega)
              have hz_r1 : (zs i)[r - 1]'(by rw [hzs_len]; omega) ≤
                  (xs i)[r]'(by rw [hxs_len]; omega) :=
                h1_hi.2.1.trans_eq (by congr 1; omega)
              have hv_mem : M ∈ S i := hvM ▸ Multiset.mem_of_le (hUS i) (by simp [hU_eq])
              obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.1 ((Multiset.mem_sort (· ≤ ·)).2 hv_mem)
              have hxr : (xs i)[r]'(by rw [hxs_len]; omega) = M := by
                by_cases hkr : k ≤ r - 1
                · have h1 : M ≤ (xs i)[r - 1]'(by rw [hxs_len]; omega) := by
                    rw [← hxk]
                    exact (Multiset.pairwise_sort _ _).rel_get_of_le (Fin.mk_le_mk.2 hkr)
                  have := hM_avg i; have := (hM_bracket i).1; linarith
                · have h1 : (xs i)[r]'(by rw [hxs_len]; omega) ≤ M := by
                    rw [← hxk]
                    exact (Multiset.pairwise_sort _ _).rel_get_of_le (Fin.mk_le_mk.2 (by omega))
                  exact le_antisymm h1 (hM_bracket i).2
              exact hy_le_zr1.trans (hz_r1.trans_eq hxr)
          have hM_le_hy_r1 : M ≤ (ys i)[r - 1]'(by rw [hys_len]; omega) := by
            by_cases hu_lt : u < M
            · have hz_r1 : (zs i)[r - 1]'(by rw [hzs_len]; omega) =
                  (xs i)[r]'(by rw [hxs_len]; omega) := by
                have h := h1_hi.2.2.1 (by
                  have : (xs i)[r - 1 + 1]'(by rw [hxs_len]; omega) =
                      (xs i)[r]'(by rw [hxs_len]; omega) := by congr 1; omega
                  rw [this]; exact hu_lt.trans_le (hM_bracket i).2)
                exact h.trans (by congr 1; omega)
              exact ((hM_bracket i).2.trans_eq hz_r1.symm).trans h2_hi.1
            · push Not at hu_lt
              have huM : u = M := le_antisymm hM_lt_u hu_lt
              have hu_mem : M ∈ S i := huM ▸ Multiset.mem_of_le (hUS i) (by simp [hU_eq])
              obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.1 ((Multiset.mem_sort (· ≤ ·)).2 hu_mem)
              have hxr : (xs i)[r - 1]'(by rw [hxs_len]; omega) = M := by
                by_cases hkr : k ≤ r - 1
                · have h1 : M ≤ (xs i)[r - 1]'(by rw [hxs_len]; omega) := by
                    rw [← hxk]
                    exact (Multiset.pairwise_sort _ _).rel_get_of_le (Fin.mk_le_mk.2 hkr)
                  exact le_antisymm (hM_bracket i).1 h1
                · have h1 : (xs i)[r]'(by rw [hxs_len]; omega) ≤ M := by
                    rw [← hxk]
                    exact (Multiset.pairwise_sort _ _).rel_get_of_le (Fin.mk_le_mk.2 (by omega))
                  have := hM_avg i; have := (hM_bracket i).2; linarith
              exact (hxr.symm.trans_le h1_hi.1).trans h2_hi.1
          rw [hmed_ret i]
          have hy0_lo : -c ≤ (ys i)[r - 2]'(by rw [hys_len]; omega) := (hys_bounds i _ _).1
          have hy1_hi : (ys i)[r - 1]'(by rw [hys_len]; omega) ≤ c := (hys_bounds i _ _).2
          exact ⟨by linarith, by linarith⟩
        rcases le_abs.1 hsep with h | h <;>
          linarith [h, (hret_in 0).1, (hret_in 0).2, (hret_in 1).1, (hret_in 1).2]

end EmpiricalMedianTightness

end Papers.arxiv_2610_10519
