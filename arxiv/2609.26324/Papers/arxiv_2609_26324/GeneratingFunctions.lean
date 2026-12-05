module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Chen, "Proofs of two conjectures of
   Berkovich and Dhar on hook lengths", arXiv:2609.26324, https://arxiv.org/abs/2609.26324.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26324.PartitionHooks
public import Papers.arxiv_2609_26324.QSeriesInequalities

/-!
# Hook-Length-Two Generating Functions and Analytic Proofs (`arXiv:2609.26324v1`)

Formalization under standard Lean axioms of the generating functions for bounded odd and distinct
partitions and for unordered pairs of cells of hook length two, together with the Section 3 analytic
proof of the strengthened hook-pair inequality and the Berkovich–Dhar hook-pair conjecture from
Rong Chen, *Proofs of two conjectures of Berkovich and Dhar on hook lengths* (`arXiv:2609.26324v1`).

## Main declarations

- `PowerSeries.boundedOddsSeries`, `PowerSeries.boundedOddsSeries_eq_ring`,
  `PowerSeries.boundedOddsSeries_eq`, `PowerSeries.boundedDistinctsSeries`,
  `PowerSeries.boundedDistinctsSeries_eq`: ordinary generating series of `Nat.Partition.boundedOdds`
  and `Nat.Partition.boundedDistincts` and their finite $q$-Pochhammer evaluations.
- `PowerSeries.oddHookTwoPairSeries`, `PowerSeries.distinctHookTwoPairSeries`: generating series
  $\sum_{n, m \ge 0} \binom{m}{2} a_2(L, m, n) X^n$ and
  $\sum_{n, m \ge 0} \binom{m}{2} b_2(L, m, n) X^n$, with coefficient, base-change, nonnegativity,
  and small-$L$ vanishing APIs (`PowerSeries.coeff_oddHookTwoPairSeries`,
  `PowerSeries.coeff_distinctHookTwoPairSeries`, `PowerSeries.map_oddHookTwoPairSeries`,
  `PowerSeries.map_distinctHookTwoPairSeries`, `PowerSeries.oddHookTwoPairSeries_one`,
  `PowerSeries.distinctHookTwoPairSeries_two`, `PowerSeries.distinctHookTwoPairSeries_three`).
- `PowerSeries.oddHookTwoPairSeries_eq_ring`, `PowerSeries.oddHookTwoPairSeries_eq`,
  `PowerSeries.oddHookTwoPairSeries_lower_bound_ring`,
  `PowerSeries.oddHookTwoPairSeries_lower_bound`: exact Berkovich–Dhar generating function for pairs
  of hook-length-two cells in bounded odd partitions (incorporating the corrected mixed term
  `PowerSeries.mixedOddHookSum`) and its two-term lower bound.
- `PowerSeries.distinctHookTwoPairSeries_eq_general`,
  `PowerSeries.distinctHookTwoPairSeries_two_mul_eq`: Berkovich–Dhar closed-form generating function
  $X^6 \binom{M - 2}{2}_X (-X^3; X)_{M - 4}$ for pairs of hook-length-two cells in bounded distinct
  partitions ($M \ge 4$) and its specialization to $M = 2L$ ($L \ge 2$).
- `PowerSeries.distinctHookTwoPairSeries_coeffLe_oddHookTwoPairSeries`,
  `Nat.Partition.sum_choose_two_distinctHookTwoCount_two_mul_le_analytic`,
  `Nat.Partition.berkovich_dhar_hook_pair_conjecture_analytic`,
  `Nat.Partition.sum_choose_two_distinctHookTwoCount_le_ceil_half_analytic`: Section 3 analytic
  proof of the strengthened hook-pair inequality, the Berkovich–Dhar hook-pair conjecture, and the
  common largest-part bound corollary, plus concrete degree-$6$ benchmark evaluations
  (`PowerSeries.coeff_distinctHookTwoPairSeries_four_six`,
  `PowerSeries.coeff_oddHookTwoPairSeries_two_six`).

## Source correspondence

Corresponds to `d-b_conj.tex` (`arXiv:2609.26324v1`):
- Section 1, Conjecture , Theorem  (`\eqref{e4}`), Corollary ,
  and common largest-part bound (lines 124–167):
  `Nat.Partition.sum_choose_two_distinctHookTwoCount_two_mul_le_analytic`,
  `Nat.Partition.berkovich_dhar_hook_pair_conjecture_analytic`,
  `Nat.Partition.sum_choose_two_distinctHookTwoCount_le_ceil_half_analytic`.
- Section 3, Proof of , `\eqref{odd}`, `\eqref{dist}`, and coefficient comparison
  (lines 493–536): `PowerSeries.oddHookTwoPairSeries`, `PowerSeries.distinctHookTwoPairSeries`,
  `PowerSeries.oddHookTwoPairSeries_eq_ring`, `PowerSeries.oddHookTwoPairSeries_eq`,
  `PowerSeries.oddHookTwoPairSeries_lower_bound_ring`,
  `PowerSeries.oddHookTwoPairSeries_lower_bound`,
  `PowerSeries.distinctHookTwoPairSeries_eq_general`,
  `PowerSeries.distinctHookTwoPairSeries_two_mul_eq`,
  `PowerSeries.distinctHookTwoPairSeries_coeffLe_oddHookTwoPairSeries`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset PowerSeries

/-! ### Private Multiset and Partition Sub-Multiset Erasure Helpers -/

namespace Nat.Partition

private theorem hookCount_eq_of_parts_eq {n₁ n₂ : ℕ} {p₁ : n₁.Partition} {p₂ : n₂.Partition}
    (h : p₁.parts = p₂.parts) (t : ℕ) : p₁.hookCount t = p₂.hookCount t := by
  have hn : n₁ = n₂ := by rw [← p₁.parts_sum, ← p₂.parts_sum, h]
  subst hn; rw [Nat.Partition.ext h]

private theorem sum_le_of_le_parts {n : ℕ} {p : n.Partition} {s : Multiset ℕ}
    (hs : s ≤ p.parts) : s.sum ≤ n := by
  have hsum : (p.parts - s).sum + s.sum = n := by
    rw [← Multiset.sum_add, tsub_add_cancel_of_le hs, p.parts_sum]
  omega

private def erasePartsOfEq {m n : ℕ} (p : n.Partition) {s : Multiset ℕ} (hs : s ≤ p.parts)
    (hm : m + s.sum = n) : m.Partition :=
  ⟨p.parts - s, fun hx ↦ p.parts_pos (Multiset.mem_of_le tsub_le_self hx), by
    have hsum : (p.parts - s).sum + s.sum = n := by
      rw [← Multiset.sum_add, tsub_add_cancel_of_le hs, p.parts_sum]
    omega⟩

@[simp]
private theorem erasePartsOfEq_parts {m n : ℕ} (p : n.Partition) {s : Multiset ℕ}
    (hs : s ≤ p.parts) (hm : m + s.sum = n) : (erasePartsOfEq p hs hm).parts = p.parts - s := rfl

private theorem card_filter_le_parts_boundedOdds (L n : ℕ) {s : Multiset ℕ}
    (hodd : ∀ x ∈ s, Odd x ∧ x ≤ 2 * L - 1) :
    #{p ∈ boundedOdds L n | s ≤ p.parts} =
      if s.sum ≤ n then #(boundedOdds L (n - s.sum)) else 0 := by
  have hs_pos : ∀ x ∈ s, 0 < x := fun x hx ↦ by obtain ⟨⟨k, rfl⟩, _⟩ := hodd x hx; omega
  split_ifs with hle
  · have hn : n - s.sum + s.sum = n := Nat.sub_add_cancel hle
    refine Finset.card_bij (fun p hp ↦ erasePartsOfEq p (Finset.mem_filter.mp hp).2 hn) ?_ ?_ ?_
    · intro p hp
      have hp' := mem_boundedOdds_iff_odd_and_le.mp (Finset.mem_filter.mp hp).1
      exact mem_boundedOdds_iff_odd_and_le.mpr fun x hx ↦
        hp' x (Multiset.mem_of_le tsub_le_self hx)
    · intro p₁ hp₁ p₂ hp₂ heq
      have hsub : p₁.parts - s = p₂.parts - s := congrArg Partition.parts heq
      refine Nat.Partition.ext ?_
      rw [← tsub_add_cancel_of_le (Finset.mem_filter.mp hp₁).2, hsub,
        tsub_add_cancel_of_le (Finset.mem_filter.mp hp₂).2]
    · intro q hq
      let p := q.adjoinPartsOfEq s hs_pos hn
      have hp_mem : p ∈ boundedOdds L n := adjoinPartsOfEq_mem_boundedOdds le_rfl hq hs_pos hodd hn
      have hs_le : s ≤ p.parts := by
        rw [adjoinPartsOfEq_parts, Multiset.le_iff_count]; intro a; rw [Multiset.count_add]; omega
      refine ⟨p, Finset.mem_filter.mpr ⟨hp_mem, hs_le⟩, Nat.Partition.ext ?_⟩
      rw [erasePartsOfEq_parts, adjoinPartsOfEq_parts, add_tsub_cancel_right]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun _ hp ↦ hle (sum_le_of_le_parts (Finset.mem_filter.mp hp).2)

private theorem boundedOdds_zero_left_of_pos {n : ℕ} (hn : 0 < n) : boundedOdds 0 n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
  have hne : p.parts ≠ 0 := fun h0 ↦ by
    have hsum := p.parts_sum; rw [h0, Multiset.sum_zero] at hsum; omega
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  have := p.parts_pos hx; have := (mem_boundedOdds.mp hp).2 x hx; omega

private theorem card_boundedOdds_succ (L n : ℕ) :
    #(boundedOdds (L + 1) n) =
      #(boundedOdds L n) +
        if 2 * L + 1 ≤ n then #(boundedOdds (L + 1) (n - (2 * L + 1))) else 0 := by
  rw [← Finset.card_filter_add_card_filter_not (s := boundedOdds (L + 1) n)
    (p := fun p : n.Partition ↦ 2 * L + 1 ∈ p.parts), add_comm]
  congr 1
  · congr 1; ext p; simp only [Finset.mem_filter, mem_boundedOdds_iff_odd_and_le]
    refine ⟨fun ⟨hp, hnot⟩ x hx ↦ ?_, fun hp ↦ ?_⟩
    · obtain ⟨⟨r, rfl⟩, hxle⟩ := hp x hx
      have hne : 2 * r + 1 ≠ 2 * L + 1 := fun heq ↦ hnot (heq ▸ hx)
      exact ⟨⟨r, rfl⟩, by omega⟩
    · exact ⟨fun x hx ↦ ⟨(hp x hx).1, by have := (hp x hx).2; omega⟩,
        fun hm ↦ by have := (hp _ hm).2; omega⟩
  · have hfilt : {p ∈ boundedOdds (L + 1) n | 2 * L + 1 ∈ p.parts} =
        {p ∈ boundedOdds (L + 1) n | ({2 * L + 1} : Multiset ℕ) ≤ p.parts} := by
      ext p; simp [Multiset.singleton_le]
    have hodd : ∀ x ∈ ({2 * L + 1} : Multiset ℕ), Odd x ∧ x ≤ 2 * (L + 1) - 1 := by
      intro x hx; rw [Multiset.mem_singleton.mp hx]; exact ⟨⟨L, rfl⟩, by omega⟩
    have hcard :=
      (congrArg Finset.card hfilt).trans (card_filter_le_parts_boundedOdds (L + 1) n hodd)
    rwa [Multiset.sum_singleton] at hcard

private theorem boundedDistincts_zero_left_of_pos {n : ℕ} (hn : 0 < n) :
    boundedDistincts 0 n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
  have hne : p.parts ≠ 0 := fun h0 ↦ by
    have hsum := p.parts_sum; rw [h0, Multiset.sum_zero] at hsum; omega
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
  have := p.parts_pos hx; have := (mem_boundedDistincts.mp hp).2 x hx; omega

private theorem filter_notMem_boundedDistincts {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    {p ∈ boundedDistincts M n | M ∉ p.parts} = boundedDistincts (M - 1) n := by
  ext p; simp only [Finset.mem_filter, mem_boundedDistincts_iff_nodup_and_le]
  exact ⟨fun ⟨⟨hnd, hle⟩, hnot⟩ ↦ ⟨hnd, fun x hx ↦ by
      have := hle x hx; have : x ≠ M := fun h ↦ hnot (h ▸ hx); omega⟩,
    fun ⟨hnd, hle⟩ ↦ ⟨⟨hnd, fun x hx ↦ (hle x hx).trans (by omega)⟩,
      fun hm ↦ by have := hle M hm; omega⟩⟩

private theorem erasePartsOfEq_mem_boundedDistincts {M m n : ℕ} {p : n.Partition}
    (hp : p ∈ boundedDistincts M n) (hs : ({M} : Multiset ℕ) ≤ p.parts)
    (hm : m + ({M} : Multiset ℕ).sum = n) :
    erasePartsOfEq p hs hm ∈ boundedDistincts (M - 1) m := by
  obtain ⟨hnd, hle⟩ := mem_boundedDistincts_iff_nodup_and_le.mp hp
  rw [mem_boundedDistincts_iff_nodup_and_le, erasePartsOfEq_parts]
  have hnd_sub : (p.parts - {M}).Nodup :=
    Multiset.nodup_iff_count_le_one.mpr fun a ↦ by
      rw [Multiset.count_sub]
      exact (Nat.sub_le _ _).trans (Multiset.nodup_iff_count_le_one.mp hnd a)
  refine ⟨hnd_sub, fun x hx ↦ ?_⟩
  have hxp : x ∈ p.parts := Multiset.mem_of_le tsub_le_self hx
  have hxM : x ≠ M := fun h ↦ by
    subst h; have hc1 := Multiset.nodup_iff_count_le_one.mp hnd x
    have hcpos := Multiset.count_pos.mpr hx
    rw [Multiset.count_sub, Multiset.count_singleton_self] at hcpos; omega
  have := hle x hxp; omega

private theorem hookCount_two_of_mem_boundedDistincts {M n : ℕ} {p : n.Partition}
    (hp : p ∈ boundedDistincts M n) :
    p.hookCount 2 = #{x ∈ Finset.Icc 2 M | x ∈ p.parts ∧ x - 1 ∉ p.parts} := by
  have hrow0 : (YoungDiagram.ofPartition p).rowLen 0 ≤ M := by
    rw [← largestPart_eq_rowLen_zero]; exact (mem_boundedDistincts_iff_largestPart_le.mp hp).2
  obtain ⟨hnodup, hle⟩ := mem_boundedDistincts_iff_nodup_and_le.mp hp
  rw [hookCount_def, YoungDiagram.hookCount_two_eq_card_filter _ hrow0]
  simp only [YoungDiagram.rowMult_ofPartition]
  have hsecond : #{m ∈ Finset.range M | 2 ≤ p.parts.count (m + 1)} = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro m hm
    have := Multiset.nodup_iff_count_le_one.mp hnodup (m + 1)
    have := (Finset.mem_filter.mp hm).2; omega
  rw [hsecond, add_zero]
  refine Finset.card_bij (fun m _ ↦ m + 2) ?_ (fun _ _ _ _ h ↦ by omega) ?_
  · intro m hm; rw [Finset.mem_filter, Finset.mem_range] at hm
    have hmem2 : m + 2 ∈ p.parts := Multiset.count_pos.mp hm.2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle _ hmem2⟩, hmem2,
      Multiset.count_eq_zero.mp hm.2.2⟩
  · intro x hx; rw [Finset.mem_filter, Finset.mem_Icc] at hx
    exact ⟨x - 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      (show x - 2 + 2 = x by omega).symm ▸ Multiset.count_pos.mpr hx.2.1,
      (show x - 2 + 1 = x - 1 by omega).symm ▸ Multiset.count_eq_zero.mpr hx.2.2⟩, by omega⟩

private theorem hookCount_two_eq_zero_of_mem_boundedDistincts_le_one {M n : ℕ} (hM : M ≤ 1)
    {p : n.Partition} (hp : p ∈ boundedDistincts M n) : p.hookCount 2 = 0 := by
  rw [hookCount_two_of_mem_boundedDistincts hp,
    Finset.Icc_eq_empty (by omega : ¬ 2 ≤ M), Finset.filter_empty, Finset.card_empty]

private theorem hookCount_two_adjoinParts_singleton {M m : ℕ} (hM : 2 ≤ M)
    {q : m.Partition} (hq : q ∈ boundedDistincts (M - 1) m)
    {hs : ∀ x ∈ ({M} : Multiset ℕ), 0 < x} :
    (q.adjoinParts {M} hs).hookCount 2 = q.hookCount 2 + if M - 1 ∉ q.parts then 1 else 0 := by
  let p := q.adjoinParts {M} hs
  obtain ⟨hq_nd, hq_le⟩ := mem_boundedDistincts_iff_nodup_and_le.mp hq
  have hp : p ∈ boundedDistincts M (m + ({M} : Multiset ℕ).sum) := by
    rw [mem_boundedDistincts_iff_nodup_and_le, adjoinParts_parts, Multiset.nodup_add]
    refine ⟨⟨hq_nd, Multiset.nodup_singleton M, Multiset.disjoint_left.mpr fun {x} hxp hxs ↦ ?_⟩,
      fun x hx ↦ (Multiset.mem_add.mp hx).elim (fun h ↦ (hq_le x h).trans (by omega))
        fun h ↦ by rw [Multiset.mem_singleton.mp h]⟩
    rw [Multiset.mem_singleton.mp hxs] at hxp; have := hq_le M hxp; omega
  rw [hookCount_two_of_mem_boundedDistincts hp, hookCount_two_of_mem_boundedDistincts hq]
  have hIcc : Finset.Icc 2 M = insert M (Finset.Icc 2 (M - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotMem : M ∉ Finset.Icc 2 (M - 1) := by rw [Finset.mem_Icc]; omega
  have hrest : {x ∈ Finset.Icc 2 (M - 1) | x ∈ p.parts ∧ x - 1 ∉ p.parts} =
      {x ∈ Finset.Icc 2 (M - 1) | x ∈ q.parts ∧ x - 1 ∉ q.parts} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc, p, adjoinParts_parts, Multiset.mem_add,
      Multiset.mem_singleton]
    refine and_congr_right fun hx ↦ ?_
    have hxne : x ≠ M := by omega
    have hx1ne : x - 1 ≠ M := by omega
    simp [hxne, hx1ne]
  have hpM : M ∈ p.parts ∧ (M - 1 ∉ p.parts ↔ M - 1 ∉ q.parts) := by
    simp only [p, adjoinParts_parts, Multiset.mem_add, Multiset.mem_singleton, or_true, true_and]
    have hne : M - 1 ≠ M := by omega
    simp [hne]
  rw [hIcc, Finset.filter_insert]
  by_cases hqM1 : M - 1 ∉ q.parts
  · have hcond : M ∈ p.parts ∧ M - 1 ∉ p.parts := ⟨hpM.1, hpM.2.mpr hqM1⟩
    simp [hqM1, hcond, hnotMem, hrest]
  · have hcond : ¬(M ∈ p.parts ∧ M - 1 ∉ p.parts) := fun h ↦ hqM1 (hpM.2.mp h.2)
    simp [hqM1, hcond, hrest]

private theorem sum_boundedDistincts_mem_max {R : Type*} [AddCommMonoid R] {M : ℕ} (hM : 1 ≤ M)
    (n : ℕ) (w : ℕ → R) :
    (∑ p ∈ {p ∈ boundedDistincts M n | M ∈ p.parts}, w (p.hookCount 2)) =
      if M ≤ n then
        ∑ q ∈ boundedDistincts (M - 1) (n - M),
          w ((q.adjoinParts {M} (fun x hx ↦ by rw [Multiset.mem_singleton.mp hx]; omega)).hookCount
            2)
      else 0 := by
  have hs_pos : ∀ x ∈ ({M} : Multiset ℕ), 0 < x :=
    fun x hx ↦ by rw [Multiset.mem_singleton.mp hx]; omega
  split_ifs with hle
  · have hn : n - M + ({M} : Multiset ℕ).sum = n := by rw [Multiset.sum_singleton]; omega
    refine Finset.sum_bij
      (fun p hp ↦ erasePartsOfEq p (Multiset.singleton_le.mpr (Finset.mem_filter.mp hp).2) hn)
      (fun p hp ↦ erasePartsOfEq_mem_boundedDistincts (Finset.mem_filter.mp hp).1
        (Multiset.singleton_le.mpr (Finset.mem_filter.mp hp).2) hn) ?_ ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ heq
      have hsub : p₁.parts - {M} = p₂.parts - {M} := congrArg Partition.parts heq
      refine Nat.Partition.ext ?_
      rw [← tsub_add_cancel_of_le (Multiset.singleton_le.mpr (Finset.mem_filter.mp hp₁).2),
        hsub, tsub_add_cancel_of_le (Multiset.singleton_le.mpr (Finset.mem_filter.mp hp₂).2)]
    · intro q hq
      obtain ⟨_, hq_le⟩ := mem_boundedDistincts_iff_nodup_and_le.mp hq
      let p := q.adjoinPartsOfEq {M} hs_pos hn
      have hp_mem : p ∈ {p ∈ boundedDistincts M n | M ∈ p.parts} := Finset.mem_filter.mpr
        ⟨adjoinPartsOfEq_mem_boundedDistincts (by omega : M - 1 ≤ M) hq hs_pos
          (Multiset.nodup_singleton M)
          (fun x hx hxp ↦ by
            rw [Multiset.mem_singleton.mp hx] at hxp; have := hq_le M hxp; omega)
          (fun x hx ↦ by rw [Multiset.mem_singleton.mp hx]) hn,
        by rw [adjoinPartsOfEq_parts]; exact Multiset.mem_add.mpr (Or.inr (by simp))⟩
      refine ⟨p, hp_mem, Nat.Partition.ext ?_⟩
      rw [erasePartsOfEq_parts, adjoinPartsOfEq_parts, add_tsub_cancel_right]
    · intro p hp
      have hs := Multiset.singleton_le.mpr (Finset.mem_filter.mp hp).2
      have hparts : p.parts = ((erasePartsOfEq p hs hn).adjoinParts {M} hs_pos).parts := by
        rw [adjoinParts_parts, erasePartsOfEq_parts, tsub_add_cancel_of_le hs]
      rw [hookCount_eq_of_parts_eq hparts]
  · exact Finset.sum_eq_zero fun p hp ↦ False.elim (hle (p.le_of_mem_parts
      (Finset.mem_filter.mp hp).2))

end Nat.Partition

/-! ### Generating Series of Bounded Partitions and Weighted Hook-Length-Two Pairs -/

namespace PowerSeries

section BasicSeries

/-- Ordinary generating series $\sum_{n \ge 0} \#\mathrm{boundedOdds}(L, n) X^n \in R⟦X⟧$ of
partitions into odd parts at most $2L - 1$. -/
def boundedOddsSeries (R : Type*) [Semiring R] (L : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (#(Nat.Partition.boundedOdds L n) : R)

theorem boundedOddsSeries_def (R : Type*) [Semiring R] (L : ℕ) :
    boundedOddsSeries R L = PowerSeries.mk fun n ↦ (#(Nat.Partition.boundedOdds L n) : R) := by
  delta boundedOddsSeries; rfl

@[simp, grind =] theorem coeff_boundedOddsSeries {R : Type*} [Semiring R] (L n : ℕ) :
    coeff n (boundedOddsSeries R L) = (#(Nat.Partition.boundedOdds L n) : R) := by
  simp [boundedOddsSeries_def]

@[simp, grind =]
theorem map_boundedOddsSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (L : ℕ) :
    (boundedOddsSeries R L).map φ = boundedOddsSeries S L := by ext n; simp

@[simp, grind =]
theorem boundedOddsSeries_zero (R : Type*) [Semiring R] : boundedOddsSeries R 0 = 1 := by
  ext n; rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp [Nat.Partition.boundedOdds_zero_left_of_pos hn, coeff_one, hn.ne']

/-- Ordinary generating series $\sum_{n \ge 0} \#\mathrm{boundedDistincts}(M, n) X^n \in R⟦X⟧$ of
partitions into distinct parts at most $M$. -/
def boundedDistinctsSeries (R : Type*) [Semiring R] (M : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (#(Nat.Partition.boundedDistincts M n) : R)

theorem boundedDistinctsSeries_def (R : Type*) [Semiring R] (M : ℕ) :
    boundedDistinctsSeries R M =
      PowerSeries.mk fun n ↦ (#(Nat.Partition.boundedDistincts M n) : R) := by
  delta boundedDistinctsSeries; rfl

@[simp, grind =] theorem coeff_boundedDistinctsSeries {R : Type*} [Semiring R] (M n : ℕ) :
    coeff n (boundedDistinctsSeries R M) = (#(Nat.Partition.boundedDistincts M n) : R) := by
  simp [boundedDistinctsSeries_def]

@[simp, grind =]
theorem map_boundedDistinctsSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (M : ℕ) :
    (boundedDistinctsSeries R M).map φ = boundedDistinctsSeries S M := by ext n; simp

@[simp, grind =]
theorem boundedDistinctsSeries_zero (R : Type*) [Semiring R] :
    boundedDistinctsSeries R 0 = 1 := by
  ext n; rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp [Nat.Partition.boundedDistincts_zero_left_of_pos hn, coeff_one, hn.ne']

/-- Weighted generating series $\sum_{n, m \ge 0} \binom{m}{2} a_2(L, m, n) X^n \in R⟦X⟧$ counting
pairs of cells of hook length two in partitions into odd parts at most $2L - 1$. -/
noncomputable def oddHookTwoPairSeries (R : Type*) [Semiring R] (L : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((∑ᶠ m : ℕ, m.choose 2 * Nat.Partition.oddHookTwoCount L m n : ℕ) : R)

theorem oddHookTwoPairSeries_def (R : Type*) [Semiring R] (L : ℕ) :
    oddHookTwoPairSeries R L =
      PowerSeries.mk fun n ↦
        ((∑ᶠ m : ℕ, m.choose 2 * Nat.Partition.oddHookTwoCount L m n : ℕ) : R) := by
  delta oddHookTwoPairSeries; rfl

@[simp, grind =] theorem coeff_oddHookTwoPairSeries {R : Type*} [Semiring R] (L n : ℕ) :
    coeff n (oddHookTwoPairSeries R L) =
      ((∑ᶠ m : ℕ, m.choose 2 * Nat.Partition.oddHookTwoCount L m n : ℕ) : R) := by
  simp [oddHookTwoPairSeries_def]

/-- The degree-`n` coefficient of `oddHookTwoPairSeries R L` equals `#(oddHookTwoPairs L n)`. -/
theorem coeff_oddHookTwoPairSeries_eq_card {R : Type*} [Semiring R] (L n : ℕ) :
    coeff n (oddHookTwoPairSeries R L) = (#(Nat.Partition.oddHookTwoPairs L n) : R) := by
  rw [coeff_oddHookTwoPairSeries, ← Nat.Partition.card_oddHookTwoPairs]

/-- The degree-`n` coefficient of `oddHookTwoPairSeries R L` as a sum over `boundedOdds L n`. -/
theorem coeff_oddHookTwoPairSeries_eq_sum {R : Type*} [Semiring R] (L n : ℕ) :
    coeff n (oddHookTwoPairSeries R L) =
      ∑ p ∈ Nat.Partition.boundedOdds L n, ((p.hookCount 2).choose 2 : R) := by
  rw [coeff_oddHookTwoPairSeries_eq_card, Nat.Partition.card_oddHookTwoPairs_eq_sum_boundedOdds,
    Nat.cast_sum]

@[simp, grind =]
theorem map_oddHookTwoPairSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (L : ℕ) :
    (oddHookTwoPairSeries R L).map φ = oddHookTwoPairSeries S L := by ext n; simp

@[simp, grind =]
theorem oddHookTwoPairSeries_zero (R : Type*) [Semiring R] : oddHookTwoPairSeries R 0 = 0 := by
  ext n; rw [coeff_oddHookTwoPairSeries_eq_card, Nat.Partition.oddHookTwoPairs_zero_left]; simp

@[simp, grind =]
theorem oddHookTwoPairSeries_one (R : Type*) [Semiring R] : oddHookTwoPairSeries R 1 = 0 := by
  ext n; rw [coeff_oddHookTwoPairSeries_eq_card, Nat.Partition.oddHookTwoPairs_one_left]; simp

/-- `oddHookTwoPairSeries R L` has nonnegative coefficients over any ordered semiring `R`. -/
instance instHasNonnegCoeffsOddHookTwoPairSeries (R : Type*) [Semiring R] [PartialOrder R]
    [IsOrderedRing R] (L : ℕ) : HasNonnegCoeffs (oddHookTwoPairSeries R L) := by
  rw [hasNonnegCoeffs_iff]; intro n; rw [coeff_oddHookTwoPairSeries]; exact Nat.cast_nonneg _

/-- Weighted generating series $\sum_{n, m \ge 0} \binom{m}{2} b_2(L, m, n) X^n \in R⟦X⟧$ counting
pairs of cells of hook length two in partitions into distinct parts at most $L$. -/
noncomputable def distinctHookTwoPairSeries (R : Type*) [Semiring R] (L : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ((∑ᶠ m : ℕ, m.choose 2 * Nat.Partition.distinctHookTwoCount L m n : ℕ) : R)

theorem distinctHookTwoPairSeries_def (R : Type*) [Semiring R] (L : ℕ) :
    distinctHookTwoPairSeries R L =
      PowerSeries.mk fun n ↦
        ((∑ᶠ m : ℕ, m.choose 2 * Nat.Partition.distinctHookTwoCount L m n : ℕ) : R) := by
  delta distinctHookTwoPairSeries; rfl

@[simp, grind =] theorem coeff_distinctHookTwoPairSeries {R : Type*} [Semiring R] (L n : ℕ) :
    coeff n (distinctHookTwoPairSeries R L) =
      ((∑ᶠ m : ℕ, m.choose 2 * Nat.Partition.distinctHookTwoCount L m n : ℕ) : R) := by
  simp [distinctHookTwoPairSeries_def]

/-- The degree-`n` coefficient of `distinctHookTwoPairSeries R L` equals
`#(distinctHookTwoPairs L n)`. -/
theorem coeff_distinctHookTwoPairSeries_eq_card {R : Type*} [Semiring R] (L n : ℕ) :
    coeff n (distinctHookTwoPairSeries R L) =
      (#(Nat.Partition.distinctHookTwoPairs L n) : R) := by
  rw [coeff_distinctHookTwoPairSeries, ← Nat.Partition.card_distinctHookTwoPairs]

/-- The degree-`n` coefficient of `distinctHookTwoPairSeries R L` as a sum over
`boundedDistincts L n`. -/
theorem coeff_distinctHookTwoPairSeries_eq_sum {R : Type*} [Semiring R] (L n : ℕ) :
    coeff n (distinctHookTwoPairSeries R L) =
      ∑ p ∈ Nat.Partition.boundedDistincts L n, ((p.hookCount 2).choose 2 : R) := by
  rw [coeff_distinctHookTwoPairSeries_eq_card,
    Nat.Partition.card_distinctHookTwoPairs_eq_sum_boundedDistincts, Nat.cast_sum]

@[simp, grind =]
theorem map_distinctHookTwoPairSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (L : ℕ) : (distinctHookTwoPairSeries R L).map φ = distinctHookTwoPairSeries S L := by
  ext n; simp

@[simp, grind =]
theorem distinctHookTwoPairSeries_zero (R : Type*) [Semiring R] :
    distinctHookTwoPairSeries R 0 = 0 := by
  ext n
  rw [coeff_distinctHookTwoPairSeries_eq_card, Nat.Partition.distinctHookTwoPairs_zero_left]; simp

@[simp, grind =]
theorem distinctHookTwoPairSeries_one (R : Type*) [Semiring R] :
    distinctHookTwoPairSeries R 1 = 0 := by
  ext n
  rw [coeff_distinctHookTwoPairSeries_eq_card, Nat.Partition.distinctHookTwoPairs_one_left]; simp

@[simp, grind =]
theorem distinctHookTwoPairSeries_two (R : Type*) [Semiring R] :
    distinctHookTwoPairSeries R 2 = 0 := by
  ext n
  rw [coeff_distinctHookTwoPairSeries_eq_card, Nat.Partition.distinctHookTwoPairs_two_left]; simp

/-- `distinctHookTwoPairSeries R L` has nonnegative coefficients over any ordered semiring `R`. -/
instance instHasNonnegCoeffsDistinctHookTwoPairSeries (R : Type*) [Semiring R] [PartialOrder R]
    [IsOrderedRing R] (L : ℕ) : HasNonnegCoeffs (distinctHookTwoPairSeries R L) := by
  rw [hasNonnegCoeffs_iff]; intro n; rw [coeff_distinctHookTwoPairSeries]; exact Nat.cast_nonneg _

end BasicSeries

/-! ### Ordinary Generating Function of `boundedOdds` and Odd Hook-Pair Series -/

section OddGeneratingFunction

private theorem boundedOddsSeries_succ_eq_add {R : Type*} [Semiring R] (L : ℕ) :
    boundedOddsSeries R (L + 1) =
      boundedOddsSeries R L + X ^ (2 * L + 1) * boundedOddsSeries R (L + 1) := by
  ext n; rw [map_add, coeff_boundedOddsSeries, coeff_boundedOddsSeries, coeff_X_pow_mul',
    Nat.Partition.card_boundedOdds_succ, Nat.cast_add]; congr 1; split_ifs <;> simp

private theorem boundedOddsSeries_mul_qPochhammer {R : Type*} [CommRing R] (L : ℕ) :
    boundedOddsSeries R L * QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) L = 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hrec : boundedOddsSeries R (L + 1) * (1 - (X : R⟦X⟧) ^ (2 * L + 1)) =
        boundedOddsSeries R L := by
      have h := boundedOddsSeries_succ_eq_add (R := R) L; linear_combination h
    have hpow : (X : R⟦X⟧) * (X ^ 2) ^ L = X ^ (2 * L + 1) := by rw [← pow_mul, ← pow_succ']
    calc
      boundedOddsSeries R (L + 1) * QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) (L + 1)
        = (boundedOddsSeries R (L + 1) * (1 - X ^ (2 * L + 1))) *
            QAnalogue.qPochhammer X (X ^ 2) L := by
          rw [QAnalogue.qPochhammer_succ_right, hpow]; ring
      _ = boundedOddsSeries R L * QAnalogue.qPochhammer X (X ^ 2) L := by rw [hrec]
      _ = 1 := ih

/-- Finite $q$-Pochhammer reciprocal evaluation of `boundedOddsSeries R L` over any commutative
ring `R`: $\sum_{n \ge 0} \#\mathrm{boundedOdds}(L, n) X^n = (X; X^2)_L^{-1}$. -/
theorem boundedOddsSeries_eq_ring {R : Type*} [CommRing R] (L : ℕ) :
    boundedOddsSeries R L =
      Ring.inverse (QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) L) := by
  have hu := isUnit_qPochhammer_X (R := R) (X ^ 2) L
  calc
    boundedOddsSeries R L
      = boundedOddsSeries R L * (QAnalogue.qPochhammer X (X ^ 2) L *
          Ring.inverse (QAnalogue.qPochhammer X (X ^ 2) L)) := by
        rw [Ring.mul_inverse_cancel _ hu, mul_one]
    _ = (boundedOddsSeries R L * QAnalogue.qPochhammer X (X ^ 2) L) *
          Ring.inverse (QAnalogue.qPochhammer X (X ^ 2) L) := by rw [mul_assoc]
    _ = Ring.inverse (QAnalogue.qPochhammer X (X ^ 2) L) := by
        rw [boundedOddsSeries_mul_qPochhammer, one_mul]

/-- Over any field `K`, `boundedOddsSeries K L` equals `(QAnalogue.qPochhammer X (X ^ 2) L)⁻¹`. -/
theorem boundedOddsSeries_eq {K : Type*} [Field K] (L : ℕ) :
    boundedOddsSeries K L = (QAnalogue.qPochhammer (X : K⟦X⟧) (X ^ 2) L)⁻¹ := by
  rw [boundedOddsSeries_eq_ring, ringInverse_eq_inv]

private theorem mk_sum_filter_le_parts_boundedOdds {R : Type*} [Semiring R] (L : ℕ)
    {s : Multiset ℕ} (hodd : ∀ x ∈ s, Odd x ∧ x ≤ 2 * L - 1) :
    (PowerSeries.mk fun n ↦
        ∑ p ∈ Nat.Partition.boundedOdds L n, (if s ≤ p.parts then (1 : R) else 0)) =
      X ^ s.sum * boundedOddsSeries R L := by
  ext n; rw [coeff_mk, coeff_X_pow_mul']
  have hcard : (∑ p ∈ Nat.Partition.boundedOdds L n, (if s ≤ p.parts then (1 : R) else 0)) =
      (#({p ∈ Nat.Partition.boundedOdds L n | s ≤ p.parts}) : R) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  rw [hcard, Nat.Partition.card_filter_le_parts_boundedOdds L n hodd]; split_ifs <;> simp

private theorem choose_add_two (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + a * b + b.choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, Nat.choose_succ_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right,
      Nat.choose_one_right]; ring

private theorem sum_Icc_prod_offDiag {M : Type*} [AddCommMonoid M] (a L : ℕ) (f : ℕ → ℕ → M) :
    (∑ i ∈ Finset.Icc a L, ∑ j ∈ Finset.Icc a L, f i j) =
      (∑ i ∈ Finset.Icc a L, f i i) +
        ∑ i ∈ Finset.Icc a L, ∑ j ∈ Finset.Ioc i L, (f i j + f j i) := by
  induction L with
  | zero =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · simp [Finset.Icc_eq_empty (by omega : ¬ a ≤ 0)]
  | succ L ih =>
    rcases lt_or_ge (L + 1) a with hlt | hle
    · simp [Finset.Icc_eq_empty (by omega : ¬ a ≤ L + 1)]
    · rw [Finset.sum_Icc_succ_top hle, Finset.sum_Icc_succ_top hle]
      have h1 : (∑ i ∈ Finset.Icc a L, ∑ j ∈ Finset.Icc a (L + 1), f i j) =
          (∑ i ∈ Finset.Icc a L, ∑ j ∈ Finset.Icc a L, f i j) +
            ∑ i ∈ Finset.Icc a L, f i (L + 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_Icc_succ_top hle _
      have hrhs : (∑ i ∈ Finset.Icc a L, ∑ j ∈ Finset.Ioc i (L + 1), (f i j + f j i)) =
          (∑ i ∈ Finset.Icc a L, ∑ j ∈ Finset.Ioc i L, (f i j + f j i)) +
            ((∑ i ∈ Finset.Icc a L, f i (L + 1)) + ∑ i ∈ Finset.Icc a L, f (L + 1) i) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_Ioc_succ_top (Finset.mem_Icc.mp hi).2 _
      rw [h1, ih, Finset.sum_Icc_succ_top hle, Finset.sum_Icc_succ_top hle,
        Finset.Ioc_self, Finset.sum_empty, add_zero, hrhs]; ac_rfl

private theorem choose_two_card_filter_Icc (a L : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (#{i ∈ Finset.Icc a L | P i}).choose 2 =
      ∑ i ∈ Finset.Icc a L, ∑ j ∈ Finset.Ioc i L, if P i ∧ P j then 1 else 0 := by
  set m := #{i ∈ Finset.Icc a L | P i}
  have hm_sq : m * m = m + 2 * m.choose 2 := by
    clear_value m; induction m with
    | zero => simp
    | succ k ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring_nf at ih ⊢; omega
  have hprod : m * m = m + 2 *
      ∑ i ∈ Finset.Icc a L, ∑ j ∈ Finset.Ioc i L, if P i ∧ P j then 1 else 0 := by
    have hm_sum : m = ∑ i ∈ Finset.Icc a L, if P i then 1 else 0 := Finset.card_filter P _
    have hmul := Finset.sum_mul_sum (Finset.Icc a L) (Finset.Icc a L)
      (fun i ↦ if P i then 1 else 0) (fun j ↦ if P j then 1 else 0)
    rw [← hm_sum] at hmul
    rw [hmul, sum_Icc_prod_offDiag, hm_sum, two_mul]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp_all
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp_all
  omega

private theorem count_replicate_of_ne (a u x : ℕ) (h : u ≠ x) :
    (Multiset.replicate a u).count x = 0 :=
  Multiset.count_eq_zero.mpr fun hx ↦ h (Multiset.mem_replicate.mp hx).2.symm

private theorem replicate_le_iff_count {m : Multiset ℕ} (a u : ℕ) :
    Multiset.replicate a u ≤ m ↔ a ≤ m.count u := by
  rw [Multiset.le_iff_count]
  refine ⟨fun h ↦ by simpa [Multiset.count_replicate_self] using h u, fun h x ↦ ?_⟩
  rcases eq_or_ne u x with rfl | hne
  · simpa [Multiset.count_replicate_self] using h
  · rw [count_replicate_of_ne a u x hne]; exact Nat.zero_le _

private theorem replicate_add_replicate_le_iff_count {m : Multiset ℕ} (a u b v : ℕ)
    (huv : u ≠ v) :
    Multiset.replicate a u + Multiset.replicate b v ≤ m ↔
      a ≤ m.count u ∧ b ≤ m.count v := by
  rw [Multiset.le_iff_count]; constructor
  · intro h
    have hu := h u; rw [Multiset.count_add, Multiset.count_replicate_self,
      count_replicate_of_ne b v u huv.symm, add_zero] at hu
    have hv := h v; rw [Multiset.count_add, count_replicate_of_ne a u v huv,
      Multiset.count_replicate_self, zero_add] at hv
    exact ⟨hu, hv⟩
  · rintro ⟨hu, hv⟩ x; rw [Multiset.count_add]
    rcases eq_or_ne u x with rfl | hux
    · rw [Multiset.count_replicate_self, count_replicate_of_ne b v u huv.symm, add_zero]; exact hu
    · rcases eq_or_ne v x with rfl | hvx
      · rw [count_replicate_of_ne a u v huv, Multiset.count_replicate_self, zero_add]; exact hv
      · rw [count_replicate_of_ne a u x hux, count_replicate_of_ne b v x hvx]; exact Nat.zero_le _

private abbrev oddPairMS (a i b j : ℕ) : Multiset ℕ :=
  Multiset.replicate a (2 * i - 1) + Multiset.replicate b (2 * j - 1)

private theorem odd_and_le_oddPairMS {L : ℕ} (a i b j : ℕ) (hi : 1 ≤ i) (hiL : i ≤ L)
    (hj : 1 ≤ j) (hjL : j ≤ L) : ∀ x ∈ oddPairMS a i b j, Odd x ∧ x ≤ 2 * L - 1 := by
  intro x hx; rcases Multiset.mem_add.mp hx with hxi | hxj
  · rw [(Multiset.mem_replicate.mp hxi).2]; exact ⟨⟨i - 1, by omega⟩, by omega⟩
  · rw [(Multiset.mem_replicate.mp hxj).2]; exact ⟨⟨j - 1, by omega⟩, by omega⟩

private theorem hookCount_two_choose_two_boundedOdds_nat {L n : ℕ} (hL : 2 ≤ L)
    {p : n.Partition} (hp : p ∈ Nat.Partition.boundedOdds L n) :
    (p.hookCount 2).choose 2 =
      (∑ i ∈ Finset.Icc 2 L, if oddPairMS 2 1 1 i ≤ p.parts then 1 else 0) +
      (∑ i ∈ Finset.Icc 2 L, ∑ j ∈ Finset.Ioc i L, if oddPairMS 1 i 1 j ≤ p.parts then 1 else 0) +
      (∑ i ∈ Finset.Icc 2 L, if Multiset.replicate 2 (2 * i - 1) ≤ p.parts then 1 else 0) +
      (∑ i ∈ Finset.Icc 2 L, if oddPairMS 2 1 2 i ≤ p.parts then 1 else 0) +
      (∑ i ∈ Finset.Icc 2 L, ∑ j ∈ Finset.Ioc i L, if oddPairMS 2 i 2 j ≤ p.parts then 1 else 0) +
      (∑ i ∈ Finset.Icc 2 L, ∑ j ∈ Finset.Ioc i L,
          ((if oddPairMS 1 i 2 j ≤ p.parts then 1 else 0) +
           (if oddPairMS 2 i 1 j ≤ p.parts then 1 else 0))) := by
  let P : ℕ → Prop := fun i ↦ 1 ≤ p.parts.count (2 * i - 1)
  let Q : ℕ → Prop := fun i ↦ 2 ≤ p.parts.count (2 * i - 1)
  rw [Nat.Partition.hookCount_two_of_mem_boundedOdds hp, choose_add_two]
  have hIcc1 : Finset.Icc 1 L = insert 1 (Finset.Icc 2 L) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot1 : 1 ∉ Finset.Icc 2 L := by rw [Finset.mem_Icc]; omega
  have hA2 : (#{i ∈ Finset.Icc 2 L | P i}).choose 2 =
      ∑ i ∈ Finset.Icc 2 L, ∑ j ∈ Finset.Ioc i L, if oddPairMS 1 i 1 j ≤ p.parts then 1 else 0 := by
    rw [choose_two_card_filter_Icc]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : 2 * i - 1 ≠ 2 * j - 1 := by
      have := Finset.mem_Icc.mp hi; have := Finset.mem_Ioc.mp hj; omega
    simp only [oddPairMS, replicate_add_replicate_le_iff_count _ _ _ _ hij]; rfl
  have hB2 : (#{i ∈ Finset.Icc 1 L | Q i}).choose 2 =
      (∑ i ∈ Finset.Icc 2 L, if oddPairMS 2 1 2 i ≤ p.parts then 1 else 0) +
      (∑ i ∈ Finset.Icc 2 L, ∑ j ∈ Finset.Ioc i L,
        if oddPairMS 2 i 2 j ≤ p.parts then 1 else 0) := by
    rw [choose_two_card_filter_Icc]
    have hIoc1 : Finset.Ioc 1 L = Finset.Icc 2 L := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    rw [hIcc1, Finset.sum_insert hnot1, hIoc1]; congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjne : 2 * 1 - 1 ≠ 2 * j - 1 := by have := Finset.mem_Icc.mp hj; omega
      simp only [oddPairMS, replicate_add_replicate_le_iff_count _ _ _ _ hjne]; rfl
    · refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : 2 * i - 1 ≠ 2 * j - 1 := by
        have := Finset.mem_Icc.mp hi; have := Finset.mem_Ioc.mp hj; omega
      simp only [oddPairMS, replicate_add_replicate_le_iff_count _ _ _ _ hij]; rfl
  have hAB : #{i ∈ Finset.Icc 2 L | P i} * #{j ∈ Finset.Icc 1 L | Q j} =
      (∑ i ∈ Finset.Icc 2 L, if oddPairMS 2 1 1 i ≤ p.parts then 1 else 0) +
      (∑ i ∈ Finset.Icc 2 L, if Multiset.replicate 2 (2 * i - 1) ≤ p.parts then 1 else 0) +
      (∑ i ∈ Finset.Icc 2 L, ∑ j ∈ Finset.Ioc i L,
          ((if oddPairMS 1 i 2 j ≤ p.parts then 1 else 0) +
           (if oddPairMS 2 i 1 j ≤ p.parts then 1 else 0))) := by
    rw [Finset.card_filter, Finset.card_filter, hIcc1, Finset.sum_insert hnot1, mul_add,
      Finset.sum_mul, Finset.sum_mul_sum, sum_Icc_prod_offDiag 2 L, ← add_assoc]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hine : 2 * 1 - 1 ≠ 2 * i - 1 := by have := Finset.mem_Icc.mp hi; omega
        simp only [oddPairMS, replicate_add_replicate_le_iff_count _ _ _ _ hine]
        change (if P i then 1 else 0) * (if Q 1 then 1 else 0) = if Q 1 ∧ P i then 1 else 0
        split_ifs <;> simp_all
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [replicate_le_iff_count]
        have hPQ : Q i → P i := fun hq ↦ le_trans (by decide : 1 ≤ 2) hq
        change (if P i then 1 else 0) * (if Q i then 1 else 0) = if Q i then 1 else 0
        by_cases hq : Q i <;> simp [hq, hPQ]
    · refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : 2 * i - 1 ≠ 2 * j - 1 := by
        have := Finset.mem_Icc.mp hi; have := Finset.mem_Ioc.mp hj; omega
      simp only [oddPairMS, replicate_add_replicate_le_iff_count _ _ _ _ hij]
      congr 1
      · change (if P i then 1 else 0) * (if Q j then 1 else 0) = if P i ∧ Q j then 1 else 0
        split_ifs <;> simp_all
      · change (if P j then 1 else 0) * (if Q i then 1 else 0) = if Q i ∧ P j then 1 else 0
        split_ifs <;> simp_all
  rw [hA2, hAB, hB2]; ac_rfl

private theorem mk_add_fn {R : Type*} [Semiring R] (f g : ℕ → R) :
    (PowerSeries.mk fun n ↦ f n + g n) = PowerSeries.mk f + PowerSeries.mk g := by ext n; simp

private theorem mk_sum_boundedOdds_single {R : Type*} [Semiring R] (L : ℕ) (S : ℕ → Multiset ℕ)
    (hodd : ∀ i ∈ Finset.Icc 2 L, ∀ x ∈ S i, Odd x ∧ x ≤ 2 * L - 1) :
    (PowerSeries.mk fun n ↦
        ∑ p ∈ Nat.Partition.boundedOdds L n, ∑ i ∈ Finset.Icc 2 L,
          if S i ≤ p.parts then (1 : R) else 0) =
      (∑ i ∈ Finset.Icc 2 L, X ^ (S i).sum) * boundedOddsSeries R L := by
  have hcomm : (PowerSeries.mk fun n ↦
        ∑ p ∈ Nat.Partition.boundedOdds L n, ∑ i ∈ Finset.Icc 2 L,
          if S i ≤ p.parts then (1 : R) else 0) =
      ∑ i ∈ Finset.Icc 2 L, PowerSeries.mk fun n ↦
        ∑ p ∈ Nat.Partition.boundedOdds L n, if S i ≤ p.parts then (1 : R) else 0 := by
    ext n; simp only [coeff_mk, map_sum]; exact Finset.sum_comm
  rw [hcomm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi ↦ mk_sum_filter_le_parts_boundedOdds L (hodd i hi)

private theorem mk_sum_boundedOdds_double {R : Type*} [Semiring R] (L : ℕ)
    (S : ℕ → ℕ → Multiset ℕ)
    (hodd : ∀ i ∈ Finset.Icc 2 L, ∀ j ∈ Finset.Ioc i L, ∀ x ∈ S i j, Odd x ∧ x ≤ 2 * L - 1) :
    (PowerSeries.mk fun n ↦
        ∑ p ∈ Nat.Partition.boundedOdds L n, ∑ i ∈ Finset.Icc 2 L, ∑ j ∈ Finset.Ioc i L,
          if S i j ≤ p.parts then (1 : R) else 0) =
      (∑ i ∈ Finset.Icc 2 L, ∑ j ∈ Finset.Ioc i L, X ^ (S i j).sum) *
        boundedOddsSeries R L := by
  have hcomm : (PowerSeries.mk fun n ↦
        ∑ p ∈ Nat.Partition.boundedOdds L n, ∑ i ∈ Finset.Icc 2 L, ∑ j ∈ Finset.Ioc i L,
          if S i j ≤ p.parts then (1 : R) else 0) =
      ∑ i ∈ Finset.Icc 2 L, ∑ j ∈ Finset.Ioc i L, PowerSeries.mk fun n ↦
        ∑ p ∈ Nat.Partition.boundedOdds L n, if S i j ≤ p.parts then (1 : R) else 0 := by
    ext n; simp only [coeff_mk, map_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hcomm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j hj ↦ mk_sum_filter_le_parts_boundedOdds L (hodd i hi j hj)

private theorem sum_Icc_X_pow_step {R : Type*} [Semiring R] {L : ℕ} (hL : 2 ≤ L) (c d : ℕ) :
    (∑ i ∈ Finset.Icc 2 L, (X : R⟦X⟧) ^ (c + d * (i - 2))) =
      X ^ c * QAnalogue.qInt (X ^ d) (L - 1) := by
  rw [QAnalogue.qInt_def, Finset.mul_sum]
  refine Finset.sum_nbij' (fun i ↦ i - 2) (fun r ↦ r + 2) ?_ ?_ ?_
    (fun _ _ ↦ by omega) (fun _ _ ↦ by rw [← pow_mul, ← pow_add])
  · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
  · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega
  · intro i hi; rw [Finset.mem_Icc] at hi; omega

private theorem sum_Icc_Ioc_X_pow_qBinom_two {R : Type*} [Semiring R] {L : ℕ} (hL : 2 ≤ L)
    (c d : ℕ) :
    (∑ i ∈ Finset.Icc 2 L, ∑ j ∈ Finset.Ioc i L,
        (X : R⟦X⟧) ^ (c + d * ((i - 2) + (j - 3)))) =
      X ^ c * QAnalogue.qBinom (X ^ d) (L - 1) 2 := by
  rcases eq_or_lt_of_le hL with rfl | hL3
  · rw [show Finset.Icc 2 2 = {2} by decide, Finset.sum_singleton, Finset.Ioc_self,
      Finset.sum_empty, show 2 - 1 = 1 from rfl,
      QAnalogue.qBinom_eq_zero_of_lt _ (by decide : 1 < 2), mul_zero]
  · rw [QAnalogue.qBinom_two_right_eq_sum, Finset.mul_sum, show L - 1 - 1 = L - 2 by omega,
      show L = (L - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega : 2 ≤ (L - 1) + 1),
      Finset.Ioc_self, Finset.sum_empty, add_zero]
    refine Finset.sum_nbij' (fun i ↦ i - 2) (fun a ↦ a + 2) ?_ ?_ ?_ (fun _ _ ↦ by omega) ?_
    · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
    · intro a ha; rw [Finset.mem_range] at ha; rw [Finset.mem_Icc]; omega
    · intro i hi; rw [Finset.mem_Icc] at hi; omega
    · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun j ↦ j - 3) (fun b ↦ b + 3) ?_ ?_ ?_
        (fun _ _ ↦ by omega) (fun _ _ ↦ by rw [← pow_mul, ← pow_add])
      · intro j hj; rw [Finset.mem_Ioc] at hj; rw [Finset.mem_Ico]; omega
      · intro b hb; rw [Finset.mem_Ico] at hb; rw [Finset.mem_Ioc]; omega
      · intro j hj; rw [Finset.mem_Ioc] at hj; omega

/-- Exact Berkovich–Dhar generating function for unordered pairs of hook-length-two cells in
partitions into odd parts at most $2L - 1$ over any commutative ring `R` ($L \ge 2$), incorporating
the corrected mixed sum `PowerSeries.mixedOddHookSum L`. -/
theorem oddHookTwoPairSeries_eq_ring {R : Type*} [CommRing R] {L : ℕ} (hL : 2 ≤ L) :
    oddHookTwoPairSeries R L =
      Ring.inverse (QAnalogue.qPochhammer (PowerSeries.X : R⟦X⟧) (PowerSeries.X ^ 2) L) *
        (PowerSeries.X ^ 5 * QAnalogue.qInt (PowerSeries.X ^ 2) (L - 1) +
          PowerSeries.X ^ 6 * QAnalogue.qInt (PowerSeries.X ^ 2) (2 * L - 2) +
          PowerSeries.X ^ 8 * QAnalogue.qBinom (PowerSeries.X ^ 2) (L - 1) 2 +
          PowerSeries.X ^ 16 * QAnalogue.qBinom (PowerSeries.X ^ 4) (L - 1) 2 +
          PowerSeries.mixedOddHookSum L) := by
  have hmk : oddHookTwoPairSeries R L =
      PowerSeries.mk fun n ↦
        ∑ p ∈ Nat.Partition.boundedOdds L n, ((p.hookCount 2).choose 2 : R) := by
    ext n; rw [coeff_oddHookTwoPairSeries_eq_sum, coeff_mk]
  have hterm : ∀ {n} {p : n.Partition}, p ∈ Nat.Partition.boundedOdds L n →
      ((p.hookCount 2).choose 2 : R) =
        (∑ i ∈ Finset.Icc 2 L, if oddPairMS 2 1 1 i ≤ p.parts then (1 : R) else 0) +
        (∑ i ∈ Finset.Icc 2 L, ∑ j ∈ Finset.Ioc i L,
            if oddPairMS 1 i 1 j ≤ p.parts then (1 : R) else 0) +
        (∑ i ∈ Finset.Icc 2 L, if Multiset.replicate 2 (2 * i - 1) ≤ p.parts then (1 : R) else 0) +
        (∑ i ∈ Finset.Icc 2 L, if oddPairMS 2 1 2 i ≤ p.parts then (1 : R) else 0) +
        (∑ i ∈ Finset.Icc 2 L, ∑ j ∈ Finset.Ioc i L,
            if oddPairMS 2 i 2 j ≤ p.parts then (1 : R) else 0) +
        ((∑ i ∈ Finset.Icc 2 L, ∑ j ∈ Finset.Ioc i L,
            if oddPairMS 1 i 2 j ≤ p.parts then (1 : R) else 0) +
         (∑ i ∈ Finset.Icc 2 L, ∑ j ∈ Finset.Ioc i L,
            if oddPairMS 2 i 1 j ≤ p.parts then (1 : R) else 0)) := fun hp ↦ by
    rw [hookCount_two_choose_two_boundedOdds_nat hL hp]; push_cast
    simp only [Finset.sum_add_distrib]
  rw [hmk]
  simp_rw [Finset.sum_congr rfl fun _ hp ↦ hterm hp, Finset.sum_add_distrib, mk_add_fn]
  have ht1 : (∑ i ∈ Finset.Icc 2 L, (X : R⟦X⟧) ^ (oddPairMS 2 1 1 i).sum) =
      X ^ 5 * QAnalogue.qInt (X ^ 2) (L - 1) :=
    (Finset.sum_congr rfl fun i hi ↦ by
      have := Finset.mem_Icc.mp hi; congr 1; simp [oddPairMS]; omega).trans
      (sum_Icc_X_pow_step hL 5 2)
  have ht2 : (∑ i ∈ Finset.Icc 2 L, ∑ j ∈ Finset.Ioc i L, (X : R⟦X⟧) ^ (oddPairMS 1 i 1 j).sum) =
      X ^ 8 * QAnalogue.qBinom (X ^ 2) (L - 1) 2 :=
    (Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by
      have := Finset.mem_Icc.mp hi; have := Finset.mem_Ioc.mp hj; congr 1; simp [oddPairMS]; omega
      ).trans (sum_Icc_Ioc_X_pow_qBinom_two hL 8 2)
  have ht3 : (∑ i ∈ Finset.Icc 2 L, (X : R⟦X⟧) ^ (Multiset.replicate 2 (2 * i - 1)).sum) =
      X ^ 6 * QAnalogue.qInt (X ^ 4) (L - 1) :=
    (Finset.sum_congr rfl fun i hi ↦ by have := Finset.mem_Icc.mp hi; congr 1; simp; omega).trans
      (sum_Icc_X_pow_step hL 6 4)
  have ht4 : (∑ i ∈ Finset.Icc 2 L, (X : R⟦X⟧) ^ (oddPairMS 2 1 2 i).sum) =
      X ^ 8 * QAnalogue.qInt (X ^ 4) (L - 1) :=
    (Finset.sum_congr rfl fun i hi ↦ by
      have := Finset.mem_Icc.mp hi; congr 1; simp [oddPairMS]; omega).trans
      (sum_Icc_X_pow_step hL 8 4)
  have ht5 : (∑ i ∈ Finset.Icc 2 L, ∑ j ∈ Finset.Ioc i L, (X : R⟦X⟧) ^ (oddPairMS 2 i 2 j).sum) =
      X ^ 16 * QAnalogue.qBinom (X ^ 4) (L - 1) 2 :=
    (Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ by
      have := Finset.mem_Icc.mp hi; have := Finset.mem_Ioc.mp hj; congr 1; simp [oddPairMS]; omega
      ).trans (sum_Icc_Ioc_X_pow_qBinom_two hL 16 4)
  have ht6 : (∑ i ∈ Finset.Icc 2 L, ∑ j ∈ Finset.Ioc i L, (X : R⟦X⟧) ^ (oddPairMS 1 i 2 j).sum) +
      (∑ i ∈ Finset.Icc 2 L, ∑ j ∈ Finset.Ioc i L, (X : R⟦X⟧) ^ (oddPairMS 2 i 1 j).sum) =
      mixedOddHookSum L := by
    rw [mixedOddHookSum_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have := Finset.mem_Icc.mp hi; have := Finset.mem_Ioc.mp hj
    congr 1 <;> (congr 1; simp [oddPairMS]; omega)
  have ho1 : ∀ a b, ∀ i ∈ Finset.Icc 2 L, ∀ x ∈ oddPairMS a 1 b i, Odd x ∧ x ≤ 2 * L - 1 :=
    fun a b i hi ↦ odd_and_le_oddPairMS a 1 b i le_rfl (by omega)
      (by have := Finset.mem_Icc.mp hi; omega) (Finset.mem_Icc.mp hi).2
  have ho2 : ∀ a b, ∀ i ∈ Finset.Icc 2 L, ∀ j ∈ Finset.Ioc i L,
      ∀ x ∈ oddPairMS a i b j, Odd x ∧ x ≤ 2 * L - 1 :=
    fun a b i hi j hj ↦ odd_and_le_oddPairMS a i b j (by have := Finset.mem_Icc.mp hi; omega)
      (Finset.mem_Icc.mp hi).2
      (by have := Finset.mem_Icc.mp hi; have := Finset.mem_Ioc.mp hj; omega)
      (Finset.mem_Ioc.mp hj).2
  have hor : ∀ i ∈ Finset.Icc 2 L, ∀ x ∈ Multiset.replicate 2 (2 * i - 1),
      Odd x ∧ x ≤ 2 * L - 1 := fun i hi x hx ↦ by
    rw [(Multiset.mem_replicate.mp hx).2]; have := Finset.mem_Icc.mp hi
    exact ⟨⟨i - 1, by omega⟩, by omega⟩
  rw [mk_sum_boundedOdds_single L _ (ho1 2 1), mk_sum_boundedOdds_double L _ (ho2 1 1),
    mk_sum_boundedOdds_single L _ hor, mk_sum_boundedOdds_single L _ (ho1 2 2),
    mk_sum_boundedOdds_double L _ (ho2 2 2), mk_sum_boundedOdds_double L _ (ho2 1 2),
    mk_sum_boundedOdds_double L _ (ho2 2 1), ht1, ht2, ht3, ht4, ht5, boundedOddsSeries_eq_ring]
  have hqInt34 : ((X : R⟦X⟧) ^ 6 + X ^ 8) * QAnalogue.qInt (X ^ 4) (L - 1) =
      X ^ 6 * QAnalogue.qInt (X ^ 2) (2 * L - 2) := by
    have hmul := QAnalogue.qInt_mul ((X : R⟦X⟧) ^ 2) 2 (L - 1)
    rw [show 2 * (L - 1) = 2 * L - 2 by omega, QAnalogue.qInt_succ, QAnalogue.qInt_one_right,
      pow_one, show ((X : R⟦X⟧) ^ 2) ^ 2 = X ^ 4 by ring] at hmul
    rw [hmul]; ring
  linear_combination (hqInt34 + ht6) * Ring.inverse (QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) L)

/-- Over any field `K` and for $L \ge 2$, `oddHookTwoPairSeries K L` equals the corrected
Berkovich–Dhar rational-plus-$q$-binomial generating function. -/
theorem oddHookTwoPairSeries_eq {K : Type*} [Field K] {L : ℕ} (hL : 2 ≤ L) :
    oddHookTwoPairSeries K L =
      (QAnalogue.qPochhammer (PowerSeries.X : K⟦X⟧) (PowerSeries.X ^ 2) L)⁻¹ *
        (PowerSeries.X ^ 5 * (1 - PowerSeries.X ^ (2 * L - 2)) * (1 - PowerSeries.X ^ 2)⁻¹ +
          PowerSeries.X ^ 6 * (1 - PowerSeries.X ^ (4 * L - 4)) * (1 - PowerSeries.X ^ 2)⁻¹ +
          PowerSeries.X ^ 8 * QAnalogue.qBinom (PowerSeries.X ^ 2) (L - 1) 2 +
          PowerSeries.X ^ 16 * QAnalogue.qBinom (PowerSeries.X ^ 4) (L - 1) 2 +
          PowerSeries.mixedOddHookSum L) := by
  have hg1 : (1 - (X : K⟦X⟧) ^ (2 * L - 2)) * (1 - X ^ 2)⁻¹ = QAnalogue.qInt (X ^ 2) (L - 1) := by
    rw [show 2 * L - 2 = 2 * (L - 1) by omega]; exact one_sub_X_pow_mul_inv (by decide)
  have hg2 : (1 - (X : K⟦X⟧) ^ (4 * L - 4)) * (1 - X ^ 2)⁻¹ =
      QAnalogue.qInt (X ^ 2) (2 * L - 2) := by
    rw [show 4 * L - 4 = 2 * (2 * L - 2) by omega]; exact one_sub_X_pow_mul_inv (by decide)
  rw [oddHookTwoPairSeries_eq_ring hL, ringInverse_eq_inv, mul_assoc (X ^ 5), hg1,
    mul_assoc (X ^ 6), hg2]

/-- Two-term coefficientwise lower bound on `oddHookTwoPairSeries R L` over any ordered commutative
ring `R` for $L \ge 2$ (via `Ring.inverse`). -/
theorem oddHookTwoPairSeries_lower_bound_ring {R : Type*} [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {L : ℕ} (hL : 2 ≤ L) :
    PowerSeries.CoeffLe
      ((PowerSeries.X : R⟦X⟧) ^ 5 *
        Ring.inverse (QAnalogue.qPochhammer PowerSeries.X (PowerSeries.X ^ 2) L) *
        ((1 - PowerSeries.X ^ (2 * L - 2)) * Ring.inverse (1 - PowerSeries.X ^ 2) +
          PowerSeries.X ^ 3 * QAnalogue.qBinom (PowerSeries.X ^ 2) (L - 1) 2))
      (oddHookTwoPairSeries R L) := by
  have hg : (1 - (X : R⟦X⟧) ^ (2 * L - 2)) * Ring.inverse (1 - X ^ 2) =
      QAnalogue.qInt (X ^ 2) (L - 1) := by
    rw [show 2 * L - 2 = 2 * (L - 1) by omega]; exact one_sub_X_pow_mul_ringInverse (by decide)
  have hsub : oddHookTwoPairSeries R L -
        (X ^ 5 * Ring.inverse (QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) L) *
          ((1 - X ^ (2 * L - 2)) * Ring.inverse (1 - X ^ 2) +
            X ^ 3 * QAnalogue.qBinom (X ^ 2) (L - 1) 2)) =
      Ring.inverse (QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) L) *
        (X ^ 6 * QAnalogue.qInt (X ^ 2) (2 * L - 2) +
          X ^ 16 * QAnalogue.qBinom (X ^ 4) (L - 1) 2 + mixedOddHookSum L) := by
    rw [oddHookTwoPairSeries_eq_ring hL, hg]; ring
  rw [coeffLe_def, hsub]
  have hinv : HasNonnegCoeffs (Ring.inverse (QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) L)) := by
    simpa only [pow_one] using
      hasNonnegCoeffs_ringInverse_qPochhammer_X_pow (R := R) (d := 2) (m := L) (by decide : 1 ≤ 1)
  infer_instance

/-- Two-term coefficientwise lower bound on `oddHookTwoPairSeries K L` over any ordered field `K`
for $L \ge 2$. -/
theorem oddHookTwoPairSeries_lower_bound {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {L : ℕ} (hL : 2 ≤ L) :
    PowerSeries.CoeffLe
      ((PowerSeries.X : K⟦X⟧) ^ 5 *
        (QAnalogue.qPochhammer PowerSeries.X (PowerSeries.X ^ 2) L)⁻¹ *
        ((1 - PowerSeries.X ^ (2 * L - 2)) * (1 - PowerSeries.X ^ 2)⁻¹ +
          PowerSeries.X ^ 3 * QAnalogue.qBinom (PowerSeries.X ^ 2) (L - 1) 2))
      (oddHookTwoPairSeries K L) := by
  simpa only [ringInverse_eq_inv] using oddHookTwoPairSeries_lower_bound_ring (R := K) hL

end OddGeneratingFunction

/-! ### Distinct Hook-Length-Two Moment Recurrence and Closed Form -/

section DistinctGeneratingFunction

private def distinctHookChooseSeries (R : Type*) [Semiring R] (k M : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ p ∈ Nat.Partition.boundedDistincts M n, ((p.hookCount 2).choose k : R)

private def distinctHookChooseMaxSeries (R : Type*) [Semiring R] (k M : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ p ∈ {p ∈ Nat.Partition.boundedDistincts M n | M ∈ p.parts},
      ((p.hookCount 2).choose k : R)

private theorem distinctHookChooseSeries_zero_left (R : Type*) [Semiring R] (M : ℕ) :
    distinctHookChooseSeries R 0 M = boundedDistinctsSeries R M := by
  ext n; simp [distinctHookChooseSeries]

private theorem distinctHookChooseSeries_two_left (R : Type*) [Semiring R] (M : ℕ) :
    distinctHookChooseSeries R 2 M = distinctHookTwoPairSeries R M := by
  ext n; rw [coeff_distinctHookTwoPairSeries_eq_sum]; simp [distinctHookChooseSeries]

private theorem distinctHookChooseSeries_succ_left_eq_zero_of_le_one (R : Type*) [Semiring R]
    (k : ℕ) {M : ℕ} (hM : M ≤ 1) : distinctHookChooseSeries R (k + 1) M = 0 := by
  ext n; simp only [distinctHookChooseSeries, coeff_mk, map_zero]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Nat.Partition.hookCount_two_eq_zero_of_mem_boundedDistincts_le_one hM hp,
    Nat.choose_zero_succ, Nat.cast_zero]

private theorem distinctHookChooseSeries_split {R : Type*} [Semiring R] (k : ℕ) {M : ℕ}
    (hM : 1 ≤ M) :
    distinctHookChooseSeries R k M =
      distinctHookChooseSeries R k (M - 1) + distinctHookChooseMaxSeries R k M := by
  ext n; simp only [distinctHookChooseSeries, distinctHookChooseMaxSeries, map_add, coeff_mk]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Nat.Partition.boundedDistincts M n)
    (p := fun p : n.Partition ↦ M ∈ p.parts), add_comm,
    Nat.Partition.filter_notMem_boundedDistincts hM]

private theorem distinctHookChooseMaxSeries_zero_left {R : Type*} [Semiring R] {M : ℕ}
    (hM : 1 ≤ M) :
    distinctHookChooseMaxSeries R 0 M = X ^ M * distinctHookChooseSeries R 0 (M - 1) := by
  ext n; rw [distinctHookChooseMaxSeries, coeff_mk, coeff_X_pow_mul',
    Nat.Partition.sum_boundedDistincts_mem_max hM n (fun m : ℕ ↦ (m.choose 0 : R))]
  split_ifs <;> simp [distinctHookChooseSeries]

/-- Finite $q$-Pochhammer product evaluation of `boundedDistinctsSeries R M` over any commutative
ring `R`: $\sum_{n \ge 0} \#\mathrm{boundedDistincts}(M, n) X^n = (-X; X)_M$. -/
theorem boundedDistinctsSeries_eq {R : Type*} [CommRing R] (M : ℕ) :
    boundedDistinctsSeries R M = QAnalogue.qPochhammer (-X : R⟦X⟧) X M := by
  rw [← distinctHookChooseSeries_zero_left]
  induction M with
  | zero => rw [distinctHookChooseSeries_zero_left, boundedDistinctsSeries_zero,
      QAnalogue.qPochhammer_zero]
  | succ M ih =>
    have hM1 : 1 ≤ M + 1 := by omega
    rw [distinctHookChooseSeries_split 0 hM1, distinctHookChooseMaxSeries_zero_left hM1,
      Nat.add_sub_cancel, ih, QAnalogue.qPochhammer_succ_right]; ring

private theorem distinctHookChooseMaxSeries_succ_left {R : Type*} [Semiring R] (k : ℕ) {M : ℕ}
    (hM : 2 ≤ M) :
    distinctHookChooseMaxSeries R (k + 1) M =
      X ^ M * distinctHookChooseSeries R (k + 1) (M - 1) +
        X ^ M * distinctHookChooseSeries R k (M - 2) := by
  ext n; rw [distinctHookChooseMaxSeries, coeff_mk, map_add, coeff_X_pow_mul', coeff_X_pow_mul',
    Nat.Partition.sum_boundedDistincts_mem_max (by omega : 1 ≤ M) n
      (fun m : ℕ ↦ (m.choose (k + 1) : R))]
  split_ifs with hle
  · simp only [distinctHookChooseSeries, coeff_mk]
    have hstep : ∀ q ∈ Nat.Partition.boundedDistincts (M - 1) (n - M),
        (((q.adjoinParts {M}
          (fun x hx ↦ by rw [Multiset.mem_singleton.mp hx]; omega)).hookCount 2).choose
          (k + 1) : R) =
        ((q.hookCount 2).choose (k + 1) : R) +
          if M - 1 ∉ q.parts then ((q.hookCount 2).choose k : R) else 0 := fun q hq ↦ by
      rw [Nat.Partition.hookCount_two_adjoinParts_singleton hM hq]
      split_ifs <;> [simp; rw [Nat.choose_succ_succ, Nat.cast_add, add_comm]]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Nat.Partition.filter_notMem_boundedDistincts (by omega : 1 ≤ M - 1),
      show M - 1 - 1 = M - 2 by omega]
  · simp

private theorem distinctHookChooseSeries_succ_recurrence {R : Type*} [CommRing R] (k : ℕ) {M : ℕ}
    (hM : 2 ≤ M) :
    distinctHookChooseSeries R (k + 1) M =
      (1 + X ^ M) * distinctHookChooseSeries R (k + 1) (M - 1) +
        X ^ M * distinctHookChooseSeries R k (M - 2) := by
  rw [distinctHookChooseSeries_split (k + 1) (by omega : 1 ≤ M),
    distinctHookChooseMaxSeries_succ_left k hM]; ring

private theorem distinctHookChooseSeries_one_add_two {R : Type*} [CommRing R] (r : ℕ) :
    distinctHookChooseSeries R 1 (r + 2) =
      (X : R⟦X⟧) ^ 2 * QAnalogue.qInt X (r + 1) * QAnalogue.qPochhammer (-X ^ 2) X r := by
  induction r with
  | zero =>
    rw [distinctHookChooseSeries_succ_recurrence 0 (le_refl 2),
      distinctHookChooseSeries_succ_left_eq_zero_of_le_one R 0 (le_refl 1),
      distinctHookChooseSeries_zero_left, boundedDistinctsSeries_zero]; simp
  | succ r ih =>
    rw [show r + 1 + 2 = (r + 2) + 1 by omega,
      distinctHookChooseSeries_succ_recurrence 0 (by omega : 2 ≤ (r + 2) + 1),
      Nat.add_sub_cancel, show (r + 2) + 1 - 2 = r + 1 by omega, ih,
      distinctHookChooseSeries_zero_left, boundedDistinctsSeries_eq,
      QAnalogue.qPochhammer_succ_left (-X : R⟦X⟧) X r, show (-X : R⟦X⟧) * X = -X ^ 2 by ring,
      show 1 - (-X : R⟦X⟧) = 1 + X by ring,
      QAnalogue.qPochhammer_succ_right (-X ^ 2 : R⟦X⟧) X r,
      show 1 - -(X : R⟦X⟧) ^ 2 * X ^ r = 1 + X ^ (r + 2) by
        rw [neg_mul, sub_neg_eq_add, ← pow_add, add_comm 2 r],
      QAnalogue.qInt_succ X (r + 1)]
    linear_combination
      X ^ (r + 4) * QAnalogue.qPochhammer (-X ^ 2 : R⟦X⟧) X r *
        QAnalogue.qInt_mul_sub_one (X : R⟦X⟧) (r + 1)

/-- For $M = 3$, no partition into distinct parts at most `3` has two hooks of length `2`. -/
@[simp, grind =]
theorem distinctHookTwoPairSeries_three (R : Type*) [Semiring R] :
    distinctHookTwoPairSeries R 3 = 0 := by
  have hZ : distinctHookTwoPairSeries ℤ 3 = 0 := by
    rw [← distinctHookChooseSeries_two_left,
      distinctHookChooseSeries_succ_recurrence 1 (by decide : 2 ≤ 3),
      show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl,
      distinctHookChooseSeries_two_left, distinctHookTwoPairSeries_two,
      distinctHookChooseSeries_succ_left_eq_zero_of_le_one ℤ 0 (le_refl 1)]; simp
  ext n; have hn : coeff n (distinctHookTwoPairSeries ℤ 3) = 0 := by rw [hZ, map_zero]
  rw [coeff_distinctHookTwoPairSeries] at hn ⊢
  simp [Int.ofNat_eq_zero.mp hn]

private theorem distinctHookChooseSeries_two_add_four {R : Type*} [CommRing R] (r : ℕ) :
    distinctHookChooseSeries R 2 (r + 4) =
      (X : R⟦X⟧) ^ 6 * QAnalogue.qBinom X (r + 2) 2 * QAnalogue.qPochhammer (-X ^ 3) X r := by
  induction r with
  | zero =>
    rw [distinctHookChooseSeries_succ_recurrence 1 (by decide : 2 ≤ 4),
      show 0 + 4 - 1 = 3 from rfl, show 0 + 4 - 2 = 0 + 2 from rfl,
      distinctHookChooseSeries_two_left, distinctHookTwoPairSeries_three,
      distinctHookChooseSeries_one_add_two 0]; simp; ring
  | succ r ih =>
    rw [show r + 1 + 4 = (r + 4) + 1 by omega,
      distinctHookChooseSeries_succ_recurrence 1 (by omega : 2 ≤ (r + 4) + 1),
      Nat.add_sub_cancel, show (r + 4) + 1 - 2 = (r + 1) + 2 by omega, ih,
      distinctHookChooseSeries_one_add_two (r + 1),
      QAnalogue.qPochhammer_succ_left (-X ^ 2 : R⟦X⟧) X r,
      show -(X : R⟦X⟧) ^ 2 * X = -X ^ 3 by ring, show 1 - -(X : R⟦X⟧) ^ 2 = 1 + X ^ 2 by ring,
      QAnalogue.qPochhammer_succ_right (-X ^ 3 : R⟦X⟧) X r,
      show 1 - -(X : R⟦X⟧) ^ 3 * X ^ r = 1 + X ^ (r + 3) by
        rw [neg_mul, sub_neg_eq_add, ← pow_add, add_comm 3 r],
      show r + 1 + 2 = (r + 2) + 1 by omega, QAnalogue.qBinom_succ_succ' X (r + 2) 1,
      show r + 2 - 1 = r + 1 by omega, QAnalogue.qBinom_one_right]
    have hbin_id : (X ^ 2 - 1) * QAnalogue.qBinom (X : R⟦X⟧) (r + 2) 2 =
        QAnalogue.qInt X (r + 2) * (X ^ (r + 1) - 1) := by
      have habs := QAnalogue.qBinom_succ_mul_qInt (X : R⟦X⟧) (r + 1) 1
      rw [QAnalogue.qBinom_one_right] at habs
      calc
        (X ^ 2 - 1) * QAnalogue.qBinom (X : R⟦X⟧) (r + 2) 2
          = (QAnalogue.qBinom X (r + 2) 2 * QAnalogue.qInt X 2) * (X - 1) := by
            rw [← QAnalogue.qInt_mul_sub_one (X : R⟦X⟧) 2]; ring
        _ = QAnalogue.qInt X (r + 2) * (QAnalogue.qInt X (r + 1) * (X - 1)) := by
            rw [habs, mul_assoc]
        _ = QAnalogue.qInt X (r + 2) * (X ^ (r + 1) - 1) := by
            rw [QAnalogue.qInt_mul_sub_one (X : R⟦X⟧) (r + 1)]
    linear_combination
      X ^ (r + 9) * QAnalogue.qPochhammer (-X ^ 3 : R⟦X⟧) X r * hbin_id

/-- Closed-form Berkovich–Dhar generating function for pairs of hook-length-two cells in partitions
into distinct parts at most $M$ ($M \ge 4$) over any commutative ring `R`:
$\sum_{n, m \ge 0} \binom{m}{2} b_2(M, m, n) X^n = X^6 \binom{M - 2}{2}_X (-X^3; X)_{M - 4}$. -/
theorem distinctHookTwoPairSeries_eq_general {R : Type*} [CommRing R] {M : ℕ} (hM : 4 ≤ M) :
    distinctHookTwoPairSeries R M =
      (PowerSeries.X : R⟦X⟧) ^ 6 * QAnalogue.qBinom PowerSeries.X (M - 2) 2 *
        QAnalogue.qPochhammer (-PowerSeries.X ^ 3) PowerSeries.X (M - 4) := by
  rw [← distinctHookChooseSeries_two_left]
  conv_lhs => rw [show M = (M - 4) + 4 by omega]
  rw [distinctHookChooseSeries_two_add_four (M - 4), show M - 4 + 2 = M - 2 by omega]

/-- Closed-form generating function for pairs of hook-length-two cells in partitions into distinct
parts at most $2L$ ($L \ge 2$) over any commutative ring `R`:
$\sum_{n, m \ge 0} \binom{m}{2} b_2(2L, m, n) X^n = X^6 \binom{2L - 2}{2}_X (-X^3; X)_{2L - 4}$. -/
theorem distinctHookTwoPairSeries_two_mul_eq {R : Type*} [CommRing R] {L : ℕ} (hL : 2 ≤ L) :
    distinctHookTwoPairSeries R (2 * L) =
      (PowerSeries.X : R⟦X⟧) ^ 6 * QAnalogue.qBinom PowerSeries.X (2 * L - 2) 2 *
        QAnalogue.qPochhammer (-PowerSeries.X ^ 3) PowerSeries.X (2 * L - 4) :=
  distinctHookTwoPairSeries_eq_general (by omega : 4 ≤ 2 * L)

end DistinctGeneratingFunction

/-! ### Section 3 Analytic Proof of the Strengthened Hook-Pair Inequality -/

/-- Coefficientwise dominance `oddHookTwoPairSeries R L ⪰ distinctHookTwoPairSeries R (2 * L)` over
any ordered commutative ring `R` for every $L \ge 1$. -/
theorem distinctHookTwoPairSeries_coeffLe_oddHookTwoPairSeries {R : Type*} [CommRing R]
    [PartialOrder R] [IsOrderedRing R] {L : ℕ} (hL : 1 ≤ L) :
    PowerSeries.CoeffLe (distinctHookTwoPairSeries R (2 * L)) (oddHookTwoPairSeries R L) := by
  rcases eq_or_lt_of_le hL with rfl | hL2
  · rw [show 2 * 1 = 2 from rfl, distinctHookTwoPairSeries_two, oddHookTwoPairSeries_one]
  · set F : R⟦X⟧ := (1 - X ^ (2 * L - 2)) * Ring.inverse (1 - X ^ 2) +
      X ^ 3 * QAnalogue.qBinom (X ^ 2) (L - 1) 2
    have hF_nonneg : HasNonnegCoeffs F := by
      have hg : (1 - (X : R⟦X⟧) ^ (2 * L - 2)) * Ring.inverse (1 - X ^ 2) =
          QAnalogue.qInt (X ^ 2) (L - 1) := by
        rw [show 2 * L - 2 = 2 * (L - 1) by omega]
        exact one_sub_X_pow_mul_ringInverse (by decide)
      change HasNonnegCoeffs ((1 - X ^ (2 * L - 2)) * Ring.inverse (1 - X ^ 2) +
        X ^ 3 * QAnalogue.qBinom (X ^ 2) (L - 1) 2)
      rw [hg]; infer_instance
    have hstep1 : CoeffLe (distinctHookTwoPairSeries R (2 * L))
        (X ^ 5 * (Ring.inverse (QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) (L - 1)) * F)) := by
      have hmain := (qSeries_hookTwo_strengthened_ring (R := R) hL2).mul_left_of_nonneg
        (inferInstance : HasNonnegCoeffs ((X : R⟦X⟧) ^ 5))
      have hdist : (X : R⟦X⟧) ^ 5 * (X * QAnalogue.qBinom X (2 * L - 2) 2 *
            QAnalogue.qPochhammer (-X ^ 3) X (2 * L - 4)) =
          distinctHookTwoPairSeries R (2 * L) := by
        rw [distinctHookTwoPairSeries_two_mul_eq hL2]; ring
      rwa [hdist] at hmain
    have hstep2 : CoeffLe
        (X ^ 5 * (Ring.inverse (QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) (L - 1)) * F))
        (X ^ 5 * Ring.inverse (QAnalogue.qPochhammer (X : R⟦X⟧) (X ^ 2) L) * F) := by
      rw [← mul_assoc]
      exact ((coeffLe_ringInverse_qPochhammer_X_of_le (R := R) (d := 2)
        (by omega : L - 1 ≤ L)).mul_left_of_nonneg
          (inferInstance : HasNonnegCoeffs ((X : R⟦X⟧) ^ 5))).mul_right_of_nonneg hF_nonneg
    exact (hstep1.trans hstep2).trans (oddHookTwoPairSeries_lower_bound_ring hL2)

/-- Concrete benchmark evaluation: the $X^6$-coefficient of `distinctHookTwoPairSeries R 4` is `1`.
-/
theorem coeff_distinctHookTwoPairSeries_four_six {R : Type*} [Semiring R] :
    coeff 6 (distinctHookTwoPairSeries R 4) = 1 := by
  rw [coeff_distinctHookTwoPairSeries,
    Nat.Partition.finsum_choose_two_mul_distinctHookTwoCount_four_six, Nat.cast_one]

/-- Concrete benchmark evaluation: the $X^6$-coefficient of `oddHookTwoPairSeries R 2` is `2`. -/
theorem coeff_oddHookTwoPairSeries_two_six {R : Type*} [Semiring R] :
    coeff 6 (oddHookTwoPairSeries R 2) = 2 := by
  rw [coeff_oddHookTwoPairSeries, Nat.Partition.finsum_choose_two_mul_oddHookTwoCount_two_six,
    Nat.cast_ofNat]

end PowerSeries

namespace Nat.Partition

/-- Analytic proof of Rong Chen's strengthened hook-pair inequality: for all integers $L \ge 1$ and
$n \ge 0$, $\sum_{m \ge 0} \binom{m}{2} b_2(2L, m, n) \le \sum_{m \ge 0} \binom{m}{2} a_2(L, m, n)$.
-/
theorem sum_choose_two_distinctHookTwoCount_two_mul_le_analytic {L : ℕ} (hL : 1 ≤ L) (n : ℕ) :
    (∑ᶠ m : ℕ, m.choose 2 * Nat.Partition.distinctHookTwoCount (2 * L) m n) ≤
      ∑ᶠ m : ℕ, m.choose 2 * Nat.Partition.oddHookTwoCount L m n := by
  have hcoeff :=
    (PowerSeries.distinctHookTwoPairSeries_coeffLe_oddHookTwoPairSeries (R := ℤ) hL).coeff_le n
  rw [PowerSeries.coeff_distinctHookTwoPairSeries, PowerSeries.coeff_oddHookTwoPairSeries] at hcoeff
  exact Int.ofNat_le.mp hcoeff

/-- Analytic proof of the Berkovich–Dhar hook-pair conjecture: for all integers $L \ge 1$ and
$n \ge 0$, $\sum_{m \ge 0} \binom{m}{2} b_2(L, m, n) \le \sum_{m \ge 0} \binom{m}{2} a_2(L, m, n)$.
-/
theorem berkovich_dhar_hook_pair_conjecture_analytic {L : ℕ} (hL : 1 ≤ L) (n : ℕ) :
    (∑ᶠ m : ℕ, m.choose 2 * Nat.Partition.distinctHookTwoCount L m n) ≤
      ∑ᶠ m : ℕ, m.choose 2 * Nat.Partition.oddHookTwoCount L m n := by
  have hmono : (∑ᶠ m : ℕ, m.choose 2 * distinctHookTwoCount L m n) ≤
      ∑ᶠ m : ℕ, m.choose 2 * distinctHookTwoCount (2 * L) m n := by
    rw [finsum_choose_two_mul_distinctHookTwoCount, finsum_choose_two_mul_distinctHookTwoCount]
    exact Finset.sum_le_sum fun m _ ↦ Nat.mul_le_mul_left _ (distinctHookTwoCount_le_two_mul L m n)
  exact hmono.trans (sum_choose_two_distinctHookTwoCount_two_mul_le_analytic hL n)

/-- Analytic common largest-part bound corollary: for every $L \ge 1$ and $n \ge 0$, the total
number of unordered pairs of cells of hook length two in odd partitions of `n` with parts at most
`L` (`boundedOdds ((L + 1) / 2) n`) is at least that in distinct partitions of `n` with parts at
most `L` (`boundedDistincts L n`). -/
theorem sum_choose_two_distinctHookTwoCount_le_ceil_half_analytic {L : ℕ} (hL : 1 ≤ L) (n : ℕ) :
    (∑ᶠ m : ℕ, m.choose 2 * Nat.Partition.distinctHookTwoCount L m n) ≤
      ∑ᶠ m : ℕ, m.choose 2 * Nat.Partition.oddHookTwoCount ((L + 1) / 2) m n := by
  have hL_ceil : 1 ≤ (L + 1) / 2 := by omega
  have hmono : (∑ᶠ m : ℕ, m.choose 2 * distinctHookTwoCount L m n) ≤
      ∑ᶠ m : ℕ, m.choose 2 * distinctHookTwoCount (2 * ((L + 1) / 2)) m n := by
    rw [finsum_choose_two_mul_distinctHookTwoCount, finsum_choose_two_mul_distinctHookTwoCount]
    exact Finset.sum_le_sum fun m _ ↦
      Nat.mul_le_mul_left _ (distinctHookTwoCount_mono (by omega : L ≤ 2 * ((L + 1) / 2)) m n)
  exact hmono.trans (sum_choose_two_distinctHookTwoCount_two_mul_le_analytic hL_ceil n)

end Nat.Partition
