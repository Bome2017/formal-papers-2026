module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amita Malik, Rishabh Sarma, "Overpartitions
   with repeated smallest non-overlined part", arXiv:2601.15601 (v2),
   https://arxiv.org/abs/2601.15601. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15601.Defs
public import Papers.arxiv_2601_15601.OverpartitionGenFun

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Combinatorial Generating-Function Identities for Repeated Smallest-Part Classes

This module proves all five combinatorial generating-function identities from Section 1 of Malik
and Sarma's paper *"Overpartitions with repeated smallest non-overlined part"*
(`arXiv:2601.15601v2`), connecting the five counting functions in `Papers.arxiv_2601_15601.Defs`
to the infinite $q$-series evaluated in `Papers.arxiv_2601_15601.QSeriesIdentities` via the
arithmetic-progression generating-function engine in
`Papers.arxiv_2601_15601.OverpartitionGenFun`.

## Main declarations

- Exact finite-sum decompositions by smallest part `s = m + 1`:
  `sptDistinctCount_eq_sum`, `sptOverpartitionCount_eq_sum`, `sptDiffCount_eq_sum`,
  `sptOddOverpartitionCount_eq_sum`, `sptOddDiffCount_eq_sum`.
- Analytic generating functions (`HasSum` and `1`-indexed `tsum` forms) over any complete normed
  field `𝕜` with `‖q‖ < 1` and `1 ≤ k`:
  `hasSum_sptDistinctCount`, `tsum_sptDistinctCount_succ`,
  `hasSum_sptOverpartitionCount`, `tsum_sptOverpartitionCount_succ`,
  `hasSum_sptDiffCount`, `tsum_sptDiffCount_succ`,
  `hasSum_sptOddOverpartitionCount`, `tsum_sptOddOverpartitionCount_succ`,
  `hasSum_sptOddDiffCount`, `tsum_sptOddDiffCount_succ`.
-/

public section

namespace Papers.arxiv_2601_15601

/-! ### Part 1: Shared Smallest-Part Decomposition Helpers -/

private theorem parts_eq_replicate_add_filter {n s k : ℕ} {p : Nat.Partition n}
    (hmin : ∀ a ∈ p.parts, s ≤ a) (hcnt : p.parts.count s = k) :
    p.parts = Multiset.replicate k s + p.parts.filter (s < ·) := by
  ext a
  rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
  split_ifs with h1 h2 h2
  · omega
  · rw [← h1, hcnt, add_zero]
  · rw [zero_add]
  · have hnot : a ∉ p.parts := fun ha ↦ by have := hmin a ha; omega
    rw [Multiset.count_eq_zero_of_notMem hnot, add_zero]

private def removeSmallestPart {n : ℕ} (p : Nat.Partition n) (s k : ℕ)
    (hsum : (p.parts.filter (s < ·)).sum = n - k * s) : Nat.Partition (n - k * s) :=
  ⟨p.parts.filter (s < ·), fun ha ↦ p.parts_pos (Multiset.mem_of_mem_filter ha), hsum⟩

private def addSmallestPart {n r : ℕ} (p : Nat.Partition r) (s k : ℕ)
    (hs : 0 < s) (hsum : k * s + r = n) : Nat.Partition n :=
  ⟨Multiset.replicate k s + p.parts,
    fun {a} ha ↦ by
      rcases Multiset.mem_add.mp ha with ha' | ha'
      · rw [(Multiset.mem_replicate.mp ha').2]; exact hs
      · exact p.parts_pos ha',
    by rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, p.parts_sum, hsum]⟩

private def minPartSubOne {n : ℕ} (p : Nat.Partition n) : ℕ :=
  if h : p.parts.toFinset.Nonempty then p.parts.toFinset.min' h - 1 else 0

private theorem minPartSubOne_eq {n s : ℕ} {p : Nat.Partition n}
    (hs : s ∈ p.parts) (hmin : ∀ a ∈ p.parts, s ≤ a) :
    minPartSubOne p = s - 1 := by
  have hne : p.parts.toFinset.Nonempty := ⟨s, Multiset.mem_toFinset.mpr hs⟩
  have hmin' : p.parts.toFinset.min' hne = s :=
    (Finset.min'_eq_iff _ hne s).mpr
      ⟨Multiset.mem_toFinset.mpr hs, fun a ha ↦ hmin a (Multiset.mem_toFinset.mp ha)⟩
  simp only [minPartSubOne, hne, ↓reduceDIte, hmin']

private theorem removeSmallestPart_facts {n s k : ℕ} {p : Nat.Partition n}
    (hs : s ∈ p.parts) (hmin : ∀ a ∈ p.parts, s ≤ a) (hcnt : p.parts.count s = k) :
    minPartSubOne p + 1 = s ∧ minPartSubOne p < n ∧
      k * (minPartSubOne p + 1) ≤ n ∧
      (p.parts.filter (minPartSubOne p + 1 < ·)).sum = n - k * (minPartSubOne p + 1) := by
  have hs1 : 1 ≤ s := p.parts_pos hs
  have hsn : s ≤ n := p.parts_sum ▸ Multiset.le_sum_of_mem hs
  have hm : minPartSubOne p = s - 1 := minPartSubOne_eq hs hmin
  have hms : minPartSubOne p + 1 = s := by omega
  have hsplit := congrArg Multiset.sum (parts_eq_replicate_add_filter hmin hcnt)
  rw [p.parts_sum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hsplit
  refine ⟨hms, by omega, by rw [hms]; omega, ?_⟩
  rw [hms]; omega

private theorem addSmallestPart_facts {n r m k : ℕ} (hk : 1 ≤ k) (hsum : k * (m + 1) + r = n)
    {p' : Nat.Partition r} (hge : ∀ a ∈ p'.parts, m + 2 ≤ a) :
    let p := addSmallestPart p' (m + 1) k (Nat.succ_pos m) hsum
    m + 1 ∈ p.parts ∧ (∀ a ∈ p.parts, m + 1 ≤ a) ∧ p.parts.count (m + 1) = k ∧
      minPartSubOne p = m ∧ p.parts.filter (m + 1 < ·) = p'.parts := by
  intro p
  have hp : p.parts = Multiset.replicate k (m + 1) + p'.parts := rfl
  have hmem : m + 1 ∈ p.parts := by
    rw [hp, Multiset.mem_add]
    exact Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)
  have hmin : ∀ a ∈ p.parts, m + 1 ≤ a := fun a ha ↦ by
    rw [hp, Multiset.mem_add] at ha
    rcases ha with ha | ha
    · rw [(Multiset.mem_replicate.mp ha).2]
    · have := hge a ha; omega
  have hcnt : p.parts.count (m + 1) = k := by
    rw [hp, Multiset.count_add, Multiset.count_replicate_self,
      Multiset.count_eq_zero_of_notMem]
    · exact add_zero k
    · intro h; have := hge _ h; omega
  have hm : minPartSubOne p = m := by rw [minPartSubOne_eq hmem hmin, Nat.add_sub_cancel]
  have hfilt : p.parts.filter (m + 1 < ·) = p'.parts := by
    rw [hp, Multiset.filter_add, Multiset.filter_eq_nil.mpr,
      Multiset.filter_eq_self.mpr (fun a ha ↦ by have := hge a ha; omega), zero_add]
    intro a ha; rw [(Multiset.mem_replicate.mp ha).2]; exact lt_irrefl _
  exact ⟨hmem, hmin, hcnt, hm, hfilt⟩

private theorem overpartitionAP_mem_parts_iff {a₀ d n : ℕ} {y : Nat.Partition n × Finset ℕ} :
    y ∈ overpartitionAP a₀ a₀ d n ↔
      Nat.Partition.IsOverpartition y.1 y.2 ∧
        ∀ a ∈ y.1.parts, a₀ ≤ a ∧ (a - a₀) % d = 0 := by
  rw [mem_overpartitionAP]
  refine and_congr_right fun hov ↦ ?_
  have hsub : y.2.val ≤ y.1.parts := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases ha : a ∈ y.2
    · rw [Multiset.count_eq_one_of_mem y.2.nodup ha]
      exact Multiset.count_pos.mpr
        (Multiset.mem_toFinset.mp ((Nat.Partition.isOverpartition_iff.mp hov) ha))
    · rw [Multiset.count_eq_zero_of_notMem (show a ∉ y.2.val from ha)]
      exact Nat.zero_le _
  have hparts : y.1.parts = y.2.val + nonOverlinedParts y := by
    rw [nonOverlinedParts_def, add_tsub_cancel_of_le hsub]
  constructor
  · rintro ⟨h1, h2⟩ a ha
    rw [hparts, Multiset.mem_add] at ha
    rcases ha with ha | ha
    · exact h1 a ha
    · exact h2 a ha
  · intro hall
    exact ⟨fun a ha ↦ hall a (by rw [hparts, Multiset.mem_add]; exact Or.inl ha),
      fun b hb ↦ hall b (by rw [hparts, Multiset.mem_add]; exact Or.inr hb)⟩

private theorem mem_distincts_iff {n : ℕ} {c : Nat.Partition n} :
    c ∈ Nat.Partition.distincts n ↔ c.parts.Nodup := by
  simp [Nat.Partition.distincts]

/-! ### Part 2: Unified Overpartition Smallest-Part Bijection (`d = 1` and `d = 2`) -/

private def IsSptOverpartitionAP (d k : ℕ) {n : ℕ} (x : Nat.Partition n × Finset ℕ) : Prop :=
  Nat.Partition.IsOverpartition x.1 x.2 ∧
    ∃ s : ℕ, s ∈ x.1.parts ∧ (∀ a ∈ x.1.parts, s ≤ a) ∧
      x.1.parts.count s = k ∧ (∀ b ∈ x.2, s < b) ∧
      ∀ a ∈ x.1.parts, s < a → (a - (s + 1)) % d = 0

private noncomputable instance instDecidableIsSptOverpartitionAP (d k : ℕ) {n : ℕ}
    (x : Nat.Partition n × Finset ℕ) : Decidable (IsSptOverpartitionAP d k x) :=
  Classical.propDecidable _

private noncomputable def sptOverpartitionsAP (d k n : ℕ) :
    Finset (Nat.Partition n × Finset ℕ) :=
  (Nat.Partition.overpartitions n).filter (IsSptOverpartitionAP d k)

private theorem mem_sptOverpartitionsAP {d k n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ sptOverpartitionsAP d k n ↔ IsSptOverpartitionAP d k x := by
  rw [sptOverpartitionsAP, Finset.mem_filter, Nat.Partition.mem_overpartitions]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

private theorem sptOverpartitionsAP_one (k n : ℕ) :
    sptOverpartitionsAP 1 k n = sptOverpartitions k n := by
  ext x
  rw [mem_sptOverpartitionsAP, mem_sptOverpartitions, isSptOverpartition_iff_exists_min]
  simp only [IsSptOverpartitionAP, Nat.mod_one, implies_true, and_true]

private theorem sptOverpartitionsAP_two (k n : ℕ) :
    sptOverpartitionsAP 2 k n = sptOddOverpartitions k n := by
  ext x
  rw [mem_sptOverpartitionsAP, mem_sptOddOverpartitions, isSptOddOverpartition_iff_exists_min]
  refine and_congr_right fun _ ↦ exists_congr fun s ↦
    and_congr_right fun _ ↦ and_congr_right fun hmin ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h a ha hne
    have hlt : s < a := lt_of_le_of_ne (hmin a ha) hne.symm
    have hmod := h a ha hlt; omega
  · intro h a ha hlt
    have hpar := h a ha (ne_of_gt hlt); omega

private theorem sum_sptOverpartitionsAP_eq (d k : ℕ) (hk : 1 ≤ k) (ε : ℤ) (n : ℕ) :
    ∑ x ∈ sptOverpartitionsAP d k n, ε ^ (x.1.parts.card - k) =
      ∑ m ∈ Finset.range n,
        if k * (m + 1) ≤ n then
          overpartitionAPSigned (m + 2) (m + 2) d ε (n - k * (m + 1))
        else 0 := by
  have hrhs :
      ∑ m ∈ Finset.range n,
        (if k * (m + 1) ≤ n then
          overpartitionAPSigned (m + 2) (m + 2) d ε (n - k * (m + 1))
        else 0) =
      ∑ z ∈ ((Finset.range n).filter (fun m ↦ k * (m + 1) ≤ n)).sigma
        (fun m ↦ overpartitionAP (m + 2) (m + 2) d (n - k * (m + 1))),
        ε ^ z.2.1.parts.card := by
    rw [Finset.sum_sigma, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> simp [overpartitionAPSigned_def]
  rw [hrhs]
  let f : Nat.Partition n × Finset ℕ →
      (m : ℕ) × (Nat.Partition (n - k * (m + 1)) × Finset ℕ) :=
    fun x ↦
      let m := minPartSubOne x.1
      if hsum : (x.1.parts.filter (m + 1 < ·)).sum = n - k * (m + 1) then
        ⟨m, (removeSmallestPart x.1 (m + 1) k hsum, x.2)⟩
      else ⟨0, (default, ∅)⟩
  have hf_eq : ∀ {x : Nat.Partition n × Finset ℕ}
      (hsum : (x.1.parts.filter (minPartSubOne x.1 + 1 < ·)).sum =
        n - k * (minPartSubOne x.1 + 1)),
      f x = ⟨minPartSubOne x.1,
        (removeSmallestPart x.1 (minPartSubOne x.1 + 1) k hsum, x.2)⟩ :=
    fun hsum ↦ by simp only [f, hsum, ↓reduceDIte]
  refine Finset.sum_nbij' f
    (fun z ↦
      if hle : k * (z.1 + 1) ≤ n then
        (addSmallestPart z.2.1 (z.1 + 1) k (Nat.succ_pos z.1) (Nat.add_sub_of_le hle), z.2.2)
      else (default, ∅))
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hov, s, hs_mem, hs_min, hs_cnt, hs_ov, hs_ap⟩ := mem_sptOverpartitionsAP.mp hx
    obtain ⟨hms, hmlt, hkle, hsum'⟩ := removeSmallestPart_facts hs_mem hs_min hs_cnt
    rw [hf_eq hsum']
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
      overpartitionAP_mem_parts_iff]
    refine ⟨⟨hmlt, hkle⟩, ?_, fun a ha ↦ ?_⟩
    · rw [Nat.Partition.isOverpartition_iff]
      intro b hb
      rw [Multiset.mem_toFinset, removeSmallestPart, Multiset.mem_filter]
      exact ⟨Multiset.mem_toFinset.mp ((Nat.Partition.isOverpartition_iff.mp hov) hb),
        by rw [hms]; exact hs_ov b hb⟩
    · rw [removeSmallestPart, Multiset.mem_filter] at ha
      have h2 : minPartSubOne x.1 + 2 = s + 1 := by omega
      exact ⟨by omega, by rw [h2]; exact hs_ap a ha.1 (by omega)⟩
  · intro z hz
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
      overpartitionAP_mem_parts_iff] at hz
    obtain ⟨⟨_, hle⟩, hov, hAP⟩ := hz
    obtain ⟨hmem, hmin, hcnt, _, _⟩ :=
      addSmallestPart_facts hk (Nat.add_sub_of_le hle) (fun a ha ↦ (hAP a ha).1)
    simp only [hle, ↓reduceDIte, mem_sptOverpartitionsAP, IsSptOverpartitionAP]
    refine ⟨?_, z.1 + 1, hmem, hmin, hcnt, ?_, ?_⟩
    · rw [Nat.Partition.isOverpartition_iff]
      intro b hb
      rw [Multiset.mem_toFinset, addSmallestPart, Multiset.mem_add]
      exact Or.inr (Multiset.mem_toFinset.mp ((Nat.Partition.isOverpartition_iff.mp hov) hb))
    · intro b hb
      have := (hAP b (Multiset.mem_toFinset.mp ((Nat.Partition.isOverpartition_iff.mp hov) hb))).1
      omega
    · intro a ha hlt
      rw [addSmallestPart, Multiset.mem_add] at ha
      rcases ha with ha | ha
      · rw [(Multiset.mem_replicate.mp ha).2] at hlt; exact absurd hlt (lt_irrefl _)
      · exact (hAP a ha).2
  · intro x hx
    obtain ⟨_, s, hs_mem, hs_min, hs_cnt, _, _⟩ := mem_sptOverpartitionsAP.mp hx
    obtain ⟨hms, _, hkle, hsum'⟩ := removeSmallestPart_facts hs_mem hs_min hs_cnt
    rw [hf_eq hsum']
    simp only [hkle, ↓reduceDIte]
    ext1
    · ext1
      simp only [addSmallestPart, removeSmallestPart, hms]
      exact (parts_eq_replicate_add_filter hs_min hs_cnt).symm
    · rfl
  · intro z hz
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
      overpartitionAP_mem_parts_iff] at hz
    obtain ⟨⟨_, hle⟩, _, hAP⟩ := hz
    simp only [hle, ↓reduceDIte]
    set p := addSmallestPart z.2.1 (z.1 + 1) k (Nat.succ_pos z.1) (Nat.add_sub_of_le hle)
    obtain ⟨_, _, _, hm_eq, hfilt⟩ :=
      addSmallestPart_facts hk (Nat.add_sub_of_le hle) (fun a ha ↦ (hAP a ha).1)
    have hsum' : (p.parts.filter (minPartSubOne p + 1 < ·)).sum =
        n - k * (minPartSubOne p + 1) := by rw [hm_eq, hfilt, z.2.1.parts_sum]
    rw [hf_eq (x := (p, z.2.2)) hsum']
    cases z with
    | mk m y =>
      cases y with
      | mk p' S =>
        dsimp only at hm_eq hfilt ⊢
        generalize minPartSubOne p = j at hm_eq hsum' ⊢
        subst hm_eq
        exact congrArg (Sigma.mk j) (Prod.ext (Nat.Partition.ext hfilt) rfl)
  · intro x hx
    obtain ⟨_, s, hs_mem, hs_min, hs_cnt, _, _⟩ := mem_sptOverpartitionsAP.mp hx
    obtain ⟨hms, _, _, hsum'⟩ := removeSmallestPart_facts hs_mem hs_min hs_cnt
    rw [hf_eq hsum']
    simp only [removeSmallestPart, hms]
    rw [count_gt_smallest_eq_card_sub hs_min hs_cnt]

private theorem sum_neg_one_pow_gt_eq_diff (d k n : ℕ) :
    ∑ x ∈ sptOverpartitionsAP d k n, (-1 : ℤ) ^ (x.1.parts.card - k) =
      (((sptOverpartitionsAP d k n).filter HasEvenGreaterParts).card : ℤ) -
        (((sptOverpartitionsAP d k n).filter HasOddGreaterParts).card : ℤ) := by
  have hparity : ∀ x ∈ sptOverpartitionsAP d k n,
      (HasEvenGreaterParts x ↔ Even (x.1.parts.card - k)) ∧
        (HasOddGreaterParts x ↔ Odd (x.1.parts.card - k)) := by
    intro x hx
    obtain ⟨hov, s, hs_mem, hs_min, hs_cnt, hs_ov, _⟩ := mem_sptOverpartitionsAP.mp hx
    have hspt : IsSptOverpartition k x :=
      isSptOverpartition_iff_exists_min.mpr ⟨hov, s, hs_mem, hs_min, hs_cnt, hs_ov⟩
    obtain ⟨_, s0, hs0_mem, hs0_min, _, _⟩ := (isSptOverpartition_def k x).mp hspt
    have hs_eq : s = s0 := le_antisymm
      (hs_min s0 (Multiset.mem_of_le (Multiset.sub_le_self _ _)
        ((nonOverlinedParts_def x) ▸ hs0_mem)))
      (hs0_min s (by
        have hs_not : s ∉ x.2 := fun h ↦ lt_irrefl s (hs_ov s h)
        rw [nonOverlinedParts_def, ← Multiset.count_pos, Multiset.count_sub,
          Multiset.count_eq_zero_of_notMem (show s ∉ x.2.val from hs_not), Nat.sub_zero]
        exact Multiset.count_pos.mpr hs_mem))
    subst hs_eq
    have huniq : ∀ s', s' ∈ nonOverlinedParts x → (∀ a ∈ nonOverlinedParts x, s' ≤ a) →
        s' = s := fun s' hs' hmin' ↦ le_antisymm (hmin' s hs0_mem) (hs0_min s' hs')
    have hcard : (x.1.parts.filter (s < ·)).card = x.1.parts.card - k :=
      count_gt_smallest_eq_card_sub hs_min hs_cnt
    rw [hasEvenGreaterParts_def, hasOddGreaterParts_def]
    exact ⟨⟨fun ⟨s', hs', hm', h⟩ ↦ by rwa [huniq s' hs' hm', hcard] at h,
        fun h ↦ ⟨s, hs0_mem, hs0_min, hcard.symm ▸ h⟩⟩,
      ⟨fun ⟨s', hs', hm', h⟩ ↦ by rwa [huniq s' hs' hm', hcard] at h,
        fun h ↦ ⟨s, hs0_mem, hs0_min, hcard.symm ▸ h⟩⟩⟩
  rw [← Finset.sum_filter_add_sum_filter_not (sptOverpartitionsAP d k n) HasEvenGreaterParts]
  have hodd_eq :
      (sptOverpartitionsAP d k n).filter (fun x ↦ ¬ HasEvenGreaterParts x) =
        (sptOverpartitionsAP d k n).filter HasOddGreaterParts := by
    ext x
    simp only [Finset.mem_filter]
    exact and_congr_right fun hx ↦ by rw [(hparity x hx).1, (hparity x hx).2, Nat.not_even_iff_odd]
  rw [hodd_eq]
  have hev :
      ∑ x ∈ (sptOverpartitionsAP d k n).filter HasEvenGreaterParts,
        (-1 : ℤ) ^ (x.1.parts.card - k) =
      (((sptOverpartitionsAP d k n).filter HasEvenGreaterParts).card : ℤ) := by
    rw [Finset.sum_congr rfl fun x hx ↦
      ((hparity x (Finset.mem_filter.mp hx).1).1.mp (Finset.mem_filter.mp hx).2).neg_one_pow]
    simp
  have hod :
      ∑ x ∈ (sptOverpartitionsAP d k n).filter HasOddGreaterParts,
        (-1 : ℤ) ^ (x.1.parts.card - k) =
      -(((sptOverpartitionsAP d k n).filter HasOddGreaterParts).card : ℤ) := by
    rw [Finset.sum_congr rfl fun x hx ↦
      ((hparity x (Finset.mem_filter.mp hx).1).2.mp (Finset.mem_filter.mp hx).2).neg_one_pow]
    simp
  rw [hev, hod, sub_eq_add_neg]

/-! ### Part 3: Combinatorial Decomposition Formulas -/

/-- Finite-sum decomposition of `sptDistinctCount k n` by smallest part `s = m + 1`. -/
theorem sptDistinctCount_eq_sum (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    (sptDistinctCount k n : ℤ) =
      ∑ m ∈ Finset.range n,
        if k * (m + 1) ≤ n then
          distinctAPSigned (m + 2) 1 1 (n - k * (m + 1))
        else 0 := by
  have hrhs :
      ∑ m ∈ Finset.range n,
        (if k * (m + 1) ≤ n then distinctAPSigned (m + 2) 1 1 (n - k * (m + 1)) else 0) =
      ∑ _z ∈ ((Finset.range n).filter (fun m ↦ k * (m + 1) ≤ n)).sigma
        (fun m ↦ distinctAP (m + 2) 1 (n - k * (m + 1))), (1 : ℤ) := by
    rw [Finset.sum_sigma, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs <;> simp [distinctAPSigned_def]
  rw [hrhs, sptDistinctCount_def,
    show ((sptDistincts k n).card : ℤ) = ∑ _p ∈ sptDistincts k n, (1 : ℤ) by simp]
  let f : Nat.Partition n → (m : ℕ) × Nat.Partition (n - k * (m + 1)) :=
    fun p ↦
      let m := minPartSubOne p
      if hsum : (p.parts.filter (m + 1 < ·)).sum = n - k * (m + 1) then
        ⟨m, removeSmallestPart p (m + 1) k hsum⟩
      else ⟨0, default⟩
  have hf_eq : ∀ {p : Nat.Partition n}
      (hsum : (p.parts.filter (minPartSubOne p + 1 < ·)).sum =
        n - k * (minPartSubOne p + 1)),
      f p = ⟨minPartSubOne p, removeSmallestPart p (minPartSubOne p + 1) k hsum⟩ :=
    fun hsum ↦ by simp only [f, hsum, ↓reduceDIte]
  refine Finset.sum_nbij' f
    (fun z ↦
      if hle : k * (z.1 + 1) ≤ n then
        addSmallestPart z.2 (z.1 + 1) k (Nat.succ_pos z.1) (Nat.add_sub_of_le hle)
      else default)
    ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    obtain ⟨s, hs_mem, hs_min, hs_cnt, hs_dist⟩ :=
      (isSptDistinct_def k p).mp (mem_sptDistincts.mp hp)
    obtain ⟨hms, hmlt, hkle, hsum'⟩ := removeSmallestPart_facts hs_mem hs_min hs_cnt
    rw [hf_eq hsum']
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
      mem_distinctAP, mem_distincts_iff, Nat.mod_one, and_true]
    refine ⟨⟨hmlt, hkle⟩, ?_, fun a ha ↦ by
      rw [removeSmallestPart, Multiset.mem_filter] at ha; omega⟩
    rw [removeSmallestPart, Multiset.nodup_iff_count_le_one]
    intro a
    rw [Multiset.count_filter]
    split_ifs with hlt
    · by_cases ha : a ∈ p.parts
      · exact (hs_dist a ha (by omega)).le
      · rw [Multiset.count_eq_zero_of_notMem ha]; exact Nat.zero_le 1
    · exact Nat.zero_le 1
  · intro z hz
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, mem_distinctAP,
      mem_distincts_iff, Nat.mod_one, and_true] at hz
    obtain ⟨⟨_, hle⟩, hnodup, hge⟩ := hz
    obtain ⟨hmem, hmin, hcnt, _, _⟩ := addSmallestPart_facts hk (Nat.add_sub_of_le hle) hge
    simp only [hle, ↓reduceDIte, mem_sptDistincts, isSptDistinct_def]
    refine ⟨z.1 + 1, hmem, hmin, hcnt, fun a ha hlt ↦ ?_⟩
    rw [addSmallestPart, Multiset.mem_add] at ha
    rcases ha with ha | ha
    · rw [(Multiset.mem_replicate.mp ha).2] at hlt; exact absurd hlt (lt_irrefl _)
    · rw [addSmallestPart, Multiset.count_add, Multiset.count_replicate,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (ne_of_lt hlt)), zero_add]
      exact le_antisymm (Multiset.nodup_iff_count_le_one.mp hnodup a) (Multiset.count_pos.mpr ha)
  · intro p hp
    obtain ⟨s, hs_mem, hs_min, hs_cnt, _⟩ := (isSptDistinct_def k p).mp (mem_sptDistincts.mp hp)
    obtain ⟨hms, _, hkle, hsum'⟩ := removeSmallestPart_facts hs_mem hs_min hs_cnt
    rw [hf_eq hsum']
    simp only [hkle, ↓reduceDIte]
    ext1
    simp only [addSmallestPart, removeSmallestPart, hms]
    exact (parts_eq_replicate_add_filter hs_min hs_cnt).symm
  · intro z hz
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, mem_distinctAP] at hz
    obtain ⟨⟨_, hle⟩, _, hAP⟩ := hz
    simp only [hle, ↓reduceDIte]
    set p := addSmallestPart z.2 (z.1 + 1) k (Nat.succ_pos z.1) (Nat.add_sub_of_le hle)
    obtain ⟨_, _, _, hm_eq, hfilt⟩ :=
      addSmallestPart_facts hk (Nat.add_sub_of_le hle) (fun a ha ↦ (hAP a ha).1)
    have hsum' : (p.parts.filter (minPartSubOne p + 1 < ·)).sum =
        n - k * (minPartSubOne p + 1) := by rw [hm_eq, hfilt, z.2.parts_sum]
    rw [hf_eq hsum']
    cases z with
    | mk m p' =>
      dsimp only at hm_eq hfilt ⊢
      generalize minPartSubOne p = j at hm_eq hsum' ⊢
      subst hm_eq
      exact congrArg (Sigma.mk j) (Nat.Partition.ext hfilt)

/-- Finite-sum decomposition of `sptOverpartitionCount k n` by smallest part `s = m + 1`. -/
theorem sptOverpartitionCount_eq_sum (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    (sptOverpartitionCount k n : ℤ) =
      ∑ m ∈ Finset.range n,
        if k * (m + 1) ≤ n then
          overpartitionAPSigned (m + 2) (m + 2) 1 1 (n - k * (m + 1))
        else 0 := by
  simpa only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sptOverpartitionsAP_one,
    ← sptOverpartitionCount_def] using sum_sptOverpartitionsAP_eq 1 k hk 1 n

/-- Finite-sum decomposition of `sptDiffCount k n` by smallest part `s = m + 1`. -/
theorem sptDiffCount_eq_sum (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    sptDiffCount k n =
      ∑ m ∈ Finset.range n,
        if k * (m + 1) ≤ n then
          overpartitionAPSigned (m + 2) (m + 2) 1 (-1) (n - k * (m + 1))
        else 0 := by
  rw [sptDiffCount_def, sptEvenCount_def, sptOddCount_def, sptEvenSet_def, sptOddSet_def,
    ← sptOverpartitionsAP_one, ← sum_neg_one_pow_gt_eq_diff,
    sum_sptOverpartitionsAP_eq 1 k hk (-1) n]

/-- Finite-sum decomposition of `sptOddOverpartitionCount k n` by smallest part `s = m + 1`. -/
theorem sptOddOverpartitionCount_eq_sum (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    (sptOddOverpartitionCount k n : ℤ) =
      ∑ m ∈ Finset.range n,
        if k * (m + 1) ≤ n then
          overpartitionAPSigned (m + 2) (m + 2) 2 1 (n - k * (m + 1))
        else 0 := by
  simpa only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sptOverpartitionsAP_two,
    ← sptOddOverpartitionCount_def] using sum_sptOverpartitionsAP_eq 2 k hk 1 n

/-- Finite-sum decomposition of `sptOddDiffCount k n` by smallest part `s = m + 1`. -/
theorem sptOddDiffCount_eq_sum (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    sptOddDiffCount k n =
      ∑ m ∈ Finset.range n,
        if k * (m + 1) ≤ n then
          overpartitionAPSigned (m + 2) (m + 2) 2 (-1) (n - k * (m + 1))
        else 0 := by
  rw [sptOddDiffCount_def, sptOddEvenCount_def, sptOddOddCount_def, sptOddEvenSet_def,
    sptOddOddSet_def, ← sptOverpartitionsAP_two, ← sum_neg_one_pow_gt_eq_diff,
    sum_sptOverpartitionsAP_eq 2 k hk (-1) n]

/-! ### Part 4: Unified Double-Sum Swap and Analytic Generating Functions -/

section AnalyticGenFuns

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private theorem hasSum_shifted_diag {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k)
    {c : ℕ → ℕ → ℤ} {L : ℕ → 𝕜} {g : ℕ → ℝ}
    (hg : Summable g)
    (hbound : ∀ m r, ‖(c m r : 𝕜) * q ^ r‖ ≤ g r)
    (hL : ∀ m, HasSum (fun r ↦ (c m r : 𝕜) * q ^ r) (L m)) :
    HasSum
      (fun n : ℕ ↦
        ((∑ m ∈ Finset.range n,
          if k * (m + 1) ≤ n then c m (n - k * (m + 1)) else 0 : ℤ) : 𝕜) * q ^ n)
      (∑' m : ℕ, q ^ (k * (m + 1)) * L m) := by
  let F : ℕ × ℕ → 𝕜 := fun p ↦ q ^ (k * (p.1 + 1)) * ((c p.1 p.2 : 𝕜) * q ^ p.2)
  have hqk : ‖q ^ k‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hgeom : Summable fun m : ℕ ↦ ‖q ^ k‖ ^ (m + 1) :=
    ((summable_geometric_of_lt_one (norm_nonneg _) hqk).mul_left ‖q ^ k‖).congr fun m ↦
      (pow_succ' _ _).symm
  have hg_nonneg : 0 ≤ g := fun r ↦ le_trans (norm_nonneg _) (hbound 0 r)
  have hprod_bound : Summable fun p : ℕ × ℕ ↦ ‖q ^ k‖ ^ (p.1 + 1) * g p.2 :=
    Summable.mul_of_nonneg hgeom hg (fun _ ↦ pow_nonneg (norm_nonneg _) _) hg_nonneg
  have hF_norm : Summable fun p : ℕ × ℕ ↦ ‖F p‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hprod_bound
    change ‖q ^ (k * (p.1 + 1)) * ((c p.1 p.2 : 𝕜) * q ^ p.2)‖ ≤ _
    rw [norm_mul, pow_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hbound p.1 p.2) (pow_nonneg (norm_nonneg _) _)
  have hF : Summable F := hF_norm.of_norm
  have hF_tsum : ∑' p : ℕ × ℕ, F p = ∑' m : ℕ, q ^ (k * (m + 1)) * L m := by
    rw [hF.tsum_prod]
    refine tsum_congr fun m ↦ ?_
    change ∑' r : ℕ, q ^ (k * (m + 1)) * ((c m r : 𝕜) * q ^ r) = q ^ (k * (m + 1)) * L m
    exact ((hL m).mul_left (q ^ (k * (m + 1)))).tsum_eq
  have hF_has : HasSum F (∑' m : ℕ, q ^ (k * (m + 1)) * L m) := hF_tsum ▸ hF.hasSum
  let φ : ℕ × ℕ → ℕ := fun p ↦ k * (p.1 + 1) + p.2
  refine (hF_has.tsum_fiberwise φ).congr_fun fun n ↦ ?_
  let idx : Finset ℕ := (Finset.range n).filter (fun m ↦ k * (m + 1) ≤ n)
  let e : ↥idx ≃ ↥(φ ⁻¹' {n}) :=
    { toFun := fun m ↦ ⟨(m.1, n - k * (m.1 + 1)), Nat.add_sub_of_le (Finset.mem_filter.mp m.2).2⟩
      invFun := fun p ↦ ⟨p.1.1, by
        have hp : k * (p.1.1 + 1) + p.1.2 = n := p.2
        have h1 : p.1.1 + 1 ≤ k * (p.1.1 + 1) := Nat.le_mul_of_pos_left _ hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun p ↦ by
        have hp : k * (p.1.1 + 1) + p.1.2 = n := p.2
        exact Subtype.ext (Prod.ext rfl (by dsimp only; omega)) }
  rw [← e.tsum_eq, tsum_fintype]
  have he_val : ∀ b : ↥idx, (e b : ℕ × ℕ) = (b.1, n - k * (b.1 + 1)) := fun _ ↦ rfl
  simp_rw [he_val]
  rw [Finset.sum_coe_sort idx (fun m ↦ F (m, n - k * (m + 1))), Finset.sum_filter]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs with hle
  · simp only [F]
    have hpow : q ^ n = q ^ (k * (m + 1)) * q ^ (n - k * (m + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hpow]; ring
  · simp

omit [CompleteSpace 𝕜] in
private theorem tsum_succ_eq_of_hasSum_zero {f : ℕ → 𝕜} {L : 𝕜}
    (hf : HasSum f L) (h0 : f 0 = 0) : ∑' n : ℕ, f (n + 1) = L := by
  have h := hf.summable.tsum_eq_zero_add
  rw [hf.tsum_eq, h0, zero_add] at h
  exact h.symm

private theorem hasSum_overpartitionSpt_diag {q : 𝕜} (hq : ‖q‖ < 1) {k d : ℕ}
    (hk : 1 ≤ k) (hd : 1 ≤ d) {ε : ℤ} (hε : ‖(ε : 𝕜)‖ ≤ 1) {f : ℕ → ℤ}
    (hf : ∀ n, f n = ∑ m ∈ Finset.range n,
      if k * (m + 1) ≤ n then
        overpartitionAPSigned (m + 2) (m + 2) d ε (n - k * (m + 1))
      else 0) :
    HasSum (fun n : ℕ ↦ (f n : 𝕜) * q ^ n)
      (∑' m : ℕ, q ^ (k * (m + 1)) *
        (TauCeti.qPochhammerInf (-(ε : 𝕜) * q ^ (m + 2)) (q ^ d) /
          TauCeti.qPochhammerInf ((ε : 𝕜) * q ^ (m + 2)) (q ^ d))) := by
  have hr : ‖‖q‖‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)]
  have hg : Summable fun r : ℕ ↦ (Nat.Partition.overpartitionCount r : ℝ) * ‖q‖ ^ r :=
    (hasSum_overpartitionCount (𝕜 := ℝ) hr).summable
  have hdiag := hasSum_shifted_diag hq hk hg
    (c := fun m r ↦ overpartitionAPSigned (m + 2) (m + 2) d ε r)
    (L := fun m ↦
      TauCeti.qPochhammerInf (-(ε : 𝕜) * q ^ (m + 2)) (q ^ d) /
        TauCeti.qPochhammerInf ((ε : 𝕜) * q ^ (m + 2)) (q ^ d))
    (fun m r ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right
        (norm_overpartitionAPSigned_le (m + 2) (m + 2) d hε r)
        (pow_nonneg (norm_nonneg q) r))
    (fun m ↦ hasSum_overpartitionAPSigned (by omega) (by omega) hd hε hq)
  exact hdiag.congr_fun fun n ↦ by rw [hf n]

/-- Analytic generating function (`HasSum` form) for `sptDistinctCount k n`. -/
theorem hasSum_sptDistinctCount {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ (sptDistinctCount k n : 𝕜) * q ^ n)
      (∑' m : ℕ, q ^ (k * (m + 1)) * TauCeti.qPochhammerInf (-(q ^ (m + 2))) q) := by
  have hr : ‖‖q‖‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)]
  have hg : Summable fun r : ℕ ↦ (distinctAPSigned 1 1 1 r : ℝ) * ‖q‖ ^ r :=
    (hasSum_distinctAPSigned (𝕜 := ℝ) le_rfl le_rfl (ε := 1) (by simp) hr).summable
  have hdiag := hasSum_shifted_diag hq hk hg
    (c := fun m r ↦ distinctAPSigned (m + 2) 1 1 r)
    (L := fun m ↦ TauCeti.qPochhammerInf (-(q ^ (m + 2))) q)
    (fun m r ↦ by
      rw [norm_mul, norm_pow]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) r)
      have hsub : distinctAP (m + 2) 1 r ⊆ distinctAP 1 1 r := fun p hp ↦ by
        rw [mem_distinctAP] at hp ⊢
        exact ⟨hp.1, fun a ha ↦ ⟨by have := (hp.2 a ha).1; omega, Nat.mod_one _⟩⟩
      have hcard : ‖(distinctAPSigned (m + 2) 1 1 r : 𝕜)‖ ≤ ((distinctAP 1 1 r).card : ℝ) := by
        rw [distinctAPSigned_def]
        simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Int.cast_natCast]
        calc ‖((distinctAP (m + 2) 1 r).card : 𝕜)‖
            ≤ ((distinctAP (m + 2) 1 r).card : ℝ) := by
              simpa only [nsmul_one, norm_one, mul_one] using
                (norm_nsmul_le :
                  ‖(distinctAP (m + 2) 1 r).card • (1 : 𝕜)‖ ≤
                    ((distinctAP (m + 2) 1 r).card : ℝ) * ‖(1 : 𝕜)‖)
          _ ≤ ((distinctAP 1 1 r).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      simpa only [distinctAPSigned_def, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
        Int.cast_natCast] using hcard)
    (fun m ↦ by
      simpa only [Int.cast_one, neg_mul, one_mul, pow_one] using
        hasSum_distinctAPSigned (𝕜 := 𝕜) (a₀ := m + 2) (d := 1) (by omega) le_rfl
          (ε := 1) (by simp) hq)
  refine hdiag.congr_fun fun n ↦ ?_
  have h := congrArg (Int.cast (R := 𝕜)) (sptDistinctCount_eq_sum k hk n)
  simp only [Int.cast_natCast] at h
  rw [h]

/-- Analytic generating function (`1`-indexed `tsum` form) for `sptDistinctCount k n`. -/
theorem tsum_sptDistinctCount_succ {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∑' n : ℕ, (sptDistinctCount k (n + 1) : 𝕜) * q ^ (n + 1) =
      ∑' m : ℕ, q ^ (k * (m + 1)) * TauCeti.qPochhammerInf (-(q ^ (m + 2))) q :=
  tsum_succ_eq_of_hasSum_zero (hasSum_sptDistinctCount hq hk) (by simp)

/-- Analytic generating function (`HasSum` form) for `sptOverpartitionCount k n`. -/
theorem hasSum_sptOverpartitionCount {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ (sptOverpartitionCount k n : 𝕜) * q ^ n)
      (∑' m : ℕ, q ^ (k * (m + 1)) *
        (TauCeti.qPochhammerInf (-(q ^ (m + 2))) q /
          TauCeti.qPochhammerInf (q ^ (m + 2)) q)) := by
  simpa only [Int.cast_natCast, Int.cast_one, neg_mul, one_mul, pow_one] using
    hasSum_overpartitionSpt_diag hq hk le_rfl (ε := 1) (by simp)
      (f := fun n ↦ (sptOverpartitionCount k n : ℤ)) (sptOverpartitionCount_eq_sum k hk)

/-- Analytic generating function (`1`-indexed `tsum` form) for `sptOverpartitionCount k n`. -/
theorem tsum_sptOverpartitionCount_succ {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∑' n : ℕ, (sptOverpartitionCount k (n + 1) : 𝕜) * q ^ (n + 1) =
      ∑' m : ℕ, q ^ (k * (m + 1)) *
        (TauCeti.qPochhammerInf (-(q ^ (m + 2))) q /
          TauCeti.qPochhammerInf (q ^ (m + 2)) q) :=
  tsum_succ_eq_of_hasSum_zero (hasSum_sptOverpartitionCount hq hk) (by simp)

/-- Analytic generating function (`HasSum` form) for `sptDiffCount k n`. -/
theorem hasSum_sptDiffCount {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ (sptDiffCount k n : 𝕜) * q ^ n)
      (∑' m : ℕ, q ^ (k * (m + 1)) *
        (TauCeti.qPochhammerInf (q ^ (m + 2)) q /
          TauCeti.qPochhammerInf (-(q ^ (m + 2))) q)) := by
  simpa only [Int.cast_neg, Int.cast_one, neg_neg, one_mul, neg_mul, pow_one] using
    hasSum_overpartitionSpt_diag hq hk le_rfl (ε := -1) (by simp)
      (f := sptDiffCount k) (sptDiffCount_eq_sum k hk)

/-- Analytic generating function (`1`-indexed `tsum` form) for `sptDiffCount k n`. -/
theorem tsum_sptDiffCount_succ {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∑' n : ℕ, (sptDiffCount k (n + 1) : 𝕜) * q ^ (n + 1) =
      ∑' m : ℕ, q ^ (k * (m + 1)) *
        (TauCeti.qPochhammerInf (q ^ (m + 2)) q /
          TauCeti.qPochhammerInf (-(q ^ (m + 2))) q) :=
  tsum_succ_eq_of_hasSum_zero (hasSum_sptDiffCount hq hk) (by simp)

/-- Analytic generating function (`HasSum` form) for `sptOddOverpartitionCount k n`. -/
theorem hasSum_sptOddOverpartitionCount {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ (sptOddOverpartitionCount k n : 𝕜) * q ^ n)
      (∑' m : ℕ, q ^ (k * (m + 1)) *
        (TauCeti.qPochhammerInf (-(q ^ (m + 2))) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (m + 2)) (q ^ 2))) := by
  simpa only [Int.cast_natCast, Int.cast_one, neg_mul, one_mul] using
    hasSum_overpartitionSpt_diag hq hk (d := 2) (by omega) (ε := 1) (by simp)
      (f := fun n ↦ (sptOddOverpartitionCount k n : ℤ)) (sptOddOverpartitionCount_eq_sum k hk)

/-- Analytic generating function (`1`-indexed `tsum` form) for `sptOddOverpartitionCount k n`. -/
theorem tsum_sptOddOverpartitionCount_succ {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∑' n : ℕ, (sptOddOverpartitionCount k (n + 1) : 𝕜) * q ^ (n + 1) =
      ∑' m : ℕ, q ^ (k * (m + 1)) *
        (TauCeti.qPochhammerInf (-(q ^ (m + 2))) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (m + 2)) (q ^ 2)) :=
  tsum_succ_eq_of_hasSum_zero (hasSum_sptOddOverpartitionCount hq hk) (by simp)

/-- Analytic generating function (`HasSum` form) for `sptOddDiffCount k n`. -/
theorem hasSum_sptOddDiffCount {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ (sptOddDiffCount k n : 𝕜) * q ^ n)
      (∑' m : ℕ, q ^ (k * (m + 1)) *
        (TauCeti.qPochhammerInf (q ^ (m + 2)) (q ^ 2) /
          TauCeti.qPochhammerInf (-(q ^ (m + 2))) (q ^ 2))) := by
  simpa only [Int.cast_neg, Int.cast_one, neg_neg, one_mul, neg_mul] using
    hasSum_overpartitionSpt_diag hq hk (d := 2) (by omega) (ε := -1) (by simp)
      (f := sptOddDiffCount k) (sptOddDiffCount_eq_sum k hk)

/-- Analytic generating function (`1`-indexed `tsum` form) for `sptOddDiffCount k n`. -/
theorem tsum_sptOddDiffCount_succ {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∑' n : ℕ, (sptOddDiffCount k (n + 1) : 𝕜) * q ^ (n + 1) =
      ∑' m : ℕ, q ^ (k * (m + 1)) *
        (TauCeti.qPochhammerInf (q ^ (m + 2)) (q ^ 2) /
          TauCeti.qPochhammerInf (-(q ^ (m + 2))) (q ^ 2)) :=
  tsum_succ_eq_of_hasSum_zero (hasSum_sptOddDiffCount hq hk) (by simp)

end AnalyticGenFuns

end Papers.arxiv_2601_15601
