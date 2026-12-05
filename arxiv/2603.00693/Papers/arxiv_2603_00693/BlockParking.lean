module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bjorn Andreas Ager-Hart, Melissa Beerbower,
   Pamela E. Harris, Joakim Jakovleski, Matt McClinton, "Counting ℓ-Interval Fubini Rankings
   Through their Parking Outcomes", arXiv:2603.00693 (v1), https://arxiv.org/abs/2603.00693v1.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2603_00693.OrderedPartitionDefs
public import Papers.arxiv_2603_00693.ParkingOutcome

import Mathlib.Data.Fintype.Perm

/-!
# Sequential Parking of Tied Blocks and Ordered-Partition Flattening

This module formalizes the first part of Section 2 (`arXiv:2603.00693v1`), proving that tied
competitors park sequentially (`Papers.arxiv_2603_00693.tied_park_sequential`), rank order
determines parking order (`Papers.arxiv_2603_00693.lt_rank_imp_spot_lt`), and the parking
outcome of a Fubini ranking equals the flattening of its ordered set partition
(`Papers.arxiv_2603_00693.parkingOutcome_eq_flatten`).

## Main declarations

- `Papers.arxiv_2603_00693.tied_park_sequential`,
  `Papers.arxiv_2603_00693.lt_rank_imp_spot_lt`,
  `Papers.arxiv_2603_00693.not_lt_rank_imp_spot_lt_witness_11142`.
- `Papers.arxiv_2603_00693.flattenList`, `Papers.arxiv_2603_00693.flattenPerm`,
  `Papers.arxiv_2603_00693.parkingOutcome_eq_flatten`,
  `Papers.arxiv_2603_00693.parkingOutcome_ne_flatten_witness_121`,
  `Papers.arxiv_2603_00693.parkingOutcome_flatten_witness_515222`.

## Source correspondence

- `Final.tex` (Section 2, `arXiv:2603.00693v1`):
  - Lemma 2.4: `tied_park_sequential`.
  - Lemma 2.5 & Remark (`L495–L498`):
    `lt_rank_imp_spot_lt`, `not_lt_rank_imp_spot_lt_witness_11142`.
  - Theorem 2.1, Remark (`L555–L558`),
    and Example 2.2 (`L376–L379`): `flattenList`, `flattenPerm`, `parkingOutcome_eq_flatten`,
    `parkingOutcome_ne_flatten_witness_121`, `parkingOutcome_flatten_witness_515222`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_00693

open Combinatorics
open scoped BigOperators

/-! ### List and ordered-partition helpers -/

private lemma take_add_one_eq {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]

private lemma take_sum_card_add_le {ι : Type*} {L : List (Finset ι)} {a b : ℕ}
    (hab : a < b) (hb : b ≤ L.length) :
    ((L.take a).map Finset.card).sum + L[a].card ≤ ((L.take b).map Finset.card).sum := by
  have ha : a < L.length := lt_of_lt_of_le hab hb
  have h1 : ((L.take (a + 1)).map Finset.card).sum =
      ((L.take a).map Finset.card).sum + L[a].card := by
    rw [take_add_one_eq ha, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
  rw [← h1]
  have hsub : L.take (a + 1) <+: L.take b :=
    List.prefix_take_iff.mpr ⟨List.take_prefix _ _, by simp [List.length_take]; omega⟩
  obtain ⟨t, ht⟩ := hsub
  conv_rhs => rw [← ht, List.map_append, List.sum_append]
  omega

private lemma take_sum_card_add_le_total {ι : Type*} {L : List (Finset ι)} {i : ℕ}
    (hi : i < L.length) :
    ((L.take i).map Finset.card).sum + L[i].card ≤ (L.map Finset.card).sum := by
  simpa using take_sum_card_add_le (L := L) hi le_rfl

private lemma card_filter_lt_lt {ι : Type*} [Preorder ι] [DecidableRel (· < · : ι → ι → Prop)]
    {B : Finset ι} {c : ι} (hc : c ∈ B) :
    (B.filter (· < c)).card < B.card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.filter_subset _ _, fun h ↦ ?_⟩)
  have hc' : c ∈ B.filter (· < c) := by rw [h]; exact hc
  exact lt_irrefl c (Finset.mem_filter.mp hc').2

/-- The block cardinalities of an ordered partition of `Finset.univ` sum to `Fintype.card ι`. -/
theorem sum_map_card_of_isOrderedPartition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : List (Finset ι)} (hL : BooleanChain.IsOrderedPartition Finset.univ L) :
    (L.map Finset.card).sum = Fintype.card ι := by
  have hcard := foldr_union_card_eq_sum L hL.2.1
  rw [hL.2.2, Finset.card_univ] at hcard
  exact hcard.symm

/-- Sorting the `Finset` corresponding to a sorted duplicate-free list recovers that list. -/
theorem finset_sort_eq_of_pairwise {ι : Type*} [LinearOrder ι] [DecidableEq ι]
    {s : Finset ι} {l : List ι} (hl : l.Nodup) (hpw : l.Pairwise (· ≤ ·)) (hs : l.toFinset = s) :
    s.sort (· ≤ ·) = l := by
  subst hs
  exact (List.toFinset_sort (· ≤ ·) hl).mpr hpw

/-- Any competitor in the `i`-th block of `orderedPartitionOfFubini α` has rank
`(distinctRanksList α)[i]`. -/
theorem mem_block_eq_rank_of_fubini {n : ℕ} {α : Fin n → Fin n}
    {i : Fin (orderedPartitionOfFubini α).length} {c : Fin n}
    (hc : c ∈ (orderedPartitionOfFubini α)[i.1]) :
    α c = (distinctRanksList α)[i.1]'(length_orderedPartitionOfFubini α ▸ i.isLt) := by
  rw [getElem_orderedPartitionOfFubini] at hc
  exact (Finset.mem_filter.mp hc).2

/-! ### Sequential parking of tied competitors and rank monotonicity (Lemmas 2.4 and 2.5) -/

private lemma card_filter_lt_eq_prefix {n : ℕ} {α : Fin n → Fin n} (hα : IsFubiniRanking α)
    (i : Fin (distinctRanksList α).length) :
    (Finset.univ.filter fun c : Fin n ↦ α c < (distinctRanksList α)[i.1]).card =
      (((orderedPartitionOfFubini α).take i.1).map Finset.card).sum := by
  set r : Fin n := (distinctRanksList α)[i.1]
  have hr_mem : r ∈ distinctRanksList α := List.getElem_mem i.2
  have hr_pos : 0 < prefCount α r := mem_distinctRanksList.mp hr_mem
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by simpa [prefCount_def] using hr_pos)
  have hc₀_eq : α c₀ = r := (Finset.mem_filter.mp hc₀).2
  have hcard : (r : ℕ) = (Finset.univ.filter fun c : Fin n ↦ α c < r).card := by
    simpa [hc₀_eq] using (isFubiniRanking_iff_eq_card_lt α).mp hα c₀
  rw [← hcard]
  exact ranks_eq_sum_card_blocks hα i

/-- **Tied players park in sequential order (Lemma 2.4)**: if `α : Fin n → Fin n` is a Fubini
ranking with ordered partition `L := orderedPartitionOfFubini α`, then the competitors in block
`L[i]` park in lexicographic order in consecutive spots starting at `∑ j < i, |L[j]|`.
Equivalently, any `c ∈ L[i]` parks at spot
`((L.take i).map Finset.card).sum + (L[i].filter (· < c)).card`, and the car at spot
`((L.take i).map Finset.card).sum + k` (for `k < L[i].card`) is `L[i].orderEmbOfFin rfl k`. -/
theorem tied_park_sequential {n : ℕ} {α : Fin n → Fin n} (hα : IsFubiniRanking α) :
    let L := orderedPartitionOfFubini α
    let hpf := isParkingFunction_of_isFubiniRanking hα
    (∀ (i : Fin L.length) {c : Fin n}, c ∈ L[i.1] →
      (parkingSpot α hpf c : ℕ) =
        ((L.take i.1).map Finset.card).sum + (L[i.1].filter (· < c)).card) ∧
    (∀ (i : Fin L.length) (k : Fin L[i.1].card),
      ∃ hlt : ((L.take i.1).map Finset.card).sum + k.1 < n,
        parkingOutcome α hpf ⟨((L.take i.1).map Finset.card).sum + k.1, hlt⟩ =
          L[i.1].orderEmbOfFin rfl k) := by
  intro L hpf
  have hL : BooleanChain.IsOrderedPartition (Finset.univ : Finset (Fin n)) L :=
    orderedPartitionOfFubini_isOrderedPartition α
  have hlen : L.length = (distinctRanksList α).length := length_orderedPartitionOfFubini α
  let idxOf : Fin n → Fin L.length := fun c ↦
    (existsUnique_idx_mem_of_isOrderedPartition hL (Finset.mem_univ c)).choose
  have hmem_idx : ∀ c : Fin n, c ∈ L[(idxOf c).1] := fun c ↦
    (existsUnique_idx_mem_of_isOrderedPartition hL (Finset.mem_univ c)).choose_spec.1
  have hidx_eq : ∀ {c : Fin n} {i : Fin L.length}, c ∈ L[i.1] → idxOf c = i := fun hci ↦
    ((existsUnique_idx_mem_of_isOrderedPartition hL (Finset.mem_univ _)).choose_spec.2
      _ hci).symm
  have hcongr_val : ∀ {c : Fin n} {a b : Fin L.length}, a = b →
      ((L.take a.1).map Finset.card).sum + (L[a.1].filter (· < c)).card =
        ((L.take b.1).map Finset.card).sum + (L[b.1].filter (· < c)).card := by
    rintro c a _ rfl; rfl
  have hrank_idx : ∀ c : Fin n,
      (α c : ℕ) = ((L.take (idxOf c).1).map Finset.card).sum := by
    intro c
    have hce := mem_block_eq_rank_of_fubini (hmem_idx c)
    rw [hce]
    exact ranks_eq_sum_card_blocks hα ⟨(idxOf c).1, hlen ▸ (idxOf c).isLt⟩
  have hcard_lt : ∀ c : Fin n,
      ((L.take (idxOf c).1).map Finset.card).sum + (L[(idxOf c).1].filter (· < c)).card < n := by
    intro c
    let i := idxOf c
    have htake_sum : ((L.take i.1).map Finset.card).sum =
        (Finset.univ.filter fun d : Fin n ↦ α d < α c).card := by
      have hce := mem_block_eq_rank_of_fubini (hmem_idx c)
      rw [hce]
      exact (card_filter_lt_eq_prefix hα ⟨i.1, hlen ▸ i.isLt⟩).symm
    have hblock_sub :
        (L[i.1].filter (· < c)) ⊆ Finset.univ.filter fun d : Fin n ↦ α d = α c := by
      intro d hd
      have hmem := (Finset.mem_filter.mp hd).1
      have hde := mem_block_eq_rank_of_fubini hmem
      have hce := mem_block_eq_rank_of_fubini (hmem_idx c)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ d, hde.trans hce.symm⟩
    have hc_not : c ∉ L[i.1].filter (· < c) := fun hmem ↦
      lt_irrefl c (Finset.mem_filter.mp hmem).2
    have hc_eq : c ∈ Finset.univ.filter fun d : Fin n ↦ α d = α c :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ c, rfl⟩
    have hssub : (L[i.1].filter (· < c)) ⊂ Finset.univ.filter fun d : Fin n ↦ α d = α c :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hblock_sub, fun heq ↦ hc_not (heq ▸ hc_eq)⟩
    have hdisj : Disjoint (Finset.univ.filter fun d : Fin n ↦ α d < α c)
        (Finset.univ.filter fun d : Fin n ↦ α d = α c) := by
      rw [Finset.disjoint_left]
      intro d h1 h2
      exact ne_of_lt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hle_tot : (Finset.univ.filter fun d : Fin n ↦ α d < α c).card +
        (Finset.univ.filter fun d : Fin n ↦ α d = α c).card ≤ n := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ (α := Fin n) _).trans_eq (Fintype.card_fin n)
    have hlt_blk := Finset.card_lt_card hssub
    change ((L.take i.1).map Finset.card).sum + (L[i.1].filter (· < c)).card < n
    omega
  let f : Fin n → Fin n := fun c ↦
    ⟨((L.take (idxOf c).1).map Finset.card).sum + (L[(idxOf c).1].filter (· < c)).card,
      hcard_lt c⟩
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ heq
    have hval := congrArg Fin.val heq
    dsimp only [f] at hval
    have hidx_eq12 : idxOf c₁ = idxOf c₂ := by
      have aux : ∀ a b : Fin n,
          ((L.take (idxOf a).1).map Finset.card).sum + (L[(idxOf a).1].filter (· < a)).card =
            ((L.take (idxOf b).1).map Finset.card).sum +
              (L[(idxOf b).1].filter (· < b)).card →
          (idxOf a).1 < (idxOf b).1 → False := by
        intro a b hab hlt
        have hsum_le := take_sum_card_add_le (L := L) hlt (idxOf b).isLt.le
        have hlt_card := card_filter_lt_lt (hmem_idx a)
        omega
      rcases lt_trichotomy (idxOf c₁).1 (idxOf c₂).1 with hlt | heq' | hgt
      · exact (aux c₁ c₂ hval hlt).elim
      · exact Fin.ext heq'
      · exact (aux c₂ c₁ hval.symm hgt).elim
    have hcon := hcongr_val (c := c₁) hidx_eq12
    have hflt : (L[(idxOf c₂).1].filter (· < c₁)).card =
        (L[(idxOf c₂).1].filter (· < c₂)).card := by omega
    by_contra hc_ne
    have aux_lt : ∀ (i : Fin L.length) (a b : Fin n), a ∈ L[i.1] →
        (L[i.1].filter (· < a)).card = (L[i.1].filter (· < b)).card → a < b → False := by
      intro i a b ha_mem hab_flt hlt
      have hssub : (L[i.1].filter (· < a)) ⊂ (L[i.1].filter (· < b)) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun d hd ↦ ?_, fun h ↦ ?_⟩
        · have hd' := Finset.mem_filter.mp hd
          exact Finset.mem_filter.mpr ⟨hd'.1, hd'.2.trans hlt⟩
        · have ha_lt : a ∈ L[i.1].filter (· < b) := Finset.mem_filter.mpr ⟨ha_mem, hlt⟩
          have ha_lt' : a ∈ L[i.1].filter (· < a) := by rw [h]; exact ha_lt
          exact lt_irrefl a (Finset.mem_filter.mp ha_lt').2
      exact (Finset.card_lt_card hssub).ne hab_flt
    have aux_mem : ∀ (i₁ i₂ : Fin L.length), i₁ = i₂ → c₁ ∈ L[i₁.1] → c₁ ∈ L[i₂.1] := by
      rintro i₁ _ rfl h; exact h
    have hc1_mem : c₁ ∈ L[(idxOf c₂).1] := aux_mem (idxOf c₁) (idxOf c₂) hidx_eq12 (hmem_idx c₁)
    rcases lt_trichotomy c₁ c₂ with hlt | heq' | hgt
    · exact aux_lt (idxOf c₂) c₁ c₂ hc1_mem hflt hlt
    · exact hc_ne heq'
    · exact aux_lt (idxOf c₂) c₂ c₁ (hmem_idx c₂) hflt.symm hgt
  let fPerm : Equiv.Perm (Fin n) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  have hspot_eq : ∀ c : Fin n, parkingSpot α hpf c = f c := by
    refine parkingSpot_eq_of_spec α hpf fPerm ?_ ?_
    · intro c
      change α c ≤ f c
      rw [Fin.le_def, hrank_idx c]
      dsimp only [f]
      omega
    · intro c c' hxc hlt
      have hidx_le : (idxOf c).1 ≤ (idxOf c').1 := by
        by_contra hnot
        have hc'_lt_c : (idxOf c').1 < (idxOf c).1 := lt_of_not_ge hnot
        have hsum_le := take_sum_card_add_le (L := L) hc'_lt_c (idxOf c).isLt.le
        have hlt_blk := card_filter_lt_lt (hmem_idx c')
        have hfc'_lt : (fPerm c' : ℕ) < (α c : ℕ) := by
          change (f c' : ℕ) < (α c : ℕ)
          rw [hrank_idx c]
          dsimp only [f]
          omega
        exact not_le_of_gt hfc'_lt (Fin.le_def.mp hxc)
      rcases eq_or_lt_of_le hidx_le with heq_idx | hlt_idx
      · have hidx_eq' : idxOf c = idxOf c' := Fin.ext heq_idx
        change (f c' : ℕ) < (f c : ℕ) at hlt
        dsimp only [f] at hlt
        have hcon := hcongr_val (c := c) hidx_eq'
        have hcard_lt_cc : (L[(idxOf c').1].filter (· < c')).card <
            (L[(idxOf c').1].filter (· < c)).card := by omega
        by_contra hc_ge
        have hsub : (L[(idxOf c').1].filter (· < c)) ⊆
            (L[(idxOf c').1].filter (· < c')) := fun d hd ↦
          Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hd).1, lt_of_lt_of_le (Finset.mem_filter.mp hd).2
              (le_of_not_gt hc_ge)⟩
        exact not_le_of_gt hcard_lt_cc (Finset.card_le_card hsub)
      · exfalso
        have hsum_le := take_sum_card_add_le (L := L) hlt_idx (idxOf c').isLt.le
        have hlt_blk := card_filter_lt_lt (hmem_idx c)
        have hfc_lt : (fPerm c : ℕ) < (fPerm c' : ℕ) := by
          change (f c : ℕ) < (f c' : ℕ)
          dsimp only [f]
          omega
        exact not_lt_of_gt (Fin.lt_def.mp hlt) hfc_lt
  refine ⟨?_, ?_⟩
  · intro i c hci
    rw [hspot_eq c]
    exact hcongr_val (hidx_eq hci)
  · intro i k
    let c : Fin n := L[i.1].orderEmbOfFin rfl k
    have hci : c ∈ L[i.1] := Finset.orderEmbOfFin_mem L[i.1] rfl k
    have hrank_filter : (L[i.1].filter (· < c)).card = k.1 := by
      rw [← Finset.card_range k.1]
      symm
      refine Finset.card_bij
        (fun m hm ↦ L[i.1].orderEmbOfFin rfl ⟨m, (Finset.mem_range.mp hm).trans k.isLt⟩)
        (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem _ _ _,
          (L[i.1].orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (Finset.mem_range.mp hm))⟩)
        (fun _ _ _ _ heq ↦ Fin.val_eq_of_eq ((L[i.1].orderEmbOfFin rfl).injective heq))
        (fun x hx ↦ ?_)
      have hx_mem : x ∈ L[i.1] := (Finset.mem_filter.mp hx).1
      have hx_lt : x < c := (Finset.mem_filter.mp hx).2
      obtain ⟨m, hm_eq⟩ := (L[i.1].orderIsoOfFin rfl).surjective ⟨x, hx_mem⟩
      have hm_val : L[i.1].orderEmbOfFin rfl m = x := by
        simpa [Finset.coe_orderIsoOfFin_apply] using congrArg Subtype.val hm_eq
      have hm_lt : m < k := by
        by_contra hnot
        have hle := (L[i.1].orderEmbOfFin rfl).monotone (le_of_not_gt hnot)
        change c ≤ L[i.1].orderEmbOfFin rfl m at hle
        rw [hm_val] at hle
        exact not_lt_of_ge hle hx_lt
      exact ⟨m.1, Finset.mem_range.mpr hm_lt, hm_val⟩
    have hspot_c : (parkingSpot α hpf c : ℕ) = ((L.take i.1).map Finset.card).sum + k.1 := by
      rw [hspot_eq c]
      dsimp only [f]
      rw [hcongr_val (hidx_eq hci), hrank_filter]
    have hlt : ((L.take i.1).map Finset.card).sum + k.1 < n := by
      rw [← hspot_c]
      exact (parkingSpot α hpf c).isLt
    refine ⟨hlt, ?_⟩
    have hspot_fin : parkingSpot α hpf c = ⟨((L.take i.1).map Finset.card).sum + k.1, hlt⟩ :=
      Fin.ext hspot_c
    rw [← hspot_fin, parkingOutcome_parkingSpot]

/-- **Rank monotonicity of parking spots (Lemma 2.5)**: for any Fubini ranking `α : Fin n → Fin n`
with outcome `π := parkingOutcome α hpf`, `α i < α j` implies `π⁻¹ i < π⁻¹ j`. -/
theorem lt_rank_imp_spot_lt {n : ℕ} {α : Fin n → Fin n} (hα : IsFubiniRanking α)
    {i j : Fin n} (hij : α i < α j) :
    let hpf := isParkingFunction_of_isFubiniRanking hα
    (parkingOutcome α hpf)⁻¹ i < (parkingOutcome α hpf)⁻¹ j := by
  intro hpf
  simp only [parkingOutcome_symm_apply]
  let L := orderedPartitionOfFubini α
  have hL : BooleanChain.IsOrderedPartition (Finset.univ : Finset (Fin n)) L :=
    orderedPartitionOfFubini_isOrderedPartition α
  have hlen : L.length = (distinctRanksList α).length := length_orderedPartitionOfFubini α
  obtain ⟨ki, hki, _⟩ := existsUnique_idx_mem_of_isOrderedPartition hL (Finset.mem_univ i)
  obtain ⟨kj, hkj, _⟩ := existsUnique_idx_mem_of_isOrderedPartition hL (Finset.mem_univ j)
  have hseq := (tied_park_sequential hα).1
  have hi_spot := hseq ki hki
  have hj_spot := hseq kj hkj
  have hi_rank := mem_block_eq_rank_of_fubini hki
  have hj_rank := mem_block_eq_rank_of_fubini hkj
  have hki_lt_kj : ki.1 < kj.1 := by
    by_contra hnot
    rcases eq_or_lt_of_le (le_of_not_gt hnot) with heq | hgt
    · have hkj_eq : kj = ki := Fin.ext heq
      subst hkj_eq
      exact ne_of_lt hij (hi_rank.trans hj_rank.symm)
    · have hpw := pairwise_lt_distinctRanksList α
      have hlt_r := (List.pairwise_iff_getElem.mp hpw) kj.1 ki.1 (hlen ▸ kj.isLt)
        (hlen ▸ ki.isLt) hgt
      rw [← hi_rank, ← hj_rank] at hlt_r
      exact absurd hlt_r (not_lt_of_gt hij)
  have htake_sub := take_sum_card_add_le (L := L) hki_lt_kj kj.isLt.le
  have hlt_blk := card_filter_lt_lt hki
  dsimp only [L] at hi_spot hj_spot htake_sub hlt_blk
  rw [Fin.lt_def, hi_spot, hj_spot]
  omega

/-- Remark following Lemma 2.5 (`arXiv:2603.00693v1`, L495–L498): `lt_rank_imp_spot_lt` fails for
general parking functions, witnessed by `α = (1, 1, 1, 4, 2)` (0-indexed `![0, 0, 0, 3, 1]`),
where `α 4 < α 3` yet car `4` parks in spot `4` while car `3` parks in spot `3`. -/
theorem not_lt_rank_imp_spot_lt_witness_11142 :
    let α : Fin 5 → Fin 5 := ![0, 0, 0, 3, 1]
    ∃ hpf : IsParkingFunction α, ¬ IsFubiniRanking α ∧
      α 4 < α 3 ∧ ¬ ((parkingOutcome α hpf)⁻¹ 4 < (parkingOutcome α hpf)⁻¹ 3) := by
  intro α
  have hpf : IsParkingFunction α := by decide
  refine ⟨hpf, by decide, by decide, ?_⟩
  let f : Equiv.Perm (Fin 5) := Equiv.refl _
  have hout : parkingOutcome α hpf = f⁻¹ :=
    parkingOutcome_eq_of_spec α hpf f (by decide) (by decide)
  rw [hout]
  decide

/-! ### Flattening of ordered set partitions and Theorem 2.1 -/

/-- Flattens a list of finite sets `L : List (Finset ι)` (ordered lexicographically within each
block) into a single list `List ι`. -/
def flattenList {ι : Type*} [LinearOrder ι] (L : List (Finset ι)) : List ι :=
  (L.map fun B ↦ B.sort (· ≤ ·)).flatten

/-- Definitional unfolding of `flattenList`. -/
theorem flattenList_def {ι : Type*} [LinearOrder ι] (L : List (Finset ι)) :
    flattenList L = (L.map fun B ↦ B.sort (· ≤ ·)).flatten :=
  rfl

private lemma flattenList_nodup {ι : Type*} [LinearOrder ι] {S : Finset ι} {L : List (Finset ι)}
    (hL : BooleanChain.IsOrderedPartition S L) : (flattenList L).Nodup := by
  rw [flattenList_def, List.nodup_flatten]
  refine ⟨?_, ?_⟩
  · intro l hl
    rcases List.mem_map.mp hl with ⟨B, _, rfl⟩
    exact B.sort_nodup _
  · rw [List.pairwise_map]
    exact hL.2.1.imp fun {B₁ B₂} hdisj a ha₁ ha₂ ↦
      Finset.disjoint_left.mp hdisj ((Finset.mem_sort _).mp ha₁) ((Finset.mem_sort _).mp ha₂)

private lemma mem_flattenList_iff {ι : Type*} [LinearOrder ι] (L : List (Finset ι)) (x : ι) :
    x ∈ flattenList L ↔ ∃ B ∈ L, x ∈ B := by
  rw [flattenList_def, List.mem_flatten]
  constructor
  · rintro ⟨l, hl, hxl⟩
    rcases List.mem_map.mp hl with ⟨B, hBL, rfl⟩
    exact ⟨B, hBL, (Finset.mem_sort _).mp hxl⟩
  · rintro ⟨B, hBL, hxB⟩
    exact ⟨B.sort (· ≤ ·), List.mem_map.mpr ⟨B, hBL, rfl⟩, (Finset.mem_sort _).mpr hxB⟩

/-- The length of `flattenList L` for an ordered partition `L` of `Finset.univ` equals
`Fintype.card ι`. -/
theorem length_flattenList {ι : Type*} [LinearOrder ι] [Fintype ι] {L : List (Finset ι)}
    (hL : BooleanChain.IsOrderedPartition Finset.univ L) :
    (flattenList L).length = Fintype.card ι := by
  have hperm : (flattenList L).Perm ((Finset.univ : Finset ι).sort (· ≤ ·)) := by
    refine (List.perm_ext_iff_of_nodup (flattenList_nodup hL) (Finset.sort_nodup _ _)).2 fun x ↦ ?_
    rw [Finset.mem_sort, mem_flattenList_iff, ← foldr_union_mem_iff, hL.2.2]
  rw [hperm.length_eq, Finset.length_sort, Finset.card_univ]

/-- Permutation `flattenPerm L hL : Equiv.Perm (Fin n)` obtained by flattening an ordered set
partition `L` of `Fin n` (with each block sorted in ascending order). -/
noncomputable def flattenPerm {n : ℕ} (L : List (Finset (Fin n)))
    (hL : BooleanChain.IsOrderedPartition Finset.univ L) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun s : Fin n ↦
      (flattenList L)[s.1]'(by rw [length_flattenList hL, Fintype.card_fin]; exact s.2))
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, rfl⟩
      intro s₁ s₂ heq
      have hinj := List.nodup_iff_injective_getElem.mp (flattenList_nodup hL)
      have hlen : (flattenList L).length = n := by rw [length_flattenList hL, Fintype.card_fin]
      have hs₁ : s₁.1 < (flattenList L).length := hlen.symm ▸ s₁.2
      have hs₂ : s₂.1 < (flattenList L).length := hlen.symm ▸ s₂.2
      have heq_f : (⟨s₁.1, hs₁⟩ : Fin (flattenList L).length) = ⟨s₂.1, hs₂⟩ := hinj heq
      exact Fin.ext (Fin.mk.inj heq_f))

/-- Evaluation of `flattenPerm`: `flattenPerm L hL s` is the `s`-th element of `flattenList L`. -/
@[simp, grind =]
theorem flattenPerm_apply {n : ℕ} (L : List (Finset (Fin n)))
    (hL : BooleanChain.IsOrderedPartition Finset.univ L) (s : Fin n) :
    flattenPerm L hL s =
      (flattenList L)[s.1]'(by rw [length_flattenList hL, Fintype.card_fin]; exact s.2) :=
  rfl

/-- Element at offset `∑_{j < i} |L[j]| + k` in `flattenList L` is `L[i].orderEmbOfFin rfl k`. -/
theorem flattenList_getElem_eq_orderEmb {ι : Type*} [LinearOrder ι] [Fintype ι]
    {L : List (Finset ι)} (hL : BooleanChain.IsOrderedPartition Finset.univ L)
    (i : Fin L.length) (k : Fin L[i.1].card) :
    (flattenList L)[((L.take i.1).map Finset.card).sum + k.1]'(by
      have hlen := length_flattenList hL
      have hsub := take_sum_card_add_le_total (L := L) i.isLt
      have htot := sum_map_card_of_isOrderedPartition hL
      omega) = L[i.1].orderEmbOfFin rfl k := by
  have hblock_sorted : ∀ (l : List (Finset ι)) (j : ℕ) (hj : j < l.length)
      (m : ℕ) (hm : m < l[j].card),
      ∃ hlt : ((l.take j).map Finset.card).sum + m < (flattenList l).length,
        (flattenList l)[((l.take j).map Finset.card).sum + m]'hlt =
          l[j].orderEmbOfFin rfl ⟨m, hm⟩ := by
    intro l
    induction l with
    | nil => intro j hj; simp at hj
    | cons B Bs ih =>
      intro j hj m hm
      rw [flattenList_def, List.map_cons, List.flatten_cons]
      have hlenB : (B.sort (· ≤ ·)).length = B.card := Finset.length_sort _
      rcases j with _ | j
      · simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, List.getElem_cons_zero]
        have hm' : m < B.card := by simpa using hm
        have hlt : m < (B.sort (· ≤ ·) ++ (Bs.map fun C ↦ C.sort (· ≤ ·)).flatten).length := by
          rw [List.length_append, hlenB]; omega
        refine ⟨hlt, ?_⟩
        rw [List.getElem_append_left (by omega)]
        exact (Finset.orderEmbOfFin_apply B rfl ⟨m, hm'⟩).symm
      · simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
        have hj' : j < Bs.length := Nat.lt_of_succ_lt_succ hj
        obtain ⟨hlt_bs, hget_bs⟩ := ih j hj' m hm
        have hlt : B.card + ((Bs.take j).map Finset.card).sum + m <
            (B.sort (· ≤ ·) ++ (Bs.map fun C ↦ C.sort (· ≤ ·)).flatten).length := by
          rw [List.length_append, hlenB]
          rw [flattenList_def] at hlt_bs
          omega
        refine ⟨hlt, ?_⟩
        have hge : (B.sort (· ≤ ·)).length ≤
            B.card + ((Bs.take j).map Finset.card).sum + m := by omega
        rw [List.getElem_append_right hge]
        simpa [flattenList_def, hlenB, Nat.add_assoc] using hget_bs
  obtain ⟨_, hget⟩ := hblock_sorted L i.1 i.isLt k.1 k.isLt
  exact hget

/-- Block-and-offset decomposition of any index `s : Fin n` in `flattenPerm L hL`. -/
theorem flatten_index_decomp {n : ℕ} {L : List (Finset (Fin n))}
    (hL : BooleanChain.IsOrderedPartition Finset.univ L) (s : Fin n) :
    ∃ (i : Fin L.length) (k : Fin L[i.1].card),
      (s : ℕ) = ((L.take i.1).map Finset.card).sum + k.1 ∧
        flattenPerm L hL s = L[i.1].orderEmbOfFin rfl k := by
  have hmem : (flattenList L)[s.1]'(by rw [length_flattenList hL, Fintype.card_fin]; exact s.2) ∈
      flattenList L := List.getElem_mem _
  obtain ⟨B, hBL, hxB⟩ := (mem_flattenList_iff L _).mp hmem
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hBL
  let x := (flattenList L)[s.1]'(by rw [length_flattenList hL, Fintype.card_fin]; exact s.2)
  obtain ⟨k, hk_eq⟩ := (L[i].orderIsoOfFin rfl).surjective ⟨x, hxB⟩
  have hk_val : L[i].orderEmbOfFin rfl k = x := by
    simpa [Finset.coe_orderIsoOfFin_apply] using congrArg Subtype.val hk_eq
  have hflat := flattenList_getElem_eq_orderEmb hL ⟨i, hi⟩ k
  rw [hk_val] at hflat
  have hinj := List.nodup_iff_injective_getElem.mp (flattenList_nodup hL)
  have hbound : ((L.take i).map Finset.card).sum + k.1 < (flattenList L).length := by
    rw [length_flattenList hL, Fintype.card_fin]
    have h1 := take_sum_card_add_le_total (L := L) hi
    have h2 := sum_map_card_of_isOrderedPartition hL
    rw [Fintype.card_fin] at h2
    have hklt : k.1 < L[i].card := k.isLt
    omega
  have hfin : (⟨s.1, by rw [length_flattenList hL, Fintype.card_fin]; exact s.2⟩ :
      Fin (flattenList L).length) =
      ⟨((L.take i).map Finset.card).sum + k.1, hbound⟩ :=
    hinj hflat.symm
  refine ⟨⟨i, hi⟩, k, congrArg Fin.val hfin, ?_⟩
  rw [flattenPerm_apply]
  exact hk_val.symm

/-- **Theorem 2.1**: the parking outcome of any Fubini ranking `α : Fin n → Fin n` equals the
flattening `flattenPerm (orderedPartitionOfFubini α) _` of its corresponding ordered set partition.
-/
theorem parkingOutcome_eq_flatten {n : ℕ} {α : Fin n → Fin n} (hα : IsFubiniRanking α) :
    parkingOutcome α (isParkingFunction_of_isFubiniRanking hα) =
      flattenPerm (orderedPartitionOfFubini α)
        (orderedPartitionOfFubini_isOrderedPartition α) := by
  let L := orderedPartitionOfFubini α
  have hL := orderedPartitionOfFubini_isOrderedPartition α
  have hpf := isParkingFunction_of_isFubiniRanking hα
  have hseq := (tied_park_sequential hα).2
  ext s : 1
  apply parkingSpot_injective α hpf
  obtain ⟨i, k, hs, hflat_s⟩ := flatten_index_decomp hL s
  obtain ⟨hlt, hpk⟩ := hseq i k
  have hs_fin : s = ⟨((L.take i.1).map Finset.card).sum + k.1, hlt⟩ := Fin.ext hs
  rw [hflat_s, ← hpk, parkingSpot_parkingOutcome, parkingSpot_parkingOutcome, ← hs_fin]

/-- Remark following Theorem 2.1 (`arXiv:2603.00693v1`, L555–L558): flattening the rank-level
partition fails to match the parking outcome for non-Fubini parking functions, witnessed by
`α = (1, 2, 1)` (0-indexed `![0, 1, 0]`), where `parkingOutcome α hpf = 123` while
`flattenPerm (orderedPartitionOfFubini α) _ = 132`. -/
theorem parkingOutcome_ne_flatten_witness_121 :
    let α : Fin 3 → Fin 3 := ![0, 1, 0]
    ∃ hpf : IsParkingFunction α, ¬ IsFubiniRanking α ∧
      parkingOutcome α hpf ≠
        flattenPerm (orderedPartitionOfFubini α)
          (orderedPartitionOfFubini_isOrderedPartition α) := by
  intro α
  have hpf : IsParkingFunction α := by decide
  refine ⟨hpf, by decide, ?_⟩
  have hout : parkingOutcome α hpf = 1 :=
    parkingOutcome_eq_of_spec α hpf 1 (by decide) (by decide)
  intro heq
  rw [hout] at heq
  have h1 := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 1) heq
  have hL1 : orderedPartitionOfFubini α = [{0, 2}, {1}] := by
    have hdr : distinctRanksList α = [0, 1] := by
      have hperm : (distinctRanksList α).Perm ([0, 1] : List (Fin 3)) := by
        refine (List.perm_ext_iff_of_nodup (nodup_distinctRanksList α) (by decide)).2 fun r ↦ ?_
        rw [mem_distinctRanksList]
        fin_cases r <;> decide
      exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
        (Finset.pairwise_sort _ _) (by decide)
    rw [orderedPartitionOfFubini_def, hdr]
    decide
  rw [flattenPerm_apply] at h1
  have hs0 : ({0, 2} : Finset (Fin 3)).sort (· ≤ ·) = [0, 2] :=
    finset_sort_eq_of_pairwise (by decide) (by decide) (by decide)
  have hs1 : ({1} : Finset (Fin 3)).sort (· ≤ ·) = [1] :=
    finset_sort_eq_of_pairwise (by decide) (by decide) (by decide)
  have hflat : flattenList (orderedPartitionOfFubini α) = [0, 2, 1] := by
    rw [hL1, flattenList_def, List.map_cons, List.map_singleton, hs0, hs1]
    rfl
  simp [hflat] at h1

/-- Example 2.2 (`arXiv:2603.00693v1`, L376–L379): the `n = 6` Fubini ranking `(5, 1, 5, 2, 2, 2)`
(0-indexed `![4, 0, 4, 1, 1, 1]`) has ordered partition `[{1}, {3, 4, 5}, {0, 2}]` and parking
outcome `245613` (`![1, 3, 4, 5, 0, 2]`). -/
theorem parkingOutcome_flatten_witness_515222 :
    let α : Fin 6 → Fin 6 := ![4, 0, 4, 1, 1, 1]
    ∃ hα : IsFubiniRanking α,
      (fun s : Fin 6 ↦
        parkingOutcome α (isParkingFunction_of_isFubiniRanking hα) s) = ![1, 3, 4, 5, 0, 2] := by
  intro α
  have hα : IsFubiniRanking α := by decide
  refine ⟨hα, ?_⟩
  rw [parkingOutcome_eq_flatten hα]
  have hL : orderedPartitionOfFubini α = [{1}, {3, 4, 5}, {0, 2}] := by
    have hdr : distinctRanksList α = [0, 1, 4] := by
      have hperm : (distinctRanksList α).Perm ([0, 1, 4] : List (Fin 6)) := by
        refine (List.perm_ext_iff_of_nodup (nodup_distinctRanksList α) (by decide)).2 fun r ↦ ?_
        rw [mem_distinctRanksList]
        fin_cases r <;> decide
      exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
        (Finset.pairwise_sort _ _) (by decide)
    rw [orderedPartitionOfFubini_def, hdr]
    decide
  have hs0 : ({1} : Finset (Fin 6)).sort (· ≤ ·) = [1] :=
    finset_sort_eq_of_pairwise (by decide) (by decide) (by decide)
  have hs1 : ({3, 4, 5} : Finset (Fin 6)).sort (· ≤ ·) = [3, 4, 5] :=
    finset_sort_eq_of_pairwise (by decide) (by decide) (by decide)
  have hs2 : ({0, 2} : Finset (Fin 6)).sort (· ≤ ·) = [0, 2] :=
    finset_sort_eq_of_pairwise (by decide) (by decide) (by decide)
  have hflat : flattenList (orderedPartitionOfFubini α) = [1, 3, 4, 5, 0, 2] := by
    rw [hL, flattenList_def, List.map_cons, List.map_cons, List.map_singleton, hs0, hs1, hs2]
    rfl
  ext s : 1
  rw [flattenPerm_apply]
  fin_cases s <;> simp [hflat]

end Papers.arxiv_2603_00693
