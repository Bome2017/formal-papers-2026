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

public import Papers.arxiv_2603_00693.BlockParking
public import Papers.arxiv_2603_00693.PermRuns

import Mathlib.Data.Fintype.Perm

/-!
# Identity-Outcome Characterization and Run-Block Structure

This module establishes the preimage equivalence between Fubini rankings and flattened ordered set
partitions (`Papers.arxiv_2603_00693.fubiniOutcomeEquivFlattenPreimage`), characterizes the
identity-outcome Fubini rankings as monotone Fubini rankings (`2 ^ (n - 1)` in number), and proves
that ties cannot cross maximal increasing runs while descents force ordered-partition block
boundaries.

## Main declarations

- `Papers.arxiv_2603_00693.fubiniOutcomeEquivFlattenPreimage`: bijection between
  `O⁻¹(π)` and ordered set partitions flattening to `π` (`Theorem 2.2`).
- `Papers.arxiv_2603_00693.parkingOutcome_eq_one_iff_monotone`,
  `Papers.arxiv_2603_00693.card_monotone_fubiniRankings`: identity-outcome characterization
  and `2 ^ (n - 1)` count (`Lemma 2.6`).
- `Papers.arxiv_2603_00693.equal_ranks_in_run`,
  `Papers.arxiv_2603_00693.ties_not_across_runs`,
  `Papers.arxiv_2603_00693.descent_forces_block_boundary`: run-interval rank constancy,
  incompatibility of ties across distinct runs, and forced block boundaries at descents
  (`Lemmas 2.7–2.9`).

## Source correspondence

- `Final.tex` (Section 2, `arXiv:2603.00693v1`):
  - Theorem 2.2:
    `fubiniOutcomeEquivFlattenPreimage`.
  - Lemma 2.6:
    `parkingOutcome_eq_one_iff_monotone`, `card_monotone_fubiniRankings`.
  - Lemma 2.7: `equal_ranks_in_run`.
  - Lemma 2.8: `ties_not_across_runs`.
  - Lemma 2.9: `descent_forces_block_boundary`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_00693

open Combinatorics
open scoped BigOperators

/-! ### Preimage bijection and monotone rankings (Theorem 2.2 and Lemma 2.6) -/

/-- **Theorem 2.2**: for every permutation `π : Equiv.Perm (Fin n)`, restricting
`fubiniEquivOrderedPartition n` gives a bijection between Fubini rankings with parking outcome `π`
and ordered set partitions of `Fin n` whose flattening is `π`. -/
noncomputable def fubiniOutcomeEquivFlattenPreimage {n : ℕ} (π : Equiv.Perm (Fin n)) :
    {α : Fin n → Fin n // ∃ hα : IsFubiniRanking α,
        parkingOutcome α (isParkingFunction_of_isFubiniRanking hα) = π} ≃
      {L : List (Finset (Fin n)) //
        ∃ hL : BooleanChain.IsOrderedPartition Finset.univ L, flattenPerm L hL = π} where
  toFun a :=
    let e := fubiniEquivOrderedPartition n ⟨a.1, a.2.1⟩
    ⟨e.1, ⟨e.2, by
      have h := a.2.2
      rw [parkingOutcome_eq_flatten a.2.1] at h
      exact h⟩⟩
  invFun L :=
    let a := (fubiniEquivOrderedPartition n).symm ⟨L.1, L.2.1⟩
    ⟨a.1, ⟨a.2, by
      rw [parkingOutcome_eq_flatten a.2]
      have hback : fubiniEquivOrderedPartition n a = ⟨L.1, L.2.1⟩ :=
        (fubiniEquivOrderedPartition n).apply_symm_apply ⟨L.1, L.2.1⟩
      have hL_eq : orderedPartitionOfFubini a.1 = L.1 := by
        simpa using congrArg Subtype.val hback
      have hperm : ∀ {L₁ L₂ : List (Finset (Fin n))}
          (h₁ : BooleanChain.IsOrderedPartition Finset.univ L₁)
          (h₂ : BooleanChain.IsOrderedPartition Finset.univ L₂),
          L₁ = L₂ → flattenPerm L₁ h₁ = flattenPerm L₂ h₂ := by
        intro L₁ L₂ h₁ h₂ h
        subst h; rfl
      exact (hperm (orderedPartitionOfFubini_isOrderedPartition a.1) L.2.1 hL_eq).trans L.2.2⟩⟩
  left_inv a := Subtype.ext <|
    congrArg (fun x : {α : Fin n → Fin n // IsFubiniRanking α} ↦ x.1)
      ((fubiniEquivOrderedPartition n).left_inv ⟨a.1, a.2.1⟩)
  right_inv L := Subtype.ext <| by simp

/-- Forward evaluation of `fubiniOutcomeEquivFlattenPreimage`. -/
@[simp]
theorem fubiniOutcomeEquivFlattenPreimage_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (a : {α : Fin n → Fin n // ∃ hα : IsFubiniRanking α,
      parkingOutcome α (isParkingFunction_of_isFubiniRanking hα) = π}) :
    (fubiniOutcomeEquivFlattenPreimage π a).1 = orderedPartitionOfFubini a.1 :=
  rfl

/-- **Lemma 2.6 (identity-outcome characterization)**: a Fubini ranking `α : Fin n → Fin n` has
parking outcome `1` if and only if `α` is weakly increasing (`Monotone α`). -/
theorem parkingOutcome_eq_one_iff_monotone {n : ℕ} {α : Fin n → Fin n} (hα : IsFubiniRanking α) :
    parkingOutcome α (isParkingFunction_of_isFubiniRanking hα) = 1 ↔ Monotone α := by
  let hpf := isParkingFunction_of_isFubiniRanking hα
  constructor
  · intro hout i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · by_contra hnot
      have hji : α j < α i := lt_of_not_ge hnot
      have hspot := lt_rank_imp_spot_lt hα hji
      dsimp only at hspot
      rw [hout] at hspot
      simp only [inv_one, Equiv.Perm.coe_one, id_eq] at hspot
      exact not_lt_of_gt hlt hspot
  · intro hmono
    refine parkingOutcome_eq_of_spec α hpf 1 ?_ ?_
    · intro c
      change α c ≤ c
      have hsort := (isParkingFunction_iff_comp_sort_le α).mp hpf
      have hrefl : Tuple.sort α = Equiv.refl (Fin n) :=
        Tuple.sort_eq_refl_iff_monotone.mpr hmono
      simpa [hrefl] using hsort c
    · intro c c' _ hlt
      simpa using hlt

private def monotoneOfBools {n : ℕ} (hn : 1 ≤ n) (b : Fin (n - 1) → Bool) : ℕ → Fin n
  | 0 => ⟨0, hn⟩
  | k + 1 =>
    if hk : k < n - 1 then
      if b ⟨k, hk⟩ then ⟨k + 1, by omega⟩ else monotoneOfBools hn b k
    else ⟨0, hn⟩

private lemma monotoneOfBools_le {n : ℕ} (hn : 1 ≤ n) (b : Fin (n - 1) → Bool) :
    ∀ k : ℕ, k < n → (monotoneOfBools hn b k : ℕ) ≤ k := by
  intro k
  induction k with
  | zero => intro _; simp [monotoneOfBools]
  | succ k ih =>
    intro hk
    have hk1 : k < n - 1 := by omega
    simp only [monotoneOfBools, hk1, ↓reduceDIte]
    split_ifs
    · simp
    · exact (ih (by omega)).trans (Nat.le_succ k)

/-- **Lemma 2.6 (cardinality formula)**: for `1 ≤ n`, the number of monotone Fubini rankings
of length `n` (equivalently, Fubini rankings with parking outcome `1`) equals `2 ^ (n - 1)`. -/
theorem card_monotone_fubiniRankings {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun α : Fin n → Fin n ↦ IsFubiniRanking α ∧ Monotone α).card =
      2 ^ (n - 1) := by
  have heq : (Finset.univ.filter fun α : Fin n → Fin n ↦ IsFubiniRanking α ∧ Monotone α) =
      Finset.univ.filter fun α : Fin n → Fin n ↦
        (∀ _ : 0 < n, α ⟨0, hn⟩ = ⟨0, hn⟩) ∧
          ∀ i : Fin (n - 1),
            α ⟨i.1 + 1, by omega⟩ = α ⟨i.1, by omega⟩ ∨
              α ⟨i.1 + 1, by omega⟩ = ⟨i.1 + 1, by omega⟩ := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hα, hmono⟩
      have hrefl : Tuple.sort α = Equiv.refl (Fin n) :=
        Tuple.sort_eq_refl_iff_monotone.mpr hmono
      have hchar := (isFubiniRanking_iff_sort_eq α).mp hα
      simp only [hrefl, Equiv.coe_refl, Function.comp_id] at hchar
      refine ⟨fun _ ↦ ?_, fun i ↦ ?_⟩
      · rcases hchar ⟨0, hn⟩ with h0 | ⟨hpos, _⟩
        · exact h0
        · dsimp at hpos; omega
      · rcases hchar ⟨i.1 + 1, by omega⟩ with hdiag | ⟨_, hprev⟩
        · right; exact hdiag
        · left; simpa using hprev
    · rintro ⟨h0, hstep⟩
      have hmono : Monotone α := by
        suffices hsucc : ∀ k : ℕ, (hk : k + 1 < n) → α ⟨k, by omega⟩ ≤ α ⟨k + 1, hk⟩ by
          intro a b hab
          have hdiff : ∀ d k : ℕ, (hk : k + d < n) → α ⟨k, by omega⟩ ≤ α ⟨k + d, hk⟩ := by
            intro d
            induction d with
            | zero => intro k hk; exact le_rfl
            | succ d ih =>
              intro k hk
              exact (ih k (by omega)).trans (hsucc (k + d) hk)
          have hsub : b.1 = a.1 + (b.1 - a.1) := by have : a.1 ≤ b.1 := hab; omega
          have ha_eq : (⟨a.1, by omega⟩ : Fin n) = a := Fin.ext rfl
          have hb_eq : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin n) = b := Fin.ext hsub.symm
          rw [← ha_eq, ← hb_eq]
          exact hdiff (b.1 - a.1) a.1 (hsub ▸ b.isLt)
        intro k
        have hle_k : ∀ (m : ℕ) (hm : m < n), (α ⟨m, hm⟩ : ℕ) ≤ m := by
          intro m
          induction m with
          | zero => intro _; rw [h0 hn]
          | succ m ihm =>
            intro hm
            rcases hstep ⟨m, by omega⟩ with h | h
            · rw [h]; exact (ihm (by omega)).trans (Nat.le_succ m)
            · rw [h]
        intro hk
        rcases hstep ⟨k, by omega⟩ with h | h
        · rw [h]
        · rw [h]
          exact Fin.le_def.mpr ((hle_k k (by omega)).trans (Nat.le_succ k))
      have hrefl : Tuple.sort α = Equiv.refl (Fin n) :=
        Tuple.sort_eq_refl_iff_monotone.mpr hmono
      refine ⟨(isFubiniRanking_iff_sort_eq α).mpr fun i ↦ ?_, hmono⟩
      rw [hrefl, Equiv.coe_refl, Function.comp_id]
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
      · left; exact Fin.ext (by rw [show i = ⟨0, hn⟩ from Fin.ext hi0, h0 hn])
      · rcases hstep ⟨i.1 - 1, by omega⟩ with h | h
        · right
          refine ⟨hipos, ?_⟩
          have hi_eq : (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
          rw [← hi_eq]
          simpa using h
        · left
          have hi_eq : (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
          rw [← hi_eq]
          simpa [Nat.sub_add_cancel hipos] using h
  rw [heq]
  let e : {α : Fin n → Fin n //
        (∀ _ : 0 < n, α ⟨0, hn⟩ = ⟨0, hn⟩) ∧
          ∀ i : Fin (n - 1),
            α ⟨i.1 + 1, by omega⟩ = α ⟨i.1, by omega⟩ ∨
              α ⟨i.1 + 1, by omega⟩ = ⟨i.1 + 1, by omega⟩} ≃
      (Fin (n - 1) → Bool) :=
    { toFun := fun α i ↦ decide (α.1 ⟨i.1 + 1, by omega⟩ = ⟨i.1 + 1, by omega⟩)
      invFun := fun b ↦
        ⟨fun i ↦ monotoneOfBools hn b i.1,
        ⟨fun _ ↦ rfl, fun i ↦ by
          dsimp only
          simp only [monotoneOfBools, i.isLt, ↓reduceDIte]
          split_ifs
          · right; rfl
          · left; rfl⟩⟩
      left_inv := fun ⟨α, h0, hstep⟩ ↦ by
        ext1
        ext i : 1
        dsimp only
        suffices h : ∀ (m : ℕ) (hm : m < n),
            (monotoneOfBools hn
              (fun j ↦ decide (α ⟨j.1 + 1, by omega⟩ = ⟨j.1 + 1, by omega⟩)) m : Fin n) =
              α ⟨m, hm⟩ by
          simpa using h i.1 i.isLt
        intro m
        induction m with
        | zero => intro _; exact (h0 hn).symm
        | succ m ih =>
          intro hm
          have hm1 : m < n - 1 := by omega
          simp only [monotoneOfBools, hm1, ↓reduceDIte]
          split_ifs with hb
          · exact (of_decide_eq_true hb).symm
          · rcases hstep ⟨m, hm1⟩ with hprev | hdiag
            · rw [ih (by omega), hprev]
            · exact absurd (decide_eq_true hdiag) hb
      right_inv := fun b ↦ by
        ext i : 1
        dsimp only
        simp only [monotoneOfBools, i.isLt, ↓reduceDIte]
        by_cases hbi : b i = true
        · simp [hbi]
        · have hbif : b i = false := Bool.eq_false_iff.mpr hbi
          simp only [hbif, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
          intro h
          have hval : (monotoneOfBools hn b i.1 : ℕ) = i.1 + 1 := congrArg Fin.val h
          have hle := monotoneOfBools_le hn b i.1 (by omega)
          omega }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

/-! ### Runs and descent boundary forcing (Lemmas 2.7–2.9) -/

private lemma card_filter_lt_lt {ι : Type*} [Preorder ι] [DecidableRel (· < · : ι → ι → Prop)]
    {B : Finset ι} {c : ι} (hc : c ∈ B) :
    (B.filter (· < c)).card < B.card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.filter_subset _ _, fun h ↦ ?_⟩)
  have hc' : c ∈ B.filter (· < c) := by rw [h]; exact hc
  exact lt_irrefl c (Finset.mem_filter.mp hc').2

/-- **Lemma 2.7**: if two cars in the same maximal increasing run `r` of `π = parkingOutcome α hpf`
have the same rank under a Fubini ranking `α`, then every car in run `r` between them also has that
rank. -/
theorem equal_ranks_in_run {n : ℕ} {α : Fin n → Fin n} (hα : IsFubiniRanking α)
    (r : Fin (runComposition (parkingOutcome α (isParkingFunction_of_isFubiniRanking hα))).length)
    {x y z :
      Fin ((runComposition
        (parkingOutcome α (isParkingFunction_of_isFubiniRanking hα))).blocksFun r)}
    (hxy : x < y) (hyz : y < z)
    (heq : α (runSlice (parkingOutcome α (isParkingFunction_of_isFubiniRanking hα)) r x) =
      α (runSlice (parkingOutcome α (isParkingFunction_of_isFubiniRanking hα)) r z)) :
    α (runSlice (parkingOutcome α (isParkingFunction_of_isFubiniRanking hα)) r y) =
      α (runSlice (parkingOutcome α (isParkingFunction_of_isFubiniRanking hα)) r x) := by
  let hpf := isParkingFunction_of_isFubiniRanking hα
  let π := parkingOutcome α hpf
  change α (runSlice π r y) = α (runSlice π r x)
  have hspot_of : ∀ (j : Fin ((runComposition π).blocksFun r)),
      (π⁻¹ (runSlice π r j) : ℕ) = (runComposition π).sizeUpTo r.1 + j.1 := by
    intro j
    rw [runSlice_apply]
    change (π.symm (π ((runComposition π).embedding r j)) : ℕ) = _
    rw [π.symm_apply_apply]
    simp [Composition.coe_embedding]
  have hlt1 : α (runSlice π r x) ≤ α (runSlice π r y) := by
    by_contra hnot
    have hlt_yx := lt_rank_imp_spot_lt hα (lt_of_not_ge hnot)
    dsimp only at hlt_yx
    change π⁻¹ (runSlice π r y) < π⁻¹ (runSlice π r x) at hlt_yx
    rw [Fin.lt_def, hspot_of y, hspot_of x] at hlt_yx
    have hxy' : x.1 < y.1 := hxy
    omega
  have hlt2 : α (runSlice π r y) ≤ α (runSlice π r z) := by
    by_contra hnot
    have hlt_zy := lt_rank_imp_spot_lt hα (lt_of_not_ge hnot)
    dsimp only at hlt_zy
    change π⁻¹ (runSlice π r z) < π⁻¹ (runSlice π r y) at hlt_zy
    rw [Fin.lt_def, hspot_of z, hspot_of y] at hlt_zy
    have hyz' : y.1 < z.1 := hyz
    omega
  rw [← heq] at hlt2
  exact le_antisymm hlt2 hlt1

/-- **Lemma 2.8**: competitors belonging to strictly different runs of
`π = parkingOutcome α hpf` never tie under a Fubini ranking `α`. -/
theorem ties_not_across_runs {n : ℕ} {α : Fin n → Fin n} (hα : IsFubiniRanking α)
    {r₁ r₂ :
      Fin (runComposition (parkingOutcome α (isParkingFunction_of_isFubiniRanking hα))).length}
    (hr : r₁ < r₂)
    (j₁ :
      Fin ((runComposition (parkingOutcome α (isParkingFunction_of_isFubiniRanking hα))).blocksFun
        r₁))
    (j₂ :
      Fin ((runComposition (parkingOutcome α (isParkingFunction_of_isFubiniRanking hα))).blocksFun
        r₂)) :
    α (runSlice (parkingOutcome α (isParkingFunction_of_isFubiniRanking hα)) r₁ j₁) ≠
      α (runSlice (parkingOutcome α (isParkingFunction_of_isFubiniRanking hα)) r₂ j₂) := by
  let hpf := isParkingFunction_of_isFubiniRanking hα
  let π := parkingOutcome α hpf
  let c := runComposition π
  intro heq
  let L := orderedPartitionOfFubini α
  have hL := orderedPartitionOfFubini_isOrderedPartition α
  have hlen := length_orderedPartitionOfFubini α
  obtain ⟨k₁, hk₁, _⟩ := existsUnique_idx_mem_of_isOrderedPartition hL
    (Finset.mem_univ (runSlice π r₁ j₁))
  obtain ⟨k₂, hk₂, _⟩ := existsUnique_idx_mem_of_isOrderedPartition hL
    (Finset.mem_univ (runSlice π r₂ j₂))
  have hk₁_r := mem_block_eq_rank_of_fubini hk₁
  have hk₂_r := mem_block_eq_rank_of_fubini hk₂
  have hk_eq : k₁ = k₂ := by
    apply Fin.ext
    have heq_r : (distinctRanksList α)[k₁.1]'(hlen ▸ k₁.isLt) =
        (distinctRanksList α)[k₂.1]'(hlen ▸ k₂.isLt) := hk₁_r.symm.trans (heq.trans hk₂_r)
    have hinj := (List.nodup_iff_injective_getElem.mp (nodup_distinctRanksList α))
      (a₁ := ⟨k₁.1, hlen ▸ k₁.isLt⟩) (a₂ := ⟨k₂.1, hlen ▸ k₂.isLt⟩) heq_r
    exact Fin.mk.inj hinj
  have hk₂' : runSlice π r₂ j₂ ∈ L[k₁.1] := hk_eq ▸ hk₂
  have hspot_seq := (tied_park_sequential hα).1
  have hs1 := hspot_seq k₁ hk₁
  have hs2 := hspot_seq k₁ hk₂'
  have hinv : ∀ (r : Fin c.length) (j : Fin (c.blocksFun r)),
      (parkingSpot α hpf (runSlice π r j) : ℕ) = c.sizeUpTo r.1 + j.1 := by
    intro r j
    rw [runSlice_apply, ← parkingOutcome_symm_apply]
    change (π.symm (π (c.embedding r j)) : ℕ) = _
    rw [π.symm_apply_apply]
    simp [Composition.coe_embedding]
  have hpos1 := hinv r₁ j₁
  have hpos2 := hinv r₂ j₂
  let base := ((L.take k₁.1).map Finset.card).sum
  have hbase_le1 : base ≤ c.sizeUpTo r₁.1 + j₁.1 := by
    dsimp only [base, L]
    rw [← hpos1, hs1]
    exact Nat.le_add_right _ _
  have hlt_blk2 := card_filter_lt_lt hk₂'
  have h2_lt_end : c.sizeUpTo r₂.1 + j₂.1 < base + L[k₁.1].card := by
    dsimp only [base, L] at hs2 hpos2 hlt_blk2 ⊢
    rw [← hpos2, hs2]
    omega
  have hr_succ_lt : r₁.1 + 1 < c.length := lt_of_le_of_lt hr r₂.isLt
  have hsum_succ : c.sizeUpTo (r₁.1 + 1) = c.sizeUpTo r₁.1 + c.blocksFun r₁ := by
    simpa [Composition.blocksFun] using c.sizeUpTo_succ r₁.isLt
  have hle_succ_r2 : c.sizeUpTo (r₁.1 + 1) ≤ c.sizeUpTo r₂.1 :=
    c.monotone_sizeUpTo (Nat.succ_le_of_lt hr)
  let b : ℕ := c.sizeUpTo (r₁.1 + 1) - 1
  have hr1_pos : 0 < c.blocksFun r₁ := blocksFun_pos c r₁
  have hb_def : b = c.sizeUpTo (r₁.1 + 1) - 1 := rfl
  have hb_ge : c.sizeUpTo r₁.1 + j₁.1 ≤ b := by have := j₁.isLt; omega
  have hb1_le : b + 1 ≤ c.sizeUpTo r₂.1 + j₂.1 := by omega
  have hm1_lt : b - base < L[k₁.1].card := by omega
  have hm2_lt : b + 1 - base < L[k₁.1].card := by omega
  have hpk := (tied_park_sequential hα).2 k₁
  obtain ⟨hlt1, hcar1⟩ := hpk ⟨b - base, hm1_lt⟩
  obtain ⟨hlt2, hcar2⟩ := hpk ⟨b + 1 - base, hm2_lt⟩
  have heq_b : base + (b - base) = b := by omega
  have heq_b1 : base + (b + 1 - base) = b + 1 := by omega
  have hb_lt_n : b < n := by
    have hle := c.sizeUpTo_le (r₁.1 + 1)
    omega
  have hb1_lt_n : b + 1 < n := by
    have h2 := c.sizeUpTo_le (r₂.1 + 1)
    have h3 : c.sizeUpTo (r₂.1 + 1) = c.sizeUpTo r₂.1 + c.blocksFun r₂ := by
      simpa [Composition.blocksFun] using c.sizeUpTo_succ r₂.isLt
    have h4 : c.sizeUpTo r₂.1 + j₂.1 < n := by have := j₂.isLt; omega
    omega
  have hgt_runs := runSlice_boundary_gt π r₁.1 hr_succ_lt
  have hb_car :
      runSlice π ⟨r₁.1, r₁.isLt⟩ ⟨c.blocksFun r₁ - 1, Nat.sub_lt hr1_pos Nat.one_pos⟩ =
        π ⟨b, hb_lt_n⟩ := by
    rw [runSlice_apply]
    congr 1
    apply Fin.ext
    simp only [Composition.coe_embedding]
    change c.sizeUpTo r₁.1 + (c.blocksFun r₁ - 1) = b
    omega
  have hb1_car :
      runSlice π ⟨r₁.1 + 1, hr_succ_lt⟩ ⟨0, blocksFun_pos c ⟨r₁.1 + 1, hr_succ_lt⟩⟩ =
        π ⟨b + 1, hb1_lt_n⟩ := by
    rw [runSlice_apply]
    congr 1
    apply Fin.ext
    simp only [Composition.coe_embedding, add_zero]
    change c.sizeUpTo (r₁.1 + 1) = b + 1
    omega
  have hmono_blk :
      L[k₁.1].orderEmbOfFin rfl ⟨b - base, hm1_lt⟩ <
        L[k₁.1].orderEmbOfFin rfl ⟨b + 1 - base, hm2_lt⟩ :=
    (L[k₁.1].orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))
  rw [← hcar1, ← hcar2] at hmono_blk
  have hfin1 : (⟨base + (b - base), hlt1⟩ : Fin n) = ⟨b, hb_lt_n⟩ := Fin.ext heq_b
  have hfin2 : (⟨base + (b + 1 - base), hlt2⟩ : Fin n) = ⟨b + 1, hb1_lt_n⟩ := Fin.ext heq_b1
  dsimp only [base, L] at hfin1 hfin2
  rw [hfin1, hfin2, ← hb_car, ← hb1_car] at hmono_blk
  exact not_lt_of_gt hgt_runs hmono_blk

/-- **Lemma 2.9**: if `L` is an ordered set partition of `Fin n` flattening to `π`, and `π` has
a descent at `x : Fin (n - 1)`, then `π x` is the maximum of some block `L[i]` and `π (x + 1)`
is the minimum of the next block `L[i + 1]`. -/
theorem descent_forces_block_boundary {n : ℕ} (π : Equiv.Perm (Fin n))
    {L : List (Finset (Fin n))} (hL : BooleanChain.IsOrderedPartition Finset.univ L)
    (hflat : flattenPerm L hL = π) (x : Fin (n - 1))
    (hdesc : π ⟨x.1 + 1, by omega⟩ < π ⟨x.1, by omega⟩) :
    ∃ (i : Fin L.length) (hi : i.1 + 1 < L.length),
      (∃ hne₁ : L[i.1].Nonempty, π ⟨x.1, by omega⟩ = L[i.1].max' hne₁) ∧
      (∃ hne₂ : L[i.1 + 1].Nonempty, π ⟨x.1 + 1, by omega⟩ = L[i.1 + 1].min' hne₂) := by
  have hx1_lt : x.1 + 1 < n := by have := x.isLt; omega
  obtain ⟨i, k, hx_eq, hpi_x⟩ := flatten_index_decomp hL ⟨x.1, by omega⟩
  rw [hflat] at hpi_x
  by_cases hk_lt : k.1 + 1 < L[i.1].card
  · exfalso
    have hidx_eq : ((L.take i.1).map Finset.card).sum + (k.1 + 1) = x.1 + 1 := by
      have : (⟨x.1, by omega⟩ : Fin n).1 = x.1 := rfl
      omega
    have hbound : ((L.take i.1).map Finset.card).sum + (k.1 + 1) < (flattenList L).length := by
      rw [length_flattenList hL, Fintype.card_fin]
      omega
    have hbound_n : ((L.take i.1).map Finset.card).sum + (k.1 + 1) < n := by
      have hlen_L : (flattenList L).length = n :=
        (length_flattenList hL).trans (Fintype.card_fin n)
      omega
    have hfin_eq : (⟨x.1 + 1, hx1_lt⟩ : Fin n) =
        ⟨((L.take i.1).map Finset.card).sum + (k.1 + 1), hbound_n⟩ :=
      Fin.ext hidx_eq.symm
    have hflat_next : flattenPerm L hL ⟨x.1 + 1, hx1_lt⟩ =
        L[i.1].orderEmbOfFin rfl ⟨k.1 + 1, hk_lt⟩ := by
      rw [flattenPerm_apply, hfin_eq]
      exact flattenList_getElem_eq_orderEmb hL i ⟨k.1 + 1, hk_lt⟩
    rw [hflat] at hflat_next
    have hlt := (L[i.1].orderEmbOfFin rfl).strictMono (a := k) (b := ⟨k.1 + 1, hk_lt⟩)
      (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1))
    rw [← hpi_x, ← hflat_next] at hlt
    exact not_lt_of_gt hdesc hlt
  · have hk_last : k.1 = L[i.1].card - 1 := by have := k.isLt; omega
    have hi_next : i.1 + 1 < L.length := by
      by_contra hnot
      have hi_last : i.1 + 1 = L.length := by have := i.isLt; omega
      have htake_all : L.take i.1 ++ [L[i.1]] = L := by
        rw [← Option.toList_some, ← List.getElem?_eq_getElem i.isLt, ← List.take_add_one,
          hi_last, List.take_length]
      have hsum_all : ((L.take i.1).map Finset.card).sum + L[i.1].card = n := by
        have := congrArg (fun l : List (Finset (Fin n)) ↦ (l.map Finset.card).sum) htake_all
        simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at this
        rw [this, sum_map_card_of_isOrderedPartition hL, Fintype.card_fin]
      have : (⟨x.1, by omega⟩ : Fin n).1 = x.1 := rfl
      omega
    have hne1 : L[i.1].Nonempty := hL.1 _ (List.getElem_mem _)
    have hne2 : L[i.1 + 1].Nonempty := hL.1 _ (List.getElem_mem hi_next)
    have hpos1 : 0 < L[i.1].card := Finset.card_pos.mpr hne1
    have hpos2 : 0 < L[i.1 + 1].card := Finset.card_pos.mpr hne2
    have hmax1 : π ⟨x.1, by omega⟩ = L[i.1].max' hne1 := by
      rw [hpi_x]
      have hk_fin : k = ⟨L[i.1].card - 1, Nat.sub_lt hpos1 Nat.one_pos⟩ := Fin.ext hk_last
      rw [hk_fin]
      exact Finset.orderEmbOfFin_last rfl hpos1
    have htake_next : ((L.take (i.1 + 1)).map Finset.card).sum =
        ((L.take i.1).map Finset.card).sum + L[i.1].card := by
      rw [List.take_add_one, List.getElem?_eq_getElem i.isLt, Option.toList_some, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton]
    have hx1_eq : ((L.take (i.1 + 1)).map Finset.card).sum + 0 = x.1 + 1 := by
      have : (⟨x.1, by omega⟩ : Fin n).1 = x.1 := rfl
      omega
    have hbound : ((L.take (i.1 + 1)).map Finset.card).sum + 0 < (flattenList L).length := by
      rw [length_flattenList hL, Fintype.card_fin]
      omega
    have hbound_n : ((L.take (i.1 + 1)).map Finset.card).sum + 0 < n := by
      have hlen_L : (flattenList L).length = n :=
        (length_flattenList hL).trans (Fintype.card_fin n)
      omega
    have hfin_eq : (⟨x.1 + 1, hx1_lt⟩ : Fin n) =
        ⟨((L.take (i.1 + 1)).map Finset.card).sum + 0, hbound_n⟩ :=
      Fin.ext hx1_eq.symm
    have hmin2 : π ⟨x.1 + 1, by omega⟩ = L[i.1 + 1].min' hne2 := by
      rw [← hflat, flattenPerm_apply, hfin_eq,
        flattenList_getElem_eq_orderEmb hL ⟨i.1 + 1, hi_next⟩ ⟨0, hpos2⟩]
      exact Finset.orderEmbOfFin_zero rfl hpos2
    exact ⟨i, hi_next, ⟨hne1, hmax1⟩, ⟨hne2, hmin2⟩⟩

end Papers.arxiv_2603_00693
