module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Hutton, Adam Melrod, "Truly
   Work-efficient Parallel Deterministic $(Δ+1)$-coloring and Maximal Independent Set",
   arXiv:2608.08296, https://arxiv.org/abs/2608.08296. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08296.PRAMUtil
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-!
# Stable Sorting Specifications and Canonical Rank Bijection

This module defines `IsStableSortPerm`, the canonical stable-sort output position `stablePos`,
and block-decomposition arithmetic shared by `SmallRangeSort.lean`, `ColeSort.lean`, and
`Sorting.lean`.

## Main definitions

- `IsStableSortPerm`: specification of a stable sorting permutation on `0..m-1`.
- `stablePos`: canonical output index of `i < m` in the unique stable sort order.

## Main results

- `IsStableSortPerm.exists_perm`: every `IsStableSortPerm` induces a Mathlib `Equiv.Perm (Fin m)`.
- `isStableSortPerm_of_scatter`: scattering each `i < m` to `stablePos m keys i` yields a valid
  stable sorting permutation.
-/

public section

namespace Papers.arxiv_2608_08296

/-- `perm` is a stable sorting permutation of indices `0..m-1` with respect to `keys`. -/
@[expose] def IsStableSortPerm (m : ℕ) (keys perm : ℕ → ℕ) : Prop :=
  (∀ p < m, perm p < m) ∧
  (∀ i < m, ∃ p < m, perm p = i) ∧
  (∀ p₁ p₂, p₁ < p₂ → p₂ < m → keys (perm p₁) ≤ keys (perm p₂)) ∧
  (∀ p₁ p₂, p₁ < p₂ → p₂ < m → keys (perm p₁) = keys (perm p₂) → perm p₁ < perm p₂)

/-- Every `IsStableSortPerm` induces a Mathlib permutation `Equiv.Perm (Fin m)`. -/
theorem IsStableSortPerm.exists_perm {m : ℕ} {keys perm : ℕ → ℕ}
    (h : IsStableSortPerm m keys perm) :
    ∃ e : Equiv.Perm (Fin m), ∀ p : Fin m, (e p).val = perm p.val := by
  rcases h with ⟨hLt, hSurj, _, _⟩
  let f : Fin m → Fin m := fun p ↦ ⟨perm p.val, hLt p.val p.isLt⟩
  have hfSurj : Function.Surjective f := fun y ↦ by
    rcases hSurj y.val y.isLt with ⟨p, hpm, hpEq⟩
    exact ⟨⟨p, hpm⟩, Fin.ext hpEq⟩
  have hfBij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hfSurj, hfSurj⟩
  exact ⟨Equiv.ofBijective f hfBij, fun p ↦ rfl⟩

/-- Canonical output position of index `i < m` in the unique stable sort by `keys`. -/
@[expose] def stablePos (m : ℕ) (keys : ℕ → ℕ) (i : ℕ) : ℕ :=
  ((Finset.range m).filter (fun j ↦ keys j < keys i)).card +
  ((Finset.range i).filter (fun j ↦ keys j = keys i)).card

/-- Decomposition of `stablePos` into strictly smaller keys plus earlier equal keys. -/
theorem stablePos_eq_add_card (m : ℕ) (keys : ℕ → ℕ) (i : ℕ) :
    stablePos m keys i =
      ((Finset.range m).filter (fun j ↦ keys j < keys i)).card +
      ((Finset.range i).filter (fun j ↦ keys j = keys i)).card := rfl

/-- Every `i < m` has `stablePos m keys i < m`. -/
theorem stablePos_lt {m : ℕ} {keys : ℕ → ℕ} {i : ℕ} (hi : i < m) :
    stablePos m keys i < m := by
  unfold stablePos
  set S₁ := (Finset.range m).filter (fun j ↦ keys j < keys i)
  set S₂ := (Finset.range i).filter (fun j ↦ keys j = keys i)
  have hDisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
    simp only [S₁, S₂, Finset.mem_filter] at hj₁ hj₂; omega
  have hSub : S₁ ∪ S₂ ⊆ (Finset.range m).erase i := fun j hj ↦ by
    rw [Finset.mem_erase, Finset.mem_range]
    rcases Finset.mem_union.mp hj with h1 | h2
    · simp only [S₁, Finset.mem_filter, Finset.mem_range] at h1
      exact ⟨fun hEq ↦ by subst hEq; omega, h1.1⟩
    · simp only [S₂, Finset.mem_filter, Finset.mem_range] at h2
      exact ⟨by omega, lt_trans h2.1 hi⟩
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_union_of_disjoint hDisj,
    Finset.card_erase_of_mem (Finset.mem_range.mpr hi), Finset.card_range] at hCard
  omega

/-- Strictly smaller key implies strictly smaller `stablePos`. -/
theorem stablePos_lt_of_key_lt {m : ℕ} {keys : ℕ → ℕ} {i₁ i₂ : ℕ}
    (hi₁ : i₁ < m) (hkey : keys i₁ < keys i₂) :
    stablePos m keys i₁ < stablePos m keys i₂ := by
  unfold stablePos
  set A₁ := (Finset.range m).filter (fun j ↦ keys j < keys i₁)
  set B₁ := (Finset.range i₁).filter (fun j ↦ keys j = keys i₁)
  set A₂ := (Finset.range m).filter (fun j ↦ keys j < keys i₂)
  have hDisj : Disjoint A₁ B₁ := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    simp only [A₁, B₁, Finset.mem_filter] at h1 h2; omega
  have hSub : A₁ ∪ B₁ ⊆ A₂.erase i₁ := fun j hj ↦ by
    rw [Finset.mem_erase]
    rcases Finset.mem_union.mp hj with h1 | h2
    · simp only [A₁, A₂, Finset.mem_filter, Finset.mem_range] at h1 ⊢
      exact ⟨fun hEq ↦ by subst hEq; omega, h1.1, lt_trans h1.2 hkey⟩
    · simp only [B₁, A₂, Finset.mem_filter, Finset.mem_range] at h2 ⊢
      exact ⟨by omega, lt_trans h2.1 hi₁, h2.2 ▸ hkey⟩
  have hi₁Mem : i₁ ∈ A₂ := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₁, hkey⟩
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_union_of_disjoint hDisj, Finset.card_erase_of_mem hi₁Mem] at hCard
  have hPos : 0 < A₂.card := Finset.card_pos.mpr ⟨i₁, hi₁Mem⟩
  omega

/-- Equal keys preserve original index order under `stablePos`. -/
theorem stablePos_lt_of_key_eq {m : ℕ} {keys : ℕ → ℕ} {i₁ i₂ : ℕ}
    (hkey : keys i₁ = keys i₂) (hlt : i₁ < i₂) :
    stablePos m keys i₁ < stablePos m keys i₂ := by
  unfold stablePos
  rw [hkey]
  have hSub : (Finset.range i₁).filter (fun j ↦ keys j = keys i₂) ⊆
      ((Finset.range i₂).filter (fun j ↦ keys j = keys i₂)).erase i₁ := fun j hj ↦ by
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨by omega, lt_trans hj.1 hlt, hj.2⟩
  have hi₁Mem : i₁ ∈ (Finset.range i₂).filter (fun j ↦ keys j = keys i₂) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hkey⟩
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_erase_of_mem hi₁Mem] at hCard
  have hPos : 0 < ((Finset.range i₂).filter (fun j ↦ keys j = keys i₂)).card :=
    Finset.card_pos.mpr ⟨i₁, hi₁Mem⟩
  omega

/-- `stablePos` is injective on `0..m-1`. -/
theorem stablePos_injOn {m : ℕ} {keys : ℕ → ℕ} {i₁ i₂ : ℕ}
    (hi₁ : i₁ < m) (hi₂ : i₂ < m) (hEq : stablePos m keys i₁ = stablePos m keys i₂) :
    i₁ = i₂ := by
  by_contra hne
  rcases lt_trichotomy (keys i₁) (keys i₂) with hklt | hkeq | hkgt
  · exact absurd hEq (ne_of_lt (stablePos_lt_of_key_lt hi₁ hklt))
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hEq (ne_of_lt (stablePos_lt_of_key_eq hkeq hlt))
    · exact absurd hEq.symm (ne_of_lt (stablePos_lt_of_key_eq hkeq.symm hgt))
  · exact absurd hEq.symm (ne_of_lt (stablePos_lt_of_key_lt hi₂ hkgt))

/-- Any array `perm` inverting `stablePos` on `0..m-1` satisfies `IsStableSortPerm`. -/
theorem isStableSortPerm_of_scatter {m : ℕ} {keys perm : ℕ → ℕ}
    (hScat : ∀ i < m, perm (stablePos m keys i) = i) :
    IsStableSortPerm m keys perm := by
  let f : Fin m → Fin m := fun i ↦ ⟨stablePos m keys i.val, stablePos_lt i.isLt⟩
  have hfInj : Function.Injective f := fun a b h ↦
    Fin.ext (stablePos_injOn a.isLt b.isLt (congrArg Fin.val h))
  have hfSurj : Function.Surjective f := Finite.injective_iff_surjective.mp hfInj
  have hPre : ∀ p < m, ∃ i < m, stablePos m keys i = p ∧ perm p = i := fun p hp ↦ by
    rcases hfSurj ⟨p, hp⟩ with ⟨i, hi⟩
    have hsp : stablePos m keys i.val = p := congrArg Fin.val hi
    exact ⟨i.val, i.isLt, hsp, by rw [← hsp, hScat i.val i.isLt]⟩
  refine ⟨fun p hp ↦ ?_, fun i hi ↦ ⟨stablePos m keys i, stablePos_lt hi, hScat i hi⟩,
    fun p₁ p₂ hlt hp₂ ↦ ?_, fun p₁ p₂ hlt hp₂ hkeq ↦ ?_⟩
  · rcases hPre p hp with ⟨i, him, _, hpEq⟩; rw [hpEq]; exact him
  · rcases hPre p₁ (lt_trans hlt hp₂) with ⟨i₁, hi₁, hs₁, hp₁⟩
    rcases hPre p₂ hp₂ with ⟨i₂, hi₂, hs₂, hp₂'⟩
    rw [hp₁, hp₂']
    by_contra hgt
    have := stablePos_lt_of_key_lt hi₂ (by omega : keys i₂ < keys i₁)
    omega
  · rcases hPre p₁ (lt_trans hlt hp₂) with ⟨i₁, hi₁, hs₁, hp₁⟩
    rcases hPre p₂ hp₂ with ⟨i₂, hi₂, hs₂, hp₂'⟩
    rw [hp₁, hp₂'] at hkeq ⊢
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with hEq | hgt
    · subst hEq; omega
    · have := stablePos_lt_of_key_eq (m := m) hkeq.symm hgt; omega

/-- Block-partition count of a predicate on `Finset.range m`. -/
theorem card_range_eq_sum_blocks {m R B : ℕ} (hR : 1 ≤ R) (hm : m ≤ B * R)
    (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range m).filter P).card =
      ∑ b ∈ Finset.range B, ((Finset.Ico (b * R) (min m ((b + 1) * R))).filter P).card := by
  have hStep : ∀ k ≤ B,
      ((Finset.range (min m (k * R))).filter P).card =
        ∑ b ∈ Finset.range k, ((Finset.Ico (b * R) (min m ((b + 1) * R))).filter P).card := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hk)]
      by_cases hkm : k * R ≤ m
      · have hle : min m (k * R) = k * R := min_eq_right hkm
        have hle2 : k * R ≤ min m ((k + 1) * R) := le_min hkm (by rw [add_mul, one_mul]; omega)
        rw [hle]
        have hDisj : Disjoint ((Finset.range (k * R)).filter P)
            ((Finset.Ico (k * R) (min m ((k + 1) * R))).filter P) :=
          Finset.disjoint_left.mpr fun j h1 h2 ↦ by
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
        rw [← Finset.card_union_of_disjoint hDisj]
        congr 1; ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨hj, hPj⟩
          by_cases hjk : j < k * R
          · left; exact ⟨hjk, hPj⟩
          · right; exact ⟨⟨by omega, hj⟩, hPj⟩
        · rintro (⟨h1, hPj⟩ | ⟨⟨_, h2⟩, hPj⟩)
          · exact ⟨lt_of_lt_of_le h1 hle2, hPj⟩
          · exact ⟨h2, hPj⟩
      · have h1 : min m (k * R) = m := min_eq_left (by omega)
        have h2 : min m ((k + 1) * R) = m := min_eq_left (by rw [add_mul, one_mul]; omega)
        have hEmpty : Finset.Ico (k * R) m = ∅ := Finset.Ico_eq_empty (by omega)
        rw [h1, h2, hEmpty]; simp
  have hAll := hStep B (le_refl B)
  rw [min_eq_left hm] at hAll
  exact hAll

/-- Sum of block lengths equals `m`. -/
theorem sum_block_lens {m R B : ℕ} (hR : 1 ≤ R) (hm : m ≤ B * R) :
    ∑ b ∈ Finset.range B, (min m ((b + 1) * R) - b * R) = m := by
  have h := card_range_eq_sum_blocks hR hm (fun _ ↦ True)
  simpa [Nat.card_Ico] using h.symm

/-- Logarithmic bound `Nat.clog 2 (m + R) ≤ R + Nat.clog 2 m + 1` for `1 ≤ R`. -/
theorem clog_add_le (m R : ℕ) (hR : 1 ≤ R) :
    Nat.clog 2 (m + R) ≤ R + Nat.clog 2 m + 1 := by
  have hle : m + R ≤ 2 ^ (R + Nat.clog 2 m + 1) := by
    have hm : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by omega) m
    have hRle : R ≤ 2 ^ R := Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < 2))
    have h1 : 2 ^ Nat.clog 2 m ≤ 2 ^ (R + Nat.clog 2 m) := two_pow_le_of_le (by omega)
    have h2 : 2 ^ R ≤ 2 ^ (R + Nat.clog 2 m) := two_pow_le_of_le (by omega)
    rw [pow_succ]; omega
  exact (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mpr hle

end Papers.arxiv_2608_08296
