module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucy Martinez, Doron Zeilberger, "A parking
   function analog of the Schröder numbers", arXiv:2609.28650 (2026-09-23),
   https://arxiv.org/abs/2609.28650. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2609_28650.Defs

import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring

/-!
# The 123-Avoiding Permutation and Parking Enumeration Schemes (`arXiv:2609.28650`)

Formalization of Section 3 of Lucy Martinez and Doron Zeilberger,
*A parking function analog of the Schröder numbers* (`arXiv:2609.28650`): the depth-2 suffix
enumeration scheme for $123$-avoiding permutations and its parking-function extension.

## Main declarations

* `Papers.arxiv_2609_28650.A123`, `A123Last`, `A123Asc`, `A123Desc`, `a123`, `a123Last`,
  `A123_eq_biUnion`, `A123Last_eq_biUnion`, `card_A123Last_one`, `card_A123Last_two`,
  `card_A123Desc`, `nonempty_A123Asc_iff`, `card_A123Asc_one`, `a123Last_base`, `a123Last_rec`,
  `erratum_line236_a123_counterexample`.
* `Papers.arxiv_2609_28650.mem_biSuffixSet1_perm123_iff`, `example_ex1suffix_fin3`,
  `mem_biSuffixNext2_perm123_iff`, `example_table_bisuffixes_fin4`.
* `Papers.arxiv_2609_28650.pk123`, `pk123Suffix1`, `pk123Suffix2`, `pk123_eq_sum`,
  `pk123Suffix1_one_base`, `pk123Suffix1_eq_sum`, `pk123Suffix2_rec_one`,
  `pk123Suffix2_rec_gt_one`, `pk123Suffix2_rec_nat`, `pk123Suffix2_rec_rat`.

## Source correspondence

Corresponds to Section 3 of `main.tex`:
* Section 3.1 (`\label{subsec:123perm}`, lines 212–248): `A123`..`a123Last_rec`,
  `erratum_line236_a123_counterexample`.
* Section 3.2 (lines 250–395): `mem_biSuffixSet1_perm123_iff`, `example_ex1suffix_fin3`,
  `mem_biSuffixNext2_perm123_iff`, `example_table_bisuffixes_fin4`,
  `pk123`..`pk123Suffix2_rec_rat`.

## Formalization Notes

* Line 236 writes $\sum_{h=1}^{n-1} |A_1(n-1,h)| + |A_1(n-1,i-1)|$ with lower index $h = 1$
  instead of $h = i$ (corrected in `\label{prop:123recurrence}` on line 244). Witnessed at
  $n = 3, i = 3$ by `erratum_line236_a123_counterexample`.
* In `\label{lem:lengthtwopairssuffixes}` (lines 323–328), the explicit witness for $r > 1$ is
  omitted and line 326 omits dependence on $s$ (producing only $s = j - 1$).
-/

@[expose] public section

namespace Papers.arxiv_2609_28650

open Combinatorics

section Helpers

private def predAt {m : ℕ} (v₀ y : Fin (m + 1)) (hy : y ≠ v₀) : Fin m :=
  ⟨if y < v₀ then y.val else y.val - 1,
    by have := v₀.isLt; have := y.isLt; have := Fin.val_ne_of_ne hy; split_ifs <;> omega⟩

private lemma succAbove_predAt {m : ℕ} (v₀ y : Fin (m + 1)) (hy : y ≠ v₀) :
    v₀.succAbove (predAt v₀ y hy) = y := by
  dsimp only [predAt]; split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp; exact h))]; rfl
  · have := Fin.val_ne_of_ne hy
    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp; omega))]
    exact Fin.ext (by dsimp; omega)

private lemma predAt_succAbove {m : ℕ} (v₀ : Fin (m + 1)) (x : Fin m) :
    predAt v₀ (v₀.succAbove x) (Fin.succAbove_ne v₀ x) = x := by
  apply Fin.ext; dsimp only [predAt]; by_cases h : x.castSucc < v₀
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, ite_eq_left h]; exact Fin.val_castSucc x
  · have hle : v₀ ≤ x.castSucc := not_lt.mp h
    rw [Fin.succAbove_of_le_castSucc _ _ hle, ite_eq_right
      (not_lt.mpr (hle.trans (Fin.le_of_lt Fin.castSucc_lt_succ))), Fin.val_succ]
    exact Nat.add_sub_cancel _ 1

private def insertEntry {m : ℕ} (τ : Equiv.Perm (Fin m)) (idx v₀ : Fin (m + 1)) :
    Equiv.Perm (Fin (m + 1)) where
  toFun k := if hk : k = idx then v₀ else v₀.succAbove (τ (predAt idx k hk))
  invFun y := if hy : y = v₀ then idx else idx.succAbove (τ.symm (predAt v₀ y hy))
  left_inv k := by
    by_cases hk : k = idx <;> simp [hk, Fin.succAbove_ne, predAt_succAbove, succAbove_predAt]
  right_inv y := by
    by_cases hy : y = v₀ <;> simp [hy, Fin.succAbove_ne, predAt_succAbove, succAbove_predAt]

private lemma insertEntry_apply_self {m : ℕ} (τ : Equiv.Perm (Fin m)) (idx v₀ : Fin (m + 1)) :
    insertEntry τ idx v₀ idx = v₀ := by simp [insertEntry]

private lemma insertEntry_apply_succAbove {m : ℕ} (τ : Equiv.Perm (Fin m))
    (idx v₀ : Fin (m + 1)) (k : Fin m) :
    insertEntry τ idx v₀ (idx.succAbove k) = v₀.succAbove (τ k) := by
  have hne : idx.succAbove k ≠ idx := Fin.succAbove_ne idx k
  change (if hk : idx.succAbove k = idx then v₀ else v₀.succAbove (τ (predAt idx _ hk))) = _
  rw [dite_eq_right hne, predAt_succAbove]

private lemma redPerm_deletePos_insertEntry {m : ℕ} (τ : Equiv.Perm (Fin m))
    (idx v₀ : Fin (m + 1)) : redPerm (deletePos (insertEntry τ idx v₀) idx)
      (deletePos_injective (insertEntry τ idx v₀).injective idx) = τ := by
  symm; refine eq_redPerm_of_isOrderIsomorphic _ fun i j ↦ ?_
  rw [deletePos_apply, deletePos_apply, insertEntry_apply_succAbove, insertEntry_apply_succAbove]
  exact (Fin.succAbove_lt_succAbove_iff (p := v₀)).symm

private lemma insertEntry_redPerm_deletePos {m : ℕ} (π : Equiv.Perm (Fin (m + 1)))
    (idx : Fin (m + 1)) :
    insertEntry (redPerm (deletePos π idx) (deletePos_injective π.injective idx)) idx (π idx) =
      π := by
  ext k; by_cases hk : k = idx
  · subst hk; exact congrArg Fin.val (insertEntry_apply_self _ _ _)
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk; rw [insertEntry_apply_succAbove]
    let τ := redPerm (deletePos π idx) (deletePos_injective π.injective idx)
    have hτ := redPerm_apply_add_one (deletePos π idx) (deletePos_injective π.injective idx) j
    change (τ j).val + 1 = _ at hτ
    rw [wordRed_def, Finset.card_image_of_injective _ (deletePos_injective π.injective idx)] at hτ
    have hcard_lt : (Finset.univ.filter fun t : Fin m ↦ deletePos π idx t < deletePos π idx j).card
        = ((Finset.univ.erase idx).filter fun u : Fin (m + 1) ↦ π u < π (idx.succAbove j)).card :=
      Finset.card_bij (fun t _ ↦ idx.succAbove t) (fun t ht ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨Fin.succAbove_ne idx t, Finset.mem_univ _⟩,
           (Finset.mem_filter.mp ht).2⟩) (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
        fun u hu ↦ by
          obtain ⟨hu_e, hlt⟩ := Finset.mem_filter.mp hu
          obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hu_e).1
          exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    have hIio : (π (idx.succAbove j)).val =
        (Finset.univ.filter fun u : Fin (m + 1) ↦ π u < π (idx.succAbove j)).card := by
      rw [← Fin.card_Iio (π (idx.succAbove j))]
      exact Finset.card_bij (fun v _ ↦ π.symm v)
        (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using Finset.mem_Iio.mp hv⟩)
        (fun _ _ _ _ h ↦ π.symm.injective h)
        (fun u hu ↦ ⟨π u, Finset.mem_Iio.mpr (Finset.mem_filter.mp hu).2, π.symm_apply_apply u⟩)
    rw [← Finset.insert_erase (Finset.mem_univ idx), Finset.filter_insert] at hIio
    change ((π idx).succAbove (τ j)).val = (π (idx.succAbove j)).val
    by_cases hlt : π idx < π (idx.succAbove j)
    · rw [ite_eq_left hlt, Finset.card_insert_of_notMem (by simp)] at hIio
      have htv : (τ j).val = (π (idx.succAbove j)).val - 1 := by omega
      have hlt_v : (π idx).val < (π (idx.succAbove j)).val := hlt
      rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp; omega)), Fin.val_succ]; omega
    · have hgt : (π (idx.succAbove j)).val < (π idx).val := lt_of_le_of_ne (not_lt.mp hlt)
        (Fin.val_ne_of_ne (π.injective.ne (Fin.succAbove_ne idx j)))
      rw [ite_eq_right hlt] at hIio; have htv : (τ j).val = (π (idx.succAbove j)).val := by omega
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by rw [Fin.val_castSucc]; omega))]
      exact htv

private lemma redPerm_deletePos_apply_succAbove {m : ℕ} (π : Equiv.Perm (Fin (m + 1)))
    (idx : Fin (m + 1)) (k : Fin m) :
    (π idx).succAbove (redPerm (deletePos π idx) (deletePos_injective π.injective idx) k) =
      π (idx.succAbove k) := by
  have h := congrFun (congrArg DFunLike.coe (insertEntry_redPerm_deletePos π idx)) (idx.succAbove k)
  simpa [insertEntry_apply_succAbove] using h

private lemma exists_mem_eq_of_not_avoids_insertEntry {m : ℕ} {τ : Equiv.Perm (Fin m)}
    (hτ : τ.AvoidsPattern PatternPerm.perm123) (idx v₀ : Fin (m + 1))
    (hnot : ¬ (insertEntry τ idx v₀).AvoidsPattern PatternPerm.perm123) :
    ∃ a b c : Fin (m + 1), a < b ∧ b < c ∧ insertEntry τ idx v₀ a < insertEntry τ idx v₀ b ∧
      insertEntry τ idx v₀ b < insertEntry τ idx v₀ c ∧ (a = idx ∨ b = idx ∨ c = idx) := by
  rw [Equiv.Perm.avoidsPattern_perm123_iff] at hτ hnot; push Not at hnot
  obtain ⟨a, b, c, hab, hbc, h1, h2⟩ := hnot; refine ⟨a, b, c, hab, hbc, h1, h2, ?_⟩
  by_contra hnone; push Not at hnone
  obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq hnone.1; obtain ⟨b', rfl⟩ :=
    Fin.exists_succAbove_eq hnone.2.1; obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hnone.2.2
  simp only [insertEntry_apply_succAbove, Fin.succAbove_lt_succAbove_iff] at h1 h2
  exact hτ a' b' c' (Fin.succAbove_lt_succAbove_iff.mp hab)
    (Fin.succAbove_lt_succAbove_iff.mp hbc) ⟨h1, h2⟩

private lemma last_eq_of_mem_or {n : ℕ} {a b c : Fin (n + 1)} (hab : a < b) (hbc : b < c)
    (h : a = Fin.last n ∨ b = Fin.last n ∨ c = Fin.last n) : c = Fin.last n := by
  rcases h with rfl | rfl | rfl <;> [exact absurd (hab.trans (hbc.trans_le (Fin.le_last c)))
    (lt_irrefl _); exact absurd (hbc.trans_le (Fin.le_last c)) (lt_irrefl _); rfl]

private lemma avoidsPattern_perm123_insertEntry_last_of_le_one {m : ℕ} {τ : Equiv.Perm (Fin m)}
    (hτ : τ.AvoidsPattern PatternPerm.perm123) {v₀ : Fin (m + 1)} (hv : v₀.val ≤ 1) :
    (insertEntry τ (Fin.last m) v₀).AvoidsPattern PatternPerm.perm123 := by
  by_contra hnot; obtain ⟨a, b, c, hab, hbc, h1, h2, hmem⟩ :=
    exists_mem_eq_of_not_avoids_insertEntry hτ (Fin.last m) v₀ hnot
  obtain rfl := last_eq_of_mem_or hab hbc hmem; rw [insertEntry_apply_self] at h2
  have : (insertEntry τ (Fin.last m) v₀ a).val < (insertEntry τ (Fin.last m) v₀ b).val := h1
  have : (insertEntry τ (Fin.last m) v₀ b).val < v₀.val := h2; omega

private lemma avoidsPattern_perm123_insertEntry_last_of_le_last {k : ℕ}
    {τ : Equiv.Perm (Fin (k + 1))} (hτ : τ.AvoidsPattern PatternPerm.perm123)
    {v₀ : Fin (k + 2)} (hv : v₀ ≤ (τ (Fin.last k)).castSucc) :
    (insertEntry τ (Fin.last (k + 1)) v₀).AvoidsPattern PatternPerm.perm123 := by
  by_contra hnot; obtain ⟨a, b, c, hab, hbc, h1, h2, hmem⟩ :=
    exists_mem_eq_of_not_avoids_insertEntry hτ (Fin.last (k + 1)) v₀ hnot
  obtain rfl := last_eq_of_mem_or hab hbc hmem; rw [insertEntry_apply_self] at h2
  obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hbc.ne
  obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq (hab.trans hbc).ne
  simp only [insertEntry_apply_succAbove, Fin.succAbove_lt_succAbove_iff] at h1
  rw [insertEntry_apply_succAbove] at h2; rcases eq_or_lt_of_le (Fin.le_last b') with rfl | hb_lt
  · rw [Fin.succAbove_of_le_castSucc _ _ hv] at h2
    exact not_lt_of_ge (hv.trans (Fin.le_of_lt Fin.castSucc_lt_succ)) h2
  · have hlast_gt : v₀ < v₀.succAbove (τ (Fin.last k)) := by
      rw [Fin.succAbove_of_le_castSucc _ _ hv]; exact lt_of_le_of_lt hv Fin.castSucc_lt_succ
    exact (Equiv.Perm.avoidsPattern_perm123_iff τ).mp hτ a' b' (Fin.last k)
      (Fin.succAbove_lt_succAbove_iff.mp hab) hb_lt
      ⟨h1, (Fin.succAbove_lt_succAbove_iff (p := v₀)).mp (h2.trans hlast_gt)⟩

private lemma avoidsPattern_perm123_insertEntry_penultimate_zero {k : ℕ}
    {τ : Equiv.Perm (Fin (k + 1))} (hτ : τ.AvoidsPattern PatternPerm.perm123) :
    (insertEntry τ (Fin.last k).castSucc 0).AvoidsPattern PatternPerm.perm123 := by
  by_contra hnot; obtain ⟨a, b, c, hab, hbc, h1, h2, hmem⟩ :=
    exists_mem_eq_of_not_avoids_insertEntry hτ (Fin.last k).castSucc 0 hnot
  rcases hmem with rfl | rfl | rfl
  · have : ((Fin.last k).castSucc : Fin (k + 2)).val = k := rfl
    have : ((Fin.last k).castSucc : Fin (k + 2)).val < b.val := hab
    have : b.val < c.val := hbc; have : c.val < k + 2 := c.isLt; omega
  · rw [insertEntry_apply_self] at h1; exact not_lt_zero h1
  · rw [insertEntry_apply_self] at h2; exact not_lt_zero h2

private lemma sum_eq_of_deletePos_insertEntry {m : ℕ} (idx v₀ : Fin (m + 1))
    {S₁ : Finset (Equiv.Perm (Fin (m + 1)))} {S₀ : Finset (Equiv.Perm (Fin m))}
    {f : Equiv.Perm (Fin (m + 1)) → ℕ} {g : Equiv.Perm (Fin m) → ℕ}
    (h1 : ∀ π ∈ S₁, π idx = v₀ ∧
      redPerm (deletePos π idx) (deletePos_injective π.injective idx) ∈ S₀)
    (h0 : ∀ τ ∈ S₀, insertEntry τ idx v₀ ∈ S₁) (hfg : ∀ π ∈ S₁,
      f π = g (redPerm (deletePos π idx) (deletePos_injective π.injective idx))) :
    ∑ π ∈ S₁, f π = ∑ τ ∈ S₀, g τ := by
  refine Finset.sum_bij (fun π _ ↦ redPerm (deletePos π idx) (deletePos_injective π.injective idx))
    (fun π hπ ↦ (h1 π hπ).2) (fun π₁ hπ₁ π₂ hπ₂ heq ↦ ?_)
    (fun τ hτ ↦ ⟨insertEntry τ idx v₀, h0 τ hτ, redPerm_deletePos_insertEntry τ idx v₀⟩) hfg
  have h1' := insertEntry_redPerm_deletePos π₁ idx
  rw [(h1 π₁ hπ₁).1, heq, ← (h1 π₂ hπ₂).1] at h1'
  exact h1'.symm.trans (insertEntry_redPerm_deletePos π₂ idx)

private lemma card_eq_of_deletePos_insertEntry {m : ℕ} (idx v₀ : Fin (m + 1))
    {S₁ : Finset (Equiv.Perm (Fin (m + 1)))} {S₀ : Finset (Equiv.Perm (Fin m))}
    (h1 : ∀ π ∈ S₁, π idx = v₀ ∧
      redPerm (deletePos π idx) (deletePos_injective π.injective idx) ∈ S₀)
    (h0 : ∀ τ ∈ S₀, insertEntry τ idx v₀ ∈ S₁) : S₁.card = S₀.card := by
  simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
    sum_eq_of_deletePos_insertEntry idx v₀ (f := fun _ ↦ 1) (g := fun _ ↦ 1) h1 h0 (fun _ _ ↦ rfl)

private def block4Perm (n i r : ℕ) (h1 : 1 ≤ r) (hri : r ≤ i)
    (hin : i ≤ n - 1 ∨ (i = n ∧ r = n)) : Equiv.Perm (Fin n) where
  toFun k := ⟨if k.val < i - r then i - 2 - k.val else if k.val < n - r then
    n - 1 - (k.val - (i - r)) else if k.val < n - 1 then n - 2 - k.val else i - 1,
    by have hk := k.isLt; rcases hin with h | ⟨rfl, rfl⟩ <;> split_ifs <;> omega⟩
  invFun v := ⟨if v.val < r - 1 then n - 2 - v.val else if v.val < i - 1 then i - 2 - v.val
    else if v.val = i - 1 then n - 1 else (i - r) + (n - 1 - v.val),
    by have hv := v.isLt; rcases hin with h | ⟨rfl, rfl⟩ <;> split_ifs <;> omega⟩
  left_inv k := Fin.ext (by
    have hk := k.isLt; dsimp; rcases hin with h | ⟨rfl, rfl⟩ <;> split_ifs <;> omega)
  right_inv v := Fin.ext (by
    have hv := v.isLt; dsimp; rcases hin with h | ⟨rfl, rfl⟩ <;> split_ifs <;> omega)

private lemma block4Perm_last (n i r : ℕ) (h1 : 1 ≤ r) (hri : r ≤ i)
    (hin : i ≤ n - 1 ∨ (i = n ∧ r = n)) :
    block4Perm n i r h1 hri hin ⟨n - 1, by omega⟩ = ⟨i - 1, by omega⟩ :=
  Fin.ext (by dsimp [block4Perm]; rcases hin with h | ⟨rfl, rfl⟩ <;> split_ifs <;> omega)

private lemma block4Perm_avoids_perm123 (n i r : ℕ) (h1 : 1 ≤ r) (hri : r ≤ i)
    (hin : i ≤ n - 1 ∨ (i = n ∧ r = n)) :
    (block4Perm n i r h1 hri hin).AvoidsPattern PatternPerm.perm123 := by
  refine (Equiv.Perm.avoidsPattern_perm123_iff _).mpr fun a b c hab hbc ⟨h1', h2'⟩ ↦ ?_
  have : a.val < b.val := hab; have : b.val < c.val := hbc; have := c.isLt
  have hlt1 : (block4Perm n i r h1 hri hin a).val < (block4Perm n i r h1 hri hin b).val := h1'
  have hlt2 : (block4Perm n i r h1 hri hin b).val < (block4Perm n i r h1 hri hin c).val := h2'
  dsimp [block4Perm] at hlt1 hlt2
  rcases hin with h | ⟨rfl, rfl⟩ <;> split_ifs at hlt1 hlt2 <;> omega

private lemma parkingTable_block4Perm_last (n i r : ℕ) (h1 : 1 ≤ r) (hri : r ≤ i)
    (hin : i ≤ n - 1 ∨ (i = n ∧ r = n)) :
    parkingTable (block4Perm n i r h1 hri hin) ⟨n - 1, by omega⟩ = r := by
  refine (parkingTable_eq_iff (block4Perm n i r h1 hri hin) ⟨n - 1, by omega⟩ r).mpr
    ⟨h1, by dsimp; rcases hin with h | ⟨rfl, rfl⟩ <;> omega, fun j hlo hhi ↦ ?_, fun hlt ↦ ?_⟩
  · change (block4Perm n i r h1 hri hin j).val ≤ (block4Perm n i r h1 hri hin ⟨n - 1, by omega⟩).val
    dsimp [block4Perm] at hlo hhi ⊢; rcases hin with h | ⟨rfl, rfl⟩ <;> split_ifs <;> omega
  · change (block4Perm n i r h1 hri hin ⟨n - 1, by omega⟩).val <
      (block4Perm n i r h1 hri hin ⟨n - 1 - r, by omega⟩).val
    dsimp [block4Perm]; rcases hin with h | ⟨rfl, rfl⟩ <;> split_ifs <;> omega

end Helpers

/-! ### 1. The 123-avoiding permutation scheme (Section 3.1) -/

section PermScheme123

/-- The finset `A(n) = Av_n(123)` of `123`-avoiding permutations of length `n`. -/
def A123 (n : ℕ) : Finset (Equiv.Perm (Fin n)) := avPerm n {PatternPerm.perm123}
/-- Definitional unfolding of `Papers.arxiv_2609_28650.A123`. -/
theorem A123_def (n : ℕ) : A123 n = avPerm n {PatternPerm.perm123} := rfl
/-- Membership characterization for `A123 n`. -/
theorem mem_A123 {n : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ A123 n ↔ π.AvoidsPattern PatternPerm.perm123 := by rw [A123_def, mem_avPerm_singleton]

/-- The finset `A_1(n, i)` of permutations in `A123 n` ending with `i` (1-indexed). -/
def A123Last (n i : ℕ) : Finset (Equiv.Perm (Fin n)) := if hn : 0 < n then
  (A123 n).filter fun π ↦ (π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val + 1 = i else ∅
/-- Definitional unfolding of `Papers.arxiv_2609_28650.A123Last`. -/
theorem A123Last_def (n i : ℕ) : A123Last n i = if hn : 0 < n then
    (A123 n).filter fun π ↦ (π ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val + 1 = i else ∅ := rfl
/-- Membership characterization for `A123Last n i` when `1 ≤ n`. -/
theorem mem_A123Last_iff {n i : ℕ} (hn : 1 ≤ n) {π : Equiv.Perm (Fin n)} :
    π ∈ A123Last n i ↔ π ∈ A123 n ∧ (π ⟨n - 1, by omega⟩).val + 1 = i := by
  rw [A123Last_def, dite_eq_left (by omega : 0 < n), Finset.mem_filter]

/-- The finset `A_{12}(n, j, i)` of permutations in `A123 n` ending with `j, i` (`j < i`). -/
def A123Asc (n j i : ℕ) : Finset (Equiv.Perm (Fin n)) := if hn : 1 < n then (A123 n).filter fun π ↦
  (π ⟨n - 2, by omega⟩).val + 1 = j ∧ (π ⟨n - 1, by omega⟩).val + 1 = i ∧ j < i else ∅
/-- Definitional unfolding of `Papers.arxiv_2609_28650.A123Asc`. -/
theorem A123Asc_def (n j i : ℕ) : A123Asc n j i = if hn : 1 < n then (A123 n).filter fun π ↦
    (π ⟨n - 2, by omega⟩).val + 1 = j ∧ (π ⟨n - 1, by omega⟩).val + 1 = i ∧ j < i else ∅ := rfl
/-- Membership characterization for `A123Asc n j i` when `2 ≤ n`. -/
theorem mem_A123Asc_iff {n j i : ℕ} (hn : 2 ≤ n) {π : Equiv.Perm (Fin n)} :
    π ∈ A123Asc n j i ↔ π ∈ A123 n ∧ (π ⟨n - 2, by omega⟩).val + 1 = j ∧
      (π ⟨n - 1, by omega⟩).val + 1 = i ∧ j < i := by
  rw [A123Asc_def, dite_eq_left (by omega : 1 < n), Finset.mem_filter]

/-- The finset `A_{21}(n, h, i)` of permutations in `A123 n` ending with `h, i` (`i < h`). -/
def A123Desc (n h i : ℕ) : Finset (Equiv.Perm (Fin n)) := if hn : 1 < n then (A123 n).filter
  fun π ↦ (π ⟨n - 2, by omega⟩).val + 1 = h ∧ (π ⟨n - 1, by omega⟩).val + 1 = i ∧ i < h else ∅
/-- Definitional unfolding of `Papers.arxiv_2609_28650.A123Desc`. -/
theorem A123Desc_def (n h i : ℕ) : A123Desc n h i = if hn : 1 < n then (A123 n).filter fun π ↦
    (π ⟨n - 2, by omega⟩).val + 1 = h ∧ (π ⟨n - 1, by omega⟩).val + 1 = i ∧ i < h else ∅ := rfl
/-- Membership characterization for `A123Desc n h i` when `2 ≤ n`. -/
theorem mem_A123Desc_iff {n h i : ℕ} (hn : 2 ≤ n) {π : Equiv.Perm (Fin n)} :
    π ∈ A123Desc n h i ↔ π ∈ A123 n ∧ (π ⟨n - 2, by omega⟩).val + 1 = h ∧
      (π ⟨n - 1, by omega⟩).val + 1 = i ∧ i < h := by
  rw [A123Desc_def, dite_eq_left (by omega : 1 < n), Finset.mem_filter]

/-- The number `a(n) = |Av_n(123)|` of `123`-avoiding permutations of length `n`. -/
def a123 (n : ℕ) : ℕ := (A123 n).card
/-- Definitional unfolding of `Papers.arxiv_2609_28650.a123`. -/
theorem a123_def (n : ℕ) : a123 n = (A123 n).card := rfl
/-- The number `a(n, i) = |A_1(n, i)|` of `123`-avoiding permutations ending with `i`. -/
def a123Last (n i : ℕ) : ℕ := (A123Last n i).card
/-- Definitional unfolding of `Papers.arxiv_2609_28650.a123Last`. -/
theorem a123Last_def (n i : ℕ) : a123Last n i = (A123Last n i).card := rfl

/-- Disjoint partition `A(n) = ⋃_{i=1}^n A_1(n, i)` for `1 ≤ n`. -/
theorem A123_eq_biUnion {n : ℕ} (hn : 1 ≤ n) :
    A123 n = (Finset.Icc 1 n).biUnion (A123Last n) := by
  ext π; simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_A123Last_iff hn]
  exact ⟨fun h ↦ ⟨(π ⟨n - 1, by omega⟩).val + 1, ⟨by omega, (π ⟨n - 1, by omega⟩).isLt⟩, h, rfl⟩,
    fun ⟨_, _, h, _⟩ ↦ h⟩

/-- Sum identity `a(n) = ∑_{i=1}^n a(n, i)` for `1 ≤ n`. -/
theorem a123_eq_sum {n : ℕ} (hn : 1 ≤ n) : a123 n = ∑ i ∈ Finset.Icc 1 n, a123Last n i := by
  rw [a123_def, A123_eq_biUnion hn, Finset.card_biUnion]; · rfl
  · intro i _ j _ hij; refine Finset.disjoint_left.mpr fun π h1 h2 ↦ hij ?_
    rw [mem_A123Last_iff hn] at h1 h2; exact h1.2.symm.trans h2.2

/-- Disjoint decomposition of `A_1(n, i)` into `A_{12}(n, j, i)` (`1 ≤ j < i`) and
`A_{21}(n, h, i)` (`i < h ≤ n`) for `2 ≤ n`. -/
theorem A123Last_eq_biUnion {n i : ℕ} (hn : 2 ≤ n) :
    A123Last n i = ((Finset.Icc 1 (i - 1)).biUnion fun j ↦ A123Asc n j i) ∪
        ((Finset.Icc (i + 1) n).biUnion fun h ↦ A123Desc n h i) := by
  ext π; simp only [mem_A123Last_iff (by omega : 1 ≤ n), Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_Icc, mem_A123Asc_iff hn, mem_A123Desc_iff hn]
  constructor
  · rintro ⟨hπ, hlast⟩; let v := (π ⟨n - 2, by omega⟩).val + 1
    have hne : v ≠ i := fun heq ↦ by
      have hidx := congrArg Fin.val (π.injective (Fin.ext (by omega :
        (π ⟨n - 2, by omega⟩).val = (π ⟨n - 1, by omega⟩).val))); dsimp at hidx; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨v, ⟨by omega, by omega⟩, hπ, rfl, hlast, hlt⟩
    · exact Or.inr ⟨v, ⟨by omega, (π ⟨n - 2, by omega⟩).isLt⟩, hπ, rfl, hlast, hgt⟩
  · rintro (⟨_, _, hπ, _, hlast, _⟩ | ⟨_, _, hπ, _, hlast, _⟩) <;> exact ⟨hπ, hlast⟩

private lemma card_A123Last_of_le_two {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2) (hin : i ≤ n) :
    (A123Last n i).card = a123 (n - 1) := by
  rcases Nat.exists_eq_add_of_le' (hi1.trans hin) with ⟨m, rfl⟩
  rw [a123_def, Nat.add_sub_cancel]; let v₀ : Fin (m + 1) := ⟨i - 1, by omega⟩
  refine card_eq_of_deletePos_insertEntry (Fin.last m) v₀ (fun π hπ ↦ ?_) (fun τ hτ ↦ ?_)
  · rw [mem_A123Last_iff (Nat.succ_pos m)] at hπ
    refine ⟨Fin.ext ?_, A123_def m ▸ redPerm_deletePos_mem_avPerm (A123_def (m + 1) ▸ hπ.1) _⟩
    have h := hπ.2; rw [show (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m from rfl] at h
    dsimp [v₀]; omega
  · rw [mem_A123Last_iff (Nat.succ_pos m), mem_A123]; rw [mem_A123] at hτ
    refine ⟨avoidsPattern_perm123_insertEntry_last_of_le_one hτ (by dsimp [v₀]; omega), ?_⟩
    rw [show (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m from rfl, insertEntry_apply_self]
    dsimp [v₀]; omega

/-- For `1 ≤ n`, removing the trailing `1` gives a bijection `A_1(n, 1) ≃ A(n - 1)`. -/
theorem card_A123Last_one {n : ℕ} (hn : 1 ≤ n) : (A123Last n 1).card = a123 (n - 1) :=
  card_A123Last_of_le_two le_rfl (by omega) hn
/-- For `2 ≤ n`, removing the trailing `2` gives a bijection `A_1(n, 2) ≃ A(n - 1)`. -/
theorem card_A123Last_two {n : ℕ} (hn : 2 ≤ n) : (A123Last n 2).card = a123 (n - 1) :=
  card_A123Last_of_le_two (by omega) le_rfl hn

private lemma parkingTable_redPerm_deletePos_last {m : ℕ} (π : Equiv.Perm (Fin (m + 2)))
    (i : Fin (m + 1)) : parkingTable (redPerm (deletePos π (Fin.last (m + 1)))
      (deletePos_injective π.injective (Fin.last (m + 1)))) i = parkingTable π i.castSucc :=
  parkingTable_redPerm_subword_of_prefix le_rfl (Nat.le_succ (m + 1)) π
    (Fin.succAboveOrderEmb (Fin.last (m + 1)))
    (fun t ↦ by change ((Fin.last (m + 1)).succAbove t).val = t.val; simp [Fin.succAbove_last]) i

private lemma parkingTable_last_deletePos_penultimate_zero {k : ℕ}
    (π : Equiv.Perm (Fin (k + 2))) (hpen : π (Fin.last k).castSucc = 0) :
    2 ≤ parkingTable π (Fin.last (k + 1)) ∧ parkingTable (redPerm (deletePos π
      (Fin.last k).castSucc) (deletePos_injective π.injective (Fin.last k).castSucc))
      (Fin.last k) + 1 = parkingTable π (Fin.last (k + 1)) := by
  let idx : Fin (k + 2) := (Fin.last k).castSucc
  let τ := redPerm (deletePos π idx) (deletePos_injective π.injective idx)
  let r := parkingTable π (Fin.last (k + 1))
  have hr2 : 2 ≤ r := by
    by_contra hlt; have hr1 : r = 1 := by have := one_le_parkingTable π (Fin.last (k + 1)); omega
    have hlt_p := ((parkingTable_eq_iff π (Fin.last (k + 1)) r).mp rfl).2.2.2 (by simp [hr1])
    rw [show (⟨(Fin.last (k + 1)).val - r, by omega⟩ : Fin (k + 2)) = idx from
      Fin.ext (by dsimp [idx]; omega), hpen] at hlt_p; exact not_lt_zero hlt_p
  refine ⟨hr2, ?_⟩; have hpi := (parkingTable_eq_iff π (Fin.last (k + 1)) r).mp rfl
  have hr_le : r ≤ k + 2 := parkingTable_le π (Fin.last (k + 1))
  have hτ : parkingTable τ (Fin.last k) = r - 1 := by
    rw [parkingTable_redPerm_eq]
    refine (parkingRunLength_eq_iff (deletePos π idx) (Fin.last k) (r - 1)).mpr
      ⟨by omega, by dsimp; omega, fun j hlo hhi ↦ ?_, fun hlt ↦ ?_⟩
    · rw [deletePos_apply, deletePos_apply, show idx.succAbove (Fin.last k) = Fin.last (k + 1) from
        (Fin.succAbove_of_le_castSucc _ _ le_rfl).trans (Fin.succ_last k)]
      by_cases hj : j = Fin.last k
      · subst hj; rw [Fin.succAbove_of_le_castSucc _ _ le_rfl, Fin.succ_last]
      · have hj_lt : j.val < k :=
          lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h ↦ hj (Fin.ext h))
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [idx]; exact hj_lt))]
        exact hpi.2.2.1 j.castSucc (by dsimp at hlo ⊢; omega) (by change j.val ≤ k + 1; omega)
    · have hgt := hpi.2.2.2 (by dsimp at hlt ⊢; omega)
      have hj_eq : idx.succAbove ⟨(Fin.last k).val - (r - 1), by dsimp; omega⟩ =
          ⟨(Fin.last (k + 1)).val - r, by omega⟩ := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [idx]; omega))]
        exact Fin.ext (by dsimp; omega)
      rw [deletePos_apply, deletePos_apply, show idx.succAbove (Fin.last k) = Fin.last (k + 1) from
        (Fin.succAbove_of_le_castSucc _ _ le_rfl).trans (Fin.succ_last k), hj_eq]; exact hgt
  change parkingTable τ (Fin.last k) + 1 = r; omega

private lemma A123Desc_insert_step {m i h : ℕ} (hi1 : 1 ≤ i) (hih : i < h) (hh : h ≤ m + 2) :
    (∀ π ∈ A123Desc (m + 2) h i, π (Fin.last (m + 1)) = ⟨i - 1, by omega⟩ ∧
      redPerm (deletePos π (Fin.last (m + 1)))
        (deletePos_injective π.injective (Fin.last (m + 1))) ∈ A123Last (m + 1) (h - 1) ∧
      parkingTable (redPerm (deletePos π (Fin.last (m + 1)))
        (deletePos_injective π.injective (Fin.last (m + 1)))) (Fin.last m) =
        parkingTable π ⟨m, by omega⟩ ∧ parkingTable π (Fin.last (m + 1)) = 1) ∧
    (∀ τ ∈ A123Last (m + 1) (h - 1), let π := insertEntry τ (Fin.last (m + 1)) ⟨i - 1, by omega⟩
      π ∈ A123Desc (m + 2) h i ∧ parkingTable π ⟨m, by omega⟩ = parkingTable τ (Fin.last m) ∧
      parkingTable π (Fin.last (m + 1)) = 1) := by
  let idx : Fin (m + 2) := Fin.last (m + 1); let v₀ : Fin (m + 2) := ⟨i - 1, by omega⟩
  constructor
  · intro π hπ; rw [mem_A123Desc_iff (by omega)] at hπ
    have hp1 : (π ⟨m, by omega⟩).val + 1 = h := hπ.2.1; have hp2 : (π idx).val + 1 = i := hπ.2.2.1
    have hidx : π idx = v₀ := Fin.ext (by dsimp [v₀]; omega)
    refine ⟨hidx, (mem_A123Last_iff (by omega)).mpr ⟨A123_def (m + 1) ▸
      redPerm_deletePos_mem_avPerm (A123_def (m + 2) ▸ hπ.1) idx, ?_⟩,
      parkingTable_redPerm_deletePos_last π (Fin.last m), ?_⟩
    · have hsuc := congrArg Fin.val (redPerm_deletePos_apply_succAbove π idx (Fin.last m))
      rw [hidx, Fin.succAbove_last] at hsuc
      change (v₀.succAbove _).val = (π ⟨m, by omega⟩).val at hsuc
      change (redPerm (deletePos π idx) (deletePos_injective π.injective idx)
        (Fin.last m)).val + 1 = h - 1
      by_cases hlt : (redPerm (deletePos π idx) (deletePos_injective π.injective idx)
          (Fin.last m)).castSucc < v₀
      · rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.val_castSucc] at hsuc
        rw [Fin.lt_def, Fin.val_castSucc] at hlt; dsimp [v₀] at hlt; omega
      · have hle := not_lt.mp hlt; rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.val_succ] at hsuc
        rw [Fin.le_def, Fin.val_castSucc] at hle; dsimp [v₀] at hle; omega
    · rw [parkingTable_def]; refine parkingRunLength_eq_one_of_lt (j := ⟨m, by omega⟩) rfl
        (Fin.lt_def.mpr ?_); change (π idx).val < (π ⟨m, by omega⟩).val; omega
  · intro τ hτ; dsimp only; rw [mem_A123Last_iff (by omega), mem_A123] at hτ
    have hτ_last : (τ (Fin.last m)).val + 1 = h - 1 := hτ.2
    have hv_le : v₀ ≤ (τ (Fin.last m)).castSucc :=
      Fin.le_def.mpr (by rw [Fin.val_castSucc]; dsimp [v₀]; omega)
    have h21 : insertEntry τ idx v₀ ∈ A123Desc (m + 2) h i := by
      rw [mem_A123Desc_iff (by omega), mem_A123]
      refine ⟨avoidsPattern_perm123_insertEntry_last_of_le_last hτ.1 hv_le, ?_, ?_, hih⟩
      · rw [show (⟨m + 2 - 2, by omega⟩ : Fin (m + 2)) = idx.succAbove (Fin.last m) from
          Fin.ext (by simp [idx, Fin.succAbove_last]), insertEntry_apply_succAbove,
          Fin.succAbove_of_le_castSucc _ _ hv_le, Fin.val_succ]; omega
      · rw [show (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = idx from rfl, insertEntry_apply_self]
        dsimp [v₀]; omega
    refine ⟨h21, ?_, ?_⟩
    · have hpt := parkingTable_redPerm_deletePos_last (insertEntry τ idx v₀) (Fin.last m)
      rw [redPerm_deletePos_insertEntry] at hpt; exact hpt.symm
    · have h21' := (mem_A123Desc_iff (by omega)).mp h21
      rw [parkingTable_def]; refine parkingRunLength_eq_one_of_lt (j := ⟨m, by omega⟩) rfl
        (Fin.lt_def.mpr ?_)
      have h1 : (insertEntry τ idx v₀ ⟨m, by omega⟩).val + 1 = h := h21'.2.1
      have h2 : (insertEntry τ idx v₀ idx).val + 1 = i := h21'.2.2.1
      change (insertEntry τ idx v₀ idx).val < (insertEntry τ idx v₀ ⟨m, by omega⟩).val; omega

/-- For `2 ≤ n` and `1 ≤ i < h ≤ n`, deleting `i` maps `A_{21}(n, h, i)` bijectively onto
`A_1(n - 1, h - 1)`. -/
theorem card_A123Desc {n h i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hih : i < h) (hh : h ≤ n) :
    (A123Desc n h i).card = a123Last (n - 1) (h - 1) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  rw [show m + 2 - 1 = m + 1 from rfl, a123Last_def]
  have hstep := A123Desc_insert_step (m := m) hi1 hih hh
  exact card_eq_of_deletePos_insertEntry (Fin.last (m + 1)) ⟨i - 1, by omega⟩
    (fun π hπ ↦ ⟨(hstep.1 π hπ).1, (hstep.1 π hπ).2.1⟩) (fun τ hτ ↦ (hstep.2 τ hτ).1)

private lemma A123Asc_insert_step {m i : ℕ} (hi1 : 1 < i) :
    (∀ π ∈ A123Asc (m + 2) 1 i, π (Fin.last m).castSucc = 0 ∧
      redPerm (deletePos π (Fin.last m).castSucc)
        (deletePos_injective π.injective (Fin.last m).castSucc) ∈ A123Last (m + 1) (i - 1) ∧
      parkingTable π (Fin.last m).castSucc = 1 ∧
      parkingTable (redPerm (deletePos π (Fin.last m).castSucc)
        (deletePos_injective π.injective (Fin.last m).castSucc)) (Fin.last m) + 1 =
        parkingTable π (Fin.last (m + 1))) ∧
    (∀ τ ∈ A123Last (m + 1) (i - 1), let π := insertEntry τ (Fin.last m).castSucc 0
      π ∈ A123Asc (m + 2) 1 i ∧ parkingTable π (Fin.last m).castSucc = 1 ∧
      parkingTable τ (Fin.last m) + 1 = parkingTable π (Fin.last (m + 1))) := by
  let idx : Fin (m + 2) := (Fin.last m).castSucc
  constructor
  · intro π hπ; rw [mem_A123Asc_iff (by omega)] at hπ
    have hp1 : (π idx).val + 1 = 1 := hπ.2.1
    have hp2 : (π (Fin.last (m + 1))).val + 1 = i := hπ.2.2.1
    have hidx : π idx = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    have hp_idx : parkingTable π idx = 1 := by
      have := one_le_parkingTable π idx; have hle := parkingTable_le_val_add_one π idx
      rw [hidx, Fin.val_zero] at hle; omega
    refine ⟨hidx, (mem_A123Last_iff (by omega)).mpr ⟨A123_def (m + 1) ▸
      redPerm_deletePos_mem_avPerm (A123_def (m + 2) ▸ hπ.1) idx, ?_⟩,
      hp_idx, (parkingTable_last_deletePos_penultimate_zero π hidx).2⟩
    have hsuc := congrArg Fin.val (redPerm_deletePos_apply_succAbove π idx (Fin.last m))
    rw [hidx, Fin.succAbove_of_le_castSucc _ _ (Fin.zero_le _),
      Fin.succAbove_of_le_castSucc _ _ le_rfl,
      show (Fin.last m).succ = Fin.last (m + 1) from rfl, Fin.val_succ] at hsuc
    change (redPerm (deletePos π idx) (deletePos_injective π.injective idx)
      (Fin.last m)).val + 1 = i - 1; omega
  · intro τ hτ; dsimp only; rw [mem_A123Last_iff (by omega), mem_A123] at hτ
    have hτ_last : (τ (Fin.last m)).val + 1 = i - 1 := hτ.2
    have h12 : insertEntry τ idx 0 ∈ A123Asc (m + 2) 1 i := by
      rw [mem_A123Asc_iff (by omega), mem_A123]
      refine ⟨avoidsPattern_perm123_insertEntry_penultimate_zero hτ.1, ?_, ?_, hi1⟩
      · rw [show (⟨m + 2 - 2, by omega⟩ : Fin (m + 2)) = idx from rfl, insertEntry_apply_self]; rfl
      · rw [show (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = idx.succAbove (Fin.last m) from
          Fin.ext (by rw [Fin.succAbove_of_le_castSucc _ _ le_rfl]; rfl),
          insertEntry_apply_succAbove, Fin.succAbove_of_le_castSucc _ _ (Fin.zero_le _),
          Fin.val_succ]; omega
    have hp_idx : parkingTable (insertEntry τ idx 0) idx = 1 := by
      have := one_le_parkingTable (insertEntry τ idx 0) idx
      have hle := parkingTable_le_val_add_one (insertEntry τ idx 0) idx
      rw [insertEntry_apply_self, Fin.val_zero] at hle; omega
    have hpt := (parkingTable_last_deletePos_penultimate_zero (insertEntry τ idx 0)
      (insertEntry_apply_self τ idx 0)).2
    rw [redPerm_deletePos_insertEntry] at hpt; exact ⟨h12, hp_idx, hpt⟩

/-- For `2 ≤ n` and `1 < i`, deleting `1` maps `A_{12}(n, 1, i)` bijectively onto
`A_1(n - 1, i - 1)`. -/
theorem card_A123Asc_one {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 < i) :
    (A123Asc n 1 i).card = a123Last (n - 1) (i - 1) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  rw [show m + 2 - 1 = m + 1 from rfl, a123Last_def]
  have hstep := A123Asc_insert_step (m := m) hi1
  exact card_eq_of_deletePos_insertEntry (Fin.last m).castSucc 0
    (fun π hπ ↦ ⟨(hstep.1 π hπ).1, (hstep.1 π hπ).2.1⟩) (fun τ hτ ↦ (hstep.2 τ hτ).1)

/-- Gap-vector condition for `A_{12}(n, j, i)`: for `2 ≤ n` and `1 ≤ j < i ≤ n`,
`A_{12}(n, j, i)` is nonempty if and only if `j = 1`. -/
theorem nonempty_A123Asc_iff {n j i : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hji : j < i)
    (hin : i ≤ n) : (A123Asc n j i).Nonempty ↔ j = 1 := by
  constructor
  · rintro ⟨π, hπ⟩; rw [mem_A123Asc_iff hn] at hπ; by_contra hjne; let z : Fin n := ⟨0, by omega⟩
    have h0_lt : π.symm z < ⟨n - 2, by omega⟩ := by
      have h1 : π.symm z ≠ ⟨n - 2, by omega⟩ := fun h ↦ by
        have := congrArg (fun x ↦ (π x).val) h; rw [π.apply_symm_apply] at this; dsimp [z] at this
        omega
      have h2 : π.symm z ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
        have := congrArg (fun x ↦ (π x).val) h; rw [π.apply_symm_apply] at this; dsimp [z] at this
        omega
      have := (π.symm z).isLt; have := Fin.val_ne_of_ne h1; have := Fin.val_ne_of_ne h2
      exact Fin.lt_def.mpr (by dsimp at *; omega)
    exact (Equiv.Perm.avoidsPattern_perm123_iff π).mp (mem_A123.mp hπ.1)
      (π.symm z) ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ h0_lt (Fin.lt_def.mpr (by dsimp; omega))
      ⟨by rw [π.apply_symm_apply]; exact Fin.lt_def.mpr (by dsimp [z]; omega),
       Fin.lt_def.mpr (by omega)⟩
  · rintro rfl; rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
    have hτ : (A123Last (m + 1) (i - 1)).Nonempty := by
      rcases eq_or_lt_of_le hin with rfl | hlt
      · refine ⟨block4Perm (m + 1) (m + 1) (m + 1) (by omega) le_rfl (Or.inr ⟨rfl, rfl⟩),
          (mem_A123Last_iff (by omega)).mpr ⟨mem_A123.mpr (block4Perm_avoids_perm123 _ _ _ _ _ _),
            ?_⟩⟩
        rw [show (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨(m + 1) - 1, by omega⟩ from rfl,
          block4Perm_last]; dsimp
      · refine ⟨block4Perm (m + 1) (i - 1) 1 le_rfl (by omega) (Or.inl (by omega)),
          (mem_A123Last_iff (by omega)).mpr ⟨mem_A123.mpr (block4Perm_avoids_perm123 _ _ _ _ _ _),
            ?_⟩⟩
        rw [show (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨(m + 1) - 1, by omega⟩ from rfl,
          block4Perm_last]; dsimp; omega
    obtain ⟨τ, hτ_mem⟩ := hτ
    exact ⟨insertEntry τ (Fin.last m).castSucc 0, ((A123Asc_insert_step (m := m) hji).2 τ hτ_mem).1⟩

/-- Initial conditions for `a(n, i)`: `a(1, 1) = 1` and `a(1, i) = 0` for `i ≥ 2`. -/
theorem a123Last_base : a123Last 1 1 = 1 ∧ ∀ i : ℕ, 2 ≤ i → a123Last 1 i = 0 := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · have h : avPerm 0 {PatternPerm.perm123} = {1} := by
      ext π; simp only [mem_avPerm_singleton, Finset.mem_singleton, Subsingleton.elim π 1, iff_true]
      exact Equiv.Perm.avoidsPattern_zero 1 PatternPerm.perm123
    rw [a123Last_def, card_A123Last_one le_rfl, a123_def, A123_def, h, Finset.card_singleton]
  · rw [a123Last_def, Finset.card_eq_zero]; ext π
    simp only [mem_A123Last_iff le_rfl, Finset.notMem_empty, iff_false, not_and]
    intro _; have := (π ⟨0, Nat.zero_lt_one⟩).isLt; omega

/-- Recurrence for `a(n, i)` (`2 ≤ n`, `1 ≤ i ≤ n`). -/
theorem a123Last_rec {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n) :
    a123Last n i = if i = 1 ∨ i = 2 then a123 (n - 1)
      else a123Last (n - 1) (i - 1) + ∑ j ∈ Finset.Icc i (n - 1), a123Last (n - 1) j := by
  split_ifs with hi12
  · rcases hi12 with rfl | rfl <;> [exact card_A123Last_one (by omega); exact card_A123Last_two hn]
  · have hi3 : 3 ≤ i := by omega
    have hdisj_LR : Disjoint ((Finset.Icc 1 (i - 1)).biUnion fun j ↦ A123Asc n j i)
        ((Finset.Icc (i + 1) n).biUnion fun h ↦ A123Desc n h i) :=
      Finset.disjoint_left.mpr fun π hL hR ↦ by
        simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_A123Asc_iff hn,
          mem_A123Desc_iff hn] at hL hR
        obtain ⟨j, _, _, hj, _, hji⟩ := hL; obtain ⟨h, _, _, hh, _, hih⟩ := hR; omega
    have hdisj_L : (Finset.Icc 1 (i - 1) : Set ℕ).PairwiseDisjoint (fun j ↦ A123Asc n j i) :=
      fun j₁ _ j₂ _ hjne ↦ Finset.disjoint_left.mpr fun π h1 h2 ↦ hjne <| by
        rw [mem_A123Asc_iff hn] at h1 h2; exact h1.2.1.symm.trans h2.2.1
    have hdisj_R : (Finset.Icc (i + 1) n : Set ℕ).PairwiseDisjoint (fun h ↦ A123Desc n h i) :=
      fun h₁ _ h₂ _ hhne ↦ Finset.disjoint_left.mpr fun π h1 h2 ↦ hhne <| by
        rw [mem_A123Desc_iff hn] at h1 h2; exact h1.2.1.symm.trans h2.2.1
    rw [a123Last_def, A123Last_eq_biUnion hn, Finset.card_union_of_disjoint hdisj_LR,
      Finset.card_biUnion hdisj_L, Finset.card_biUnion hdisj_R]; congr 1
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩),
        card_A123Asc_one hn (by omega)]
      have hzero : ∑ j ∈ (Finset.Icc 1 (i - 1)).erase 1, (A123Asc n j i).card = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          obtain ⟨hjne, hj_icc⟩ := Finset.mem_erase.mp hj
          obtain ⟨hj1, _⟩ := Finset.mem_Icc.mp hj_icc
          rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
          exact (nonempty_A123Asc_iff hn hj1 (by omega) hin).not.mpr hjne
      rw [hzero, add_zero]
    · refine Finset.sum_bij (fun h _ ↦ h - 1)
        (fun h hh ↦ by simp only [Finset.mem_Icc] at hh ⊢; omega)
        (fun h₁ hh₁ h₂ hh₂ heq ↦ by simp only [Finset.mem_Icc] at hh₁ hh₂; omega)
        (fun j hj ↦ ?_) (fun h hh ↦ ?_)
      · simp only [Finset.mem_Icc] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
      · simp only [Finset.mem_Icc] at hh; exact card_A123Desc hn hi1 (by omega) hh.2

private lemma a123_eval_small :
    a123Last 2 1 = 1 ∧ a123Last 2 2 = 1 ∧ a123Last 3 3 = 1 ∧ a123 4 = 14 := by
  have h1 : a123 1 = 1 := by
    rw [a123_eq_sum le_rfl, Finset.Icc_self, Finset.sum_singleton, a123Last_base.1]
  have h21 : a123Last 2 1 = 1 := by
    rw [a123Last_rec (by decide) le_rfl (by decide), ite_eq_left (Or.inl rfl), h1]
  have h22 : a123Last 2 2 = 1 := by
    rw [a123Last_rec (by decide) (by decide) le_rfl, ite_eq_left (Or.inr rfl), h1]
  have h2 : a123 2 = 2 := by rw [a123_eq_sum (by decide),
    show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide), h21, h22]
  have h31 : a123Last 3 1 = 2 := by
    rw [a123Last_rec (by decide) le_rfl (by decide), ite_eq_left (Or.inl rfl), h2]
  have h32 : a123Last 3 2 = 2 := by
    rw [a123Last_rec (by decide) (by decide) (by decide), ite_eq_left (Or.inr rfl), h2]
  have h33 : a123Last 3 3 = 1 := by rw [a123Last_rec (by decide) (by decide) le_rfl,
    ite_eq_right (by decide), Finset.Icc_eq_empty (by decide), Finset.sum_empty, add_zero, h22]
  have h3 : a123 3 = 5 := by rw [a123_eq_sum (by decide),
    show Finset.Icc 1 3 = {1, 2, 3} from by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), h31, h32, h33]; rfl
  have h41 : a123Last 4 1 = 5 := by
    rw [a123Last_rec (by decide) le_rfl (by decide), ite_eq_left (Or.inl rfl), h3]
  have h42 : a123Last 4 2 = 5 := by
    rw [a123Last_rec (by decide) (by decide) (by decide), ite_eq_left (Or.inr rfl), h3]
  have h43 : a123Last 4 3 = 3 := by rw [a123Last_rec (by decide) (by decide) (by decide),
    ite_eq_right (by decide), Finset.Icc_self, Finset.sum_singleton, h32, h33]
  have h44 : a123Last 4 4 = 1 := by rw [a123Last_rec (by decide) (by decide) le_rfl,
    ite_eq_right (by decide), Finset.Icc_eq_empty (by decide), Finset.sum_empty, add_zero, h33]
  have h4 : a123 4 = 14 := by rw [a123_eq_sum (by decide),
    show Finset.Icc 1 4 = {1, 2, 3, 4} from by decide, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), h41, h42, h43, h44]; rfl
  exact ⟨h21, h22, h33, h4⟩

/-- Counterexample at `n = 3, i = 3` showing that summing `a123Last 2 h` from `h = 1` to
`2` plus `a123Last 2 2` evaluates to `3`, whereas `a123Last 3 3 = 1` (the true recurrence sums
`h` starting from `i`). -/
theorem erratum_line236_a123_counterexample :
    a123Last 3 3 = 1 ∧ ∑ h ∈ Finset.Icc 1 2, a123Last 2 h + a123Last 2 2 = 3 ∧
      a123Last 3 3 ≠ ∑ h ∈ Finset.Icc 1 2, a123Last 2 h + a123Last 2 2 := by
  obtain ⟨ha21, ha22, ha33, _⟩ := a123_eval_small
  have hsum : ∑ h ∈ Finset.Icc 1 2, a123Last 2 h + a123Last 2 2 = 3 := by
    rw [show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide), ha21, ha22]
  exact ⟨ha33, hsum, by omega⟩

end PermScheme123

/-! ### 2. The 123-avoiding parking scheme (Section 3.2) -/

section ParkingScheme123

/-- Characterization of length-1 bi-suffixes of `123`-avoiding permutations: for `1 ≤ n`,
`(i, r) ∈ B_n^{(1)}(123)` iff `1 ≤ r ≤ i ≤ n - 1` or `(i, r) = (n, n)`. -/
theorem mem_biSuffixSet1_perm123_iff {n : ℕ} (hn : 1 ≤ n) (ir : ℕ × ℕ) :
    ir ∈ biSuffixSet1 n {PatternPerm.perm123} ↔
      (1 ≤ ir.2 ∧ ir.2 ≤ ir.1 ∧ ir.1 ≤ n - 1) ∨ ir = (n, n) := by
  rcases ir with ⟨i, r⟩; constructor
  · intro hmem; obtain ⟨hn0, π, _, hbi⟩ := mem_biSuffixSet1.mp hmem
    have hb := biSuffix1_bounds hn0 π; rw [hbi] at hb
    rcases lt_or_eq_of_le hb.2.2 with hlt | heq
    · exact Or.inl ⟨hb.1, hb.2.1, Nat.le_pred_of_lt hlt⟩
    · subst heq; refine Or.inr (Prod.ext rfl ?_)
      have hlast_eq : π ⟨i - 1, Nat.sub_lt hn0 Nat.one_pos⟩ =
          ⟨i - 1, Nat.sub_lt hn0 Nat.one_pos⟩ := Fin.ext (by
        have hfst := congrArg Prod.fst hbi; rw [biSuffix1_def] at hfst
        change (π ⟨i - 1, Nat.sub_lt hn0 Nat.one_pos⟩).val + 1 = i at hfst
        have hi0 : 0 < i := hn0; change (π ⟨i - 1, _⟩).val = i - 1; omega)
      have hp_eq : parkingTable π ⟨i - 1, Nat.sub_lt hn0 Nat.one_pos⟩ = i := by
        rw [parkingTable_def]
        have hsucc := parkingRunLength_eq_succ_of_forall_le (w := π)
          (i := ⟨i - 1, Nat.sub_lt hn0 Nat.one_pos⟩) fun j _ ↦ by
            rw [hlast_eq]; exact Fin.le_def.mpr (Nat.le_pred_of_lt (π j).isLt)
        dsimp at hsucc; omega
      have hsnd := congrArg Prod.snd hbi; rw [biSuffix1_def] at hsnd; exact hsnd.symm.trans hp_eq
  · rintro (⟨h1, hri, hin⟩ | hnn)
    · refine mem_biSuffixSet1.mpr ⟨hn, block4Perm n i r h1 hri (Or.inl hin),
        mem_avPerm_singleton.mpr (block4Perm_avoids_perm123 n i r h1 hri (Or.inl hin)), ?_⟩
      rw [biSuffix1_def]
      refine Prod.ext ?_ (parkingTable_block4Perm_last n i r h1 hri (Or.inl hin))
      change (block4Perm n i r h1 hri (Or.inl hin) ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val + 1 = i
      rw [block4Perm_last]; dsimp; omega
    · cases hnn; refine mem_biSuffixSet1.mpr ⟨hn, block4Perm n n n hn le_rfl (Or.inr ⟨rfl, rfl⟩),
        mem_avPerm_singleton.mpr (block4Perm_avoids_perm123 n n n hn le_rfl
          (Or.inr ⟨rfl, rfl⟩)), ?_⟩
      rw [biSuffix1_def]
      refine Prod.ext ?_ (parkingTable_block4Perm_last n n n hn le_rfl (Or.inr ⟨rfl, rfl⟩))
      change (block4Perm n n n hn le_rfl (Or.inr ⟨rfl, rfl⟩)
        ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val + 1 = n
      rw [block4Perm_last]; dsimp; omega

/-- Length-3 witness table for `Av_3(123)`: the five `123`-avoiding permutations `132, 213,
231, 312, 321` have parking tables `121, 113, 121, 112, 111`, and
`B_3^{(1)}(123) = {(1, 1), (2, 1), (2, 2), (3, 3)}`. -/
theorem example_ex1suffix_fin3 :
    (avPerm 3 {PatternPerm.perm123}).card = 5 ∧
      avPerm 3 {PatternPerm.perm123} =
        {PatternPerm.perm132.perm, PatternPerm.perm213.perm, PatternPerm.perm231.perm,
         PatternPerm.perm312.perm, PatternPerm.perm321.perm} ∧
      (List.finRange 3).map (parkingTable PatternPerm.perm132.perm) = [1, 2, 1] ∧
      (List.finRange 3).map (parkingTable PatternPerm.perm213.perm) = [1, 1, 3] ∧
      (List.finRange 3).map (parkingTable PatternPerm.perm231.perm) = [1, 2, 1] ∧
      (List.finRange 3).map (parkingTable PatternPerm.perm312.perm) = [1, 1, 2] ∧
      (List.finRange 3).map (parkingTable PatternPerm.perm321.perm) = [1, 1, 1] ∧
      biSuffixSet1 3 {PatternPerm.perm123} = {(1, 1), (2, 1), (2, 2), (3, 3)} := by
  let p123 : Equiv.Perm (Fin 3) := PatternPerm.perm123.perm
  have h123 : p123 ∉ avPerm 3 {PatternPerm.perm123} := fun h ↦
    ((Equiv.Perm.avoidsPattern_perm123_iff _).mp (mem_avPerm_singleton.mp h) 0 1 2
      (by decide) (by decide)) (by decide)
  have hsub : ({(PatternPerm.perm132.perm : Equiv.Perm (Fin 3)), (PatternPerm.perm213.perm :
      Equiv.Perm (Fin 3)), (PatternPerm.perm231.perm : Equiv.Perm (Fin 3)),
      (PatternPerm.perm312.perm : Equiv.Perm (Fin 3)), (PatternPerm.perm321.perm :
      Equiv.Perm (Fin 3))} : Finset (Equiv.Perm (Fin 3))) ⊆ avPerm 3 {PatternPerm.perm123} := by
    intro π hπ; rw [mem_avPerm_singleton, Equiv.Perm.avoidsPattern_perm123_iff]
    rcases Finset.mem_insert.mp hπ with rfl | hπ; · decide
    · rcases Finset.mem_insert.mp hπ with rfl | hπ; · decide
      · rcases Finset.mem_insert.mp hπ with rfl | hπ; · decide
        · rcases Finset.mem_insert.mp hπ with rfl | hπ; · decide
          · rw [Finset.mem_singleton.mp hπ]; decide
  have hcard_le : (avPerm 3 {PatternPerm.perm123}).card ≤ 5 :=
    (Finset.card_le_card (t := Finset.univ.erase p123) fun π hπ ↦ Finset.mem_erase.mpr
      ⟨fun heq ↦ h123 (heq ▸ hπ), Finset.mem_univ _⟩).trans (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_perm, Fintype.card_fin]; decide)
  have hav_eq := (Finset.eq_of_subset_of_card_le hsub (hcard_le.trans (by decide))).symm
  have hbs : biSuffixSet1 3 {PatternPerm.perm123} = {(1, 1), (2, 1), (2, 2), (3, 3)} := by
    ext ⟨i, r⟩; rw [mem_biSuffixSet1_perm123_iff (by decide)]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  exact ⟨by rw [hav_eq]; decide, hav_eq, by decide, by decide, by decide, by decide, by decide, hbs⟩

private lemma biSuffix2_unpack {n : ℕ} (hn : 1 < n) {π : Equiv.Perm (Fin n)} {j i s r : ℕ}
    (h : biSuffix2 hn π = ((j, i), (s, r))) : (π ⟨n - 2, by omega⟩).val + 1 = j ∧
      (π ⟨n - 1, by omega⟩).val + 1 = i ∧ parkingTable π ⟨n - 2, by omega⟩ = s ∧
      parkingTable π ⟨n - 1, by omega⟩ = r := by
  rw [biSuffix2_def] at h
  exact ⟨congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ p.1.1) h, congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦
    p.1.2) h, congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ p.2.1) h,
    congrArg (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ p.2.2) h⟩

private lemma biSuffix2_one_insert_step {m i j s : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hj : j ≤ m + 2) :
    (∀ π ∈ (A123 (m + 2)).filter (fun π ↦ biSuffix2 (by omega : 1 < m + 2) π = ((j, i), (s, 1))),
      π (Fin.last (m + 1)) = ⟨i - 1, by omega⟩ ∧ redPerm (deletePos π (Fin.last (m + 1)))
        (deletePos_injective π.injective (Fin.last (m + 1))) ∈
          (A123 (m + 1)).filter (fun τ ↦ biSuffix1 (Nat.succ_pos m) τ = (j - 1, s))) ∧
    (∀ τ ∈ (A123 (m + 1)).filter (fun τ ↦ biSuffix1 (Nat.succ_pos m) τ = (j - 1, s)),
      insertEntry τ (Fin.last (m + 1)) ⟨i - 1, by omega⟩ ∈ (A123 (m + 2)).filter
        (fun π ↦ biSuffix2 (by omega : 1 < m + 2) π = ((j, i), (s, 1)))) := by
  constructor
  · intro π hπ; rw [Finset.mem_filter] at hπ; obtain ⟨hp1, hp2, hs_eq, _⟩ := biSuffix2_unpack _ hπ.2
    have hstep := (A123Desc_insert_step (m := m) hi1 hij hj).1 π
      ((mem_A123Desc_iff (by omega)).mpr ⟨hπ.1, hp1, hp2, hij⟩)
    refine ⟨hstep.1, Finset.mem_filter.mpr ⟨((mem_A123Last_iff (by omega)).mp hstep.2.1).1, ?_⟩⟩
    rw [biSuffix1_def]; refine Prod.ext ((mem_A123Last_iff (by omega)).mp hstep.2.1).2 ?_
    rw [show (⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩ : Fin (m + 1)) =
      Fin.last m from rfl, hstep.2.2.1]; exact hs_eq
  · intro τ hτ; rw [Finset.mem_filter] at hτ
    have hfst : (τ ⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩).val + 1 = j - 1 := by
      have h := congrArg Prod.fst hτ.2; rw [biSuffix1_def] at h; exact h
    have hsnd : parkingTable τ (Fin.last m) = s := by
      have h := congrArg Prod.snd hτ.2; rw [biSuffix1_def] at h; exact h
    have hstep := (A123Desc_insert_step (m := m) hi1 hij hj).2 τ
      ((mem_A123Last_iff (by omega)).mpr ⟨hτ.1, hfst⟩)
    have h21 := (mem_A123Desc_iff (by omega)).mp hstep.1; refine Finset.mem_filter.mpr ⟨h21.1, ?_⟩
    rw [biSuffix2_def]
    exact Prod.ext (Prod.ext h21.2.1 h21.2.2.1) (Prod.ext (hstep.2.1.trans hsnd) hstep.2.2)

private lemma biSuffix2_gt_one_insert_step {m i r : ℕ} (hi1 : 1 < i) (hr1 : 1 ≤ r) :
    (∀ π ∈ (A123 (m + 2)).filter (fun π ↦ biSuffix2 (by omega : 1 < m + 2) π = ((1, i), (1, r))),
      π (Fin.last m).castSucc = 0 ∧ redPerm (deletePos π (Fin.last m).castSucc)
        (deletePos_injective π.injective (Fin.last m).castSucc) ∈ (A123 (m + 1)).filter
          (fun τ ↦ biSuffix1 (Nat.succ_pos m) τ = (i - 1, r - 1))) ∧
    (∀ τ ∈ (A123 (m + 1)).filter (fun τ ↦ biSuffix1 (Nat.succ_pos m) τ = (i - 1, r - 1)),
      insertEntry τ (Fin.last m).castSucc 0 ∈ (A123 (m + 2)).filter
        (fun π ↦ biSuffix2 (by omega : 1 < m + 2) π = ((1, i), (1, r)))) := by
  constructor
  · intro π hπ; rw [Finset.mem_filter] at hπ; obtain ⟨hp1, hp2, _, hr_eq⟩ := biSuffix2_unpack _ hπ.2
    have hstep := (A123Asc_insert_step (m := m) hi1).1 π
      ((mem_A123Asc_iff (by omega)).mpr ⟨hπ.1, hp1, hp2, hi1⟩)
    refine ⟨hstep.1, Finset.mem_filter.mpr ⟨((mem_A123Last_iff (by omega)).mp hstep.2.1).1, ?_⟩⟩
    rw [biSuffix1_def]; refine Prod.ext ((mem_A123Last_iff (by omega)).mp hstep.2.1).2 ?_
    rw [show (⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩ : Fin (m + 1)) =
      Fin.last m from rfl]; have hpt := hstep.2.2.2
    change parkingTable (redPerm (deletePos π (Fin.last m).castSucc)
      (deletePos_injective π.injective (Fin.last m).castSucc)) (Fin.last m) + 1 =
        parkingTable π (Fin.last (m + 1)) at hpt
    rw [show (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) from rfl] at hr_eq; omega
  · intro τ hτ; rw [Finset.mem_filter] at hτ
    have hfst : (τ ⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩).val + 1 = i - 1 := by
      have h := congrArg Prod.fst hτ.2; rw [biSuffix1_def] at h; exact h
    have hsnd : parkingTable τ (Fin.last m) = r - 1 := by
      have h := congrArg Prod.snd hτ.2; rw [biSuffix1_def] at h; exact h
    have hstep := (A123Asc_insert_step (m := m) hi1).2 τ
      ((mem_A123Last_iff (by omega)).mpr ⟨hτ.1, hfst⟩)
    have h12 := (mem_A123Asc_iff (by omega)).mp hstep.1; refine Finset.mem_filter.mpr ⟨h12.1, ?_⟩
    rw [biSuffix2_def,
      show (⟨m + 2 - 2, by omega⟩ : Fin (m + 2)) = (Fin.last m).castSucc from rfl,
      show (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) from rfl,
      Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
    have hpt := hstep.2.2; exact ⟨⟨h12.2.1, h12.2.2.1⟩, hstep.2.1, by omega⟩

/-- Characterization of length-2 bi-suffix extensions `biSuffixNext2 n {perm123} (i, r)`: for
`2 ≤ n` and `(i, r) ∈ biSuffixSet1 n {perm123}`, `((j, i), (s, r))` extends `(i, r)` in
`Av_n(123)` iff either `r = 1` and `(1 ≤ s < j ∧ i < j < n) ∨ (j, s) = (n, n - 1)`, or
`r ≠ 1` and `(j, s) = (1, 1)`. -/
theorem mem_biSuffixNext2_perm123_iff {n : ℕ} (hn : 2 ≤ n) {ir : ℕ × ℕ}
    (hir : ir ∈ biSuffixSet1 n {PatternPerm.perm123}) (js : ℕ × ℕ) :
    ((js.1, ir.1), (js.2, ir.2)) ∈ biSuffixNext2 n {PatternPerm.perm123} ir ↔
      if ir.2 = 1 then (1 ≤ js.2 ∧ js.2 < js.1 ∧ ir.1 < js.1 ∧ js.1 < n) ∨ js = (n, n - 1)
      else js = (1, 1) := by
  rcases ir with ⟨i, r⟩; rcases js with ⟨j, s⟩
  have hir_char := (mem_biSuffixSet1_perm123_iff (by omega : 1 ≤ n) (i, r)).mp hir
  dsimp only; split_ifs with hr1
  · subst hr1; have hi_bounds : 1 ≤ i ∧ i ≤ n - 1 := by
      rcases hir_char with ⟨_, h1i, hin⟩ | hnn <;> [exact ⟨h1i, hin⟩; (cases hnn; omega)]
    constructor
    · intro hmem; obtain ⟨_, π, hπ, h2, _⟩ := mem_biSuffixNext2.mp hmem
      have hπ123 : π ∈ A123 n := A123_def n ▸ hπ
      obtain ⟨hp1, hp2, hs_eq, hr_eq⟩ := biSuffix2_unpack (by omega) h2
      have hij : i < j := by
        by_contra hnot
        have hji : j < i := lt_of_le_of_ne (not_lt.mp hnot) fun heq ↦ by
          have h := congrArg Fin.val (π.injective (Fin.ext (by omega :
            (π ⟨n - 2, by omega⟩).val = (π ⟨n - 1, by omega⟩).val))); dsimp at h; omega
        have hj1 : j = 1 := (nonempty_A123Asc_iff hn (by omega) hji
          (hi_bounds.2.trans (Nat.sub_le n 1))).mp
            ⟨π, (mem_A123Asc_iff hn).mpr ⟨hπ123, hp1, hp2, hji⟩⟩
        rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
        have hlt2 := (parkingTable_last_deletePos_penultimate_zero π (Fin.ext (by
          change (π ⟨m + 2 - 2, by omega⟩).val = (0 : Fin (m + 2)).val
          rw [Fin.val_zero]; omega))).1
        change parkingTable π (Fin.last (m + 1)) = 1 at hr_eq; omega
      have hj_le : j ≤ n := by rw [← hp1]; exact (π ⟨n - 2, by omega⟩).isLt
      have hs1 : 1 ≤ s := hs_eq ▸ one_le_parkingTable π ⟨n - 2, by omega⟩
      have hs_le_n1 : s ≤ n - 1 := hs_eq ▸ by
        have := parkingTable_le π ⟨n - 2, by omega⟩; dsimp at *; omega
      have hs_lt_j : s < j := by
        have hs_le_j : s ≤ j := hs_eq ▸ hp1 ▸ parkingTable_le_val_add_one π ⟨n - 2, by omega⟩
        by_contra hnot; have hs_eq_j : s = j := by omega
        have hj_pt : j ≤ parkingTable π ⟨n - 2, by omega⟩ := by rw [hs_eq, hs_eq_j]
        let T : Finset (Fin n) := Finset.univ.filter fun t ↦ n - 2 + 1 - j ≤ t.val ∧ t.val ≤ n - 2
        have hT_card : T.card = j := by
          have hj_n1 : j ≤ n - 1 := by omega
          rw [show j = (n - 2) + 1 - (n - 2 + 1 - j) by omega, ← Nat.card_Icc]
          exact Finset.card_bij (fun t _ ↦ t.val) (fun t ht ↦ Finset.mem_Icc.mpr
            (Finset.mem_filter.mp ht).2) (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦
              ⟨⟨k, by have := (Finset.mem_Icc.mp hk).2; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mp hk⟩, rfl⟩
        have hsub : (T.image fun t ↦ (π t).val + 1) ⊆ (Finset.Icc 1 j).erase i := by
          intro v hv; rcases Finset.mem_image.mp hv with ⟨t, ht, rfl⟩
          have ht_m := (Finset.mem_filter.mp ht).2
          have hle : (π t).val ≤ (π ⟨n - 2, by omega⟩).val := Fin.le_def.mp
            (le_of_le_parkingRunLength (w := π) (k := j) (i := ⟨n - 2, by omega⟩) (j := t)
              hj_pt ht_m.1 (by change t.val ≤ n - 2; omega))
          refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, by omega⟩⟩
          have ht_val := congrArg Fin.val (π.injective (Fin.ext (by omega :
            (π t).val = (π ⟨n - 1, by omega⟩).val))); dsimp at ht_val; omega
        have hcard_le := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ π.injective (Fin.ext (by omega))),
          hT_card, Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨hi_bounds.1, hij.le⟩),
          Nat.card_Icc] at hcard_le; omega
      rcases lt_or_eq_of_le hj_le with hj_lt | hj_eq
      · exact Or.inl ⟨hs1, hs_lt_j, hij, hj_lt⟩
      · have hp1_n : (π ⟨n - 2, by omega⟩).val + 1 = n := hp1.trans hj_eq
        have hpen_n : π ⟨n - 2, by omega⟩ = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hp_n1 : parkingTable π ⟨n - 2, by omega⟩ = n - 1 := by
          rw [parkingTable_def]; have hsucc := parkingRunLength_eq_succ_of_forall_le (w := π)
            (i := ⟨n - 2, by omega⟩) fun t _ ↦ by
              rw [hpen_n]; exact Fin.le_def.mpr (Nat.le_pred_of_lt (π t).isLt)
          dsimp at hsucc; omega
        exact Or.inr (Prod.ext hj_eq (hs_eq.symm.trans hp_n1))
    · intro hcond
      have hj1_mem : (j - 1, s) ∈ biSuffixSet1 (n - 1) {PatternPerm.perm123} := by
        rw [mem_biSuffixSet1_perm123_iff (by omega)]
        rcases hcond with ⟨hs1, hsj, hij, hjn⟩ | hnn <;>
          [exact Or.inl ⟨hs1, by omega, by omega⟩; (cases hnn; exact Or.inr rfl)]
      have hij : i < j := by
        rcases hcond with ⟨_, _, hij, _⟩ | hnn <;> [exact hij; (cases hnn; omega)]
      have hjn : j ≤ n := by
        rcases hcond with ⟨_, _, _, hjn⟩ | hnn <;> [omega; (cases hnn; exact le_rfl)]
      obtain ⟨_, τ, hτ, hτbi⟩ := mem_biSuffixSet1.mp hj1_mem
      rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
      have hπ := (biSuffix2_one_insert_step (m := m) hi_bounds.1 hij hjn).2 τ
        (Finset.mem_filter.mpr ⟨A123_def (m + 1) ▸ hτ, hτbi⟩); rw [Finset.mem_filter] at hπ
      exact mem_biSuffixNext2.mpr ⟨by omega, _, A123_def (m + 2) ▸ hπ.1, hπ.2, rfl⟩
  · have hr2 : 2 ≤ r := by rcases hir_char with ⟨h1r, _⟩ | hnn <;> [omega; (cases hnn; omega)]
    constructor
    · intro hmem; obtain ⟨_, π, hπ, h2, _⟩ := mem_biSuffixNext2.mp hmem
      obtain ⟨hp1, hp2, hs_eq, hr_eq⟩ := biSuffix2_unpack (by omega) h2
      have hji : j < i := by
        by_contra hij
        have hne : j ≠ i := fun heq ↦ by
          have h := congrArg Fin.val (π.injective (Fin.ext (by omega :
            (π ⟨n - 2, by omega⟩).val = (π ⟨n - 1, by omega⟩).val))); dsimp at h; omega
        have hp_one : parkingTable π ⟨n - 1, by omega⟩ = 1 := by
          rw [parkingTable_def]; exact parkingRunLength_eq_one_of_lt (j := ⟨n - 2, by omega⟩)
            (by dsimp; omega) (Fin.lt_def.mpr (by omega))
        omega
      have hj1 : j = 1 := (nonempty_A123Asc_iff hn (by rw [← hp1]; omega) hji
        (by rw [← hp2]; exact (π ⟨n - 1, by omega⟩).isLt)).mp
          ⟨π, (mem_A123Asc_iff hn).mpr ⟨A123_def n ▸ hπ, hp1, hp2, hji⟩⟩
      have := hs_eq ▸ one_le_parkingTable π ⟨n - 2, by omega⟩
      have := hs_eq ▸ hp1 ▸ parkingTable_le_val_add_one π ⟨n - 2, by omega⟩
      exact Prod.ext hj1 (by omega)
    · rintro hjs; cases hjs
      have hsub_mem : (i - 1, r - 1) ∈ biSuffixSet1 (n - 1) {PatternPerm.perm123} := by
        rw [mem_biSuffixSet1_perm123_iff (by omega)]
        rcases hir_char with ⟨_, hri, hin⟩ | hnn <;>
          [exact Or.inl ⟨by omega, by omega, by omega⟩; (cases hnn; exact Or.inr rfl)]
      obtain ⟨_, τ, hτ, hτbi⟩ := mem_biSuffixSet1.mp hsub_mem
      rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
      have hi1 : 1 < i := by rcases hir_char with ⟨_, hri, _⟩ | hnn <;> [omega; (cases hnn; omega)]
      have hπ := (biSuffix2_gt_one_insert_step (m := m) hi1 (by omega)).2 τ
        (Finset.mem_filter.mpr ⟨A123_def (m + 1) ▸ hτ, hτbi⟩); rw [Finset.mem_filter] at hπ
      exact mem_biSuffixNext2.mpr ⟨by omega, _, A123_def (m + 2) ▸ hπ.1, hπ.2, rfl⟩

private lemma row4_check (f g : Fin 4 → Fin 4) (p : List ℕ) (ji sr : ℕ × ℕ)
    (h1 : ∀ i, g (f i) = i) (h2 : ∀ i, f (g i) = i)
    (hav : Equiv.Perm.AvoidsPattern { toFun := f, invFun := g, left_inv := h1, right_inv := h2 }
      PatternPerm.perm123) (hp : (List.finRange 4).map (parkingTable ⟨f, g, h1, h2⟩) = p)
    (hbi : biSuffix2 (by decide : 1 < 4) ⟨f, g, h1, h2⟩ = (ji, sr)) :
    ∃ (h1' : ∀ i, g (f i) = i) (h2' : ∀ i, f (g i) = i),
      let π : Equiv.Perm (Fin 4) := ⟨f, g, h1', h2'⟩
      π ∈ A123 4 ∧ (List.finRange 4).map (parkingTable π) = p ∧
        (ji, sr) ∈ biSuffixNext2 4 {PatternPerm.perm123} (ji.2, sr.2) :=
  ⟨h1, h2, mem_A123.mpr hav, hp,
    mem_biSuffixNext2.mpr ⟨by decide, ⟨f, g, h1, h2⟩, mem_avPerm_singleton.mpr hav, hbi, rfl⟩⟩

/-- Exhaustive length-4 bi-suffix table for `123`-avoiding permutations: `a123 4 = 14`,
`B_4^{(1)}(123)` has cardinality `7` and equals `{(1,1), (2,1), (2,2), (3,1), (3,2), (3,3),
(4,4)}`, and each of the 14 listed permutations lies in `A123 4` with its stated parking table
and length-2 bi-suffix in `biSuffixNext2`. -/
theorem example_table_bisuffixes_fin4 :
    a123 4 = 14 ∧ (biSuffixSet1 4 {PatternPerm.perm123}).card = 7 ∧
      biSuffixSet1 4 {PatternPerm.perm123} =
        {(1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (3, 3), (4, 4)} ∧
      let rows : List ((Fin 4 → Fin 4) × (Fin 4 → Fin 4) × List ℕ × (ℕ × ℕ) × (ℕ × ℕ)) :=
        [(![2, 3, 1, 0], ![3, 2, 0, 1], [1, 2, 1, 1], (2, 1), (1, 1)),
         (![3, 2, 1, 0], ![3, 2, 1, 0], [1, 1, 1, 1], (2, 1), (1, 1)),
         (![1, 3, 2, 0], ![3, 0, 2, 1], [1, 2, 1, 1], (3, 1), (1, 1)),
         (![3, 1, 2, 0], ![3, 1, 2, 0], [1, 1, 2, 1], (3, 1), (2, 1)),
         (![2, 1, 3, 0], ![3, 1, 0, 2], [1, 1, 3, 1], (4, 1), (3, 1)),
         (![0, 3, 2, 1], ![0, 3, 2, 1], [1, 2, 1, 1], (3, 2), (1, 1)),
         (![3, 0, 2, 1], ![1, 3, 2, 0], [1, 1, 2, 1], (3, 2), (2, 1)),
         (![2, 0, 3, 1], ![1, 3, 0, 2], [1, 1, 3, 1], (4, 2), (3, 1)),
         (![2, 3, 0, 1], ![2, 3, 0, 1], [1, 2, 1, 2], (1, 2), (1, 2)),
         (![3, 2, 0, 1], ![2, 3, 1, 0], [1, 1, 1, 2], (1, 2), (1, 2)),
         (![1, 0, 3, 2], ![1, 0, 3, 2], [1, 1, 3, 1], (4, 3), (3, 1)),
         (![1, 3, 0, 2], ![2, 0, 3, 1], [1, 2, 1, 2], (1, 3), (1, 2)),
         (![3, 1, 0, 2], ![2, 1, 3, 0], [1, 1, 1, 3], (1, 3), (1, 3)),
         (![2, 1, 0, 3], ![2, 1, 0, 3], [1, 1, 1, 4], (1, 4), (1, 4))];
      ∀ r ∈ rows, ∃ (h1 : ∀ i, r.2.1 (r.1 i) = i) (h2 : ∀ i, r.1 (r.2.1 i) = i),
        let π : Equiv.Perm (Fin 4) := ⟨r.1, r.2.1, h1, h2⟩
        π ∈ A123 4 ∧ (List.finRange 4).map (parkingTable π) = r.2.2.1 ∧
          r.2.2.2 ∈ biSuffixNext2 4 {PatternPerm.perm123} (r.2.2.2.1.2, r.2.2.2.2.2) := by
  have hbs : biSuffixSet1 4 {PatternPerm.perm123} =
      {(1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (3, 3), (4, 4)} := by
    ext ⟨i, r⟩; rw [mem_biSuffixSet1_perm123_iff (by decide)]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  refine ⟨a123_eval_small.2.2.2, by rw [hbs]; decide, hbs, fun r hr ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine row4_check _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
    · decide
    · decide
    · rw [Equiv.Perm.avoidsPattern_perm123_iff]; decide
    · decide
    · decide

/-- The number `pk123 n = pk_n(123)` of parking functions of length `n` whose parking permutation
avoids `123`. -/
def pk123 (n : ℕ) : ℕ := pkCount n {PatternPerm.perm123}
/-- Definitional unfolding of `Papers.arxiv_2609_28650.pk123`. -/
theorem pk123_def (n : ℕ) : pk123 n = pkCount n {PatternPerm.perm123} := rfl

/-- The number `pk123Suffix1 n S` of parking functions of length `n` whose parking permutation
avoids `123` and has length-1 bi-suffix `S = (i, r)`. -/
def pk123Suffix1 (n : ℕ) (S : ℕ × ℕ) : ℕ :=
  if hn : 0 < n then ((pkFunctions n {PatternPerm.perm123}).filter fun x : Fin n → Fin n ↦
    if h : IsParkingFunction x then biSuffix1 hn (parkingPerm x h) = S else False).card else 0
/-- Definitional unfolding of `Papers.arxiv_2609_28650.pk123Suffix1`. -/
theorem pk123Suffix1_def (n : ℕ) (S : ℕ × ℕ) : pk123Suffix1 n S = if hn : 0 < n then
    ((pkFunctions n {PatternPerm.perm123}).filter fun x : Fin n → Fin n ↦
      if h : IsParkingFunction x then biSuffix1 hn (parkingPerm x h) = S else False).card
  else 0 := rfl

/-- The number `pk123Suffix2 n S S'` of parking functions of length `n` whose parking permutation
avoids `123`, has length-2 bi-suffix `S' = ((j, i), (s, r))`, and extends `S = (i, r)`. -/
def pk123Suffix2 (n : ℕ) (S : ℕ × ℕ) (S' : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ :=
  if hn : 1 < n then if (S'.1.2, S'.2.2) = S then
    ((pkFunctions n {PatternPerm.perm123}).filter fun x : Fin n → Fin n ↦
      if h : IsParkingFunction x then biSuffix2 hn (parkingPerm x h) = S' else False).card
    else 0 else 0
/-- Definitional unfolding of `Papers.arxiv_2609_28650.pk123Suffix2`. -/
theorem pk123Suffix2_def (n : ℕ) (S : ℕ × ℕ) (S' : (ℕ × ℕ) × (ℕ × ℕ)) :
    pk123Suffix2 n S S' = if hn : 1 < n then if (S'.1.2, S'.2.2) = S then
      ((pkFunctions n {PatternPerm.perm123}).filter fun x : Fin n → Fin n ↦
        if h : IsParkingFunction x then biSuffix2 hn (parkingPerm x h) = S' else False).card
      else 0 else 0 := rfl

private lemma card_filter_pkFunctions_perm123 {n : ℕ} (P : Equiv.Perm (Fin n) → Prop)
    [DecidablePred P] : ((pkFunctions n {PatternPerm.perm123}).filter fun x : Fin n → Fin n ↦
      if h : IsParkingFunction x then P (parkingPerm x h) else False).card =
      ∑ π ∈ (A123 n).filter P, ∏ k : Fin n, parkingTable π k := by
  classical
  have hbi : (pkFunctions n {PatternPerm.perm123}).filter (fun x : Fin n → Fin n ↦
      if h : IsParkingFunction x then P (parkingPerm x h) else False) =
      ((A123 n).filter P).biUnion fun π ↦
        Finset.univ.filter fun x : Fin n → Fin n ↦ parkPerm? x = some π := by
    ext x; simp only [Finset.mem_filter, mem_pkFunctions_iff_parkPerm?, A123_def,
      Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨π, hπ, hout⟩, hm⟩
      obtain ⟨hx, hperm⟩ := parkPerm?_eq_some_iff_parkingPerm.mp hout
      rw [dite_eq_left hx, hperm] at hm; exact ⟨π, ⟨hπ, hm⟩, hout⟩
    · rintro ⟨π, ⟨hπ, hp⟩, hout⟩
      obtain ⟨hx, hperm⟩ := parkPerm?_eq_some_iff_parkingPerm.mp hout
      exact ⟨⟨π, hπ, hout⟩, by rw [dite_eq_left hx, hperm]; exact hp⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun π _ ↦ card_filter_parkPerm?_eq_some π
  · intro π₁ _ π₂ _ hne; exact Finset.disjoint_left.mpr fun x h₁ h₂ ↦
      hne (Option.some.inj ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2))

/-- Outcome-fiber product sum formula for `pk123Suffix1 n S` when `0 < n`. -/
theorem pk123Suffix1_eq_sum_prod_parkingTable {n : ℕ} (hn : 0 < n) (S : ℕ × ℕ) :
    pk123Suffix1 n S =
      ∑ π ∈ (A123 n).filter (fun π ↦ biSuffix1 hn π = S), ∏ k : Fin n, parkingTable π k := by
  rw [pk123Suffix1_def, dite_eq_left hn]
  exact card_filter_pkFunctions_perm123 (fun π ↦ biSuffix1 hn π = S)

/-- Outcome-fiber product sum formula for `pk123Suffix2 n S S'` when `1 < n` and `S'` extends
`S`. -/
theorem pk123Suffix2_eq_sum_prod_parkingTable {n : ℕ} (hn : 1 < n) {S : ℕ × ℕ}
    {S' : (ℕ × ℕ) × (ℕ × ℕ)} (hS : (S'.1.2, S'.2.2) = S) :
    pk123Suffix2 n S S' =
      ∑ π ∈ (A123 n).filter (fun π ↦ biSuffix2 hn π = S'), ∏ k : Fin n, parkingTable π k := by
  rw [pk123Suffix2_def, dite_eq_left hn, ite_eq_left hS]
  exact card_filter_pkFunctions_perm123 (fun π ↦ biSuffix2 hn π = S')

/-- Total parking count by length-1 bi-suffixes: `pk123 n = ∑ S ∈ B_n^{(1)}(123), pk123Suffix1 n S`
for `1 ≤ n`. -/
theorem pk123_eq_sum {n : ℕ} (hn : 1 ≤ n) :
    pk123 n = ∑ S ∈ biSuffixSet1 n {PatternPerm.perm123}, pk123Suffix1 n S := by
  rw [pk123_def, pkCount_eq_sum_prod_parkingTable, ← A123_def]
  simp_rw [pk123Suffix1_eq_sum_prod_parkingTable hn]; symm
  refine Finset.sum_fiberwise_of_maps_to (fun π hπ ↦ ?_) (fun π ↦ ∏ k : Fin n, parkingTable π k)
  exact mem_biSuffixSet1.mpr ⟨hn, π, A123_def n ▸ hπ, rfl⟩

/-- Initial conditions for `pk123Suffix1` at `n = 1`: `pk123Suffix1 1 (1, 1) = 1`, and
`pk123Suffix1 1 S = 0` for all `S ≠ (1, 1)`. -/
theorem pk123Suffix1_one_base :
    pk123Suffix1 1 (1, 1) = 1 ∧ ∀ S : ℕ × ℕ, S ≠ (1, 1) → pk123Suffix1 1 S = 0 := by
  have h1 : pk123 1 = 1 := by
    rw [pk123_def, pkCount_eq_sum_prod_parkingTable]
    have hav : avPerm 1 {PatternPerm.perm123} = {1} := by
      ext π; simp only [mem_avPerm_singleton, Finset.mem_singleton, Subsingleton.elim π 1, iff_true]
      exact Equiv.Perm.avoidsPattern_of_lt 1 (by decide)
    rw [hav, Finset.sum_singleton, Fin.prod_univ_one]
    exact (by decide : parkingTable (1 : Equiv.Perm (Fin 1)) 0 = 1)
  have hbs : biSuffixSet1 1 {PatternPerm.perm123} = {(1, 1)} := by
    ext ⟨i, r⟩; rw [mem_biSuffixSet1_perm123_iff le_rfl]
    simp only [Finset.mem_singleton, Prod.mk.injEq]; omega
  refine ⟨by have hs := pk123_eq_sum le_rfl; rw [hbs, Finset.sum_singleton, h1] at hs
             exact hs.symm, fun S hne ↦ ?_⟩
  rw [pk123Suffix1_eq_sum_prod_parkingTable Nat.one_pos]
  refine Finset.sum_eq_zero fun π hπ ↦ False.elim ?_; rw [Finset.mem_filter] at hπ
  have hmem : biSuffix1 Nat.one_pos π ∈ biSuffixSet1 1 {PatternPerm.perm123} :=
    mem_biSuffixSet1.mpr ⟨Nat.one_pos, π, A123_def 1 ▸ hπ.1, rfl⟩
  rw [hbs, Finset.mem_singleton] at hmem; exact hne (hπ.2.symm.trans hmem)

/-- Length-2 decomposition of `pk123Suffix1`: for `2 ≤ n`,
`pk123Suffix1 n S = ∑ S' ∈ B_n^{(2)}(123; S), pk123Suffix2 n S S'`. -/
theorem pk123Suffix1_eq_sum {n : ℕ} (hn : 2 ≤ n) (S : ℕ × ℕ) :
    pk123Suffix1 n S = ∑ S' ∈ biSuffixNext2 n {PatternPerm.perm123} S, pk123Suffix2 n S S' := by
  have hn0 : 0 < n := by omega
  have hn1 : 1 < n := by omega
  rw [pk123Suffix1_eq_sum_prod_parkingTable hn0]
  have hsum : ∑ S' ∈ biSuffixNext2 n {PatternPerm.perm123} S, pk123Suffix2 n S S' =
      ∑ S' ∈ biSuffixNext2 n {PatternPerm.perm123} S,
        ∑ π ∈ ((A123 n).filter (fun π ↦ biSuffix1 hn0 π = S)).filter
          (fun π ↦ biSuffix2 hn1 π = S'), ∏ k : Fin n, parkingTable π k := by
    refine Finset.sum_congr rfl fun S' hS' ↦ ?_
    obtain ⟨_, _, _, _, hS'S⟩ := mem_biSuffixNext2.mp hS'
    rw [pk123Suffix2_eq_sum_prod_parkingTable hn1 hS'S]; congr 1; ext π
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hπ, h2⟩ ↦ ⟨⟨hπ, by rw [← biSuffix2_right_eq_biSuffix1 hn1 π, h2, hS'S]⟩, h2⟩,
      fun ⟨⟨hπ, _⟩, h2⟩ ↦ ⟨hπ, h2⟩⟩
  rw [hsum]; symm
  refine Finset.sum_fiberwise_of_maps_to (fun π hπ ↦ ?_) (fun π ↦ ∏ k : Fin n, parkingTable π k)
  rw [Finset.mem_filter] at hπ
  exact mem_biSuffixNext2.mpr ⟨hn1, π, A123_def n ▸ hπ.1, rfl,
    by rw [biSuffix2_right_eq_biSuffix1 hn1 π, hπ.2]⟩

/-- Recurrence in the `r = 1`, `j > i` branch:
`pk123Suffix2 n (i, 1) ((j, i), (s, 1)) = pk123Suffix1 (n - 1) (j - 1, s)`. -/
theorem pk123Suffix2_rec_one {n i j s : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hij : i < j) :
    pk123Suffix2 n (i, 1) ((j, i), (s, 1)) = pk123Suffix1 (n - 1) (j - 1, s) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  rw [show m + 2 - 1 = m + 1 from rfl, pk123Suffix2_eq_sum_prod_parkingTable (by omega : 1 < m + 2)
    (S := (i, 1)) rfl, pk123Suffix1_eq_sum_prod_parkingTable (Nat.succ_pos m)]
  by_cases hj : j ≤ m + 2
  · have hstep := biSuffix2_one_insert_step (m := m) (s := s) hi1 hij hj
    refine sum_eq_of_deletePos_insertEntry (Fin.last (m + 1)) ⟨i - 1, by omega⟩
      hstep.1 hstep.2 fun π hπ ↦ ?_
    rw [Finset.mem_filter] at hπ; have hr_eq := (biSuffix2_unpack (by omega) hπ.2).2.2.2
    rw [show (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) from rfl] at hr_eq
    rw [Fin.prod_univ_castSucc, mul_comm, hr_eq, one_mul]
    exact Finset.prod_congr rfl fun t _ ↦ (parkingTable_redPerm_deletePos_last π t).symm
  · have hL : (A123 (m + 2)).filter
        (fun π ↦ biSuffix2 (by omega : 1 < m + 2) π = ((j, i), (s, 1))) = ∅ := by
      ext π; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ h2; have hp1 := (biSuffix2_unpack (by omega) h2).1
      have := (π ⟨m + 2 - 2, by omega⟩).isLt; omega
    have hR : (A123 (m + 1)).filter (fun τ ↦ biSuffix1 (Nat.succ_pos m) τ = (j - 1, s)) = ∅ := by
      ext τ; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ h1; have hfst := congrArg Prod.fst h1; rw [biSuffix1_def] at hfst
      have := (τ ⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩).isLt; omega
    rw [hL, hR, Finset.sum_empty, Finset.sum_empty]

/-- Cleared-denominator recurrence in the `1 < r`, `j = s = 1` branch:
`(r - 1) * pk123Suffix2 n (i, r) ((1, i), (1, r)) = r * pk123Suffix1 (n - 1) (i - 1, r - 1)`. -/
theorem pk123Suffix2_rec_gt_one {n i r : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hr1 : 1 < r) :
    (r - 1) * pk123Suffix2 n (i, r) ((1, i), (1, r)) =
      r * pk123Suffix1 (n - 1) (i - 1, r - 1) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  rw [show m + 2 - 1 = m + 1 from rfl]
  have hn1 : 1 < m + 2 := by omega
  have hm0 : 0 < m + 1 := Nat.succ_pos m
  let idx : Fin (m + 2) := (Fin.last m).castSucc
  rw [pk123Suffix2_eq_sum_prod_parkingTable hn1 (S := (i, r)) rfl,
    pk123Suffix1_eq_sum_prod_parkingTable hm0, Finset.mul_sum, Finset.mul_sum]
  by_cases hi_range : 1 < i ∧ i ≤ m + 2
  · have hstep := biSuffix2_gt_one_insert_step (m := m) hi_range.1 hr1.le
    refine sum_eq_of_deletePos_insertEntry idx 0 hstep.1 hstep.2 fun π hπ ↦ ?_
    rw [Finset.mem_filter] at hπ
    let τ := redPerm (deletePos π idx) (deletePos_injective π.injective idx)
    obtain ⟨hp1, _, _, hr_eq⟩ := biSuffix2_unpack hn1 hπ.2
    rw [show (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) from rfl] at hr_eq
    have hpen0 : π idx = 0 := Fin.ext (by
      change (π ⟨m + 2 - 2, by omega⟩).val = (0 : Fin (m + 2)).val; rw [Fin.val_zero]; omega)
    have hp_idx : parkingTable π idx = 1 := by
      have := one_le_parkingTable π idx; have hle := parkingTable_le_val_add_one π idx
      rw [hpen0, Fin.val_zero] at hle; omega
    have hτ_last : parkingTable τ (Fin.last m) = r - 1 := by
      have hpt := (parkingTable_last_deletePos_penultimate_zero π hpen0).2
      change parkingTable τ (Fin.last m) + 1 = parkingTable π (Fin.last (m + 1)) at hpt; omega
    have hpref : ∀ t : Fin m, parkingTable τ t.castSucc = parkingTable π t.castSucc.castSucc :=
      fun t ↦ parkingTable_redPerm_subword_of_prefix (Nat.le_succ m) (by omega : m ≤ m + 2)
        π (Fin.succAboveOrderEmb idx) (fun u ↦ by
          change (idx.succAbove u.castSucc).val = u.val
          rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp [idx]; exact u.isLt))]
          rfl) t
    have hprod1 : ∏ k : Fin (m + 2), parkingTable π k =
        (∏ k : Fin m, parkingTable τ k.castSucc) * r := by
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      have heq_p : (∏ x : Fin m, parkingTable π x.castSucc.castSucc) =
          ∏ x : Fin m, parkingTable τ x.castSucc := Finset.prod_congr rfl fun t _ ↦ (hpref t).symm
      change ((∏ x : Fin m, parkingTable π x.castSucc.castSucc) * parkingTable π idx) *
          parkingTable π (Fin.last (m + 1)) = _
      rw [heq_p, hp_idx, mul_one, hr_eq]
    have hprod0 : ∏ k : Fin (m + 1), parkingTable τ k =
        (∏ k : Fin m, parkingTable τ k.castSucc) * (r - 1) := by
      rw [Fin.prod_univ_castSucc, hτ_last]
    change (r - 1) * ∏ k : Fin (m + 2), parkingTable π k =
      r * ∏ k : Fin (m + 1), parkingTable τ k
    rw [hprod1, hprod0]; ring
  · have hleft : ((A123 (m + 2)).filter (fun π ↦ biSuffix2 hn1 π = ((1, i), (1, r)))) = ∅ := by
      ext π; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hπ h2; have h1_mem := (mem_biSuffixSet1_perm123_iff (by omega : 1 ≤ m + 2) (i, r)).mp
        (mem_biSuffixSet1_of_mem_biSuffixNext2 (mem_biSuffixNext2.mpr
          ⟨hn1, π, A123_def (m + 2) ▸ hπ, h2, rfl⟩))
      rcases h1_mem with ⟨_, hri, hin⟩ | hnn <;>
        [exact hi_range ⟨by omega, by omega⟩; (cases hnn; exact hi_range ⟨by omega, le_rfl⟩)]
    have hright : ((A123 (m + 1)).filter (fun τ ↦ biSuffix1 hm0 τ = (i - 1, r - 1))) = ∅ := by
      ext τ; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hτ h1; have hmem := (mem_biSuffixSet1_perm123_iff (by omega : 1 ≤ m + 1)
        (i - 1, r - 1)).mp (mem_biSuffixSet1.mpr ⟨hm0, τ, A123_def (m + 1) ▸ hτ, h1⟩)
      rcases hmem with ⟨_, hri, hin⟩ | hnn
      · exact hi_range ⟨by omega, by omega⟩
      · have := congrArg Prod.fst hnn; dsimp at this; exact hi_range ⟨by omega, by omega⟩
    rw [hleft, hright, Finset.sum_empty, Finset.sum_empty]

/-- Cleared-denominator `ℕ` recurrence for `pk123Suffix2` on all valid
`(i, r) ∈ B_n^{(1)}(123)` and `((j, i), (s, r)) ∈ B_n^{(2)}(123; (i, r))` (`2 ≤ n`). -/
theorem pk123Suffix2_rec_nat {n i r j s : ℕ} (hn : 2 ≤ n)
    (hS : (i, r) ∈ biSuffixSet1 n {PatternPerm.perm123})
    (hS' : ((j, i), (s, r)) ∈ biSuffixNext2 n {PatternPerm.perm123} (i, r)) :
    (r = 1 ∧ i < j ∧ pk123Suffix2 n (i, r) ((j, i), (s, r)) = pk123Suffix1 (n - 1) (j - 1, s)) ∨
      (1 < r ∧ j = 1 ∧ s = 1 ∧ (r - 1) * pk123Suffix2 n (i, r) ((j, i), (s, r)) =
        r * pk123Suffix1 (n - 1) (i - 1, r - 1)) := by
  have h1 := (mem_biSuffixSet1_perm123_iff (by omega : 1 ≤ n) (i, r)).mp hS
  have h2 := (mem_biSuffixNext2_perm123_iff hn hS (j, s)).mp hS'
  have hi1 : 1 ≤ i := by rcases h1 with ⟨_, hri, _⟩ | hnn <;> [omega; (cases hnn; omega)]
  have hr1 : 1 ≤ r := by rcases h1 with ⟨h1r, _⟩ | hnn <;> [exact h1r; (cases hnn; omega)]
  by_cases hreq : r = 1
  · subst hreq; rw [ite_eq_left rfl] at h2
    have hij : i < j := by
      rcases h2 with ⟨_, _, hij, _⟩ | hjs
      · exact hij
      · cases hjs; rcases h1 with ⟨_, _, hin⟩ | hnn <;> [omega; (cases hnn; omega)]
    exact Or.inl ⟨rfl, hij, pk123Suffix2_rec_one hn hi1 hij⟩
  · have hr_gt : 1 < r := by omega
    rw [ite_eq_right hreq] at h2
    have hj : j = 1 := congrArg Prod.fst h2; have hs : s = 1 := congrArg Prod.snd h2
    subst hj; subst hs; exact Or.inr ⟨hr_gt, rfl, rfl, pk123Suffix2_rec_gt_one hn hi1 hr_gt⟩

/-- Exact rational recurrence for `pk123Suffix2`: for `2 ≤ n`, `(i, r) ∈ B_n^{(1)}(123)`,
and `((j, i), (s, r)) ∈ B_n^{(2)}(123; (i, r))`, `pk123Suffix2 n (i, r) ((j, i), (s, r))`
equals `pk123Suffix1 (n - 1) (j - 1, s)` when `r = 1 ∧ i < j`, and
`(r / (r - 1)) * pk123Suffix1 (n - 1) (i - 1, r - 1)` otherwise (where `r > 1`, `j = s = 1`). -/
theorem pk123Suffix2_rec_rat {n i r j s : ℕ} (hn : 2 ≤ n)
    (hS : (i, r) ∈ biSuffixSet1 n {PatternPerm.perm123})
    (hS' : ((j, i), (s, r)) ∈ biSuffixNext2 n {PatternPerm.perm123} (i, r)) :
    (pk123Suffix2 n (i, r) ((j, i), (s, r)) : ℚ) =
      if r = 1 ∧ i < j then (pk123Suffix1 (n - 1) (j - 1, s) : ℚ)
      else ((r : ℚ) / ((r : ℚ) - 1)) * (pk123Suffix1 (n - 1) (i - 1, r - 1) : ℚ) := by
  rcases pk123Suffix2_rec_nat hn hS hS' with ⟨rfl, hij, h⟩ | ⟨hr1, rfl, rfl, h⟩
  · rw [ite_eq_left ⟨rfl, hij⟩, h]
  · rw [ite_eq_right (fun ⟨h1, _⟩ ↦ by omega)]
    have hq := congrArg (Nat.cast (R := ℚ)) h
    push_cast [hr1.le] at hq
    have hne : (r : ℚ) - 1 ≠ 0 := fun heq ↦ by
      have h1 : (r : ℚ) = (1 : ℕ) := by rw [Nat.cast_one]; exact sub_eq_zero.mp heq
      have : r = 1 := Nat.cast_injective h1; omega
    rw [div_mul_eq_mul_div, eq_div_iff hne, mul_comm]; exact hq

end ParkingScheme123

end Papers.arxiv_2609_28650
