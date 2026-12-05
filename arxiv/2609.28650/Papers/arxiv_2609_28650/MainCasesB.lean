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

public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2609_28650.SchroderPermScheme

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cases 5 and 6 of the `{1234, 2134}` Parking Bi-Suffix Recurrence (`arXiv:2609.28650`)

Formalization of Cases 5 (`i = r = n`) and 6 (`3 ≤ r < i ≤ n`) of the main bi-suffix recurrence for
`pk(n, i, r)` in Section 4.2 of Lucy Martinez and Doron Zeilberger, *A parking function analog of
the Schröder numbers* (`arXiv:2609.28650`):

1. **Suffix-preserving contiguous block deletion**: `keepSuffixEmb` and `contractBlock`, deleting
   the `d`-element contiguous block `[m - 1, n - 2]` (`m + d = n`) immediately preceding the final
   entry while preserving `{1234, 2134}`-avoidance, shifting the length-1 bi-suffix `(i, r)` to
   `(i - d, r - d)`, and factoring the parking-table product across the prefix, deleted block, and
   final entry.
2. **Unified `π_{n-1} = 1` subcase (`penult_one`)**: `bijOn_penult_one`, `penult_one_mul_sum_eq`,
   `dvd_mul_pk2_pred`, and `penult_one_sum_rat_eq` for `4 ≤ n` and `3 ≤ r ≤ i ≤ n`.
3. **Unified descending-block `(1, r₁, ..., 3, 2)` subcase**: `bijOn_desc_block`,
   `desc_block_mul_sum_eq`, `dvd_two_mul_pk2_sub`, and `desc_block_sum_rat_eq` for `4 ≤ n`,
   `3 ≤ r ≤ i ≤ n`, and `2 ≤ r1 ≤ r - 1`.
4. **Case 5 (`i = r = n`)**: `pk2_rec_i_eq_r_eq_n` and `pk2_rec_i_eq_r_eq_n_nat` for `4 ≤ n`.
5. **Case 6 (`3 ≤ r < i ≤ n`, `otherwise`)**: `bijOn_item2`, `item2_sum_eq`, `pk2_rec_otherwise`,
   and `pk2_rec_otherwise_nat` for `4 ≤ n` and `3 ≤ r < i ≤ n`.

## Main declarations

* `Papers.arxiv_2609_28650`: `keepSuffixEmb`, `contractBlock`, `contractBlock_mem_A1234`,
  `biSuffix1_contractBlock`, `bijOn_penult_one`, `penult_one_mul_sum_eq`, `dvd_mul_pk2_pred`,
  `penult_one_sum_rat_eq`, `bijOn_desc_block`, `desc_block_mul_sum_eq`, `dvd_two_mul_pk2_sub`,
  `desc_block_sum_rat_eq`, `pk2_rec_i_eq_r_eq_n`, `pk2_rec_i_eq_r_eq_n_nat`, `bijOn_item2`,
  `item2_sum_eq`, `pk2_rec_otherwise`, `pk2_rec_otherwise_nat`.

## Source correspondence

Corresponds to Section 4.2 of `main.tex`:
* Main Theorem lines 495–498 and proof Case 4 (`\label{item:case4}`, lines 558–565, using
  `\label{lemm:item1-r1}`): `bijOn_penult_one`, `penult_one_mul_sum_eq`, `penult_one_sum_rat_eq`,
  `bijOn_desc_block`, `desc_block_mul_sum_eq`, `desc_block_sum_rat_eq`, `pk2_rec_i_eq_r_eq_n`,
  `pk2_rec_i_eq_r_eq_n_nat`.
* Main Theorem lines 496–498 and proof Case 5 (`\label{item:case5}`, lines 566–602, using
  `\label{lemm:item2-decreasing}`): `bijOn_item2`, `item2_sum_eq`, `pk2_rec_otherwise`,
  `pk2_rec_otherwise_nat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_28650

open Combinatorics

/-! ### 1. Suffix-preserving contiguous block deletion and splicing -/

section BlockDeletion

/-- Strictly increasing embedding `Fin m ↪o Fin n` (for `1 ≤ m` and `m + d = n`) keeping the prefix
`[0, m - 1)` and mapping the final index `m - 1` to `n - 1`, thereby deleting `[m - 1, n - 2]`. -/
def keepSuffixEmb {m d n : ℕ} (hm : 1 ≤ m) (hmd : m + d = n) : Fin m ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun u : Fin m ↦ if u.val < m - 1 then ⟨u.val, by omega⟩ else ⟨n - 1, by omega⟩)
    (fun u₁ u₂ hlt ↦ by
      have hu₁ : u₁.val < m - 1 := by have := u₂.isLt; have : u₁.val < u₂.val := hlt; omega
      simp only [hu₁, ↓reduceIte]
      split_ifs with hu₂
      · exact Fin.lt_def.mpr hlt
      · exact Fin.lt_def.mpr (by dsimp; omega))

/-- Definitional unfolding of `Papers.arxiv_2609_28650.keepSuffixEmb`. -/
theorem keepSuffixEmb_def {m d n : ℕ} (hm : 1 ≤ m) (hmd : m + d = n) :
    keepSuffixEmb hm hmd =
      OrderEmbedding.ofStrictMono
        (fun u : Fin m ↦ if u.val < m - 1 then ⟨u.val, by omega⟩ else ⟨n - 1, by omega⟩)
        (fun u₁ u₂ hlt ↦ by
          have hu₁ : u₁.val < m - 1 := by have := u₂.isLt; have : u₁.val < u₂.val := hlt; omega
          simp only [hu₁, ↓reduceIte]
          split_ifs with hu₂
          · exact Fin.lt_def.mpr hlt
          · exact Fin.lt_def.mpr (by dsimp; omega)) := rfl

private lemma keepSuffixEmb_val_of_lt {m d n : ℕ} (hm : 1 ≤ m) (hmd : m + d = n) {u : Fin m}
    (hu : u.val < m - 1) : (keepSuffixEmb hm hmd u).val = u.val := by
  change (if u.val < m - 1 then (⟨u.val, by omega⟩ : Fin n) else ⟨n - 1, by omega⟩).val = u.val
  rw [ite_eq_left hu]

private lemma keepSuffixEmb_last {m d n : ℕ} (hm : 1 ≤ m) (hmd : m + d = n) :
    keepSuffixEmb hm hmd ⟨m - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
  ext
  change (if m - 1 < m - 1 then (⟨m - 1, by omega⟩ : Fin n) else ⟨n - 1, by omega⟩).val = n - 1
  rw [ite_eq_right (lt_irrefl _)]

private lemma not_block_keepSuffixEmb {m d n : ℕ} (hm : 1 ≤ m) (h1d : 1 ≤ d) (hmd : m + d = n)
    (u : Fin m) :
    ¬ (m - 1 ≤ (keepSuffixEmb hm hmd u).val ∧ (keepSuffixEmb hm hmd u).val ≤ n - 2) := by
  by_cases hu : u.val < m - 1
  · have := keepSuffixEmb_val_of_lt hm hmd hu; omega
  · rw [(Fin.ext (by dsimp; have := u.isLt; omega) : u = ⟨m - 1, by omega⟩),
      keepSuffixEmb_last hm hmd]; dsimp; omega

private def unkeepSuffix {m n : ℕ} (hm : 1 ≤ m) (x : Fin n) : Fin m :=
  if hx : x.val < m - 1 then ⟨x.val, by omega⟩ else ⟨m - 1, by omega⟩

private lemma keepSuffixEmb_unkeepSuffix {m d n : ℕ} (hm : 1 ≤ m) (hmd : m + d = n) {x : Fin n}
    (hx : ¬ (m - 1 ≤ x.val ∧ x.val ≤ n - 2)) : keepSuffixEmb hm hmd (unkeepSuffix hm x) = x := by
  dsimp only [unkeepSuffix]; split_ifs with hlt
  · exact Fin.ext (keepSuffixEmb_val_of_lt hm hmd (by dsimp; omega))
  · exact (keepSuffixEmb_last hm hmd).trans (Fin.ext (by have := x.isLt; dsimp; omega))

private lemma unkeepSuffix_keepSuffixEmb {m d n : ℕ} (hm : 1 ≤ m) (h1d : 1 ≤ d) (hmd : m + d = n)
    (u : Fin m) : unkeepSuffix hm (keepSuffixEmb hm hmd u) = u :=
  (keepSuffixEmb hm hmd).injective
    (keepSuffixEmb_unkeepSuffix hm hmd (not_block_keepSuffixEmb hm h1d hmd u))

/-- Reduced permutation on `Fin m` obtained from `π : Equiv.Perm (Fin n)` (`m + d = n`) by deleting
the `d` indices `[m - 1, n - 2]` via `keepSuffixEmb` and standardizing. -/
def contractBlock {m d n : ℕ} (hm : 1 ≤ m) (hmd : m + d = n) (π : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin m) :=
  redPerm (subword π (keepSuffixEmb hm hmd)) (subword_injective π.injective (keepSuffixEmb hm hmd))

/-- Definitional unfolding of `Papers.arxiv_2609_28650.contractBlock`. -/
theorem contractBlock_def {m d n : ℕ} (hm : 1 ≤ m) (hmd : m + d = n) (π : Equiv.Perm (Fin n)) :
    contractBlock hm hmd π = redPerm (subword π (keepSuffixEmb hm hmd))
      (subword_injective π.injective (keepSuffixEmb hm hmd)) := rfl

/-- Contracting `[m - 1, n - 2]` preserves `{1234, 2134}`-avoidance. -/
theorem contractBlock_mem_A1234 {m d n : ℕ} (hm : 1 ≤ m) (hmd : m + d = n)
    {π : Equiv.Perm (Fin n)} (hπ : π ∈ A1234 n) : contractBlock hm hmd π ∈ A1234 m := by
  rw [A1234_def] at hπ ⊢; rw [contractBlock_def]
  exact redPerm_subword_mem_avPerm hπ (keepSuffixEmb hm hmd)

private lemma parkingTable_contractBlock_last {m d n r : ℕ} (hm : 1 ≤ m) (hmd : m + d = n)
    (hdr : d < r) {π : Equiv.Perm (Fin n)} (hpt : parkingTable π ⟨n - 1, by omega⟩ = r) :
    parkingTable (contractBlock hm hmd π) ⟨m - 1, by omega⟩ = r - d := by
  let e := keepSuffixEmb hm hmd
  let last : Fin n := ⟨n - 1, by omega⟩; let last' : Fin m := ⟨m - 1, by omega⟩
  have helast : e last' = last := keepSuffixEmb_last hm hmd
  have hiso : IsOrderIsomorphic (contractBlock hm hmd π) (subword π e) :=
    contractBlock_def hm hmd π ▸ isOrderIsomorphic_redPerm (subword π e) _
  have hle_iff : ∀ u₁ u₂ : Fin m,
      contractBlock hm hmd π u₁ ≤ contractBlock hm hmd π u₂ ↔ π (e u₁) ≤ π (e u₂) := fun u₁ u₂ ↦ by
    rw [← not_lt, ← not_lt, (isOrderIsomorphic_def (contractBlock hm hmd π) (subword π e)).mp hiso
      u₂ u₁, subword_apply, subword_apply]
  have hr_char := (parkingTable_eq_iff π last r).mp hpt
  have hrn : r ≤ n := by have := hr_char.2.1; dsimp [last] at this; omega
  refine (parkingTable_eq_iff (contractBlock hm hmd π) last' (r - d)).mpr
    ⟨by omega, by dsimp [last']; omega, fun j hj1 hj2 ↦ ?_, fun hlt ↦ ?_⟩
  · rcases eq_or_lt_of_le hj2 with hjeq | hjlt
    · rw [(Fin.ext hjeq : j = last')]
    · have hej : (e j).val = j.val :=
        keepSuffixEmb_val_of_lt hm hmd (by dsimp [last'] at hjlt; omega)
      rw [hle_iff, helast]
      exact hr_char.2.2.1 (e j) (by dsimp [last, last'] at hj1 ⊢; omega)
        (by dsimp [last]; have := (e j).isLt; omega)
  · have hr_lt : r < last.val + 1 := by dsimp [last, last'] at hlt ⊢; omega
    let j₀ : Fin m := ⟨last'.val - (r - d), by omega⟩
    have hej₀ : e j₀ = ⟨last.val - r, by omega⟩ := Fin.ext
      (by dsimp [e]; rw [keepSuffixEmb_val_of_lt hm hmd (by dsimp [j₀, last']; omega)]
          dsimp [j₀, last, last']; omega)
    exact ((isOrderIsomorphic_def (contractBlock hm hmd π) (subword π e)).mp hiso last' j₀).mpr
      (by simpa only [subword_apply, helast, hej₀] using hr_char.2.2.2 hr_lt)

/-- Whenever `1 ≤ m`, `m + d = n`, `d < r`, and `π` has length-1 bi-suffix `(i, r)`,
`contractBlock hm hmd π` has length-1 bi-suffix `(i - d, r - d)`. -/
theorem biSuffix1_contractBlock {m d n i r : ℕ} (hm : 1 ≤ m) (hmd : m + d = n) (hdr : d < r)
    {π : Equiv.Perm (Fin n)} (hbi : biSuffix1 (by omega) π = (i, r)) :
    biSuffix1 (by omega) (contractBlock hm hmd π) = (i - d, r - d) := by
  let e := keepSuffixEmb hm hmd
  let last : Fin n := ⟨n - 1, by omega⟩; let last' : Fin m := ⟨m - 1, by omega⟩
  have helast : e last' = last := keepSuffixEmb_last hm hmd
  rw [biSuffix1_def] at hbi; obtain ⟨hval, hpt⟩ := Prod.mk.inj hbi
  have hri : r ≤ i := by have := parkingTable_le_val_add_one π last; dsimp [last] at this; omega
  rw [biSuffix1_def]; refine Prod.ext ?_ (parkingTable_contractBlock_last hm hmd hdr hpt)
  change (contractBlock hm hmd π last').val + 1 = i - d
  rw [contractBlock_def, redPerm_apply_add_one, wordRed_def,
    Finset.card_image_of_injective _ (subword_injective π.injective e)]
  let A : Finset (Fin n) := Finset.univ.image e
  let B : Finset (Fin n) := Finset.univ.image fun v : Fin d ↦ (⟨m - 1 + v.val, by omega⟩ : Fin n)
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦ by
    rcases Finset.mem_image.mp hxA with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hxB with ⟨v, _, hv⟩
    exact not_block_keepSuffixEmb hm (by have := v.isLt; omega) hmd u
      (by have hxv := congrArg Fin.val hv; dsimp [e] at hxv; have := v.isLt; omega)
  have hcardA : A.card = m :=
    (Finset.card_image_of_injective _ e.injective).trans (Finset.card_fin m)
  have hcardB : B.card = d := (Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (by
    have := congrArg Fin.val h; dsimp at this; omega))).trans (Finset.card_fin d)
  have huniv : A ∪ B = Finset.univ := Finset.eq_univ_of_card _
    ((Finset.card_union_of_disjoint hdisj).trans (by rw [hcardA, hcardB, hmd, Fintype.card_fin]))
  let S : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ π x < π last
  have hScard : S.card = i - 1 := by
    have hbij : S.card = (Finset.Iio (π last)).card := Finset.card_bij (fun x _ ↦ π x)
      (fun x hx ↦ Finset.mem_Iio.mpr (Finset.mem_filter.mp hx).2) (fun _ _ _ _ h ↦ π.injective h)
      (fun y hy ↦ ⟨π.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa using Finset.mem_Iio.mp hy⟩, π.apply_symm_apply y⟩)
    rw [hbij, Fin.card_Iio]; dsimp [last]; omega
  have hBsub : B ⊆ S := fun x hxB ↦ by
    rcases Finset.mem_image.mp hxB with ⟨v, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, apply_lt_of_le_parkingTable
      (by rw [hpt]; dsimp [last]; omega) (Fin.lt_def.mpr (by dsimp [last]; have := v.isLt; omega))⟩
  have hS_split : S = (A.filter fun x ↦ π x < π last) ∪ B := by
    ext x; have hx_ab := Finset.mem_union.mp (huniv ▸ Finset.mem_univ x)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun hlt ↦ hx_ab.imp (fun hxA ↦ ⟨hxA, hlt⟩) id,
      fun h ↦ h.elim (·.2) (fun hxB ↦ (Finset.mem_filter.mp (hBsub hxB)).2)⟩
  have hAfilt : (Finset.univ.filter fun u : Fin m ↦
      subword π e u < subword π e last').card = (A.filter fun x ↦ π x < π last).card :=
    Finset.card_bij (fun u _ ↦ e u)
      (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem e (Finset.mem_univ u),
        by simpa [subword_apply, helast] using (Finset.mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h ↦ e.injective h) fun x hx ↦ by
        obtain ⟨hxA, hlt⟩ := Finset.mem_filter.mp hx; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hxA
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u,
          by simpa [subword_apply, helast] using hlt⟩, rfl⟩
  have hsum_card : S.card = (A.filter fun x ↦ π x < π last).card + B.card := by
    rw [hS_split, Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_left (Finset.filter_subset _ A) hdisj)]
  rw [hAfilt]; omega

private lemma prod_fin_split_block {m d n : ℕ} (hm : 1 ≤ m) (hmd : m + d = n) (f : Fin n → ℕ) :
    ∏ t : Fin n, f t = (∏ u : Fin (m - 1), f ⟨u.val, by omega⟩) *
        (∏ v : Fin d, f ⟨m - 1 + v.val, by omega⟩) * f ⟨n - 1, by omega⟩ := by
  have hn_eq : (m - 1 + d) + 1 = n := by omega
  rw [(Equiv.prod_comp (finCongr hn_eq) f).symm, Fin.prod_univ_castSucc, Fin.prod_univ_add]
  exact congrArg₂ (· * ·)
    (congrArg₂ (· * ·) (Finset.prod_congr rfl fun _ _ ↦ congrArg f (Fin.ext rfl))
      (Finset.prod_congr rfl fun _ _ ↦ congrArg f (Fin.ext rfl)))
    (congrArg f (Fin.ext (by dsimp; omega)))

private lemma master_prod_parkingTable_contractBlock {m d n : ℕ} (hm : 1 ≤ m) (hmd : m + d = n)
    (π : Equiv.Perm (Fin n)) :
    parkingTable (contractBlock hm hmd π) ⟨m - 1, by omega⟩ * ∏ t : Fin n, parkingTable π t =
      (∏ v : Fin d, parkingTable π ⟨m - 1 + v.val, by omega⟩) * parkingTable π ⟨n - 1, by omega⟩ *
        ∏ u : Fin m, parkingTable (contractBlock hm hmd π) u := by
  let τ := contractBlock hm hmd π
  have hpref : ∀ u : Fin (m - 1),
      parkingTable τ ⟨u.val, by omega⟩ = parkingTable π ⟨u.val, by omega⟩ := fun u ↦ by
    have h := parkingTable_redPerm_subword_of_prefix (m := m - 1) (by omega) (by omega) π
      (keepSuffixEmb hm hmd) (fun t ↦ keepSuffixEmb_val_of_lt hm hmd t.isLt) u
    rwa [← contractBlock_def hm hmd π] at h
  have hτ_split : ∏ u : Fin m, parkingTable τ u =
      (∏ u : Fin (m - 1), parkingTable π ⟨u.val, by omega⟩) * parkingTable τ ⟨m - 1, by omega⟩ := by
    have hm_eq : (m - 1) + 1 = m := by omega
    rw [(Equiv.prod_comp (finCongr hm_eq) (parkingTable τ)).symm, Fin.prod_univ_castSucc]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun u _ ↦
      (congrArg (parkingTable τ) (Fin.ext rfl)).trans (hpref u)) rfl
  rw [prod_fin_split_block hm hmd (parkingTable π), hτ_split]; ring

private lemma sum_bij_of_bijOn {α β : Type*} {S : Finset α} {T : Finset β} {e : α → β}
    {f : α → ℕ} {g : β → ℕ} (hbij : Set.BijOn e S T) (hfg : ∀ x ∈ S, f x = g (e x)) :
    ∑ x ∈ S, f x = ∑ y ∈ T, g y :=
  Finset.sum_bij (fun x _ ↦ e x) (fun _ hx ↦ hbij.mapsTo hx) (fun _ h₁ _ h₂ ↦ hbij.injOn h₁ h₂)
    (fun _ hy ↦ let ⟨x, hx, hex⟩ := hbij.surjOn hy; ⟨x, hx, hex⟩) hfg

private lemma rat_eq_div_mul_of_nat_mul_eq {r d k s p : ℕ} (hdr : d < r) (h : (r - d) * s = k * p) :
    (s : ℚ) = (k : ℚ) / ((r : ℚ) - (d : ℚ)) * (p : ℚ) := by
  have hq : (((r - d) * s : ℕ) : ℚ) = ((k * p : ℕ) : ℚ) := congrArg Nat.cast h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hdr.le] at hq
  have hne : (r : ℚ) - (d : ℚ) ≠ 0 := by
    have : (d : ℚ) < (r : ℚ) := by exact_mod_cast hdr
    linarith
  field_simp [hne]; linarith

/-! #### Generic block-splicing inverse for `contractBlock` -/

private def spliceFun {m d n : ℕ} (hm : 1 ≤ m) (h1d : 1 ≤ d) (hmd : m + d = n)
    (lift : Fin m ↪o Fin n) (blk : Fin d → Fin n) (τ : Equiv.Perm (Fin m)) (x : Fin n) : Fin n :=
  if hx : m - 1 ≤ x.val ∧ x.val ≤ n - 2 then blk ⟨x.val - (m - 1), by omega⟩
  else lift (τ (unkeepSuffix hm x))

private lemma spliceFun_injective {m d n : ℕ} (hm : 1 ≤ m) (h1d : 1 ≤ d) (hmd : m + d = n)
    (lift : Fin m ↪o Fin n) {blk : Fin d → Fin n} (hblk : Function.Injective blk)
    (hdisj : ∀ (w : Fin m) (v : Fin d), lift w ≠ blk v) (τ : Equiv.Perm (Fin m)) :
    Function.Injective (spliceFun hm h1d hmd lift blk τ) := fun x₁ x₂ heq ↦ by
  dsimp only [spliceFun] at heq
  split_ifs at heq with hb₁ hb₂ hb₂
  · have hv := congrArg Fin.val (hblk heq); dsimp at hv; exact Fin.ext (by omega)
  · exact absurd heq.symm (hdisj _ _)
  · exact absurd heq (hdisj _ _)
  · have hu := τ.injective (lift.injective heq)
    rw [← keepSuffixEmb_unkeepSuffix hm hmd hb₁, ← keepSuffixEmb_unkeepSuffix hm hmd hb₂, hu]

private noncomputable def splicePerm {m d n : ℕ} (hm : 1 ≤ m) (h1d : 1 ≤ d) (hmd : m + d = n)
    (lift : Fin m ↪o Fin n) {blk : Fin d → Fin n} (hblk : Function.Injective blk)
    (hdisj : ∀ (w : Fin m) (v : Fin d), lift w ≠ blk v) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (spliceFun hm h1d hmd lift blk τ)
    (Finite.injective_iff_bijective.mp (spliceFun_injective hm h1d hmd lift hblk hdisj τ))

private lemma splicePerm_keepSuffixEmb {m d n : ℕ} (hm : 1 ≤ m) (h1d : 1 ≤ d) (hmd : m + d = n)
    (lift : Fin m ↪o Fin n) {blk : Fin d → Fin n} (hblk : Function.Injective blk)
    (hdisj : ∀ (w : Fin m) (v : Fin d), lift w ≠ blk v) (τ : Equiv.Perm (Fin m)) (u : Fin m) :
    splicePerm hm h1d hmd lift hblk hdisj τ (keepSuffixEmb hm hmd u) = lift (τ u) := by
  change spliceFun hm h1d hmd lift blk τ (keepSuffixEmb hm hmd u) = lift (τ u)
  dsimp only [spliceFun]
  rw [dite_eq_right (not_block_keepSuffixEmb hm h1d hmd u), unkeepSuffix_keepSuffixEmb hm h1d hmd]

private lemma splicePerm_of_block {m d n : ℕ} (hm : 1 ≤ m) (h1d : 1 ≤ d) (hmd : m + d = n)
    (lift : Fin m ↪o Fin n) {blk : Fin d → Fin n} (hblk : Function.Injective blk)
    (hdisj : ∀ (w : Fin m) (v : Fin d), lift w ≠ blk v) (τ : Equiv.Perm (Fin m)) {x : Fin n}
    (hx1 : m - 1 ≤ x.val) (hx2 : x.val ≤ n - 2) :
    splicePerm hm h1d hmd lift hblk hdisj τ x = blk ⟨x.val - (m - 1), by omega⟩ := by
  change spliceFun hm h1d hmd lift blk τ x = _
  dsimp only [spliceFun]; exact dite_eq_left ⟨hx1, hx2⟩

private lemma contractBlock_splicePerm {m d n : ℕ} (hm : 1 ≤ m) (h1d : 1 ≤ d) (hmd : m + d = n)
    (lift : Fin m ↪o Fin n) {blk : Fin d → Fin n} (hblk : Function.Injective blk)
    (hdisj : ∀ (w : Fin m) (v : Fin d), lift w ≠ blk v) (τ : Equiv.Perm (Fin m)) :
    contractBlock hm hmd (splicePerm hm h1d hmd lift hblk hdisj τ) = τ := by
  rw [contractBlock_def]
  refine (eq_redPerm_of_isOrderIsomorphic (p := τ) _
    ((isOrderIsomorphic_def τ _).mpr fun u₁ u₂ ↦ ?_)).symm
  rw [subword_apply, subword_apply, splicePerm_keepSuffixEmb, splicePerm_keepSuffixEmb]
  exact lift.lt_iff_lt.symm

private lemma splicePerm_contractBlock {m d n : ℕ} (hm : 1 ≤ m) (h1d : 1 ≤ d) (hmd : m + d = n)
    (lift : Fin m ↪o Fin n) {blk : Fin d → Fin n} (hblk : Function.Injective blk)
    (hdisj : ∀ (w : Fin m) (v : Fin d), lift w ≠ blk v) {π : Equiv.Perm (Fin n)}
    (hπ_blk : ∀ v : Fin d, π ⟨m - 1 + v.val, by omega⟩ = blk v) :
    splicePerm hm h1d hmd lift hblk hdisj (contractBlock hm hmd π) = π := by
  classical
  let e := keepSuffixEmb hm hmd
  let L : Finset (Fin n) := Finset.univ.image lift; let R : Finset (Fin n) := Finset.univ.image blk
  have hLR_disj : Disjoint L R := Finset.disjoint_left.mpr fun y hyL hyR ↦ by
    rcases Finset.mem_image.mp hyL with ⟨w, _, rfl⟩
    rcases Finset.mem_image.mp hyR with ⟨v, _, hv⟩; exact hdisj w v hv.symm
  have hLR_univ : L ∪ R = Finset.univ := Finset.eq_univ_of_card _
    ((Finset.card_union_of_disjoint hLR_disj).trans (by
      rw [Finset.card_image_of_injective _ lift.injective, Finset.card_image_of_injective _ hblk,
        Finset.card_fin, Finset.card_fin, hmd, Fintype.card_fin]))
  have hex_lift : ∀ u : Fin m, ∃ w : Fin m, lift w = π (e u) := fun u ↦ by
    have hnotR : π (e u) ∉ R := fun hR ↦ by
      rcases Finset.mem_image.mp hR with ⟨v, _, hv⟩
      have heq := π.injective ((hπ_blk v).trans hv)
      exact not_block_keepSuffixEmb hm h1d hmd u
        (by have := congrArg Fin.val heq; dsimp [e] at this; have := v.isLt; omega)
    rcases Finset.mem_image.mp
      ((Finset.mem_union.mp (hLR_univ ▸ Finset.mem_univ (π (e u)))).resolve_right hnotR) with
      ⟨w, _, hw⟩
    exact ⟨w, hw⟩
  let w : Fin m → Fin m := fun u ↦ Classical.choose (hex_lift u)
  have hw_spec : ∀ u : Fin m, lift (w u) = π (e u) := fun u ↦ Classical.choose_spec (hex_lift u)
  have hw_inj : Function.Injective w := fun u₁ u₂ h ↦
    e.injective (π.injective ((hw_spec u₁).symm.trans ((congrArg lift h).trans (hw_spec u₂))))
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective w (Finite.injective_iff_bijective.mp hw_inj)
  have hiso : IsOrderIsomorphic σ (subword π e) :=
    (isOrderIsomorphic_def σ (subword π e)).mpr fun u₁ u₂ ↦ by
      rw [← lift.lt_iff_lt, subword_apply, subword_apply]
      change lift (w u₁) < lift (w u₂) ↔ π (e u₁) < π (e u₂); rw [hw_spec, hw_spec]
  have hτ_eq : contractBlock hm hmd π = σ := by
    rw [contractBlock_def]; exact (eq_redPerm_of_isOrderIsomorphic _ hiso).symm
  rw [hτ_eq]; refine Equiv.Perm.ext fun x ↦ ?_
  by_cases hb : m - 1 ≤ x.val ∧ x.val ≤ n - 2
  · rw [splicePerm_of_block hm h1d hmd lift hblk hdisj σ hb.1 hb.2,
      ← hπ_blk ⟨x.val - (m - 1), by omega⟩]
    exact congrArg π (Fin.ext (by dsimp; omega))
  · have hx_eq := (keepSuffixEmb_unkeepSuffix hm hmd hb).symm
    conv_lhs => rw [hx_eq]
    rw [splicePerm_keepSuffixEmb hm h1d hmd lift hblk hdisj σ]
    exact (hw_spec (unkeepSuffix hm x)).trans (congrArg π hx_eq.symm)

private lemma splicePerm_mem_A1234 {m d n : ℕ} (hm : 1 ≤ m) (h1d : 1 ≤ d) (hmd : m + d = n)
    (lift : Fin m ↪o Fin n) {blk : Fin d → Fin n} (hblk : Function.Injective blk)
    (hdisj : ∀ (w : Fin m) (v : Fin d), lift w ≠ blk v) {τ : Equiv.Perm (Fin m)} (hτ : τ ∈ A1234 m)
    (hno_blk : ∀ a b c : Fin n, a < b → b < c → m - 1 ≤ c.val → c.val ≤ n - 2 →
      splicePerm hm h1d hmd lift hblk hdisj τ a < splicePerm hm h1d hmd lift hblk hdisj τ c →
      splicePerm hm h1d hmd lift hblk hdisj τ b < splicePerm hm h1d hmd lift hblk hdisj τ c → False)
    (hno_end : ∀ a c q : Fin n, a < c → c.val < m - 1 → m - 1 ≤ q.val → q.val ≤ n - 2 →
      splicePerm hm h1d hmd lift hblk hdisj τ a < splicePerm hm h1d hmd lift hblk hdisj τ c →
      splicePerm hm h1d hmd lift hblk hdisj τ c < splicePerm hm h1d hmd lift hblk hdisj τ q →
      False) :
    splicePerm hm h1d hmd lift hblk hdisj τ ∈ A1234 n := by
  let π := splicePerm hm h1d hmd lift hblk hdisj τ
  rw [mem_A1234_iff]; intro a b c q hab hbc hcq ⟨hac, hbc', hcq'⟩
  by_cases hc_blk : m - 1 ≤ c.val ∧ c.val ≤ n - 2
  · exact hno_blk a b c hab hbc hc_blk.1 hc_blk.2 hac hbc'
  · have hc_lt_k : c.val < m - 1 := by have : c.val < q.val := hcq; have := q.isLt; omega
    have hb_lt_k : b.val < m - 1 := lt_trans hbc hc_lt_k
    have ha_lt_k : a.val < m - 1 := lt_trans hab hb_lt_k
    have hq_not_blk : ¬ (m - 1 ≤ q.val ∧ q.val ≤ n - 2) := fun h ↦
      hno_end a c q (lt_trans hab hbc) hc_lt_k h.1 h.2 hac hcq'
    have hea := keepSuffixEmb_unkeepSuffix hm hmd (x := a) (by omega)
    have heb := keepSuffixEmb_unkeepSuffix hm hmd (x := b) (by omega)
    have hec := keepSuffixEmb_unkeepSuffix hm hmd hc_blk
    have heq' := keepSuffixEmb_unkeepSuffix hm hmd hq_not_blk
    have hord : ∀ u₁ u₂ : Fin m,
        π (keepSuffixEmb hm hmd u₁) < π (keepSuffixEmb hm hmd u₂) → τ u₁ < τ u₂ := fun u₁ u₂ h ↦ by
      dsimp only [π] at h
      rw [splicePerm_keepSuffixEmb, splicePerm_keepSuffixEmb, lift.lt_iff_lt] at h; exact h
    exact mem_A1234_iff.mp hτ (unkeepSuffix hm a) (unkeepSuffix hm b) (unkeepSuffix hm c)
      (unkeepSuffix hm q)
      ((keepSuffixEmb hm hmd).lt_iff_lt.mp (by rwa [hea, heb]))
      ((keepSuffixEmb hm hmd).lt_iff_lt.mp (by rwa [heb, hec]))
      ((keepSuffixEmb hm hmd).lt_iff_lt.mp (by rwa [hec, heq']))
      ⟨hord _ _ (by rwa [hea, hec]), hord _ _ (by rwa [heb, hec]), hord _ _ (by rwa [hec, heq'])⟩

/-! #### Specialization to the low-value block `(0, d - 1, ..., 1)` -/

private def lowLift {m d n : ℕ} (hmd : m + d = n) : Fin m ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun w : Fin m ↦ ⟨w.val + d, by omega⟩)
    (fun a b h ↦ Fin.lt_def.mpr (by have : a.val < b.val := h; dsimp; omega))

private def lowBlk {d n : ℕ} (hdn : d < n) (v : Fin d) : Fin n :=
  if v.val = 0 then ⟨0, by omega⟩ else ⟨d - v.val, by omega⟩

private lemma lowBlk_injective {d n : ℕ} (hdn : d < n) : Function.Injective (lowBlk hdn) :=
  fun _ _ h ↦ by
    have hv := congrArg Fin.val h; dsimp only [lowBlk] at hv
    split_ifs at hv <;> exact Fin.ext (by dsimp at hv; omega)

private lemma lowLift_ne_lowBlk {m d n : ℕ} (hmd : m + d = n) (hdn : d < n) (w : Fin m)
    (v : Fin d) : lowLift hmd w ≠ lowBlk hdn v := fun h ↦ by
  have hv := congrArg Fin.val h; change w.val + d = (lowBlk hdn v).val at hv
  dsimp only [lowBlk] at hv; split_ifs at hv <;> (dsimp at hv; omega)

private noncomputable def expandLowBlock {m d n : ℕ} (hm : 1 ≤ m) (h1d : 1 ≤ d)
    (hmd : m + d = n) (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) :=
  splicePerm hm h1d hmd (lowLift hmd) (lowBlk_injective (by omega))
    (lowLift_ne_lowBlk hmd (by omega)) τ

private lemma expandLowBlock_keepSuffixEmb_val {m d n : ℕ} (hm : 1 ≤ m) (h1d : 1 ≤ d)
    (hmd : m + d = n) (τ : Equiv.Perm (Fin m)) (u : Fin m) :
    (expandLowBlock hm h1d hmd τ (keepSuffixEmb hm hmd u)).val = (τ u).val + d := by
  dsimp only [expandLowBlock]; rw [splicePerm_keepSuffixEmb]; rfl

private lemma expandLowBlock_val_of_block {m d n : ℕ} (hm : 1 ≤ m) (h1d : 1 ≤ d)
    (hmd : m + d = n) (τ : Equiv.Perm (Fin m)) {x : Fin n} (hx1 : m - 1 ≤ x.val)
    (hx2 : x.val ≤ n - 2) :
    (expandLowBlock hm h1d hmd τ x).val = if x.val = m - 1 then 0 else n - 2 - x.val + 1 := by
  dsimp only [expandLowBlock]; rw [splicePerm_of_block hm h1d hmd _ _ _ τ hx1 hx2]
  dsimp only [lowBlk]
  by_cases heq : x.val = m - 1
  · rw [ite_eq_left (by omega), ite_eq_left heq]
  · rw [ite_eq_right (by omega), ite_eq_right heq]; dsimp; omega

private lemma expandLowBlock_val_lt_iff {m d n : ℕ} (hm : 1 ≤ m) (h1d : 1 ≤ d)
    (hmd : m + d = n) (τ : Equiv.Perm (Fin m)) (x : Fin n) :
    (expandLowBlock hm h1d hmd τ x).val < d ↔ m - 1 ≤ x.val ∧ x.val ≤ n - 2 := by
  by_cases hb : m - 1 ≤ x.val ∧ x.val ≤ n - 2
  · refine ⟨fun _ ↦ hb, fun _ ↦ ?_⟩
    rw [expandLowBlock_val_of_block hm h1d hmd τ hb.1 hb.2]; split_ifs <;> omega
  · refine ⟨fun hlt ↦ False.elim ?_, fun h ↦ absurd h hb⟩
    rw [← keepSuffixEmb_unkeepSuffix hm hmd hb, expandLowBlock_keepSuffixEmb_val] at hlt; omega

private lemma expandLowBlock_mem_A1234 {m d n : ℕ} (hm : 1 ≤ m) (h1d : 1 ≤ d) (hmd : m + d = n)
    {τ : Equiv.Perm (Fin m)} (hτ : τ ∈ A1234 m) :
    expandLowBlock hm h1d hmd τ ∈ A1234 n := by
  refine splicePerm_mem_A1234 hm h1d hmd (lowLift hmd) (lowBlk_injective (by omega))
    (lowLift_ne_lowBlk hmd (by omega)) hτ (fun a b c hab hbc hc1 hc2 hac hbc' ↦ ?_)
    (fun a c q _ hc_lt hq1 hq2 _ hcq' ↦ ?_)
  · have hc_lt := (expandLowBlock_val_lt_iff hm h1d hmd τ c).mpr ⟨hc1, hc2⟩
    have ha_blk := (expandLowBlock_val_lt_iff hm h1d hmd τ a).mp (lt_trans hac hc_lt)
    have hb_gt : m - 1 < b.val := lt_of_le_of_lt ha_blk.1 hab
    have hvb := expandLowBlock_val_of_block hm h1d hmd τ (le_of_lt hb_gt) (le_trans hbc.le hc2)
    have hvc := expandLowBlock_val_of_block hm h1d hmd τ hc1 hc2
    have hbc_val : (expandLowBlock hm h1d hmd τ b).val < (expandLowBlock hm h1d hmd τ c).val := hbc'
    have : b.val < c.val := hbc
    rw [hvb, hvc, ite_eq_right (by omega), ite_eq_right (by omega)] at hbc_val; omega
  · have hc_ge : d ≤ (expandLowBlock hm h1d hmd τ c).val := not_lt.mp fun h ↦
      by have := (expandLowBlock_val_lt_iff hm h1d hmd τ c).mp h; omega
    have hq_lt := (expandLowBlock_val_lt_iff hm h1d hmd τ q).mpr ⟨hq1, hq2⟩
    have : (expandLowBlock hm h1d hmd τ c).val < (expandLowBlock hm h1d hmd τ q).val := hcq'
    omega

private lemma biSuffix1_expandLowBlock {m d n i r : ℕ} (hm : 1 ≤ m) (h1d : 1 ≤ d)
    (hmd : m + d = n) (hdr : d < r) (hri : r ≤ i) (hin : i ≤ n) {τ : Equiv.Perm (Fin m)}
    (hbi : biSuffix1 (by omega) τ = (i - d, r - d)) :
    biSuffix1 (by omega) (expandLowBlock hm h1d hmd τ) = (i, r) := by
  let last : Fin n := ⟨n - 1, by omega⟩; let last' : Fin m := ⟨m - 1, by omega⟩
  have helast : keepSuffixEmb hm hmd last' = last := keepSuffixEmb_last hm hmd
  rw [biSuffix1_def] at hbi ⊢; obtain ⟨hτ_val, hτ_pt⟩ := Prod.mk.inj hbi
  have hτ_val' : (τ last').val + 1 = i - d := hτ_val
  have hπ_last : (expandLowBlock hm h1d hmd τ last).val + 1 = i := by
    have hv := expandLowBlock_keepSuffixEmb_val hm h1d hmd τ last'; rw [helast] at hv; omega
  refine Prod.ext hπ_last ((parkingTable_eq_iff (expandLowBlock hm h1d hmd τ) last r).mpr
    ⟨by omega, by dsimp [last]; omega, fun j hj1 hj2 ↦ ?_, fun hlt ↦ ?_⟩)
  · rcases eq_or_lt_of_le hj2 with hjeq | hjlt
    · rw [(Fin.ext hjeq : j = last)]
    · by_cases hj_blk : m - 1 ≤ j.val
      · have hj_lt_d := (expandLowBlock_val_lt_iff hm h1d hmd τ j).mpr
          ⟨hj_blk, by dsimp [last] at hjlt; omega⟩
        exact Fin.le_iff_val_le_val.mpr (by omega)
      · let j' : Fin m := ⟨j.val, by omega⟩
        have hej : keepSuffixEmb hm hmd j' = j :=
          Fin.ext (keepSuffixEmb_val_of_lt hm hmd (by dsimp [j']; omega))
        have hτ_le := ((parkingTable_eq_iff τ last' (r - d)).mp hτ_pt).2.2.1 j'
          (by dsimp [j', last, last'] at hj1 ⊢; omega) (by dsimp [j', last']; omega)
        have hvj := expandLowBlock_keepSuffixEmb_val hm h1d hmd τ j'
        have hvl := expandLowBlock_keepSuffixEmb_val hm h1d hmd τ last'
        rw [hej] at hvj; rw [helast] at hvl; have : (τ j').val ≤ (τ last').val := hτ_le
        exact Fin.le_iff_val_le_val.mpr (by omega)
  · have hτ_lt : r - d < last'.val + 1 := by dsimp [last, last'] at hlt ⊢; omega
    have hgt := ((parkingTable_eq_iff τ last' (r - d)).mp hτ_pt).2.2.2 hτ_lt
    let j' : Fin m := ⟨last'.val - (r - d), by omega⟩
    have hej : keepSuffixEmb hm hmd j' = ⟨last.val - r, by omega⟩ := Fin.ext
      (by rw [keepSuffixEmb_val_of_lt hm hmd (by dsimp [j', last']; omega)]
          dsimp [j', last, last']; omega)
    have hvj := expandLowBlock_keepSuffixEmb_val hm h1d hmd τ j'
    have hvl := expandLowBlock_keepSuffixEmb_val hm h1d hmd τ last'
    rw [hej] at hvj; rw [helast] at hvl; have : (τ last').val < (τ j').val := hgt
    exact Fin.lt_def.mpr (by omega)

private lemma expandLowBlock_contractBlock {m d n : ℕ} (hm : 1 ≤ m) (h1d : 1 ≤ d)
    (hmd : m + d = n) {π : Equiv.Perm (Fin n)} (hk0 : (π ⟨m - 1, by omega⟩).val = 0)
    (hdesc : ∀ t : Fin n, m - 1 < t.val → t.val ≤ n - 2 → (π t).val = n - 2 - t.val + 1) :
    expandLowBlock hm h1d hmd (contractBlock hm hmd π) = π := by
  refine splicePerm_contractBlock hm h1d hmd (lowLift hmd) (lowBlk_injective (by omega))
    (lowLift_ne_lowBlk hmd (by omega)) fun v ↦ Fin.ext ?_
  dsimp only [lowBlk]; by_cases hv0 : v.val = 0
  · rw [ite_eq_left hv0]
    exact (congrArg (fun idx ↦ (π idx).val) (Fin.ext (by dsimp; omega))).trans hk0
  · rw [ite_eq_right hv0]
    have := hdesc ⟨m - 1 + v.val, by omega⟩ (by dsimp; omega) (by dsimp; have := v.isLt; omega)
    dsimp at this ⊢; omega

end BlockDeletion

/-! ### 2. Unified `π_{n-1} = 1` subcase (`penult_one`) -/

section PenultOne

/-- Bijection via `contractBlock` between `{π ∈ A1234 n | biSuffix1 π = (i, r) ∧ π_{n-1} = 1}`
and `{τ ∈ A1234 (n - 1) | biSuffix1 τ = (i - 1, r - 1)}` for `4 ≤ n` and `3 ≤ r ≤ i ≤ n`. -/
theorem bijOn_penult_one {n i r : ℕ} (hn : 4 ≤ n) (hr : 3 ≤ r) (hri : r ≤ i) (hin : i ≤ n) :
    Set.BijOn (contractBlock (m := n - 1) (d := 1) (n := n) (by omega) (by omega))
      ↑((A1234 n).filter fun π ↦ biSuffix1 (by omega) π = (i, r) ∧ (π ⟨n - 2, by omega⟩).val = 0)
      ↑((A1234 (n - 1)).filter fun τ ↦ biSuffix1 (by omega) τ = (i - 1, r - 1)) := by
  have hm : 1 ≤ n - 1 := (by omega); have hmd : n - 1 + 1 = n := by omega
  refine ⟨fun π hπ ↦ ?_, fun π₁ h₁ π₂ h₂ heq ↦ ?_, fun τ hτ ↦ ?_⟩
  · have hmem := Finset.mem_filter.mp hπ
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨contractBlock_mem_A1234 hm hmd hmem.1, biSuffix1_contractBlock hm hmd (by omega) hmem.2.1⟩)
  · have hl₁ := expandLowBlock_contractBlock hm le_rfl hmd
      (by simpa [show n - 1 - 1 = n - 2 by omega] using (Finset.mem_filter.mp h₁).2.2)
      (fun _ _ _ ↦ by omega)
    have hl₂ := expandLowBlock_contractBlock hm le_rfl hmd
      (by simpa [show n - 1 - 1 = n - 2 by omega] using (Finset.mem_filter.mp h₂).2.2)
      (fun _ _ _ ↦ by omega)
    exact hl₁.symm.trans ((congrArg (expandLowBlock hm le_rfl hmd) heq).trans hl₂)
  · have hmem := Finset.mem_filter.mp hτ
    refine ⟨expandLowBlock hm le_rfl hmd τ, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨expandLowBlock_mem_A1234 hm le_rfl hmd hmem.1,
        biSuffix1_expandLowBlock hm le_rfl hmd (by omega) hri hin hmem.2, ?_⟩),
      contractBlock_splicePerm hm le_rfl hmd _ _ _ τ⟩
    rw [expandLowBlock_val_of_block hm le_rfl hmd τ (by dsimp; omega) (by dsimp; omega),
      ite_eq_left (by dsimp; omega)]

/-- Cleared-denominator `ℕ` identity for the `π_{n-1} = 1` (`(π ⟨n - 2, _⟩).val = 0`) subcase:
`(r - 1) * S_1 = r * pk2 (n - 1) (i - 1) (r - 1)` for `4 ≤ n` and `3 ≤ r ≤ i ≤ n`. -/
theorem penult_one_mul_sum_eq {n i r : ℕ} (hn : 4 ≤ n) (hr : 3 ≤ r) (hri : r ≤ i) (hin : i ≤ n) :
    (r - 1) * (∑ π ∈ (A1234 n).filter (fun π ↦
        biSuffix1 (by omega) π = (i, r) ∧ (π ⟨n - 2, by omega⟩).val = 0),
        ∏ t : Fin n, parkingTable π t) = r * pk2 (n - 1) (i - 1) (r - 1) := by
  have hm : 1 ≤ n - 1 := (by omega); have hmd : n - 1 + 1 = n := by omega
  rw [pk2_eq_sum_avPerm (by omega), Finset.mul_sum, Finset.mul_sum]
  refine sum_bij_of_bijOn (bijOn_penult_one hn hr hri hin) fun π hπ ↦ ?_
  have hmem := Finset.mem_filter.mp hπ; have hbi := hmem.2.1; have hpen := hmem.2.2
  have hbi' := biSuffix1_contractBlock hm hmd (by omega) hbi; rw [biSuffix1_def] at hbi hbi'
  have hpt_pen : parkingTable π ⟨n - 2, by omega⟩ = 1 :=
    le_antisymm ((parkingTable_le_val_add_one π ⟨n - 2, by omega⟩).trans (by omega))
      (one_le_parkingTable π _)
  have hblk_prod : (∏ v : Fin 1, parkingTable π ⟨n - 1 - 1 + v.val, by omega⟩) = 1 :=
    (Fin.prod_univ_one _).trans
      ((congrArg (parkingTable π) (Fin.ext (by dsimp; omega))).trans hpt_pen)
  have hmaster := master_prod_parkingTable_contractBlock hm hmd π
  rw [(Prod.mk.inj hbi').2, hblk_prod, (Prod.mk.inj hbi).2, one_mul] at hmaster; exact hmaster

/-- Exact `ℕ` divisibility `(r - 1) ∣ r * pk2 (n - 1) (i - 1) (r - 1)` for `4 ≤ n` and
`3 ≤ r ≤ i ≤ n`. -/
theorem dvd_mul_pk2_pred {n i r : ℕ} (hn : 4 ≤ n) (hr : 3 ≤ r) (hri : r ≤ i) (hin : i ≤ n) :
    (r - 1) ∣ r * pk2 (n - 1) (i - 1) (r - 1) :=
  ⟨_, (penult_one_mul_sum_eq hn hr hri hin).symm⟩

/-- Rational division form of `penult_one_mul_sum_eq` for `4 ≤ n` and `3 ≤ r ≤ i ≤ n`. -/
theorem penult_one_sum_rat_eq {n i r : ℕ} (hn : 4 ≤ n) (hr : 3 ≤ r) (hri : r ≤ i) (hin : i ≤ n) :
    ((∑ π ∈ (A1234 n).filter (fun π ↦
          biSuffix1 (by omega) π = (i, r) ∧ (π ⟨n - 2, by omega⟩).val = 0),
        ∏ t : Fin n, parkingTable π t : ℕ) : ℚ) =
      (r : ℚ) / (r - 1 : ℚ) * (pk2 (n - 1) (i - 1) (r - 1) : ℚ) := by
  simpa using rat_eq_div_mul_of_nat_mul_eq (by omega) (penult_one_mul_sum_eq hn hr hri hin)

end PenultOne

/-! ### 3. Unified descending-block `(1, r₁, ..., 3, 2)` subcase -/

section DescendingBlock

/-- Bijection via `contractBlock` between
`{π ∈ A1234 n | biSuffix1 π = (i, r) ∧ (π ⟨n - 2, _⟩).val = 1 ∧ (π ⟨n - 1 - r1, _⟩).val = 0}` and
`{τ ∈ A1234 (n - r1) | biSuffix1 τ = (i - r1, r - r1)}` for `4 ≤ n`, `3 ≤ r ≤ i ≤ n`, and
`2 ≤ r1 ≤ r - 1`. -/
theorem bijOn_desc_block {n i r r1 : ℕ} (hn : 4 ≤ n) (hr : 3 ≤ r) (hri : r ≤ i) (hin : i ≤ n)
    (hr1 : 2 ≤ r1) (hr1r : r1 ≤ r - 1) :
    Set.BijOn (contractBlock (m := n - r1) (d := r1) (n := n) (by omega) (by omega))
      ↑((A1234 n).filter fun π ↦
        biSuffix1 (by omega) π = (i, r) ∧
          (π ⟨n - 2, by omega⟩).val = 1 ∧ (π ⟨n - 1 - r1, by omega⟩).val = 0)
      ↑((A1234 (n - r1)).filter fun τ ↦ biSuffix1 (by omega) τ = (i - r1, r - r1)) := by
  have hm : 1 ≤ n - r1 := (by omega); have h1d : 1 ≤ r1 := (by omega)
  have hmd : n - r1 + r1 = n := by omega
  have hlinv : ∀ π : Equiv.Perm (Fin n), π ∈ (A1234 n).filter (fun π ↦
      biSuffix1 (by omega) π = (i, r) ∧
        (π ⟨n - 2, by omega⟩).val = 1 ∧ (π ⟨n - 1 - r1, by omega⟩).val = 0) →
      expandLowBlock hm h1d hmd (contractBlock hm hmd π) = π := fun π hπ ↦ by
    have hmem := Finset.mem_filter.mp hπ; have hbi := hmem.2.1; rw [biSuffix1_def] at hbi
    have hpt_last : parkingTable π ⟨n - 1, by omega⟩ = r := (Prod.mk.inj hbi).2
    have hdesc := (descending_block_of_penult_two (k := ⟨n - 1 - r1, by omega⟩)
      (by omega) hmem.1 hmem.2.2.1 (by rw [hpt_last]; dsimp; omega) (by dsimp; omega)
      hmem.2.2.2).2.1
    exact expandLowBlock_contractBlock hm h1d hmd
      (by simpa [show n - r1 - 1 = n - 1 - r1 by omega] using hmem.2.2.2)
      fun t ht1 ht2 ↦ hdesc t (by dsimp at ht1 ⊢; omega) ht2
  refine ⟨fun π hπ ↦ ?_, fun π₁ h₁ π₂ h₂ heq ↦ ?_, fun τ hτ ↦ ?_⟩
  · have hmem := Finset.mem_filter.mp hπ
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨contractBlock_mem_A1234 hm hmd hmem.1, biSuffix1_contractBlock hm hmd (by omega) hmem.2.1⟩)
  · exact (hlinv π₁ h₁).symm.trans ((congrArg (expandLowBlock hm h1d hmd) heq).trans (hlinv π₂ h₂))
  · have hmem := Finset.mem_filter.mp hτ
    refine ⟨expandLowBlock hm h1d hmd τ, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨expandLowBlock_mem_A1234 hm h1d hmd hmem.1,
        biSuffix1_expandLowBlock hm h1d hmd (by omega) hri hin hmem.2, ?_, ?_⟩),
      contractBlock_splicePerm hm h1d hmd _ _ _ τ⟩
    · rw [expandLowBlock_val_of_block hm h1d hmd τ (x := ⟨n - 2, by omega⟩)
        (by dsimp; omega) (by dsimp; omega), ite_eq_right (by dsimp; omega)]; dsimp; omega
    · rw [expandLowBlock_val_of_block hm h1d hmd τ (x := ⟨n - 1 - r1, by omega⟩)
        (by dsimp; omega) (by dsimp; omega), ite_eq_left (by dsimp; omega)]

/-- Cleared-denominator `ℕ` identity for the descending-block `(1, r1, ..., 3, 2)` subcase:
`(r - r1) * S_block(r1) = 2 * r * pk2 (n - r1) (i - r1) (r - r1)`. -/
theorem desc_block_mul_sum_eq {n i r r1 : ℕ} (hn : 4 ≤ n) (hr : 3 ≤ r) (hri : r ≤ i)
    (hin : i ≤ n) (hr1 : 2 ≤ r1) (hr1r : r1 ≤ r - 1) :
    (r - r1) * (∑ π ∈ (A1234 n).filter (fun π ↦ biSuffix1 (by omega) π = (i, r) ∧
        (π ⟨n - 2, by omega⟩).val = 1 ∧ (π ⟨n - 1 - r1, by omega⟩).val = 0),
        ∏ t : Fin n, parkingTable π t) = 2 * r * pk2 (n - r1) (i - r1) (r - r1) := by
  have hm : 1 ≤ n - r1 := (by omega); have hmd : n - r1 + r1 = n := by omega
  rw [pk2_eq_sum_avPerm (by omega), Finset.mul_sum, Finset.mul_sum]
  refine sum_bij_of_bijOn (bijOn_desc_block hn hr hri hin hr1 hr1r) fun π hπ ↦ ?_
  have hmem := Finset.mem_filter.mp hπ
  have hbi := hmem.2.1; have hbi' := biSuffix1_contractBlock hm hmd (by omega) hbi
  rw [biSuffix1_def] at hbi hbi'
  have hpt_last : parkingTable π ⟨n - 1, by omega⟩ = r := (Prod.mk.inj hbi).2
  have hpt_blk := (descending_block_of_penult_two (k := ⟨n - 1 - r1, by omega⟩) (by omega)
    hmem.1 hmem.2.2.1 (by rw [hpt_last]; dsimp; omega) (by dsimp; omega) hmem.2.2.2).2.2.2.2.2.1
  have hblk_prod : (∏ v : Fin r1, parkingTable π ⟨n - r1 - 1 + v.val, by omega⟩) = 2 := by
    let v1 : Fin r1 := ⟨1, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v1)]
    have hv1 : parkingTable π ⟨n - r1 - 1 + v1.val, by omega⟩ = 2 := by
      rw [hpt_blk _ (by dsimp [v1]; omega) (by dsimp [v1]; omega),
        ite_eq_left (by dsimp [v1]; omega)]
    have hrest : ∏ v ∈ Finset.univ.erase v1, parkingTable π ⟨n - r1 - 1 + v.val, by omega⟩ = 1 :=
      Finset.prod_eq_one fun v hv ↦ by
        have hv_ne : v.val ≠ 1 := fun h ↦ (Finset.mem_erase.mp hv).1 (Fin.ext h)
        rw [hpt_blk _ (by dsimp; omega) (by dsimp; have := v.isLt; omega),
          ite_eq_right (by dsimp; omega)]
    rw [hv1, hrest, mul_one]
  have hmaster := master_prod_parkingTable_contractBlock hm hmd π
  rw [(Prod.mk.inj hbi').2, hblk_prod, hpt_last] at hmaster; exact hmaster

/-- Exact `ℕ` divisibility `(r - r1) ∣ 2 * r * pk2 (n - r1) (i - r1) (r - r1)`. -/
theorem dvd_two_mul_pk2_sub {n i r r1 : ℕ} (hn : 4 ≤ n) (hr : 3 ≤ r) (hri : r ≤ i) (hin : i ≤ n)
    (hr1 : 2 ≤ r1) (hr1r : r1 ≤ r - 1) : (r - r1) ∣ 2 * r * pk2 (n - r1) (i - r1) (r - r1) :=
  ⟨_, (desc_block_mul_sum_eq hn hr hri hin hr1 hr1r).symm⟩

/-- Rational division form of `desc_block_mul_sum_eq` for `4 ≤ n`, `3 ≤ r ≤ i ≤ n`, and
`2 ≤ r1 ≤ r - 1`. -/
theorem desc_block_sum_rat_eq {n i r r1 : ℕ} (hn : 4 ≤ n) (hr : 3 ≤ r) (hri : r ≤ i) (hin : i ≤ n)
    (hr1 : 2 ≤ r1) (hr1r : r1 ≤ r - 1) :
    ((∑ π ∈ (A1234 n).filter (fun π ↦ biSuffix1 (by omega) π = (i, r) ∧
        (π ⟨n - 2, by omega⟩).val = 1 ∧ (π ⟨n - 1 - r1, by omega⟩).val = 0),
        ∏ t : Fin n, parkingTable π t : ℕ) : ℚ) =
      (2 * r : ℚ) / (r - r1 : ℚ) * (pk2 (n - r1) (i - r1) (r - r1) : ℚ) := by
  simpa [Nat.cast_mul] using
    rat_eq_div_mul_of_nat_mul_eq (by omega) (desc_block_mul_sum_eq hn hr hri hin hr1 hr1r)

end DescendingBlock

/-! ### 4. Partition helpers and Case 5 (`i = r = n`) -/

section CaseFive

private lemma pk2_split_penult_zero_one {n i r : ℕ} (hn : 4 ≤ n) (hr : 3 ≤ r) :
    pk2 n i r =
      (∑ π ∈ (A1234 n).filter (fun π ↦
          biSuffix1 (by omega) π = (i, r) ∧ (π ⟨n - 2, by omega⟩).val = 0),
        ∏ t : Fin n, parkingTable π t) +
      (∑ π ∈ (A1234 n).filter (fun π ↦
          biSuffix1 (by omega) π = (i, r) ∧ (π ⟨n - 2, by omega⟩).val = 1),
        ∏ t : Fin n, parkingTable π t) := by
  rw [pk2_eq_sum_avPerm (by omega), ← Finset.sum_union]
  · congr 1; ext π; simp only [Finset.mem_filter, Finset.mem_union]
    refine ⟨fun ⟨hπ_av, hbi⟩ ↦ ?_, fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.1⟩)
      (fun h2 ↦ ⟨h2.1, h2.2.1⟩)⟩
    rw [biSuffix1_def] at hbi ⊢
    have hpt : parkingTable π ⟨n - 1, by omega⟩ = r := (Prod.mk.inj hbi).2
    have hlt : π ⟨n - 2, by omega⟩ < π ⟨n - 1, by omega⟩ :=
      apply_lt_of_le_parkingTable (by rw [hpt]; dsimp; omega) (Fin.lt_def.mpr (by dsimp; omega))
    exact (val_penult_eq_zero_or_one_of_lt_last (by omega) hπ_av hlt).imp
      (fun h0 ↦ ⟨hπ_av, hbi, h0⟩) (fun h1 ↦ ⟨hπ_av, hbi, h1⟩)
  · refine Finset.disjoint_left.mpr fun π h1 h2 ↦ ?_
    have hv0 := (Finset.mem_filter.mp h1).2.2; have hv1 := (Finset.mem_filter.mp h2).2.2; omega

private lemma pairwiseDisjoint_desc_fiber {n i r hi : ℕ} (hn : 2 ≤ n) (hhi : hi < n) :
    (Finset.Icc 2 hi : Set ℕ).PairwiseDisjoint fun r1 ↦
      (A1234 n).filter fun π ↦
        biSuffix1 (by omega) π = (i, r) ∧
          (π ⟨n - 2, by omega⟩).val = 1 ∧ (π ⟨n - 1 - r1, by omega⟩).val = 0 := by
  intro r1 hr1 r2 hr2 hne
  obtain ⟨_, hr1_hi⟩ := Finset.mem_Icc.mp hr1; obtain ⟨_, hr2_hi⟩ := Finset.mem_Icc.mp hr2
  refine Finset.disjoint_left.mpr fun π h1 h2 ↦ hne ?_
  have hv1 := (Finset.mem_filter.mp h1).2.2.2; have hv2 := (Finset.mem_filter.mp h2).2.2.2
  have hinj := congrArg Fin.val (π.injective (Fin.ext (hv1.trans hv2.symm)))
  dsimp at hinj; omega

private lemma penult_two_split {n i r : ℕ} (hn : 4 ≤ n) (hr : 3 ≤ r) (hri : r ≤ i) (hin : i ≤ n) :
    (A1234 n).filter (fun π ↦
        biSuffix1 (by omega) π = (i, r) ∧ (π ⟨n - 2, by omega⟩).val = 1) =
      (A1234 n).filter (fun π ↦
          biSuffix1 (by omega) π = (i, r) ∧
            (π ⟨n - 2, by omega⟩).val = 1 ∧ (π.symm ⟨0, by omega⟩).val < n - r - 1) ∪
        (Finset.Icc 2 (r - 1)).biUnion (fun r1 ↦
          (A1234 n).filter (fun π ↦
            biSuffix1 (by omega) π = (i, r) ∧
              (π ⟨n - 2, by omega⟩).val = 1 ∧ (π ⟨n - 1 - r1, by omega⟩).val = 0)) := by
  ext π; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc]
  refine ⟨fun ⟨hπ_av, hbi, hpen⟩ ↦ ?_, fun h ↦ ?_⟩
  · let a := π.symm ⟨0, by omega⟩
    have ha_val : (π a).val = 0 := congrArg Fin.val (π.apply_symm_apply _)
    by_cases ha_lt : a.val < n - r - 1
    · exact Or.inl ⟨hπ_av, hbi, hpen, ha_lt⟩
    · rw [biSuffix1_def] at hbi
      have hpt : parkingTable π ⟨n - 1, by omega⟩ = r := (Prod.mk.inj hbi).2
      have hlast : (π ⟨n - 1, by omega⟩).val + 1 = i := (Prod.mk.inj hbi).1
      have ha_lo : n - r ≤ a.val := by
        rcases eq_or_lt_of_le (hri.trans hin) with rfl | hrlt
        · omega
        · have ha_ne_nr : a.val ≠ n - r - 1 := fun h ↦ by
            have hgt := ((parkingTable_eq_iff π ⟨n - 1, by omega⟩ r).mp hpt).2.2.2 (by dsimp; omega)
            rw [(Fin.ext (by dsimp; omega) : (⟨n - 1 - r, by omega⟩ : Fin n) = a)] at hgt
            have : (π ⟨n - 1, by omega⟩).val < (π a).val := hgt; omega
          omega
      have ha_ne_last : a.val ≠ n - 1 := fun h ↦ by
        rw [← (Fin.ext h : a = ⟨n - 1, by omega⟩), ha_val] at hlast; omega
      have ha_ne_pen : a.val ≠ n - 2 := fun h ↦ by
        rw [← (Fin.ext h : a = ⟨n - 2, by omega⟩), ha_val] at hpen; omega
      have ha_hi : a.val ≤ n - 3 := by have := a.isLt; omega
      exact Or.inr ⟨n - 1 - a.val, ⟨by omega, by omega⟩, hπ_av,
        by rw [biSuffix1_def]; exact Prod.ext hlast hpt, hpen,
        (congrArg (fun idx ↦ (π idx).val) (Fin.ext (by dsimp; omega))).trans ha_val⟩
  · rcases h with ⟨hπ_av, hbi, hpen, _⟩ | ⟨_, _, hπ_av, hbi, hpen, _⟩ <;> exact ⟨hπ_av, hbi, hpen⟩

private lemma disjoint_item2_desc_biUnion {n i r : ℕ} (hn : 4 ≤ n) :
    Disjoint
      ((A1234 n).filter fun π ↦
        biSuffix1 (by omega) π = (i, r) ∧
          (π ⟨n - 2, by omega⟩).val = 1 ∧ (π.symm ⟨0, by omega⟩).val < n - r - 1)
      ((Finset.Icc 2 (r - 1)).biUnion fun r1 ↦
        (A1234 n).filter fun π ↦
          biSuffix1 (by omega) π = (i, r) ∧
            (π ⟨n - 2, by omega⟩).val = 1 ∧ (π ⟨n - 1 - r1, by omega⟩).val = 0) := by
  refine Finset.disjoint_left.mpr fun π h1 h2 ↦ ?_
  have ha_lt := (Finset.mem_filter.mp h1).2.2.2
  rcases Finset.mem_biUnion.mp h2 with ⟨r1, hr1, h2'⟩
  obtain ⟨_, hr1_hi⟩ := Finset.mem_Icc.mp hr1; have hv := (Finset.mem_filter.mp h2').2.2.2
  have hsymm : π.symm ⟨0, by omega⟩ = ⟨n - 1 - r1, by omega⟩ :=
    π.injective (by rw [π.apply_symm_apply]; exact Fin.ext hv.symm)
  rw [hsymm] at ha_lt; dsimp at ha_lt; omega

/-- Diagonal recurrence for `pk2 n n n` (`i = r = n`, `4 ≤ n`) over `ℚ`:
`pk(n, n, n) = (n / (n - 1)) * pk(n - 1, n - 1, n - 1)` plus the sum over `2 ≤ r1 ≤ n - 1` of
`(2n / (n - r1)) * pk(n - r1, n - r1, n - r1)`. -/
theorem pk2_rec_i_eq_r_eq_n {n : ℕ} (hn : 4 ≤ n) :
    (pk2 n n n : ℚ) =
      (n : ℚ) / (n - 1 : ℚ) * (pk2 (n - 1) (n - 1) (n - 1) : ℚ) +
        ∑ r1 ∈ Finset.Icc 2 (n - 1),
          (2 * n : ℚ) / (n - r1 : ℚ) * (pk2 (n - r1) (n - r1) (n - r1) : ℚ) := by
  rw [pk2_split_penult_zero_one hn (by omega), Nat.cast_add,
    penult_one_sum_rat_eq hn (by omega) le_rfl le_rfl]
  congr 1
  rw [penult_two_split hn (by omega) le_rfl le_rfl,
    Finset.sum_union (disjoint_item2_desc_biUnion hn),
    Finset.sum_eq_zero (fun π hπ ↦ by have := (Finset.mem_filter.mp hπ).2.2.2; omega), zero_add,
    Finset.sum_biUnion (pairwiseDisjoint_desc_fiber (by omega) (by omega)), Nat.cast_sum]
  exact Finset.sum_congr rfl fun r1 hr1 ↦
    desc_block_sum_rat_eq hn (by omega) le_rfl le_rfl (Finset.mem_Icc.mp hr1).1
      (Finset.mem_Icc.mp hr1).2

/-- Exact `ℕ`-division version of `pk2_rec_i_eq_r_eq_n` for `4 ≤ n` (each division is exact by
`dvd_mul_pk2_pred` and `dvd_two_mul_pk2_sub`). -/
theorem pk2_rec_i_eq_r_eq_n_nat {n : ℕ} (hn : 4 ≤ n) :
    pk2 n n n = n * pk2 (n - 1) (n - 1) (n - 1) / (n - 1) +
        ∑ r1 ∈ Finset.Icc 2 (n - 1), 2 * n * pk2 (n - r1) (n - r1) (n - r1) / (n - r1) := by
  rw [pk2_split_penult_zero_one hn (by omega)]; congr 1
  · rw [← penult_one_mul_sum_eq hn (i := n) (r := n) (by omega) le_rfl le_rfl,
      Nat.mul_div_right _ (by omega)]
  · rw [penult_two_split hn (by omega) le_rfl le_rfl,
      Finset.sum_union (disjoint_item2_desc_biUnion hn),
      Finset.sum_eq_zero (fun π hπ ↦ by have := (Finset.mem_filter.mp hπ).2.2.2; omega), zero_add,
      Finset.sum_biUnion (pairwiseDisjoint_desc_fiber (by omega) (by omega))]
    refine Finset.sum_congr rfl fun r1 hr1 ↦ ?_
    obtain ⟨hr1_lo, hr1_hi⟩ := Finset.mem_Icc.mp hr1
    rw [← desc_block_mul_sum_eq hn (by omega) le_rfl le_rfl hr1_lo hr1_hi,
      Nat.mul_div_right _ (by omega)]

end CaseFive

/-! ### 5. Case 6 (`3 ≤ r < i ≤ n`, `otherwise`) -/

section CaseSix

private def item2Lift {n r : ℕ} (hr : 3 ≤ r) (hrn : r < n) : Fin (n - r + 1) ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun w : Fin (n - r + 1) ↦
      ⟨if w.val = 0 then 0 else w.val + (r - 1), by have := w.isLt; split_ifs <;> omega⟩)
    (fun a b h ↦ Fin.lt_def.mpr (by have : a.val < b.val := h; dsimp; split_ifs <;> omega))

private def item2Blk {n r : ℕ} (hrn : r < n) (v : Fin (r - 1)) : Fin n :=
  ⟨r - 1 - v.val, by omega⟩

private lemma item2Blk_injective {n r : ℕ} (hrn : r < n) : Function.Injective (item2Blk hrn) :=
  fun v₁ v₂ h ↦ Fin.ext (by
    have hv := congrArg Fin.val h; dsimp [item2Blk] at hv
    have := v₁.isLt; have := v₂.isLt; omega)

private lemma item2Lift_ne_item2Blk {n r : ℕ} (hr : 3 ≤ r) (hrn : r < n) (w : Fin (n - r + 1))
    (v : Fin (r - 1)) : item2Lift hr hrn w ≠ item2Blk hrn v := fun h ↦ by
  have hv := congrArg Fin.val h
  change (if w.val = 0 then 0 else w.val + (r - 1)) = r - 1 - v.val at hv
  have := v.isLt; split_ifs at hv <;> omega

private noncomputable def expandItem2 {n r : ℕ} (hr : 3 ≤ r) (hrn : r < n)
    (τ : Equiv.Perm (Fin (n - r + 1))) : Equiv.Perm (Fin n) :=
  splicePerm (m := n - r + 1) (d := r - 1) (by omega) (by omega) (by omega) (item2Lift hr hrn)
    (item2Blk_injective hrn) (item2Lift_ne_item2Blk hr hrn) τ

private lemma expandItem2_keepSuffixEmb_val {n r : ℕ} (hr : 3 ≤ r) (hrn : r < n)
    (τ : Equiv.Perm (Fin (n - r + 1))) (u : Fin (n - r + 1)) :
    (expandItem2 hr hrn τ
        (keepSuffixEmb (m := n - r + 1) (d := r - 1) (by omega) (by omega) u)).val =
      if (τ u).val = 0 then 0 else (τ u).val + (r - 1) := by
  dsimp only [expandItem2]; rw [splicePerm_keepSuffixEmb]; rfl

private lemma expandItem2_keepSuffixEmb_lt_iff {n r : ℕ} (hr : 3 ≤ r) (hrn : r < n)
    (τ : Equiv.Perm (Fin (n - r + 1))) (u₁ u₂ : Fin (n - r + 1)) :
    expandItem2 hr hrn τ
        (keepSuffixEmb (m := n - r + 1) (d := r - 1) (by omega) (by omega) u₁) <
      expandItem2 hr hrn τ
        (keepSuffixEmb (m := n - r + 1) (d := r - 1) (by omega) (by omega) u₂) ↔
      τ u₁ < τ u₂ := by
  dsimp only [expandItem2]; rw [splicePerm_keepSuffixEmb, splicePerm_keepSuffixEmb]
  exact (item2Lift hr hrn).lt_iff_lt

private lemma expandItem2_val_of_block {n r : ℕ} (hr : 3 ≤ r) (hrn : r < n)
    (τ : Equiv.Perm (Fin (n - r + 1))) {x : Fin n} (hx1 : n - r ≤ x.val) (hx2 : x.val ≤ n - 2) :
    (expandItem2 hr hrn τ x).val = n - 1 - x.val := by
  dsimp only [expandItem2]
  rw [splicePerm_of_block (m := n - r + 1) (d := r - 1) (by omega) (by omega) (by omega) _ _ _ τ
    (by omega) hx2]
  dsimp [item2Blk]; omega

private lemma expandItem2_mem_block_iff {n r : ℕ} (hr : 3 ≤ r) (hrn : r < n)
    (τ : Equiv.Perm (Fin (n - r + 1))) (x : Fin n) :
    (1 ≤ (expandItem2 hr hrn τ x).val ∧ (expandItem2 hr hrn τ x).val < r) ↔
      n - r ≤ x.val ∧ x.val ≤ n - 2 := by
  by_cases hblk : n - r ≤ x.val ∧ x.val ≤ n - 2
  · refine ⟨fun _ ↦ hblk, fun _ ↦ ?_⟩
    rw [expandItem2_val_of_block hr hrn τ hblk.1 hblk.2]; omega
  · refine ⟨fun hmem ↦ False.elim ?_, fun h ↦ absurd h hblk⟩
    have hx' : ¬ (n - r + 1 - 1 ≤ x.val ∧ x.val ≤ n - 2) := by omega
    rw [← keepSuffixEmb_unkeepSuffix (m := n - r + 1) (d := r - 1) (by omega) (by omega) hx',
      expandItem2_keepSuffixEmb_val] at hmem
    split_ifs at hmem <;> omega

private lemma expandItem2_mem_A1234_and_props {n i r : ℕ} (hr : 3 ≤ r) (hri : r < i)
    (hin : i < n) {τ : Equiv.Perm (Fin (n - r + 1))} (hτ : τ ∈ A1234 (n - r + 1))
    (hbi : biSuffix1 (by omega) τ = (i - r + 1, 1)) :
    let π := expandItem2 hr (by omega) τ
    π ∈ A1234 n ∧ biSuffix1 (by omega) π = (i, r) ∧
      (π ⟨n - 2, by omega⟩).val = 1 ∧ (π.symm ⟨0, by omega⟩).val < n - r - 1 := by
  intro π
  have hm : 1 ≤ n - r + 1 := by omega
  have hmd : n - r + 1 + (r - 1) = n := by omega
  rw [biSuffix1_def] at hbi; obtain ⟨hτ_last, hτ_pt⟩ := Prod.mk.inj hbi
  let last_τ : Fin (n - r + 1) := ⟨n - r + 1 - 1, by omega⟩
  have hlast_τ_val : (τ last_τ).val = i - r := by dsimp [last_τ] at hτ_last ⊢; omega
  have hτ_pen_gt : τ last_τ < τ ⟨last_τ.val - 1, by dsimp [last_τ]; omega⟩ :=
    ((parkingTable_eq_iff τ last_τ 1).mp hτ_pt).2.2.2 (by dsimp [last_τ]; omega)
  let a' := τ.symm ⟨0, by omega⟩
  have ha'_val : (τ a').val = 0 := congrArg Fin.val (τ.apply_symm_apply _)
  have ha'_lt : a'.val < n - r - 1 := by
    have h1 : a'.val ≠ n - r := fun h ↦ by
      rw [(Fin.ext (by dsimp [last_τ]; omega) : a' = last_τ), hlast_τ_val] at ha'_val; omega
    have h2 : a'.val ≠ n - r - 1 := fun h ↦ by
      have ha_eq : a' = ⟨last_τ.val - 1, by dsimp [last_τ]; omega⟩ :=
        Fin.ext (by dsimp [last_τ]; omega)
      have : (τ last_τ).val < (τ a').val := ha_eq ▸ hτ_pen_gt; omega
    have := a'.isLt; omega
  have hπ_a : π ⟨a'.val, by omega⟩ = ⟨0, by omega⟩ := by
    have hea : keepSuffixEmb hm hmd a' = ⟨a'.val, by omega⟩ :=
      Fin.ext (keepSuffixEmb_val_of_lt hm hmd (by omega))
    refine Fin.ext ?_; rw [← hea]; dsimp only [π]
    rw [expandItem2_keepSuffixEmb_val, ite_eq_left ha'_val]
  have hπ_symm0 : π.symm ⟨0, by omega⟩ = ⟨a'.val, by omega⟩ :=
    π.injective ((π.apply_symm_apply _).trans hπ_a.symm)
  have hlt_r_iff : ∀ x : Fin n, (π x).val < r ↔ x.val = a'.val ∨ (n - r ≤ x.val ∧ x.val ≤ n - 2) :=
    fun x ↦ ⟨fun hlt ↦ by
      by_cases h0 : (π x).val = 0
      · exact Or.inl (congrArg Fin.val
          (π.injective (Fin.ext (h0.trans (congrArg Fin.val hπ_a).symm))))
      · exact Or.inr ((expandItem2_mem_block_iff hr (by omega) τ x).mp
          ⟨by change 1 ≤ (π x).val; omega, hlt⟩),
      fun h ↦ h.elim (fun hxa ↦ by rw [(Fin.ext hxa : x = ⟨a'.val, by omega⟩), hπ_a]; dsimp; omega)
        fun hblk ↦ ((expandItem2_mem_block_iff hr (by omega) τ x).mpr hblk).2⟩
  have hπ_av : π ∈ A1234 n :=
    splicePerm_mem_A1234 hm (by omega) hmd (item2Lift hr (by omega))
      (item2Blk_injective (by omega)) (item2Lift_ne_item2Blk hr (by omega)) hτ
      (fun p q s hpq hqs hs1 hs2 hps hqs' ↦ by
        have hs_lt_r : (π s).val < r := (hlt_r_iff s).mpr (Or.inr ⟨by omega, hs2⟩)
        have hp_or := (hlt_r_iff p).mp (lt_trans hps hs_lt_r)
        have hq_or := (hlt_r_iff q).mp (lt_trans hqs' hs_lt_r)
        have hq_blk : n - r ≤ q.val ∧ q.val ≤ n - 2 := hq_or.elim
          (fun _ ↦ by rcases hp_or with _ | _ <;> [have : p.val < q.val := hpq; skip] <;> omega) id
        have hvq := expandItem2_val_of_block hr (by omega) τ hq_blk.1 hq_blk.2
        have hvs := expandItem2_val_of_block hr (by omega) τ (by omega) hs2
        have : (expandItem2 hr (by omega) τ q).val < (expandItem2 hr (by omega) τ s).val := hqs'
        have : q.val < s.val := hqs; omega)
      (fun p s t _ hs_lt ht1 ht2 hps hst' ↦ by
        have hs_ge_r : r ≤ (π s).val := not_lt.mp fun hlt ↦
          ((hlt_r_iff s).mp hlt).elim (fun hsa ↦ by
            change π p < π s at hps
            rw [(Fin.ext hsa : s = ⟨a'.val, by omega⟩), hπ_a] at hps; exact Nat.not_lt_zero _ hps)
            (fun _ ↦ by omega)
        have ht_lt_r := (hlt_r_iff t).mpr (Or.inr ⟨by omega, ht2⟩)
        have : (π s).val < (π t).val := hst'; omega)
  have hπ_last_val : (π ⟨n - 1, by omega⟩).val + 1 = i := by
    have hv := expandItem2_keepSuffixEmb_val hr (by omega) τ last_τ
    rw [keepSuffixEmb_last hm hmd, hlast_τ_val, ite_eq_right (by omega)] at hv
    dsimp only [π]; omega
  have hπ_pt : parkingTable π ⟨n - 1, by omega⟩ = r := by
    refine (parkingTable_eq_iff π ⟨n - 1, by omega⟩ r).mpr ⟨by omega, by dsimp; omega,
      fun j hj1 hj2 ↦ ?_, fun _ ↦ ?_⟩
    · rcases eq_or_lt_of_le hj2 with hjeq | hjlt
      · rw [(Fin.ext hjeq : j = ⟨n - 1, by omega⟩)]
      · dsimp at hj1 hjlt
        have hj_v := expandItem2_val_of_block hr (by omega) τ (x := j) (by omega) (by omega)
        exact Fin.le_iff_val_le_val.mpr (by dsimp only [π] at hπ_last_val ⊢; omega)
    · let u_pen : Fin (n - r + 1) := ⟨last_τ.val - 1, by dsimp [last_τ]; omega⟩
      have hep : keepSuffixEmb hm hmd u_pen = ⟨n - 1 - r, by omega⟩ :=
        Fin.ext ((keepSuffixEmb_val_of_lt hm hmd (by dsimp [u_pen, last_τ]; omega)).trans
          (by dsimp [u_pen, last_τ]; omega))
      have hlt' := (expandItem2_keepSuffixEmb_lt_iff hr (by omega) τ last_τ u_pen).mpr hτ_pen_gt
      rwa [keepSuffixEmb_last hm hmd, hep] at hlt'
  have hπ_pen : (π ⟨n - 2, by omega⟩).val = 1 := by
    dsimp only [π]
    rw [expandItem2_val_of_block hr (by omega) τ (by dsimp; omega) (by dsimp; omega)]; dsimp; omega
  exact ⟨hπ_av, by rw [biSuffix1_def]; exact Prod.ext hπ_last_val hπ_pt, hπ_pen,
    by rw [hπ_symm0]; dsimp; exact ha'_lt⟩

private lemma item2_block_eq_and_pt {n i r : ℕ} (hr : 3 ≤ r) (hri : r < i) (hin : i < n)
    {π : Equiv.Perm (Fin n)} (hπ_av : π ∈ A1234 n) (hbi : biSuffix1 (by omega) π = (i, r))
    (hpen : (π ⟨n - 2, by omega⟩).val = 1) (ha_lt : (π.symm ⟨0, by omega⟩).val < n - r - 1) :
    (∀ t : Fin n, n - r ≤ t.val → t.val ≤ n - 2 → (π t).val + 1 = n - t.val) ∧
      (∀ t : Fin n, n - r ≤ t.val → t.val ≤ n - 2 → parkingTable π t = 1) := by
  rw [biSuffix1_def] at hbi; obtain ⟨hlast_v, hpt⟩ := Prod.mk.inj hbi
  have hgt_i : i < (π ⟨n - r - 1, by omega⟩).val + 1 := by
    have hgt := ((parkingTable_eq_iff π ⟨n - 1, by omega⟩ r).mp hpt).2.2.2 (by dsimp; omega)
    have hidx : (⟨n - 1 - r, by omega⟩ : Fin n) = ⟨n - r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx] at hgt; have : (π ⟨n - 1, by omega⟩).val < (π ⟨n - r - 1, by omega⟩).val := hgt; omega
  have hlt_i : ∀ t : Fin n, n - r ≤ t.val → t.val ≤ n - 3 → (π t).val + 1 < i := fun t ht1 ht2 ↦ by
    have hlt := apply_lt_of_le_parkingTable (i := ⟨n - 1, by omega⟩) (j := t)
      (by rw [hpt]; dsimp; omega) (Fin.lt_def.mpr (by dsimp; omega))
    have : (π t).val < (π ⟨n - 1, by omega⟩).val := hlt; omega
  exact lemma_item2_decreasing (a := π.symm ⟨0, by omega⟩) (by omega) (by omega) (by omega) hri
    hlast_v (by omega) (by omega) (by simp [π.apply_symm_apply]) hlt_i hπ_av hgt_i

private lemma expandItem2_contractBlock {n i r : ℕ} (hr : 3 ≤ r) (hri : r < i) (hin : i < n)
    {π : Equiv.Perm (Fin n)} (hπ_av : π ∈ A1234 n) (hbi : biSuffix1 (by omega) π = (i, r))
    (hpen : (π ⟨n - 2, by omega⟩).val = 1) (ha_lt : (π.symm ⟨0, by omega⟩).val < n - r - 1) :
    expandItem2 hr (by omega)
      (contractBlock (m := n - r + 1) (d := r - 1) (by omega) (by omega) π) = π := by
  have hdec := (item2_block_eq_and_pt hr hri hin hπ_av hbi hpen ha_lt).1
  refine splicePerm_contractBlock (m := n - r + 1) (d := r - 1) (by omega) (by omega) (by omega)
    (item2Lift hr (by omega)) (item2Blk_injective (by omega)) (item2Lift_ne_item2Blk hr (by omega))
    fun v ↦ Fin.ext ?_
  have := hdec ⟨n - r + 1 - 1 + v.val, by omega⟩ (by dsimp; omega)
    (by dsimp; have := v.isLt; omega)
  dsimp [item2Blk] at this ⊢; omega

/-- Bijection via `contractBlock` for the `π_{n-1} = 2`, `π_a = 1` (`a < n - r - 1`) subcase of
Case 6 when `4 ≤ n` and `3 ≤ r < i < n`. -/
theorem bijOn_item2 {n i r : ℕ} (hn : 4 ≤ n) (hr : 3 ≤ r) (hri : r < i) (hin : i < n) :
    Set.BijOn (contractBlock (m := n - r + 1) (d := r - 1) (n := n) (by omega) (by omega))
      ↑((A1234 n).filter fun π ↦ biSuffix1 (by omega) π = (i, r) ∧
        (π ⟨n - 2, by omega⟩).val = 1 ∧ (π.symm ⟨0, by omega⟩).val < n - r - 1)
      ↑((A1234 (n - r + 1)).filter fun τ ↦ biSuffix1 (by omega) τ = (i - r + 1, 1)) := by
  have hm : 1 ≤ n - r + 1 := (by omega); have hmd : n - r + 1 + (r - 1) = n := by omega
  refine ⟨fun π hπ ↦ ?_, fun π₁ h₁ π₂ h₂ heq ↦ ?_, fun τ hτ ↦ ?_⟩
  · have hmem := Finset.mem_filter.mp hπ
    have hbi' := biSuffix1_contractBlock hm hmd (by omega) hmem.2.1
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨contractBlock_mem_A1234 hm hmd hmem.1,
      by simpa [show i - (r - 1) = i - r + 1 by omega,
        show r - (r - 1) = 1 by omega] using hbi'⟩)
  · have m₁ := Finset.mem_filter.mp h₁; have m₂ := Finset.mem_filter.mp h₂
    have l₁ := expandItem2_contractBlock hr hri hin m₁.1 m₁.2.1 m₁.2.2.1 m₁.2.2.2
    have l₂ := expandItem2_contractBlock hr hri hin m₂.1 m₂.2.1 m₂.2.2.1 m₂.2.2.2
    exact l₁.symm.trans ((congrArg (expandItem2 hr (by omega)) heq).trans l₂)
  · have hmem := Finset.mem_filter.mp hτ
    have hp := expandItem2_mem_A1234_and_props hr hri hin hmem.1 hmem.2
    exact ⟨expandItem2 hr (by omega) τ,
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩),
      contractBlock_splicePerm hm (by omega) hmd _ _ _ τ⟩

/-- Exact identity for the `a < n - r - 1` subcase of Case 6 (`4 ≤ n`, `3 ≤ r < i ≤ n`):
`S_item2 = r * pk2 (n - r + 1) (i - r + 1) 1`. -/
theorem item2_sum_eq {n i r : ℕ} (hn : 4 ≤ n) (hr : 3 ≤ r) (hri : r < i) (hin : i ≤ n) :
    (∑ π ∈ (A1234 n).filter (fun π ↦ biSuffix1 (by omega) π = (i, r) ∧
        (π ⟨n - 2, by omega⟩).val = 1 ∧ (π.symm ⟨0, by omega⟩).val < n - r - 1),
      ∏ t : Fin n, parkingTable π t) = r * pk2 (n - r + 1) (i - r + 1) 1 := by
  rcases eq_or_lt_of_le hin with rfl | hilt
  · rw [pk2_self_eq_zero_of_lt (by omega), mul_zero]
    refine Finset.sum_eq_zero fun π hπ ↦ ?_
    have hbi := (Finset.mem_filter.mp hπ).2.1; rw [biSuffix1_def] at hbi
    obtain ⟨hlast, hpt⟩ := Prod.mk.inj hbi
    have hle := parkingRunLength_eq_succ_of_forall_le (w := π) (i := ⟨i - 1, by omega⟩)
      fun j _ ↦ Fin.le_iff_val_le_val.mpr (by have := (π j).isLt; omega)
    rw [parkingTable_def] at hpt; dsimp at hle; omega
  · have hm : 1 ≤ n - r + 1 := (by omega); have hmd : n - r + 1 + (r - 1) = n := by omega
    rw [pk2_eq_sum_avPerm (by omega), Finset.mul_sum]
    refine sum_bij_of_bijOn (bijOn_item2 hn hr hri hilt) fun π hπ ↦ ?_
    have hmem := Finset.mem_filter.mp hπ
    have hbi := hmem.2.1; have hbi' := biSuffix1_contractBlock hm hmd (by omega) hbi
    have hpt_blk := (item2_block_eq_and_pt hr hri hilt hmem.1 hbi hmem.2.2.1 hmem.2.2.2).2
    rw [biSuffix1_def] at hbi hbi'
    have hpt_last' : parkingTable (contractBlock hm hmd π) ⟨n - r + 1 - 1, by omega⟩ = 1 :=
      (Prod.mk.inj hbi').2.trans (by omega)
    have hblk_prod : (∏ v : Fin (r - 1), parkingTable π ⟨n - r + 1 - 1 + v.val, by omega⟩) = 1 :=
      Finset.prod_eq_one fun v _ ↦ hpt_blk _ (by dsimp; omega) (by dsimp; have := v.isLt; omega)
    have hmaster := master_prod_parkingTable_contractBlock hm hmd π
    rw [hpt_last', one_mul, hblk_prod, one_mul, (Prod.mk.inj hbi).2] at hmaster; exact hmaster

/-- General recurrence for `pk2 n i r` when `4 ≤ n` and `3 ≤ r < i ≤ n` over `ℚ`:
`pk(n, i, r) = (r / (r - 1)) * pk(n - 1, i - 1, r - 1) + r * pk(n - r + 1, i - r + 1, 1)` plus
the sum over `2 ≤ r1 ≤ r - 1` of `(2r / (r - r1)) * pk(n - r1, i - r1, r - r1)`. -/
theorem pk2_rec_otherwise {n i r : ℕ} (hn : 4 ≤ n) (hr : 3 ≤ r) (hri : r < i) (hin : i ≤ n) :
    (pk2 n i r : ℚ) =
      (r : ℚ) / (r - 1 : ℚ) * (pk2 (n - 1) (i - 1) (r - 1) : ℚ) +
        (r : ℚ) * (pk2 (n - r + 1) (i - r + 1) 1 : ℚ) +
        ∑ r1 ∈ Finset.Icc 2 (r - 1),
          (2 * r : ℚ) / (r - r1 : ℚ) * (pk2 (n - r1) (i - r1) (r - r1) : ℚ) := by
  rw [pk2_split_penult_zero_one hn hr, Nat.cast_add, penult_one_sum_rat_eq hn hr hri.le hin,
    add_assoc]
  congr 1
  rw [penult_two_split hn hr hri.le hin,
    Finset.sum_union (disjoint_item2_desc_biUnion hn), Nat.cast_add,
    item2_sum_eq hn hr hri hin, Nat.cast_mul]
  congr 1
  rw [Finset.sum_biUnion (pairwiseDisjoint_desc_fiber (by omega) (by omega)), Nat.cast_sum]
  exact Finset.sum_congr rfl fun r1 hr1 ↦
    desc_block_sum_rat_eq hn hr hri.le hin (Finset.mem_Icc.mp hr1).1 (Finset.mem_Icc.mp hr1).2

/-- Exact `ℕ`-division version of `pk2_rec_otherwise` for `4 ≤ n` and `3 ≤ r < i ≤ n` (each
division is exact by `dvd_mul_pk2_pred` and `dvd_two_mul_pk2_sub`). -/
theorem pk2_rec_otherwise_nat {n i r : ℕ} (hn : 4 ≤ n) (hr : 3 ≤ r) (hri : r < i) (hin : i ≤ n) :
    pk2 n i r = r * pk2 (n - 1) (i - 1) (r - 1) / (r - 1) + r * pk2 (n - r + 1) (i - r + 1) 1 +
        ∑ r1 ∈ Finset.Icc 2 (r - 1), 2 * r * pk2 (n - r1) (i - r1) (r - r1) / (r - r1) := by
  rw [pk2_split_penult_zero_one hn hr, add_assoc]; congr 1
  · rw [← penult_one_mul_sum_eq hn hr hri.le hin, Nat.mul_div_right _ (by omega)]
  · rw [penult_two_split hn hr hri.le hin,
      Finset.sum_union (disjoint_item2_desc_biUnion hn), item2_sum_eq hn hr hri hin]
    congr 1
    rw [Finset.sum_biUnion (pairwiseDisjoint_desc_fiber (by omega) (by omega))]
    refine Finset.sum_congr rfl fun r1 hr1 ↦ ?_
    obtain ⟨hr1_lo, hr1_hi⟩ := Finset.mem_Icc.mp hr1
    rw [← desc_block_mul_sum_eq hn hr hri.le hin hr1_lo hr1_hi, Nat.mul_div_right _ (by omega)]

end CaseSix

end Papers.arxiv_2609_28650
