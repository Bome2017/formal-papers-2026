module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Daugherty, Michaela Fahnestock,
   Shawn Huxtable, Michael Larson, Nourah Al Munayes, Storey Peacock, "Counting and constructing
   Latin tableaux", arXiv:2610.29291v1, https://arxiv.org/abs/2610.29291v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29291.Basic

import Mathlib.Data.Fin.VecNotation

/-!
# Structural Results on Wide Partitions and Indecomposability

CFGV properties of wide partitions, the lower-subpartition criterion for wideness, extremal size
bounds, Latin fillings for strict and nearly-strict partitions, and indecomposability results from
Section 2 of Daugherty et al. (`arXiv:2610.29291`).

## Main declarations

- `Papers.arxiv_2610_29291.isWide_of_forall_isLowerSubpartition`,
  `Papers.arxiv_2610_29291.isWide_iff_forall_isLowerSubpartition`: Proposition 2.4 (CFGV
  lower-subpartition criterion).
- `Papers.arxiv_2610_29291.lt_rowLen_rev_of_isWide`,
  `Papers.arxiv_2610_29291.staircase_le_of_isWide`,
  `Papers.arxiv_2610_29291.isWide_partAdd_singleCol`,
  `Papers.arxiv_2610_29291.isWide_partAdd`,
  `Papers.arxiv_2610_29291.isWide_of_colLen_le_rowLen_last`: CFGV properties (1)--(4).
- `Papers.arxiv_2610_29291.min_rowLen_zero_of_isWide`,
  `Papers.arxiv_2610_29291.exists_isWide_card_eq_rowLen_zero`,
  `Papers.arxiv_2610_29291.max_colLen_zero_of_isWide`,
  `Papers.arxiv_2610_29291.exists_isWide_card_eq_colLen_zero`: extremal first-part and
  length bounds for wide partitions of size `n` (Propositions 2.7 and 2.8).
- `Papers.arxiv_2610_29291.isLatin_of_isStrictPartition`,
  `Papers.arxiv_2610_29291.isWide_of_isStrictPartition`,
  `Papers.arxiv_2610_29291.isLatin_of_eq_first_strict_tail`: explicit Latin fillings for
  strict partitions and partitions with repeated top row and strict tail (Lemma 2.9).
- `Papers.arxiv_2610_29291.not_isDecomposable_of_hasSquareCorner`,
  `Papers.arxiv_2610_29291.exists_rowLen_eq_succ_of_not_isDecomposable`,
  `Papers.arxiv_2610_29291.isStrictPartition_and_isWide_indecomposable_iff_staircase`:
  indecomposability criteria and staircase characterization (Propositions 2.10 and 2.11).

## Source correspondence

Corresponds to Section 2 of Daugherty et al. (`arXiv:2610.29291`).
-/

@[expose] public section

namespace Papers.arxiv_2610_29291

open scoped BigOperators Finset
open YoungDiagram (IsSubpartition IsLowerSubpartition IsWide IsLatin LatinTableau
  isSubpartition_iff_exists_strictMono isLowerSubpartition_iff_eraseFirstRow_iterate isWide_bot)

/-! ### Lower-Subpartition Criterion and CFGV Properties -/

private theorem dominates_transpose_iff_card_col_le (μ : YoungDiagram) :
    μ.Dominates μ.transpose ↔
      ∀ k : ℕ, ∑ i ∈ Finset.range k, μ.colLen i ≤ ∑ i ∈ Finset.range k, μ.rowLen i := by
  rw [YoungDiagram.dominates_iff]
  refine forall_congr' fun k ↦ ?_
  simp only [YoungDiagram.rowLen_transpose]

private theorem sum_colLen_eq_sum_min (μ : YoungDiagram) (k : ℕ) :
    ∑ j ∈ Finset.range k, μ.colLen j =
      ∑ i ∈ Finset.range (μ.colLen 0), min k (μ.rowLen i) := by
  have h1 : ∑ j ∈ Finset.range k, μ.colLen j =
      (μ.cells.filter fun c ↦ c.2 < k).card := by
    have htr : (μ.cells.filter fun c ↦ c.2 < k).card =
        (μ.transpose.cells.filter fun c ↦ c.1 < k).card := by
      refine Finset.card_equiv (Equiv.prodComm ℕ ℕ) fun c ↦ ?_
      simp
    rw [htr, ← YoungDiagram.sum_range_rowLen_eq_card_filter_fst]
    exact Finset.sum_congr rfl fun j _ ↦ (μ.rowLen_transpose j).symm
  have hmaps : ∀ c ∈ μ.cells.filter (fun c ↦ c.2 < k),
      c.1 ∈ Finset.range (μ.colLen 0) := fun c hc ↦
    Finset.mem_range.mpr (YoungDiagram.lt_colLen_zero_of_mem
      ((YoungDiagram.mem_cells _).mp (Finset.mem_filter.mp hc).1))
  rw [h1, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfib : ((μ.cells.filter fun c ↦ c.2 < k).filter fun c ↦ c.1 = i) =
      (Finset.range (min k (μ.rowLen i))).image fun j ↦ (i, j) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, lt_min_iff,
      YoungDiagram.mem_cells, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hab, hbk⟩, rfl⟩
      exact ⟨b, ⟨hbk, YoungDiagram.mem_iff_lt_rowLen.mp hab⟩, rfl, rfl⟩
    · rintro ⟨j, ⟨hjk, hij⟩, rfl, rfl⟩
      exact ⟨⟨YoungDiagram.mem_iff_lt_rowLen.mpr hij, hjk⟩, rfl⟩
  rw [hfib, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2, Finset.card_range]

/-- **Chow–Fan–Goemans–Vondrák lower-subpartition criterion**: if every lower subpartition `ν`
of `lam` dominates its transpose `ν.transpose`, then `lam` is wide. -/
theorem isWide_of_forall_isLowerSubpartition {lam : YoungDiagram}
    (hlower : ∀ ν : YoungDiagram, IsLowerSubpartition ν lam → ν.Dominates ν.transpose) :
    IsWide lam := by
  rw [YoungDiagram.isWide_iff]
  intro μ hμ
  rw [dominates_transpose_iff_card_col_le]
  intro k
  by_cases hk : μ.colLen 0 ≤ k
  · have hsum_rhs : ∑ i ∈ Finset.range k, μ.rowLen i = μ.card :=
      (YoungDiagram.card_eq_sum_range_rowLen μ hk).symm
    have hsum_lhs : ∑ i ∈ Finset.range k, μ.colLen i ≤ μ.card := by
      have htr : ∑ i ∈ Finset.range k, μ.colLen i =
          (μ.transpose.cells.filter fun c ↦ c.1 < k).card := by
        rw [← YoungDiagram.sum_range_rowLen_eq_card_filter_fst]
        exact Finset.sum_congr rfl fun i _ ↦ (μ.rowLen_transpose i).symm
      rw [htr, ← μ.card_transpose]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have hk_lt : k < μ.colLen 0 := Nat.lt_of_not_le hk
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  obtain ⟨f, hf, hspec⟩ := isSubpartition_iff_exists_strictMono.mp hμ
  have hf_ge : ∀ t ≤ k - 1, t ≤ f t := by
    intro t _
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have h1 := ih (by omega)
      have h2 : f t < f (t + 1) := hf (Nat.lt_add_one t)
      omega
  have hf_le_sub : ∀ t < k, f t ≤ f (k - 1) - (k - 1 - t) := by
    intro t ht
    have hle : t ≤ k - 1 := by omega
    have hdiff : k - 1 - t + f t ≤ f (k - 1) := by
      suffices ∀ d, t + d ≤ k - 1 → f t + d ≤ f (t + d) by
        have := this (k - 1 - t) (by omega)
        rw [Nat.add_sub_of_le hle] at this
        omega
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := ih (by omega)
        have h2 : f (t + d) < f (t + (d + 1)) := hf (by omega)
        omega
    have := hf_ge (k - 1) le_rfl
    omega
  set a := f (k - 1) - (k - 1)
  have ha_add : ∀ t < k, f t ≤ a + t := fun t ht ↦ by
    have h1 := hf_le_sub t ht
    have h2 := hf_ge (k - 1) le_rfl
    omega
  let ν : YoungDiagram := (YoungDiagram.eraseFirstRow^[a]) lam
  have hν_lower : IsLowerSubpartition ν lam :=
    isLowerSubpartition_iff_eraseFirstRow_iterate.mpr ⟨a, rfl⟩
  have hν_row : ∀ i : ℕ, ν.rowLen i = lam.rowLen (i + a) := fun i ↦ by
    change ((YoungDiagram.eraseFirstRow^[a]) lam).rowLen i = lam.rowLen (i + a)
    clear hν_lower
    induction a generalizing i with
    | zero => simp
    | succ a ih =>
      rw [Function.iterate_succ_apply', YoungDiagram.rowLen_eraseFirstRow, ih]
      congr 1
      omega
  have hfk_ge : k - 1 ≤ f (k - 1) := hf_ge (k - 1) le_rfl
  have hν_dom := (dominates_transpose_iff_card_col_le ν).mp (hlower ν hν_lower) k
  have hcol_μ : ∑ j ∈ Finset.range k, μ.colLen j =
      (∑ i ∈ Finset.range k, min k (μ.rowLen i)) +
        ∑ i ∈ Finset.Ico k (μ.colLen 0), min k (μ.rowLen i) := by
    rw [sum_colLen_eq_sum_min, ← Finset.sum_range_add_sum_Ico _ hk_lt.le]
  have hcol_ν : ∑ j ∈ Finset.range k, ν.colLen j =
      (∑ i ∈ Finset.range k, min k (ν.rowLen i)) +
        ∑ i ∈ Finset.Ico k (ν.colLen 0), min k (ν.rowLen i) := by
    have hknu : k ≤ ν.colLen 0 := by
      have hfk : f (k - 1) < lam.colLen 0 := (hspec (k - 1) (by omega)).1
      have hpos : 0 < ν.rowLen (k - 1) := by
        rw [hν_row, show k - 1 + a = f (k - 1) by omega]
        exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hfk)
      have hlt_col : k - 1 < ν.colLen 0 :=
        YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hpos)
      omega
    rw [sum_colLen_eq_sum_min, ← Finset.sum_range_add_sum_Ico _ hknu]
  have hhead : ∑ i ∈ Finset.range k, (μ.rowLen i - min k (μ.rowLen i)) ≥
      ∑ i ∈ Finset.range k, (ν.rowLen i - min k (ν.rowLen i)) := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht' := Finset.mem_range.mp ht
    have hle_row : ν.rowLen t ≤ μ.rowLen t := by
      rw [hν_row, (hspec t (ht'.trans hk_lt)).2, add_comm]
      exact lam.rowLen_anti _ _ (ha_add t ht')
    omega
  have htail : ∑ i ∈ Finset.Ico k (μ.colLen 0), min k (μ.rowLen i) ≤
      ∑ i ∈ Finset.Ico k (ν.colLen 0), min k (ν.rowLen i) := by
    have hinj : Set.InjOn (fun i ↦ f i - a) (Finset.Ico k (μ.colLen 0) : Set ℕ) := by
      intro i₁ hi₁ i₂ hi₂ heq
      rcases Finset.mem_Ico.mp hi₁ with ⟨h1, _⟩
      rcases Finset.mem_Ico.mp hi₂ with ⟨h2, _⟩
      have ha1 : a + (k - 1) < f i₁ := by
        have := hf (show k - 1 < i₁ by omega)
        omega
      have ha2 : a + (k - 1) < f i₂ := by
        have := hf (show k - 1 < i₂ by omega)
        omega
      dsimp only at heq
      exact hf.injective (by omega)
    have hmaps : ∀ i ∈ Finset.Ico k (μ.colLen 0),
        f i - a ∈ Finset.Ico k (ν.colLen 0) := by
      intro i hi
      rcases Finset.mem_Ico.mp hi with ⟨hik, him⟩
      have hfi_gt : a + (k - 1) < f i := by
        have h1 : f (k - 1) < f i := hf (by omega)
        omega
      have hfi_lt : f i < lam.colLen 0 := (hspec i him).1
      have hpos : 0 < ν.rowLen (f i - a) := by
        rw [hν_row, Nat.sub_add_cancel (by omega)]
        exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hfi_lt)
      have hcol := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hpos)
      exact Finset.mem_Ico.mpr ⟨by omega, hcol⟩
    have hsub : (Finset.Ico k (μ.colLen 0)).image (fun i ↦ f i - a) ⊆
        Finset.Ico k (ν.colLen 0) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hmaps i hi
    calc ∑ i ∈ Finset.Ico k (μ.colLen 0), min k (μ.rowLen i)
        = ∑ i ∈ Finset.Ico k (μ.colLen 0), min k (ν.rowLen (f i - a)) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rcases Finset.mem_Ico.mp hi with ⟨hik, him⟩
          have hfi_gt : a + (k - 1) < f i := by
            have := hf (show k - 1 < i by omega)
            have := hf_ge (k - 1) le_rfl
            omega
          rw [(hspec i him).2, hν_row, Nat.sub_add_cancel (by omega)]
      _ = ∑ y ∈ (Finset.Ico k (μ.colLen 0)).image (fun i ↦ f i - a), min k (ν.rowLen y) :=
          (Finset.sum_image (f := fun y ↦ min k (ν.rowLen y)) hinj).symm
      _ ≤ ∑ y ∈ Finset.Ico k (ν.colLen 0), min k (ν.rowLen y) :=
          Finset.sum_le_sum_of_subset hsub
  have hgap_μ : ∑ i ∈ Finset.range k, μ.rowLen i =
      (∑ i ∈ Finset.range k, min k (μ.rowLen i)) +
        ∑ i ∈ Finset.range k, (μ.rowLen i - min k (μ.rowLen i)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by omega
  have hgap_ν : ∑ i ∈ Finset.range k, ν.rowLen i =
      (∑ i ∈ Finset.range k, min k (ν.rowLen i)) +
        ∑ i ∈ Finset.range k, (ν.rowLen i - min k (ν.rowLen i)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by omega
  omega

/-- A Young diagram `lam` is wide if and only if every lower subpartition `ν` of `lam` dominates
`ν.transpose`. -/
theorem isWide_iff_forall_isLowerSubpartition {lam : YoungDiagram} :
    IsWide lam ↔ ∀ ν : YoungDiagram, IsLowerSubpartition ν lam → ν.Dominates ν.transpose :=
  ⟨fun h _ hν ↦ (h.isLowerSubpartition hν).dominates_transpose,
    isWide_of_forall_isLowerSubpartition⟩

/-- For a wide Young diagram `lam`, `i < lam.rowLen (lam.colLen 0 - 1 - i)` holds for every
`i < lam.colLen 0`. -/
theorem lt_rowLen_rev_of_isWide {lam : YoungDiagram} (h : IsWide lam) {i : ℕ}
    (hi : i < lam.colLen 0) : i < lam.rowLen (lam.colLen 0 - 1 - i) := by
  let ν : YoungDiagram := (YoungDiagram.eraseFirstRow^[lam.colLen 0 - 1 - i]) lam
  have hν_lower : IsLowerSubpartition ν lam :=
    isLowerSubpartition_iff_eraseFirstRow_iterate.mpr ⟨lam.colLen 0 - 1 - i, rfl⟩
  have hν_row : ∀ r : ℕ, ν.rowLen r = lam.rowLen (r + (lam.colLen 0 - 1 - i)) := fun r ↦ by
    change ((YoungDiagram.eraseFirstRow^[lam.colLen 0 - 1 - i]) lam).rowLen r =
      lam.rowLen (r + (lam.colLen 0 - 1 - i))
    clear hν_lower
    generalize lam.colLen 0 - 1 - i = a
    induction a generalizing r with
    | zero => simp
    | succ a ih =>
      rw [Function.iterate_succ_apply', YoungDiagram.rowLen_eraseFirstRow, ih]
      congr 1
      omega
  have hcol_le := (h.isLowerSubpartition hν_lower).colLen_zero_le_rowLen_zero
  have hi1 : i < ν.colLen 0 := by
    have hpos : 0 < ν.rowLen i := by
      rw [hν_row, show i + (lam.colLen 0 - 1 - i) = lam.colLen 0 - 1 by omega]
      exact YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
    exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hpos)
  have h0 : ν.rowLen 0 = lam.rowLen (lam.colLen 0 - 1 - i) := by
    rw [hν_row, zero_add]
  omega

/-- Every wide diagram `lam` contains the staircase `YoungDiagram.staircase (lam.colLen 0)`. -/
theorem staircase_le_of_isWide {lam : YoungDiagram} (h : IsWide lam) :
    YoungDiagram.staircase (lam.colLen 0) ≤ lam := by
  rw [YoungDiagram.le_iff_forall_rowLen_le]
  intro i
  rw [YoungDiagram.staircase_def, YoungDiagram.rowLen_shiftedStaircase, zero_add]
  split_ifs with hi
  · have hlt := lt_rowLen_rev_of_isWide h (i := lam.colLen 0 - 1 - i) (by omega)
    rw [show lam.colLen 0 - 1 - (lam.colLen 0 - 1 - i) = i by omega] at hlt
    omega
  · exact Nat.zero_le _

/-- Adding a single column `singleCol h` of height `h ≤ lam.colLen 0 + 1` to a wide Young
diagram `lam` yields a wide Young diagram. -/
theorem isWide_partAdd_singleCol {lam : YoungDiagram} (hlam : IsWide lam) {h : ℕ}
    (hh : h ≤ lam.colLen 0 + 1) : IsWide (partAdd lam (singleCol h)) := by
  apply isWide_of_forall_isLowerSubpartition
  intro ν hν
  obtain ⟨k, hk⟩ := YoungDiagram.isLowerSubpartition_iff.mp hν
  have hν_eq : ν = partAdd ((YoungDiagram.eraseFirstRow^[k]) lam) (singleCol (h - k)) := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    rw [hk, rowLen_partAdd, rowLen_partAdd, rowLen_singleCol, rowLen_singleCol]
    have hrow : ((YoungDiagram.eraseFirstRow^[k]) lam).rowLen i = lam.rowLen (i + k) := by
      clear hk
      induction k generalizing i with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', YoungDiagram.rowLen_eraseFirstRow, ih]
        congr 1
        omega
    rw [hrow]
    split_ifs <;> omega
  rw [hν_eq]
  set μ := (YoungDiagram.eraseFirstRow^[k]) lam
  have hμ_wide : IsWide μ := hlam.isLowerSubpartition
    (isLowerSubpartition_iff_eraseFirstRow_iterate.mpr ⟨k, rfl⟩)
  have hμ_dom := hμ_wide.dominates_transpose
  have hh' : h - k ≤ μ.colLen 0 + 1 := by
    have hcolμ : μ.colLen 0 = lam.colLen 0 - k := by
      refine eq_of_forall_lt_iff fun i ↦ ?_
      rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
      have hrow : μ.rowLen i = lam.rowLen (i + k) := by
        change ((YoungDiagram.eraseFirstRow^[k]) lam).rowLen i = lam.rowLen (i + k)
        clear hν_eq hμ_wide hμ_dom hh hk
        induction k generalizing i with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply', YoungDiagram.rowLen_eraseFirstRow, ih]
          congr 1
          omega
      rw [hrow, ← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
      omega
    omega
  rw [dominates_transpose_iff_card_col_le]
  intro r
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have hμ_r1 := ((dominates_transpose_iff_card_col_le μ).mp hμ_dom) (r - 1)
  have hμ_r := ((dominates_transpose_iff_card_col_le μ).mp hμ_dom) r
  set t := h - k
  have ht_le : t ≤ μ.colLen 0 + 1 := hh'
  by_cases htr : t ≤ r
  · rw [sum_colLen_eq_sum_min]
    have hM_le : (partAdd μ (singleCol t)).colLen 0 ≤ max r (μ.colLen 0) := by
      rw [colLen_zero_partAdd, colLen_zero_singleCol]
      exact max_le (le_max_right _ _) (htr.trans (le_max_left _ _))
    have hsum_col_ext :
        ∑ i ∈ Finset.range ((partAdd μ (singleCol t)).colLen 0),
          min r ((partAdd μ (singleCol t)).rowLen i) =
        ∑ i ∈ Finset.range (max r (μ.colLen 0)),
          min r ((partAdd μ (singleCol t)).rowLen i) := by
      refine Finset.sum_subset (Finset.range_subset_range.mpr hM_le) fun i hi hi' ↦ ?_
      have hi0 : (partAdd μ (singleCol t)).colLen 0 ≤ i :=
        Nat.le_of_not_lt (by simpa [Finset.mem_range] using hi')
      rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hi0, min_zero]
    have hsum_row_ext :
        ∑ i ∈ Finset.range r, (partAdd μ (singleCol t)).rowLen i =
        (∑ i ∈ Finset.range r, μ.rowLen i) + t := by
      have h1 : ∑ i ∈ Finset.range r, (partAdd μ (singleCol t)).rowLen i =
          (∑ i ∈ Finset.range r, μ.rowLen i) +
            ∑ i ∈ Finset.range r, (singleCol t).rowLen i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ rowLen_partAdd μ (singleCol t) i
      have h2 : ∑ i ∈ Finset.range r, (singleCol t).rowLen i = t := by
        simp only [rowLen_singleCol, Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one,
          mul_zero]
        have hfil : (Finset.range r).filter (fun x ↦ x < t) = Finset.range t := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨And.right, fun h ↦ ⟨h.trans_le htr, h⟩⟩
        rw [hfil, Finset.card_range, add_zero]
      exact h1.trans (congrArg ((∑ i ∈ Finset.range r, μ.rowLen i) + ·) h2)
    have hsum_μ_col_ext :
        ∑ i ∈ Finset.range (μ.colLen 0), min r (μ.rowLen i) =
        ∑ i ∈ Finset.range (max r (μ.colLen 0)), min r (μ.rowLen i) := by
      refine Finset.sum_subset (Finset.range_subset_range.mpr (le_max_right _ _)) fun i hi hi' ↦ ?_
      have hi0 : μ.colLen 0 ≤ i := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hi')
      rw [YoungDiagram.rowLen_eq_zero_of_colLen_le hi0, min_zero]
    rw [hsum_col_ext, ← Finset.sum_range_add_sum_Ico _ (le_max_left r (μ.colLen 0))]
    have hsplit_μ : ∑ i ∈ Finset.range (max r (μ.colLen 0)), min r (μ.rowLen i) =
        (∑ i ∈ Finset.range r, min r (μ.rowLen i)) +
          ∑ i ∈ Finset.Ico r (max r (μ.colLen 0)), min r (μ.rowLen i) :=
      (Finset.sum_range_add_sum_Ico _ (le_max_left r (μ.colLen 0))).symm
    have htail_eq :
        ∑ i ∈ Finset.Ico r (max r (μ.colLen 0)),
          min r ((partAdd μ (singleCol t)).rowLen i) =
        ∑ i ∈ Finset.Ico r (max r (μ.colLen 0)), min r (μ.rowLen i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hir : r ≤ i := (Finset.mem_Ico.mp hi).1
      rw [rowLen_partAdd, rowLen_singleCol, ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero]
    have hhead_le :
        (∑ i ∈ Finset.range r, ((partAdd μ (singleCol t)).rowLen i -
          min r ((partAdd μ (singleCol t)).rowLen i))) ≥
        ∑ i ∈ Finset.range r, (μ.rowLen i - min r (μ.rowLen i)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [rowLen_partAdd]
      omega
    have hgap1 : ∑ i ∈ Finset.range r, (partAdd μ (singleCol t)).rowLen i =
        (∑ i ∈ Finset.range r, min r ((partAdd μ (singleCol t)).rowLen i)) +
          ∑ i ∈ Finset.range r, ((partAdd μ (singleCol t)).rowLen i -
            min r ((partAdd μ (singleCol t)).rowLen i)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by omega
    have hgap2 : ∑ i ∈ Finset.range r, μ.rowLen i =
        (∑ i ∈ Finset.range r, min r (μ.rowLen i)) +
          ∑ i ∈ Finset.range r, (μ.rowLen i - min r (μ.rowLen i)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by omega
    rw [sum_colLen_eq_sum_min, hsum_μ_col_ext, hsplit_μ] at hμ_r
    omega
  · have hrt : r < t := Nat.lt_of_not_le htr
    have hr_le_col : r ≤ μ.colLen 0 := by omega
    have hcol0_bound : (partAdd μ (singleCol t)).colLen 0 ≤ μ.colLen 0 + 1 := by
      rw [colLen_zero_partAdd, colLen_zero_singleCol]
      exact max_le (Nat.le_succ _) ht_le
    have hcols_tail : ∑ j ∈ Finset.Ico 1 r, (partAdd μ (singleCol t)).colLen j ≤
        ∑ j ∈ Finset.range (r - 1), μ.colLen j := by
      have hidx : ∑ j ∈ Finset.Ico 1 r, (partAdd μ (singleCol t)).colLen j =
          ∑ j ∈ Finset.range (r - 1), (partAdd μ (singleCol t)).colLen (j + 1) := by
        refine Finset.sum_bij (fun j _ ↦ j - 1) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
          (fun j hj ↦ ?_) (fun j hj ↦ ?_)
        · rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
          exact Finset.mem_range.mpr (by omega)
        · rcases Finset.mem_Ico.mp hj₁ with ⟨h1, _⟩
          rcases Finset.mem_Ico.mp hj₂ with ⟨h2, _⟩
          omega
        · refine ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by
            have := Finset.mem_range.mp hj
            omega⟩, by simp⟩
        · rcases Finset.mem_Ico.mp hj with ⟨h1, _⟩
          congr 1
          omega
      rw [hidx]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_contra! hgt
      have hmem : (μ.colLen j, j + 1) ∈ partAdd μ (singleCol t) :=
        YoungDiagram.mem_iff_lt_colLen.mpr hgt
      have hrow := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      rw [rowLen_partAdd, rowLen_singleCol] at hrow
      have hnot : ¬ (j < μ.rowLen (μ.colLen j)) := by
        intro hlt
        have := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hlt)
        omega
      split_ifs at hrow <;> omega
    have hsplit_lhs : ∑ j ∈ Finset.range r, (partAdd μ (singleCol t)).colLen j =
        (partAdd μ (singleCol t)).colLen 0 +
          ∑ j ∈ Finset.Ico 1 r, (partAdd μ (singleCol t)).colLen j := by
      rw [← Finset.sum_range_add_sum_Ico _ hr]
      simp
    have hsum_rhs : ∑ i ∈ Finset.range r, (partAdd μ (singleCol t)).rowLen i =
        r + ∑ i ∈ Finset.range r, μ.rowLen i := by
      have h1 : ∑ i ∈ Finset.range r, (partAdd μ (singleCol t)).rowLen i =
          (∑ i ∈ Finset.range r, (singleCol t).rowLen i) + ∑ i ∈ Finset.range r, μ.rowLen i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [rowLen_partAdd, add_comm]
      have h2 : ∑ i ∈ Finset.range r, (singleCol t).rowLen i = r := by
        have hcongr : ∑ i ∈ Finset.range r, (singleCol t).rowLen i =
            ∑ _ ∈ Finset.range r, 1 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [rowLen_singleCol, ite_eq_left_iff.mpr (fun h ↦
            absurd ((Finset.mem_range.mp hi).trans hrt) h)]
        rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      exact h1.trans (congrArg (· + ∑ i ∈ Finset.range r, μ.rowLen i) h2)
    have hcfgv1 := lt_rowLen_rev_of_isWide hμ_wide (i := μ.colLen 0 - r) (by omega)
    have hr_sub : μ.colLen 0 - 1 - (μ.colLen 0 - r) = r - 1 := by omega
    rw [hr_sub] at hcfgv1
    have hsplit_rhs : ∑ i ∈ Finset.range r, μ.rowLen i =
        (∑ i ∈ Finset.range (r - 1), μ.rowLen i) + μ.rowLen (r - 1) := by
      rw [← Finset.sum_range_succ _ (r - 1), Nat.sub_add_cancel hr]
    omega

/-- Transposition turns `partAdd` into `YoungDiagram.joinParts`. -/
theorem transpose_partAdd (lam μ : YoungDiagram) :
    (partAdd lam μ).transpose = YoungDiagram.joinParts lam.transpose μ.transpose := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen, YoungDiagram.colLen_transpose,
    rowLen_partAdd, YoungDiagram.colLen_joinParts]

private theorem sum_take_succ_eq (L : List ℕ) (i : ℕ) (hi : i < L.length) :
    (L.take (i + 1)).sum = (L.take i).sum + L[i] := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a L ih =>
    rcases i with _ | i
    · simp
    · simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]
      rw [ih i (by simpa using hi)]
      omega

private theorem sum_sublist_le_sum_take {s L : List ℕ} (hs : List.Sublist s L) (hL : L.SortedGE)
    {r : ℕ} (hr : s.length ≤ r) : s.sum ≤ (L.take r).sum := by
  induction hs generalizing r with
  | slnil => simp
  | cons a hs ih =>
    rename_i s' L'
    have ih' := ih hL.pairwise.tail.sortedGE hr
    have hsub : (L'.take r).sum ≤ ((a :: L').take r).sum := by
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · simp
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
        rw [Nat.succ_eq_add_one] at ih' ⊢
        by_cases hlen : L'.length < r + 1
        · rw [List.take_of_length_le hlen.le, List.take_of_length_le (by simp; omega),
            List.sum_cons]
          omega
        · have hrle : r + 1 ≤ L'.length := Nat.le_of_not_lt hlen
          have hmem : L'[r]'(by omega) ≤ a := hL.pairwise.rel_head_tail (List.getElem_mem _)
          have h1 : (L'.take (r + 1)).sum = (L'.take r).sum + L'[r]'(by omega) :=
            sum_take_succ_eq L' r (by omega)
          have h2 : ((a :: L').take (r + 1)).sum = a + (L'.take r).sum := by
            rw [List.take_succ_cons, List.sum_cons]
          omega
    exact ih'.trans hsub
  | cons_cons a hs ih =>
    rename_i s' L'
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp at hr
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
    have ih' := ih hL.pairwise.tail.sortedGE (r := r) (by simpa using hr)
    rw [List.take_succ_cons, List.sum_cons, List.sum_cons]
    omega

/-- If `lam` dominates `lam.transpose` and `μ` dominates `μ.transpose`, then `partAdd lam μ`
dominates `(partAdd lam μ).transpose`. -/
theorem dominates_transpose_partAdd {lam μ : YoungDiagram} (hlam : lam.Dominates lam.transpose)
    (hμ : μ.Dominates μ.transpose) :
    (partAdd lam μ).Dominates (partAdd lam μ).transpose := by
  rw [YoungDiagram.dominates_iff]
  intro r
  rw [transpose_partAdd]
  have hsubperm : List.Subperm ((YoungDiagram.joinParts lam.transpose μ.transpose).rowLens.take r)
      (lam.transpose.rowLens ++ μ.transpose.rowLens) := by
    have hperm : List.Perm (YoungDiagram.joinParts lam.transpose μ.transpose).rowLens
        (lam.transpose.rowLens ++ μ.transpose.rowLens) := by
      rw [← Multiset.coe_eq_coe, ← Multiset.coe_add]
      exact YoungDiagram.rowLens_joinParts lam.transpose μ.transpose
    exact (List.take_sublist _ _).subperm.trans hperm.subperm
  obtain ⟨l', hl'p, hl's⟩ := hsubperm
  obtain ⟨s₁, s₂, rfl, hs₁, hs₂⟩ := List.sublist_append_iff.mp hl's
  have hlen : s₁.length + s₂.length ≤ r := by
    have := hl'p.length_eq
    rw [List.length_append] at this
    have := List.length_take_le r (YoungDiagram.joinParts lam.transpose μ.transpose).rowLens
    omega
  have hs₁_sum : s₁.sum ≤ (lam.transpose.rowLens.take r).sum :=
    sum_sublist_le_sum_take hs₁ lam.transpose.rowLens_sorted (by omega)
  have hs₂_sum : s₂.sum ≤ (μ.transpose.rowLens.take r).sum :=
    sum_sublist_le_sum_take hs₂ μ.transpose.rowLens_sorted (by omega)
  have hsum_take : ∀ (ξ : YoungDiagram),
      (ξ.rowLens.take r).sum = ∑ i ∈ Finset.range r, ξ.rowLen i :=
    fun ξ ↦ by
      rw [YoungDiagram.sum_take_rowLens_eq_card_filter_fst,
        YoungDiagram.sum_range_rowLen_eq_card_filter_fst]
  have hdom_lam := (YoungDiagram.dominates_iff.mp hlam) r
  have hdom_μ := (YoungDiagram.dominates_iff.mp hμ) r
  have hLHS : ∑ i ∈ Finset.range r, (YoungDiagram.joinParts lam.transpose μ.transpose).rowLen i =
      (s₁ ++ s₂).sum := by
    rw [← hsum_take, hl'p.symm.sum_eq]
  rw [hLHS, List.sum_append]
  rw [hsum_take] at hs₁_sum hs₂_sum
  have hr_sum : ∑ i ∈ Finset.range r, (partAdd lam μ).rowLen i =
      (∑ i ∈ Finset.range r, lam.rowLen i) + ∑ i ∈ Finset.range r, μ.rowLen i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ rowLen_partAdd lam μ i
  omega

/-- If `lam` and `μ` are wide, then their partwise sum `partAdd lam μ` is also wide. -/
theorem isWide_partAdd {lam μ : YoungDiagram} (hlam : IsWide lam) (hμ : IsWide μ) :
    IsWide (Papers.arxiv_2610_29291.partAdd lam μ) := by
  apply isWide_of_forall_isLowerSubpartition
  intro ν hν
  obtain ⟨k, hk⟩ := YoungDiagram.isLowerSubpartition_iff.mp hν
  have hν_eq : ν = Papers.arxiv_2610_29291.partAdd ((YoungDiagram.eraseFirstRow^[k]) lam)
      ((YoungDiagram.eraseFirstRow^[k]) μ) := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    have hrow : ∀ ξ : YoungDiagram, ((YoungDiagram.eraseFirstRow^[k]) ξ).rowLen i =
        ξ.rowLen (i + k) := fun ξ ↦ by
      clear hk
      induction k generalizing i with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', YoungDiagram.rowLen_eraseFirstRow, ih]
        congr 1
        omega
    rw [hk, rowLen_partAdd, rowLen_partAdd, hrow lam, hrow μ]
  rw [hν_eq]
  have hlam' : IsWide ((YoungDiagram.eraseFirstRow^[k]) lam) :=
    hlam.isLowerSubpartition (isLowerSubpartition_iff_eraseFirstRow_iterate.mpr ⟨k, rfl⟩)
  have hμ' : IsWide ((YoungDiagram.eraseFirstRow^[k]) μ) :=
    hμ.isLowerSubpartition (isLowerSubpartition_iff_eraseFirstRow_iterate.mpr ⟨k, rfl⟩)
  exact dominates_transpose_partAdd hlam'.dominates_transpose hμ'.dominates_transpose

/-- If `lam.colLen 0 ≤ lam.rowLen (lam.colLen 0 - 1)`, then the Young diagram `lam` is wide. -/
theorem isWide_of_colLen_le_rowLen_last {lam : YoungDiagram}
    (h : lam.colLen 0 ≤ lam.rowLen (lam.colLen 0 - 1)) : IsWide lam := by
  apply isWide_of_forall_isLowerSubpartition
  intro ν hν
  obtain ⟨k, hk⟩ := YoungDiagram.isLowerSubpartition_iff.mp hν
  rw [dominates_transpose_iff_card_col_le]
  intro r
  by_cases hνbot : ν = ⊥
  · simp [hνbot]
  have hν_pos : 0 < ν.colLen 0 := by
    by_contra h0
    have hzero : ν.colLen 0 = 0 := Nat.le_zero.mp (Nat.not_lt.mp h0)
    exact hνbot (YoungDiagram.rowLen_injective (funext fun i ↦ by
      rw [YoungDiagram.rowLen_bot, YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)]))
  have hk_lt : k < lam.colLen 0 := by
    by_contra! hge
    have h0 : ν.rowLen 0 = 0 := by
      rw [hk, zero_add, YoungDiagram.rowLen_eq_zero_of_colLen_le hge]
    have hpos : 0 < ν.rowLen 0 :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hν_pos)
    omega
  have hν_col0 : ν.colLen 0 = lam.colLen 0 - k := by
    refine eq_of_forall_lt_iff fun i ↦ ?_
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, hk,
      ← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen]
    omega
  have hlast_le : ∀ i < ν.colLen 0, lam.colLen 0 ≤ ν.rowLen i := fun i hi ↦ by
    rw [hk]
    exact h.trans (lam.rowLen_anti _ _ (by omega))
  by_cases hr : ν.colLen 0 ≤ r
  · have hsum_rhs : ∑ i ∈ Finset.range r, ν.rowLen i = ν.card :=
      (YoungDiagram.card_eq_sum_range_rowLen ν hr).symm
    have hsum_lhs : ∑ j ∈ Finset.range r, ν.colLen j ≤ ν.card := by
      have htr : ∑ j ∈ Finset.range r, ν.colLen j =
          (ν.transpose.cells.filter fun c ↦ c.1 < r).card := by
        rw [← YoungDiagram.sum_range_rowLen_eq_card_filter_fst]
        exact Finset.sum_congr rfl fun j _ ↦ (ν.rowLen_transpose j).symm
      rw [htr, ← ν.card_transpose]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    omega
  · have hr_lt : r < ν.colLen 0 := Nat.lt_of_not_le hr
    calc ∑ j ∈ Finset.range r, ν.colLen j
        ≤ ∑ _ ∈ Finset.range r, ν.colLen 0 :=
            Finset.sum_le_sum fun j _ ↦ ν.colLen_anti 0 j j.zero_le
      _ = r * ν.colLen 0 := by simp
      _ ≤ r * lam.colLen 0 := Nat.mul_le_mul_left r (by omega)
      _ = ∑ _ ∈ Finset.range r, lam.colLen 0 := by simp
      _ ≤ ∑ i ∈ Finset.range r, ν.rowLen i :=
          Finset.sum_le_sum fun i hi ↦ hlast_le i ((Finset.mem_range.mp hi).trans hr_lt)

/-! ### Extremal First-Part and Length Bounds -/

/-- If `lam` is a wide Young diagram with `j ^ 2 < lam.card`, then `j + 1 ≤ lam.rowLen 0`. -/
theorem min_rowLen_zero_of_isWide {lam : YoungDiagram} (h : IsWide lam) {j : ℕ}
    (hj₁ : j ^ 2 < lam.card) : j + 1 ≤ lam.rowLen 0 := by
  have hsub : lam.cells ⊆ Finset.range (lam.colLen 0) ×ˢ Finset.range (lam.rowLen 0) := by
    intro ⟨r, c⟩ hrc
    rw [YoungDiagram.mem_cells] at hrc
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (YoungDiagram.lt_colLen_zero_of_mem hrc),
      Finset.mem_range.mpr
        ((YoungDiagram.mem_iff_lt_rowLen.mp hrc).trans_le (lam.rowLen_anti 0 r r.zero_le))⟩
  have hcard : lam.card ≤ lam.colLen 0 * lam.rowLen 0 := by
    simpa [YoungDiagram.card, Finset.card_product] using Finset.card_le_card hsub
  have hle : lam.colLen 0 * lam.rowLen 0 ≤ lam.rowLen 0 * lam.rowLen 0 :=
    Nat.mul_le_mul_right _ h.colLen_zero_le_rowLen_zero
  have hj_lt : j < lam.rowLen 0 := by
    by_contra! hle'
    have h1 : lam.rowLen 0 * lam.rowLen 0 ≤ j * j := Nat.mul_le_mul hle' hle'
    rw [sq] at hj₁
    omega
  omega

private theorem minRowWitness_anti (j q r : ℕ) (hr_lt : r < j + 1) :
    Antitone (fun i : Fin (if r = 0 then q else q + 1) ↦
      if i.val < q then j + 1 else r) := by
  intro a b hab
  change a.val ≤ b.val at hab
  by_cases ha : a.val < q <;> by_cases hb : b.val < q <;>
    simp only [ha, hb, ↓reduceIte] <;> omega

/-- For every `n` with `j ^ 2 < n ≤ (j + 1) ^ 2`, there exists a wide Young diagram `lam` of
size `n` with `lam.rowLen 0 = j + 1`. -/
theorem exists_isWide_card_eq_rowLen_zero {j n : ℕ} (hj₁ : j ^ 2 < n) (hj₂ : n ≤ (j + 1) ^ 2) :
    ∃ lam : YoungDiagram, IsWide lam ∧ lam.card = n ∧ lam.rowLen 0 = j + 1 := by
  set q := n / (j + 1)
  set r := n % (j + 1)
  have hdiv : q * (j + 1) + r = n := by
    rw [mul_comm]
    exact Nat.div_add_mod n (j + 1)
  have hr_lt : r < j + 1 := Nat.mod_lt n (Nat.succ_pos j)
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := Nat.le_zero.mp (Nat.not_lt.mp h0)
    rw [hq0, zero_mul, zero_add] at hdiv
    have : j ^ 2 < j + 1 := by omega
    nlinarith
  have hq_le : q ≤ j + 1 := by
    by_contra! hgt
    have : (j + 1) * (j + 1) < q * (j + 1) := Nat.mul_lt_mul_of_pos_right hgt (Nat.succ_pos j)
    nlinarith
  let lam : YoungDiagram :=
    YoungDiagram.ofRowLensFin
      (fun i : Fin (if r = 0 then q else q + 1) ↦ if i.val < q then j + 1 else r)
      (minRowWitness_anti j q r hr_lt)
  have hrow : ∀ i : ℕ, lam.rowLen i =
      if i < (if r = 0 then q else q + 1) then (if i < q then j + 1 else r) else 0 := fun i ↦ by
    by_cases hi : i < (if r = 0 then q else q + 1)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      exact YoungDiagram.rowLen_ofRowLensFin _ (minRowWitness_anti j q r hr_lt) ⟨i, hi⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ (minRowWitness_anti j q r hr_lt)
        (Nat.not_lt.mp hi)
  have hrow0 : lam.rowLen 0 = j + 1 := by
    rw [hrow 0]
    split_ifs <;> omega
  have hcard : lam.card = n := by
    have hlen : lam.colLen 0 ≤ if r = 0 then q else q + 1 :=
      YoungDiagram.colLen_zero_ofRowLensFin_le _ _
    rw [YoungDiagram.card_eq_sum_range_rowLen lam hlen]
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte, add_zero] at *
      have hcongr : ∑ i ∈ Finset.range q, lam.rowLen i = ∑ _ ∈ Finset.range q, (j + 1) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hiq := Finset.mem_range.mp hi
        simp only [hrow i, hiq, ↓reduceIte]
      rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul, hdiv]
    · simp only [hr0, ↓reduceIte] at *
      rw [Finset.sum_range_succ]
      have hcongr : ∑ i ∈ Finset.range q, lam.rowLen i = ∑ _ ∈ Finset.range q, (j + 1) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hiq := Finset.mem_range.mp hi
        simp only [hrow i, hiq, hiq.trans (Nat.lt_succ_self q), ↓reduceIte]
      rw [hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul, hrow q]
      simp only [Nat.lt_succ_self q, ↓reduceIte, lt_irrefl q, hdiv]
  have hwide : IsWide lam := by
    apply isWide_of_forall_isLowerSubpartition
    intro ν hν
    obtain ⟨k, hk⟩ := YoungDiagram.isLowerSubpartition_iff.mp hν
    rw [dominates_transpose_iff_card_col_le]
    intro m
    by_cases hkr : (if r = 0 then q else q + 1) ≤ k
    · have hνbot : ν = ⊥ := YoungDiagram.rowLen_injective (funext fun i ↦ by
        rw [hk, hrow, YoungDiagram.rowLen_bot]
        by_cases hr0 : r = 0 <;> simp only [hr0, ↓reduceIte] at hkr ⊢ <;> split_ifs <;> omega)
      simp [hνbot]
    have hk_lt : k < (if r = 0 then q else q + 1) := Nat.lt_of_not_le hkr
    have hνcol_le : ν.colLen 0 ≤ (if r = 0 then q else q + 1) - k := by
      by_contra! hgt
      have hpos : 0 < ν.rowLen ((if r = 0 then q else q + 1) - k) :=
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hgt)
      rw [hk, hrow] at hpos
      by_cases hr0 : r = 0 <;> simp only [hr0, ↓reduceIte] at hk_lt hpos <;>
        split_ifs at hpos <;> omega
    by_cases hm : ν.colLen 0 ≤ m
    · have hsum_rhs : ∑ i ∈ Finset.range m, ν.rowLen i = ν.card :=
        (YoungDiagram.card_eq_sum_range_rowLen ν hm).symm
      have hsum_lhs : ∑ i ∈ Finset.range m, ν.colLen i ≤ ν.card := by
        have htr : ∑ i ∈ Finset.range m, ν.colLen i =
            (ν.transpose.cells.filter fun c ↦ c.1 < m).card := by
          rw [← YoungDiagram.sum_range_rowLen_eq_card_filter_fst]
          exact Finset.sum_congr rfl fun i _ ↦ (ν.rowLen_transpose i).symm
        rw [htr, ← ν.card_transpose]
        exact Finset.card_le_card (Finset.filter_subset _ _)
      omega
    have hm_lt : m < ν.colLen 0 := Nat.lt_of_not_le hm
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte] at hk_lt hνcol_le
      have hle_row : ∀ i < m, j + 1 ≤ ν.rowLen i := fun i hi ↦ by
        rw [hk, hrow]
        split_ifs <;> omega
      calc ∑ i ∈ Finset.range m, ν.colLen i
          ≤ ∑ _ ∈ Finset.range m, ν.colLen 0 :=
              Finset.sum_le_sum fun i _ ↦ ν.colLen_anti 0 i i.zero_le
        _ = m * ν.colLen 0 := by simp
        _ ≤ m * (j + 1) := Nat.mul_le_mul_left m (by omega)
        _ = ∑ _ ∈ Finset.range m, (j + 1) := by simp
        _ ≤ ∑ i ∈ Finset.range m, ν.rowLen i :=
            Finset.sum_le_sum fun i hi ↦ hle_row i (Finset.mem_range.mp hi)
    · simp only [hr0, ↓reduceIte] at hk_lt hνcol_le
      have hq_lt : q ≤ j := by
        by_contra! hjq
        have hqeq : q = j + 1 := by omega
        rw [hqeq] at hdiv
        have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
        nlinarith
      have hm_le_q : m ≤ q - k := by omega
      have hle_row : ∀ i < m, j + 1 ≤ ν.rowLen i := fun i hi ↦ by
        have hi' := Finset.mem_range.mp (Finset.mem_range.mpr (hi.trans_le hm_le_q))
        rw [hk, hrow]
        split_ifs <;> omega
      calc ∑ i ∈ Finset.range m, ν.colLen i
          ≤ ∑ _ ∈ Finset.range m, ν.colLen 0 :=
              Finset.sum_le_sum fun i _ ↦ ν.colLen_anti 0 i i.zero_le
        _ = m * ν.colLen 0 := by simp
        _ ≤ m * (j + 1) := Nat.mul_le_mul_left m (by omega)
        _ = ∑ _ ∈ Finset.range m, (j + 1) := by simp
        _ ≤ ∑ i ∈ Finset.range m, ν.rowLen i :=
            Finset.sum_le_sum fun i hi ↦ hle_row i (Finset.mem_range.mp hi)
  exact ⟨lam, hwide, hcard, hrow0⟩

/-- Every strict partition `lam` admits an explicit Latin tableau `(i, j) ↦ lam.rowLen i - j`. -/
theorem isLatin_of_isStrictPartition {lam : YoungDiagram} (h : lam.IsStrictPartition) :
    IsLatin lam := by
  rw [YoungDiagram.isLatin_iff]
  refine ⟨LatinTableau.mkOfRowIcc
    (fun i j ↦ if (i, j) ∈ lam then lam.rowLen i - j else 0)
    (fun i j hij ↦ ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hij)
    (fun i j hij ↦ ?_)
    (fun i j₁ hj₁ j₂ hj₂ heq ↦ ?_)
    (fun j i₁ hi₁ i₂ hi₂ heq ↦ ?_)⟩
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hij hn)]
    have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hij
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · have hj₁' : (i, j₁) ∈ lam := hj₁
    have hj₂' : (i, j₂) ∈ lam := hj₂
    simp only [hj₁', hj₂', ↓reduceIte] at heq
    have h1 := YoungDiagram.mem_iff_lt_rowLen.mp hj₁'
    have h2 := YoungDiagram.mem_iff_lt_rowLen.mp hj₂'
    omega
  · have hi₁' : (i₁, j) ∈ lam := hi₁
    have hi₂' : (i₂, j) ∈ lam := hi₂
    simp only [hi₁', hi₂', ↓reduceIte] at heq
    have h1 := YoungDiagram.mem_iff_lt_rowLen.mp hi₁'
    have h2 := YoungDiagram.mem_iff_lt_rowLen.mp hi₂'
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have := YoungDiagram.isStrictPartition_iff.mp h i₁ i₂ hlt (by omega)
      omega
    · rfl
    · have := YoungDiagram.isStrictPartition_iff.mp h i₂ i₁ hgt (by omega)
      omega

/-- Every strict partition Young diagram is wide. -/
theorem isWide_of_isStrictPartition {lam : YoungDiagram} (h : lam.IsStrictPartition) :
    IsWide lam :=
  (isLatin_of_isStrictPartition h).isWide

/-- If `lam` is a wide Young diagram with `lam.card < (k + 1) * (k + 2) / 2`, then
`lam.colLen 0 ≤ k`. -/
theorem max_colLen_zero_of_isWide {lam : YoungDiagram} (h : IsWide lam) {k : ℕ}
    (hk₂ : lam.card < (k + 1) * (k + 2) / 2) :
    lam.colLen 0 ≤ k := by
  have hcard_le : (YoungDiagram.staircase (lam.colLen 0)).card ≤ lam.card :=
    Finset.card_le_card (staircase_le_of_isWide h)
  have hst : (YoungDiagram.staircase (lam.colLen 0)).card =
      lam.colLen 0 * (lam.colLen 0 + 1) / 2 := by
    rw [YoungDiagram.card_staircase, Nat.choose_two_right, Nat.add_sub_cancel,
      mul_comm (lam.colLen 0 + 1)]
  rw [hst] at hcard_le
  by_contra! hgt
  have h1 : k + 1 ≤ lam.colLen 0 := hgt
  have h2 : (k + 1) * (k + 2) ≤ lam.colLen 0 * (lam.colLen 0 + 1) :=
    Nat.mul_le_mul h1 (by omega)
  have h3 : (k + 1) * (k + 2) / 2 ≤ lam.colLen 0 * (lam.colLen 0 + 1) / 2 :=
    Nat.div_le_div_right h2
  omega

private theorem maxColWitness_anti (k d : ℕ) :
    Antitone (fun i : Fin k ↦ if i.val = 0 then k + d else k - i.val) := by
  intro a b hab
  change a.val ≤ b.val at hab
  dsimp only
  split_ifs <;> omega

/-- For every `n` with `k * (k + 1) / 2 ≤ n < (k + 1) * (k + 2) / 2`, there exists a wide Young
diagram `lam` of size `n` with `lam.colLen 0 = k`. -/
theorem exists_isWide_card_eq_colLen_zero {k n : ℕ} (hk₁ : k * (k + 1) / 2 ≤ n)
    (hk₂ : n < (k + 1) * (k + 2) / 2) :
    ∃ lam : YoungDiagram, IsWide lam ∧ lam.card = n ∧ lam.colLen 0 = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hn0 : n = 0 := by omega
    subst hn0
    exact ⟨⊥, isWide_bot, by simp, by simp⟩
  set d := n - k * (k + 1) / 2
  have hd_le : d ≤ k := by
    have hsum : k * (k + 1) / 2 + (k + 1) = (k + 1) * (k + 2) / 2 := by
      have : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
      rw [this, Nat.add_mul_div_left _ _ (by decide)]
    omega
  let lam : YoungDiagram :=
    YoungDiagram.ofRowLensFin (fun i : Fin k ↦ if i.val = 0 then k + d else k - i.val)
      (maxColWitness_anti k d)
  have hrow : ∀ i : ℕ, lam.rowLen i =
      if i < k then (if i = 0 then k + d else k - i) else 0 := fun i ↦ by
    by_cases hi : i < k
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
      exact YoungDiagram.rowLen_ofRowLensFin _ (maxColWitness_anti k d) ⟨i, hi⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
      exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ (maxColWitness_anti k d)
        (Nat.not_lt.mp hi)
  have hstrict : lam.IsStrictPartition := by
    rw [YoungDiagram.isStrictPartition_iff_rowLen_succ_lt]
    intro i hi
    rw [hrow i] at hi
    rw [hrow i, hrow (i + 1)]
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hi1 : 1 < k <;> simp only [hk_pos, hi1, zero_add, Nat.succ_ne_zero,
        ↓reduceIte] at hi ⊢ <;> omega
    · by_cases hik : i < k <;> by_cases hi1 : i + 1 < k <;>
        simp only [hik, hi0, hi1, Nat.succ_ne_zero, ↓reduceIte] at hi ⊢ <;> omega
  have hcol0 : lam.colLen 0 = k := by
    refine eq_of_forall_lt_iff fun i ↦ ?_
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, hrow i]
    constructor
    · intro hpos
      by_cases hik : i < k
      · exact hik
      · simp only [hik, ↓reduceIte] at hpos
        omega
    · intro hik
      by_cases hi0 : i = 0
      · subst hi0
        simp only [hk_pos, ↓reduceIte]
        omega
      · simp only [hik, hi0, ↓reduceIte]
        omega
  have hcard : lam.card = n := by
    rw [YoungDiagram.card_eq_sum_range_rowLen lam hcol0.le]
    have hst : ∑ i ∈ Finset.range k, (k - i) = k * (k + 1) / 2 := by
      clear hk₁ hk₂ hk_pos d hd_le lam hrow hstrict hcol0
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ']
        have hcongr : ∑ x ∈ Finset.range k, (k + 1 - (x + 1)) = ∑ x ∈ Finset.range k, (k - x) :=
          Finset.sum_congr rfl fun x _ ↦ by omega
        rw [hcongr, ih, Nat.sub_zero]
        have hdiv : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
        rw [hdiv, Nat.add_mul_div_left _ _ (by decide)]
    have hsplit : ∑ i ∈ Finset.range k, lam.rowLen i =
        (∑ i ∈ Finset.range k, (k - i)) + d := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
      rw [Nat.succ_eq_add_one] at *
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hcongr : ∑ i ∈ Finset.range m, lam.rowLen (i + 1) =
          ∑ i ∈ Finset.range m, (m + 1 - (i + 1)) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i + 1 < m + 1 := by
          have := Finset.mem_range.mp hi
          omega
        simp only [hrow (i + 1), hik, ↓reduceIte, Nat.succ_ne_zero]
      rw [hcongr, hrow 0]
      simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.sub_zero]
      omega
    rw [hsplit, hst]
    omega
  exact ⟨lam, isWide_of_isStrictPartition hstrict, hcard, hcol0⟩

/-! ### Repeated-Top / Strict-Tail Fillings and Indecomposability -/

/-- If `lam` has at least two rows, `lam.rowLen 0 = lam.rowLen 1`, strictly decreasing remaining
rows `lam.eraseFirstRow.IsStrictPartition`, and `lam.colLen 0 ≤ lam.rowLen 0`, then `lam` is
Latin. -/
theorem isLatin_of_eq_first_strict_tail {lam : YoungDiagram} (hlen : 2 ≤ lam.colLen 0)
    (heq01 : lam.rowLen 0 = lam.rowLen 1) (hstrict : lam.eraseFirstRow.IsStrictPartition)
    (hsq : lam.colLen 0 ≤ lam.rowLen 0) : IsLatin lam := by
  have hrow0_pos : 2 ≤ lam.rowLen 0 := hlen.trans hsq
  let used := (Finset.Ico 2 (lam.colLen 0)).image lam.rowLen
  have hcard_used : used.card ≤ lam.colLen 0 - 2 := by
    simpa [used] using (Finset.card_image_le (f := lam.rowLen) (s := Finset.Ico 2 (lam.colLen 0)))
  have hcard_avail : (Finset.Ico 1 (lam.rowLen 0)).card = lam.rowLen 0 - 1 := Nat.card_Ico 1 _
  have hdiff : (Finset.Ico 1 (lam.rowLen 0) \ used).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.Ico 1 (lam.rowLen 0) ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := (Finset.card_le_card hsub).trans hcard_used
    omega
  obtain ⟨m, hm_sdiff⟩ := hdiff
  rcases Finset.mem_sdiff.mp hm_sdiff with ⟨hm_ico, hm_not⟩
  rcases Finset.mem_Ico.mp hm_ico with ⟨hm1, hm0⟩
  have hm_ne : ∀ i : ℕ, 2 ≤ i → lam.rowLen i ≠ m := by
    intro i hi hEq
    by_cases hi_col : i < lam.colLen 0
    · exact hm_not (Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr ⟨hi, hi_col⟩, hEq⟩)
    · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (Nat.not_lt.mp hi_col)] at hEq
      omega
  have htail_strict : ∀ i₁ i₂ : ℕ, 1 ≤ i₁ → i₁ < i₂ → (i₂, 0) ∈ lam →
      lam.rowLen i₂ < lam.rowLen i₁ := by
    intro i₁ i₂ hi₁ h12 hi₂
    have hpos : 0 < lam.eraseFirstRow.rowLen (i₁ - 1) := by
      rw [YoungDiagram.rowLen_eraseFirstRow, Nat.sub_add_cancel hi₁]
      exact (YoungDiagram.mem_iff_lt_rowLen.mp hi₂).trans_le (lam.rowLen_anti i₁ i₂ h12.le)
    have hlt := YoungDiagram.isStrictPartition_iff.mp hstrict (i₁ - 1) (i₂ - 1) (by omega) hpos
    rwa [YoungDiagram.rowLen_eraseFirstRow, YoungDiagram.rowLen_eraseFirstRow,
      Nat.sub_add_cancel hi₁, Nat.sub_add_cancel (by omega)] at hlt
  rw [YoungDiagram.isLatin_iff]
  refine ⟨LatinTableau.mkOfRowIcc
    (fun i j ↦ if (i, j) ∈ lam then
        (if i = 0 then (if j < m then m - j else lam.rowLen 0 + m - j) else lam.rowLen i - j)
      else 0)
    (fun i j hij ↦ ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hij)
    (fun i j hij ↦ ?_)
    (fun i j₁ hj₁ j₂ hj₂ heq ↦ ?_)
    (fun j i₁ hi₁ i₂ hi₂ heq ↦ ?_)⟩
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hij hn]
    have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hij
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte]
      split_ifs <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · simp only [hi0, ↓reduceIte]
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · have hj₁' : (i, j₁) ∈ lam := hj₁
    have hj₂' : (i, j₂) ∈ lam := hj₂
    simp only [hj₁', hj₂', ↓reduceIte] at heq
    have h1 := YoungDiagram.mem_iff_lt_rowLen.mp hj₁'
    have h2 := YoungDiagram.mem_iff_lt_rowLen.mp hj₂'
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte] at heq
      split_ifs at heq <;> omega
    · simp only [hi0, ↓reduceIte] at heq
      omega
  · have hi₁' : (i₁, j) ∈ lam := hi₁
    have hi₂' : (i₂, j) ∈ lam := hi₂
    simp only [hi₁', hi₂', ↓reduceIte] at heq
    have h1 := YoungDiagram.mem_iff_lt_rowLen.mp hi₁'
    have h2 := YoungDiagram.mem_iff_lt_rowLen.mp hi₂'
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · by_cases h10 : i₁ = 0
      · subst h10
        have hi₂_ne0 : i₂ ≠ 0 := by omega
        simp only [↓reduceIte, hi₂_ne0] at heq
        by_cases hj : j < m
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)] at heq
          have hrow_eq : lam.rowLen i₂ = m := by omega
          rcases Nat.eq_or_lt_of_le (show 1 ≤ i₂ by omega) with hi₂1 | hi₂2
          · rw [← hi₂1, ← heq01] at hrow_eq
            omega
          · exact absurd hrow_eq (hm_ne i₂ (by omega))
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)] at heq
          have hle2 : lam.rowLen i₂ ≤ lam.rowLen 0 := lam.rowLen_anti 0 i₂ i₂.zero_le
          omega
      · have hi₂_ne0 : i₂ ≠ 0 := by omega
        simp only [h10, hi₂_ne0, ↓reduceIte] at heq
        have hmem2 : (i₂, 0) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
        have hlt_row := htail_strict i₁ i₂ (Nat.pos_of_ne_zero h10) hlt hmem2
        omega
    · rfl
    · by_cases h20 : i₂ = 0
      · subst h20
        have hi₁_ne0 : i₁ ≠ 0 := by omega
        simp only [↓reduceIte, hi₁_ne0] at heq
        by_cases hj : j < m
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h)] at heq
          have hrow_eq : lam.rowLen i₁ = m := by omega
          rcases Nat.eq_or_lt_of_le (show 1 ≤ i₁ by omega) with hi₁1 | hi₁2
          · rw [← hi₁1, ← heq01] at hrow_eq
            omega
          · exact absurd hrow_eq (hm_ne i₁ (by omega))
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)] at heq
          have hle1 : lam.rowLen i₁ ≤ lam.rowLen 0 := lam.rowLen_anti 0 i₁ i₁.zero_le
          omega
      · have hi₁_ne0 : i₁ ≠ 0 := by omega
        simp only [h20, hi₁_ne0, ↓reduceIte] at heq
        have hmem1 : (i₁, 0) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
        have hlt_row := htail_strict i₂ i₁ (Nat.pos_of_ne_zero h20) hgt hmem1
        omega

/-- Under the hypotheses of `isLatin_of_eq_first_strict_tail`, `lam` is wide. -/
theorem isWide_of_eq_first_strict_tail {lam : YoungDiagram} (hlen : 2 ≤ lam.colLen 0)
    (heq01 : lam.rowLen 0 = lam.rowLen 1) (hstrict : lam.eraseFirstRow.IsStrictPartition)
    (hsq : lam.colLen 0 ≤ lam.rowLen 0) : IsWide lam :=
  (isLatin_of_eq_first_strict_tail hlen heq01 hstrict hsq).isWide

/-- If `lam` has a square corner (`lam.rowLen 0 = lam.colLen 0`), then `lam` is indecomposable
(`¬ IsDecomposable lam`). -/
theorem not_isDecomposable_of_hasSquareCorner {lam : YoungDiagram}
    (hsq : HasSquareCorner lam) : ¬ IsDecomposable lam := by
  rintro ⟨μ, ν, hμ, hν, hwμ, hwν, rfl⟩
  have hμ_pos : 0 < μ.rowLen 0 := by
    by_contra h0
    have h0' : μ.rowLen 0 = 0 := Nat.le_zero.mp (Nat.not_lt.mp h0)
    exact hμ (YoungDiagram.rowLen_injective (funext fun i ↦ by
      have := (μ.rowLen_anti 0 i i.zero_le).trans h0'.le
      rw [YoungDiagram.rowLen_bot]
      omega))
  have hν_pos : 0 < ν.rowLen 0 := by
    by_contra h0
    have h0' : ν.rowLen 0 = 0 := Nat.le_zero.mp (Nat.not_lt.mp h0)
    exact hν (YoungDiagram.rowLen_injective (funext fun i ↦ by
      have := (ν.rowLen_anti 0 i i.zero_le).trans h0'.le
      rw [YoungDiagram.rowLen_bot]
      omega))
  rw [hasSquareCorner_iff, rowLen_partAdd, colLen_zero_partAdd] at hsq
  have h1 := hwμ.colLen_zero_le_rowLen_zero
  have h2 := hwν.colLen_zero_le_rowLen_zero
  rcases max_choice (μ.colLen 0) (ν.colLen 0) with hmax | hmax <;> omega

/-- If `lam.colLen 0 < lam.rowLen 0` and `lam` is indecomposable (`¬ IsDecomposable lam`), then
`lam` has two adjacent equal positive parts. -/
theorem exists_rowLen_eq_succ_of_not_isDecomposable {lam : YoungDiagram}
    (hlt : lam.colLen 0 < lam.rowLen 0) (hnd : ¬ IsDecomposable lam) :
    ∃ i : ℕ, i + 1 < lam.colLen 0 ∧ lam.rowLen i = lam.rowLen (i + 1) := by
  by_contra! hne
  have hstrict : lam.IsStrictPartition := by
    rw [YoungDiagram.isStrictPartition_iff_rowLen_succ_lt]
    intro i hi
    have hi_col : i < lam.colLen 0 :=
      YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hi)
    by_cases hi1 : i + 1 < lam.colLen 0
    · have hne' := hne i hi1
      have hle := lam.rowLen_anti i (i + 1) (Nat.le_succ i)
      omega
    · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le (Nat.not_lt.mp hi1)]
      exact hi
  have hcol_pos : 0 < lam.colLen 0 := by
    by_contra h0
    have h0' : lam.colLen 0 = 0 := Nat.le_zero.mp (Nat.not_lt.mp h0)
    rw [YoungDiagram.rowLen_eq_zero_of_colLen_le h0'.le] at hlt
    omega
  have hμ_anti : Antitone (fun i : Fin (lam.colLen 0) ↦
      if i.val = 0 then lam.rowLen 0 - 1 else lam.rowLen i.val) := by
    intro a b hab
    change a.val ≤ b.val at hab
    dsimp only
    rcases Nat.eq_zero_or_pos a.val with ha0 | hap
    · rcases Nat.eq_zero_or_pos b.val with hb0 | hbp
      · rw [ha0, hb0]
      · simp only [ha0, ↓reduceIte, hbp.ne']
        have hlt01 : lam.rowLen 1 < lam.rowLen 0 :=
          YoungDiagram.isStrictPartition_iff.mp hstrict 0 1 Nat.one_pos
            (YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hcol_pos))
        have hle1b : lam.rowLen b.val ≤ lam.rowLen 1 := lam.rowLen_anti 1 b.val hbp
        omega
    · have hbp : 0 < b.val := hap.trans_le hab
      simp only [hap.ne', hbp.ne', ↓reduceIte]
      exact lam.rowLen_anti _ _ hab
  let μ : YoungDiagram :=
    YoungDiagram.ofRowLensFin
      (fun i : Fin (lam.colLen 0) ↦ if i.val = 0 then lam.rowLen 0 - 1 else lam.rowLen i.val)
      hμ_anti
  have hμ_row : ∀ i : ℕ, μ.rowLen i =
      if i < lam.colLen 0 then (if i = 0 then lam.rowLen 0 - 1 else lam.rowLen i) else 0 :=
    fun i ↦ by
      by_cases hi : i < lam.colLen 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
        exact YoungDiagram.rowLen_ofRowLensFin _ hμ_anti ⟨i, hi⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
        exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ hμ_anti (Nat.not_lt.mp hi)
  have hμ_ne : μ ≠ ⊥ := by
    intro hbot
    have h0 := congrArg (fun ξ : YoungDiagram ↦ ξ.rowLen 0) hbot
    simp only [hμ_row 0, hcol_pos, ↓reduceIte, YoungDiagram.rowLen_bot] at h0
    omega
  have hμ_col : μ.colLen 0 ≤ lam.colLen 0 := YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  have hμ_row0 : μ.rowLen 0 = lam.rowLen 0 - 1 := by
    simp only [hμ_row 0, hcol_pos, ↓reduceIte]
  have hμ_wide : IsWide μ := by
    by_cases h1 : lam.colLen 0 = 1
    · refine isWide_of_colLen_le_rowLen_last ?_
      have hcol1 : μ.colLen 0 = 1 := by
        refine le_antisymm (hμ_col.trans h1.le) ?_
        have hpos : 0 < μ.rowLen 0 := by omega
        exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hpos)
      rw [hcol1, Nat.sub_self, hμ_row0]
      omega
    · have hcol2 : 2 ≤ lam.colLen 0 := by omega
      have hμ_col_eq : μ.colLen 0 = lam.colLen 0 := by
        refine le_antisymm hμ_col ?_
        have hpos : 0 < μ.rowLen (lam.colLen 0 - 1) := by
          have hsub_lt : lam.colLen 0 - 1 < lam.colLen 0 := Nat.sub_lt hcol_pos Nat.one_pos
          have hne0 : lam.colLen 0 - 1 ≠ 0 := by omega
          simp only [hμ_row (lam.colLen 0 - 1), hsub_lt, ↓reduceIte, hne0]
          exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hsub_lt)
        have := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hpos)
        omega
      by_cases heq1 : lam.rowLen 0 - 1 = lam.rowLen 1
      · refine (isLatin_of_eq_first_strict_tail (by omega) ?_ ?_ (by omega)).isWide
        · simp only [hμ_row0, hμ_row 1, show 1 < lam.colLen 0 by omega, ↓reduceIte,
            Nat.one_ne_zero]
          exact heq1
        · rw [YoungDiagram.isStrictPartition_iff_rowLen_succ_lt]
          intro i hi
          rw [YoungDiagram.rowLen_eraseFirstRow, hμ_row (i + 1)] at hi
          rw [YoungDiagram.rowLen_eraseFirstRow, YoungDiagram.rowLen_eraseFirstRow,
            hμ_row (i + 1), hμ_row (i + 2)]
          by_cases hi1 : i + 1 < lam.colLen 0
          · have hpos1 : 0 < lam.rowLen (i + 1) := by
              simp only [hi1, ↓reduceIte, Nat.succ_ne_zero] at hi
              exact hi
            by_cases hi2 : i + 2 < lam.colLen 0
            · simp only [hi1, hi2, ↓reduceIte, Nat.succ_ne_zero]
              exact YoungDiagram.isStrictPartition_iff_rowLen_succ_lt.mp hstrict (i + 1) hpos1
            · simp only [hi1, hi2, ↓reduceIte, Nat.succ_ne_zero]
              exact hpos1
          · simp only [hi1, ↓reduceIte] at hi
            omega
      · have hμ_strict : μ.IsStrictPartition := by
          rw [YoungDiagram.isStrictPartition_iff_rowLen_succ_lt]
          intro i hi
          rw [hμ_row i] at hi
          rw [hμ_row i, hμ_row (i + 1)]
          by_cases hi0 : i = 0
          · subst hi0
            simp only [hcol_pos, ↓reduceIte, show 1 < lam.colLen 0 by omega, zero_add,
              Nat.succ_ne_zero]
            have hlt01 : lam.rowLen 1 < lam.rowLen 0 :=
              YoungDiagram.isStrictPartition_iff_rowLen_succ_lt.mp hstrict 0 (by omega)
            omega
          · by_cases hi_col : i < lam.colLen 0
            · have hpos_i : 0 < lam.rowLen i := by
                simp only [hi_col, hi0, ↓reduceIte] at hi
                exact hi
              by_cases hi1 : i + 1 < lam.colLen 0
              · simp only [hi_col, hi0, hi1, Nat.succ_ne_zero, ↓reduceIte]
                exact YoungDiagram.isStrictPartition_iff_rowLen_succ_lt.mp hstrict i hpos_i
              · simp only [hi_col, hi0, hi1, ↓reduceIte]
                exact hpos_i
            · simp only [hi_col, ↓reduceIte] at hi
              omega
        exact isWide_of_isStrictPartition hμ_strict
  have hsingle_ne : singleCol 1 ≠ ⊥ := by
    intro hbot
    have := congrArg (fun ξ : YoungDiagram ↦ ξ.rowLen 0) hbot
    simp at this
  have hsingle_wide : IsWide (singleCol 1) := isWide_singleCol_iff.mpr le_rfl
  have hdecomp : lam = partAdd μ (singleCol 1) := by
    refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
    rw [rowLen_partAdd, hμ_row i, rowLen_singleCol]
    by_cases hi1 : i < lam.colLen 0
    · by_cases hi2 : i = 0
      · subst hi2
        simp only [hi1, ↓reduceIte, Nat.zero_lt_one]
        omega
      · have hnot : ¬ (i < 1) := by omega
        simp only [hi1, ↓reduceIte, hi2, hnot, add_zero]
    · have hnot : ¬ (i < 1) := by omega
      simp only [hi1, ↓reduceIte, hnot, add_zero]
      exact YoungDiagram.rowLen_eq_zero_of_colLen_le (Nat.not_lt.mp hi1)
  exact hnd ⟨μ, singleCol 1, hμ_ne, hsingle_ne, hμ_wide, hsingle_wide, hdecomp⟩

/-- A strict wide Young diagram is indecomposable if and only if it is a staircase shape
`YoungDiagram.staircase k`. -/
theorem isStrictPartition_and_isWide_indecomposable_iff_staircase {lam : YoungDiagram} :
    (lam.IsStrictPartition ∧ IsWide lam ∧ ¬ IsDecomposable lam) ↔
      ∃ k : ℕ, lam = YoungDiagram.staircase k := by
  constructor
  · rintro ⟨hstrict, hwide, hnd⟩
    have hsq : lam.rowLen 0 = lam.colLen 0 := by
      have hle := hwide.colLen_zero_le_rowLen_zero
      by_contra hne
      have hlt : lam.colLen 0 < lam.rowLen 0 := lt_of_le_of_ne hle (Ne.symm hne)
      obtain ⟨i, hi, heq⟩ := exists_rowLen_eq_succ_of_not_isDecomposable hlt hnd
      have hpos : 0 < lam.rowLen i :=
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
      have := YoungDiagram.isStrictPartition_iff_rowLen_succ_lt.mp hstrict i hpos
      omega
    refine ⟨lam.colLen 0, YoungDiagram.rowLen_injective (funext fun i ↦ ?_)⟩
    rw [YoungDiagram.staircase_def, YoungDiagram.rowLen_shiftedStaircase, zero_add]
    split_ifs with hi
    · have hle_st : lam.colLen 0 - i ≤ lam.rowLen i := by
        have := lt_rowLen_rev_of_isWide hwide (i := lam.colLen 0 - 1 - i) (by omega)
        rw [show lam.colLen 0 - 1 - (lam.colLen 0 - 1 - i) = i by omega] at this
        omega
      have hle_top : lam.rowLen i + i ≤ lam.rowLen 0 := by
        have hpos : 0 < lam.rowLen i :=
          YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)
        have := hstrict.add_rowLen_le_of_le i.zero_le hpos
        omega
      omega
    · exact YoungDiagram.rowLen_eq_zero_of_colLen_le (Nat.not_lt.mp hi)
  · rintro ⟨k, rfl⟩
    have hstrict : (YoungDiagram.staircase k).IsStrictPartition := by
      rw [YoungDiagram.isStrictPartition_iff_rowLen_succ_lt]
      intro i hi
      simp only [YoungDiagram.staircase_def, YoungDiagram.rowLen_shiftedStaircase, zero_add] at hi ⊢
      by_cases hik : i < k
      · by_cases hi1 : i + 1 < k
        · simp only [hik, hi1, ↓reduceIte] at hi ⊢
          omega
        · simp only [hik, hi1, ↓reduceIte] at hi ⊢
          omega
      · simp only [hik, ↓reduceIte] at hi
        omega
    refine ⟨hstrict, isWide_of_isStrictPartition hstrict, ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [YoungDiagram.staircase_zero]
      exact not_isDecomposable_bot
    · refine not_isDecomposable_of_hasSquareCorner ?_
      rw [hasSquareCorner_iff, YoungDiagram.staircase_def, YoungDiagram.rowLen_shiftedStaircase,
        zero_add, ite_eq_left_iff.mpr (fun h ↦ absurd hk h), Nat.sub_zero,
        ← YoungDiagram.staircase_def, YoungDiagram.colLen_zero_staircase]

end Papers.arxiv_2610_29291
