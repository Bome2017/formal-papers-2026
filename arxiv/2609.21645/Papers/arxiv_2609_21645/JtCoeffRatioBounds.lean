module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirban Banerjee, Abisek Dewan, Rajiv
   Mishra, "Even-Intersecting Families of Permutations", arXiv:2609.21645,
   https://arxiv.org/abs/2609.21645. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21645.AddOneBoxRatio

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Coefficient Ratio Bounds for the Jacobi--Trudi Expansion

This module formalizes `lem:bound for c_i/c_1` from *Even-Intersecting Families of Permutations*
(`arXiv:2609.21645`), establishing the three ratio bounds for the Jacobi--Trudi expansion
coefficients $c_i / c_0$ (0-indexed; $c_i / c_1$ in 1-indexed source notation):

1. `jtCoeff_div_zero_le_addBoxRatio`:
   $c_i / c_0 \le \binom{\delta_i - 1}{i - 1} R(\tau^i)^{\delta_i}$.
2. `jtCoeff_div_zero_le_of_jtDelta_le_half`: for $0 < \delta_i \le \ell / 2$,
   $c_i / c_0 \le (8n / \ell^2)^{\delta_i}$.
3. `jtCoeff_div_zero_le_two_pow_div_factorial`: unconditionally,
   $c_i / c_0 \le 2^{\delta_i} / \delta_i!$.

## Main declarations

* `Papers.arxiv_2609_21645.tailFromRow`
* `Papers.arxiv_2609_21645.jtCoeff_div_zero_le_addBoxRatio`
* `Papers.arxiv_2609_21645.jtCoeff_div_zero_le_of_jtDelta_le_half`
* `Papers.arxiv_2609_21645.jtCoeff_div_zero_le_two_pow_div_factorial`

## Source correspondence

Compiled `main.tex` (`arXiv:2609.21645`):

* Lemma `lem:bound for c_i/c_1` (L921--980): `tailFromRow`,
  `jtCoeff_div_zero_le_addBoxRatio`, `jtCoeff_div_zero_le_of_jtDelta_le_half`,
  `jtCoeff_div_zero_le_two_pow_div_factorial`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21645

open Finset TauCeti

section JtCoeffRatioBounds

/-- The tail partition `τ^i = (λ_i, ..., λ_{r-1}) ⊢ N_i` starting at 0-indexed row `i`. -/
def tailFromRow {n : ℕ} (μ : n.Partition) (i : Fin (rowCount μ)) : Σ N : ℕ, N.Partition :=
  let L := (μ.parts.sort (· ≥ ·)).drop (i : ℕ)
  ⟨L.sum,
    { parts := (L : Multiset ℕ)
      parts_pos {k} hk := by
        have hk' : k ∈ L := Multiset.mem_coe.mp hk
        exact μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp (List.mem_of_mem_drop hk'))
      parts_sum := by simp }⟩

theorem sort_parts_tailFromRow {n : ℕ} (μ : n.Partition) (i : Fin (rowCount μ)) :
    (tailFromRow μ i).2.parts.sort (· ≥ ·) = (μ.parts.sort (· ≥ ·)).drop (i : ℕ) := by
  have hpair : ((μ.parts.sort (· ≥ ·)).drop (i : ℕ)).Pairwise (· ≥ ·) :=
    (Multiset.pairwise_sort μ.parts (· ≥ ·)).drop
  have hanti : Std.Antisymm (fun x y : ℕ ↦ x ≥ y) := ⟨fun _ _ h1 h2 ↦ le_antisymm h2 h1⟩
  refine @List.Perm.eq_of_pairwise' _ (· ≥ ·) hanti _ _
    (Multiset.pairwise_sort (tailFromRow μ i).2.parts (· ≥ ·)) hpair ?_
  exact Multiset.coe_eq_coe.mp (by rw [Multiset.sort_eq]; rfl)

theorem tailFromRow_fst_pos {n : ℕ} (μ : n.Partition) (i : Fin (rowCount μ)) :
    0 < (tailFromRow μ i).1 := by
  have hi : (i : ℕ) < (μ.parts.sort (· ≥ ·)).length := by
    rw [Multiset.length_sort, ← rowCount_eq_card_parts]
    exact i.isLt
  have hlen : 0 < ((μ.parts.sort (· ≥ ·)).drop (i : ℕ)).length := by
    rw [List.length_drop]
    omega
  have hne : (μ.parts.sort (· ≥ ·)).drop (i : ℕ) ≠ [] := List.ne_nil_of_length_pos hlen
  obtain ⟨a, t, hat⟩ := List.exists_cons_of_ne_nil hne
  have ha : a ∈ (tailFromRow μ i).2.parts := by
    change a ∈ ((μ.parts.sort (· ≥ ·)).drop (i : ℕ) : Multiset ℕ)
    rw [hat]
    simp
  have hapos := (tailFromRow μ i).2.parts_pos ha
  change 0 < ((μ.parts.sort (· ≥ ·)).drop (i : ℕ)).sum
  rw [hat, List.sum_cons]
  omega

theorem tailFromRow_fst_le {n : ℕ} (μ : n.Partition) (i : Fin (rowCount μ)) :
    (tailFromRow μ i).1 ≤ n := by
  change ((μ.parts.sort (· ≥ ·)).drop (i : ℕ)).sum ≤ n
  calc ((μ.parts.sort (· ≥ ·)).drop (i : ℕ)).sum
      ≤ (μ.parts.sort (· ≥ ·)).sum :=
        List.Sublist.sum_le_sum (List.drop_sublist _ _) (fun _ _ ↦ Nat.zero_le _)
    _ = n := by rw [← Multiset.sum_coe, Multiset.sort_eq, μ.parts_sum]

theorem rowCount_tailFromRow {n : ℕ} (μ : n.Partition) (i : Fin (rowCount μ)) :
    rowCount (tailFromRow μ i).2 = rowCount μ - (i : ℕ) := by
  have hcard : (tailFromRow μ i).2.parts.card = rowCount μ - (i : ℕ) := by
    calc (tailFromRow μ i).2.parts.card
        = ((tailFromRow μ i).2.parts.sort (· ≥ ·)).length := (Multiset.length_sort _).symm
      _ = ((μ.parts.sort (· ≥ ·)).drop (i : ℕ)).length := by rw [sort_parts_tailFromRow]
      _ = (μ.parts.sort (· ≥ ·)).length - (i : ℕ) := List.length_drop
      _ = μ.parts.card - (i : ℕ) := by rw [Multiset.length_sort]
      _ = rowCount μ - (i : ℕ) := by congr 1; exact (rowCount_eq_card_parts μ).symm
  rw [rowCount_eq_card_parts, hcard]

theorem rowLen_tailFromRow {n : ℕ} (μ : n.Partition) (i : Fin (rowCount μ)) (k : ℕ) :
    (YoungDiagram.ofPartition (tailFromRow μ i).2).rowLen k =
      (YoungDiagram.ofPartition μ).rowLen ((i : ℕ) + k) := by
  rw [YoungDiagram.rowLen_ofPartition, YoungDiagram.rowLen_ofPartition, sort_parts_tailFromRow,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem firstRowLen_tailFromRow {n : ℕ} (μ : n.Partition) (i : Fin (rowCount μ)) :
    firstRowLen (tailFromRow μ i).2 = (YoungDiagram.ofPartition μ).rowLen (i : ℕ) := by
  rw [firstRowLen_def, rowLen_tailFromRow, add_zero]

theorem jtBeta_tailFromRow {n : ℕ} (μ : n.Partition) (i : Fin (rowCount μ))
    (k : Fin (rowCount (tailFromRow μ i).2)) :
    jtBeta (tailFromRow μ i).2 k =
      jtBeta μ ⟨(i : ℕ) + (k : ℕ), by
        have hk : (k : ℕ) < rowCount μ - (i : ℕ) := rowCount_tailFromRow μ i ▸ k.isLt
        omega⟩ := by
  have hk : (k : ℕ) < rowCount (tailFromRow μ i).2 := k.isLt
  have hrc := rowCount_tailFromRow μ i
  rw [jtBeta_eq, jtBeta_eq, rowLen_tailFromRow]
  dsimp only
  omega

private theorem addBoxRatio_tailFromRow_eq {n : ℕ} (μ : n.Partition) (i : Fin (rowCount μ)) :
    addBoxRatio (tailFromRow μ i).2 =
      (1 / ((jtBeta μ i : ℝ) + 1)) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin (rowCount μ) ↦ i < j),
          (1 + 1 / ((jtBeta μ i : ℝ) - (jtBeta μ j : ℝ))) := by
  have hpos := tailFromRow_fst_pos μ i
  rw [addBoxRatio_eq_prod hpos, firstRowLen_tailFromRow, rowCount_tailFromRow]
  have hβ : (YoungDiagram.ofPartition μ).rowLen i + (rowCount μ - (i : ℕ)) = jtBeta μ i + 1 := by
    rw [jtBeta_eq]
    have hi := i.isLt
    omega
  have hβR : ((YoungDiagram.ofPartition μ).rowLen i : ℝ) + ((rowCount μ - (i : ℕ) : ℕ) : ℝ) =
      (jtBeta μ i : ℝ) + 1 := by exact_mod_cast hβ
  rw [hβR]
  congr 1
  refine Finset.prod_bij (fun s hs ↦ ⟨(i : ℕ) + s, by
      have := (Finset.mem_Ico.mp hs).2; omega⟩) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    have := (Finset.mem_Ico.mp hs).1
    omega
  · intro s₁ _ s₂ _ h
    have := congrArg Fin.val h
    dsimp only at this
    omega
  · intro j hj
    have hij : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp (Finset.mem_filter.mp hj).2
    refine ⟨(j : ℕ) - (i : ℕ), Finset.mem_Ico.mpr ⟨by omega, by have := j.isLt; omega⟩, ?_⟩
    ext
    dsimp only
    omega
  · intro s hs
    rw [rowLen_tailFromRow]
    let j : Fin (rowCount μ) := ⟨(i : ℕ) + s, by have := (Finset.mem_Ico.mp hs).2; omega⟩
    have hlt : i < j := Fin.mk_lt_mk.mpr (by have := (Finset.mem_Ico.mp hs).1; omega)
    have hβdiff : jtBeta μ j < jtBeta μ i := strictAnti_jtBeta μ hlt
    have hβ_eq : jtBeta μ i - jtBeta μ j =
        (YoungDiagram.ofPartition μ).rowLen i - (YoungDiagram.ofPartition μ).rowLen j + s := by
      rw [jtBeta_eq, jtBeta_eq]
      have hri : (YoungDiagram.ofPartition μ).rowLen j ≤ (YoungDiagram.ofPartition μ).rowLen i :=
        (YoungDiagram.ofPartition μ).rowLen_anti i j hlt.le
      have hjlt : (j : ℕ) < rowCount μ := j.isLt
      have hjval : (j : ℕ) = (i : ℕ) + s := rfl
      omega
    have hriR : ((YoungDiagram.ofPartition μ).rowLen j : ℝ) ≤
        ((YoungDiagram.ofPartition μ).rowLen i : ℝ) :=
      Nat.cast_le.mpr ((YoungDiagram.ofPartition μ).rowLen_anti i j hlt.le)
    have hdiffR : (jtBeta μ i : ℝ) - (jtBeta μ j : ℝ) =
        ((YoungDiagram.ofPartition μ).rowLen i : ℝ) -
          ((YoungDiagram.ofPartition μ).rowLen j : ℝ) + (s : ℝ) := by
      have := congrArg (fun x : ℕ ↦ (x : ℝ)) hβ_eq
      rw [Nat.cast_sub hβdiff.le, Nat.cast_add,
        Nat.cast_sub ((YoungDiagram.ofPartition μ).rowLen_anti i j hlt.le)] at this
      exact this
    have hne : (jtBeta μ i : ℝ) - (jtBeta μ j : ℝ) ≠ 0 :=
      (sub_pos.mpr (Nat.cast_lt.mpr hβdiff)).ne'
    change (((YoungDiagram.ofPartition μ).rowLen i : ℝ) -
        ((YoungDiagram.ofPartition μ).rowLen j : ℝ) + (s : ℝ) + 1) /
        (((YoungDiagram.ofPartition μ).rowLen i : ℝ) -
          ((YoungDiagram.ofPartition μ).rowLen j : ℝ) + (s : ℝ)) =
      1 + 1 / ((jtBeta μ i : ℝ) - (jtBeta μ j : ℝ))
    rw [← hdiffR, add_div, div_self hne]

private theorem jtCoeff_div_zero_eq {n : ℕ} (hn : 0 < n) (μ : n.Partition)
    (i : Fin (rowCount μ)) (hi : 1 ≤ (i : ℕ)) :
    jtCoeff μ i / jtCoeff μ ⟨0, rowCount_pos hn μ⟩ =
      ((jtBeta μ i).factorial : ℝ) / ((jtBeta μ ⟨0, rowCount_pos hn μ⟩).factorial : ℝ) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin (rowCount μ) ↦ 0 < (j : ℕ) ∧ j < i),
          ((jtBeta μ ⟨0, rowCount_pos hn μ⟩ : ℝ) - (jtBeta μ j : ℝ)) /
            ((jtBeta μ j : ℝ) - (jtBeta μ i : ℝ))) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin (rowCount μ) ↦ i < j),
          ((jtBeta μ ⟨0, rowCount_pos hn μ⟩ : ℝ) - (jtBeta μ j : ℝ)) /
            ((jtBeta μ i : ℝ) - (jtBeta μ j : ℝ))) := by
  let i₀ : Fin (rowCount μ) := ⟨0, rowCount_pos hn μ⟩
  have hi₀0 : (i₀ : ℕ) = 0 := rfl
  have hi_ne : i ≠ i₀ := fun h ↦ by have hv := congrArg Fin.val h; omega
  let l : Fin (rowCount μ) → ℝ := fun p ↦ (jtBeta μ p : ℝ)
  let N_i := ∏ p : Fin (rowCount μ), ∏ q ∈ Finset.Ioi p,
    if p ≠ i ∧ q ≠ i then l p - l q else 1
  let N_0 := ∏ p : Fin (rowCount μ), ∏ q ∈ Finset.Ioi p,
    if p ≠ i₀ ∧ q ≠ i₀ then l p - l q else 1
  let J₁ := Finset.univ.filter (fun j : Fin (rowCount μ) ↦ 0 < (j : ℕ) ∧ j < i)
  let J₂ := Finset.univ.filter (fun j : Fin (rowCount μ) ↦ i < j)
  let J₀ := Finset.univ.filter (fun j : Fin (rowCount μ) ↦ 0 < (j : ℕ) ∧ j ≠ i)
  have hpt : ∀ p : Fin (rowCount μ), ∀ q ∈ Finset.Ioi p,
      (if p ≠ i ∧ q ≠ i then l p - l q else 1) *
        (if q = i ∧ 0 < (p : ℕ) then l p - l i else 1) *
        (if p = i then l i - l q else 1) =
      (if p ≠ i₀ ∧ q ≠ i₀ then l p - l q else 1) *
        (if p = i₀ ∧ q ≠ i then l i₀ - l q else 1) := by
    intro p q hq
    have hpq : p < q := Finset.mem_Ioi.mp hq
    have hq0 : q ≠ i₀ := fun h ↦ by
      have hlt : (p : ℕ) < (q : ℕ) := hpq
      rw [h, hi₀0] at hlt; omega
    by_cases hp0 : p = i₀
    · subst hp0
      by_cases hqi : q = i
      · subst hqi; simp [hi₀0, hi_ne.symm]
      · simp [hi₀0, hi_ne.symm, hqi]
    · have hppos : 0 < (p : ℕ) := Nat.pos_of_ne_zero fun h ↦ hp0 (Fin.ext h)
      by_cases hpi : p = i
      · subst hpi; simp [hp0, hq0, hpq.ne']
      · by_cases hqi : q = i
        · subst hqi; simp [hp0, hq0, hppos, hpi]
        · simp [hp0, hq0, hpi, hqi]
  have hprod_pt :
      N_i * (∏ p : Fin (rowCount μ), ∏ q ∈ Finset.Ioi p,
          if q = i ∧ 0 < (p : ℕ) then l p - l i else 1) *
        (∏ p : Fin (rowCount μ), ∏ q ∈ Finset.Ioi p, if p = i then l i - l q else 1) =
      N_0 * (∏ p : Fin (rowCount μ), ∏ q ∈ Finset.Ioi p,
          if p = i₀ ∧ q ≠ i then l i₀ - l q else 1) := by
    have h := Finset.prod_congr rfl fun p (_ : p ∈ Finset.univ) ↦
      Finset.prod_congr rfl fun q hq ↦ hpt p q hq
    simpa only [Finset.prod_mul_distrib] using h
  have hF1 : (∏ p : Fin (rowCount μ), ∏ q ∈ Finset.Ioi p,
        if q = i ∧ 0 < (p : ℕ) then l p - l i else 1) = ∏ j ∈ J₁, (l j - l i) := by
    dsimp only [J₁]
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    by_cases hpi : p < i
    · have hi_mem : i ∈ Finset.Ioi p := Finset.mem_Ioi.mpr hpi
      rw [Finset.prod_eq_single i (fun q _ hq ↦ by simp [hq]) (fun h ↦ absurd hi_mem h)]
      by_cases hp0 : 0 < (p : ℕ) <;> simp [hpi, hp0]
    · rw [ite_eq_right (not_and_of_not_right _ hpi)]
      exact Finset.prod_eq_one fun q hq ↦ by
        have hqi : q ≠ i := fun h ↦ hpi (h ▸ Finset.mem_Ioi.mp hq)
        exact ite_eq_right (fun hc ↦ hqi hc.1)
  have hF2 : (∏ p : Fin (rowCount μ), ∏ q ∈ Finset.Ioi p,
        if p = i then l i - l q else 1) = ∏ j ∈ J₂, (l i - l j) := by
    rw [Finset.prod_eq_single i
        (fun p _ hp ↦ Finset.prod_eq_one fun _ _ ↦ ite_eq_right hp)
        (fun h ↦ absurd (Finset.mem_univ i) h)]
    refine Finset.prod_bij (fun q _ ↦ q)
      (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mp hq⟩)
      (fun _ _ _ _ h ↦ h)
      (fun q hq ↦ ⟨q, Finset.mem_Ioi.mpr (Finset.mem_filter.mp hq).2, rfl⟩)
      (fun _ _ ↦ ite_eq_left rfl)
  have hG0 : (∏ p : Fin (rowCount μ), ∏ q ∈ Finset.Ioi p,
        if p = i₀ ∧ q ≠ i then l i₀ - l q else 1) = ∏ j ∈ J₀, (l i₀ - l j) := by
    rw [Finset.prod_eq_single i₀
        (fun p _ hp ↦ Finset.prod_eq_one fun _ _ ↦ by simp [hp])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)]
    have hIoi : Finset.Ioi i₀ = Finset.univ.filter (fun q : Fin (rowCount μ) ↦ 0 < (q : ℕ)) := by
      ext q; simp [i₀, Finset.mem_Ioi, Fin.lt_def]
    rw [hIoi]
    simp_rw [true_and]
    dsimp only [J₀]
    rw [Finset.prod_filter, Finset.prod_filter]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    by_cases hq0 : 0 < (q : ℕ) <;> by_cases hqi : q ≠ i <;> simp [hq0, hqi]
  have hJ0 : (∏ j ∈ J₀, (l i₀ - l j)) = (∏ j ∈ J₁, (l i₀ - l j)) * ∏ j ∈ J₂, (l i₀ - l j) := by
    rw [← Finset.prod_filter_mul_prod_filter_not J₀ (fun j ↦ j < i)]
    congr 1
    · refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext j; simp only [J₀, J₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.ne⟩, h2⟩⟩
    · refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext j; simp only [J₀, J₂, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      exact ⟨fun ⟨⟨_, hne⟩, hle⟩ ↦ lt_of_le_of_ne hle hne.symm,
        fun hlt ↦ ⟨⟨by have hltv : (i : ℕ) < (j : ℕ) := hlt; omega, hlt.ne'⟩, hlt.le⟩⟩
  rw [hF1, hF2, hG0, hJ0] at hprod_pt
  let D_i := ∏ p : Fin (rowCount μ), if p ≠ i then ((jtBeta μ p).factorial : ℝ) else 1
  let D_0 := ∏ p : Fin (rowCount μ), if p ≠ i₀ then ((jtBeta μ p).factorial : ℝ) else 1
  have hden_pt : D_i * ((jtBeta μ i).factorial : ℝ) = D_0 * ((jtBeta μ i₀).factorial : ℝ) := by
    have hi_prod : ((jtBeta μ i).factorial : ℝ) =
        ∏ p : Fin (rowCount μ), if p = i then ((jtBeta μ p).factorial : ℝ) else 1 :=
      ((Finset.prod_eq_single i (f := fun p ↦ if p = i then ((jtBeta μ p).factorial : ℝ) else 1)
        (fun _ _ hp ↦ ite_eq_right hp)
        (fun h ↦ absurd (Finset.mem_univ i) h)).trans (ite_eq_left rfl)).symm
    have h0_prod : ((jtBeta μ i₀).factorial : ℝ) =
        ∏ p : Fin (rowCount μ), if p = i₀ then ((jtBeta μ p).factorial : ℝ) else 1 :=
      ((Finset.prod_eq_single i₀ (f := fun p ↦ if p = i₀ then ((jtBeta μ p).factorial : ℝ) else 1)
        (fun _ _ hp ↦ ite_eq_right hp)
        (fun h ↦ absurd (Finset.mem_univ i₀) h)).trans (ite_eq_left rfl)).symm
    rw [hi_prod, h0_prod]
    dsimp only [D_i, D_0]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    by_cases hpi : p = i <;> by_cases hp0 : p = i₀ <;> simp [hpi, hp0, hi_ne, hi_ne.symm]
  have hN0_ne : N_0 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ ↦ Finset.prod_ne_zero_iff.mpr fun q hq ↦ by
      split_ifs
      · exact (sub_pos.mpr (Nat.cast_lt.mpr (strictAnti_jtBeta μ (Finset.mem_Ioi.mp hq)))).ne'
      · exact one_ne_zero
  have hDi_ne : D_i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by
    split_ifs <;> [exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _); exact one_ne_zero]
  have hD0_ne : D_0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by
    split_ifs <;> [exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _); exact one_ne_zero]
  have hfac0_ne : ((jtBeta μ i₀).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprod1_ne : (∏ j ∈ J₁, (l j - l i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦
      (sub_pos.mpr (Nat.cast_lt.mpr (strictAnti_jtBeta μ (Finset.mem_filter.mp hj).2.2))).ne'
  have hprod2_ne : (∏ j ∈ J₂, (l i - l j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦
      (sub_pos.mpr (Nat.cast_lt.mpr (strictAnti_jtBeta μ (Finset.mem_filter.mp hj).2))).ne'
  rw [jtCoeff_def, jtCoeff_def]
  change (N_i / D_i) / (N_0 / D_0) = ((jtBeta μ i).factorial : ℝ) / ((jtBeta μ i₀).factorial : ℝ) *
    (∏ j ∈ J₁, (l i₀ - l j) / (l j - l i)) * (∏ j ∈ J₂, (l i₀ - l j) / (l i - l j))
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
  field_simp [hN0_ne, hDi_ne, hD0_ne, hfac0_ne, hprod1_ne, hprod2_ne]
  have hcross : N_i * D_0 * ((jtBeta μ i₀).factorial : ℝ) *
        (∏ x ∈ J₁, (l x - l i)) * (∏ x ∈ J₂, (l i - l x)) =
      D_i * N_0 * ((jtBeta μ i).factorial : ℝ) *
        (∏ x ∈ J₁, (l i₀ - l x)) * (∏ x ∈ J₂, (l i₀ - l x)) := by
    calc N_i * D_0 * ((jtBeta μ i₀).factorial : ℝ) *
          (∏ x ∈ J₁, (l x - l i)) * (∏ x ∈ J₂, (l i - l x))
        = (N_i * (∏ x ∈ J₁, (l x - l i)) * (∏ x ∈ J₂, (l i - l x))) *
            (D_0 * ((jtBeta μ i₀).factorial : ℝ)) := by ring
      _ = (N_0 * ((∏ x ∈ J₁, (l i₀ - l x)) * (∏ x ∈ J₂, (l i₀ - l x)))) *
            (D_i * ((jtBeta μ i).factorial : ℝ)) := by rw [hprod_pt, hden_pt]
      _ = D_i * N_0 * ((jtBeta μ i).factorial : ℝ) *
            (∏ x ∈ J₁, (l i₀ - l x)) * (∏ x ∈ J₂, (l i₀ - l x)) := by ring
  linarith [hcross]

private theorem jtBeta_sub_pos {n : ℕ} (μ : n.Partition) {p q : Fin (rowCount μ)}
    (hpq : p < q) : (0 : ℝ) < (jtBeta μ p : ℝ) - (jtBeta μ q : ℝ) :=
  sub_pos.mpr (Nat.cast_lt.mpr (strictAnti_jtBeta μ hpq))

private theorem prod_J1_nonneg {n : ℕ} (hn : 0 < n) (μ : n.Partition) (i : Fin (rowCount μ)) :
    0 ≤ ∏ j ∈ Finset.univ.filter (fun j : Fin (rowCount μ) ↦ 0 < (j : ℕ) ∧ j < i),
      ((jtBeta μ ⟨0, rowCount_pos hn μ⟩ : ℝ) - (jtBeta μ j : ℝ)) /
        ((jtBeta μ j : ℝ) - (jtBeta μ i : ℝ)) :=
  Finset.prod_nonneg fun _ hj ↦ div_nonneg
    (jtBeta_sub_pos μ (Fin.mk_lt_mk.mpr (Finset.mem_filter.mp hj).2.1)).le
    (jtBeta_sub_pos μ (Finset.mem_filter.mp hj).2.2).le

private theorem prod_J2_nonneg {n : ℕ} (hn : 0 < n) (μ : n.Partition) (i : Fin (rowCount μ)) :
    0 ≤ ∏ j ∈ Finset.univ.filter (fun j : Fin (rowCount μ) ↦ i < j),
      ((jtBeta μ ⟨0, rowCount_pos hn μ⟩ : ℝ) - (jtBeta μ j : ℝ)) /
        ((jtBeta μ i : ℝ) - (jtBeta μ j : ℝ)) :=
  Finset.prod_nonneg fun _ hj ↦ div_nonneg
    (jtBeta_sub_pos μ (lt_of_le_of_lt (Fin.mk_le_mk.mpr (Nat.zero_le _))
      (Finset.mem_filter.mp hj).2)).le
    (jtBeta_sub_pos μ (Finset.mem_filter.mp hj).2).le

private theorem orderEmb_add_le_apply {k : ℕ} (e : Fin k ↪o ℕ) (a b : Fin k)
    (hab : a ≤ b) : e a + ((b : ℕ) - (a : ℕ)) ≤ e b := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show (a : ℕ) ≤ (b : ℕ) from hab)
  induction d generalizing a with
  | zero => have heq : a = b := Fin.ext (by omega); subst heq; simp
  | succ d ih =>
    have ha1 : (a : ℕ) + 1 < k := by have := b.isLt; omega
    let a' : Fin k := ⟨(a : ℕ) + 1, ha1⟩
    have hlt : e a < e a' := e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    have hstep := ih a' (Fin.mk_le_mk.mpr (by omega)) (by dsimp only [a']; omega)
    dsimp only [a'] at hlt hstep
    omega

private theorem prod_range_sub_eq_descFactorial (d k : ℕ) :
    ∏ m ∈ Finset.range k, (d - m) = d.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, mul_comm]

private theorem first_prod_le_choose {n : ℕ} (hn : 0 < n) (μ : n.Partition)
    (i : Fin (rowCount μ)) (hi : 1 ≤ (i : ℕ)) :
    (∏ j ∈ Finset.univ.filter (fun j : Fin (rowCount μ) ↦ 0 < (j : ℕ) ∧ j < i),
      ((jtBeta μ ⟨0, rowCount_pos hn μ⟩ : ℝ) - (jtBeta μ j : ℝ)) /
        ((jtBeta μ j : ℝ) - (jtBeta μ i : ℝ))) ≤
      (((jtDelta μ i - 1).choose ((i : ℕ) - 1) : ℕ) : ℝ) := by
  let J := Finset.univ.filter (fun j : Fin (rowCount μ) ↦ 0 < (j : ℕ) ∧ j < i)
  let S := J.image (jtDelta μ)
  have hcardJ : J.card = (i : ℕ) - 1 := by
    have hJ : J = (Finset.Ico 1 (i : ℕ)).attach.image (fun k ↦ ⟨k.1, by
        have := (Finset.mem_Ico.mp k.2).2; exact lt_trans this i.isLt⟩) := by
      ext j
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Finset.mem_Ico, Fin.lt_def, Subtype.exists]
      exact ⟨fun ⟨hj0, hji⟩ ↦ ⟨(j : ℕ), ⟨hj0, hji⟩, Fin.ext rfl⟩,
        fun ⟨x, ⟨hx1, hxi⟩, h⟩ ↦ h ▸ ⟨hx1, hxi⟩⟩
    rw [hJ, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Nat.card_Ico]
  have hcardS : S.card = (i : ℕ) - 1 :=
    hcardJ ▸ Finset.card_image_of_injective J (strictMono_jtDelta μ).injective
  have hS_sub : S ⊆ Finset.Icc 1 (jtDelta μ i - 1) := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    have hpos : 1 ≤ jtDelta μ j := jtDelta_pos_of_pos (Finset.mem_filter.mp hj).2.1
    have hlt : jtDelta μ j < jtDelta μ i := strictMono_jtDelta μ (Finset.mem_filter.mp hj).2.2
    exact Finset.mem_Icc.mpr ⟨hpos, by omega⟩
  have hprod_S : (∏ j ∈ J,
      ((jtBeta μ ⟨0, rowCount_pos hn μ⟩ : ℝ) - (jtBeta μ j : ℝ)) /
        ((jtBeta μ j : ℝ) - (jtBeta μ i : ℝ))) =
      ∏ a ∈ S, (a : ℝ) / ((jtDelta μ i - a : ℕ) : ℝ) := by
    dsimp only [S]
    rw [Finset.prod_image (fun _ _ _ _ h ↦ (strictMono_jtDelta μ).injective h)]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji := (Finset.mem_filter.mp hj).2.2
    have h0j : jtBeta μ j ≤ jtBeta μ ⟨0, rowCount_pos hn μ⟩ := by
      rw [← jtBeta_add_jtDelta μ j]; exact Nat.le_add_right _ _
    have hδj : (jtDelta μ j : ℝ) = (jtBeta μ ⟨0, rowCount_pos hn μ⟩ : ℝ) - (jtBeta μ j : ℝ) := by
      rw [jtDelta_def, Nat.cast_sub h0j]
    have hji_eq : jtBeta μ j - jtBeta μ i = jtDelta μ i - jtDelta μ j := by
      have hj1 := jtBeta_add_jtDelta μ j; have hi1 := jtBeta_add_jtDelta μ i; omega
    have hjiR : (jtBeta μ j : ℝ) - (jtBeta μ i : ℝ) = ((jtDelta μ i - jtDelta μ j : ℕ) : ℝ) := by
      rw [← hji_eq, Nat.cast_sub (strictAnti_jtBeta μ hji).le]
    rw [hδj, hjiR]
  rw [hprod_S]
  let k := (i : ℕ) - 1
  let e : Fin k ↪o ℕ := S.orderEmbOfFin hcardS
  have he_prod : (∏ a ∈ S, (a : ℝ) / ((jtDelta μ i - a : ℕ) : ℝ)) =
      ∏ m : Fin k, (e m : ℝ) / ((jtDelta μ i - e m : ℕ) : ℝ) := by
    symm
    refine Finset.prod_bij (fun m _ ↦ e m)
      (fun m _ ↦ Finset.orderEmbOfFin_mem S hcardS m)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun a ha ↦ ⟨(S.orderIsoOfFin hcardS).symm ⟨a, ha⟩, Finset.mem_univ _, by
        change ((S.orderIsoOfFin hcardS) ((S.orderIsoOfFin hcardS).symm ⟨a, ha⟩)).1 = a
        simp⟩)
      (fun _ _ ↦ rfl)
  have hle_term : ∀ m : Fin k,
      (e m : ℝ) / ((jtDelta μ i - e m : ℕ) : ℝ) ≤
        ((jtDelta μ i - (k - (m : ℕ)) : ℕ) : ℝ) / ((k - (m : ℕ) : ℕ) : ℝ) := by
    intro m
    have hm_lt : (m : ℕ) < k := m.isLt
    have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) hm_lt
    let last : Fin k := ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩
    have hle_top : e last ≤ jtDelta μ i - 1 :=
      (Finset.mem_Icc.mp (hS_sub (Finset.orderEmbOfFin_mem S hcardS last))).2
    have hord := orderEmb_add_le_apply e m last (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt hm_lt))
    dsimp only [last] at hle_top hord
    have hδ_pos : 1 ≤ jtDelta μ i := jtDelta_pos_of_pos (by omega : 0 < (i : ℕ))
    have hm_bound : e m ≤ jtDelta μ i - (k - (m : ℕ)) := by omega
    have hden_bound : k - (m : ℕ) ≤ jtDelta μ i - e m := by omega
    have hk_pos_m : 0 < k - (m : ℕ) := Nat.sub_pos_of_lt hm_lt
    exact div_le_div₀ (by positivity) (Nat.cast_le.mpr hm_bound) (Nat.cast_pos.mpr hk_pos_m)
      (Nat.cast_le.mpr hden_bound)
  have hprod_le : (∏ m : Fin k, (e m : ℝ) / ((jtDelta μ i - e m : ℕ) : ℝ)) ≤
      ∏ m : Fin k, ((jtDelta μ i - (k - (m : ℕ)) : ℕ) : ℝ) / ((k - (m : ℕ) : ℕ) : ℝ) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      fun m _ ↦ hle_term m
  have hrhs_eq : (∏ m : Fin k,
        ((jtDelta μ i - (k - (m : ℕ)) : ℕ) : ℝ) / ((k - (m : ℕ) : ℕ) : ℝ)) =
      (((jtDelta μ i - 1).choose k : ℕ) : ℝ) := by
    rw [← Equiv.prod_comp Fin.revPerm]
    have hrev : ∀ m : Fin k, k - ((Fin.revPerm m : Fin k) : ℕ) = (m : ℕ) + 1 := fun m ↦ by
      simp only [Fin.revPerm_apply, Fin.val_rev]; omega
    simp_rw [hrev, Finset.prod_div_distrib]
    have hnum_desc : ∏ m : Fin k, ((jtDelta μ i - ((m : ℕ) + 1) : ℕ) : ℝ) =
        (((jtDelta μ i - 1).descFactorial k : ℕ) : ℝ) := by
      have hnat : ∏ m : Fin k, (jtDelta μ i - ((m : ℕ) + 1)) =
          (jtDelta μ i - 1).descFactorial k := by
        rw [Fin.prod_univ_eq_prod_range (fun m ↦ jtDelta μ i - (m + 1)),
          Finset.prod_congr rfl fun m _ ↦ show jtDelta μ i - (m + 1) = jtDelta μ i - 1 - m by
            omega]
        exact prod_range_sub_eq_descFactorial (jtDelta μ i - 1) k
      exact_mod_cast hnat
    have hden_fac : ∏ m : Fin k, (((m : ℕ) + 1 : ℕ) : ℝ) = (k.factorial : ℝ) := by
      have hnat : ∏ m : Fin k, ((m : ℕ) + 1) = k.factorial := by
        rw [Fin.prod_univ_eq_prod_range (fun m ↦ m + 1), Finset.prod_range_add_one_eq_factorial]
      exact_mod_cast hnat
    have hdesc : (((jtDelta μ i - 1).descFactorial k : ℕ) : ℝ) =
        (k.factorial : ℝ) * (((jtDelta μ i - 1).choose k : ℕ) : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (jtDelta μ i - 1) k
    have hkfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [hnum_desc, hden_fac, hdesc, mul_div_cancel_left₀ _ hkfac_ne]
  rw [he_prod]
  exact hprod_le.trans_eq hrhs_eq

private theorem factorial_div_factorial_add_le (b d : ℕ) :
    (b.factorial : ℝ) / ((b + d).factorial : ℝ) ≤ (1 / ((b : ℝ) + 1)) ^ d := by
  induction d with
  | zero =>
    simp [div_self (show (b.factorial : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b))]
  | succ d ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hle : (1 : ℝ) / ((b + d + 1 : ℕ) : ℝ) ≤ 1 / ((b : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast (by omega : b + 1 ≤ b + d + 1)
    calc (b.factorial : ℝ) / (((b + d + 1 : ℕ) : ℝ) * ((b + d).factorial : ℝ))
        = ((b.factorial : ℝ) / ((b + d).factorial : ℝ)) * (1 / ((b + d + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (1 / ((b : ℝ) + 1)) ^ d * (1 / ((b : ℝ) + 1)) :=
          mul_le_mul ih hle (by positivity) (by positivity)

/-- Bound on `c_i / c_0` via adding one box to the tail partition `τ^i` (`lem:bound for c_i/c_1`,
part 1). -/
theorem jtCoeff_div_zero_le_addBoxRatio {n : ℕ} (hn : 0 < n) (μ : n.Partition)
    (i : Fin (rowCount μ)) (hi : 1 ≤ (i : ℕ)) :
    jtCoeff μ i / jtCoeff μ ⟨0, rowCount_pos hn μ⟩ ≤
      (((jtDelta μ i - 1).choose ((i : ℕ) - 1) : ℕ) : ℝ) *
        (addBoxRatio (tailFromRow μ i).2) ^ (jtDelta μ i) := by
  rw [jtCoeff_div_zero_eq hn μ i hi]
  let i₀ : Fin (rowCount μ) := ⟨0, rowCount_pos hn μ⟩
  let δ := jtDelta μ i
  have hβ0 : jtBeta μ i + δ = jtBeta μ i₀ := jtBeta_add_jtDelta μ i
  have hfac : ((jtBeta μ i).factorial : ℝ) / ((jtBeta μ i₀).factorial : ℝ) ≤
      (1 / ((jtBeta μ i : ℝ) + 1)) ^ δ := by
    rw [← hβ0]; exact factorial_div_factorial_add_le (jtBeta μ i) δ
  have hprod2 : (∏ j ∈ Finset.univ.filter (fun j : Fin (rowCount μ) ↦ i < j),
        ((jtBeta μ i₀ : ℝ) - (jtBeta μ j : ℝ)) / ((jtBeta μ i : ℝ) - (jtBeta μ j : ℝ))) ≤
      (∏ j ∈ Finset.univ.filter (fun j : Fin (rowCount μ) ↦ i < j),
        (1 + 1 / ((jtBeta μ i : ℝ) - (jtBeta μ j : ℝ)))) ^ δ := by
    rw [← Finset.prod_pow]
    refine Finset.prod_le_prod₀ (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · have hij := (Finset.mem_filter.mp hj).2
      exact div_nonneg (jtBeta_sub_pos μ (lt_of_le_of_lt (Fin.mk_le_mk.mpr (Nat.zero_le _)) hij)).le
        (jtBeta_sub_pos μ hij).le
    · have hb_pos := jtBeta_sub_pos μ (Finset.mem_filter.mp hj).2
      have h0_eq : (jtBeta μ i₀ : ℝ) = (jtBeta μ i : ℝ) + (δ : ℝ) := by exact_mod_cast hβ0.symm
      rw [show ((jtBeta μ i₀ : ℝ) - (jtBeta μ j : ℝ)) / ((jtBeta μ i : ℝ) - (jtBeta μ j : ℝ)) =
          1 + (δ : ℝ) * (1 / ((jtBeta μ i : ℝ) - (jtBeta μ j : ℝ))) by
        rw [h0_eq]; field_simp [hb_pos.ne']; ring]
      exact one_add_mul_le_pow (by linarith [div_nonneg zero_le_one hb_pos.le]) δ
  have htail : ((jtBeta μ i).factorial : ℝ) / ((jtBeta μ i₀).factorial : ℝ) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin (rowCount μ) ↦ i < j),
          ((jtBeta μ i₀ : ℝ) - (jtBeta μ j : ℝ)) / ((jtBeta μ i : ℝ) - (jtBeta μ j : ℝ))) ≤
      (addBoxRatio (tailFromRow μ i).2) ^ δ := by
    calc ((jtBeta μ i).factorial : ℝ) / ((jtBeta μ i₀).factorial : ℝ) * _
        ≤ (1 / ((jtBeta μ i : ℝ) + 1)) ^ δ *
            (∏ j ∈ Finset.univ.filter (fun j : Fin (rowCount μ) ↦ i < j),
              (1 + 1 / ((jtBeta μ i : ℝ) - (jtBeta μ j : ℝ)))) ^ δ :=
          mul_le_mul hfac hprod2 (prod_J2_nonneg hn μ i) (by positivity)
      _ = ((1 / ((jtBeta μ i : ℝ) + 1)) *
            ∏ j ∈ Finset.univ.filter (fun j : Fin (rowCount μ) ↦ i < j),
              (1 + 1 / ((jtBeta μ i : ℝ) - (jtBeta μ j : ℝ)))) ^ δ := by rw [← mul_pow]
      _ = (addBoxRatio (tailFromRow μ i).2) ^ δ := by rw [← addBoxRatio_tailFromRow_eq μ i]
  have hmul : (∏ j ∈ Finset.univ.filter (fun j : Fin (rowCount μ) ↦ 0 < (j : ℕ) ∧ j < i),
        ((jtBeta μ i₀ : ℝ) - (jtBeta μ j : ℝ)) / ((jtBeta μ j : ℝ) - (jtBeta μ i : ℝ))) *
      (((jtBeta μ i).factorial : ℝ) / ((jtBeta μ i₀).factorial : ℝ) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin (rowCount μ) ↦ i < j),
          ((jtBeta μ i₀ : ℝ) - (jtBeta μ j : ℝ)) / ((jtBeta μ i : ℝ) - (jtBeta μ j : ℝ)))) ≤
      (((jtDelta μ i - 1).choose ((i : ℕ) - 1) : ℕ) : ℝ) *
        (addBoxRatio (tailFromRow μ i).2) ^ δ :=
    mul_le_mul (first_prod_le_choose hn μ i hi) htail
      (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (prod_J2_nonneg hn μ i))
      (Nat.cast_nonneg _)
  linarith [hmul]

/-- Bound on `c_i / c_0` when `0 < δ_i ≤ ℓ / 2` (`lem:bound for c_i/c_1`, part 2). -/
theorem jtCoeff_div_zero_le_of_jtDelta_le_half {n : ℕ} (hn : 0 < n) (μ : n.Partition)
    (i : Fin (rowCount μ)) (hi : 1 ≤ (i : ℕ)) (hpos : 0 < jtDelta μ i)
    (hle : (jtDelta μ i : ℝ) ≤ (firstRowLen μ : ℝ) / 2) :
    jtCoeff μ i / jtCoeff μ ⟨0, rowCount_pos hn μ⟩ ≤
      (8 * (n : ℝ) / (firstRowLen μ : ℝ) ^ 2) ^ (jtDelta μ i) := by
  have h1 := jtCoeff_div_zero_le_addBoxRatio hn μ i hi
  have hchoose : (((jtDelta μ i - 1).choose ((i : ℕ) - 1) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (jtDelta μ i - 1) := by
    exact_mod_cast Nat.choose_le_two_pow (jtDelta μ i - 1) ((i : ℕ) - 1)
  have h2pow : (2 : ℝ) ^ (jtDelta μ i - 1) ≤ (2 : ℝ) ^ (jtDelta μ i) := by
    conv_rhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (jtDelta μ i - 1) by positivity]
  have hℓ_pos : (0 : ℝ) < (firstRowLen μ : ℝ) := Nat.cast_pos.mpr (firstRowLen_pos hn μ)
  have hℓi_ge : (firstRowLen μ : ℝ) / 2 ≤ (firstRowLen (tailFromRow μ i).2 : ℝ) := by
    rw [firstRowLen_tailFromRow]
    have hrowR : ((YoungDiagram.ofPartition μ).rowLen (i : ℕ) : ℝ) =
        (firstRowLen μ : ℝ) + (i : ℝ) - (jtDelta μ i : ℝ) := by
      have := congrArg (fun x : ℤ ↦ (x : ℝ)) (rowLen_int_sub_eq_firstRowLen_sub_jtDelta μ i)
      push_cast at this; linarith
    have hiR : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    linarith
  have hadd_le : addBoxRatio (tailFromRow μ i).2 ≤ 4 * (n : ℝ) / (firstRowLen μ : ℝ) ^ 2 := by
    have hN_le : ((tailFromRow μ i).1 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (tailFromRow_fst_le μ i)
    have hbox := addBoxRatio_le (tailFromRow_fst_pos μ i) (tailFromRow μ i).2
    have hden_ge : ((firstRowLen μ : ℝ) / 2) ^ 2 ≤
        (firstRowLen (tailFromRow μ i).2 : ℝ) * ((firstRowLen (tailFromRow μ i).2 : ℝ) + 1) := by
      nlinarith
    calc addBoxRatio (tailFromRow μ i).2
        ≤ ((tailFromRow μ i).1 : ℝ) /
            ((firstRowLen (tailFromRow μ i).2 : ℝ) *
              ((firstRowLen (tailFromRow μ i).2 : ℝ) + 1)) := hbox
      _ ≤ (n : ℝ) / (((firstRowLen μ : ℝ) / 2) ^ 2) :=
          div_le_div₀ (Nat.cast_nonneg n) hN_le (by positivity) hden_ge
      _ = 4 * (n : ℝ) / (firstRowLen μ : ℝ) ^ 2 := by ring
  calc jtCoeff μ i / jtCoeff μ ⟨0, rowCount_pos hn μ⟩
      ≤ (((jtDelta μ i - 1).choose ((i : ℕ) - 1) : ℕ) : ℝ) *
          (addBoxRatio (tailFromRow μ i).2) ^ (jtDelta μ i) := h1
    _ ≤ (2 : ℝ) ^ (jtDelta μ i) * (4 * (n : ℝ) / (firstRowLen μ : ℝ) ^ 2) ^ (jtDelta μ i) :=
        mul_le_mul (hchoose.trans h2pow)
          (pow_le_pow_left₀ (addBoxRatio_pos _).le hadd_le _)
          (pow_nonneg (addBoxRatio_pos _).le _) (by positivity)
    _ = (8 * (n : ℝ) / (firstRowLen μ : ℝ) ^ 2) ^ (jtDelta μ i) := by
        rw [← mul_pow]; ring_nf

private theorem prod_Icc_one_add_div (L d : ℕ) :
    ∏ b ∈ Finset.Icc 1 L, (1 + (d : ℝ) / (b : ℝ)) =
      ((L + d).factorial : ℝ) / ((L.factorial : ℝ) * (d.factorial : ℝ)) := by
  induction L with
  | zero =>
    simp [div_self (show (d.factorial : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))]
  | succ L ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos L), ih, Nat.succ_add, Nat.factorial_succ,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
    have hL : (L.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L)
    have hd : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    have hL1 : ((L + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero L)
    field_simp [hL, hd, hL1]
    push_cast; ring

/-- Universal bound `c_i / c_0 ≤ 2^{δ_i} / δ_i!` (`lem:bound for c_i/c_1`, part 3). -/
theorem jtCoeff_div_zero_le_two_pow_div_factorial {n : ℕ} (hn : 0 < n) (μ : n.Partition)
    (i : Fin (rowCount μ)) (hi : 1 ≤ (i : ℕ)) :
    jtCoeff μ i / jtCoeff μ ⟨0, rowCount_pos hn μ⟩ ≤
      (2 : ℝ) ^ (jtDelta μ i) / ((jtDelta μ i).factorial : ℝ) := by
  rw [jtCoeff_div_zero_eq hn μ i hi]
  let i₀ : Fin (rowCount μ) := ⟨0, rowCount_pos hn μ⟩
  let δ := jtDelta μ i
  have hδ_pos : 0 < δ := jtDelta_pos_of_pos (by omega : 0 < (i : ℕ))
  have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin (rowCount μ) ↦ 0 < (j : ℕ) ∧ j < i),
        ((jtBeta μ i₀ : ℝ) - (jtBeta μ j : ℝ)) / ((jtBeta μ j : ℝ) - (jtBeta μ i : ℝ))) ≤
      (2 : ℝ) ^ δ := by
    have hch : (((δ - 1).choose ((i : ℕ) - 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (δ - 1) := by
      exact_mod_cast Nat.choose_le_two_pow (δ - 1) ((i : ℕ) - 1)
    have h2 : (2 : ℝ) ^ (δ - 1) ≤ (2 : ℝ) ^ δ := by
      conv_rhs => rw [← Nat.sub_add_cancel hδ_pos, pow_succ]
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (δ - 1) by positivity]
    exact (first_prod_le_choose hn μ i hi).trans (hch.trans h2)
  let S := Finset.univ.filter (fun j : Fin (rowCount μ) ↦ i < j)
  let f : Fin (rowCount μ) → ℕ := fun j ↦ jtBeta μ i - jtBeta μ j
  have hβ0 : jtBeta μ i + δ = jtBeta μ i₀ := jtBeta_add_jtDelta μ i
  have hprod2_eq : (∏ j ∈ S,
        ((jtBeta μ i₀ : ℝ) - (jtBeta μ j : ℝ)) / ((jtBeta μ i : ℝ) - (jtBeta μ j : ℝ))) =
      ∏ b ∈ S.image f, (1 + (δ : ℝ) / (b : ℝ)) := by
    rw [Finset.prod_image (fun j₁ hj₁ j₂ hj₂ h ↦ by
      have h1' : jtBeta μ j₁ < jtBeta μ i := strictAnti_jtBeta μ (Finset.mem_filter.mp hj₁).2
      have h2' : jtBeta μ j₂ < jtBeta μ i := strictAnti_jtBeta μ (Finset.mem_filter.mp hj₂).2
      exact (strictAnti_jtBeta μ).injective (by dsimp only [f] at h; omega))]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hij : jtBeta μ j < jtBeta μ i := strictAnti_jtBeta μ (Finset.mem_filter.mp hj).2
    have hb_pos := jtBeta_sub_pos μ (Finset.mem_filter.mp hj).2
    have h0_eq : (jtBeta μ i₀ : ℝ) = (jtBeta μ i : ℝ) + (δ : ℝ) := by exact_mod_cast hβ0.symm
    dsimp only [f]
    rw [Nat.cast_sub hij.le, h0_eq]
    field_simp [hb_pos.ne']; ring
  have hsub_Icc : S.image f ⊆ Finset.Icc 1 (jtBeta μ i) := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    have hij : jtBeta μ j < jtBeta μ i := strictAnti_jtBeta μ (Finset.mem_filter.mp hj).2
    exact Finset.mem_Icc.mpr ⟨by dsimp only [f]; omega, Nat.sub_le _ _⟩
  have hprod2_le : (∏ j ∈ S,
        ((jtBeta μ i₀ : ℝ) - (jtBeta μ j : ℝ)) / ((jtBeta μ i : ℝ) - (jtBeta μ j : ℝ))) ≤
      ((jtBeta μ i₀).factorial : ℝ) / (((jtBeta μ i).factorial : ℝ) * (δ.factorial : ℝ)) := by
    rw [hprod2_eq]
    calc ∏ b ∈ S.image f, (1 + (δ : ℝ) / (b : ℝ))
        ≤ (∏ b ∈ Finset.Icc 1 (jtBeta μ i) \ S.image f, (1 + (δ : ℝ) / (b : ℝ))) *
            ∏ b ∈ S.image f, (1 + (δ : ℝ) / (b : ℝ)) :=
          le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ by positivity)
            (Finset.one_le_prod₀ fun b _ ↦ by
              linarith [show (0 : ℝ) ≤ (δ : ℝ) / (b : ℝ) by positivity])
      _ = ∏ b ∈ Finset.Icc 1 (jtBeta μ i), (1 + (δ : ℝ) / (b : ℝ)) :=
          Finset.prod_sdiff hsub_Icc
      _ = ((jtBeta μ i₀).factorial : ℝ) / (((jtBeta μ i).factorial : ℝ) * (δ.factorial : ℝ)) := by
          rw [prod_Icc_one_add_div, hβ0]
  have htail_le : ((jtBeta μ i).factorial : ℝ) / ((jtBeta μ i₀).factorial : ℝ) *
        (∏ j ∈ S,
          ((jtBeta μ i₀ : ℝ) - (jtBeta μ j : ℝ)) / ((jtBeta μ i : ℝ) - (jtBeta μ j : ℝ))) ≤
      1 / (δ.factorial : ℝ) := by
    have hfi : ((jtBeta μ i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf0 : ((jtBeta μ i₀).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfd : (δ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    calc ((jtBeta μ i).factorial : ℝ) / ((jtBeta μ i₀).factorial : ℝ) * _
        ≤ ((jtBeta μ i).factorial : ℝ) / ((jtBeta μ i₀).factorial : ℝ) *
            (((jtBeta μ i₀).factorial : ℝ) / (((jtBeta μ i).factorial : ℝ) * (δ.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left hprod2_le (by positivity)
      _ = 1 / (δ.factorial : ℝ) := by field_simp [hfi, hf0, hfd]
  have hmul : (∏ j ∈ Finset.univ.filter (fun j : Fin (rowCount μ) ↦ 0 < (j : ℕ) ∧ j < i),
        ((jtBeta μ i₀ : ℝ) - (jtBeta μ j : ℝ)) / ((jtBeta μ j : ℝ) - (jtBeta μ i : ℝ))) *
      (((jtBeta μ i).factorial : ℝ) / ((jtBeta μ i₀).factorial : ℝ) *
        (∏ j ∈ S,
          ((jtBeta μ i₀ : ℝ) - (jtBeta μ j : ℝ)) / ((jtBeta μ i : ℝ) - (jtBeta μ j : ℝ)))) ≤
      (2 : ℝ) ^ δ * (1 / (δ.factorial : ℝ)) :=
    mul_le_mul h1 htail_le
      (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (prod_J2_nonneg hn μ i))
      (by positivity)
  linarith [hmul, show (2 : ℝ) ^ δ * (1 / (δ.factorial : ℝ)) = (2 : ℝ) ^ δ / (δ.factorial : ℝ) by
    ring]

end JtCoeffRatioBounds

end Papers.arxiv_2609_21645
