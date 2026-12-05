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

public import Papers.arxiv_2609_21645.JacobiTrudiDet

import TauCeti.Combinatorics.Young.HookLength.Formula

/-!
# Adding One Box to the First Row of a Partition

This module formalizes `lem:fTtau_bound_adding_one_box` from *Even-Intersecting Families of
Permutations* (`arXiv:2609.21645`): defining the augmented partition $\tau^+$ obtained by adding
one box to the first row of $\tau \vdash m$, proving the beta-number product formula for
$f^{\tau^+} / ((m + 1) f^\tau)$, and establishing the inductive bound
$$
\frac{f^{\tau^+}}{(m + 1) f^\tau} \le \frac{m}{\tau_1 (\tau_1 + 1)}.
$$

## Main declarations

* `Papers.arxiv_2609_21645.addOneFirstRow`,
  `Papers.arxiv_2609_21645.addBoxRatio`
* `Papers.arxiv_2609_21645.addBoxRatio_eq_prod`,
  `Papers.arxiv_2609_21645.addBoxRatio_le`

## Source correspondence

Compiled `main.tex` (`arXiv:2609.21645`):

* Lemma `lem:fTtau_bound_adding_one_box` (L891--917) and Eq. `eqn:RHS_EXPRS` (L902):
  `addOneFirstRow`, `addBoxRatio`, `addBoxRatio_eq_prod`, `addBoxRatio_le`.
-/

public section

namespace Papers.arxiv_2609_21645

open Finset TauCeti

section AddOneBox

/-- `τ^+`: the partition of `m + 1` obtained by adding one box to the first row of `τ ⊢ m`
(returning `(1)` when `m = 0`). -/
def addOneFirstRow {m : ℕ} (τ : m.Partition) : (m + 1).Partition where
  parts := (firstRowLen τ + 1) ::ₘ (τ.parts.erase (firstRowLen τ))
  parts_pos {k} hk := by
    rcases Multiset.mem_cons.mp hk with rfl | hk'
    · exact Nat.succ_pos _
    · exact τ.parts_pos (Multiset.mem_of_mem_erase hk')
  parts_sum := by
    rcases eq_or_ne m 0 with rfl | hm0
    · have hfl : firstRowLen τ = 0 := Nat.eq_zero_of_le_zero (firstRowLen_le τ)
      have hp : τ.parts = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun x hx ↦ by
        have hxpos := τ.parts_pos hx
        have hxle : x ≤ τ.parts.sum := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) x hx
        rw [τ.parts_sum] at hxle; omega
      rw [hfl, hp]; simp
    · have hmem := firstRowLen_mem_parts (Nat.pos_of_ne_zero hm0) τ
      have hsum := congrArg Multiset.sum (Multiset.cons_erase hmem)
      rw [Multiset.sum_cons, τ.parts_sum] at hsum
      rw [Multiset.sum_cons]; omega

theorem addOneFirstRow_parts {m : ℕ} (τ : m.Partition) :
    (addOneFirstRow τ).parts = (firstRowLen τ + 1) ::ₘ (τ.parts.erase (firstRowLen τ)) := (rfl)

theorem sort_parts_addOneFirstRow {m : ℕ} (τ : m.Partition) :
    (addOneFirstRow τ).parts.sort (· ≥ ·) =
      (firstRowLen τ + 1) :: (τ.parts.sort (· ≥ ·)).tail := by
  have htail_coe : ((τ.parts.sort (· ≥ ·)).tail : Multiset ℕ) =
      τ.parts.erase (firstRowLen τ) := by
    rw [← sort_parts_tailPartition τ, Multiset.sort_eq, tailPartition_parts]
  have hhead_ge : ∀ x ∈ (τ.parts.sort (· ≥ ·)).tail, firstRowLen τ + 1 ≥ x := by
    intro x hx
    cases h : τ.parts.sort (· ≥ ·) with
    | nil => rw [h, List.tail_nil] at hx; exact (List.not_mem_nil hx).elim
    | cons a t =>
      have ha : a = firstRowLen τ := by rw [firstRowLen_eq_headD, h]; rfl
      rw [h, List.tail_cons] at hx
      have hpw := Multiset.pairwise_sort τ.parts (· ≥ ·)
      rw [h, List.pairwise_cons] at hpw
      have hxle := hpw.1 x hx
      omega
  have hpair : ((firstRowLen τ + 1) :: (τ.parts.sort (· ≥ ·)).tail).Pairwise (· ≥ ·) :=
    List.pairwise_cons.mpr ⟨hhead_ge, (Multiset.pairwise_sort τ.parts (· ≥ ·)).tail⟩
  have hanti : Std.Antisymm (fun x y : ℕ ↦ x ≥ y) := ⟨fun _ _ h1 h2 ↦ le_antisymm h2 h1⟩
  refine @List.Perm.eq_of_pairwise' _ (· ≥ ·) hanti _ _
    (Multiset.pairwise_sort (addOneFirstRow τ).parts (· ≥ ·)) hpair ?_
  refine Multiset.coe_eq_coe.mp ?_
  rw [Multiset.sort_eq, addOneFirstRow_parts, ← htail_coe]
  rfl

theorem rowLen_ofPartition_addOneFirstRow_zero {m : ℕ} (τ : m.Partition) :
    (YoungDiagram.ofPartition (addOneFirstRow τ)).rowLen 0 = firstRowLen τ + 1 := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_addOneFirstRow]; rfl

theorem rowLen_ofPartition_addOneFirstRow_succ {m : ℕ} (τ : m.Partition) (k : ℕ) :
    (YoungDiagram.ofPartition (addOneFirstRow τ)).rowLen (k + 1) =
      (YoungDiagram.ofPartition τ).rowLen (k + 1) := by
  rw [YoungDiagram.rowLen_ofPartition, YoungDiagram.rowLen_ofPartition, sort_parts_addOneFirstRow]
  cases h : τ.parts.sort (· ≥ ·) <;> simp

theorem rowCount_addOneFirstRow {m : ℕ} (hm : 0 < m) (τ : m.Partition) :
    rowCount (addOneFirstRow τ) = rowCount τ := by
  rw [rowCount_eq_card_parts, rowCount_eq_card_parts, addOneFirstRow_parts,
    Multiset.card_cons, Multiset.card_erase_of_mem (firstRowLen_mem_parts hm τ)]
  have hpos : 0 < τ.parts.card := Multiset.card_pos.mpr fun h0 ↦
    Multiset.notMem_zero _ (h0 ▸ firstRowLen_mem_parts hm τ)
  exact Nat.sub_add_cancel hpos

/-- The dimension ratio `f^{τ^+} / ((m + 1) f^τ)` when adding one box to the first row. -/
noncomputable def addBoxRatio {m : ℕ} (τ : m.Partition) : ℝ :=
  (standardCount (YoungDiagram.ofPartition (addOneFirstRow τ)) : ℝ) /
    (((m + 1 : ℕ) : ℝ) * (standardCount (YoungDiagram.ofPartition τ) : ℝ))

/-- Definitional unfolding of `addBoxRatio`. -/
theorem addBoxRatio_def {m : ℕ} (τ : m.Partition) :
    addBoxRatio τ =
      (standardCount (YoungDiagram.ofPartition (addOneFirstRow τ)) : ℝ) /
        (((m + 1 : ℕ) : ℝ) * (standardCount (YoungDiagram.ofPartition τ) : ℝ)) := (rfl)

private theorem standardCount_pos (μ : YoungDiagram) : 0 < standardCount μ := by
  have h := TauCeti.standardCount_mul_prod_hookLength μ
  have hpos : 0 < Nat.factorial μ.card := Nat.factorial_pos _
  rw [← h] at hpos
  exact Nat.pos_of_mul_pos_right hpos

theorem addBoxRatio_pos {m : ℕ} (τ : m.Partition) : 0 < addBoxRatio τ := by
  rw [addBoxRatio_def]
  exact div_pos (Nat.cast_pos.mpr (standardCount_pos _))
    (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) (Nat.cast_pos.mpr (standardCount_pos _)))

/-- Beta-number product formula (`eqn:RHS_EXPRS`) for `addBoxRatio τ`. -/
theorem addBoxRatio_eq_prod {m : ℕ} (hm : 0 < m) (τ : m.Partition) :
    addBoxRatio τ =
      (1 / ((firstRowLen τ : ℝ) + (rowCount τ : ℝ))) *
        ∏ s ∈ Finset.Ico 1 (rowCount τ),
          ((firstRowLen τ : ℝ) - ((YoungDiagram.ofPartition τ).rowLen s : ℝ) + (s : ℝ) + 1) /
            ((firstRowLen τ : ℝ) - ((YoungDiagram.ofPartition τ).rowLen s : ℝ) + (s : ℝ)) := by
  let r := rowCount τ
  have hrpos : 0 < r := rowCount_pos hm τ
  obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
  let D := YoungDiagram.ofPartition τ
  let D' := YoungDiagram.ofPartition (addOneFirstRow τ)
  let β : ℕ → ℕ := D.betaNumber r
  let β' : ℕ → ℕ := D'.betaNumber r
  have hβ0 : β' 0 = β 0 + 1 := by
    simp only [β', β, D', D, YoungDiagram.betaNumber_def,
      rowLen_ofPartition_addOneFirstRow_zero, firstRowLen_def]
    omega
  have hβsucc : ∀ k : ℕ, β' (k + 1) = β (k + 1) := fun k ↦ by
    simp only [β', β, D', D, YoungDiagram.betaNumber_def,
      rowLen_ofPartition_addOneFirstRow_succ]
  have hβ_gt : ∀ l ∈ Finset.Ico 1 r, β l < β 0 := fun l hl ↦
    D.betaNumber_lt_betaNumber (Finset.mem_Ico.mp hl).1 (Finset.mem_Ico.mp hl).2
  have hhook1 := TauCeti.standardCount_mul_prod_factorial_betaNumber D (r := r)
    (by dsimp only [r]; rw [rowCount_def])
  have hhook2 := TauCeti.standardCount_mul_prod_factorial_betaNumber D' (r := r)
    (by dsimp only [D', r]; rw [← rowCount_def, rowCount_addOneFirstRow hm τ])
  rw [YoungDiagram.card_ofPartition] at hhook1 hhook2
  have hfac_prod : (∏ i ∈ Finset.range r, (β' i).factorial) =
      (β 0 + 1) * ∏ i ∈ Finset.range r, (β i).factorial := by
    rw [show r = r' + 1 from hr', Finset.prod_range_succ', Finset.prod_range_succ', hβ0,
      Nat.factorial_succ]
    rw [Finset.prod_congr rfl fun x (_ : x ∈ Finset.range r') ↦ by rw [hβsucc x]]
    ring
  let P_rest : ℕ := ∏ k ∈ Finset.range r', ∏ l ∈ Finset.Ico (k + 2) r, (β (k + 1) - β l)
  let P₀ : ℕ := ∏ l ∈ Finset.Ico 1 r, (β 0 - β l)
  let P₁ : ℕ := ∏ l ∈ Finset.Ico 1 r, (β 0 - β l + 1)
  have hvan1 : (∏ k ∈ Finset.range r, ∏ l ∈ Finset.Ico (k + 1) r, (β k - β l)) =
      P_rest * P₀ := by
    have hr_eq : r = r' + 1 := hr'
    conv_lhs => rw [hr_eq, Finset.prod_range_succ']
    dsimp only [P_rest, P₀]
    rw [← hr_eq, zero_add]
  have hvan2 : (∏ k ∈ Finset.range r, ∏ l ∈ Finset.Ico (k + 1) r, (β' k - β' l)) =
      P_rest * P₁ := by
    have hr_eq : r = r' + 1 := hr'
    conv_lhs => rw [hr_eq, Finset.prod_range_succ']
    dsimp only [P_rest, P₁]
    rw [← hr_eq, zero_add]
    congr 1
    · refine Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun l hl ↦ ?_
      have hl2 : 2 ≤ l := by have := (Finset.mem_Ico.mp hl).1; omega
      obtain ⟨l', hl'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
      rw [hβsucc k, hl', hβsucc l']
    · refine Finset.prod_congr rfl fun l hl ↦ ?_
      obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Ico.mp hl).1
      have hlt : β (l' + 1) < β 0 := hβ_gt (l' + 1) hl
      rw [hβ0, hβsucc l']; omega
  rw [hvan1] at hhook1
  rw [hfac_prod, hvan2, Nat.factorial_succ] at hhook2
  have hnat : standardCount D' * (β 0 + 1) * P₀ = (m + 1) * standardCount D * P₁ := by
    have hprod_pos : 0 < ∏ i ∈ Finset.range r, (β i).factorial :=
      Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
    refine Nat.mul_right_cancel hprod_pos ?_
    calc standardCount D' * (β 0 + 1) * P₀ * ∏ i ∈ Finset.range r, (β i).factorial
        = standardCount D' * ((β 0 + 1) * ∏ i ∈ Finset.range r, (β i).factorial) * P₀ := by ring
      _ = ((m + 1) * Nat.factorial m * (P_rest * P₁)) * P₀ := by rw [hhook2]
      _ = (m + 1) * (Nat.factorial m * (P_rest * P₀)) * P₁ := by ring
      _ = (m + 1) * (standardCount D * ∏ i ∈ Finset.range r, (β i).factorial) * P₁ := by
          rw [hhook1]
      _ = (m + 1) * standardCount D * P₁ * ∏ i ∈ Finset.range r, (β i).factorial := by ring
  have hnatR := congrArg (fun x : ℕ ↦ (x : ℝ)) hnat
  push_cast at hnatR
  have hβ0_eq : (β 0 : ℝ) + 1 = (firstRowLen τ : ℝ) + (r : ℝ) := by
    have h : β 0 + 1 = firstRowLen τ + r := by
      simp only [β, D, YoungDiagram.betaNumber_def, firstRowLen_def]; omega
    exact_mod_cast h
  have hsub_eq : ∀ s ∈ Finset.Ico 1 r,
      ((β 0 - β s : ℕ) : ℝ) = (firstRowLen τ : ℝ) - (D.rowLen s : ℝ) + (s : ℝ) := fun s hs ↦ by
    have hle : D.rowLen s ≤ firstRowLen τ := by
      rw [firstRowLen_def]; exact D.rowLen_anti 0 s (Nat.zero_le s)
    have hle0 : (YoungDiagram.ofPartition τ).rowLen s ≤ (YoungDiagram.ofPartition τ).rowLen 0 :=
      (YoungDiagram.ofPartition τ).rowLen_anti 0 s (Nat.zero_le s)
    have hsr : s < r := (Finset.mem_Ico.mp hs).2
    have hnat_sub : β 0 - β s = firstRowLen τ - D.rowLen s + s := by
      simp only [β, D, YoungDiagram.betaNumber_def, firstRowLen_def]
      omega
    rw [hnat_sub, Nat.cast_add, Nat.cast_sub hle]
  have hP0_pos : (0 : ℝ) < (P₀ : ℝ) := by
    dsimp only [P₀]; rw [Nat.cast_prod]
    exact Finset.prod_pos fun s hs ↦ Nat.cast_pos.mpr (Nat.sub_pos_of_lt (hβ_gt s hs))
  have hdiv_prod : (P₁ : ℝ) / (P₀ : ℝ) = ∏ s ∈ Finset.Ico 1 r,
      ((firstRowLen τ : ℝ) - (D.rowLen s : ℝ) + (s : ℝ) + 1) /
        ((firstRowLen τ : ℝ) - (D.rowLen s : ℝ) + (s : ℝ)) := by
    dsimp only [P₁, P₀]; rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, hsub_eq s hs]
  rw [addBoxRatio_def, ← hdiv_prod, one_div, inv_mul_eq_div, ← hβ0_eq]
  have hden1 : ((m + 1 : ℕ) : ℝ) * (standardCount D : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
      (Nat.cast_ne_zero.mpr (standardCount_pos D).ne')
  have hden2 : (P₀ : ℝ) * ((β 0 : ℝ) + 1) ≠ 0 :=
    mul_ne_zero hP0_pos.ne' (by linarith [show (0 : ℝ) ≤ β 0 from Nat.cast_nonneg _])
  rw [div_div, div_eq_div_iff hden1 hden2]
  push_cast
  linear_combination hnatR

private theorem addBoxRatio_le_aux :
    ∀ (r m : ℕ), 0 < m → ∀ (τ : m.Partition), rowCount τ = r →
      addBoxRatio τ ≤ (m : ℝ) / ((firstRowLen τ : ℝ) * ((firstRowLen τ : ℝ) + 1)) := by
  intro r
  induction r with
  | zero => intro m hm τ hrc; exact absurd hrc (rowCount_pos hm τ).ne'
  | succ r ih =>
    cases r with
    | zero =>
      intro m hm τ hrc
      have hfl : firstRowLen τ = m := by
        have hcard := YoungDiagram.card_eq_sum_range_rowLen (YoungDiagram.ofPartition τ)
          (N := 1) (by rw [← rowCount_def, hrc])
        rw [YoungDiagram.card_ofPartition, Finset.sum_range_one, ← firstRowLen_def] at hcard
        exact hcard.symm
      rw [addBoxRatio_eq_prod hm τ, hrc, Finset.Ico_self, Finset.prod_empty, mul_one, hfl]
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      rw [show ((0 + 1 : ℕ) : ℝ) = 1 by norm_num]
      field_simp
      nlinarith
    | succ r' =>
      intro m hm τ hrc
      let L := τ.parts.sort (· ≥ ·)
      have hlen : L.length = r' + 2 := by
        rw [Multiset.length_sort, ← rowCount_eq_card_parts, hrc]
      have hne : L ≠ [] := fun h0 ↦ by rw [h0, List.length_nil] at hlen; omega
      let lastPart : ℕ := (YoungDiagram.ofPartition τ).rowLen (r' + 1)
      have hlast_eq : L.getLast hne = lastPart := by
        have hlt : r' + 1 < L.length := by omega
        rw [List.getLast_eq_getElem]
        change L[L.length - 1] = (YoungDiagram.ofPartition τ).rowLen (r' + 1)
        rw [YoungDiagram.rowLen_ofPartition, List.getD_eq_getElem _ _ hlt]
        congr 1; omega
      have hlast_mem : lastPart ∈ τ.parts := by
        rw [← Multiset.mem_sort (· ≥ ·), ← hlast_eq]; exact List.getLast_mem hne
      have hlast_pos : 0 < lastPart := τ.parts_pos hlast_mem
      have hlast_le_fl : lastPart ≤ firstRowLen τ := by
        rw [firstRowLen_def]
        exact (YoungDiagram.ofPartition τ).rowLen_anti 0 (r' + 1) (Nat.zero_le _)
      let mHat : ℕ := m - lastPart
      have hlast_le_m : lastPart ≤ m := by
        have h := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) lastPart hlast_mem
        rwa [τ.parts_sum] at h
      have hmHat_add : mHat + lastPart = m := Nat.sub_add_cancel hlast_le_m
      let τHat : mHat.Partition :=
        { parts := τ.parts.erase lastPart
          parts_pos {k} hk := τ.parts_pos (Multiset.mem_of_mem_erase hk)
          parts_sum := by
            have hsum := congrArg Multiset.sum (Multiset.cons_erase hlast_mem)
            rw [Multiset.sum_cons, τ.parts_sum] at hsum; omega }
      have hdrop_coe : (L.dropLast : Multiset ℕ) = τHat.parts := by
        have hcons : L.dropLast ++ [lastPart] = L := hlast_eq ▸ List.dropLast_append_getLast hne
        have hperm : lastPart ::ₘ (L.dropLast : Multiset ℕ) = τ.parts := by
          rw [← Multiset.sort_eq τ.parts (· ≥ ·)]
          exact Multiset.coe_eq_coe.mpr
            ((List.perm_append_singleton lastPart L.dropLast).symm.trans (by rw [hcons]))
        have he := congrArg (fun m : Multiset ℕ ↦ m.erase lastPart) hperm
        simpa [Multiset.erase_cons_head, τHat] using he
      have hsort_hat : τHat.parts.sort (· ≥ ·) = L.dropLast := by
        have hpair : L.dropLast.Pairwise (· ≥ ·) :=
          List.Pairwise.sublist (List.dropLast_sublist L) (Multiset.pairwise_sort τ.parts (· ≥ ·))
        have hanti : Std.Antisymm (fun x y : ℕ ↦ x ≥ y) := ⟨fun _ _ h1 h2 ↦ le_antisymm h2 h1⟩
        refine @List.Perm.eq_of_pairwise' _ (· ≥ ·) hanti _ _
          (Multiset.pairwise_sort τHat.parts (· ≥ ·)) hpair ?_
        exact Multiset.coe_eq_coe.mp (by rw [Multiset.sort_eq, hdrop_coe])
      have hrc_hat : rowCount τHat = r' + 1 := by
        rw [rowCount_eq_card_parts, ← Multiset.length_sort (· ≥ ·), hsort_hat, List.length_dropLast,
          hlen]; omega
      have hrow_hat : ∀ s < r' + 1,
          (YoungDiagram.ofPartition τHat).rowLen s = (YoungDiagram.ofPartition τ).rowLen s := by
        intro s hs
        rw [YoungDiagram.rowLen_ofPartition, YoungDiagram.rowLen_ofPartition, hsort_hat]
        have hs1 : s < L.dropLast.length := by rw [List.length_dropLast, hlen]; omega
        have hs2 : s < L.length := by rw [hlen]; omega
        rw [List.getD_eq_getElem _ _ hs1, List.getD_eq_getElem _ _ hs2, List.getElem_dropLast]
      have hfl_hat : firstRowLen τHat = firstRowLen τ := by
        rw [firstRowLen_def, firstRowLen_def]; exact hrow_hat 0 (Nat.succ_pos r')
      have hmHat_pos : 0 < mHat := by
        have hfl_le := firstRowLen_le τHat
        have hfl_pos := firstRowLen_pos hm τ
        omega
      have hmHat_le : mHat ≤ (r' + 1) * firstRowLen τ := by
        have hcard := YoungDiagram.card_eq_sum_range_rowLen (YoungDiagram.ofPartition τHat)
          (N := r' + 1) (by rw [← rowCount_def, hrc_hat])
        rw [YoungDiagram.card_ofPartition] at hcard
        calc mHat = ∑ s ∈ Finset.range (r' + 1), (YoungDiagram.ofPartition τHat).rowLen s := hcard
          _ = ∑ s ∈ Finset.range (r' + 1), (YoungDiagram.ofPartition τ).rowLen s :=
              Finset.sum_congr rfl fun s hs ↦ hrow_hat s (Finset.mem_range.mp hs)
          _ ≤ ∑ _s ∈ Finset.range (r' + 1), firstRowLen τ :=
              Finset.sum_le_sum fun s _ ↦ by
                rw [firstRowLen_def]
                exact (YoungDiagram.ofPartition τ).rowLen_anti 0 s (Nat.zero_le _)
          _ = (r' + 1) * firstRowLen τ := by simp
      have hIH := ih mHat hmHat_pos τHat hrc_hat
      rw [hfl_hat] at hIH
      have hprod_τ := addBoxRatio_eq_prod hm τ
      have hprod_hat := addBoxRatio_eq_prod hmHat_pos τHat
      rw [hrc] at hprod_τ
      rw [hrc_hat, hfl_hat] at hprod_hat
      have hprod_eq :
          ∏ s ∈ Finset.Ico 1 (r' + 2),
            ((firstRowLen τ : ℝ) - ((YoungDiagram.ofPartition τ).rowLen s : ℝ) + (s : ℝ) + 1) /
              ((firstRowLen τ : ℝ) - ((YoungDiagram.ofPartition τ).rowLen s : ℝ) + (s : ℝ)) =
          (∏ s ∈ Finset.Ico 1 (r' + 1),
            ((firstRowLen τ : ℝ) - ((YoungDiagram.ofPartition τHat).rowLen s : ℝ) +
              (s : ℝ) + 1) /
              ((firstRowLen τ : ℝ) - ((YoungDiagram.ofPartition τHat).rowLen s : ℝ) +
                (s : ℝ))) *
            (((firstRowLen τ : ℝ) - (lastPart : ℝ) + ((r' + 1 : ℕ) : ℝ) + 1) /
              ((firstRowLen τ : ℝ) - (lastPart : ℝ) + ((r' + 1 : ℕ) : ℝ))) := by
        rw [show r' + 2 = (r' + 1) + 1 by omega, Finset.prod_Ico_succ_top (by omega : 1 ≤ r' + 1)]
        congr 1
        exact Finset.prod_congr rfl fun s hs ↦ by rw [hrow_hat s (Finset.mem_Ico.mp hs).2]
      rw [hprod_eq] at hprod_τ
      let A : ℝ := (firstRowLen τ : ℝ) + (r' : ℝ) + 1
      let B : ℝ := (firstRowLen τ : ℝ) - (lastPart : ℝ) + (r' : ℝ) + 1
      have hA_eq : (firstRowLen τ : ℝ) + ((r' + 1 : ℕ) : ℝ) = A := by push_cast; ring
      have hA1_eq : (firstRowLen τ : ℝ) + ((r' + 1 + 1 : ℕ) : ℝ) = A + 1 := by push_cast; ring
      have hB_eq : (firstRowLen τ : ℝ) - (lastPart : ℝ) + ((r' + 1 : ℕ) : ℝ) = B := by
        push_cast; ring
      have hfl_pos : (0 : ℝ) < (firstRowLen τ : ℝ) := Nat.cast_pos.mpr (firstRowLen_pos hm τ)
      have hmHat_posR : (0 : ℝ) < (mHat : ℝ) := Nat.cast_pos.mpr hmHat_pos
      have hlast_posR : (0 : ℝ) < (lastPart : ℝ) := Nat.cast_pos.mpr hlast_pos
      have hlast_leR : (lastPart : ℝ) ≤ (firstRowLen τ : ℝ) := Nat.cast_le.mpr hlast_le_fl
      have hmHat_leR : (mHat : ℝ) ≤ ((r' : ℝ) + 1) * (firstRowLen τ : ℝ) := by
        exact_mod_cast hmHat_le
      have hA_pos : 0 < A := by dsimp only [A]; positivity
      have hB_ge : (r' : ℝ) + 1 ≤ B := by dsimp only [B]; linarith
      have hB_pos : 0 < B := by positivity
      have hratio_eq : addBoxRatio τ = addBoxRatio τHat * ((A / (A + 1)) * ((B + 1) / B)) := by
        rw [hprod_τ, hprod_hat, hA_eq, hA1_eq, hB_eq]
        field_simp [hA_pos.ne', (by positivity : A + 1 ≠ 0), hB_pos.ne']
      have hAB_ge : (mHat : ℝ) ≤ (A + 1) * B := by
        have hA1_ge : (firstRowLen τ : ℝ) ≤ A + 1 := by dsimp only [A]; linarith
        calc (mHat : ℝ) ≤ ((r' : ℝ) + 1) * (firstRowLen τ : ℝ) := hmHat_leR
          _ = (firstRowLen τ : ℝ) * ((r' : ℝ) + 1) := by ring
          _ ≤ (A + 1) * B := mul_le_mul hA1_ge hB_ge (by positivity) (by positivity)
      have hstep : (A / (A + 1)) * ((B + 1) / B) ≤ (m : ℝ) / (mHat : ℝ) := by
        have hm_eq : (m : ℝ) = (mHat : ℝ) + (lastPart : ℝ) := by exact_mod_cast hmHat_add.symm
        rw [hm_eq, div_mul_div_comm, div_le_div_iff₀ (mul_pos (by positivity) hB_pos) hmHat_posR]
        have hAB_sub : A - B = (lastPart : ℝ) := by dsimp only [A, B]; ring
        nlinarith [mul_nonneg hlast_posR.le (sub_nonneg.mpr hAB_ge)]
      have hfac_nn : 0 ≤ (A / (A + 1)) * ((B + 1) / B) := by positivity
      calc addBoxRatio τ
          = addBoxRatio τHat * ((A / (A + 1)) * ((B + 1) / B)) := hratio_eq
        _ ≤ ((mHat : ℝ) / ((firstRowLen τ : ℝ) * ((firstRowLen τ : ℝ) + 1))) *
              ((m : ℝ) / (mHat : ℝ)) :=
            mul_le_mul hIH hstep hfac_nn (by positivity)
        _ = (m : ℝ) / ((firstRowLen τ : ℝ) * ((firstRowLen τ : ℝ) + 1)) := by
            field_simp [hmHat_posR.ne', hfl_pos.ne']

/-- **Box-addition dimension ratio bound** (`lem:fTtau_bound_adding_one_box`):
for `m > 0` and `τ ⊢ m`, `f^{τ^+} / ((m + 1) f^τ) ≤ m / (τ_1 (τ_1 + 1))`. -/
theorem addBoxRatio_le {m : ℕ} (hm : 0 < m) (τ : m.Partition) :
    addBoxRatio τ ≤ (m : ℝ) / ((firstRowLen τ : ℝ) * ((firstRowLen τ : ℝ) + 1)) :=
  addBoxRatio_le_aux (rowCount τ) m hm τ rfl

end AddOneBox

end Papers.arxiv_2609_21645
