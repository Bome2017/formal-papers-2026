module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Budden, Adam Gregory, "Weakened
   Gallai-Ramsey Numbers for Books", arXiv:2608.12673, https://arxiv.org/abs/2608.12673.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.BookRamsey
public import PaperLib.Combinatorics.Ramsey.WeakenedGallaiRamsey
public import Papers.arxiv_2608_12673.ZmmwyLower

import Papers.arxiv_2608_12673.ZmmwyGoodman
import Mathlib.Tactic.Ring

/-!
# Base and Structural Induction Cases for the ZMMWY Upper Bound

This module provides the inductive base cases and structural subcases for the Gallai–Ramsey upper
bound `upper_inv_gallai` in Theorem `\cite{ZMMWY}` (Section 1 of `arXiv:2608.12673`).

## Main declarations

Inside `namespace Papers.arxiv_2608_12673`:
- `upper_inv_m_two`: the `2`-color base case (`m = 2`) of the ZMMWY upper invariant.
- `upper_inv_base_in_U`: the case `k ≥ 4` when a cross-block color already lies in `U`.
- `upper_inv_k_two`: the `2`-block Gallai partition reduction (`k = 2`).
- `upper_inv_big_six`: the `k ≥ 6` case when some partition block has size at least `n`.

## Source correspondence & errata

Supports Theorem `\cite{ZMMWY}` (Section 1, lines 138–141) of `arXiv:2608.12673`
(`Weakened_Gallai-Ramsey_Numbers_for_Books_-_arXiv.tex`). Errata: none.
-/

public section

namespace Papers.arxiv_2608_12673

open SimpleGraph

/-- Two-color base case (`m = 2`) of the ZMMWY upper-bound induction invariant. -/
theorem upper_inv_m_two {V : Type*} {t n : ℕ}
    (hn2 : 2 ≤ n) (hn5 : n ≤ 5) (C : TopEdgeLabeling V (Fin t))
    (hfree : ∀ c : Fin t, (bookGraph n).Free (C.labelGraph c))
    (S U : Finset (Fin t)) (R : Finset V) (T : Fin t → Finset V)
    (hm : S.card + U.card = 2) (hdisj : Disjoint S U)
    (hT : ∀ c ∈ U, (T c).Nonempty ∧ (T c).card ≤ n - 1 ∧ Disjoint (T c) R)
    (hcolR : ∀ u ∈ R, ∀ v ∈ R, ∀ huv : u ≠ v, C.get u v huv ∈ S ∪ U)
    (hTR : ∀ c ∈ U, ∀ x ∈ T c, ∀ v ∈ R, ∃ h : x ≠ v, C.get x v h = c) :
    R.card + ∑ c ∈ U, (T c).card ≤
      zmmwyCap (edgeRamseyNumber₂ (bookGraph n) (bookGraph n)) 2 := by
  classical
  let Rn := edgeRamseyNumber₂ (bookGraph n) (bookGraph n)
  rw [zmmwyCap_two]
  have hR_lb : 4 * n + 1 ≤ Rn := four_mul_add_one_le_edgeRamseyNumber₂_bookGraph hn2 hn5
  by_cases hU0 : U.card = 0
  · have hUe : U = ∅ := Finset.card_eq_zero.mp hU0
    subst hUe
    simp only [Finset.sum_empty, add_zero, Finset.card_empty] at hm ⊢
    obtain ⟨c₀, c₁, hne, hS⟩ := Finset.card_eq_two.mp hm
    by_contra! hlt
    have hlt' : Rn ≤ R.card := by dsimp [Rn] at *; omega
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (by simpa [Fintype.card_coe] using hlt' : Fintype.card (Fin Rn) ≤ Fintype.card ↥R)
    let emb : Fin Rn ↪ V := e.trans ⟨Subtype.val, Subtype.val_injective⟩
    let C₂ : TopEdgeLabeling (Fin Rn) (Fin 2) := (C.pullback emb).compRight
      (fun c ↦ if c = c₀ then 0 else 1)
    rcases isEdgeRamsey₂_iff.mp (isEdgeRamsey₂_top_edgeRamseyNumber₂ (bookGraph n) (bookGraph n))
        C₂ with h0 | h1
    · refine hfree c₀ (h0.trans ⟨⟨⟨emb, fun {u v} huv ↦ ?_⟩, emb.injective⟩⟩)
      obtain ⟨hne', hcol⟩ := (TopEdgeLabeling.labelGraph_adj u v).mp huv
      change (if C.get (emb u) (emb v) (emb.injective.ne hne') = c₀ then (0 : Fin 2) else 1) =
        0 at hcol
      split_ifs at hcol with hc
      · exact (TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨emb.injective.ne hne', hc⟩
      · exact absurd hcol (by decide)
    · refine hfree c₁ (h1.trans ⟨⟨⟨emb, fun {u v} huv ↦ ?_⟩, emb.injective⟩⟩)
      obtain ⟨hne', hcol⟩ := (TopEdgeLabeling.labelGraph_adj u v).mp huv
      change (if C.get (emb u) (emb v) (emb.injective.ne hne') = c₀ then (0 : Fin 2) else 1) =
        1 at hcol
      have hne0 : C.get (emb u) (emb v) (emb.injective.ne hne') ≠ c₀ := fun h ↦ by
        simp [h] at hcol
      have hmem := hcolR (emb u) (e u).2 (emb v) (e v).2 (emb.injective.ne hne')
      rw [hS] at hmem
      simp only [Finset.union_empty, Finset.mem_insert, Finset.mem_singleton] at hmem
      have hc1 : C.get (emb u) (emb v) (emb.injective.ne hne') = c₁ :=
        hmem.resolve_left hne0
      exact (TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨emb.injective.ne hne', hc1⟩
  · have hUpos : (U : Finset (Fin t)).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hU0)
    obtain ⟨c₁, hc₁⟩ := hUpos
    have hSU : (S ∪ U).card = 2 := by
      rw [Finset.card_union_of_disjoint hdisj, hm]
    have hc₁_SU : c₁ ∈ S ∪ U := Finset.mem_union_right S hc₁
    have her_card : ((S ∪ U).erase c₁).card = 1 := by
      rw [Finset.card_erase_of_mem hc₁_SU, hSU]
    obtain ⟨c₂, hc₂_eq⟩ := Finset.card_eq_one.mp her_card
    have hc₂_SU : c₂ ∈ S ∪ U := Finset.mem_of_mem_erase (hc₂_eq ▸ Finset.mem_singleton_self c₂)
    have hne12 : c₂ ≠ c₁ := (Finset.mem_erase.mp (hc₂_eq ▸ Finset.mem_singleton_self c₂)).1
    let emb : ↥R ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let CR := C.pullback emb
    let a := (T c₁).card
    have ha_le : a ≤ n - 1 := (hT c₁ hc₁).2.1
    have hfree_a : (bookGraph (n - a)).Free (CR.labelGraph c₁) :=
      copy_bookGraph_extend hfree (hT c₁ hc₁).2.2 (by omega) (hTR c₁ hc₁)
    let b := if c₂ ∈ U then (T c₂).card else 0
    have hb_le : b ≤ n - 1 := by
      dsimp [b]
      split_ifs with hc₂
      · exact (hT c₂ hc₂).2.1
      · exact Nat.zero_le _
    have hfree_b : (bookGraph (n - b)).Free (CR.labelGraph c₂) := by
      by_cases hc₂ : c₂ ∈ U
      · have hb_eq : b = (T c₂).card := by dsimp [b]; split_ifs; rfl
        have hT2 : (T c₂).card ≤ n := by have := (hT c₂ hc₂).2.1; omega
        rw [hb_eq]
        exact copy_bookGraph_extend hfree (hT c₂ hc₂).2.2 hT2 (hTR c₂ hc₂)
      · have hb_eq : b = 0 := by dsimp [b]; split_ifs; rfl
        rw [hb_eq, Nat.sub_zero]
        let g : Copy (CR.labelGraph c₂) (C.labelGraph c₂) :=
          ⟨⟨emb, fun {u v} h ↦ by
            obtain ⟨hne, hc'⟩ := (TopEdgeLabeling.labelGraph_adj u v).mp h
            exact (TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨emb.injective.ne hne, hc'⟩⟩,
            emb.injective⟩
        exact fun h ↦ hfree c₂ (h.trans g.isContained)
    have hsum_U : ∑ c ∈ U, (T c).card = a + b := by
      by_cases hc₂ : c₂ ∈ U
      · have hU_eq : U = {c₁, c₂} := by
          refine Finset.Subset.antisymm (fun c hc ↦ ?_) (fun c hc ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with rfl | rfl <;> assumption)
          by_cases hcc1 : c = c₁
          · simp [hcc1]
          · have hc_mem : c ∈ (S ∪ U).erase c₁ :=
              Finset.mem_erase.mpr ⟨hcc1, Finset.mem_union_right S hc⟩
            rw [hc₂_eq, Finset.mem_singleton] at hc_mem; simp [hc_mem]
        rw [hU_eq, Finset.sum_pair hne12.symm]
        simp [a, b, hc₂]
      · have hU_eq : U = {c₁} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hc₁, fun c hc ↦ by
          by_contra hcc1
          have hc_mem : c ∈ (S ∪ U).erase c₁ :=
            Finset.mem_erase.mpr ⟨hcc1, Finset.mem_union_right S hc⟩
          rw [hc₂_eq, Finset.mem_singleton] at hc_mem
          exact hc₂ (hc_mem ▸ hc)⟩
        rw [hU_eq, Finset.sum_singleton]
        simp [a, b, hc₂]
    have ha_pos : 1 ≤ a := Finset.card_pos.mpr (hT c₁ hc₁).1
    have hR_lt : R.card < edgeRamseyNumber₂ (bookGraph (n - a)) (bookGraph (n - b)) := by
      by_contra! hge
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
        (by simpa [Fintype.card_coe] using hge :
          Fintype.card (Fin (edgeRamseyNumber₂ (bookGraph (n - a)) (bookGraph (n - b)))) ≤
            Fintype.card ↥R)
      let C₂ : TopEdgeLabeling (Fin (edgeRamseyNumber₂ (bookGraph (n - a)) (bookGraph (n - b))))
          (Fin 2) := (CR.pullback e).compRight (fun c ↦ if c = c₁ then 0 else 1)
      rcases isEdgeRamsey₂_iff.mp (isEdgeRamsey₂_top_edgeRamseyNumber₂
          (bookGraph (n - a)) (bookGraph (n - b))) C₂ with h0 | h1
      · refine hfree_a (h0.trans ⟨⟨⟨e, fun {u v} huv ↦ ?_⟩, e.injective⟩⟩)
        obtain ⟨hne', hcol⟩ := (TopEdgeLabeling.labelGraph_adj u v).mp huv
        change (if CR.get (e u) (e v) (e.injective.ne hne') = c₁ then (0 : Fin 2) else 1) =
          0 at hcol
        split_ifs at hcol with hc
        · exact (TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨e.injective.ne hne', hc⟩
        · exact absurd hcol (by decide)
      · refine hfree_b (h1.trans ⟨⟨⟨e, fun {u v} huv ↦ ?_⟩, e.injective⟩⟩)
        obtain ⟨hne', hcol⟩ := (TopEdgeLabeling.labelGraph_adj u v).mp huv
        change (if CR.get (e u) (e v) (e.injective.ne hne') = c₁ then (0 : Fin 2) else 1) =
          1 at hcol
        have hne1 : CR.get (e u) (e v) (e.injective.ne hne') ≠ c₁ := fun h ↦ by
          simp [h] at hcol
        have hmem := hcolR (e u).1 (e u).2 (e v).1 (e v).2
          (Subtype.val_injective.ne (e.injective.ne hne'))
        have hmem' : CR.get (e u) (e v) (e.injective.ne hne') ∈ (S ∪ U).erase c₁ :=
          Finset.mem_erase.mpr ⟨hne1, hmem⟩
        rw [hc₂_eq, Finset.mem_singleton] at hmem'
        exact (TopEdgeLabeling.labelGraph_adj _ _).mpr ⟨e.injective.ne hne', hmem'⟩
    have hrs := edgeRamseyNumber₂_bookGraph_sub_add_le_four_mul_add_one hn2
      (by omega : a < n) (by omega : b < n) (by omega : 1 ≤ a + b)
    omega

/-- Case `k ≥ 4` of `upper_inv_gallai` when one of the two cross-block colors lies in `U`. -/
theorem upper_inv_base_in_U {V : Type*} {t n k : ℕ}
    (hn2 : 2 ≤ n) (hR_lb : 4 * n + 1 ≤ edgeRamseyNumber₂ (bookGraph n) (bookGraph n))
    (C : TopEdgeLabeling V (Fin t)) (hfree : ∀ c : Fin t, (bookGraph n).Free (C.labelGraph c))
    (S U : Finset (Fin t)) (R : Finset V) (T : Fin t → Finset V)
    (hm3 : 3 ≤ S.card + U.card) (hs1 : 1 ≤ S.card)
    (hT : ∀ c ∈ U, (T c).Nonempty ∧ (T c).card ≤ n - 1 ∧ Disjoint (T c) R)
    (hTR : ∀ c ∈ U, ∀ x ∈ T c, ∀ v ∈ R, ∃ h : x ≠ v, C.get x v h = c)
    (hk : 4 ≤ k) (X : Fin k → Finset V)
    (hX_sub : ∀ i, X i ⊆ R) (hX_ne : ∀ i, (X i).Nonempty)
    (hX_disj : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (hX_sum : ∑ i : Fin k, (X i).card = R.card)
    (B : TopEdgeLabeling (Fin k) (Fin 2)) (c₀ c₁ : Fin t)
    (hB_both : ∀ i : Fin k, (∃ j : Fin k, ∃ hij : i ≠ j, B.get i j hij = 0) ∧
      (∃ l : Fin k, ∃ hil : i ≠ l, B.get i l hil = 1))
    (hcross : ∀ {i j : Fin k} (hij : i ≠ j), ∀ u ∈ X i, ∀ v ∈ X j,
      ∃ h : u ≠ v, C.get u v h = if B.get i j hij = 0 then c₀ else c₁)
    (hcU : c₀ ∈ U ∨ c₁ ∈ U) :
    R.card + ∑ c ∈ U, (T c).card ≤
      zmmwyCap (edgeRamseyNumber₂ (bookGraph n) (bookGraph n)) (S.card + U.card) := by
  classical
  have eq2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  have hX_bnd : ∀ (a : Fin 2) (col : Fin t), col ∈ U →
      (∀ {i j : Fin k} (hij : i ≠ j), B.get i j hij = a →
        ∀ u ∈ X i, ∀ v ∈ X j, ∃ h : u ≠ v, C.get u v h = col) →
      ∀ (i : Fin k), (X i).card ≤ n - 1 ∧
        ((Finset.univ.filter (fun j : Fin k ↦ ∃ hij : i ≠ j, B.get i j hij = a)).biUnion X).card ≤
          n - 1 := by
    intro a col hcolU hcol_eq i
    obtain ⟨x, hx⟩ := (hT col hcolU).1
    have hV_le : ((Finset.univ.filter (fun j : Fin k ↦
        ∃ hij : i ≠ j, B.get i j hij = a)).biUnion X).card ≤ n - 1 := by
      obtain ⟨u, hu⟩ := hX_ne i
      obtain ⟨hxu, hcxu⟩ := hTR col hcolU x hx u (hX_sub i hu)
      refine commonNeighbors_card_le_of_free hfree hxu hcxu fun w hw ↦ ?_
      obtain ⟨j, hj, hwX⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨hij, hB⟩ := (Finset.mem_filter.mp hj).2
      obtain ⟨hxw, hcxw⟩ := hTR col hcolU x hx w (hX_sub j hwX)
      obtain ⟨huw, hcuw⟩ := hcol_eq hij hB u hu w hwX
      exact ⟨hxw, huw, hcxw, hcuw⟩
    have hXi_le : (X i).card ≤ n - 1 := by
      fin_cases a
      · obtain ⟨j, hij, hB⟩ := (hB_both i).1
        obtain ⟨v, hv⟩ := hX_ne j
        obtain ⟨hxv, hcxv⟩ := hTR col hcolU x hx v (hX_sub j hv)
        refine commonNeighbors_card_le_of_free hfree hxv hcxv fun w hw ↦ ?_
        obtain ⟨hxw, hcxw⟩ := hTR col hcolU x hx w (hX_sub i hw)
        obtain ⟨hvw, hcvw⟩ := hcol_eq hij.symm (by rw [EdgeLabeling.get_comm]; exact hB) v hv w hw
        exact ⟨hxw, hvw, hcxw, hcvw⟩
      · obtain ⟨j, hij, hB⟩ := (hB_both i).2
        obtain ⟨v, hv⟩ := hX_ne j
        obtain ⟨hxv, hcxv⟩ := hTR col hcolU x hx v (hX_sub j hv)
        refine commonNeighbors_card_le_of_free hfree hxv hcxv fun w hw ↦ ?_
        obtain ⟨hxw, hcxw⟩ := hTR col hcolU x hx w (hX_sub i hw)
        obtain ⟨hvw, hcvw⟩ := hcol_eq hij.symm (by rw [EdgeLabeling.get_comm]; exact hB) v hv w hw
        exact ⟨hxw, hvw, hcxw, hcvw⟩
    exact ⟨hXi_le, hV_le⟩
  have hR_le : R.card ≤ 5 * (n - 1) := by
    let i₀ : Fin k := ⟨0, by omega⟩
    have build_pair : ∀ (a : Fin 2) (col : Fin t), col ∈ U →
        (∀ {i j : Fin k} (hij : i ≠ j), B.get i j hij = a →
          ∀ u ∈ X i, ∀ v ∈ X j, ∃ h : u ≠ v, C.get u v h = col) →
        R.card ≤ 5 * (n - 1) := by
      intro a col hcolU hcol_eq
      let a' : Fin 2 := ⟨1 - a.1, by omega⟩
      have hex : ∃ j₀ : Fin k, ∃ h0 : i₀ ≠ j₀, B.get i₀ j₀ h0 = a' := by
        fin_cases a
        · simpa [a'] using (hB_both i₀).2
        · simpa [a'] using (hB_both i₀).1
      obtain ⟨j₀, hij0, hB0⟩ := hex
      let S₀ := Finset.univ.filter (fun j : Fin k ↦ ∃ hij : i₀ ≠ j, B.get i₀ j hij = a)
      let Sj := Finset.univ.filter (fun j : Fin k ↦ ∃ hij : j₀ ≠ j, B.get j₀ j hij = a)
      let S₁ := Finset.univ.filter (fun j : Fin k ↦
        j ≠ i₀ ∧ j ≠ j₀ ∧ (∃ h1 : i₀ ≠ j, B.get i₀ j h1 = a') ∧
        (∃ h2 : j₀ ≠ j, B.get j₀ j h2 = a'))
      have hS₁_le : (S₁.biUnion X).card ≤ n - 1 := by
        obtain ⟨u, hu⟩ := hX_ne i₀
        obtain ⟨v, hv⟩ := hX_ne j₀
        obtain ⟨huv, hcuv⟩ := hcross hij0 u hu v hv
        have hcuv' : C.get u v huv = if a' = 0 then c₀ else c₁ := by rwa [hB0] at hcuv
        refine commonNeighbors_card_le_of_free hfree huv hcuv' fun w hw ↦ ?_
        obtain ⟨j, hj, hwX⟩ := Finset.mem_biUnion.mp hw
        obtain ⟨hji, hjj, ⟨h1, hb1⟩, ⟨h2, hb2⟩⟩ := (Finset.mem_filter.mp hj).2
        obtain ⟨huw, hcuw⟩ := hcross h1 u hu w hwX
        obtain ⟨hvw, hcvw⟩ := hcross h2 v hv w hwX
        rw [hb1] at hcuw; rw [hb2] at hcvw
        exact ⟨huw, hvw, hcuw, hcvw⟩
      have hbi_eq : ∀ T' : Finset (Fin k), (T'.biUnion X).card = ∑ j ∈ T', (X j).card :=
        fun T' ↦ Finset.card_biUnion fun x _ y _ hxy ↦ hX_disj x y hxy
      have hb0 := (hX_bnd a col hcolU hcol_eq i₀)
      have hb1 := (hX_bnd a col hcolU hcol_eq j₀)
      rw [hbi_eq] at hb0 hb1 hS₁_le
      have hcov : Finset.univ ⊆ {i₀} ∪ {j₀} ∪ S₀ ∪ Sj ∪ S₁ := by
        intro j _
        by_cases hi : j = i₀
        · simp [hi]
        by_cases hj : j = j₀
        · simp [hj]
        have hBi : B.get i₀ j (Ne.symm hi) = a ∨ B.get i₀ j (Ne.symm hi) = a' := by
          rcases eq2 a with rfl | rfl <;>
            rcases eq2 (B.get i₀ j (Ne.symm hi)) with hb | hb <;> simp [a', hb]
        have hBj : B.get j₀ j (Ne.symm hj) = a ∨ B.get j₀ j (Ne.symm hj) = a' := by
          rcases eq2 a with rfl | rfl <;>
            rcases eq2 (B.get j₀ j (Ne.symm hj)) with hb | hb <;> simp [a', hb]
        rcases hBi with hia | hia'
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm hi, hia⟩)))
        · rcases hBj with hja | hja'
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm hj, hja⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
              hi, hj, ⟨Ne.symm hi, hia'⟩, ⟨Ne.symm hj, hja'⟩⟩)
      have hsum_union_le : ∀ s₁ s₂ : Finset (Fin k),
          ∑ j ∈ s₁ ∪ s₂, (X j).card ≤ ∑ j ∈ s₁, (X j).card + ∑ j ∈ s₂, (X j).card :=
        fun s₁ s₂ ↦ by
          have := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := fun j ↦ (X j).card)
          omega
      have hsum_cov : R.card ≤ (X i₀).card + (X j₀).card +
          (∑ j ∈ S₀, (X j).card) + (∑ j ∈ Sj, (X j).card) + (∑ j ∈ S₁, (X j).card) := by
        rw [← hX_sum]
        have h1 := hsum_union_le ({i₀} ∪ {j₀} ∪ S₀ ∪ Sj) S₁
        have h2 := hsum_union_le ({i₀} ∪ {j₀} ∪ S₀) Sj
        have h3 := hsum_union_le ({i₀} ∪ {j₀}) S₀
        have h4 : ∑ j ∈ ({i₀} ∪ {j₀} : Finset (Fin k)), (X j).card ≤
            (X i₀).card + (X j₀).card := by
          simpa using hsum_union_le {i₀} {j₀}
        have h5 := Finset.sum_le_sum_of_subset (f := fun j ↦ (X j).card) hcov
        omega
      dsimp only [S₀, Sj] at hsum_cov
      omega
    rcases hcU with h0 | h1
    · exact build_pair 0 c₀ h0 (fun {i j} hij hB u hu v hv ↦ by
        obtain ⟨h, hc⟩ := hcross hij u hu v hv; rw [hB] at hc; exact ⟨h, hc⟩)
    · exact build_pair 1 c₁ h1 (fun {i j} hij hB u hu v hv ↦ by
        obtain ⟨h, hc⟩ := hcross hij u hu v hv; rw [hB] at hc; exact ⟨h, hc⟩)
  have hT_sum : ∑ c ∈ U, (T c).card ≤ U.card * (n - 1) :=
    (Finset.sum_le_sum fun c hc ↦ (hT c hc).2.1).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul])
  have hU_le : U.card + 5 ≤ (S.card + U.card) + 4 := by omega
  have hmul : (U.card + 5) * (n - 1) ≤ (S.card + U.card + 4) * (n - 1) :=
    Nat.mul_le_mul_right (n - 1) hU_le
  have hcap :=
    add_four_mul_pred_le_zmmwyCap (n := n)
      (R := edgeRamseyNumber₂ (bookGraph n) (bookGraph n)) (by omega) (by omega) hm3
  have htot : R.card + ∑ c ∈ U, (T c).card ≤ (U.card + 5) * (n - 1) := by
    have : 5 * (n - 1) + U.card * (n - 1) = (U.card + 5) * (n - 1) := by ring
    omega
  exact htot.trans (hmul.trans hcap)

/-- Two-block Gallai partition reduction (`k = 2`) for `upper_inv_gallai`. -/
theorem upper_inv_k_two {V : Type*} {t n : ℕ}
    (hn2 : 2 ≤ n) (hn5 : n ≤ 5) (C : TopEdgeLabeling V (Fin t))
    (hfree : ∀ c : Fin t, (bookGraph n).Free (C.labelGraph c))
    {m s : ℕ} (S U : Finset (Fin t)) (R : Finset V) (T : Fin t → Finset V)
    (hm : S.card + U.card = m) (hs : S.card = s) (hm3 : 3 ≤ m)
    (hdisj : Disjoint S U)
    (hT : ∀ c ∈ U, (T c).Nonempty ∧ (T c).card ≤ n - 1 ∧ Disjoint (T c) R)
    (hTdisj : ∀ c₁ ∈ U, ∀ c₂ ∈ U, c₁ ≠ c₂ → Disjoint (T c₁) (T c₂))
    (hcolR : ∀ u ∈ R, ∀ v ∈ R, ∀ huv : u ≠ v, C.get u v huv ∈ S ∪ U)
    (hTR : ∀ c ∈ U, ∀ x ∈ T c, ∀ v ∈ R, ∃ h : x ≠ v, C.get x v h = c)
    (ih_m : ∀ m' < m, ∀ s' (S' U' : Finset (Fin t)) (R' : Finset V) (T' : Fin t → Finset V),
      S'.card + U'.card = m' → S'.card = s' → 2 ≤ m' → Disjoint S' U' →
      (∀ c ∈ U', (T' c).Nonempty ∧ (T' c).card ≤ n - 1 ∧ Disjoint (T' c) R') →
      (∀ c₁ ∈ U', ∀ c₂ ∈ U', c₁ ≠ c₂ → Disjoint (T' c₁) (T' c₂)) →
      (∀ u ∈ R', ∀ v ∈ R', ∀ huv : u ≠ v, C.get u v huv ∈ S' ∪ U') →
      (∀ c ∈ U', ∀ x ∈ T' c, ∀ v ∈ R', ∃ h : x ≠ v, C.get x v h = c) →
      R'.card + ∑ c ∈ U', (T' c).card ≤
        zmmwyCap (edgeRamseyNumber₂ (bookGraph n) (bookGraph n)) m')
    (ih_s : ∀ s' < s, ∀ (S' U' : Finset (Fin t)) (R' : Finset V) (T' : Fin t → Finset V),
      S'.card + U'.card = m → S'.card = s' → 2 ≤ m → Disjoint S' U' →
      (∀ c ∈ U', (T' c).Nonempty ∧ (T' c).card ≤ n - 1 ∧ Disjoint (T' c) R') →
      (∀ c₁ ∈ U', ∀ c₂ ∈ U', c₁ ≠ c₂ → Disjoint (T' c₁) (T' c₂)) →
      (∀ u ∈ R', ∀ v ∈ R', ∀ huv : u ≠ v, C.get u v huv ∈ S' ∪ U') →
      (∀ c ∈ U', ∀ x ∈ T' c, ∀ v ∈ R', ∃ h : x ≠ v, C.get x v h = c) →
      R'.card + ∑ c ∈ U', (T' c).card ≤
        zmmwyCap (edgeRamseyNumber₂ (bookGraph n) (bookGraph n)) m)
    {block : ↥R → Fin 2} {c₀ c₁ : Fin t} {B : TopEdgeLabeling (Fin 2) (Fin 2)}
    (hP : (C.pullback (⟨Subtype.val, Subtype.val_injective⟩ : ↥R ↪ V)).IsIndexedGallaiPartition
      block c₀ c₁ B) :
    R.card + ∑ c ∈ U, (T c).card ≤
      zmmwyCap (edgeRamseyNumber₂ (bookGraph n) (bookGraph n)) m := by
  classical
  let Rn := edgeRamseyNumber₂ (bookGraph n) (bookGraph n)
  have hR_lb : 4 * n + 1 ≤ Rn := four_mul_add_one_le_edgeRamseyNumber₂_bookGraph hn2 hn5
  let embR : ↥R ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let CR := C.pullback embR
  let X : Fin 2 → Finset V := fun i ↦ (blockFiber block i).map embR
  have hX_sub : ∀ i, X i ⊆ R := fun i w hw ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hw; exact u.2
  have hX_ne : ∀ i, (X i).Nonempty := fun i ↦
    (hP.blockFiber_nonempty i).map (f := embR)
  have hX_disj : ∀ i j, i ≠ j → Disjoint (X i) (X j) := fun i j hij ↦
    (Finset.disjoint_map embR).mpr (disjoint_blockFiber block hij)
  have hX_sum : ∑ i : Fin 2, (X i).card = R.card := by
    simp_rw [X, Finset.card_map]
    simpa [Fintype.card_coe] using sum_card_blockFiber_eq block
  obtain ⟨c, hc_cross⟩ := gallaiPartition_two_cross_color CR hP
  have hcross_V : ∀ {i j : Fin 2}, i ≠ j → ∀ u ∈ X i, ∀ v ∈ X j,
      ∃ h : u ≠ v, C.get u v h = c := by
    intro i j hij u hu v hv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
    have hb : block u' ≠ block v' := by
      rw [mem_blockFiber.mp hu', mem_blockFiber.mp hv']; exact hij
    have huv' : u' ≠ v' := fun h ↦ hb (congrArg block h)
    exact ⟨embR.injective.ne huv', hc_cross huv' hb⟩
  have hc_mem : c ∈ S ∪ U := by
    obtain ⟨u, hu⟩ := hX_ne 0
    obtain ⟨v, hv⟩ := hX_ne 1
    obtain ⟨huv, hcu⟩ := hcross_V (by decide) u hu v hv
    exact hcu ▸ hcolR u (hX_sub 0 hu) v (hX_sub 1 hv) huv
  by_cases hcU : c ∈ U
  · have hX_bnd : ∀ i : Fin 2, (X i).card ≤ n - 1 := fun i ↦ by
      let j : Fin 2 := 1 - i
      have hij : i ≠ j := by fin_cases i <;> decide
      obtain ⟨x, hx⟩ := (hT c hcU).1
      obtain ⟨v, hv⟩ := hX_ne j
      obtain ⟨hxv, hcxv⟩ := hTR c hcU x hx v (hX_sub j hv)
      refine commonNeighbors_card_le_of_free hfree hxv hcxv fun w hw ↦ ?_
      obtain ⟨hxw, hcxw⟩ := hTR c hcU x hx w (hX_sub i hw)
      obtain ⟨hvw, hcvw⟩ := hcross_V hij.symm v hv w hw
      exact ⟨hxw, hvw, hcxw, hcvw⟩
    have hT_sum : ∑ d ∈ U, (T d).card ≤ U.card * (n - 1) :=
      (Finset.sum_le_sum fun d hd ↦ (hT d hd).2.1).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul])
    have hR_le : R.card ≤ 2 * (n - 1) := by
      rw [← hX_sum, Fin.sum_univ_two]
      have := hX_bnd 0; have := hX_bnd 1; omega
    have hU_le : U.card + 2 ≤ 2 * m := by omega
    have hmul : (U.card + 2) * (n - 1) ≤ (2 * m) * (n - 1) :=
      Nat.mul_le_mul_right (n - 1) hU_le
    have htot : R.card + ∑ d ∈ U, (T d).card ≤ (U.card + 2) * (n - 1) := by
      have : 2 * (n - 1) + U.card * (n - 1) = (U.card + 2) * (n - 1) := by ring
      omega
    exact htot.trans (by omega : (U.card + 2) * (n - 1) ≤ 2 * m * (n - 1) + 1) |>.trans
      (two_mul_mul_pred_add_one_le_zmmwyCap (by omega) (by omega) m hm3)
  · have hcS : c ∈ S := (Finset.mem_union.mp hc_mem).resolve_right hcU
    have hs_pos : 1 ≤ s := hs ▸ Finset.card_pos.mpr ⟨c, hcS⟩
    have k2_side : ∀ i : Fin 2,
        (∃ u ∈ X i, ∃ v ∈ X i, ∃ h : u ≠ v, C.get u v h = c) →
        R.card + ∑ d ∈ U, (T d).card ≤ zmmwyCap Rn m := by
      intro i ⟨u₀, hu₀, v₀, hv₀, huv₀, hcuv₀⟩
      let j : Fin 2 := 1 - i
      have hij : i ≠ j := by fin_cases i <;> decide
      have hXj_le : (X j).card ≤ n - 1 :=
        commonNeighbors_card_le_of_free hfree huv₀ hcuv₀ fun w hw ↦ by
          obtain ⟨h1, hc1⟩ := hcross_V hij u₀ hu₀ w hw
          obtain ⟨h2, hc2⟩ := hcross_V hij v₀ hv₀ w hw
          exact ⟨h1, h2, hc1, hc2⟩
      let T' : Fin t → Finset V := fun d ↦ if d = c then X j else T d
      have hS' : (S.erase c).card = s - 1 := by
        rw [Finset.card_erase_of_mem hcS, hs]
      have hm' : (S.erase c).card + (insert c U).card = m := by
        rw [Finset.card_erase_of_mem hcS, Finset.card_insert_of_notMem hcU]; omega
      have hih := ih_s (s - 1) (by omega) (S.erase c) (insert c U) (X i) T' hm' hS' (by omega)
        (Finset.disjoint_insert_right.mpr
          ⟨Finset.notMem_erase c S, hdisj.mono_left (Finset.erase_subset c S)⟩)
        (fun d hd ↦ by
          rcases Finset.mem_insert.mp hd with hdc | hdU
          · have hTeq : T' d = X j := by simp [T', hdc]
            rw [hTeq]
            exact ⟨hX_ne j, hXj_le, hX_disj j i hij.symm⟩
          · have hne : d ≠ c := fun h ↦ hcU (h ▸ hdU)
            have hTeq : T' d = T d := by simp [T', hne]
            rw [hTeq]
            exact ⟨(hT d hdU).1, (hT d hdU).2.1, (hT d hdU).2.2.mono_right (hX_sub i)⟩)
        (fun d₁ hd₁ d₂ hd₂ hne ↦ by
          have getT : ∀ d, (d = c → T' d = X j) ∧ (d ∈ U → T' d = T d) := fun d ↦
            ⟨fun h ↦ by simp [T', h], fun hdU ↦ by
              have hne' : d ≠ c := fun h ↦ hcU (h ▸ hdU)
              simp [T', hne']⟩
          rcases Finset.mem_insert.mp hd₁ with h1 | hd₁U <;>
            rcases Finset.mem_insert.mp hd₂ with h2 | hd₂U
          · exact absurd (h1.trans h2.symm) hne
          · rw [(getT d₁).1 h1, (getT d₂).2 hd₂U]
            exact ((hT d₂ hd₂U).2.2.mono_right (hX_sub j)).symm
          · rw [(getT d₁).2 hd₁U, (getT d₂).1 h2]
            exact (hT d₁ hd₁U).2.2.mono_right (hX_sub j)
          · rw [(getT d₁).2 hd₁U, (getT d₂).2 hd₂U]
            exact hTdisj d₁ hd₁U d₂ hd₂U hne)
        (fun u hu v hv huv ↦ by
          have hmem := hcolR u (hX_sub i hu) v (hX_sub i hv) huv
          by_cases huc : C.get u v huv = c
          · exact Finset.mem_union_right _ (huc ▸ Finset.mem_insert_self c U)
          · rcases Finset.mem_union.mp hmem with hS' | hU'
            · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨huc, hS'⟩)
            · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hU'))
        (fun d hd x hx v hv ↦ by
          rcases Finset.mem_insert.mp hd with hdc | hdU
          · have hx' : x ∈ X j := by simpa [T', hdc] using hx
            rw [hdc]
            exact hcross_V hij.symm x hx' v hv
          · have hne : d ≠ c := fun h ↦ hcU (h ▸ hdU)
            have hx' : x ∈ T d := by simpa [T', hne] using hx
            exact hTR d hdU x hx' v (hX_sub i hv))
      have hT'_sum : ∑ d ∈ insert c U, (T' d).card =
          (X j).card + ∑ d ∈ U, (T d).card := by
        rw [Finset.sum_insert hcU]
        have heq : ∑ d ∈ U, (T' d).card = ∑ d ∈ U, (T d).card :=
          Finset.sum_congr rfl fun d hd ↦ by
            have hne : d ≠ c := fun h ↦ hcU (h ▸ hd)
            simp [T', hne]
        simp [T', heq]
      have hR_split : R.card = (X i).card + (X j).card := by
        rw [← hX_sum, Fin.sum_univ_two]
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
        · rfl
        · dsimp [j]; rw [add_comm]
      rw [hT'_sum] at hih
      dsimp only [Rn] at *
      omega
    by_cases h0 : ∃ u ∈ X 0, ∃ v ∈ X 0, ∃ h : u ≠ v, C.get u v h = c
    · exact k2_side 0 h0
    by_cases h1 : ∃ u ∈ X 1, ∃ v ∈ X 1, ∃ h : u ≠ v, C.get u v h = c
    · exact k2_side 1 h1
    have hno : ∀ i : Fin 2, ∀ u ∈ X i, ∀ v ∈ X i, ∀ h : u ≠ v,
        C.get u v h ∈ (S.erase c) ∪ U := fun i u hu v hv huv ↦ by
      have hmem := hcolR u (hX_sub i hu) v (hX_sub i hv) huv
      rcases Finset.mem_union.mp hmem with hS' | hU'
      · refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun hEq ↦ ?_, hS'⟩)
        fin_cases i
        · exact h0 ⟨u, hu, v, hv, huv, hEq⟩
        · exact h1 ⟨u, hu, v, hv, huv, hEq⟩
      · exact Finset.mem_union_right _ hU'
    have hih0 := ih_m (m - 1) (by omega) (s - 1) (S.erase c) U (X 0) T
      (by rw [Finset.card_erase_of_mem hcS]; omega)
      (by rw [Finset.card_erase_of_mem hcS, hs]) (by omega)
      (hdisj.mono_left (Finset.erase_subset c S))
      (fun d hd ↦ ⟨(hT d hd).1, (hT d hd).2.1, (hT d hd).2.2.mono_right (hX_sub 0)⟩)
      hTdisj (hno 0) (fun d hd x hx v hv ↦ hTR d hd x hx v (hX_sub 0 hv))
    have hih1 := ih_m (m - 1) (by omega) (s - 1) (S.erase c) U (X 1) T
      (by rw [Finset.card_erase_of_mem hcS]; omega)
      (by rw [Finset.card_erase_of_mem hcS, hs]) (by omega)
      (hdisj.mono_left (Finset.erase_subset c S))
      (fun d hd ↦ ⟨(hT d hd).1, (hT d hd).2.1, (hT d hd).2.2.mono_right (hX_sub 1)⟩)
      hTdisj (hno 1) (fun d hd x hx v hv ↦ hTR d hd x hx v (hX_sub 1 hv))
    have hR_split : R.card = (X 0).card + (X 1).card := by
      rw [← hX_sum, Fin.sum_univ_two]
    have h2cap := two_mul_zmmwyCap_le (R := Rn) (m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega] at h2cap
    dsimp only [Rn] at *
    omega

/-- Case `k ≥ 6` of `upper_inv_gallai` when some partition block `X i₀` has `n ≤ (X i₀).card`. -/
theorem upper_inv_big_six {V : Type*} [DecidableEq V] {t n m k : ℕ}
    (hn2 : 2 ≤ n) (hR_lb : 4 * n + 1 ≤ edgeRamseyNumber₂ (bookGraph n) (bookGraph n))
    (C : TopEdgeLabeling V (Fin t)) (hfree : ∀ c : Fin t, (bookGraph n).Free (C.labelGraph c))
    (U : Finset (Fin t)) (R : Finset V) (T : Fin t → Finset V)
    (hm3 : 3 ≤ m) (hT_sum : ∑ d ∈ U, (T d).card ≤ U.card * (n - 1))
    (hU_m3 : m = 3 → U.card ≤ 1) (hk6 : 6 ≤ k)
    (X : Fin k → Finset V) (hX_ne : ∀ i, (X i).Nonempty)
    (hX_disj : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (B : TopEdgeLabeling (Fin k) (Fin 2)) (c₀ c₁ : Fin t)
    (hcross_V : ∀ {i j : Fin k} (hij : i ≠ j), ∀ u ∈ X i, ∀ v ∈ X j,
      ∃ h : u ≠ v, C.get u v h = if B.get i j hij = 0 then c₀ else c₁)
    (Nadj : Fin 2 → Fin k → Finset (Fin k)) (Vadj : Fin 2 → Fin k → Finset V)
    (hNadj : ∀ a i, Nadj a i = Finset.univ.filter (fun j ↦ ∃ hij : i ≠ j, B.get i j hij = a))
    (hVadj : ∀ a i, Vadj a i = (Nadj a i).biUnion X)
    (hV_sum : ∀ i, (X i).card + (Vadj 0 i).card + (Vadj 1 i).card = R.card)
    (Big : Finset (Fin k)) (hBig_def : ∀ i, i ∈ Big ↔ n ≤ (X i).card)
    (hBig_bnd : ∀ i ∈ Big, (m = 3 → (X i).card ≤ n + 1) ∧
      (4 ≤ m → (X i).card + ∑ d ∈ U, (T d).card ≤
        zmmwyCap (edgeRamseyNumber₂ (bookGraph n) (bookGraph n)) (m - 2)))
    (hAll_m3 : m = 3 → ∀ i : Fin k, (X i).card ≤ n + 1)
    (hAll_m4 : 4 ≤ m → ∀ i : Fin k, (X i).card ≤
      zmmwyCap (edgeRamseyNumber₂ (bookGraph n) (bookGraph n)) (m - 2))
    (hBig_ne : Big.Nonempty) :
    R.card + ∑ d ∈ U, (T d).card ≤
      zmmwyCap (edgeRamseyNumber₂ (bookGraph n) (bookGraph n)) m := by
  let Rn := edgeRamseyNumber₂ (bookGraph n) (bookGraph n)
  have eq2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
  obtain ⟨i₀, hi₀⟩ := hBig_ne
  have hXn0 : n ≤ (X i₀).card := (hBig_def i₀).mp hi₀
  have hN_no_tri : ∀ (a : Fin 2) {j₁ j₂ : Fin k} (hj : j₁ ≠ j₂),
      j₁ ∈ Nadj a i₀ → j₂ ∈ Nadj a i₀ → B.get j₁ j₂ hj = ⟨1 - a.1, by omega⟩ := by
    intro a j₁ j₂ hj hj₁ hj₂
    rw [hNadj] at hj₁ hj₂
    by_contra hne_a'
    have hB_a : B.get j₁ j₂ hj = a := by
      rcases eq2 a with rfl | rfl <;> rcases eq2 (B.get j₁ j₂ hj) with hb | hb
      · exact hb
      · exact absurd hb hne_a'
      · exact absurd hb hne_a'
      · exact hb
    obtain ⟨hj₁_ne, hB1⟩ := (Finset.mem_filter.mp hj₁).2
    obtain ⟨hj₂_ne, hB2⟩ := (Finset.mem_filter.mp hj₂).2
    obtain ⟨u, hu⟩ := hX_ne j₁; obtain ⟨v, hv⟩ := hX_ne j₂
    obtain ⟨huv, hcuv⟩ := hcross_V hj u hu v hv
    rw [hB_a] at hcuv
    have hle : (X i₀).card ≤ n - 1 :=
      commonNeighbors_card_le_of_free hfree huv hcuv fun w hw ↦ by
        obtain ⟨h1, hc1⟩ := hcross_V hj₁_ne.symm u hu w hw
        obtain ⟨h2, hc2⟩ := hcross_V hj₂_ne.symm v hv w hw
        rw [EdgeLabeling.get_comm (C := B) i₀ j₁ hj₁_ne.symm, hB1] at hc1
        rw [EdgeLabeling.get_comm (C := B) i₀ j₂ hj₂_ne.symm, hB2] at hc2
        exact ⟨h1, h2, hc1, hc2⟩
    omega
  have hV_three : ∀ a : Fin 2, 3 ≤ (Nadj a i₀).card →
      (Vadj a i₀).card ≤ 3 * (n - 1) := by
    intro a hN3
    have hXj_le : ∀ j ∈ Nadj a i₀, (X j).card ≤ n - 1 := fun j hj ↦ by
      have h2 : 2 ≤ ((Nadj a i₀).erase j).card := by
        rw [Finset.card_erase_of_mem hj]; omega
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h2
      have hpN := Finset.mem_of_mem_erase hp; have hqN := Finset.mem_of_mem_erase hq
      have hpj := (Finset.mem_erase.mp hp).1; have hqj := (Finset.mem_erase.mp hq).1
      obtain ⟨u, hu⟩ := hX_ne p; obtain ⟨v, hv⟩ := hX_ne q
      obtain ⟨huv, hcuv⟩ := hcross_V hpq u hu v hv
      rw [hN_no_tri a hpq hpN hqN] at hcuv
      refine commonNeighbors_card_le_of_free hfree huv hcuv fun w hw ↦ ?_
      obtain ⟨h1, hc1⟩ := hcross_V hpj u hu w hw
      obtain ⟨h2, hc2⟩ := hcross_V hqj v hv w hw
      rw [hN_no_tri a hpj hpN hj] at hc1; rw [hN_no_tri a hqj hqN hj] at hc2
      exact ⟨h1, h2, hc1, hc2⟩
    obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp (by omega : 0 < (Nadj a i₀).card)
    obtain ⟨j₂, hj₂⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hj₁]; omega : 0 < ((Nadj a i₀).erase j₁).card)
    have hj₂N := Finset.mem_of_mem_erase hj₂
    have h12 := (Finset.mem_erase.mp hj₂).1.symm
    let Srest := ((Nadj a i₀).erase j₁).erase j₂
    have hrest_le : (Srest.biUnion X).card ≤ n - 1 := by
      obtain ⟨u, hu⟩ := hX_ne j₁; obtain ⟨v, hv⟩ := hX_ne j₂
      obtain ⟨huv, hcuv⟩ := hcross_V h12 u hu v hv
      rw [hN_no_tri a h12 hj₁ hj₂N] at hcuv
      refine commonNeighbors_card_le_of_free hfree huv hcuv fun w hw ↦ ?_
      obtain ⟨l, hl, hwX⟩ := Finset.mem_biUnion.mp hw
      have hl2 := (Finset.mem_erase.mp hl).1
      have hl1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      have hlN := Finset.mem_of_mem_erase (Finset.mem_erase.mp hl).2
      obtain ⟨h1, hc1⟩ := hcross_V hl1.symm u hu w hwX
      obtain ⟨h2, hc2⟩ := hcross_V hl2.symm v hv w hwX
      rw [hN_no_tri a hl1.symm hj₁ hlN] at hc1
      rw [hN_no_tri a hl2.symm hj₂N hlN] at hc2
      exact ⟨h1, h2, hc1, hc2⟩
    have hbi_eq : ∀ T' : Finset (Fin k), (T'.biUnion X).card = ∑ j ∈ T', (X j).card :=
      fun T' ↦ Finset.card_biUnion fun x _ y _ hxy ↦ hX_disj x y hxy
    rw [hbi_eq] at hrest_le
    have hN_split : ∑ j ∈ Nadj a i₀, (X j).card =
        (X j₁).card + (X j₂).card + ∑ j ∈ Srest, (X j).card := by
      rw [← Finset.add_sum_erase (Nadj a i₀) (fun j ↦ (X j).card) hj₁,
        ← Finset.add_sum_erase ((Nadj a i₀).erase j₁) (fun j ↦ (X j).card) hj₂, add_assoc]
    have := hXj_le j₁ hj₁; have := hXj_le j₂ hj₂N
    rw [hVadj, hbi_eq, hN_split]; omega
  have hN_sum : (Nadj 0 i₀).card + (Nadj 1 i₀).card = k - 1 := by
    have hdisjN : Disjoint (Nadj 0 i₀) (Nadj 1 i₀) :=
      Finset.disjoint_left.mpr fun j h0 h1 ↦ by
        rw [hNadj] at h0 h1
        obtain ⟨_, hb0⟩ := (Finset.mem_filter.mp h0).2
        obtain ⟨_, hb1⟩ := (Finset.mem_filter.mp h1).2
        rw [hb0] at hb1; exact absurd hb1 (by decide)
    have hunion : Nadj 0 i₀ ∪ Nadj 1 i₀ = Finset.univ.erase i₀ := by
      rw [hNadj, hNadj]
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_erase, and_true]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h.symm
      · intro hne
        have := (B.get i₀ j hne.symm).2
        rcases (by omega : (B.get i₀ j hne.symm).1 = 0 ∨
            (B.get i₀ j hne.symm).1 = 1) with hb | hb
        · exact Or.inl ⟨hne.symm, Fin.ext hb⟩
        · exact Or.inr ⟨hne.symm, Fin.ext hb⟩
    rw [← Finset.card_union_of_disjoint hdisjN, hunion,
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
  have hbranch : ∀ a : Fin 2, 3 ≤ (Nadj a i₀).card →
      (Nadj ⟨1 - a.1, by omega⟩ i₀).card ≤ 2 →
      R.card + ∑ d ∈ U, (T d).card ≤ zmmwyCap Rn m := by
    intro a ha3 ha'2
    let a' : Fin 2 := ⟨1 - a.1, by omega⟩
    have hVa_le := hV_three a ha3
    rcases eq_or_lt_of_le hm3 with rfl | hm4
    · have hVa'_le : (Vadj a' i₀).card ≤ 2 * (n + 1) := by
        rw [hVadj, Finset.card_biUnion fun x _ y _ hxy ↦ hX_disj x y hxy]
        calc ∑ j ∈ Nadj a' i₀, (X j).card ≤ ∑ _j ∈ Nadj a' i₀, (n + 1) :=
              Finset.sum_le_sum fun j _ ↦ hAll_m3 rfl j
          _ = (Nadj a' i₀).card * (n + 1) := by simp
          _ ≤ 2 * (n + 1) := Nat.mul_le_mul_right (n + 1) ha'2
      have hX0_le := hAll_m3 rfl i₀
      have hT_le : ∑ d ∈ U, (T d).card ≤ n - 1 := by
        have := hU_m3 rfl
        calc ∑ d ∈ U, (T d).card ≤ U.card * (n - 1) := hT_sum
          _ ≤ 1 * (n - 1) := Nat.mul_le_mul_right (n - 1) this
          _ = n - 1 := one_mul _
      have hR_split : R.card = (X i₀).card + (Vadj a i₀).card + (Vadj a' i₀).card := by
        rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
        · exact (hV_sum i₀).symm
        · have := hV_sum i₀; dsimp [a']; omega
      rw [zmmwyCap_three]; omega
    · have hX0_bnd := (hBig_bnd i₀ hi₀).2 hm4
      have hVa'_le : (Vadj a' i₀).card ≤ 2 * zmmwyCap Rn (m - 2) := by
        rw [hVadj, Finset.card_biUnion fun x _ y _ hxy ↦ hX_disj x y hxy]
        calc ∑ j ∈ Nadj a' i₀, (X j).card
            ≤ ∑ _j ∈ Nadj a' i₀, zmmwyCap Rn (m - 2) :=
              Finset.sum_le_sum fun j _ ↦ hAll_m4 hm4 j
          _ = (Nadj a' i₀).card * zmmwyCap Rn (m - 2) := by simp
          _ ≤ 2 * zmmwyCap Rn (m - 2) := Nat.mul_le_mul_right _ ha'2
      have h2cap : 4 * n ≤ zmmwyCap Rn (m - 2) := by
        have h2 := zmmwyCap_le_of_le (R := Rn) le_rfl (m - 2) (by omega)
        rw [zmmwyCap_two] at h2; omega
      have hR_split : R.card = (X i₀).card + (Vadj a i₀).card + (Vadj a' i₀).card := by
        rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1) with rfl | rfl
        · exact (hV_sum i₀).symm
        · have := hV_sum i₀; dsimp [a']; omega
      rw [show m = (m - 2) + 2 by omega, zmmwyCap_add_two (by omega)]
      dsimp only [Rn] at *
      omega
  by_cases h0 : 3 ≤ (Nadj 0 i₀).card <;> by_cases h1 : 3 ≤ (Nadj 1 i₀).card
  · have hV0 := hV_three 0 h0
    have hV1 := hV_three 1 h1
    rcases eq_or_lt_of_le hm3 with rfl | hm4
    · have hX0_le := hAll_m3 rfl i₀
      have hT_le : ∑ d ∈ U, (T d).card ≤ n - 1 := by
        have := hU_m3 rfl
        calc ∑ d ∈ U, (T d).card ≤ U.card * (n - 1) := hT_sum
          _ ≤ 1 * (n - 1) := Nat.mul_le_mul_right (n - 1) this
          _ = n - 1 := one_mul _
      have := hV_sum i₀
      rw [zmmwyCap_three]; omega
    · have hX0_bnd := (hBig_bnd i₀ hi₀).2 hm4
      have h2cap : 4 * n ≤ zmmwyCap Rn (m - 2) := by
        have h2 := zmmwyCap_le_of_le (R := Rn) le_rfl (m - 2) (by omega)
        rw [zmmwyCap_two] at h2; omega
      have := hV_sum i₀
      rw [show m = (m - 2) + 2 by omega, zmmwyCap_add_two (by omega)]
      dsimp only [Rn] at *
      omega
  · exact hbranch 0 h0 (by dsimp; omega)
  · exact hbranch 1 h1 (by dsimp; omega)
  · omega

end Papers.arxiv_2608_12673
