module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Accadia, Danilo Lewański, Sergej
   Monavari, "On the combinatorics of the refined 1-leg DT/PT correspondence", arXiv:2603.29435,
   https://arxiv.org/abs/2603.29435. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29435.Basic
import Mathlib.Order.Prod.Lex.Basic

/-!
# Bessenrodt's general hook-type-preserving bijection

This module proves Bessenrodt's general hook-type-preserving bijection
`ExternalCell μ ≃ ExternalCell ⊥ ⊕ InternalCell μ` (Theorem 1.1) for every Young diagram `μ` in
standard Lean axioms, by an inductive corner-removal argument establishing exact fiber
cardinality matching for every hook type `(a, l)`.

## Main declarations

* `card_extHookType_eq_add_intHookType`: for every Young diagram `μ` and hook type `(a, l)`,
  the number of external cells of `μ` of hook type `(a, l)` equals one plus the number of
  internal cells of `μ` of hook type `(a, l)`.
* `bessenrodtEquiv`, `bessenrodtEquiv_hookType`: Theorem 1.1 (`thm: Bessen_original`), giving a
  hook-type-preserving equivalence `ExternalCell μ ≃ ExternalCell ⊥ ⊕ InternalCell μ` for all
  Young diagrams `μ`.

## Source correspondence

* §1.2, `thm: Bessen_original` ([Bessenrodt 1998, Thm. 3.2]): `bessenrodtEquiv`,
  `bessenrodtEquiv_hookType`, `card_extHookType_eq_add_intHookType`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_29435

private theorem intHookType_eq (μ : YoungDiagram) (x : InternalCell μ) :
    intHookType μ x = (μ.armLength x.1, μ.legLength x.1) := rfl

private theorem extHookType_eq (μ : YoungDiagram) (x : ExternalCell μ) :
    extHookType μ x = (extArmLength μ x.1, extLegLength μ x.1) := rfl

private theorem galois_corner_count_eq (f g : ℕ → ℕ)
    (hgal : ∀ x y, y < f x ↔ x < g y) {B₀ J₀ : ℕ} (hfB₀ : f B₀ = J₀ + 1) (a l : ℕ) :
    (if l ≤ B₀ ∧ g (J₀ + 1 + a) = B₀ - l then 1 else 0) +
      (if l < B₀ ∧ f (B₀ - 1 - l) = J₀ + 1 + a then 1 else 0) =
    (if 1 ≤ a ∧ l ≤ B₀ ∧ g (J₀ + a) = B₀ - l then 1 else 0) +
      (if 1 ≤ l ∧ l ≤ B₀ ∧ f (B₀ - l) = J₀ + 1 + a then 1 else 0) +
      (if a = 0 ∧ l = 0 then 1 else 0) := by
  have hf_anti : Antitone f := fun x₁ x₂ hx ↦ by
    by_contra hnot; rw [not_le] at hnot
    exact (lt_irrefl (f x₁)) ((hgal x₁ (f x₁)).mpr (lt_of_le_of_lt hx ((hgal x₂ (f x₁)).mp hnot)))
  have hg_eq : ∀ j b, g j = b ↔ f b ≤ j ∧ (b = 0 ∨ j < f (b - 1)) := fun j b ↦ by
    constructor
    · rintro rfl; constructor
      · by_contra hlt; rw [not_le] at hlt
        exact (lt_irrefl (g j)) ((hgal (g j) j).mp hlt)
      · rcases Nat.eq_zero_or_pos (g j) with hz | hpos
        · exact Or.inl hz
        · exact Or.inr ((hgal (g j - 1) j).mpr (by omega))
    · rintro ⟨h1, h2⟩
      have hle : g j ≤ b := by
        by_contra hlt; rw [not_le] at hlt
        have := (hgal b j).mpr hlt; omega
      have hge : b ≤ g j := by
        rcases h2 with rfl | hlt
        · exact Nat.zero_le _
        · have := (hgal (b - 1) j).mp hlt; omega
      omega
  by_cases hlB : l ≤ B₀
  · simp_rw [hg_eq]
    rcases Nat.eq_zero_or_pos l with rfl | hlpos
    · have hf1 : J₀ + 1 ≤ f (B₀ - 1) := hfB₀ ▸ hf_anti (Nat.sub_le B₀ 1)
      rcases Nat.eq_zero_or_pos a with rfl | hapos
      · simp only [Nat.sub_zero, hfB₀, le_refl, true_and, add_zero]
        by_cases hB0 : B₀ = 0
        · subst hB0; simp
        · have hBpos : 0 < B₀ := Nat.pos_of_ne_zero hB0
          simp only [hB0, false_or, hBpos, true_and]
          by_cases hlt : J₀ + 1 < f (B₀ - 1) <;> by_cases heq : f (B₀ - 1) = J₀ + 1 <;>
            simp [hlt, heq]; omega
      · simp only [Nat.sub_zero, hfB₀]
        by_cases hB0 : B₀ = 0
        · subst hB0
          simp only [lt_self_iff_false, false_and, ↓reduceIte, le_refl, true_and, true_or,
            and_true, show a ≠ 0 by omega]
          by_cases hle : J₀ + 1 ≤ J₀ + a <;> simp [hle] <;> omega
        · have hBpos : 0 < B₀ := Nat.pos_of_ne_zero hB0
          simp only [hB0, false_or, hBpos, true_and, show a ≠ 0 by omega, false_and]
          by_cases h1 : J₀ + 1 ≤ J₀ + a <;> by_cases h2 : J₀ + 1 + a < f (B₀ - 1) <;>
            by_cases h3 : f (B₀ - 1) = J₀ + 1 + a <;> by_cases h4 : J₀ + a < f (B₀ - 1) <;>
            simp [h1, h2, h3, h4] <;> omega
    · rcases eq_or_lt_of_le hlB with rfl | hllt
      · have hf0 : J₀ + 1 ≤ f 0 := hfB₀ ▸ hf_anti (Nat.zero_le l)
        simp only [Nat.sub_self, le_refl, true_and, lt_self_iff_false, false_and, ↓reduceIte,
          true_or, and_true, add_zero, show 1 ≤ l by omega, show l ≠ 0 by omega]
        by_cases ha : 1 ≤ a <;> by_cases hle1 : f 0 ≤ J₀ + 1 + a <;>
          by_cases hle0 : f 0 ≤ J₀ + a <;> by_cases heq : f 0 = J₀ + 1 + a <;>
          simp [ha, hle1, hle0, heq] <;> omega
      · have hf0 : J₀ + 1 ≤ f (B₀ - l) := hfB₀ ▸ hf_anti (Nat.sub_le B₀ l)
        have hf1 : f (B₀ - l) ≤ f (B₀ - 1 - l) := hf_anti (by omega)
        have hsub : B₀ - l - 1 = B₀ - 1 - l := by omega
        have hne : B₀ - l ≠ 0 := by omega
        simp only [hlB, hllt, show 1 ≤ l by omega, true_and, hne, false_or, hsub,
          show l ≠ 0 by omega, and_false]
        by_cases ha : 1 ≤ a <;> by_cases hle1 : f (B₀ - l) ≤ J₀ + 1 + a <;>
          by_cases hle0 : f (B₀ - l) ≤ J₀ + a <;>
          by_cases hlt1 : J₀ + 1 + a < f (B₀ - 1 - l) <;>
          by_cases hlt0 : J₀ + a < f (B₀ - 1 - l) <;>
          by_cases heq1 : f (B₀ - 1 - l) = J₀ + 1 + a <;>
          by_cases heq0 : f (B₀ - l) = J₀ + 1 + a <;>
          simp [ha, hle1, hle0, hlt1, hlt0, heq1, heq0] <;> omega
  · have hln0 : l ≠ 0 := by omega
    simp [hlB, show ¬ l < B₀ by omega, hln0]

private theorem card_filter_partition_cell {B : Finset (ℕ × ℕ)} {P : ℕ × ℕ → Prop}
    [DecidablePred P] (r₀ c₀ : ℕ) (hmem : (r₀, c₀) ∈ B) :
    (B.filter P).card =
      ((B.filter fun c ↦ c.1 ≠ r₀ ∧ c.2 ≠ c₀).filter P).card +
      ((B.filter fun c ↦ c.1 = r₀ ∧ c.2 ≠ c₀).filter P).card +
      ((B.filter fun c ↦ c.1 ≠ r₀ ∧ c.2 = c₀).filter P).card +
      (if P (r₀, c₀) then 1 else 0) := by
  have hdisj1 : Disjoint (B.filter fun c ↦ c.1 ≠ r₀ ∧ c.2 ≠ c₀)
      (B.filter fun c ↦ c.1 = r₀ ∧ c.2 ≠ c₀) := by
    rw [Finset.disjoint_left]; intro c h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  have hdisj2 : Disjoint ((B.filter fun c ↦ c.1 ≠ r₀ ∧ c.2 ≠ c₀) ∪
        (B.filter fun c ↦ c.1 = r₀ ∧ c.2 ≠ c₀))
      (B.filter fun c ↦ c.1 ≠ r₀ ∧ c.2 = c₀) := by
    rw [Finset.disjoint_left]; intro c h1 h2
    simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have hdisj3 : Disjoint (((B.filter fun c ↦ c.1 ≠ r₀ ∧ c.2 ≠ c₀) ∪
        (B.filter fun c ↦ c.1 = r₀ ∧ c.2 ≠ c₀)) ∪
      (B.filter fun c ↦ c.1 ≠ r₀ ∧ c.2 = c₀)) {(r₀, c₀)} := by
    rw [Finset.disjoint_left]; intro c h1 h2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at h1 h2
    rcases h1 with (⟨_, hc⟩ | ⟨_, hc⟩) | ⟨_, hc⟩ <;> subst h2 <;> omega
  have hunion : B = (((B.filter fun c ↦ c.1 ≠ r₀ ∧ c.2 ≠ c₀) ∪
        (B.filter fun c ↦ c.1 = r₀ ∧ c.2 ≠ c₀)) ∪
      (B.filter fun c ↦ c.1 ≠ r₀ ∧ c.2 = c₀)) ∪ {(r₀, c₀)} := by
    ext ⟨i, j⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro h
      by_cases hi : i = r₀ <;> by_cases hj : j = c₀
      · exact Or.inr ⟨hi, hj⟩
      · exact Or.inl (Or.inl (Or.inr ⟨h, hi, hj⟩))
      · exact Or.inl (Or.inr ⟨h, hi, hj⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨h, hi, hj⟩))
    · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨rfl, rfl⟩)
      · exact h
      · exact h
      · exact h
      · exact hmem
  conv_lhs => rw [hunion]
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj3),
    Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj2),
    Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj1),
    Finset.filter_singleton]
  split_ifs <;> simp

private theorem card_filter_eq_ite_of_iff {α : Type*} (S : Finset α)
    (P : α → Prop) [DecidablePred P] (C : Prop) [Decidable C] (x₀ : α)
    (h1 : ∀ x ∈ S, P x → C ∧ x = x₀) (h2 : C → x₀ ∈ S ∧ P x₀) :
    (S.filter P).card = if C then 1 else 0 := by
  by_cases hC : C
  · have hfilt : S.filter P = {x₀} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hxS, hxP⟩ ↦ (h1 x hxS hxP).2, fun h ↦ h ▸ h2 hC⟩
    rw [hfilt, Finset.card_singleton, ite_eq_left hC]
  · have hfilt : S.filter P = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      intro ⟨hxS, hxP⟩; exact hC (h1 x hxS hxP).1
    rw [hfilt, Finset.card_empty, ite_eq_right hC]

private theorem card_extHookType_eq_add_intHookType_aux (ν : YoungDiagram) (a l : ℕ) :
    (Finset.filter (fun c : ℕ × ℕ ↦ c ∉ ν ∧ extArmLength ν c = a ∧ extLegLength ν c = l)
      (Finset.range (ν.colLen 0 + l + 1) ×ˢ Finset.range (ν.rowLen 0 + a + 1))).card =
    (Finset.filter (fun c : InternalCell ν ↦ intHookType ν c = (a, l)) Finset.univ).card + 1 := by
  let LHS (ν₀ : YoungDiagram) :=
    Finset.filter (fun c : ℕ × ℕ ↦ c ∉ ν₀ ∧ extArmLength ν₀ c = a ∧ extLegLength ν₀ c = l)
      (Finset.range (ν₀.colLen 0 + l + 1) ×ˢ Finset.range (ν₀.rowLen 0 + a + 1))
  let RHS (ν₀ : YoungDiagram) :=
    Finset.filter (fun c : InternalCell ν₀ ↦ intHookType ν₀ c = (a, l)) Finset.univ
  have hind : ∀ N : ℕ, ∀ ν₀ : YoungDiagram, ν₀.card = N →
      (LHS ν₀).card = (RHS ν₀).card + 1 := by
    intro N; induction N with
    | zero =>
      intro ν₀ hN
      have hbot : ν₀ = ⊥ := by
        ext ⟨i, j⟩; refine ⟨fun h ↦ ?_, fun h ↦ absurd h (YoungDiagram.notMem_bot _)⟩
        have hpos : 0 < ν₀.cells.card := Finset.card_pos.mpr ⟨(i, j), h⟩
        change ν₀.cells.card = 0 at hN; omega
      subst hbot
      have hlhs : LHS ⊥ = {(l, a)} := by
        ext ⟨b, j⟩
        simp only [LHS, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          YoungDiagram.colLen_bot, YoungDiagram.rowLen_bot, YoungDiagram.notMem_bot,
          not_false_eq_true, extArmLength_eq, extLegLength_eq, tsub_zero, zero_add, true_and,
          Finset.mem_singleton, Prod.mk.injEq]
        exact ⟨fun ⟨_, ha, hl⟩ ↦ ⟨hl, ha⟩, fun ⟨hl, ha⟩ ↦ ⟨⟨by omega, by omega⟩, ha, hl⟩⟩
      have hrhs : RHS ⊥ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ⟨c, hc⟩ _; exact YoungDiagram.notMem_bot c hc
      rw [hlhs, hrhs, Finset.card_singleton, Finset.card_empty]
    | succ m ih =>
      intro ν₀ hN
      have hne : ν₀.cells.Nonempty :=
        Finset.card_pos.mp (by change ν₀.cells.card = m + 1 at hN; omega)
      generalize hrc : ofLex ((ν₀.cells.image toLex).max' (Finset.image_nonempty.mpr hne)) = r₀c₀
      have hmax_mem' : r₀c₀ ∈ ν₀ := by
        rw [← hrc]
        obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp (Finset.max'_mem (ν₀.cells.image toLex) _)
        have heq : ofLex ((ν₀.cells.image toLex).max' (Finset.image_nonempty.mpr hne)) = x :=
          congrArg ofLex hxeq.symm
        rwa [heq]
      have hmax_le' : ∀ x ∈ ν₀, toLex x ≤ toLex r₀c₀ := fun x hx ↦ by
        rw [← hrc]
        exact Finset.le_max' (ν₀.cells.image toLex) (toLex x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      rcases r₀c₀ with ⟨r₀, c₀⟩
      have hmax_mem : (r₀, c₀) ∈ ν₀ := hmax_mem'
      have hmax_le : ∀ x ∈ ν₀, toLex x ≤ toLex (r₀, c₀) := hmax_le'
      have hr₀_max : (r₀ + 1, c₀) ∉ ν₀ := fun h ↦
        not_lt_of_ge (hmax_le _ h) (Prod.Lex.lt_iff.mpr (Or.inl (Nat.lt_succ_self _)))
      have hc₀_max : (r₀, c₀ + 1) ∉ ν₀ := fun h ↦
        not_lt_of_ge (hmax_le _ h) (Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, Nat.lt_succ_self _⟩))
      let ν' : YoungDiagram := {
        cells := ν₀.cells.erase (r₀, c₀)
        isLowerSet := fun x y hy hx ↦ by
          rw [Finset.mem_coe, Finset.mem_erase] at hx ⊢
          refine ⟨fun heq ↦ ?_, ν₀.up_left_mem hy.1 hy.2 hx.2⟩
          subst heq
          rcases eq_or_lt_of_le hy.1 with h1 | h1 <;> rcases eq_or_lt_of_le hy.2 with h2 | h2
          · exact hx.1 (Prod.ext h1.symm h2.symm)
          · exact hc₀_max (ν₀.up_left_mem h1.le (Nat.succ_le_of_lt h2) hx.2)
          · exact hr₀_max (ν₀.up_left_mem (Nat.succ_le_of_lt h1) h2.le hx.2)
          · exact hr₀_max (ν₀.up_left_mem (Nat.succ_le_of_lt h1) h2.le hx.2)
      }
      have hν'_card : ν'.card = m := by
        change (ν₀.cells.erase (r₀, c₀)).card = m
        rw [Finset.card_erase_of_mem hmax_mem]; change ν₀.cells.card = m + 1 at hN; omega
      have hih := ih ν' hν'_card
      have hν_le : ν' ≤ ν₀ := fun c hc ↦ (Finset.mem_erase.mp hc).2
      have hν_row_eq : ∀ b, b ≠ r₀ → ν₀.rowLen b = ν'.rowLen b := fun b hb ↦ by
        rw [YoungDiagram.rowLen_eq_card, YoungDiagram.rowLen_eq_card]
        congr 1; ext ⟨i, j⟩
        simp only [YoungDiagram.mem_row_iff]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hν_le h1, h2⟩⟩
        exact Finset.mem_erase.mpr ⟨fun heq ↦ hb (h2.symm.trans (congrArg Prod.fst heq)), h1⟩
      have hν_col_eq : ∀ j, j ≠ c₀ → ν₀.colLen j = ν'.colLen j := fun j hj ↦ by
        rw [YoungDiagram.colLen_eq_card, YoungDiagram.colLen_eq_card]
        congr 1; ext ⟨i, j'⟩
        simp only [YoungDiagram.mem_col_iff]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hν_le h1, h2⟩⟩
        exact Finset.mem_erase.mpr ⟨fun heq ↦ hj (h2.symm.trans (congrArg Prod.snd heq)), h1⟩
      have hν_row_r₀ : ν₀.rowLen r₀ = c₀ + 1 := by
        have h1 := YoungDiagram.mem_iff_lt_rowLen.mp hmax_mem
        have h2 := YoungDiagram.mem_iff_lt_rowLen.not.mp hc₀_max
        omega
      have hnot_corner : (r₀, c₀) ∉ ν' := fun h ↦ (Finset.mem_erase.mp h).1 rfl
      have hν'_row_r₀ : ν'.rowLen r₀ = c₀ := by
        have h2 := YoungDiagram.mem_iff_lt_rowLen.not.mp hnot_corner
        rcases Nat.eq_zero_or_pos c₀ with rfl | hpos
        · omega
        · have hprev : (r₀, c₀ - 1) ∈ ν' := Finset.mem_erase.mpr
            ⟨fun h ↦ by have := (Prod.mk.inj h).2; omega,
              ν₀.up_left_mem le_rfl (Nat.sub_le _ 1) hmax_mem⟩
          have h1 := YoungDiagram.mem_iff_lt_rowLen.mp hprev
          omega
      have hν_col_c₀ : ν₀.colLen c₀ = r₀ + 1 := by
        have h1 := YoungDiagram.mem_iff_lt_colLen.mp hmax_mem
        have h2 := YoungDiagram.mem_iff_lt_colLen.not.mp hr₀_max
        omega
      have hν'_col_c₀ : ν'.colLen c₀ = r₀ := by
        have h2 := YoungDiagram.mem_iff_lt_colLen.not.mp hnot_corner
        rcases Nat.eq_zero_or_pos r₀ with rfl | hpos
        · omega
        · have hprev : (r₀ - 1, c₀) ∈ ν' := Finset.mem_erase.mpr
            ⟨fun h ↦ by have := (Prod.mk.inj h).1; omega,
              ν₀.up_left_mem (Nat.sub_le _ 1) le_rfl hmax_mem⟩
          have h1 := YoungDiagram.mem_iff_lt_colLen.mp hprev
          omega
      have hr₀_col0 : r₀ < ν₀.colLen 0 := YoungDiagram.lt_colLen_zero_of_mem hmax_mem
      have hc₀_row0 : c₀ < ν₀.rowLen 0 :=
        (YoungDiagram.mem_iff_lt_rowLen.mp hmax_mem).trans_le (ν₀.rowLen_anti 0 r₀ (Nat.zero_le _))
      let BBox := Finset.range (ν₀.colLen 0 + l + 1) ×ˢ Finset.range (ν₀.rowLen 0 + a + 1)
      have hr₀c₀_BBox : (r₀, c₀) ∈ BBox :=
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      let P_ext (ν₁ : YoungDiagram) (c : ℕ × ℕ) : Prop :=
        c ∉ ν₁ ∧ extArmLength ν₁ c = a ∧ extLegLength ν₁ c = l
      let P_int (ν₁ : YoungDiagram) (c : ℕ × ℕ) : Prop :=
        c ∈ ν₁ ∧ ν₁.armLength c = a ∧ ν₁.legLength c = l
      have hLHS_eq : ∀ ν₁, ν₁ ≤ ν₀ → (LHS ν₁).card = (BBox.filter (P_ext ν₁)).card :=
        fun ν₁ hsub ↦ by
          have hν₁_r : ν₁.rowLen 0 ≤ ν₀.rowLen 0 := not_lt.mp fun h ↦ by
            have := YoungDiagram.mem_iff_lt_rowLen.mp
              (hsub (YoungDiagram.mem_iff_lt_rowLen.mpr h))
            omega
          have hν₁_c : ν₁.colLen 0 ≤ ν₀.colLen 0 := not_lt.mp fun h ↦ by
            have := YoungDiagram.mem_iff_lt_colLen.mp
              (hsub (YoungDiagram.mem_iff_lt_colLen.mpr h))
            omega
          congr 1; ext ⟨b, j⟩
          simp only [LHS, BBox, P_ext, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          constructor
          · rintro ⟨⟨hb, hj⟩, hp⟩; exact ⟨⟨by omega, by omega⟩, hp⟩
          · rintro ⟨_, hnot, ha, hl⟩
            have hrb := YoungDiagram.mem_iff_lt_rowLen.not.mp hnot
            have hcb := YoungDiagram.mem_iff_lt_colLen.not.mp hnot
            have ha' := ha; rw [extArmLength_eq] at ha'
            have hl' := hl; rw [extLegLength_eq] at hl'
            dsimp only at hrb hcb ha' hl'
            have hr0 := ν₁.rowLen_anti 0 b (Nat.zero_le b)
            have hc0 := ν₁.colLen_anti 0 j (Nat.zero_le j)
            exact ⟨⟨by omega, by omega⟩, hnot, ha, hl⟩
      have hRHS_eq : ∀ ν₁, ν₁ ≤ ν₀ → (RHS ν₁).card = (BBox.filter (P_int ν₁)).card :=
        fun ν₁ hsub ↦ by
          refine Finset.card_bij (fun c _ ↦ c.1) (fun c hc ↦ ?_)
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun c hc ↦ ?_)
          · simp only [RHS, Finset.mem_filter, Finset.mem_univ, true_and] at hc
            rw [intHookType_eq] at hc
            have hc_mem := hsub c.2
            have hb : c.1.1 < ν₀.colLen 0 := YoungDiagram.lt_colLen_zero_of_mem hc_mem
            have hj : c.1.2 < ν₀.rowLen 0 := (YoungDiagram.mem_iff_lt_rowLen.mp hc_mem).trans_le
              (ν₀.rowLen_anti 0 c.1.1 (Nat.zero_le _))
            have heq := Prod.mk.inj hc
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
                Finset.mem_range.mpr (by omega)⟩, c.2, heq.1, heq.2⟩
          · simp only [Finset.mem_filter, P_int] at hc
            let x : InternalCell ν₁ := ⟨c, hc.2.1⟩
            refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (intHookType_eq ν₁ x).trans (Prod.ext hc.2.2.1 hc.2.2.2)⟩, rfl⟩
      let B₁ := BBox.filter fun c ↦ c.1 ≠ r₀ ∧ c.2 ≠ c₀
      let B₂ := BBox.filter fun c ↦ c.1 = r₀ ∧ c.2 ≠ c₀
      let B₃ := BBox.filter fun c ↦ c.1 ≠ r₀ ∧ c.2 = c₀
      have hB₁_ext : (B₁.filter (P_ext ν₀)).card = (B₁.filter (P_ext ν')).card := by
        congr 1; ext ⟨b, j⟩
        simp only [B₁, Finset.mem_filter, P_ext, extArmLength_eq, extLegLength_eq]
        constructor <;> rintro ⟨⟨hb, hb1, hj1⟩, hnot, ha, hl⟩
        · have hne : (b, j) ≠ (r₀, c₀) := fun h ↦ hb1 (congrArg Prod.fst h)
          rw [hν_row_eq b hb1] at ha; rw [hν_col_eq j hj1] at hl
          exact ⟨⟨hb, hb1, hj1⟩, fun h ↦ hnot (hν_le h), ha, hl⟩
        · have hne : (b, j) ≠ (r₀, c₀) := fun h ↦ hb1 (congrArg Prod.fst h)
          rw [← hν_row_eq b hb1] at ha; rw [← hν_col_eq j hj1] at hl
          exact ⟨⟨hb, hb1, hj1⟩, fun h ↦ hnot (Finset.mem_erase.mpr ⟨hne, h⟩), ha, hl⟩
      have hB₁_int : (B₁.filter (P_int ν₀)).card = (B₁.filter (P_int ν')).card := by
        congr 1; ext ⟨b, j⟩
        simp only [B₁, Finset.mem_filter, P_int, YoungDiagram.armLength_def,
          YoungDiagram.legLength_def]
        constructor <;> rintro ⟨⟨hb, hb1, hj1⟩, hmem, ha, hl⟩
        · have hne : (b, j) ≠ (r₀, c₀) := fun h ↦ hb1 (congrArg Prod.fst h)
          rw [hν_row_eq b hb1] at ha; rw [hν_col_eq j hj1] at hl
          exact ⟨⟨hb, hb1, hj1⟩, Finset.mem_erase.mpr ⟨hne, hmem⟩, ha, hl⟩
        · rw [← hν_row_eq b hb1] at ha; rw [← hν_col_eq j hj1] at hl
          exact ⟨⟨hb, hb1, hj1⟩, hν_le hmem, ha, hl⟩
      have hB₂_mem : ∀ j, j ≠ c₀ → j < ν₀.rowLen 0 + a + 1 → (r₀, j) ∈ B₂ := fun j hj1 hj2 ↦
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr hj2⟩, rfl, hj1⟩
      have hB₃_mem : ∀ b, b ≠ r₀ → b < ν₀.colLen 0 + l + 1 → (b, c₀) ∈ B₃ := fun b hb1 hb2 ↦
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hb2,
          Finset.mem_range.mpr (by omega)⟩, hb1, rfl⟩
      have hR_ex_ν : (B₂.filter (P_ext ν₀)).card =
          if l ≤ r₀ ∧ ν₀.colLen (c₀ + 1 + a) = r₀ - l then 1 else 0 := by
        refine card_filter_eq_ite_of_iff B₂ (P_ext ν₀) _ (r₀, c₀ + 1 + a) ?_ ?_
        · rintro ⟨b, j⟩ hB ⟨hnot, ha, hl⟩
          simp only [B₂, Finset.mem_filter] at hB
          have hge := YoungDiagram.mem_iff_lt_rowLen.not.mp hnot
          rw [extArmLength_eq] at ha; rw [extLegLength_eq] at hl
          dsimp only at hge ha hl
          rw [hB.2.1, hν_row_r₀] at hge ha
          have hj_eq : j = c₀ + 1 + a := by omega
          subst hj_eq
          have hcol : ν₀.colLen (c₀ + 1 + a) ≤ r₀ := not_lt.mp fun h ↦ by
            have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h)
            omega
          exact ⟨⟨by omega, by omega⟩, Prod.ext hB.2.1 rfl⟩
        · rintro ⟨hlr, hcol⟩; have hj_ne : c₀ + 1 + a ≠ c₀ := by omega
          refine ⟨hB₂_mem (c₀ + 1 + a) hj_ne (by omega), ?_, ?_, ?_⟩ <;>
            simp only [YoungDiagram.mem_iff_lt_rowLen, not_lt, extArmLength_eq, extLegLength_eq,
              hν_row_r₀, hcol] <;> omega
      have hR_ex_ν' : (B₂.filter (P_ext ν')).card =
          if 1 ≤ a ∧ l ≤ r₀ ∧ ν₀.colLen (c₀ + a) = r₀ - l then 1 else 0 := by
        refine card_filter_eq_ite_of_iff B₂ (P_ext ν') _ (r₀, c₀ + a) ?_ ?_
        · rintro ⟨b, j⟩ hB ⟨hnot, ha, hl⟩
          simp only [B₂, Finset.mem_filter] at hB
          have hge := YoungDiagram.mem_iff_lt_rowLen.not.mp hnot
          rw [extArmLength_eq] at ha; rw [extLegLength_eq] at hl
          dsimp only at hge ha hl
          rw [hB.2.1, hν'_row_r₀] at hge ha
          have hj_eq : j = c₀ + a := by omega
          subst hj_eq
          have hcol : ν'.colLen (c₀ + a) ≤ r₀ := not_lt.mp fun h ↦ by
            have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h)
            omega
          rw [← hν_col_eq (c₀ + a) hB.2.2] at hcol hl
          exact ⟨⟨by omega, by omega, by omega⟩, Prod.ext hB.2.1 rfl⟩
        · rintro ⟨ha1, hlr, hcol⟩; have hj_ne : c₀ + a ≠ c₀ := by omega
          refine ⟨hB₂_mem (c₀ + a) hj_ne (by omega), ?_, ?_, ?_⟩ <;>
            simp only [YoungDiagram.mem_iff_lt_rowLen, not_lt, extArmLength_eq, extLegLength_eq,
              hν'_row_r₀, ← hν_col_eq (c₀ + a) hj_ne, hcol] <;> omega
      have hR_in_ν : (B₂.filter (P_int ν₀)).card =
          if 1 ≤ a ∧ a ≤ c₀ ∧ ν₀.colLen (c₀ - a) = r₀ + 1 + l then 1 else 0 := by
        refine card_filter_eq_ite_of_iff B₂ (P_int ν₀) _ (r₀, c₀ - a) ?_ ?_
        · rintro ⟨b, j⟩ hB ⟨hmem, ha, hl⟩
          simp only [B₂, Finset.mem_filter] at hB
          have hj_lt := YoungDiagram.mem_iff_lt_rowLen.mp hmem
          have hb_lt := YoungDiagram.mem_iff_lt_colLen.mp hmem
          rw [YoungDiagram.armLength_def] at ha; rw [YoungDiagram.legLength_def] at hl
          dsimp only at hj_lt hb_lt ha hl
          rw [hB.2.1, hν_row_r₀] at hj_lt ha
          have hj_eq : j = c₀ - a := by omega
          subst hj_eq; exact ⟨⟨by omega, by omega, by omega⟩, Prod.ext hB.2.1 rfl⟩
        · rintro ⟨ha1, hac, hcol⟩; have hj_ne : c₀ - a ≠ c₀ := by omega
          refine ⟨hB₂_mem (c₀ - a) hj_ne (by omega), ?_, ?_, ?_⟩ <;>
            simp only [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.armLength_def,
              YoungDiagram.legLength_def, hν_row_r₀, hcol] <;> omega
      have hR_in_ν' : (B₂.filter (P_int ν')).card =
          if a < c₀ ∧ ν₀.colLen (c₀ - 1 - a) = r₀ + 1 + l then 1 else 0 := by
        refine card_filter_eq_ite_of_iff B₂ (P_int ν') _ (r₀, c₀ - 1 - a) ?_ ?_
        · rintro ⟨b, j⟩ hB ⟨hmem, ha, hl⟩
          simp only [B₂, Finset.mem_filter] at hB
          have hj_lt := YoungDiagram.mem_iff_lt_rowLen.mp hmem
          have hb_lt := YoungDiagram.mem_iff_lt_colLen.mp hmem
          rw [YoungDiagram.armLength_def] at ha; rw [YoungDiagram.legLength_def] at hl
          dsimp only at hj_lt hb_lt ha hl
          rw [hB.2.1, hν'_row_r₀] at hj_lt ha
          have hj_eq : j = c₀ - 1 - a := by omega
          subst hj_eq; rw [← hν_col_eq (c₀ - 1 - a) hB.2.2] at hb_lt hl
          exact ⟨⟨by omega, by omega⟩, Prod.ext hB.2.1 rfl⟩
        · rintro ⟨hac, hcol⟩; have hj_ne : c₀ - 1 - a ≠ c₀ := by omega
          refine ⟨hB₂_mem (c₀ - 1 - a) hj_ne (by omega), ?_, ?_, ?_⟩ <;>
            simp only [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.armLength_def,
              YoungDiagram.legLength_def, hν'_row_r₀, ← hν_col_eq (c₀ - 1 - a) hj_ne, hcol] <;>
              omega
      have hC_ex_ν : (B₃.filter (P_ext ν₀)).card =
          if a ≤ c₀ ∧ ν₀.rowLen (r₀ + 1 + l) = c₀ - a then 1 else 0 := by
        refine card_filter_eq_ite_of_iff B₃ (P_ext ν₀) _ (r₀ + 1 + l, c₀) ?_ ?_
        · rintro ⟨b, j⟩ hB ⟨hnot, ha, hl⟩
          simp only [B₃, Finset.mem_filter] at hB
          have hge := YoungDiagram.mem_iff_lt_colLen.not.mp hnot
          rw [extArmLength_eq] at ha; rw [extLegLength_eq] at hl
          dsimp only at hge ha hl
          rw [hB.2.2, hν_col_c₀] at hge hl
          have hb_eq : b = r₀ + 1 + l := by omega
          subst hb_eq
          have hrow : ν₀.rowLen (r₀ + 1 + l) ≤ c₀ := not_lt.mp fun h ↦ by
            have := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h)
            omega
          exact ⟨⟨by omega, by omega⟩, Prod.ext rfl hB.2.2⟩
        · rintro ⟨hac, hrow⟩; have hb_ne : r₀ + 1 + l ≠ r₀ := by omega
          refine ⟨hB₃_mem (r₀ + 1 + l) hb_ne (by omega), ?_, ?_, ?_⟩ <;>
            simp only [YoungDiagram.mem_iff_lt_colLen, not_lt, extArmLength_eq, extLegLength_eq,
              hν_col_c₀, hrow] <;> omega
      have hC_ex_ν' : (B₃.filter (P_ext ν')).card =
          if 1 ≤ l ∧ a ≤ c₀ ∧ ν₀.rowLen (r₀ + l) = c₀ - a then 1 else 0 := by
        refine card_filter_eq_ite_of_iff B₃ (P_ext ν') _ (r₀ + l, c₀) ?_ ?_
        · rintro ⟨b, j⟩ hB ⟨hnot, ha, hl⟩
          simp only [B₃, Finset.mem_filter] at hB
          have hge := YoungDiagram.mem_iff_lt_colLen.not.mp hnot
          rw [extArmLength_eq] at ha; rw [extLegLength_eq] at hl
          dsimp only at hge ha hl
          rw [hB.2.2, hν'_col_c₀] at hge hl
          have hb_eq : b = r₀ + l := by omega
          subst hb_eq
          have hrow : ν'.rowLen (r₀ + l) ≤ c₀ := not_lt.mp fun h ↦ by
            have := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h)
            omega
          rw [← hν_row_eq (r₀ + l) hB.2.1] at hrow ha
          exact ⟨⟨by omega, by omega, by omega⟩, Prod.ext rfl hB.2.2⟩
        · rintro ⟨hl1, hac, hrow⟩; have hb_ne : r₀ + l ≠ r₀ := by omega
          refine ⟨hB₃_mem (r₀ + l) hb_ne (by omega), ?_, ?_, ?_⟩ <;>
            simp only [YoungDiagram.mem_iff_lt_colLen, not_lt, extArmLength_eq, extLegLength_eq,
              hν'_col_c₀, ← hν_row_eq (r₀ + l) hb_ne, hrow] <;> omega
      have hC_in_ν : (B₃.filter (P_int ν₀)).card =
          if 1 ≤ l ∧ l ≤ r₀ ∧ ν₀.rowLen (r₀ - l) = c₀ + 1 + a then 1 else 0 := by
        refine card_filter_eq_ite_of_iff B₃ (P_int ν₀) _ (r₀ - l, c₀) ?_ ?_
        · rintro ⟨b, j⟩ hB ⟨hmem, ha, hl⟩
          simp only [B₃, Finset.mem_filter] at hB
          have hb_lt := YoungDiagram.mem_iff_lt_colLen.mp hmem
          have hj_lt := YoungDiagram.mem_iff_lt_rowLen.mp hmem
          rw [YoungDiagram.armLength_def] at ha; rw [YoungDiagram.legLength_def] at hl
          dsimp only at hb_lt hj_lt ha hl
          rw [hB.2.2, hν_col_c₀] at hb_lt hl
          have hb_eq : b = r₀ - l := by omega
          subst hb_eq; exact ⟨⟨by omega, by omega, by omega⟩, Prod.ext rfl hB.2.2⟩
        · rintro ⟨hl1, hlr, hrow⟩; have hb_ne : r₀ - l ≠ r₀ := by omega
          refine ⟨hB₃_mem (r₀ - l) hb_ne (by omega), ?_, ?_, ?_⟩ <;>
            simp only [YoungDiagram.mem_iff_lt_colLen, YoungDiagram.armLength_def,
              YoungDiagram.legLength_def, hν_col_c₀, hrow] <;> omega
      have hC_in_ν' : (B₃.filter (P_int ν')).card =
          if l < r₀ ∧ ν₀.rowLen (r₀ - 1 - l) = c₀ + 1 + a then 1 else 0 := by
        refine card_filter_eq_ite_of_iff B₃ (P_int ν') _ (r₀ - 1 - l, c₀) ?_ ?_
        · rintro ⟨b, j⟩ hB ⟨hmem, ha, hl⟩
          simp only [B₃, Finset.mem_filter] at hB
          have hb_lt := YoungDiagram.mem_iff_lt_colLen.mp hmem
          have hj_lt := YoungDiagram.mem_iff_lt_rowLen.mp hmem
          rw [YoungDiagram.armLength_def] at ha; rw [YoungDiagram.legLength_def] at hl
          dsimp only at hb_lt hj_lt ha hl
          rw [hB.2.2, hν'_col_c₀] at hb_lt hl
          have hb_eq : b = r₀ - 1 - l := by omega
          subst hb_eq; rw [← hν_row_eq (r₀ - 1 - l) hB.2.1] at hj_lt ha
          exact ⟨⟨by omega, by omega⟩, Prod.ext rfl hB.2.2⟩
        · rintro ⟨hlr, hrow⟩; have hb_ne : r₀ - 1 - l ≠ r₀ := by omega
          refine ⟨hB₃_mem (r₀ - 1 - l) hb_ne (by omega), ?_, ?_, ?_⟩ <;>
            simp only [YoungDiagram.mem_iff_lt_colLen, YoungDiagram.armLength_def,
              YoungDiagram.legLength_def, hν'_col_c₀, ← hν_row_eq (r₀ - 1 - l) hb_ne, hrow] <;>
              omega
      have hpt_ext_ν : ¬ P_ext ν₀ (r₀, c₀) := fun ⟨hnot, _⟩ ↦ hnot hmax_mem
      have hpt_int_ν' : ¬ P_int ν' (r₀, c₀) := fun ⟨hmem, _⟩ ↦ hnot_corner hmem
      have hmax' : (r₀, c₀) ∈ ν₀ := hmax_mem
      have hpt_int_ν : P_int ν₀ (r₀, c₀) ↔ a = 0 ∧ l = 0 := by
        simp only [P_int, hmax', YoungDiagram.armLength_def, YoungDiagram.legLength_def,
          hν_row_r₀, hν_col_c₀]
        constructor
        · rintro ⟨_, ha, hl⟩; omega
        · rintro ⟨rfl, rfl⟩; exact ⟨trivial, by omega, by omega⟩
      have hpt_ext_ν' : P_ext ν' (r₀, c₀) ↔ a = 0 ∧ l = 0 := by
        simp only [P_ext, hnot_corner, not_false_eq_true, extArmLength_eq, extLegLength_eq,
          hν'_row_r₀, hν'_col_c₀]
        constructor
        · rintro ⟨_, ha, hl⟩; omega
        · rintro ⟨rfl, rfl⟩; exact ⟨trivial, by omega, by omega⟩
      have hLHS_ν := hLHS_eq ν₀ le_rfl
      have hLHS_ν' := hLHS_eq ν' hν_le
      have hRHS_ν := hRHS_eq ν₀ le_rfl
      have hRHS_ν' := hRHS_eq ν' hν_le
      conv_rhs at hLHS_ν => rw [card_filter_partition_cell r₀ c₀ hr₀c₀_BBox]
      conv_rhs at hLHS_ν' => rw [card_filter_partition_cell r₀ c₀ hr₀c₀_BBox]
      conv_rhs at hRHS_ν => rw [card_filter_partition_cell r₀ c₀ hr₀c₀_BBox]
      conv_rhs at hRHS_ν' => rw [card_filter_partition_cell r₀ c₀ hr₀c₀_BBox]
      rw [hB₁_ext] at hLHS_ν
      rw [hB₁_int] at hRHS_ν
      have hg1 := galois_corner_count_eq ν₀.rowLen ν₀.colLen
        (fun x y ↦ YoungDiagram.mem_iff_lt_rowLen.symm.trans YoungDiagram.mem_iff_lt_colLen)
        hν_row_r₀ a l
      have hg2 := galois_corner_count_eq ν₀.colLen ν₀.rowLen
        (fun x y ↦ YoungDiagram.mem_iff_lt_colLen.symm.trans YoungDiagram.mem_iff_lt_rowLen)
        hν_col_c₀ l a
      simp only [and_comm (a := l = 0)] at hg2
      rw [ite_eq_right hpt_ext_ν, hR_ex_ν, hC_ex_ν] at hLHS_ν
      rw [ite_eq_right hpt_int_ν', hR_in_ν', hC_in_ν'] at hRHS_ν'
      rw [hR_ex_ν', hC_ex_ν'] at hLHS_ν'
      rw [hR_in_ν, hC_in_ν] at hRHS_ν
      have hp1 : (if P_int ν₀ (r₀, c₀) then 1 else 0) = if a = 0 ∧ l = 0 then 1 else 0 := by
        simp [hpt_int_ν]
      have hp2 : (if P_ext ν' (r₀, c₀) then 1 else 0) = if a = 0 ∧ l = 0 then 1 else 0 := by
        simp [hpt_ext_ν']
      rw [hp1] at hRHS_ν; rw [hp2] at hLHS_ν'
      dsimp only [B₁] at hLHS_ν hRHS_ν
      omega
  exact hind ν.card ν rfl

/-- Bounding box of external cells of `μ` with hook type `p`. -/
def extHookTypeFiberBox (μ : YoungDiagram) (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (μ.colLen 0 + p.2 + 1) ×ˢ Finset.range (μ.rowLen 0 + p.1 + 1)).filter
    fun c ↦ c ∉ μ ∧ extArmLength μ c = p.1 ∧ extLegLength μ c = p.2

private theorem mem_extHookTypeFiberBox {μ : YoungDiagram} {p c : ℕ × ℕ} :
    c ∈ extHookTypeFiberBox μ p ↔
      c.1 < μ.colLen 0 + p.2 + 1 ∧ c.2 < μ.rowLen 0 + p.1 + 1 ∧
        c ∉ μ ∧ extArmLength μ c = p.1 ∧ extLegLength μ c = p.2 := by
  dsimp only [extHookTypeFiberBox]
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_assoc]

/-- Equivalence between external cells of `μ` with hook type `p` and `extHookTypeFiberBox μ p`. -/
def extHookTypeFiberEquivBox (μ : YoungDiagram) (p : ℕ × ℕ) :
    {c : ExternalCell μ // extHookType μ c = p} ≃ extHookTypeFiberBox μ p where
  toFun c := ⟨c.1.1, by
    rw [mem_extHookTypeFiberBox]
    have h := c.2; rw [extHookType_eq] at h; obtain ⟨ha, hl⟩ := Prod.mk.inj h
    have hrb := YoungDiagram.mem_iff_lt_rowLen.not.mp c.1.2
    have hcb := YoungDiagram.mem_iff_lt_colLen.not.mp c.1.2
    have ha' := ha; rw [extArmLength_eq] at ha'
    have hl' := hl; rw [extLegLength_eq] at hl'
    have hr0 := μ.rowLen_anti 0 c.1.1.1 (Nat.zero_le _)
    have hc0 := μ.colLen_anti 0 c.1.1.2 (Nat.zero_le _)
    exact ⟨by omega, by omega, c.1.2, ha, hl⟩⟩
  invFun d :=
    let x : ExternalCell μ := ⟨d.1, (mem_extHookTypeFiberBox.mp d.2).2.2.1⟩
    ⟨x, by
      have hm := mem_extHookTypeFiberBox.mp d.2
      rw [extHookType_eq]; exact Prod.ext hm.2.2.2.1 hm.2.2.2.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

noncomputable instance instFintypeExtHookTypeFiber (μ : YoungDiagram) (p : ℕ × ℕ) :
    Fintype {c : ExternalCell μ // extHookType μ c = p} :=
  Fintype.ofEquiv (extHookTypeFiberBox μ p) (extHookTypeFiberEquivBox μ p).symm

private def sumExtIntHookTypeFiberEquiv (μ : YoungDiagram) (p : ℕ × ℕ) :
    {y : ExternalCell ⊥ ⊕ InternalCell μ //
        Sum.elim (extHookType ⊥) (intHookType μ) y = p} ≃
      Unit ⊕ {c : InternalCell μ // intHookType μ c = p} where
  toFun y := match y with
    | ⟨Sum.inl _, _⟩ => Sum.inl ()
    | ⟨Sum.inr c, hc⟩ => Sum.inr ⟨c, hc⟩
  invFun z := match z with
    | Sum.inl () =>
        let x : ExternalCell ⊥ := ⟨(p.2, p.1), YoungDiagram.notMem_bot _⟩
        ⟨Sum.inl x, by change extHookType ⊥ x = p; exact extHookType_bot x⟩
    | Sum.inr c => ⟨Sum.inr c.1, c.2⟩
  left_inv y := by
    rcases y with ⟨x | c, hx⟩
    · apply Subtype.ext; simp only [Sum.elim_inl] at hx
      rw [extHookType_bot] at hx
      have h1 := congrArg Prod.fst hx; have h2 := congrArg Prod.snd hx
      dsimp at h1 h2
      exact congrArg Sum.inl (Subtype.ext (Prod.ext h2.symm h1.symm))
    · rfl
  right_inv z := by rcases z with ⟨⟩ | _ <;> rfl

private noncomputable instance instFintypeSumExtIntHookTypeFiber (μ : YoungDiagram) (p : ℕ × ℕ) :
    Fintype {y : ExternalCell ⊥ ⊕ InternalCell μ //
        Sum.elim (extHookType ⊥) (intHookType μ) y = p} :=
  Fintype.ofEquiv (Unit ⊕ {c : InternalCell μ // intHookType μ c = p})
    (sumExtIntHookTypeFiberEquiv μ p).symm

/-- For every Young diagram `μ` and hook type `(a, l)`, there is exactly one more external cell
of `μ` with hook type `(a, l)` than internal cells of `μ` with hook type `(a, l)`. -/
theorem card_extHookType_eq_add_intHookType (μ : YoungDiagram) (a l : ℕ) :
    Fintype.card {c : ExternalCell μ // extHookType μ c = (a, l)} =
      Fintype.card {c : InternalCell μ // intHookType μ c = (a, l)} + 1 := by
  classical
  have h1 : Fintype.card {c : ExternalCell μ // extHookType μ c = (a, l)} =
      (extHookTypeFiberBox μ (a, l)).card := by
    rw [Fintype.card_congr (extHookTypeFiberEquivBox μ (a, l)), Fintype.card_coe]
  have h2 : Fintype.card {c : InternalCell μ // intHookType μ c = (a, l)} =
      (Finset.filter (fun c : InternalCell μ ↦ intHookType μ c = (a, l)) Finset.univ).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩,
      fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [h1, h2]
  exact card_extHookType_eq_add_intHookType_aux μ a l

private theorem card_extHookType_fiber_eq (μ : YoungDiagram) (p : ℕ × ℕ) :
    Fintype.card {c : ExternalCell μ // extHookType μ c = p} =
      Fintype.card {y : ExternalCell ⊥ ⊕ InternalCell μ //
        Sum.elim (extHookType ⊥) (intHookType μ) y = p} := by
  classical
  rw [Fintype.card_congr (sumExtIntHookTypeFiberEquiv μ p), Fintype.card_sum, Fintype.card_unit,
    add_comm]
  exact card_extHookType_eq_add_intHookType μ p.1 p.2

/-- Theorem 1.1 (`thm: Bessen_original`, [Bessenrodt 1998, Thm. 3.2]): for every Young diagram `μ`,
there is a hook-type-preserving bijection `ExternalCell μ ≃ ExternalCell ⊥ ⊕ InternalCell μ`. -/
noncomputable def bessenrodtEquiv (μ : YoungDiagram) :
    ExternalCell μ ≃ ExternalCell ⊥ ⊕ InternalCell μ :=
  (Equiv.sigmaFiberEquiv (extHookType μ)).symm.trans
    ((Equiv.sigmaCongrRight fun p ↦ Fintype.equivOfCardEq (card_extHookType_fiber_eq μ p)).trans
      (Equiv.sigmaFiberEquiv (Sum.elim (extHookType ⊥) (intHookType μ))))

theorem bessenrodtEquiv_hookType (μ : YoungDiagram) (x : ExternalCell μ) :
    Sum.elim (extHookType ⊥) (intHookType μ) (bessenrodtEquiv μ x) = extHookType μ x :=
  ((Fintype.equivOfCardEq (card_extHookType_fiber_eq μ (extHookType μ x))) ⟨x, rfl⟩).2

end Papers.arxiv_2603_29435
