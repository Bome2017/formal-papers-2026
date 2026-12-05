module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bertschinger, Henry Förster, Fabian
   Klute, Irene Parada, Patrick Schnider, Birgit Vogtenhuber, "Bowties and Hourglasses:
   Intersections of Double-Wedges (or Stabbing and Avoiding Line Segments)", arXiv:2604.23330,
   https://arxiv.org/abs/2604.23330. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23330.AlgoGeneralBFS

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General-Setting Exact 2D Cell and 1D Edge Convex Regions

Defines exact point-wise closed/mixed bowtie and hourglass counts, half-plane emission for
unbounded closed 2D arrangement cells (`faceToRegionM`) and 1D arrangement edges (`edgeToRegionM`),
and proves soundness and completeness against `ValidDCEL`.
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib Cslib.FreeM

/-! ### Exact point-wise closed and mixed double-wedge counts -/

/-- Number of bowties in `Dw` containing `p` in their closed `toSet`. -/
@[expose] noncomputable def pointBowCountClosed (Dw : List DoubleWedge) (p : Pt) : ℕ :=
  (Dw.filter fun d ↦ @decide (d.kind = .bowtie ∧ p ∈ d.toSet) (Classical.propDecidable _)).length

@[simp] theorem pointBowCountClosed_nil (p : Pt) : pointBowCountClosed [] p = 0 := rfl

theorem pointBowCountClosed_eq_filter (Dw : List DoubleWedge) (p : Pt) :
    pointBowCountClosed Dw p =
      (Dw.filter fun d ↦ @decide (d.kind = .bowtie ∧ p ∈ d.toSet)
        (Classical.propDecidable _)).length := rfl

/-- Number of hourglasses in `Dw` containing `p` in their closed `toSet`. -/
@[expose] noncomputable def pointHourCountClosed (Dw : List DoubleWedge) (p : Pt) : ℕ :=
  (Dw.filter fun d ↦ @decide (d.kind = .hourglass ∧ p ∈ d.toSet) (Classical.propDecidable _)).length

@[simp] theorem pointHourCountClosed_nil (p : Pt) : pointHourCountClosed [] p = 0 := rfl

theorem pointHourCountClosed_eq_filter (Dw : List DoubleWedge) (p : Pt) :
    pointHourCountClosed Dw p =
      (Dw.filter fun d ↦ @decide (d.kind = .hourglass ∧ p ∈ d.toSet)
        (Classical.propDecidable _)).length := rfl

/-- Number of hourglasses in `Dw` containing `p` in their open `toOpenSet` (`toMixedSet`). -/
@[expose] noncomputable def pointHourCountOpen (Dw : List DoubleWedge) (p : Pt) : ℕ :=
  (Dw.filter fun d ↦ @decide (d.kind = .hourglass ∧ p ∈ d.toOpenSet)
    (Classical.propDecidable _)).length

@[simp] theorem pointHourCountOpen_nil (p : Pt) : pointHourCountOpen [] p = 0 := rfl

theorem pointHourCountOpen_eq_filter (Dw : List DoubleWedge) (p : Pt) :
    pointHourCountOpen Dw p =
      (Dw.filter fun d ↦ @decide (d.kind = .hourglass ∧ p ∈ d.toOpenSet)
        (Classical.propDecidable _)).length := rfl

/-- Number of bowties in `Dw`. -/
@[expose] def countBowties (Dw : List DoubleWedge) : ℕ :=
  (Dw.filter fun d ↦ d.kind == .bowtie).length

@[simp] theorem countBowties_nil : countBowties [] = 0 := rfl
@[simp] theorem countBowties_cons (d : DoubleWedge) (Dw : List DoubleWedge) :
    countBowties (d :: Dw) = (if d.kind == .bowtie then 1 else 0) + countBowties Dw := by
  simp only [countBowties, List.filter_cons]; split_ifs <;> simp [Nat.add_comm]

theorem countBowties_eq_filter (Dw : List DoubleWedge) :
    countBowties Dw = (Dw.filter fun d ↦ d.kind == .bowtie).length := rfl

/-- Number of hourglasses in `Dw`. -/
@[expose] def countHourglasses (Dw : List DoubleWedge) : ℕ :=
  (Dw.filter fun d ↦ d.kind == .hourglass).length

@[simp] theorem countHourglasses_nil : countHourglasses [] = 0 := rfl
@[simp] theorem countHourglasses_cons (d : DoubleWedge) (Dw : List DoubleWedge) :
    countHourglasses (d :: Dw) = (if d.kind == .hourglass then 1 else 0) + countHourglasses Dw := by
  simp only [countHourglasses, List.filter_cons]; split_ifs <;> simp [Nat.add_comm]

theorem countHourglasses_eq_filter (Dw : List DoubleWedge) :
    countHourglasses Dw = (Dw.filter fun d ↦ d.kind == .hourglass).length := rfl

theorem list_filter_length_le_of_imp {α : Type*} (L : List α) (p q : α → Bool)
    (h : ∀ x ∈ L, p x = true → q x = true) :
    (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    have htl := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    cases hp : p a
    · cases hq : q a <;> simp <;> omega
    · have hq := h a List.mem_cons_self hp
      simp [hq]; omega

private theorem list_filter_length_eq_iff_forall {α : Type*} (L : List α) (p q : α → Bool)
    (h : ∀ x ∈ L, p x = true → q x = true) :
    (L.filter p).length = (L.filter q).length ↔ ∀ x ∈ L, q x = true → p x = true := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    have htl := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    have hle := list_filter_length_le_of_imp as p q fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    cases hp : p a <;> cases hq : q a
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, forall_eq_or_imp, hp, hq]
      constructor
      · intro heq; exact ⟨(fun h1 ↦ by cases h1), htl.1 heq⟩
      · rintro ⟨_, h2⟩; exact htl.2 h2
    · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.mem_cons, forall_eq_or_imp,
        hp, hq]
      constructor
      · intro heq; omega
      · rintro ⟨ha, _⟩; exact absurd ha (by simp)
    · exact absurd (h a List.mem_cons_self hp) (by simp [hq])
    · simp only [↓reduceIte, List.length_cons, Nat.add_right_cancel_iff, List.mem_cons,
        forall_eq_or_imp, hp, hq]
      constructor
      · intro heq; exact ⟨fun _ ↦ trivial, htl.1 heq⟩
      · rintro ⟨_, h2⟩; exact htl.2 h2

theorem pointCountsClosed_ge_all_iff (Dw : List DoubleWedge) (p : Pt) :
    (pointBowCountClosed Dw p ≥ countBowties Dw ∧
      pointHourCountClosed Dw p ≥ countHourglasses Dw) ↔
    ∀ d ∈ Dw, p ∈ d.toSet := by
  classical
  have hble : pointBowCountClosed Dw p ≤ countBowties Dw :=
    list_filter_length_le_of_imp Dw _ _ fun d _ hd ↦ by
      simp only [decide_eq_true_eq] at hd; simp [hd.1]
  have hhle : pointHourCountClosed Dw p ≤ countHourglasses Dw :=
    list_filter_length_le_of_imp Dw _ _ fun d _ hd ↦ by
      simp only [decide_eq_true_eq] at hd; simp [hd.1]
  have hbeq := list_filter_length_eq_iff_forall Dw
    (fun d ↦ @decide (d.kind = .bowtie ∧ p ∈ d.toSet) (Classical.propDecidable _))
    (fun d ↦ d.kind == .bowtie)
    fun d _ hd ↦ by simp only [decide_eq_true_eq] at hd; simp [hd.1]
  have hheq := list_filter_length_eq_iff_forall Dw
    (fun d ↦ @decide (d.kind = .hourglass ∧ p ∈ d.toSet) (Classical.propDecidable _))
    (fun d ↦ d.kind == .hourglass)
    fun d _ hd ↦ by simp only [decide_eq_true_eq] at hd; simp [hd.1]
  constructor
  · rintro ⟨hb, hh⟩ d hd
    have hbe : pointBowCountClosed Dw p = countBowties Dw := by omega
    have hhe : pointHourCountClosed Dw p = countHourglasses Dw := by omega
    cases hk : d.kind
    · have h1 := hbeq.1 hbe d hd (by simp [hk])
      simp only [decide_eq_true_eq] at h1; exact h1.2
    · have h1 := hheq.1 hhe d hd (by simp [hk])
      simp only [decide_eq_true_eq] at h1; exact h1.2
  · intro hall
    have hbe : pointBowCountClosed Dw p = countBowties Dw :=
      hbeq.2 fun d hd hk ↦ by
        simp only [beq_iff_eq] at hk; simp [hk, hall d hd]
    have hhe : pointHourCountClosed Dw p = countHourglasses Dw :=
      hheq.2 fun d hd hk ↦ by
        simp only [beq_iff_eq] at hk; simp [hk, hall d hd]
    omega

theorem pointCountsMixed_ge_all_iff (Dw : List DoubleWedge) (p : Pt) :
    (pointBowCountClosed Dw p ≥ countBowties Dw ∧
      pointHourCountOpen Dw p ≥ countHourglasses Dw) ↔
    ∀ d ∈ Dw, p ∈ d.toMixedSet := by
  classical
  have hble : pointBowCountClosed Dw p ≤ countBowties Dw :=
    list_filter_length_le_of_imp Dw _ _ fun d _ hd ↦ by
      simp only [decide_eq_true_eq] at hd; simp [hd.1]
  have hhle : pointHourCountOpen Dw p ≤ countHourglasses Dw :=
    list_filter_length_le_of_imp Dw _ _ fun d _ hd ↦ by
      simp only [decide_eq_true_eq] at hd; simp [hd.1]
  have hbeq := list_filter_length_eq_iff_forall Dw
    (fun d ↦ @decide (d.kind = .bowtie ∧ p ∈ d.toSet) (Classical.propDecidable _))
    (fun d ↦ d.kind == .bowtie)
    fun d _ hd ↦ by simp only [decide_eq_true_eq] at hd; simp [hd.1]
  have hheq := list_filter_length_eq_iff_forall Dw
    (fun d ↦ @decide (d.kind = .hourglass ∧ p ∈ d.toOpenSet) (Classical.propDecidable _))
    (fun d ↦ d.kind == .hourglass)
    fun d _ hd ↦ by simp only [decide_eq_true_eq] at hd; simp [hd.1]
  constructor
  · rintro ⟨hb, hh⟩ d hd
    have hbe : pointBowCountClosed Dw p = countBowties Dw := by omega
    have hhe : pointHourCountOpen Dw p = countHourglasses Dw := by omega
    cases hk : d.kind
    · simp only [DoubleWedge.toMixedSet_bowtie hk]
      have h1 := hbeq.1 hbe d hd (by simp [hk])
      simp only [decide_eq_true_eq] at h1; exact h1.2
    · simp only [DoubleWedge.toMixedSet_hourglass hk]
      have h1 := hheq.1 hhe d hd (by simp [hk])
      simp only [decide_eq_true_eq] at h1; exact h1.2
  · intro hall
    have hbe : pointBowCountClosed Dw p = countBowties Dw :=
      hbeq.2 fun d hd hk ↦ by
        simp only [beq_iff_eq] at hk
        have hm := hall d hd; simp only [DoubleWedge.toMixedSet_bowtie hk] at hm
        simp [hk, hm]
    have hhe : pointHourCountOpen Dw p = countHourglasses Dw :=
      hheq.2 fun d hd hk ↦ by
        simp only [beq_iff_eq] at hk
        have hm := hall d hd; simp only [DoubleWedge.toMixedSet_hourglass hk] at hm
        simp [hk, hm]
    omega

/-- Any point lying on one of the two bounding lines of `d` belongs to `d.toSet` (closed) and does
not belong to `d.toOpenSet` (open). -/
theorem mem_doubleWedge_on_line (d : DoubleWedge) (p : Pt)
    (hon : d.line₁.toLine2D.eval p = 0 ∨ d.line₂.toLine2D.eval p = 0) :
    p ∈ d.toSet ∧ p ∉ d.toOpenSet := by
  have he1 : d.line₁.toLine2D.eval p = d.line₁.eval (p 0) - p 1 := by
    simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
      Line2D.eval_coords, NonVerticalLine.eval_coords]; ring
  have he2 : d.line₂.toLine2D.eval p = d.line₂.eval (p 0) - p 1 := by
    simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
      Line2D.eval_coords, NonVerticalLine.eval_coords]; ring
  have hzero : p 1 = d.line₁.eval (p 0) ∨ p 1 = d.line₂.eval (p 0) := by
    rcases hon with h | h <;> [left; right] <;> linarith
  constructor
  · cases hk : d.kind
    · rw [d.mem_toSet_bowtie_iff hk]
      simp only [DoubleWedge.lowerVal_eq_min, DoubleWedge.upperVal_eq_max]
      rcases hzero with h | h
      · rw [h]; exact ⟨min_le_left _ _, le_max_left _ _⟩
      · rw [h]; exact ⟨min_le_right _ _, le_max_right _ _⟩
    · rw [d.mem_toSet_hourglass_iff hk]
      simp only [DoubleWedge.lowerVal_eq_min, DoubleWedge.upperVal_eq_max]
      rcases le_total (d.line₁.eval (p 0)) (d.line₂.eval (p 0)) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
        rcases hzero with h | h
        · right; linarith
        · left; linarith
      · rw [min_eq_right hle, max_eq_left hle]
        rcases hzero with h | h
        · left; linarith
        · right; linarith
  · cases hk : d.kind
    · rw [d.mem_toOpenSet_bowtie_iff hk]
      simp only [DoubleWedge.lowerVal_eq_min, DoubleWedge.upperVal_eq_max, not_and_or, not_lt]
      rcases hzero with h | h
      · rw [h]; rcases le_total (d.line₁.eval (p 0)) (d.line₂.eval (p 0)) with hle | hle
        · left; exact le_of_eq (min_eq_left hle).symm
        · right; exact le_of_eq (max_eq_left hle)
      · rw [h]; rcases le_total (d.line₁.eval (p 0)) (d.line₂.eval (p 0)) with hle | hle
        · right; exact le_of_eq (max_eq_right hle)
        · left; exact le_of_eq (min_eq_right hle).symm
    · rw [d.mem_toOpenSet_hourglass_iff hk]
      simp only [DoubleWedge.lowerVal_eq_min, DoubleWedge.upperVal_eq_max, not_or, not_lt]
      rcases hzero with h | h
      · rw [h]; exact ⟨le_max_left _ _, min_le_left _ _⟩
      · rw [h]; exact ⟨le_max_right _ _, min_le_right _ _⟩

/-- For any point `p` off both bounding lines of `d`, `p ∈ d.toOpenSet ↔ p ∈ d.toSet`. -/
theorem mem_doubleWedge_open_iff_closed_of_ne {d : DoubleWedge} {p : Pt}
    (h1 : d.line₁.toLine2D.eval p ≠ 0) (h2 : d.line₂.toLine2D.eval p ≠ 0) :
    p ∈ d.toOpenSet ↔ p ∈ d.toSet := by
  have he1 : p 1 ≠ d.line₁.eval (p 0) := by
    intro h; apply h1
    simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
      Line2D.eval_coords, NonVerticalLine.eval_coords] at *; linarith
  have he2 : p 1 ≠ d.line₂.eval (p 0) := by
    intro h; apply h2
    simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
      Line2D.eval_coords, NonVerticalLine.eval_coords] at *; linarith
  cases hk : d.kind
  · rw [d.mem_toOpenSet_bowtie_iff hk, d.mem_toSet_bowtie_iff hk]
    simp only [DoubleWedge.lowerVal_eq_min, DoubleWedge.upperVal_eq_max]
    rcases le_total (d.line₁.eval (p 0)) (d.line₂.eval (p 0)) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨a.le, b.le⟩,
        fun ⟨a, b⟩ ↦ ⟨lt_of_le_of_ne a he1.symm, lt_of_le_of_ne b he2⟩⟩
    · rw [min_eq_right hle, max_eq_left hle]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨a.le, b.le⟩,
        fun ⟨a, b⟩ ↦ ⟨lt_of_le_of_ne a he2.symm, lt_of_le_of_ne b he1⟩⟩
  · rw [d.mem_toOpenSet_hourglass_iff hk, d.mem_toSet_hourglass_iff hk]
    simp only [DoubleWedge.lowerVal_eq_min, DoubleWedge.upperVal_eq_max]
    rcases le_total (d.line₁.eval (p 0)) (d.line₂.eval (p 0)) with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      exact ⟨fun h ↦ h.elim (fun a ↦ Or.inl a.le) (fun b ↦ Or.inr b.le),
        fun h ↦ h.elim (fun a ↦ Or.inl (lt_of_le_of_ne a he2.symm))
          (fun b ↦ Or.inr (lt_of_le_of_ne b he1))⟩
    · rw [min_eq_right hle, max_eq_left hle]
      exact ⟨fun h ↦ h.elim (fun a ↦ Or.inl a.le) (fun b ↦ Or.inr b.le),
        fun h ↦ h.elim (fun a ↦ Or.inl (lt_of_le_of_ne a he1.symm))
          (fun b ↦ Or.inr (lt_of_le_of_ne b he2))⟩

/-- Sign-characterization of double-wedge containment for any point `r` strictly off both bounding
lines of `d`. -/
theorem mem_doubleWedge_of_lineSat {d : DoubleWedge} {b₁ b₂ : Bool} {r : Pt}
    (hr1 : lineSat b₁ d.line₁.toLine2D r) (hr2 : lineSat b₂ d.line₂.toLine2D r) :
    r ∈ d.toSet ↔ wedgeSignSat d.kind b₁ b₂ = true := by
  have ha1 : d.line₁.toLine2D.eval r = d.line₁.eval (r 0) - r 1 := by
    simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
      Line2D.eval_coords, NonVerticalLine.eval_coords]; ring
  have ha2 : d.line₂.toLine2D.eval r = d.line₂.eval (r 0) - r 1 := by
    simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
      Line2D.eval_coords, NonVerticalLine.eval_coords]; ring
  rw [lineSat_iff_eval, ha1] at hr1; rw [lineSat_iff_eval, ha2] at hr2
  cases hk : d.kind
  · rw [d.mem_toSet_bowtie_iff hk]
    simp only [DoubleWedge.lowerVal_eq_min, DoubleWedge.upperVal_eq_max, wedgeSignSat_bowtie]
    cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hr1 hr2 ⊢
    · exact ⟨fun ⟨_, hhi⟩ ↦ by
        rcases le_total (d.line₁.eval (r 0)) (d.line₂.eval (r 0)) with h | h
        · rw [max_eq_right h] at hhi; linarith
        · rw [max_eq_left h] at hhi; linarith, fun h ↦ by cases h⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ by
        have hle : d.line₁.eval (r 0) ≤ d.line₂.eval (r 0) := by linarith
        rw [min_eq_left hle, max_eq_right hle]; exact ⟨by linarith, by linarith⟩⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ by
        have hle : d.line₂.eval (r 0) ≤ d.line₁.eval (r 0) := by linarith
        rw [min_eq_right hle, max_eq_left hle]; exact ⟨by linarith, by linarith⟩⟩
    · exact ⟨fun ⟨hlo, _⟩ ↦ by
        rcases le_total (d.line₁.eval (r 0)) (d.line₂.eval (r 0)) with h | h
        · rw [min_eq_left h] at hlo; linarith
        · rw [min_eq_right h] at hlo; linarith, fun h ↦ by cases h⟩
  · rw [d.mem_toSet_hourglass_iff hk]
    simp only [DoubleWedge.lowerVal_eq_min, DoubleWedge.upperVal_eq_max, wedgeSignSat_hourglass]
    cases b₁ <;> cases b₂ <;> simp only [↓reduceIte, Bool.false_eq_true] at hr1 hr2 ⊢
    · exact ⟨fun _ ↦ rfl, fun _ ↦ Or.inl (max_le (by linarith) (by linarith))⟩
    · exact ⟨fun hor ↦ by
        have hle : d.line₁.eval (r 0) ≤ d.line₂.eval (r 0) := by linarith
        rw [min_eq_left hle, max_eq_right hle] at hor
        rcases hor with h | h <;> linarith, fun h ↦ by cases h⟩
    · exact ⟨fun hor ↦ by
        have hle : d.line₂.eval (r 0) ≤ d.line₁.eval (r 0) := by linarith
        rw [min_eq_right hle, max_eq_left hle] at hor
        rcases hor with h | h <;> linarith, fun h ↦ by cases h⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ Or.inr (le_min (by linarith) (by linarith))⟩

/-- Closed containment is monotone when passing from an open cell `q` to any point `p` satisfying
all closed half-planes of the cell's sign vector `σ`. -/
theorem pointCountsClosed_mono_of_cellClosed {Dw : List DoubleWedge} {Ls : List NonVerticalLine}
    (hmem : ∀ d ∈ Dw, d.line₁ ∈ Ls ∧ d.line₂ ∈ Ls) {σ : ℕ → Bool} {q p : Pt}
    (hq : ∀ i, i < Ls.length → lineSat (σ i) (getLine Ls i).toLine2D q)
    (hp : ∀ i, i < Ls.length → lineSatClosed (σ i) (getLine Ls i).toLine2D p) :
    pointBowCountClosed Dw q ≤ pointBowCountClosed Dw p ∧
    pointHourCountClosed Dw q ≤ pointHourCountClosed Dw p := by
  classical
  have himp : ∀ d ∈ Dw, q ∈ d.toSet → p ∈ d.toSet := by
    intro d hd hqd
    obtain ⟨i₁, hi₁, hl1⟩ := List.mem_iff_getElem.1 (hmem d hd).1
    obtain ⟨i₂, hi₂, hl2⟩ := List.mem_iff_getElem.1 (hmem d hd).2
    have hq1 := hq i₁ hi₁; have hq2 := hq i₂ hi₂
    have hp1 := hp i₁ hi₁; have hp2 := hp i₂ hi₂
    rw [getLine_eq_getElem hi₁, hl1] at hq1 hp1
    rw [getLine_eq_getElem hi₂, hl2] at hq2 hp2
    by_cases h0 : d.line₁.toLine2D.eval p = 0 ∨ d.line₂.toLine2D.eval p = 0
    · exact (mem_doubleWedge_on_line d p h0).1
    · push Not at h0
      have hs1 : lineSat (σ i₁) d.line₁.toLine2D p := by
        rw [lineSatClosed_iff_eval] at hp1; rw [lineSat_iff_eval]; split_ifs at hp1 ⊢
        · exact lt_of_le_of_ne hp1 (Ne.symm h0.1)
        · exact lt_of_le_of_ne hp1 h0.1
      have hs2 : lineSat (σ i₂) d.line₂.toLine2D p := by
        rw [lineSatClosed_iff_eval] at hp2; rw [lineSat_iff_eval]; split_ifs at hp2 ⊢
        · exact lt_of_le_of_ne hp2 (Ne.symm h0.2)
        · exact lt_of_le_of_ne hp2 h0.2
      exact (mem_doubleWedge_of_lineSat hs1 hs2).2 ((mem_doubleWedge_of_lineSat hq1 hq2).1 hqd)
  exact ⟨list_filter_length_le_of_imp Dw _ _ fun d hd h1 ↦ by
      simp only [decide_eq_true_eq] at h1 ⊢; exact ⟨h1.1, himp d hd h1.2⟩,
    list_filter_length_le_of_imp Dw _ _ fun d hd h1 ↦ by
      simp only [decide_eq_true_eq] at h1 ⊢; exact ⟨h1.1, himp d hd h1.2⟩⟩

theorem eval_gLt_decide (a b : ℝ) :
    (gLt a b).eval realGeomOracle = decide (a < b) :=
  Bool.eq_iff_iff.2 (by simp [eval_gLt_eq_true])

/-- Safe array lookup for `LineData R` without requiring a global `Inhabited (LineData R)`. -/
@[expose] def getLineData {R : Type} [Inhabited R] (LsArr : Array (LineData R)) (i : ℕ) :
    LineData R :=
  LsArr.getD i ⟨default, default⟩

/-! ### Part A: Half-plane emission for unbounded closed 2D cells (`faceToRegionM`) -/

/-- Emit a single closed half-plane for a non-vertical line `ℓ` and sign `sign`
(`true` → `0 ≤ ℓ.eval p`, `false` → `ℓ.eval p ≤ 0`). -/
def lineHalfPlaneM {R : Type} (ℓ : LineData R) (sign : Bool) : GeomM R (HalfPlaneData R) := do
  if sign then
    let na ← gNeg ℓ.slope
    let one ← gConst 1
    pure ⟨na, one, ℓ.intercept⟩
  else
    let neg1 ← gConst (-1)
    let nb ← gNeg ℓ.intercept
    pure ⟨ℓ.slope, neg1, nb⟩

theorem eval_lineHalfPlaneM (ℓ : NonVerticalLine) (sign : Bool) (p : Pt) :
    p ∈ ((lineHalfPlaneM ℓ.toData sign).eval realGeomOracle).toSet ↔
      lineSatClosed sign ℓ.toLine2D p := by
  cases sign <;>
    simp only [lineHalfPlaneM, ↓reduceIte, Bool.false_eq_true, eval_bind, eval_gNeg, eval_gConst,
      eval_pure, mem_halfPlaneData_toSet, lineSatClosed_iff_eval, NonVerticalLine.toLine2D_a,
      NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c, NonVerticalLine.toData_slope,
      NonVerticalLine.toData_intercept, Line2D.eval_coords, Rat.cast_one, Rat.cast_neg]
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

theorem countQueries_lineHalfPlaneM_le (ℓ : LineData ℝ) (sign : Bool) :
    (lineHalfPlaneM ℓ sign).countQueries realGeomOracle ≤ 2 := by
  cases sign <;> simp [lineHalfPlaneM]

private def faceEdgesToHPsM {R : Type} [Inhabited R] (LsArr : Array (LineData R))
    (D : LineArrDCEL R) : List ℕ → ConvexRegionData R → GeomM R (ConvexRegionData R)
  | [], acc => pure acc
  | h :: rest, acc => do
    gTick
    let e := D.hedges[h]!
    match e.supp with
    | .arrLine i =>
      let hp ← lineHalfPlaneM (getLineData LsArr i) e.sign
      faceEdgesToHPsM LsArr D rest (hp :: acc)
    | _ => faceEdgesToHPsM LsArr D rest acc

/-- Emit the exact unbounded closed convex polygon for face `f` of `D` in `O(deg(f))`. -/
def faceToRegionM {R : Type} [Inhabited R] (LsArr : Array (LineData R)) (D : LineArrDCEL R)
    (f : ℕ) : GeomM R (ConvexRegionData R) :=
  faceEdgesToHPsM LsArr D D.faces[f]! []

private theorem countQueries_faceEdgesToHPsM_le (LsArr : Array (LineData ℝ)) (D : LineArrDCEL ℝ)
    (hs : List ℕ) (acc : ConvexRegionData ℝ) :
    (faceEdgesToHPsM LsArr D hs acc).countQueries realGeomOracle ≤ 3 * hs.length := by
  induction hs generalizing acc with
  | nil => simp [faceEdgesToHPsM]
  | cons h rest ih =>
    simp only [faceEdgesToHPsM, countQueries_bind, countQueries_gTick, List.length_cons]
    cases (D.hedges[h]!).supp with
    | arrLine i =>
      dsimp only; simp only [countQueries_bind]
      have h1 := countQueries_lineHalfPlaneM_le (getLineData LsArr i) (D.hedges[h]!).sign
      have h2 :=
        ih (((lineHalfPlaneM (getLineData LsArr i) (D.hedges[h]!).sign).eval realGeomOracle) :: acc)
      omega
    | boxLeft | boxRight | boxBottom | boxTop =>
      dsimp only
      have h2 := ih acc
      omega

theorem countQueries_faceToRegionM_le (LsArr : Array (LineData ℝ)) (D : LineArrDCEL ℝ) (f : ℕ) :
    (faceToRegionM LsArr D f).countQueries realGeomOracle ≤ 3 * (D.faces[f]!).length :=
  countQueries_faceEdgesToHPsM_le LsArr D D.faces[f]! []

private theorem getLineData_toArray {Ls : List NonVerticalLine} {i : ℕ} (hi : i < Ls.length) :
    getLineData (Ls.map NonVerticalLine.toData).toArray i = (Ls[i]).toData := by
  simp [getLineData, Array.getD, hi]

private theorem mem_faceEdgesToHPsM {Ls : List NonVerticalLine} {D : LineArrDCEL ℝ}
    {faceSign : ℕ → ℕ → Bool} {f : ℕ} (hfv : FaceValid Ls Ls.length D f (faceSign f))
    (hs : List ℕ) (hsub : ∀ h ∈ hs, h ∈ D.faces[f]!) (acc : ConvexRegionData ℝ) (p : Pt) :
    p ∈ ((faceEdgesToHPsM (Ls.map NonVerticalLine.toData).toArray D hs acc).eval
        realGeomOracle).toSet ↔
      p ∈ acc.toSet ∧
      ∀ h ∈ hs, ∀ i < Ls.length, (D.hedges[h]!).supp = .arrLine i →
        lineSatClosed (faceSign f i) (getLine Ls i).toLine2D p := by
  induction hs generalizing acc with
  | nil => simp [faceEdgesToHPsM]
  | cons h rest ih =>
    have hh : h ∈ D.faces[f]! := hsub h List.mem_cons_self
    have hrest : ∀ x ∈ rest, x ∈ D.faces[f]! := fun x hx ↦ hsub x (List.mem_cons_of_mem h hx)
    simp only [faceEdgesToHPsM, eval_bind]
    cases hsu : (D.hedges[h]!).supp with
    | arrLine i =>
      dsimp only; simp only [eval_bind]
      have hi : i < Ls.length := by
        have := (hfv.supp_valid h hh).1; rw [hsu] at this; exact this
      have hsg : (D.hedges[h]!).sign = faceSign f i := by
        have := (hfv.supp_valid h hh).2; rw [hsu] at this; exact this
      rw [getLineData_toArray hi, hsg, ih hrest]
      simp only [mem_convexRegionData_toSet, List.mem_cons, forall_eq_or_imp]
      have hhp := eval_lineHalfPlaneM Ls[i] (faceSign f i) p
      rw [show (∀ hp ∈ acc, hp.a * p 0 + hp.b * p 1 ≤ hp.c) ↔ p ∈ acc.toSet from
        mem_convexRegionData_toSet.symm]
      have hhp' : ((lineHalfPlaneM (Ls[i]).toData (faceSign f i)).eval realGeomOracle).a * p 0 +
          ((lineHalfPlaneM (Ls[i]).toData (faceSign f i)).eval realGeomOracle).b * p 1 ≤
          ((lineHalfPlaneM (Ls[i]).toData (faceSign f i)).eval realGeomOracle).c ↔
          lineSatClosed (faceSign f i) (getLine Ls i).toLine2D p := by
        rw [getLine_eq_getElem hi]; exact hhp
      rw [hhp']
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h2, ⟨fun j hj hsx ↦ by rw [hsu] at hsx; cases hsx; exact h1, h3⟩⟩
      · rintro ⟨h2, ⟨h1, h3⟩⟩
        exact ⟨⟨h1 i hi hsu, h2⟩, h3⟩
    | boxLeft | boxRight | boxBottom | boxTop =>
      dsimp only
      rw [ih hrest]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun x hx j hj hsx ↦ ?_⟩
        rcases List.mem_cons.1 hx with rfl | hm
        · rw [hsu] at hsx; cases hsx
        · exact h2 x hm j hj hsx
      · rintro ⟨h1, hall⟩
        exact ⟨h1, fun x hx j hj hsx ↦ hall x (List.mem_cons_of_mem h hx) j hj hsx⟩

/-- **Exact Unbounded Closed Cell Characterization**: `faceToRegionM` outputs a `ConvexRegionData`
whose `.toSet` equals the exact unbounded closed arrangement cell of face `f` in `ℝ²`. -/
theorem eval_faceToRegionM {Ls : List NonVerticalLine} {D : LineArrDCEL ℝ}
    {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign)
    {f : ℕ} (hf : f < D.faces.size) (p : Pt) :
    p ∈ ((faceToRegionM (Ls.map NonVerticalLine.toData).toArray D f).eval realGeomOracle).toSet ↔
      ∀ i, i < Ls.length → lineSatClosed (faceSign f i) (getLine Ls i).toLine2D p := by
  classical
  have hfv := hV.face_valid f hf
  rw [faceToRegionM, mem_faceEdgesToHPsM hfv D.faces[f]! (fun _ h ↦ h)]
  have hempty : p ∈ ConvexRegionData.toSet ([] : ConvexRegionData ℝ) := by
    simp
  simp only [hempty, true_and]
  let σL : NonVerticalLine → Bool := fun ℓ ↦
    if h : ∃ i, i < Ls.length ∧ getLine Ls i = ℓ then faceSign f (Classical.choose h) else true
  have hσL : ∀ i, i < Ls.length → σL (getLine Ls i) = faceSign f i := by
    intro i hi
    have hex : ∃ j, j < Ls.length ∧ getLine Ls j = getLine Ls i := ⟨i, hi, rfl⟩
    simp only [σL, hex, ↓reduceDIte]
    have hspec := Classical.choose_spec hex
    have hch : Classical.choose hex = i := by
      have h1 : Ls[Classical.choose hex]'(hspec.1) = Ls[i]'hi :=
        (getLine_eq_getElem hspec.1).symm.trans (hspec.2.trans (getLine_eq_getElem hi))
      exact (List.Nodup.getElem_inj_iff hV.hnodup).1 h1
    rw [hch]
  let F : List NonVerticalLine := (D.faces[f]!).filterMap fun h ↦
    match (D.hedges[h]!).supp with
    | .arrLine i => if i < Ls.length then some (getLine Ls i) else none
    | _ => none
  have hF_iff : (∀ ℓ ∈ F, lineSatClosed (σL ℓ) ℓ.toLine2D p) ↔
      (∀ h ∈ D.faces[f]!, ∀ i < Ls.length, (D.hedges[h]!).supp = .arrLine i →
        lineSatClosed (faceSign f i) (getLine Ls i).toLine2D p) := by
    constructor
    · intro hF h hh i hi hsu
      have hmem : getLine Ls i ∈ F := List.mem_filterMap.2 ⟨h, hh, by simp [hsu, hi]⟩
      simpa [hσL i hi] using hF _ hmem
    · intro hall ℓ hℓ
      obtain ⟨h, hh, hfm⟩ := List.mem_filterMap.1 hℓ
      cases hsu : (D.hedges[h]!).supp with
      | arrLine i =>
        simp only [hsu] at hfm
        split_ifs at hfm with hi
        · cases hfm; rw [hσL i hi]; exact hall h hh i hi hsu
      | boxLeft | boxRight | boxBottom | boxTop => simp [hsu] at hfm
  rw [← hF_iff]
  have hLs_iff : (∀ ℓ ∈ Ls, lineSatClosed (σL ℓ) ℓ.toLine2D p) ↔
      (∀ i, i < Ls.length → lineSatClosed (faceSign f i) (getLine Ls i).toLine2D p) := by
    constructor
    · intro h i hi; rw [← hσL i hi]
      exact h (getLine Ls i) (by rw [getLine_eq_getElem hi]; exact List.getElem_mem hi)
    · intro h ℓ hℓ
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hℓ
      rw [← getLine_eq_getElem hi, hσL i hi]; exact h i hi
  rw [← hLs_iff]
  have hFsub : ∀ ℓ ∈ F, ℓ ∈ Ls := by
    intro ℓ hℓ
    obtain ⟨h, _, hfm⟩ := List.mem_filterMap.1 hℓ
    cases hsu : (D.hedges[h]!).supp with
    | arrLine i =>
      simp only [hsu] at hfm; split_ifs at hfm with hi
      · cases hfm; rw [getLine_eq_getElem hi]; exact List.getElem_mem hi
    | boxLeft | boxRight | boxBottom | boxTop => simp [hsu] at hfm
  have hne : ∃ q : Pt, ∀ ℓ ∈ Ls, lineSat (σL ℓ) ℓ.toLine2D q := by
    obtain ⟨q, hq⟩ := hfv.open_nonempty
    refine ⟨q, fun ℓ hℓ ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hℓ
    rw [← getLine_eq_getElem hi, hσL i hi]
    exact hq (.arrLine i) hi
  have hFcov : ∀ ℓ ∈ Ls,
      (∃ r : Pt, |r 0| < D.xm ∧ |r 1| < D.ym ∧ r 1 = ℓ.eval (r 0) ∧
        ∀ ℓ' ∈ Ls, ℓ' ≠ ℓ → lineSat (σL ℓ') ℓ'.toLine2D r) → ℓ ∈ F := by
    rintro ℓ hℓ ⟨r, hrx, hry, hry_eq, hrother⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hℓ
    have hr0 : ((EdgeSupport.arrLine i).toLine Ls D.xm D.ym).eval r = 0 := by
      simp only [EdgeSupport.toLine_arrLine,
          getLine_eq_getElem hi, NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
            NonVerticalLine.toLine2D_c, Line2D.eval_coords]
      simp only [NonVerticalLine.eval_coords] at hry_eq; linarith
    have hbox : -D.xm < r 0 ∧ r 0 < D.xm ∧ -D.ym < r 1 ∧ r 1 < D.ym :=
      ⟨(abs_lt.1 hrx).1, (abs_lt.1 hrx).2, (abs_lt.1 hry).1, (abs_lt.1 hry).2⟩
    have hsat' : ∀ s' : EdgeSupport, ValidSupport Ls.length s' → s' ≠ .arrLine i →
        lineSat (suppSign (faceSign f) s') (s'.toLine Ls D.xm D.ym) r := by
      intro s' hs' hsne
      cases s' with
      | boxLeft =>
        simp [lineSat_iff_eval, Line2D.eval_coords]; linarith
      | boxRight =>
        simp [lineSat_iff_eval, Line2D.eval_coords]; linarith
      | boxBottom =>
        simp [lineSat_iff_eval, Line2D.eval_coords]; linarith
      | boxTop =>
        simp [lineSat_iff_eval, Line2D.eval_coords]; linarith
      | arrLine j =>
        have hjne : j ≠ i := fun h ↦ hsne (by rw [h])
        have hℓne : Ls[j]'hs' ≠ Ls[i]'hi := fun h ↦
          hjne ((List.Nodup.getElem_inj_iff hV.hnodup).1 h)
        have h1 := hrother (Ls[j]'hs') (List.getElem_mem hs') hℓne
        rw [← getLine_eq_getElem hs', hσL j hs'] at h1
        exact h1
    obtain ⟨h, hh, hsu⟩ := hfv.facet_covered (.arrLine i) hi ⟨r, hr0, hsat'⟩
    exact List.mem_filterMap.2 ⟨h, hh, by simp [hsu, hi, getLine_eq_getElem hi]⟩
  exact (closedCell_eq_nonBoxFacets hV.hbbox hFsub hne hFcov p).symm

/-! ### Part B: 1D edge emission (`edgeToRegionM`) -/

/-- Emit the exact unbounded 1D closed segment/ray/line for an arrangement half-edge `h` on `Ls[i]`
in `O(1)` (`≤ 18`) geometric operations (`≤ 4` half-planes). -/
def edgeToRegionM {R : Type} [Inhabited R] (LsArr : Array (LineData R)) (D : LineArrDCEL R)
    (i h : ℕ) : GeomM R (ConvexRegionData R) := do
  let e := D.hedges[h]!
  let hpT ← lineHalfPlaneM (getLineData LsArr i) true
  let hpF ← lineHalfPlaneM (getLineData LsArr i) false
  let z ← gConst 0
  let one ← gConst 1
  let neg1 ← gConst (-1)
  let oxAbs ← gAbs e.origX
  let origIn ← gLt oxAbs D.xm
  let dxAbs ← gAbs e.dstX
  let dstIn ← gLt dxAbs D.xm
  let oLtD ← gLt e.origX e.dstX
  let (lX, lIn, rX, rIn) :=
    if oLtD then (e.origX, origIn, e.dstX, dstIn) else (e.dstX, dstIn, e.origX, origIn)
  let hps1 ← if lIn then do
      let nlX ← gNeg lX
      pure (⟨neg1, z, nlX⟩ :: [hpT, hpF])
    else pure [hpT, hpF]
  let hps2 := if rIn then ⟨one, z, rX⟩ :: hps1 else hps1
  pure hps2

theorem countQueries_edgeToRegionM_le (LsArr : Array (LineData ℝ)) (D : LineArrDCEL ℝ)
    (i h : ℕ) :
    (edgeToRegionM LsArr D i h).countQueries realGeomOracle ≤ 18 := by
  simp only [edgeToRegionM, countQueries_bind, countQueries_gConst, countQueries_gLt]
  have h1 := countQueries_lineHalfPlaneM_le (getLineData LsArr i) true
  have h2 := countQueries_lineHalfPlaneM_le (getLineData LsArr i) false
  have h3 := countQueries_gAbs_le (D.hedges[h]!).origX
  have h4 := countQueries_gAbs_le (D.hedges[h]!).dstX
  split_ifs <;> simp <;> omega

/-- Exact point-membership characterization of `edgeToRegionM`. -/
private theorem mem_edgeToRegionM_iff {Ls : List NonVerticalLine} {D : LineArrDCEL ℝ}
    {i h : ℕ} (hi : i < Ls.length) (p : Pt) :
    p ∈ ((edgeToRegionM (Ls.map NonVerticalLine.toData).toArray D i h).eval
        realGeomOracle).toSet ↔
      (getLine Ls i).toLine2D.eval p = 0 ∧
      (|min (D.hedges[h]!).origX (D.hedges[h]!).dstX| < D.xm →
        min (D.hedges[h]!).origX (D.hedges[h]!).dstX ≤ p 0) ∧
      (|max (D.hedges[h]!).origX (D.hedges[h]!).dstX| < D.xm →
        p 0 ≤ max (D.hedges[h]!).origX (D.hedges[h]!).dstX) := by
  have hT := eval_lineHalfPlaneM Ls[i] true p
  have hF := eval_lineHalfPlaneM Ls[i] false p
  have hTF : (p ∈ ((lineHalfPlaneM (Ls[i]).toData true).eval realGeomOracle).toSet ∧
      p ∈ ((lineHalfPlaneM (Ls[i]).toData false).eval realGeomOracle).toSet) ↔
      (getLine Ls i).toLine2D.eval p = 0 := by
    rw [hT, hF, getLine_eq_getElem hi]
    simp only [lineSatClosed_iff_eval, ↓reduceIte, Bool.false_eq_true]
    exact ⟨fun ⟨a, b⟩ ↦ le_antisymm b a, fun h0 ↦ ⟨h0.ge, h0.le⟩⟩
  simp only [edgeToRegionM, getLineData_toArray hi, eval_bind, eval_gConst, eval_gAbs,
    eval_gLt_decide, Rat.cast_zero, Rat.cast_one, Rat.cast_neg]
  have hstep : ∀ (lX rX : ℝ),
      p ∈ ConvexRegionData.toSet
        ((do
          let hps1 ← if decide (|lX| < D.xm) = true then do
              let nlX ← gNeg lX
              pure (HalfPlaneData.mk (-1) 0 nlX ::
                [(lineHalfPlaneM (Ls[i]).toData true).eval realGeomOracle,
                 (lineHalfPlaneM (Ls[i]).toData false).eval realGeomOracle])
            else
              pure [(lineHalfPlaneM (Ls[i]).toData true).eval realGeomOracle,
                (lineHalfPlaneM (Ls[i]).toData false).eval realGeomOracle]
          pure (if decide (|rX| < D.xm) = true then HalfPlaneData.mk 1 0 rX :: hps1 else hps1)).eval
          realGeomOracle) ↔
        (getLine Ls i).toLine2D.eval p = 0 ∧
        (|lX| < D.xm → lX ≤ p 0) ∧ (|rX| < D.xm → p 0 ≤ rX) := by
    intro lX rX
    have hTF' := hTF
    simp only [mem_halfPlaneData_toSet] at hTF'
    by_cases hl : |lX| < D.xm <;> by_cases hr : |rX| < D.xm
    · simp only [hl, hr, decide_true, ↓reduceIte, eval_bind, eval_gNeg, eval_pure,
        mem_convexRegionData_toSet, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, true_implies]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨hTF'.1 ⟨h3, h4⟩, by linarith, by linarith⟩
      · rintro ⟨h0, h1, h2⟩; obtain ⟨h3, h4⟩ := hTF'.2 h0
        exact ⟨by linarith, by linarith, h3, h4⟩
    · simp only [hl, hr, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, eval_bind,
        eval_gNeg, eval_pure, mem_convexRegionData_toSet, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, forall_eq, true_implies, false_implies, and_true]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨hTF'.1 ⟨h2, h3⟩, by linarith⟩
      · rintro ⟨h0, h1⟩; obtain ⟨h2, h3⟩ := hTF'.2 h0; exact ⟨by linarith, h2, h3⟩
    · simp only [hl, hr, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, eval_bind,
        eval_pure, mem_convexRegionData_toSet, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, true_implies, false_implies, true_and]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨hTF'.1 ⟨h2, h3⟩, by linarith⟩
      · rintro ⟨h0, h1⟩; obtain ⟨h2, h3⟩ := hTF'.2 h0; exact ⟨by linarith, h2, h3⟩
    · simp only [hl, hr, decide_false, Bool.false_eq_true, ↓reduceIte, eval_bind, eval_pure,
        mem_convexRegionData_toSet, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, false_implies, and_true]
      exact hTF'
  by_cases hlt : (D.hedges[h]!).origX < (D.hedges[h]!).dstX
  · simp only [hlt, decide_true, ↓reduceIte]
    rw [min_eq_left hlt.le, max_eq_right hlt.le]
    exact hstep (D.hedges[h]!).origX (D.hedges[h]!).dstX
  · have hle : (D.hedges[h]!).dstX ≤ (D.hedges[h]!).origX := not_lt.1 hlt
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [min_eq_right hle, max_eq_left hle]
    exact hstep (D.hedges[h]!).dstX (D.hedges[h]!).origX

/-- Every point in `edgeToRegionM` lies on `Ls[i]` and in the unbounded closed cell of face `f`. -/
theorem eval_edgeToRegionM_sound {Ls : List NonVerticalLine} {D : LineArrDCEL ℝ}
    {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign)
    {f : ℕ} (hf : f < D.faces.size) {h : ℕ} (hh : h ∈ D.faces[f]!)
    {i : ℕ} (hi : i < Ls.length) (hsu : (D.hedges[h]!).supp = .arrLine i) {p : Pt}
    (hp : p ∈ ((edgeToRegionM (Ls.map NonVerticalLine.toData).toArray D i h).eval
      realGeomOracle).toSet) :
    (getLine Ls i).toLine2D.eval p = 0 ∧
    ∀ j, j < Ls.length → lineSatClosed (faceSign f j) (getLine Ls j).toLine2D p := by
  have hfv := hV.face_valid f hf
  set e := D.hedges[h]!
  obtain ⟨hp_on, hp_min, hp_max⟩ := (mem_edgeToRegionM_iff hi p).1 hp
  have heg := hfv.edge_geom h hh
  have heO_on : (getLine Ls i).toLine2D.eval e.origPt = 0 := by
    have := heg.2.1; rw [hsu] at this; exact this
  have heD_on : (getLine Ls i).toLine2D.eval e.dstPt = 0 := by
    have := heg.2.2.1; rw [hsu] at this; exact this
  have hO_cl := heg.2.2.2.1
  have hD_cl := heg.2.2.2.2
  refine ⟨hp_on, fun j hj ↦ ?_⟩
  by_cases hji : j = i
  · subst hji; simp [lineSatClosed_iff_eval, hp_on]
  by_contra hbad
  have hmid_sat : lineSat (faceSign f j) (getLine Ls j).toLine2D e.midPt :=
    hfv.edge_facet h hh (.arrLine j) hj (by rw [hsu]; intro h1; cases h1; exact hji rfl)
  have hmid_on : (getLine Ls i).toLine2D.eval e.midPt = 0 := by
    have hmc : e.midPt = (1 - (1 / 2 : ℝ)) • e.origPt + (1 / 2 : ℝ) • e.dstPt := by
      apply pt_ext <;> simp [HalfEdge.midPt_eq, HalfEdge.origPt_eq, HalfEdge.dstPt_eq] <;> ring
    rw [hmc, Line2D.eval_affine_comb, heO_on, heD_on]; ring
  have hslope_ne : (getLine Ls i).slope ≠ (getLine Ls j).slope := by
    intro hseq
    have hconst : (getLine Ls j).toLine2D.eval p = (getLine Ls j).toLine2D.eval e.midPt := by
      simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
        Line2D.eval_coords] at hp_on hmid_on ⊢
      rw [← hseq]; linarith
    rw [lineSat_iff_eval] at hmid_sat; rw [lineSatClosed_iff_eval, hconst] at hbad
    split_ifs at hmid_sat hbad <;> linarith
  set ℓi := getLine Ls i; set ℓj := getLine Ls j
  set xc := (ℓj.intercept - ℓi.intercept) / (ℓi.slope - ℓj.slope)
  have hsub_ne : ℓi.slope - ℓj.slope ≠ 0 := sub_ne_zero.2 hslope_ne
  have hxc_lt : |xc| < D.xm := by
    have hi_mem : ℓi ∈ Ls := by
      rw [show ℓi = Ls[i] from getLine_eq_getElem hi]; exact List.getElem_mem hi
    have hj_mem : ℓj ∈ Ls := by
      rw [show ℓj = Ls[j] from getLine_eq_getElem hj]; exact List.getElem_mem hj
    exact hV.hbbox.2.2.1 ℓi hi_mem ℓj hj_mem hslope_ne
  have hev_on : ∀ r : Pt, ℓi.toLine2D.eval r = 0 →
      ℓj.toLine2D.eval r = -(ℓi.slope - ℓj.slope) * (r 0 - xc) := by
    intro r hr
    simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
      Line2D.eval_coords] at hr ⊢
    dsimp only [xc]; field_simp [hsub_ne]; linarith
  have hsq : 0 < (ℓi.slope - ℓj.slope) ^ 2 := sq_pos_of_ne_zero hsub_ne
  have hprod_neg : (e.midPt 0 - xc) * (p 0 - xc) < 0 := by
    have h1 := hev_on e.midPt hmid_on; have h2 := hev_on p hp_on
    have hmul : ℓj.toLine2D.eval e.midPt * ℓj.toLine2D.eval p < 0 := by
      rw [lineSat_iff_eval] at hmid_sat; rw [lineSatClosed_iff_eval] at hbad
      split_ifs at hmid_sat hbad <;> nlinarith
    rw [h1, h2] at hmul; nlinarith
  have hO_sat : lineSatClosed (faceSign f j) ℓj.toLine2D e.origPt := hO_cl (.arrLine j) hj
  have hD_sat : lineSatClosed (faceSign f j) ℓj.toLine2D e.dstPt := hD_cl (.arrLine j) hj
  have hO_nonneg : 0 ≤ (e.midPt 0 - xc) * (e.origPt 0 - xc) := by
    have h1 := hev_on e.midPt hmid_on; have h2 := hev_on e.origPt heO_on
    have hmul : 0 ≤ ℓj.toLine2D.eval e.midPt * ℓj.toLine2D.eval e.origPt := by
      rw [lineSat_iff_eval] at hmid_sat; rw [lineSatClosed_iff_eval] at hO_sat
      split_ifs at hmid_sat hO_sat <;> nlinarith
    rw [h1, h2] at hmul; nlinarith
  have hD_nonneg : 0 ≤ (e.midPt 0 - xc) * (e.dstPt 0 - xc) := by
    have h1 := hev_on e.midPt hmid_on; have h2 := hev_on e.dstPt heD_on
    have hmul : 0 ≤ ℓj.toLine2D.eval e.midPt * ℓj.toLine2D.eval e.dstPt := by
      rw [lineSat_iff_eval] at hmid_sat; rw [lineSatClosed_iff_eval] at hD_sat
      split_ifs at hmid_sat hD_sat <;> nlinarith
    rw [h1, h2] at hmul; nlinarith
  have hmidX : e.midPt 0 = (e.origX + e.dstX) / 2 := by simp [HalfEdge.midPt_eq]
  have hOX : e.origPt 0 = e.origX := by simp [HalfEdge.origPt_eq]
  have hDX : e.dstPt 0 = e.dstX := by simp [HalfEdge.dstPt_eq]
  rw [hmidX] at hprod_neg hO_nonneg hD_nonneg
  rw [hOX] at hO_nonneg; rw [hDX] at hD_nonneg
  rcases lt_or_gt_of_ne (show (e.origX + e.dstX) / 2 - xc ≠ 0 by
    intro h0; rw [h0, zero_mul] at hprod_neg; exact lt_irrefl _ hprod_neg) with hlt | hgt
  · have hp_gt : xc < p 0 := by nlinarith
    have hmax_le : max e.origX e.dstX ≤ xc := max_le (by nlinarith) (by nlinarith)
    have hmid_gt : -D.xm < (e.origX + e.dstX) / 2 := by
      have := hfv.edge_facet h hh .boxLeft trivial (by rw [hsu]; intro h1; cases h1)
      simp only [lineSat_iff_eval, suppSign_boxLeft, EdgeSupport.toLine_boxLeft, Line2D.eval_coords,
        Line2D.vertical_a, Line2D.vertical_b, Line2D.vertical_c, ↓reduceIte,
              zero_mul, add_zero] at this
      have hmidX' : (D.hedges[h]!).midPt 0 = (e.origX + e.dstX) / 2 := hmidX
      linarith
    have hmax_abs : |max e.origX e.dstX| < D.xm := by
      rw [abs_lt]; rcases abs_lt.1 hxc_lt with ⟨_, hxu⟩
      have hge : (e.origX + e.dstX) / 2 ≤ max e.origX e.dstX := by
        rcases le_total e.origX e.dstX with h1 | h1
        · rw [max_eq_right h1]; linarith
        · rw [max_eq_left h1]; linarith
      exact ⟨by linarith, lt_of_le_of_lt hmax_le hxu⟩
    linarith [hp_max hmax_abs]
  · have hp_lt : p 0 < xc := by nlinarith
    have hmin_ge : xc ≤ min e.origX e.dstX := le_min (by nlinarith) (by nlinarith)
    have hmid_lt : (e.origX + e.dstX) / 2 < D.xm := by
      have := hfv.edge_facet h hh .boxRight trivial (by rw [hsu]; intro h1; cases h1)
      simp only [lineSat_iff_eval, suppSign_boxRight, EdgeSupport.toLine_boxRight,
          Line2D.eval_coords, Line2D.vertical_a, Line2D.vertical_b, Line2D.vertical_c,
              Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero] at this
      have hmidX' : (D.hedges[h]!).midPt 0 = (e.origX + e.dstX) / 2 := hmidX
      linarith
    have hmin_abs : |min e.origX e.dstX| < D.xm := by
      rw [abs_lt]; rcases abs_lt.1 hxc_lt with ⟨hxl, _⟩
      have hle : min e.origX e.dstX ≤ (e.origX + e.dstX) / 2 := by
        rcases le_total e.origX e.dstX with h1 | h1
        · rw [min_eq_left h1]; linarith
        · rw [min_eq_right h1]; linarith
      exact ⟨lt_of_lt_of_le hxl hmin_ge, by linarith⟩
    linarith [hp_min hmin_abs]

/-- **Completeness of `edgeToRegionM`**: any point `p ∈ ℝ²` lying on `Ls[i]` and strictly matching
`faceSign f` on all `j ≠ i` lies in `edgeToRegionM` for the arrangement edge `h` of `f` on `Ls[i]`.
-/
theorem eval_edgeToRegionM_complete {Ls : List NonVerticalLine} {D : LineArrDCEL ℝ}
    {faceSign : ℕ → ℕ → Bool} (hV : ValidDCEL Ls Ls.length D faceSign)
    {f : ℕ} (hf : f < D.faces.size) {h : ℕ} (hh : h ∈ D.faces[f]!)
    {i : ℕ} (hi : i < Ls.length) (hsu : (D.hedges[h]!).supp = .arrLine i) {p : Pt}
    (hp_on : (getLine Ls i).toLine2D.eval p = 0)
    (hp_sat : ∀ j, j < Ls.length → j ≠ i → lineSat (faceSign f j) (getLine Ls j).toLine2D p) :
    p ∈ ((edgeToRegionM (Ls.map NonVerticalLine.toData).toArray D i h).eval
      realGeomOracle).toSet := by
  rw [mem_edgeToRegionM_iff hi p]
  have hfv := hV.face_valid f hf
  set e := D.hedges[h]!
  have hend_line : ∀ v : Pt, (v = e.origPt ∨ v = e.dstPt) → |v 0| < D.xm →
      ∃ j, j < Ls.length ∧ j ≠ i ∧ (getLine Ls j).toLine2D.eval v = 0 := by
    intro v hv hvx
    obtain ⟨idx, hidx, hget_h⟩ := List.mem_iff_getElem.1 hh
    have hlen2 : 2 ≤ (D.faces[f]!).length := face_cyc_length_ge_two hfv
    have hvy : |v 1| < D.ym := by
      have hv_on : (getLine Ls i).toLine2D.eval v = 0 := by
        rcases hv with rfl | rfl
        · have := (hfv.edge_geom h hh).2.1; rw [hsu] at this; exact this
        · have := (hfv.edge_geom h hh).2.2.1; rw [hsu] at this; exact this
      have hvy_eq : v 1 = (getLine Ls i).eval (v 0) := by
        simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
          NonVerticalLine.toLine2D_c, Line2D.eval_coords] at hv_on
        simp only [NonVerticalLine.eval_coords]; linarith
      rw [hvy_eq]
      exact bbox_abs_eval_lt hV.hbbox
        (by rw [getLine_eq_getElem hi]; exact List.getElem_mem hi) hvx.le
    have hex_adj : ∃ hAdj ∈ D.faces[f]!, (D.hedges[hAdj]!).supp ≠ .arrLine i ∧
        ((D.hedges[hAdj]!).supp.toLine Ls D.xm D.ym).eval v = 0 := by
      rcases hv with rfl | rfl
      · set pIdx := (idx + (D.faces[f]!).length - 1) % (D.faces[f]!).length
        have hpIdx : pIdx < (D.faces[f]!).length := Nat.mod_lt _ (by omega)
        set hPrev := (D.faces[f]!)[pIdx]
        have hPrev_mem : hPrev ∈ D.faces[f]! := List.getElem_mem hpIdx
        have hstep : (pIdx + 1) % (D.faces[f]!).length = idx := by
          dsimp only [pIdx]
          by_cases hz : idx = 0
          · subst hz
            have hlt : (D.faces[f]!).length - 1 < (D.faces[f]!).length := by omega
            rw [zero_add, Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel (by omega), Nat.mod_self]
          · have h1 : idx + (D.faces[f]!).length - 1 = (D.faces[f]!).length + (idx - 1) := by omega
            have hlt1 : idx - 1 < (D.faces[f]!).length := by omega
            rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt1, Nat.sub_add_cancel (by omega),
              Nat.mod_eq_of_lt hidx]
        have hdst : (D.hedges[hPrev]!).dstPt = e.origPt := by
          have hc := hfv.cyc_chain pIdx hpIdx
          rw [hstep, getElem!_pos _ idx hidx, hget_h] at hc; exact hc
        have hne_idx : pIdx ≠ idx := by
          intro heq; have hmod : (idx + 1) % (D.faces[f]!).length = idx := heq ▸ hstep
          by_cases h1 : idx + 1 < (D.faces[f]!).length
          · rw [Nat.mod_eq_of_lt h1] at hmod; omega
          · have hlen_eq : idx + 1 = (D.faces[f]!).length := by omega
            rw [hlen_eq, Nat.mod_self] at hmod; omega
        have hsu_ne : (D.hedges[hPrev]!).supp ≠ .arrLine i := by
          intro h1
          have hget_su : (D.hedges[(D.faces[f]!)[idx]]!).supp = .arrLine i := by
            rw [hget_h]; exact hsu
          have := (List.Nodup.getElem_inj_iff hfv.supp_nodup).1
            (by simp only [List.getElem_map]; exact h1.trans hget_su.symm :
              ((D.faces[f]!).map fun x ↦ (D.hedges[x]!).supp)[pIdx]'(by simp [hpIdx]) =
              ((D.faces[f]!).map fun x ↦ (D.hedges[x]!).supp)[idx]'(by simp [hidx]))
          exact hne_idx this
        exact ⟨hPrev, hPrev_mem, hsu_ne, hdst ▸ (hfv.edge_geom hPrev hPrev_mem).2.2.1⟩
      · set nIdx := (idx + 1) % (D.faces[f]!).length
        have hnIdx : nIdx < (D.faces[f]!).length := Nat.mod_lt _ (by omega)
        set hNext := (D.faces[f]!)[nIdx]
        have hNext_mem : hNext ∈ D.faces[f]! := List.getElem_mem hnIdx
        have horig : (D.hedges[hNext]!).origPt = e.dstPt := by
          have hc := hfv.cyc_chain idx hidx
          rw [getElem!_pos _ nIdx hnIdx, hget_h] at hc; exact hc.symm
        have hne_idx : nIdx ≠ idx := by
          intro heq; dsimp only [nIdx] at heq
          by_cases h1 : idx + 1 < (D.faces[f]!).length
          · rw [Nat.mod_eq_of_lt h1] at heq; omega
          · have : idx + 1 = (D.faces[f]!).length := by omega
            rw [this, Nat.mod_self] at heq; omega
        have hsu_ne : (D.hedges[hNext]!).supp ≠ .arrLine i := by
          intro h1
          have hget_su : (D.hedges[(D.faces[f]!)[idx]]!).supp = .arrLine i := by
            rw [hget_h]; exact hsu
          have := (List.Nodup.getElem_inj_iff hfv.supp_nodup).1
            (by simp only [List.getElem_map]; exact h1.trans hget_su.symm :
              ((D.faces[f]!).map fun x ↦ (D.hedges[x]!).supp)[nIdx]'(by simp [hnIdx]) =
              ((D.faces[f]!).map fun x ↦ (D.hedges[x]!).supp)[idx]'(by simp [hidx]))
          exact hne_idx this
        exact ⟨hNext, hNext_mem, hsu_ne, horig ▸ (hfv.edge_geom hNext hNext_mem).2.1⟩
    obtain ⟨hAdj, hAdj_mem, hsu_ne, hAdj_on⟩ := hex_adj
    cases hsuA : (D.hedges[hAdj]!).supp with
    | arrLine j =>
      have hj : j < Ls.length := by
        have := (hfv.supp_valid hAdj hAdj_mem).1; rw [hsuA] at this; exact this
      have hjne : j ≠ i := fun h1 ↦ hsu_ne (hsuA.trans (by rw [h1]))
      rw [hsuA] at hAdj_on
      exact ⟨j, hj, hjne, hAdj_on⟩
    | boxLeft =>
      rw [hsuA] at hAdj_on
      simp [Line2D.eval_coords] at hAdj_on
      linarith [(abs_lt.1 hvx).1]
    | boxRight =>
      rw [hsuA] at hAdj_on
      simp [Line2D.eval_coords] at hAdj_on
      linarith [(abs_lt.1 hvx).2]
    | boxBottom =>
      rw [hsuA] at hAdj_on
      simp [Line2D.eval_coords] at hAdj_on
      linarith [(abs_lt.1 hvy).1]
    | boxTop =>
      rw [hsuA] at hAdj_on
      simp [Line2D.eval_coords] at hAdj_on
      linarith [(abs_lt.1 hvy).2]
  have hmid_on : (getLine Ls i).toLine2D.eval e.midPt = 0 := by
    have hmc : e.midPt = (1 - (1 / 2 : ℝ)) • e.origPt + (1 / 2 : ℝ) • e.dstPt := by
      apply pt_ext <;> simp [HalfEdge.midPt_eq, HalfEdge.origPt_eq, HalfEdge.dstPt_eq] <;> ring
    have hO : (getLine Ls i).toLine2D.eval e.origPt = 0 := by
      have := (hfv.edge_geom h hh).2.1; rw [hsu] at this; exact this
    have hD : (getLine Ls i).toLine2D.eval e.dstPt = 0 := by
      have := (hfv.edge_geom h hh).2.2.1; rw [hsu] at this; exact this
    rw [hmc, Line2D.eval_affine_comb, hO, hD]; ring
  have hmid_x : e.midPt 0 = (e.origX + e.dstX) / 2 := by simp [HalfEdge.midPt_eq]
  have hne_x : e.origX ≠ e.dstX := by
    intro heq
    apply (hfv.edge_geom h hh).1
    have hO : (getLine Ls i).toLine2D.eval e.origPt = 0 := by
      have := (hfv.edge_geom h hh).2.1; rw [hsu] at this; exact this
    have hD : (getLine Ls i).toLine2D.eval e.dstPt = 0 := by
      have := (hfv.edge_geom h hh).2.2.1; rw [hsu] at this; exact this
    simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
      Line2D.eval_coords, HalfEdge.origPt_eq, HalfEdge.dstPt_eq, mkPt_zero, mkPt_one] at hO hD
    apply pt_ext <;> simp only [HalfEdge.origPt_eq, HalfEdge.dstPt_eq, mkPt_zero, mkPt_one]
    · exact heq
    · dsimp only [e] at heq hO hD; rw [heq] at hO; linarith
  have hno_between : ∀ v : Pt, (v = e.origPt ∨ v = e.dstPt) → |v 0| < D.xm →
      ¬((p 0 - v 0) * (e.midPt 0 - v 0) < 0) := by
    intro v hv hvx hneg
    obtain ⟨j, hj, hjne, hv_on⟩ := hend_line v hv hvx
    have hvi : (getLine Ls i).toLine2D.eval v = 0 := by
      rcases hv with rfl | rfl
      · have := (hfv.edge_geom h hh).2.1; rw [hsu] at this; exact this
      · have := (hfv.edge_geom h hh).2.2.1; rw [hsu] at this; exact this
    have hms : lineSat (faceSign f j) (getLine Ls j).toLine2D e.midPt :=
      hfv.edge_facet h hh (.arrLine j) hj (by rw [hsu]; intro h1; cases h1; exact hjne rfl)
    have hps := hp_sat j hj hjne
    have hslope_ne : (getLine Ls i).slope ≠ (getLine Ls j).slope := by
      intro hseq
      have : (getLine Ls j).toLine2D.eval e.midPt = (getLine Ls j).toLine2D.eval v := by
        simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
          NonVerticalLine.toLine2D_c, Line2D.eval_coords] at hmid_on hvi ⊢; rw [← hseq]; linarith
      rw [hv_on] at this; rw [lineSat_iff_eval, this] at hms; split_ifs at hms <;> linarith
    have hev_v : ∀ r : Pt, (getLine Ls i).toLine2D.eval r = 0 →
        (getLine Ls j).toLine2D.eval r =
          -((getLine Ls i).slope - (getLine Ls j).slope) * (r 0 - v 0) := by
      intro r hr
      simp only [NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c,
        Line2D.eval_coords] at hr hvi hv_on ⊢; linarith
    have hprod : (getLine Ls j).toLine2D.eval p * (getLine Ls j).toLine2D.eval e.midPt < 0 := by
      rw [hev_v p hp_on, hev_v e.midPt hmid_on]
      have hsq : 0 < ((getLine Ls i).slope - (getLine Ls j).slope) ^ 2 :=
        sq_pos_of_ne_zero (sub_ne_zero.2 hslope_ne)
      nlinarith
    rw [lineSat_iff_eval] at hms hps; split_ifs at hms hps <;> nlinarith
  refine ⟨hp_on, fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hbad; push Not at hbad
    rcases lt_or_gt_of_ne hne_x with h1 | h1
    · rw [min_eq_left h1.le] at hlt hbad
      apply hno_between e.origPt (Or.inl rfl) (by simpa [HalfEdge.origPt_eq] using hlt)
      simp only [HalfEdge.origPt_eq, mkPt_zero, hmid_x]; nlinarith
    · rw [min_eq_right h1.le] at hlt hbad
      apply hno_between e.dstPt (Or.inr rfl) (by simpa [HalfEdge.dstPt_eq] using hlt)
      simp only [HalfEdge.dstPt_eq, mkPt_zero, hmid_x]; nlinarith
  · by_contra hbad; push Not at hbad
    rcases lt_or_gt_of_ne hne_x with h1 | h1
    · rw [max_eq_right h1.le] at hlt hbad
      apply hno_between e.dstPt (Or.inr rfl) (by simpa [HalfEdge.dstPt_eq] using hlt)
      simp only [HalfEdge.dstPt_eq, mkPt_zero, hmid_x]; nlinarith
    · rw [max_eq_left h1.le] at hlt hbad
      apply hno_between e.origPt (Or.inl rfl) (by simpa [HalfEdge.origPt_eq] using hlt)
      simp only [HalfEdge.origPt_eq, mkPt_zero, hmid_x]; nlinarith

end Papers.arxiv_2604_23330

end
