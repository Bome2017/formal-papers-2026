module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grittin Nuntasombat, Nattawut Phetmak,
   Jittat Fakcharoenphol, "Robust Bichromatic Classification in 3D Using Planes and Slices",
   arXiv:2607.19754, https://arxiv.org/abs/2607.19754, DOI:
   https://doi.org/10.1109/ECTI-CON64996.2025.11100624. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19754.PencilBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Linear-Time Pencil Sweep Engine for Theorem 3.6

This module implements the linear-time grouped event scan along pre-sorted pencils and proves
Theorem 3.6 of Nuntasombat, Phetmak, and Fakcharoenphol, *Robust Bichromatic Classification in 3D
Using Planes and Slices* (`arXiv:2607.19754`, Section 3.3, `main.tex:769-782`), unconditionally
for arbitrary finite nodup point sets `R, B ⊆ ℝ³` with no general-position assumptions.

## Main definitions

- `solveWedgeT`: step-counted `TimeM ℕ` algorithm returning an optimal `WedgeClassifier`.
- `solveDiwedgeT`: step-counted `TimeM ℕ` algorithm returning an optimal `DiwedgeClassifier`.

## Main results

- `theorem_3_6_wedge`: `solveWedgeT` returns an `IsOptimalClassifier WedgeClassifier.region` in
  `O(n⁶)` Real-RAM ticks (`main.tex:779-781`).
- `theorem_3_6_diwedge`: `solveDiwedgeT` returns an `IsOptimalClassifier DiwedgeClassifier.region`
  in `O(n⁶)` Real-RAM ticks (`main.tex:779-781`).
-/

public section

namespace Papers.arxiv_2607_19754

open Cslib.Algorithms.Lean

/-! ## Signed-Integer Outlier Counters and Per-Point Contributions -/

/-- 4-tuple of signed integer outlier counters `(kR_pos, kB_pos, kR_neg, kB_neg)`. -/
private abbrev QuadInt := ℤ × ℤ × ℤ × ℤ

private def qAdd (a b : QuadInt) : QuadInt :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

private def qSub (a b : QuadInt) : QuadInt :=
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2.1 - b.2.2.1, a.2.2.2 - b.2.2.2)

private theorem qAdd_comm (a b : QuadInt) : qAdd a b = qAdd b a := by
  rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
  simp only [qAdd, Prod.mk.injEq]; omega

private theorem qAdd_assoc (a b c : QuadInt) : qAdd (qAdd a b) c = qAdd a (qAdd b c) := by
  rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩; rcases c with ⟨c1, c2, c3, c4⟩
  simp only [qAdd, Prod.mk.injEq]; omega

private theorem qAdd_zero (a : QuadInt) : qAdd a (0, 0, 0, 0) = a := by
  rcases a with ⟨a1, a2, a3, a4⟩; simp [qAdd]

private theorem qZero_add (a : QuadInt) : qAdd (0, 0, 0, 0) a = a := by
  rcases a with ⟨a1, a2, a3, a4⟩; simp [qAdd]

private def qSum {α : Type} (f : α → QuadInt) : List α → QuadInt
  | [] => (0, 0, 0, 0)
  | x :: xs => qAdd (f x) (qSum f xs)

private theorem qSum_append {α : Type} (f : α → QuadInt) (xs ys : List α) :
    qSum f (xs ++ ys) = qAdd (qSum f xs) (qSum f ys) := by
  induction xs with
  | nil => simp [qSum, qZero_add]
  | cons x xs ih => simp [qSum, ih, qAdd_assoc]

private theorem qSum_perm {α : Type} (f : α → QuadInt) {xs ys : List α} (h : xs.Perm ys) :
    qSum f xs = qSum f ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [qSum, ih]
  | swap x y l => simp only [qSum, ← qAdd_assoc, qAdd_comm (f y) (f x)]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem foldl_qAdd_eq_qSum {α : Type} (f : α → QuadInt) (xs : List α) (init : QuadInt) :
    xs.foldl (fun cur x ↦ qAdd cur (f x)) init = qAdd init (qSum f xs) := by
  induction xs generalizing init with
  | nil => simp [qSum, qAdd_zero]
  | cons x xs ih => simp only [List.foldl_cons, ih, qSum, qAdd_assoc]

private theorem qAdd_sub_foldl {α : Type} (f g : α → QuadInt) (xs : List α) (acc : QuadInt) :
    xs.foldl (fun cur x ↦ qAdd (qSub cur (f x)) (g x)) acc =
      qAdd (qSub acc (qSum f xs)) (qSum g xs) := by
  induction xs generalizing acc with
  | nil => rcases acc with ⟨a1, a2, a3, a4⟩; simp [qSum, qAdd, qSub]
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, qSum]
    rcases acc with ⟨a1, a2, a3, a4⟩
    rcases f x with ⟨f1, f2, f3, f4⟩
    rcases g x with ⟨g1, g2, g3, g4⟩
    rcases qSum f xs with ⟨sf1, sf2, sf3, sf4⟩
    rcases qSum g xs with ⟨sg1, sg2, sg3, sg4⟩
    simp only [qAdd, qSub, Prod.mk.injEq]; omega

/-- Discrete sign `{-1, 0, 1}` of a real number. -/
private noncomputable def rSign (x : ℝ) : ℤ := by
  classical exact if 0 < x then 1 else if x < 0 then -1 else 0

private theorem rSign_pos_iff (x : ℝ) : 0 < rSign x ↔ 0 < x := by
  classical unfold rSign; split_ifs with h1 h2
  · simp [h1]
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

private theorem rSign_neg_iff (x : ℝ) : rSign x < 0 ↔ x < 0 := by
  classical unfold rSign; split_ifs with h1 h2
  · constructor <;> intro h <;> linarith
  · simp [h2]
  · constructor <;> intro h <;> linarith

private theorem rSign_nonneg_iff (x : ℝ) : 0 ≤ rSign x ↔ 0 ≤ x := by
  classical unfold rSign; split_ifs with h1 h2
  · constructor <;> intro _ <;> linarith
  · constructor <;> intro h <;> linarith
  · push Not at h1 h2; constructor <;> intro _ <;> linarith

private theorem rSign_nonpos_iff (x : ℝ) : rSign x ≤ 0 ↔ x ≤ 0 := by
  classical unfold rSign; split_ifs with h1 h2
  · constructor <;> intro h <;> linarith
  · constructor <;> intro _ <;> linarith
  · push Not at h1 h2; constructor <;> intro _ <;> linarith

/-- Single-point contribution to `(kR_pos, kB_pos, kR_neg, kB_neg)` for wedge or diwedge with
fixed second plane `h₂` and sign `sgn` of `⟪n₁, q - p₁⟫`. -/
private noncomputable def ptContrib (isDiwedge : Bool) (h₂ : Plane3)
    (isRed : Bool) (q : Point3) (sgn : ℤ) : QuadInt := by
  classical
  let v2 := inner ℝ h₂.normal q
  let d2 := h₂.offset
  exact
    if isRed then
      let rPos : ℤ :=
        if isDiwedge then
          if (d2 < v2 ∧ 0 < sgn) ∨ (v2 < d2 ∧ sgn < 0) then 1 else 0
        else
          if d2 < v2 ∧ 0 < sgn then 1 else 0
      let rNeg : ℤ :=
        if isDiwedge then
          if (d2 < v2 ∧ sgn < 0) ∨ (v2 < d2 ∧ 0 < sgn) then 1 else 0
        else
          if d2 < v2 ∧ sgn < 0 then 1 else 0
      (rPos, 0, rNeg, 0)
    else
      let bPos : ℤ :=
        if isDiwedge then
          if ¬ ((d2 ≤ v2 ∧ 0 ≤ sgn) ∨ (v2 ≤ d2 ∧ sgn ≤ 0)) then 1 else 0
        else
          if ¬ (d2 ≤ v2 ∧ 0 ≤ sgn) then 1 else 0
      let bNeg : ℤ :=
        if isDiwedge then
          if ¬ ((d2 ≤ v2 ∧ sgn ≤ 0) ∨ (v2 ≤ d2 ∧ 0 ≤ sgn)) then 1 else 0
        else
          if ¬ (d2 ≤ v2 ∧ sgn ≤ 0) then 1 else 0
      (0, bPos, 0, bNeg)

private theorem qSum_ptContrib_wedge {R B : List Point3} (hR : R.Nodup) (hB : B.Nodup)
    (h₁ h₂ : Plane3) :
    let pts := R.map (fun r ↦ (true, r)) ++ B.map (fun b ↦ (false, b))
    qSum (fun pq ↦ ptContrib false h₂ pq.1 pq.2 (rSign (inner ℝ h₁.normal pq.2 - h₁.offset))) pts =
      ((redOutliers R.toFinset (WedgeClassifier.mk h₁ h₂).region : ℤ),
       (blueOutliers B.toFinset (WedgeClassifier.mk h₁ h₂).region : ℤ),
       (redOutliers R.toFinset (WedgeClassifier.mk h₁.neg h₂).region : ℤ),
       (blueOutliers B.toFinset (WedgeClassifier.mk h₁.neg h₂).region : ℤ)) := by
  classical
  have hred : ∀ (xs : List Point3),
      qSum (fun r ↦ ptContrib false h₂ true r (rSign (inner ℝ h₁.normal r - h₁.offset))) xs =
        ((xs.countP (fun r ↦ decide (h₁.offset < inner ℝ h₁.normal r ∧
            h₂.offset < inner ℝ h₂.normal r)) : ℤ),
         0,
         (xs.countP (fun r ↦ decide (h₁.neg.offset < inner ℝ h₁.neg.normal r ∧
            h₂.offset < inner ℝ h₂.normal r)) : ℤ),
         0) := by
    intro xs
    induction xs with
    | nil => simp [qSum]
    | cons x xs ih =>
      rw [qSum, ih]
      simp only [ptContrib, ↓reduceIte, Bool.false_eq_true, qAdd, List.countP_cons,
        rSign_pos_iff, rSign_neg_iff, Plane3.neg_offset, Plane3.neg_normal, inner_neg_left,
        sub_pos, sub_neg, neg_lt_neg_iff, Prod.mk.injEq, add_zero, and_true, true_and]
      constructor
      · by_cases h1 : h₂.offset < inner ℝ h₂.normal x ∧ h₁.offset < inner ℝ h₁.normal x
        · simp [h1, add_comm]
        · have h1' : ¬ (h₁.offset < inner ℝ h₁.normal x ∧ h₂.offset < inner ℝ h₂.normal x) :=
            fun h ↦ h1 ⟨h.2, h.1⟩
          simp [h1, h1']
      · by_cases h2 : h₂.offset < inner ℝ h₂.normal x ∧ inner ℝ h₁.normal x < h₁.offset
        · simp [h2, add_comm]
        · have h2' : ¬ (inner ℝ h₁.normal x < h₁.offset ∧ h₂.offset < inner ℝ h₂.normal x) :=
            fun h ↦ h2 ⟨h.2, h.1⟩
          simp [h2, h2']
  have hblue : ∀ (xs : List Point3),
      qSum (fun b ↦ ptContrib false h₂ false b (rSign (inner ℝ h₁.normal b - h₁.offset))) xs =
        (0,
         (xs.countP (fun b ↦ decide (¬ (h₁.offset ≤ inner ℝ h₁.normal b ∧
            h₂.offset ≤ inner ℝ h₂.normal b))) : ℤ),
         0,
         (xs.countP (fun b ↦ decide (¬ (h₁.neg.offset ≤ inner ℝ h₁.neg.normal b ∧
            h₂.offset ≤ inner ℝ h₂.normal b))) : ℤ)) := by
    intro xs
    induction xs with
    | nil => simp [qSum]
    | cons x xs ih =>
      rw [qSum, ih]
      simp only [ptContrib, Bool.false_eq_true, ↓reduceIte, qAdd, List.countP_cons,
        rSign_nonneg_iff, rSign_nonpos_iff, Plane3.neg_offset, Plane3.neg_normal, inner_neg_left,
        sub_nonneg, sub_nonpos, neg_le_neg_iff, Prod.mk.injEq, add_zero, true_and]
      constructor
      · by_cases h1 : h₂.offset ≤ inner ℝ h₂.normal x ∧ h₁.offset ≤ inner ℝ h₁.normal x
        · simp [h1]
        · have h1' : ¬ (h₁.offset ≤ inner ℝ h₁.normal x ∧ h₂.offset ≤ inner ℝ h₂.normal x) :=
            fun h ↦ h1 ⟨h.2, h.1⟩
          simp [h1, h1', add_comm]
      · by_cases h2 : h₂.offset ≤ inner ℝ h₂.normal x ∧ inner ℝ h₁.normal x ≤ h₁.offset
        · simp [h2]
        · have h2' : ¬ (inner ℝ h₁.normal x ≤ h₁.offset ∧ h₂.offset ≤ inner ℝ h₂.normal x) :=
            fun h ↦ h2 ⟨h.2, h.1⟩
          simp [h2, h2', add_comm]
  have hmap : ∀ {α β : Type} (g : α → β) (f : β → QuadInt) (xs : List α),
      qSum f (xs.map g) = qSum (fun a ↦ f (g a)) xs := by
    intro α β g f xs; induction xs with
    | nil => rfl
    | cons x xs ih => simp [qSum, ih]
  dsimp only
  rw [qSum_append, hmap, hmap, hred R, hblue B]
  simp only [qAdd, add_zero, zero_add, Prod.mk.injEq]
  refine ⟨congr_arg Nat.cast ?_, congr_arg Nat.cast ?_,
    congr_arg Nat.cast ?_, congr_arg Nat.cast ?_⟩
  · symm; apply redOutliers_toFinset_eq_countP hR; intro r _
    rw [decide_eq_true_eq, WedgeClassifier.interior_region]; simp
  · symm; apply blueOutliers_toFinset_eq_countP hB; intro b _
    rw [decide_eq_true_eq, WedgeClassifier.mem_region]
  · symm; apply redOutliers_toFinset_eq_countP hR; intro r _
    rw [decide_eq_true_eq, WedgeClassifier.interior_region]; simp
  · symm; apply blueOutliers_toFinset_eq_countP hB; intro b _
    rw [decide_eq_true_eq, WedgeClassifier.mem_region]

private theorem qSum_ptContrib_diwedge (R B : List Point3) (h₁ h₂ : Plane3) :
    let pts := R.map (fun r ↦ (true, r)) ++ B.map (fun b ↦ (false, b))
    qSum (fun pq ↦ ptContrib true h₂ pq.1 pq.2 (rSign (inner ℝ h₁.normal pq.2 - h₁.offset))) pts =
      ((R.countP (fun r ↦ decide (
          (h₁.offset < inner ℝ h₁.normal r ∧ h₂.offset < inner ℝ h₂.normal r) ∨
          (inner ℝ h₁.normal r < h₁.offset ∧ inner ℝ h₂.normal r < h₂.offset))) : ℤ),
       (B.countP (fun b ↦ decide (¬ (
          (h₁.offset ≤ inner ℝ h₁.normal b ∧ h₂.offset ≤ inner ℝ h₂.normal b) ∨
          (inner ℝ h₁.normal b ≤ h₁.offset ∧ inner ℝ h₂.normal b ≤ h₂.offset)))) : ℤ),
       (R.countP (fun r ↦ decide (
          (h₁.neg.offset < inner ℝ h₁.neg.normal r ∧ h₂.offset < inner ℝ h₂.normal r) ∨
          (inner ℝ h₁.neg.normal r < h₁.neg.offset ∧ inner ℝ h₂.normal r < h₂.offset))) : ℤ),
       (B.countP (fun b ↦ decide (¬ (
          (h₁.neg.offset ≤ inner ℝ h₁.neg.normal b ∧ h₂.offset ≤ inner ℝ h₂.normal b) ∨
          (inner ℝ h₁.neg.normal b ≤ h₁.neg.offset ∧ inner ℝ h₂.normal b ≤ h₂.offset)))) : ℤ)) := by
  classical
  have hred : ∀ (xs : List Point3),
      qSum (fun r ↦ ptContrib true h₂ true r (rSign (inner ℝ h₁.normal r - h₁.offset))) xs =
        ((xs.countP (fun r ↦ decide (
            (h₁.offset < inner ℝ h₁.normal r ∧ h₂.offset < inner ℝ h₂.normal r) ∨
            (inner ℝ h₁.normal r < h₁.offset ∧ inner ℝ h₂.normal r < h₂.offset))) : ℤ),
         0,
         (xs.countP (fun r ↦ decide (
            (h₁.neg.offset < inner ℝ h₁.neg.normal r ∧ h₂.offset < inner ℝ h₂.normal r) ∨
            (inner ℝ h₁.neg.normal r < h₁.neg.offset ∧ inner ℝ h₂.normal r < h₂.offset))) : ℤ),
         0) := by
    intro xs
    induction xs with
    | nil => simp [qSum]
    | cons x xs ih =>
      rw [qSum, ih]
      simp only [ptContrib, ↓reduceIte, qAdd, List.countP_cons,
        rSign_pos_iff, rSign_neg_iff, Plane3.neg_offset, Plane3.neg_normal, inner_neg_left,
        sub_pos, sub_neg, neg_lt_neg_iff, Prod.mk.injEq, add_zero, and_true, true_and]
      constructor
      · have heq : ((h₂.offset < inner ℝ h₂.normal x ∧ h₁.offset < inner ℝ h₁.normal x) ∨
            (inner ℝ h₂.normal x < h₂.offset ∧ inner ℝ h₁.normal x < h₁.offset)) ↔
            ((h₁.offset < inner ℝ h₁.normal x ∧ h₂.offset < inner ℝ h₂.normal x) ∨
            (inner ℝ h₁.normal x < h₁.offset ∧ inner ℝ h₂.normal x < h₂.offset)) := by tauto
        by_cases h : (h₁.offset < inner ℝ h₁.normal x ∧ h₂.offset < inner ℝ h₂.normal x) ∨
            (inner ℝ h₁.normal x < h₁.offset ∧ inner ℝ h₂.normal x < h₂.offset)
        · simp [heq.mpr h, h, add_comm]
        · simp [mt heq.mp h, h]
      · have heq : ((h₂.offset < inner ℝ h₂.normal x ∧ inner ℝ h₁.normal x < h₁.offset) ∨
            (inner ℝ h₂.normal x < h₂.offset ∧ h₁.offset < inner ℝ h₁.normal x)) ↔
            ((inner ℝ h₁.normal x < h₁.offset ∧ h₂.offset < inner ℝ h₂.normal x) ∨
            (h₁.offset < inner ℝ h₁.normal x ∧ inner ℝ h₂.normal x < h₂.offset)) := by tauto
        by_cases h : (inner ℝ h₁.normal x < h₁.offset ∧ h₂.offset < inner ℝ h₂.normal x) ∨
            (h₁.offset < inner ℝ h₁.normal x ∧ inner ℝ h₂.normal x < h₂.offset)
        · simp [heq.mpr h, h, add_comm]
        · simp [mt heq.mp h, h]
  have hblue : ∀ (xs : List Point3),
      qSum (fun b ↦ ptContrib true h₂ false b (rSign (inner ℝ h₁.normal b - h₁.offset))) xs =
        (0,
         (xs.countP (fun b ↦ decide (¬ (
            (h₁.offset ≤ inner ℝ h₁.normal b ∧ h₂.offset ≤ inner ℝ h₂.normal b) ∨
            (inner ℝ h₁.normal b ≤ h₁.offset ∧ inner ℝ h₂.normal b ≤ h₂.offset)))) : ℤ),
         0,
         (xs.countP (fun b ↦ decide (¬ (
            (h₁.neg.offset ≤ inner ℝ h₁.neg.normal b ∧ h₂.offset ≤ inner ℝ h₂.normal b) ∨
            (inner ℝ h₁.neg.normal b ≤ h₁.neg.offset ∧
              inner ℝ h₂.normal b ≤ h₂.offset)))) : ℤ)) := by
    intro xs
    induction xs with
    | nil => simp [qSum]
    | cons x xs ih =>
      rw [qSum, ih]
      simp only [ptContrib, Bool.false_eq_true, ↓reduceIte, qAdd, List.countP_cons,
        rSign_nonneg_iff, rSign_nonpos_iff, Plane3.neg_offset, Plane3.neg_normal, inner_neg_left,
        sub_nonneg, sub_nonpos, neg_le_neg_iff, Prod.mk.injEq, add_zero, true_and]
      constructor
      · have heq : ((h₂.offset ≤ inner ℝ h₂.normal x ∧ h₁.offset ≤ inner ℝ h₁.normal x) ∨
            (inner ℝ h₂.normal x ≤ h₂.offset ∧ inner ℝ h₁.normal x ≤ h₁.offset)) ↔
            ((h₁.offset ≤ inner ℝ h₁.normal x ∧ h₂.offset ≤ inner ℝ h₂.normal x) ∨
            (inner ℝ h₁.normal x ≤ h₁.offset ∧ inner ℝ h₂.normal x ≤ h₂.offset)) := by tauto
        by_cases h : (h₁.offset ≤ inner ℝ h₁.normal x ∧ h₂.offset ≤ inner ℝ h₂.normal x) ∨
            (inner ℝ h₁.normal x ≤ h₁.offset ∧ inner ℝ h₂.normal x ≤ h₂.offset)
        · simp [heq.mpr h, h]
        · simp [mt heq.mp h, h, add_comm]
      · have heq : ((h₂.offset ≤ inner ℝ h₂.normal x ∧ inner ℝ h₁.normal x ≤ h₁.offset) ∨
            (inner ℝ h₂.normal x ≤ h₂.offset ∧ h₁.offset ≤ inner ℝ h₁.normal x)) ↔
            ((inner ℝ h₁.normal x ≤ h₁.offset ∧ h₂.offset ≤ inner ℝ h₂.normal x) ∨
            (h₁.offset ≤ inner ℝ h₁.normal x ∧ inner ℝ h₂.normal x ≤ h₂.offset)) := by tauto
        by_cases h : (inner ℝ h₁.normal x ≤ h₁.offset ∧ h₂.offset ≤ inner ℝ h₂.normal x) ∨
            (h₁.offset ≤ inner ℝ h₁.normal x ∧ inner ℝ h₂.normal x ≤ h₂.offset)
        · simp [heq.mpr h, h]
        · simp [mt heq.mp h, h, add_comm]
  have hmap : ∀ {α β : Type} (g : α → β) (f : β → QuadInt) (xs : List α),
      qSum f (xs.map g) = qSum (fun a ↦ f (g a)) xs := by
    intro α β g f xs; induction xs with
    | nil => rfl
    | cons x xs ih => simp [qSum, ih]
  dsimp only
  rw [qSum_append, hmap, hmap, hred R, hblue B]
  simp only [qAdd, add_zero, zero_add]

/-! ## Linear-Time 1D Group Scan along a Pre-Sorted Pencil -/

private noncomputable def spanEqT (t₀ : ℝ) :
    List PencilEvent → TimeM ℕ (List PencilEvent × List PencilEvent)
  | [] => stepT 1 ([], [])
  | e :: es => by
    classical
    exact if e.t = t₀ then do
      TimeM.tick 1
      let p ← spanEqT t₀ es
      pure (e :: p.1, p.2)
    else
      stepT 1 ([], e :: es)

private theorem spanEqT_spec (t₀ : ℝ) (xs : List PencilEvent) :
    let res := (spanEqT t₀ xs).ret
    res.1 ++ res.2 = xs ∧
    (∀ e ∈ res.1, e.t = t₀) ∧
    (∀ e ∈ res.2, xs.Pairwise (fun a b ↦ a.t ≤ b.t) →
      (∀ x ∈ xs, t₀ ≤ x.t) → t₀ < e.t) ∧
    (spanEqT t₀ xs).time ≤ res.1.length + 1 := by
  classical
  induction xs with
  | nil => simp [spanEqT]
  | cons x xs ih =>
    unfold spanEqT
    split_ifs with h
    · simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
        TimeM.time_tick, TimeM.time_pure, add_zero, List.cons_append, List.length_cons]
      refine ⟨congr_arg (x :: ·) ih.1, ?_, ?_, by have := ih.2.2.2; omega⟩
      · intro e he; rcases List.mem_cons.mp he with rfl | he'
        · exact h
        · exact ih.2.1 e he'
      · intro e he hpw hge
        exact ih.2.2.1 e he (List.pairwise_cons.mp hpw).2
          (fun y hy ↦ hge y (List.mem_cons_of_mem x hy))
    · simp only [ret_stepT, time_stepT, List.nil_append, List.length_nil]
      refine ⟨trivial, fun _ h' ↦ by simp at h', ?_, le_rfl⟩
      intro e he hpw hge
      rcases List.mem_cons.mp he with rfl | he'
      · exact lt_of_le_of_ne (hge e List.mem_cons_self) (Ne.symm h)
      · have hle : x.t ≤ e.t := (List.pairwise_cons.mp hpw).1 e he'
        have hx : t₀ < x.t := lt_of_le_of_ne (hge x List.mem_cons_self) (Ne.symm h)
        linarith

private def beforeSgn (bpos : Bool) : ℤ := if bpos then -1 else 1

private def afterSgn (bpos : Bool) : ℤ := if bpos then 1 else -1

private def modeScoreInt (mode : OutlierMode) (kR kB : ℤ) : Option ℕ :=
  match mode with
  | .red => if kB = 0 then some kR.toNat else none
  | .blue => if kR = 0 then some kB.toNat else none
  | .both => some (kR.toNat + kB.toNat)

/-- Update `(bestPlaneOpt, bestScore)` with candidate `h₁` (evaluated against THIS `h₂`). -/
private noncomputable def updateBestPlane (isDiwedge : Bool) (mode : OutlierMode) (h₂ : Plane3)
    (best : Option Plane3 × ℕ) (h₁ : Plane3) (kR kB : ℤ) : Option Plane3 × ℕ :=
  if isDiwedge ∧ sameHalfspaceBool h₁ h₂ then
    best
  else
    match modeScoreInt mode kR kB with
    | none => best
    | some sc => if sc < best.2 then (some h₁, sc) else best

/-- Exact reference evaluation of `h₁` against `(R, B)` and fixed `h₂`. -/
public noncomputable def exactPlaneScore (isDiwedge : Bool) (mode : OutlierMode)
    (R B : List Point3) (h₂ h₁ : Plane3) : Option ℕ := by
  classical
  exact
    if isDiwedge then
      if hne : h₁.closedHalfspace ≠ h₂.closedHalfspace then
        exactRegionScore mode R.toFinset B.toFinset (DiwedgeClassifier.mk h₁ h₂ hne).region
      else none
    else
      exactRegionScore mode R.toFinset B.toFinset (WedgeClassifier.mk h₁ h₂).region

public theorem exactPlaneScore_false (mode : OutlierMode) (R B : List Point3) (h₂ h₁ : Plane3) :
    exactPlaneScore false mode R B h₂ h₁ =
      exactRegionScore mode R.toFinset B.toFinset (WedgeClassifier.mk h₁ h₂).region := by
  classical simp [exactPlaneScore]

public theorem exactPlaneScore_true_of_ne (mode : OutlierMode) (R B : List Point3)
    {h₂ h₁ : Plane3} (hne : h₁.closedHalfspace ≠ h₂.closedHalfspace) :
    exactPlaneScore true mode R B h₂ h₁ =
      exactRegionScore mode R.toFinset B.toFinset (DiwedgeClassifier.mk h₁ h₂ hne).region := by
  classical simp [exactPlaneScore, hne]

public theorem exactPlaneScore_true_eq_some {mode : OutlierMode} {R B : List Point3}
    {h₂ h₁ : Plane3} {s : ℕ} (h : exactPlaneScore true mode R B h₂ h₁ = some s) :
    ∃ hne : h₁.closedHalfspace ≠ h₂.closedHalfspace,
      IsFeasibleFor mode R.toFinset B.toFinset (DiwedgeClassifier.mk h₁ h₂ hne).region ∧
      outlierScore mode R.toFinset B.toFinset (DiwedgeClassifier.mk h₁ h₂ hne).region = s := by
  classical
  unfold exactPlaneScore at h
  simp only [↓reduceIte] at h
  split_ifs at h with hne
  rcases exactRegionScore_eq_some_iff.mp h with ⟨hf, hs⟩
  exact ⟨hne, hf, hs⟩

/-- Linear-time scan over grouped equal-`t` events of a pre-sorted pencil. -/
private noncomputable def scanEventsT (isDiwedge : Bool) (mode : OutlierMode) (h₂ : Plane3)
    (pd : PencilData) :
    QuadInt → (Option Plane3 × ℕ) → List PencilEvent → TimeM ℕ (Option Plane3 × ℕ)
  | _, best, [] => stepT 1 best
  | acc, best, e :: es => do
    TimeM.tick 1
    let spT := spanEqT e.t es
    TimeM.tick spT.time
    let sp := spT.ret
    let grp := e :: sp.1
    let rest := sp.2
    let atT ← foldlT (fun cur x ↦
      stepT 1 (qAdd (qSub cur (ptContrib isDiwedge h₂ x.isRed x.q (beforeSgn x.bpos)))
        (ptContrib isDiwedge h₂ x.isRed x.q 0))) acc grp
    let nextAcc ← foldlT (fun cur x ↦
      stepT 1 (qAdd (qSub cur (ptContrib isDiwedge h₂ x.isRed x.q (beforeSgn x.bpos)))
        (ptContrib isDiwedge h₂ x.isRed x.q (afterSgn x.bpos)))) acc grp
    let nT := pd.u + e.t • pd.v
    let hT : Plane3 := ⟨nT, inner ℝ nT pd.p₁, add_smul_ortho_ne_zero pd.hu pd.huv e.t⟩
    let best1 := updateBestPlane isDiwedge mode h₂ best hT atT.1 atT.2.1
    let best2 := updateBestPlane isDiwedge mode h₂ best1 hT.neg atT.2.2.1 atT.2.2.2
    TimeM.tick 1
    scanEventsT isDiwedge mode h₂ pd nextAcc best2 rest
termination_by _ _ xs => xs.length
decreasing_by
  have hsp : sp.1 ++ sp.2 = es := (spanEqT_spec e.t es).1
  have hlen : sp.1.length + sp.2.length = es.length := by rw [← List.length_append, hsp]
  change sp.2.length < es.length + 1
  omega

private theorem time_scanEventsT_le (isDiwedge : Bool) (mode : OutlierMode) (h₂ : Plane3)
    (pd : PencilData) (acc : QuadInt) (best : Option Plane3 × ℕ) (xs : List PencilEvent) :
    (scanEventsT isDiwedge mode h₂ pd acc best xs).time ≤ 10 * xs.length + 1 := by
  induction hn : xs.length using Nat.strong_induction_on generalizing xs acc best with
  | ind m ih =>
    cases xs with
    | nil => simp [scanEventsT]
    | cons e es =>
      rw [scanEventsT]
      simp only [TimeM.time_bind, TimeM.time_tick]
      have hsp := spanEqT_spec e.t es
      set sp := (spanEqT e.t es).ret
      have hlen : sp.1.length + sp.2.length = es.length := by rw [← List.length_append, hsp.1]
      have ht_sp : (spanEqT e.t es).time ≤ sp.1.length + 1 := hsp.2.2.2
      have ht_f1 := time_foldlT_le (fun cur x ↦
        stepT 1 (qAdd (qSub cur (ptContrib isDiwedge h₂ x.isRed x.q (beforeSgn x.bpos)))
          (ptContrib isDiwedge h₂ x.isRed x.q 0))) 1 (fun _ _ ↦ by simp) acc (e :: sp.1)
      have ht_f2 := time_foldlT_le (fun cur x ↦
        stepT 1 (qAdd (qSub cur (ptContrib isDiwedge h₂ x.isRed x.q (beforeSgn x.bpos)))
          (ptContrib isDiwedge h₂ x.isRed x.q (afterSgn x.bpos)))) 1 (fun _ _ ↦ by simp)
        acc (e :: sp.1)
      set atT := (foldlT (fun cur x ↦
        stepT 1 (qAdd (qSub cur (ptContrib isDiwedge h₂ x.isRed x.q (beforeSgn x.bpos)))
          (ptContrib isDiwedge h₂ x.isRed x.q 0))) acc (e :: sp.1)).ret
      set nextAcc := (foldlT (fun cur x ↦
        stepT 1 (qAdd (qSub cur (ptContrib isDiwedge h₂ x.isRed x.q (beforeSgn x.bpos)))
          (ptContrib isDiwedge h₂ x.isRed x.q (afterSgn x.bpos)))) acc (e :: sp.1)).ret
      let nT := pd.u + e.t • pd.v
      let hT : Plane3 := ⟨nT, inner ℝ nT pd.p₁, add_smul_ortho_ne_zero pd.hu pd.huv e.t⟩
      set best1 := updateBestPlane isDiwedge mode h₂ best hT atT.1 atT.2.1
      set best2 := updateBestPlane isDiwedge mode h₂ best1 hT.neg atT.2.2.1 atT.2.2.2
      have hlt : sp.2.length < m := by simp only [List.length_cons] at hn; omega
      have ht_rec := ih sp.2.length hlt nextAcc best2 sp.2 rfl
      simp only [List.length_cons] at ht_f1 ht_f2 hn ⊢
      omega

private theorem rSign_pencil_event {u v p₁ q : Point3} {t t₀ : ℝ} {bpos : Bool}
    (hβ : inner ℝ v (q - p₁) ≠ 0) (hbpos : bpos = true ↔ 0 < inner ℝ v (q - p₁))
    (ht : t = -inner ℝ u (q - p₁) / inner ℝ v (q - p₁)) :
    let val := inner ℝ (u + t₀ • v) q - inner ℝ (u + t₀ • v) p₁
    (t₀ < t → rSign val = beforeSgn bpos) ∧
    (t₀ = t → rSign val = 0) ∧
    (t < t₀ → rSign val = afterSgn bpos) := by
  have hval : inner ℝ (u + t₀ • v) q - inner ℝ (u + t₀ • v) p₁ =
      (t₀ - t) * inner ℝ v (q - p₁) := by
    have h1 : inner ℝ (u + t₀ • v) q - inner ℝ (u + t₀ • v) p₁ =
        inner ℝ u (q - p₁) + t₀ * inner ℝ v (q - p₁) := by
      simp only [inner_sub_right, inner_add_left, real_inner_smul_left]; ring
    rw [h1, ht]; field_simp [hβ]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro hlt; rw [hval]
    by_cases hp : bpos = true
    · have hpos : 0 < inner ℝ v (q - p₁) := hbpos.mp hp
      have hneg : (t₀ - t) * inner ℝ v (q - p₁) < 0 := mul_neg_of_neg_of_pos (by linarith) hpos
      classical unfold rSign; simp [beforeSgn, hp, hneg, not_lt.mpr hneg.le]
    · have hbf : bpos = false := Bool.eq_false_iff.mpr hp
      have hneg_β : inner ℝ v (q - p₁) < 0 := lt_of_le_of_ne (not_lt.mp (mt hbpos.mpr hp)) hβ
      have hpos : 0 < (t₀ - t) * inner ℝ v (q - p₁) := mul_pos_of_neg_of_neg (by linarith) hneg_β
      classical unfold rSign; simp [beforeSgn, hbf, hpos]
  · intro heq; rw [hval, heq, sub_self, zero_mul]; classical unfold rSign; simp
  · intro hgt; rw [hval]
    by_cases hp : bpos = true
    · have hpos : 0 < inner ℝ v (q - p₁) := hbpos.mp hp
      have hprod : 0 < (t₀ - t) * inner ℝ v (q - p₁) := mul_pos (by linarith) hpos
      classical unfold rSign; simp [afterSgn, hp, hprod]
    · have hbf : bpos = false := Bool.eq_false_iff.mpr hp
      have hneg_β : inner ℝ v (q - p₁) < 0 := lt_of_le_of_ne (not_lt.mp (mt hbpos.mpr hp)) hβ
      have hprod : (t₀ - t) * inner ℝ v (q - p₁) < 0 := mul_neg_of_pos_of_neg (by linarith) hneg_β
      classical unfold rSign; simp [afterSgn, hbf, hprod, not_lt.mpr hprod.le]

private theorem updateBestPlane_spec (isDiwedge : Bool) (mode : OutlierMode)
    {R B : List Point3} (hR : R.Nodup) (hB : B.Nodup) (h₂ h₁ : Plane3)
    (best : Option Plane3 × ℕ) (kR kB : ℤ)
    (hbest_ok : ∀ h, best.1 = some h → exactPlaneScore isDiwedge mode R B h₂ h = some best.2)
    (hkR : kR = if isDiwedge then
        (R.countP (fun r ↦
          decide ((h₁.offset < inner ℝ h₁.normal r ∧ h₂.offset < inner ℝ h₂.normal r) ∨
            (inner ℝ h₁.normal r < h₁.offset ∧ inner ℝ h₂.normal r < h₂.offset))) : ℤ)
      else (redOutliers R.toFinset (WedgeClassifier.mk h₁ h₂).region : ℤ))
    (hkB : kB = if isDiwedge then
        (B.countP (fun b ↦
          decide (¬ ((h₁.offset ≤ inner ℝ h₁.normal b ∧ h₂.offset ≤ inner ℝ h₂.normal b) ∨
            (inner ℝ h₁.normal b ≤ h₁.offset ∧ inner ℝ h₂.normal b ≤ h₂.offset)))) : ℤ)
      else (blueOutliers B.toFinset (WedgeClassifier.mk h₁ h₂).region : ℤ)) :
    let res := updateBestPlane isDiwedge mode h₂ best h₁ kR kB
    res.2 ≤ best.2 ∧
    (res.1 = none → res.2 = best.2 ∧ best.1 = none) ∧
    (∀ h, res.1 = some h → exactPlaneScore isDiwedge mode R B h₂ h = some res.2) ∧
    (∀ s : ℕ, exactPlaneScore isDiwedge mode R B h₂ h₁ = some s → res.2 ≤ s) := by
  classical
  have hmode_eq : ∀ (a b : ℕ),
      modeScoreInt mode (a : ℤ) (b : ℤ) =
        match mode with
        | .red => if b = 0 then some a else none
        | .blue => if a = 0 then some b else none
        | .both => some (a + b) := by
    intro a b; cases mode <;> simp [modeScoreInt]
  have hmode_region : ∀ (W : Set Point3),
      modeScoreInt mode (redOutliers R.toFinset W : ℤ) (blueOutliers B.toFinset W : ℤ) =
        exactRegionScore mode R.toFinset B.toFinset W := by
    intro W
    cases h : exactRegionScore mode R.toFinset B.toFinset W with
    | none =>
      have hnf := exactRegionScore_eq_none_iff.mp h
      rw [hmode_eq]
      cases mode <;> simp at hnf ⊢ <;> simp [hnf]
    | some s =>
      rcases exactRegionScore_eq_some_iff.mp h with ⟨hf, hs⟩
      rw [hmode_eq]
      cases mode <;> simp [totalOutliers_eq_add] at hf hs ⊢ <;> simp [hf, hs]
  have hsc_eq : (if isDiwedge ∧ sameHalfspaceBool h₁ h₂ then none else modeScoreInt mode kR kB) =
      exactPlaneScore isDiwedge mode R B h₂ h₁ := by
    cases isDiwedge with
    | false =>
      simp only [Bool.false_eq_true, false_and, ↓reduceIte, hkR, hkB, exactPlaneScore]
      exact hmode_region (WedgeClassifier.mk h₁ h₂).region
    | true =>
      simp only [true_and, hkR, hkB, ↓reduceIte, exactPlaneScore]
      by_cases hsame : h₁.closedHalfspace = h₂.closedHalfspace
      · have htrue : sameHalfspaceBool h₁ h₂ = true :=
          (sameHalfspaceBool_eq_true_iff h₁ h₂).mpr hsame
        simp [htrue, hsame]
      · have hfalse : sameHalfspaceBool h₁ h₂ = false :=
          Bool.eq_false_iff.mpr (mt (sameHalfspaceBool_eq_true_iff h₁ h₂).mp hsame)
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, hsame, ne_eq, not_false_eq_true,
          ↓reduceDIte]
        let d : DiwedgeClassifier := ⟨h₁, h₂, hsame⟩
        have hR' : R.countP (fun r ↦ decide (
            (h₁.offset < inner ℝ h₁.normal r ∧ h₂.offset < inner ℝ h₂.normal r) ∨
            (inner ℝ h₁.normal r < h₁.offset ∧ inner ℝ h₂.normal r < h₂.offset))) =
            redOutliers R.toFinset d.region := by
          symm; apply redOutliers_toFinset_eq_countP hR; intro r _
          rw [decide_eq_true_eq, DiwedgeClassifier.mem_interior_region]
        have hB' : B.countP (fun b ↦ decide (¬ (
            (h₁.offset ≤ inner ℝ h₁.normal b ∧ h₂.offset ≤ inner ℝ h₂.normal b) ∨
            (inner ℝ h₁.normal b ≤ h₁.offset ∧ inner ℝ h₂.normal b ≤ h₂.offset)))) =
            blueOutliers B.toFinset d.region := by
          symm; apply blueOutliers_toFinset_eq_countP hB; intro b _
          rw [decide_eq_true_eq, DiwedgeClassifier.mem_region]
        rw [hR', hB']
        exact hmode_region d.region
  dsimp only [updateBestPlane]
  split_ifs with hskip
  · refine ⟨le_rfl, fun h ↦ ⟨rfl, h⟩, hbest_ok, fun s hs ↦ ?_⟩
    rw [← hsc_eq] at hs; simp only [hskip] at hs; cases hs
  · simp only [hskip, ↓reduceIte] at hsc_eq
    cases hm : modeScoreInt mode kR kB with
    | none =>
      refine ⟨le_rfl, fun h ↦ ⟨rfl, h⟩, hbest_ok, fun s hs ↦ ?_⟩
      rw [← hsc_eq, hm] at hs; cases hs
    | some sc =>
      rw [hm] at hsc_eq
      by_cases hlt : sc < best.2
      · simp only [hlt, ↓reduceIte]
        refine ⟨hlt.le, (fun h ↦ by cases h), fun h hh ↦ ?_, fun s hs ↦ ?_⟩
        · cases hh; exact hsc_eq.symm
        · rw [← hsc_eq] at hs; cases hs; exact le_rfl
      · simp only [hlt, ↓reduceIte]
        refine ⟨le_rfl, fun h ↦ ⟨trivial, h⟩, hbest_ok, fun s hs ↦ ?_⟩
        rw [← hsc_eq] at hs; cases hs; omega

private theorem scanEventsT_spec (isDiwedge : Bool) (mode : OutlierMode)
    {R B : List Point3} (hR : R.Nodup) (hB : B.Nodup) (h₂ : Plane3)
    (pd : PencilData)
    (hconst : ∀ x ∈ pd.constPts,
      inner ℝ pd.v (x.2.1 - pd.p₁) = 0 ∧ x.2.2 = inner ℝ pd.u (x.2.1 - pd.p₁))
    (hev : ∀ e ∈ pd.events,
      inner ℝ pd.v (e.q - pd.p₁) ≠ 0 ∧
      (e.bpos = true ↔ 0 < inner ℝ pd.v (e.q - pd.p₁)) ∧
      e.t = -inner ℝ pd.u (e.q - pd.p₁) / inner ℝ pd.v (e.q - pd.p₁))
    (hperm : (pd.constPts.map (fun x ↦ (x.1, x.2.1)) ++
      pd.events.map (fun e ↦ (e.isRed, e.q))).Perm
      (R.map (fun r ↦ (true, r)) ++ B.map (fun b ↦ (false, b))))
    (done rem : List PencilEvent) (hsplit : done ++ rem = pd.events)
    (hpw : rem.Pairwise (fun a b ↦ a.t ≤ b.t))
    (hlt_done : ∀ d ∈ done, ∀ e ∈ rem, d.t < e.t)
    (acc : QuadInt)
    (hacc : acc = qAdd
      (qSum (fun x ↦ ptContrib isDiwedge h₂ x.1 x.2.1 (rSign x.2.2)) pd.constPts)
      (qAdd
        (qSum (fun x ↦ ptContrib isDiwedge h₂ x.isRed x.q (afterSgn x.bpos)) done)
        (qSum (fun x ↦ ptContrib isDiwedge h₂ x.isRed x.q (beforeSgn x.bpos)) rem)))
    (best : Option Plane3 × ℕ)
    (hbest_ok : ∀ h, best.1 = some h → exactPlaneScore isDiwedge mode R B h₂ h = some best.2) :
    let res := (scanEventsT isDiwedge mode h₂ pd acc best rem).ret
    res.2 ≤ best.2 ∧
    (res.1 = none → res.2 = best.2 ∧ best.1 = none) ∧
    (∀ h, res.1 = some h → exactPlaneScore isDiwedge mode R B h₂ h = some res.2) ∧
    (∀ e ∈ rem,
      let nT := pd.u + e.t • pd.v
      let hT : Plane3 := ⟨nT, inner ℝ nT pd.p₁, add_smul_ortho_ne_zero pd.hu pd.huv e.t⟩
      (∀ s : ℕ, exactPlaneScore isDiwedge mode R B h₂ hT = some s → res.2 ≤ s) ∧
      (∀ s : ℕ, exactPlaneScore isDiwedge mode R B h₂ hT.neg = some s → res.2 ≤ s)) := by
  induction hn : rem.length using Nat.strong_induction_on generalizing done rem acc best with
  | ind m ih =>
    cases rem with
    | nil =>
      simp only [scanEventsT, ret_stepT]
      exact ⟨le_rfl, fun h ↦ ⟨trivial, h⟩, hbest_ok, fun _ h ↦ by simp at h⟩
    | cons e es =>
      rw [scanEventsT]
      simp only [TimeM.ret_bind, ret_foldlT, ret_stepT]
      have hsp := spanEqT_spec e.t es
      set sp := (spanEqT e.t es).ret
      let grp := e :: sp.1
      let rest := sp.2
      have hgrp_rest : grp ++ rest = e :: es := congr_arg (e :: ·) hsp.1
      have hgrp_eq : ∀ x ∈ grp, x.t = e.t := by
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · rfl
        · exact hsp.2.1 x hx'
      have hrest_gt : ∀ x ∈ rest, e.t < x.t := by
        intro x hx
        exact hsp.2.2.1 x hx (List.pairwise_cons.mp hpw).2 (List.pairwise_cons.mp hpw).1
      have hrest_pw : rest.Pairwise (fun a b ↦ a.t ≤ b.t) := by
        have h1 : (sp.1 ++ rest).Pairwise (fun a b ↦ a.t ≤ b.t) := by
          rw [hsp.1]; exact (List.pairwise_cons.mp hpw).2
        exact (List.pairwise_append.mp h1).2.1
      let nT := pd.u + e.t • pd.v
      let hT : Plane3 := ⟨nT, inner ℝ nT pd.p₁, add_smul_ortho_ne_zero pd.hu pd.huv e.t⟩
      let atT := grp.foldl (fun cur x ↦
        qAdd (qSub cur (ptContrib isDiwedge h₂ x.isRed x.q (beforeSgn x.bpos)))
          (ptContrib isDiwedge h₂ x.isRed x.q 0)) acc
      have hatT_eq : atT =
          qSum (fun pq ↦
              ptContrib isDiwedge h₂ pq.1 pq.2 (rSign (inner ℝ hT.normal pq.2 - hT.offset)))
            (R.map (fun r ↦ (true, r)) ++ B.map (fun b ↦ (false, b))) := by
        have hconst_sum :
            qSum (fun x ↦ ptContrib isDiwedge h₂ x.1 x.2.1 (rSign x.2.2)) pd.constPts =
            qSum (fun pq ↦
                ptContrib isDiwedge h₂ pq.1 pq.2 (rSign (inner ℝ hT.normal pq.2 - hT.offset)))
              (pd.constPts.map (fun x ↦ (x.1, x.2.1))) := by
          suffices h : ∀ (cs : List (Bool × Point3 × ℝ)),
              (∀ x ∈ cs, inner ℝ pd.v (x.2.1 - pd.p₁) = 0 ∧ x.2.2 = inner ℝ pd.u (x.2.1 - pd.p₁)) →
              qSum (fun x ↦ ptContrib isDiwedge h₂ x.1 x.2.1 (rSign x.2.2)) cs =
              qSum (fun pq ↦
                  ptContrib isDiwedge h₂ pq.1 pq.2 (rSign (inner ℝ hT.normal pq.2 - hT.offset)))
                (cs.map (fun x ↦ (x.1, x.2.1))) from h pd.constPts hconst
          intro cs; induction cs with
          | nil => intro _; rfl
          | cons c cs ihc =>
            intro hcs
            have hc := hcs c List.mem_cons_self
            have hval : inner ℝ hT.normal c.2.1 - hT.offset = c.2.2 := by
              simp only [hT, nT, inner_add_left, real_inner_smul_left]
              have h1 : inner ℝ pd.u c.2.1 - inner ℝ pd.u pd.p₁ = inner ℝ pd.u (c.2.1 - pd.p₁) := by
                rw [inner_sub_right]
              have h2 : inner ℝ pd.v c.2.1 - inner ℝ pd.v pd.p₁ = inner ℝ pd.v (c.2.1 - pd.p₁) := by
                rw [inner_sub_right]
              rw [hc.2, ← h1]; linear_combination e.t * (h2.trans hc.1)
            simp only [qSum, List.map_cons, hval,
              ihc (fun x hx ↦ hcs x (List.mem_cons_of_mem c hx))]
        have hdone_sum :
            qSum (fun x ↦ ptContrib isDiwedge h₂ x.isRed x.q (afterSgn x.bpos)) done =
            qSum (fun pq ↦
                ptContrib isDiwedge h₂ pq.1 pq.2 (rSign (inner ℝ hT.normal pq.2 - hT.offset)))
              (done.map (fun x ↦ (x.isRed, x.q))) := by
          suffices h : ∀ (ds : List PencilEvent), (∀ x ∈ ds, x ∈ pd.events ∧ x.t < e.t) →
              qSum (fun x ↦ ptContrib isDiwedge h₂ x.isRed x.q (afterSgn x.bpos)) ds =
              qSum (fun pq ↦
                  ptContrib isDiwedge h₂ pq.1 pq.2 (rSign (inner ℝ hT.normal pq.2 - hT.offset)))
                (ds.map (fun x ↦ (x.isRed, x.q))) from
            h done (fun x hx ↦
              ⟨hsplit ▸ List.mem_append_left _ hx, hlt_done x hx e List.mem_cons_self⟩)
          intro ds; induction ds with
          | nil => intro _; rfl
          | cons d ds ihd =>
            intro hsub
            have hd' := hsub d List.mem_cons_self
            have hde := hev d hd'.1
            have hsgn := (rSign_pencil_event (t₀ := e.t) hde.1 hde.2.1 hde.2.2).2.2 hd'.2
            simp only [qSum, List.map_cons, hT, nT, hsgn,
              ihd (fun x hx ↦ hsub x (List.mem_cons_of_mem d hx))]
        have hgrp_sum :
            qSum (fun x ↦ ptContrib isDiwedge h₂ x.isRed x.q 0) grp =
            qSum (fun pq ↦
                ptContrib isDiwedge h₂ pq.1 pq.2 (rSign (inner ℝ hT.normal pq.2 - hT.offset)))
              (grp.map (fun x ↦ (x.isRed, x.q))) := by
          suffices h : ∀ (gs : List PencilEvent), (∀ x ∈ gs, x ∈ pd.events ∧ x.t = e.t) →
              qSum (fun x ↦ ptContrib isDiwedge h₂ x.isRed x.q 0) gs =
              qSum (fun pq ↦
                  ptContrib isDiwedge h₂ pq.1 pq.2 (rSign (inner ℝ hT.normal pq.2 - hT.offset)))
                (gs.map (fun x ↦ (x.isRed, x.q))) from
            h grp (fun x hx ↦
              ⟨hsplit ▸ List.mem_append_right _ (hgrp_rest ▸ List.mem_append_left _ hx),
                hgrp_eq x hx⟩)
          intro gs; induction gs with
          | nil => intro _; rfl
          | cons g gs ihg =>
            intro hsub
            have hg' := hsub g List.mem_cons_self
            have hge := hev g hg'.1
            have hsgn := (rSign_pencil_event (t₀ := e.t) hge.1 hge.2.1 hge.2.2).2.1 hg'.2.symm
            simp only [qSum, List.map_cons, hT, nT, hsgn,
              ihg (fun x hx ↦ hsub x (List.mem_cons_of_mem g hx))]
        have hrest_sum :
            qSum (fun x ↦ ptContrib isDiwedge h₂ x.isRed x.q (beforeSgn x.bpos)) rest =
            qSum (fun pq ↦
                ptContrib isDiwedge h₂ pq.1 pq.2 (rSign (inner ℝ hT.normal pq.2 - hT.offset)))
              (rest.map (fun x ↦ (x.isRed, x.q))) := by
          suffices h : ∀ (rs : List PencilEvent), (∀ x ∈ rs, x ∈ pd.events ∧ e.t < x.t) →
              qSum (fun x ↦ ptContrib isDiwedge h₂ x.isRed x.q (beforeSgn x.bpos)) rs =
              qSum (fun pq ↦
                  ptContrib isDiwedge h₂ pq.1 pq.2 (rSign (inner ℝ hT.normal pq.2 - hT.offset)))
                (rs.map (fun x ↦ (x.isRed, x.q))) from
            h rest (fun x hx ↦
              ⟨hsplit ▸ List.mem_append_right _ (hgrp_rest ▸ List.mem_append_right _ hx),
                hrest_gt x hx⟩)
          intro rs; induction rs with
          | nil => intro _; rfl
          | cons r rs ihr =>
            intro hsub
            have hr' := hsub r List.mem_cons_self
            have hre := hev r hr'.1
            have hsgn := (rSign_pencil_event (t₀ := e.t) hre.1 hre.2.1 hre.2.2).1 hr'.2
            simp only [qSum, List.map_cons, hT, nT, hsgn,
              ihr (fun x hx ↦ hsub x (List.mem_cons_of_mem r hx))]
        have hperm_eq := qSum_perm
          (fun pq ↦ ptContrib isDiwedge h₂ pq.1 pq.2 (rSign (inner ℝ hT.normal pq.2 - hT.offset)))
          hperm
        rw [← hperm_eq, qSum_append, ← hsplit, ← hgrp_rest]
        simp only [List.map_append, qSum_append, ← hconst_sum, ← hdone_sum, ← hgrp_sum, ← hrest_sum]
        dsimp only [atT]
        rw [qAdd_sub_foldl, hacc, ← hgrp_rest, qSum_append]
        rcases qSum (fun x ↦ ptContrib isDiwedge h₂ x.1 x.2.1 (rSign x.2.2)) pd.constPts with
          ⟨c1, c2, c3, c4⟩
        rcases qSum (fun x ↦ ptContrib isDiwedge h₂ x.isRed x.q (afterSgn x.bpos)) done with
          ⟨d1, d2, d3, d4⟩
        rcases qSum (fun x ↦ ptContrib isDiwedge h₂ x.isRed x.q (beforeSgn x.bpos)) grp with
          ⟨bg1, bg2, bg3, bg4⟩
        rcases qSum (fun x ↦ ptContrib isDiwedge h₂ x.isRed x.q (beforeSgn x.bpos)) rest with
          ⟨br1, br2, br3, br4⟩
        rcases qSum (fun x ↦ ptContrib isDiwedge h₂ x.isRed x.q 0) grp with ⟨z1, z2, z3, z4⟩
        simp only [qAdd, qSub, Prod.mk.injEq]; omega
      have hatT_vals :
          atT.1 = (if isDiwedge then (R.countP (fun r ↦ decide (
              (hT.offset < inner ℝ hT.normal r ∧ h₂.offset < inner ℝ h₂.normal r) ∨
              (inner ℝ hT.normal r < hT.offset ∧ inner ℝ h₂.normal r < h₂.offset))) : ℤ)
            else (redOutliers R.toFinset (WedgeClassifier.mk hT h₂).region : ℤ)) ∧
          atT.2.1 = (if isDiwedge then (B.countP (fun b ↦ decide (¬ (
              (hT.offset ≤ inner ℝ hT.normal b ∧ h₂.offset ≤ inner ℝ h₂.normal b) ∨
              (inner ℝ hT.normal b ≤ hT.offset ∧ inner ℝ h₂.normal b ≤ h₂.offset)))) : ℤ)
            else (blueOutliers B.toFinset (WedgeClassifier.mk hT h₂).region : ℤ)) ∧
          atT.2.2.1 = (if isDiwedge then (R.countP (fun r ↦ decide (
              (hT.neg.offset < inner ℝ hT.neg.normal r ∧ h₂.offset < inner ℝ h₂.normal r) ∨
              (inner ℝ hT.neg.normal r < hT.neg.offset ∧ inner ℝ h₂.normal r < h₂.offset))) : ℤ)
            else (redOutliers R.toFinset (WedgeClassifier.mk hT.neg h₂).region : ℤ)) ∧
          atT.2.2.2 = (if isDiwedge then (B.countP (fun b ↦ decide (¬ (
              (hT.neg.offset ≤ inner ℝ hT.neg.normal b ∧ h₂.offset ≤ inner ℝ h₂.normal b) ∨
              (inner ℝ hT.neg.normal b ≤ hT.neg.offset ∧ inner ℝ h₂.normal b ≤ h₂.offset)))) : ℤ)
            else (blueOutliers B.toFinset (WedgeClassifier.mk hT.neg h₂).region : ℤ)) := by
        cases isDiwedge with
        | false => rw [hatT_eq, qSum_ptContrib_wedge hR hB hT h₂]; simp
        | true => rw [hatT_eq, qSum_ptContrib_diwedge R B hT h₂]; simp
      let best1 := updateBestPlane isDiwedge mode h₂ best hT atT.1 atT.2.1
      let best2 := updateBestPlane isDiwedge mode h₂ best1 hT.neg atT.2.2.1 atT.2.2.2
      have hb1 := updateBestPlane_spec isDiwedge mode hR hB h₂ hT best atT.1 atT.2.1 hbest_ok
        hatT_vals.1 hatT_vals.2.1
      have hb2 := updateBestPlane_spec isDiwedge mode hR hB h₂ hT.neg best1 atT.2.2.1 atT.2.2.2
        hb1.2.2.1 hatT_vals.2.2.1 hatT_vals.2.2.2
      let nextAcc := grp.foldl (fun cur x ↦
        qAdd (qSub cur (ptContrib isDiwedge h₂ x.isRed x.q (beforeSgn x.bpos)))
          (ptContrib isDiwedge h₂ x.isRed x.q (afterSgn x.bpos))) acc
      have hnextAcc : nextAcc = qAdd
          (qSum (fun x ↦ ptContrib isDiwedge h₂ x.1 x.2.1 (rSign x.2.2)) pd.constPts)
          (qAdd
            (qSum (fun x ↦ ptContrib isDiwedge h₂ x.isRed x.q (afterSgn x.bpos)) (done ++ grp))
            (qSum (fun x ↦ ptContrib isDiwedge h₂ x.isRed x.q (beforeSgn x.bpos)) rest)) := by
        dsimp only [nextAcc]
        rw [qAdd_sub_foldl, hacc, ← hgrp_rest, qSum_append, qSum_append]
        rcases qSum (fun x ↦ ptContrib isDiwedge h₂ x.1 x.2.1 (rSign x.2.2)) pd.constPts with
          ⟨c1, c2, c3, c4⟩
        rcases qSum (fun x ↦ ptContrib isDiwedge h₂ x.isRed x.q (afterSgn x.bpos)) done with
          ⟨d1, d2, d3, d4⟩
        rcases qSum (fun x ↦ ptContrib isDiwedge h₂ x.isRed x.q (beforeSgn x.bpos)) grp with
          ⟨bg1, bg2, bg3, bg4⟩
        rcases qSum (fun x ↦ ptContrib isDiwedge h₂ x.isRed x.q (beforeSgn x.bpos)) rest with
          ⟨br1, br2, br3, br4⟩
        rcases qSum (fun x ↦ ptContrib isDiwedge h₂ x.isRed x.q (afterSgn x.bpos)) grp with
          ⟨ag1, ag2, ag3, ag4⟩
        simp only [qAdd, qSub, Prod.mk.injEq]; omega
      have hlt_m : rest.length < m := by
        have hlen : sp.1.length + rest.length = es.length := by rw [← List.length_append, hsp.1]
        simp only [List.length_cons] at hn; omega
      have hlt_done' : ∀ d ∈ done ++ grp, ∀ x ∈ rest, d.t < x.t := by
        intro d hd x hx
        rcases List.mem_append.mp hd with hd1 | hd2
        · exact hlt_done d hd1 x (hgrp_rest ▸ List.mem_append_right _ hx)
        · rw [hgrp_eq d hd2]; exact hrest_gt x hx
      have hrec := ih rest.length hlt_m (done ++ grp) rest
        (by rw [List.append_assoc, hgrp_rest, hsplit]) hrest_pw hlt_done'
        nextAcc hnextAcc best2 hb2.2.2.1 rfl
      refine ⟨hrec.1.trans (hb2.1.trans hb1.1), fun hnone ↦ ?_, hrec.2.2.1, ?_⟩
      · have hr := hrec.2.1 hnone
        have h2 := hb2.2.1 hr.2
        have h1 := hb1.2.1 h2.2
        exact ⟨hr.1.trans (h2.1.trans h1.1), h1.2⟩
      · intro x hx
        have hx' : x ∈ grp ∨ x ∈ rest := by rw [← List.mem_append, hgrp_rest]; exact hx
        rcases hx' with hxg | hxr
        · have hxt : x.t = e.t := hgrp_eq x hxg
          have heqP : (Plane3.mk (pd.u + x.t • pd.v) (inner ℝ (pd.u + x.t • pd.v) pd.p₁)
              (add_smul_ortho_ne_zero pd.hu pd.huv x.t)) = hT := by
            ext <;> simp [hT, nT, hxt]
          constructor
          · intro s hs; rw [heqP] at hs; exact hrec.1.trans (hb2.1.trans (hb1.2.2.2 s hs))
          · intro s hs; rw [heqP] at hs; exact hrec.1.trans (hb2.2.2.2 s hs)
        · exact hrec.2.2.2 x hxr

/-- Evaluate a single plane `h₁` against fixed `h₂` (wedge or diwedge) in `O(n)` ticks. -/
private noncomputable def evalOptPlaneT (isDiwedge : Bool) (mode : OutlierMode)
    (R B : List Point3) (h₂ h₁ : Plane3) : TimeM ℕ (Option ℕ) := by
  classical
  exact if isDiwedge then
    if hne : h₁.closedHalfspace ≠ h₂.closedHalfspace then
      evalDiwedgeT mode R B ⟨h₁, h₂, hne⟩
    else stepT 1 none
  else
    evalWedgeT mode R B ⟨h₁, h₂⟩

private theorem time_evalOptPlaneT_le (isDiwedge : Bool) (mode : OutlierMode)
    (R B : List Point3) (h₂ h₁ : Plane3) :
    (evalOptPlaneT isDiwedge mode R B h₂ h₁).time ≤ 2 * (R.length + B.length) + 3 := by
  classical
  unfold evalOptPlaneT
  split_ifs
  · exact time_evalDiwedgeT_le mode R B _
  · simp
  · exact time_evalWedgeT_le mode R B _

private theorem ret_evalOptPlaneT (isDiwedge : Bool) (mode : OutlierMode)
    {R B : List Point3} (hR : R.Nodup) (hB : B.Nodup) (h₂ h₁ : Plane3) :
    (evalOptPlaneT isDiwedge mode R B h₂ h₁).ret = exactPlaneScore isDiwedge mode R B h₂ h₁ := by
  classical
  unfold evalOptPlaneT exactPlaneScore
  cases isDiwedge with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, evalWedgeT_spec mode hR hB]
  | true =>
    simp only [↓reduceIte]
    split_ifs with hne
    · exact evalDiwedgeT_spec mode hR hB ⟨h₁, h₂, hne⟩
    · simp

/-- Sweep one pre-sorted pencil `pd` against fixed `h₂` (testing `±v` and all event times `t`)
in `O(n)` ticks. -/
public noncomputable def sweepPencilT (isDiwedge : Bool) (mode : OutlierMode)
    (R B : List Point3) (h₂ : Plane3) (best : Option Plane3 × ℕ) (pd : PencilData) :
    TimeM ℕ (Option Plane3 × ℕ) := by
  classical
  let hV : Plane3 := ⟨pd.v, inner ℝ pd.v pd.p₁, pd.hv⟩
  exact do
    let s1 ← evalOptPlaneT isDiwedge mode R B h₂ hV
    TimeM.tick 1
    let best1 : Option Plane3 × ℕ := match s1 with
      | none => best
      | some sc => if sc < best.2 then (some hV, sc) else best
    let s2 ← evalOptPlaneT isDiwedge mode R B h₂ hV.neg
    TimeM.tick 1
    let best2 : Option Plane3 × ℕ := match s2 with
      | none => best1
      | some sc => if sc < best1.2 then (some hV.neg, sc) else best1
    let accC ← foldlT (fun cur x ↦
      stepT 1 (qAdd cur (ptContrib isDiwedge h₂ x.1 x.2.1 (rSign x.2.2))))
      (0, 0, 0, 0) pd.constPts
    let acc0 ← foldlT (fun cur x ↦
      stepT 1 (qAdd cur (ptContrib isDiwedge h₂ x.isRed x.q (beforeSgn x.bpos))))
      accC pd.events
    scanEventsT isDiwedge mode h₂ pd acc0 best2 pd.events

public theorem time_sweepPencilT_le (isDiwedge : Bool) (mode : OutlierMode)
    (R B : List Point3) (h₂ : Plane3) (best : Option Plane3 × ℕ) (pd : PencilData)
    (hlen : pd.constPts.length + pd.events.length = R.length + B.length) :
    (sweepPencilT isDiwedge mode R B h₂ best pd).time ≤ 20 * (R.length + B.length) + 20 := by
  classical
  unfold sweepPencilT
  simp only [TimeM.time_bind, TimeM.time_tick]
  set hV : Plane3 := ⟨pd.v, inner ℝ pd.v pd.p₁, pd.hv⟩
  have hev1 := time_evalOptPlaneT_le isDiwedge mode R B h₂ hV
  have hev2 := time_evalOptPlaneT_le isDiwedge mode R B h₂ hV.neg
  have hf1 := time_foldlT_le (fun cur x ↦
    stepT 1 (qAdd cur (ptContrib isDiwedge h₂ x.1 x.2.1 (rSign x.2.2)))) 1 (fun _ _ ↦ by simp)
    (0, 0, 0, 0) pd.constPts
  set accC := (foldlT (fun cur x ↦
    stepT 1 (qAdd cur (ptContrib isDiwedge h₂ x.1 x.2.1 (rSign x.2.2))))
    (0, 0, 0, 0) pd.constPts).ret
  have hf2 := time_foldlT_le (fun cur x ↦
    stepT 1 (qAdd cur (ptContrib isDiwedge h₂ x.isRed x.q (beforeSgn x.bpos))))
    1 (fun _ _ ↦ by simp) accC pd.events
  set acc0 := (foldlT (fun cur x ↦
    stepT 1 (qAdd cur (ptContrib isDiwedge h₂ x.isRed x.q (beforeSgn x.bpos))))
    accC pd.events).ret
  set best1 : Option Plane3 × ℕ := match (evalOptPlaneT isDiwedge mode R B h₂ hV).ret with
    | none => best | some sc => if sc < best.2 then (some hV, sc) else best
  set best2 : Option Plane3 × ℕ := match (evalOptPlaneT isDiwedge mode R B h₂ hV.neg).ret with
    | none => best1 | some sc => if sc < best1.2 then (some hV.neg, sc) else best1
  have hsc := time_scanEventsT_le isDiwedge mode h₂ pd acc0 best2 pd.events
  omega

public theorem sweepPencilT_spec (isDiwedge : Bool) (mode : OutlierMode)
    {R B : List Point3} (hR : R.Nodup) (hB : B.Nodup) (h₂ : Plane3)
    (best : Option Plane3 × ℕ)
    (hbest_ok : ∀ h, best.1 = some h → exactPlaneScore isDiwedge mode R B h₂ h = some best.2)
    (pd : PencilData)
    (hval : pd.Valid (R.map (fun r ↦ (true, r)) ++ B.map (fun b ↦ (false, b)))) :
    let res := (sweepPencilT isDiwedge mode R B h₂ best pd).ret
    res.2 ≤ best.2 ∧
    (res.1 = none → res.2 = best.2 ∧ best.1 = none) ∧
    (∀ h, res.1 = some h → exactPlaneScore isDiwedge mode R B h₂ h = some res.2) ∧
    (let hV : Plane3 := ⟨pd.v, inner ℝ pd.v pd.p₁, pd.hv⟩
     (∀ s : ℕ, exactPlaneScore isDiwedge mode R B h₂ hV = some s → res.2 ≤ s) ∧
     (∀ s : ℕ, exactPlaneScore isDiwedge mode R B h₂ hV.neg = some s → res.2 ≤ s)) ∧
    (∀ e ∈ pd.events,
      let nT := pd.u + e.t • pd.v
      let hT : Plane3 := ⟨nT, inner ℝ nT pd.p₁, add_smul_ortho_ne_zero pd.hu pd.huv e.t⟩
      (∀ s : ℕ, exactPlaneScore isDiwedge mode R B h₂ hT = some s → res.2 ≤ s) ∧
      (∀ s : ℕ, exactPlaneScore isDiwedge mode R B h₂ hT.neg = some s → res.2 ≤ s)) := by
  classical
  rcases PencilData.valid_iff.mp hval with ⟨_, _, _, hpw, _, hperm, hconst, hev⟩
  have hupd_step : ∀ (b : Option Plane3 × ℕ) (h₁ : Plane3),
      (∀ h, b.1 = some h → exactPlaneScore isDiwedge mode R B h₂ h = some b.2) →
      let sOpt := exactPlaneScore isDiwedge mode R B h₂ h₁
      let b' := match sOpt with | none => b | some sc => if sc < b.2 then (some h₁, sc) else b
      b'.2 ≤ b.2 ∧
      (b'.1 = none → b'.2 = b.2 ∧ b.1 = none) ∧
      (∀ h, b'.1 = some h → exactPlaneScore isDiwedge mode R B h₂ h = some b'.2) ∧
      (∀ s : ℕ, sOpt = some s → b'.2 ≤ s) := by
    intro b h₁ hb
    cases hs : exactPlaneScore isDiwedge mode R B h₂ h₁ with
    | none => exact ⟨le_rfl, fun h ↦ ⟨rfl, h⟩, hb, fun _ h ↦ by cases h⟩
    | some sc =>
      by_cases hlt : sc < b.2
      · simp only [hlt, ↓reduceIte]
        exact ⟨hlt.le, (fun h ↦ by cases h), (fun h hh ↦ by cases hh; exact hs),
          (fun s h ↦ by cases h; exact le_rfl)⟩
      · simp only [hlt, ↓reduceIte]
        exact ⟨le_rfl, fun h ↦ ⟨trivial, h⟩, hb, fun s h ↦ by cases h; omega⟩
  unfold sweepPencilT
  simp only [TimeM.ret_bind, ret_foldlT, ret_stepT]
  let hV : Plane3 := ⟨pd.v, inner ℝ pd.v pd.p₁, pd.hv⟩
  rw [ret_evalOptPlaneT isDiwedge mode hR hB h₂ hV,
    ret_evalOptPlaneT isDiwedge mode hR hB h₂ hV.neg]
  have hb1 := hupd_step best hV hbest_ok
  set best1 := match exactPlaneScore isDiwedge mode R B h₂ hV with
    | none => best | some sc => if sc < best.2 then (some hV, sc) else best
  have hb2 := hupd_step best1 hV.neg hb1.2.2.1
  set best2 := match exactPlaneScore isDiwedge mode R B h₂ hV.neg with
    | none => best1 | some sc => if sc < best1.2 then (some hV.neg, sc) else best1
  have hacc0 :
      pd.events.foldl
        (fun cur x ↦ qAdd cur (ptContrib isDiwedge h₂ x.isRed x.q (beforeSgn x.bpos)))
        (pd.constPts.foldl
          (fun cur x ↦ qAdd cur (ptContrib isDiwedge h₂ x.1 x.2.1 (rSign x.2.2)))
          (0, 0, 0, 0)) =
      qAdd (qSum (fun x ↦ ptContrib isDiwedge h₂ x.1 x.2.1 (rSign x.2.2)) pd.constPts)
        (qAdd (qSum (fun (x : PencilEvent) ↦
            ptContrib isDiwedge h₂ x.isRed x.q (afterSgn x.bpos)) [])
          (qSum (fun x ↦ ptContrib isDiwedge h₂ x.isRed x.q (beforeSgn x.bpos)) pd.events)) := by
    rw [foldl_qAdd_eq_qSum, foldl_qAdd_eq_qSum, qZero_add]
    simp only [qSum, qZero_add]
  have hscan := scanEventsT_spec isDiwedge mode hR hB h₂ pd hconst hev hperm [] pd.events rfl
    hpw (fun _ h ↦ by simp at h) _ hacc0 best2 hb2.2.2.1
  refine ⟨hscan.1.trans (hb2.1.trans hb1.1), fun hnone ↦ ?_, hscan.2.2.1,
    ⟨fun s hs ↦ hscan.1.trans (hb2.1.trans (hb1.2.2.2 s hs)),
     fun s hs ↦ hscan.1.trans (hb2.2.2.2 s hs)⟩, hscan.2.2.2⟩
  have hr := hscan.2.1 hnone
  have h2 := hb2.2.1 hr.2
  have h1 := hb1.2.1 h2.2
  exact ⟨hr.1.trans (h2.1.trans h1.1), h1.2⟩

/-- Folding `sweepPencilT` across all pre-sorted pencils for a fixed `h₂`. -/
public theorem foldl_sweepPencilT_spec (isDiwedge : Bool) (mode : OutlierMode)
    {R B : List Point3} (hR : R.Nodup) (hB : B.Nodup) (h₂ : Plane3)
    (pencils : List PencilData)
    (hpencils : ∀ pd ∈ pencils,
      pd.Valid (R.map (fun r ↦ (true, r)) ++ B.map (fun b ↦ (false, b))))
    (init : Option Plane3 × ℕ)
    (hinit : ∀ h, init.1 = some h → exactPlaneScore isDiwedge mode R B h₂ h = some init.2) :
    let res := (foldlT (fun cur pd ↦ sweepPencilT isDiwedge mode R B h₂ cur pd) init pencils).ret
    res.2 ≤ init.2 ∧
    (res.1 = none → res.2 = init.2 ∧ init.1 = none) ∧
    (∀ h, res.1 = some h → exactPlaneScore isDiwedge mode R B h₂ h = some res.2) ∧
    (∀ pd ∈ pencils,
      (let hV : Plane3 := ⟨pd.v, inner ℝ pd.v pd.p₁, pd.hv⟩
       (∀ s : ℕ, exactPlaneScore isDiwedge mode R B h₂ hV = some s → res.2 ≤ s) ∧
       (∀ s : ℕ, exactPlaneScore isDiwedge mode R B h₂ hV.neg = some s → res.2 ≤ s)) ∧
      (∀ e ∈ pd.events,
        let nT := pd.u + e.t • pd.v
        let hT : Plane3 := ⟨nT, inner ℝ nT pd.p₁, add_smul_ortho_ne_zero pd.hu pd.huv e.t⟩
        (∀ s : ℕ, exactPlaneScore isDiwedge mode R B h₂ hT = some s → res.2 ≤ s) ∧
        (∀ s : ℕ, exactPlaneScore isDiwedge mode R B h₂ hT.neg = some s → res.2 ≤ s))) := by
  rw [ret_foldlT]
  induction pencils generalizing init with
  | nil => exact ⟨le_rfl, fun h ↦ ⟨rfl, h⟩, hinit, fun _ h ↦ by simp at h⟩
  | cons pd pds ih =>
    simp only [List.foldl_cons]
    have hpd := sweepPencilT_spec isDiwedge mode hR hB h₂ init hinit pd
      (hpencils pd List.mem_cons_self)
    have hrec := ih (fun x hx ↦ hpencils x (List.mem_cons_of_mem pd hx))
      (sweepPencilT isDiwedge mode R B h₂ init pd).ret hpd.2.2.1
    refine ⟨hrec.1.trans hpd.1, fun hnone ↦ ?_, hrec.2.2.1, fun x hx ↦ ?_⟩
    · have hr := hrec.2.1 hnone
      have hp := hpd.2.1 hr.2
      exact ⟨hr.1.trans hp.1, hp.2⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨⟨fun s hs ↦ hrec.1.trans (hpd.2.2.2.1.1 s hs),
          fun s hs ↦ hrec.1.trans (hpd.2.2.2.1.2 s hs)⟩,
          fun e he ↦ ⟨fun s hs ↦ hrec.1.trans ((hpd.2.2.2.2 e he).1 s hs),
            fun s hs ↦ hrec.1.trans ((hpd.2.2.2.2 e he).2 s hs)⟩⟩
      · exact hrec.2.2.2 x hx'

/-- Helper: if `h₁` hits three non-collinear points `p₁, p₂, p₃ ∈ R ++ B`, then some pencil `pd`
in `pencils` realizes a plane with the exact same `closedHalfspace` as `h₁`! -/
public theorem exists_pencil_realizes_plane {R B : List Point3}
    (pencils : List PencilData)
    (hpencils_valid : ∀ pd ∈ pencils,
      pd.Valid (R.map (fun r ↦ (true, r)) ++ B.map (fun b ↦ (false, b))))
    (hpencils_all : ∀ p₁ ∈ R ++ B, ∀ p₂ ∈ R ++ B, p₁ ≠ p₂ →
      ∃ pd ∈ pencils, pd.p₁ = p₁ ∧ pd.p₂ = p₂)
    {h₁ : Plane3} {p₁ p₂ p₃ : Point3}
    (hp₁ : p₁ ∈ R ++ B) (hp₂ : p₂ ∈ R ++ B) (hp₃ : p₃ ∈ R ++ B)
    (h1on : p₁ ∈ h₁.planeSet) (h2on : p₂ ∈ h₁.planeSet) (h3on : p₃ ∈ h₁.planeSet)
    (hcr : cross3 (p₂ - p₁) (p₃ - p₁) ≠ 0) :
    ∃ pd ∈ pencils,
      let hV : Plane3 := ⟨pd.v, inner ℝ pd.v pd.p₁, pd.hv⟩
      h₁.closedHalfspace = hV.closedHalfspace ∨
      h₁.closedHalfspace = hV.neg.closedHalfspace ∨
      ∃ e ∈ pd.events,
        let nT := pd.u + e.t • pd.v
        let hT : Plane3 := ⟨nT, inner ℝ nT pd.p₁, add_smul_ortho_ne_zero pd.hu pd.huv e.t⟩
        h₁.closedHalfspace = hT.closedHalfspace ∨
        h₁.closedHalfspace = hT.neg.closedHalfspace := by
  have hne12 : p₁ ≠ p₂ := by
    intro h; subst h; apply hcr; rw [sub_self]; apply point3_ext <;> simp
  rcases hpencils_all p₁ hp₁ p₂ hp₂ hne12 with ⟨pd, hpd_mem, hp1_eq, hp2_eq⟩
  have hval := PencilData.valid_iff.mp (hpencils_valid pd hpd_mem)
  rcases hval with ⟨_, hu_eq, hv_eq, _, _, hperm, hconst, hev⟩
  have hpen := plane_in_pencil_of_mem hcr h1on h2on h3on
  dsimp only at hpen
  refine ⟨pd, hpd_mem, ?_⟩
  have hu_pd : pd.u = orthoVec (p₂ - p₁) := by rw [hu_eq, hp1_eq, hp2_eq]
  have hv_pd : pd.v = cross3 (p₂ - p₁) (orthoVec (p₂ - p₁)) := by rw [hv_eq, hp1_eq, hp2_eq]
  have hhV : (Plane3.mk pd.v (inner ℝ pd.v pd.p₁) pd.hv) =
      ⟨cross3 (p₂ - p₁) (orthoVec (p₂ - p₁)),
        inner ℝ (cross3 (p₂ - p₁) (orthoVec (p₂ - p₁))) p₁,
        cross3_orthoVec_ne_zero (sub_ne_zero.mpr hne12.symm)⟩ := by
    ext <;> simp [hv_pd, hp1_eq]
  rcases hpen with hL | hR | ⟨hvp3_ne, hTcases⟩
  · left; rw [hhV]; exact hL
  · right; left; rw [hhV]; exact hR
  · right; right
    -- `p₃ ∈ R ++ B`, so `(isRed, p₃)` appears in `pts`, hence in `pd.constPts` or `pd.events`.
    -- Since `inner ℝ pd.v (p₃ - pd.p₁) ≠ 0`, it MUST be in `pd.events`!
    have hpts_mem : ∃ isRed : Bool, (isRed, p₃) ∈
        R.map (fun r ↦ (true, r)) ++ B.map (fun b ↦ (false, b)) := by
      rcases List.mem_append.mp hp₃ with hR3 | hB3
      · exact ⟨true, List.mem_append_left _ (List.mem_map.mpr ⟨p₃, hR3, rfl⟩)⟩
      · exact ⟨false, List.mem_append_right _ (List.mem_map.mpr ⟨p₃, hB3, rfl⟩)⟩
    rcases hpts_mem with ⟨isRed, hmem_pts⟩
    have hmem_perm := hperm.symm.mem_iff.mp hmem_pts
    rcases List.mem_append.mp hmem_perm with hC | hE
    · exfalso
      rcases List.mem_map.mp hC with ⟨x, hxC, hx_eq⟩
      have hq_eq : x.2.1 = p₃ := congr_arg Prod.snd hx_eq
      have hv0 := (hconst x hxC).1
      rw [hq_eq, hv_pd, hp1_eq] at hv0
      exact hvp3_ne hv0
    · rcases List.mem_map.mp hE with ⟨e, he_mem, he_eq⟩
      have hq_eq : e.q = p₃ := congr_arg Prod.snd he_eq
      have he_t := (hev e he_mem).2.2
      rw [hq_eq, hu_pd, hv_pd, hp1_eq] at he_t
      refine ⟨e, he_mem, ?_⟩
      let t3 := -inner ℝ (orthoVec (p₂ - p₁)) (p₃ - p₁) /
        inner ℝ (cross3 (p₂ - p₁) (orthoVec (p₂ - p₁))) (p₃ - p₁)
      let n3 := orthoVec (p₂ - p₁) + t3 • cross3 (p₂ - p₁) (orthoVec (p₂ - p₁))
      have hhT : (Plane3.mk (pd.u + e.t • pd.v) (inner ℝ (pd.u + e.t • pd.v) pd.p₁)
          (add_smul_ortho_ne_zero pd.hu pd.huv e.t)) =
          ⟨n3, inner ℝ n3 p₁, add_smul_ortho_ne_zero (orthoVec_ne_zero (p₂ - p₁))
            (by rw [real_inner_comm]; exact inner_cross3_right _ _) t3⟩ := by
        ext <;> simp [n3, t3, hu_pd, hv_pd, hp1_eq, he_t]
      dsimp only
      rw [hhT]
      exact hTcases

/-- Exact equality of `WedgeClassifier.region` depends only on the two closed halfspaces. -/
public theorem wedge_region_congr {a₁ b₁ a₂ b₂ : Plane3}
    (h1 : a₁.closedHalfspace = a₂.closedHalfspace)
    (h2 : b₁.closedHalfspace = b₂.closedHalfspace) :
    (WedgeClassifier.mk a₁ b₁).region = (WedgeClassifier.mk a₂ b₂).region := by
  ext p
  rw [WedgeClassifier.mem_region, WedgeClassifier.mem_region]
  have hp1 : p ∈ a₁.closedHalfspace ↔ p ∈ a₂.closedHalfspace := by rw [h1]
  have hp2 : p ∈ b₁.closedHalfspace ↔ p ∈ b₂.closedHalfspace := by rw [h2]
  rw [Plane3.mem_closedHalfspace, Plane3.mem_closedHalfspace] at hp1 hp2
  exact ⟨fun ⟨x, y⟩ ↦ ⟨hp1.mp x, hp2.mp y⟩, fun ⟨x, y⟩ ↦ ⟨hp1.mpr x, hp2.mpr y⟩⟩

/-- Exact equality of `DiwedgeClassifier.region` depends only on the two closed halfspaces. -/
public theorem diwedge_region_congr {a₁ b₁ a₂ b₂ : Plane3}
    (hne₁ : a₁.closedHalfspace ≠ b₁.closedHalfspace)
    (hne₂ : a₂.closedHalfspace ≠ b₂.closedHalfspace)
    (h1 : a₁.closedHalfspace = a₂.closedHalfspace)
    (h2 : b₁.closedHalfspace = b₂.closedHalfspace) :
    (DiwedgeClassifier.mk a₁ b₁ hne₁).region = (DiwedgeClassifier.mk a₂ b₂ hne₂).region := by
  have hneg : ∀ {u v : Plane3}, u.closedHalfspace = v.closedHalfspace →
      u.neg.closedHalfspace = v.neg.closedHalfspace := by
    intro u v huv
    have hopen : u.openHalfspace = v.openHalfspace := by
      rw [← Plane3.interior_closedHalfspace, ← Plane3.interior_closedHalfspace, huv]
    ext p
    rw [Plane3.mem_neg_closedHalfspace, Plane3.mem_neg_closedHalfspace]
    have hp : p ∈ u.openHalfspace ↔ p ∈ v.openHalfspace := by rw [hopen]
    rw [Plane3.mem_openHalfspace, Plane3.mem_openHalfspace] at hp
    constructor <;> intro hle <;> by_contra hlt <;> push Not at hlt
    · exact not_lt.mpr hle (hp.mpr hlt)
    · exact not_lt.mpr hle (hp.mp hlt)
  ext p
  rw [DiwedgeClassifier.mem_region, DiwedgeClassifier.mem_region]
  have hp1 : p ∈ a₁.closedHalfspace ↔ p ∈ a₂.closedHalfspace := by rw [h1]
  have hp2 : p ∈ b₁.closedHalfspace ↔ p ∈ b₂.closedHalfspace := by rw [h2]
  have hn1 : p ∈ a₁.neg.closedHalfspace ↔ p ∈ a₂.neg.closedHalfspace := by rw [hneg h1]
  have hn2 : p ∈ b₁.neg.closedHalfspace ↔ p ∈ b₂.neg.closedHalfspace := by rw [hneg h2]
  rw [Plane3.mem_closedHalfspace, Plane3.mem_closedHalfspace] at hp1 hp2
  rw [Plane3.mem_neg_closedHalfspace, Plane3.mem_neg_closedHalfspace] at hn1 hn2
  tauto


end Papers.arxiv_2607_19754
