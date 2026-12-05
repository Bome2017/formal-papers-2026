module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo V. L. Barboza, Robert Sabourin,
   Rafael M. O. Cruz, "Online K-d tree for approximate neighborhood search in data streams",
   arXiv:2606.02752, https://arxiv.org/abs/2606.02752. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Distance Functions and K-d Tree Split Criteria

Formalizes the distance functions and single-coordinate subtree split criteria from Section 3 of
Barboza, Sabourin, and Cruz, *Online K-d tree for approximate neighborhood search in data streams*
(`arXiv:2606.02752`, `main.tex:244, 357-371`).

## Main definitions

* `canberraCoord`: the one-dimensional Canberra term `|a - b| / (|a| + |b|)` (with `0 / 0 = 0`).
* `canberraDist`: the Canberra distance on `EuclideanSpace ℝ (Fin d)` (Eq. `eq:canberra`,
  `main.tex:359-362`).
* `minkowskiDist`: the `L^p` Minkowski distance on `EuclideanSpace ℝ (Fin d)` via `PiLp p`.
* `manhattanDist`: the `L^1` Manhattan distance (`minkowskiDist 1`).
* `minkowskiSplitCriterion`: the Minkowski split criterion `|q s - x s|` (`main.tex:244`).
* `canberraSplitCriterion`: the Canberra split criterion `|q s - x s| / (|q s| + |x s|)`
  (`main.tex:364`).
* `IsSplitLowerBound`: abstract coordinate-separation lower-bound condition ensuring K-d tree
  subtree pruning soundness.

## Main results

* `canberraCoord_triangle`, `canberraDist_triangle`, `canberraDist_eq_zero_iff`: full metric
  axioms for the Canberra distance on `EuclideanSpace ℝ (Fin d)`.
* `canberraCoord_antitone_of_le`, `canberraCoord_monotone_of_le`: unimodality of the 1D Canberra
  coordinate term around the query coordinate.
* `isSplitLowerBound_minkowski`, `isSplitLowerBound_euclidean`, `isSplitLowerBound_manhattan`,
  `isSplitLowerBound_canberra`: soundness of the Minkowski and Canberra K-d tree split criteria.
* `canberraSplitCriterion_le_one`: the unit upper bound underlying the single-dimension Canberra
  pruning barrier in high-dimensional spaces (`main.tex:371`).
-/

public section

namespace Papers.arxiv_2606_02752

open scoped ENNReal

/-! ### One-dimensional Canberra coordinate term -/

/-- One-dimensional Canberra distance term `|a - b| / (|a| + |b|)` with the standard convention
`0 / 0 = 0` when `a = b = 0` (`main.tex:359-364`, Eq. `eq:canberra`). -/
noncomputable def canberraCoord (a b : ℝ) : ℝ :=
  |a - b| / (|a| + |b|)

/-- Formula for `canberraCoord` on explicit real numbers. -/
theorem canberraCoord_eq (a b : ℝ) : canberraCoord a b = |a - b| / (|a| + |b|) := by
  rfl

/-- The 1D Canberra term is nonnegative. -/
theorem canberraCoord_nonneg (a b : ℝ) : 0 ≤ canberraCoord a b := by
  unfold canberraCoord
  positivity

/-- The 1D Canberra term vanishes on equal coordinates. -/
@[simp]
theorem canberraCoord_self (a : ℝ) : canberraCoord a a = 0 := by
  simp [canberraCoord]

/-- The 1D Canberra term is symmetric. -/
theorem canberraCoord_comm (a b : ℝ) : canberraCoord a b = canberraCoord b a := by
  simp only [canberraCoord, abs_sub_comm, add_comm]

/-- Negating both arguments leaves the 1D Canberra term invariant. -/
theorem canberraCoord_neg_neg (a b : ℝ) : canberraCoord (-a) (-b) = canberraCoord a b := by
  unfold canberraCoord
  rw [show -a - -b = -(a - b) by ring, abs_neg, abs_neg, abs_neg]

/-- The 1D Canberra term is bounded above by `1`. -/
theorem canberraCoord_le_one (a b : ℝ) : canberraCoord a b ≤ 1 := by
  unfold canberraCoord
  by_cases h : |a| + |b| = 0
  · simp [h]
  · have hpos : 0 < |a| + |b| := lt_of_le_of_ne (by positivity) (Ne.symm h)
    rw [div_le_one hpos]
    exact abs_sub a b

/-- The 1D Canberra term equals `0` if and only if the two coordinates coincide. -/
theorem canberraCoord_eq_zero_iff (a b : ℝ) : canberraCoord a b = 0 ↔ a = b := by
  constructor
  · intro h
    unfold canberraCoord at h
    rcases div_eq_zero_iff.mp h with hnum | hden
    · exact sub_eq_zero.mp (abs_eq_zero.mp hnum)
    · have ha : |a| = 0 := by linarith [abs_nonneg a, abs_nonneg b]
      have hb : |b| = 0 := by linarith [abs_nonneg a, abs_nonneg b]
      rw [abs_eq_zero.mp ha, abs_eq_zero.mp hb]
  · rintro rfl
    exact canberraCoord_self a

/-- When one coordinate is `0` and the other is nonzero, the 1D Canberra term equals `1`. -/
theorem canberraCoord_zero_left {b : ℝ} (hb : b ≠ 0) : canberraCoord 0 b = 1 := by
  unfold canberraCoord
  simp [abs_ne_zero.mpr hb]

/-- When the second coordinate is `0` and the first is nonzero, the 1D Canberra term equals `1`. -/
theorem canberraCoord_zero_right {a : ℝ} (ha : a ≠ 0) : canberraCoord a 0 = 1 := by
  rw [canberraCoord_comm]
  exact canberraCoord_zero_left ha

/-- When `a` and `b` have opposite signs (`a ≤ 0 ≤ b` or `b ≤ 0 ≤ a`) and are not both zero,
their 1D Canberra term equals `1`. -/
theorem canberraCoord_eq_one_of_mul_nonpos {a b : ℝ} (hmul : a * b ≤ 0) (hne : a ≠ 0 ∨ b ≠ 0) :
    canberraCoord a b = 1 := by
  unfold canberraCoord
  have hden : 0 < |a| + |b| := by
    rcases hne with ha | hb
    · exact add_pos_of_pos_of_nonneg (abs_pos.mpr ha) (abs_nonneg b)
    · exact add_pos_of_nonneg_of_pos (abs_nonneg a) (abs_pos.mpr hb)
  have hnum : |a - b| = |a| + |b| := by
    rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
    · have hzero : a * b = 0 := le_antisymm hmul (mul_nonneg_of_nonpos_of_nonpos ha hb)
      rcases mul_eq_zero.mp hzero with rfl | rfl <;> simp
    · rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonpos (sub_nonpos.mpr (le_trans ha hb))]
      ring
    · rw [abs_of_nonneg ha, abs_of_nonpos hb, abs_of_nonneg (sub_nonneg.mpr (le_trans hb ha))]
      ring
    · have hzero : a * b = 0 := le_antisymm hmul (mul_nonneg ha hb)
      rcases mul_eq_zero.mp hzero with rfl | rfl <;> simp
  rw [hnum, div_self (ne_of_gt hden)]

/-- Monotonicity on positive coordinates: for `0 < q ≤ x₁ ≤ x₂`,
`canberraCoord q x₁ ≤ canberraCoord q x₂`. -/
private lemma canberraCoord_mono_pos {q x₁ x₂ : ℝ} (hq : 0 < q) (h1 : q ≤ x₁) (h2 : x₁ ≤ x₂) :
    canberraCoord q x₁ ≤ canberraCoord q x₂ := by
  unfold canberraCoord
  have hx1 : 0 < x₁ := lt_of_lt_of_le hq h1
  have hx2 : 0 < x₂ := lt_of_lt_of_le hx1 h2
  rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr (le_trans h1 h2)),
      abs_of_pos hq, abs_of_pos hx1, abs_of_pos hx2]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Antitonicity on positive coordinates below `q`: for `0 ≤ x₁ ≤ x₂ ≤ q` with `0 < q`,
`canberraCoord q x₂ ≤ canberraCoord q x₁`. -/
private lemma canberraCoord_anti_nonneg {q x₁ x₂ : ℝ} (hq : 0 < q) (hx1 : 0 ≤ x₁)
    (h12 : x₁ ≤ x₂) (h2q : x₂ ≤ q) :
    canberraCoord q x₂ ≤ canberraCoord q x₁ := by
  unfold canberraCoord
  have hx2 : 0 ≤ x₂ := le_trans hx1 h12
  rw [abs_of_nonneg (sub_nonneg.mpr h2q), abs_of_nonneg (sub_nonneg.mpr (le_trans h12 h2q)),
      abs_of_pos hq, abs_of_nonneg hx1, abs_of_nonneg hx2]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Unimodality on the right of `q`: as `x` moves further above `q`, `canberraCoord q x` is
non-decreasing. -/
theorem canberraCoord_monotone_of_le {q x₁ x₂ : ℝ} (h1 : q ≤ x₁) (h2 : x₁ ≤ x₂) :
    canberraCoord q x₁ ≤ canberraCoord q x₂ := by
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · rcases le_or_gt x₂ 0 with hx2 | hx2
    · rw [← canberraCoord_neg_neg q x₁, ← canberraCoord_neg_neg q x₂]
      exact canberraCoord_anti_nonneg (neg_pos.mpr hq) (neg_nonneg.mpr hx2)
        (neg_le_neg h2) (neg_le_neg h1)
    · calc
        canberraCoord q x₁ ≤ 1 := canberraCoord_le_one q x₁
        _ = canberraCoord q x₂ := (canberraCoord_eq_one_of_mul_nonpos
          (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hq) (le_of_lt hx2))
          (Or.inl (ne_of_lt hq))).symm
  · rcases eq_or_lt_of_le h1 with rfl | hx1
    · rw [canberraCoord_self]
      exact canberraCoord_nonneg 0 x₂
    · rw [canberraCoord_zero_left (ne_of_gt hx1),
          canberraCoord_zero_left (ne_of_gt (lt_of_lt_of_le hx1 h2))]
  · exact canberraCoord_mono_pos hq h1 h2

/-- Unimodality on the left of `q`: as `x` moves further below `q`, `canberraCoord q x` is
non-decreasing. -/
theorem canberraCoord_antitone_of_le {q x₁ x₂ : ℝ} (h1 : x₁ ≤ x₂) (h2 : x₂ ≤ q) :
    canberraCoord q x₂ ≤ canberraCoord q x₁ := by
  rw [← canberraCoord_neg_neg q x₂, ← canberraCoord_neg_neg q x₁]
  exact canberraCoord_monotone_of_le (neg_le_neg h2) (neg_le_neg h1)

/-- Whenever `pivot` lies between `q` and `x`, the 1D Canberra distance from `q` to `pivot`
lower-bounds the 1D Canberra distance from `q` to `x`. -/
theorem canberraCoord_le_of_between {q pivot x : ℝ}
    (h : (x ≤ pivot ∧ pivot ≤ q) ∨ (q ≤ pivot ∧ pivot ≤ x)) :
    canberraCoord q pivot ≤ canberraCoord q x := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact canberraCoord_antitone_of_le h1 h2
  · exact canberraCoord_monotone_of_le h1 h2

/-- Triangle inequality for the 1D Canberra coordinate term on positive ordered triples
`0 < a ≤ b ≤ c`. -/
private lemma canberraCoord_triangle_pos_ordered {a b c : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    canberraCoord a c ≤ canberraCoord a b + canberraCoord b c := by
  unfold canberraCoord
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  rw [abs_of_nonpos (sub_nonpos.mpr (le_trans hab hbc)),
      abs_of_nonpos (sub_nonpos.mpr hab),
      abs_of_nonpos (sub_nonpos.mpr hbc),
      abs_of_pos ha, abs_of_pos hb, abs_of_pos hc]
  have h1 : 0 < a + c := by linarith
  have h2 : 0 < a + b := by linarith
  have h3 : 0 < b + c := by linarith
  rw [div_add_div _ _ (ne_of_gt h2) (ne_of_gt h3), div_le_div_iff₀ h1 (mul_pos h2 h3)]
  have hprod : 0 ≤ (c - a) * (b - a) * (c - b) := by
    have hca : 0 ≤ c - a := by linarith
    have hba : 0 ≤ b - a := by linarith
    have hcb : 0 ≤ c - b := by linarith
    positivity
  nlinarith

/-- Triangle inequality for the 1D Canberra coordinate term on all real triples. -/
theorem canberraCoord_triangle (a b c : ℝ) :
    canberraCoord a c ≤ canberraCoord a b + canberraCoord b c := by
  wlog hac : a ≤ c generalizing a c
  · rw [canberraCoord_comm a c, add_comm, canberraCoord_comm a b, canberraCoord_comm b c]
    exact this c a (le_of_not_ge hac)
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hc0 : c = 0
    · subst hc0
      rw [canberraCoord_self]
      linarith [canberraCoord_nonneg 0 b, canberraCoord_nonneg b 0]
    · by_cases hb0 : b = 0
      · subst hb0
        rw [canberraCoord_self, zero_add]
      · calc
          canberraCoord 0 c = 1 := canberraCoord_zero_left hc0
          _ = canberraCoord 0 b := (canberraCoord_zero_left hb0).symm
          _ ≤ canberraCoord 0 b + canberraCoord b c :=
            le_add_of_nonneg_right (canberraCoord_nonneg b c)
  · by_cases hc0 : c = 0
    · subst hc0
      by_cases hb0 : b = 0
      · subst hb0
        rw [canberraCoord_self, add_zero]
      · calc
          canberraCoord a 0 = 1 := canberraCoord_zero_right ha0
          _ = canberraCoord b 0 := (canberraCoord_zero_right hb0).symm
          _ ≤ canberraCoord a b + canberraCoord b 0 :=
            le_add_of_nonneg_left (canberraCoord_nonneg a b)
    · by_cases hb0 : b = 0
      · subst hb0
        rw [canberraCoord_zero_right ha0, canberraCoord_zero_left hc0]
        linarith [canberraCoord_le_one a c]
      · rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
        · rcases lt_or_gt_of_ne hc0 with hc_neg | hc_pos
          · rw [← canberraCoord_neg_neg a c, ← canberraCoord_neg_neg a b,
                ← canberraCoord_neg_neg b c]
            rcases lt_or_gt_of_ne hb0 with hb_neg | hb_pos
            · rcases le_total b a with hba | hab
              · calc
                  canberraCoord (-a) (-c) ≤ canberraCoord (-b) (-c) := by
                    rw [canberraCoord_comm (-a) (-c), canberraCoord_comm (-b) (-c)]
                    exact canberraCoord_monotone_of_le (neg_le_neg hac) (neg_le_neg hba)
                  _ ≤ canberraCoord (-a) (-b) + canberraCoord (-b) (-c) :=
                    le_add_of_nonneg_left (canberraCoord_nonneg (-a) (-b))
              · rcases le_total b c with hbc | hcb
                · rw [canberraCoord_comm (-a) (-c), add_comm,
                      canberraCoord_comm (-a) (-b), canberraCoord_comm (-b) (-c)]
                  exact canberraCoord_triangle_pos_ordered
                    (neg_pos.mpr hc_neg) (neg_le_neg hbc) (neg_le_neg hab)
                · calc
                    canberraCoord (-a) (-c) ≤ canberraCoord (-a) (-b) :=
                      canberraCoord_antitone_of_le (neg_le_neg hcb) (neg_le_neg hac)
                    _ ≤ canberraCoord (-a) (-b) + canberraCoord (-b) (-c) :=
                      le_add_of_nonneg_right (canberraCoord_nonneg (-b) (-c))
            · have h1 : canberraCoord (-a) (-b) = 1 :=
                canberraCoord_eq_one_of_mul_nonpos
                  (mul_nonpos_of_nonneg_of_nonpos (le_of_lt (neg_pos.mpr ha_neg))
                    (le_of_lt (neg_lt_zero.mpr hb_pos)))
                  (Or.inl (ne_of_gt (neg_pos.mpr ha_neg)))
              linarith [canberraCoord_le_one (-a) (-c), canberraCoord_nonneg (-b) (-c)]
          · rcases lt_or_gt_of_ne hb0 with hb_neg | hb_pos
            · have h1 : canberraCoord b c = 1 :=
                canberraCoord_eq_one_of_mul_nonpos
                  (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hb_neg) (le_of_lt hc_pos))
                  (Or.inl hb0)
              linarith [canberraCoord_le_one a c, canberraCoord_nonneg a b]
            · have h1 : canberraCoord a b = 1 :=
                canberraCoord_eq_one_of_mul_nonpos
                  (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha_neg) (le_of_lt hb_pos))
                  (Or.inl ha0)
              linarith [canberraCoord_le_one a c, canberraCoord_nonneg b c]
        · have hc_pos : 0 < c := lt_of_lt_of_le ha_pos hac
          rcases lt_or_gt_of_ne hb0 with hb_neg | hb_pos
          · have h1 : canberraCoord a b = 1 :=
              canberraCoord_eq_one_of_mul_nonpos
                (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ha_pos) (le_of_lt hb_neg))
                (Or.inl ha0)
            linarith [canberraCoord_le_one a c, canberraCoord_nonneg b c]
          · rcases le_total b a with hba | hab
            · calc
                canberraCoord a c ≤ canberraCoord b c := by
                  rw [canberraCoord_comm a c, canberraCoord_comm b c]
                  exact canberraCoord_antitone_of_le hba hac
                _ ≤ canberraCoord a b + canberraCoord b c :=
                  le_add_of_nonneg_left (canberraCoord_nonneg a b)
            · rcases le_total b c with hbc | hcb
              · exact canberraCoord_triangle_pos_ordered ha_pos hab hbc
              · calc
                  canberraCoord a c ≤ canberraCoord a b :=
                    canberraCoord_monotone_of_le hac hcb
                  _ ≤ canberraCoord a b + canberraCoord b c :=
                    le_add_of_nonneg_right (canberraCoord_nonneg b c)

/-! ### Multidimensional distance functions on `EuclideanSpace ℝ (Fin d)` -/

/-- Canberra distance on `EuclideanSpace ℝ (Fin d)` (`main.tex:359-362`, Eq. `eq:canberra`):
`d(x, y) = ∑ i : Fin d, |x i - y i| / (|x i| + |y i|)`. -/
noncomputable def canberraDist {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, canberraCoord (x i) (y i)

/-- Explicit sum representation of `canberraDist`. -/
theorem canberraDist_eq_sum {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    canberraDist x y = ∑ i : Fin d, canberraCoord (x i) (y i) := by
  rfl

/-- The Canberra distance is nonnegative. -/
theorem canberraDist_nonneg {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ canberraDist x y :=
  Finset.sum_nonneg fun i _ ↦ canberraCoord_nonneg (x i) (y i)

/-- The Canberra distance from a point to itself is `0`. -/
@[simp]
theorem canberraDist_self {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    canberraDist x x = 0 := by
  simp [canberraDist]

/-- The Canberra distance is symmetric. -/
theorem canberraDist_comm {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    canberraDist x y = canberraDist y x := by
  unfold canberraDist
  refine Finset.sum_congr rfl fun i _ ↦ canberraCoord_comm (x i) (y i)

/-- Each coordinate's 1D Canberra term lower-bounds the full Canberra distance. -/
theorem canberraCoord_le_canberraDist {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (s : Fin d) :
    canberraCoord (x s) (y s) ≤ canberraDist x y := by
  unfold canberraDist
  exact Finset.single_le_sum (fun i _ ↦ canberraCoord_nonneg (x i) (y i)) (Finset.mem_univ s)

/-- The Canberra distance is bounded above by the ambient dimension `d`. -/
theorem canberraDist_le_dim {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    canberraDist x y ≤ d := by
  unfold canberraDist
  calc
    ∑ i : Fin d, canberraCoord (x i) (y i) ≤ ∑ _i : Fin d, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ canberraCoord_le_one (x i) (y i)
    _ = d := by simp

/-- Identity of indiscernibles for Canberra distance: `canberraDist x y = 0 ↔ x = y`. -/
theorem canberraDist_eq_zero_iff {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    canberraDist x y = 0 ↔ x = y := by
  constructor
  · intro h
    unfold canberraDist at h
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ canberraCoord_nonneg (x i) (y i))] at h
    ext i
    exact (canberraCoord_eq_zero_iff (x i) (y i)).mp (h i (Finset.mem_univ i))
  · rintro rfl
    exact canberraDist_self x

/-- Triangle inequality for Canberra distance on `EuclideanSpace ℝ (Fin d)`. -/
theorem canberraDist_triangle {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    canberraDist x z ≤ canberraDist x y + canberraDist y z := by
  unfold canberraDist
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ canberraCoord_triangle (x i) (y i) (z i)

/-- Minkowski `L^p` distance on `EuclideanSpace ℝ (Fin d)`, defined canonically via Mathlib's
`PiLp p` metric (`main.tex:244`). -/
noncomputable def minkowskiDist {d : ℕ} (p : ℝ≥0∞) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dist (WithLp.toLp p (WithLp.ofLp x)) (WithLp.toLp p (WithLp.ofLp y))

/-- Manhattan (`L^1`) distance on `EuclideanSpace ℝ (Fin d)` (`main.tex:244`). -/
noncomputable def manhattanDist {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  minkowskiDist 1 x y

/-- The Minkowski `L^p` distance is nonnegative for `1 ≤ p`. -/
theorem minkowskiDist_nonneg {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ minkowskiDist p x y := by
  unfold minkowskiDist
  exact dist_nonneg

/-- The Manhattan (`L^1`) distance is nonnegative. -/
theorem manhattanDist_nonneg {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ manhattanDist x y :=
  minkowskiDist_nonneg 1 x y

/-- The Minkowski `L^p` distance from a point to itself is `0` for `1 ≤ p`. -/
@[simp]
theorem minkowskiDist_self {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : EuclideanSpace ℝ (Fin d)) :
    minkowskiDist p x x = 0 := by
  unfold minkowskiDist
  exact dist_self _

/-- The Minkowski `L^p` distance is symmetric for `1 ≤ p`. -/
theorem minkowskiDist_comm {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x y : EuclideanSpace ℝ (Fin d)) :
    minkowskiDist p x y = minkowskiDist p y x := by
  unfold minkowskiDist
  exact dist_comm _ _

/-- Triangle inequality for the Minkowski `L^p` distance (`1 ≤ p`). -/
theorem minkowskiDist_triangle {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x y z : EuclideanSpace ℝ (Fin d)) :
    minkowskiDist p x z ≤ minkowskiDist p x y + minkowskiDist p y z := by
  unfold minkowskiDist
  exact dist_triangle _ _ _

/-- For `p = 2`, `minkowskiDist 2` coincides identically with `dist` on
`EuclideanSpace ℝ (Fin d)`. -/
@[simp]
theorem minkowskiDist_two_eq_dist {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    minkowskiDist 2 x y = dist x y := by
  unfold minkowskiDist
  rfl

/-- Explicit sum-of-absolute-differences formula for the Manhattan (`L^1`) distance. -/
theorem manhattanDist_eq_sum_abs {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    manhattanDist x y = ∑ i : Fin d, |x i - y i| := by
  unfold manhattanDist minkowskiDist
  rw [PiLp.dist_eq_of_L1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Real.dist_eq (x i) (y i)

/-- Every coordinate difference `|x s - y s|` lower-bounds `minkowskiDist p x y` for `1 ≤ p`. -/
theorem abs_sub_le_minkowskiDist {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (x y : EuclideanSpace ℝ (Fin d)) (s : Fin d) :
    |x s - y s| ≤ minkowskiDist p x y := by
  unfold minkowskiDist
  have h := PiLp.norm_apply_le (p := p)
    (WithLp.toLp p (WithLp.ofLp x) - WithLp.toLp p (WithLp.ofLp y)) s
  simpa [dist_eq_norm, Real.norm_eq_abs] using h

/-- Every coordinate difference `|x s - y s|` lower-bounds the Manhattan distance. -/
theorem abs_sub_le_manhattanDist {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (s : Fin d) :
    |x s - y s| ≤ manhattanDist x y :=
  abs_sub_le_minkowskiDist (p := 1) x y s

/-! ### Split criteria and K-d tree subtree lower-bound property -/

/-- Minkowski K-d tree split criterion `c = |q[s] - pivot[s]|` (`main.tex:244`). -/
noncomputable def minkowskiSplitCriterion {d : ℕ}
    (q pivot : EuclideanSpace ℝ (Fin d)) (s : Fin d) : ℝ :=
  |q s - pivot s|

/-- Canberra K-d tree split criterion `c = |q[s] - pivot[s]| / (|q[s]| + |pivot[s]|)`
(`main.tex:364`). -/
noncomputable def canberraSplitCriterion {d : ℕ}
    (q pivot : EuclideanSpace ℝ (Fin d)) (s : Fin d) : ℝ :=
  canberraCoord (q s) (pivot s)

/-- Explicit coordinate formula for `canberraSplitCriterion`. -/
theorem canberraSplitCriterion_eq {d : ℕ} (q pivot : EuclideanSpace ℝ (Fin d)) (s : Fin d) :
    canberraSplitCriterion q pivot s = canberraCoord (q s) (pivot s) := by
  rfl

/-- The Canberra split criterion never exceeds `1` (`main.tex:364, 371`). -/
theorem canberraSplitCriterion_le_one {d : ℕ} (q pivot : EuclideanSpace ℝ (Fin d)) (s : Fin d) :
    canberraSplitCriterion q pivot s ≤ 1 :=
  canberraCoord_le_one (q s) (pivot s)

/-- A distance function `distFn` and single-coordinate split criterion `splitCrit` satisfy the
K-d subtree pruning lower-bound property when `splitCrit q pivot s ≤ distFn q x` whenever the
split coordinate `pivot s` separates `q s` from `x s` (covering both opposite-subtree cases of
Algorithm 1, `main.tex:184-185, 263-273`). -/
def IsSplitLowerBound {d : ℕ}
    (distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (splitCrit : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ) : Prop :=
  ∀ (q pivot x : EuclideanSpace ℝ (Fin d)) (s : Fin d),
    ((x s < pivot s ∧ pivot s ≤ q s) ∨ (q s < pivot s ∧ pivot s ≤ x s)) →
      splitCrit q pivot s ≤ distFn q x

/-- Apply an `IsSplitLowerBound` witness to obtain `splitCrit q pivot s ≤ distFn q x` whenever
`pivot s` separates `q s` from `x s`. -/
theorem IsSplitLowerBound.le_dist {d : ℕ}
    {distFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {splitCrit : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    (h : IsSplitLowerBound distFn splitCrit) {q pivot x : EuclideanSpace ℝ (Fin d)} {s : Fin d}
    (hsep : (x s < pivot s ∧ pivot s ≤ q s) ∨ (q s < pivot s ∧ pivot s ≤ x s)) :
    splitCrit q pivot s ≤ distFn q x :=
  h q pivot x s hsep

/-- Soundness of the Minkowski split criterion `|q[s] - pivot[s]|` for every `L^p` Minkowski
distance with `1 ≤ p ≤ ∞` (`main.tex:244`). -/
theorem isSplitLowerBound_minkowski {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsSplitLowerBound (minkowskiDist (d := d) p) minkowskiSplitCriterion := by
  intro q pivot x s hsep
  unfold minkowskiSplitCriterion
  have hcoord : |q s - pivot s| ≤ |q s - x s| := by
    rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
  exact le_trans hcoord (abs_sub_le_minkowskiDist (p := p) q x s)

/-- Soundness of the Minkowski split criterion for Euclidean distance (`main.tex:244`). -/
theorem isSplitLowerBound_euclidean {d : ℕ} :
    IsSplitLowerBound (dist : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
      minkowskiSplitCriterion :=
  isSplitLowerBound_minkowski (d := d) 2

/-- Soundness of the Minkowski split criterion for Manhattan distance (`main.tex:244`). -/
theorem isSplitLowerBound_manhattan {d : ℕ} :
    IsSplitLowerBound (manhattanDist (d := d)) minkowskiSplitCriterion :=
  isSplitLowerBound_minkowski (d := d) 1

/-- Soundness of the Canberra split criterion `|q[s] - pivot[s]| / (|q[s]| + |pivot[s]|)` for
Canberra distance (`main.tex:359-364`, Eq. `eq:canberra`). -/
theorem isSplitLowerBound_canberra {d : ℕ} :
    IsSplitLowerBound (canberraDist (d := d)) canberraSplitCriterion := by
  intro q pivot x s hsep
  unfold canberraSplitCriterion
  have hbetween : (x s ≤ pivot s ∧ pivot s ≤ q s) ∨ (q s ≤ pivot s ∧ pivot s ≤ x s) := by
    rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨le_of_lt h1, h2⟩
    · exact Or.inr ⟨le_of_lt h1, h2⟩
  exact le_trans (canberraCoord_le_of_between hbetween) (canberraCoord_le_canberraDist q x s)

end Papers.arxiv_2606_02752
