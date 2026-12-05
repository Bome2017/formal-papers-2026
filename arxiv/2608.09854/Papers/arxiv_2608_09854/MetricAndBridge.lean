module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Bose, Jean Lou de Carufel, Anil
   Maheshwari, Bobby Miraftab, Michiel Smid, Leonidas Theocharous, "On the Spanning Ratio of the
   Greedy Triangulation for Convex Point Sets", arXiv:2608.09854,
   https://arxiv.org/abs/2608.09854. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09854.LocalChains

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Metric Region Bounds, Bridge Paths, and Nonemptiness of `R₁`

Formalizes the regions `Q₁, Q₂, R₁, R₂, R₃, R₄`, Observation 6 (`obs:metric-bounds`),
Lemma 4 (`lem:bridge-short-path`), Lemma 5 (`lem:R1-nonempty`), and the cyclic arc
characterizations for `LocalChainsConfig` in `arXiv:2608.09854`.

## Main definitions

* `inQ1`, `inQ2`, `inR1`, `inR2`, `inR3`, `inR4`, `leftOfQ2`, `rightOfQ2`.
* `LocalChainsConfig.HasBridge`.

## Main results

* Observation 6 (`obs:metric-bounds`): `dist_lt_of_inQ1`, `dist_lt_of_inR1_or_inR2`,
  `dist_lt_of_inR3_or_inR4`, `dist_lt_of_inR1_of_x_le`, `dist_lt_of_inR4_of_x_ge`,
  `dist_lt_of_inR4_not_inR1`, `dist_lt_of_inR1_not_inR4`, `dist_gt_of_inQ1_outsideQ2`,
  `dist_gt_of_leftOfQ2_inR4`, `dist_gt_of_rightOfQ2_inR1`, `dist_gt_of_leftOfQ2_rightOfQ2`.
* `LocalChainsConfig.cycOrder_upper_lower_iff`, `LocalChainsConfig.cycOrder_lower_upper_iff`.
* `LocalChainsConfig.graphDist_le_kappaGT_of_bridge` (Lemma `lem:bridge-short-path`).
* `LocalChainsConfig.exists_mem_R1_of_no_bridge` (Lemma `lem:R1-nonempty`).
-/

public section

namespace Papers.arxiv_2608_09854

open Set

/-! ### Rectangles `Q₁`, `Q₂` and regions `R₁`, `R₂`, `R₃`, `R₄` -/

/-- Inner rectangle `Q₁ = [-4/5 L, 4/5 L] × [-12/17 L, 12/17 L]`. -/
def inQ1 (L : ℝ) (p : Point) : Prop :=
  |p 0| ≤ (4 / 5 : ℝ) * L ∧ |p 1| ≤ (12 / 17 : ℝ) * L

/-- Outer rectangle `Q₂ = [-3L, 3L] × [-12/17 L, 12/17 L]`. -/
def inQ2 (L : ℝ) (p : Point) : Prop :=
  |p 0| ≤ 3 * L ∧ |p 1| ≤ (12 / 17 : ℝ) * L

/-- Left outer strip `R₁ = (Q₂ \ Q₁) ∩ {x < 0}`. -/
def inR1 (L : ℝ) (p : Point) : Prop :=
  inQ2 L p ∧ ¬ inQ1 L p ∧ p 0 < 0

/-- Left inner half `R₂ = Q₁ ∩ {x ≤ 0}`. -/
def inR2 (L : ℝ) (p : Point) : Prop :=
  inQ1 L p ∧ p 0 ≤ 0

/-- Right inner half `R₃ = Q₁ ∩ {x > 0}`. -/
def inR3 (L : ℝ) (p : Point) : Prop :=
  inQ1 L p ∧ 0 < p 0

/-- Right outer strip `R₄ = (Q₂ \ Q₁) ∩ {x > 0}`. -/
def inR4 (L : ℝ) (p : Point) : Prop :=
  inQ2 L p ∧ ¬ inQ1 L p ∧ 0 < p 0

/-- Strictly to the left of `Q₂`: `x < -3L`. -/
def leftOfQ2 (L : ℝ) (p : Point) : Prop := p 0 < -3 * L

/-- Strictly to the right of `Q₂`: `3L < x`. -/
def rightOfQ2 (L : ℝ) (p : Point) : Prop := 3 * L < p 0

theorem inQ1_iff (L : ℝ) (p : Point) :
    inQ1 L p ↔ |p 0| ≤ (4 / 5 : ℝ) * L ∧ |p 1| ≤ (12 / 17 : ℝ) * L := by rfl

theorem inQ2_iff (L : ℝ) (p : Point) :
    inQ2 L p ↔ |p 0| ≤ 3 * L ∧ |p 1| ≤ (12 / 17 : ℝ) * L := by rfl

theorem inR1_iff (L : ℝ) (p : Point) :
    inR1 L p ↔ inQ2 L p ∧ ¬ inQ1 L p ∧ p 0 < 0 := by rfl

theorem inR2_iff (L : ℝ) (p : Point) : inR2 L p ↔ inQ1 L p ∧ p 0 ≤ 0 := by rfl

theorem inR3_iff (L : ℝ) (p : Point) : inR3 L p ↔ inQ1 L p ∧ 0 < p 0 := by rfl

theorem inR4_iff (L : ℝ) (p : Point) :
    inR4 L p ↔ inQ2 L p ∧ ¬ inQ1 L p ∧ 0 < p 0 := by rfl

theorem leftOfQ2_iff (L : ℝ) (p : Point) : leftOfQ2 L p ↔ p 0 < -3 * L := by rfl

theorem rightOfQ2_iff (L : ℝ) (p : Point) : rightOfQ2 L p ↔ 3 * L < p 0 := by rfl

theorem inQ1_abs_x {L : ℝ} {p : Point} (h : inQ1 L p) : |p 0| ≤ (4 / 5 : ℝ) * L := h.1

theorem inQ1_abs_y {L : ℝ} {p : Point} (h : inQ1 L p) : |p 1| ≤ (12 / 17 : ℝ) * L := h.2

theorem inQ2_abs_x {L : ℝ} {p : Point} (h : inQ2 L p) : |p 0| ≤ 3 * L := h.1

theorem inQ2_abs_y {L : ℝ} {p : Point} (h : inQ2 L p) : |p 1| ≤ (12 / 17 : ℝ) * L := h.2

theorem inR1_inQ2 {L : ℝ} {p : Point} (h : inR1 L p) : inQ2 L p := h.1

theorem inR1_not_inQ1 {L : ℝ} {p : Point} (h : inR1 L p) : ¬ inQ1 L p := h.2.1

theorem inR4_inQ2 {L : ℝ} {p : Point} (h : inR4 L p) : inQ2 L p := h.1

theorem inR4_not_inQ1 {L : ℝ} {p : Point} (h : inR4 L p) : ¬ inQ1 L p := h.2.1

theorem inQ1_imp_inQ2 {L : ℝ} (hL : 0 < L) {p : Point} (hp : inQ1 L p) : inQ2 L p :=
  ⟨by linarith [hp.1], hp.2⟩

theorem inR1_coords {L : ℝ} (hL : 0 < L) {p : Point} :
    inR1 L p ↔ -3 * L ≤ p 0 ∧ p 0 < -(4 / 5 : ℝ) * L ∧ |p 1| ≤ (12 / 17 : ℝ) * L := by
  rw [inR1_iff, inQ2_iff, inQ1_iff]
  constructor
  · rintro ⟨⟨hx2, hy⟩, hnot1, hneg⟩
    have hx1 : (4 / 5 : ℝ) * L < |p 0| := by
      by_contra hle; push Not at hle; exact hnot1 ⟨hle, hy⟩
    rw [abs_of_neg hneg] at hx1
    rw [abs_le] at hx2
    exact ⟨by linarith [hx2.1], by linarith, hy⟩
  · rintro ⟨hlo, hhi, hy⟩
    refine ⟨⟨abs_le.mpr ⟨by linarith, by linarith⟩, hy⟩, ?_, by linarith⟩
    intro h1
    have := (abs_le.mp h1.1).1
    linarith

theorem inR4_coords {L : ℝ} (hL : 0 < L) {p : Point} :
    inR4 L p ↔ (4 / 5 : ℝ) * L < p 0 ∧ p 0 ≤ 3 * L ∧ |p 1| ≤ (12 / 17 : ℝ) * L := by
  rw [inR4_iff, inQ2_iff, inQ1_iff]
  constructor
  · rintro ⟨⟨hx2, hy⟩, hnot1, hpos⟩
    have hx1 : (4 / 5 : ℝ) * L < |p 0| := by
      by_contra hle; push Not at hle; exact hnot1 ⟨hle, hy⟩
    rw [abs_of_pos hpos] at hx1
    rw [abs_le] at hx2
    exact ⟨hx1, hx2.2, hy⟩
  · rintro ⟨hlo, hhi, hy⟩
    refine ⟨⟨abs_le.mpr ⟨by linarith, hhi⟩, hy⟩, ?_, by linarith⟩
    intro h1
    have := (abs_le.mp h1.1).2
    linarith

theorem inQ2_partition {L : ℝ} (hL : 0 < L) {p : Point} :
    inQ2 L p ↔ inR1 L p ∨ inQ1 L p ∨ inR4 L p := by
  constructor
  · intro hp
    by_cases h1 : inQ1 L p
    · exact Or.inr (Or.inl h1)
    · have hgt : (4 / 5 : ℝ) * L < |p 0| := by
        by_contra hle; push Not at hle; exact h1 ⟨hle, hp.2⟩
      rcases lt_or_ge (p 0) 0 with hneg | hnn
      · exact Or.inl ⟨hp, h1, hneg⟩
      · have hpos : 0 < p 0 := by rw [abs_of_nonneg hnn] at hgt; linarith
        exact Or.inr (Or.inr ⟨hp, h1, hpos⟩)
  · rintro (h | h | h)
    · exact h.1
    · exact inQ1_imp_inQ2 hL h
    · exact h.1

theorem inQ1_reflectY (L : ℝ) (p : Point) : inQ1 L (reflectY p) ↔ inQ1 L p := by
  simp [inQ1_iff]

theorem inQ2_reflectY (L : ℝ) (p : Point) : inQ2 L (reflectY p) ↔ inQ2 L p := by
  simp [inQ2_iff]

theorem inR1_reflectY (L : ℝ) (p : Point) : inR1 L (reflectY p) ↔ inR1 L p := by
  simp [inR1_iff, inQ2_reflectY, inQ1_reflectY]

theorem inR4_reflectY (L : ℝ) (p : Point) : inR4 L (reflectY p) ↔ inR4 L p := by
  simp [inR4_iff, inQ2_reflectY, inQ1_reflectY]

theorem leftOfQ2_reflectY (L : ℝ) (p : Point) : leftOfQ2 L (reflectY p) ↔ leftOfQ2 L p := by
  simp [leftOfQ2_iff]

theorem rightOfQ2_reflectY (L : ℝ) (p : Point) : rightOfQ2 L (reflectY p) ↔ rightOfQ2 L p := by
  simp [rightOfQ2_iff]

/-! ### Observation 6 (`obs:metric-bounds`) -/

private lemma dist_lt_of_box_bounds {p q : Point} {L dx dy c : ℝ}
    (hL : 0 < L) (hdx : |p 0 - q 0| ≤ dx * L) (hdy : |p 1 - q 1| ≤ dy * L)
    (hc0 : 0 ≤ c) (hsq : dx ^ 2 + dy ^ 2 < c ^ 2) :
    dist p q < c * L := by
  have hx : (p 0 - q 0) ^ 2 ≤ (dx * L) ^ 2 := by
    have := abs_le.mp hdx; nlinarith
  have hy : (p 1 - q 1) ^ 2 ≤ (dy * L) ^ 2 := by
    have := abs_le.mp hdy; nlinarith
  have hdist_sq : dist p q ^ 2 < (c * L) ^ 2 := by
    rw [dist_sq_eq]
    have hLsq : 0 < L ^ 2 := sq_pos_of_pos hL
    have hstrict : (dx ^ 2 + dy ^ 2) * L ^ 2 < c ^ 2 * L ^ 2 :=
      mul_lt_mul_of_pos_right hsq hLsq
    nlinarith
  nlinarith [dist_nonneg (x := p) (y := q), mul_nonneg hc0 hL.le]

/-- **Observation 6(1) (`obs:metric-bounds`)**: `diam(Q₁) < 11/5 * L`. -/
theorem dist_lt_of_inQ1 {L : ℝ} (hL : 0 < L) {p q : Point}
    (hp : inQ1 L p) (hq : inQ1 L q) : dist p q < (11 / 5 : ℝ) * L := by
  have hx : |p 0 - q 0| ≤ (8 / 5 : ℝ) * L := by
    have h1 := abs_le.mp hp.1; have h2 := abs_le.mp hq.1; rw [abs_le]; constructor <;> linarith
  have hy : |p 1 - q 1| ≤ (24 / 17 : ℝ) * L := by
    have h1 := abs_le.mp hp.2; have h2 := abs_le.mp hq.2; rw [abs_le]; constructor <;> linarith
  exact dist_lt_of_box_bounds hL hx hy (by norm_num) (by norm_num)

/-- **Observation 6(2a) (`obs:metric-bounds`)**: `diam(R₁ ∪ R₂) < 19/5 * L`. -/
theorem dist_lt_of_inR1_or_inR2 {L : ℝ} (hL : 0 < L) {p q : Point}
    (hp : inR1 L p ∨ inR2 L p) (hq : inR1 L q ∨ inR2 L q) : dist p q < (19 / 5 : ℝ) * L := by
  have hcoord : ∀ z : Point, inR1 L z ∨ inR2 L z →
      -3 * L ≤ z 0 ∧ z 0 ≤ 0 ∧ |z 1| ≤ (12 / 17 : ℝ) * L := by
    rintro z (h1 | h2)
    · obtain ⟨hlo, hhi, hy⟩ := (inR1_coords hL).mp h1
      exact ⟨hlo, by linarith, hy⟩
    · exact ⟨by linarith [(abs_le.mp h2.1.1).1], h2.2, h2.1.2⟩
  obtain ⟨hp1, hp2, hpy⟩ := hcoord p hp
  obtain ⟨hq1, hq2, hqy⟩ := hcoord q hq
  have hx : |p 0 - q 0| ≤ 3 * L := by rw [abs_le]; constructor <;> linarith
  have hy : |p 1 - q 1| ≤ (24 / 17 : ℝ) * L := by
    have h1 := abs_le.mp hpy; have h2 := abs_le.mp hqy; rw [abs_le]; constructor <;> linarith
  exact dist_lt_of_box_bounds hL hx hy (by norm_num) (by norm_num)

/-- **Observation 6(2b) (`obs:metric-bounds`)**: `diam(R₃ ∪ R₄) < 19/5 * L`. -/
theorem dist_lt_of_inR3_or_inR4 {L : ℝ} (hL : 0 < L) {p q : Point}
    (hp : inR3 L p ∨ inR4 L p) (hq : inR3 L q ∨ inR4 L q) : dist p q < (19 / 5 : ℝ) * L := by
  have hcoord : ∀ z : Point, inR3 L z ∨ inR4 L z →
      0 ≤ z 0 ∧ z 0 ≤ 3 * L ∧ |z 1| ≤ (12 / 17 : ℝ) * L := by
    rintro z (h1 | h2)
    · exact ⟨h1.2.le, by linarith [(abs_le.mp h1.1.1).2], h1.1.2⟩
    · obtain ⟨hlo, hhi, hy⟩ := (inR4_coords hL).mp h2
      exact ⟨by linarith, hhi, hy⟩
  obtain ⟨hp1, hp2, hpy⟩ := hcoord p hp
  obtain ⟨hq1, hq2, hqy⟩ := hcoord q hq
  have hx : |p 0 - q 0| ≤ 3 * L := by rw [abs_le]; constructor <;> linarith
  have hy : |p 1 - q 1| ≤ (24 / 17 : ℝ) * L := by
    have h1 := abs_le.mp hpy; have h2 := abs_le.mp hqy; rw [abs_le]; constructor <;> linarith
  exact dist_lt_of_box_bounds hL hx hy (by norm_num) (by norm_num)

/-- **Observation 6(3a) (`obs:metric-bounds`)**: If `p ∈ R₁` and `q ∈ Q₂` with `x_q ≤ L / 2`,
then `|pq| < 19/5 * L`. -/
theorem dist_lt_of_inR1_of_x_le {L : ℝ} (hL : 0 < L) {p q : Point}
    (hp : inR1 L p) (hq : inQ2 L q) (hqx : q 0 ≤ L / 2) : dist p q < (19 / 5 : ℝ) * L := by
  obtain ⟨hp1, hp2, hpy⟩ := (inR1_coords hL).mp hp
  have hq1 := (abs_le.mp hq.1).1
  have hx : |p 0 - q 0| ≤ (7 / 2 : ℝ) * L := by rw [abs_le]; constructor <;> linarith
  have hy : |p 1 - q 1| ≤ (24 / 17 : ℝ) * L := by
    have h1 := abs_le.mp hpy; have h2 := abs_le.mp hq.2; rw [abs_le]; constructor <;> linarith
  exact dist_lt_of_box_bounds hL hx hy (by norm_num) (by norm_num)

/-- **Observation 6(3b) (`obs:metric-bounds`)**: Symmetric form: if `p ∈ R₄` and `q ∈ Q₂` with
`-L / 2 ≤ x_q`, then `|pq| < 19/5 * L`. -/
theorem dist_lt_of_inR4_of_x_ge {L : ℝ} (hL : 0 < L) {p q : Point}
    (hp : inR4 L p) (hq : inQ2 L q) (hqx : -(L / 2) ≤ q 0) : dist p q < (19 / 5 : ℝ) * L := by
  obtain ⟨hp1, hp2, hpy⟩ := (inR4_coords hL).mp hp
  have hq2 := (abs_le.mp hq.1).2
  have hx : |p 0 - q 0| ≤ (7 / 2 : ℝ) * L := by rw [abs_le]; constructor <;> linarith
  have hy : |p 1 - q 1| ≤ (24 / 17 : ℝ) * L := by
    have h1 := abs_le.mp hpy; have h2 := abs_le.mp hq.2; rw [abs_le]; constructor <;> linarith
  exact dist_lt_of_box_bounds hL hx hy (by norm_num) (by norm_num)

/-- **Observation 6(4a) (`obs:metric-bounds`)**: If `p ∈ R₄` and `q ∈ Q₂ \ R₁`, then `|pq| < 6L`. -/
theorem dist_lt_of_inR4_not_inR1 {L : ℝ} (hL : 0 < L) {p q : Point}
    (hp : inR4 L p) (hq : inQ2 L q) (hqnot : ¬ inR1 L q) : dist p q < 6 * L := by
  obtain ⟨hp1, hp2, hpy⟩ := (inR4_coords hL).mp hp
  have hq_lo : -(4 / 5 : ℝ) * L ≤ q 0 := by
    by_contra hlt; push Not at hlt
    exact hqnot ((inR1_coords hL).mpr ⟨by linarith [(abs_le.mp hq.1).1], hlt, hq.2⟩)
  have hq_hi : q 0 ≤ 3 * L := (abs_le.mp hq.1).2
  have hx : |p 0 - q 0| ≤ (19 / 5 : ℝ) * L := by rw [abs_le]; constructor <;> linarith
  have hy : |p 1 - q 1| ≤ (24 / 17 : ℝ) * L := by
    have h1 := abs_le.mp hpy; have h2 := abs_le.mp hq.2; rw [abs_le]; constructor <;> linarith
  exact dist_lt_of_box_bounds hL hx hy (by norm_num) (by norm_num)

/-- **Observation 6(4b) (`obs:metric-bounds`)**: Symmetric form: if `p ∈ R₁` and `q ∈ Q₂ \ R₄`,
then `|pq| < 6L`. -/
theorem dist_lt_of_inR1_not_inR4 {L : ℝ} (hL : 0 < L) {p q : Point}
    (hp : inR1 L p) (hq : inQ2 L q) (hqnot : ¬ inR4 L q) : dist p q < 6 * L := by
  obtain ⟨hp1, hp2, hpy⟩ := (inR1_coords hL).mp hp
  have hq_hi : q 0 ≤ (4 / 5 : ℝ) * L := by
    by_contra hgt; push Not at hgt
    exact hqnot ((inR4_coords hL).mpr ⟨hgt, (abs_le.mp hq.1).2, hq.2⟩)
  have hq_lo : -3 * L ≤ q 0 := by linarith [(abs_le.mp hq.1).1]
  have hx : |p 0 - q 0| ≤ (19 / 5 : ℝ) * L := by rw [abs_le]; constructor <;> linarith
  have hy : |p 1 - q 1| ≤ (24 / 17 : ℝ) * L := by
    have h1 := abs_le.mp hpy; have h2 := abs_le.mp hq.2; rw [abs_le]; constructor <;> linarith
  exact dist_lt_of_box_bounds hL hx hy (by norm_num) (by norm_num)

/-- **Observation 6(5) (`obs:metric-bounds`)**: If `p ∈ Q₁` and `q` lies strictly left or right
of `Q₂`, then `|pq| > 11/5 * L`. -/
theorem dist_gt_of_inQ1_outsideQ2 {L : ℝ} {p q : Point}
    (hp : inQ1 L p) (hq : leftOfQ2 L q ∨ rightOfQ2 L q) : (11 / 5 : ℝ) * L < dist p q := by
  have hx := abs_le.mp hp.1
  have hd := abs_sub_zero_le_dist p q
  rcases hq with hl | hr
  · rw [leftOfQ2_iff] at hl
    have h1 : (11 / 5 : ℝ) * L < p 0 - q 0 := by linarith
    linarith [le_abs_self (p 0 - q 0)]
  · rw [rightOfQ2_iff] at hr
    have h1 : (11 / 5 : ℝ) * L < -(p 0 - q 0) := by linarith
    linarith [neg_le_abs (p 0 - q 0)]

/-- **Observation 6(6a) (`obs:metric-bounds`)**: If `p` is strictly left of `Q₂` and `q ∈ R₄`,
then `|pq| > 19/5 * L`. -/
theorem dist_gt_of_leftOfQ2_inR4 {L : ℝ} (hL : 0 < L) {p q : Point}
    (hp : leftOfQ2 L p) (hq : inR4 L q) : (19 / 5 : ℝ) * L < dist p q := by
  rw [leftOfQ2_iff] at hp
  obtain ⟨hq1, _, _⟩ := (inR4_coords hL).mp hq
  have hd := abs_sub_zero_le_dist p q
  have h1 : (19 / 5 : ℝ) * L < -(p 0 - q 0) := by linarith
  linarith [neg_le_abs (p 0 - q 0)]

/-- **Observation 6(6b) (`obs:metric-bounds`)**: Symmetric form: if `p` is strictly right of `Q₂`
and `q ∈ R₁`, then `|pq| > 19/5 * L`. -/
theorem dist_gt_of_rightOfQ2_inR1 {L : ℝ} (hL : 0 < L) {p q : Point}
    (hp : rightOfQ2 L p) (hq : inR1 L q) : (19 / 5 : ℝ) * L < dist p q := by
  rw [rightOfQ2_iff] at hp
  obtain ⟨_, hq2, _⟩ := (inR1_coords hL).mp hq
  have hd := abs_sub_zero_le_dist p q
  have h1 : (19 / 5 : ℝ) * L < p 0 - q 0 := by linarith
  linarith [le_abs_self (p 0 - q 0)]

/-- **Observation 6(7) (`obs:metric-bounds`)**: If `p` is strictly left of `Q₂` and `q` is
strictly right of `Q₂`, then `|pq| > 6L`. -/
theorem dist_gt_of_leftOfQ2_rightOfQ2 {L : ℝ} {p q : Point}
    (hp : leftOfQ2 L p) (hq : rightOfQ2 L q) : 6 * L < dist p q := by
  rw [leftOfQ2_iff] at hp
  rw [rightOfQ2_iff] at hq
  have hd := abs_sub_zero_le_dist p q
  have h1 : 6 * L < -(p 0 - q 0) := by linarith
  linarith [neg_le_abs (p 0 - q 0)]

/-- Diameter bound on `Q₂`: `|pq| ≤ 2 L √(9 + 144 / 289)` for `p, q ∈ Q₂`. -/
theorem dist_le_diam_Q2 {L : ℝ} (hL : 0 ≤ L) {p q : Point}
    (hp : inQ2 L p) (hq : inQ2 L q) :
    dist p q ≤ 2 * L * Real.sqrt (9 + 144 / 289) := by
  have hx : |p 0 - q 0| ≤ 6 * L := by
    have h1 := abs_le.mp hp.1; have h2 := abs_le.mp hq.1; rw [abs_le]; constructor <;> linarith
  have hy : |p 1 - q 1| ≤ (24 / 17 : ℝ) * L := by
    have h1 := abs_le.mp hp.2; have h2 := abs_le.mp hq.2; rw [abs_le]; constructor <;> linarith
  have hx2 : (p 0 - q 0) ^ 2 ≤ (6 * L) ^ 2 := by have := abs_le.mp hx; nlinarith
  have hy2 : (p 1 - q 1) ^ 2 ≤ ((24 / 17 : ℝ) * L) ^ 2 := by have := abs_le.mp hy; nlinarith
  have hsq : dist p q ^ 2 ≤ (2 * L * Real.sqrt (9 + 144 / 289)) ^ 2 := by
    rw [dist_sq_eq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 9 + 144 / 289)]
    nlinarith
  have hrhs : 0 ≤ 2 * L * Real.sqrt (9 + 144 / 289) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  nlinarith [dist_nonneg (x := p) (y := q)]

/-! ### 4-block cyclic order characterizations for `LocalChainsConfig` -/

namespace LocalChainsConfig

variable {P : Finset Point} {C : CCWPolygon P} {i j : Fin P.card}

theorem vertex_inQ2_iff (cfg : LocalChainsConfig C i j) (k : Fin P.card) :
    inQ2 cfg.L (C.pt k) ↔ |(C.pt k) 0| ≤ 3 * cfg.L :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, cfg.abs_y_le_of_abs_x_le k h⟩⟩

theorem isLower_inQ2 (cfg : LocalChainsConfig C i j) {k : Fin P.card} (hk : cfg.isLower k) :
    inQ2 cfg.L (C.pt k) :=
  (cfg.vertex_inQ2_iff k).mpr (cfg.isLower_abs_x hk)

theorem isUpper_inQ2 (cfg : LocalChainsConfig C i j) {k : Fin P.card} (hk : cfg.isUpper k) :
    inQ2 cfg.L (C.pt k) :=
  (cfg.vertex_inQ2_iff k).mpr (cfg.isUpper_abs_x hk)

theorem u_inQ1 (cfg : LocalChainsConfig C i j) : inQ1 cfg.L (C.pt i) := by
  have hL := cfg.L_pos'
  have hx : |(C.pt i) 0| ≤ (4 / 5 : ℝ) * cfg.L := by linarith [cfg.u_abs_x_le]
  have hy : |(C.pt i) 1| ≤ (12 / 17 : ℝ) * cfg.L := by linarith [cfg.u_abs_y_le]
  exact ⟨hx, hy⟩

theorem v_inQ1 (cfg : LocalChainsConfig C i j) : inQ1 cfg.L (C.pt j) := by
  have hL := cfg.L_pos'
  have hx : |(C.pt j) 0| ≤ (4 / 5 : ℝ) * cfg.L := by linarith [cfg.v_abs_x_le]
  have hy : |(C.pt j) 1| ≤ (12 / 17 : ℝ) * cfg.L := by linarith [cfg.v_abs_y_le]
  exact ⟨hx, hy⟩

/-- Every vertex of `C` lies in one of the four disjoint regions: left exterior, `isLower`,
right exterior, or `isUpper`. -/
theorem vertex_four_cases (cfg : LocalChainsConfig C i j) (k : Fin P.card) :
    leftOfQ2 cfg.L (C.pt k) ∨ cfg.isLower k ∨ rightOfQ2 cfg.L (C.pt k) ∨ cfg.isUpper k := by
  by_cases hlo : (C.pt k) 0 < -3 * cfg.L
  · exact Or.inl hlo
  · by_cases hhi : 3 * cfg.L < (C.pt k) 0
    · exact Or.inr (Or.inr (Or.inl hhi))
    · have hx : |(C.pt k) 0| ≤ 3 * cfg.L :=
        abs_le.mpr ⟨by linarith [not_lt.mp hlo], not_lt.mp hhi⟩
      rcases cfg.mem_Q2_isLower_or_isUpper k hx with h1 | h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inr h2))

private lemma cycOrder_of_vals {n : ℕ} {i j k : Fin n}
    (h : (i.val < j.val ∧ j.val < k.val) ∨ (j.val < k.val ∧ k.val < i.val) ∨
      (k.val < i.val ∧ i.val < j.val)) : CycOrder i j k := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact CycOrder.of_lt h1 h2
  · exact (CycOrder.of_lt h1 h2).cycle.cycle
  · exact (CycOrder.of_lt h1 h2).cycle

private lemma cycOrder_of_four {n : ℕ} {a b c d : Fin n}
    (h1 : CycOrder a b c) (h2 : CycOrder a c d) :
    CycOrder d a b ∧ CycOrder b c d ∧ CycOrder c d a ∧ CycOrder a b d := by
  rcases h1.lt_cases with ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, p2⟩ <;>
    rcases h2.lt_cases with ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨q1, q2⟩ <;>
    exact ⟨cycOrder_of_vals (by omega), cycOrder_of_vals (by omega),
      cycOrder_of_vals (by omega), cycOrder_of_vals (by omega)⟩

/-- Open CCW arc from an upper-chain vertex `a` to a lower-chain vertex `b` consists precisely of
left-exterior vertices, upper-chain vertices strictly left of `a`, and lower-chain vertices
strictly left of `b`. -/
theorem cycOrder_upper_lower_iff (cfg : LocalChainsConfig C i j) {a b : Fin P.card}
    (ha : cfg.isUpper a) (hb : cfg.isLower b) (w : Fin P.card) :
    CycOrder a w b ↔
      leftOfQ2 cfg.L (C.pt w) ∨
      (cfg.isUpper w ∧ (C.pt w) 0 < (C.pt a) 0) ∨
      (cfg.isLower w ∧ (C.pt w) 0 < (C.pt b) 0) := by
  have ha1 : CycOrder cfg.kR a cfg.kL := cfg.isUpper_cycOrder ha
  have ha2 : |(C.pt a) 0| ≤ 3 * cfg.L := cfg.isUpper_abs_x ha
  have hb1 : CycOrder cfg.kL b cfg.kR := cfg.isLower_cycOrder hb
  have hb2 : |(C.pt b) 0| ≤ 3 * cfg.L := cfg.isLower_abs_x hb
  have hkL_kR_a : CycOrder cfg.kL cfg.kR a := ha1.cycle.cycle
  have ha_kL_b : CycOrder a cfg.kL b := (cycOrder_of_four hb1 hkL_kR_a).1
  have hb_kR_a : CycOrder b cfg.kR a := (cycOrder_of_four hb1 hkL_kR_a).2.1
  constructor
  · intro hawb
    by_cases hwL : w = cfg.kL
    · left; rw [hwL, leftOfQ2_iff, cfg.L_eq]; exact cfg.kL_left
    · by_cases hwR : w = cfg.kR
      · exfalso; rw [hwR] at hawb; exact hawb.asymm hb_kR_a.cycle.cycle
      · rcases cycOrder_or_swap (Ne.symm hwL) cfg.kL_ne_kR hwR with hw_lo | hw_hi
        · -- `w` is on the lower arc `kL → kR`
          have hw_lt_b : CycOrder cfg.kL w b := by
            have hwb : w ≠ b := hawb.ne_jk
            rcases cycOrder_or_swap (Ne.symm hwL) hb1.ne_ij hwb with h | h
            · exact h
            · exfalso
              have hbw_a : CycOrder b w a :=
                (cycOrder_of_four h (hw_lo.trans_right hkL_kR_a)).2.1
              exact hawb.asymm hbw_a.cycle.cycle
          have hx_le : (C.pt w) 0 ≤ (C.pt b) 0 := cfg.lower_arc_x_mono hw_lt_b hb1
          by_cases hleft : (C.pt w) 0 < -3 * cfg.L
          · exact Or.inl hleft
          · right; right
            have hw_in : |(C.pt w) 0| ≤ 3 * cfg.L :=
              abs_le.mpr ⟨by linarith [not_lt.mp hleft], by linarith [(abs_le.mp hb2).2]⟩
            exact ⟨(cfg.isLower_iff w).mpr ⟨hw_lo, hw_in⟩,
              cfg.lower_x_strictMono hw_lt_b hb1 hw_in hb2⟩
        · -- `w` is on the upper arc `kR → kL`
          have hw_u : CycOrder cfg.kR w cfg.kL := hw_hi.cycle
          have ha_lt_w : CycOrder cfg.kR a w := by
            have hwa : w ≠ a := hawb.ne_ij.symm
            rcases cycOrder_or_swap ha1.ne_ij hw_u.ne_ij hwa.symm with h | h
            · exact h
            · exfalso
              have hbw_a : CycOrder b w a := by
                have h4 : CycOrder cfg.kL cfg.kR w := hw_u.cycle.cycle
                have h5 : CycOrder cfg.kL w a := (cycOrder_of_four h ha1).2.1.cycle.cycle
                exact (cycOrder_of_four (hb1.trans_right h4) h5).2.1
              exact hawb.asymm hbw_a.cycle.cycle
          have hx_le : (C.pt w) 0 ≤ (C.pt a) 0 := cfg.upper_arc_x_anti ha_lt_w hw_u
          by_cases hleft : (C.pt w) 0 < -3 * cfg.L
          · exact Or.inl hleft
          · right; left
            have hw_in : |(C.pt w) 0| ≤ 3 * cfg.L :=
              abs_le.mpr ⟨by linarith [not_lt.mp hleft], by linarith [(abs_le.mp ha2).2]⟩
            exact ⟨(cfg.isUpper_iff w).mpr ⟨hw_u, hw_in⟩,
              cfg.upper_x_strictAnti ha_lt_w hw_u ha2 hw_in⟩
  · rintro (hleft | ⟨hwu, hxlt⟩ | ⟨hwl, hxlt⟩)
    · by_cases hwL : w = cfg.kL
      · rw [hwL]; exact ha_kL_b
      · have hwR : w ≠ cfg.kR := by
          intro h; rw [h, leftOfQ2_iff] at hleft; linarith [cfg.kR_right, cfg.L_pos, cfg.L_eq]
        rcases cycOrder_or_swap (Ne.symm hwL) cfg.kL_ne_kR hwR with hw_lo | hw_hi
        · have hw_ne_b : w ≠ b := by
            intro h; subst h; rw [leftOfQ2_iff] at hleft
            linarith [(abs_le.mp hb2).1]
          have hwb : CycOrder cfg.kL w b := by
            rcases cycOrder_or_swap (Ne.symm hwL) hb1.ne_ij hw_ne_b with h | h
            · exact h
            · exfalso
              have hle := cfg.lower_arc_x_mono h hw_lo
              rw [leftOfQ2_iff] at hleft; linarith [(abs_le.mp hb2).1]
          exact (cycOrder_of_four hwb (hb1.trans_right hkL_kR_a)).2.1.cycle.cycle
        · have hw_u : CycOrder cfg.kR w cfg.kL := hw_hi.cycle
          have hw_ne_a : w ≠ a := by
            intro h; subst h; rw [leftOfQ2_iff] at hleft
            linarith [(abs_le.mp ha2).1]
          have haw : CycOrder cfg.kR a w := by
            rcases cycOrder_or_swap ha1.ne_ij hw_u.ne_ij hw_ne_a.symm with h | h
            · exact h
            · exfalso
              have hle := cfg.upper_arc_x_anti h ha1
              rw [leftOfQ2_iff] at hleft; linarith [(abs_le.mp ha2).1]
          have hwa_L : CycOrder a w cfg.kL := haw.tail hw_u
          exact hwa_L.trans_right ha_kL_b
    · have haw : CycOrder cfg.kR a w := (cfg.upper_cycOrder_iff_x_gt ha hwu).mpr hxlt
      exact (haw.tail (cfg.isUpper_cycOrder hwu)).trans_right ha_kL_b
    · have hwb : CycOrder cfg.kL w b := (cfg.lower_cycOrder_iff_x_lt hwl hb).mpr hxlt
      exact (cycOrder_of_four hwb (hb1.trans_right hkL_kR_a)).2.1.cycle.cycle

/-- Open CCW arc from a lower-chain vertex `b` to an upper-chain vertex `a` consists precisely of
right-exterior vertices, lower-chain vertices strictly right of `b`, and upper-chain vertices
strictly right of `a`. -/
theorem cycOrder_lower_upper_iff (cfg : LocalChainsConfig C i j) {a b : Fin P.card}
    (ha : cfg.isUpper a) (hb : cfg.isLower b) (w : Fin P.card) :
    CycOrder b w a ↔
      rightOfQ2 cfg.L (C.pt w) ∨
      (cfg.isLower w ∧ (C.pt b) 0 < (C.pt w) 0) ∨
      (cfg.isUpper w ∧ (C.pt a) 0 < (C.pt w) 0) := by
  have ha1 : CycOrder cfg.kR a cfg.kL := cfg.isUpper_cycOrder ha
  have ha2 : |(C.pt a) 0| ≤ 3 * cfg.L := cfg.isUpper_abs_x ha
  have hb1 : CycOrder cfg.kL b cfg.kR := cfg.isLower_cycOrder hb
  have hb2 : |(C.pt b) 0| ≤ 3 * cfg.L := cfg.isLower_abs_x hb
  have hab : a ≠ b := fun h ↦ cfg.not_isLower_and_isUpper a ⟨h ▸ hb, ha⟩
  have hcomp : CycOrder b w a ↔ w ≠ a ∧ w ≠ b ∧ ¬ CycOrder a w b := by
    constructor
    · intro h
      exact ⟨h.ne_jk, h.ne_ij.symm, fun h2 ↦ h.asymm h2.cycle.cycle⟩
    · rintro ⟨hwa, hwb, hnot⟩
      rcases cycOrder_or_swap hwa.symm hab hwb with h | h
      · exact (hnot h).elim
      · exact h.cycle
  rw [hcomp, cfg.cycOrder_upper_lower_iff ha hb]
  constructor
  · rintro ⟨hwa, hwb, hnot⟩
    push Not at hnot
    rcases cfg.vertex_four_cases w with hleft | hlo | hright | hup
    · exact (hnot.1 hleft).elim
    · have hge : (C.pt b) 0 ≤ (C.pt w) 0 := hnot.2.2 hlo
      have hne : (C.pt b) 0 ≠ (C.pt w) 0 := by
        intro heq
        have hlo1 := cfg.isLower_cycOrder hlo
        have hlo2 := cfg.isLower_abs_x hlo
        rcases cycOrder_or_swap hb1.ne_ij hlo1.ne_ij hwb.symm with h | h
        · exact absurd heq (cfg.lower_x_strictMono h hlo1 hb2 hlo2).ne
        · exact absurd heq.symm (cfg.lower_x_strictMono h hb1 hlo2 hb2).ne
      exact Or.inr (Or.inl ⟨hlo, lt_of_le_of_ne hge hne⟩)
    · exact Or.inl hright
    · have hge : (C.pt a) 0 ≤ (C.pt w) 0 := hnot.2.1 hup
      have hne : (C.pt a) 0 ≠ (C.pt w) 0 := by
        intro heq
        have hup1 := cfg.isUpper_cycOrder hup
        have hup2 := cfg.isUpper_abs_x hup
        rcases cycOrder_or_swap ha1.ne_ij hup1.ne_ij hwa.symm with h | h
        · exact absurd heq.symm (cfg.upper_x_strictAnti h hup1 ha2 hup2).ne
        · exact absurd heq (cfg.upper_x_strictAnti h ha1 hup2 ha2).ne
      exact Or.inr (Or.inr ⟨hup, lt_of_le_of_ne hge hne⟩)
  · rintro (hright | ⟨hwl, hxgt⟩ | ⟨hwu, hxgt⟩)
    · refine ⟨?_, ?_, ?_⟩
      · intro h; subst h; rw [rightOfQ2_iff] at hright; linarith [(abs_le.mp ha2).2]
      · intro h; subst h; rw [rightOfQ2_iff] at hright; linarith [(abs_le.mp hb2).2]
      · rintro (hleft | ⟨hwu, _⟩ | ⟨hwl, _⟩)
        · rw [leftOfQ2_iff] at hleft; rw [rightOfQ2_iff] at hright; linarith [cfg.L_pos']
        · rw [rightOfQ2_iff] at hright; linarith [(abs_le.mp (cfg.isUpper_abs_x hwu)).2]
        · rw [rightOfQ2_iff] at hright; linarith [(abs_le.mp (cfg.isLower_abs_x hwl)).2]
    · refine ⟨fun h ↦ cfg.not_isLower_and_isUpper w ⟨hwl, h ▸ ha⟩,
        fun h ↦ by subst h; exact lt_irrefl _ hxgt, ?_⟩
      rintro (hleft | ⟨hwu, _⟩ | ⟨_, hxlt⟩)
      · rw [leftOfQ2_iff] at hleft; linarith [(abs_le.mp (cfg.isLower_abs_x hwl)).1]
      · exact cfg.not_isLower_and_isUpper w ⟨hwl, hwu⟩
      · linarith
    · refine ⟨fun h ↦ by subst h; exact lt_irrefl _ hxgt,
        fun h ↦ cfg.not_isLower_and_isUpper w ⟨h ▸ hb, hwu⟩, ?_⟩
      rintro (hleft | ⟨_, hxlt⟩ | ⟨hwl, _⟩)
      · rw [leftOfQ2_iff] at hleft; linarith [(abs_le.mp (cfg.isUpper_abs_x hwu)).1]
      · linarith
      · exact cfg.not_isLower_and_isUpper w ⟨hwl, hwu⟩

/-- Convenience cyclic-order facts relating exterior vertices to chain vertices. -/
theorem cycOrder_left_lower_lower (cfg : LocalChainsConfig C i j) {l b₁ b₂ : Fin P.card}
    (hl : leftOfQ2 cfg.L (C.pt l)) (hb₁ : cfg.isLower b₁) (hb₂ : cfg.isLower b₂)
    (hlt : (C.pt b₁) 0 < (C.pt b₂) 0) : CycOrder l b₁ b₂ := by
  have ha : cfg.isUpper i ∨ cfg.isUpper j := by
    have hL := cfg.L_pos'
    rcases cfg.uv_opposite with ⟨h1, _⟩ | ⟨_, h2⟩
    · left; exact (cfg.isUpper_iff i).mpr ⟨h1, by linarith [cfg.u_abs_x_le]⟩
    · right; exact (cfg.isUpper_iff j).mpr ⟨h2, by linarith [cfg.v_abs_x_le]⟩
  obtain ⟨a, ha⟩ : ∃ a, cfg.isUpper a := by
    rcases ha with h | h
    · exact ⟨i, h⟩
    · exact ⟨j, h⟩
  have h1 : CycOrder a l b₁ := (cfg.cycOrder_upper_lower_iff ha hb₁ l).mpr (Or.inl hl)
  have h2 : CycOrder a b₁ b₂ :=
    (cfg.cycOrder_upper_lower_iff ha hb₂ b₁).mpr (Or.inr (Or.inr ⟨hb₁, hlt⟩))
  exact h1.tail h2

theorem cycOrder_upper_upper_left (cfg : LocalChainsConfig C i j) {l a₁ a₂ : Fin P.card}
    (hl : leftOfQ2 cfg.L (C.pt l)) (ha₁ : cfg.isUpper a₁) (ha₂ : cfg.isUpper a₂)
    (hlt : (C.pt a₁) 0 < (C.pt a₂) 0) : CycOrder a₂ a₁ l := by
  obtain ⟨b, hb⟩ : ∃ b, cfg.isLower b := by
    have hL := cfg.L_pos'
    rcases cfg.uv_opposite with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact ⟨j, (cfg.isLower_iff j).mpr ⟨h2, by linarith [cfg.v_abs_x_le]⟩⟩
    · exact ⟨i, (cfg.isLower_iff i).mpr ⟨h1, by linarith [cfg.u_abs_x_le]⟩⟩
  have h1 : CycOrder a₂ a₁ b :=
    (cfg.cycOrder_upper_lower_iff ha₂ hb a₁).mpr (Or.inr (Or.inl ⟨ha₁, hlt⟩))
  have h2 : CycOrder a₁ l b := (cfg.cycOrder_upper_lower_iff ha₁ hb l).mpr (Or.inl hl)
  rcases h1.lt_cases with ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, p2⟩ <;>
    rcases h2.lt_cases with ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨q1, q2⟩ <;>
    exact cycOrder_of_vals (by omega)

theorem cycOrder_lower_lower_right (cfg : LocalChainsConfig C i j) {r b₁ b₂ : Fin P.card}
    (hr : rightOfQ2 cfg.L (C.pt r)) (hb₁ : cfg.isLower b₁) (hb₂ : cfg.isLower b₂)
    (hlt : (C.pt b₁) 0 < (C.pt b₂) 0) : CycOrder b₁ b₂ r := by
  obtain ⟨a, ha⟩ : ∃ a, cfg.isUpper a := by
    have hL := cfg.L_pos'
    rcases cfg.uv_opposite with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact ⟨i, (cfg.isUpper_iff i).mpr ⟨h1, by linarith [cfg.u_abs_x_le]⟩⟩
    · exact ⟨j, (cfg.isUpper_iff j).mpr ⟨h2, by linarith [cfg.v_abs_x_le]⟩⟩
  have h1 : CycOrder b₁ b₂ a :=
    (cfg.cycOrder_lower_upper_iff ha hb₁ b₂).mpr (Or.inr (Or.inl ⟨hb₂, hlt⟩))
  have h2 : CycOrder b₂ r a := (cfg.cycOrder_lower_upper_iff ha hb₂ r).mpr (Or.inl hr)
  rcases h1.lt_cases with ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, p2⟩ <;>
    rcases h2.lt_cases with ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨q1, q2⟩ <;>
    exact cycOrder_of_vals (by omega)

theorem cycOrder_right_upper_upper (cfg : LocalChainsConfig C i j) {r a₁ a₂ : Fin P.card}
    (hr : rightOfQ2 cfg.L (C.pt r)) (ha₁ : cfg.isUpper a₁) (ha₂ : cfg.isUpper a₂)
    (hlt : (C.pt a₁) 0 < (C.pt a₂) 0) : CycOrder r a₂ a₁ := by
  obtain ⟨b, hb⟩ : ∃ b, cfg.isLower b := by
    have hL := cfg.L_pos'
    rcases cfg.uv_opposite with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact ⟨j, (cfg.isLower_iff j).mpr ⟨h2, by linarith [cfg.v_abs_x_le]⟩⟩
    · exact ⟨i, (cfg.isLower_iff i).mpr ⟨h1, by linarith [cfg.u_abs_x_le]⟩⟩
  have h1 : CycOrder b r a₂ := (cfg.cycOrder_lower_upper_iff ha₂ hb r).mpr (Or.inl hr)
  have h2 : CycOrder b a₂ a₁ :=
    (cfg.cycOrder_lower_upper_iff ha₁ hb a₂).mpr (Or.inr (Or.inr ⟨ha₂, hlt⟩))
  exact h1.tail h2

/-! ### Lemma 4 (`lem:bridge-short-path`) -/

/-- A bridge in `Q₂` is a greedy-triangulation edge joining a vertex of the upper chain to a
vertex of the lower chain inside `Q₂`. -/
def HasBridge (cfg : LocalChainsConfig C i j) (L_ord : List (Sym2 Point)) : Prop :=
  ∃ a b : Fin P.card, cfg.isUpper a ∧ cfg.isLower b ∧
    (greedyTriangulation P L_ord).Adj (C.pt a) (C.pt b)

theorem hasBridge_iff (cfg : LocalChainsConfig C i j) (L_ord : List (Sym2 Point)) :
    cfg.HasBridge L_ord ↔
      ∃ a b : Fin P.card, cfg.isUpper a ∧ cfg.isLower b ∧
        (greedyTriangulation P L_ord).Adj (C.pt a) (C.pt b) := by rfl

/-- **Lemma 4 (`lem:bridge-short-path`)**: If `T` contains a bridge inside `Q₂`, then
`d_T(u, v) ≤ κ L`. -/
theorem graphDist_le_kappaGT_of_bridge (cfg : LocalChainsConfig C i j)
    {L_ord : List (Sym2 Point)} (hL : IsGreedyOrder P L_ord)
    (hbr : cfg.HasBridge L_ord) :
    graphDist (greedyTriangulation P L_ord) (C.pt i) (C.pt j) ≤ kappaGT * cfg.L := by
  obtain ⟨a, b, ha_u, hb_l, hadj⟩ := hbr
  set T := greedyTriangulation P L_ord
  have hLpos := cfg.L_pos'
  -- `|x_u| + |x_v| + |y_u| + |y_v| = 2(|x_u| + |y_u|) ≤ √2 * L`.
  have huv_l1 : |(C.pt i) 0| + |(C.pt j) 0| + |(C.pt i) 1| + |(C.pt j) 1| ≤
      Real.sqrt 2 * cfg.L := by
    have hm0 := congrArg (fun p : Point ↦ p 0) cfg.mid_zero
    have hm1 := congrArg (fun p : Point ↦ p 1) cfg.mid_zero
    simp only [PiLp.add_apply, PiLp.zero_apply] at hm0 hm1
    have hj0 : (C.pt j) 0 = -(C.pt i) 0 := by linarith
    have hj1 : (C.pt j) 1 = -(C.pt i) 1 := by linarith
    rw [hj0, hj1, abs_neg, abs_neg]
    have hdsq : cfg.L ^ 2 = 4 * ((C.pt i) 0 ^ 2 + (C.pt i) 1 ^ 2) := by
      rw [cfg.L_eq, dist_sq_eq, hj0, hj1]; ring
    have hsq : (2 * (|(C.pt i) 0| + |(C.pt i) 1|)) ^ 2 ≤ (Real.sqrt 2 * cfg.L) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hdsq]
      have h0 : |(C.pt i) 0| ^ 2 = (C.pt i) 0 ^ 2 := sq_abs _
      have h1 : |(C.pt i) 1| ^ 2 = (C.pt i) 1 ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|(C.pt i) 0| - |(C.pt i) 1|)]
    have hrhs : 0 ≤ Real.sqrt 2 * cfg.L := mul_nonneg (Real.sqrt_nonneg _) hLpos.le
    nlinarith [abs_nonneg ((C.pt i) 0), abs_nonneg ((C.pt i) 1)]
  have hbridge_len : dist (C.pt a) (C.pt b) ≤ 2 * cfg.L * Real.sqrt (9 + 144 / 289) :=
    dist_le_diam_Q2 hLpos.le (cfg.isUpper_inQ2 ha_u) (cfg.isLower_inQ2 hb_l)
  have hfinish : ∀ (p₁ p₂ : Fin P.card) (γ₁ γ₂ : List Point),
      IsStrictConvexChain γ₁ → IsXMonotone γ₁ → γ₁.head? = some (C.pt i) →
      (∀ z ∈ γ₁, |z 0| ≤ 3 * cfg.L ∧ |z 1| ≤ (12 / 17 : ℝ) * cfg.L) →
      (∃ w₁ : T.Walk (C.pt i) (C.pt p₁), walkLength w₁ = chainLength γ₁) →
      IsStrictConvexChain γ₂ → IsXMonotone γ₂ → γ₂.head? = some (C.pt j) →
      (∀ z ∈ γ₂, |z 0| ≤ 3 * cfg.L ∧ |z 1| ≤ (12 / 17 : ℝ) * cfg.L) →
      (∃ w₂ : T.Walk (C.pt j) (C.pt p₂), walkLength w₂ = chainLength γ₂) →
      T.Adj (C.pt p₁) (C.pt p₂) →
      dist (C.pt p₁) (C.pt p₂) ≤ 2 * cfg.L * Real.sqrt (9 + 144 / 289) →
      graphDist T (C.pt i) (C.pt j) ≤ kappaGT * cfg.L := by
    intro p₁ p₂ γ₁ γ₂ hc1 hm1 hh1 hr1 hw1 hc2 hm2 hh2 hr2 hw2 hadj12 hblen
    obtain ⟨w₁, hw₁⟩ := hw1
    obtain ⟨w₂, hw₂⟩ := hw2
    have hb1 := xMonotone_convexChain_length_le hc1 hm1 hh1 hr1
    have hb2 := xMonotone_convexChain_length_le hc2 hm2 hh2 hr2
    let w : T.Walk (C.pt i) (C.pt j) := w₁.append (SimpleGraph.Walk.cons hadj12 w₂.reverse)
    have hdw := graphDist_le_walkLength w
    simp only [w, walkLength_append, walkLength_cons, walkLength_reverse, hw₁, hw₂] at hdw
    rw [kappaGT_eq]
    linarith
  rcases cfg.uv_opposite with ⟨hi_u, hj_l⟩ | ⟨hi_l, hj_u⟩
  · have hi_up : cfg.isUpper i := (cfg.isUpper_iff i).mpr ⟨hi_u, by linarith [cfg.u_abs_x_le]⟩
    have hj_lo : cfg.isLower j := (cfg.isLower_iff j).mpr ⟨hj_l, by linarith [cfg.v_abs_x_le]⟩
    obtain ⟨γ₁, hc1, hm1, hh1, _, hr1, hw1⟩ := cfg.upper_subchain_in_Q2_and_mono hi_up ha_u
    obtain ⟨γ₂, hc2, hm2, hh2, _, hr2, hw2⟩ := cfg.lower_subchain_in_Q2_and_mono hj_lo hb_l
    exact hfinish a b γ₁ γ₂ hc1 hm1 hh1 hr1 (hw1 hL) hc2 hm2 hh2 hr2 (hw2 hL) hadj hbridge_len
  · have hi_lo : cfg.isLower i := (cfg.isLower_iff i).mpr ⟨hi_l, by linarith [cfg.u_abs_x_le]⟩
    have hj_up : cfg.isUpper j := (cfg.isUpper_iff j).mpr ⟨hj_u, by linarith [cfg.v_abs_x_le]⟩
    obtain ⟨γ₁, hc1, hm1, hh1, _, hr1, hw1⟩ := cfg.lower_subchain_in_Q2_and_mono hi_lo hb_l
    obtain ⟨γ₂, hc2, hm2, hh2, _, hr2, hw2⟩ := cfg.upper_subchain_in_Q2_and_mono hj_up ha_u
    exact hfinish b a γ₁ γ₂ hc1 hm1 hh1 hr1 (hw1 hL) hc2 hm2 hh2 hr2 (hw2 hL)
      hadj.symm (by rw [dist_comm]; exact hbridge_len)

/-! ### Lemma 5 (`lem:R1-nonempty`) -/

/-- **Lemma 5 (`lem:R1-nonempty`)**: If no bridge exists inside `Q₂`, then `R₁ ∩ P ≠ ∅`. -/
theorem exists_mem_R1_of_no_bridge (cfg : LocalChainsConfig C i j)
    {L_ord : List (Sym2 Point)} (hL : IsGreedyOrder P L_ord)
    (hno : ¬ cfg.HasBridge L_ord) :
    ∃ k : Fin P.card, inR1 cfg.L (C.pt k) := by
  classical
  by_contra hnoR1
  push Not at hnoR1
  have hLpos := cfg.L_pos'
  let SU : Finset (Fin P.card) := Finset.univ.filter fun k ↦ cfg.isUpper k ∧ inQ1 cfg.L (C.pt k)
  let SW : Finset (Fin P.card) := Finset.univ.filter fun k ↦ cfg.isLower k ∧ inQ1 cfg.L (C.pt k)
  have hSU_ne : SU.Nonempty := by
    rcases cfg.uv_opposite with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (cfg.isUpper_iff i).mpr ⟨h1, by linarith [cfg.u_abs_x_le]⟩, cfg.u_inQ1⟩⟩
    · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (cfg.isUpper_iff j).mpr ⟨h2, by linarith [cfg.v_abs_x_le]⟩, cfg.v_inQ1⟩⟩
  have hSW_ne : SW.Nonempty := by
    rcases cfg.uv_opposite with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (cfg.isLower_iff j).mpr ⟨h2, by linarith [cfg.v_abs_x_le]⟩, cfg.v_inQ1⟩⟩
    · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (cfg.isLower_iff i).mpr ⟨h1, by linarith [cfg.u_abs_x_le]⟩, cfg.u_inQ1⟩⟩
  obtain ⟨a, ha_mem, ha_min⟩ := Finset.exists_min_image SU (fun k ↦ (C.pt k) 0) hSU_ne
  obtain ⟨b, hb_mem, hb_min⟩ := Finset.exists_min_image SW (fun k ↦ (C.pt k) 0) hSW_ne
  have ha_u : cfg.isUpper a := (Finset.mem_filter.mp ha_mem).2.1
  have ha_q1 : inQ1 cfg.L (C.pt a) := (Finset.mem_filter.mp ha_mem).2.2
  have hb_l : cfg.isLower b := (Finset.mem_filter.mp hb_mem).2.1
  have hb_q1 : inQ1 cfg.L (C.pt b) := (Finset.mem_filter.mp hb_mem).2.2
  have hab : a ≠ b := fun h ↦ cfg.not_isLower_and_isUpper a ⟨h ▸ hb_l, ha_u⟩
  have hnot_adj : ¬ (greedyTriangulation P L_ord).Adj (C.pt a) (C.pt b) :=
    fun hadj ↦ hno ⟨a, b, ha_u, hb_l, hadj⟩
  have hab_lt : dist (C.pt a) (C.pt b) < (11 / 5 : ℝ) * cfg.L :=
    dist_lt_of_inQ1 hLpos ha_q1 hb_q1
  obtain ⟨p, hp, q, hq, hadj_pq, hcross_pq, hlen_pq⟩ :=
    greedyTriangulation_exists_blocker hL (C.pt_mem a) (C.pt_mem b)
      (fun h ↦ hab (C.pt_injective h)) hnot_adj
  set kp := C.idx p hp
  set kq := C.idx q hq
  have hp_eq : C.pt kp = p := C.pt_idx hp
  have hq_eq : C.pt kq = q := C.pt_idx hq
  rw [← hp_eq, ← hq_eq] at hadj_pq hcross_pq hlen_pq
  have hkpq : kp ≠ kq := fun h ↦ greedyTriangulation_adj_ne hadj_pq (congrArg C.pt h)
  have hne_pair : s(a, b) ≠ s(kp, kq) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot_adj hadj_pq
    · exact hnot_adj hadj_pq.symm
  have hinter := (C.segmentsCross_iff_interleave hab hkpq hne_pair).mp hcross_pq.symm
  -- Handle a crossing edge `(l, r)` with `CycOrder a l b` and `CycOrder b r a`.
  have hcontra : ∀ l r : Fin P.card, CycOrder a l b → CycOrder b r a →
      dist (C.pt l) (C.pt r) ≤ dist (C.pt a) (C.pt b) → False := by
    intro l r hord_l hord_r hdist
    have hl_left : leftOfQ2 cfg.L (C.pt l) := by
      rcases (cfg.cycOrder_upper_lower_iff ha_u hb_l l).mp hord_l with
          h1 | ⟨hlu, hxlt⟩ | ⟨hll, hxlt⟩
      · exact h1
      · exfalso
        have hnot_r1 := hnoR1 l
        have hl_in_q1 : inQ1 cfg.L (C.pt l) := by
          rcases (inQ2_partition hLpos).mp (cfg.isUpper_inQ2 hlu) with hr1 | hq1 | hr4
          · exact (hnot_r1 hr1).elim
          · exact hq1
          · exfalso
            have := ((inR4_coords hLpos).mp hr4).1
            have := (abs_le.mp ha_q1.1).2
            linarith
        have hmem : l ∈ SU := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlu, hl_in_q1⟩
        linarith [ha_min l hmem]
      · exfalso
        have hnot_r1 := hnoR1 l
        have hl_in_q1 : inQ1 cfg.L (C.pt l) := by
          rcases (inQ2_partition hLpos).mp (cfg.isLower_inQ2 hll) with hr1 | hq1 | hr4
          · exact (hnot_r1 hr1).elim
          · exact hq1
          · exfalso
            have := ((inR4_coords hLpos).mp hr4).1
            have := (abs_le.mp hb_q1.1).2
            linarith
        have hmem : l ∈ SW := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hll, hl_in_q1⟩
        linarith [hb_min l hmem]
    have hr_x : -(4 / 5 : ℝ) * cfg.L ≤ (C.pt r) 0 := by
      rcases (cfg.cycOrder_lower_upper_iff ha_u hb_l r).mp hord_r with h1 | ⟨_, hxgt⟩ | ⟨_, hxgt⟩
      · rw [rightOfQ2_iff] at h1; linarith
      · linarith [(abs_le.mp hb_q1.1).1]
      · linarith [(abs_le.mp ha_q1.1).1]
    have hsep : (11 / 5 : ℝ) * cfg.L < dist (C.pt l) (C.pt r) := by
      have hd := abs_sub_zero_le_dist (C.pt l) (C.pt r)
      have h1 : (11 / 5 : ℝ) * cfg.L < -((C.pt l) 0 - (C.pt r) 0) := by
        rw [leftOfQ2_iff] at hl_left; linarith
      linarith [neg_le_abs ((C.pt l) 0 - (C.pt r) 0)]
    linarith
  rcases hinter with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hcontra kp kq h1 h2 hlen_pq
  · exact hcontra kq kp h1 h2 (by rw [dist_comm]; exact hlen_pq)

end LocalChainsConfig

end Papers.arxiv_2608_09854
