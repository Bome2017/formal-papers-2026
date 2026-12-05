module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Regina S. Burachik, C. Yalçın Kaya,
   Xuemei Liu, "A Primal--Dual Penalty Algorithm and Optimal Control of the Double Integrator",
   arXiv:2606.06756, https://arxiv.org/abs/2606.06756. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partition of the Parameter Plane and Dual Regions

Formalization of Section 3.1 ("Partitioning the $r_1 r_2$-plane") of
Regina S. Burachik, C. Yalçın Kaya, and Xuemei Liu,
*A Primal--Dual Penalty Algorithm and Optimal Control of the Double Integrator*,
`arXiv:2606.06756`.

## Main declarations

* `SRegion`, `regionSet`, `mem_regionSet_iff`, `regionSet_pairwise_disjoint`,
  `existsUnique_regionSet`: the 13 pairwise-disjoint regions `I`--`XIII` partitioning the
  $(r_1, r_2)$-plane from Table 1.
* `M1`, `M2`, `cBar`, `M1_M2_eq_of_eq_nine_fifths`, `M1_M2_eq_of_eq_three_mul`, `cBar_pos_iff`,
  `cBar_zero_zero`: intersection quantities along $r_2 = \frac{9}{5}r_1$ and $r_2 = 3 r_1$
  and the least exact penalty threshold $\bar{c}(r_1, r_2)$.
* `V1`--`V9`, `VSet`, `VSet_subset_pos`, `lt_cBar_of_mem_VSet`: the nine parameter-penalty sets
  $V^1, \dots, V^9$ in $\mathbb{R}^2 \times \mathbb{R}_{++}$, positivity (Remark 3.1), and strict
  threshold bound $c < \bar{c}(r_1, r_2)$ for $V^1, \dots, V^8$.

## Source correspondence

* Table 1: `SRegion`, `regionSet`, `mem_regionSet_iff`,
  `regionSet_pairwise_disjoint`, `existsUnique_regionSet`.
* Equation `\eqref{eq:maxIntersect}`: `M1`, `M2`, `cBar`,
  `M1_M2_eq_of_eq_nine_fifths`, `M1_M2_eq_of_eq_three_mul`.
* Equations `\eqref{eq:r1r2cSet}`: `V1`--`V9`, `VSet`.
* Remark 3.1: `VSet_subset_pos`, `lt_cBar_of_mem_VSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_06756

/-! ### 1. Partition of the $(r_1, r_2)$-plane (Table 1) -/

/-- Index type for the 13 regions `I`--`XIII` partitioning the $(r_1, r_2)$-plane. -/
inductive SRegion : Type
  /-- Open sector $r_1, r_2 > 0$, $r_2 < \frac{9}{5} r_1$. -/
  | I : SRegion
  /-- Half-open sector $r_1, r_2 > 0$, $\frac{9}{5} r_1 < r_2 \le 3 r_1$. -/
  | II : SRegion
  /-- Open sector $r_1, r_2 > 0$, $r_2 > 3 r_1$. -/
  | III : SRegion
  /-- Second-quadrant half-open region $r_1 \le 0$, $r_2 > 0$. -/
  | IV : SRegion
  /-- Open sector $r_1, r_2 < 0$, $r_2 > \frac{9}{5} r_1$. -/
  | V : SRegion
  /-- Half-open sector $r_1, r_2 < 0$, $3 r_1 \le r_2 < \frac{9}{5} r_1$. -/
  | VI : SRegion
  /-- Open sector $r_1, r_2 < 0$, $r_2 < 3 r_1$. -/
  | VII : SRegion
  /-- Fourth-quadrant half-open region $r_1 \ge 0$, $r_2 < 0$. -/
  | VIII : SRegion
  /-- Open ray $r_1 > 0$, $r_2 = \frac{9}{5} r_1$. -/
  | IX : SRegion
  /-- Open ray $r_1 < 0$, $r_2 = \frac{9}{5} r_1$. -/
  | X : SRegion
  /-- Positive $r_1$-axis $r_1 > 0$, $r_2 = 0$. -/
  | XI : SRegion
  /-- Negative $r_1$-axis $r_1 < 0$, $r_2 = 0$. -/
  | XII : SRegion
  /-- The origin $(r_1, r_2) = (0, 0)$. -/
  | XIII : SRegion
  deriving DecidableEq, Repr

/-- The subset $S_j \subseteq \mathbb{R}^2$ associated with region $j \in \{\mathrm{I}, \dots,
\mathrm{XIII}\}$ in Table 1. -/
def regionSet : SRegion → Set (ℝ × ℝ)
  | .I => {p | 0 < p.1 ∧ 0 < p.2 ∧ p.2 < (9 / 5 : ℝ) * p.1}
  | .II => {p | 0 < p.1 ∧ 0 < p.2 ∧ (9 / 5 : ℝ) * p.1 < p.2 ∧ p.2 ≤ 3 * p.1}
  | .III => {p | 0 < p.1 ∧ 0 < p.2 ∧ 3 * p.1 < p.2}
  | .IV => {p | p.1 ≤ 0 ∧ 0 < p.2}
  | .V => {p | p.1 < 0 ∧ p.2 < 0 ∧ (9 / 5 : ℝ) * p.1 < p.2}
  | .VI => {p | p.1 < 0 ∧ p.2 < 0 ∧ 3 * p.1 ≤ p.2 ∧ p.2 < (9 / 5 : ℝ) * p.1}
  | .VII => {p | p.1 < 0 ∧ p.2 < 0 ∧ p.2 < 3 * p.1}
  | .VIII => {p | 0 ≤ p.1 ∧ p.2 < 0}
  | .IX => {p | 0 < p.1 ∧ p.2 = (9 / 5 : ℝ) * p.1}
  | .X => {p | p.1 < 0 ∧ p.2 = (9 / 5 : ℝ) * p.1}
  | .XI => {p | 0 < p.1 ∧ p.2 = 0}
  | .XII => {p | p.1 < 0 ∧ p.2 = 0}
  | .XIII => {p | p.1 = 0 ∧ p.2 = 0}

/-- Membership characterization for `regionSet j` matching Table 1 entry-by-entry. -/
@[simp]
theorem mem_regionSet_iff (j : SRegion) (r₁ r₂ : ℝ) :
    (r₁, r₂) ∈ regionSet j ↔
      match j with
      | .I => 0 < r₁ ∧ 0 < r₂ ∧ r₂ < (9 / 5 : ℝ) * r₁
      | .II => 0 < r₁ ∧ 0 < r₂ ∧ (9 / 5 : ℝ) * r₁ < r₂ ∧ r₂ ≤ 3 * r₁
      | .III => 0 < r₁ ∧ 0 < r₂ ∧ 3 * r₁ < r₂
      | .IV => r₁ ≤ 0 ∧ 0 < r₂
      | .V => r₁ < 0 ∧ r₂ < 0 ∧ (9 / 5 : ℝ) * r₁ < r₂
      | .VI => r₁ < 0 ∧ r₂ < 0 ∧ 3 * r₁ ≤ r₂ ∧ r₂ < (9 / 5 : ℝ) * r₁
      | .VII => r₁ < 0 ∧ r₂ < 0 ∧ r₂ < 3 * r₁
      | .VIII => 0 ≤ r₁ ∧ r₂ < 0
      | .IX => 0 < r₁ ∧ r₂ = (9 / 5 : ℝ) * r₁
      | .X => r₁ < 0 ∧ r₂ = (9 / 5 : ℝ) * r₁
      | .XI => 0 < r₁ ∧ r₂ = 0
      | .XII => r₁ < 0 ∧ r₂ = 0
      | .XIII => r₁ = 0 ∧ r₂ = 0 := by
  cases j <;> rfl

/-- Distinct regions `I`--`XIII` in Table 1 are disjoint. -/
theorem regionSet_pairwise_disjoint {i j : SRegion} (hij : i ≠ j) :
    Disjoint (regionSet i) (regionSet j) := by
  rw [Set.disjoint_left]
  rintro ⟨r₁, r₂⟩ hi hj
  cases i <;> cases j <;> simp only [mem_regionSet_iff] at hi hj <;>
    first | exact hij rfl | linarith

private lemma notMem_regionSet_of_ne {i j : SRegion} (hij : i ≠ j) {r₁ r₂ : ℝ}
    (hi : (r₁, r₂) ∈ regionSet i) : (r₁, r₂) ∉ regionSet j :=
  Set.disjoint_left.mp (regionSet_pairwise_disjoint hij) hi

private lemma exists_mem_regionSet (r₁ r₂ : ℝ) : ∃ i : SRegion, (r₁, r₂) ∈ regionSet i := by
  rcases lt_trichotomy r₂ 0 with hr₂ | rfl | hr₂
  · rcases le_or_gt 0 r₁ with hr₁ | hr₁
    · exact ⟨.VIII, by simp [hr₁, hr₂]⟩
    · rcases lt_trichotomy r₂ ((9 / 5 : ℝ) * r₁) with h95 | h95 | h95
      · rcases lt_or_ge r₂ (3 * r₁) with h3 | h3
        · exact ⟨.VII, by simp [hr₁, hr₂, h3]⟩
        · exact ⟨.VI, by simp [hr₁, hr₂, h3, h95]⟩
      · exact ⟨.X, by simp [hr₁, h95]⟩
      · exact ⟨.V, by simp [hr₁, hr₂, h95]⟩
  · rcases lt_trichotomy r₁ 0 with hr₁ | rfl | hr₁
    · exact ⟨.XII, by simp [hr₁]⟩
    · exact ⟨.XIII, by simp⟩
    · exact ⟨.XI, by simp [hr₁]⟩
  · rcases le_or_gt r₁ 0 with hr₁ | hr₁
    · exact ⟨.IV, by simp [hr₁, hr₂]⟩
    · rcases lt_trichotomy r₂ ((9 / 5 : ℝ) * r₁) with h95 | h95 | h95
      · exact ⟨.I, by simp [hr₁, hr₂, h95]⟩
      · exact ⟨.IX, by simp [hr₁, h95]⟩
      · rcases le_or_gt r₂ (3 * r₁) with h3 | h3
        · exact ⟨.II, by simp [hr₁, hr₂, h95, h3]⟩
        · exact ⟨.III, by simp [hr₁, hr₂, h3]⟩

/-- Every point `(r₁, r₂) ∈ ℝ²` belongs to a unique region among `I`--`XIII`. -/
theorem existsUnique_regionSet (r₁ r₂ : ℝ) : ∃! i : SRegion, (r₁, r₂) ∈ regionSet i := by
  obtain ⟨i, hi⟩ := exists_mem_regionSet r₁ r₂
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hne
  exact notMem_regionSet_of_ne hne hj hi

/-! ### 2. Threshold quantities `M1`, `M2`, and `cBar` -/

/-- First penalty threshold term $M_1(r_1, r_2) = |12 r_1 - 6 r_2|$. -/
def M1 (r₁ r₂ : ℝ) : ℝ := |12 * r₁ - 6 * r₂|

/-- Definitional formula for `M1`. -/
theorem M1_def : M1 = fun r₁ r₂ ↦ |12 * r₁ - 6 * r₂| := by rfl

@[simp, grind =]
theorem M1_apply (r₁ r₂ : ℝ) : M1 r₁ r₂ = |12 * r₁ - 6 * r₂| := by rfl

/-- Second penalty threshold term $M_2(r_1, r_2) = |-6 r_1 + 4 r_2|$. -/
def M2 (r₁ r₂ : ℝ) : ℝ := |-6 * r₁ + 4 * r₂|

/-- Definitional formula for `M2`. -/
theorem M2_def : M2 = fun r₁ r₂ ↦ |-6 * r₁ + 4 * r₂| := by rfl

@[simp, grind =]
theorem M2_apply (r₁ r₂ : ℝ) : M2 r₁ r₂ = |-6 * r₁ + 4 * r₂| := by rfl

/-- Threshold penalty parameter $\bar{c}(r_1, r_2) = \max\{M_1(r_1, r_2), M_2(r_1, r_2)\}$. -/
def cBar (r₁ r₂ : ℝ) : ℝ := max (M1 r₁ r₂) (M2 r₁ r₂)

/-- Definitional formula for `cBar`. -/
theorem cBar_def : cBar = fun r₁ r₂ ↦ max (M1 r₁ r₂) (M2 r₁ r₂) := by rfl

/-- Evaluation formula for `cBar` in terms of `M1` and `M2`. -/
theorem cBar_apply (r₁ r₂ : ℝ) : cBar r₁ r₂ = max (M1 r₁ r₂) (M2 r₁ r₂) := by rfl

@[simp, grind =]
theorem cBar_eq_max_abs (r₁ r₂ : ℝ) :
    cBar r₁ r₂ = max |12 * r₁ - 6 * r₂| |-6 * r₁ + 4 * r₂| := by
  rw [cBar_apply, M1_apply, M2_apply]

/-- First part of `\eqref{eq:maxIntersect}`: along the line $r_2 = \frac{9}{5} r_1$,
$M_1 = M_2 = \left|\frac{6}{5} r_1\right| = \left|\frac{2}{3} r_2\right|$. -/
theorem M1_M2_eq_of_eq_nine_fifths {r₁ r₂ : ℝ} (hr : r₂ = (9 / 5 : ℝ) * r₁) :
    M1 r₁ r₂ = M2 r₁ r₂ ∧ M1 r₁ r₂ = |(6 / 5 : ℝ) * r₁| ∧ M1 r₁ r₂ = |(2 / 3 : ℝ) * r₂| := by
  subst hr
  simp only [M1_apply, M2_apply]
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> ring

/-- Second part of `\eqref{eq:maxIntersect}`: along the line $r_2 = 3 r_1$,
$M_1 = M_2 = |6 r_1| = |2 r_2|$. -/
theorem M1_M2_eq_of_eq_three_mul {r₁ r₂ : ℝ} (hr : r₂ = 3 * r₁) :
    M1 r₁ r₂ = M2 r₁ r₂ ∧ M1 r₁ r₂ = |6 * r₁| ∧ M1 r₁ r₂ = |2 * r₂| := by
  subst hr
  simp only [M1_apply, M2_apply]
  have h1 : 12 * r₁ - 6 * (3 * r₁) = -(6 * r₁) := by ring
  have h2 : -6 * r₁ + 4 * (3 * r₁) = 6 * r₁ := by ring
  have h3 : 2 * (3 * r₁) = 6 * r₁ := by ring
  rw [h1, h2, h3, abs_neg]
  exact ⟨rfl, rfl, rfl⟩

/-- Along $r_2 = \frac{9}{5} r_1$, $\bar{c}(r_1, r_2) = \left|\frac{6}{5} r_1\right|$. -/
theorem cBar_eq_of_eq_nine_fifths {r₁ r₂ : ℝ} (hr : r₂ = (9 / 5 : ℝ) * r₁) :
    cBar r₁ r₂ = |(6 / 5 : ℝ) * r₁| := by
  obtain ⟨h12, h1, _⟩ := M1_M2_eq_of_eq_nine_fifths hr
  rw [cBar_apply, ← h12, max_self, h1]

/-- Along $r_2 = 3 r_1$, $\bar{c}(r_1, r_2) = |6 r_1|$. -/
theorem cBar_eq_of_eq_three_mul {r₁ r₂ : ℝ} (hr : r₂ = 3 * r₁) :
    cBar r₁ r₂ = |6 * r₁| := by
  obtain ⟨h12, h1, _⟩ := M1_M2_eq_of_eq_three_mul hr
  rw [cBar_apply, ← h12, max_self, h1]

/-- Nonnegativity of $\bar{c}(r_1, r_2)$. -/
theorem cBar_nonneg (r₁ r₂ : ℝ) : 0 ≤ cBar r₁ r₂ := by
  rw [cBar_eq_max_abs]
  exact le_max_of_le_left (abs_nonneg _)

/-- $\bar{c}(r_1, r_2) = 0$ if and only if $(r_1, r_2) = (0, 0)$. -/
theorem cBar_eq_zero_iff (r₁ r₂ : ℝ) : cBar r₁ r₂ = 0 ↔ r₁ = 0 ∧ r₂ = 0 := by
  rw [cBar_eq_max_abs]
  constructor
  · intro h
    have h1 : |12 * r₁ - 6 * r₂| ≤ 0 := (le_max_left _ _).trans_eq h
    have h2 : |-6 * r₁ + 4 * r₂| ≤ 0 := (le_max_right _ _).trans_eq h
    have h1e : 12 * r₁ - 6 * r₂ = 0 := abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
    have h2e : -6 * r₁ + 4 * r₂ = 0 := abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _))
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- Positivity of $\bar{c}(r_1, r_2)$ characterizes nonzero boundary data:
$\bar{c}(r_1, r_2) > 0 \iff (r_1, r_2) \ne (0, 0)$. -/
theorem cBar_pos_iff (r₁ r₂ : ℝ) : 0 < cBar r₁ r₂ ↔ (r₁, r₂) ≠ (0, 0) := by
  rw [lt_iff_le_and_ne, ne_comm, ne_eq, ne_eq, Prod.ext_iff]
  simp only [cBar_nonneg, true_and, cBar_eq_zero_iff]

/-- At the origin, $\bar{c}(0, 0) = 0$. -/
theorem cBar_zero_zero : cBar 0 0 = 0 :=
  (cBar_eq_zero_iff 0 0).mpr ⟨rfl, rfl⟩

/-! ### 3. Exact `cBar` formulas in Regions `I`--`XIII` -/

private lemma cBar_eq_of_nonneg {r₁ r₂ : ℝ} (h1 : 0 ≤ 12 * r₁ - 6 * r₂)
    (h2l : -6 * r₁ + 4 * r₂ ≤ 12 * r₁ - 6 * r₂) (h2r : 6 * r₁ - 4 * r₂ ≤ 12 * r₁ - 6 * r₂) :
    cBar r₁ r₂ = 12 * r₁ - 6 * r₂ := by
  rw [cBar_eq_max_abs, abs_of_nonneg h1, max_eq_left]
  exact abs_le.mpr ⟨by linarith, h2l⟩

private lemma cBar_eq_of_neg {r₁ r₂ : ℝ} (h1 : 12 * r₁ - 6 * r₂ ≤ 0)
    (h2l : -6 * r₁ + 4 * r₂ ≤ -12 * r₁ + 6 * r₂) (h2r : 6 * r₁ - 4 * r₂ ≤ -12 * r₁ + 6 * r₂) :
    cBar r₁ r₂ = -12 * r₁ + 6 * r₂ := by
  rw [cBar_eq_max_abs, abs_of_nonpos h1, max_eq_left]
  · ring
  · exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- In Region I, $\bar{c}(r_1, r_2) = 12 r_1 - 6 r_2$. -/
theorem cBar_eq_of_mem_I {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .I) :
    cBar r₁ r₂ = 12 * r₁ - 6 * r₂ := by
  simp only [mem_regionSet_iff] at h
  exact cBar_eq_of_nonneg (by linarith) (by linarith) (by linarith)

/-- In Region II, $\bar{c}(r_1, r_2) = -6 r_1 + 4 r_2$. -/
theorem cBar_eq_of_mem_II {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .II) :
    cBar r₁ r₂ = -6 * r₁ + 4 * r₂ := by
  simp only [mem_regionSet_iff] at h
  rw [cBar_eq_max_abs, abs_of_pos (by linarith : 0 < -6 * r₁ + 4 * r₂), max_eq_right]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- In Region III, $\bar{c}(r_1, r_2) = -12 r_1 + 6 r_2$. -/
theorem cBar_eq_of_mem_III {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .III) :
    cBar r₁ r₂ = -12 * r₁ + 6 * r₂ := by
  simp only [mem_regionSet_iff] at h
  exact cBar_eq_of_neg (by linarith) (by linarith) (by linarith)

/-- In Region IV, $\bar{c}(r_1, r_2) = -12 r_1 + 6 r_2$. -/
theorem cBar_eq_of_mem_IV {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .IV) :
    cBar r₁ r₂ = -12 * r₁ + 6 * r₂ := by
  simp only [mem_regionSet_iff] at h
  exact cBar_eq_of_neg (by linarith) (by linarith) (by linarith)

/-- In Region V, $\bar{c}(r_1, r_2) = -12 r_1 + 6 r_2$. -/
theorem cBar_eq_of_mem_V {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .V) :
    cBar r₁ r₂ = -12 * r₁ + 6 * r₂ := by
  simp only [mem_regionSet_iff] at h
  exact cBar_eq_of_neg (by linarith) (by linarith) (by linarith)

/-- In Region VI, $\bar{c}(r_1, r_2) = 6 r_1 - 4 r_2$. -/
theorem cBar_eq_of_mem_VI {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .VI) :
    cBar r₁ r₂ = 6 * r₁ - 4 * r₂ := by
  simp only [mem_regionSet_iff] at h
  rw [cBar_eq_max_abs, abs_of_neg (by linarith : -6 * r₁ + 4 * r₂ < 0), max_eq_right]
  · ring
  · exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- In Region VII, $\bar{c}(r_1, r_2) = 12 r_1 - 6 r_2$. -/
theorem cBar_eq_of_mem_VII {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .VII) :
    cBar r₁ r₂ = 12 * r₁ - 6 * r₂ := by
  simp only [mem_regionSet_iff] at h
  exact cBar_eq_of_nonneg (by linarith) (by linarith) (by linarith)

/-- In Region VIII, $\bar{c}(r_1, r_2) = 12 r_1 - 6 r_2$. -/
theorem cBar_eq_of_mem_VIII {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .VIII) :
    cBar r₁ r₂ = 12 * r₁ - 6 * r₂ := by
  simp only [mem_regionSet_iff] at h
  exact cBar_eq_of_nonneg (by linarith) (by linarith) (by linarith)

/-- In Region IX, $\bar{c}(r_1, r_2) = \frac{6}{5} r_1$ ($= 12 r_1 - 6 r_2$). -/
theorem cBar_eq_of_mem_IX {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .IX) :
    cBar r₁ r₂ = (6 / 5 : ℝ) * r₁ := by
  simp only [mem_regionSet_iff] at h
  rw [cBar_eq_of_eq_nine_fifths h.2, abs_of_pos (by linarith)]

/-- In Region X, $\bar{c}(r_1, r_2) = -\frac{6}{5} r_1$ ($= -12 r_1 + 6 r_2$). -/
theorem cBar_eq_of_mem_X {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .X) :
    cBar r₁ r₂ = -(6 / 5 : ℝ) * r₁ := by
  simp only [mem_regionSet_iff] at h
  rw [cBar_eq_of_eq_nine_fifths h.2, abs_of_neg (by linarith)]
  ring

/-- In Region XI, $\bar{c}(r_1, r_2) = 12 r_1 - 6 r_2$. -/
theorem cBar_eq_of_mem_XI {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .XI) :
    cBar r₁ r₂ = 12 * r₁ - 6 * r₂ := by
  simp only [mem_regionSet_iff] at h
  exact cBar_eq_of_nonneg (by linarith) (by linarith) (by linarith)

/-- In Region XII, $\bar{c}(r_1, r_2) = -12 r_1 + 6 r_2$. -/
theorem cBar_eq_of_mem_XII {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .XII) :
    cBar r₁ r₂ = -12 * r₁ + 6 * r₂ := by
  simp only [mem_regionSet_iff] at h
  exact cBar_eq_of_neg (by linarith) (by linarith) (by linarith)

/-- In Region XIII, $\bar{c}(r_1, r_2) = 0$. -/
theorem cBar_eq_of_mem_XIII {r₁ r₂ : ℝ} (h : (r₁, r₂) ∈ regionSet .XIII) :
    cBar r₁ r₂ = 0 := by
  simp only [mem_regionSet_iff] at h
  rw [h.1, h.2, cBar_zero_zero]

/-! ### 4. Parameter-penalty partition sets `V1`--`V9` and `VSet` (`eq:r1r2cSet`) -/

/-- Parameter-penalty set $V^1$ from `\eqref{eq:r1r2cSet}`. -/
def V1 : Set (ℝ × ℝ × ℝ) :=
  {p | (p.1, p.2.1) ∈ regionSet .I ∪ regionSet .II ∪ regionSet .III ∪ regionSet .IX ∧
    0 < p.2.2 ∧ p.2.2 < min ((6 / 5 : ℝ) * p.1) ((2 / 3 : ℝ) * p.2.1)}

/-- Definitional formula for `V1`. -/
theorem V1_def :
    V1 = {p : ℝ × ℝ × ℝ |
      (p.1, p.2.1) ∈ regionSet .I ∪ regionSet .II ∪ regionSet .III ∪ regionSet .IX ∧
      0 < p.2.2 ∧ p.2.2 < min ((6 / 5 : ℝ) * p.1) ((2 / 3 : ℝ) * p.2.1)} := by rfl

@[simp]
theorem mem_V1_iff (r₁ r₂ c : ℝ) :
    (r₁, r₂, c) ∈ V1 ↔
      ((r₁, r₂) ∈ regionSet .I ∨ (r₁, r₂) ∈ regionSet .II ∨
        (r₁, r₂) ∈ regionSet .III ∨ (r₁, r₂) ∈ regionSet .IX) ∧
      0 < c ∧ c < min ((6 / 5 : ℝ) * r₁) ((2 / 3 : ℝ) * r₂) := by
  change (_ ∈ _ ∧ _) ↔ _
  simp only [Set.mem_union, or_assoc]

/-- Parameter-penalty set $V^2$ from `\eqref{eq:r1r2cSet}`. -/
def V2 : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.2.2 ∧
    (((p.1, p.2.1) ∈ regionSet .VII ∧ -6 * p.1 < p.2.2 ∧ p.2.2 < -2 * p.2.1) ∨
      ((p.1, p.2.1) ∈ regionSet .VIII ∧ 0 < p.2.2 ∧ p.2.2 < -2 * p.2.1))}

/-- Definitional formula for `V2`. -/
theorem V2_def :
    V2 = {p : ℝ × ℝ × ℝ | 0 < p.2.2 ∧
      (((p.1, p.2.1) ∈ regionSet .VII ∧ -6 * p.1 < p.2.2 ∧ p.2.2 < -2 * p.2.1) ∨
        ((p.1, p.2.1) ∈ regionSet .VIII ∧ 0 < p.2.2 ∧ p.2.2 < -2 * p.2.1))} := by rfl

@[simp]
theorem mem_V2_iff (r₁ r₂ c : ℝ) :
    (r₁, r₂, c) ∈ V2 ↔
      0 < c ∧
      (((r₁, r₂) ∈ regionSet .VII ∧ -6 * r₁ < c ∧ c < -2 * r₂) ∨
        ((r₁, r₂) ∈ regionSet .VIII ∧ 0 < c ∧ c < -2 * r₂)) := by rfl

/-- Parameter-penalty set $V^3$ from `\eqref{eq:r1r2cSet}`. -/
def V3 : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.2.2 ∧
    (((p.1, p.2.1) ∈ regionSet .III ∧ 6 * p.1 < p.2.2 ∧ p.2.2 < 2 * p.2.1) ∨
      ((p.1, p.2.1) ∈ regionSet .IV ∧ 0 < p.2.2 ∧ p.2.2 < 2 * p.2.1))}

/-- Definitional formula for `V3`. -/
theorem V3_def :
    V3 = {p : ℝ × ℝ × ℝ | 0 < p.2.2 ∧
      (((p.1, p.2.1) ∈ regionSet .III ∧ 6 * p.1 < p.2.2 ∧ p.2.2 < 2 * p.2.1) ∨
        ((p.1, p.2.1) ∈ regionSet .IV ∧ 0 < p.2.2 ∧ p.2.2 < 2 * p.2.1))} := by rfl

@[simp]
theorem mem_V3_iff (r₁ r₂ c : ℝ) :
    (r₁, r₂, c) ∈ V3 ↔
      0 < c ∧
      (((r₁, r₂) ∈ regionSet .III ∧ 6 * r₁ < c ∧ c < 2 * r₂) ∨
        ((r₁, r₂) ∈ regionSet .IV ∧ 0 < c ∧ c < 2 * r₂)) := by rfl

/-- Parameter-penalty set $V^4$ from `\eqref{eq:r1r2cSet}`. -/
def V4 : Set (ℝ × ℝ × ℝ) :=
  {p | (p.1, p.2.1) ∈ regionSet .V ∪ regionSet .VI ∪ regionSet .VII ∪ regionSet .X ∧
    0 < p.2.2 ∧ p.2.2 < min (-(6 / 5 : ℝ) * p.1) (-(2 / 3 : ℝ) * p.2.1)}

/-- Definitional formula for `V4`. -/
theorem V4_def :
    V4 = {p : ℝ × ℝ × ℝ |
      (p.1, p.2.1) ∈ regionSet .V ∪ regionSet .VI ∪ regionSet .VII ∪ regionSet .X ∧
      0 < p.2.2 ∧ p.2.2 < min (-(6 / 5 : ℝ) * p.1) (-(2 / 3 : ℝ) * p.2.1)} := by rfl

@[simp]
theorem mem_V4_iff (r₁ r₂ c : ℝ) :
    (r₁, r₂, c) ∈ V4 ↔
      ((r₁, r₂) ∈ regionSet .V ∨ (r₁, r₂) ∈ regionSet .VI ∨
        (r₁, r₂) ∈ regionSet .VII ∨ (r₁, r₂) ∈ regionSet .X) ∧
      0 < c ∧ c < min (-(6 / 5 : ℝ) * r₁) (-(2 / 3 : ℝ) * r₂) := by
  change (_ ∈ _ ∧ _) ↔ _
  simp only [Set.mem_union, or_assoc]

/-- Parameter-penalty set $V^5$ from `\eqref{eq:r1r2cSet}`. -/
def V5 : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.2.2 ∧
    (((p.1, p.2.1) ∈ regionSet .II ∧
        (6 / 5 : ℝ) * p.1 ≤ p.2.2 ∧ p.2.2 < -6 * p.1 + 4 * p.2.1) ∨
      ((p.1, p.2.1) ∈ regionSet .III ∧ (6 / 5 : ℝ) * p.1 ≤ p.2.2 ∧ p.2.2 ≤ 6 * p.1))}

/-- Definitional formula for `V5`. -/
theorem V5_def :
    V5 = {p : ℝ × ℝ × ℝ | 0 < p.2.2 ∧
      (((p.1, p.2.1) ∈ regionSet .II ∧
          (6 / 5 : ℝ) * p.1 ≤ p.2.2 ∧ p.2.2 < -6 * p.1 + 4 * p.2.1) ∨
        ((p.1, p.2.1) ∈ regionSet .III ∧ (6 / 5 : ℝ) * p.1 ≤ p.2.2 ∧ p.2.2 ≤ 6 * p.1))} := by
  rfl

@[simp]
theorem mem_V5_iff (r₁ r₂ c : ℝ) :
    (r₁, r₂, c) ∈ V5 ↔
      0 < c ∧
      (((r₁, r₂) ∈ regionSet .II ∧ (6 / 5 : ℝ) * r₁ ≤ c ∧ c < -6 * r₁ + 4 * r₂) ∨
        ((r₁, r₂) ∈ regionSet .III ∧ (6 / 5 : ℝ) * r₁ ≤ c ∧ c ≤ 6 * r₁)) := by rfl

/-- Parameter-penalty set $V^6$ from `\eqref{eq:r1r2cSet}`. -/
def V6 : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.2.2 ∧
    (((p.1, p.2.1) ∈ regionSet .VI ∧
        -(6 / 5 : ℝ) * p.1 ≤ p.2.2 ∧ p.2.2 < 6 * p.1 - 4 * p.2.1) ∨
      ((p.1, p.2.1) ∈ regionSet .VII ∧ -(6 / 5 : ℝ) * p.1 ≤ p.2.2 ∧ p.2.2 ≤ -6 * p.1))}

/-- Definitional formula for `V6`. -/
theorem V6_def :
    V6 = {p : ℝ × ℝ × ℝ | 0 < p.2.2 ∧
      (((p.1, p.2.1) ∈ regionSet .VI ∧
          -(6 / 5 : ℝ) * p.1 ≤ p.2.2 ∧ p.2.2 < 6 * p.1 - 4 * p.2.1) ∨
        ((p.1, p.2.1) ∈ regionSet .VII ∧ -(6 / 5 : ℝ) * p.1 ≤ p.2.2 ∧ p.2.2 ≤ -6 * p.1))} := by
  rfl

@[simp]
theorem mem_V6_iff (r₁ r₂ c : ℝ) :
    (r₁, r₂, c) ∈ V6 ↔
      0 < c ∧
      (((r₁, r₂) ∈ regionSet .VI ∧ -(6 / 5 : ℝ) * r₁ ≤ c ∧ c < 6 * r₁ - 4 * r₂) ∨
        ((r₁, r₂) ∈ regionSet .VII ∧ -(6 / 5 : ℝ) * r₁ ≤ c ∧ c ≤ -6 * r₁)) := by rfl

/-- Parameter-penalty set $V^7$ from `\eqref{eq:r1r2cSet}`. -/
def V7 : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.2.2 ∧
    (((p.1, p.2.1) ∈ regionSet .VII ∪ regionSet .VIII ∧
        -2 * p.2.1 ≤ p.2.2 ∧ p.2.2 < 12 * p.1 - 6 * p.2.1) ∨
      ((p.1, p.2.1) ∈ regionSet .I ∧
        (2 / 3 : ℝ) * p.2.1 ≤ p.2.2 ∧ p.2.2 < 12 * p.1 - 6 * p.2.1) ∨
      ((p.1, p.2.1) ∈ regionSet .XI ∧ 0 < p.2.2 ∧ p.2.2 < 12 * p.1 - 6 * p.2.1))}

/-- Definitional formula for `V7`. -/
theorem V7_def :
    V7 = {p : ℝ × ℝ × ℝ | 0 < p.2.2 ∧
      (((p.1, p.2.1) ∈ regionSet .VII ∪ regionSet .VIII ∧
          -2 * p.2.1 ≤ p.2.2 ∧ p.2.2 < 12 * p.1 - 6 * p.2.1) ∨
        ((p.1, p.2.1) ∈ regionSet .I ∧
          (2 / 3 : ℝ) * p.2.1 ≤ p.2.2 ∧ p.2.2 < 12 * p.1 - 6 * p.2.1) ∨
        ((p.1, p.2.1) ∈ regionSet .XI ∧ 0 < p.2.2 ∧ p.2.2 < 12 * p.1 - 6 * p.2.1))} := by rfl

@[simp]
theorem mem_V7_iff (r₁ r₂ c : ℝ) :
    (r₁, r₂, c) ∈ V7 ↔
      0 < c ∧
      ((((r₁, r₂) ∈ regionSet .VII ∨ (r₁, r₂) ∈ regionSet .VIII) ∧
          -2 * r₂ ≤ c ∧ c < 12 * r₁ - 6 * r₂) ∨
        ((r₁, r₂) ∈ regionSet .I ∧ (2 / 3 : ℝ) * r₂ ≤ c ∧ c < 12 * r₁ - 6 * r₂) ∨
        ((r₁, r₂) ∈ regionSet .XI ∧ 0 < c ∧ c < 12 * r₁ - 6 * r₂)) := by
  change (0 < c ∧ (_ ∈ _ ∧ _ ∨ _)) ↔ _
  simp only [Set.mem_union]

/-- Parameter-penalty set $V^8$ from `\eqref{eq:r1r2cSet}`. -/
def V8 : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.2.2 ∧
    (((p.1, p.2.1) ∈ regionSet .III ∪ regionSet .IV ∧
        2 * p.2.1 ≤ p.2.2 ∧ p.2.2 < -12 * p.1 + 6 * p.2.1) ∨
      ((p.1, p.2.1) ∈ regionSet .V ∧
        -(2 / 3 : ℝ) * p.2.1 ≤ p.2.2 ∧ p.2.2 < -12 * p.1 + 6 * p.2.1) ∨
      ((p.1, p.2.1) ∈ regionSet .XII ∧ 0 < p.2.2 ∧ p.2.2 < -12 * p.1 + 6 * p.2.1))}

/-- Definitional formula for `V8`. -/
theorem V8_def :
    V8 = {p : ℝ × ℝ × ℝ | 0 < p.2.2 ∧
      (((p.1, p.2.1) ∈ regionSet .III ∪ regionSet .IV ∧
          2 * p.2.1 ≤ p.2.2 ∧ p.2.2 < -12 * p.1 + 6 * p.2.1) ∨
        ((p.1, p.2.1) ∈ regionSet .V ∧
          -(2 / 3 : ℝ) * p.2.1 ≤ p.2.2 ∧ p.2.2 < -12 * p.1 + 6 * p.2.1) ∨
        ((p.1, p.2.1) ∈ regionSet .XII ∧ 0 < p.2.2 ∧ p.2.2 < -12 * p.1 + 6 * p.2.1))} := by
  rfl

@[simp]
theorem mem_V8_iff (r₁ r₂ c : ℝ) :
    (r₁, r₂, c) ∈ V8 ↔
      0 < c ∧
      ((((r₁, r₂) ∈ regionSet .III ∨ (r₁, r₂) ∈ regionSet .IV) ∧
          2 * r₂ ≤ c ∧ c < -12 * r₁ + 6 * r₂) ∨
        ((r₁, r₂) ∈ regionSet .V ∧ -(2 / 3 : ℝ) * r₂ ≤ c ∧ c < -12 * r₁ + 6 * r₂) ∨
        ((r₁, r₂) ∈ regionSet .XII ∧ 0 < c ∧ c < -12 * r₁ + 6 * r₂)) := by
  change (0 < c ∧ (_ ∈ _ ∧ _ ∨ _)) ↔ _
  simp only [Set.mem_union]

/-- Parameter-penalty set $V^9$ from `\eqref{eq:r1r2cSet}`. -/
def V9 : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.2.2 ∧ cBar p.1 p.2.1 ≤ p.2.2}

/-- Definitional formula for `V9`. -/
theorem V9_def : V9 = {p : ℝ × ℝ × ℝ | 0 < p.2.2 ∧ cBar p.1 p.2.1 ≤ p.2.2} := by rfl

/-- Membership characterization for `V9` in terms of `cBar`. -/
theorem mem_V9_iff_cBar (r₁ r₂ c : ℝ) : (r₁, r₂, c) ∈ V9 ↔ 0 < c ∧ cBar r₁ r₂ ≤ c := by rfl

@[simp]
theorem mem_V9_iff (r₁ r₂ c : ℝ) :
    (r₁, r₂, c) ∈ V9 ↔ 0 < c ∧ max |12 * r₁ - 6 * r₂| |-6 * r₁ + 4 * r₂| ≤ c := by
  rw [mem_V9_iff_cBar, cBar_eq_max_abs]

/-- Indexed family of the nine parameter-penalty sets $V^1, \dots, V^9$ (`0`-indexed via
`Fin 9`, so `VSet 0 = V1`, ..., `VSet 8 = V9`). -/
def VSet : Fin 9 → Set (ℝ × ℝ × ℝ)
  | 0 => V1 | 1 => V2 | 2 => V3 | 3 => V4 | 4 => V5
  | 5 => V6 | 6 => V7 | 7 => V8 | 8 => V9

/-- Definitional formula for `VSet`. -/
theorem VSet_def :
    VSet = fun i : Fin 9 ↦ match i with
      | 0 => V1 | 1 => V2 | 2 => V3 | 3 => V4 | 4 => V5
      | 5 => V6 | 6 => V7 | 7 => V8 | 8 => V9 := by
  funext i
  rcases i with ⟨n, hn⟩
  rcases (by omega :
      n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

@[simp] theorem VSet_zero : VSet 0 = V1 := by rfl
@[simp] theorem VSet_one : VSet 1 = V2 := by rfl
@[simp] theorem VSet_two : VSet 2 = V3 := by rfl
@[simp] theorem VSet_three : VSet 3 = V4 := by rfl
@[simp] theorem VSet_four : VSet 4 = V5 := by rfl
@[simp] theorem VSet_five : VSet 5 = V6 := by rfl
@[simp] theorem VSet_six : VSet 6 = V7 := by rfl
@[simp] theorem VSet_seven : VSet 7 = V8 := by rfl
@[simp] theorem VSet_eight : VSet 8 = V9 := by rfl

private lemma fin9_cases {P : Fin 9 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (i : Fin 9) : P i := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
    rcases i with ⟨n, hn⟩
    rcases (by omega :
        n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Fin.ext_iff] <;> decide
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- **Remark 3.1**: $\bigcup_{i=1}^9 V^i \subseteq
\mathbb{R}^2 \times \mathbb{R}_{++}$, i.e., every member of `VSet i` has strictly positive
penalty parameter $c > 0$. -/
theorem VSet_subset_pos {i : Fin 9} {r₁ r₂ c : ℝ} (h : (r₁, r₂, c) ∈ VSet i) : 0 < c := by
  induction i using fin9_cases
  · simp only [VSet_zero, mem_V1_iff] at h; exact h.2.1
  · simp only [VSet_one, mem_V2_iff] at h; exact h.1
  · simp only [VSet_two, mem_V3_iff] at h; exact h.1
  · simp only [VSet_three, mem_V4_iff] at h; exact h.2.1
  · simp only [VSet_four, mem_V5_iff] at h; exact h.1
  · simp only [VSet_five, mem_V6_iff] at h; exact h.1
  · simp only [VSet_six, mem_V7_iff] at h; exact h.1
  · simp only [VSet_seven, mem_V8_iff] at h; exact h.1
  · simp only [VSet_eight, mem_V9_iff] at h; exact h.1

/-- For any index $i \ne 8$ ($V^1, \dots, V^8$), membership $(r_1, r_2, c) \in V^i$ implies
$c < \bar{c}(r_1, r_2)$. -/
theorem lt_cBar_of_mem_VSet {i : Fin 9} (hi : i ≠ 8) {r₁ r₂ c : ℝ}
    (h : (r₁, r₂, c) ∈ VSet i) : c < cBar r₁ r₂ := by
  induction i using fin9_cases
  · simp only [VSet_zero, mem_V1_iff, lt_min_iff] at h
    rcases h.1 with hr | hr | hr | hr
    · rw [cBar_eq_of_mem_I hr]; simp only [mem_regionSet_iff] at hr; linarith
    · rw [cBar_eq_of_mem_II hr]; simp only [mem_regionSet_iff] at hr; linarith
    · rw [cBar_eq_of_mem_III hr]; simp only [mem_regionSet_iff] at hr; linarith
    · rw [cBar_eq_of_mem_IX hr]; exact h.2.2.1
  · simp only [VSet_one, mem_V2_iff] at h
    rcases h.2 with ⟨hr, _, hhi⟩ | ⟨hr, _, hhi⟩
    · rw [cBar_eq_of_mem_VII hr]; simp only [mem_regionSet_iff] at hr; linarith
    · rw [cBar_eq_of_mem_VIII hr]; simp only [mem_regionSet_iff] at hr; linarith
  · simp only [VSet_two, mem_V3_iff] at h
    rcases h.2 with ⟨hr, _, hhi⟩ | ⟨hr, _, hhi⟩
    · rw [cBar_eq_of_mem_III hr]; simp only [mem_regionSet_iff] at hr; linarith
    · rw [cBar_eq_of_mem_IV hr]; simp only [mem_regionSet_iff] at hr; linarith
  · simp only [VSet_three, mem_V4_iff, lt_min_iff] at h
    rcases h.1 with hr | hr | hr | hr
    · rw [cBar_eq_of_mem_V hr]; simp only [mem_regionSet_iff] at hr; linarith
    · rw [cBar_eq_of_mem_VI hr]; simp only [mem_regionSet_iff] at hr; linarith
    · rw [cBar_eq_of_mem_VII hr]; simp only [mem_regionSet_iff] at hr; linarith
    · rw [cBar_eq_of_mem_X hr]; exact h.2.2.1
  · simp only [VSet_four, mem_V5_iff] at h
    rcases h.2 with ⟨hr, _, hhi⟩ | ⟨hr, _, hhi⟩
    · rw [cBar_eq_of_mem_II hr]; exact hhi
    · rw [cBar_eq_of_mem_III hr]; simp only [mem_regionSet_iff] at hr; linarith
  · simp only [VSet_five, mem_V6_iff] at h
    rcases h.2 with ⟨hr, _, hhi⟩ | ⟨hr, _, hhi⟩
    · rw [cBar_eq_of_mem_VI hr]; exact hhi
    · rw [cBar_eq_of_mem_VII hr]; simp only [mem_regionSet_iff] at hr; linarith
  · simp only [VSet_six, mem_V7_iff] at h
    rcases h.2 with ⟨hr | hr, _, hhi⟩ | ⟨hr, _, hhi⟩ | ⟨hr, _, hhi⟩
    · rw [cBar_eq_of_mem_VII hr]; exact hhi
    · rw [cBar_eq_of_mem_VIII hr]; exact hhi
    · rw [cBar_eq_of_mem_I hr]; exact hhi
    · rw [cBar_eq_of_mem_XI hr]; exact hhi
  · simp only [VSet_seven, mem_V8_iff] at h
    rcases h.2 with ⟨hr | hr, _, hhi⟩ | ⟨hr, _, hhi⟩ | ⟨hr, _, hhi⟩
    · rw [cBar_eq_of_mem_III hr]; exact hhi
    · rw [cBar_eq_of_mem_IV hr]; exact hhi
    · rw [cBar_eq_of_mem_V hr]; exact hhi
    · rw [cBar_eq_of_mem_XII hr]; exact hhi
  · exact absurd rfl hi

end Papers.arxiv_2606_06756
