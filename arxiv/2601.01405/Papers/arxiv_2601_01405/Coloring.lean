module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay-Anne Bulauan, John Rick Manzanares,
   "Efficient Cover Construction for Ball Mapper via Accelerated Range Queries",
   arXiv:2601.01405v1, https://arxiv.org/abs/2601.01405v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01405.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Basic

/-!
# Ball Mapper Coloring Bounds, Repairs, Sharpness, and Counterexamples

This module formalizes Section 2.3 of
*Efficient Cover Construction for Ball Mapper via Accelerated Range Queries*
(`arXiv:2601.01405v1`), including the coloring examples after Proposition 2.4, the repaired
sharp bounds for Propositions 2.4 and 2.5, explicit sharpness theorems showing the repaired
constants `2 k ε` and `4 k ε` are tight, center-point companions recovering `k ε` and `2 k ε`
at the landmark centers, and concrete mean-coloring counterexamples refuting the unrepaired
constants `k ε` and `2 k ε` on a unified 7-point metric space.
-/

public section

namespace Papers.arxiv_2601_01405

section RangeBoundedExamples

variable {X : Type*} [MetricSpace X] [Fintype X]

/-- The minimum coloring satisfies `IsRangeBoundedColoring` (Section 2.3, coloring examples
after Proposition 2.4). -/
theorem isRangeBoundedColoring_minColoring {ε : ℝ} (hε : 0 < ε) (f : X → ℝ) (N : Set X) :
    IsRangeBoundedColoring hε f N (minColoring hε f N) := by
  rw [isRangeBoundedColoring_iff]
  intro l
  rw [minColoring_eq]
  have hmem := self_mem_landmarkBall hε l.1
  exact ⟨le_rfl, (Finset.inf'_le f hmem).trans (Finset.le_sup' f hmem)⟩

/-- The maximum coloring satisfies `IsRangeBoundedColoring` (Section 2.3, coloring examples
after Proposition 2.4). -/
theorem isRangeBoundedColoring_maxColoring {ε : ℝ} (hε : 0 < ε) (f : X → ℝ) (N : Set X) :
    IsRangeBoundedColoring hε f N (maxColoring hε f N) := by
  rw [isRangeBoundedColoring_iff]
  intro l
  rw [maxColoring_eq]
  have hmem := self_mem_landmarkBall hε l.1
  exact ⟨(Finset.inf'_le f hmem).trans (Finset.le_sup' f hmem), le_rfl⟩

/-- Any convex combination over each landmark ball `X_i` (including weighted means, trimmed
means, and medians) satisfies `IsRangeBoundedColoring` (Section 2.3, coloring examples after
Proposition 2.4). -/
theorem isRangeBoundedColoring_convexCombination {ε : ℝ} (hε : 0 < ε) (f : X → ℝ) (N : Set X)
    (w : N → X → ℝ)
    (hw_nonneg : ∀ l : N, ∀ x ∈ landmarkBall ε (l : X), 0 ≤ w l x)
    (hw_sum : ∀ l : N, ∑ x ∈ landmarkBall ε (l : X), w l x = 1) :
    IsRangeBoundedColoring hε f N (fun l ↦ ∑ x ∈ landmarkBall ε (l : X), w l x * f x) := by
  rw [isRangeBoundedColoring_iff]
  intro l
  set B := landmarkBall ε (l : X)
  have hB : B.Nonempty := landmarkBall_nonempty hε l.1
  constructor
  · calc
      B.inf' hB f = (∑ x ∈ B, w l x) * B.inf' hB f := by rw [hw_sum l, one_mul]
      _ = ∑ x ∈ B, w l x * B.inf' hB f := by rw [Finset.sum_mul]
      _ ≤ ∑ x ∈ B, w l x * f x := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        exact mul_le_mul_of_nonneg_left (Finset.inf'_le f hx) (hw_nonneg l x hx)
  · calc
      ∑ x ∈ B, w l x * f x ≤ ∑ x ∈ B, w l x * B.sup' hB f := by
        refine Finset.sum_le_sum fun x hx ↦ ?_
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' f hx) (hw_nonneg l x hx)
      _ = (∑ x ∈ B, w l x) * B.sup' hB f := by rw [Finset.sum_mul]
      _ = B.sup' hB f := by rw [hw_sum l, one_mul]

/-- The average (mean) coloring satisfies `IsRangeBoundedColoring` (Section 2.3). -/
theorem isRangeBoundedColoring_meanColoring {ε : ℝ} (hε : 0 < ε) (f : X → ℝ) (N : Set X) :
    IsRangeBoundedColoring hε f N (meanColoring ε f N) := by
  have hconv := (isRangeBoundedColoring_iff hε).mp <|
    isRangeBoundedColoring_convexCombination hε f N
    (fun l _ ↦ (1 : ℝ) / ((landmarkBall ε (l : X)).card : ℝ))
    (fun _ _ _ ↦ by positivity)
    (fun l ↦ by
      have hpos : (0 : ℝ) < ((landmarkBall ε (l : X)).card : ℝ) := by
        exact_mod_cast (landmarkBall_nonempty hε l.1).card_pos
      rw [Finset.sum_const, nsmul_eq_mul, one_div, mul_inv_cancel₀ hpos.ne'])
  rw [isRangeBoundedColoring_iff]
  intro l
  have heq : meanColoring ε f N l =
      ∑ x ∈ landmarkBall ε (l : X), (1 : ℝ) / ((landmarkBall ε (l : X)).card : ℝ) * f x := by
    rw [meanColoring_eq, ← Finset.mul_sum, one_div, inv_mul_eq_div]
  rw [heq]
  exact hconv l

/-- The range coloring does not in general satisfy `IsRangeBoundedColoring` (Section 2.3,
coloring examples after Proposition 2.4). -/
theorem not_isRangeBoundedColoring_rangeColoring :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Fintype X) (N : Set X) (f : X → ℝ),
      IsEpsilonNet 2 N ∧ ¬ IsRangeBoundedColoring (by norm_num : (0 : ℝ) < 2) f N
        (rangeColoring (by norm_num : (0 : ℝ) < 2) f N) := by
  let S : Finset ℝ := {10, 11}
  let p₀ : S := ⟨10, by simp [S]⟩
  let p₁ : S := ⟨11, by simp [S]⟩
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hcases : ∀ x : S, x = p₀ ∨ x = p₁ := by
    rintro ⟨x, hx⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hnet : IsEpsilonNet 2 ({p₀} : Set S) := by
    refine ⟨h2, ?_, by simp⟩
    intro x
    refine ⟨p₀, Set.mem_singleton p₀, ?_⟩
    rcases hcases x with rfl | rfl
    · simp [h2]
    · change |(11 : ℝ) - 10| < 2; norm_num
  refine ⟨S, inferInstance, inferInstance, {p₀}, Subtype.val, hnet, ?_⟩
  intro hrb
  have hmin := ((isRangeBoundedColoring_iff h2).mp hrb ⟨p₀, Set.mem_singleton p₀⟩).1
  have hmin_ge : (10 : ℝ) ≤ (landmarkBall 2 p₀).inf' (landmarkBall_nonempty h2 p₀) Subtype.val := by
    rw [Finset.le_inf'_iff]
    intro x _
    rcases hcases x with rfl | rfl <;> norm_num [p₀, p₁]
  have hmax_le : (landmarkBall 2 p₀).sup' (landmarkBall_nonempty h2 p₀) Subtype.val ≤ 11 := by
    rw [Finset.sup'_le_iff]
    intro x _
    rcases hcases x with rfl | rfl <;> norm_num [p₀, p₁]
  have hrange_le : rangeColoring h2 Subtype.val {p₀} ⟨p₀, Set.mem_singleton p₀⟩ ≤ 1 := by
    rw [rangeColoring_eq, maxColoring_eq, minColoring_eq]
    linarith
  linarith

/-- The empirical variance coloring does not in general satisfy `IsRangeBoundedColoring`
(Section 2.3, coloring examples after Proposition 2.4). -/
theorem not_isRangeBoundedColoring_varianceColoring :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Fintype X) (N : Set X) (f : X → ℝ),
      IsEpsilonNet 2 N ∧ ¬ IsRangeBoundedColoring (by norm_num : (0 : ℝ) < 2) f N
        (varianceColoring 2 f N) := by
  let S : Finset ℝ := {10, 11}
  let p₀ : S := ⟨10, by simp [S]⟩
  let p₁ : S := ⟨11, by simp [S]⟩
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hcases : ∀ x : S, x = p₀ ∨ x = p₁ := by
    rintro ⟨x, hx⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hne : p₀ ≠ p₁ := by
    intro h
    have : (10 : ℝ) = 11 := congrArg Subtype.val h
    norm_num at this
  have hnet : IsEpsilonNet 2 ({p₀} : Set S) := by
    refine ⟨h2, ?_, by simp⟩
    intro x
    refine ⟨p₀, Set.mem_singleton p₀, ?_⟩
    rcases hcases x with rfl | rfl
    · simp [h2]
    · change |(11 : ℝ) - 10| < 2; norm_num
  refine ⟨S, inferInstance, inferInstance, {p₀}, Subtype.val, hnet, ?_⟩
  intro hrb
  have hmin := ((isRangeBoundedColoring_iff h2).mp hrb ⟨p₀, Set.mem_singleton p₀⟩).1
  have hball : landmarkBall 2 p₀ = {p₀, p₁} := by
    ext x
    simp only [mem_landmarkBall, Finset.mem_insert, Finset.mem_singleton]
    rcases hcases x with rfl | rfl
    · simp [h2]
    · simp only [hne.symm, or_true, iff_true]
      change |(11 : ℝ) - 10| < 2
      norm_num
  have hmin_ge : (10 : ℝ) ≤ (landmarkBall 2 p₀).inf' (landmarkBall_nonempty h2 p₀) Subtype.val := by
    rw [Finset.le_inf'_iff]
    intro x _
    rcases hcases x with rfl | rfl <;> norm_num [p₀, p₁]
  have hmean : meanColoring 2 Subtype.val {p₀} ⟨p₀, Set.mem_singleton p₀⟩ = 21 / 2 := by
    rw [meanColoring_eq]
    change (∑ x ∈ landmarkBall 2 p₀, (x : ℝ)) / ((landmarkBall 2 p₀).card : ℝ) = 21 / 2
    rw [hball, Finset.sum_pair hne, Finset.card_pair hne]
    norm_num [p₀, p₁]
  have hvar : varianceColoring 2 Subtype.val {p₀} ⟨p₀, Set.mem_singleton p₀⟩ = 1 / 4 := by
    rw [varianceColoring_eq, hmean]
    change (∑ x ∈ landmarkBall 2 p₀, ((x : ℝ) - 21 / 2) ^ 2) / ((landmarkBall 2 p₀).card : ℝ) =
      1 / 4
    rw [hball, Finset.sum_pair hne, Finset.card_pair hne]
    norm_num [p₀, p₁]
  linarith

end RangeBoundedExamples

section Propositions24And25

variable {X : Type*} [MetricSpace X] [Fintype X]

/-- Center-point companion to Proposition 2.4: at the landmark `l` itself, the coloring
value differs from `f l` by at most `k * ε` (and strictly less when `0 < k`). -/
theorem abs_sub_coloring_landmark_le {ε : ℝ} (hε : 0 < ε) {k : NNReal} {f : X → ℝ}
    (hf : LipschitzWith k f) {N : Set X} {c : N → ℝ}
    (hc : IsRangeBoundedColoring hε f N c) (l : N) :
    |f (l : X) - c l| ≤ (k : ℝ) * ε := by
  obtain ⟨⟨x₁, hx₁, hfx₁⟩, ⟨x₂, hx₂, hfx₂⟩⟩ := (isRangeBoundedColoring_iff_exists hε).mp hc l
  have hlip := lipschitzWith_iff_abs_sub_le.mp hf
  have h1 : f (l : X) - c l ≤ (k : ℝ) * ε := by
    calc
      f (l : X) - c l ≤ f (l : X) - f x₁ := by linarith
      _ ≤ |f (l : X) - f x₁| := le_abs_self _
      _ ≤ (k : ℝ) * dist (l : X) x₁ := hlip _ _
      _ = (k : ℝ) * dist x₁ (l : X) := by rw [dist_comm]
      _ ≤ (k : ℝ) * ε := by
        exact mul_le_mul_of_nonneg_left (mem_landmarkBall.mp hx₁).le k.coe_nonneg
  have h2 : -(f (l : X) - c l) ≤ (k : ℝ) * ε := by
    calc
      -(f (l : X) - c l) = c l - f (l : X) := by ring
      _ ≤ f x₂ - f (l : X) := by linarith
      _ ≤ |f x₂ - f (l : X)| := le_abs_self _
      _ ≤ (k : ℝ) * dist x₂ (l : X) := hlip _ _
      _ ≤ (k : ℝ) * ε := by
        exact mul_le_mul_of_nonneg_left (mem_landmarkBall.mp hx₂).le k.coe_nonneg
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Strict center-point companion to Proposition 2.4 when `0 < k`. -/
theorem abs_sub_coloring_landmark_lt {ε : ℝ} (hε : 0 < ε) {k : NNReal} (hk : 0 < k) {f : X → ℝ}
    (hf : LipschitzWith k f) {N : Set X} {c : N → ℝ}
    (hc : IsRangeBoundedColoring hε f N c) (l : N) :
    |f (l : X) - c l| < (k : ℝ) * ε := by
  obtain ⟨⟨x₁, hx₁, hfx₁⟩, ⟨x₂, hx₂, hfx₂⟩⟩ := (isRangeBoundedColoring_iff_exists hε).mp hc l
  have hlip := lipschitzWith_iff_abs_sub_le.mp hf
  have hkpos : (0 : ℝ) < (k : ℝ) := hk
  have h1 : f (l : X) - c l < (k : ℝ) * ε := by
    calc
      f (l : X) - c l ≤ f (l : X) - f x₁ := by linarith
      _ ≤ |f (l : X) - f x₁| := le_abs_self _
      _ ≤ (k : ℝ) * dist (l : X) x₁ := hlip _ _
      _ = (k : ℝ) * dist x₁ (l : X) := by rw [dist_comm]
      _ < (k : ℝ) * ε := mul_lt_mul_of_pos_left (mem_landmarkBall.mp hx₁) hkpos
  have h2 : -(f (l : X) - c l) < (k : ℝ) * ε := by
    calc
      -(f (l : X) - c l) = c l - f (l : X) := by ring
      _ ≤ f x₂ - f (l : X) := by linarith
      _ ≤ |f x₂ - f (l : X)| := le_abs_self _
      _ ≤ (k : ℝ) * dist x₂ (l : X) := hlip _ _
      _ < (k : ℝ) * ε := mul_lt_mul_of_pos_left (mem_landmarkBall.mp hx₂) hkpos
  exact abs_lt.mpr ⟨by linarith, h1⟩

/-- Repaired Proposition 2.4, pointwise form (Section 2.3): for any `k`-Lipschitz `f`
and range-bounded coloring `c`, every point `x ∈ X_i = X ∩ B(l_i, ε)` satisfies
`|f(x) - c(l_i)| ≤ 2 k ε` (the sharp diameter bound, repairing the factor of `2` omitted in
Proposition 2.4). -/
theorem prop_2_4_repaired_pointwise {ε : ℝ} (hε : 0 < ε) {k : NNReal} {f : X → ℝ}
    (hf : LipschitzWith k f) {N : Set X} {c : N → ℝ}
    (hc : IsRangeBoundedColoring hε f N c) (l : N) {x : X} (hx : x ∈ landmarkBall ε (l : X)) :
    |f x - c l| ≤ 2 * (k : ℝ) * ε := by
  obtain ⟨⟨x₁, hx₁, hfx₁⟩, ⟨x₂, hx₂, hfx₂⟩⟩ := (isRangeBoundedColoring_iff_exists hε).mp hc l
  have hlip := lipschitzWith_iff_abs_sub_le.mp hf
  have h1 : f x - c l ≤ 2 * (k : ℝ) * ε := by
    calc
      f x - c l ≤ f x - f x₁ := by linarith
      _ ≤ |f x - f x₁| := le_abs_self _
      _ ≤ (k : ℝ) * dist x x₁ := hlip _ _
      _ ≤ (k : ℝ) * (2 * ε) :=
        mul_le_mul_of_nonneg_left (dist_lt_two_mul_of_mem_landmarkBall hx hx₁).le k.coe_nonneg
      _ = 2 * (k : ℝ) * ε := by ring
  have h2 : -(f x - c l) ≤ 2 * (k : ℝ) * ε := by
    calc
      -(f x - c l) = c l - f x := by ring
      _ ≤ f x₂ - f x := by linarith
      _ ≤ |f x₂ - f x| := le_abs_self _
      _ ≤ (k : ℝ) * dist x₂ x := hlip _ _
      _ ≤ (k : ℝ) * (2 * ε) :=
        mul_le_mul_of_nonneg_left (dist_lt_two_mul_of_mem_landmarkBall hx₂ hx).le k.coe_nonneg
      _ = 2 * (k : ℝ) * ε := by ring
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Strict form of repaired Proposition 2.4 when `0 < k`. -/
theorem prop_2_4_repaired_pointwise_lt {ε : ℝ} (hε : 0 < ε) {k : NNReal} (hk : 0 < k) {f : X → ℝ}
    (hf : LipschitzWith k f) {N : Set X} {c : N → ℝ}
    (hc : IsRangeBoundedColoring hε f N c) (l : N) {x : X} (hx : x ∈ landmarkBall ε (l : X)) :
    |f x - c l| < 2 * (k : ℝ) * ε := by
  obtain ⟨⟨x₁, hx₁, hfx₁⟩, ⟨x₂, hx₂, hfx₂⟩⟩ := (isRangeBoundedColoring_iff_exists hε).mp hc l
  have hlip := lipschitzWith_iff_abs_sub_le.mp hf
  have hkpos : (0 : ℝ) < (k : ℝ) := hk
  have h1 : f x - c l < 2 * (k : ℝ) * ε := by
    calc
      f x - c l ≤ f x - f x₁ := by linarith
      _ ≤ |f x - f x₁| := le_abs_self _
      _ ≤ (k : ℝ) * dist x x₁ := hlip _ _
      _ < (k : ℝ) * (2 * ε) :=
        mul_lt_mul_of_pos_left (dist_lt_two_mul_of_mem_landmarkBall hx hx₁) hkpos
      _ = 2 * (k : ℝ) * ε := by ring
  have h2 : -(f x - c l) < 2 * (k : ℝ) * ε := by
    calc
      -(f x - c l) = c l - f x := by ring
      _ ≤ f x₂ - f x := by linarith
      _ ≤ |f x₂ - f x| := le_abs_self _
      _ ≤ (k : ℝ) * dist x₂ x := hlip _ _
      _ < (k : ℝ) * (2 * ε) :=
        mul_lt_mul_of_pos_left (dist_lt_two_mul_of_mem_landmarkBall hx₂ hx) hkpos
      _ = 2 * (k : ℝ) * ε := by ring
  exact abs_lt.mpr ⟨by linarith, h1⟩

/-- Repaired Proposition 2.4, maximum form (Section 2.3): for any landmark `l` of a
Ball Mapper graph, `max_{x ∈ X_l} |f(x) - c(l)| ≤ 2 k ε`. -/
theorem prop_2_4_repaired {ε : ℝ} (hε : 0 < ε) {k : NNReal} {f : X → ℝ}
    (hf : LipschitzWith k f) {N : Set X} {c : N → ℝ}
    (hc : IsRangeBoundedColoring hε f N c) (l : N) :
    ((landmarkBall ε (l : X)).sup' (landmarkBall_nonempty hε l.1) fun x ↦ |f x - c l|) ≤
      2 * (k : ℝ) * ε := by
  rw [Finset.sup'_le_iff]
  intro x hx
  exact prop_2_4_repaired_pointwise hε hf hc l hx

omit [Fintype X] in
/-- Center-value companion to Proposition 2.5: if `(l₁, l₂)` is an edge of the Ball Mapper
graph, then `|f l₁ - f l₂| ≤ 2 k ε` (and strictly `< 2 k ε` when `0 < k`). -/
theorem abs_sub_landmark_adj_le {ε : ℝ} {k : NNReal} {f : X → ℝ}
    (hf : LipschitzWith k f) {N : Set X} {l₁ l₂ : N}
    (hadj : (ballMapperGraph ε N).Adj l₁ l₂) :
    |f (l₁ : X) - f (l₂ : X)| ≤ 2 * (k : ℝ) * ε := by
  have hlip := lipschitzWith_iff_abs_sub_le.mp hf
  have hdist : dist (l₁ : X) (l₂ : X) < 2 * ε := ballMapperGraph_adj_dist_lt hadj
  calc
    |f (l₁ : X) - f (l₂ : X)| ≤ (k : ℝ) * dist (l₁ : X) (l₂ : X) := hlip _ _
    _ ≤ (k : ℝ) * (2 * ε) := mul_le_mul_of_nonneg_left hdist.le k.coe_nonneg
    _ = 2 * (k : ℝ) * ε := by ring

/-- Repaired Proposition 2.5 (Section 2.3): if `(l₁, l₂)` is an edge of the Ball Mapper
graph, then `|c(l₁) - c(l₂)| ≤ 4 k ε` (following the paper's triangle-inequality proof through
a point `x ∈ X₁ ∩ X₂` with repaired Proposition 2.4). -/
theorem prop_2_5_repaired {ε : ℝ} (hε : 0 < ε) {k : NNReal} {f : X → ℝ}
    (hf : LipschitzWith k f) {N : Set X} {c : N → ℝ}
    (hc : IsRangeBoundedColoring hε f N c) {l₁ l₂ : N}
    (hadj : (ballMapperGraph ε N).Adj l₁ l₂) :
    |c l₁ - c l₂| ≤ 4 * (k : ℝ) * ε := by
  obtain ⟨_, x, hx₁, hx₂⟩ := ballMapperGraph_adj_iff.mp hadj
  have hmem₁ : x ∈ landmarkBall ε (l₁ : X) := mem_landmarkBall.mpr (Metric.mem_ball.mp hx₁)
  have hmem₂ : x ∈ landmarkBall ε (l₂ : X) := mem_landmarkBall.mpr (Metric.mem_ball.mp hx₂)
  have hb₁ := prop_2_4_repaired_pointwise hε hf hc l₁ hmem₁
  have hb₂ := prop_2_4_repaired_pointwise hε hf hc l₂ hmem₂
  calc
    |c l₁ - c l₂| = |(c l₁ - f x) + (f x - c l₂)| := by ring_nf
    _ ≤ |c l₁ - f x| + |f x - c l₂| := abs_add_le _ _
    _ = |f x - c l₁| + |f x - c l₂| := by rw [abs_sub_comm]
    _ ≤ 2 * (k : ℝ) * ε + 2 * (k : ℝ) * ε := add_le_add hb₁ hb₂
    _ = 4 * (k : ℝ) * ε := by ring

/-- Strict form of repaired Proposition 2.5 when `0 < k`. -/
theorem prop_2_5_repaired_lt {ε : ℝ} (hε : 0 < ε) {k : NNReal} (hk : 0 < k) {f : X → ℝ}
    (hf : LipschitzWith k f) {N : Set X} {c : N → ℝ}
    (hc : IsRangeBoundedColoring hε f N c) {l₁ l₂ : N}
    (hadj : (ballMapperGraph ε N).Adj l₁ l₂) :
    |c l₁ - c l₂| < 4 * (k : ℝ) * ε := by
  obtain ⟨_, x, hx₁, hx₂⟩ := ballMapperGraph_adj_iff.mp hadj
  have hmem₁ : x ∈ landmarkBall ε (l₁ : X) := mem_landmarkBall.mpr (Metric.mem_ball.mp hx₁)
  have hmem₂ : x ∈ landmarkBall ε (l₂ : X) := mem_landmarkBall.mpr (Metric.mem_ball.mp hx₂)
  have hb₁ := prop_2_4_repaired_pointwise_lt hε hk hf hc l₁ hmem₁
  have hb₂ := prop_2_4_repaired_pointwise_lt hε hk hf hc l₂ hmem₂
  calc
    |c l₁ - c l₂| = |(c l₁ - f x) + (f x - c l₂)| := by ring_nf
    _ ≤ |c l₁ - f x| + |f x - c l₂| := abs_add_le _ _
    _ = |f x - c l₁| + |f x - c l₂| := by rw [abs_sub_comm]
    _ < 2 * (k : ℝ) * ε + 2 * (k : ℝ) * ε := add_lt_add hb₁ hb₂
    _ = 4 * (k : ℝ) * ε := by ring

end Propositions24And25

section SharpnessAndCounterexamples

/-- Sharpness of the constant `2` in repaired Proposition 2.4: for every `k > 0`, `ε > 0`,
and `δ > 0`, there exist a finite metric space `X`, an `ε`-net `N`, a `k`-Lipschitz `f`,
a range-bounded coloring `c`, a landmark `l ∈ N`, and `x ∈ X_l` with
`(2 - δ) * k * ε < |f x - c l|`. -/
theorem prop_2_4_sharp {k : NNReal} (hk : 0 < k) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Fintype X) (N : Set X) (f : X → ℝ) (c : N → ℝ),
      IsEpsilonNet ε N ∧
      LipschitzWith k f ∧
      IsRangeBoundedColoring hε f N c ∧
      ∃ (l : N) (x : X), x ∈ landmarkBall ε (l : X) ∧ (2 - δ) * (k : ℝ) * ε < |f x - c l| := by
  let η : ℝ := min (ε / 2) (δ * ε / 4)
  have hη_pos : 0 < η := lt_min (by linarith) (by positivity)
  have hη_le1 : η ≤ ε / 2 := min_le_left _ _
  have hη_le2 : η ≤ δ * ε / 4 := min_le_right _ _
  let r : ℝ := ε - η
  have hr_pos : 0 < r := by linarith
  have hr_lt : r < ε := by linarith
  let S : Finset ℝ := {-r, 0, r}
  let pNeg : S := ⟨-r, by simp [S]⟩
  let pZero : S := ⟨0, by simp [S]⟩
  let pPos : S := ⟨r, by simp [S]⟩
  have hcases : ∀ x : S, x = pNeg ∨ x = pZero ∨ x = pPos := by
    rintro ⟨v, hv⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  let N : Set S := {pZero}
  have hnet : IsEpsilonNet ε N := by
    refine ⟨hε, ?_, by simp [N]⟩
    intro x
    refine ⟨pZero, Set.mem_singleton pZero, ?_⟩
    rcases hcases x with rfl | rfl | rfl
    · change |-r - 0| < ε; rw [sub_zero, abs_neg, abs_of_pos hr_pos]; exact hr_lt
    · simp [hε]
    · change |r - 0| < ε; rw [sub_zero, abs_of_pos hr_pos]; exact hr_lt
  let f : S → ℝ := fun x ↦ (k : ℝ) * x.1
  have hf : LipschitzWith k f := by
    rw [lipschitzWith_iff_abs_sub_le]
    intro x y
    change |(k : ℝ) * x.1 - (k : ℝ) * y.1| ≤ (k : ℝ) * |x.1 - y.1|
    rw [← mul_sub, abs_mul, abs_of_nonneg k.coe_nonneg]
  let c : N → ℝ := minColoring hε f N
  have hc : IsRangeBoundedColoring hε f N c := isRangeBoundedColoring_minColoring hε f N
  let l₀ : N := ⟨pZero, Set.mem_singleton pZero⟩
  have hNeg_mem : pNeg ∈ landmarkBall ε pZero := by
    rw [mem_landmarkBall]
    change |-r - 0| < ε
    rw [sub_zero, abs_neg, abs_of_pos hr_pos]
    exact hr_lt
  have hPos_mem : pPos ∈ landmarkBall ε pZero := by
    rw [mem_landmarkBall]
    change |r - 0| < ε
    rw [sub_zero, abs_of_pos hr_pos]
    exact hr_lt
  have hc_le : c l₀ ≤ -(k : ℝ) * r := by
    have hle : c l₀ ≤ f pNeg := by
      change minColoring hε f N l₀ ≤ f pNeg
      rw [minColoring_eq]
      exact Finset.inf'_le f hNeg_mem
    simpa [f, pNeg] using hle
  have hdiff : 2 * (k : ℝ) * r ≤ |f pPos - c l₀| := by
    have hfp : f pPos = (k : ℝ) * r := rfl
    calc
      2 * (k : ℝ) * r ≤ f pPos - c l₀ := by linarith
      _ ≤ |f pPos - c l₀| := le_abs_self _
  have hkpos : (0 : ℝ) < (k : ℝ) := hk
  have hstrict : (2 - δ) * (k : ℝ) * ε < 2 * (k : ℝ) * r := by
    have h1 : (2 - δ) * ε < 2 * r := by linarith
    have h2 : (k : ℝ) * ((2 - δ) * ε) < (k : ℝ) * (2 * r) := mul_lt_mul_of_pos_left h1 hkpos
    linarith
  exact ⟨S, inferInstance, inferInstance, N, f, c, hnet, hf, hc, l₀, pPos, hPos_mem,
    hstrict.trans_le hdiff⟩

/-- Sharpness of the constant `4` in repaired Proposition 2.5: for every `k > 0`, `ε > 0`,
and `δ > 0`, there exist a finite metric space `X`, an `ε`-net `N`, a `k`-Lipschitz `f`,
a range-bounded coloring `c`, and an edge `(l₁, l₂)` of the Ball Mapper graph with
`(4 - δ) * k * ε < |c l₁ - c l₂|`. -/
theorem prop_2_5_sharp {k : NNReal} (hk : 0 < k) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Fintype X) (N : Set X) (f : X → ℝ) (c : N → ℝ),
      IsEpsilonNet ε N ∧
      LipschitzWith k f ∧
      IsRangeBoundedColoring hε f N c ∧
      ∃ l₁ l₂ : N, (ballMapperGraph ε N).Adj l₁ l₂ ∧ (4 - δ) * (k : ℝ) * ε < |c l₁ - c l₂| := by
  classical
  let η : ℝ := min (ε / 4) (δ * ε / 8)
  have hη_pos : 0 < η := lt_min (by linarith) (by positivity)
  have hη_le1 : η ≤ ε / 4 := min_le_left _ _
  have hη_le2 : η ≤ δ * ε / 8 := min_le_right _ _
  let r : ℝ := ε - η
  have hr_pos : 0 < r := by linarith
  have hr_lt : r < ε := by linarith
  have h2r_ge : ε ≤ 2 * r := by linarith
  let S : Finset ℝ := {-r, 0, r, 2 * r, 3 * r}
  let pM : S := ⟨-r, by simp [S]⟩
  let p0 : S := ⟨0, by simp [S]⟩
  let p1 : S := ⟨r, by simp [S]⟩
  let p2 : S := ⟨2 * r, by simp [S]⟩
  let p3 : S := ⟨3 * r, by simp [S]⟩
  have hcases : ∀ x : S, x = pM ∨ x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 := by
    rintro ⟨v, hv⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  let N : Set S := {p0, p2}
  have hp0_mem : p0 ∈ N := Or.inl rfl
  have hp2_mem : p2 ∈ N := Or.inr rfl
  have hne02 : p0 ≠ p2 := by
    intro h
    have : (0 : ℝ) = 2 * r := congrArg Subtype.val h
    linarith
  have hnet : IsEpsilonNet ε N := by
    refine ⟨hε, ?_, ?_⟩
    · intro x
      rcases hcases x with rfl | rfl | rfl | rfl | rfl
      · refine ⟨p0, hp0_mem, ?_⟩
        change |-r - 0| < ε; rw [sub_zero, abs_neg, abs_of_pos hr_pos]; exact hr_lt
      · exact ⟨p0, hp0_mem, by simp [hε]⟩
      · refine ⟨p0, hp0_mem, ?_⟩
        change |r - 0| < ε; rw [sub_zero, abs_of_pos hr_pos]; exact hr_lt
      · exact ⟨p2, hp2_mem, by simp [hε]⟩
      · refine ⟨p2, hp2_mem, ?_⟩
        change |3 * r - 2 * r| < ε
        rw [show 3 * r - 2 * r = r by ring, abs_of_pos hr_pos]
        exact hr_lt
    · intro a ha b hb hab
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · change ε ≤ |0 - 2 * r|
        rw [zero_sub, abs_neg, abs_of_pos (by linarith)]
        exact h2r_ge
      · change ε ≤ |2 * r - 0|
        rw [sub_zero, abs_of_pos (by linarith)]
        exact h2r_ge
      · exact (hab rfl).elim
  let f : S → ℝ := fun x ↦ (k : ℝ) * x.1
  have hf : LipschitzWith k f := by
    rw [lipschitzWith_iff_abs_sub_le]
    intro x y
    change |(k : ℝ) * x.1 - (k : ℝ) * y.1| ≤ (k : ℝ) * |x.1 - y.1|
    rw [← mul_sub, abs_mul, abs_of_nonneg k.coe_nonneg]
  let l₀ : N := ⟨p0, hp0_mem⟩
  let l₂ : N := ⟨p2, hp2_mem⟩
  let c : N → ℝ := fun l ↦ if l = l₀ then minColoring hε f N l else maxColoring hε f N l
  have hc : IsRangeBoundedColoring hε f N c := by
    rw [isRangeBoundedColoring_iff]
    intro l
    by_cases hl : l = l₀
    · simp only [c, hl, ↓reduceIte]
      exact (isRangeBoundedColoring_iff hε).mp (isRangeBoundedColoring_minColoring hε f N) l₀
    · simp only [c, hl, ↓reduceIte]
      exact (isRangeBoundedColoring_iff hε).mp (isRangeBoundedColoring_maxColoring hε f N) l
  have hl_ne : l₀ ≠ l₂ := fun h ↦ hne02 (congrArg Subtype.val h)
  have hadj : (ballMapperGraph ε N).Adj l₀ l₂ := by
    rw [ballMapperGraph_adj_iff]
    refine ⟨hl_ne, p1, ?_, ?_⟩
    · rw [Metric.mem_ball]
      change |r - 0| < ε; rw [sub_zero, abs_of_pos hr_pos]; exact hr_lt
    · rw [Metric.mem_ball]
      change |r - 2 * r| < ε
      rw [show r - 2 * r = -r by ring, abs_neg, abs_of_pos hr_pos]
      exact hr_lt
  have hM_mem : pM ∈ landmarkBall ε p0 := by
    rw [mem_landmarkBall]
    change |-r - 0| < ε; rw [sub_zero, abs_neg, abs_of_pos hr_pos]; exact hr_lt
  have h3_mem : p3 ∈ landmarkBall ε p2 := by
    rw [mem_landmarkBall]
    change |3 * r - 2 * r| < ε
    rw [show 3 * r - 2 * r = r by ring, abs_of_pos hr_pos]
    exact hr_lt
  have hc0 : c l₀ ≤ -(k : ℝ) * r := by
    simp only [c, ↓reduceIte]
    have hle : minColoring hε f N l₀ ≤ f pM := by
      rw [minColoring_eq]
      exact Finset.inf'_le f hM_mem
    simpa [f, pM] using hle
  have hc2 : 3 * (k : ℝ) * r ≤ c l₂ := by
    simp only [c, hl_ne.symm, ↓reduceIte]
    have hle : f p3 ≤ maxColoring hε f N l₂ := by
      rw [maxColoring_eq]
      exact Finset.le_sup' f h3_mem
    have hfp3 : f p3 = 3 * (k : ℝ) * r := by change (k : ℝ) * (3 * r) = _; ring
    linarith
  have hdiff : 4 * (k : ℝ) * r ≤ |c l₀ - c l₂| := by
    calc
      4 * (k : ℝ) * r ≤ c l₂ - c l₀ := by linarith
      _ ≤ |c l₂ - c l₀| := le_abs_self _
      _ = |c l₀ - c l₂| := abs_sub_comm _ _
  have hkpos : (0 : ℝ) < (k : ℝ) := hk
  have hstrict : (4 - δ) * (k : ℝ) * ε < 4 * (k : ℝ) * r := by
    have h1 : (4 - δ) * ε < 4 * r := by linarith
    have h2 : (k : ℝ) * ((4 - δ) * ε) < (k : ℝ) * (4 * r) := mul_lt_mul_of_pos_left h1 hkpos
    linarith
  exact ⟨S, inferInstance, inferInstance, N, f, c, hnet, hf, hc, l₀, l₂, hadj,
    hstrict.trans_le hdiff⟩

private noncomputable def counterexampleFinset : Finset ℝ :=
  {-9 / 10, -4 / 5, 0, 9 / 10, 9 / 5, 13 / 5, 27 / 10}

/-- Unified 7-point non-degenerate Ball Mapper witness simultaneously satisfying all
hypotheses of Propositions 2.4 and 2.5 (with `ε = 1`, `k = 1`, `f = id`, 2 landmarks forming
an edge, and the paper's canonical `meanColoring`) while refuting both literal bounds
`≤ k * ε` (Proposition 2.4) and `≤ 2 * k * ε` (Proposition 2.5). -/
theorem ballMapper_coloring_joint_nonvacuity_and_refutation :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Fintype X) (N : Set X) (f : X → ℝ),
      Fintype.card X = 7 ∧
      IsEpsilonNet 1 N ∧
      LipschitzWith 1 f ∧
      IsRangeBoundedColoring zero_lt_one f N (meanColoring 1 f N) ∧
      ∃ (l₁ l₂ : N),
        (ballMapperGraph 1 N).Adj l₁ l₂ ∧
        (1 : ℝ) <
          ((landmarkBall 1 (l₁ : X)).sup' (landmarkBall_nonempty zero_lt_one l₁.1)
            fun x ↦ |f x - meanColoring 1 f N l₁|) ∧
        (2 : ℝ) < |meanColoring 1 f N l₁ - meanColoring 1 f N l₂| := by
  let S : Finset ℝ := counterexampleFinset
  let p0 : S := ⟨-9 / 10, by simp [S, counterexampleFinset]⟩
  let p1 : S := ⟨-4 / 5, by simp [S, counterexampleFinset]⟩
  let p2 : S := ⟨0, by simp [S, counterexampleFinset]⟩
  let p3 : S := ⟨9 / 10, by simp [S, counterexampleFinset]⟩
  let p4 : S := ⟨9 / 5, by simp [S, counterexampleFinset]⟩
  let p5 : S := ⟨13 / 5, by simp [S, counterexampleFinset]⟩
  let p6 : S := ⟨27 / 10, by simp [S, counterexampleFinset]⟩
  have hcases : ∀ x : S,
      x = p0 ∨ x = p1 ∨ x = p2 ∨ x = p3 ∨ x = p4 ∨ x = p5 ∨ x = p6 := by
    rintro ⟨v, hv⟩
    simp only [S, counterexampleFinset, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  have hcard : Fintype.card S = 7 := by
    rw [Fintype.card_coe]
    change counterexampleFinset.card = 7
    unfold counterexampleFinset
    rw [Finset.card_insert_of_notMem (by norm_num)]
    rw [Finset.card_insert_of_notMem (by norm_num)]
    rw [Finset.card_insert_of_notMem (by norm_num)]
    rw [Finset.card_insert_of_notMem (by norm_num)]
    rw [Finset.card_insert_of_notMem (by norm_num)]
    rw [Finset.card_insert_of_notMem (by norm_num)]
    simp
  let N : Set S := {p2, p4}
  have hp2_mem : p2 ∈ N := Or.inl rfl
  have hp4_mem : p4 ∈ N := Or.inr rfl
  have hnet : IsEpsilonNet 1 N := by
    refine ⟨zero_lt_one, ?_, ?_⟩
    · intro x
      rcases hcases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨p2, hp2_mem, by change |(-9 / 10 : ℝ) - 0| < 1; norm_num⟩
      · exact ⟨p2, hp2_mem, by change |(-4 / 5 : ℝ) - 0| < 1; norm_num⟩
      · exact ⟨p2, hp2_mem, by simp⟩
      · exact ⟨p2, hp2_mem, by change |(9 / 10 : ℝ) - 0| < 1; norm_num⟩
      · exact ⟨p4, hp4_mem, by simp⟩
      · exact ⟨p4, hp4_mem, by change |(13 / 5 : ℝ) - 9 / 5| < 1; norm_num⟩
      · exact ⟨p4, hp4_mem, by change |(27 / 10 : ℝ) - 9 / 5| < 1; norm_num⟩
    · intro a ha b hb hab
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · change (1 : ℝ) ≤ |(0 : ℝ) - 9 / 5|; norm_num
      · change (1 : ℝ) ≤ |(9 / 5 : ℝ) - 0|; norm_num
      · exact (hab rfl).elim
  let f : S → ℝ := Subtype.val
  have hf : LipschitzWith 1 f := by
    rw [lipschitzWith_iff_abs_sub_le]
    intro x y
    change |x.1 - y.1| ≤ (1 : ℝ) * |x.1 - y.1|
    simp
  have hc : IsRangeBoundedColoring zero_lt_one f N (meanColoring 1 f N) :=
    isRangeBoundedColoring_meanColoring zero_lt_one f N
  let l₁ : N := ⟨p2, hp2_mem⟩
  let l₂ : N := ⟨p4, hp4_mem⟩
  have hl_ne : l₁ ≠ l₂ := by
    intro h
    have : (0 : ℝ) = 9 / 5 := congrArg (fun u : N ↦ u.1.1) h
    norm_num at this
  have hadj : (ballMapperGraph 1 N).Adj l₁ l₂ := by
    rw [ballMapperGraph_adj_iff]
    refine ⟨hl_ne, p3, ?_, ?_⟩
    · rw [Metric.mem_ball]; change |(9 / 10 : ℝ) - 0| < 1; norm_num
    · rw [Metric.mem_ball]; change |(9 / 10 : ℝ) - 9 / 5| < 1; norm_num
  have hball₁ : landmarkBall 1 p2 = {p0, p1, p2, p3} := by
    ext x
    simp only [mem_landmarkBall, Finset.mem_insert, Finset.mem_singleton]
    rcases hcases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · constructor
      · intro _; exact Or.inl rfl
      · intro _; change |(-9 / 10 : ℝ) - 0| < 1; norm_num
    · constructor
      · intro _; exact Or.inr (Or.inl rfl)
      · intro _; change |(-4 / 5 : ℝ) - 0| < 1; norm_num
    · constructor
      · intro _; exact Or.inr (Or.inr (Or.inl rfl))
      · intro _; simp
    · constructor
      · intro _; exact Or.inr (Or.inr (Or.inr rfl))
      · intro _; change |(9 / 10 : ℝ) - 0| < 1; norm_num
    · constructor
      · intro h; change |(9 / 5 : ℝ) - 0| < 1 at h; norm_num at h
      · rintro (h | h | h | h) <;>
          (have hv := congrArg Subtype.val h; norm_num [p0, p1, p2, p3, p4] at hv)
    · constructor
      · intro h; change |(13 / 5 : ℝ) - 0| < 1 at h; norm_num at h
      · rintro (h | h | h | h) <;>
          (have hv := congrArg Subtype.val h; norm_num [p0, p1, p2, p3, p5] at hv)
    · constructor
      · intro h; change |(27 / 10 : ℝ) - 0| < 1 at h; norm_num at h
      · rintro (h | h | h | h) <;>
          (have hv := congrArg Subtype.val h; norm_num [p0, p1, p2, p3, p6] at hv)
  have hball₂ : landmarkBall 1 p4 = {p3, p4, p5, p6} := by
    ext x
    simp only [mem_landmarkBall, Finset.mem_insert, Finset.mem_singleton]
    rcases hcases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · constructor
      · intro h; change |(-9 / 10 : ℝ) - 9 / 5| < 1 at h; norm_num at h
      · rintro (h | h | h | h) <;>
          (have hv := congrArg Subtype.val h; norm_num [p0, p3, p4, p5, p6] at hv)
    · constructor
      · intro h; change |(-4 / 5 : ℝ) - 9 / 5| < 1 at h; norm_num at h
      · rintro (h | h | h | h) <;>
          (have hv := congrArg Subtype.val h; norm_num [p1, p3, p4, p5, p6] at hv)
    · constructor
      · intro h; change |(0 : ℝ) - 9 / 5| < 1 at h; norm_num at h
      · rintro (h | h | h | h) <;>
          (have hv := congrArg Subtype.val h; norm_num [p2, p3, p4, p5, p6] at hv)
    · constructor
      · intro _; exact Or.inl rfl
      · intro _; change |(9 / 10 : ℝ) - 9 / 5| < 1; norm_num
    · constructor
      · intro _; exact Or.inr (Or.inl rfl)
      · intro _; simp
    · constructor
      · intro _; exact Or.inr (Or.inr (Or.inl rfl))
      · intro _; change |(13 / 5 : ℝ) - 9 / 5| < 1; norm_num
    · constructor
      · intro _; exact Or.inr (Or.inr (Or.inr rfl))
      · intro _; change |(27 / 10 : ℝ) - 9 / 5| < 1; norm_num
  have hmean₁ : meanColoring 1 f N l₁ = -1 / 5 := by
    rw [meanColoring_eq]
    change (∑ x ∈ landmarkBall 1 p2, f x) / ((landmarkBall 1 p2).card : ℝ) = -1 / 5
    rw [hball₁]
    have hnot0 : p0 ∉ ({p1, p2, p3} : Finset S) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h) <;> (have hv := congrArg Subtype.val h; norm_num [p0, p1, p2, p3] at hv)
    have hnot1 : p1 ∉ ({p2, p3} : Finset S) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> (have hv := congrArg Subtype.val h; norm_num [p1, p2, p3] at hv)
    have hnot2 : p2 ∉ ({p3} : Finset S) := by
      simp only [Finset.mem_singleton]
      intro h; have hv := congrArg Subtype.val h; norm_num [p2, p3] at hv
    rw [Finset.sum_insert hnot0, Finset.sum_insert hnot1, Finset.sum_insert hnot2,
      Finset.sum_singleton, Finset.card_insert_of_notMem hnot0,
      Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
      Finset.card_singleton]
    norm_num [f, p0, p1, p2, p3]
  have hmean₂ : meanColoring 1 f N l₂ = 2 := by
    rw [meanColoring_eq]
    change (∑ x ∈ landmarkBall 1 p4, f x) / ((landmarkBall 1 p4).card : ℝ) = 2
    rw [hball₂]
    have hnot3 : p3 ∉ ({p4, p5, p6} : Finset S) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h | h) <;> (have hv := congrArg Subtype.val h; norm_num [p3, p4, p5, p6] at hv)
    have hnot4 : p4 ∉ ({p5, p6} : Finset S) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> (have hv := congrArg Subtype.val h; norm_num [p4, p5, p6] at hv)
    have hnot5 : p5 ∉ ({p6} : Finset S) := by
      simp only [Finset.mem_singleton]
      intro h; have hv := congrArg Subtype.val h; norm_num [p5, p6] at hv
    rw [Finset.sum_insert hnot3, Finset.sum_insert hnot4, Finset.sum_insert hnot5,
      Finset.sum_singleton, Finset.card_insert_of_notMem hnot3,
      Finset.card_insert_of_notMem hnot4, Finset.card_insert_of_notMem hnot5,
      Finset.card_singleton]
    norm_num [f, p3, p4, p5, p6]
  have hsup_gt : (1 : ℝ) <
      ((landmarkBall 1 (l₁ : S)).sup' (landmarkBall_nonempty zero_lt_one l₁.1)
        fun x ↦ |f x - meanColoring 1 f N l₁|) := by
    have hp3_mem : p3 ∈ landmarkBall 1 (l₁ : S) := by
      change p3 ∈ landmarkBall 1 p2
      rw [hball₁]; simp
    have hle : |f p3 - meanColoring 1 f N l₁| ≤
        (landmarkBall 1 (l₁ : S)).sup' (landmarkBall_nonempty zero_lt_one l₁.1)
          fun x ↦ |f x - meanColoring 1 f N l₁| :=
      Finset.le_sup' (fun x ↦ |f x - meanColoring 1 f N l₁|) hp3_mem
    have hval : |f p3 - meanColoring 1 f N l₁| = 11 / 10 := by
      rw [hmean₁]; norm_num [f, p3]
    linarith
  have hadj_gt : (2 : ℝ) < |meanColoring 1 f N l₁ - meanColoring 1 f N l₂| := by
    rw [hmean₁, hmean₂]
    norm_num
  exact ⟨S, inferInstance, inferInstance, N, f, hcard, hnet, hf, hc, l₁, l₂, hadj,
    hsup_gt, hadj_gt⟩

/-- Direct refutation of the literal bound `≤ k * ε` stated in Proposition 2.4 (Section 2.3),
holding even for the paper's canonical mean coloring on a 7-point space with a 2-landmark
`1`-net. -/
theorem prop_2_4_counterexample :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Fintype X) (N : Set X) (f : X → ℝ) (c : N → ℝ),
      IsEpsilonNet 1 N ∧
      LipschitzWith 1 f ∧
      IsRangeBoundedColoring zero_lt_one f N c ∧
      ∃ l : N,
        (1 : ℝ) * 1 <
          ((landmarkBall 1 (l : X)).sup' (landmarkBall_nonempty zero_lt_one l.1)
            fun x ↦ |f x - c l|) := by
  obtain ⟨X, hM, hF, N, f, _, hnet, hf, hc, l₁, _, _, hgt, _⟩ :=
    ballMapper_coloring_joint_nonvacuity_and_refutation
  exact ⟨X, hM, hF, N, f, meanColoring 1 f N, hnet, hf, hc, l₁, by simpa using hgt⟩

/-- Direct refutation of the literal bound `≤ 2 * k * ε` stated in Proposition 2.5
(Section 2.3), holding even for the paper's canonical mean coloring across an edge of a
2-landmark Ball Mapper graph on a 7-point space. -/
theorem prop_2_5_counterexample :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Fintype X) (N : Set X) (f : X → ℝ) (c : N → ℝ),
      IsEpsilonNet 1 N ∧
      LipschitzWith 1 f ∧
      IsRangeBoundedColoring zero_lt_one f N c ∧
      ∃ l₁ l₂ : N,
        (ballMapperGraph 1 N).Adj l₁ l₂ ∧ 2 * (1 : ℝ) * 1 < |c l₁ - c l₂| := by
  obtain ⟨X, hM, hF, N, f, _, hnet, hf, hc, l₁, l₂, hadj, _, hgt⟩ :=
    ballMapper_coloring_joint_nonvacuity_and_refutation
  exact ⟨X, hM, hF, N, f, meanColoring 1 f N, hnet, hf, hc, l₁, l₂, hadj, by simpa using hgt⟩

end SharpnessAndCounterexamples

end Papers.arxiv_2601_01405

end
