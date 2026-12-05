module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Agarwal, "A Power-Diagram Upper Bound
   for Twenty-Six Variable-Radius Disks in a Square", arXiv:2610.13962 (v1),
   https://arxiv.org/abs/2610.13962. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13962.PolygonInequality

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Marked-Angle Cost, Concavity of the Regular Reciprocal Cost, and Side-Budget Balancing

This module formalizes the analytic and discrete-convexity estimates relating exterior angles of
planar convex polygons, marked right-or-obtuse exterior angles, and reciprocal tangent cost
functions:

* **Marked-angle tangent and reciprocal costs**: `markedTanCost` ($c_k(m)$),
  `markedRecipCost` ($q_k(m) = c_k(m)^{-1}$),
  `regularRecipCostReal` ($g(x) = (x \tan(\pi / x))^{-1}$),
  `regularRecipCost` ($g_m = g(m)$), and feasible side-mark predicates
  `IsFeasibleSideMarkPair` and `IsFeasibleSideMarkPair29`.
* **Marked-angle cost inequality and Cauchy--Schwarz bridge**: for exterior angles
  $\beta_1, \dots, \beta_m \in (0, \pi)$ summing to $2\pi$ with a set $S$ of marked indices
  satisfying $\beta_j \ge \pi / 2$, at most four angles can be marked, four marks force $m = 4$ and
  all $\beta_j = \pi / 2$, and Jensen's inequality with mean-value slope bounds on $\tan$ gives
  $c_{|S|}(m) \le \sum_j \tan(\beta_j / 2)$, yielding the local disk-in-polygon bound
  $r^2 \le \mathrm{volume.real}(\mathrm{hull}(P)) \cdot q_{|S|}(m)$ and the finite Cauchy--Schwarz
  aggregation inequality.
* **Strict monotonicity and concavity of $g(x)$, supporting secant planes, and side balancing**:
  $g(x)$ is strictly increasing and strictly concave on $[3, \infty)$, implying $B = g_6 - g_5 > 0$,
  $g_m \le A + B m$ with strict inequality for $m \notin \{5, 6\}$, discrete secant concavity of
  $q_k(m)$ for $k \le 3$ and $m \ge 6$, side-budget maximization of $\sum_j g_{m_j}$ by balanced
  side tuples differing by at most one, and the 22-cell ordinary balanced bound $O(R)$ for
  $12 \le R \le 24$.

## Main declarations

* `markedTanCost`, `markedRecipCost`,
  `regularRecipCostReal`, `regularRecipCost`,
  `IsFeasibleSideMarkPair`, `IsFeasibleSideMarkPair29`.
* `markedRecipCost_zero`, `markedRecipCost_four_four`,
  `regularRecipCost_three`, `regularRecipCost_four`,
  `regularRecipCost_six`, `markedRecipCost_one_five`,
  `markedRecipCost_two_five`.
* `card_markedAngles_le_four`,
  `eq_four_of_card_markedAngles_eq_four`,
  `isFeasibleSideMarkPair_of_markedAngles`,
  `markedTanCost_pos`, `markedRecipCost_pos`,
  `markedTanCost_le_sum_tan_half`,
  `inv_sum_tan_half_le_markedRecipCost`.
* `sq_le_volume_real_hull_mul_markedRecipCost`,
  `sq_sum_le_sum_mul_sum_of_sq_le_mul`.
* `oldPlaneA`, `oldPlaneB`, `oldPlaneC`,
  `strictMonoOn_regularRecipCostReal`,
  `strictConcaveOn_regularRecipCostReal`,
  `oldPlaneB_pos`, `regularRecipCost_le_oldPlane`,
  `regularRecipCost_lt_oldPlane`,
  `markedRecipCost_secant_le`.
* `balancedSideTuple`, `sum_regularRecipCost_le_balanced`,
  `exists_balanced_regularRecipCost_eq`,
  `ordinaryBalancedBound`,
  `sum_regularRecipCost_twentyTwo_le_ordinaryBalancedBound`.

## Source correspondence

* `sections/proof.tex` (`\label{sec:upper-proof}`):
  - `\label{eq:ck-definition}` ($c_k(m)$, $q_k(m)$, rectangle case $k = 4 \Rightarrow m = 4$):
    `markedTanCost`, `markedRecipCost`,
    `IsFeasibleSideMarkPair`, `IsFeasibleSideMarkPair29`,
    `card_markedAngles_le_four`,
    `eq_four_of_card_markedAngles_eq_four`,
    `markedRecipCost_four_four`.
  - `\label{lem:marked-cost}` (marked-angle tangent sum lower bound):
    `markedTanCost_le_sum_tan_half`,
    `inv_sum_tan_half_le_markedRecipCost`.
  - `\label{eq:master-cauchy}` (local reciprocal cost bound and Cauchy--Schwarz aggregation):
    `sq_le_volume_real_hull_mul_markedRecipCost`,
    `sq_sum_le_sum_mul_sum_of_sq_le_mul`.
  - `\label{eq:gAB}` ($g_m$, $A$, $B$, $C$):
    `regularRecipCostReal`, `regularRecipCost`,
    `oldPlaneA`, `oldPlaneB`, `oldPlaneC`.
  - `\label{lem:g-concavity}`, `\label{eq:g-affine}` (strict monotonicity and concavity of $g$,
    supporting line through $(5, g_5)$ and $(6, g_6)$, discrete concavity of $q_k$, and side-budget
    balancing):
    `strictMonoOn_regularRecipCostReal`,
    `strictConcaveOn_regularRecipCostReal`,
    `oldPlaneB_pos`, `regularRecipCost_le_oldPlane`,
    `regularRecipCost_lt_oldPlane`,
    `markedRecipCost_secant_le`,
    `sum_regularRecipCost_le_balanced`,
    `exists_balanced_regularRecipCost_eq`.
  - `\label{eq:ordinary-balanced}` (balanced 22-cell bound $O(R)$):
    `ordinaryBalancedBound`,
    `sum_regularRecipCost_twentyTwo_le_ordinaryBalancedBound`.

-/

public section

namespace Papers.arxiv_2610_13962

open EuclideanGeometry MeasureTheory Metric Real Set

/-! ### Section 1: Marked-Angle Tangent and Reciprocal Cost Definitions -/

section CostDefinitions

/-- Marked-angle tangent cost $c_k(m)$: equal to $m \tan(\pi / m)$ for $m \le 4$, and
$k + (m - k) \tan((4 - k)\pi / (4(m - k)))$ for $m \ge 5$. -/
noncomputable def markedTanCost (k m : ℕ) : ℝ :=
  if m ≤ 4 then (m : ℝ) * Real.tan (Real.pi / (m : ℝ))
  else (k : ℝ) + ((m : ℝ) - (k : ℝ)) *
    Real.tan ((4 - (k : ℝ)) * Real.pi / (4 * ((m : ℝ) - (k : ℝ))))

/-- Definitional unfolding of `markedTanCost`. -/
lemma markedTanCost_def (k m : ℕ) :
    markedTanCost k m =
      if m ≤ 4 then (m : ℝ) * Real.tan (Real.pi / (m : ℝ))
      else (k : ℝ) + ((m : ℝ) - (k : ℝ)) *
        Real.tan ((4 - (k : ℝ)) * Real.pi / (4 * ((m : ℝ) - (k : ℝ)))) := by rfl

/-- For $m \le 4$, `markedTanCost k m` evaluates to $m \tan(\pi / m)$. -/
theorem markedTanCost_of_le_four (k : ℕ) {m : ℕ} (hm : m ≤ 4) :
    markedTanCost k m = (m : ℝ) * Real.tan (Real.pi / (m : ℝ)) := by
  simp [markedTanCost_def, hm]

/-- For $5 \le m$, `markedTanCost k m` evaluates to
$k + (m - k) \tan((4 - k)\pi / (4(m - k)))$. -/
theorem markedTanCost_of_five_le (k : ℕ) {m : ℕ} (hm : 5 ≤ m) :
    markedTanCost k m =
      (k : ℝ) + ((m : ℝ) - (k : ℝ)) *
        Real.tan ((4 - (k : ℝ)) * Real.pi / (4 * ((m : ℝ) - (k : ℝ)))) := by
  have hnot : ¬ m ≤ 4 := by omega
  simp [markedTanCost_def, hnot]

@[simp, grind =]
theorem markedTanCost_zero (m : ℕ) :
    markedTanCost 0 m = (m : ℝ) * Real.tan (Real.pi / (m : ℝ)) := by
  rw [markedTanCost_def]
  split_ifs with hm
  · rfl
  · simp only [Nat.cast_zero, sub_zero, zero_add]; congr 2; ring

@[simp, grind =]
theorem markedTanCost_four_four : markedTanCost 4 4 = 4 := by
  rw [markedTanCost_of_le_four 4 le_rfl, Nat.cast_ofNat, Real.tan_pi_div_four, mul_one]

/-- Marked-angle reciprocal cost $q_k(m) = c_k(m)^{-1}$. -/
noncomputable def markedRecipCost (k m : ℕ) : ℝ := (markedTanCost k m)⁻¹

/-- Definitional unfolding of `markedRecipCost`. -/
lemma markedRecipCost_def (k m : ℕ) : markedRecipCost k m = (markedTanCost k m)⁻¹ := by rfl

/-- Real-variable regular-polygon reciprocal cost $g(x) = (x \tan(\pi / x))^{-1}$. -/
noncomputable def regularRecipCostReal (x : ℝ) : ℝ := (x * Real.tan (Real.pi / x))⁻¹

/-- Definitional unfolding of `regularRecipCostReal`. -/
lemma regularRecipCostReal_def (x : ℝ) :
    regularRecipCostReal x = (x * Real.tan (Real.pi / x))⁻¹ := by rfl

/-- Integer-side regular-polygon reciprocal cost $g_m = (m \tan(\pi / m))^{-1}$. -/
noncomputable def regularRecipCost (m : ℕ) : ℝ := regularRecipCostReal (m : ℝ)

/-- Definitional unfolding of `regularRecipCost`. -/
lemma regularRecipCost_def (m : ℕ) : regularRecipCost m = regularRecipCostReal (m : ℝ) := by rfl

@[simp, grind =]
theorem markedRecipCost_zero (m : ℕ) : markedRecipCost 0 m = regularRecipCost m := by
  rw [markedRecipCost_def, markedTanCost_zero, regularRecipCost_def, regularRecipCostReal_def]

@[simp, grind =]
theorem markedRecipCost_four_four : markedRecipCost 4 4 = 1 / 4 := by
  rw [markedRecipCost_def, markedTanCost_four_four, one_div]

/-- Exact value $g_3 = 1 / (3\sqrt{3})$ for equilateral triangles. -/
theorem regularRecipCost_three : regularRecipCost 3 = 1 / (3 * Real.sqrt 3) := by
  rw [regularRecipCost_def, regularRecipCostReal_def, Nat.cast_ofNat, Real.tan_pi_div_three,
    one_div]

/-- Exact value $g_4 = 1 / 4$ for squares. -/
theorem regularRecipCost_four : regularRecipCost 4 = 1 / 4 := by
  rw [regularRecipCost_def, regularRecipCostReal_def, Nat.cast_ofNat, Real.tan_pi_div_four,
    mul_one, one_div]

/-- Exact value $g_6 = 1 / (2\sqrt{3})$ for regular hexagons. -/
theorem regularRecipCost_six : regularRecipCost 6 = 1 / (2 * Real.sqrt 3) := by
  rw [regularRecipCost_def, regularRecipCostReal_def, Nat.cast_ofNat, Real.tan_pi_div_six]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hne]; linear_combination 2 * hsq

/-- Exact value $q_1(5) = 1 / (1 + 4\tan(3\pi / 16))$ for a pentagon with one marked angle. -/
theorem markedRecipCost_one_five :
    markedRecipCost 1 5 = 1 / (1 + 4 * Real.tan (3 * Real.pi / 16)) := by
  rw [markedRecipCost_def, markedTanCost_of_five_le 1 le_rfl, one_div]; congr 1; norm_num

/-- Exact value $q_2(5) = 2 - \sqrt{3}$ for a pentagon with two marked angles. -/
theorem markedRecipCost_two_five : markedRecipCost 2 5 = 2 - Real.sqrt 3 := by
  rw [markedRecipCost_def, markedTanCost_of_five_le 2 le_rfl]
  have harg : (4 - ((2 : ℕ) : ℝ)) * Real.pi / (4 * (((5 : ℕ) : ℝ) - ((2 : ℕ) : ℝ))) =
      Real.pi / 6 := by norm_num; ring
  rw [harg, Real.tan_pi_div_six]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hpos : (2 : ℝ) * Real.sqrt 3 + 3 ≠ 0 := by positivity
  norm_num; field_simp [hne, hpos]; linear_combination 2 * hsq

/-- Feasibility predicate for a polygon side count $m$ and marked-angle count $k$:
$3 \le m$, $k \le \min(4, m)$, and $k = 4 \Rightarrow m = 4$. -/
def IsFeasibleSideMarkPair (m k : ℕ) : Prop := 3 ≤ m ∧ k ≤ min 4 m ∧ (k = 4 → m = 4)

/-- Definitional unfolding of `IsFeasibleSideMarkPair`. -/
lemma isFeasibleSideMarkPair_def (m k : ℕ) :
    IsFeasibleSideMarkPair m k = (3 ≤ m ∧ k ≤ min 4 m ∧ (k = 4 → m = 4)) := by rfl

@[simp, grind =]
lemma isFeasibleSideMarkPair_iff {m k : ℕ} :
    IsFeasibleSideMarkPair m k ↔ 3 ≤ m ∧ k ≤ min 4 m ∧ (k = 4 → m = 4) := by rfl

/-- Bounded feasibility predicate $\mathcal{F}_{29}$ restricting `IsFeasibleSideMarkPair` to
$3 \le m \le 29$. -/
def IsFeasibleSideMarkPair29 (m k : ℕ) : Prop :=
  3 ≤ m ∧ m ≤ 29 ∧ k ≤ min 4 m ∧ (k = 4 → m = 4)

/-- Definitional unfolding of `IsFeasibleSideMarkPair29`. -/
lemma isFeasibleSideMarkPair29_def (m k : ℕ) :
    IsFeasibleSideMarkPair29 m k = (3 ≤ m ∧ m ≤ 29 ∧ k ≤ min 4 m ∧ (k = 4 → m = 4)) := by rfl

@[simp, grind =]
lemma isFeasibleSideMarkPair29_iff {m k : ℕ} :
    IsFeasibleSideMarkPair29 m k ↔ 3 ≤ m ∧ m ≤ 29 ∧ k ≤ min 4 m ∧ (k = 4 → m = 4) := by rfl

/-- Every pair in $\mathcal{F}_{29}$ is a feasible side-mark pair. -/
theorem IsFeasibleSideMarkPair29.isFeasibleSideMarkPair {m k : ℕ}
    (h : IsFeasibleSideMarkPair29 m k) : IsFeasibleSideMarkPair m k :=
  ⟨h.1, h.2.2.1, h.2.2.2⟩

end CostDefinitions

/-! ### Section 2: Marked-Angle Cost Inequality and Cauchy--Schwarz Bridge -/

section MarkedAngleInequality

private lemma cos_pos_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico 0 (Real.pi / 2)) :
    0 < Real.cos x :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩

private lemma continuousOn_tan_Ico : ContinuousOn Real.tan (Set.Ico 0 (Real.pi / 2)) :=
  Real.continuousOn_tan.mono fun _ hx ↦ (cos_pos_of_mem_Ico hx).ne'

private lemma strictConvexOn_tan_Ico :
    StrictConvexOn ℝ (Set.Ico 0 (Real.pi / 2)) Real.tan := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ico 0 (Real.pi / 2))
    continuousOn_tan_Ico ?_
  rw [interior_Ico]
  intro x hx y hy hxy
  have hcx : 0 < Real.cos x := cos_pos_of_mem_Ico ⟨hx.1.le, hx.2⟩
  have hcy : 0 < Real.cos y := cos_pos_of_mem_Ico ⟨hy.1.le, hy.2⟩
  rw [(Real.hasDerivAt_tan hcx.ne').deriv, (Real.hasDerivAt_tan hcy.ne').deriv]
  have hcos_lt : Real.cos y < Real.cos x :=
    Real.strictAntiOn_cos ⟨hx.1.le, by linarith [hx.2, Real.pi_pos]⟩
      ⟨hy.1.le, by linarith [hy.2, Real.pi_pos]⟩ hxy
  have hsq_lt : Real.cos y ^ 2 < Real.cos x ^ 2 :=
    pow_lt_pow_left₀ hcos_lt hcy.le (by norm_num)
  exact one_div_lt_one_div_of_lt (pow_pos hcy 2) hsq_lt

private lemma convexOn_tan_Ico : ConvexOn ℝ (Set.Ico 0 (Real.pi / 2)) Real.tan :=
  strictConvexOn_tan_Ico.convexOn

private lemma cos_pi_div_four_sq : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
  rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma one_add_two_mul_le_tan_pi_div_four_add {u : ℝ} (hu₀ : 0 ≤ u)
    (hu₁ : Real.pi / 4 + u < Real.pi / 2) :
    1 + 2 * u ≤ Real.tan (Real.pi / 4 + u) := by
  let f : ℝ → ℝ := Real.tan - fun t ↦ 2 * t
  have hf_cont : ContinuousOn f (Set.Ico (Real.pi / 4) (Real.pi / 2)) := by
    refine (continuousOn_tan_Ico.mono ?_).sub (continuousOn_const.mul continuousOn_id)
    exact Ico_subset_Ico_left (by positivity)
  have hf_mono : StrictMonoOn f (Set.Ico (Real.pi / 4) (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico _ _) hf_cont ?_
    rw [interior_Ico]
    intro t ht
    have hct : 0 < Real.cos t :=
      cos_pos_of_mem_Ico ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have hd := ((Real.hasDerivAt_tan hct.ne').sub (hasDerivAt_const_mul (2 : ℝ))).deriv
    change deriv f t = 1 / Real.cos t ^ 2 - 2 at hd
    rw [hd]
    have hcos_lt : Real.cos t < Real.cos (Real.pi / 4) :=
      Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩ ht.1
    have hsq_lt : Real.cos t ^ 2 < 1 / 2 := by
      linarith [pow_lt_pow_left₀ hcos_lt hct.le (by norm_num : 2 ≠ 0), cos_pi_div_four_sq]
    have h2 : (2 : ℝ) < 1 / Real.cos t ^ 2 := by
      rw [lt_one_div (by norm_num) (pow_pos hct 2)]
      exact hsq_lt
    linarith
  have hle : f (Real.pi / 4) ≤ f (Real.pi / 4 + u) :=
    hf_mono.monotoneOn ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨by linarith, hu₁⟩ (by linarith)
  change Real.tan (Real.pi / 4) - 2 * (Real.pi / 4) ≤
    Real.tan (Real.pi / 4 + u) - 2 * (Real.pi / 4 + u) at hle
  rw [Real.tan_pi_div_four] at hle
  linarith

private lemma tan_sub_two_mul_le_tan_of_le_pi_div_four {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (ha : a ≤ Real.pi / 4) :
    Real.tan a - 2 * (a - b) ≤ Real.tan b := by
  let f : ℝ → ℝ := (fun t ↦ 2 * t) - Real.tan
  have hf_cont : ContinuousOn f (Set.Icc 0 (Real.pi / 4)) := by
    refine (continuousOn_const.mul continuousOn_id).sub (continuousOn_tan_Ico.mono ?_)
    intro t ht
    exact ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
  have hf_mono : StrictMonoOn f (Set.Icc 0 (Real.pi / 4)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hf_cont ?_
    rw [interior_Icc]
    intro t ht
    have hct : 0 < Real.cos t :=
      cos_pos_of_mem_Ico ⟨ht.1.le, by linarith [ht.2, Real.pi_pos]⟩
    have hd := ((hasDerivAt_const_mul (2 : ℝ)).sub (Real.hasDerivAt_tan hct.ne')).deriv
    change deriv f t = 2 - 1 / Real.cos t ^ 2 at hd
    rw [hd]
    have hc4 : 0 < Real.cos (Real.pi / 4) :=
      cos_pos_of_mem_Ico ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hcos_gt : Real.cos (Real.pi / 4) < Real.cos t :=
      Real.strictAntiOn_cos ⟨ht.1.le, by linarith [ht.2, Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ ht.2
    have hsq_gt : 1 / 2 < Real.cos t ^ 2 := by
      linarith [pow_lt_pow_left₀ hcos_gt hc4.le (by norm_num : 2 ≠ 0), cos_pi_div_four_sq]
    have h2 : 1 / Real.cos t ^ 2 < 2 := by
      rw [one_div_lt (pow_pos hct 2) (by norm_num)]
      exact hsq_gt
    linarith
  have hle : f b ≤ f a :=
    hf_mono.monotoneOn ⟨hb, hba.trans ha⟩ ⟨hb.trans hba, ha⟩ hba
  change 2 * b - Real.tan b ≤ 2 * a - Real.tan a at hle
  linarith

private lemma card_mul_tan_mean_le_sum_tan {ι : Type*} (T : Finset ι) (hT : T.Nonempty)
    (y : ι → ℝ) (hy : ∀ j ∈ T, y j ∈ Set.Ico 0 (Real.pi / 2)) :
    (T.card : ℝ) * Real.tan ((∑ j ∈ T, y j) / (T.card : ℝ)) ≤ ∑ j ∈ T, Real.tan (y j) := by
  have hcard_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hw_nn : ∀ j ∈ T, (0 : ℝ) ≤ (T.card : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hcard_pos.le
  have hw_sum : ∑ _j ∈ T, (T.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hjensen := convexOn_tan_Ico.map_sum_le hw_nn hw_sum hy
  simp only [smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul] at hjensen ⊢
  have hmul := mul_le_mul_of_nonneg_left hjensen hcard_pos.le
  rwa [mul_inv_cancel_left₀ hcard_pos.ne'] at hmul

/-- If positive angles $\beta_j$ on `Fin m` sum to $2\pi$, at most four marked indices can satisfy
$\beta_j \ge \pi / 2$. -/
theorem card_markedAngles_le_four {m : ℕ} {β : Fin m → ℝ}
    (hβ_pos : ∀ j, 0 < β j) (hβ_sum : ∑ j, β j = 2 * Real.pi)
    (S : Finset (Fin m)) (hmark : ∀ j ∈ S, Real.pi / 2 ≤ β j) :
    S.card ≤ 4 := by
  have hS_le : (S.card : ℝ) * (Real.pi / 2) ≤ ∑ j ∈ S, β j := by
    calc
      (S.card : ℝ) * (Real.pi / 2) = ∑ _j ∈ S, (Real.pi / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S, β j := Finset.sum_le_sum hmark
  have hle_tot : ∑ j ∈ S, β j ≤ 2 * Real.pi := by
    rw [← hβ_sum]
    exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ (hβ_pos j).le
  have hreal : (S.card : ℝ) ≤ 4 := by
    nlinarith [Real.pi_pos]
  exact_mod_cast hreal

/-- If positive angles $\beta_j$ on `Fin m` sum to $2\pi$ and four marked indices satisfy
$\beta_j \ge \pi / 2$, then $m = 4$ and every $\beta_j$ equals $\pi / 2$. -/
theorem eq_four_of_card_markedAngles_eq_four {m : ℕ} {β : Fin m → ℝ}
    (hβ_pos : ∀ j, 0 < β j) (hβ_sum : ∑ j, β j = 2 * Real.pi)
    (S : Finset (Fin m)) (hmark : ∀ j ∈ S, Real.pi / 2 ≤ β j)
    (h4 : S.card = 4) :
    m = 4 ∧ ∀ j, β j = Real.pi / 2 := by
  classical
  have hS_ge : 2 * Real.pi ≤ ∑ j ∈ S, β j := by
    calc
      2 * Real.pi = (4 : ℝ) * (Real.pi / 2) := by ring
      _ = (S.card : ℝ) * (Real.pi / 2) := by rw [h4, Nat.cast_ofNat]
      _ = ∑ _j ∈ S, (Real.pi / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S, β j := Finset.sum_le_sum hmark
  have hsplit : (∑ j ∈ S, β j) + (∑ j ∈ Sᶜ, β j) = 2 * Real.pi := by
    rw [Finset.sum_add_sum_compl, hβ_sum]
  have hcompl_le : ∑ j ∈ Sᶜ, β j ≤ 0 := by linarith
  have hcompl_empty : Sᶜ = ∅ := by
    by_contra hne
    have hpos : 0 < ∑ j ∈ Sᶜ, β j :=
      Finset.sum_pos (fun j _ ↦ hβ_pos j) (Finset.nonempty_iff_ne_empty.mpr hne)
    linarith
  have hS_univ : S = Finset.univ := by
    rw [← compl_compl S, hcompl_empty]
    simp
  have hm4 : m = 4 := by
    have hc := congrArg Finset.card hS_univ
    rw [h4, Finset.card_fin] at hc
    exact hc.symm
  refine ⟨hm4, fun j ↦ ?_⟩
  have hsub_nn : ∀ i : Fin m, 0 ≤ β i - Real.pi / 2 := fun i ↦
    sub_nonneg.mpr (hmark i (hS_univ.symm ▸ Finset.mem_univ i))
  have hsub_sum : ∑ i : Fin m, (β i - Real.pi / 2) = 0 := by
    rw [Finset.sum_sub_distrib, hβ_sum, Finset.sum_const, Finset.card_fin, hm4, nsmul_eq_mul]
    norm_num
    ring
  have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hsub_nn i)).mp hsub_sum j
    (Finset.mem_univ j)
  linarith

/-- Any set of marked right-or-obtuse exterior angles on an $m$-gon ($m \ge 3$) yields a feasible
side-mark pair `(m, S.card)`. -/
theorem isFeasibleSideMarkPair_of_markedAngles {m : ℕ} (hm : 3 ≤ m) {β : Fin m → ℝ}
    (hβ_pos : ∀ j, 0 < β j) (hβ_sum : ∑ j, β j = 2 * Real.pi)
    (S : Finset (Fin m)) (hmark : ∀ j ∈ S, Real.pi / 2 ≤ β j) :
    IsFeasibleSideMarkPair m S.card := by
  refine ⟨hm, le_min (card_markedAngles_le_four hβ_pos hβ_sum S hmark) ?_, fun h4 ↦
    (eq_four_of_card_markedAngles_eq_four hβ_pos hβ_sum S hmark h4).1⟩
  simpa using S.card_le_univ

/-- For every feasible side-mark pair $(m, k)$, the tangent cost `markedTanCost k m` is strictly
positive. -/
theorem markedTanCost_pos {m k : ℕ} (h : IsFeasibleSideMarkPair m k) :
    0 < markedTanCost k m := by
  rcases h with ⟨hm, hk_min, hk4⟩
  rw [markedTanCost_def]
  split_ifs with hm4
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have harg_pos : 0 < Real.pi / (m : ℝ) := div_pos Real.pi_pos hm_pos
    have harg_lt : Real.pi / (m : ℝ) < Real.pi / 2 :=
      div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by exact_mod_cast (by omega : 2 < m))
    exact mul_pos hm_pos (Real.tan_pos_of_pos_of_lt_pi_div_two harg_pos harg_lt)
  · have hm5 : 5 ≤ m := by omega
    have hk3 : k ≤ 3 := by
      have hk_le4 : k ≤ 4 := le_trans hk_min (min_le_left 4 m)
      omega
    have hmk_pos : (0 : ℝ) < (m : ℝ) - (k : ℝ) := by
      have : (k : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : k < m)
      linarith
    have h4k_pos : (0 : ℝ) < 4 - (k : ℝ) := by
      have : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
      linarith
    have h4k_le : 4 - (k : ℝ) ≤ (m : ℝ) - (k : ℝ) := by
      have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 4 ≤ m)
      linarith
    set a := (4 - (k : ℝ)) * Real.pi / (4 * ((m : ℝ) - (k : ℝ)))
    have ha_pos : 0 < a := div_pos (mul_pos h4k_pos Real.pi_pos) (by positivity)
    have ha_le : a ≤ Real.pi / 4 := by
      dsimp only [a]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    have htan_pos : 0 < Real.tan a :=
      Real.tan_pos_of_pos_of_lt_pi_div_two ha_pos (by linarith [Real.pi_pos])
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith

/-- For every feasible side-mark pair $(m, k)$, the reciprocal cost `markedRecipCost k m` is
strictly positive. -/
theorem markedRecipCost_pos {m k : ℕ} (h : IsFeasibleSideMarkPair m k) :
    0 < markedRecipCost k m := by
  rw [markedRecipCost_def]
  exact inv_pos.mpr (markedTanCost_pos h)

/-- **Marked-angle tangent cost lower bound**: for angles $\beta_1, \dots, \beta_m \in (0, \pi)$
with $m \ge 3$ and $\sum_j \beta_j = 2\pi$, if $S$ is a subset of marked indices satisfying
$\beta_j \ge \pi / 2$, then `markedTanCost S.card m ≤ ∑ j, Real.tan (β j / 2)`. -/
theorem markedTanCost_le_sum_tan_half {m : ℕ} (hm : 3 ≤ m) {β : Fin m → ℝ}
    (hβ_pos : ∀ j, 0 < β j) (hβ_lt : ∀ j, β j < Real.pi)
    (hβ_sum : ∑ j, β j = 2 * Real.pi)
    (S : Finset (Fin m)) (hmark : ∀ j ∈ S, Real.pi / 2 ≤ β j) :
    markedTanCost S.card m ≤ ∑ j : Fin m, Real.tan (β j / 2) := by
  classical
  let y : Fin m → ℝ := fun j ↦ β j / 2
  have hy_pos : ∀ j, 0 < y j := fun j ↦ by dsimp [y]; linarith [hβ_pos j]
  have hy_lt : ∀ j, y j < Real.pi / 2 := fun j ↦ by dsimp [y]; linarith [hβ_lt j]
  have hy_mem : ∀ j, y j ∈ Set.Ico 0 (Real.pi / 2) := fun j ↦ ⟨(hy_pos j).le, hy_lt j⟩
  have hy_sum : ∑ j : Fin m, y j = Real.pi := by
    dsimp [y]
    rw [← Finset.sum_div, hβ_sum, mul_div_cancel_left₀ _ (by norm_num)]
  have huniv_ne : (Finset.univ : Finset (Fin m)).Nonempty := by
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
    exact Finset.univ_nonempty
  by_cases hm4 : m ≤ 4
  · rw [markedTanCost_of_le_four S.card hm4]
    simpa [Finset.card_fin, hy_sum, y] using
      card_mul_tan_mean_le_sum_tan Finset.univ huniv_ne y (fun j _ ↦ hy_mem j)
  · have hm5 : 5 ≤ m := by omega
    rcases eq_or_ne S.card 0 with hk0 | hkne0
    · rw [hk0, markedTanCost_zero]
      simpa [Finset.card_fin, hy_sum, y] using
        card_mul_tan_mean_le_sum_tan Finset.univ huniv_ne y (fun j _ ↦ hy_mem j)
    · have hfeas := isFeasibleSideMarkPair_of_markedAngles hm hβ_pos hβ_sum S hmark
      have hk3 : S.card ≤ 3 := by
        have hk_le4 : S.card ≤ 4 := le_trans hfeas.2.1 (min_le_left 4 m)
        have hne4 : S.card ≠ 4 := fun h4 ↦ by have := hfeas.2.2 h4; omega
        omega
      have hk1 : 1 ≤ S.card := by omega
      set k := S.card
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hmk_pos : (0 : ℝ) < (m : ℝ) - (k : ℝ) := by
        have : (k : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : k < m)
        linarith
      have hS_ne : S.Nonempty := Finset.card_pos.mp hk1
      have hSc_card : Sᶜ.card = m - k := by rw [Finset.card_compl, Fintype.card_fin]
      have hSc_ne : Sᶜ.Nonempty := Finset.card_pos.mp (by rw [hSc_card]; omega)
      have hSc_card_real : (Sᶜ.card : ℝ) = (m : ℝ) - (k : ℝ) := by
        rw [hSc_card, Nat.cast_sub (by omega)]
      set s₁ := ∑ j ∈ S, y j
      set s₂ := ∑ j ∈ Sᶜ, y j
      have hs_tot : s₁ + s₂ = Real.pi := by dsimp [s₁, s₂]; rw [Finset.sum_add_sum_compl, hy_sum]
      set E := s₁ - (k : ℝ) * (Real.pi / 4)
      have hE_nn : 0 ≤ E := by
        have hmark_y : ∀ j ∈ S, Real.pi / 4 ≤ y j := fun j hj ↦ by dsimp [y]; linarith [hmark j hj]
        have hle : (k : ℝ) * (Real.pi / 4) ≤ s₁ := by
          calc (k : ℝ) * (Real.pi / 4) = ∑ _j ∈ S, (Real.pi / 4) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ j ∈ S, y j := Finset.sum_le_sum hmark_y
        dsimp [E]; linarith
      have hs₁_lt : s₁ < (k : ℝ) * (Real.pi / 2) := by
        calc s₁ = ∑ j ∈ S, y j := rfl
          _ < ∑ _j ∈ S, (Real.pi / 2) := Finset.sum_lt_sum_of_nonempty hS_ne fun j _ ↦ hy_lt j
          _ = (k : ℝ) * (Real.pi / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hs₂_pos : 0 < s₂ := Finset.sum_pos (fun j _ ↦ hy_pos j) hSc_ne
      have hmean₁_eq : s₁ / (k : ℝ) = Real.pi / 4 + E / (k : ℝ) := by
        dsimp [E]; field_simp [hk_pos.ne']; ring
      have hmean₁_lt : Real.pi / 4 + E / (k : ℝ) < Real.pi / 2 := by
        rw [← hmean₁_eq, div_lt_iff₀ hk_pos]; linarith
      set a := (4 - (k : ℝ)) * Real.pi / (4 * ((m : ℝ) - (k : ℝ)))
      have hmean₂_eq : s₂ / ((m : ℝ) - (k : ℝ)) = a - E / ((m : ℝ) - (k : ℝ)) := by
        have hs₂_eq : s₂ = (4 - (k : ℝ)) * Real.pi / 4 - E := by dsimp [E]; linarith [hs_tot]
        rw [hs₂_eq]; dsimp [a]; field_simp [hmk_pos.ne']
      have ha_le : a ≤ Real.pi / 4 := by
        dsimp [a]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 4 ≤ m)
        nlinarith [Real.pi_pos]
      have hmean₂_nn : 0 ≤ s₂ / ((m : ℝ) - (k : ℝ)) := div_nonneg hs₂_pos.le hmk_pos.le
      have hmean₂_le_a : s₂ / ((m : ℝ) - (k : ℝ)) ≤ a := by
        rw [hmean₂_eq]; linarith [div_nonneg hE_nn hmk_pos.le]
      have hj₁ := card_mul_tan_mean_le_sum_tan S hS_ne y (fun j _ ↦ hy_mem j)
      have hj₂ := card_mul_tan_mean_le_sum_tan Sᶜ hSc_ne y (fun j _ ↦ hy_mem j)
      rw [hSc_card_real] at hj₂
      have hb₁ : (k : ℝ) + 2 * E ≤ (k : ℝ) * Real.tan (s₁ / (k : ℝ)) := by
        have htan₁ := one_add_two_mul_le_tan_pi_div_four_add (div_nonneg hE_nn hk_pos.le) hmean₁_lt
        rw [← hmean₁_eq] at htan₁
        have hmul := mul_le_mul_of_nonneg_left htan₁ hk_pos.le
        have hcancel : (k : ℝ) * (1 + 2 * (E / (k : ℝ))) = (k : ℝ) + 2 * E := by
          field_simp [hk_pos.ne']
        linarith
      have hb₂ : ((m : ℝ) - (k : ℝ)) * Real.tan a - 2 * E ≤
          ((m : ℝ) - (k : ℝ)) * Real.tan (s₂ / ((m : ℝ) - (k : ℝ))) := by
        have htan₂ := tan_sub_two_mul_le_tan_of_le_pi_div_four hmean₂_nn hmean₂_le_a ha_le
        rw [show a - s₂ / ((m : ℝ) - (k : ℝ)) = E / ((m : ℝ) - (k : ℝ)) by linarith [hmean₂_eq]]
          at htan₂
        have hmul := mul_le_mul_of_nonneg_left htan₂ hmk_pos.le
        have hcancel : ((m : ℝ) - (k : ℝ)) * (Real.tan a - 2 * (E / ((m : ℝ) - (k : ℝ)))) =
            ((m : ℝ) - (k : ℝ)) * Real.tan a - 2 * E := by field_simp [hmk_pos.ne']
        linarith
      have hsplit_tan : (∑ j ∈ S, Real.tan (y j)) + (∑ j ∈ Sᶜ, Real.tan (y j)) =
          ∑ j : Fin m, Real.tan (y j) := Finset.sum_add_sum_compl _ _
      rw [markedTanCost_of_five_le k hm5]
      change (k : ℝ) + ((m : ℝ) - (k : ℝ)) * Real.tan a ≤ ∑ j : Fin m, Real.tan (y j)
      linarith

/-- Reciprocal form of `markedTanCost_le_sum_tan_half`:
$(\sum_j \tan(\beta_j / 2))^{-1} \le q_{|S|}(m)$. -/
theorem inv_sum_tan_half_le_markedRecipCost {m : ℕ} (hm : 3 ≤ m) {β : Fin m → ℝ}
    (hβ_pos : ∀ j, 0 < β j) (hβ_lt : ∀ j, β j < Real.pi) (hβ_sum : ∑ j, β j = 2 * Real.pi)
    (S : Finset (Fin m)) (hmark : ∀ j ∈ S, Real.pi / 2 ≤ β j) :
    (∑ j : Fin m, Real.tan (β j / 2))⁻¹ ≤ markedRecipCost S.card m := by
  rw [markedRecipCost_def]
  exact inv_anti₀ (markedTanCost_pos (isFeasibleSideMarkPair_of_markedAngles hm hβ_pos hβ_sum S
    hmark)) (markedTanCost_le_sum_tan_half hm hβ_pos hβ_lt hβ_sum S hmark)

end MarkedAngleInequality

section PolygonCauchyBridge

/-- **Local polygon marked-cost inequality**: if a strictly positively convex planar $m$-gon
`poly` contains a closed disk of radius $r > 0$ and $S$ is a subset of vertices whose exterior
angles are at least $\pi / 2$, then
`r ^ 2 ≤ volume.real (poly.hull ℝ) * markedRecipCost S.card m`. -/
theorem sq_le_volume_real_hull_mul_markedRecipCost {m : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) m}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall z₀ r ⊆ poly.hull ℝ)
    (S : Finset (Fin m)) (hmark : ∀ j ∈ S, Real.pi / 2 ≤ exteriorAngle poly j) :
    r ^ 2 ≤ MeasureTheory.volume.real (poly.hull ℝ) * markedRecipCost S.card m := by
  have harea := mul_sum_tan_half_exteriorAngle_le_volume_real_hull h hr hball
  have hcost := markedTanCost_le_sum_tan_half h.three_le
    (exteriorAngle_pos h) (exteriorAngle_lt_pi h) (sum_exteriorAngle h) S hmark
  have hfeas := isFeasibleSideMarkPair_of_markedAngles h.three_le
    (exteriorAngle_pos h) (sum_exteriorAngle h) S hmark
  have hc_pos := markedTanCost_pos hfeas
  have hmul : r ^ 2 * markedTanCost S.card m ≤ MeasureTheory.volume.real (poly.hull ℝ) :=
    (mul_le_mul_of_nonneg_left hcost (sq_nonneg r)).trans harea
  rw [markedRecipCost_def, ← div_eq_mul_inv, le_div_iff₀ hc_pos]
  exact hmul

/-- **Cauchy--Schwarz aggregation inequality**: if $r_i, a_i, q_i \ge 0$ and $r_i^2 \le a_i q_i$
for all $i \in I$, then $(\sum_{i \in I} r_i)^2 \le (\sum_{i \in I} a_i)(\sum_{i \in I} q_i)$. -/
theorem sq_sum_le_sum_mul_sum_of_sq_le_mul {ι : Type*} (I : Finset ι) {r a q : ι → ℝ}
    (hr : ∀ i ∈ I, 0 ≤ r i) (ha : ∀ i ∈ I, 0 ≤ a i) (hq : ∀ i ∈ I, 0 ≤ q i)
    (hle : ∀ i ∈ I, (r i) ^ 2 ≤ a i * q i) :
    (∑ i ∈ I, r i) ^ 2 ≤ (∑ i ∈ I, a i) * (∑ i ∈ I, q i) := by
  have hterm : ∀ i ∈ I, r i ≤ Real.sqrt (a i) * Real.sqrt (q i) := fun i hi ↦ by
    rw [← Real.sqrt_mul (ha i hi)]
    exact Real.le_sqrt_of_sq_le (hle i hi)
  have hsum_le : ∑ i ∈ I, r i ≤ ∑ i ∈ I, Real.sqrt (a i) * Real.sqrt (q i) :=
    Finset.sum_le_sum hterm
  have hsum_nn : 0 ≤ ∑ i ∈ I, r i := Finset.sum_nonneg hr
  calc
    (∑ i ∈ I, r i) ^ 2 ≤ (∑ i ∈ I, Real.sqrt (a i) * Real.sqrt (q i)) ^ 2 :=
      pow_le_pow_left₀ hsum_nn hsum_le 2
    _ ≤ (∑ i ∈ I, Real.sqrt (a i) ^ 2) * (∑ i ∈ I, Real.sqrt (q i) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq I (fun i ↦ Real.sqrt (a i)) (fun i ↦ Real.sqrt (q i))
    _ = (∑ i ∈ I, a i) * (∑ i ∈ I, q i) := by
      congr 1
      · exact Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (ha i hi)
      · exact Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hq i hi)

end PolygonCauchyBridge

/-! ### Section 3: Concavity of $g(x)$, Supporting Plane, and Secant Bound for $q_k(m)$ -/

section ConcavityAndPlanes

/-- Intercept $A = 6 g_5 - 5 g_6$ of the supporting secant line to $g_m$ through $m = 5, 6$. -/
noncomputable def oldPlaneA : ℝ := 6 * regularRecipCost 5 - 5 * regularRecipCost 6

/-- Definitional unfolding of `oldPlaneA`. -/
lemma oldPlaneA_def : oldPlaneA = 6 * regularRecipCost 5 - 5 * regularRecipCost 6 := by rfl

/-- Slope $B = g_6 - g_5$ of the supporting secant line to $g_m$ through $m = 5, 6$. -/
noncomputable def oldPlaneB : ℝ := regularRecipCost 6 - regularRecipCost 5

/-- Definitional unfolding of `oldPlaneB`. -/
lemma oldPlaneB_def : oldPlaneB = regularRecipCost 6 - regularRecipCost 5 := by rfl

/-- Mark-count coefficient $C = (1 / 4 - 2 g_5 + g_6) / 4$ matching $(m, k) = (4, 4)$. -/
noncomputable def oldPlaneC : ℝ := (1 / 4 - 2 * regularRecipCost 5 + regularRecipCost 6) / 4

/-- Definitional unfolding of `oldPlaneC`. -/
lemma oldPlaneC_def :
    oldPlaneC = (1 / 4 - 2 * regularRecipCost 5 + regularRecipCost 6) / 4 := by rfl

private noncomputable def cotRatio (u : ℝ) : ℝ := (u * Real.cos u) / Real.sin u
private noncomputable def cotSlopeNum : ℝ → ℝ :=
  (id * (id * id)) - (id * id) * (Real.sin * Real.cos)
private noncomputable def cotSlopeDen : ℝ → ℝ := Real.sin * Real.sin
private noncomputable def cotSlopeAux (u : ℝ) : ℝ := cotSlopeNum u / cotSlopeDen u

private lemma sin_mul_cos_lt_self {u : ℝ} (hu : 0 < u) :
    Real.sin u * Real.cos u < u := by
  have h2 := Real.sin_lt (by positivity : 0 < 2 * u)
  rw [Real.sin_two_mul] at h2
  linarith

private lemma self_mul_cos_lt_sin {u : ℝ} (hu₀ : 0 < u) (hu₁ : u < Real.pi / 2) :
    u * Real.cos u < Real.sin u := by
  have hc : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu₁⟩
  have ht := Real.lt_tan hu₀ hu₁
  rwa [Real.tan_eq_sin_div_cos, lt_div_iff₀ hc] at ht

private lemma cotSlopeAux_pos {u : ℝ} (hu : u ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < cotSlopeAux u := by
  have hs : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
  have hnum : cotSlopeNum u = u ^ 2 * (u - Real.sin u * Real.cos u) := by
    dsimp [cotSlopeNum]; ring
  have hden : cotSlopeDen u = Real.sin u ^ 2 := by dsimp [cotSlopeDen]; ring
  rw [cotSlopeAux, hnum, hden]
  exact div_pos (mul_pos (pow_pos hu.1 2) (sub_pos.mpr (sin_mul_cos_lt_self hu.1))) (pow_pos hs 2)

private lemma strictMonoOn_cotSlopeAux :
    StrictMonoOn cotSlopeAux (Set.Ioo 0 (Real.pi / 2)) := by
  have hd_at : ∀ u ∈ Set.Ioo 0 (Real.pi / 2),
      HasDerivAt cotSlopeAux
        ((((1 * (u * u) + u * (1 * u + u * 1)) -
            ((1 * u + u * 1) * (Real.sin u * Real.cos u) +
              (u * u) * (Real.cos u * Real.cos u + Real.sin u * -Real.sin u))) *
            cotSlopeDen u -
          cotSlopeNum u * (Real.cos u * Real.sin u + Real.sin u * Real.cos u)) /
          cotSlopeDen u ^ 2) u := by
    intro u hu
    have hs : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
    have hu2 := (hasDerivAt_id u).mul (hasDerivAt_id u)
    have hu3 := (hasDerivAt_id u).mul hu2
    have hsc := (Real.hasDerivAt_sin u).mul (Real.hasDerivAt_cos u)
    have hP : HasDerivAt cotSlopeNum _ u := hu3.sub (hu2.mul hsc)
    have hQ : HasDerivAt cotSlopeDen _ u := (Real.hasDerivAt_sin u).mul (Real.hasDerivAt_sin u)
    exact hP.fun_div hQ (mul_pos hs hs).ne'
  have hcont : ContinuousOn cotSlopeAux (Set.Ioo 0 (Real.pi / 2)) :=
    fun u hu ↦ (hd_at u hu).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (Real.pi / 2)) hcont ?_
  rw [interior_Ioo]
  intro u hu
  rw [(hd_at u hu).deriv]
  have hs : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
  have h1 : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
  have hnum_eq :
      (((1 * (u * u) + u * (1 * u + u * 1)) -
          ((1 * u + u * 1) * (Real.sin u * Real.cos u) +
            (u * u) * (Real.cos u * Real.cos u + Real.sin u * -Real.sin u))) *
          cotSlopeDen u -
        cotSlopeNum u * (Real.cos u * Real.sin u + Real.sin u * Real.cos u)) =
      2 * u * Real.sin u *
        (2 * u * Real.sin u - u ^ 2 * Real.cos u - Real.sin u ^ 2 * Real.cos u) := by
    dsimp [cotSlopeNum, cotSlopeDen]
    linear_combination u ^ 2 * Real.sin u ^ 2 * h1
  rw [hnum_eq]
  have huc : u ^ 2 * Real.cos u < u * Real.sin u := by
    nlinarith [hu.1, self_mul_cos_lt_sin hu.1 hu.2]
  have hsc : Real.sin u ^ 2 * Real.cos u < u * Real.sin u := by
    nlinarith [hs, sin_mul_cos_lt_self hu.1]
  have h2us : 0 < 2 * u * Real.sin u := mul_pos (mul_pos (by norm_num) hu.1) hs
  have hden_pos : 0 < cotSlopeDen u ^ 2 := pow_pos (mul_pos hs hs) 2
  exact div_pos (mul_pos h2us (by linarith)) hden_pos

private lemma hasDerivAt_regularRecipCostReal_of_two_lt {x : ℝ} (hx : 2 < x) :
    HasDerivAt regularRecipCostReal (cotSlopeAux (Real.pi / x) / Real.pi ^ 2) x := by
  have hx_pos : 0 < x := by linarith
  set u := Real.pi / x
  have hu_pos : 0 < u := div_pos Real.pi_pos hx_pos
  have hu_lt : u < Real.pi / 2 := div_lt_div_of_pos_left Real.pi_pos (by norm_num) hx
  have hs : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [Real.pi_pos])
  have hcot_raw : HasDerivAt cotRatio
      (((1 * Real.cos u + u * -Real.sin u) * Real.sin u -
          u * Real.cos u * Real.cos u) / Real.sin u ^ 2) u :=
    (((hasDerivAt_id u).mul (Real.hasDerivAt_cos u)).fun_div (Real.hasDerivAt_sin u) hs.ne')
  have hcot_eq :
      ((1 * Real.cos u + u * -Real.sin u) * Real.sin u -
          u * Real.cos u * Real.cos u) / Real.sin u ^ 2 =
        (Real.sin u * Real.cos u - u) / Real.sin u ^ 2 := by
    congr 1; linear_combination -u * Real.sin_sq_add_cos_sq u
  rw [hcot_eq] at hcot_raw
  have hu_deriv : HasDerivAt (fun y : ℝ ↦ Real.pi / y) ((0 * x - Real.pi * 1) / x ^ 2) x :=
    (hasDerivAt_const x Real.pi).fun_div (hasDerivAt_id x) hx_pos.ne'
  have hcomp := (hcot_raw.comp x hu_deriv).div_const Real.pi
  have hval_eq :
      ((Real.sin u * Real.cos u - u) / Real.sin u ^ 2 *
          ((0 * x - Real.pi * 1) / x ^ 2)) / Real.pi =
        cotSlopeAux u / Real.pi ^ 2 := by
    dsimp [cotSlopeAux, cotSlopeNum, cotSlopeDen, u]
    field_simp [hx_pos.ne', hs.ne', Real.pi_ne_zero]
    ring
  rw [hval_eq] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  have hy_pos : 0 < y := by linarith [mem_Ioi.mp hy]
  have huy_pos : 0 < Real.pi / y := div_pos Real.pi_pos hy_pos
  have huy_lt : Real.pi / y < Real.pi / 2 := div_lt_div_of_pos_left Real.pi_pos (by norm_num) hy
  have hsy : 0 < Real.sin (Real.pi / y) :=
    Real.sin_pos_of_pos_of_lt_pi huy_pos (by linarith [Real.pi_pos])
  have hcy : 0 < Real.cos (Real.pi / y) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], huy_lt⟩
  rw [regularRecipCostReal_def, Real.tan_eq_sin_div_cos]
  dsimp [cotRatio]
  field_simp [hy_pos.ne', hsy.ne', hcy.ne', Real.pi_ne_zero]

private lemma strictMonoOn_regularRecipCostReal_Ioi :
    StrictMonoOn regularRecipCostReal (Set.Ioi 2) := by
  have hcont : ContinuousOn regularRecipCostReal (Set.Ioi 2) :=
    fun x hx ↦ (hasDerivAt_regularRecipCostReal_of_two_lt hx).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioi 2) hcont ?_
  rw [interior_Ioi]
  intro x hx
  rw [(hasDerivAt_regularRecipCostReal_of_two_lt hx).deriv]
  have hx_pos : 0 < x := by linarith [mem_Ioi.mp hx]
  have hu_mem : Real.pi / x ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨div_pos Real.pi_pos hx_pos, div_lt_div_of_pos_left Real.pi_pos (by norm_num) hx⟩
  exact div_pos (cotSlopeAux_pos hu_mem) (pow_pos Real.pi_pos 2)

private lemma strictConcaveOn_regularRecipCostReal_Ioi :
    StrictConcaveOn ℝ (Set.Ioi 2) regularRecipCostReal := by
  have hcont : ContinuousOn regularRecipCostReal (Set.Ioi 2) :=
    fun x hx ↦ (hasDerivAt_regularRecipCostReal_of_two_lt hx).continuousAt.continuousWithinAt
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 2) hcont ?_
  rw [interior_Ioi]
  intro x hx y hy hxy
  rw [(hasDerivAt_regularRecipCostReal_of_two_lt hx).deriv,
    (hasDerivAt_regularRecipCostReal_of_two_lt hy).deriv]
  have hx_pos : 0 < x := by linarith [mem_Ioi.mp hx]
  have hy_pos : 0 < y := by linarith [mem_Ioi.mp hy]
  have hux : Real.pi / x ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨div_pos Real.pi_pos hx_pos, div_lt_div_of_pos_left Real.pi_pos (by norm_num) hx⟩
  have huy : Real.pi / y ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨div_pos Real.pi_pos hy_pos, div_lt_div_of_pos_left Real.pi_pos (by norm_num) hy⟩
  have hu_lt : Real.pi / y < Real.pi / x := div_lt_div_of_pos_left Real.pi_pos hx_pos hxy
  exact div_lt_div_of_pos_right (strictMonoOn_cotSlopeAux huy hux hu_lt) (pow_pos Real.pi_pos 2)

/-- The real regular-polygon reciprocal cost $g(x) = (x \tan(\pi / x))^{-1}$ is strictly
increasing on $[3, \infty)$. -/
theorem strictMonoOn_regularRecipCostReal :
    StrictMonoOn regularRecipCostReal (Set.Ici 3) :=
  strictMonoOn_regularRecipCostReal_Ioi.mono fun _ hx ↦ mem_Ioi.mpr (by linarith [mem_Ici.mp hx])

/-- The real regular-polygon reciprocal cost $g(x) = (x \tan(\pi / x))^{-1}$ is strictly concave
on $[3, \infty)$. -/
theorem strictConcaveOn_regularRecipCostReal :
    StrictConcaveOn ℝ (Set.Ici 3) regularRecipCostReal :=
  strictConcaveOn_regularRecipCostReal_Ioi.subset
    (fun _ hx ↦ mem_Ioi.mpr (by linarith [mem_Ici.mp hx])) (convex_Ici 3)

/-- Strict positivity of `regularRecipCostReal x` for $x > 2$. -/
theorem regularRecipCostReal_pos {x : ℝ} (hx : 2 < x) : 0 < regularRecipCostReal x := by
  have hx_pos : 0 < x := by linarith
  have htan : 0 < Real.tan (Real.pi / x) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (div_pos Real.pi_pos hx_pos)
      (div_lt_div_of_pos_left Real.pi_pos (by norm_num) hx)
  rw [regularRecipCostReal_def]
  exact inv_pos.mpr (mul_pos hx_pos htan)

/-- Strict positivity of `regularRecipCost m` for $m \ge 3$. -/
theorem regularRecipCost_pos {m : ℕ} (hm : 3 ≤ m) : 0 < regularRecipCost m := by
  rw [regularRecipCost_def]
  exact regularRecipCostReal_pos (by exact_mod_cast (by omega : 2 < m))

/-- The supporting-line slope $B = g_6 - g_5$ is strictly positive. -/
theorem oldPlaneB_pos : 0 < oldPlaneB := by
  rw [oldPlaneB_def, regularRecipCost_def, regularRecipCost_def]
  exact sub_pos.mpr (strictMonoOn_regularRecipCostReal
    (by norm_num : (5 : ℝ) ∈ Set.Ici 3) (by norm_num : (6 : ℝ) ∈ Set.Ici 3) (by norm_num))

/-- Strict supporting-line inequality $g_m < A + B m$ for every integer $m \ge 3$ with
$m \notin \{5, 6\}$. -/
theorem regularRecipCost_lt_oldPlane {m : ℕ} (hm : 3 ≤ m) (h5 : m ≠ 5) (h6 : m ≠ 6) :
    regularRecipCost m < oldPlaneA + oldPlaneB * (m : ℝ) := by
  rw [oldPlaneA_def, oldPlaneB_def, regularRecipCost_def, regularRecipCost_def,
    regularRecipCost_def]
  simp only [Nat.cast_ofNat]
  have hm3 : (m : ℝ) ∈ Set.Ici (3 : ℝ) := mem_Ici.mpr (by exact_mod_cast hm)
  have h5_mem : (5 : ℝ) ∈ Set.Ici (3 : ℝ) := by norm_num
  have h6_mem : (6 : ℝ) ∈ Set.Ici (3 : ℝ) := by norm_num
  rcases lt_or_gt_of_ne h5 with hlt5 | hgt5
  · have hm_lt5 : (m : ℝ) < 5 := by exact_mod_cast hlt5
    have hslope := strictConcaveOn_regularRecipCostReal.slope_anti_adjacent hm3 h6_mem
      hm_lt5 (by norm_num : (5 : ℝ) < 6)
    rw [show (6 : ℝ) - 5 = 1 by norm_num, div_one, lt_div_iff₀ (by linarith)] at hslope
    nlinarith
  · have hm_gt6 : (6 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 6 < m)
    have hslope := strictConcaveOn_regularRecipCostReal.slope_anti_adjacent h5_mem hm3
      (by norm_num : (5 : ℝ) < 6) hm_gt6
    rw [show (6 : ℝ) - 5 = 1 by norm_num, div_one, div_lt_iff₀ (by linarith)] at hslope
    nlinarith

/-- Supporting-line inequality $g_m \le A + B m$ for every integer $m \ge 3$. -/
theorem regularRecipCost_le_oldPlane {m : ℕ} (hm : 3 ≤ m) :
    regularRecipCost m ≤ oldPlaneA + oldPlaneB * (m : ℝ) := by
  by_cases h5 : m = 5
  · subst h5; rw [oldPlaneA_def, oldPlaneB_def]; norm_num; linarith
  · by_cases h6 : m = 6
    · subst h6; rw [oldPlaneA_def, oldPlaneB_def]; norm_num; linarith
    · exact (regularRecipCost_lt_oldPlane hm h5 h6).le

/-- Discrete secant concavity bound for $q_k(m)$ when $k \le 3$ and $m \ge 6$:
$q_k(m) \le q_k(6) + (m - 6)(q_k(6) - q_k(5))$. -/
theorem markedRecipCost_secant_le {k m : ℕ} (hk : k ≤ 3) (hm : 6 ≤ m) :
    markedRecipCost k m ≤
      markedRecipCost k 6 + ((m - 6 : ℕ) : ℝ) * (markedRecipCost k 6 - markedRecipCost k 5) := by
  rcases eq_or_lt_of_le hm with rfl | hm6
  · simp
  · set c : ℝ := 4 - (k : ℝ)
    set d : ℝ := 4 * (k : ℝ)
    have hk_le3 : (k : ℝ) ≤ 3 := by exact_mod_cast hk
    have hc_pos : 0 < c := by dsimp [c]; linarith
    have hd_nn : 0 ≤ d := by dsimp [d]; positivity
    let φ : ℝ → ℝ := fun t ↦ 4 * t / (d * t + c)
    let xMap : ℝ → ℝ := fun y ↦ 4 * (y - (k : ℝ)) / c
    let F : ℝ → ℝ := fun y ↦ φ (regularRecipCostReal (xMap y))
    have hxMap_ge : ∀ {y : ℝ}, 5 ≤ y → 3 ≤ xMap y := fun hy ↦ by
      dsimp [xMap, c]; rw [le_div_iff₀ hc_pos]; linarith
    have hφ_mono : ∀ {t₁ t₂ : ℝ}, 0 < t₁ → t₁ ≤ t₂ → φ t₁ ≤ φ t₂ := fun {t₁ t₂} ht₁ hle ↦ by
      have hD₁ : 0 < d * t₁ + c := by nlinarith
      have hD₂ : 0 < d * t₂ + c := by nlinarith
      dsimp [φ]; rw [div_le_div_iff₀ hD₁ hD₂]; nlinarith
    have hφ_conc : ∀ {t₁ t₂ a b : ℝ}, 0 < t₁ → 0 < t₂ → 0 ≤ a → 0 ≤ b → a + b = 1 →
        a * φ t₁ + b * φ t₂ ≤ φ (a * t₁ + b * t₂) := by
      intro t₁ t₂ a b ht₁ ht₂ ha hb hab
      have ht : 0 < a * t₁ + b * t₂ := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          simpa [hb1] using ht₂
        · nlinarith [mul_pos ha_pos ht₁, mul_nonneg hb ht₂.le]
      have hD₁ : 0 < d * t₁ + c := by nlinarith
      have hD₂ : 0 < d * t₂ + c := by nlinarith
      have hDt : 0 < d * (a * t₁ + b * t₂) + c := by nlinarith
      dsimp [φ]
      have hdiff :
          4 * (a * t₁ + b * t₂) / (d * (a * t₁ + b * t₂) + c) -
            (a * (4 * t₁ / (d * t₁ + c)) + b * (4 * t₂ / (d * t₂ + c))) =
          4 * c * d * a * b * (t₁ - t₂) ^ 2 /
            ((d * (a * t₁ + b * t₂) + c) * (d * t₁ + c) * (d * t₂ + c)) := by
        field_simp [hD₁.ne', hD₂.ne', hDt.ne']
        rw [show b = 1 - a by linarith]
        ring
      have hnn : 0 ≤ 4 * c * d * a * b * (t₁ - t₂) ^ 2 /
          ((d * (a * t₁ + b * t₂) + c) * (d * t₁ + c) * (d * t₂ + c)) :=
        div_nonneg (by positivity) (by positivity)
      linarith
    have hF_conc : ConcaveOn ℝ (Set.Ici 5) F := by
      refine ⟨convex_Ici 5, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have hx₁ : xMap y₁ ∈ Set.Ici (3 : ℝ) := mem_Ici.mpr (hxMap_ge (mem_Ici.mp hy₁))
      have hx₂ : xMap y₂ ∈ Set.Ici (3 : ℝ) := mem_Ici.mpr (hxMap_ge (mem_Ici.mp hy₂))
      have hx_aff : xMap (a * y₁ + b * y₂) = a * xMap y₁ + b * xMap y₂ := by
        dsimp [xMap]
        rw [show b = 1 - a by linarith]
        ring
      have hg_conc := strictConcaveOn_regularRecipCostReal.concaveOn.2 hx₁ hx₂ ha hb hab
      simp only [smul_eq_mul] at hg_conc
      rw [← hx_aff] at hg_conc
      have hg₁_pos : 0 < regularRecipCostReal (xMap y₁) :=
        regularRecipCostReal_pos (by linarith [mem_Ici.mp hx₁])
      have hg₂_pos : 0 < regularRecipCostReal (xMap y₂) :=
        regularRecipCostReal_pos (by linarith [mem_Ici.mp hx₂])
      exact (hφ_conc hg₁_pos hg₂_pos ha hb hab).trans (hφ_mono (by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          simpa [hb1] using hg₂_pos
        · nlinarith [mul_pos ha_pos hg₁_pos, mul_nonneg hb hg₂_pos.le]) hg_conc)
    have hF_eq : ∀ n : ℕ, 5 ≤ n → F (n : ℝ) = markedRecipCost k n := by
      intro n hn
      rw [markedRecipCost_def, markedTanCost_of_five_le k hn]
      set x := xMap (n : ℝ)
      have hx_ge : 3 ≤ x := hxMap_ge (by exact_mod_cast hn)
      have hx_pos : 0 < x := by linarith
      have hnk_pos : 0 < (n : ℝ) - (k : ℝ) := by
        have : (k : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : k < n)
        linarith
      have hnk_eq : (n : ℝ) - (k : ℝ) = c * x / 4 := by
        dsimp [x, xMap]; field_simp [hc_pos.ne']
      have harg : (4 - (k : ℝ)) * Real.pi / (4 * ((n : ℝ) - (k : ℝ))) = Real.pi / x := by
        dsimp [x, xMap, c]; field_simp [hc_pos.ne', hnk_pos.ne']
      set T := Real.tan (Real.pi / x)
      have hT_pos : 0 < T :=
        Real.tan_pos_of_pos_of_lt_pi_div_two (div_pos Real.pi_pos hx_pos)
          (div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith))
      change 4 * regularRecipCostReal x / (d * regularRecipCostReal x + c) = _
      rw [harg, hnk_eq, regularRecipCostReal_def]
      change 4 * (x * T)⁻¹ / (d * (x * T)⁻¹ + c) = ((k : ℝ) + c * x / 4 * T)⁻¹
      have hd_def : d = 4 * (k : ℝ) := rfl
      rw [hd_def]
      have hden1 : 4 * (k : ℝ) + c * (x * T) ≠ 0 := by positivity
      have hden2 : 4 * (k : ℝ) + c * x * T ≠ 0 := by positivity
      field_simp [hx_pos.ne', hT_pos.ne', hden1, hden2]
    have hm_gt6 : (6 : ℝ) < (m : ℝ) := by exact_mod_cast hm6
    have hslope := hF_conc.slope_anti_adjacent (by norm_num : (5 : ℝ) ∈ Set.Ici 5)
      (mem_Ici.mpr (by exact_mod_cast (by omega : 5 ≤ m)))
      (by norm_num : (5 : ℝ) < 6) hm_gt6
    have hF5 : F 5 = markedRecipCost k 5 := by simpa only [Nat.cast_ofNat] using hF_eq 5 le_rfl
    have hF6 : F 6 = markedRecipCost k 6 := by simpa only [Nat.cast_ofNat] using hF_eq 6 (by omega)
    rw [hF5, hF6, hF_eq m (by omega),
      show (6 : ℝ) - 5 = 1 by norm_num, div_one, div_le_iff₀ (by linarith)] at hslope
    rw [Nat.cast_sub hm, Nat.cast_ofNat]
    linarith

end ConcavityAndPlanes

/-! ### Section 4: Side-Budget Balancing and the Ordinary 22-Cell Bound $O(R)$ -/

section SideBudgetBalancing

private lemma regularRecipCost_le_unit_secant {q n : ℕ} (hq : 3 ≤ q) (hn : 3 ≤ n) :
    regularRecipCost n ≤ regularRecipCost q +
      (regularRecipCost (q + 1) - regularRecipCost q) * ((n : ℝ) - (q : ℝ)) := by
  rcases lt_trichotomy n q with hlt | rfl | hgt
  · have hn_mem : (n : ℝ) ∈ Set.Ici (3 : ℝ) := mem_Ici.mpr (by exact_mod_cast hn)
    have hq1_mem : ((q + 1 : ℕ) : ℝ) ∈ Set.Ici (3 : ℝ) :=
      mem_Ici.mpr (by exact_mod_cast (by omega : 3 ≤ q + 1))
    have hn_lt_q : (n : ℝ) < (q : ℝ) := by exact_mod_cast hlt
    have hq_lt_q1 : (q : ℝ) < ((q + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hslope := strictConcaveOn_regularRecipCostReal.concaveOn.slope_anti_adjacent
      hn_mem hq1_mem hn_lt_q hq_lt_q1
    rw [← regularRecipCost_def, ← regularRecipCost_def, ← regularRecipCost_def] at hslope
    have hden1 : ((q + 1 : ℕ) : ℝ) - (q : ℝ) = 1 := by push_cast; ring
    rw [hden1, div_one, le_div_iff₀ (by linarith)] at hslope
    nlinarith
  · simp
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt1
    · push_cast; linarith
    · have hq_mem : (q : ℝ) ∈ Set.Ici (3 : ℝ) := mem_Ici.mpr (by exact_mod_cast hq)
      have hn_mem : (n : ℝ) ∈ Set.Ici (3 : ℝ) := mem_Ici.mpr (by exact_mod_cast hn)
      have hq_lt_q1 : (q : ℝ) < ((q + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hq1_lt_n : ((q + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hgt1
      have hslope := strictConcaveOn_regularRecipCostReal.concaveOn.slope_anti_adjacent
        hq_mem hn_mem hq_lt_q1 hq1_lt_n
      rw [← regularRecipCost_def, ← regularRecipCost_def, ← regularRecipCost_def] at hslope
      have hden1 : ((q + 1 : ℕ) : ℝ) - (q : ℝ) = 1 := by push_cast; ring
      have hden2_pos : 0 < (n : ℝ) - ((q + 1 : ℕ) : ℝ) := by linarith
      rw [hden1, div_one, div_le_iff₀ hden2_pos] at hslope
      push_cast at hslope
      nlinarith

/-- Canonical balanced side-count tuple on `Fin k` summing to `B`: the first `B % k` entries equal
`B / k + 1` and the remaining `k - B % k` entries equal `B / k`. -/
def balancedSideTuple (k B : ℕ) (j : Fin k) : ℕ :=
  if j.val < B % k then B / k + 1 else B / k

/-- Definitional unfolding of `balancedSideTuple`. -/
lemma balancedSideTuple_def (k B : ℕ) (j : Fin k) :
    balancedSideTuple k B j = if j.val < B % k then B / k + 1 else B / k := by
  rfl

/-- **Side-budget balancing maximization**: if $k \ge 1$, $m_j \ge 3$ for all
$j \in \mathrm{Fin}\,k$, $\sum_j m_j \le B$, and $3 k \le B$, then $\sum_j g_{m_j}$ is at most the
balanced value
$(k - (B \bmod k)) g_{\lfloor B / k \rfloor} + (B \bmod k) g_{\lfloor B / k \rfloor + 1}$. -/
theorem sum_regularRecipCost_le_balanced {k : ℕ} (hk : 1 ≤ k) {m : Fin k → ℕ}
    (hm : ∀ j, 3 ≤ m j) {B : ℕ} (hsum : ∑ j, m j ≤ B) (hB : 3 * k ≤ B) :
    ∑ j, regularRecipCost (m j) ≤
      ((k - B % k : ℕ) : ℝ) * regularRecipCost (B / k) +
        ((B % k : ℕ) : ℝ) * regularRecipCost (B / k + 1) := by
  set q := B / k
  set r := B % k
  have hq3 : 3 ≤ q := (Nat.le_div_iff_mul_le hk).mpr hB
  have hr_lt : r < k := Nat.mod_lt B hk
  have hB_eq : k * q + r = B := Nat.div_add_mod B k
  have hdiff_pos : 0 < regularRecipCost (q + 1) - regularRecipCost q := by
    rw [regularRecipCost_def, regularRecipCost_def]
    exact sub_pos.mpr (strictMonoOn_regularRecipCostReal
      (mem_Ici.mpr (by exact_mod_cast hq3))
      (mem_Ici.mpr (by exact_mod_cast (by omega : 3 ≤ q + 1)))
      (by push_cast; linarith))
  have hpt : ∀ j : Fin k, regularRecipCost (m j) ≤
      regularRecipCost q +
        (regularRecipCost (q + 1) - regularRecipCost q) * ((m j : ℝ) - (q : ℝ)) :=
    fun j ↦ regularRecipCost_le_unit_secant hq3 (hm j)
  have hsum_real : ∑ j : Fin k, (m j : ℝ) ≤ (B : ℝ) := by
    rw [← Nat.cast_sum]; exact_mod_cast hsum
  have hsum_sec :
      ∑ j : Fin k, (regularRecipCost q +
          (regularRecipCost (q + 1) - regularRecipCost q) * ((m j : ℝ) - (q : ℝ))) =
        (k : ℝ) * regularRecipCost q +
          (regularRecipCost (q + 1) - regularRecipCost q) *
            ((∑ j : Fin k, (m j : ℝ)) - (k : ℝ) * (q : ℝ)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hB_sub : (B : ℝ) - (k : ℝ) * (q : ℝ) = (r : ℝ) := by
    have hcast : (k : ℝ) * (q : ℝ) + (r : ℝ) = (B : ℝ) := by exact_mod_cast hB_eq
    linarith
  have hkr : ((k - r : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) := Nat.cast_sub hr_lt.le
  calc
    ∑ j : Fin k, regularRecipCost (m j)
      ≤ ∑ j : Fin k, (regularRecipCost q +
          (regularRecipCost (q + 1) - regularRecipCost q) * ((m j : ℝ) - (q : ℝ))) :=
        Finset.sum_le_sum fun j _ ↦ hpt j
    _ = (k : ℝ) * regularRecipCost q +
          (regularRecipCost (q + 1) - regularRecipCost q) *
            ((∑ j : Fin k, (m j : ℝ)) - (k : ℝ) * (q : ℝ)) := hsum_sec
    _ ≤ (k : ℝ) * regularRecipCost q +
          (regularRecipCost (q + 1) - regularRecipCost q) * ((B : ℝ) - (k : ℝ) * (q : ℝ)) := by
        nlinarith
    _ = ((k - r : ℕ) : ℝ) * regularRecipCost q + (r : ℝ) * regularRecipCost (q + 1) := by
        rw [hB_sub, hkr]; ring

/-- **Attainability of the balanced side-budget bound**: `balancedSideTuple k B` satisfies
$m_j^* \ge 3$, $\sum_j m_j^* = B$, $|m_i^* - m_j^*| \le 1$, and achieves the balanced upper bound
of `sum_regularRecipCost_le_balanced`. -/
theorem exists_balanced_regularRecipCost_eq {k B : ℕ} (hk : 1 ≤ k) (hB : 3 * k ≤ B) :
    ∃ mStar : Fin k → ℕ,
      (∀ j, 3 ≤ mStar j) ∧
      ∑ j, mStar j = B ∧
      (∀ i j, mStar i ≤ mStar j + 1) ∧
      ∑ j, regularRecipCost (mStar j) =
        ((k - B % k : ℕ) : ℝ) * regularRecipCost (B / k) +
          ((B % k : ℕ) : ℝ) * regularRecipCost (B / k + 1) := by
  classical
  set r := B % k
  have hr_lt : r < k := Nat.mod_lt B hk
  have hq3 : 3 ≤ B / k := (Nat.le_div_iff_mul_le hk).mpr hB
  let emb : Fin r ↪ Fin k := ⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ by
    dsimp only at h
    exact Fin.ext (Fin.mk.inj h)⟩
  have hfilter_eq : Finset.univ.filter (fun j : Fin k ↦ j.val < r) = Finset.univ.map emb := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
  have hcard_lt : (Finset.univ.filter (fun j : Fin k ↦ j.val < r)).card = r := by
    rw [hfilter_eq, Finset.card_map, Finset.card_fin]
  have hcard_ge : (Finset.univ.filter (fun j : Fin k ↦ ¬ j.val < r)).card = k - r := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (fun j : Fin k ↦ j.val < r)
    rw [hcard_lt, Finset.card_fin] at htot
    omega
  refine ⟨balancedSideTuple k B, ?_, ?_, ?_, ?_⟩
  · intro j; rw [balancedSideTuple_def]; split_ifs <;> omega
  · simp_rw [balancedSideTuple_def]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard_lt, hcard_ge, smul_eq_mul,
      smul_eq_mul]
    have hdiv := Nat.div_add_mod B k
    have hmul : r * (B / k + 1) + (k - r) * (B / k) = k * (B / k) + r := by
      calc
        r * (B / k + 1) + (k - r) * (B / k) = (r + (k - r)) * (B / k) + r := by ring
        _ = k * (B / k) + r := by rw [Nat.add_sub_of_le hr_lt.le]
    omega
  · intro i j; rw [balancedSideTuple_def, balancedSideTuple_def]; split_ifs <;> omega
  · simp_rw [balancedSideTuple_def, apply_ite regularRecipCost]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard_lt, hcard_ge, nsmul_eq_mul,
      nsmul_eq_mul, add_comm]

/-- Ordinary 22-cell balanced reciprocal cost bound $O(R)$: equal to
$(R + 4) g_6 + (18 - R) g_7$ for $R \le 18$, and $(R - 18) g_5 + (40 - R) g_6$ for $R > 18$. -/
noncomputable def ordinaryBalancedBound (R : ℕ) : ℝ :=
  if R ≤ 18 then
    ((R + 4 : ℕ) : ℝ) * regularRecipCost 6 + ((18 - R : ℕ) : ℝ) * regularRecipCost 7
  else
    ((R - 18 : ℕ) : ℝ) * regularRecipCost 5 + ((40 - R : ℕ) : ℝ) * regularRecipCost 6

/-- Definitional unfolding of `ordinaryBalancedBound`. -/
lemma ordinaryBalancedBound_def (R : ℕ) :
    ordinaryBalancedBound R =
      if R ≤ 18 then
        ((R + 4 : ℕ) : ℝ) * regularRecipCost 6 + ((18 - R : ℕ) : ℝ) * regularRecipCost 7
      else
        ((R - 18 : ℕ) : ℝ) * regularRecipCost 5 + ((40 - R : ℕ) : ℝ) * regularRecipCost 6 := by rfl

/-- For $12 \le R \le 24$, any 22-tuple of side counts $m_j \ge 3$ with $\sum_j m_j \le 150 - R$
satisfies $\sum_j g_{m_j} \le O(R)$. -/
theorem sum_regularRecipCost_twentyTwo_le_ordinaryBalancedBound {R : ℕ}
    (hR₁ : 12 ≤ R) (hR₂ : R ≤ 24) {m : Fin 22 → ℕ}
    (hm : ∀ j, 3 ≤ m j) (hsum : ∑ j, m j ≤ 150 - R) :
    ∑ j, regularRecipCost (m j) ≤ ordinaryBalancedBound R := by
  have hbal := sum_regularRecipCost_le_balanced (by norm_num : 1 ≤ 22) hm hsum (by omega)
  rw [ordinaryBalancedBound_def]
  split_ifs with hR18
  · have hdiv : (150 - R) / 22 = 6 := by omega
    have hmod : (150 - R) % 22 = 18 - R := by omega
    have hsub : 22 - (18 - R) = R + 4 := by omega
    simpa [hdiv, hmod, hsub] using hbal
  · have hdiv : (150 - R) / 22 = 5 := by omega
    have hmod : (150 - R) % 22 = 40 - R := by omega
    have hsub : 22 - (40 - R) = R - 18 := by omega
    simpa [hdiv, hmod, hsub] using hbal

end SideBudgetBalancing

end Papers.arxiv_2610_13962
