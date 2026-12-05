module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hezekiah Seun Adewinbi, Oluwatosin Temitope
   Mewomo, "Fixed Point Theorems for Hardy--Rogers Type Multivalued Mappings in b-Metric
   Spaces", arXiv:2608.13286 (v2), https://arxiv.org/abs/2608.13286v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13286.StrictAndIterate

import Mathlib.Tactic

/-!
# Worked Example 5.7 and Remark 5.8 on $p$-Hardy--Rogers Multivalued Iterates

This module formalizes Example 5.7 and Remark 5.8 from Section 5 of Adewinbi
and Mewomo (`arXiv:2608.13286v2`) under standard Lean axioms:

- On $X = [0, 1]$ equipped with the cubic snowflake $b$-metric $d(x, y) = |x - y|^3$ ($s = 4$,
  `unitInterval_cubeDist_isBMetric_and_isComplete`), the multivalued mapping
  $T(x) = \{x/2\}$ for $x \in [0, 1)$ and $T(1) = \{0, 1/2\}$ (`example5Map`) is $h$-upper
  semicontinuous (`example5Map_isHUpperSemicontinuous`), fails the Hardy--Rogers inequality for
  the explicit control tuple $a(t) = q(t)$, $b(t) = c(t) = 1/4 - q(t)$,
  $e(t) = f(t) = 1/20 + q(t)/10$ with $q(t) = \frac{t}{100(1 + t)}$
  (`example5Map_not_hardyRogers_example5_tuple`), and in fact fails the Hardy--Rogers inequality
  for all admissible symmetric control tuples $e = f$ continuous at $0$ (a strengthening beyond
  `v2` Example 5.7, `example5Map_not_symmetric_hardyRogers`).
- Its second multivalued iterate $T^2$ (`Function.setValuedIter`, `example5Map_iterate_two`) is
  $h$-upper semicontinuous (`example5Map_iterate_two_isHUpperSemicontinuous`) and satisfies all
  hypotheses of Theorem 5.3 with $a(t) = q(t)$, $b(t) = c(t) = 1/4 - q(t)$,
  $e(t) = f(t) = 1/20 + q(t)/10$, nonincreasing ratio $\gamma(t) = \frac{9 + 8q(t)}{11 + 12q(t)}
  \le \gamma(0) = 9/11 < 1$, asymptotic failure $4 \limsup_{t \to 0^+} (c(t) + e(t)) = 6/5 > 1$
  (Remark 5.8), and $\mathrm{SFix}(T) = \mathrm{Fix}(T) = \{0\}$
  (`Function.strictMultivaluedFixedPoints`, `Function.multivaluedFixedPoints`,
  `example5Map_iterate_two_hardyRogers`).

## Main declarations

- `unitCubeDist`, `unitInterval_cubeDist_isBMetric_and_isComplete`.
- `unitHalf`, `unitQuarter`, `unitDivTwo`, `unitDivFour`.
- `example5Map`, `example5Map_isNonemptyClosedMap`, `example5Map_iterate_two`,
  `example5Map_isHUpperSemicontinuous`, `example5Map_iterate_two_isHUpperSemicontinuous`.
- `example5Map_not_hardyRogers_example5_tuple`, `example5Map_not_symmetric_hardyRogers`.
- `example5Map_iterate_two_hardyRogers`.

## Source correspondence

- `Adewinbi-Mewomo-04072026.tex`, Section 5
  (`arXiv:2608.13286v2`), Example 5.7 and Remark 5.8 (lines 1053--1235).
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_13286

section Example5

/-- Cubic snowflake distance $d(x, y) = |x - y|^3$ on $X = [0, 1]$. -/
noncomputable abbrev unitCubeDist (x y : Set.Icc (0 : ℝ) 1) : ℝ := BMetric.rpowDist 3 x y

/-- The snowflake $b$-metric $d(x, y) = |x - y|^3$ ($s = 4$) on $X = [0, 1]$ is complete. -/
theorem unitInterval_cubeDist_isBMetric_and_isComplete :
    BMetric.IsBMetric 4 unitCubeDist ∧ BMetric.IsComplete unitCubeDist := by
  refine ⟨BMetric.isBMetric_four_rpowDist_three.subtype (Set.Icc (0 : ℝ) 1),
    BMetric.isComplete_rpowDist_three.subtype BMetric.isBMetric_four_rpowDist_three ?_⟩
  change IsClosed[BMetric.inducedTopology _] _
  rw [BMetric.isBMetric_four_rpowDist_three.isClosed_inducedTopology_iff_seq]
  intro u x hu hconv
  have h0 : Tendsto (fun n ↦ |u n - x| ^ (3 : ℝ)) atTop (nhds 0) := by
    simpa [Real.dist_eq] using BMetric.convergesTo_iff.mp hconv
  refine Set.mem_Icc.mpr ⟨?_, ?_⟩
  · by_contra hx
    push Not at hx
    have hpos : 0 < (-x) ^ (3 : ℝ) := Real.rpow_pos_of_pos (by linarith) 3
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h0 ((-x) ^ (3 : ℝ)) hpos
    have hN0 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at hN0
    have hle : (-x) ^ (3 : ℝ) ≤ |u N - x| ^ (3 : ℝ) :=
      Real.rpow_le_rpow (by linarith)
        (by linarith [(Set.mem_Icc.mp (hu N)).1, le_abs_self (u N - x)]) (by norm_num)
    linarith
  · by_contra hx
    push Not at hx
    have hpos : 0 < (x - 1) ^ (3 : ℝ) := Real.rpow_pos_of_pos (by linarith) 3
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h0 ((x - 1) ^ (3 : ℝ)) hpos
    have hN0 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] at hN0
    have hle : (x - 1) ^ (3 : ℝ) ≤ |u N - x| ^ (3 : ℝ) :=
      Real.rpow_le_rpow (by linarith)
        (by linarith [(Set.mem_Icc.mp (hu N)).2, neg_le_abs (u N - x)]) (by norm_num)
    linarith

private lemma unitInterval_cubeDist_eq (x y : Set.Icc (0 : ℝ) 1) :
    unitCubeDist x y = |x.1 - y.1| ^ 3 := by
  change dist x.1 y.1 ^ (3 : ℝ) = |x.1 - y.1| ^ (3 : ℕ)
  rw [Real.dist_eq]
  exact Real.rpow_natCast |x.1 - y.1| 3

private lemma tendsto_val_of_convergesTo_unitCubeDist {u : ℕ → Set.Icc (0 : ℝ) 1}
    {x : Set.Icc (0 : ℝ) 1} (hu : BMetric.ConvergesTo unitCubeDist u x) :
    Tendsto (fun n ↦ (u n).1) atTop (nhds x.1) := by
  have hconv : Tendsto (fun n ↦ |(u n).1 - x.1| ^ 3) atTop (nhds 0) := by
    have h0 := BMetric.convergesTo_iff.mp hu
    simpa only [unitInterval_cubeDist_eq] using h0
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv (ε ^ 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hcube_lt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hcube_lt
  rw [Real.dist_eq]
  by_contra hge
  push Not at hge
  have hpow : ε ^ 3 ≤ |(u n).1 - x.1| ^ 3 := pow_le_pow_left₀ hε.le hge 3
  linarith

private def ex5Zero : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩

private def ex5One : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩

/-- Point $1/2 \in [0, 1]$. -/
noncomputable def unitHalf : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩

/-- Coordinate value of `unitHalf`. -/
@[simp]
lemma unitHalf_val : unitHalf.1 = 1 / 2 := rfl

/-- Point $1/4 \in [0, 1]$. -/
noncomputable def unitQuarter : Set.Icc (0 : ℝ) 1 := ⟨1 / 4, by norm_num⟩

/-- Coordinate value of `unitQuarter`. -/
@[simp]
lemma unitQuarter_val : unitQuarter.1 = 1 / 4 := rfl

/-- Scaling map $x \mapsto x/2$ on $[0, 1]$. -/
noncomputable def unitDivTwo (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨x.1 / 2, by constructor <;> linarith [x.2.1, x.2.2]⟩

/-- Coordinate value of `unitDivTwo`. -/
@[simp]
lemma unitDivTwo_val (x : Set.Icc (0 : ℝ) 1) : (unitDivTwo x).1 = x.1 / 2 := rfl

/-- Scaling map $x \mapsto x/4$ on $[0, 1]$. -/
noncomputable def unitDivFour (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨x.1 / 4, by constructor <;> linarith [x.2.1, x.2.2]⟩

/-- Coordinate value of `unitDivFour`. -/
@[simp]
lemma unitDivFour_val (x : Set.Icc (0 : ℝ) 1) : (unitDivFour x).1 = x.1 / 4 := rfl

/-- Multivalued mapping $T : [0, 1] \to \mathcal{C}([0, 1])$ defined by $T(x) = \{x/2\}$ for
$x \in [0, 1)$ and $T(1) = \{0, 1/2\}$. -/
noncomputable def example5Map (x : Set.Icc (0 : ℝ) 1) : Set (Set.Icc (0 : ℝ) 1) :=
  if x.1 < 1 then {unitDivTwo x} else {(⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1), unitHalf}

/-- Evaluation of `example5Map` for $x < 1$. -/
@[simp]
lemma example5Map_of_lt_one {x : Set.Icc (0 : ℝ) 1} (hx : x.1 < 1) :
    example5Map x = {unitDivTwo x} := by
  simp [example5Map, hx]

/-- Evaluation of `example5Map` at $x = 1$. -/
@[simp]
lemma example5Map_of_eq_one {x : Set.Icc (0 : ℝ) 1} (hx : x.1 = 1) :
    example5Map x = {(⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1), unitHalf} := by
  simp [example5Map, hx]

/-- `example5Map` takes nonempty closed values in $([0, 1], |x - y|^3)$. -/
theorem example5Map_isNonemptyClosedMap :
    IsNonemptyClosedMap unitCubeDist example5Map := by
  have hd := unitInterval_cubeDist_isBMetric_and_isComplete.1
  intro x
  unfold example5Map
  split_ifs
  · exact isNonemptyClosedSet_singleton hd _
  · exact isNonemptyClosedSet_pair hd _ _

/-- The second multivalued iterate $T^2$ (`Function.setValuedIter`) of `example5Map` sends
$x \in [0, 1)$ to $\{x/4\}$ and $1$ to $\{0, 1/4\}$. -/
theorem example5Map_iterate_two (x : Set.Icc (0 : ℝ) 1) :
    Function.setValuedIter example5Map 2 x =
      if x.1 < 1 then {unitDivFour x}
      else {(⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1), unitQuarter} := by
  have h2 : Function.setValuedIter example5Map 2 x = ⋃ a ∈ example5Map x, example5Map a := by
    rw [Function.setValuedIter_succ, Function.setValuedIter_one]
  rw [h2]
  by_cases hx : x.1 < 1
  · have hhalf : (unitDivTwo x).1 < 1 := by simp; linarith
    rw [example5Map_of_lt_one hx]
    simp only [hx, ↓reduceIte]
    ext w
    simp only [mem_iUnion, exists_prop, mem_singleton_iff, exists_eq_left]
    simp only [example5Map_of_lt_one hhalf, mem_singleton_iff, Subtype.ext_iff,
      unitDivTwo_val, unitDivFour_val]
    ring_nf
  · have h0 : ex5Zero.1 < 1 := by simp [ex5Zero]
    have hh : unitHalf.1 < 1 := by simp; norm_num
    have hx1 : x.1 = 1 := le_antisymm x.2.2 (le_of_not_gt hx)
    rw [example5Map_of_eq_one hx1]
    simp only [hx, ↓reduceIte]
    ext w
    simp only [mem_iUnion, exists_prop, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨a, rfl | rfl, hw⟩
      · simp only [example5Map, zero_lt_one, ↓reduceIte, mem_singleton_iff] at hw
        left
        ext
        simp [hw]
      · simp only [example5Map, hh, ↓reduceIte, mem_singleton_iff] at hw
        right
        ext
        simp only [hw, unitDivTwo_val, unitHalf_val, unitQuarter_val]
        norm_num
    · rintro (rfl | rfl)
      · refine ⟨ex5Zero, Or.inl rfl, ?_⟩
        rw [example5Map_of_lt_one h0, mem_singleton_iff, Subtype.ext_iff]
        simp [ex5Zero]
      · refine ⟨unitHalf, Or.inr rfl, ?_⟩
        rw [example5Map_of_lt_one hh, mem_singleton_iff, Subtype.ext_iff]
        simp
        norm_num

private lemma example5Map_iterate_two_isNonemptyClosedMap :
    IsNonemptyClosedMap unitCubeDist (Function.setValuedIter example5Map 2) := by
  have hd := unitInterval_cubeDist_isBMetric_and_isComplete.1
  intro x
  rw [example5Map_iterate_two]
  split_ifs
  · exact isNonemptyClosedSet_singleton hd _
  · exact isNonemptyClosedSet_pair hd _ _

/-- `example5Map` is $h$-upper semicontinuous on $([0, 1], |x - y|^3)$. -/
theorem example5Map_isHUpperSemicontinuous :
    IsHUpperSemicontinuous unitCubeDist example5Map := by
  have hd := unitInterval_cubeDist_isBMetric_and_isComplete.1
  intro x u hu
  have hconv : Tendsto (fun n ↦ |(u n).1 - x.1| ^ 3) atTop (nhds 0) := by
    have h0 := BMetric.convergesTo_iff.mp hu
    simpa only [unitInterval_cubeDist_eq] using h0
  have hub : Tendsto (fun n ↦ ENNReal.ofReal (|(u n).1 - x.1| ^ 3 / 8)) atTop (nhds 0) := by
    have hdiv : Tendsto (fun n ↦ |(u n).1 - x.1| ^ 3 / 8) atTop (nhds 0) := by
      simpa using hconv.div_const 8
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hdiv
  by_cases hx1 : x.1 < 1
  · have hu_tendsto := tendsto_val_of_convergesTo_unitCubeDist hu
    have hev_lt : ∀ᶠ n in atTop, (u n).1 < 1 := hu_tendsto.eventually (gt_mem_nhds hx1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
      (Eventually.of_forall fun _ ↦ zero_le) (hev_lt.mono fun n hun ↦ ?_)
    rw [directedExcessEDist_le_ofReal_iff hd (example5Map_isNonemptyClosedMap x).nonempty
      (by positivity)]
    intro a ha
    simp only [example5Map, hun, ↓reduceIte, mem_singleton_iff] at ha
    subst ha
    simp only [example5Map, hx1, ↓reduceIte, BMetric.ptSetDist_singleton, unitDivTwo,
      unitInterval_cubeDist_eq]
    have heq : |(u n).1 / 2 - x.1 / 2| ^ 3 = |(u n).1 - x.1| ^ 3 / 8 := by
      have habs : |(u n).1 / 2 - x.1 / 2| = |(u n).1 - x.1| / 2 := by
        rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [habs]
      ring
    rw [heq]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub
      (fun _ ↦ zero_le) (fun n ↦ ?_)
    have hx1_eq : x.1 = 1 := le_antisymm (Set.mem_Icc.mp x.2).2 (le_of_not_gt hx1)
    rw [directedExcessEDist_le_ofReal_iff hd (example5Map_isNonemptyClosedMap x).nonempty
      (by positivity)]
    intro a ha
    simp only [example5Map, hx1, ↓reduceIte] at ha ⊢
    by_cases hun : (u n).1 < 1
    · simp only [hun, ↓reduceIte, mem_singleton_iff] at ha
      subst ha
      rw [ptSetDist_pair hd]
      refine (min_le_right _ _).trans ?_
      simp only [unitDivTwo, unitHalf, unitInterval_cubeDist_eq, hx1_eq]
      have habs : |(u n).1 / 2 - 1 / 2| = |(u n).1 - 1| / 2 := by
        rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [habs]
      have heq : (|(u n).1 - 1| / 2) ^ 3 = |(u n).1 - 1| ^ 3 / 8 := by ring
      rw [heq]
    · simp only [hun, ↓reduceIte, mem_insert_iff, mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · calc BMetric.ptSetDist unitCubeDist ex5Zero ({ex5Zero, unitHalf} : Set (Set.Icc (0 : ℝ) 1))
            ≤ unitCubeDist ex5Zero ex5Zero := hd.ptSetDist_le_of_mem _ (by simp)
          _ ≤ |(u n).1 - x.1| ^ 3 / 8 := by
              simp only [unitInterval_cubeDist_eq, sub_self, abs_zero, ne_eq,
                OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
              positivity
      · calc BMetric.ptSetDist unitCubeDist unitHalf ({ex5Zero, unitHalf} : Set (Set.Icc (0 : ℝ) 1))
            ≤ unitCubeDist unitHalf unitHalf := hd.ptSetDist_le_of_mem _ (by simp)
          _ ≤ |(u n).1 - x.1| ^ 3 / 8 := by
              simp only [unitInterval_cubeDist_eq, sub_self, abs_zero, ne_eq,
                OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
              positivity

/-- The second iterate $T^2$ (`Function.setValuedIter`) of `example5Map` is $h$-upper
semicontinuous on $([0, 1], |x - y|^3)$. -/
theorem example5Map_iterate_two_isHUpperSemicontinuous :
    IsHUpperSemicontinuous unitCubeDist (Function.setValuedIter example5Map 2) := by
  have hd := unitInterval_cubeDist_isBMetric_and_isComplete.1
  intro x u hu
  have hconv : Tendsto (fun n ↦ |(u n).1 - x.1| ^ 3) atTop (nhds 0) := by
    have h0 := BMetric.convergesTo_iff.mp hu
    simpa only [unitInterval_cubeDist_eq] using h0
  have hub : Tendsto (fun n ↦ ENNReal.ofReal (|(u n).1 - x.1| ^ 3 / 64)) atTop (nhds 0) := by
    have hdiv : Tendsto (fun n ↦ |(u n).1 - x.1| ^ 3 / 64) atTop (nhds 0) := by
      simpa using hconv.div_const 64
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hdiv
  by_cases hx1 : x.1 < 1
  · have hu_tendsto := tendsto_val_of_convergesTo_unitCubeDist hu
    have hev_lt : ∀ᶠ n in atTop, (u n).1 < 1 := hu_tendsto.eventually (gt_mem_nhds hx1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
      (Eventually.of_forall fun _ ↦ zero_le) (hev_lt.mono fun n hun ↦ ?_)
    rw [directedExcessEDist_le_ofReal_iff hd
      (example5Map_iterate_two_isNonemptyClosedMap x).nonempty (by positivity)]
    intro a ha
    simp only [example5Map_iterate_two, hun, ↓reduceIte, mem_singleton_iff] at ha
    subst ha
    simp only [example5Map_iterate_two, hx1, ↓reduceIte, BMetric.ptSetDist_singleton, unitDivFour,
      unitInterval_cubeDist_eq]
    have heq : |(u n).1 / 4 - x.1 / 4| ^ 3 = |(u n).1 - x.1| ^ 3 / 64 := by
      have habs : |(u n).1 / 4 - x.1 / 4| = |(u n).1 - x.1| / 4 := by
        rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      rw [habs]
      ring
    rw [heq]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub
      (fun _ ↦ zero_le) (fun n ↦ ?_)
    have hx1_eq : x.1 = 1 := le_antisymm (Set.mem_Icc.mp x.2).2 (le_of_not_gt hx1)
    rw [directedExcessEDist_le_ofReal_iff hd
      (example5Map_iterate_two_isNonemptyClosedMap x).nonempty (by positivity)]
    intro a ha
    simp only [example5Map_iterate_two, hx1, ↓reduceIte] at ha ⊢
    by_cases hun : (u n).1 < 1
    · simp only [hun, ↓reduceIte, mem_singleton_iff] at ha
      subst ha
      rw [ptSetDist_pair hd]
      refine (min_le_right _ _).trans ?_
      simp only [unitDivFour, unitQuarter, unitInterval_cubeDist_eq, hx1_eq]
      have habs : |(u n).1 / 4 - 1 / 4| = |(u n).1 - 1| / 4 := by
        rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      rw [habs]
      have heq : (|(u n).1 - 1| / 4) ^ 3 = |(u n).1 - 1| ^ 3 / 64 := by ring
      rw [heq]
    · simp only [hun, ↓reduceIte, mem_insert_iff, mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · calc BMetric.ptSetDist unitCubeDist ex5Zero
              ({ex5Zero, unitQuarter} : Set (Set.Icc (0 : ℝ) 1))
            ≤ unitCubeDist ex5Zero ex5Zero := hd.ptSetDist_le_of_mem _ (by simp)
          _ ≤ |(u n).1 - x.1| ^ 3 / 64 := by
              simp only [unitInterval_cubeDist_eq, sub_self, abs_zero, ne_eq,
                OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
              positivity
      · calc BMetric.ptSetDist unitCubeDist unitQuarter
              ({ex5Zero, unitQuarter} : Set (Set.Icc (0 : ℝ) 1))
            ≤ unitCubeDist unitQuarter unitQuarter := hd.ptSetDist_le_of_mem _ (by simp)
          _ ≤ |(u n).1 - x.1| ^ 3 / 64 := by
              simp only [unitInterval_cubeDist_eq, sub_self, abs_zero, ne_eq,
                OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
              positivity

private lemma example5Coeffs_isHardyRogersCoeffs :
    let q : ℝ → ℝ := fun t ↦ t / (100 * (1 + t))
    IsHardyRogersCoeffs 4 q (fun t ↦ 1 / 4 - q t) (fun t ↦ 1 / 4 - q t)
      (fun t ↦ 1 / 20 + q t / 10) (fun t ↦ 1 / 20 + q t / 10) := by
  intro q t ht
  have hden : 0 < 100 * (1 + t) := by linarith
  have hq0 : 0 ≤ q t := div_nonneg ht hden.le
  have hq_lt : q t < 1 / 100 := by
    dsimp only [q]
    rw [div_lt_div_iff₀ hden (by norm_num)]
    linarith
  refine ⟨hq0, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, ?_⟩
  rw [min_self]
  linarith

/-- `example5Map` fails the Hardy--Rogers inequality for all admissible symmetric control
functions ($e = f$) that are continuous at $0$ (including all constant symmetric control tuples);
this strengthens the failure for the specific distance-dependent control tuple. -/
theorem example5Map_not_symmetric_hardyRogers :
    ¬ ∃ a b c e : ℝ → ℝ,
      IsHardyRogersCoeffs 4 a b c e e ∧
      ContinuousAt b 0 ∧ ContinuousAt c 0 ∧ ContinuousAt e 0 ∧
      hardyRogersInequality unitCubeDist a b c e e example5Map := by
  have hd := unitInterval_cubeDist_isBMetric_and_isComplete.1
  rintro ⟨a, b, c, e, hcoeff, hb_cont, hc_cont, he_cont, hineq⟩
  let u : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦ ⟨1 - 1 / ((n : ℝ) + 4), by
    have hn : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos : (0 : ℝ) < (n : ℝ) + 4 := by linarith
    refine Set.mem_Icc.mpr ⟨?_, ?_⟩
    · rw [sub_nonneg, div_le_one hpos]
      linarith
    · linarith [div_pos zero_lt_one hpos]⟩
  have h1_not : ¬ ex5One.1 < 1 := by simp [ex5One]
  let tseq : ℕ → ℝ := fun n ↦ (1 / ((n : ℝ) + 4)) ^ 3
  have ht_tendsto : Tendsto tseq atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 4)) atTop atTop :=
      tendsto_atTop_add_const_right atTop 4 tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 4))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp h1
    simpa [tseq, one_div] using h2.pow 3
  have hbound : ∀ n : ℕ,
      (((n : ℝ) + 3) / (2 * ((n : ℝ) + 4))) ^ 3 ≤
        tseq n + b (tseq n) * (1 / 8) +
          c (tseq n) * (((n : ℝ) + 3) / (2 * ((n : ℝ) + 4))) ^ 3 +
          e (tseq n) * (((n : ℝ) + 5) / (2 * ((n : ℝ) + 4))) ^ 3 +
          e (tseq n) * (((n : ℝ) + 2) / (2 * ((n : ℝ) + 4))) ^ 3 := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hu_lt : (u n).1 < 1 := by
      simp only [u, sub_lt_self_iff]
      exact div_pos zero_lt_one hn_pos
    have hdist_eq : unitCubeDist ex5One (u n) = tseq n := by
      rw [unitInterval_cubeDist_eq]
      simp only [tseq, ex5One, u, sub_sub_cancel, abs_of_pos (div_pos zero_lt_one hn_pos)]
    have ht0 : 0 ≤ tseq n := by positivity
    rcases hcoeff (tseq n) ht0 with ⟨ha0, ha1, hb0, _, hc0, _, he0, _, _, _, hsum⟩
    have hspec := hineq ex5One (u n)
    rw [hdist_eq, genHausdorffBDist_symm] at hspec
    simp only [example5Map, h1_not, hu_lt, ↓reduceIte,
      genHausdorffBDist_singleton_pair hd,
      ptSetDist_pair hd, BMetric.ptSetDist_singleton, unitInterval_cubeDist_eq,
      unitDivTwo_val] at hspec
    have hlhs :
        max (min (|(u n).1 / 2 - (0 : ℝ)| ^ 3) (|(u n).1 / 2 - unitHalf.1| ^ 3))
          (max (|(0 : ℝ) - (u n).1 / 2| ^ 3) (|unitHalf.1 - (u n).1 / 2| ^ 3)) =
        (((n : ℝ) + 3) / (2 * ((n : ℝ) + 4))) ^ 3 := by
      have ha : |(u n).1 / 2 - (0 : ℝ)| = ((n : ℝ) + 3) / (2 * ((n : ℝ) + 4)) := by
        simp only [u, sub_zero]
        have hpos1 : 0 < 1 - 1 / ((n : ℝ) + 4) := by
          rw [sub_pos, div_lt_one hn_pos]
          linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [abs_of_pos (by positivity)]
        field_simp [hn_pos.ne']
        ring
      have hb : |(u n).1 / 2 - unitHalf.1| = 1 / (2 * ((n : ℝ) + 4)) := by
        simp only [u, unitHalf_val]
        rw [abs_of_nonpos (by linarith [div_pos zero_lt_one hn_pos])]
        field_simp [hn_pos.ne']
        ring
      have hc : |(0 : ℝ) - (u n).1 / 2| = ((n : ℝ) + 3) / (2 * ((n : ℝ) + 4)) := by
        rw [abs_sub_comm, ha]
      have hd_eq : |unitHalf.1 - (u n).1 / 2| = 1 / (2 * ((n : ℝ) + 4)) := by
        rw [abs_sub_comm, hb]
      rw [ha, hb, hc, hd_eq]
      have hle : (1 / (2 * ((n : ℝ) + 4))) ^ 3 ≤
          (((n : ℝ) + 3) / (2 * ((n : ℝ) + 4))) ^ 3 := by
        gcongr
        linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [min_eq_right hle, max_eq_left hle, max_eq_right hle]
    have hD1 : min (|ex5One.1 - (0 : ℝ)| ^ 3) (|ex5One.1 - unitHalf.1| ^ 3) = 1 / 8 := by
      simp only [ex5One, unitHalf_val]
      norm_num
    have hD2 : |(u n).1 - (u n).1 / 2| ^ 3 = (((n : ℝ) + 3) / (2 * ((n : ℝ) + 4))) ^ 3 := by
      simp only [u]
      have hpos1 : 0 < 1 - 1 / ((n : ℝ) + 4) := by
        rw [sub_pos, div_lt_one hn_pos]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [abs_of_pos (by linarith)]
      congr 1
      field_simp [hn_pos.ne']
      ring
    have hD3 : |ex5One.1 - (u n).1 / 2| ^ 3 =
        (((n : ℝ) + 5) / (2 * ((n : ℝ) + 4))) ^ 3 := by
      simp only [ex5One, u]
      rw [abs_of_pos (by linarith [div_pos zero_lt_one hn_pos])]
      congr 1
      field_simp [hn_pos.ne']
      ring
    have hD4 : min (|(u n).1 - (0 : ℝ)| ^ 3) (|(u n).1 - unitHalf.1| ^ 3) ≤
        (((n : ℝ) + 2) / (2 * ((n : ℝ) + 4))) ^ 3 := by
      refine (min_le_right _ _).trans ?_
      simp only [u, unitHalf_val]
      have hpos2 : 0 ≤ 1 - 1 / ((n : ℝ) + 4) - 1 / 2 := by
        have : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num)
          (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
      rw [abs_of_nonneg hpos2]
      have heq4 : 1 - 1 / ((n : ℝ) + 4) - 1 / 2 = ((n : ℝ) + 2) / (2 * ((n : ℝ) + 4)) := by
        field_simp [hn_pos.ne']
        ring
      rw [heq4]
    rw [hlhs, hD1, hD2, hD3] at hspec
    have hrhs_nn : 0 ≤ a (tseq n) * tseq n + b (tseq n) * (1 / 8) +
        c (tseq n) * (((n : ℝ) + 3) / (2 * ((n : ℝ) + 4))) ^ 3 +
        e (tseq n) * (((n : ℝ) + 5) / (2 * ((n : ℝ) + 4))) ^ 3 +
        e (tseq n) * min (|(u n).1 - (0 : ℝ)| ^ 3) (|(u n).1 - unitHalf.1| ^ 3) := by
      have : 0 ≤ (((n : ℝ) + 3) / (2 * ((n : ℝ) + 4))) ^ 3 := by positivity
      have : 0 ≤ (((n : ℝ) + 5) / (2 * ((n : ℝ) + 4))) ^ 3 := by positivity
      have : 0 ≤ min (|(u n).1 - (0 : ℝ)| ^ 3) (|(u n).1 - unitHalf.1| ^ 3) := by positivity
      nlinarith
    have hreal := (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hspec
    nlinarith
  have hlim_ratio : ∀ k : ℝ,
      Tendsto (fun n : ℕ ↦ (((n : ℝ) + k) / (2 * ((n : ℝ) + 4))) ^ 3) atTop (nhds (1 / 8)) := by
    intro k
    have hrat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + k) / (2 * ((n : ℝ) + 4))) atTop (nhds (1 / 2)) := by
      have hrew : (fun n : ℕ ↦ ((n : ℝ) + k) / (2 * ((n : ℝ) + 4))) =
          fun n : ℕ ↦ 1 / 2 + (k - 4) * (2 * ((n : ℝ) + 4))⁻¹ := by
        ext n
        have hn_pos : (0 : ℝ) < (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        field_simp [hn_pos.ne']
        ring
      rw [hrew]
      have ha : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 4)) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num)
          (tendsto_atTop_add_const_right atTop 4 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp ha).const_mul (k - 4))
    have hpow := hrat.pow 3
    convert hpow using 2
    norm_num
  have hlim_r : Tendsto
      (fun n : ℕ ↦ tseq n + b (tseq n) * (1 / 8) +
        c (tseq n) * (((n : ℝ) + 3) / (2 * ((n : ℝ) + 4))) ^ 3 +
        e (tseq n) * (((n : ℝ) + 5) / (2 * ((n : ℝ) + 4))) ^ 3 +
        e (tseq n) * (((n : ℝ) + 2) / (2 * ((n : ℝ) + 4))) ^ 3)
      atTop (nhds (0 + b 0 * (1 / 8) + c 0 * (1 / 8) + e 0 * (1 / 8) + e 0 * (1 / 8))) := by
    have hb_lim : Tendsto (fun n ↦ b (tseq n)) atTop (nhds (b 0)) := hb_cont.tendsto.comp ht_tendsto
    have hc_lim : Tendsto (fun n ↦ c (tseq n)) atTop (nhds (c 0)) := hc_cont.tendsto.comp ht_tendsto
    have he_lim : Tendsto (fun n ↦ e (tseq n)) atTop (nhds (e 0)) := he_cont.tendsto.comp ht_tendsto
    exact (((ht_tendsto.add (hb_lim.mul tendsto_const_nhds)).add
      (hc_lim.mul (hlim_ratio 3))).add (he_lim.mul (hlim_ratio 5))).add
      (he_lim.mul (hlim_ratio 2))
  have hfinal := le_of_tendsto_of_tendsto (hlim_ratio 3) hlim_r (Eventually.of_forall hbound)
  rcases hcoeff 0 le_rfl with ⟨ha0, _, _, _, _, _, he0, _, _, _, hsum0⟩
  rw [min_self] at hsum0
  linarith

private lemma example5_q_continuousAt_zero :
    ContinuousAt (fun t : ℝ ↦ t / (100 * (1 + t))) 0 := by
  have hden : ContinuousAt (fun t : ℝ ↦ (100 : ℝ) * (1 + t)) 0 :=
    continuousAt_const.mul (continuousAt_const.add continuousAt_id)
  exact continuousAt_id.div hden (by norm_num)

/-- `example5Map` fails the Hardy--Rogers inequality for the explicit distance-dependent control
tuple $a(t) = q(t)$, $b(t) = c(t) = 1/4 - q(t)$, $e(t) = f(t) = 1/20 + q(t)/10$ with
$q(t) = \frac{t}{100(1 + t)}$, since along $(x, y) = (1, 1 - \varepsilon)$ as
$\varepsilon \to 0^+$ the right-hand side approaches $3/40 < 1/8 = \lim H(T(1), T(1 -
\varepsilon))$.
-/
theorem example5Map_not_hardyRogers_example5_tuple :
    let q : ℝ → ℝ := fun t ↦ t / (100 * (1 + t))
    let a : ℝ → ℝ := q
    let b : ℝ → ℝ := fun t ↦ 1 / 4 - q t
    let c : ℝ → ℝ := fun t ↦ 1 / 4 - q t
    let e : ℝ → ℝ := fun t ↦ 1 / 20 + q t / 10
    let f : ℝ → ℝ := fun t ↦ 1 / 20 + q t / 10
    ¬ hardyRogersInequality unitCubeDist a b c e f example5Map := by
  intro q a b c e f hineq
  have hq_cont : ContinuousAt q 0 := example5_q_continuousAt_zero
  have hb_cont : ContinuousAt b 0 := continuousAt_const.sub hq_cont
  have he_cont : ContinuousAt e 0 := continuousAt_const.add (hq_cont.div_const 10)
  exact example5Map_not_symmetric_hardyRogers
    ⟨a, b, c, e, example5Coeffs_isHardyRogersCoeffs, hb_cont, hb_cont, he_cont, hineq⟩

/-- The second iterate $T^2$ (`Function.setValuedIter`) of `example5Map` is a Hardy--Rogers
mapping on $([0, 1], |x - y|^3)$ ($s = 4$) with $a(t) = q(t)$, $b(t) = c(t) = 1/4 - q(t)$,
$e(t) = f(t) = 1/20 + q(t)/10$ ($q(t) = \frac{t}{100(1 + t)}$), nonincreasing step-contraction
ratio $\gamma(t) \le \gamma(0) = 9/11 < 1$, asymptotic failure
$4 \limsup_{t \to 0^+} (c(t) + e(t)) = 6/5 > 1$, and $\mathrm{SFix}(T) = \mathrm{Fix}(T) = \{0\}$
(`Function.strictMultivaluedFixedPoints`, `Function.multivaluedFixedPoints`). -/
theorem example5Map_iterate_two_hardyRogers :
    let q : ℝ → ℝ := fun t ↦ t / (100 * (1 + t))
    let a : ℝ → ℝ := q
    let b : ℝ → ℝ := fun t ↦ 1 / 4 - q t
    let c : ℝ → ℝ := fun t ↦ 1 / 4 - q t
    let e : ℝ → ℝ := fun t ↦ 1 / 20 + q t / 10
    let f : ℝ → ℝ := fun t ↦ 1 / 20 + q t / 10
    IsHardyRogersTypeWith 4 unitCubeDist a b c e f (Function.setValuedIter example5Map 2) ∧
      (∀ t ≥ 0, hardyRogersRatio 4 a b c e f t ≤ 9 / 11) ∧
      hardyRogersRatio 4 a b c e f 0 = 9 / 11 ∧
      AntitoneOn (hardyRogersRatio 4 a b c e f) (Set.Ici 0) ∧
      1 < 4 * limsup (fun t ↦ c t + e t) (𝓝[>] 0) ∧
      (Function.strictMultivaluedFixedPoints example5Map =
          {(⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)} ∧
        Function.multivaluedFixedPoints example5Map =
          {(⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)}) := by
  intro q a b c e f
  have hd := unitInterval_cubeDist_isBMetric_and_isComplete.1
  have hT2_closed := example5Map_iterate_two_isNonemptyClosedMap
  have hcoeff : IsHardyRogersCoeffs 4 a b c e f := example5Coeffs_isHardyRogersCoeffs
  have hq_bounds : ∀ t ≥ 0, 0 ≤ q t ∧ q t < 1 / 100 := by
    intro t ht
    have hden : 0 < 100 * (1 + t) := by linarith
    refine ⟨div_nonneg ht hden.le, ?_⟩
    dsimp only [q]
    rw [div_lt_div_iff₀ hden (by norm_num)]
    linarith
  have hineq :
      hardyRogersInequality unitCubeDist a b c e f (Function.setValuedIter example5Map 2) := by
    intro x y
    have hx0 : 0 ≤ x.1 := (Set.mem_Icc.mp x.2).1
    have hx1 : x.1 ≤ 1 := (Set.mem_Icc.mp x.2).2
    have hy0 : 0 ≤ y.1 := (Set.mem_Icc.mp y.2).1
    have hy1 : y.1 ≤ 1 := (Set.mem_Icc.mp y.2).2
    have hqxy := hq_bounds (|x.1 - y.1| ^ 3) (by positivity)
    have hb_gt : 1 / 5 < b (|x.1 - y.1| ^ 3) := by dsimp only [b]; linarith [hqxy.2]
    have hc_gt : 1 / 5 < c (|x.1 - y.1| ^ 3) := by dsimp only [c]; linarith [hqxy.2]
    have ha_nn : 0 ≤ a (|x.1 - y.1| ^ 3) := hqxy.1
    have he_nn : 0 ≤ e (|x.1 - y.1| ^ 3) := by dsimp only [e]; linarith [hqxy.1]
    have hf_nn : 0 ≤ f (|x.1 - y.1| ^ 3) := by dsimp only [f]; linarith [hqxy.1]
    by_cases hx : x.1 < 1 <;> by_cases hy : y.1 < 1
    · simp only [example5Map_iterate_two, hx, hy, ↓reduceIte,
        genHausdorffBDist_singleton hd, BMetric.ptSetDist_singleton, unitInterval_cubeDist_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [unitDivFour_val]
      have hdiff_eq : |x.1 / 4 - y.1 / 4| ^ 3 = |x.1 - y.1| ^ 3 / 64 := by
        have habs : |x.1 / 4 - y.1 / 4| = |x.1 - y.1| / 4 := by
          rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        rw [habs]
        ring
      rw [hdiff_eq]
      have habs_le : |x.1 - y.1| ≤ max x.1 y.1 := by
        rw [abs_sub_le_iff]
        constructor <;> linarith [le_max_left x.1 y.1, le_max_right x.1 y.1]
      have hcube : |x.1 - y.1| ^ 3 ≤ x.1 ^ 3 + y.1 ^ 3 := by
        have h1 : |x.1 - y.1| ^ 3 ≤ (max x.1 y.1) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) habs_le 3
        have h2 : (max x.1 y.1) ^ 3 ≤ x.1 ^ 3 + y.1 ^ 3 := by
          rcases le_total x.1 y.1 with hxy | hyx
          · rw [max_eq_right hxy]
            nlinarith [sq_nonneg x.1]
          · rw [max_eq_left hyx]
            nlinarith [sq_nonneg y.1]
        linarith
      have hD1 : |x.1 - x.1 / 4| ^ 3 = (3 / 4 * x.1) ^ 3 := by
        rw [abs_of_nonneg (by linarith)]
        ring
      have hD2 : |y.1 - y.1 / 4| ^ 3 = (3 / 4 * y.1) ^ 3 := by
        rw [abs_of_nonneg (by linarith)]
        ring
      rw [hD1, hD2]
      have hx3 : x.1 ^ 3 / 64 ≤ b (|x.1 - y.1| ^ 3) * (3 / 4 * x.1) ^ 3 := by
        have h0 : 0 ≤ (3 / 4 * x.1) ^ 3 := by positivity
        nlinarith [sq_nonneg x.1]
      have hy3 : y.1 ^ 3 / 64 ≤ c (|x.1 - y.1| ^ 3) * (3 / 4 * y.1) ^ 3 := by
        have h0 : 0 ≤ (3 / 4 * y.1) ^ 3 := by positivity
        nlinarith [sq_nonneg y.1]
      have hrest_nn : 0 ≤ a (|x.1 - y.1| ^ 3) * |x.1 - y.1| ^ 3 +
          e (|x.1 - y.1| ^ 3) * |x.1 - y.1 / 4| ^ 3 +
          f (|x.1 - y.1| ^ 3) * |y.1 - x.1 / 4| ^ 3 := by
        positivity
      linarith
    · have hy_eq1 : y.1 = 1 := le_antisymm hy1 (le_of_not_gt hy)
      simp only [example5Map_iterate_two, hx, hy, ↓reduceIte,
        genHausdorffBDist_singleton_pair hd,
        BMetric.ptSetDist_singleton, ptSetDist_pair hd, unitInterval_cubeDist_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [unitDivFour_val, unitQuarter_val, hy_eq1]
      have hmin1 : min (|(1 : ℝ) - 0| ^ 3) (|(1 : ℝ) - 1 / 4| ^ 3) = 27 / 64 := by norm_num
      rw [hmin1]
      have hlhs :
          max (min (|x.1 / 4 - 0| ^ 3) (|x.1 / 4 - 1 / 4| ^ 3))
            (max (|0 - x.1 / 4| ^ 3) (|1 / 4 - x.1 / 4| ^ 3)) ≤ 1 / 64 := by
        have h0 : |x.1 / 4 - 0| ^ 3 ≤ 1 / 64 := by
          rw [sub_zero, abs_of_nonneg (by linarith)]
          nlinarith [sq_nonneg x.1]
        have h1 : |0 - x.1 / 4| ^ 3 ≤ 1 / 64 := by
          rw [abs_of_nonpos (by linarith)]
          nlinarith [sq_nonneg x.1]
        have h2 : |1 / 4 - x.1 / 4| ^ 3 ≤ 1 / 64 := by
          rw [abs_of_nonneg (by linarith)]
          nlinarith [sq_nonneg (1 - x.1)]
        exact max_le ((min_le_left _ _).trans h0) (max_le h1 h2)
      refine hlhs.trans ?_
      rw [hy_eq1] at hc_gt hb_gt ha_nn he_nn hf_nn
      have hrest_nn : 0 ≤ a (|x.1 - 1| ^ 3) * |x.1 - 1| ^ 3 +
          b (|x.1 - 1| ^ 3) * |x.1 - x.1 / 4| ^ 3 +
          e (|x.1 - 1| ^ 3) * min (|x.1 - 0| ^ 3) (|x.1 - 1 / 4| ^ 3) +
          f (|x.1 - 1| ^ 3) * |1 - x.1 / 4| ^ 3 := by
        have : 0 ≤ b (|x.1 - 1| ^ 3) := by linarith
        have : 0 ≤ min (|x.1 - (0 : ℝ)| ^ 3) (|x.1 - 1 / 4| ^ 3) := by positivity
        positivity
      linarith
    · have hx_eq1 : x.1 = 1 := le_antisymm hx1 (le_of_not_gt hx)
      rw [genHausdorffBDist_symm]
      simp only [example5Map_iterate_two, hx, hy, ↓reduceIte,
        genHausdorffBDist_singleton_pair hd,
        BMetric.ptSetDist_singleton, ptSetDist_pair hd, unitInterval_cubeDist_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [unitDivFour_val, unitQuarter_val, hx_eq1]
      have hmin1 : min (|(1 : ℝ) - 0| ^ 3) (|(1 : ℝ) - 1 / 4| ^ 3) = 27 / 64 := by norm_num
      rw [hmin1]
      have hlhs :
          max (min (|y.1 / 4 - 0| ^ 3) (|y.1 / 4 - 1 / 4| ^ 3))
            (max (|0 - y.1 / 4| ^ 3) (|1 / 4 - y.1 / 4| ^ 3)) ≤ 1 / 64 := by
        have h0 : |y.1 / 4 - 0| ^ 3 ≤ 1 / 64 := by
          rw [sub_zero, abs_of_nonneg (by linarith)]
          nlinarith [sq_nonneg y.1]
        have h1 : |0 - y.1 / 4| ^ 3 ≤ 1 / 64 := by
          rw [abs_of_nonpos (by linarith)]
          nlinarith [sq_nonneg y.1]
        have h2 : |1 / 4 - y.1 / 4| ^ 3 ≤ 1 / 64 := by
          rw [abs_of_nonneg (by linarith)]
          nlinarith [sq_nonneg (1 - y.1)]
        exact max_le ((min_le_left _ _).trans h0) (max_le h1 h2)
      refine hlhs.trans ?_
      rw [hx_eq1] at hc_gt hb_gt ha_nn he_nn hf_nn
      have hrest_nn : 0 ≤ a (|1 - y.1| ^ 3) * |1 - y.1| ^ 3 +
          c (|1 - y.1| ^ 3) * |y.1 - y.1 / 4| ^ 3 +
          e (|1 - y.1| ^ 3) * |1 - y.1 / 4| ^ 3 +
          f (|1 - y.1| ^ 3) * min (|y.1 - 0| ^ 3) (|y.1 - 1 / 4| ^ 3) := by
        have : 0 ≤ c (|1 - y.1| ^ 3) := by linarith
        have : 0 ≤ min (|y.1 - (0 : ℝ)| ^ 3) (|y.1 - 1 / 4| ^ 3) := by positivity
        positivity
      linarith
    · have hx_eq1 : x.1 = 1 := le_antisymm hx1 (le_of_not_gt hx)
      have hy_eq1 : y.1 = 1 := le_antisymm hy1 (le_of_not_gt hy)
      have hxy : x = y := Subtype.ext (hx_eq1.trans hy_eq1.symm)
      subst hxy
      rw [genHausdorffBDist_self hd]
      exact zero_le
  have hHR2 :
      IsHardyRogersTypeWith 4 unitCubeDist a b c e f (Function.setValuedIter example5Map 2) :=
    ⟨hT2_closed, hcoeff, hineq⟩
  have hratio_eq : ∀ t ≥ 0, hardyRogersRatio 4 a b c e f t = (9 + 8 * q t) / (11 + 12 * q t) := by
    intro t ht
    have hq0 : 0 ≤ q t := (hq_bounds t ht).1
    rw [hardyRogersRatio_def]
    dsimp only [a, b, c, e, f]
    simp only [le_rfl, ↓reduceIte]
    have hden1 : 1 - (1 / 4 - q t) - 4 * (1 / 20 + q t / 10) ≠ 0 := by linarith
    have hden2 : 11 + 12 * q t ≠ 0 := by linarith
    rw [div_eq_div_iff hden1 hden2]
    ring
  have hratio0 : hardyRogersRatio 4 a b c e f 0 = 9 / 11 := by
    rw [hratio_eq 0 le_rfl]
    simp [q]
  have hanti : AntitoneOn (hardyRogersRatio 4 a b c e f) (Set.Ici 0) := by
    intro t₁ ht₁ t₂ ht₂ hle
    have ht1 : 0 ≤ t₁ := ht₁
    have ht2 : 0 ≤ t₂ := ht₂
    rw [hratio_eq t₁ ht1, hratio_eq t₂ ht2]
    have hq1 : 0 ≤ q t₁ := (hq_bounds t₁ ht1).1
    have hq2 : 0 ≤ q t₂ := (hq_bounds t₂ ht2).1
    have hq_mono : q t₁ ≤ q t₂ := by
      dsimp only [q]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hratio_le : ∀ t ≥ 0, hardyRogersRatio 4 a b c e f t ≤ 9 / 11 := by
    intro t ht
    rw [← hratio0]
    exact hanti (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
  have hce_limsup : 1 < 4 * limsup (fun t ↦ c t + e t) (𝓝[>] 0) := by
    have hce_cont : ContinuousAt (fun t ↦ c t + e t) 0 :=
      (continuousAt_const.sub example5_q_continuousAt_zero).add
        (continuousAt_const.add (example5_q_continuousAt_zero.div_const 10))
    have hce_tendsto : Tendsto (fun t ↦ c t + e t) (𝓝[>] 0) (nhds (3 / 10)) := by
      have h0 : c 0 + e 0 = 3 / 10 := by
        dsimp only [c, e, q]
        norm_num
      rw [← h0]
      exact hce_cont.tendsto.mono_left nhdsWithin_le_nhds
    rw [hce_tendsto.limsup_eq]
    norm_num
  have hz0 : Function.IsStrictMultivaluedFixedPt example5Map ex5Zero := by
    rw [Function.isStrictMultivaluedFixedPt_iff,
      example5Map_of_lt_one (by simp [ex5Zero] : ex5Zero.1 < 1)]
    congr 1
    ext
    simp [ex5Zero]
  have hsfix := strictFixedPtSet_eq_fixedPtSet_of_iterate_of_sfix hd (by norm_num : 1 ≤ 2) hHR2
    (fun t ht ↦ by
      have hq_lt := (hq_bounds t ht).2
      dsimp only [a, e, f]
      linarith) hz0
  exact ⟨hHR2, hratio_le, hratio0, hanti, hce_limsup, hsfix⟩

end Example5

end Papers.arxiv_2608_13286
