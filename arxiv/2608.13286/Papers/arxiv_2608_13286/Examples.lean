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

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2608_13286.StrictAndIterate

import Mathlib.Tactic

/-!
# Worked Examples Illustrating Hardy--Rogers Multivalued Fixed-Point Theorems

This module formalizes Examples 4.6 and 4.8 (together with Remarks 4.7 and 4.9) from Section 4 of
Adewinbi and Mewomo (`arXiv:2608.13286v2`) under standard Lean axioms:

1. **Example 4.6 and Remark 4.7**: `example1Map` on $([0, 1], |x - y|^2)$
   ($s = 2$) is $h$-upper semicontinuous (`example1Map_isHUpperSemicontinuous`), not
   Hausdorff-continuous (`example1Map_not_isHContinuous`), satisfies the Hardy--Rogers inequality
   with constants $a = 0, b = 1/10, c = 1/20, e = 1/4, f = 1/5$ and contraction ratio
   $\gamma = 9/10$ (`example1Map_hardyRogers`), violates the stricter bounds of Chaib et al.
   (2026) and Li--Lu (2025), and satisfies $\mathrm{SFix}(T) = \mathrm{Fix}(T) = \{0\}$
   (`example1Map_strictFixedPtSet`).
2. **Example 4.8 and Remark 4.9**: `example2Map`
   on $([0, \infty), |x - y|^2)$ ($s = 2$) defined via the disjoint dense rational and irrational
   subsets $M_1 = \mathbb{Q} \cap [0, \infty)$ (`example2SetM1`) and
   $M_2 = [0, \infty) \setminus \mathbb{Q}$ (`example2SetM2`) is not $h$-upper semicontinuous
   (`example2Map_not_isHUpperSemicontinuous`), satisfies conditions (b) and (c) of Theorem 3.2 and
   the Hardy--Rogers inequality with $a = 1/20, b = 1/10, c = 1/40, e = 1/4, f = 1/5$ and
   contraction ratio $\gamma = 19/20$ while violating the stricter bounds of Chaib et al. (2026)
   and Li--Lu (2025) (`example2Map_hardyRogers`), and satisfies
   $\mathrm{SFix}(T) = \mathrm{Fix}(T) = \{0\}$ (`example2Map_strictFixedPtSet`).

## Main declarations

- `UnitInterval`, `unitSqDist`, `unitZero`, `unitOne`, `unitThird`, `unitDivThree`,
  `unitInterval_sqDist_isBMetric_and_isComplete`.
- `example1Map`, `example1Map_isNonemptyClosedMap`, `example1Map_not_isHContinuous`,
  `example1Map_isHUpperSemicontinuous`, `example1Map_hardyRogers`, `example1Map_strictFixedPtSet`.
- `NonnegReal`, `nonnegSqDist`, `nonnegReal_sqDist_isBMetric_and_isComplete`, `example2SetM1`,
  `example2SetM2`, `example2SetM1_disjoint_example2SetM2`, `example2SetM1_dense`.
- `example2Map`, `example2Map_isNonemptyClosedMap`, `example2Map_not_isHUpperSemicontinuous`,
  `example2Map_hardyRogers`, `example2Map_strictFixedPtSet`.

## Source correspondence

- `Adewinbi-Mewomo-04072026.tex`, Section 4
  (`arXiv:2608.13286v2`):
  - Example 4.6 and Remark 4.7: `example1Map`,
    `example1Map_isNonemptyClosedMap`, `example1Map_not_isHContinuous`,
    `example1Map_isHUpperSemicontinuous`, `example1Map_hardyRogers`,
    `example1Map_strictFixedPtSet`.
  - Example 4.8 and Remark 4.9:
    `example2SetM1`, `example2SetM2`, `example2SetM1_disjoint_example2SetM2`,
    `example2SetM1_dense`, `example2Map`, `example2Map_isNonemptyClosedMap`,
    `example2Map_not_isHUpperSemicontinuous`, `example2Map_hardyRogers`,
    `example2Map_strictFixedPtSet`.
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_13286

section Example1

/-- Unit interval carrier $X = [0, 1] \subseteq \mathbb{R}$. -/
abbrev UnitInterval := Set.Icc (0 : ℝ) 1

/-- Squared Euclidean distance on $X = [0, 1]$. -/
abbrev unitSqDist : UnitInterval → UnitInterval → ℝ := fun x y ↦ BMetric.sqDist x.1 y.1

/-- Endpoint $0 \in [0, 1]$. -/
def unitZero : UnitInterval := ⟨0, by norm_num⟩

/-- Coordinate value of `unitZero`. -/
@[simp]
lemma unitZero_val : unitZero.1 = 0 := rfl

/-- Endpoint $1 \in [0, 1]$. -/
def unitOne : UnitInterval := ⟨1, by norm_num⟩

/-- Coordinate value of `unitOne`. -/
@[simp]
lemma unitOne_val : unitOne.1 = 1 := rfl

/-- Point $1/3 \in [0, 1]$. -/
noncomputable def unitThird : UnitInterval := ⟨1 / 3, by norm_num⟩

/-- Scaling map $x \mapsto x/3$ on $[0, 1]$. -/
noncomputable def unitDivThree (x : UnitInterval) : UnitInterval :=
  ⟨x.1 / 3, Set.mem_Icc.mpr ⟨by linarith [(Set.mem_Icc.mp x.2).1],
    by linarith [(Set.mem_Icc.mp x.2).2]⟩⟩

/-- The $b$-metric $d(x, y) = |x - y|^2$ ($s = 2$) on $X = [0, 1]$ is complete. -/
theorem unitInterval_sqDist_isBMetric_and_isComplete :
    BMetric.IsBMetric 2 unitSqDist ∧ BMetric.IsComplete unitSqDist :=
  ⟨BMetric.isBMetric_two_sqDist.subtype UnitInterval, BMetric.isComplete_Icc_sqDist⟩

/-- Multivalued mapping $T : [0, 1] \to \mathcal{C}([0, 1])$ defined by $T(x) = \{x/3\}$ for
$x \in [0, 1)$ and $T(1) = \{0, 1/3\}$. -/
noncomputable def example1Map (x : UnitInterval) : Set UnitInterval :=
  if x.1 < 1 then {unitDivThree x} else {unitZero, unitThird}

/-- `example1Map` takes nonempty closed values in $([0, 1], |x - y|^2)$. -/
theorem example1Map_isNonemptyClosedMap :
    IsNonemptyClosedMap unitSqDist example1Map := by
  intro x
  unfold example1Map
  split_ifs
  · exact isNonemptyClosedSet_singleton (BMetric.isBMetric_two_sqDist.subtype UnitInterval) _
  · exact isNonemptyClosedSet_pair (BMetric.isBMetric_two_sqDist.subtype UnitInterval) _ _

/-- `example1Map` is not continuous with respect to the Hausdorff $b$-metric at $x = 1$,
witnessed by $x_n = 1 - \frac{1}{n + 2}$ where $H(Tx_n, T1) \to \frac{1}{9} \ne 0$. -/
theorem example1Map_not_isHContinuous :
    ¬ IsHContinuous unitSqDist example1Map := by
  intro hcont
  let u : ℕ → UnitInterval := fun n ↦ ⟨1 - 1 / ((n : ℝ) + 2), by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
    refine Set.mem_Icc.mpr ⟨?_, ?_⟩
    · rw [sub_nonneg, div_le_one hpos]
      linarith
    · linarith [div_pos zero_lt_one hpos]⟩
  have hconv : BMetric.ConvergesTo unitSqDist u unitOne := by
    rw [BMetric.convergesTo_iff]
    have hlim : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 2) ^ 2)⁻¹) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)) atTop atTop :=
        tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num)).comp h1
      exact tendsto_inv_atTop_zero.comp h2
    refine hlim.congr fun n ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    simp only [unitSqDist, BMetric.sqDist_def, u, unitOne]
    field_simp [hn_pos.ne']
    ring
  have hH : Tendsto
      (fun n ↦ genHausdorffBDist unitSqDist (example1Map (u n)) (example1Map unitOne))
      atTop (nhds 0) :=
    hcont unitOne u hconv
  have hval : ∀ n : ℕ,
      genHausdorffBDist unitSqDist (example1Map (u n)) (example1Map unitOne) =
      ENNReal.ofReal ((((n : ℝ) + 1) / (3 * ((n : ℝ) + 2))) ^ 2) := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hu_lt : (u n).1 < 1 := by
      simp only [u, sub_lt_self_iff]
      exact div_pos zero_lt_one hn_pos
    have h1_not : ¬ unitOne.1 < 1 := by simp [unitOne]
    simp only [example1Map, hu_lt, h1_not, ↓reduceIte]
    rw [genHausdorffBDist_singleton_pair (BMetric.isBMetric_two_sqDist.subtype UnitInterval)]
    congr 1
    simp only [u, unitDivThree, unitZero, unitThird, BMetric.sqDist_def]
    have h1 : ((1 - 1 / ((n : ℝ) + 2)) / 3 - 0) ^ 2 =
        (((n : ℝ) + 1) / (3 * ((n : ℝ) + 2))) ^ 2 := by
      field_simp [hn_pos.ne']
      ring
    have h2 : ((1 - 1 / ((n : ℝ) + 2)) / 3 - 1 / 3) ^ 2 =
        (1 / (3 * ((n : ℝ) + 2))) ^ 2 := by
      field_simp [hn_pos.ne']
      ring
    have h1' : (0 - (1 - 1 / ((n : ℝ) + 2)) / 3) ^ 2 =
        (((n : ℝ) + 1) / (3 * ((n : ℝ) + 2))) ^ 2 := by
      field_simp [hn_pos.ne']
      ring
    have h2' : (1 / 3 - (1 - 1 / ((n : ℝ) + 2)) / 3) ^ 2 =
        (1 / (3 * ((n : ℝ) + 2))) ^ 2 := by
      field_simp [hn_pos.ne']
      ring
    rw [h1, h2, h1', h2']
    have hle1 : (1 / (3 * ((n : ℝ) + 2))) ^ 2 ≤
        (((n : ℝ) + 1) / (3 * ((n : ℝ) + 2))) ^ 2 := by
      gcongr
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [min_eq_right hle1, max_eq_left hle1, max_eq_right hle1]
  have hlim2 : Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal ((((n : ℝ) + 1) / (3 * ((n : ℝ) + 2))) ^ 2))
      atTop (nhds (ENNReal.ofReal (1 / 9))) := by
    refine (ENNReal.continuous_ofReal.tendsto (1 / 9)).comp ?_
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (3 * ((n : ℝ) + 2))) atTop (nhds (1 / 3)) := by
      have hrew : (fun n : ℕ ↦ ((n : ℝ) + 1) / (3 * ((n : ℝ) + 2))) =
          fun n : ℕ ↦ 1 / 3 - (3 * ((n : ℝ) + 2))⁻¹ := by
        ext n
        have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        field_simp [hn_pos.ne']
        ring
      rw [hrew]
      have ha : Tendsto (fun n : ℕ ↦ 3 * ((n : ℝ) + 2)) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num)
          (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp ha)
    have hsq : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) / (3 * ((n : ℝ) + 2))) ^ 2)
        atTop (nhds ((1 / 3 : ℝ) ^ 2)) := h1.pow 2
    convert hsq using 2
    norm_num
  have heq_lim : ENNReal.ofReal (1 / 9) = 0 :=
    tendsto_nhds_unique hlim2 (hH.congr hval)
  simp at heq_lim

/-- `example1Map` is $h$-upper semicontinuous on $[0, 1]$. -/
theorem example1Map_isHUpperSemicontinuous :
    IsHUpperSemicontinuous unitSqDist example1Map := by
  intro x u hu
  have hconv : Tendsto (fun n ↦ ((u n).1 - x.1) ^ 2) atTop (nhds 0) := by
    simpa [unitSqDist, BMetric.sqDist_def] using
      BMetric.convergesTo_iff.mp hu
  have hub : Tendsto (fun n ↦ ENNReal.ofReal (((u n).1 - x.1) ^ 2 / 9)) atTop (nhds 0) := by
    have hdiv : Tendsto (fun n ↦ ((u n).1 - x.1) ^ 2 / 9) atTop (nhds 0) := by
      simpa using hconv.div_const 9
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hdiv
  by_cases hx1 : x.1 < 1
  · have hu_tendsto : Tendsto (fun n ↦ (u n).1) atTop (nhds x.1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have habs : Tendsto (fun n ↦ |(u n).1 - x.1|) atTop (nhds 0) := by
        have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hconv
        simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using hsqrt
      simpa [Real.norm_eq_abs] using habs
    have hev_lt : ∀ᶠ n in atTop, (u n).1 < 1 := hu_tendsto.eventually (gt_mem_nhds hx1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
      (Eventually.of_forall fun _ ↦ zero_le) (hev_lt.mono fun n hun ↦ ?_)
    rw [directedExcessEDist_le_ofReal_iff (BMetric.isBMetric_two_sqDist.subtype UnitInterval)
      (example1Map_isNonemptyClosedMap x).nonempty (by positivity)]
    intro a ha
    simp only [example1Map, hun, ↓reduceIte, mem_singleton_iff] at ha
    subst ha
    simp only [example1Map, hx1, ↓reduceIte, BMetric.ptSetDist_singleton, unitDivThree,
      BMetric.sqDist_def]
    have heq : ((u n).1 / 3 - x.1 / 3) ^ 2 = ((u n).1 - x.1) ^ 2 / 9 := by ring
    rw [heq]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub
      (fun _ ↦ zero_le) (fun n ↦ ?_)
    have hx1_eq : x.1 = 1 := le_antisymm (Set.mem_Icc.mp x.2).2 (le_of_not_gt hx1)
    rw [directedExcessEDist_le_ofReal_iff (BMetric.isBMetric_two_sqDist.subtype UnitInterval)
      (example1Map_isNonemptyClosedMap x).nonempty (by positivity)]
    intro a ha
    simp only [example1Map, hx1, ↓reduceIte] at ha ⊢
    by_cases hun : (u n).1 < 1
    · simp only [hun, ↓reduceIte, mem_singleton_iff] at ha
      subst ha
      rw [ptSetDist_pair (BMetric.isBMetric_two_sqDist.subtype UnitInterval)]
      refine (min_le_right _ _).trans ?_
      simp only [unitDivThree, unitThird, BMetric.sqDist_def]
      have heq : ((u n).1 / 3 - 1 / 3) ^ 2 = ((u n).1 - 1) ^ 2 / 9 := by ring
      rw [hx1_eq, heq]
    · simp only [hun, ↓reduceIte, mem_insert_iff, mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · calc BMetric.ptSetDist unitSqDist unitZero ({unitZero, unitThird} : Set UnitInterval)
            ≤ unitSqDist unitZero unitZero :=
              (BMetric.isBMetric_two_sqDist.subtype UnitInterval).ptSetDist_le_of_mem _ (by simp)
          _ ≤ ((u n).1 - x.1) ^ 2 / 9 := by
              simp only [unitSqDist, BMetric.sqDist_def, sub_self, ne_eq, OfNat.ofNat_ne_zero,
                not_false_eq_true, zero_pow]
              positivity
      · calc BMetric.ptSetDist unitSqDist unitThird ({unitZero, unitThird} : Set UnitInterval)
            ≤ unitSqDist unitThird unitThird :=
              (BMetric.isBMetric_two_sqDist.subtype UnitInterval).ptSetDist_le_of_mem _ (by simp)
          _ ≤ ((u n).1 - x.1) ^ 2 / 9 := by
              simp only [unitSqDist, BMetric.sqDist_def, sub_self, ne_eq, OfNat.ofNat_ne_zero,
                not_false_eq_true, zero_pow]
              positivity

/-- `example1Map` satisfies the Hardy--Rogers inequality with $a = 0, b = 1/10, c = 1/20,
e = 1/4, f = 1/5$ ($\gamma = 9/10 < 1$ and $a + b + c + 2s\min\{e, f\} = 19/20 < 1$), while
violating the stricter parameter bounds of Chaib et al. (2026) and Li--Lu (2025). -/
theorem example1Map_hardyRogers :
    IsHardyRogersTypeWith 2 unitSqDist
      (fun _ ↦ 0) (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 20) (fun _ ↦ 1 / 4) (fun _ ↦ 1 / 5)
      example1Map ∧
    hardyRogersRatio 2
      (fun _ ↦ 0) (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 20) (fun _ ↦ 1 / 4) (fun _ ↦ 1 / 5) 0 = 9 / 10 ∧
    ((2 : ℝ) * (1 / 20) + 2 ^ 2 * (1 / 4) ≥ 1 ∧
      (2 : ℝ) * (1 / 10) + 2 ^ 2 * (1 / 5) ≥ 1 ∧
      (0 : ℝ) + 1 / 10 + 1 / 20 + 1 / 4 + 1 / 5 > 1 / 2) := by
  refine ⟨⟨example1Map_isNonemptyClosedMap, ?_, ?_⟩, by norm_num [hardyRogersRatio_def],
    by norm_num, by norm_num, by norm_num⟩
  · intro _ _
    norm_num
  · intro x y
    have hx0 : 0 ≤ x.1 := (Set.mem_Icc.mp x.2).1
    have hx_le : x.1 ≤ 1 := (Set.mem_Icc.mp x.2).2
    have hy0 : 0 ≤ y.1 := (Set.mem_Icc.mp y.2).1
    have hy_le : y.1 ≤ 1 := (Set.mem_Icc.mp y.2).2
    by_cases hx : x.1 < 1 <;> by_cases hy : y.1 < 1
    · simp only [example1Map, hx, hy, ↓reduceIte,
        genHausdorffBDist_singleton (BMetric.isBMetric_two_sqDist.subtype UnitInterval),
        BMetric.ptSetDist_singleton]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [unitDivThree, unitSqDist, BMetric.sqDist_def]
      nlinarith [sq_nonneg (37 * x.1 - 7 * y.1), sq_nonneg y.1]
    · have hy1 : y.1 = 1 := le_antisymm hy_le (le_of_not_gt hy)
      simp only [example1Map, hx, hy, ↓reduceIte,
        genHausdorffBDist_singleton_pair (BMetric.isBMetric_two_sqDist.subtype UnitInterval),
        BMetric.ptSetDist_singleton,
        ptSetDist_pair (BMetric.isBMetric_two_sqDist.subtype UnitInterval)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [unitDivThree, unitZero, unitThird, unitSqDist, BMetric.sqDist_def, hy1]
      have hmax_sym : max (min ((x.1 / 3 - 0) ^ 2) ((x.1 / 3 - 1 / 3) ^ 2))
          (max ((0 - x.1 / 3) ^ 2) ((1 / 3 - x.1 / 3) ^ 2)) =
          max ((x.1 / 3) ^ 2) ((1 - x.1) ^ 2 / 9) := by
        have ha : (0 - x.1 / 3) ^ 2 = (x.1 / 3) ^ 2 := by ring
        have hb : (1 / 3 - x.1 / 3) ^ 2 = (1 - x.1) ^ 2 / 9 := by ring
        have hc : (x.1 / 3 - 0) ^ 2 = (x.1 / 3) ^ 2 := by ring
        have hd_eq : (x.1 / 3 - 1 / 3) ^ 2 = (1 - x.1) ^ 2 / 9 := by ring
        rw [ha, hb, hc, hd_eq, max_eq_right min_le_max]
      rw [hmax_sym]
      norm_num
      constructor
      · by_cases hm : x.1 ^ 2 ≤ (x.1 - 1 / 3) ^ 2
        · rw [min_eq_left hm]
          nlinarith [sq_nonneg (x.1 - 1 / 2)]
        · rw [min_eq_right (le_of_not_ge hm)]
          nlinarith [sq_nonneg (x.1 - 1 / 2)]
      · by_cases hm : x.1 ^ 2 ≤ (x.1 - 1 / 3) ^ 2
        · rw [min_eq_left hm]
          nlinarith [sq_nonneg (x.1 - 1 / 2)]
        · rw [min_eq_right (le_of_not_ge hm)]
          nlinarith [sq_nonneg (x.1 - 1 / 2)]
    · have hx1 : x.1 = 1 := le_antisymm hx_le (le_of_not_gt hx)
      rw [genHausdorffBDist_symm]
      simp only [example1Map, hx, hy, ↓reduceIte,
        genHausdorffBDist_singleton_pair (BMetric.isBMetric_two_sqDist.subtype UnitInterval),
        BMetric.ptSetDist_singleton,
        ptSetDist_pair (BMetric.isBMetric_two_sqDist.subtype UnitInterval)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [unitDivThree, unitZero, unitThird, unitSqDist, BMetric.sqDist_def, hx1]
      have hmax_sym : max (min ((y.1 / 3 - 0) ^ 2) ((y.1 / 3 - 1 / 3) ^ 2))
          (max ((0 - y.1 / 3) ^ 2) ((1 / 3 - y.1 / 3) ^ 2)) =
          max ((y.1 / 3) ^ 2) ((1 - y.1) ^ 2 / 9) := by
        have ha : (0 - y.1 / 3) ^ 2 = (y.1 / 3) ^ 2 := by ring
        have hb : (1 / 3 - y.1 / 3) ^ 2 = (1 - y.1) ^ 2 / 9 := by ring
        have hc : (y.1 / 3 - 0) ^ 2 = (y.1 / 3) ^ 2 := by ring
        have hd_eq : (y.1 / 3 - 1 / 3) ^ 2 = (1 - y.1) ^ 2 / 9 := by ring
        rw [ha, hb, hc, hd_eq, max_eq_right min_le_max]
      rw [hmax_sym]
      norm_num
      constructor
      · by_cases hm : y.1 ^ 2 ≤ (y.1 - 1 / 3) ^ 2
        · rw [min_eq_left hm]
          nlinarith [sq_nonneg (y.1 - 1 / 2)]
        · rw [min_eq_right (le_of_not_ge hm)]
          nlinarith [sq_nonneg (y.1 - 1 / 2)]
      · by_cases hm : y.1 ^ 2 ≤ (y.1 - 1 / 3) ^ 2
        · rw [min_eq_left hm]
          nlinarith [sq_nonneg (y.1 - 1 / 2)]
        · rw [min_eq_right (le_of_not_ge hm)]
          nlinarith [sq_nonneg (y.1 - 1 / 2)]
    · have hx1 : x.1 = 1 := le_antisymm hx_le (le_of_not_gt hx)
      have hy1 : y.1 = 1 := le_antisymm hy_le (le_of_not_gt hy)
      have hxy : x = y := Subtype.ext (hx1.trans hy1.symm)
      subst hxy
      rw [genHausdorffBDist_self (BMetric.isBMetric_two_sqDist.subtype UnitInterval)]
      exact zero_le

/-- Strict and ordinary fixed-point sets coincide for `example1Map`:
$\mathrm{SFix}(T) = \mathrm{Fix}(T) = \{0\}$. -/
theorem example1Map_strictFixedPtSet :
    Function.strictMultivaluedFixedPoints example1Map = {unitZero} ∧
      Function.multivaluedFixedPoints example1Map = {unitZero} := by
  have hz : Function.IsStrictMultivaluedFixedPt example1Map unitZero := by
    rw [Function.isStrictMultivaluedFixedPt_iff]
    ext w
    simp only [example1Map, unitZero, unitDivThree, mem_singleton_iff, Subtype.ext_iff]
    norm_num
  exact strictFixedPtSet_eq_fixedPtSet_eq_singleton
    (BMetric.isBMetric_two_sqDist.subtype UnitInterval)
    example1Map_hardyRogers.1 hz (fun _ _ ↦ by norm_num)

end Example1

section Example2

/-- Nonnegative real carrier $X = [0, \infty) \subseteq \mathbb{R}$. -/
abbrev NonnegReal := Set.Ici (0 : ℝ)

/-- Squared Euclidean distance on $X = [0, \infty)$. -/
abbrev nonnegSqDist : NonnegReal → NonnegReal → ℝ := fun x y ↦ BMetric.sqDist x.1 y.1

/-- The $b$-metric $d(x, y) = |x - y|^2$ ($s = 2$) on $X = [0, \infty)$ is complete. -/
theorem nonnegReal_sqDist_isBMetric_and_isComplete :
    BMetric.IsBMetric 2 nonnegSqDist ∧ BMetric.IsComplete nonnegSqDist := by
  refine ⟨BMetric.isBMetric_two_sqDist.subtype NonnegReal,
    BMetric.isComplete_sqDist.subtype BMetric.isBMetric_two_sqDist ?_⟩
  change IsClosed[BMetric.inducedTopology _] _
  rw [BMetric.isBMetric_two_sqDist.isClosed_inducedTopology_iff_seq]
  intro u x hu hconv
  have h0 : Tendsto (fun n ↦ (u n - x) ^ 2) atTop (nhds 0) :=
    BMetric.convergesTo_iff.mp hconv
  refine Set.mem_Ici.mpr ?_
  by_contra hx
  push Not at hx
  have hpos : 0 < x ^ 2 := sq_pos_of_neg hx
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h0 (x ^ 2) hpos
  have hN0 := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hN0
  have hle : x ^ 2 ≤ (u N - x) ^ 2 := by
    have hu0 : 0 ≤ u N := Set.mem_Ici.mp (hu N)
    nlinarith
  linarith

/-- The rational subset $M_1 = \mathbb{Q} \cap [0, \infty)$ of $[0, \infty)$. -/
def example2SetM1 : Set NonnegReal :=
  {x | x.1 ∈ Set.range ((↑) : ℚ → ℝ)}

/-- The irrational subset $M_2 = [0, \infty) \setminus \mathbb{Q}$ of $[0, \infty)$. -/
def example2SetM2 : Set NonnegReal :=
  {x | Irrational x.1}

/-- `example2SetM1` and `example2SetM2` are disjoint ($M_1 = \mathbb{Q} \cap [0, \infty)$ and
$M_2 = [0, \infty) \setminus \mathbb{Q}$). -/
theorem example2SetM1_disjoint_example2SetM2 : Disjoint example2SetM1 example2SetM2 := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  exact hx2 hx1

/-- $M_1 = \mathbb{Q} \cap [0, \infty)$ is dense in $[0, \infty)$ (for every $x \in [0, \infty)$
and $\varepsilon > 0$, there is $y \in M_1$ with $|y - x| < \varepsilon$). -/
theorem example2SetM1_dense (x : NonnegReal) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ example2SetM1, |y.1 - x.1| < ε := by
  have hx0 : 0 ≤ x.1 := Set.mem_Ici.mp x.2
  rcases exists_rat_btwn (lt_add_of_pos_right x.1 hε) with ⟨q, hxq, hqxε⟩
  refine ⟨⟨(q : ℝ), Set.mem_Ici.mpr (by linarith)⟩, ⟨q, rfl⟩, ?_⟩
  rw [abs_of_pos (sub_pos.mpr hxq)]
  linarith

/-- Multivalued mapping $T : [0, \infty) \to \mathcal{C}([0, \infty))$ with $r = 3/20$ and
$q = 1/5$, sending $x \in M_1$ to $\{qx, rx\}$ and $x \in M_2$ to $\{rx\}$. -/
noncomputable def example2Map (x : NonnegReal) : Set NonnegReal := by
  classical
  exact if x ∈ example2SetM1 then
    {⟨(1 / 5 : ℝ) * x.1, Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp x.2])⟩,
      ⟨(3 / 20 : ℝ) * x.1, Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp x.2])⟩}
  else
    {⟨(3 / 20 : ℝ) * x.1, Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp x.2])⟩}

/-- `example2Map` takes nonempty closed values in $([0, \infty), |x - y|^2)$. -/
theorem example2Map_isNonemptyClosedMap :
    IsNonemptyClosedMap nonnegSqDist example2Map := by
  intro x
  unfold example2Map
  split_ifs
  · exact isNonemptyClosedSet_pair (BMetric.isBMetric_two_sqDist.subtype NonnegReal) _ _
  · exact isNonemptyClosedSet_singleton (BMetric.isBMetric_two_sqDist.subtype NonnegReal) _

/-- `example2Map` is not $h$-upper semicontinuous at $x = \sqrt{2} \in M_2$
($\delta(Tx_n, Tx) \to (q - r)^2 x^2 = \frac{1}{200} \ne 0$ for $x_n \in M_1$,
$x_n \to \sqrt{2}$). -/
theorem example2Map_not_isHUpperSemicontinuous :
    ¬ IsHUpperSemicontinuous nonnegSqDist example2Map := by
  intro husc
  let x₀ : NonnegReal := ⟨Real.sqrt 2, Real.sqrt_nonneg 2⟩
  have hx₀_M2 : x₀ ∈ example2SetM2 := irrational_sqrt_two
  have hx₀_not_M1 : x₀ ∉ example2SetM1 :=
    Set.disjoint_right.mp example2SetM1_disjoint_example2SetM2 hx₀_M2
  have hex : ∀ n : ℕ, ∃ y ∈ example2SetM1, |y.1 - x₀.1| < 1 / ((n : ℝ) + 1) :=
    fun n ↦ example2SetM1_dense x₀ (by positivity)
  choose u huM1 hu_dist using hex
  have hconv : BMetric.ConvergesTo nonnegSqDist u x₀ := by
    rw [BMetric.convergesTo_iff]
    have hub : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num)).comp h1
      exact tendsto_inv_atTop_zero.comp h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub
      (fun _ ↦ (BMetric.isBMetric_two_sqDist.subtype NonnegReal).nonneg _ _) (fun n ↦ ?_)
    simp only [nonnegSqDist, BMetric.sqDist_def]
    have hlt : |((u n).1 - x₀.1)| ≤ 1 / ((n : ℝ) + 1) := (hu_dist n).le
    have hsq : |((u n).1 - x₀.1)| ^ 2 ≤ (1 / ((n : ℝ) + 1)) ^ 2 := by
      nlinarith [abs_nonneg ((u n).1 - x₀.1)]
    simpa [one_div] using hsq
  have hdir_lim : Tendsto
      (fun n ↦ directedExcessEDist nonnegSqDist (example2Map (u n)) (example2Map x₀))
      atTop (nhds 0) :=
    husc x₀ u hconv
  have hdir_ge : ∀ n : ℕ,
      ENNReal.ofReal (((1 / 5 : ℝ) * (u n).1 - (3 / 20 : ℝ) * x₀.1) ^ 2) ≤
        directedExcessEDist nonnegSqDist (example2Map (u n)) (example2Map x₀) := by
    intro n
    simp only [example2Map, huM1 n, hx₀_not_M1, ↓reduceIte,
      directedExcessEDist_pair_left (BMetric.isBMetric_two_sqDist.subtype NonnegReal) _ _
        (singleton_nonempty _),
      BMetric.ptSetDist_singleton, BMetric.sqDist_def]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hu_tendsto : Tendsto (fun n ↦ (u n).1) atTop (nhds x₀.1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hu_dist n).le) ?_
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1
  have hlim_pos : Tendsto
      (fun n ↦ ENNReal.ofReal (((1 / 5 : ℝ) * (u n).1 - (3 / 20 : ℝ) * x₀.1) ^ 2))
      atTop (nhds (ENNReal.ofReal (((1 / 5 : ℝ) * x₀.1 - (3 / 20 : ℝ) * x₀.1) ^ 2))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    exact ((hu_tendsto.const_mul (1 / 5 : ℝ)).sub_const ((3 / 20 : ℝ) * x₀.1)).pow 2
  have hle0 : ENNReal.ofReal (((1 / 5 : ℝ) * x₀.1 - (3 / 20 : ℝ) * x₀.1) ^ 2) ≤ 0 :=
    le_of_tendsto_of_tendsto hlim_pos hdir_lim (Eventually.of_forall hdir_ge)
  have hval : ((1 / 5 : ℝ) * x₀.1 - (3 / 20 : ℝ) * x₀.1) ^ 2 = 1 / 200 := by
    have hsq : x₀.1 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  rw [hval] at hle0
  norm_num at hle0

/-- `example2Map` satisfies $s c + s e < 1$, $s b + s f < 1$, and the Hardy--Rogers inequality
with $a = 1/20, b = 1/10, c = 1/40, e = 1/4, f = 1/5$ ($\gamma = 19/20 < 1$ and
$a + b + c + 2s\min\{e, f\} = 39/40 < 1$), while violating the stricter parameter bounds of
Chaib et al. (2026) and Li--Lu (2025). -/
theorem example2Map_hardyRogers :
    IsHardyRogersTypeWith 2 nonnegSqDist
      (fun _ ↦ 1 / 20) (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 40) (fun _ ↦ 1 / 4) (fun _ ↦ 1 / 5)
      example2Map ∧
    hardyRogersRatio 2
      (fun _ ↦ 1 / 20) (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 40) (fun _ ↦ 1 / 4) (fun _ ↦ 1 / 5) 0 =
      19 / 20 ∧
    ((2 : ℝ) * (1 / 40) + 2 * (1 / 4) < 1 ∧ (2 : ℝ) * (1 / 10) + 2 * (1 / 5) < 1) ∧
    ((2 : ℝ) * (1 / 40) + 2 ^ 2 * (1 / 4) ≥ 1 ∧
      (2 : ℝ) * (1 / 10) + 2 ^ 2 * (1 / 5) ≥ 1 ∧
      (1 / 20 : ℝ) + 1 / 10 + 1 / 40 + 1 / 4 + 1 / 5 > 1 / 2) := by
  refine ⟨⟨example2Map_isNonemptyClosedMap, ?_, ?_⟩, by norm_num [hardyRogersRatio_def],
    ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩
  · intro _ _
    norm_num
  · intro x y
    have hx0 : 0 ≤ x.1 := Set.mem_Ici.mp x.2
    have hy0 : 0 ≤ y.1 := Set.mem_Ici.mp y.2
    by_cases hx : x ∈ example2SetM1 <;> by_cases hy : y ∈ example2SetM1
    · simp only [example2Map, hx, hy, ↓reduceIte,
        genHausdorffBDist_pair_pair (BMetric.isBMetric_two_sqDist.subtype NonnegReal),
        ptSetDist_pair (BMetric.isBMetric_two_sqDist.subtype NonnegReal)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [nonnegSqDist, BMetric.sqDist_def]
      have h1 : min (((1 / 5 : ℝ) * x.1 - (1 / 5 : ℝ) * y.1) ^ 2)
          (((1 / 5 : ℝ) * x.1 - (3 / 20 : ℝ) * y.1) ^ 2) ≤ (1 / 25 : ℝ) * (x.1 - y.1) ^ 2 :=
        (min_le_left _ _).trans (by nlinarith)
      have h2 : min (((3 / 20 : ℝ) * x.1 - (1 / 5 : ℝ) * y.1) ^ 2)
          (((3 / 20 : ℝ) * x.1 - (3 / 20 : ℝ) * y.1) ^ 2) ≤ (1 / 25 : ℝ) * (x.1 - y.1) ^ 2 :=
        (min_le_right _ _).trans (by nlinarith [sq_nonneg (x.1 - y.1)])
      have h3 : min (((1 / 5 : ℝ) * y.1 - (1 / 5 : ℝ) * x.1) ^ 2)
          (((1 / 5 : ℝ) * y.1 - (3 / 20 : ℝ) * x.1) ^ 2) ≤ (1 / 25 : ℝ) * (x.1 - y.1) ^ 2 :=
        (min_le_left _ _).trans (by nlinarith)
      have h4 : min (((3 / 20 : ℝ) * y.1 - (1 / 5 : ℝ) * x.1) ^ 2)
          (((3 / 20 : ℝ) * y.1 - (3 / 20 : ℝ) * x.1) ^ 2) ≤ (1 / 25 : ℝ) * (x.1 - y.1) ^ 2 :=
        (min_le_right _ _).trans (by nlinarith [sq_nonneg (x.1 - y.1)])
      have hmax_le :
          max (max (min (((1 / 5 : ℝ) * x.1 - (1 / 5 : ℝ) * y.1) ^ 2)
              (((1 / 5 : ℝ) * x.1 - (3 / 20 : ℝ) * y.1) ^ 2))
            (min (((3 / 20 : ℝ) * x.1 - (1 / 5 : ℝ) * y.1) ^ 2)
              (((3 / 20 : ℝ) * x.1 - (3 / 20 : ℝ) * y.1) ^ 2)))
            (max (min (((1 / 5 : ℝ) * y.1 - (1 / 5 : ℝ) * x.1) ^ 2)
                (((1 / 5 : ℝ) * y.1 - (3 / 20 : ℝ) * x.1) ^ 2))
              (min (((3 / 20 : ℝ) * y.1 - (1 / 5 : ℝ) * x.1) ^ 2)
                (((3 / 20 : ℝ) * y.1 - (3 / 20 : ℝ) * x.1) ^ 2))) ≤
          (1 / 25 : ℝ) * (x.1 - y.1) ^ 2 :=
        max_le (max_le h1 h2) (max_le h3 h4)
      have hrhs_nonneg :
          0 ≤ 1 / 10 * min ((x.1 - 1 / 5 * x.1) ^ 2) ((x.1 - 3 / 20 * x.1) ^ 2) +
            1 / 40 * min ((y.1 - 1 / 5 * y.1) ^ 2) ((y.1 - 3 / 20 * y.1) ^ 2) +
            1 / 4 * min ((x.1 - 1 / 5 * y.1) ^ 2) ((x.1 - 3 / 20 * y.1) ^ 2) +
            1 / 5 * min ((y.1 - 1 / 5 * x.1) ^ 2) ((y.1 - 3 / 20 * x.1) ^ 2) := by
        positivity
      nlinarith [sq_nonneg (x.1 - y.1)]
    · rw [genHausdorffBDist_symm]
      simp only [example2Map, hx, hy, ↓reduceIte,
        genHausdorffBDist_singleton_pair (BMetric.isBMetric_two_sqDist.subtype NonnegReal),
        BMetric.ptSetDist_singleton,
        ptSetDist_pair (BMetric.isBMetric_two_sqDist.subtype NonnegReal)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [nonnegSqDist, BMetric.sqDist_def]
      have hx_min : min ((x.1 - 1 / 5 * x.1) ^ 2) ((x.1 - 3 / 20 * x.1) ^ 2) =
          (16 / 25 : ℝ) * x.1 ^ 2 := by
        rw [min_eq_left (by nlinarith)]
        ring
      have hmin_nonneg : 0 ≤ min ((y.1 - 1 / 5 * x.1) ^ 2) ((y.1 - 3 / 20 * x.1) ^ 2) := by
        positivity
      rw [hx_min]
      have hlhs :
          max (min (((3 / 20 : ℝ) * y.1 - (1 / 5 : ℝ) * x.1) ^ 2)
              (((3 / 20 : ℝ) * y.1 - (3 / 20 : ℝ) * x.1) ^ 2))
            (max (((1 / 5 : ℝ) * x.1 - (3 / 20 : ℝ) * y.1) ^ 2)
              (((3 / 20 : ℝ) * x.1 - (3 / 20 : ℝ) * y.1) ^ 2)) ≤
          ((1 / 5 : ℝ) * x.1 - (3 / 20 : ℝ) * y.1) ^ 2 +
            ((3 / 20 : ℝ) * x.1 - (3 / 20 : ℝ) * y.1) ^ 2 := by
        refine max_le ((min_le_left _ _).trans (by nlinarith [sq_nonneg (x.1 - y.1)])) ?_
        exact max_le_add_of_nonneg (sq_nonneg _) (sq_nonneg _)
      refine hlhs.trans ?_
      nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (40 * x.1 - 11 * y.1)]
    · simp only [example2Map, hx, hy, ↓reduceIte,
        genHausdorffBDist_singleton_pair (BMetric.isBMetric_two_sqDist.subtype NonnegReal),
        BMetric.ptSetDist_singleton,
        ptSetDist_pair (BMetric.isBMetric_two_sqDist.subtype NonnegReal)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [nonnegSqDist, BMetric.sqDist_def]
      have hy_min : min ((y.1 - 1 / 5 * y.1) ^ 2) ((y.1 - 3 / 20 * y.1) ^ 2) =
          (16 / 25 : ℝ) * y.1 ^ 2 := by
        rw [min_eq_left (by nlinarith)]
        ring
      have hmin_nonneg : 0 ≤ min ((x.1 - 1 / 5 * y.1) ^ 2) ((x.1 - 3 / 20 * y.1) ^ 2) := by
        positivity
      rw [hy_min]
      have hlhs :
          max (min (((3 / 20 : ℝ) * x.1 - (1 / 5 : ℝ) * y.1) ^ 2)
              (((3 / 20 : ℝ) * x.1 - (3 / 20 : ℝ) * y.1) ^ 2))
            (max (((1 / 5 : ℝ) * y.1 - (3 / 20 : ℝ) * x.1) ^ 2)
              (((3 / 20 : ℝ) * y.1 - (3 / 20 : ℝ) * x.1) ^ 2)) ≤
          ((1 / 5 : ℝ) * y.1 - (3 / 20 : ℝ) * x.1) ^ 2 +
            ((3 / 20 : ℝ) * y.1 - (3 / 20 : ℝ) * x.1) ^ 2 := by
        refine max_le ((min_le_left _ _).trans (by nlinarith [sq_nonneg (x.1 - y.1)])) ?_
        exact max_le_add_of_nonneg (sq_nonneg _) (sq_nonneg _)
      refine hlhs.trans ?_
      nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (40 * y.1 - 11 * x.1)]
    · simp only [example2Map, hx, hy, ↓reduceIte,
        genHausdorffBDist_singleton (BMetric.isBMetric_two_sqDist.subtype NonnegReal),
        BMetric.ptSetDist_singleton]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [nonnegSqDist, BMetric.sqDist_def]
      have hrhs_nonneg :
          0 ≤ 1 / 10 * (x.1 - 3 / 20 * x.1) ^ 2 + 1 / 40 * (y.1 - 3 / 20 * y.1) ^ 2 +
            1 / 4 * (x.1 - 3 / 20 * y.1) ^ 2 + 1 / 5 * (y.1 - 3 / 20 * x.1) ^ 2 := by
        positivity
      nlinarith [sq_nonneg (x.1 - y.1)]

/-- Strict and ordinary fixed-point sets coincide for `example2Map`:
$\mathrm{SFix}(T) = \mathrm{Fix}(T) = \{0\}$. -/
theorem example2Map_strictFixedPtSet :
    Function.strictMultivaluedFixedPoints example2Map = {(⟨0, le_rfl⟩ : NonnegReal)} ∧
      Function.multivaluedFixedPoints example2Map = {(⟨0, le_rfl⟩ : NonnegReal)} := by
  have h0_M1 : (⟨0, le_rfl⟩ : NonnegReal) ∈ example2SetM1 := ⟨0, by norm_num⟩
  have hz : Function.IsStrictMultivaluedFixedPt example2Map (⟨0, le_rfl⟩ : NonnegReal) := by
    rw [Function.isStrictMultivaluedFixedPt_iff]
    ext w
    simp [example2Map, h0_M1, Subtype.ext_iff]
  exact strictFixedPtSet_eq_fixedPtSet_eq_singleton
    (BMetric.isBMetric_two_sqDist.subtype NonnegReal)
    example2Map_hardyRogers.1 hz (fun _ _ ↦ by norm_num)

end Example2

end Papers.arxiv_2608_13286
