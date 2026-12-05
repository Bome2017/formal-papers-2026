module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erich Novak, Friedrich Pillichshammer,
   "Extreme $L_p$ discrepancy, numerical integration and the curse of dimensionality",
   arXiv:2602.19760, https://arxiv.org/abs/2602.19760. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19760.Duality
public import Papers.arxiv_2602_19760.SplineBounds
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Curse of Dimensionality for Extreme $L_p$ Discrepancy and Dual Integration

Completes Remark 1 (coordinatewise absolute continuity of $T_d c$), monotonicity of minimal
discrepancies/errors and complexities, the tensor-product spline fooling construction
(`tensorSplineHat`, `curseFoolingFn`), the Section 5 lower error estimate, Theorem 5
(`thm:main3`), and Theorem 4 (`thm:main2`) of Novak and Pillichshammer (`arXiv:2602.19760`).

## Main declarations

- `Papers.arxiv_2602_19760.absolutelyContinuousOnInterval_boxRepOperator_coord`: Coordinatewise
  absolute continuity of $T_d c$ on $[0, 1]$ (Remark 1).
- `Papers.arxiv_2602_19760.minWorstCaseError_le_nonneg`,
  `Papers.arxiv_2602_19760.minWorstCaseErrorNonneg_le_qmc`,
  `Papers.arxiv_2602_19760.minExtremeDiscrepancy_le_nonneg`,
  `Papers.arxiv_2602_19760.minExtremeDiscrepancyNonneg_le_qmc`,
  `Papers.arxiv_2602_19760.inverseExtremeDiscrepancy_le_nonneg`,
  `Papers.arxiv_2602_19760.inverseExtremeDiscrepancyNonneg_le_qmc`,
  `Papers.arxiv_2602_19760.infoComplexity_le_nonneg`,
  `Papers.arxiv_2602_19760.infoComplexityNonneg_le_qmc`: Monotonicity across weight classes.
- `Papers.arxiv_2602_19760.tensorSplineHat`, `Papers.arxiv_2602_19760.curseFoolingFn`:
  Tensor-product hat spline $P_k$ and fooling function $f^* = \sum_{k=1}^N P_k$.
- `Papers.arxiv_2602_19760.worstCaseError_ge_fooling_estimate`: Section 5 lower error estimate
  and minimal error bound for non-negative rules.
- `Papers.arxiv_2602_19760.infoComplexityNonneg_ge_curseBase`,
  `Papers.arxiv_2602_19760.infoComplexityNonneg_curse`: Theorem 5 (`thm:main3`).
- `Papers.arxiv_2602_19760.inverseExtremeDiscrepancyNonneg_ge_curseBase`,
  `Papers.arxiv_2602_19760.inverseExtremeDiscrepancyNonneg_curse`: Theorem 4 (`thm:main2`).

## Source correspondence

- `tractvscurse_v7.tex` (`arXiv:2602.19760`), Section 3 (Remark 1 and monotonicity),
  Section 4 (Theorem 4 `thm:main2`, Theorem 5 `thm:main3`, Remark 4), and Section 5
  (proof of Theorem 5 and lower error estimate).
-/

public section

namespace Papers.arxiv_2602_19760

open MeasureTheory Set
open scoped ENNReal Topology

/-! ### Remark 1: Coordinatewise absolute continuity of $T_d c$ -/

private lemma abs_indicator_Ico_sub_le (a b u v : ℝ) :
    |(Ico a b).indicator (fun _ ↦ (1 : ℝ)) u - (Ico a b).indicator (fun _ ↦ (1 : ℝ)) v| ≤
      (uIoc u v).indicator (fun _ ↦ (1 : ℝ)) a +
        (uIoc u v).indicator (fun _ ↦ (1 : ℝ)) b := by
  have h1 : ∀ x y : ℝ, x ∈ Ico a b → y ∉ Ico a b →
      (1 : ℝ) ≤ (uIoc x y).indicator (fun _ ↦ (1 : ℝ)) a +
        (uIoc x y).indicator (fun _ ↦ (1 : ℝ)) b := by
    intro x y hx hy
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · have hby : b ≤ y := (not_and.1 hy (hx.1.trans hxy.le)) |> not_lt.1
      have hb : b ∈ uIoc x y := by rw [uIoc_of_le hxy.le]; exact ⟨hx.2, hby⟩
      rw [indicator_of_mem hb]
      exact le_add_of_nonneg_left (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    · exact absurd hx hy
    · have hya : y < a := not_le.1 fun h ↦ hy ⟨h, hxy.trans hx.2⟩
      have ha : a ∈ uIoc x y := by rw [uIoc_of_ge hxy.le]; exact ⟨hya, hx.1⟩
      rw [indicator_of_mem ha]
      exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  by_cases hu : u ∈ Ico a b <;> by_cases hv : v ∈ Ico a b
  · rw [indicator_of_mem hu, indicator_of_mem hv, sub_self, abs_zero]
    exact add_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  · rw [indicator_of_mem hu, indicator_of_notMem hv, sub_zero, abs_one]
    exact h1 u v hu hv
  · rw [abs_sub_comm, uIoc_comm u v, indicator_of_mem hv, indicator_of_notMem hu,
      sub_zero, abs_one]
    exact h1 v u hv hu
  · rw [indicator_of_notMem hu, indicator_of_notMem hv, sub_self, abs_zero]
    exact add_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (indicator_nonneg (fun _ _ ↦ zero_le_one) _)

private lemma abs_indicator_halfOpenBox_update_sub {d : ℕ} (z : (Fin d → ℝ) × (Fin d → ℝ))
    (x : Fin d → ℝ) (j : Fin d) (u v : ℝ) :
    |(halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) (Function.update x j u) -
        (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) (Function.update x j v)| ≤
      (uIoc u v).indicator (fun _ ↦ (1 : ℝ)) (z.1 j) +
        (uIoc u v).indicator (fun _ ↦ (1 : ℝ)) (z.2 j) := by
  rw [indicator_halfOpenBox_eq_prod, indicator_halfOpenBox_eq_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    Function.update_self, Function.update_self]
  have hprod_eq :
      (∏ k ∈ Finset.univ.erase j,
          (Ico (z.1 k) (z.2 k)).indicator (fun _ ↦ (1 : ℝ)) (Function.update x j v k)) =
        ∏ k ∈ Finset.univ.erase j,
          (Ico (z.1 k) (z.2 k)).indicator (fun _ ↦ (1 : ℝ)) (Function.update x j u k) :=
    Finset.prod_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),
        Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hprod_eq, ← sub_mul, abs_mul]
  have hle1 :
      |∏ k ∈ Finset.univ.erase j,
          (Ico (z.1 k) (z.2 k)).indicator (fun _ ↦ (1 : ℝ)) (Function.update x j u k)| ≤ 1 := by
    rw [Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ ?_
    by_cases hk : Function.update x j u k ∈ Ico (z.1 k) (z.2 k) <;> simp [hk]
  exact (mul_le_of_le_one_right (abs_nonneg _) hle1).trans (abs_indicator_Ico_sub_le _ _ u v)

private lemma sum_indicator_eq_biUnion {n : ℕ} (S : ℕ → Set ℝ)
    (hs : Set.PairwiseDisjoint (Finset.range n : Set ℕ) S) (t : ℝ) :
    (∑ i ∈ Finset.range n, (S i).indicator (fun _ ↦ (1 : ℝ)) t) =
      (⋃ i ∈ Finset.range n, S i).indicator (fun _ ↦ (1 : ℝ)) t := by
  by_cases ht : ∃ i ∈ Finset.range n, t ∈ S i
  · obtain ⟨i₀, hi₀, ht₀⟩ := ht
    have ht_union : t ∈ ⋃ i ∈ Finset.range n, S i := Set.mem_biUnion hi₀ ht₀
    rw [Finset.sum_eq_single i₀
        (fun i hi hne ↦ indicator_of_notMem
          (Set.disjoint_left.1 (hs hi₀ hi hne.symm) ht₀) _)
        (fun h ↦ absurd hi₀ h),
      indicator_of_mem ht₀, indicator_of_mem ht_union]
  · push Not at ht
    rw [Finset.sum_eq_zero (fun i hi ↦ indicator_of_notMem (ht i hi) _),
      indicator_of_notMem (by simpa using ht)]

private lemma integrable_mul_boxIndicator_local {d : ℕ}
    {g : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hg : Integrable g (volume.restrict (simplexDomain d)))
    (x : Fin d → ℝ) :
    Integrable (fun z ↦ g z * (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) x)
      (volume.restrict (simplexDomain d)) := by
  have hm : Measurable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
      (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) x) := by
    rw [show (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
          (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) x) =
        (⋂ j : Fin d, {z : (Fin d → ℝ) × (Fin d → ℝ) | z.1 j ≤ x j ∧ x j < z.2 j}).indicator
          (fun _ ↦ (1 : ℝ)) by
      ext z; by_cases h : x ∈ halfOpenBox z.1 z.2
      · rw [indicator_of_mem h, indicator_of_mem (by simpa using h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (by simpa using h)]]
    exact measurable_const.indicator (MeasurableSet.iInter fun j ↦
      (measurableSet_le ((measurable_pi_apply j).comp measurable_fst) measurable_const).inter
        (measurableSet_lt measurable_const ((measurable_pi_apply j).comp measurable_snd)))
  refine hg.norm.mono' (hg.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  filter_upwards with z; rw [Real.norm_eq_abs, abs_mul]
  by_cases h : x ∈ halfOpenBox z.1 z.2 <;> simp [h]

private lemma integrable_abs_mul_uIoc_add_local {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hc : MemLp c q (volume.restrict (simplexDomain d)))
    (j : Fin d) (a b : ℝ) :
    Integrable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ |c z| *
      ((uIoc a b).indicator (fun _ ↦ (1 : ℝ)) (z.1 j) +
        (uIoc a b).indicator (fun _ ↦ (1 : ℝ)) (z.2 j)))
      (volume.restrict (simplexDomain d)) := by
  have hm1 : Measurable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
      (uIoc a b).indicator (fun _ ↦ (1 : ℝ)) (z.1 j)) :=
    measurable_const.indicator (measurableSet_uIoc.preimage
      ((measurable_pi_apply j).comp measurable_fst))
  have hm2 : Measurable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
      (uIoc a b).indicator (fun _ ↦ (1 : ℝ)) (z.2 j)) :=
    measurable_const.indicator (measurableSet_uIoc.preimage
      ((measurable_pi_apply j).comp measurable_snd))
  refine ((hc.integrable hq).norm.const_mul 2).mono'
    ((hc.integrable hq).norm.aestronglyMeasurable.mul (hm1.add hm2).aestronglyMeasurable) ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (abs_nonneg _), Real.norm_eq_abs, mul_comm 2 |c z|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 : (uIoc a b).indicator (fun _ ↦ (1 : ℝ)) (z.1 j) ≤ 1 := by
    by_cases h : z.1 j ∈ uIoc a b <;> simp [h]
  have h2 : (uIoc a b).indicator (fun _ ↦ (1 : ℝ)) (z.2 j) ≤ 1 := by
    by_cases h : z.2 j ∈ uIoc a b <;> simp [h]
  rw [abs_of_nonneg (add_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (indicator_nonneg (fun _ _ ↦ zero_le_one) _))]
  linarith

private lemma measure_simplexDomain_coord_mem_le {d : ℕ} (useFst : Bool) (j : Fin d)
    {U : Set ℝ} (hU : MeasurableSet U) :
    ((volume : Measure ((Fin d → ℝ) × (Fin d → ℝ))).restrict (simplexDomain d))
        ((fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ if useFst then z.1 j else z.2 j) ⁻¹' U) ≤
      volume U := by
  let p : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun z ↦ if useFst then z.1 j else z.2 j
  have hp_meas : Measurable p := by
    cases useFst <;> exact (measurable_pi_apply j).comp (by first | exact measurable_fst |
      exact measurable_snd)
  rw [Measure.restrict_apply (hU.preimage hp_meas)]
  have hsub : p ⁻¹' U ∩ simplexDomain d ⊆
      if useFst then (QMC.unitCube d ∩ (fun a : Fin d → ℝ ↦ a j) ⁻¹' U) ×ˢ QMC.unitCube d
      else QMC.unitCube d ×ˢ (QMC.unitCube d ∩ (fun b : Fin d → ℝ ↦ b j) ⁻¹' U) := by
    intro ⟨a, b⟩ ⟨hpU, hs⟩
    cases useFst
    · exact ⟨hs.1, hs.2.1, hpU⟩
    · exact ⟨⟨hs.1, hpU⟩, hs.2.1⟩
  refine (measure_mono hsub).trans ?_
  have heval : volume (QMC.unitCube d ∩ (fun a : Fin d → ℝ ↦ a j) ⁻¹' U) ≤ volume U := by
    rw [inter_comm, ← Measure.restrict_apply (hU.preimage (measurable_pi_apply j)),
      (QMC.measurePreserving_eval_unitCube j).measure_preimage hU.nullMeasurableSet]
    exact Measure.restrict_le_self _
  cases useFst <;> simp only [↓reduceIte, Bool.false_eq_true, Measure.volume_eq_prod,
    Measure.prod_prod, QMC.volume_unitCube, one_mul, mul_one, heval]

/-- Coordinatewise absolute continuity of $T_d c$ on $[0, 1]$ for every
$c \in L_q(\mathbb{D}_d)$ with $q \in [1, \infty]$
(Remark 1, `tractvscurse_v7.tex`, Section 3). -/
theorem absolutelyContinuousOnInterval_boxRepOperator_coord {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hc : MemLp c q (volume.restrict (simplexDomain d)))
    (x : Fin d → ℝ) (j : Fin d) :
    AbsolutelyContinuousOnInterval
      (fun t : ℝ ↦ boxRepOperator d c (Function.update x j t)) 0 1 := by
  let μD := (volume : Measure ((Fin d → ℝ) × (Fin d → ℝ))).restrict (simplexDomain d)
  let s : ℕ × (ℕ → ℝ × ℝ) → Set ℝ :=
    fun E ↦ ⋃ i ∈ Finset.range E.1, uIoc (E.2 i).1 (E.2 i).2
  have hm_s : ∀ E, MeasurableSet (s E) := fun E ↦
    Finset.measurableSet_biUnion (Finset.range E.1) fun _ _ ↦ measurableSet_uIoc
  let l := AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
    Filter.principal (AbsolutelyContinuousOnInterval.disjWithin 0 1)
  have htend_vol : Filter.Tendsto (fun E ↦ volume (s E)) l (𝓝 0) :=
    AbsolutelyContinuousOnInterval.tendsto_volume_totalLengthFilter_nhds_zero.mono_left
      inf_le_left
  have htend_coord : ∀ useFst : Bool, Filter.Tendsto
      (fun E ↦ ∫ z in ((fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
          if useFst then z.1 j else z.2 j) ⁻¹' s E), |c z| ∂μD) l (𝓝 0) := fun useFst ↦
    (hc.integrable hq).norm.tendsto_setIntegral_nhds_zero
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_vol
        (fun _ ↦ zero_le) (fun E ↦ measure_simplexDomain_coord_mem_le useFst j (hm_s E)))
  have htend_sum : Filter.Tendsto
      (fun E ↦ (∫ z in ((fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ z.1 j) ⁻¹' s E), |c z| ∂μD) +
        (∫ z in ((fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ z.2 j) ⁻¹' s E), |c z| ∂μD)) l (𝓝 0) := by
    simpa only [↓reduceIte, Bool.false_eq_true, add_zero] using
      (htend_coord true).add (htend_coord false)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ dist_nonneg) ?_ htend_sum
  rw [Filter.eventually_inf_principal]
  filter_upwards with E hE
  have hdisj := hE.2
  have hitem : ∀ i ∈ Finset.range E.1,
      dist (boxRepOperator d c (Function.update x j (E.2 i).1))
          (boxRepOperator d c (Function.update x j (E.2 i).2)) ≤
        ∫ z in simplexDomain d, |c z| *
          ((uIoc (E.2 i).1 (E.2 i).2).indicator (fun _ ↦ (1 : ℝ)) (z.1 j) +
            (uIoc (E.2 i).1 (E.2 i).2).indicator (fun _ ↦ (1 : ℝ)) (z.2 j)) := fun i _ ↦ by
    rw [Real.dist_eq, boxRepOperator_def, boxRepOperator_def,
      ← integral_sub (integrable_mul_boxIndicator_local (hc.integrable hq) _)
        (integrable_mul_boxIndicator_local (hc.integrable hq) _)]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae
      ((integrable_mul_boxIndicator_local (hc.integrable hq) _).sub
        (integrable_mul_boxIndicator_local (hc.integrable hq) _)).norm
      (integrable_abs_mul_uIoc_add_local hq hc j (E.2 i).1 (E.2 i).2)
      (Filter.Eventually.of_forall fun z ↦ ?_))
    dsimp only; rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_indicator_halfOpenBox_update_sub z x j (E.2 i).1 (E.2 i).2) (abs_nonneg _)
  refine (Finset.sum_le_sum hitem).trans_eq ?_
  rw [← integral_finsetSum (Finset.range E.1) fun i _ ↦
    integrable_abs_mul_uIoc_add_local hq hc j (E.2 i).1 (E.2 i).2]
  have hsum_fn : (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ ∑ i ∈ Finset.range E.1, |c z| *
        ((uIoc (E.2 i).1 (E.2 i).2).indicator (fun _ ↦ (1 : ℝ)) (z.1 j) +
          (uIoc (E.2 i).1 (E.2 i).2).indicator (fun _ ↦ (1 : ℝ)) (z.2 j))) =
      fun z ↦ (((fun w : (Fin d → ℝ) × (Fin d → ℝ) ↦ w.1 j) ⁻¹' s E).indicator
          (fun w ↦ |c w|) z) +
        (((fun w : (Fin d → ℝ) × (Fin d → ℝ) ↦ w.2 j) ⁻¹' s E).indicator
          (fun w ↦ |c w|) z) := funext fun z ↦ by
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib,
      sum_indicator_eq_biUnion (fun i ↦ uIoc (E.2 i).1 (E.2 i).2) hdisj]
    rw [show (⋃ i ∈ Finset.range E.1, uIoc (E.2 i).1 (E.2 i).2) = s E from rfl, mul_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases h1 : z.1 j ∈ s E <;> simp [h1]
    · by_cases h2 : z.2 j ∈ s E <;> simp [h2]
  have hm_pre1 : MeasurableSet ((fun w : (Fin d → ℝ) × (Fin d → ℝ) ↦ w.1 j) ⁻¹' s E) :=
    (hm_s E).preimage ((measurable_pi_apply j).comp measurable_fst)
  have hm_pre2 : MeasurableSet ((fun w : (Fin d → ℝ) × (Fin d → ℝ) ↦ w.2 j) ⁻¹' s E) :=
    (hm_s E).preimage ((measurable_pi_apply j).comp measurable_snd)
  have hc_abs : Integrable (fun w : (Fin d → ℝ) × (Fin d → ℝ) ↦ |c w|) μD := by
    simpa only [Real.norm_eq_abs] using (hc.integrable hq).norm
  rw [hsum_fn, integral_add (hc_abs.indicator hm_pre1) (hc_abs.indicator hm_pre2),
    integral_indicator hm_pre1, integral_indicator hm_pre2]

/-! ### Monotonicity across unrestricted, non-negative, and QMC weights -/

private lemma halfOpenUnitCube_zero_mem (d : ℕ) : (0 : Fin d → ℝ) ∈ halfOpenUnitCube d :=
  fun _ ↦ ⟨le_rfl, zero_lt_one⟩

/-- Monotonicity $e_q(N, d) \le e_q^+(N, d)$ (`tractvscurse_v7.tex`, Section 3). -/
theorem minWorstCaseError_le_nonneg (q : ℝ≥0∞) (N d : ℕ) :
    minWorstCaseError q N d ≤ minWorstCaseErrorNonneg q N d := by
  have hbdd : BddBelow {r : ℝ | ∃ (pts : Fin N → Fin d → ℝ) (weights : Fin N → ℝ),
      (∀ k, pts k ∈ halfOpenUnitCube d) ∧ r = worstCaseError d q pts weights} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, _, _, rfl⟩
    rw [worstCaseError_def]
    exact Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ abs_nonneg _
  refine csInf_le_csInf hbdd
    ⟨worstCaseError d q (fun _ _ ↦ 0) (qmcWeights N), fun _ _ ↦ 0, qmcWeights N,
      fun _ ↦ halfOpenUnitCube_zero_mem d, nonnegWeights_qmcWeights N, rfl⟩
    (fun _ ⟨pts, w, hpts, _, hr⟩ ↦ ⟨pts, w, hpts, hr⟩)

/-- Monotonicity $e_q^+(N, d) \le e_q^{\mathrm{QMC}}(N, d)$ (`tractvscurse_v7.tex`, Section 3). -/
theorem minWorstCaseErrorNonneg_le_qmc (q : ℝ≥0∞) (N d : ℕ) :
    minWorstCaseErrorNonneg q N d ≤ minWorstCaseErrorQMC q N d := by
  have hbdd : BddBelow {r : ℝ | ∃ (pts : Fin N → Fin d → ℝ) (weights : Fin N → ℝ),
      (∀ k, pts k ∈ halfOpenUnitCube d) ∧ NonnegWeights weights ∧
        r = worstCaseError d q pts weights} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, _, _, _, rfl⟩
    rw [worstCaseError_def]
    exact Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ abs_nonneg _
  refine csInf_le_csInf hbdd
    ⟨worstCaseError d q (fun _ _ ↦ 0) (qmcWeights N), fun _ _ ↦ 0,
      fun _ ↦ halfOpenUnitCube_zero_mem d, rfl⟩
    (fun _ ⟨pts, hpts, hr⟩ ↦ ⟨pts, qmcWeights N, hpts, nonnegWeights_qmcWeights N, hr⟩)

/-- Monotonicity $\mathrm{disc}_p^{\mathrm{ext}}(N, d) \le
\mathrm{disc}_p^{\mathrm{ext},+}(N, d)$ (`tractvscurse_v7.tex`, Section 3). -/
theorem minExtremeDiscrepancy_le_nonneg (p : ℝ≥0∞) (N d : ℕ) :
    minExtremeDiscrepancy p N d ≤ minExtremeDiscrepancyNonneg p N d := by
  refine csInf_le_csInf ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact ENNReal.toReal_nonneg⟩
    ⟨extremeLpDiscrepancy p (fun _ _ ↦ 0) (qmcWeights N), fun _ _ ↦ 0, qmcWeights N,
      fun _ ↦ halfOpenUnitCube_zero_mem d, nonnegWeights_qmcWeights N, rfl⟩
    (fun _ ⟨pts, w, hpts, _, hr⟩ ↦ ⟨pts, w, hpts, hr⟩)

/-- Monotonicity $\mathrm{disc}_p^{\mathrm{ext},+}(N, d) \le
\mathrm{disc}_p^{\mathrm{ext},\mathrm{QMC}}(N, d)$ (`tractvscurse_v7.tex`, Section 3). -/
theorem minExtremeDiscrepancyNonneg_le_qmc (p : ℝ≥0∞) (N d : ℕ) :
    minExtremeDiscrepancyNonneg p N d ≤ minExtremeDiscrepancyQMC p N d := by
  refine csInf_le_csInf ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact ENNReal.toReal_nonneg⟩
    ⟨extremeLpDiscrepancy p (fun _ _ ↦ 0) (qmcWeights N), fun _ _ ↦ 0,
      fun _ ↦ halfOpenUnitCube_zero_mem d, rfl⟩
    (fun _ ⟨pts, hpts, hr⟩ ↦
      ⟨pts, qmcWeights N, hpts, nonnegWeights_qmcWeights N,
        hr.trans (classicalExtremeLpDiscrepancy_def p pts)⟩)

/-- Monotonicity $N_p^{\mathrm{disc}}(\varepsilon, d) \le
N_p^{\mathrm{disc},+}(\varepsilon, d)$ (`tractvscurse_v7.tex`, Section 3). -/
theorem inverseExtremeDiscrepancy_le_nonneg (p : ℝ≥0∞) (ε : ℝ) (d : ℕ) :
    inverseExtremeDiscrepancy p ε d ≤ inverseExtremeDiscrepancyNonneg p ε d := by
  refine le_iInf₂ fun N hN ↦ iInf₂_le N ((minExtremeDiscrepancy_le_nonneg p N d).trans hN)

/-- Monotonicity $N_p^{\mathrm{disc},+}(\varepsilon, d) \le
N_p^{\mathrm{disc},\mathrm{QMC}}(\varepsilon, d)$ (`tractvscurse_v7.tex`, Section 3). -/
theorem inverseExtremeDiscrepancyNonneg_le_qmc (p : ℝ≥0∞) (ε : ℝ) (d : ℕ) :
    inverseExtremeDiscrepancyNonneg p ε d ≤ inverseExtremeDiscrepancyQMC p ε d := by
  refine le_iInf₂ fun N hN ↦ iInf₂_le N ((minExtremeDiscrepancyNonneg_le_qmc p N d).trans hN)

/-- Monotonicity $N_q^{\mathrm{int}}(\varepsilon, d) \le
N_q^{\mathrm{int},+}(\varepsilon, d)$ (`tractvscurse_v7.tex`, Section 3). -/
theorem infoComplexity_le_nonneg (q : ℝ≥0∞) (ε : ℝ) (d : ℕ) :
    infoComplexity q ε d ≤ infoComplexityNonneg q ε d := by
  refine le_iInf₂ fun N hN ↦ iInf₂_le N ((minWorstCaseError_le_nonneg q N d).trans hN)

/-- Monotonicity $N_q^{\mathrm{int},+}(\varepsilon, d) \le
N_q^{\mathrm{int},\mathrm{QMC}}(\varepsilon, d)$ (`tractvscurse_v7.tex`, Section 3). -/
theorem infoComplexityNonneg_le_qmc (q : ℝ≥0∞) (ε : ℝ) (d : ℕ) :
    infoComplexityNonneg q ε d ≤ infoComplexityQMC q ε d := by
  refine le_iInf₂ fun N hN ↦ iInf₂_le N ((minWorstCaseErrorNonneg_le_qmc q N d).trans hN)

/-! ### Tensor-product spline fooling construction ($P_k$ and $f^*$) -/

private def unitSimplex2DLocal : Set (ℝ × ℝ) := {w : ℝ × ℝ | 0 ≤ w.1 ∧ w.1 ≤ w.2 ∧ w.2 ≤ 1}

private lemma arrowProd_preimage_simplexDomain_local (d : ℕ) :
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)) ⁻¹' (simplexDomain d) =
      Set.pi Set.univ (fun _ : Fin d ↦ unitSimplex2DLocal) := by
  ext w; dsimp [MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
  simp only [mem_preimage, mem_simplexDomain, QMC.unitCube_def, mem_pi, mem_univ,
    forall_true_left, mem_Icc, unitSimplex2DLocal, mem_ofPred_eq]
  exact ⟨fun ⟨ha, hb, hab⟩ j ↦ ⟨(ha j).1, hab j, (hb j).2⟩, fun h ↦
    ⟨fun j ↦ ⟨(h j).1, (h j).2.1.trans (h j).2.2⟩,
      fun j ↦ ⟨(h j).1.trans (h j).2.1, (h j).2.2⟩, fun j ↦ (h j).2.1⟩⟩

private lemma setIntegral_simplexDomain_prod_local {d : ℕ} (g : Fin d → ℝ × ℝ → ℝ) :
    ∫ z in simplexDomain d, ∏ j : Fin d, g j (z.1 j, z.2 j) =
      ∏ j : Fin d, ∫ w in unitSimplex2DLocal, g j w := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)
  have h1 := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)).setIntegral_preimage_emb
    e.measurableEmbedding (fun z ↦ ∏ j : Fin d, g j (z.1 j, z.2 j)) (simplexDomain d)
  rw [← h1, arrowProd_preimage_simplexDomain_local, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod (fun j w ↦ g j w)

private lemma setIntegral_simplexDomain_one_local (g : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ) :
    ∫ z in simplexDomain 1, g z =
      ∫ w in unitSimplex2DLocal, g (fun _ ↦ w.1, fun _ ↦ w.2) := by
  have h := setIntegral_simplexDomain_prod_local (d := 1)
    (fun _ w ↦ g (fun _ ↦ w.1, fun _ ↦ w.2))
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] at h
  rw [← h]; refine setIntegral_congr_fun (measurableSet_simplexDomain 1) fun z _ ↦ ?_
  congr 1; exact Prod.ext (funext fun i ↦ by fin_cases i; rfl) (funext fun i ↦ by fin_cases i; rfl)

/-- Tensor-product hat spline $P_{\boldsymbol{y}}(\boldsymbol{x}) =
\prod_{j=1}^d s_{y_j}(x_j)$ (`tractvscurse_v7.tex`, Section 5). -/
noncomputable def tensorSplineHat (p : ℝ) {d : ℕ} (y x : Fin d → ℝ) : ℝ :=
  ∏ j : Fin d, splineHat p (y j) (x j)

/-- Unapplied definition lemma for `tensorSplineHat`. -/
lemma tensorSplineHat_def (p : ℝ) {d : ℕ} (y x : Fin d → ℝ) :
    tensorSplineHat p y x = ∏ j : Fin d, splineHat p (y j) (x j) := by
  unfold tensorSplineHat; rfl

/-- Non-negativity $P_{\boldsymbol{y}}(\boldsymbol{x}) \ge 0$ for $\boldsymbol{y} \in [0,1]^d$. -/
lemma tensorSplineHat_nonneg {p : ℝ} (hp : 1 < p) {d : ℕ} {y : Fin d → ℝ}
    (hy : y ∈ QMC.unitCube d) (x : Fin d → ℝ) : 0 ≤ tensorSplineHat p y x := by
  rw [tensorSplineHat_def]
  exact Finset.prod_nonneg fun j _ ↦ splineHat_nonneg hp (hy j (mem_univ j))

/-- Diagonal interpolation $P_{\boldsymbol{y}}(\boldsymbol{y}) = h_d(\boldsymbol{y})$
for $\boldsymbol{y} \in [0, 1]^d$ (`tractvscurse_v7.tex`, Section 5). -/
lemma tensorSplineHat_self {p : ℝ} (hp : 1 < p) {d : ℕ} {y : Fin d → ℝ}
    (hy : y ∈ QMC.unitCube d) : tensorSplineHat p y y = worstCaseFunction p d y := by
  rw [tensorSplineHat_def, worstCaseFunction_def, indicator_of_mem hy,
    Finset.prod_congr rfl fun j _ ↦
      (splineHat_self hp (hy j (mem_univ j))).trans
        (univariateWorstCase_of_mem (hy j (mem_univ j))),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Membership $P_{\boldsymbol{y}} \in F_{d, q}$ for $\boldsymbol{y} \in [0, 1]^d$ and all
$q \in [1, \infty]$. -/
theorem inBoxSpace_tensorSplineHat {p : ℝ} {d : ℕ} (q : ℝ≥0∞) (y : Fin d → ℝ) :
    InBoxSpace d q (tensorSplineHat p y) := by
  let c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ :=
    fun z ↦ ∏ j : Fin d, splineRepresenter p (y j) (fun _ ↦ z.1 j, fun _ ↦ z.2 j)
  have hmeas : Measurable c := Finset.measurable_prod Finset.univ fun j _ ↦ by
    have h1 : Measurable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
        (fun _ : Fin 1 ↦ z.1 j, fun _ : Fin 1 ↦ z.2 j)) :=
      (measurable_pi_iff.2 fun _ ↦ (measurable_pi_apply j).comp measurable_fst).prodMk
        (measurable_pi_iff.2 fun _ ↦ (measurable_pi_apply j).comp measurable_snd)
    have h2 : Measurable (splineRepresenter p (y j)) := by
      by_cases hyj : y j ∈ Ioo (0 : ℝ) 1
      · rw [splineRepresenter_eq_indicator_of_mem_Ioo hyj]
        exact measurable_const.indicator (measurableSet_univariateSlice (y j))
      · rw [show splineRepresenter p (y j) = 0 from
          funext (splineRepresenter_eq_zero_of_notMem_Ioo hyj)]
        exact measurable_zero
    exact h2.comp h1
  let B : ℝ := ∏ j : Fin d,
    if y j ∈ Ioo (0 : ℝ) 1 then |univariateWorstCase p (y j) / (y j * (1 - y j))| else 0
  have hmem : MemLp c q (volume.restrict (simplexDomain d)) := by
    refine MemLp.of_bound hmeas.aestronglyMeasurable B (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [c, B]
    rw [Real.norm_eq_abs, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
      fun j _ ↦ abs_splineRepresenter_le p (y j) _
  refine ⟨c, hmem, fun x _ ↦ ?_⟩
  rw [tensorSplineHat_def, boxRepOperator_def]
  simp_rw [show ∀ z : (Fin d → ℝ) × (Fin d → ℝ),
      c z * (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) x =
        ∏ j : Fin d, (splineRepresenter p (y j) (fun _ ↦ z.1 j, fun _ ↦ z.2 j) *
          (Ico (z.1 j) (z.2 j)).indicator (fun _ ↦ (1 : ℝ)) (x j)) from fun z ↦ by
    dsimp only [c]; rw [indicator_halfOpenBox_eq_prod, ← Finset.prod_mul_distrib]]
  rw [setIntegral_simplexDomain_prod_local (fun j (w : ℝ × ℝ) ↦
    splineRepresenter p (y j) (fun _ ↦ w.1, fun _ ↦ w.2) *
      (Ico w.1 w.2).indicator (fun _ ↦ (1 : ℝ)) (x j))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [splineHat_def, boxRepOperator_def, setIntegral_simplexDomain_one_local]
  refine setIntegral_congr_fun ?_ fun w _ ↦ ?_
  · rw [show unitSimplex2DLocal = (fun w : ℝ × ℝ ↦ (fun _ : Fin 1 ↦ w.1, fun _ : Fin 1 ↦ w.2)) ⁻¹'
        simplexDomain 1 by
      ext w
      simp only [unitSimplex2DLocal, mem_ofPred_eq, mem_preimage, mem_simplexDomain,
        QMC.unitCube_def, mem_pi, mem_univ, forall_true_left, mem_Icc, Fin.forall_fin_one]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2.trans h3⟩, ⟨h1.trans h2, h3⟩, h2⟩,
        fun ⟨⟨h1, _⟩, ⟨_, h3⟩, h2⟩ ↦ ⟨h1, h2, h3⟩⟩]
    exact (measurableSet_simplexDomain 1).preimage
      ((measurable_pi_iff.2 fun _ ↦ measurable_fst).prodMk
        (measurable_pi_iff.2 fun _ ↦ measurable_snd))
  · simp only [indicator_halfOpenBox_eq_prod, Finset.univ_unique, Fin.default_eq_zero,
      Finset.prod_singleton]

/-- Box-norm bound $\|P_{\boldsymbol{y}}\|_{F_{d,q},\mathrm{box}} \le B_p^d$
for $\boldsymbol{y} \in [0, 1]^d$ and $p > 1$. -/
lemma boxNorm_tensorSplineHat_le {p : ℝ} (hp : 1 < p) {q : ℝ≥0∞}
    (hpq : (ENNReal.ofReal p).HolderConjugate q) {d : ℕ} {y : Fin d → ℝ}
    (hy : y ∈ QMC.unitCube d) : boxNorm d q (tensorSplineHat p y) ≤ normRatioMax p ^ d := by
  calc boxNorm d q (tensorSplineHat p y)
      ≤ ∏ j : Fin d, boxNorm 1 q (fun u : Fin 1 → ℝ ↦ splineHat p (y j) (u 0)) :=
        boxNorm_tensorProd_le hpq.symm.one_le (fun j t ↦ splineHat p (y j) t)
          fun j ↦ inBoxSpace_splineHat hp hpq (hy j (mem_univ j))
    _ ≤ ∏ _ : Fin d, normRatioMax p := Finset.prod_le_prod₀
        (fun j _ ↦ boxNorm_nonneg _)
        (fun j _ ↦ by
          have h := boxNorm_splineHat_le hp hpq (hy j (mem_univ j))
          rwa [boxNorm_univariateWorstCase hp hpq, mul_one] at h)
    _ = normRatioMax p ^ d := by simp

/-- Integral bound $I(P_{\boldsymbol{y}}) \le A_p^d e(0; F_{d,q})$
for $\boldsymbol{y} \in [0, 1]^d$ and $p > 1$. -/
lemma unitCubeIntegral_tensorSplineHat_le {p : ℝ} (hp : 1 < p) {q : ℝ≥0∞}
    (hpq : (ENNReal.ofReal p).HolderConjugate q) {d : ℕ} {y : Fin d → ℝ}
    (hy : y ∈ QMC.unitCube d) :
    unitCubeIntegral d (tensorSplineHat p y) ≤ integralRatioMax p ^ d * initialError d q := by
  have hpi : unitCubeIntegral d (tensorSplineHat p y) =
      ∏ j : Fin d, ∫ t in (0 : ℝ)..1, splineHat p (y j) t := by
    rw [unitCubeIntegral_def, QMC.volume_restrict_unitCube]
    simp_rw [tensorSplineHat_def]
    rw [MeasureTheory.integral_fintype_prod_eq_prod (fun j t ↦ splineHat p (y j) t)]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hterm_nonneg : ∀ j : Fin d, 0 ≤ ∫ t in (0 : ℝ)..1, splineHat p (y j) t := fun j ↦
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ splineHat_nonneg hp (hy j (mem_univ j))
  have hinit : initialError d q = (((p + 1) * (p + 2)) ^ (-(1 : ℝ) / p)) ^ d := by
    rw [initialError_eq_initialExtremeLpDiscrepancy hpq,
      initialExtremeLpDiscrepancy_eq_rpow hp.le d,
      ← Real.rpow_natCast (((p + 1) * (p + 2)) ^ _), ← Real.rpow_mul (by positivity)]
    congr 1; ring
  calc unitCubeIntegral d (tensorSplineHat p y)
      = ∏ j : Fin d, ∫ t in (0 : ℝ)..1, splineHat p (y j) t := hpi
    _ ≤ ∏ _ : Fin d, integralRatioMax p * ((p + 1) * (p + 2)) ^ (-(1 : ℝ) / p) :=
        Finset.prod_le_prod₀ (fun j _ ↦ hterm_nonneg j) fun j _ ↦ by
          rw [← integral_univariateWorstCase hp]
          exact integral_splineHat_le hp (hy j (mem_univ j))
    _ = integralRatioMax p ^ d * (((p + 1) * (p + 2)) ^ (-(1 : ℝ) / p)) ^ d := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
    _ = integralRatioMax p ^ d * initialError d q := by rw [hinit]

/-- The fooling function $f^* = \sum_{k=1}^N P_k$ (`tractvscurse_v7.tex`, Section 5). -/
noncomputable def curseFoolingFn (p : ℝ) {d N : ℕ} (pts : Fin N → Fin d → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∑ k : Fin N, tensorSplineHat p (pts k) x

/-- Unapplied definition lemma for `curseFoolingFn`. -/
lemma curseFoolingFn_def (p : ℝ) {d N : ℕ} (pts : Fin N → Fin d → ℝ) (x : Fin d → ℝ) :
    curseFoolingFn p pts x = ∑ k : Fin N, tensorSplineHat p (pts k) x := by
  unfold curseFoolingFn; rfl

private lemma inBoxSpace_finset_sum {ι : Type*} {s : Finset ι} {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {F : ι → (Fin d → ℝ) → ℝ} (hF : ∀ k ∈ s, InBoxSpace d q (F k)) :
    InBoxSpace d q (fun x ↦ ∑ k ∈ s, F k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, MemLp.zero, fun _ _ ↦ by simp [boxRepOperator_def]⟩
  | @insert a s ha ih =>
    obtain ⟨c₁, hc₁, he₁⟩ := hF a (Finset.mem_insert_self a s)
    obtain ⟨c₂, hc₂, he₂⟩ := ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)
    refine ⟨c₁ + c₂, hc₁.add hc₂, fun x hx ↦ ?_⟩
    simp_rw [Finset.sum_insert ha, he₁ hx, he₂ hx, boxRepOperator_def, Pi.add_apply, add_mul]
    exact (integral_add (integrable_mul_boxIndicator_local (hc₁.integrable hq) x)
      (integrable_mul_boxIndicator_local (hc₂.integrable hq) x)).symm

private lemma boxNorm_finset_sum_le {ι : Type*} {s : Finset ι} {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {F : ι → (Fin d → ℝ) → ℝ} (hF : ∀ k ∈ s, InBoxSpace d q (F k)) :
    boxNorm d q (fun x ↦ ∑ k ∈ s, F k x) ≤ ∑ k ∈ s, boxNorm d q (F k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : InBoxSpace d q (0 : (Fin d → ℝ) → ℝ) :=
      ⟨0, MemLp.zero, fun _ _ ↦ by simp [boxRepOperator_def]⟩
    exact ((boxNorm_eq_zero_iff hq h0).2 fun _ _ ↦ rfl).le
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha_in := hF a (Finset.mem_insert_self a s)
    have hs_in := inBoxSpace_finset_sum hq fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)
    exact (boxNorm_add_le hq ha_in hs_in).trans
      (add_le_add le_rfl (ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)))

/-- Membership $f^* \in F_{d, q}$ for all $q \in [1, \infty]$. -/
lemma inBoxSpace_curseFoolingFn (p : ℝ) {d N : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    (pts : Fin N → Fin d → ℝ) : InBoxSpace d q (curseFoolingFn p pts) := by
  change InBoxSpace d q (fun x ↦ ∑ k : Fin N, tensorSplineHat p (pts k) x)
  exact inBoxSpace_finset_sum hq fun k _ ↦ inBoxSpace_tensorSplineHat q (pts k)

/-- Box-norm bound $\|f^*\|_{F_{d,q},\mathrm{box}} \le N B_p^d$
(`tractvscurse_v7.tex`, Section 5). -/
lemma boxNorm_curseFoolingFn_le {p : ℝ} (hp : 1 < p) {d N : ℕ} {q : ℝ≥0∞}
    (hpq : (ENNReal.ofReal p).HolderConjugate q) {pts : Fin N → Fin d → ℝ}
    (hpts : ∀ k, pts k ∈ QMC.unitCube d) :
    boxNorm d q (curseFoolingFn p pts) ≤ (N : ℝ) * normRatioMax p ^ d := by
  calc boxNorm d q (curseFoolingFn p pts)
      ≤ ∑ k : Fin N, boxNorm d q (tensorSplineHat p (pts k)) :=
        boxNorm_finset_sum_le hpq.symm.one_le fun k _ ↦ inBoxSpace_tensorSplineHat q (pts k)
    _ ≤ ∑ _ : Fin N, normRatioMax p ^ d :=
        Finset.sum_le_sum fun k _ ↦ boxNorm_tensorSplineHat_le hp hpq (hpts k)
    _ = (N : ℝ) * normRatioMax p ^ d := by simp [Finset.card_univ, Fintype.card_fin]

/-- Integral bound $I(f^*) \le N A_p^d e(0; F_{d,q})$ (`tractvscurse_v7.tex`, Section 5). -/
lemma unitCubeIntegral_curseFoolingFn_le {p : ℝ} (hp : 1 < p) {d N : ℕ} {q : ℝ≥0∞}
    (hpq : (ENNReal.ofReal p).HolderConjugate q) {pts : Fin N → Fin d → ℝ}
    (hpts : ∀ k, pts k ∈ QMC.unitCube d) :
    unitCubeIntegral d (curseFoolingFn p pts) ≤
      (N : ℝ) * integralRatioMax p ^ d * initialError d q := by
  have hint_k : ∀ k : Fin N, IntegrableOn (tensorSplineHat p (pts k)) (QMC.unitCube d) volume :=
    fun k ↦ by
      obtain ⟨c, hc, heq⟩ := inBoxSpace_tensorSplineHat (p := p) q (pts k)
      exact (integrable_boxRepOperator hpq.symm.one_le hc).congr_fun heq.symm
        (QMC.measurableSet_unitCube d)
  rw [unitCubeIntegral_def]
  simp_rw [curseFoolingFn_def]
  rw [integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
  calc ∑ k : Fin N, ∫ x in QMC.unitCube d, tensorSplineHat p (pts k) x
      ≤ ∑ _ : Fin N, integralRatioMax p ^ d * initialError d q :=
        Finset.sum_le_sum fun k _ ↦ unitCubeIntegral_tensorSplineHat_le hp hpq (hpts k)
    _ = (N : ℝ) * integralRatioMax p ^ d * initialError d q := by
        simp [Finset.card_univ, Fintype.card_fin, mul_assoc]

/-- Non-negative quadrature comparison $Q_{\mathcal{P},\mathcal{A}^+}(h_d) \le
Q_{\mathcal{P},\mathcal{A}^+}(f^*)$ (`tractvscurse_v7.tex`, Section 5). -/
lemma quadratureRule_worstCaseFunction_le_fooling {p : ℝ} (hp : 1 < p) {d N : ℕ}
    {pts : Fin N → Fin d → ℝ} (hpts : ∀ k, pts k ∈ QMC.unitCube d) {weights : Fin N → ℝ}
    (hw : NonnegWeights weights) :
    quadratureRule pts weights (worstCaseFunction p d) ≤
      quadratureRule pts weights (curseFoolingFn p pts) := by
  rw [quadratureRule_def, quadratureRule_def]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hw k)
  rw [← tensorSplineHat_self hp (hpts k), curseFoolingFn_def]
  exact Finset.single_le_sum (fun j _ ↦ tensorSplineHat_nonneg hp (hpts j) (pts k))
    (Finset.mem_univ k)

/-! ### Error estimate and Theorems 4–5 (`thm:main2`, `thm:main3`) -/

private lemma abs_setIntegral_unitCube_boxRep_le {d : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ} (hc : MemLp c q (volume.restrict (simplexDomain d)))
    {x : Fin d → ℝ} :
    |boxRepOperator d c x| ≤ (eLpNorm c q (volume.restrict (simplexDomain d))).toReal := by
  have h1 : |boxRepOperator d c x| ≤ ∫ z in simplexDomain d, |c z| := by
    rw [boxRepOperator_def]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae
      (integrable_mul_boxIndicator_local (hc.integrable hq) x).norm (hc.integrable hq).norm
      (Filter.Eventually.of_forall fun z ↦ by
        dsimp only; rw [abs_mul]; by_cases h : x ∈ halfOpenBox z.1 z.2 <;> simp [h]))
  refine h1.trans ?_
  have hnorm1 : ∫ z in simplexDomain d, |c z| =
      (eLpNorm c 1 (volume.restrict (simplexDomain d))).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hc.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hc.aestronglyMeasurable]
    simp [Real.norm_eq_abs]
  rw [hnorm1]
  have hvol_le : (volume.restrict (simplexDomain d)) univ ≤ 1 := by
    rw [Measure.restrict_apply_univ]; exact volume_simplexDomain_le_one d
  have hexp : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal := by
    simp only [ENNReal.toReal_one, div_one, sub_nonneg]
    rcases eq_or_ne q ⊤ with rfl | hq_top
    · simp
    · rw [div_le_one (ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hq_top)]
      simpa using ENNReal.toReal_mono hq_top hq
  exact ENNReal.toReal_mono hc.eLpNorm_ne_top
    ((eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq hc.aestronglyMeasurable).trans
      (mul_le_of_le_one_right bot_le (ENNReal.rpow_le_one hvol_le hexp)))

private lemma abs_integrationError_le_boxNorm_mul_worstCaseError {d N : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {pts : Fin N → Fin d → ℝ} (hpts : ∀ k, pts k ∈ halfOpenUnitCube d) (weights : Fin N → ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : InBoxSpace d q f) :
    |integrationError pts weights f| ≤ boxNorm d q f * worstCaseError d q pts weights := by
  let S := {r : ℝ | ∃ g : (Fin d → ℝ) → ℝ,
    InBoxSpace d q g ∧ boxNorm d q g ≤ 1 ∧ r = |integrationError pts weights g|}
  have hbdd : BddAbove S := by
    refine ⟨2 * (1 + ∑ k : Fin N, |weights k|), ?_⟩
    rintro r ⟨g, hg, hgnorm, rfl⟩
    have hlt2 : boxNorm d q g < 2 := hgnorm.trans_lt (by norm_num)
    rw [boxNorm_def] at hlt2
    have hg_ne : {r : ℝ | ∃ c : (Fin d → ℝ) × (Fin d → ℝ) → ℝ,
        MemLp c q (volume.restrict (simplexDomain d)) ∧
          EqOn g (boxRepOperator d c) (QMC.unitCube d) ∧
            r = (eLpNorm c q (volume.restrict (simplexDomain d))).toReal}.Nonempty :=
      let ⟨c, hc, heq⟩ := hg; ⟨_, c, hc, heq, rfl⟩
    obtain ⟨m, ⟨c, hc, heq, rfl⟩, hm2⟩ := exists_lt_of_csInf_lt hg_ne hlt2
    have hpt : ∀ x ∈ QMC.unitCube d, |g x| ≤ 2 := fun x hx ↦
      (heq hx ▸ abs_setIntegral_unitCube_boxRep_le hq hc).trans hm2.le
    have hint_g : |unitCubeIntegral d g| ≤ 2 := by
      rw [unitCubeIntegral_def]
      refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on
        ((integrable_boxRepOperator hq hc).congr_fun heq.symm (QMC.measurableSet_unitCube d)).norm
        (integrableOn_const (hs := by rw [QMC.volume_unitCube]; exact ENNReal.one_ne_top))
        (QMC.measurableSet_unitCube d) fun x hx ↦ hpt x hx).trans_eq ?_)
      simp [Measure.real, QMC.volume_unitCube]
    have hquad_g : |quadratureRule pts weights g| ≤ 2 * ∑ k : Fin N, |weights k| := by
      rw [quadratureRule_def, Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul, mul_comm 2 |weights k|]
        exact mul_le_mul_of_nonneg_left
          (hpt _ (halfOpenUnitCube_subset_unitCube d (hpts k))) (abs_nonneg _))
    rw [integrationError_def]
    linarith [abs_sub (unitCubeIntegral d g) (quadratureRule pts weights g)]
  rcases eq_or_lt_of_le (boxNorm_nonneg f) with h0 | hpos
  · rw [← h0, zero_mul]
    have heq0 : EqOn f 0 (QMC.unitCube d) := (boxNorm_eq_zero_iff hq hf).1 h0.symm
    have hi0 : unitCubeIntegral d f = 0 := by
      rw [unitCubeIntegral_def, setIntegral_congr_fun (QMC.measurableSet_unitCube d) heq0]
      simp
    have hq0 : quadratureRule pts weights f = 0 := by
      rw [quadratureRule_def]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [heq0 (halfOpenUnitCube_subset_unitCube d (hpts k)), Pi.zero_apply, mul_zero]
    rw [integrationError_def, hi0, hq0, sub_zero, abs_zero]
  · obtain ⟨c, hc, heq⟩ := hf
    let g := (boxNorm d q f)⁻¹ • f
    have hg_in : InBoxSpace d q g :=
      ⟨(boxNorm d q f)⁻¹ • c, hc.const_smul _, fun x hx ↦ by
        simp only [g, Pi.smul_apply, smul_eq_mul, heq hx, boxRepOperator_def, mul_assoc,
          integral_const_mul]⟩
    have hg_norm : boxNorm d q g ≤ 1 := by
      dsimp only [g]
      rw [boxNorm_smul hq (boxNorm d q f)⁻¹ ⟨c, hc, heq⟩, abs_inv, abs_of_pos hpos,
        inv_mul_cancel₀ hpos.ne']
    have hg_le : |integrationError pts weights g| ≤ worstCaseError d q pts weights := by
      rw [worstCaseError_def]
      exact le_csSup hbdd ⟨g, hg_in, hg_norm, rfl⟩
    have hg_err : integrationError pts weights g =
        (boxNorm d q f)⁻¹ * integrationError pts weights f := by
      dsimp only [g]
      rw [integrationError_def, integrationError_def, unitCubeIntegral_def, unitCubeIntegral_def,
        quadratureRule_def, quadratureRule_def]
      simp_rw [Pi.smul_apply, smul_eq_mul, integral_const_mul, mul_left_comm (weights _),
        ← Finset.mul_sum, mul_sub]
    rw [hg_err, abs_mul, abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos] at hg_le
    exact hg_le

/-- Section 5 lower error estimate (`tractvscurse_v7.tex`, Section 5):
$e(Q_{\mathcal{P},\mathcal{A}^+}; F_{d,q}) \ge
\frac{(I(h_d) - I(f^*))_+}{2 \max(1, \|f^*\|_{F_{d,q},\mathrm{box}})}$. -/
theorem worstCaseError_ge_fooling_estimate {p : ℝ} (hp : 1 < p) {d N : ℕ} {q : ℝ≥0∞}
    (hpq : (ENNReal.ofReal p).HolderConjugate q) {pts : Fin N → Fin d → ℝ}
    (hpts : ∀ k, pts k ∈ halfOpenUnitCube d) {weights : Fin N → ℝ} (hw : NonnegWeights weights) :
    max (unitCubeIntegral d (worstCaseFunction p d) -
          unitCubeIntegral d (curseFoolingFn p pts)) 0 /
        (2 * max 1 (boxNorm d q (curseFoolingFn p pts))) ≤
      worstCaseError d q pts weights := by
  have hden_pos : 0 < 2 * max 1 (boxNorm d q (curseFoolingFn p pts)) := by positivity
  have hW_nonneg : 0 ≤ worstCaseError d q pts weights := by
    rw [worstCaseError_def]; exact Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ abs_nonneg _
  rcases le_or_gt (unitCubeIntegral d (worstCaseFunction p d) -
      unitCubeIntegral d (curseFoolingFn p pts)) 0 with hle0 | hpos
  · rw [max_eq_right hle0, zero_div]; exact hW_nonneg
  · rw [max_eq_left hpos.le, div_le_iff₀ hden_pos]
    have hq1 : 1 ≤ q := hpq.symm.one_le
    have hh_err := abs_integrationError_le_boxNorm_mul_worstCaseError hq1 hpts weights
      (inBoxSpace_worstCaseFunction hp.le hpq d)
    rw [boxNorm_worstCaseFunction hp.le hpq d, one_mul] at hh_err
    have hf_err := abs_integrationError_le_boxNorm_mul_worstCaseError hq1 hpts weights
      (inBoxSpace_curseFoolingFn p hq1 pts)
    have hq_cmp := quadratureRule_worstCaseFunction_le_fooling hp
      (fun k ↦ halfOpenUnitCube_subset_unitCube d (hpts k)) hw
    have herr_sum : unitCubeIntegral d (worstCaseFunction p d) -
        unitCubeIntegral d (curseFoolingFn p pts) ≤
        |integrationError pts weights (worstCaseFunction p d)| +
          |integrationError pts weights (curseFoolingFn p pts)| := by
      have hsub : unitCubeIntegral d (worstCaseFunction p d) -
          unitCubeIntegral d (curseFoolingFn p pts) ≤
          integrationError pts weights (worstCaseFunction p d) -
            integrationError pts weights (curseFoolingFn p pts) := by
        rw [integrationError_def, integrationError_def]; linarith
      linarith [le_abs_self (integrationError pts weights (worstCaseFunction p d)),
        neg_le_abs (integrationError pts weights (curseFoolingFn p pts))]
    have hmax : 1 + boxNorm d q (curseFoolingFn p pts) ≤
        2 * max 1 (boxNorm d q (curseFoolingFn p pts)) := by
      linarith [le_max_left 1 (boxNorm d q (curseFoolingFn p pts)),
        le_max_right 1 (boxNorm d q (curseFoolingFn p pts))]
    calc unitCubeIntegral d (worstCaseFunction p d) -
          unitCubeIntegral d (curseFoolingFn p pts)
        ≤ (1 + boxNorm d q (curseFoolingFn p pts)) * worstCaseError d q pts weights := by
          linarith
      _ ≤ (2 * max 1 (boxNorm d q (curseFoolingFn p pts))) * worstCaseError d q pts weights :=
          mul_le_mul_of_nonneg_right hmax hW_nonneg
      _ = worstCaseError d q pts weights * (2 * max 1 (boxNorm d q (curseFoolingFn p pts))) :=
          mul_comm _ _

/-- Lower bound for the $N$-th minimal worst-case error over non-negative weights
(`tractvscurse_v7.tex`, Section 5):
$e_q^+(N, d) \ge \frac{e(0; F_{d,q}) (1 - N A_p^d)_+}{2 \max(1, N B_p^d)}$. -/
theorem minWorstCaseErrorNonneg_ge {p : ℝ} (hp : 1 < p) {q : ℝ≥0∞}
    (hpq : (ENNReal.ofReal p).HolderConjugate q) (N d : ℕ) :
    initialError d q * max (1 - (N : ℝ) * integralRatioMax p ^ d) 0 /
        (2 * max 1 ((N : ℝ) * normRatioMax p ^ d)) ≤
      minWorstCaseErrorNonneg q N d := by
  refine le_csInf ⟨worstCaseError d q (fun _ _ ↦ 0) (qmcWeights N), fun _ _ ↦ 0, qmcWeights N,
      fun _ ↦ halfOpenUnitCube_zero_mem d, nonnegWeights_qmcWeights N, rfl⟩ ?_
  rintro r ⟨pts, weights, hpts, hw, rfl⟩
  have hpts_cube : ∀ k, pts k ∈ QMC.unitCube d :=
    fun k ↦ halfOpenUnitCube_subset_unitCube d (hpts k)
  have hinit_pos : 0 < initialError d q := by
    rw [initialError_eq_initialExtremeLpDiscrepancy hpq]
    exact initialExtremeLpDiscrepancy_pos hpq.one_le d
  have hIh : unitCubeIntegral d (worstCaseFunction p d) = initialError d q := by
    rw [unitCubeIntegral_worstCaseFunction hp.le d,
      initialError_eq_initialExtremeLpDiscrepancy hpq]
  have hnum : initialError d q * max (1 - (N : ℝ) * integralRatioMax p ^ d) 0 ≤
      max (unitCubeIntegral d (worstCaseFunction p d) -
        unitCubeIntegral d (curseFoolingFn p pts)) 0 := by
    have hcurse := unitCubeIntegral_curseFoolingFn_le hp hpq hpts_cube
    rw [← hIh] at hcurse
    rw [mul_max_of_nonneg _ _ hinit_pos.le, mul_zero, mul_sub, mul_one,
      mul_comm (initialError d q) ((N : ℝ) * integralRatioMax p ^ d), ← hIh]
    exact max_le_max (sub_le_sub_left hcurse _) le_rfl
  have hden : 2 * max 1 (boxNorm d q (curseFoolingFn p pts)) ≤
      2 * max 1 ((N : ℝ) * normRatioMax p ^ d) :=
    mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (boxNorm_curseFoolingFn_le hp hpq hpts_cube)) zero_le_two
  exact (div_le_div₀ (le_max_right _ _) hnum (by positivity) hden).trans
    (worstCaseError_ge_fooling_estimate hp hpq hpts hw)

/-- Quantitative lower bound for any $N$-point non-negative quadrature rule achieving relative
error $\varepsilon \in [0, 1/2)$ (`tractvscurse_v7.tex`, Section 5). -/
lemma curseBase_mul_le_of_minWorstCaseErrorNonneg_le {p : ℝ} (hp : 1 < p) {q : ℝ≥0∞}
    (hpq : (ENNReal.ofReal p).HolderConjugate q) {d N : ℕ} {ε : ℝ} (_hε0 : 0 ≤ ε)
    (hε : ε < 1 / 2) (hN : minWorstCaseErrorNonneg q N d ≤ ε * initialError d q) :
    curseBase p ^ d * (1 - 2 * ε) ≤ (N : ℝ) := by
  have hc1 : 1 < curseBase p := one_lt_curseBase hp
  have hc0 : 0 < curseBase p := zero_lt_one.trans hc1
  have hc_pow_pos : 0 < curseBase p ^ d := pow_pos hc0 d
  have hinit_pos : 0 < initialError d q := by
    rw [initialError_eq_initialExtremeLpDiscrepancy hpq]
    exact initialExtremeLpDiscrepancy_pos hpq.one_le d
  by_cases hNC : curseBase p ^ d ≤ (N : ℝ)
  · exact (mul_le_of_le_one_right hc_pow_pos.le (by linarith)).trans hNC
  · push Not at hNC
    have hNB : (N : ℝ) * normRatioMax p ^ d ≤ 1 := by
      have hB_le : normRatioMax p ^ d ≤ (curseBase p ^ d)⁻¹ := by
        rw [← inv_pow]
        exact pow_le_pow_left₀ (normRatioMax_pos hp).le (normRatioMax_le_inv_curseBase hp) d
      calc (N : ℝ) * normRatioMax p ^ d ≤ curseBase p ^ d * (curseBase p ^ d)⁻¹ :=
            mul_le_mul hNC.le hB_le (pow_nonneg (normRatioMax_pos hp).le d) hc_pow_pos.le
        _ = 1 := mul_inv_cancel₀ hc_pow_pos.ne'
    have hmax1 : max (1 : ℝ) ((N : ℝ) * normRatioMax p ^ d) = 1 := max_eq_left hNB
    have hNA_lt : (N : ℝ) * integralRatioMax p ^ d < 1 := by
      have hA_le : integralRatioMax p ^ d ≤ (curseBase p ^ d)⁻¹ := by
        rw [← inv_pow]
        exact pow_le_pow_left₀ (integralRatioMax_pos hp).le
          (integralRatioMax_le_inv_curseBase hp) d
      calc (N : ℝ) * integralRatioMax p ^ d < curseBase p ^ d * integralRatioMax p ^ d :=
            mul_lt_mul_of_pos_right hNC (pow_pos (integralRatioMax_pos hp) d)
        _ ≤ curseBase p ^ d * (curseBase p ^ d)⁻¹ :=
            mul_le_mul_of_nonneg_left hA_le hc_pow_pos.le
        _ = 1 := mul_inv_cancel₀ hc_pow_pos.ne'
    have hlb := (minWorstCaseErrorNonneg_ge hp hpq N d).trans hN
    rw [hmax1, mul_one, max_eq_left (sub_nonneg.2 hNA_lt.le), div_le_iff₀ zero_lt_two,
      mul_right_comm ε (initialError d q) 2, mul_comm (ε * 2) (initialError d q),
      mul_le_mul_iff_right₀ hinit_pos] at hlb
    have hA_pow_pos : 0 < integralRatioMax p ^ d := pow_pos (integralRatioMax_pos hp) d
    have h1 : 1 - 2 * ε ≤ (N : ℝ) * integralRatioMax p ^ d := by linarith
    have hdiv : (1 - 2 * ε) / integralRatioMax p ^ d ≤ (N : ℝ) :=
      (div_le_iff₀ hA_pow_pos).2 h1
    have hinv_pow : curseBase p ^ d ≤ (integralRatioMax p ^ d)⁻¹ := by
      rw [← inv_pow]
      refine pow_le_pow_left₀ hc0.le ?_ d
      simpa only [inv_inv] using
        (inv_le_inv₀ (inv_pos.2 hc0) (integralRatioMax_pos hp)).2
          (integralRatioMax_le_inv_curseBase hp)
    calc curseBase p ^ d * (1 - 2 * ε) ≤ (integralRatioMax p ^ d)⁻¹ * (1 - 2 * ε) :=
          mul_le_mul_of_nonneg_right hinv_pow (by linarith)
      _ = (1 - 2 * ε) / integralRatioMax p ^ d := by ring
      _ ≤ (N : ℝ) := hdiv

/-- Theorem 5 (`thm:main3`, `tractvscurse_v7.tex`, Section 4) with explicit base
$C_p > 1$: $N_q^{\mathrm{int},+}(\varepsilon, d) \ge \lceil C_p^d (1 - 2\varepsilon) \rceil \ge
C_p^d (1 - 2\varepsilon)$ for all $d \in \mathbb{N}$ and $\varepsilon \in [0, 1/2)$. -/
theorem infoComplexityNonneg_ge_curseBase {p : ℝ} (hp : 1 < p) {q : ℝ≥0∞}
    (hpq : (ENNReal.ofReal p).HolderConjugate q) (d : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε < 1 / 2) :
    (Nat.ceil (curseBase p ^ d * (1 - 2 * ε)) : ℕ∞) ≤ infoComplexityNonneg q ε d := by
  refine le_iInf₂ fun N hN ↦ ?_
  exact_mod_cast Nat.ceil_le.2 (curseBase_mul_le_of_minWorstCaseErrorNonneg_le hp hpq hε0 hε hN)

/-- Theorem 5 (`thm:main3`, `tractvscurse_v7.tex`, Section 4) quantified over
$q \in (1, \infty)$, producing the Hölder conjugate $p \in (1, \infty)$ and base $C_p > 1$. -/
theorem infoComplexityNonneg_curse {q : ℝ≥0∞} (hq1 : 1 < q) (hqtop : q ≠ ⊤) :
    ∃ p : ℝ, 1 < p ∧ (ENNReal.ofReal p).HolderConjugate q ∧ 1 < curseBase p ∧
      ∀ (d : ℕ) {ε : ℝ}, 0 ≤ ε → ε < 1 / 2 →
        (Nat.ceil (curseBase p ^ d * (1 - 2 * ε)) : ℕ∞) ≤ infoComplexityNonneg q ε d ∧
          ∀ N : ℕ, minWorstCaseErrorNonneg q N d ≤ ε * initialError d q →
            curseBase p ^ d * (1 - 2 * ε) ≤ (N : ℝ) := by
  have hq_real : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqtop hq1
  let p : ℝ := Real.conjExponent q.toReal
  have hpq_real : p.HolderConjugate q.toReal := (Real.HolderConjugate.conjExponent hq_real).symm
  have hp : 1 < p := hpq_real.lt
  have hpq : (ENNReal.ofReal p).HolderConjugate q := by
    simpa [ENNReal.ofReal_toReal hqtop] using hpq_real.ennrealOfReal
  exact ⟨p, hp, hpq, one_lt_curseBase hp, fun d ε hε0 hε ↦
    ⟨infoComplexityNonneg_ge_curseBase hp hpq d hε0 hε,
      fun N hN ↦ curseBase_mul_le_of_minWorstCaseErrorNonneg_le hp hpq hε0 hε hN⟩⟩

/-- QMC information complexity curse of dimensionality:
$N_q^{\mathrm{int},\mathrm{QMC}}(\varepsilon, d) \ge \lceil C_p^d (1 - 2\varepsilon) \rceil$. -/
theorem infoComplexityQMC_ge_curseBase {p : ℝ} (hp : 1 < p) {q : ℝ≥0∞}
    (hpq : (ENNReal.ofReal p).HolderConjugate q) (d : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε < 1 / 2) :
    (Nat.ceil (curseBase p ^ d * (1 - 2 * ε)) : ℕ∞) ≤ infoComplexityQMC q ε d :=
  (infoComplexityNonneg_ge_curseBase hp hpq d hε0 hε).trans (infoComplexityNonneg_le_qmc q ε d)

/-- Theorem 4 (`thm:main2`, `tractvscurse_v7.tex`, Section 4) with explicit base
$C_p > 1$: $N_p^{\mathrm{disc},+}(\varepsilon, d) \ge \lceil C_p^d (1 - 2\varepsilon) \rceil \ge
C_p^d (1 - 2\varepsilon)$ for all $d \in \mathbb{N}$ and $\varepsilon \in [0, 1/2)$. -/
theorem inverseExtremeDiscrepancyNonneg_ge_curseBase {p : ℝ} (hp : 1 < p) (d : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) :
    (Nat.ceil (curseBase p ^ d * (1 - 2 * ε)) : ℕ∞) ≤
      inverseExtremeDiscrepancyNonneg (ENNReal.ofReal p) ε d := by
  have hpq := (Real.HolderConjugate.conjExponent hp).ennrealOfReal
  rw [inverseExtremeDiscrepancyNonneg_eq_infoComplexityNonneg hpq]
  exact infoComplexityNonneg_ge_curseBase hp hpq d hε0 hε

/-- Theorem 4 (`thm:main2`, `tractvscurse_v7.tex`, Section 4): For every
$p \in (1, \infty)$ there exists $C_p > 1$ such that the inverse extreme $L_p$ discrepancy
for non-negative weights satisfies
$N_p^{\mathrm{disc},+}(\varepsilon, d) \ge C_p^d (1 - 2\varepsilon)$
for all $d \in \mathbb{N}$ and $\varepsilon \in [0, 1/2)$. -/
theorem inverseExtremeDiscrepancyNonneg_curse {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 1 < C ∧ ∀ (d : ℕ) {ε : ℝ}, 0 ≤ ε → ε < 1 / 2 →
      (Nat.ceil (C ^ d * (1 - 2 * ε)) : ℕ∞) ≤
        inverseExtremeDiscrepancyNonneg (ENNReal.ofReal p) ε d ∧
      ∀ N : ℕ, minExtremeDiscrepancyNonneg (ENNReal.ofReal p) N d ≤
          ε * initialExtremeLpDiscrepancy (ENNReal.ofReal p) d →
        C ^ d * (1 - 2 * ε) ≤ (N : ℝ) := by
  have hpq := (Real.HolderConjugate.conjExponent hp).ennrealOfReal
  refine ⟨curseBase p, one_lt_curseBase hp, fun d ε hε0 hε ↦
    ⟨inverseExtremeDiscrepancyNonneg_ge_curseBase hp d hε0 hε, fun N hN ↦ ?_⟩⟩
  rw [← minWorstCaseErrorNonneg_eq_minExtremeDiscrepancyNonneg hpq,
    ← initialError_eq_initialExtremeLpDiscrepancy hpq] at hN
  exact curseBase_mul_le_of_minWorstCaseErrorNonneg_le hp hpq hε0 hε hN

/-- QMC inverse extreme $L_p$ discrepancy curse of dimensionality:
$N_p^{\mathrm{disc},\mathrm{QMC}}(\varepsilon, d) \ge \lceil C_p^d (1 - 2\varepsilon) \rceil$. -/
theorem inverseExtremeDiscrepancyQMC_ge_curseBase {p : ℝ} (hp : 1 < p) (d : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) :
    (Nat.ceil (curseBase p ^ d * (1 - 2 * ε)) : ℕ∞) ≤
      inverseExtremeDiscrepancyQMC (ENNReal.ofReal p) ε d :=
  (inverseExtremeDiscrepancyNonneg_ge_curseBase hp d hε0 hε).trans
    (inverseExtremeDiscrepancyNonneg_le_qmc (ENNReal.ofReal p) ε d)

/-- Remark 4 specialization of Theorem 4 for $p \in (1, 8]$ with explicit closed-form
base $C_p^{\mathrm{exp}} = \frac{p}{p+2}\frac{2^p}{2^p-1}((p+1)(p+2)/4)^{1/p} > 1$. -/
theorem inverseExtremeDiscrepancyNonneg_ge_explicitCurseBase_of_le_eight {p : ℝ} (hp1 : 1 < p)
    (hp8 : p ≤ 8) (d : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) :
    (Nat.ceil (explicitCurseBase p ^ d * (1 - 2 * ε)) : ℕ∞) ≤
      inverseExtremeDiscrepancyNonneg (ENNReal.ofReal p) ε d := by
  rw [← curseBase_eq_explicitCurseBase_of_le_eight hp1 hp8]
  exact inverseExtremeDiscrepancyNonneg_ge_curseBase hp1 d hε0 hε

end Papers.arxiv_2602_19760
