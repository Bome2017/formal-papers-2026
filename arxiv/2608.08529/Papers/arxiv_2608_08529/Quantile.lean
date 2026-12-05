module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Maximum Spanning
   Trees of Random Geometric Graphs With Independent Edge Weights", arXiv:2608.08529 (v1),
   https://arxiv.org/abs/2608.08529v1. Original paper copyright (c) 2026 Ghurumuruhan Ganesan,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2608_08529/README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Pareto

/-!
# Edge-Weight Tail Probabilities, Generalized Quantiles, and Tail Regularity

This module formalizes the complementary cumulative distribution function (`ccdf`), the
atom-safe upper weight quantile (`weightQuantile`), and the power-law tail regularity condition
(`IsTailRegular`) for positive edge-weight laws on `ℝ`, together with quantile upper bounds,
uniform second-moment tail bounds, and `L²` integrability. Unlike
`PaperLib.Statistics.Survival.Defs.survivalFun` (`1 - cdf`, which is `1` on the zero measure)
and `TauCeti.Probability.Quantile.upperQuantile` (`sInf {x | t < cdf μ x}`), `ccdf` and
`weightQuantile` directly match the paper's right-open tail `μW.real (Set.Ioi x)` and `≥ 1 / z`
threshold.

## Main declarations

* `Papers.arxiv_2608_08529.ccdf`, `Papers.arxiv_2608_08529.ccdf_def`,
  `Papers.arxiv_2608_08529.ccdf_nonneg`, `Papers.arxiv_2608_08529.ccdf_le_one`,
  `Papers.arxiv_2608_08529.ccdf_antitone`, `Papers.arxiv_2608_08529.ccdf_zero_eq_one`,
  `Papers.arxiv_2608_08529.tendsto_ccdf_atTop`,
  `Papers.arxiv_2608_08529.measureReal_Ici_le_ccdf_of_lt`: complementary cumulative distribution
  function `ccdf μW x = μW.real (Set.Ioi x)` and its basic order and limit properties.
* `Papers.arxiv_2608_08529.weightQuantile`, `Papers.arxiv_2608_08529.weightQuantile_def`,
  `Papers.arxiv_2608_08529.weightQuantile_nonneg`,
  `Papers.arxiv_2608_08529.weightQuantile_eq_zero_of_pos_of_lt_one`,
  `Papers.arxiv_2608_08529.weightQuantile_pos_of_one_lt`,
  `Papers.arxiv_2608_08529.weightQuantile_mono`,
  `Papers.arxiv_2608_08529.inv_le_ccdf_of_lt_weightQuantile`,
  `Papers.arxiv_2608_08529.inv_le_ccdf_half_weightQuantile`,
  `Papers.arxiv_2608_08529.ccdf_lt_inv_of_weightQuantile_lt`,
  `Papers.arxiv_2608_08529.measureReal_Ici_lt_inv_of_gt_weightQuantile`: supremum-based weight
  quantile `weightQuantile μW z = sSup {x : ℝ | 0 < x ∧ z⁻¹ ≤ ccdf μW x}` and its tail
  inequalities, valid without continuity assumptions on `μW`.
* `Papers.arxiv_2608_08529.IsTailRegular`, `Papers.arxiv_2608_08529.isTailRegular_iff`,
  `Papers.arxiv_2608_08529.exists_const_weightQuantile_le_mul_rpow`,
  `Papers.arxiv_2608_08529.IsTailRegular.weightQuantile_le_const_mul_rpow`,
  `Papers.arxiv_2608_08529.IsTailRegular.measureReal_Ici_two_mul_le`,
  `Papers.arxiv_2608_08529.IsTailRegular.integrableOn_sq_Ioi`,
  `Papers.arxiv_2608_08529.IsTailRegular.integrable_sq`,
  `Papers.arxiv_2608_08529.IsTailRegular.memLp_two`,
  `Papers.arxiv_2608_08529.IsTailRegular.integrable_id`,
  `Papers.arxiv_2608_08529.exists_const_setIntegral_sq_Ioi_le`,
  `Papers.arxiv_2608_08529.IsTailRegular.setIntegral_sq_Ioi_le`: power-law tail regularity,
  polynomial quantile growth, closed-ray tail decay at integer multiples of the quantile, `L²`
  and `L¹` integrability for `s > 2`, and uniform tail second-moment bounds.
* `Papers.arxiv_2608_08529.exists_isProbabilityMeasure_ae_pos_isTailRegular`: non-vacuity witness
  via the Pareto probability law `paretoMeasure 1 3`.

## Source correspondence

Formalizes the edge-weight quantile and tail-regularity infrastructure from
`max_wt_mst15.tex`:
- `\label{h_def}`: `Papers.arxiv_2608_08529.weightQuantile`.
- `\label{dilpax}`: `Papers.arxiv_2608_08529.IsTailRegular`.
- `\label{betty_gilpin}`: `Papers.arxiv_2608_08529.IsTailRegular.measureReal_Ici_two_mul_le`.
- `\label{t_two_f}` and preceding integrability claims:
  `Papers.arxiv_2608_08529.IsTailRegular.integrable_id`,
  `Papers.arxiv_2608_08529.IsTailRegular.memLp_two`,
  `Papers.arxiv_2608_08529.IsTailRegular.setIntegral_sq_Ioi_le`.

## Formalization Notes

Statement notes on `max_wt_mst15.tex`:
- `\label{h_def}` writes `H(z) := max {x : F_c(x) ≥ 1 / z}`, which fails to exist when the weight
  distribution has atoms (e.g., a point mass at `w₀ > 0`, where `{x | 1 / z ≤ ccdf μW x}` is
  open on the right). `weightQuantile` uses `sSup` on `{x : ℝ | 0 < x ∧ z⁻¹ ≤ ccdf μW x}`,
  yielding right-tail upper bounds via `measureReal_Ici_lt_inv_of_gt_weightQuantile` and
  lower bounds via `inv_le_ccdf_half_weightQuantile`.
- `\label{betty_gilpin}` evaluates `ccdf` at `2 * H` and applies `\label{dilpax}` directly at
  `x = 2 * H`; in general, `weightQuantile μW z` need not exceed `x₀`, and at an atom the
  closed-ray probability can exceed `z⁻¹`. `IsTailRegular.measureReal_Ici_two_mul_le` handles both
  `(3 / 2) * weightQuantile μW z > x₀` and `≤ x₀` using `2 * x₀` and
  `weightQuantile μW z ≥ weightQuantile μW 2 > 0`.
- The Hölder argument for `\label{t_two_f}` produces a constant blowing up as `s₁ → s`;
  `IsTailRegular.setIntegral_sq_Ioi_le` establishes the bound with a constant depending only on
  `C`, `x₀`, and `s`, uniform over `L > 0` and `s₁ ∈ Set.Ioo 2 s`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_08529

/-! ### Complementary cumulative distribution function -/

/-- The complementary cumulative distribution function `ccdf μW x = μW.real (Set.Ioi x)` of a
Borel measure `μW` on `ℝ`. -/
noncomputable def ccdf (μW : Measure ℝ) (x : ℝ) : ℝ :=
  μW.real (Set.Ioi x)

/-- Unfolding lemma for `Papers.arxiv_2608_08529.ccdf`. -/
theorem ccdf_def (μW : Measure ℝ) (x : ℝ) : ccdf μW x = μW.real (Set.Ioi x) :=
  (rfl)

/-- The complementary cumulative distribution function is everywhere nonnegative. -/
@[simp]
theorem ccdf_nonneg (μW : Measure ℝ) (x : ℝ) : 0 ≤ ccdf μW x :=
  measureReal_nonneg

/-- For a zero or probability measure, `ccdf μW x` is at most `1`. -/
@[simp]
theorem ccdf_le_one (μW : Measure ℝ) [IsZeroOrProbabilityMeasure μW] (x : ℝ) :
    ccdf μW x ≤ 1 :=
  measureReal_le_one

/-- For a finite measure on `ℝ`, `ccdf μW` is antitone. -/
theorem ccdf_antitone (μW : Measure ℝ) [IsFiniteMeasure μW] : Antitone (ccdf μW) :=
  fun _ _ hxy ↦ measureReal_mono (Set.Ioi_subset_Ioi hxy)

/-- A probability measure supported on `(0, ∞)` has `ccdf μW 0 = 1`. -/
theorem ccdf_zero_eq_one (μW : Measure ℝ) [IsProbabilityMeasure μW]
    (hpos : ∀ᵐ w ∂μW, 0 < w) : ccdf μW 0 = 1 := by
  have heq : Set.Ioi (0 : ℝ) =ᵐ[μW] Set.univ := Filter.eventuallyEqSet_univ.2 hpos
  rw [ccdf_def, measureReal_congr heq, probReal_univ]

/-- For a finite measure on `ℝ`, `ccdf μW x` tends to `0` as `x → +∞`. -/
theorem tendsto_ccdf_atTop (μW : Measure ℝ) [IsFiniteMeasure μW] :
    Tendsto (ccdf μW) atTop (𝓝 0) := by
  have hinter : (⋂ x : ℝ, Set.Ioi x) = ∅ := by
    ext y
    simp only [Set.mem_iInter, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_forall,
      not_lt]
    exact ⟨y, le_rfl⟩
  have hmeas : Tendsto (fun x : ℝ ↦ μW (Set.Ioi x)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μW) (s := Set.Ioi)
      (fun _ ↦ measurableSet_Ioi.nullMeasurableSet) (fun _ _ h ↦ Set.Ioi_subset_Ioi h)
      ⟨0, measure_ne_top μW _⟩
    simpa only [Function.comp_def, hinter, measure_empty] using h
  have hreal : Tendsto (fun x : ℝ ↦ (μW (Set.Ioi x)).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmeas
  simpa only [ENNReal.toReal_zero, ← measureReal_def, ← ccdf_def] using hreal

/-- For a finite measure and `y < x`, `μW.real (Set.Ici x) ≤ ccdf μW y`. -/
theorem measureReal_Ici_le_ccdf_of_lt (μW : Measure ℝ) [IsFiniteMeasure μW] {y x : ℝ}
    (hyx : y < x) : μW.real (Set.Ici x) ≤ ccdf μW y :=
  measureReal_mono (Set.Ici_subset_Ioi.mpr hyx)

/-! ### Atom-safe weight quantile -/

/-- Upper weight quantile `weightQuantile μW z = sSup {x : ℝ | 0 < x ∧ z⁻¹ ≤ ccdf μW x}` at level
`z : ℝ`, using `sSup` rather than `max` so the definition remains valid for atomic weight
distributions. -/
noncomputable def weightQuantile (μW : Measure ℝ) (z : ℝ) : ℝ :=
  sSup {x : ℝ | 0 < x ∧ z⁻¹ ≤ ccdf μW x}

/-- Unfolding lemma for `Papers.arxiv_2608_08529.weightQuantile`. -/
theorem weightQuantile_def (μW : Measure ℝ) (z : ℝ) :
    weightQuantile μW z = sSup {x : ℝ | 0 < x ∧ z⁻¹ ≤ ccdf μW x} :=
  (rfl)

/-- The weight quantile `weightQuantile μW z` is nonnegative for all `μW` and `z`. -/
@[simp]
theorem weightQuantile_nonneg (μW : Measure ℝ) (z : ℝ) : 0 ≤ weightQuantile μW z :=
  Real.sSup_nonneg fun _ hx ↦ hx.1.le

private lemma bddAbove_setOf_inv_le_ccdf (μW : Measure ℝ) [IsFiniteMeasure μW] {z : ℝ}
    (hz : 0 < z) : BddAbove {x : ℝ | 0 < x ∧ z⁻¹ ≤ ccdf μW x} := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_ccdf_atTop μW).eventually (eventually_lt_nhds (inv_pos.mpr hz)))
  refine ⟨M, fun x hx ↦ le_of_not_gt fun hMx ↦ ?_⟩
  exact (hM x hMx.le).not_ge hx.2

/-- For a zero or probability measure and `0 < z < 1`, `weightQuantile μW z = 0`. -/
theorem weightQuantile_eq_zero_of_pos_of_lt_one (μW : Measure ℝ) [IsZeroOrProbabilityMeasure μW]
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : weightQuantile μW z = 0 := by
  have hinv : 1 < z⁻¹ := (one_lt_inv₀ hz0).mpr hz1
  have hempty : {x : ℝ | 0 < x ∧ z⁻¹ ≤ ccdf μW x} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx ↦ (hx.2.trans (ccdf_le_one μW x)).not_gt hinv
  rw [weightQuantile_def, hempty, Real.sSup_empty]

/-- For a probability measure supported on `(0, ∞)` and `1 < z`, `0 < weightQuantile μW z`. -/
theorem weightQuantile_pos_of_one_lt (μW : Measure ℝ) [IsProbabilityMeasure μW]
    (hpos : ∀ᵐ w ∂μW, 0 < w) {z : ℝ} (hz : 1 < z) : 0 < weightQuantile μW z := by
  have hz0 : 0 < z := zero_lt_one.trans hz
  have hinv : z⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz
  let s : ℕ → Set ℝ := fun k ↦ Set.Ioi (1 / ((k : ℝ) + 1))
  have hs_mono : Monotone s := fun m n hmn ↦
    Set.Ioi_subset_Ioi (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hs_union : (⋃ k : ℕ, s k) = Set.Ioi (0 : ℝ) := by
    ext w
    simp only [Set.mem_iUnion, Set.mem_Ioi, s]
    constructor
    · rintro ⟨k, hk⟩
      exact lt_trans (by positivity) hk
    · intro hw
      exact exists_nat_one_div_lt hw
  have htend_meas : Tendsto (fun k : ℕ ↦ μW (s k)) atTop (𝓝 (μW (Set.Ioi 0))) := by
    simpa only [Function.comp_def, hs_union] using tendsto_measure_iUnion_atTop hs_mono
  have hIoi0 : μW (Set.Ioi 0) = 1 := by
    rw [← ofReal_measureReal (μ := μW) (s := Set.Ioi 0), ← ccdf_def,
      ccdf_zero_eq_one μW hpos, ENNReal.ofReal_one]
  rw [hIoi0] at htend_meas
  have htend_real : Tendsto (fun k : ℕ ↦ ccdf μW (1 / ((k : ℝ) + 1))) atTop (𝓝 1) := by
    have h := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp htend_meas
    simpa only [s, ENNReal.toReal_one, Function.comp_def, ← measureReal_def, ← ccdf_def] using h
  obtain ⟨k, hk⟩ := (htend_real.eventually (eventually_gt_nhds hinv)).exists
  have hx0 : 0 < 1 / ((k : ℝ) + 1) := by positivity
  have hx_mem : 1 / ((k : ℝ) + 1) ∈ {x : ℝ | 0 < x ∧ z⁻¹ ≤ ccdf μW x} := ⟨hx0, hk.le⟩
  exact hx0.trans_le (le_csSup (bddAbove_setOf_inv_le_ccdf μW hz0) hx_mem)

/-- For a finite measure on `ℝ`, `weightQuantile μW` is monotone on `(0, ∞)`. -/
theorem weightQuantile_mono (μW : Measure ℝ) [IsFiniteMeasure μW] {z₁ z₂ : ℝ}
    (hz₁ : 0 < z₁) (hz : z₁ ≤ z₂) : weightQuantile μW z₁ ≤ weightQuantile μW z₂ := by
  set S₁ : Set ℝ := {x : ℝ | 0 < x ∧ z₁⁻¹ ≤ ccdf μW x}
  set S₂ : Set ℝ := {x : ℝ | 0 < x ∧ z₂⁻¹ ≤ ccdf μW x}
  by_cases hS₁ : S₁.Nonempty
  · have hz₂ : 0 < z₂ := hz₁.trans_le hz
    have hsub : S₁ ⊆ S₂ := fun x hx ↦
      ⟨hx.1, (inv_anti₀ hz₁ hz).trans hx.2⟩
    exact csSup_le_csSup (bddAbove_setOf_inv_le_ccdf μW hz₂) hS₁ hsub
  · have hempty : S₁ = ∅ := Set.not_nonempty_iff_eq_empty.mp hS₁
    rw [weightQuantile_def, show {x : ℝ | 0 < x ∧ z₁⁻¹ ≤ ccdf μW x} = S₁ from rfl,
      hempty, Real.sSup_empty]
    exact weightQuantile_nonneg μW z₂

/-- For a finite measure, any positive point strictly below `weightQuantile μW z` has tail
probability at least `z⁻¹`. -/
theorem inv_le_ccdf_of_lt_weightQuantile (μW : Measure ℝ) [IsFiniteMeasure μW] {z x : ℝ}
    (hx0 : 0 < x) (hx : x < weightQuantile μW z) : z⁻¹ ≤ ccdf μW x := by
  have hne : {y : ℝ | 0 < y ∧ z⁻¹ ≤ ccdf μW y}.Nonempty := by
    by_contra hempty
    have h0 : weightQuantile μW z = 0 := by
      rw [weightQuantile_def, Set.not_nonempty_iff_eq_empty.mp hempty, Real.sSup_empty]
    linarith
  obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup hne (by rwa [← weightQuantile_def])
  exact hy.2.trans (ccdf_antitone μW hxy.le)

/-- For a probability measure supported on `(0, ∞)` and `1 < z`, the tail probability at
`weightQuantile μW z / 2` is at least `z⁻¹`. -/
theorem inv_le_ccdf_half_weightQuantile (μW : Measure ℝ) [IsProbabilityMeasure μW]
    (hpos : ∀ᵐ w ∂μW, 0 < w) {z : ℝ} (hz : 1 < z) :
    z⁻¹ ≤ ccdf μW (weightQuantile μW z / 2) := by
  have hw : 0 < weightQuantile μW z := weightQuantile_pos_of_one_lt μW hpos hz
  exact inv_le_ccdf_of_lt_weightQuantile μW (half_pos hw) (half_lt_self hw)

/-- For a finite measure and `0 < z`, any point strictly above `weightQuantile μW z` has tail
probability strictly below `z⁻¹`. -/
theorem ccdf_lt_inv_of_weightQuantile_lt (μW : Measure ℝ) [IsFiniteMeasure μW] {z x : ℝ}
    (hz : 0 < z) (hx : weightQuantile μW z < x) : ccdf μW x < z⁻¹ := by
  have hx0 : 0 < x := (weightQuantile_nonneg μW z).trans_lt hx
  by_contra hle
  push Not at hle
  have hx_mem : x ∈ {y : ℝ | 0 < y ∧ z⁻¹ ≤ ccdf μW y} := ⟨hx0, hle⟩
  exact (le_csSup (bddAbove_setOf_inv_le_ccdf μW hz) hx_mem).not_gt hx

/-- For a finite measure and `0 < z`, any point strictly above `weightQuantile μW z` has
closed-ray tail probability strictly below `z⁻¹`. -/
theorem measureReal_Ici_lt_inv_of_gt_weightQuantile (μW : Measure ℝ) [IsFiniteMeasure μW]
    {z x : ℝ} (hz : 0 < z) (hx : weightQuantile μW z < x) : μW.real (Set.Ici x) < z⁻¹ := by
  let y : ℝ := (weightQuantile μW z + x) / 2
  have hwy : weightQuantile μW z < y := by dsimp [y]; linarith
  have hyx : y < x := by dsimp [y]; linarith
  exact (measureReal_Ici_le_ccdf_of_lt μW hyx).trans_lt (ccdf_lt_inv_of_weightQuantile_lt μW hz hwy)

/-! ### Power-law tail regularity -/

/-- Power-law tail regularity condition on `μW`: `0 < C`, `0 < x₀`, `0 < s`, and
`ccdf μW (a * x) ≤ (C / a ^ s) * ccdf μW x` for all `a > 1` and `x > x₀`. -/
@[expose]
def IsTailRegular (μW : Measure ℝ) (C x₀ s : ℝ) : Prop :=
  0 < C ∧ 0 < x₀ ∧ 0 < s ∧
    ∀ a > 1, ∀ x > x₀, ccdf μW (a * x) ≤ (C / a ^ s) * ccdf μW x

/-- Unfolding characterization of `Papers.arxiv_2608_08529.IsTailRegular`. -/
theorem isTailRegular_iff {μW : Measure ℝ} {C x₀ s : ℝ} :
    IsTailRegular μW C x₀ s ↔
      0 < C ∧ 0 < x₀ ∧ 0 < s ∧
        ∀ a > 1, ∀ x > x₀, ccdf μW (a * x) ≤ (C / a ^ s) * ccdf μW x :=
  Iff.rfl

/-- Positivity of the constant `C` in `IsTailRegular μW C x₀ s`. -/
theorem IsTailRegular.C_pos {μW : Measure ℝ} {C x₀ s : ℝ} (h : IsTailRegular μW C x₀ s) :
    0 < C :=
  h.1

/-- Positivity of the threshold `x₀` in `IsTailRegular μW C x₀ s`. -/
theorem IsTailRegular.x₀_pos {μW : Measure ℝ} {C x₀ s : ℝ} (h : IsTailRegular μW C x₀ s) :
    0 < x₀ :=
  h.2.1

/-- Positivity of the exponent `s` in `IsTailRegular μW C x₀ s`. -/
theorem IsTailRegular.s_pos {μW : Measure ℝ} {C x₀ s : ℝ} (h : IsTailRegular μW C x₀ s) :
    0 < s :=
  h.2.2.1

/-- Tail scaling inequality extracted from `IsTailRegular μW C x₀ s`. -/
theorem IsTailRegular.ccdf_mul_le {μW : Measure ℝ} {C x₀ s : ℝ}
    (h : IsTailRegular μW C x₀ s) {a x : ℝ} (ha : 1 < a) (hx : x₀ < x) :
    ccdf μW (a * x) ≤ (C / a ^ s) * ccdf μW x :=
  h.2.2.2 a ha x hx

/-- Uniform polynomial quantile upper bound for any `(C, x₀, s)`-tail-regular zero or probability
measure, with constant `D > 0` depending only on `C`, `x₀`, and `s`. -/
theorem exists_const_weightQuantile_le_mul_rpow {C x₀ s : ℝ}
    (hC : 0 < C) (hx₀ : 0 < x₀) (hs : 0 < s) :
    ∃ D > 0, ∀ {μW : Measure ℝ} [IsZeroOrProbabilityMeasure μW],
      IsTailRegular μW C x₀ s → ∀ z ≥ 1, weightQuantile μW z ≤ D * z ^ (1 / s) := by
  refine ⟨2 * x₀ * (C + 1) ^ (1 / s), by positivity, ?_⟩
  intro μW _ hreg z hz
  set D : ℝ := 2 * x₀ * (C + 1) ^ (1 / s)
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  have hinv_s : 0 < 1 / s := one_div_pos.mpr hs
  set S : Set ℝ := {x : ℝ | 0 < x ∧ z⁻¹ ≤ ccdf μW x}
  by_cases hS : S.Nonempty
  · refine csSup_le hS fun x hx ↦ le_of_not_gt fun hDx ↦ ?_
    have hz_rpow : 1 ≤ z ^ (1 / s) := Real.one_le_rpow hz hinv_s.le
    have hC_rpow : 1 < (C + 1) ^ (1 / s) :=
      Real.one_lt_rpow (by linarith) hinv_s
    have hx_gt : 2 * x₀ < x := by
      have hprod : 1 < (C + 1) ^ (1 / s) * z ^ (1 / s) := by nlinarith
      have h2x0 : 2 * x₀ < D * z ^ (1 / s) := by
        dsimp [D]
        rw [mul_assoc]
        exact lt_mul_of_one_lt_right (by positivity) hprod
      exact h2x0.trans hDx
    let a : ℝ := x / (2 * x₀)
    have ha1 : 1 < a := (one_lt_div (by positivity)).mpr hx_gt
    have ha_lower : ((C + 1) * z) ^ (1 / s) < a := by
      rw [Real.mul_rpow (by linarith) hz0.le]
      dsimp [a]
      rw [lt_div_iff₀ (by positivity)]
      calc
        (C + 1) ^ (1 / s) * z ^ (1 / s) * (2 * x₀) = D * z ^ (1 / s) := by
          dsimp [D]; ring
        _ < x := hDx
    have ha_pow : (C + 1) * z < a ^ s := by
      have hpow := Real.rpow_lt_rpow (by positivity) ha_lower hs
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hs.ne', Real.rpow_one] at hpow
    have hccdf : ccdf μW x ≤ C / a ^ s := by
      have hax : a * (2 * x₀) = x := div_mul_cancel₀ x (by positivity)
      have h1 := hreg.ccdf_mul_le ha1 (by linarith : x₀ < 2 * x₀)
      rw [hax] at h1
      have h2 : (C / a ^ s) * ccdf μW (2 * x₀) ≤ (C / a ^ s) * 1 :=
        mul_le_mul_of_nonneg_left (ccdf_le_one μW (2 * x₀)) (by positivity)
      linarith
    have hlt_inv : C / a ^ s < z⁻¹ := by
      have h1 : C / a ^ s < C / ((C + 1) * z) :=
        div_lt_div_of_pos_left hC (by positivity) ha_pow
      have h2 : C / ((C + 1) * z) < (C + 1) / ((C + 1) * z) :=
        div_lt_div_of_pos_right (by linarith) (by positivity)
      have h3 : (C + 1) / ((C + 1) * z) = z⁻¹ := by
        field_simp
      linarith
    exact hx.2.not_gt (hccdf.trans_lt hlt_inv)
  · have hempty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    rw [weightQuantile_def, show {x : ℝ | 0 < x ∧ z⁻¹ ≤ ccdf μW x} = S from rfl,
      hempty, Real.sSup_empty]
    positivity

/-- Polynomial upper bound on `weightQuantile μW z` for `z ≥ 1` when `μW` is a zero or
probability measure satisfying `IsTailRegular μW C x₀ s`. -/
theorem IsTailRegular.weightQuantile_le_const_mul_rpow {μW : Measure ℝ} {C x₀ s : ℝ}
    (hreg : IsTailRegular μW C x₀ s) [IsZeroOrProbabilityMeasure μW] :
    ∃ D > 0, ∀ z ≥ 1, weightQuantile μW z ≤ D * z ^ (1 / s) :=
  let ⟨D, hD, h⟩ := exists_const_weightQuantile_le_mul_rpow hreg.C_pos hreg.x₀_pos hreg.s_pos
  ⟨D, hD, fun z hz ↦ h hreg z hz⟩

/-- Closed-ray tail bound at integer multiples `2 * j * weightQuantile μW z` for `z ≥ 2` and
`1 ≤ j` when `μW` is a probability measure supported on `(0, ∞)` satisfying
`IsTailRegular μW C x₀ s`, safe in the presence of atoms and valid regardless of whether
`(3 / 2) * weightQuantile μW z` exceeds `x₀`. -/
theorem IsTailRegular.measureReal_Ici_two_mul_le {μW : Measure ℝ} {C x₀ s : ℝ}
    (hreg : IsTailRegular μW C x₀ s) [IsProbabilityMeasure μW]
    (hpos : ∀ᵐ w ∂μW, 0 < w) :
    ∃ K > 0, ∀ z ≥ 2, ∀ j : ℕ, 1 ≤ j →
      μW.real (Set.Ici (2 * (j : ℝ) * weightQuantile μW z)) ≤ K / ((j : ℝ) ^ s * z) := by
  have hC := hreg.C_pos
  have hx₀ := hreg.x₀_pos
  have hs := hreg.s_pos
  set w₂ : ℝ := weightQuantile μW 2
  have hw₂ : 0 < w₂ := weightQuantile_pos_of_one_lt μW hpos one_lt_two
  set K₁ : ℝ := (3 * x₀ / (2 * w₂)) ^ s
  set K₂ : ℝ := C / (3 * w₂ / (4 * x₀)) ^ s
  set K : ℝ := max C (max K₁ K₂)
  refine ⟨K, lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
  intro z hz j hj
  have hz0 : 0 < z := by linarith
  have hwz : w₂ ≤ weightQuantile μW z := weightQuantile_mono μW zero_lt_two hz
  have hw : 0 < weightQuantile μW z := hw₂.trans_le hwz
  have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  set w : ℝ := weightQuantile μW z
  have h2jw_gt : w < 2 * (j : ℝ) * w := by
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    nlinarith
  by_cases hbranch : x₀ < (3 / 2 : ℝ) * w
  · have hw32 : w < (3 / 2 : ℝ) * w := by linarith
    have ha1 : 1 < (5 / 4 : ℝ) * (j : ℝ) := by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      linarith
    have hmul_lt : ((5 / 4 : ℝ) * (j : ℝ)) * ((3 / 2 : ℝ) * w) < 2 * (j : ℝ) * w := by
      nlinarith
    have hmeas_le := measureReal_Ici_le_ccdf_of_lt μW hmul_lt
    have htail := hreg.ccdf_mul_le ha1 hbranch
    have hccdf_lt := ccdf_lt_inv_of_weightQuantile_lt μW hz0 hw32
    have hpow_le : (j : ℝ) ^ s ≤ ((5 / 4 : ℝ) * (j : ℝ)) ^ s :=
      Real.rpow_le_rpow hj0.le (by linarith) hs.le
    have hdiv_le : C / ((5 / 4 : ℝ) * (j : ℝ)) ^ s ≤ C / (j : ℝ) ^ s :=
      div_le_div_of_nonneg_left hC.le (Real.rpow_pos_of_pos hj0 s) hpow_le
    have h1 : (C / ((5 / 4 : ℝ) * (j : ℝ)) ^ s) * ccdf μW ((3 / 2 : ℝ) * w) ≤
        (C / (j : ℝ) ^ s) * z⁻¹ :=
      mul_le_mul hdiv_le hccdf_lt.le (ccdf_nonneg _ _) (by positivity)
    have h2 : (C / (j : ℝ) ^ s) * z⁻¹ = C / ((j : ℝ) ^ s * z) := by
      field_simp
    have h3 : C / ((j : ℝ) ^ s * z) ≤ K / ((j : ℝ) ^ s * z) :=
      div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    exact hmeas_le.trans (htail.trans (h1.trans (h2 ▸ h3)))
  · push Not at hbranch
    have hw_lt_2x0 : w < 2 * x₀ := by linarith
    by_cases hjw : 2 * (j : ℝ) * w ≤ 3 * x₀
    · have hj_le : (j : ℝ) ≤ 3 * x₀ / (2 * w₂) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have hpow_le : (j : ℝ) ^ s ≤ K₁ :=
        Real.rpow_le_rpow hj0.le hj_le hs.le
      have hmeas_lt := measureReal_Ici_lt_inv_of_gt_weightQuantile μW hz0 h2jw_gt
      have hinv_le : z⁻¹ ≤ K₁ / ((j : ℝ) ^ s * z) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hz0 (by positivity)]
        nlinarith [Real.rpow_pos_of_pos hj0 s]
      have hK_le : K₁ / ((j : ℝ) ^ s * z) ≤ K / ((j : ℝ) ^ s * z) :=
        div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
      exact hmeas_lt.le.trans (hinv_le.trans hK_le)
    · push Not at hjw
      let a : ℝ := (3 / 4 : ℝ) * ((j : ℝ) * w / x₀)
      have ha1 : 1 < a := by
        dsimp [a]
        have heq : (3 / 4 : ℝ) * ((j : ℝ) * w / x₀) = (3 * ((j : ℝ) * w)) / (4 * x₀) := by ring
        rw [heq, one_lt_div (by positivity)]
        linarith
      have hax_lt : a * (2 * x₀) < 2 * (j : ℝ) * w := by
        have hax_eq : a * (2 * x₀) = (3 / 2 : ℝ) * ((j : ℝ) * w) := by
          dsimp [a]; field_simp; ring
        rw [hax_eq]
        nlinarith
      have hmeas_le := measureReal_Ici_le_ccdf_of_lt μW hax_lt
      have htail := hreg.ccdf_mul_le ha1 (by linarith : x₀ < 2 * x₀)
      have hccdf_lt := ccdf_lt_inv_of_weightQuantile_lt μW hz0 hw_lt_2x0
      have ha_ge : (3 * w₂ / (4 * x₀)) * (j : ℝ) ≤ a := by
        dsimp [a]
        have hw_div : w₂ / x₀ ≤ w / x₀ := div_le_div_of_nonneg_right hwz hx₀.le
        calc
          (3 * w₂ / (4 * x₀)) * (j : ℝ) = (3 / 4 : ℝ) * ((j : ℝ) * (w₂ / x₀)) := by ring
          _ ≤ (3 / 4 : ℝ) * ((j : ℝ) * (w / x₀)) := by gcongr
          _ = (3 / 4 : ℝ) * ((j : ℝ) * w / x₀) := by ring
      have ha_pow : (3 * w₂ / (4 * x₀)) ^ s * (j : ℝ) ^ s ≤ a ^ s := by
        rw [← Real.mul_rpow (by positivity) hj0.le]
        exact Real.rpow_le_rpow (by positivity) ha_ge hs.le
      have hdiv_le : C / a ^ s ≤ K₂ / (j : ℝ) ^ s := by
        have hK2 : K₂ / (j : ℝ) ^ s = C / ((3 * w₂ / (4 * x₀)) ^ s * (j : ℝ) ^ s) := by
          dsimp [K₂]; rw [div_div]
        rw [hK2]
        exact div_le_div_of_nonneg_left hC.le (by positivity) ha_pow
      have h1 : (C / a ^ s) * ccdf μW (2 * x₀) ≤ (K₂ / (j : ℝ) ^ s) * z⁻¹ :=
        mul_le_mul hdiv_le hccdf_lt.le (ccdf_nonneg _ _) (by positivity)
      have h2 : (K₂ / (j : ℝ) ^ s) * z⁻¹ = K₂ / ((j : ℝ) ^ s * z) := by
        field_simp
      have h3 : K₂ / ((j : ℝ) ^ s * z) ≤ K / ((j : ℝ) ^ s * z) :=
        div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
      exact hmeas_le.trans (htail.trans (h1.trans (h2 ▸ h3)))

/-! ### Dyadic second-moment bounds and `L²` integrability -/

private lemma iOi_subset_dyadic_iUnion {M : ℝ} (hM : 0 < M) :
    Set.Ioi M ⊆ ⋃ k : ℕ, Set.Ioc ((2 : ℝ) ^ k * M) ((2 : ℝ) ^ (k + 1) * M) := by
  classical
  intro w hw
  have hwM : M < w := hw
  have hex : ∃ n : ℕ, w ≤ (2 : ℝ) ^ n * M := by
    obtain ⟨n, hn⟩ := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually
      (eventually_ge_atTop (w / M)) |>.exists
    exact ⟨n, (div_le_iff₀ hM).mp hn⟩
  let n : ℕ := Nat.find hex
  have hn_spec : w ≤ (2 : ℝ) ^ n * M := Nat.find_spec hex
  have hn_ne : n ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_mul] at hn_spec
    exact hwM.not_ge hn_spec
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
  rw [hk] at hn_spec
  have hk_lt : (2 : ℝ) ^ k * M < w :=
    lt_of_not_ge (Nat.find_min hex (show k < n by rw [hk]; exact Nat.lt_succ_self k))
  exact Set.mem_iUnion.mpr ⟨k, hk_lt, hn_spec⟩

private lemma ccdf_two_pow_mul_le {μW : Measure ℝ} {C x₀ s M : ℝ}
    (hreg : IsTailRegular μW C x₀ s) (hM : x₀ < M) (k : ℕ) :
    ccdf μW ((2 : ℝ) ^ k * M) ≤ (max 1 C / ((2 : ℝ) ^ k) ^ s) * ccdf μW M := by
  by_cases hk : k = 0
  · subst hk
    simp only [pow_zero, one_mul, Real.one_rpow, div_one]
    exact le_mul_of_one_le_left (ccdf_nonneg _ _) (le_max_left 1 C)
  · have ha : (1 : ℝ) < (2 : ℝ) ^ k := one_lt_pow₀ one_lt_two hk
    have h1 := hreg.ccdf_mul_le ha hM
    have h2 : C / ((2 : ℝ) ^ k) ^ s ≤ max 1 C / ((2 : ℝ) ^ k) ^ s :=
      div_le_div_of_nonneg_right (le_max_right 1 C) (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (ccdf_nonneg _ _))

private lemma setLIntegral_ofReal_sq_Ioi_dyadic {μW : Measure ℝ} [IsFiniteMeasure μW]
    {C x₀ s M : ℝ} (hreg : IsTailRegular μW C x₀ s) (hs : 2 < s) (hM : 2 * x₀ ≤ M) :
    ∫⁻ w in Set.Ioi M, ENNReal.ofReal (w ^ 2) ∂μW ≤
      ENNReal.ofReal (4 * max 1 C / (1 - 4 / (2 : ℝ) ^ s) * M ^ 2 * ccdf μW M) := by
  have hC := hreg.C_pos
  have hx₀ := hreg.x₀_pos
  have hM0 : 0 < M := by linarith
  have hMx₀ : x₀ < M := by linarith
  set C' : ℝ := max 1 C
  have hC'_pos : 0 < C' := by positivity
  set r : ℝ := 4 / (2 : ℝ) ^ s
  have hr_nonneg : 0 ≤ r := by positivity
  have h4_lt : (4 : ℝ) < (2 : ℝ) ^ s := by
    have h := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hs
    simpa only [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] using h
  have hr_lt_one : r < 1 := (div_lt_one (by positivity)).mpr h4_lt
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
  set A : ℝ := 4 * C' * M ^ 2 * ccdf μW M
  have hA_nonneg : 0 ≤ A := by dsimp [A]; exact mul_nonneg (by positivity) (ccdf_nonneg _ _)
  have hterm : ∀ k : ℕ,
      ∫⁻ w in Set.Ioc ((2 : ℝ) ^ k * M) ((2 : ℝ) ^ (k + 1) * M),
        ENNReal.ofReal (w ^ 2) ∂μW ≤ ENNReal.ofReal (A * r ^ k) := by
    intro k
    have hupper : ∀ w ∈ Set.Ioc ((2 : ℝ) ^ k * M) ((2 : ℝ) ^ (k + 1) * M),
        ENNReal.ofReal (w ^ 2) ≤ ENNReal.ofReal (((2 : ℝ) ^ (k + 1) * M) ^ 2) := by
      intro w hw
      have hw0 : 0 ≤ w := le_trans (by positivity) hw.1.le
      exact ENNReal.ofReal_le_ofReal (sq_le_sq' (by linarith [hw.2]) hw.2)
    have h1 : ∫⁻ w in Set.Ioc ((2 : ℝ) ^ k * M) ((2 : ℝ) ^ (k + 1) * M),
        ENNReal.ofReal (w ^ 2) ∂μW ≤
        ENNReal.ofReal (((2 : ℝ) ^ (k + 1) * M) ^ 2) *
          μW (Set.Ioc ((2 : ℝ) ^ k * M) ((2 : ℝ) ^ (k + 1) * M)) := by
      refine (setLIntegral_mono' measurableSet_Ioc hupper).trans ?_
      rw [setLIntegral_const]
    have hmeas : μW (Set.Ioc ((2 : ℝ) ^ k * M) ((2 : ℝ) ^ (k + 1) * M)) ≤
        ENNReal.ofReal (ccdf μW ((2 : ℝ) ^ k * M)) := by
      rw [ccdf_def, ofReal_measureReal]
      exact measure_mono fun _ hw ↦ hw.1
    have h2 : ENNReal.ofReal (((2 : ℝ) ^ (k + 1) * M) ^ 2) *
        μW (Set.Ioc ((2 : ℝ) ^ k * M) ((2 : ℝ) ^ (k + 1) * M)) ≤
        ENNReal.ofReal (((2 : ℝ) ^ (k + 1) * M) ^ 2 * ccdf μW ((2 : ℝ) ^ k * M)) := by
      rw [ENNReal.ofReal_mul (sq_nonneg _)]
      gcongr
    have halg : ((2 : ℝ) ^ (k + 1) * M) ^ 2 * ccdf μW ((2 : ℝ) ^ k * M) ≤ A * r ^ k := by
      have hccdf := ccdf_two_pow_mul_le hreg hMx₀ k
      have hpow_eq : ((2 : ℝ) ^ (k + 1) * M) ^ 2 = 4 * (4 : ℝ) ^ k * M ^ 2 := by
        calc
          ((2 : ℝ) ^ (k + 1) * M) ^ 2 = ((2 : ℝ) ^ (k + 1)) ^ 2 * M ^ 2 := by rw [mul_pow]
          _ = ((2 : ℝ) ^ k * 2) ^ 2 * M ^ 2 := by rw [pow_succ 2 k]
          _ = 4 * ((2 : ℝ) ^ k) ^ 2 * M ^ 2 := by ring
          _ = 4 * (4 : ℝ) ^ k * M ^ 2 := by
            rw [← pow_mul, mul_comm k 2, pow_mul]
            norm_num
      have hden_eq : ((2 : ℝ) ^ k) ^ s = ((2 : ℝ) ^ s) ^ k := by
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by positivity), mul_comm,
          Real.rpow_mul (by positivity), Real.rpow_natCast]
      have hr_eq : (4 : ℝ) ^ k / ((2 : ℝ) ^ k) ^ s = r ^ k := by
        rw [hden_eq, div_pow]
      calc
        ((2 : ℝ) ^ (k + 1) * M) ^ 2 * ccdf μW ((2 : ℝ) ^ k * M)
            ≤ (4 * (4 : ℝ) ^ k * M ^ 2) * ((C' / ((2 : ℝ) ^ k) ^ s) * ccdf μW M) := by
              rw [hpow_eq]
              exact mul_le_mul_of_nonneg_left hccdf (by positivity)
        _ = A * ((4 : ℝ) ^ k / ((2 : ℝ) ^ k) ^ s) := by dsimp [A]; ring
        _ = A * r ^ k := by rw [hr_eq]
    exact h1.trans (h2.trans (ENNReal.ofReal_le_ofReal halg))
  have hsum_eq : ∑' k : ℕ, ENNReal.ofReal (A * r ^ k) =
      ENNReal.ofReal (4 * C' / (1 - r) * M ^ 2 * ccdf μW M) := by
    have hsumm : Summable (fun k : ℕ ↦ A * r ^ k) :=
      (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left A
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsumm,
      tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt_one]
    congr 1
    dsimp [A]
    ring
  calc
    ∫⁻ w in Set.Ioi M, ENNReal.ofReal (w ^ 2) ∂μW
        ≤ ∫⁻ w in ⋃ k : ℕ, Set.Ioc ((2 : ℝ) ^ k * M) ((2 : ℝ) ^ (k + 1) * M),
          ENNReal.ofReal (w ^ 2) ∂μW := lintegral_mono_set (iOi_subset_dyadic_iUnion hM0)
    _ ≤ ∑' k : ℕ, ∫⁻ w in Set.Ioc ((2 : ℝ) ^ k * M) ((2 : ℝ) ^ (k + 1) * M),
          ENNReal.ofReal (w ^ 2) ∂μW := lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (A * r ^ k) := tsum_le_tsum hterm
    _ = ENNReal.ofReal (4 * C' / (1 - r) * M ^ 2 * ccdf μW M) := hsum_eq

/-- On `(L, ∞)` with `L > 0`, `w ↦ w ^ 2` is integrable for a finite measure satisfying
`IsTailRegular μW C x₀ s` with `s > 2`. -/
theorem IsTailRegular.integrableOn_sq_Ioi {μW : Measure ℝ} {C x₀ s : ℝ}
    (hreg : IsTailRegular μW C x₀ s) [IsFiniteMeasure μW] (hs : 2 < s) {L : ℝ} (hL : 0 < L) :
    IntegrableOn (fun w ↦ w ^ 2) (Set.Ioi L) μW := by
  set M : ℝ := max L (2 * x₀)
  have hsub : Set.Ioi L ⊆ Set.Ioc L M ∪ Set.Ioi M := fun w hw ↦ by
    rcases le_or_gt w M with hwM | hwM
    · exact Or.inl ⟨hw, hwM⟩
    · exact Or.inr hwM
  have h1 : IntegrableOn (fun w ↦ w ^ 2) (Set.Ioc L M) μW := by
    refine ⟨(continuous_pow 2).measurable.aestronglyMeasurable, ?_⟩
    have hle : ∫⁻ w in Set.Ioc L M, ‖w ^ 2‖ₑ ∂μW ≤
        ENNReal.ofReal (M ^ 2) * μW (Set.Ioc L M) := by
      refine (setLIntegral_mono' measurableSet_Ioc fun w hw ↦ ?_).trans (by rw [setLIntegral_const])
      have hw0 : 0 ≤ w := (hL.trans hw.1).le
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg w)]
      exact ENNReal.ofReal_le_ofReal (sq_le_sq' (by linarith [hw.2]) hw.2)
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μW _))
  have h2 : IntegrableOn (fun w ↦ w ^ 2) (Set.Ioi M) μW := by
    refine ⟨(continuous_pow 2).measurable.aestronglyMeasurable, ?_⟩
    have heq : ∫⁻ w in Set.Ioi M, ‖w ^ 2‖ₑ ∂μW =
        ∫⁻ w in Set.Ioi M, ENNReal.ofReal (w ^ 2) ∂μW := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg w)]
    change (∫⁻ w in Set.Ioi M, ‖w ^ 2‖ₑ ∂μW) < ⊤
    rw [heq]
    exact (setLIntegral_ofReal_sq_Ioi_dyadic hreg hs (le_max_right L (2 * x₀))).trans_lt
      ENNReal.ofReal_lt_top
  exact (h1.union h2).mono_set hsub

/-- For a finite measure with a.e. positive weights satisfying `IsTailRegular μW C x₀ s` and
`s > 2`, `w ↦ w ^ 2` is integrable. -/
theorem IsTailRegular.integrable_sq {μW : Measure ℝ} {C x₀ s : ℝ}
    (hreg : IsTailRegular μW C x₀ s) [IsFiniteMeasure μW] (hpos : ∀ᵐ w ∂μW, 0 < w)
    (hs : 2 < s) : Integrable (fun w ↦ w ^ 2) μW := by
  have hx₀ := hreg.x₀_pos
  have h1 : IntegrableOn (fun w ↦ w ^ 2) (Set.Iic (2 * x₀)) μW := by
    refine ⟨(continuous_pow 2).measurable.aestronglyMeasurable, ?_⟩
    have hae : ∀ᵐ w ∂μW.restrict (Set.Iic (2 * x₀)), ‖w ^ 2‖ₑ ≤ ENNReal.ofReal ((2 * x₀) ^ 2) := by
      filter_upwards [ae_restrict_of_ae hpos, ae_restrict_mem measurableSet_Iic] with w hw0 hwM
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg w)]
      exact ENNReal.ofReal_le_ofReal (sq_le_sq' (by linarith) hwM)
    have hle : ∫⁻ w in Set.Iic (2 * x₀), ‖w ^ 2‖ₑ ∂μW ≤
        ENNReal.ofReal ((2 * x₀) ^ 2) * μW (Set.Iic (2 * x₀)) := by
      refine (lintegral_mono_ae hae).trans ?_
      rw [lintegral_const, Measure.restrict_apply_univ]
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μW _))
  have h2 : IntegrableOn (fun w ↦ w ^ 2) (Set.Ioi (2 * x₀)) μW :=
    hreg.integrableOn_sq_Ioi hs (by linarith)
  rw [← integrableOn_univ, show (Set.univ : Set ℝ) = Set.Iic (2 * x₀) ∪ Set.Ioi (2 * x₀) from
    (Set.Iic_union_Ioi).symm]
  exact h1.union h2

/-- For a finite measure with a.e. positive weights satisfying `IsTailRegular μW C x₀ s` and
`s > 2`, `id` belongs to `L²(μW)`. -/
theorem IsTailRegular.memLp_two {μW : Measure ℝ} {C x₀ s : ℝ}
    (hreg : IsTailRegular μW C x₀ s) [IsFiniteMeasure μW] (hpos : ∀ᵐ w ∂μW, 0 < w)
    (hs : 2 < s) : MemLp id 2 μW :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
    (hreg.integrable_sq hpos hs)

/-- For a finite measure with a.e. positive weights satisfying `IsTailRegular μW C x₀ s` and
`s > 2`, `id` is `μW`-integrable. -/
theorem IsTailRegular.integrable_id {μW : Measure ℝ} {C x₀ s : ℝ}
    (hreg : IsTailRegular μW C x₀ s) [IsFiniteMeasure μW] (hpos : ∀ᵐ w ∂μW, 0 < w)
    (hs : 2 < s) : Integrable id μW :=
  (hreg.memLp_two hpos hs).integrable one_le_two

/-- Uniform tail second-moment bound for any `(C, x₀, s)`-tail-regular zero or probability
measure with `s > 2`: the constant `K > 0` depends only on `C`, `x₀`, and `s`, and is
independent of the cutoff `L > 0`, exponent `s₁ ∈ Set.Ioo 2 s`, and measure `μW`. -/
theorem exists_const_setIntegral_sq_Ioi_le {C x₀ s : ℝ}
    (hC : 0 < C) (hx₀ : 0 < x₀) (hs : 2 < s) :
    ∃ K > 0, ∀ {μW : Measure ℝ} [IsZeroOrProbabilityMeasure μW],
      IsTailRegular μW C x₀ s → ∀ L > 0, ∀ s₁ ∈ Set.Ioo 2 s,
        ∫ w in Set.Ioi L, w ^ 2 ∂μW ≤ K * (ccdf μW L) ^ (1 - 2 / s₁) := by
  set C' : ℝ := max 1 C
  set r : ℝ := 4 / (2 : ℝ) ^ s
  have h4_lt : (4 : ℝ) < (2 : ℝ) ^ s := by
    have h := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hs
    simpa only [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] using h
  have h1r_pos : 0 < 1 - r := sub_pos.mpr ((div_lt_one (by positivity)).mpr h4_lt)
  set D_dyad : ℝ := 4 * C' / (1 - r)
  set K₁ : ℝ := 4 * x₀ ^ 2 + D_dyad * 4 * x₀ ^ 2
  set K₂ : ℝ := D_dyad * 4 * x₀ ^ 2 * C ^ (2 / s)
  set K : ℝ := max K₁ K₂
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left K₁ K₂)
  refine ⟨K, hK_pos, ?_⟩
  intro μW _ hreg L hL s₁ hs₁
  have hs₁_pos : 0 < s₁ := by linarith [hs₁.1]
  have hs_pos : 0 < s := by linarith
  have hexp_pos : 0 < 1 - 2 / s₁ := by
    rw [sub_pos, div_lt_one hs₁_pos]
    exact hs₁.1
  have hexp_le_one : 1 - 2 / s₁ ≤ 1 := by
    have : 0 < 2 / s₁ := by positivity
    linarith
  have hexp_le_s : 1 - 2 / s₁ ≤ 1 - 2 / s := by
    have : 2 / s < 2 / s₁ := div_lt_div_of_pos_left zero_lt_two hs₁_pos hs₁.2
    linarith
  have hccdf_le1 : ccdf μW L ≤ 1 := ccdf_le_one μW L
  have hccdf_pow_ge1 : ccdf μW L ≤ (ccdf μW L) ^ (1 - 2 / s₁) := by
    by_cases h0 : ccdf μW L = 0
    · simp [h0, hexp_pos.ne']
    · have hpos_c : 0 < ccdf μW L := lt_of_le_of_ne (ccdf_nonneg _ _) (Ne.symm h0)
      calc
        ccdf μW L = (ccdf μW L) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (ccdf μW L) ^ (1 - 2 / s₁) :=
          Real.rpow_le_rpow_of_exponent_ge hpos_c hccdf_le1 hexp_le_one
  have hint_eq : ∫ w in Set.Ioi L, w ^ 2 ∂μW =
      (∫⁻ w in Set.Ioi L, ENNReal.ofReal (w ^ 2) ∂μW).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      (continuous_pow 2).aestronglyMeasurable.restrict
  rw [hint_eq]
  by_cases hL2 : L ≤ 2 * x₀
  · have hpart : Set.Ioi L ⊆ Set.Ioc L (2 * x₀) ∪ Set.Ioi (2 * x₀) := fun w hw ↦ by
      rcases le_or_gt w (2 * x₀) with hw2 | hw2
      · exact Or.inl ⟨hw, hw2⟩
      · exact Or.inr hw2
    have hpiece1 : ∫⁻ w in Set.Ioc L (2 * x₀), ENNReal.ofReal (w ^ 2) ∂μW ≤
        ENNReal.ofReal (4 * x₀ ^ 2 * ccdf μW L) := by
      have hupper : ∀ w ∈ Set.Ioc L (2 * x₀),
          ENNReal.ofReal (w ^ 2) ≤ ENNReal.ofReal (4 * x₀ ^ 2) := by
        intro w hw
        have hw0 : 0 ≤ w := (hL.trans hw.1).le
        have hsq : w ^ 2 ≤ 4 * x₀ ^ 2 := by nlinarith [hw.2]
        exact ENNReal.ofReal_le_ofReal hsq
      have h1 : ∫⁻ w in Set.Ioc L (2 * x₀), ENNReal.ofReal (w ^ 2) ∂μW ≤
          ENNReal.ofReal (4 * x₀ ^ 2) * μW (Set.Ioc L (2 * x₀)) := by
        refine (setLIntegral_mono' measurableSet_Ioc hupper).trans ?_
        rw [setLIntegral_const]
      have hmeas : μW (Set.Ioc L (2 * x₀)) ≤ ENNReal.ofReal (ccdf μW L) := by
        rw [ccdf_def, ofReal_measureReal]
        exact measure_mono fun _ hw ↦ hw.1
      have h2 : ENNReal.ofReal (4 * x₀ ^ 2) * μW (Set.Ioc L (2 * x₀)) ≤
          ENNReal.ofReal (4 * x₀ ^ 2 * ccdf μW L) := by
        calc
          ENNReal.ofReal (4 * x₀ ^ 2) * μW (Set.Ioc L (2 * x₀))
              ≤ ENNReal.ofReal (4 * x₀ ^ 2) * ENNReal.ofReal (ccdf μW L) :=
                mul_le_mul_right hmeas _
          _ = ENNReal.ofReal (4 * x₀ ^ 2 * ccdf μW L) :=
                (ENNReal.ofReal_mul (by positivity)).symm
      exact h1.trans h2
    have hpiece2 : ∫⁻ w in Set.Ioi (2 * x₀), ENNReal.ofReal (w ^ 2) ∂μW ≤
        ENNReal.ofReal (D_dyad * 4 * x₀ ^ 2 * ccdf μW L) := by
      have hdyad := setLIntegral_ofReal_sq_Ioi_dyadic hreg hs (le_refl (2 * x₀))
      have halg : 4 * C' / (1 - r) * (2 * x₀) ^ 2 * ccdf μW (2 * x₀) ≤
          D_dyad * 4 * x₀ ^ 2 * ccdf μW L := by
        have hccdf_mono : ccdf μW (2 * x₀) ≤ ccdf μW L := ccdf_antitone μW hL2
        have heq : 4 * C' / (1 - r) * (2 * x₀) ^ 2 = D_dyad * 4 * x₀ ^ 2 := by
          dsimp [D_dyad]; ring
        rw [heq]
        have hD_nonneg : 0 ≤ D_dyad := by dsimp [D_dyad]; positivity
        exact mul_le_mul_of_nonneg_left hccdf_mono (by positivity)
      exact hdyad.trans (ENNReal.ofReal_le_ofReal halg)
    have hK1_nonneg : 0 ≤ K₁ := by dsimp [K₁, D_dyad]; positivity
    have hlint_le : ∫⁻ w in Set.Ioi L, ENNReal.ofReal (w ^ 2) ∂μW ≤
        ENNReal.ofReal (K₁ * ccdf μW L) := by
      have hD_nonneg : 0 ≤ D_dyad := by dsimp [D_dyad]; positivity
      calc
        ∫⁻ w in Set.Ioi L, ENNReal.ofReal (w ^ 2) ∂μW
            ≤ ∫⁻ w in Set.Ioc L (2 * x₀) ∪ Set.Ioi (2 * x₀),
              ENNReal.ofReal (w ^ 2) ∂μW := lintegral_mono_set hpart
        _ ≤ ∫⁻ w in Set.Ioc L (2 * x₀), ENNReal.ofReal (w ^ 2) ∂μW +
              ∫⁻ w in Set.Ioi (2 * x₀), ENNReal.ofReal (w ^ 2) ∂μW :=
            lintegral_union_le _ _ _
        _ ≤ ENNReal.ofReal (4 * x₀ ^ 2 * ccdf μW L) +
              ENNReal.ofReal (D_dyad * 4 * x₀ ^ 2 * ccdf μW L) := add_le_add hpiece1 hpiece2
        _ = ENNReal.ofReal (K₁ * ccdf μW L) := by
            rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) (ccdf_nonneg _ _))
              (mul_nonneg (by positivity) (ccdf_nonneg _ _))]
            congr 1; dsimp [K₁]; ring
    have htoReal : (∫⁻ w in Set.Ioi L, ENNReal.ofReal (w ^ 2) ∂μW).toReal ≤ K₁ * ccdf μW L :=
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg hK1_nonneg (ccdf_nonneg _ _)) hlint_le
    calc
      (∫⁻ w in Set.Ioi L, ENNReal.ofReal (w ^ 2) ∂μW).toReal ≤ K₁ * ccdf μW L := htoReal
      _ ≤ K * ccdf μW L := mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) (ccdf_nonneg _ _)
      _ ≤ K * (ccdf μW L) ^ (1 - 2 / s₁) := mul_le_mul_of_nonneg_left hccdf_pow_ge1 hK_pos.le
  · push Not at hL2
    have hD_nonneg : 0 ≤ D_dyad := by dsimp [D_dyad]; positivity
    have hK2_nonneg : 0 ≤ K₂ := by dsimp [K₂]; positivity
    have hdyad := setLIntegral_ofReal_sq_Ioi_dyadic hreg hs hL2.le
    have htoReal : (∫⁻ w in Set.Ioi L, ENNReal.ofReal (w ^ 2) ∂μW).toReal ≤
        D_dyad * L ^ 2 * ccdf μW L := by
      refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) (ccdf_nonneg _ _)) ?_
      have heq : D_dyad * L ^ 2 * ccdf μW L = 4 * C' / (1 - r) * L ^ 2 * ccdf μW L := by
        dsimp [D_dyad]
      rw [heq]
      exact hdyad
    by_cases h0 : ccdf μW L = 0
    · calc
        (∫⁻ w in Set.Ioi L, ENNReal.ofReal (w ^ 2) ∂μW).toReal ≤ D_dyad * L ^ 2 * ccdf μW L :=
          htoReal
        _ = 0 := by simp [h0]
        _ ≤ K * (ccdf μW L) ^ (1 - 2 / s₁) := by positivity
    · have hpos_c : 0 < ccdf μW L := lt_of_le_of_ne (ccdf_nonneg _ _) (Ne.symm h0)
      let a : ℝ := L / (2 * x₀)
      have ha1 : 1 < a := (one_lt_div (by positivity)).mpr hL2
      have htail : ccdf μW L ≤ C * (2 * x₀) ^ s / L ^ s := by
        have h1 := hreg.ccdf_mul_le ha1 (by linarith : x₀ < 2 * x₀)
        rw [show a * (2 * x₀) = L from div_mul_cancel₀ L (by positivity)] at h1
        have h2 : (C / a ^ s) * ccdf μW (2 * x₀) ≤ (C / a ^ s) * 1 :=
          mul_le_mul_of_nonneg_left (ccdf_le_one μW (2 * x₀)) (by positivity)
        have h3 : (C / a ^ s) * 1 = C * (2 * x₀) ^ s / L ^ s := by
          dsimp [a]
          rw [Real.div_rpow hL.le (by positivity), mul_one, div_div_eq_mul_div]
        linarith
      have hLs : L ^ s * ccdf μW L ≤ C * (2 * x₀) ^ s :=
        (le_div_iff₀ (Real.rpow_pos_of_pos hL s)).mp htail |>.trans_eq' (mul_comm _ _)
      have hpow2s : (L ^ s * ccdf μW L) ^ (2 / s) ≤ (C * (2 * x₀) ^ s) ^ (2 / s) :=
        Real.rpow_le_rpow (by positivity) hLs (by positivity)
      have hlhs : (L ^ s * ccdf μW L) ^ (2 / s) = L ^ 2 * (ccdf μW L) ^ (2 / s) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hL.le s) hpos_c.le,
          ← Real.rpow_mul hL.le, mul_div_cancel₀ 2 hs_pos.ne', Real.rpow_two]
      have hrhs : (C * (2 * x₀) ^ s) ^ (2 / s) = 4 * x₀ ^ 2 * C ^ (2 / s) := by
        rw [Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul (by positivity),
          mul_div_cancel₀ 2 hs_pos.ne', Real.rpow_two]
        ring
      have hL2_bound : L ^ 2 * (ccdf μW L) ^ (2 / s) ≤ 4 * x₀ ^ 2 * C ^ (2 / s) := by
        linarith
      have hmul_12s : L ^ 2 * ccdf μW L ≤ 4 * x₀ ^ 2 * C ^ (2 / s) * (ccdf μW L) ^ (1 - 2 / s) := by
        have hsplit : ccdf μW L = (ccdf μW L) ^ (2 / s) * (ccdf μW L) ^ (1 - 2 / s) := by
          nth_rw 1 [← Real.rpow_one (ccdf μW L)]
          rw [← Real.rpow_add hpos_c, add_sub_cancel]
        calc
          L ^ 2 * ccdf μW L = (L ^ 2 * (ccdf μW L) ^ (2 / s)) * (ccdf μW L) ^ (1 - 2 / s) := by
            conv_lhs => rw [hsplit]
            ring
          _ ≤ (4 * x₀ ^ 2 * C ^ (2 / s)) * (ccdf μW L) ^ (1 - 2 / s) :=
            mul_le_mul_of_nonneg_right hL2_bound (Real.rpow_nonneg hpos_c.le _)
      have hpow_ge : (ccdf μW L) ^ (1 - 2 / s) ≤ (ccdf μW L) ^ (1 - 2 / s₁) :=
        Real.rpow_le_rpow_of_exponent_ge hpos_c hccdf_le1 hexp_le_s
      calc
        (∫⁻ w in Set.Ioi L, ENNReal.ofReal (w ^ 2) ∂μW).toReal ≤ D_dyad * L ^ 2 * ccdf μW L :=
          htoReal
        _ = D_dyad * (L ^ 2 * ccdf μW L) := by ring
        _ ≤ D_dyad * (4 * x₀ ^ 2 * C ^ (2 / s) * (ccdf μW L) ^ (1 - 2 / s)) :=
          mul_le_mul_of_nonneg_left hmul_12s hD_nonneg
        _ = K₂ * (ccdf μW L) ^ (1 - 2 / s) := by dsimp [K₂]; ring
        _ ≤ K₂ * (ccdf μW L) ^ (1 - 2 / s₁) := mul_le_mul_of_nonneg_left hpow_ge hK2_nonneg
        _ ≤ K * (ccdf μW L) ^ (1 - 2 / s₁) :=
          mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) (Real.rpow_nonneg hpos_c.le _)

/-- Uniform tail second-moment bound for a zero or probability measure satisfying
`IsTailRegular μW C x₀ s` with `s > 2`: there exists `K > 0` depending only on `C`, `x₀`, and `s`
(independent of `L > 0` and `s₁ ∈ Set.Ioo 2 s`) such that
`∫ w in Set.Ioi L, w ^ 2 ∂μW ≤ K * (ccdf μW L) ^ (1 - 2 / s₁)`. -/
theorem IsTailRegular.setIntegral_sq_Ioi_le {μW : Measure ℝ} {C x₀ s : ℝ}
    (hreg : IsTailRegular μW C x₀ s) [IsZeroOrProbabilityMeasure μW] (hs : 2 < s) :
    ∃ K > 0, ∀ L > 0, ∀ s₁ ∈ Set.Ioo 2 s,
      ∫ w in Set.Ioi L, w ^ 2 ∂μW ≤ K * (ccdf μW L) ^ (1 - 2 / s₁) :=
  let ⟨K, hK, h⟩ := exists_const_setIntegral_sq_Ioi_le hreg.C_pos hreg.x₀_pos hs
  ⟨K, hK, fun L hL s₁ hs₁ ↦ h hreg L hL s₁ hs₁⟩

/-! ### Non-vacuity witness -/

/-- The Pareto law `paretoMeasure 1 3` satisfies `IsProbabilityMeasure`, `∀ᵐ w ∂μW, 0 < w`, and
`IsTailRegular μW 1 1 3` with `2 < (3 : ℝ)`. -/
theorem exists_isProbabilityMeasure_ae_pos_isTailRegular :
    ∃ (μW : Measure ℝ) (C x₀ s : ℝ), IsProbabilityMeasure μW ∧ (∀ᵐ w ∂μW, 0 < w) ∧
      IsTailRegular μW C x₀ s ∧ 2 < s := by
  let μW := paretoMeasure 1 3
  have hprob : IsProbabilityMeasure μW := isProbabilityMeasure_paretoMeasure one_pos (by norm_num)
  have hae : ∀ᵐ w ∂μW, 0 < w := by
    have hs : MeasurableSet {w : ℝ | ¬ 0 < w} :=
      (measurableSet_lt measurable_const measurable_id).compl
    rw [ae_iff]
    dsimp only [μW]
    rw [paretoMeasure, withDensity_apply' _]
    change (∫⁻ w in {w : ℝ | ¬ 0 < w}, ENNReal.ofReal (paretoPDFReal 1 3 w) ∂volume) = 0
    rw [setLIntegral_eq_zero_iff hs (measurable_paretoPDFReal 1 3).ennreal_ofReal]
    exact ae_of_all _ fun w hw ↦ paretoPDF_of_lt ((not_lt.mp hw).trans_lt one_pos)
  have hccdf : ∀ x ≥ (1 : ℝ), ccdf μW x = x ^ (-3 : ℝ) := by
    intro x hx1
    have hx0 : 0 < x := by linarith
    have hint_eq : ∫⁻ y in Set.Ioi x, paretoPDF 1 3 y = ENNReal.ofReal (x ^ (-3 : ℝ)) := by
      have hfun : Set.EqOn (paretoPDF 1 3)
          (fun y : ℝ ↦ ENNReal.ofReal ((3 : ℝ) * y ^ (-(4 : ℝ)))) (Set.Ioi x) := by
        intro y hy
        rw [paretoPDF_of_le (hx1.trans hy.le)]
        norm_num
      rw [setLIntegral_congr_fun measurableSet_Ioi hfun]
      have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi x)] fun y : ℝ ↦ (3 : ℝ) * y ^ (-4 : ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have : 0 < y := hx0.trans hy
        positivity
      have hint : ∫ y in Set.Ioi x, (3 : ℝ) * y ^ (-4 : ℝ) = x ^ (-3 : ℝ) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hx0]
        norm_num
        ring
      rw [← hint, ← ofReal_integral_eq_lintegral_ofReal _ hnonneg]
      exact ((integrableOn_Ioi_rpow_iff hx0).mpr (by norm_num)).const_mul 3
    rw [ccdf_def, measureReal_def]
    dsimp only [μW]
    rw [paretoMeasure, withDensity_apply _ measurableSet_Ioi, hint_eq,
      ENNReal.toReal_ofReal (by positivity)]
  refine ⟨μW, 1, 1, 3, hprob, hae, ⟨one_pos, one_pos, by norm_num, ?_⟩, by norm_num⟩
  intro a ha x hx
  have hax : 1 ≤ a * x := by nlinarith
  rw [hccdf (a * x) hax, hccdf x hx.le, Real.mul_rpow (by linarith) (by linarith),
    Real.rpow_neg (by linarith), ← one_div]

end Papers.arxiv_2608_08529

end
