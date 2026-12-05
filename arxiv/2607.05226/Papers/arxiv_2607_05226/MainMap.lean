module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Li, Andi Han, Jiaojiao Jiang, Junbin
   Gao, "The Exact Worst-Case Tail Probability under Bounded Kurtosis", arXiv:2607.05226,
   https://arxiv.org/abs/2607.05226. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05226.Defs
public import Papers.arxiv_2607_05226.SOSAndPSD

import Papers.arxiv_2607_05226.Attainment

/-!
# The Exact One-Sided Tail Map under Bounded Kurtosis

Formalization of the discrete two- and three-point probability measure APIs, System `(S)` and
Proposition `prop:IIIb`, all four regimes of the exact one-sided worst-case tail map
`thm:main-map` (Regime I Cantelli tongue, Regime II tail regime, Regime IIIa plateau, and
Regime IIIb central regime), regime coverage and continuous boundary gluing, and the `t = 0`
endpoint certificate upper bound from *The Exact Worst-Case Tail Probability under Bounded
Kurtosis* (`arXiv:2607.05226`), inside `Papers.arxiv_2607_05226`.

## Main declarations

- `Papers.arxiv_2607_05226.twoPointProb`, `Papers.arxiv_2607_05226.threePointProb`:
  explicit two- and three-point Borel probability measures on `ℝ` with `MemLp id 4`, expectation,
  membership in `boundedKurtosisEqClass`, and upper-tail evaluation lemmas.
- `Papers.arxiv_2607_05226.mkOneSidedCert`: builder for `OneSidedCert t κ` from multiplier
  coefficients and pointwise real nonnegativity on `ℝ` and `[t, ∞)`.
- `Papers.arxiv_2607_05226.SystemSSolution`, `Papers.arxiv_2607_05226.prop_IIIb`:
  the coupled moment-and-touching system `(S)` and its matched-pair optimality in Regime IIIb.
- `Papers.arxiv_2607_05226.regimeICert`, `Papers.arxiv_2607_05226.tailSupOne_eq_of_regimeI`,
  `Papers.arxiv_2607_05226.regimeTwoRoot`, `Papers.arxiv_2607_05226.regimeIICert`,
  `Papers.arxiv_2607_05226.regimeIIWitness`,
  `Papers.arxiv_2607_05226.tailSupOne_eq_of_regimeII`,
  `Papers.arxiv_2607_05226.regimeIIIaCert`, `Papers.arxiv_2607_05226.regimeIIIaWitness`,
  `Papers.arxiv_2607_05226.tailSupOne_eq_of_regimeIIIa`,
  `Papers.arxiv_2607_05226.tailSupOne_eq_of_regimeIIIb`,
  `Papers.arxiv_2607_05226.thm_main_map`, `Papers.arxiv_2607_05226.regime_coverage`,
  `Papers.arxiv_2607_05226.gluing_regimeI_regimeII`,
  `Papers.arxiv_2607_05226.gluing_regimeIIIa_regimeI`.
- `Papers.arxiv_2607_05226.endpointCert`,
  `Papers.arxiv_2607_05226.tailSupOne_zero_le_endpointValue`: the `t = 0` endpoint certificate
  and upper bound for all `1 ≤ κ`.

## Source correspondence

- `sections/3_results.tex`: `\label{thm:main-map}` (lines 15–57),
  `\label{eq:systemS}` (lines 204–217).
- `sections/9_appendix.tex`: `\label{app:proofmap}` (lines 78–220),
  `\label{prop:IIIb}` (lines 222–245), `\label{app:endpointpf}` (lines 335–359).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_05226

/-! ### Discrete two- and three-point probability measures -/

section DiscreteMeasures

/-- The explicit two-point Borel probability measure `w₀ • δ_{x₀} + w₁ • δ_{x₁}` on `ℝ`. -/
@[expose]
noncomputable def twoPointProb (w₀ w₁ x₀ x₁ : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hsum : w₀ + w₁ = 1) : ProbabilityMeasure ℝ :=
  ⟨ENNReal.ofReal w₀ • Measure.dirac x₀ + ENNReal.ofReal w₁ • Measure.dirac x₁, ⟨by
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add hw₀ hw₁, hsum, ENNReal.ofReal_one]⟩⟩

/-- Definitional unfolding of `twoPointProb`. -/
lemma twoPointProb_def (w₀ w₁ x₀ x₁ : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hsum : w₀ + w₁ = 1) :
    (twoPointProb w₀ w₁ x₀ x₁ hw₀ hw₁ hsum : Measure ℝ) =
      ENNReal.ofReal w₀ • Measure.dirac x₀ + ENNReal.ofReal w₁ • Measure.dirac x₁ := rfl

/-- Underlying Borel measure of `twoPointProb`. -/
@[simp]
theorem toMeasure_twoPointProb (w₀ w₁ x₀ x₁ : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hsum : w₀ + w₁ = 1) :
    (twoPointProb w₀ w₁ x₀ x₁ hw₀ hw₁ hsum : Measure ℝ) =
      ENNReal.ofReal w₀ • Measure.dirac x₀ + ENNReal.ofReal w₁ • Measure.dirac x₁ := rfl

/-- Measurable-set evaluation of `twoPointProb`. -/
theorem twoPointProb_real_apply (w₀ w₁ x₀ x₁ : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hsum : w₀ + w₁ = 1) {S : Set ℝ} (hS : MeasurableSet S) :
    (twoPointProb w₀ w₁ x₀ x₁ hw₀ hw₁ hsum : Measure ℝ).real S =
      S.indicator (fun _ ↦ w₀) x₀ + S.indicator (fun _ ↦ w₁) x₁ := by
  rw [measureReal_def, toMeasure_twoPointProb]
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]
  by_cases hx₀ : x₀ ∈ S <;> by_cases hx₁ : x₁ ∈ S <;>
    simp [hx₀, hx₁, ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hw₀, ENNReal.toReal_ofReal hw₁]

/-- The coordinate identity on `ℝ` belongs to `L⁴` under `twoPointProb`. -/
theorem memLp_id_twoPointProb_four (w₀ w₁ x₀ x₁ : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hsum : w₀ + w₁ = 1) :
    MemLp (id : ℝ → ℝ) 4 (twoPointProb w₀ w₁ x₀ x₁ hw₀ hw₁ hsum : Measure ℝ) := by
  rw [toMeasure_twoPointProb]
  exact ((memLp_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((memLp_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- Expectation of any real-valued function under `twoPointProb`. -/
theorem integral_twoPointProb (w₀ w₁ x₀ x₁ : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hsum : w₀ + w₁ = 1) (f : ℝ → ℝ) :
    ∫ x, f x ∂(twoPointProb w₀ w₁ x₀ x₁ hw₀ hw₁ hsum : Measure ℝ) = w₀ * f x₀ + w₁ * f x₁ := by
  rw [toMeasure_twoPointProb]
  have hi₀ : Integrable f (ENNReal.ofReal w₀ • Measure.dirac x₀) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi₁ : Integrable f (ENNReal.ofReal w₁ • Measure.dirac x₁) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hi₀ hi₁, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal hw₀, ENNReal.toReal_ofReal hw₁,
    smul_eq_mul, smul_eq_mul]

/-- Sufficient moment conditions for `twoPointProb` to belong to `boundedKurtosisEqClass κ`. -/
theorem twoPointProb_mem_boundedKurtosisEqClass {w₀ w₁ x₀ x₁ κ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hsum : w₀ + w₁ = 1) (h1 : w₀ * x₀ + w₁ * x₁ = 0) (h2 : w₀ * x₀ ^ 2 + w₁ * x₁ ^ 2 = 1)
    (h4 : w₀ * x₀ ^ 4 + w₁ * x₁ ^ 4 = κ) :
    twoPointProb w₀ w₁ x₀ x₁ hw₀ hw₁ hsum ∈ boundedKurtosisEqClass κ := by
  rw [mem_boundedKurtosisEqClass_iff]
  refine ⟨memLp_id_twoPointProb_four w₀ w₁ x₀ x₁ hw₀ hw₁ hsum, ?_, ?_, ?_⟩
  · simpa only [integral_twoPointProb] using h1
  · simpa only [integral_twoPointProb] using h2
  · simpa only [integral_twoPointProb] using h4

/-- Upper-tail probability of `Set.Ici t` under `twoPointProb` when `x₀ < t` and `t ≤ x₁`. -/
theorem twoPointProb_real_Ici_of_lt_le {w₀ w₁ x₀ x₁ t : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hsum : w₀ + w₁ = 1) (hx₀ : x₀ < t) (hx₁ : t ≤ x₁) :
    (twoPointProb w₀ w₁ x₀ x₁ hw₀ hw₁ hsum : Measure ℝ).real (Set.Ici t) = w₁ := by
  rw [twoPointProb_real_apply w₀ w₁ x₀ x₁ hw₀ hw₁ hsum measurableSet_Ici,
    Set.indicator_of_notMem (not_le.mpr hx₀), Set.indicator_of_mem hx₁, zero_add]

/-- Upper-tail probability of `Set.Ici t` under `twoPointProb` when `t ≤ x₀` and `x₁ < t`. -/
theorem twoPointProb_real_Ici_of_le_lt {w₀ w₁ x₀ x₁ t : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hsum : w₀ + w₁ = 1) (hx₀ : t ≤ x₀) (hx₁ : x₁ < t) :
    (twoPointProb w₀ w₁ x₀ x₁ hw₀ hw₁ hsum : Measure ℝ).real (Set.Ici t) = w₀ := by
  rw [twoPointProb_real_apply w₀ w₁ x₀ x₁ hw₀ hw₁ hsum measurableSet_Ici,
    Set.indicator_of_mem hx₀, Set.indicator_of_notMem (not_le.mpr hx₁), add_zero]

/-- Two-sided tail probability `{x | t ≤ |x|}` under `twoPointProb`. -/
theorem twoPointProb_real_abs_ge (w₀ w₁ x₀ x₁ t : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hsum : w₀ + w₁ = 1) :
    (twoPointProb w₀ w₁ x₀ x₁ hw₀ hw₁ hsum : Measure ℝ).real {x : ℝ | t ≤ |x|} =
      ({x : ℝ | t ≤ |x|}).indicator (fun _ ↦ w₀) x₀ +
        ({x : ℝ | t ≤ |x|}).indicator (fun _ ↦ w₁) x₁ :=
  twoPointProb_real_apply w₀ w₁ x₀ x₁ hw₀ hw₁ hsum
    (measurableSet_le measurable_const continuous_abs.measurable)

/-- The explicit three-point Borel probability measure
`w₀ • δ_{x₀} + w₁ • δ_{x₁} + w₂ • δ_{x₂}` on `ℝ`. -/
@[expose]
noncomputable def threePointProb (w₀ w₁ w₂ x₀ x₁ x₂ : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hw₂ : 0 ≤ w₂) (hsum : w₀ + w₁ + w₂ = 1) : ProbabilityMeasure ℝ :=
  ⟨ENNReal.ofReal w₀ • Measure.dirac x₀ + ENNReal.ofReal w₁ • Measure.dirac x₁ +
    ENNReal.ofReal w₂ • Measure.dirac x₂, ⟨by
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add hw₀ hw₁, ← ENNReal.ofReal_add (by linarith) hw₂, hsum,
      ENNReal.ofReal_one]⟩⟩

/-- Definitional unfolding of `threePointProb`. -/
lemma threePointProb_def (w₀ w₁ w₂ x₀ x₁ x₂ : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hw₂ : 0 ≤ w₂) (hsum : w₀ + w₁ + w₂ = 1) :
    (threePointProb w₀ w₁ w₂ x₀ x₁ x₂ hw₀ hw₁ hw₂ hsum : Measure ℝ) =
      ENNReal.ofReal w₀ • Measure.dirac x₀ + ENNReal.ofReal w₁ • Measure.dirac x₁ +
        ENNReal.ofReal w₂ • Measure.dirac x₂ := rfl

/-- Underlying Borel measure of `threePointProb`. -/
@[simp]
theorem toMeasure_threePointProb (w₀ w₁ w₂ x₀ x₁ x₂ : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hw₂ : 0 ≤ w₂) (hsum : w₀ + w₁ + w₂ = 1) :
    (threePointProb w₀ w₁ w₂ x₀ x₁ x₂ hw₀ hw₁ hw₂ hsum : Measure ℝ) =
      ENNReal.ofReal w₀ • Measure.dirac x₀ + ENNReal.ofReal w₁ • Measure.dirac x₁ +
        ENNReal.ofReal w₂ • Measure.dirac x₂ := rfl

/-- Measurable-set evaluation of `threePointProb`. -/
theorem threePointProb_real_apply (w₀ w₁ w₂ x₀ x₁ x₂ : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hw₂ : 0 ≤ w₂) (hsum : w₀ + w₁ + w₂ = 1) {S : Set ℝ} (hS : MeasurableSet S) :
    (threePointProb w₀ w₁ w₂ x₀ x₁ x₂ hw₀ hw₁ hw₂ hsum : Measure ℝ).real S =
      S.indicator (fun _ ↦ w₀) x₀ + S.indicator (fun _ ↦ w₁) x₁ +
        S.indicator (fun _ ↦ w₂) x₂ := by
  rw [measureReal_def, toMeasure_threePointProb]
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]
  by_cases hx₀ : x₀ ∈ S <;> by_cases hx₁ : x₁ ∈ S <;> by_cases hx₂ : x₂ ∈ S <;>
    simp [hx₀, hx₁, hx₂,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
        ENNReal.ofReal_ne_top,
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hw₀, ENNReal.toReal_ofReal hw₁, ENNReal.toReal_ofReal hw₂]

/-- The coordinate identity on `ℝ` belongs to `L⁴` under `threePointProb`. -/
theorem memLp_id_threePointProb_four (w₀ w₁ w₂ x₀ x₁ x₂ : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hw₂ : 0 ≤ w₂) (hsum : w₀ + w₁ + w₂ = 1) :
    MemLp (id : ℝ → ℝ) 4 (threePointProb w₀ w₁ w₂ x₀ x₁ x₂ hw₀ hw₁ hw₂ hsum : Measure ℝ) := by
  rw [toMeasure_threePointProb]
  exact (((memLp_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((memLp_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)).add_measure
    ((memLp_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- Expectation of any real-valued function under `threePointProb`. -/
theorem integral_threePointProb (w₀ w₁ w₂ x₀ x₁ x₂ : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hw₂ : 0 ≤ w₂) (hsum : w₀ + w₁ + w₂ = 1) (f : ℝ → ℝ) :
    ∫ x, f x ∂(threePointProb w₀ w₁ w₂ x₀ x₁ x₂ hw₀ hw₁ hw₂ hsum : Measure ℝ) =
      w₀ * f x₀ + w₁ * f x₁ + w₂ * f x₂ := by
  rw [toMeasure_threePointProb]
  have hi₀ : Integrable f (ENNReal.ofReal w₀ • Measure.dirac x₀) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi₁ : Integrable f (ENNReal.ofReal w₁ • Measure.dirac x₁) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi₂ : Integrable f (ENNReal.ofReal w₂ • Measure.dirac x₂) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure (hi₀.add_measure hi₁) hi₂, integral_add_measure hi₀ hi₁,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hw₀, ENNReal.toReal_ofReal hw₁, ENNReal.toReal_ofReal hw₂,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]

/-- Sufficient moment conditions for `threePointProb` to belong to `boundedKurtosisEqClass κ`. -/
theorem threePointProb_mem_boundedKurtosisEqClass {w₀ w₁ w₂ x₀ x₁ x₂ κ : ℝ} (hw₀ : 0 ≤ w₀)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₀ + w₁ + w₂ = 1)
    (h1 : w₀ * x₀ + w₁ * x₁ + w₂ * x₂ = 0)
    (h2 : w₀ * x₀ ^ 2 + w₁ * x₁ ^ 2 + w₂ * x₂ ^ 2 = 1)
    (h4 : w₀ * x₀ ^ 4 + w₁ * x₁ ^ 4 + w₂ * x₂ ^ 4 = κ) :
    threePointProb w₀ w₁ w₂ x₀ x₁ x₂ hw₀ hw₁ hw₂ hsum ∈ boundedKurtosisEqClass κ := by
  rw [mem_boundedKurtosisEqClass_iff]
  refine ⟨memLp_id_threePointProb_four w₀ w₁ w₂ x₀ x₁ x₂ hw₀ hw₁ hw₂ hsum, ?_, ?_, ?_⟩
  · simpa only [integral_threePointProb] using h1
  · simpa only [integral_threePointProb] using h2
  · simpa only [integral_threePointProb] using h4

/-- Upper-tail probability of `Set.Ici t` under `threePointProb` when `x₀ < t`, `t ≤ x₁`,
`t ≤ x₂`. -/
theorem threePointProb_real_Ici_of_lt_le_le {w₀ w₁ w₂ x₀ x₁ x₂ t : ℝ} (hw₀ : 0 ≤ w₀)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₀ + w₁ + w₂ = 1) (hx₀ : x₀ < t) (hx₁ : t ≤ x₁)
    (hx₂ : t ≤ x₂) :
    (threePointProb w₀ w₁ w₂ x₀ x₁ x₂ hw₀ hw₁ hw₂ hsum : Measure ℝ).real (Set.Ici t) =
      w₁ + w₂ := by
  rw [threePointProb_real_apply w₀ w₁ w₂ x₀ x₁ x₂ hw₀ hw₁ hw₂ hsum measurableSet_Ici,
    Set.indicator_of_notMem (not_le.mpr hx₀), Set.indicator_of_mem hx₁,
    Set.indicator_of_mem hx₂, zero_add]

/-- Upper-tail probability of `Set.Ici t` under `threePointProb` when `t ≤ x₀`, `x₁ < t`,
`x₂ < t`. -/
theorem threePointProb_real_Ici_of_le_lt_lt {w₀ w₁ w₂ x₀ x₁ x₂ t : ℝ} (hw₀ : 0 ≤ w₀)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₀ + w₁ + w₂ = 1) (hx₀ : t ≤ x₀) (hx₁ : x₁ < t)
    (hx₂ : x₂ < t) :
    (threePointProb w₀ w₁ w₂ x₀ x₁ x₂ hw₀ hw₁ hw₂ hsum : Measure ℝ).real (Set.Ici t) = w₀ := by
  rw [threePointProb_real_apply w₀ w₁ w₂ x₀ x₁ x₂ hw₀ hw₁ hw₂ hsum measurableSet_Ici,
    Set.indicator_of_mem hx₀, Set.indicator_of_notMem (not_le.mpr hx₁),
    Set.indicator_of_notMem (not_le.mpr hx₂), add_zero, add_zero]

/-- Two-sided tail probability `{x | t ≤ |x|}` under `threePointProb`. -/
theorem threePointProb_real_abs_ge (w₀ w₁ w₂ x₀ x₁ x₂ t : ℝ) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hw₂ : 0 ≤ w₂) (hsum : w₀ + w₁ + w₂ = 1) :
    (threePointProb w₀ w₁ w₂ x₀ x₁ x₂ hw₀ hw₁ hw₂ hsum : Measure ℝ).real {x : ℝ | t ≤ |x|} =
      ({x : ℝ | t ≤ |x|}).indicator (fun _ ↦ w₀) x₀ +
        ({x : ℝ | t ≤ |x|}).indicator (fun _ ↦ w₁) x₁ +
        ({x : ℝ | t ≤ |x|}).indicator (fun _ ↦ w₂) x₂ :=
  threePointProb_real_apply w₀ w₁ w₂ x₀ x₁ x₂ hw₀ hw₁ hw₂ hsum
    (measurableSet_le measurable_const continuous_abs.measurable)

end DiscreteMeasures

/-! ### Certificate builder from pointwise real inequalities -/

section CertBuilder

open Polynomial

/-- Constructs a `OneSidedCert t κ` from multiplier coefficients `(lam0, lam1, lam2, lam4)` with
`0 ≤ lam4` and pointwise real inequalities `0 ≤ q(x)` on `ℝ` and `1 ≤ q(x)` on `[t, ∞)`. -/
@[expose]
noncomputable def mkOneSidedCert (t κ lam0 lam1 lam2 lam4 : ℝ) (hlam4 : 0 ≤ lam4)
    (hglob : ∀ x : ℝ, 0 ≤ lam0 + lam1 * x + lam2 * x ^ 2 + lam4 * x ^ 4)
    (hevent : ∀ x : ℝ, t ≤ x → 1 ≤ lam0 + lam1 * x + lam2 * x ^ 2 + lam4 * x ^ 4) :
    OneSidedCert t κ :=
  let q : ℝ[X] := C lam0 + C lam1 * X + C lam2 * X ^ 2 + C lam4 * X ^ 4
  have hq_eval : ∀ x : ℝ, q.eval x = lam0 + lam1 * x + lam2 * x ^ 2 + lam4 * x ^ 4 := fun x ↦ by
    simp [q]
  have hdeg0 : (C lam0 : ℝ[X]).natDegree ≤ 4 := (natDegree_C lam0).le.trans (Nat.zero_le 4)
  have hdeg1 : (C lam1 * X : ℝ[X]).natDegree ≤ 4 :=
    (natDegree_C_mul_le lam1 X).trans (by simp)
  have hdeg2 : (C lam2 * X ^ 2 : ℝ[X]).natDegree ≤ 4 :=
    (natDegree_C_mul_le lam2 (X ^ 2)).trans (by simp)
  have hdeg4 : (C lam4 * X ^ 4 : ℝ[X]).natDegree ≤ 4 :=
    (natDegree_C_mul_le lam4 (X ^ 4)).trans (by simp)
  have hq_deg : q.natDegree ≤ 4 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le ((natDegree_add_le _ _).trans (max_le hdeg0 hdeg1)) hdeg2)) hdeg4)
  have hq1_deg : (q - 1).natDegree ≤ 4 := (natDegree_sub_le q 1).trans (by simpa using hq_deg)
  have hglob_spec := exists_sq_add_sq_of_eval_nonneg (p := q) fun x ↦ by
    rw [hq_eval]; exact hglob x
  have hray_spec := exists_raySOS_of_eval_nonneg_Ici_of_natDegree_le_four (a := t) hq1_deg
    fun x hx ↦ by
      rw [eval_sub, eval_one, hq_eval]; linarith [hevent x hx]
  { lam0 := lam0
    lam1 := lam1
    lam2 := lam2
    lam4 := lam4
    lam4_nonneg := hlam4
    g1 := Classical.choose hglob_spec
    g2 := Classical.choose (Classical.choose_spec hglob_spec)
    hg1 := by
      have h1 := (Classical.choose_spec (Classical.choose_spec hglob_spec)).1
      omega
    hg2 := by
      have h2 := (Classical.choose_spec (Classical.choose_spec hglob_spec)).2.1
      omega
    poly_eq_sq_add_sq := (Classical.choose_spec (Classical.choose_spec hglob_spec)).2.2
    sigma0 := Classical.choose hray_spec
    sigma1 := Classical.choose (Classical.choose_spec hray_spec)
    hsigma0 := (Classical.choose_spec (Classical.choose_spec hray_spec)).1
    hsigma1 := (Classical.choose_spec (Classical.choose_spec hray_spec)).2.1
    ray_eq := (Classical.choose_spec (Classical.choose_spec hray_spec)).2.2 }

@[simp]
theorem mkOneSidedCert_lam0 (t κ lam0 lam1 lam2 lam4 : ℝ) (hlam4 : 0 ≤ lam4)
    (hglob : ∀ x : ℝ, 0 ≤ lam0 + lam1 * x + lam2 * x ^ 2 + lam4 * x ^ 4)
    (hevent : ∀ x : ℝ, t ≤ x → 1 ≤ lam0 + lam1 * x + lam2 * x ^ 2 + lam4 * x ^ 4) :
    (mkOneSidedCert t κ lam0 lam1 lam2 lam4 hlam4 hglob hevent).lam0 = lam0 := rfl

@[simp]
theorem mkOneSidedCert_lam1 (t κ lam0 lam1 lam2 lam4 : ℝ) (hlam4 : 0 ≤ lam4)
    (hglob : ∀ x : ℝ, 0 ≤ lam0 + lam1 * x + lam2 * x ^ 2 + lam4 * x ^ 4)
    (hevent : ∀ x : ℝ, t ≤ x → 1 ≤ lam0 + lam1 * x + lam2 * x ^ 2 + lam4 * x ^ 4) :
    (mkOneSidedCert t κ lam0 lam1 lam2 lam4 hlam4 hglob hevent).lam1 = lam1 := rfl

@[simp]
theorem mkOneSidedCert_lam2 (t κ lam0 lam1 lam2 lam4 : ℝ) (hlam4 : 0 ≤ lam4)
    (hglob : ∀ x : ℝ, 0 ≤ lam0 + lam1 * x + lam2 * x ^ 2 + lam4 * x ^ 4)
    (hevent : ∀ x : ℝ, t ≤ x → 1 ≤ lam0 + lam1 * x + lam2 * x ^ 2 + lam4 * x ^ 4) :
    (mkOneSidedCert t κ lam0 lam1 lam2 lam4 hlam4 hglob hevent).lam2 = lam2 := rfl

@[simp]
theorem mkOneSidedCert_lam4 (t κ lam0 lam1 lam2 lam4 : ℝ) (hlam4 : 0 ≤ lam4)
    (hglob : ∀ x : ℝ, 0 ≤ lam0 + lam1 * x + lam2 * x ^ 2 + lam4 * x ^ 4)
    (hevent : ∀ x : ℝ, t ≤ x → 1 ≤ lam0 + lam1 * x + lam2 * x ^ 2 + lam4 * x ^ 4) :
    (mkOneSidedCert t κ lam0 lam1 lam2 lam4 hlam4 hglob hevent).lam4 = lam4 := rfl

@[simp]
theorem mkOneSidedCert_bound (t κ lam0 lam1 lam2 lam4 : ℝ) (hlam4 : 0 ≤ lam4)
    (hglob : ∀ x : ℝ, 0 ≤ lam0 + lam1 * x + lam2 * x ^ 2 + lam4 * x ^ 4)
    (hevent : ∀ x : ℝ, t ≤ x → 1 ≤ lam0 + lam1 * x + lam2 * x ^ 2 + lam4 * x ^ 4) :
    (mkOneSidedCert t κ lam0 lam1 lam2 lam4 hlam4 hglob hevent).bound =
      lam0 + lam2 + lam4 * κ := rfl

@[simp]
theorem mkOneSidedCert_degree (t κ lam0 lam1 lam2 lam4 : ℝ) (hlam4 : 0 ≤ lam4)
    (hglob : ∀ x : ℝ, 0 ≤ lam0 + lam1 * x + lam2 * x ^ 2 + lam4 * x ^ 4)
    (hevent : ∀ x : ℝ, t ≤ x → 1 ≤ lam0 + lam1 * x + lam2 * x ^ 2 + lam4 * x ^ 4) :
    (mkOneSidedCert t κ lam0 lam1 lam2 lam4 hlam4 hglob hevent).degree =
      if lam4 = 0 then 2 else 4 := rfl

end CertBuilder

/-! ### System `(S)` and Proposition `prop:IIIb` -/

section RegimeIIIb

/-- System `(S)` characterizing a matched three-point law on `{-c, t, b}` and degree-`4`
certificate `q(x) = lam₄ * ((x ^ 2 - c ^ 2) ^ 2 + k₂ * (x + c) ^ 2)` in Regime IIIb. -/
@[expose]
def SystemSSolution (t κ w₀ w₁ w₂ k₂ lam₄ b c : ℝ) : Prop :=
  0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 < t ∧ t < b ∧ b < c ∧ 0 ≤ k₂ ∧ 0 < lam₄ ∧
  w₀ + w₁ + w₂ = 1 ∧
  -c * w₀ + t * w₁ + b * w₂ = 0 ∧
  c ^ 2 * w₀ + t ^ 2 * w₁ + b ^ 2 * w₂ = 1 ∧
  c ^ 4 * w₀ + t ^ 4 * w₁ + b ^ 4 * w₂ = κ ∧
  lam₄ * ((t ^ 2 - c ^ 2) ^ 2 + k₂ * (t + c) ^ 2) = 1 ∧
  lam₄ * ((b ^ 2 - c ^ 2) ^ 2 + k₂ * (b + c) ^ 2) = 1 ∧
  lam₄ * (4 * b * (b ^ 2 - c ^ 2) + 2 * k₂ * (b + c)) = 0 ∧
  ∀ x : ℝ, t ≤ x → 1 ≤ lam₄ * ((x ^ 2 - c ^ 2) ^ 2 + k₂ * (x + c) ^ 2)

/-- Definitional unfolding of `SystemSSolution`. -/
lemma systemSSolution_def (t κ w₀ w₁ w₂ k₂ lam₄ b c : ℝ) :
    SystemSSolution t κ w₀ w₁ w₂ k₂ lam₄ b c =
      (0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 < t ∧ t < b ∧ b < c ∧ 0 ≤ k₂ ∧ 0 < lam₄ ∧
        w₀ + w₁ + w₂ = 1 ∧
        -c * w₀ + t * w₁ + b * w₂ = 0 ∧
        c ^ 2 * w₀ + t ^ 2 * w₁ + b ^ 2 * w₂ = 1 ∧
        c ^ 4 * w₀ + t ^ 4 * w₁ + b ^ 4 * w₂ = κ ∧
        lam₄ * ((t ^ 2 - c ^ 2) ^ 2 + k₂ * (t + c) ^ 2) = 1 ∧
        lam₄ * ((b ^ 2 - c ^ 2) ^ 2 + k₂ * (b + c) ^ 2) = 1 ∧
        lam₄ * (4 * b * (b ^ 2 - c ^ 2) + 2 * k₂ * (b + c)) = 0 ∧
        ∀ x : ℝ, t ≤ x → 1 ≤ lam₄ * ((x ^ 2 - c ^ 2) ^ 2 + k₂ * (x + c) ^ 2)) := rfl

/-- Characterization of `SystemSSolution`. -/
theorem systemSSolution_iff {t κ w₀ w₁ w₂ k₂ lam₄ b c : ℝ} :
    SystemSSolution t κ w₀ w₁ w₂ k₂ lam₄ b c ↔
      0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 < t ∧ t < b ∧ b < c ∧ 0 ≤ k₂ ∧ 0 < lam₄ ∧
      w₀ + w₁ + w₂ = 1 ∧
      -c * w₀ + t * w₁ + b * w₂ = 0 ∧
      c ^ 2 * w₀ + t ^ 2 * w₁ + b ^ 2 * w₂ = 1 ∧
      c ^ 4 * w₀ + t ^ 4 * w₁ + b ^ 4 * w₂ = κ ∧
      lam₄ * ((t ^ 2 - c ^ 2) ^ 2 + k₂ * (t + c) ^ 2) = 1 ∧
      lam₄ * ((b ^ 2 - c ^ 2) ^ 2 + k₂ * (b + c) ^ 2) = 1 ∧
      lam₄ * (4 * b * (b ^ 2 - c ^ 2) + 2 * k₂ * (b + c)) = 0 ∧
      ∀ x : ℝ, t ≤ x → 1 ≤ lam₄ * ((x ^ 2 - c ^ 2) ^ 2 + k₂ * (x + c) ^ 2) := Iff.rfl

/-- **Proposition (`prop:IIIb`)**: any solution `(w₀, w₁, w₂, k₂, lam₄, b, c)` of System `(S)`
at `(t, κ)` (`1 ≤ κ`) yields a degree-`4` one-sided certificate, a three-point extremal law on
`{-c, t, b}` in `boundedKurtosisEqClass κ`, and the exact equality `tailSupOne t κ = w₁ + w₂`. -/
theorem prop_IIIb {t κ w₀ w₁ w₂ k₂ lam₄ b c : ℝ} (hκ : 1 ≤ κ)
    (hS : SystemSSolution t κ w₀ w₁ w₂ k₂ lam₄ b c) :
    (∃ cert : OneSidedCert t κ,
      cert.bound = lam₄ * (c ^ 4 + k₂ * c ^ 2) + lam₄ * (k₂ - 2 * c ^ 2) + lam₄ * κ ∧
      cert.degree = 4) ∧
    (∃ (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₀ + w₁ + w₂ = 1),
      threePointProb w₀ w₁ w₂ (-c) t b hw₀ hw₁ hw₂ hsum ∈ boundedKurtosisEqClass κ ∧
      (threePointProb w₀ w₁ w₂ (-c) t b hw₀ hw₁ hw₂ hsum : Measure ℝ).real (Set.Ici t) = w₁ + w₂) ∧
    (tailSupOne t κ = w₁ + w₂ ∧
      w₁ + w₂ = lam₄ * (c ^ 4 + k₂ * c ^ 2) + lam₄ * (k₂ - 2 * c ^ 2) + lam₄ * κ) := by
  rcases hS with ⟨hw₀, hw₁, hw₂, ht, htb, hbc, hk₂, hlam₄, hsum, hm1, hm2, hm4, hqt, hqb, _, hge⟩
  have hpoly : ∀ x : ℝ,
      lam₄ * (c ^ 4 + k₂ * c ^ 2) + lam₄ * (2 * k₂ * c) * x +
        lam₄ * (k₂ - 2 * c ^ 2) * x ^ 2 + lam₄ * x ^ 4 =
      lam₄ * ((x ^ 2 - c ^ 2) ^ 2 + k₂ * (x + c) ^ 2) := fun x ↦ by ring
  let cert : OneSidedCert t κ :=
    mkOneSidedCert t κ (lam₄ * (c ^ 4 + k₂ * c ^ 2)) (lam₄ * (2 * k₂ * c))
      (lam₄ * (k₂ - 2 * c ^ 2)) lam₄ hlam₄.le
      (fun x ↦ by rw [hpoly]; positivity)
      (fun x hx ↦ by rw [hpoly]; exact hge x hx)
  have hcert_bound :
      cert.bound = lam₄ * (c ^ 4 + k₂ * c ^ 2) + lam₄ * (k₂ - 2 * c ^ 2) + lam₄ * κ := rfl
  have hcert_deg : cert.degree = 4 := by
    rw [mkOneSidedCert_degree]; simp [hlam₄.ne']
  let μ := threePointProb w₀ w₁ w₂ (-c) t b hw₀ hw₁ hw₂ hsum
  have hμ_eq : μ ∈ boundedKurtosisEqClass κ := by
    refine threePointProb_mem_boundedKurtosisEqClass hw₀ hw₁ hw₂ hsum ?_ ?_ ?_
    · linarith
    · calc w₀ * (-c) ^ 2 + w₁ * t ^ 2 + w₂ * b ^ 2
          = c ^ 2 * w₀ + t ^ 2 * w₁ + b ^ 2 * w₂ := by ring
        _ = 1 := hm2
    · calc w₀ * (-c) ^ 4 + w₁ * t ^ 4 + w₂ * b ^ 4
          = c ^ 4 * w₀ + t ^ 4 * w₁ + b ^ 4 * w₂ := by ring
        _ = κ := hm4
  have hμ_tail : (μ : Measure ℝ).real (Set.Ici t) = w₁ + w₂ :=
    threePointProb_real_Ici_of_lt_le_le hw₀ hw₁ hw₂ hsum (by linarith) le_rfl htb.le
  have hmatch :
      w₁ + w₂ = lam₄ * (c ^ 4 + k₂ * c ^ 2) + lam₄ * (k₂ - 2 * c ^ 2) + lam₄ * κ := by
    have hq_negc :
        lam₄ * (c ^ 4 + k₂ * c ^ 2) + lam₄ * (2 * k₂ * c) * (-c) +
          lam₄ * (k₂ - 2 * c ^ 2) * (-c) ^ 2 + lam₄ * (-c) ^ 4 = 0 := by
      rw [hpoly]; ring
    have hq_t :
        lam₄ * (c ^ 4 + k₂ * c ^ 2) + lam₄ * (2 * k₂ * c) * t +
          lam₄ * (k₂ - 2 * c ^ 2) * t ^ 2 + lam₄ * t ^ 4 = 1 := by
      rw [hpoly]; exact hqt
    have hq_b :
        lam₄ * (c ^ 4 + k₂ * c ^ 2) + lam₄ * (2 * k₂ * c) * b +
          lam₄ * (k₂ - 2 * c ^ 2) * b ^ 2 + lam₄ * b ^ 4 = 1 := by
      rw [hpoly]; exact hqb
    have hcomb :
        w₀ * (lam₄ * (c ^ 4 + k₂ * c ^ 2) + lam₄ * (2 * k₂ * c) * (-c) +
          lam₄ * (k₂ - 2 * c ^ 2) * (-c) ^ 2 + lam₄ * (-c) ^ 4) +
        w₁ * (lam₄ * (c ^ 4 + k₂ * c ^ 2) + lam₄ * (2 * k₂ * c) * t +
          lam₄ * (k₂ - 2 * c ^ 2) * t ^ 2 + lam₄ * t ^ 4) +
        w₂ * (lam₄ * (c ^ 4 + k₂ * c ^ 2) + lam₄ * (2 * k₂ * c) * b +
          lam₄ * (k₂ - 2 * c ^ 2) * b ^ 2 + lam₄ * b ^ 4) =
        lam₄ * (c ^ 4 + k₂ * c ^ 2) * (w₀ + w₁ + w₂) +
        lam₄ * (2 * k₂ * c) * (-c * w₀ + t * w₁ + b * w₂) +
        lam₄ * (k₂ - 2 * c ^ 2) * (c ^ 2 * w₀ + t ^ 2 * w₁ + b ^ 2 * w₂) +
        lam₄ * (c ^ 4 * w₀ + t ^ 4 * w₁ + b ^ 4 * w₂) := by ring
    rw [hq_negc, hq_t, hq_b, hsum, hm1, hm2, hm4] at hcomb
    linarith
  have hub : tailSupOne t κ ≤ w₁ + w₂ := by
    rw [hmatch, ← hcert_bound]; exact tailSupOne_le_of_cert hκ cert
  have hlb : w₁ + w₂ ≤ tailSupOne t κ := by
    rw [← hμ_tail]; exact measureReal_Ici_le_tailSupOne (boundedKurtosisEqClass_subset κ hμ_eq)
  exact ⟨⟨cert, hcert_bound, hcert_deg⟩, ⟨hw₀, hw₁, hw₂, hsum, hμ_eq, hμ_tail⟩,
    ⟨le_antisymm hub hlb, hmatch⟩⟩

/-- **Regime IIIb of `thm:main-map`**: at any `(t, κ)` (`1 ≤ κ`) admitting a solution to
System `(S)`, `tailSupOne t κ = w₁ + w₂`. -/
theorem tailSupOne_eq_of_regimeIIIb {t κ w₀ w₁ w₂ k₂ lam₄ b c : ℝ} (hκ : 1 ≤ κ)
    (hS : SystemSSolution t κ w₀ w₁ w₂ k₂ lam₄ b c) :
    tailSupOne t κ = w₁ + w₂ :=
  (prop_IIIb hκ hS).2.2.1

end RegimeIIIb

/-! ### Regime I: Cantelli tongue -/

section RegimeI

/-- Cantelli's degree-`2` one-sided certificate `q(x) = (x + 1 / t) ^ 2 / (t + 1 / t) ^ 2` for
`0 < t`. -/
noncomputable def regimeICert (t κ : ℝ) (ht : 0 < t) : OneSidedCert t κ :=
  have hd : 0 < (t + 1 / t) ^ 2 := sq_pos_of_pos (add_pos ht (one_div_pos.mpr ht))
  let d : ℝ := (t + 1 / t) ^ 2
  have hpoly : ∀ x : ℝ,
      (1 / t ^ 2) / d + (2 / t) / d * x + (1 / d) * x ^ 2 + 0 * x ^ 4 =
        (x + 1 / t) ^ 2 / d := fun x ↦ by ring
  mkOneSidedCert t κ ((1 / t ^ 2) / d) ((2 / t) / d) (1 / d) 0 le_rfl
    (fun x ↦ by rw [hpoly]; positivity)
    (fun x hx ↦ by
      rw [hpoly, one_le_div hd]
      have hfac : (x + 1 / t) ^ 2 - d = (x - t) * (x + t + 2 / t) := by dsimp only [d]; ring
      have hpos : 0 < x + t + 2 / t :=
        add_pos (add_pos (lt_of_lt_of_le ht hx) ht) (div_pos zero_lt_two ht)
      nlinarith)

@[simp]
theorem regimeICert_bound (t κ : ℝ) (ht : 0 < t) :
    (regimeICert t κ ht).bound = 1 / (1 + t ^ 2) := by
  rw [regimeICert, mkOneSidedCert_bound]
  have hden : (0 : ℝ) < 1 + t ^ 2 := by positivity
  field_simp [ht.ne', hden.ne']; ring

@[simp]
theorem regimeICert_degree (t κ : ℝ) (ht : 0 < t) : (regimeICert t κ ht).degree = 2 := by
  rw [regimeICert, mkOneSidedCert_degree]; simp

/-- **Regime I of `thm:main-map` (Cantelli tongue)**: for `1 ≤ κ`, `0 < t`, and
`b(κ) ≤ t ≤ c(κ)`, `tailSupOne t κ = 1 / (1 + t ^ 2)`. -/
theorem tailSupOne_eq_of_regimeI {t κ : ℝ} (hκ : 1 ≤ κ) (ht : 0 < t)
    (hbt : tongueLeft κ ≤ t) (htc : t ≤ tongueRight κ) :
    tailSupOne t κ = 1 / (1 + t ^ 2) := by
  have hub : tailSupOne t κ ≤ 1 / (1 + t ^ 2) :=
    (regimeICert_bound t κ ht) ▸ tailSupOne_le_of_cert hκ (regimeICert t κ ht)
  have hkc : cantelliKurtosis t ≤ κ := (tongue_equiv ht hκ).mpr ⟨hbt, htc⟩
  have hμ : (cantelliExtremalMeasure 1 t).toProbabilityMeasure ∈ boundedKurtosisClass κ :=
    boundedKurtosisClass_mono hkc
      (boundedKurtosisEqClass_subset _ (cantelliExtremalMeasure_mem_boundedKurtosisEqClass ht))
  have hlb : 1 / (1 + t ^ 2) ≤ tailSupOne t κ := by
    have htail := cantelliExtremalMeasure_real_Ici zero_le_one ht
    rw [← htail]
    exact measureReal_Ici_le_tailSupOne hμ
  exact le_antisymm hub hlb

end RegimeI

/-! ### Regime II: Tail regime -/

section RegimeII

/-- Second-moment root `u_* = (1 - p * t ^ 2) / (1 - p)` of the Regime II polynomial
certificate, where `p = regimeTwoValue t κ`. -/
@[expose]
noncomputable def regimeTwoRoot (t κ : ℝ) : ℝ :=
  (1 - regimeTwoValue t κ * t ^ 2) / (1 - regimeTwoValue t κ)

/-- Definitional unfolding of `regimeTwoRoot`. -/
lemma regimeTwoRoot_def (t κ : ℝ) :
    regimeTwoRoot t κ = (1 - regimeTwoValue t κ * t ^ 2) / (1 - regimeTwoValue t κ) := rfl

private lemma one_lt_of_regimeII {t κ : ℝ} (hκ : 1 ≤ κ) (htc : tongueRight κ ≤ t)
    (hne : ¬(t = 1 ∧ κ = 1)) : 1 < t := by
  rcases eq_or_lt_of_le hκ with rfl | hgt
  · have hc1 : tongueRight 1 = 1 := by
      rw [tongueRight_def, show (1 : ℝ) + 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    rw [hc1] at htc
    exact lt_of_le_of_ne htc fun h ↦ hne ⟨h.symm, rfl⟩
  · exact lt_of_lt_of_le (one_lt_tongueRight_of_one_lt hgt) htc

private lemma kappa_lt_sq_of_regimeII {t κ : ℝ} (hκ : 1 ≤ κ) (htc : tongueRight κ ≤ t)
    (hne : ¬(t = 1 ∧ κ = 1)) : κ < t ^ 2 := by
  have ht1 : 1 < t := one_lt_of_regimeII hκ htc hne
  rcases eq_or_lt_of_le hκ with rfl | hgt
  · nlinarith
  · exact lt_of_lt_of_le (tongueRight_sq_gt_kappa_of_one_lt hgt)
      (pow_le_pow_left₀ (zero_le_one.trans (one_le_tongueRight hκ)) htc 2)

private lemma kappa_le_cantelliKurtosis_of_tongueRight_le {t κ : ℝ} (hκ : 1 ≤ κ) (ht : 0 < t)
    (htc : tongueRight κ ≤ t) : κ ≤ cantelliKurtosis t := by
  set b := tongueLeft κ; set c := tongueRight κ
  have hbt : b ≤ t := (tongueLeft_le_tongueRight hκ).trans htc
  have hpos : 0 < (t + b) * (t + c) :=
    mul_pos (by linarith [tongueLeft_pos hκ]) (by linarith [one_le_tongueRight hκ])
  have hfac : t ^ 4 - (κ + 1) * t ^ 2 + 1 = ((t - b) * (t - c)) * ((t + b) * (t + c)) := by
    have hbc := tongueLeft_mul_tongueRight hκ; have hsum := tongueLeft_sq_add_tongueRight_sq hκ
    calc t ^ 4 - (κ + 1) * t ^ 2 + 1 = t ^ 4 - (b ^ 2 + c ^ 2) * t ^ 2 + (b * c) ^ 2 := by
          rw [hsum, hbc, one_pow]
      _ = ((t - b) * (t - c)) * ((t + b) * (t + c)) := by ring
  have hnonneg : 0 ≤ t ^ 4 - (κ + 1) * t ^ 2 + 1 := by
    rw [hfac]; exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hbt) (sub_nonneg.mpr htc)) hpos.le
  rw [cantelliKurtosis_def]
  have hdiv := div_nonneg hnonneg (sq_nonneg t)
  have hid : (t ^ 4 - (κ + 1) * t ^ 2 + 1) / t ^ 2 = t ^ 2 - 1 + 1 / t ^ 2 - κ := by
    field_simp [ht.ne']; ring
  linarith

private lemma regimeTwo_identities {t κ : ℝ} (hκ : 1 ≤ κ) (htc : tongueRight κ ≤ t)
    (hne : ¬(t = 1 ∧ κ = 1)) :
    let p := regimeTwoValue t κ
    let u := regimeTwoRoot t κ
    0 ≤ p ∧ p < 1 ∧ 0 < 1 - p ∧
      u = (t ^ 2 - κ) / (t ^ 2 - 1) ∧ 0 < u ∧ u < t ^ 2 := by
  have ht1 : 1 < t := one_lt_of_regimeII hκ htc hne
  have hkt2 : κ < t ^ 2 := kappa_lt_sq_of_regimeII hκ htc hne
  have ht2m : (0 : ℝ) < t ^ 2 - 1 := by nlinarith
  have hD : (0 : ℝ) < (t ^ 2 - 1) ^ 2 + (κ - 1) := by positivity
  set p := regimeTwoValue t κ
  have hp_nn : 0 ≤ p := div_nonneg (by linarith) hD.le
  have h1mp : 1 - p = (t ^ 2 - 1) ^ 2 / ((t ^ 2 - 1) ^ 2 + (κ - 1)) := by
    dsimp only [p]; rw [regimeTwoValue_def]; field_simp [hD.ne']; ring
  have h1mp_pos : 0 < 1 - p := by rw [h1mp]; positivity
  have hu_eq : regimeTwoRoot t κ = (t ^ 2 - κ) / (t ^ 2 - 1) := by
    rw [regimeTwoRoot_def, h1mp, regimeTwoValue_def]
    field_simp [hD.ne', ht2m.ne']; ring
  have hu_pos : 0 < regimeTwoRoot t κ := by rw [hu_eq]; exact div_pos (by linarith) ht2m
  have hu_lt : regimeTwoRoot t κ < t ^ 2 := by
    rw [hu_eq, div_lt_iff₀ ht2m]; nlinarith
  exact ⟨hp_nn, sub_pos.mp h1mp_pos, h1mp_pos, hu_eq, hu_pos, hu_lt⟩

/-- Regime II degree-`4` one-sided certificate `q(x) = (x ^ 2 - u_*) ^ 2 / (t ^ 2 - u_*) ^ 2`. -/
noncomputable def regimeIICert (t κ : ℝ) (hκ : 1 ≤ κ) (htc : tongueRight κ ≤ t)
    (hne : ¬(t = 1 ∧ κ = 1)) : OneSidedCert t κ :=
  let u := regimeTwoRoot t κ
  let d := (t ^ 2 - u) ^ 2
  have hu_lt : u < t ^ 2 := (regimeTwo_identities hκ htc hne).2.2.2.2.2
  have hd : 0 < d := sq_pos_of_pos (sub_pos.mpr hu_lt)
  have ht1 : 1 < t := one_lt_of_regimeII hκ htc hne
  have hpoly : ∀ x : ℝ,
      (u ^ 2 / d) + 0 * x + (-2 * u / d) * x ^ 2 + (1 / d) * x ^ 4 =
        (x ^ 2 - u) ^ 2 / d := fun x ↦ by ring
  mkOneSidedCert t κ (u ^ 2 / d) 0 (-2 * u / d) (1 / d) (by positivity)
    (fun x ↦ by rw [hpoly]; positivity)
    (fun x hx ↦ by
      rw [hpoly, one_le_div hd]
      have hfac : (x ^ 2 - u) ^ 2 - (t ^ 2 - u) ^ 2 =
          (x ^ 2 - t ^ 2) * (x ^ 2 + t ^ 2 - 2 * u) := by ring
      have hx2 : 0 ≤ x ^ 2 - t ^ 2 := by nlinarith
      have hsum : 0 < x ^ 2 + t ^ 2 - 2 * u := by linarith
      have hprod : 0 ≤ (x ^ 2 - t ^ 2) * (x ^ 2 + t ^ 2 - 2 * u) := mul_nonneg hx2 hsum.le
      linarith)

@[simp]
theorem regimeIICert_bound (t κ : ℝ) (hκ : 1 ≤ κ) (htc : tongueRight κ ≤ t)
    (hne : ¬(t = 1 ∧ κ = 1)) :
    (regimeIICert t κ hκ htc hne).bound = regimeTwoValue t κ := by
  rw [regimeIICert, mkOneSidedCert_bound]
  have ht1 : 1 < t := one_lt_of_regimeII hκ htc hne
  have ht2m : (t ^ 2 - 1) ≠ 0 := by nlinarith
  have hD : (t ^ 2 - 1) ^ 2 + (κ - 1) ≠ 0 := by
    have : (0 : ℝ) < (t ^ 2 - 1) ^ 2 + (κ - 1) := by positivity
    exact this.ne'
  have hu := (regimeTwo_identities hκ htc hne).2.2.2.1
  have htu : t ^ 2 - regimeTwoRoot t κ = ((t ^ 2 - 1) ^ 2 + (κ - 1)) / (t ^ 2 - 1) := by
    rw [hu]; field_simp [ht2m]; ring
  change (regimeTwoRoot t κ ^ 2 / (t ^ 2 - regimeTwoRoot t κ) ^ 2) +
    (-2 * regimeTwoRoot t κ / (t ^ 2 - regimeTwoRoot t κ) ^ 2) +
    (1 / (t ^ 2 - regimeTwoRoot t κ) ^ 2) * κ = regimeTwoValue t κ
  rw [htu, hu, regimeTwoValue_def]
  field_simp [ht2m, hD]; ring

@[simp]
theorem regimeIICert_degree (t κ : ℝ) (hκ : 1 ≤ κ) (htc : tongueRight κ ≤ t)
    (hne : ¬(t = 1 ∧ κ = 1)) :
    (regimeIICert t κ hκ htc hne).degree = 4 := by
  rw [regimeIICert, mkOneSidedCert_degree]
  have hu_lt : regimeTwoRoot t κ < t ^ 2 := (regimeTwo_identities hκ htc hne).2.2.2.2.2
  have hd : ((t ^ 2 - regimeTwoRoot t κ) ^ 2) ≠ 0 := (sq_pos_of_pos (sub_pos.mpr hu_lt)).ne'
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (one_div_ne_zero hd)

private lemma regimeII_witness_weights {t κ : ℝ} (hκ : 1 ≤ κ) (ht : 0 < t)
    (htc : tongueRight κ ≤ t) (hne : ¬(t = 1 ∧ κ = 1)) :
    let p := regimeTwoValue t κ
    let a := Real.sqrt (regimeTwoRoot t κ)
    let wp := ((1 - p) - p * t / a) / 2
    let wm := ((1 - p) + p * t / a) / 2
    0 < a ∧ a < t ∧ 0 ≤ p ∧ 0 ≤ wp ∧ 0 ≤ wm ∧ p + wp + wm = 1 := by
  rcases regimeTwo_identities hκ htc hne with ⟨hp_nn, _, h1mp_pos, _, hu_pos, hu_lt⟩
  have ht1 : 1 < t := one_lt_of_regimeII hκ htc hne
  have ht2m : (0 : ℝ) < t ^ 2 - 1 := by nlinarith
  have hkc : κ ≤ cantelliKurtosis t := kappa_le_cantelliKurtosis_of_tongueRight_le hκ ht htc
  set p := regimeTwoValue t κ
  set u := regimeTwoRoot t κ
  set a := Real.sqrt u
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hu_pos
  have ha_sq : a ^ 2 = u := Real.sq_sqrt hu_pos.le
  have ha_lt : a < t := by nlinarith
  have hD : (0 : ℝ) < (t ^ 2 - 1) ^ 2 + (κ - 1) :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos ht2m) (sub_nonneg.mpr hκ)
  have hsq_diff : ((1 - p) * a) ^ 2 - (p * t) ^ 2 = t ^ 2 * (cantelliKurtosis t - κ) /
      ((t ^ 2 - 1) ^ 2 + (κ - 1)) := by
    have h1 : ((1 - p) * a) ^ 2 - (p * t) ^ 2 = 1 - p * (1 + t ^ 2) := by
      have h1_raw : (1 - regimeTwoValue t κ) ^ 2 * regimeTwoRoot t κ -
          regimeTwoValue t κ ^ 2 * t ^ 2 = 1 - regimeTwoValue t κ * (1 + t ^ 2) := by
        rw [regimeTwoRoot_def]; field_simp [h1mp_pos.ne']; ring
      calc ((1 - p) * a) ^ 2 - (p * t) ^ 2
          = (1 - p) ^ 2 * u - p ^ 2 * t ^ 2 := by rw [mul_pow, ha_sq]; ring
        _ = 1 - p * (1 + t ^ 2) := h1_raw
    rw [h1]
    dsimp only [p]; rw [regimeTwoValue_def, cantelliKurtosis_def]
    field_simp [hD.ne', ht.ne']; ring
  have hdiff_nn : 0 ≤ ((1 - p) * a) ^ 2 - (p * t) ^ 2 := by
    rw [hsq_diff]; exact div_nonneg (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hkc)) hD.le
  have hpa_le : p * t ≤ (1 - p) * a := by
    have hprod : 0 < (1 - p) * a + p * t :=
      add_pos_of_pos_of_nonneg (mul_pos h1mp_pos ha_pos) (mul_nonneg hp_nn ht.le)
    nlinarith
  have hdiv_le : p * t / a ≤ 1 - p := (div_le_iff₀ ha_pos).mpr hpa_le
  refine ⟨ha_pos, ha_lt, hp_nn, by linarith,
    by linarith [div_nonneg (mul_nonneg hp_nn ht.le) ha_pos.le], by ring⟩

/-- Explicit three-point extremal law `p • δ_t + w_+ • δ_a + w_- • δ_{-a}` in Regime II. -/
noncomputable def regimeIIWitness (t κ : ℝ) (hκ : 1 ≤ κ) (ht : 0 < t)
    (htc : tongueRight κ ≤ t) (hne : ¬(t = 1 ∧ κ = 1)) : ProbabilityMeasure ℝ :=
  let p := regimeTwoValue t κ
  let a := Real.sqrt (regimeTwoRoot t κ)
  let wp := ((1 - p) - p * t / a) / 2
  let wm := ((1 - p) + p * t / a) / 2
  have hw := regimeII_witness_weights hκ ht htc hne
  threePointProb p wp wm t a (-a) hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1 hw.2.2.2.2.2

/-- `regimeIIWitness` lies in `boundedKurtosisEqClass κ` and has upper tail `regimeTwoValue t κ`. -/
theorem regimeIIWitness_mem_and_tail {t κ : ℝ} (hκ : 1 ≤ κ) (ht : 0 < t)
    (htc : tongueRight κ ≤ t) (hne : ¬(t = 1 ∧ κ = 1)) :
    regimeIIWitness t κ hκ ht htc hne ∈ boundedKurtosisEqClass κ ∧
      (regimeIIWitness t κ hκ ht htc hne : Measure ℝ).real (Set.Ici t) = regimeTwoValue t κ := by
  rcases regimeTwo_identities hκ htc hne with ⟨_, _, h1mp_pos, hu_eq, hu_pos, _⟩
  rcases regimeII_witness_weights hκ ht htc hne with ⟨ha_pos, ha_lt, hp_nn, hwp, hwm, hsum⟩
  have ht1 : 1 < t := one_lt_of_regimeII hκ htc hne
  have ht2m : t ^ 2 - 1 ≠ 0 := by nlinarith
  have hD : (t ^ 2 - 1) ^ 2 + (κ - 1) ≠ 0 := by
    have : (0 : ℝ) < (t ^ 2 - 1) ^ 2 + (κ - 1) := by positivity
    exact this.ne'
  set p := regimeTwoValue t κ
  set u := regimeTwoRoot t κ
  set a := Real.sqrt u
  have ha_sq : a ^ 2 = u := Real.sq_sqrt hu_pos.le
  have h1mp : 1 - p = (t ^ 2 - 1) ^ 2 / ((t ^ 2 - 1) ^ 2 + (κ - 1)) := by
    dsimp only [p]; rw [regimeTwoValue_def]; field_simp [hD]; ring
  refine ⟨threePointProb_mem_boundedKurtosisEqClass hp_nn hwp hwm hsum ?_ ?_ ?_, ?_⟩
  · have hcancel : p * t / a * a = p * t := div_mul_cancel₀ _ ha_pos.ne'
    linarith [show p * t + (((1 - p) - p * t / a) / 2) * a +
        (((1 - p) + p * t / a) / 2) * (-a) = p * t - (p * t / a * a) by ring]
  · have hvar : p * t ^ 2 + (((1 - p) - p * t / a) / 2) * a ^ 2 +
        (((1 - p) + p * t / a) / 2) * (-a) ^ 2 = p * t ^ 2 + (1 - p) * u := by
      rw [neg_sq, ha_sq]; ring
    rw [hvar]
    have h1mp_ne : 1 - regimeTwoValue t κ ≠ 0 := h1mp_pos.ne'
    change regimeTwoValue t κ * t ^ 2 + (1 - regimeTwoValue t κ) *
      ((1 - regimeTwoValue t κ * t ^ 2) / (1 - regimeTwoValue t κ)) = 1
    rw [mul_div_cancel₀ _ h1mp_ne]; ring
  · have h4 : p * t ^ 4 + (((1 - p) - p * t / a) / 2) * a ^ 4 +
        (((1 - p) + p * t / a) / 2) * (-a) ^ 4 = p * t ^ 4 + (1 - p) * u ^ 2 := by
      have ha4 : a ^ 4 = u ^ 2 := by calc a ^ 4 = (a ^ 2) ^ 2 := by ring
        _ = u ^ 2 := by rw [ha_sq]
      have hna4 : (-a) ^ 4 = u ^ 2 := by rw [show (-a) ^ 4 = a ^ 4 by ring, ha4]
      rw [ha4, hna4]; ring
    rw [h4, h1mp, hu_eq]; dsimp only [p]; rw [regimeTwoValue_def]
    field_simp [ht2m, hD]; ring
  · exact threePointProb_real_Ici_of_le_lt_lt hp_nn hwp hwm hsum le_rfl ha_lt (by linarith)

/-- **Regime II of `thm:main-map` (Tail regime)**: for `1 ≤ κ`, `0 < t`, `c(κ) ≤ t`, and
`(t, κ) ≠ (1, 1)`, `tailSupOne t κ = regimeTwoValue t κ`. -/
theorem tailSupOne_eq_of_regimeII {t κ : ℝ} (hκ : 1 ≤ κ) (ht : 0 < t)
    (htc : tongueRight κ ≤ t) (hne : ¬(t = 1 ∧ κ = 1)) :
    tailSupOne t κ = regimeTwoValue t κ := by
  have hub : tailSupOne t κ ≤ regimeTwoValue t κ :=
    (regimeIICert_bound t κ hκ htc hne) ▸ tailSupOne_le_of_cert hκ (regimeIICert t κ hκ htc hne)
  rcases regimeIIWitness_mem_and_tail hκ ht htc hne with ⟨hμ_eq, hμ_tail⟩
  have hlb : regimeTwoValue t κ ≤ tailSupOne t κ := by
    rw [← hμ_tail]; exact measureReal_Ici_le_tailSupOne (boundedKurtosisEqClass_subset κ hμ_eq)
  exact le_antisymm hub hlb

end RegimeII

/-! ### Regime IIIa: Plateau regime -/

section RegimeIIIa

/-- Regime IIIa degree-`4` one-sided certificate
`q(x) = lam₄ * ((x ^ 2 - c ^ 2) ^ 2 + k₂ * (x + c) ^ 2)` with `b = tongueLeft κ`,
`c = tongueRight κ`, `k₂ = 2 * b * (c - b)`, and `lam₄ = ((c - b) * (b + c) ^ 3)⁻¹`. -/
noncomputable def regimeIIIaCert (t κ : ℝ) (hκ : 1 < κ) (htl : max (plateauLeft κ) 0 ≤ t) :
    OneSidedCert t κ :=
  let b := tongueLeft κ
  let c := tongueRight κ
  let s := Real.sqrt (κ + 3)
  let u := Real.sqrt (κ - 1)
  let k₂ := 2 * b * (c - b)
  let lam₄ := ((c - b) * (b + c) ^ 3)⁻¹
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hsu_diff : c - b = u := tongueRight_sub_tongueLeft κ
  have hsu_sum : b + c = s := tongueLeft_add_tongueRight κ
  have hlam₄_pos : 0 < lam₄ := by
    dsimp only [lam₄]; rw [hsu_diff, hsu_sum]; positivity
  have hk₂_nn : 0 ≤ k₂ := by
    dsimp only [k₂]; rw [hsu_diff]
    exact mul_nonneg (mul_nonneg zero_le_two (tongueLeft_pos hκ.le).le) hu_pos.le
  have hpoly : ∀ x : ℝ,
      lam₄ * (c ^ 4 + k₂ * c ^ 2) + lam₄ * (2 * k₂ * c) * x +
        lam₄ * (k₂ - 2 * c ^ 2) * x ^ 2 + lam₄ * x ^ 4 =
      lam₄ * ((x ^ 2 - c ^ 2) ^ 2 + k₂ * (x + c) ^ 2) := fun x ↦ by ring
  mkOneSidedCert t κ (lam₄ * (c ^ 4 + k₂ * c ^ 2)) (lam₄ * (2 * k₂ * c))
    (lam₄ * (k₂ - 2 * c ^ 2)) lam₄ hlam₄_pos.le
    (fun x ↦ by rw [hpoly]; positivity)
    (fun x hx ↦ by
      rw [hpoly]
      let r := (s ^ 2 - 6 * s * u - 3 * u ^ 2) / 4
      have hfac : (x ^ 2 - c ^ 2) ^ 2 + k₂ * (x + c) ^ 2 - (c - b) * (b + c) ^ 3 =
          (x - b) ^ 2 * (x ^ 2 + 2 * b * x + r) := by
        have hb_su : b = (s - u) / 2 := by dsimp only [b, s, u]; rw [tongueLeft_def]
        have hc_su : c = (s + u) / 2 := by dsimp only [c, s, u]; rw [tongueRight_def]
        dsimp only [k₂, r]; rw [hb_su, hc_su]; ring
      have hquad : x ^ 2 + 2 * b * x + r = (x + b) ^ 2 - u * (s + u) := by
        have hb_su : b = (s - u) / 2 := by dsimp only [b, s, u]; rw [tongueLeft_def]
        dsimp only [r]; rw [hb_su]; ring
      have htau : Real.sqrt (u * (s + u)) ≤ x + b := by
        have h1 : plateauLeft κ ≤ t := (max_le_iff.mp htl).1
        rw [plateauLeft_def] at h1
        change Real.sqrt (u * (s + u)) - b ≤ t at h1
        linarith
      have hquad_nn : 0 ≤ x ^ 2 + 2 * b * x + r := by
        rw [hquad]
        have hsq : u * (s + u) ≤ (x + b) ^ 2 := by
          have hnn : 0 ≤ u * (s + u) := by positivity
          calc u * (s + u) = Real.sqrt (u * (s + u)) ^ 2 := (Real.sq_sqrt hnn).symm
            _ ≤ (x + b) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) htau 2
        linarith
      have hdiff_nn : 0 ≤ (x ^ 2 - c ^ 2) ^ 2 + k₂ * (x + c) ^ 2 - (c - b) * (b + c) ^ 3 := by
        rw [hfac]; exact mul_nonneg (sq_nonneg _) hquad_nn
      have hprod_pos : 0 < (c - b) * (b + c) ^ 3 := by rw [hsu_diff, hsu_sum]; positivity
      have hdiv : 1 ≤ ((x ^ 2 - c ^ 2) ^ 2 + k₂ * (x + c) ^ 2) * lam₄ := by
        dsimp only [lam₄]
        rw [← div_eq_mul_inv, one_le_div hprod_pos]
        linarith
      linarith)

@[simp]
theorem regimeIIIaCert_bound (t κ : ℝ) (hκ : 1 < κ) (htl : max (plateauLeft κ) 0 ≤ t) :
    (regimeIIIaCert t κ hκ htl).bound = plateauValue κ := by
  rw [regimeIIIaCert, mkOneSidedCert_bound, plateauValue_eq_tongueRight_div hκ.le]
  set b := tongueLeft κ; set c := tongueRight κ
  set s := Real.sqrt (κ + 3); set u := Real.sqrt (κ - 1)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs2 : s ^ 2 = κ + 3 := Real.sq_sqrt (by linarith)
  have hu2 : u ^ 2 = κ - 1 := Real.sq_sqrt (by linarith)
  have hs_u : s ^ 2 = u ^ 2 + 4 := by linarith
  have hs_4 : s ^ 4 = (u ^ 2 + 4) ^ 2 := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (u ^ 2 + 4) ^ 2 := by rw [hs_u]
  have hb_su : b = (s - u) / 2 := by dsimp only [b, s, u]; rw [tongueLeft_def]
  have hc_su : c = (s + u) / 2 := by dsimp only [c, s, u]; rw [tongueRight_def]
  have hsu_diff : c - b = u := tongueRight_sub_tongueLeft κ
  have hsu_sum : b + c = s := tongueLeft_add_tongueRight κ
  have hkappa : κ = (s ^ 2 + u ^ 2) / 2 - (s ^ 2 - u ^ 2) / 4 := by linarith
  have hnum : c ^ 4 + (2 * b * (c - b)) * c ^ 2 + ((2 * b * (c - b)) - 2 * c ^ 2) + κ =
      ((c - b) * (b + c) ^ 3) * (c / s) := by
    have h1 : (2 * b * (c - b) - 2 * c ^ 2) =
        (2 * b * (c - b) - 2 * c ^ 2) * ((s ^ 2 - u ^ 2) / 4) := by
      have : (s ^ 2 - u ^ 2) / 4 = 1 := by linarith
      rw [this, mul_one]
    rw [h1, hsu_diff, hsu_sum, hkappa, hb_su, hc_su]
    field_simp [hs_pos.ne']; ring_nf; rw [hs_4, hs_u]; ring
  change ((c - b) * (b + c) ^ 3)⁻¹ * (c ^ 4 + (2 * b * (c - b)) * c ^ 2) +
    ((c - b) * (b + c) ^ 3)⁻¹ * (2 * b * (c - b) - 2 * c ^ 2) +
    ((c - b) * (b + c) ^ 3)⁻¹ * κ = c / s
  have hprod_ne : ((c - b) * (b + c) ^ 3) ≠ 0 := by rw [hsu_diff, hsu_sum]; positivity
  calc ((c - b) * (b + c) ^ 3)⁻¹ * (c ^ 4 + (2 * b * (c - b)) * c ^ 2) +
      ((c - b) * (b + c) ^ 3)⁻¹ * (2 * b * (c - b) - 2 * c ^ 2) +
      ((c - b) * (b + c) ^ 3)⁻¹ * κ
      = ((c - b) * (b + c) ^ 3)⁻¹ *
          (c ^ 4 + (2 * b * (c - b)) * c ^ 2 + (2 * b * (c - b) - 2 * c ^ 2) + κ) := by ring
    _ = ((c - b) * (b + c) ^ 3)⁻¹ * (((c - b) * (b + c) ^ 3) * (c / s)) := by rw [hnum]
    _ = c / s := inv_mul_cancel_left₀ hprod_ne _

@[simp]
theorem regimeIIIaCert_degree (t κ : ℝ) (hκ : 1 < κ) (htl : max (plateauLeft κ) 0 ≤ t) :
    (regimeIIIaCert t κ hκ htl).degree = 4 := by
  rw [regimeIIIaCert, mkOneSidedCert_degree]
  have hsu_diff : tongueRight κ - tongueLeft κ = Real.sqrt (κ - 1) := tongueRight_sub_tongueLeft κ
  have hsu_sum : tongueLeft κ + tongueRight κ = Real.sqrt (κ + 3) := tongueLeft_add_tongueRight κ
  have hu_pos : 0 < Real.sqrt (κ - 1) := Real.sqrt_pos.mpr (by linarith)
  have hs_pos : 0 < Real.sqrt (κ + 3) := Real.sqrt_pos.mpr (by linarith)
  have hne : ((tongueRight κ - tongueLeft κ) * (tongueLeft κ + tongueRight κ) ^ 3) ≠ 0 := by
    rw [hsu_diff, hsu_sum]; positivity
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (inv_ne_zero hne)

/-- Explicit two-point extremal law `(c / s) • δ_b + (b / s) • δ_{-c}` in Regime IIIa. -/
noncomputable def regimeIIIaWitness (κ : ℝ) (hκ : 1 ≤ κ) : ProbabilityMeasure ℝ :=
  let b := tongueLeft κ
  let c := tongueRight κ
  let s := Real.sqrt (κ + 3)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hsum : c / s + b / s = 1 := by
    rw [← add_div, add_comm, tongueLeft_add_tongueRight, div_self hs_pos.ne']
  twoPointProb (c / s) (b / s) b (-c)
    (div_nonneg (zero_le_one.trans (one_le_tongueRight hκ)) hs_pos.le)
    (div_nonneg (tongueLeft_pos hκ).le hs_pos.le) hsum

/-- `regimeIIIaWitness` belongs to `boundedKurtosisEqClass κ` and has upper tail
`plateauValue κ` for `0 < t ≤ tongueLeft κ`. -/
theorem regimeIIIaWitness_mem_and_tail {t κ : ℝ} (hκ : 1 ≤ κ) (ht0 : 0 < t)
    (htu : t ≤ tongueLeft κ) :
    regimeIIIaWitness κ hκ ∈ boundedKurtosisEqClass κ ∧
      (regimeIIIaWitness κ hκ : Measure ℝ).real (Set.Ici t) = plateauValue κ := by
  set b := tongueLeft κ; set c := tongueRight κ; set s := Real.sqrt (κ + 3)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs2 : s ^ 2 = κ + 3 := Real.sq_sqrt (by linarith)
  have hbc : b * c = 1 := tongueLeft_mul_tongueRight hκ
  have hsum_bc : b + c = s := tongueLeft_add_tongueRight κ
  have hsq_bc : b ^ 2 + c ^ 2 = κ + 1 := tongueLeft_sq_add_tongueRight_sq hκ
  have hsum : c / s + b / s = 1 := by rw [← add_div, add_comm, hsum_bc, div_self hs_pos.ne']
  have hw0 : 0 ≤ c / s := div_nonneg (zero_le_one.trans (one_le_tongueRight hκ)) hs_pos.le
  have hw1 : 0 ≤ b / s := div_nonneg (tongueLeft_pos hκ).le hs_pos.le
  refine ⟨twoPointProb_mem_boundedKurtosisEqClass hw0 hw1 hsum ?_ ?_ ?_, ?_⟩
  · ring
  · calc c / s * b ^ 2 + b / s * (-c) ^ 2 = (b * c) * (b + c) / s := by ring
      _ = 1 * s / s := by rw [hbc, hsum_bc]
      _ = 1 := by rw [one_mul, div_self hs_pos.ne']
  · calc c / s * b ^ 4 + b / s * (-c) ^ 4
        = (b * c) * (b + c) * (b ^ 2 - b * c + c ^ 2) / s := by ring
      _ = 1 * s * (κ + 1 - 1) / s := by
          rw [hbc, hsum_bc, show b ^ 2 - 1 + c ^ 2 = b ^ 2 + c ^ 2 - 1 by ring, hsq_bc]
      _ = κ := by field_simp [hs_pos.ne']; ring
  · have hc_pos : 0 < c := zero_lt_one.trans_le (one_le_tongueRight hκ)
    rw [plateauValue_eq_tongueRight_div hκ]
    exact twoPointProb_real_Ici_of_le_lt hw0 hw1 hsum htu (by linarith : -c < t)

/-- **Regime IIIa of `thm:main-map` (Plateau)**: for `1 < κ ≤ 3 / 2` and
`max (plateauLeft κ) 0 ≤ t ≤ tongueLeft κ` with `0 < t`, `tailSupOne t κ = plateauValue κ`. -/
theorem tailSupOne_eq_of_regimeIIIa {t κ : ℝ} (hκ1 : 1 < κ) (_hκ2 : κ ≤ plateauKappaMax)
    (ht0 : 0 < t) (htl : max (plateauLeft κ) 0 ≤ t) (htu : t ≤ tongueLeft κ) :
    tailSupOne t κ = plateauValue κ := by
  have hub : tailSupOne t κ ≤ plateauValue κ :=
    (regimeIIIaCert_bound t κ hκ1 htl) ▸ tailSupOne_le_of_cert hκ1.le (regimeIIIaCert t κ hκ1 htl)
  rcases regimeIIIaWitness_mem_and_tail hκ1.le ht0 htu with ⟨hμ_eq, hμ_tail⟩
  have hlb : plateauValue κ ≤ tailSupOne t κ := by
    rw [← hμ_tail]; exact measureReal_Ici_le_tailSupOne (boundedKurtosisEqClass_subset κ hμ_eq)
  exact le_antisymm hub hlb

end RegimeIIIa

/-! ### Combined map (`thm:main-map`), regime coverage, and boundary gluing -/

section MainMapAndGluing

/-- **Theorem (`thm:main-map`, exact one-sided tail map)**: for `1 ≤ κ` and `0 < t`, characterizes
`tailSupOne t κ` across Regime I (Cantelli tongue), Regime II (tail regime), Regime IIIa
(plateau), and Regime IIIb (central regime). -/
theorem thm_main_map {t κ : ℝ} (hκ : 1 ≤ κ) (ht : 0 < t) :
    (tongueLeft κ ≤ t ∧ t ≤ tongueRight κ → tailSupOne t κ = 1 / (1 + t ^ 2)) ∧
    (tongueRight κ ≤ t ∧ ¬(t = 1 ∧ κ = 1) → tailSupOne t κ = regimeTwoValue t κ) ∧
    (1 < κ ∧ κ ≤ plateauKappaMax ∧ max (plateauLeft κ) 0 ≤ t ∧ t ≤ tongueLeft κ →
      tailSupOne t κ = plateauValue κ) ∧
    (∀ {w₀ w₁ w₂ k₂ lam₄ b c : ℝ}, SystemSSolution t κ w₀ w₁ w₂ k₂ lam₄ b c →
      tailSupOne t κ = w₁ + w₂) :=
  ⟨fun ⟨h1, h2⟩ ↦ tailSupOne_eq_of_regimeI hκ ht h1 h2,
   fun ⟨h1, h2⟩ ↦ tailSupOne_eq_of_regimeII hκ ht h1 h2,
   fun ⟨h1, h2, h3, h4⟩ ↦ tailSupOne_eq_of_regimeIIIa h1 h2 ht h3 h4,
   fun hS ↦ tailSupOne_eq_of_regimeIIIb hκ hS⟩

/-- Degenerate boundary slice `κ = 1`: `tailSupOne t 1` equals `1 / 2` for `0 < t ≤ 1` and `0` for
`1 < t`. -/
theorem tailSupOne_kappa_one {t : ℝ} (ht : 0 < t) :
    tailSupOne t 1 = if t ≤ 1 then 1 / 2 else 0 := by
  have huniv :
      {p : ℝ | ∃ μ ∈ boundedKurtosisClass 1, p = (μ : Measure ℝ).real (Set.Ici t)} =
        {(symmRademacherProb : Measure ℝ).real (Set.Ici t)} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, boundedKurtosisClass_one_eq_singleton]
    constructor
    · rintro ⟨μ, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨symmRademacherProb, rfl, rfl⟩
  rw [tailSupOne_def, huniv, csSup_singleton]
  split_ifs with ht1
  · exact symmRademacherProb_real_Ici_of_lt_le (by linarith) ht1
  · exact symmRademacherProb_real_Ici_of_one_lt (not_le.mp ht1)

/-- **Regime coverage for `1 < κ` and `0 < t`**: every `(t, κ)` with `1 < κ` and `0 < t` lies in
Regime I, Regime II, Regime IIIa, or the Regime IIIb parameter wedge. -/
theorem regime_coverage {t κ : ℝ} (hκ : 1 < κ) (ht : 0 < t) :
    (tongueLeft κ ≤ t ∧ t ≤ tongueRight κ) ∨
    (tongueRight κ ≤ t ∧ ¬(t = 1 ∧ κ = 1)) ∨
    (1 < κ ∧ κ ≤ plateauKappaMax ∧ max (plateauLeft κ) 0 ≤ t ∧ t ≤ tongueLeft κ) ∨
    ((1 < κ ∧ κ ≤ plateauKappaMax ∧ 0 < t ∧ t < plateauLeft κ) ∨
      (plateauKappaMax < κ ∧ 0 < t ∧ t < tongueLeft κ)) := by
  by_cases htc : tongueRight κ ≤ t
  · exact Or.inr (Or.inl ⟨htc, fun ⟨_, hk1⟩ ↦ by linarith⟩)
  · push Not at htc
    by_cases hbt : tongueLeft κ ≤ t
    · exact Or.inl ⟨hbt, htc.le⟩
    · push Not at hbt
      by_cases hkp : κ ≤ plateauKappaMax
      · by_cases htau : plateauLeft κ ≤ t
        · exact Or.inr (Or.inr (Or.inl ⟨hκ, hkp, max_le htau ht.le, hbt.le⟩))
        · push Not at htau
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hκ, hkp, ht, htau⟩)))
      · push Not at hkp
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hkp, ht, hbt⟩)))

/-- **Gluing between Regime I and Regime II** along the right tongue boundary `t = c(κ)`
(`1 < κ`): `1 / (1 + c(κ) ^ 2) = regimeTwoValue (c(κ)) κ`. -/
theorem gluing_regimeI_regimeII {κ : ℝ} (hκ : 1 < κ) :
    1 / (1 + tongueRight κ ^ 2) = regimeTwoValue (tongueRight κ) κ :=
  (regimeTwoValue_at_tongueRight hκ).symm

/-- **Gluing between Regime IIIa and Regime I** along the left tongue boundary `t = b(κ)`
(`1 ≤ κ`): `plateauValue κ = 1 / (1 + b(κ) ^ 2)`. -/
theorem gluing_regimeIIIa_regimeI {κ : ℝ} (hκ : 1 ≤ κ) :
    plateauValue κ = 1 / (1 + tongueLeft κ ^ 2) :=
  plateauValue_at_tongueLeft hκ

end MainMapAndGluing

/-! ### Endpoint certificate upper bound at `t = 0` -/

section EndpointCert

/-- Endpoint degree-`4` one-sided certificate at `t = 0` valid for every `1 ≤ κ`, with
`b₀ = √(2κ / 3)`, `c₀ = b₀ (1 + √3) / 2`, `k₂ = 2 b₀ (c₀ - b₀)`, and
`lam₄ = ((c₀ - b₀)(b₀ + c₀) ^ 3)⁻¹`. -/
noncomputable def endpointCert (κ : ℝ) (hκ : 1 ≤ κ) : OneSidedCert 0 κ :=
  let b₀ := Real.sqrt (2 * κ / 3)
  let c₀ := b₀ * ((1 + Real.sqrt 3) / 2)
  let k₂ := 2 * b₀ * (c₀ - b₀)
  let lam₄ := ((c₀ - b₀) * (b₀ + c₀) ^ 3)⁻¹
  have hr3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr3_gt : 1 < Real.sqrt 3 := by nlinarith
  have hb₀_pos : 0 < b₀ := Real.sqrt_pos.mpr (by linarith)
  have hcb_pos : 0 < c₀ - b₀ := by dsimp only [c₀]; nlinarith
  have hsum_pos : 0 < b₀ + c₀ := by dsimp only [c₀]; nlinarith
  have hlam₄_pos : 0 < lam₄ := by dsimp only [lam₄]; positivity
  have hk₂_nn : 0 ≤ k₂ := by dsimp only [k₂]; positivity
  have hpoly : ∀ x : ℝ,
      lam₄ * (c₀ ^ 4 + k₂ * c₀ ^ 2) + lam₄ * (2 * k₂ * c₀) * x +
        lam₄ * (k₂ - 2 * c₀ ^ 2) * x ^ 2 + lam₄ * x ^ 4 =
      lam₄ * ((x ^ 2 - c₀ ^ 2) ^ 2 + k₂ * (x + c₀) ^ 2) := fun x ↦ by ring
  mkOneSidedCert 0 κ (lam₄ * (c₀ ^ 4 + k₂ * c₀ ^ 2)) (lam₄ * (2 * k₂ * c₀))
    (lam₄ * (k₂ - 2 * c₀ ^ 2)) lam₄ hlam₄_pos.le
    (fun x ↦ by rw [hpoly]; positivity)
    (fun x hx ↦ by
      rw [hpoly]
      have hfac : (x ^ 2 - c₀ ^ 2) ^ 2 + k₂ * (x + c₀) ^ 2 - (c₀ - b₀) * (b₀ + c₀) ^ 3 =
          x * (x + 2 * b₀) * (x - b₀) ^ 2 := by
        dsimp only [k₂, c₀]; ring_nf; rw [hr3_sq]; ring
      have hprod_pos : 0 < (c₀ - b₀) * (b₀ + c₀) ^ 3 := by positivity
      have hdiff_nn : 0 ≤ (x ^ 2 - c₀ ^ 2) ^ 2 + k₂ * (x + c₀) ^ 2 - (c₀ - b₀) * (b₀ + c₀) ^ 3 := by
        rw [hfac]; positivity
      have hdiv : 1 ≤ ((x ^ 2 - c₀ ^ 2) ^ 2 + k₂ * (x + c₀) ^ 2) * lam₄ := by
        dsimp only [lam₄]
        rw [← div_eq_mul_inv, one_le_div hprod_pos]
        linarith
      linarith)

@[simp]
theorem endpointCert_bound {κ : ℝ} (hκ : 1 ≤ κ) :
    (endpointCert κ hκ).bound = endpointValue κ := by
  rw [endpointCert, mkOneSidedCert_bound, endpointValue_def]
  set b₀ := Real.sqrt (2 * κ / 3)
  set c₀ := b₀ * ((1 + Real.sqrt 3) / 2)
  set k₂ := 2 * b₀ * (c₀ - b₀)
  set lam₄ := ((c₀ - b₀) * (b₀ + c₀) ^ 3)⁻¹
  have hr3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [hr3_sq]
  have hr3_4 : Real.sqrt 3 ^ 4 = 9 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hr3_sq]; norm_num
  have hr3_gt : 1 < Real.sqrt 3 := by nlinarith
  have hb₀_pos : 0 < b₀ := Real.sqrt_pos.mpr (by linarith)
  have hb₀_sq : b₀ ^ 2 = 2 * κ / 3 := Real.sq_sqrt (by linarith)
  have hcb_pos : 0 < c₀ - b₀ := by dsimp only [c₀]; nlinarith
  have hsum_pos : 0 < b₀ + c₀ := by dsimp only [c₀]; nlinarith
  have hprod_ne : ((c₀ - b₀) * (b₀ + c₀) ^ 3) ≠ 0 := by positivity
  have hden_pos : (0 : ℝ) < κ * (3 + 2 * Real.sqrt 3) := by positivity
  have hden_id : (c₀ - b₀) * (b₀ + c₀) ^ 3 = κ ^ 2 * (3 + 2 * Real.sqrt 3) / 3 := by
    have h1 : (c₀ - b₀) * (b₀ + c₀) ^ 3 =
        (b₀ ^ 2) ^ 2 * (((1 + Real.sqrt 3) / 2 - 1) * (1 + (1 + Real.sqrt 3) / 2) ^ 3) := by
      dsimp only [c₀]; ring
    rw [h1, hb₀_sq]; ring_nf; rw [hr3_4, hr3_3, hr3_sq]; ring
  have hnum_id : c₀ ^ 4 + k₂ * c₀ ^ 2 + (k₂ - 2 * c₀ ^ 2) + κ =
      κ * (κ * (3 + 2 * Real.sqrt 3) - 3) / 3 := by
    have h1 : c₀ ^ 4 + k₂ * c₀ ^ 2 =
        (b₀ ^ 2) ^ 2 * (((1 + Real.sqrt 3) / 2) ^ 4 +
          2 * ((1 + Real.sqrt 3) / 2 - 1) * ((1 + Real.sqrt 3) / 2) ^ 2) := by
      dsimp only [k₂, c₀]; ring
    have h2 : k₂ - 2 * c₀ ^ 2 =
        b₀ ^ 2 * (2 * ((1 + Real.sqrt 3) / 2 - 1) - 2 * ((1 + Real.sqrt 3) / 2) ^ 2) := by
      dsimp only [k₂, c₀]; ring
    rw [h1, h2, hb₀_sq]; ring_nf; rw [hr3_4, hr3_3, hr3_sq]; ring
  change lam₄ * (c₀ ^ 4 + k₂ * c₀ ^ 2) + lam₄ * (k₂ - 2 * c₀ ^ 2) + lam₄ * κ =
    1 - (2 * Real.sqrt 3 - 3) / κ
  calc lam₄ * (c₀ ^ 4 + k₂ * c₀ ^ 2) + lam₄ * (k₂ - 2 * c₀ ^ 2) + lam₄ * κ
      = ((c₀ - b₀) * (b₀ + c₀) ^ 3)⁻¹ *
          (c₀ ^ 4 + k₂ * c₀ ^ 2 + (k₂ - 2 * c₀ ^ 2) + κ) := by dsimp only [lam₄]; ring
    _ = (κ ^ 2 * (3 + 2 * Real.sqrt 3) / 3)⁻¹ * (κ * (κ * (3 + 2 * Real.sqrt 3) - 3) / 3) := by
          rw [hden_id, hnum_id]
    _ = 1 - (2 * Real.sqrt 3 - 3) / κ := by
          field_simp [hden_pos.ne', (show κ ≠ 0 by linarith)]; ring_nf; rw [hr3_sq]; ring

@[simp]
theorem endpointCert_degree {κ : ℝ} (hκ : 1 ≤ κ) : (endpointCert κ hκ).degree = 4 := by
  rw [endpointCert, mkOneSidedCert_degree]
  set b₀ := Real.sqrt (2 * κ / 3)
  set c₀ := b₀ * ((1 + Real.sqrt 3) / 2)
  have hr3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hr3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr3_gt : 1 < Real.sqrt 3 := by nlinarith
  have hb₀_pos : 0 < b₀ := Real.sqrt_pos.mpr (by linarith)
  have hcb_pos : 0 < c₀ - b₀ := by dsimp only [c₀]; nlinarith
  have hsum_pos : 0 < b₀ + c₀ := by dsimp only [c₀]; nlinarith
  have hne : ((c₀ - b₀) * (b₀ + c₀) ^ 3) ≠ 0 := by positivity
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (inv_ne_zero hne)

/-- **Endpoint upper bound (`prop:endpoint` upper bound)**: for every `1 ≤ κ`,
`tailSupOne 0 κ ≤ endpointValue κ`. -/
theorem tailSupOne_zero_le_endpointValue {κ : ℝ} (hκ : 1 ≤ κ) :
    tailSupOne 0 κ ≤ endpointValue κ :=
  (endpointCert_bound hκ) ▸ tailSupOne_le_of_cert hκ (endpointCert κ hκ)

end EndpointCert

end Papers.arxiv_2607_05226
