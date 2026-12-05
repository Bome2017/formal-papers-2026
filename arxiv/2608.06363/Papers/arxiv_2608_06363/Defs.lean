module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Engelund Mathiasen, Jian Qian,
   Nikita Zhivotovskiy, "An Optimal Agnostic PAC Algorithm", arXiv:2608.06363 (v1),
   https://arxiv.org/abs/2608.06363. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.Trace
public import PaperLib.Probability.EmpiricalProcess.Shattering

/-!
# Shared Definitions for the Optimal Agnostic PAC Algorithm (`arXiv:2608.06363v1`)

Core definitions, measurability lemmas, risk functionals, threshold classes, and binary VC-dimension
and trace interfaces used throughout the formalization of *An Optimal Agnostic PAC Algorithm*
(`arXiv:2608.06363v1`).

## Main declarations

- `Papers.arxiv_2608_06363.binaryRisk`, `Papers.arxiv_2608_06363.scoreRisk`,
  `Papers.arxiv_2608_06363.empErrCount`, `Papers.arxiv_2608_06363.empBinaryRisk`,
  `Papers.arxiv_2608_06363.optBinaryRisk`, `Papers.arxiv_2608_06363.empMinBinaryRisk`:
  population binary and randomized score risks, empirical error counts, and optimal risks.
- `Papers.arxiv_2608_06363.threshRule`, `Papers.arxiv_2608_06363.constNegRule`,
  `Papers.arxiv_2608_06363.thresholdClass`, `Papers.arxiv_2608_06363.ratThresholdRule`,
  `Papers.arxiv_2608_06363.exists_seq_ratThresholdRule_tendsto`: threshold binary hypothesis
  class and countable left-limit rational approximation.
- `Papers.arxiv_2608_06363.posSetClass`, `Papers.arxiv_2608_06363.HasBinaryVCDimLe`,
  `Papers.arxiv_2608_06363.posFinsetFamily`, `Papers.arxiv_2608_06363.traceClass`,
  `Papers.arxiv_2608_06363.HasCountableTrace`: canonical binary VC dimension and trace API
  bridging `ProbabilityTheory.HasVCDimLe` and `Finset.vcDim`.

## Source correspondence

Corresponds to the shared notation and setup in Sections 1–3 (`main.tex` lines 81–115, 221–248,
468–477, 655–668, 1140–1147) of `main.tex` (`arXiv:2608.06363v1`).

## Formalization Notes

None.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2608_06363

public section

/-! ### 1. Measurability and Algebra of `ℤˣ` Labels -/

section UnitsIntAPI

/-- A function into `ℤˣ` is measurable if and only if the preimage of `1` is measurable. -/
theorem measurable_units_int_iff {α : Type*} [MeasurableSpace α] (f : α → ℤˣ) :
    Measurable f ↔ MeasurableSet {a | f a = 1} := by
  classical
  refine ⟨fun hf ↦ ?_, fun h1 s _ ↦ ?_⟩
  · have hpre : {a | f a = 1} = f ⁻¹' (Units.val ⁻¹' {(1 : ℤ)}) := by
      ext a; exact Units.ext_iff
    rw [hpre]
    exact hf ⟨{(1 : ℤ)}, .of_discrete, rfl⟩
  · have hneg : MeasurableSet {a | f a = -1} := by
      convert h1.compl using 1
      ext a
      rcases Int.units_eq_one_or (f a) with h | h <;> simp [h]
    have hpre : f ⁻¹' s = (if (1 : ℤˣ) ∈ s then {a | f a = 1} else ∅) ∪
        (if (-1 : ℤˣ) ∈ s then {a | f a = -1} else ∅) := by
      ext a
      rcases Int.units_eq_one_or (f a) with h | h <;> simp [h]
    rw [hpre]
    exact MeasurableSet.union (by split_ifs <;> simp [h1]) (by split_ifs <;> simp [hneg])

/-- The disagreement set `{a | f a ≠ g a}` of two measurable `ℤˣ`-valued maps is measurable. -/
theorem measurableSet_units_int_ne {α : Type*} [MeasurableSpace α]
    {f g : α → ℤˣ} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {a | f a ≠ g a} := by
  have hf1 := (measurable_units_int_iff f).mp hf
  have hg1 := (measurable_units_int_iff g).mp hg
  have heq : {a | f a ≠ g a} =
      ({a | f a = 1} ∩ {a | g a = 1}ᶜ) ∪ ({a | f a = 1}ᶜ ∩ {a | g a = 1}) := by
    ext a
    rcases Int.units_eq_one_or (f a) with h1 | h1 <;>
      rcases Int.units_eq_one_or (g a) with h2 | h2 <;> simp [h1, h2]
  rw [heq]
  exact (hf1.inter hg1.compl).union (hf1.compl.inter hg1)

/-- The preimage `{a | f a = -1}` of `-1` under a measurable `ℤˣ`-valued map is measurable. -/
theorem measurableSet_units_int_eq_neg_one {α : Type*} [MeasurableSpace α]
    {f : α → ℤˣ} (hf : Measurable f) : MeasurableSet {a | f a = -1} := by
  convert ((measurable_units_int_iff f).mp hf).compl using 1
  ext a
  rcases Int.units_eq_one_or (f a) with h | h <;> simp [h]

/-- Every element of `ℤˣ` squares to `1` as a real number. -/
@[simp]
theorem unitsIntCast_sq (y : ℤˣ) : ((y : ℤ) : ℝ) ^ 2 = 1 := by
  rcases Int.units_eq_one_or y with rfl | rfl <;> norm_num

/-- Every element of `ℤˣ` has absolute value `1` as a real number. -/
@[simp]
theorem unitsIntCast_abs (y : ℤˣ) : |((y : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or y with rfl | rfl <;> norm_num

/-- For `a ∈ [-1, 1]` and `y ∈ ℤˣ`, `|a - y| / 2 = (1 - a * y) / 2`. -/
theorem half_abs_sub_unitsInt_eq {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 1) (y : ℤˣ) :
    |a - ((y : ℤ) : ℝ)| / 2 = (1 - a * ((y : ℤ) : ℝ)) / 2 := by
  rcases Int.units_eq_one_or y with rfl | rfl
  · simp only [Units.val_one, Int.cast_one, mul_one]
    rw [abs_of_nonpos (by linarith [ha.2]), neg_sub]
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, mul_neg, mul_one,
      sub_neg_eq_add]
    rw [abs_of_nonneg (by linarith [ha.1])]
    ring

/-- Indicator of disagreement on `ℤˣ` expressed as `(1 - a * b) / 2`. -/
theorem ite_ne_unitsInt_eq {a b : ℤˣ} :
    (if a ≠ b then (1 : ℝ) else 0) = (1 - ((a : ℤ) : ℝ) * ((b : ℤ) : ℝ)) / 2 := by
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;> norm_num

/-- Indicator of disagreement on `ℤˣ` expressed as `|a - b| / 2`. -/
theorem ite_ne_unitsInt_eq_half_abs {a b : ℤˣ} :
    (if a ≠ b then (1 : ℝ) else 0) = |((a : ℤ) : ℝ) - ((b : ℤ) : ℝ)| / 2 := by
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;> norm_num

end UnitsIntAPI

/-! ### 2. Population Risk, Score Risk, and Empirical Risk -/

section RiskDefinitions

/-- Population binary misclassification risk $\mathbb{P}(h(X) \ne Y)$ of a classifier
$h : \mathcal{X} \to \mathbb{Z}^\times$ under a joint measure $P$ on
$\mathcal{X} \times \mathbb{Z}^\times$. -/
def binaryRisk {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ)) (h : 𝒳 → ℤˣ) : ℝ :=
  P.real {z : 𝒳 × ℤˣ | h z.1 ≠ z.2}

/-- Definitional expansion of `binaryRisk`. -/
lemma binaryRisk_def {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ)) (h : 𝒳 → ℤˣ) :
    binaryRisk P h = P.real {z : 𝒳 × ℤˣ | h z.1 ≠ z.2} := by rfl

/-- Population binary risk is nonnegative. -/
theorem binaryRisk_nonneg {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ)) (h : 𝒳 → ℤˣ) :
    0 ≤ binaryRisk P h := measureReal_nonneg

/-- Under a probability measure, population binary risk is at most `1`. -/
theorem binaryRisk_le_one {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ))
    [IsProbabilityMeasure P] (h : 𝒳 → ℤˣ) : binaryRisk P h ≤ 1 := measureReal_le_one

/-- For a measurable classifier $h$ and measure $P$, `binaryRisk P h` equals the expectation
$\int \mathbf{1}\{h(x) \ne y\}\,dP(x, y)$. -/
theorem binaryRisk_eq_integral {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ))
    {h : 𝒳 → ℤˣ} (hh : Measurable h) :
    binaryRisk P h = ∫ z, (if h z.1 ≠ z.2 then (1 : ℝ) else 0) ∂P := by
  let A : Set (𝒳 × ℤˣ) := {z : 𝒳 × ℤˣ | h z.1 ≠ z.2}
  have hA : MeasurableSet A := measurableSet_units_int_ne (hh.comp measurable_fst) measurable_snd
  have hind : (fun z : 𝒳 × ℤˣ ↦ if h z.1 ≠ z.2 then (1 : ℝ) else 0) =
      A.indicator (fun _ ↦ (1 : ℝ)) := by
    ext z; by_cases hz : h z.1 = z.2 <;> simp [A, hz]
  rw [binaryRisk_def, hind, integral_indicator_const 1 hA, smul_eq_mul, mul_one]

/-- Population binary risk of a jointly measurable data-dependent classifier `hHat` is measurable
in the sample `S : Fin k → 𝒳 × ℤˣ`. -/
theorem measurable_binaryRisk_comp {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure (𝒳 × ℤˣ)) [SFinite P] {k : ℕ}
    (hHat : (Fin k → 𝒳 × ℤˣ) → 𝒳 → ℤˣ) (hhHat_meas : Measurable (Function.uncurry hHat)) :
    Measurable (fun S : Fin k → 𝒳 × ℤˣ ↦ binaryRisk P (hHat S)) := by
  rw [show (fun S : Fin k → 𝒳 × ℤˣ ↦ binaryRisk P (hHat S)) = fun S ↦
      ∫ z : 𝒳 × ℤˣ, (if Function.uncurry hHat (S, z.1) ≠ z.2 then (1 : ℝ) else 0) ∂P from by
    ext S
    exact binaryRisk_eq_integral P (hhHat_meas.comp (measurable_const.prodMk measurable_id))]
  exact (Measurable.ite (measurableSet_units_int_ne
    (hhHat_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
    (measurable_snd.comp measurable_snd)) measurable_const
    measurable_const).stronglyMeasurable.integral_prod_right'.measurable

/-- Population risk $L(g) = \frac{1}{2}\mathbb{E}|g(X) - Y|$ of a randomized score predictor
$g : \mathcal{X} \to [-1, 1]$. -/
def scoreRisk {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ)) (g : 𝒳 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ z : 𝒳 × ℤˣ, |g z.1 - ((z.2 : ℤ) : ℝ)| ∂P

/-- Definitional expansion of `scoreRisk`. -/
lemma scoreRisk_def {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ)) (g : 𝒳 → ℝ) :
    scoreRisk P g = (1 / 2 : ℝ) * ∫ z : 𝒳 × ℤˣ, |g z.1 - ((z.2 : ℤ) : ℝ)| ∂P := by rfl

/-- `scoreRisk` is nonnegative. -/
theorem scoreRisk_nonneg {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ)) (g : 𝒳 → ℝ) :
    0 ≤ scoreRisk P g :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ abs_nonneg _)

private lemma measurable_unitsIntCast_real :
    Measurable (fun y : ℤˣ ↦ ((y : ℤ) : ℝ)) := by
  have heq : (fun y : ℤˣ ↦ ((y : ℤ) : ℝ)) = fun y ↦ if y = 1 then (1 : ℝ) else -1 := by
    ext y; rcases Int.units_eq_one_or y with rfl | rfl <;> norm_num
  rw [heq]
  exact Measurable.ite ((measurable_units_int_iff (id : ℤˣ → ℤˣ)).mp measurable_id)
    measurable_const measurable_const

/-- For a measurable `[-1, 1]`-valued score `g` under a probability measure `P`,
`scoreRisk P g ≤ 1`. -/
theorem scoreRisk_le_one {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ))
    [IsProbabilityMeasure P] {g : 𝒳 → ℝ} (hg_meas : Measurable g)
    (hg_range : ∀ x, g x ∈ Set.Icc (-1 : ℝ) 1) : scoreRisk P g ≤ 1 := by
  have hsub : Measurable (fun z : 𝒳 × ℤˣ ↦ g z.1 - ((z.2 : ℤ) : ℝ)) :=
    (hg_meas.comp measurable_fst).sub (measurable_unitsIntCast_real.comp measurable_snd)
  have hint : Integrable (fun z : 𝒳 × ℤˣ ↦ |g z.1 - ((z.2 : ℤ) : ℝ)|) P := by
    refine Integrable.of_bound (continuous_abs.measurable.comp hsub).aestronglyMeasurable
      2 (ae_of_all P fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    have hgx := hg_range z.1
    rcases Int.units_eq_one_or z.2 with hz | hz <;> simp only [hz] <;>
      rw [abs_le] <;> constructor <;> norm_num <;> linarith [hgx.1, hgx.2]
  rw [scoreRisk_def]
  have hle : ∫ z : 𝒳 × ℤˣ, |g z.1 - ((z.2 : ℤ) : ℝ)| ∂P ≤ 2 := by
    refine (integral_mono hint (integrable_const (2 : ℝ)) fun z ↦ ?_).trans_eq (by simp)
    have hgx := hg_range z.1
    rcases Int.units_eq_one_or z.2 with hz | hz <;> simp only [hz] <;>
      rw [abs_le] <;> constructor <;> norm_num <;> linarith [hgx.1, hgx.2]
  linarith

/-- For a measurable `ℤˣ`-valued classifier `h`, `scoreRisk` of `(fun x ↦ ((h x : ℤ) : ℝ))`
equals `binaryRisk P h`. -/
theorem scoreRisk_eq_binaryRisk {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ))
    {h : 𝒳 → ℤˣ} (hh : Measurable h) :
    scoreRisk P (fun x ↦ ((h x : ℤ) : ℝ)) = binaryRisk P h := by
  rw [scoreRisk_def, binaryRisk_eq_integral P hh, ← integral_const_mul]
  congr 1; ext z
  rcases Int.units_eq_one_or (h z.1) with h1 | h1 <;>
    rcases Int.units_eq_one_or z.2 with h2 | h2 <;> simp [h1, h2] <;> norm_num

/-- `scoreRisk` of a `[-1, 1]`-valued predictor equals
`(1 / 2) * ∫ (1 - g(x) y) dP(x, y)`. -/
theorem scoreRisk_eq_half_integral_one_sub {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ))
    {g : 𝒳 → ℝ} (hg_range : ∀ x, g x ∈ Set.Icc (-1 : ℝ) 1) :
    scoreRisk P g = (1 / 2 : ℝ) * ∫ z : 𝒳 × ℤˣ, (1 - g z.1 * ((z.2 : ℤ) : ℝ)) ∂P := by
  rw [scoreRisk_def]
  congr 1
  refine integral_congr_ae (ae_of_all P fun z ↦ ?_)
  have h := half_abs_sub_unitsInt_eq (hg_range z.1) z.2
  linarith

/-- Linearity of `scoreRisk` for an average of `[-1, 1]`-valued measurable predictors. -/
theorem scoreRisk_finset_avg {𝒳 ι : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ))
    [IsProbabilityMeasure P] (s : Finset ι) (hs : s.Nonempty) (q : ι → 𝒳 → ℝ)
    (hq_meas : ∀ i ∈ s, Measurable (q i))
    (hq_range : ∀ i ∈ s, ∀ x, q i x ∈ Set.Icc (-1 : ℝ) 1) :
    scoreRisk P (fun x ↦ (s.card : ℝ)⁻¹ * ∑ i ∈ s, q i x) =
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, scoreRisk P (q i) := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have havg_range : ∀ x, (s.card : ℝ)⁻¹ * ∑ i ∈ s, q i x ∈ Set.Icc (-1 : ℝ) 1 := fun x ↦ by
    have hsum_lo : -(s.card : ℝ) ≤ ∑ i ∈ s, q i x := by
      calc -(s.card : ℝ) = ∑ _i ∈ s, (-1 : ℝ) := by simp
        _ ≤ ∑ i ∈ s, q i x := Finset.sum_le_sum fun i hi ↦ (hq_range i hi x).1
    have hsum_hi : ∑ i ∈ s, q i x ≤ (s.card : ℝ) := by
      calc ∑ i ∈ s, q i x ≤ ∑ _i ∈ s, (1 : ℝ) :=
            Finset.sum_le_sum fun i hi ↦ (hq_range i hi x).2
        _ = (s.card : ℝ) := by simp
    constructor
    · rw [show (-1 : ℝ) = (s.card : ℝ)⁻¹ * (-(s.card : ℝ)) by field_simp [hcard_pos.ne']]
      exact mul_le_mul_of_nonneg_left hsum_lo (inv_nonneg.mpr hcard_pos.le)
    · rw [inv_mul_le_iff₀ hcard_pos]; linarith
  have hint : ∀ i ∈ s, Integrable (fun z : 𝒳 × ℤˣ ↦ 1 - q i z.1 * ((z.2 : ℤ) : ℝ)) P :=
    fun i hi ↦ by
      have hm : Measurable (fun z : 𝒳 × ℤˣ ↦ 1 - q i z.1 * ((z.2 : ℤ) : ℝ)) :=
        measurable_const.sub ((hq_meas i hi |>.comp measurable_fst).mul
          (measurable_unitsIntCast_real.comp measurable_snd))
      refine Integrable.of_bound hm.aestronglyMeasurable 2 (ae_of_all P fun z ↦ ?_)
      have hq := hq_range i hi z.1
      rcases Int.units_eq_one_or z.2 with hz | hz <;> simp only [hz] <;>
        rw [Real.norm_eq_abs, abs_le] <;> constructor <;> norm_num <;> linarith [hq.1, hq.2]
  rw [scoreRisk_eq_half_integral_one_sub P havg_range]
  have hfun : (fun z : 𝒳 × ℤˣ ↦
      1 - ((s.card : ℝ)⁻¹ * ∑ i ∈ s, q i z.1) * ((z.2 : ℤ) : ℝ)) =
      fun z ↦ (s.card : ℝ)⁻¹ * ∑ i ∈ s, (1 - q i z.1 * ((z.2 : ℤ) : ℝ)) := by
    ext z
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_mul]
    field_simp [hcard_pos.ne']
  rw [hfun, integral_const_mul, integral_finsetSum s hint]
  have hsum_eq : ∑ i ∈ s, scoreRisk P (q i) =
      (1 / 2 : ℝ) * ∑ i ∈ s, ∫ z : 𝒳 × ℤˣ, (1 - q i z.1 * ((z.2 : ℤ) : ℝ)) ∂P := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ scoreRisk_eq_half_integral_one_sub P (hq_range i hi)
  rw [hsum_eq]
  ring

/-- Population risk `scoreRisk` of a jointly measurable data-dependent score `qHat` is measurable
in the sample `S : Fin k → 𝒳 × ℤˣ`. -/
theorem measurable_scoreRisk_comp {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Measure (𝒳 × ℤˣ)) [IsProbabilityMeasure P] {k : ℕ}
    (qHat : (Fin k → 𝒳 × ℤˣ) → 𝒳 → ℝ) (hqHat_meas : Measurable (Function.uncurry qHat)) :
    Measurable (fun S : Fin k → 𝒳 × ℤˣ ↦ scoreRisk P (qHat S)) := by
  have hm : Measurable (Function.uncurry fun (S : Fin k → 𝒳 × ℤˣ) (z : 𝒳 × ℤˣ) ↦
      |Function.uncurry qHat (S, z.1) - ((z.2 : ℤ) : ℝ)|) :=
    continuous_abs.measurable.comp
      ((hqHat_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).sub
        (measurable_unitsIntCast_real.comp (measurable_snd.comp measurable_snd)))
  have heq : (fun S : Fin k → 𝒳 × ℤˣ ↦ scoreRisk P (qHat S)) =
      fun S ↦ (1 / 2 : ℝ) * ∫ z : 𝒳 × ℤˣ, |Function.uncurry qHat (S, z.1) - ((z.2 : ℤ) : ℝ)|
        ∂P := by
    ext S; simp [scoreRisk_def, Function.uncurry]
  rw [heq]
  exact measurable_const.mul hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Number of misclassified sample points $|\{i \in \mathrm{Fin}\,k : h(X_i) \ne Y_i\}|$. -/
def empErrCount {𝒳 : Type*} {k : ℕ} (S : Fin k → 𝒳 × ℤˣ) (h : 𝒳 → ℤˣ) : ℕ :=
  (Finset.univ.filter fun i : Fin k ↦ h (S i).1 ≠ (S i).2).card

/-- Definitional expansion of `empErrCount`. -/
lemma empErrCount_def {𝒳 : Type*} {k : ℕ} (S : Fin k → 𝒳 × ℤˣ) (h : 𝒳 → ℤˣ) :
    empErrCount S h = (Finset.univ.filter fun i : Fin k ↦ h (S i).1 ≠ (S i).2).card := by rfl

/-- `empErrCount` is invariant under permuting the sample. -/
theorem empErrCount_comp_equiv {𝒳 : Type*} {k : ℕ} (S : Fin k → 𝒳 × ℤˣ)
    (e : Fin k ≃ Fin k) (h : 𝒳 → ℤˣ) :
    empErrCount (S ∘ e) h = empErrCount S h := by
  rw [empErrCount_def, empErrCount_def]
  exact Finset.card_bij (fun i _ ↦ e i)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ heq ↦ e.injective heq)
    (fun j hj ↦ ⟨e.symm j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩)

/-- Empirical binary risk $k^{-1} \sum_{i=1}^k \mathbf{1}\{h(X_i) \ne Y_i\}$ on a labeled sample
$S : \mathrm{Fin}\,k \to \mathcal{X} \times \mathbb{Z}^\times$. -/
def empBinaryRisk {𝒳 : Type*} {k : ℕ} (S : Fin k → 𝒳 × ℤˣ) (h : 𝒳 → ℤˣ) : ℝ :=
  (k : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin k ↦ h (S i).1 ≠ (S i).2).card : ℝ)

/-- Definitional expansion of `empBinaryRisk`. -/
lemma empBinaryRisk_def {𝒳 : Type*} {k : ℕ} (S : Fin k → 𝒳 × ℤˣ) (h : 𝒳 → ℤˣ) :
    empBinaryRisk S h =
      (k : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin k ↦ h (S i).1 ≠ (S i).2).card : ℝ) := by rfl

/-- `empBinaryRisk` equals `k⁻¹ * empErrCount S h`. -/
theorem empBinaryRisk_eq_mul_empErrCount {𝒳 : Type*} {k : ℕ} (S : Fin k → 𝒳 × ℤˣ)
    (h : 𝒳 → ℤˣ) : empBinaryRisk S h = (k : ℝ)⁻¹ * (empErrCount S h : ℝ) := by
  rw [empBinaryRisk_def, empErrCount_def]

/-- `empBinaryRisk` is nonnegative. -/
theorem empBinaryRisk_nonneg {𝒳 : Type*} {k : ℕ} (S : Fin k → 𝒳 × ℤˣ) (h : 𝒳 → ℤˣ) :
    0 ≤ empBinaryRisk S h := by
  rw [empBinaryRisk_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k)) (Nat.cast_nonneg _)

/-- `empBinaryRisk` is at most `1`. -/
theorem empBinaryRisk_le_one {𝒳 : Type*} {k : ℕ} (S : Fin k → 𝒳 × ℤˣ) (h : 𝒳 → ℤˣ) :
    empBinaryRisk S h ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [empBinaryRisk_def]
  · rw [empBinaryRisk_eq_mul_empErrCount]
    have hcard : (empErrCount S h : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin k)
    exact (mul_le_mul_of_nonneg_left hcard (inv_nonneg.mpr (Nat.cast_nonneg k))).trans_eq
      (inv_mul_cancel₀ (Nat.cast_pos.mpr hk).ne')

/-- `empBinaryRisk` is invariant under permuting the sample. -/
theorem empBinaryRisk_comp_equiv {𝒳 : Type*} {k : ℕ} (S : Fin k → 𝒳 × ℤˣ)
    (e : Fin k ≃ Fin k) (h : 𝒳 → ℤˣ) :
    empBinaryRisk (S ∘ e) h = empBinaryRisk S h := by
  rw [empBinaryRisk_eq_mul_empErrCount, empBinaryRisk_eq_mul_empErrCount,
    empErrCount_comp_equiv]

/-- Optimal population binary risk $L^* = \inf_{h \in \mathcal{H}} L(h)$ over a hypothesis
class $\mathcal{H}$. -/
def optBinaryRisk {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ))
    (ℋ : Set (𝒳 → ℤˣ)) : ℝ :=
  sInf (binaryRisk P '' ℋ)

/-- Definitional expansion of `optBinaryRisk`. -/
lemma optBinaryRisk_def {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ))
    (ℋ : Set (𝒳 → ℤˣ)) : optBinaryRisk P ℋ = sInf (binaryRisk P '' ℋ) := by rfl

/-- `optBinaryRisk P ℋ ≤ binaryRisk P h` for every `h ∈ ℋ`. -/
theorem optBinaryRisk_le {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ))
    {ℋ : Set (𝒳 → ℤˣ)} {h : 𝒳 → ℤˣ} (hh : h ∈ ℋ) :
    optBinaryRisk P ℋ ≤ binaryRisk P h := by
  rw [optBinaryRisk_def]
  exact csInf_le ⟨0, by rintro _ ⟨g, _, rfl⟩; exact binaryRisk_nonneg P g⟩ ⟨h, hh, rfl⟩

/-- `optBinaryRisk` is nonnegative. -/
theorem optBinaryRisk_nonneg {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ))
    (ℋ : Set (𝒳 → ℤˣ)) : 0 ≤ optBinaryRisk P ℋ := by
  rw [optBinaryRisk_def]
  exact Real.sInf_nonneg (by rintro _ ⟨g, _, rfl⟩; exact binaryRisk_nonneg P g)

/-- Under a probability measure, `optBinaryRisk P ℋ ≤ 1` whenever `ℋ` is nonempty. -/
theorem optBinaryRisk_le_one {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure (𝒳 × ℤˣ))
    [IsProbabilityMeasure P] {ℋ : Set (𝒳 → ℤˣ)} (hℋ : ℋ.Nonempty) :
    optBinaryRisk P ℋ ≤ 1 := by
  obtain ⟨h, hh⟩ := hℋ
  exact (optBinaryRisk_le P hh).trans (binaryRisk_le_one P h)

/-- Optimal empirical binary risk $\widehat{L}_S^* = \min_{h \in \mathcal{H}} \widehat{L}_S(h)$
on a labeled sample $S : \mathrm{Fin}\,k \to \mathcal{X} \times \mathbb{Z}^\times$. -/
def empMinBinaryRisk {𝒳 : Type*} (ℋ : Set (𝒳 → ℤˣ)) {k : ℕ}
    (S : Fin k → 𝒳 × ℤˣ) : ℝ :=
  sInf (empBinaryRisk S '' ℋ)

/-- Definitional expansion of `empMinBinaryRisk`. -/
lemma empMinBinaryRisk_def {𝒳 : Type*} (ℋ : Set (𝒳 → ℤˣ)) {k : ℕ}
    (S : Fin k → 𝒳 × ℤˣ) : empMinBinaryRisk ℋ S = sInf (empBinaryRisk S '' ℋ) := by rfl

/-- `empMinBinaryRisk ℋ S ≤ empBinaryRisk S h` for every `h ∈ ℋ`. -/
theorem empMinBinaryRisk_le {𝒳 : Type*} {ℋ : Set (𝒳 → ℤˣ)} {k : ℕ}
    (S : Fin k → 𝒳 × ℤˣ) {h : 𝒳 → ℤˣ} (hh : h ∈ ℋ) :
    empMinBinaryRisk ℋ S ≤ empBinaryRisk S h := by
  rw [empMinBinaryRisk_def]
  exact csInf_le ⟨0, by rintro _ ⟨g, _, rfl⟩; exact empBinaryRisk_nonneg S g⟩ ⟨h, hh, rfl⟩

/-- `empMinBinaryRisk` is nonnegative. -/
theorem empMinBinaryRisk_nonneg {𝒳 : Type*} (ℋ : Set (𝒳 → ℤˣ)) {k : ℕ}
    (S : Fin k → 𝒳 × ℤˣ) : 0 ≤ empMinBinaryRisk ℋ S := by
  rw [empMinBinaryRisk_def]
  exact Real.sInf_nonneg (by rintro _ ⟨g, _, rfl⟩; exact empBinaryRisk_nonneg S g)

/-- `empMinBinaryRisk` is invariant under permuting the sample. -/
theorem empMinBinaryRisk_comp_equiv {𝒳 : Type*} (ℋ : Set (𝒳 → ℤˣ)) {k : ℕ}
    (S : Fin k → 𝒳 × ℤˣ) (e : Fin k ≃ Fin k) :
    empMinBinaryRisk ℋ (S ∘ e) = empMinBinaryRisk ℋ S := by
  simp only [empMinBinaryRisk_def]
  congr 1; ext r
  simp [empBinaryRisk_comp_equiv]

end RiskDefinitions

/-! ### 3. Threshold Hypothesis Class -/

section ThresholdClass

/-- Threshold classifier $x \mapsto 2\,\mathbf{1}\{p(x) \ge u\} - 1$ taking values in
$\mathbb{Z}^\times$. -/
def threshRule {𝒳 : Type*} (p : 𝒳 → ℝ) (u : ℝ) : 𝒳 → ℤˣ :=
  fun x ↦ if u ≤ p x then 1 else -1

/-- Definitional expansion of `threshRule`. -/
lemma threshRule_def {𝒳 : Type*} (p : 𝒳 → ℝ) (u : ℝ) :
    threshRule p u = fun x ↦ if u ≤ p x then 1 else -1 := by rfl

/-- Pointwise evaluation of `threshRule`. -/
@[simp, grind =]
theorem threshRule_apply {𝒳 : Type*} (p : 𝒳 → ℝ) (u : ℝ) (x : 𝒳) :
    threshRule p u x = if u ≤ p x then 1 else -1 := by rw [threshRule_def]

/-- Constant `-1` classifier $x \mapsto -1$ in $\mathbb{Z}^\times$. -/
def constNegRule {𝒳 : Type*} : 𝒳 → ℤˣ := fun _ ↦ -1

/-- Definitional expansion of `constNegRule`. -/
lemma constNegRule_def {𝒳 : Type*} : (constNegRule : 𝒳 → ℤˣ) = fun _ ↦ -1 := by rfl

/-- Pointwise evaluation of `constNegRule`. -/
@[simp, grind =]
theorem constNegRule_apply {𝒳 : Type*} (x : 𝒳) : (constNegRule : 𝒳 → ℤˣ) x = -1 := by
  rw [constNegRule_def]

/-- Threshold binary hypothesis class
$\mathcal{T}_p = \{x \mapsto 2\,\mathbf{1}\{p(x) \ge u\} - 1 : u \in [-1, 1]\} \cup \{x \mapsto
-1\}$. -/
def thresholdClass {𝒳 : Type*} (p : 𝒳 → ℝ) : Set (𝒳 → ℤˣ) :=
  insert constNegRule ((fun u ↦ threshRule p u) '' Set.Icc (-1 : ℝ) 1)

/-- Definitional expansion of `thresholdClass`. -/
lemma thresholdClass_def {𝒳 : Type*} (p : 𝒳 → ℝ) :
    thresholdClass p = insert constNegRule ((fun u ↦ threshRule p u) '' Set.Icc (-1 : ℝ) 1) := by
  rfl

/-- The constant `-1` rule belongs to `thresholdClass p`. -/
@[simp]
theorem constNegRule_mem_thresholdClass {𝒳 : Type*} (p : 𝒳 → ℝ) :
    constNegRule ∈ thresholdClass p := by
  rw [thresholdClass_def]
  exact Set.mem_insert constNegRule _

/-- Every threshold rule with threshold $u \in [-1, 1]$ belongs to `thresholdClass p`. -/
theorem threshRule_mem_thresholdClass {𝒳 : Type*} (p : 𝒳 → ℝ) {u : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) : threshRule p u ∈ thresholdClass p := by
  rw [thresholdClass_def]
  exact Set.mem_insert_of_mem _ ⟨u, hu, rfl⟩

/-- Measurability of `threshRule p u` for measurable $p$. -/
theorem measurable_threshRule {𝒳 : Type*} [MeasurableSpace 𝒳] {p : 𝒳 → ℝ}
    (hp : Measurable p) (u : ℝ) : Measurable (threshRule p u) := by
  rw [measurable_units_int_iff]
  convert measurableSet_le (measurable_const (a := u)) hp using 1
  ext x; by_cases h : u ≤ p x <;> simp [h]

/-- Measurability of `constNegRule`. -/
@[simp]
theorem measurable_constNegRule {𝒳 : Type*} [MeasurableSpace 𝒳] :
    Measurable (constNegRule : 𝒳 → ℤˣ) := by
  rw [constNegRule_def]
  exact measurable_const

/-- Every classifier in `thresholdClass p` is measurable when $p$ is measurable. -/
theorem measurable_of_mem_thresholdClass {𝒳 : Type*} [MeasurableSpace 𝒳] {p : 𝒳 → ℝ}
    (hp : Measurable p) {h : 𝒳 → ℤˣ} (hh : h ∈ thresholdClass p) : Measurable h := by
  rw [thresholdClass_def] at hh
  rcases Set.mem_insert_iff.mp hh with rfl | ⟨u, _, rfl⟩
  · exact measurable_constNegRule
  · exact measurable_threshRule hp u

/-- Countable rational candidate family indexing `constNegRule` (`none`) and rational threshold
rules `threshRule p q` (`some q`). -/
def ratThresholdRule {𝒳 : Type*} (p : 𝒳 → ℝ) : Option ℚ → 𝒳 → ℤˣ
  | none => constNegRule
  | some q => threshRule p (q : ℝ)

/-- Evaluation of `ratThresholdRule` at `none`. -/
@[simp, grind =]
theorem ratThresholdRule_none {𝒳 : Type*} (p : 𝒳 → ℝ) :
    ratThresholdRule p none = constNegRule := by rfl

/-- Evaluation of `ratThresholdRule` at `some q`. -/
@[simp, grind =]
theorem ratThresholdRule_some {𝒳 : Type*} (p : 𝒳 → ℝ) (q : ℚ) :
    ratThresholdRule p (some q) = threshRule p (q : ℝ) := by rfl

/-- Every rational candidate in `ratThresholdRule p` is measurable when $p$ is measurable. -/
theorem measurable_ratThresholdRule {𝒳 : Type*} [MeasurableSpace 𝒳] {p : 𝒳 → ℝ}
    (hp : Measurable p) (a : Option ℚ) : Measurable (ratThresholdRule p a) := by
  cases a with
  | none => rw [ratThresholdRule_none]; exact measurable_constNegRule
  | some q => rw [ratThresholdRule_some]; exact measurable_threshRule hp q

/-- Every classifier in `thresholdClass p` is a pointwise eventual limit of a sequence in
`ratThresholdRule p` via left-limit rational approximation $q_n \uparrow u$. -/
theorem exists_seq_ratThresholdRule_tendsto {𝒳 : Type*} (p : 𝒳 → ℝ) {h : 𝒳 → ℤˣ}
    (hh : h ∈ thresholdClass p) :
    ∃ a : ℕ → Option ℚ, ∀ x : 𝒳, ∀ᶠ n in atTop, ratThresholdRule p (a n) x = h x := by
  rw [thresholdClass_def] at hh
  rcases Set.mem_insert_iff.mp hh with rfl | ⟨u, _, rfl⟩
  · exact ⟨fun _ ↦ none, fun _ ↦ Eventually.of_forall fun _ ↦ by simp⟩
  · choose q hq_gt hq_lt using fun n : ℕ ↦
      exists_rat_btwn (sub_lt_self u (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have hq_tendsto : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (nhds u) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using (tendsto_const_nhds (x := u)).sub hdiv) tendsto_const_nhds
        (fun n ↦ (hq_gt n).le) (fun n ↦ (hq_lt n).le)
    refine ⟨fun n ↦ some (q n), fun x ↦ ?_⟩
    by_cases hux : u ≤ p x
    · exact Eventually.of_forall fun n ↦ by simp [hux, (hq_lt n).le.trans hux]
    · filter_upwards [hq_tendsto.eventually (Ioi_mem_nhds (lt_of_not_ge hux))] with n hn
      simp [hux, not_le.mpr hn]

end ThresholdClass

/-! ### 4. Binary VC Dimension, Traces, and Countable Trace Density -/

section BinaryVCAndTraces

/-- Set family $\{x \in \mathcal{X} \mid h(x) = 1\}$ associated to a binary hypothesis class
$\mathcal{H} \subseteq \{-1, +1\}^{\mathcal{X}}$. -/
def posSetClass {𝒳 : Type*} (ℋ : Set (𝒳 → ℤˣ)) : Set (Set 𝒳) :=
  (fun h : 𝒳 → ℤˣ ↦ {x : 𝒳 | h x = 1}) '' ℋ

/-- Definitional expansion of `posSetClass`. -/
lemma posSetClass_def {𝒳 : Type*} (ℋ : Set (𝒳 → ℤˣ)) :
    posSetClass ℋ = (fun h : 𝒳 → ℤˣ ↦ {x : 𝒳 | h x = 1}) '' ℋ := by rfl

/-- Membership characterization for `posSetClass`. -/
@[simp, grind =]
theorem mem_posSetClass_iff {𝒳 : Type*} {ℋ : Set (𝒳 → ℤˣ)} {C : Set 𝒳} :
    C ∈ posSetClass ℋ ↔ ∃ h ∈ ℋ, {x : 𝒳 | h x = 1} = C := by
  rw [posSetClass_def]
  exact Set.mem_image _ _ _

/-- Bounded Vapnik–Chervonenkis dimension $\mathrm{VC}(\mathcal{H}) \le d$ for a binary hypothesis
class $\mathcal{H} \subseteq \{-1, +1\}^{\mathcal{X}}$, defined via the canonical carrier
`ProbabilityTheory.HasVCDimLe (posSetClass ℋ) d`. -/
def HasBinaryVCDimLe {𝒳 : Type*} (ℋ : Set (𝒳 → ℤˣ)) (d : ℕ) : Prop :=
  ProbabilityTheory.HasVCDimLe (posSetClass ℋ) d

/-- Definitional expansion of `HasBinaryVCDimLe`. -/
lemma hasBinaryVCDimLe_def {𝒳 : Type*} (ℋ : Set (𝒳 → ℤˣ)) (d : ℕ) :
    HasBinaryVCDimLe ℋ d = ProbabilityTheory.HasVCDimLe (posSetClass ℋ) d := by rfl

/-- Equivalence between `ShattersSet (posSetClass ℋ) S` and realization of all `ℤˣ`-labelings
on `S`. -/
theorem shattersSet_posSetClass_iff {𝒳 : Type*} {ℋ : Set (𝒳 → ℤˣ)} {S : Set 𝒳} :
    ShattersSet (posSetClass ℋ) S ↔ ∀ f : S → ℤˣ, ∃ h ∈ ℋ, ∀ x : S, h x.1 = f x := by
  classical
  constructor
  · intro hshat f
    obtain ⟨C, hC, hEq⟩ := hshat (show {x : 𝒳 | ∃ hx : x ∈ S, f ⟨x, hx⟩ = 1} ⊆ S from
      fun _ ⟨hx, _⟩ ↦ hx)
    obtain ⟨h, hh, rfl⟩ := mem_posSetClass_iff.mp hC
    refine ⟨h, hh, fun ⟨x, hx⟩ ↦ ?_⟩
    have hx_iff : h x = 1 ↔ f ⟨x, hx⟩ = 1 := by
      have hmem : x ∈ S ∩ {y | h y = 1} ↔ x ∈ {y | ∃ hy : y ∈ S, f ⟨y, hy⟩ = 1} := by
        rw [hEq]
      simpa [hx] using hmem
    rcases Int.units_eq_one_or (h x) with h1 | h1 <;>
      rcases Int.units_eq_one_or (f ⟨x, hx⟩) with f1 | f1
    · rw [h1, f1]
    · exfalso; have := hx_iff.mp h1; rw [this] at f1; exact absurd f1 (by decide)
    · exfalso; have := hx_iff.mpr f1; rw [this] at h1; exact absurd h1 (by decide)
    · rw [h1, f1]
  · intro hreal T hT
    let f : S → ℤˣ := fun x ↦ if x.1 ∈ T then 1 else -1
    obtain ⟨h, hh, hagree⟩ := hreal f
    refine ⟨{x | h x = 1}, mem_posSetClass_iff.mpr ⟨h, hh, rfl⟩, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxS, hx1⟩
      have heq := hagree ⟨x, hxS⟩
      rw [hx1] at heq
      by_cases hxT : x ∈ T
      · exact hxT
      · exfalso; simp [f, hxT] at heq
    · intro hxT
      have hxS := hT hxT
      refine ⟨hxS, ?_⟩
      simpa [f, hxT] using hagree ⟨x, hxS⟩

/-- Characterization of `HasBinaryVCDimLe ℋ d` via non-shattering of finite sets of cardinality
`d + 1`. -/
theorem hasBinaryVCDimLe_iff {𝒳 : Type*} {ℋ : Set (𝒳 → ℤˣ)} {d : ℕ} :
    HasBinaryVCDimLe ℋ d ↔
      ∀ S : Finset 𝒳, S.card = d + 1 → ∃ f : ↥(S : Set 𝒳) → ℤˣ, ∀ h ∈ ℋ, ∃ x : ↥(S : Set 𝒳),
        h x.1 ≠ f x := by
  simp only [hasBinaryVCDimLe_def, hasVCDimLe_def, shattersSet_posSetClass_iff]
  push Not
  rfl

/-- Characterization of `HasBinaryVCDimLe ℋ d` via non-shattering of finite sets of cardinality
strictly greater than `d`. -/
theorem hasBinaryVCDimLe_iff_forall_card_gt {𝒳 : Type*} {ℋ : Set (𝒳 → ℤˣ)} {d : ℕ} :
    HasBinaryVCDimLe ℋ d ↔
      ∀ S : Finset 𝒳, d < S.card → ∃ f : ↥(S : Set 𝒳) → ℤˣ, ∀ h ∈ ℋ, ∃ x : ↥(S : Set 𝒳),
        h x.1 ≠ f x := by
  simp only [hasBinaryVCDimLe_def, hasVCDimLe_iff_forall_card_gt, shattersSet_posSetClass_iff]
  push Not
  rfl

/-- Subset monotonicity of `HasBinaryVCDimLe`. -/
theorem HasBinaryVCDimLe.mono_left {𝒳 : Type*} {ℋ 𝒢 : Set (𝒳 → ℤˣ)} (hsub : ℋ ⊆ 𝒢)
    {d : ℕ} (hvc : HasBinaryVCDimLe 𝒢 d) : HasBinaryVCDimLe ℋ d := by
  rw [hasBinaryVCDimLe_def] at hvc ⊢
  exact ProbabilityTheory.HasVCDimLe.mono_left (image_mono hsub) hvc

/-- Positive-coordinate finset family $\{ \{p \in P \mid v(p) = 1\} : v \in \mathcal{F} \}$ for
a finite cube subset $\mathcal{F} \subseteq (P \to \mathbb{Z}^\times)$. -/
def posFinsetFamily {P : Type*} [Fintype P] [DecidableEq P]
    (ℱ : Finset (P → ℤˣ)) : Finset (Finset P) :=
  ℱ.image fun v ↦ Finset.univ.filter fun p ↦ v p = 1

/-- Definitional expansion of `posFinsetFamily`. -/
lemma posFinsetFamily_def {P : Type*} [Fintype P] [DecidableEq P]
    (ℱ : Finset (P → ℤˣ)) :
    posFinsetFamily ℱ = ℱ.image fun v ↦ Finset.univ.filter fun p ↦ v p = 1 := by rfl

/-- Membership characterization for `posFinsetFamily`. -/
@[simp, grind =]
theorem mem_posFinsetFamily_iff {P : Type*} [Fintype P] [DecidableEq P]
    {ℱ : Finset (P → ℤˣ)} {A : Finset P} :
    A ∈ posFinsetFamily ℱ ↔ ∃ v ∈ ℱ, (Finset.univ.filter fun p ↦ v p = 1) = A := by
  rw [posFinsetFamily_def]
  exact Finset.mem_image

/-- If `HasBinaryVCDimLe (ℱ : Set (P → ℤˣ)) d`, then `(posFinsetFamily ℱ).vcDim ≤ d`. -/
theorem vcDim_posFinsetFamily_le_of_hasBinaryVCDimLe {P : Type*} [Fintype P] [DecidableEq P]
    {ℱ : Finset (P → ℤˣ)} {d : ℕ} (hvc : HasBinaryVCDimLe (ℱ : Set (P → ℤˣ)) d) :
    (posFinsetFamily ℱ).vcDim ≤ d := by
  classical
  rw [Finset.vcDim]
  refine Finset.sup_le fun S hS ↦ ?_
  rw [Finset.mem_shatterer] at hS
  by_contra hlt
  push Not at hlt
  have hshat : ShattersSet (posSetClass (ℱ : Set (P → ℤˣ))) (S : Set P) := by
    intro T hT
    let Tfin : Finset P := S.filter fun p ↦ p ∈ T
    have hTfin_sub : Tfin ⊆ S := Finset.filter_subset _ _
    have hmem : Tfin ∈ (posFinsetFamily ℱ).image (fun A ↦ S ∩ A) := by
      rw [Finset.shatters_iff.mp hS]
      exact Finset.mem_powerset.mpr hTfin_sub
    obtain ⟨A, hA, hSA⟩ := Finset.mem_image.mp hmem
    obtain ⟨v, hvℱ, rfl⟩ := mem_posFinsetFamily_iff.mp hA
    refine ⟨{p : P | v p = 1}, mem_posSetClass_iff.mpr ⟨v, hvℱ, rfl⟩, ?_⟩
    ext p
    have hmem_iff : p ∈ S ∩ (Finset.univ.filter fun q ↦ v q = 1) ↔ p ∈ Tfin := by
      rw [hSA]
    simp only [Finset.mem_inter, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_inter_iff, Set.mem_ofPred_eq, Tfin] at hmem_iff ⊢
    exact ⟨fun hp ↦ (hmem_iff.mp hp).2, fun hpT ↦ (hmem_iff.mpr ⟨hT hpT, hpT⟩)⟩
  rw [hasBinaryVCDimLe_def] at hvc
  exact (ProbabilityTheory.hasVCDimLe_iff_forall_card_gt.mp hvc S hlt) hshat

/-- Finite tuple trace $\mathcal{H}|_x = \{(h(x_0), \dots, h(x_{m-1})) : h \in \mathcal{H}\}
\subseteq (\mathrm{Fin}\,m \to \mathbb{Z}^\times)$. -/
def traceClass {𝒳 : Type*} (ℋ : Set (𝒳 → ℤˣ)) {m : ℕ} (x : Fin m → 𝒳) :
    Finset (Fin m → ℤˣ) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun v : Fin m → ℤˣ ↦ ∃ h ∈ ℋ, ∀ i : Fin m, h (x i) = v i

/-- Definitional expansion of `traceClass`. -/
lemma traceClass_def {𝒳 : Type*} (ℋ : Set (𝒳 → ℤˣ)) {m : ℕ} (x : Fin m → 𝒳) :
    let _ := Classical.propDecidable
    traceClass ℋ x =
      Finset.univ.filter fun v : Fin m → ℤˣ ↦ ∃ h ∈ ℋ, ∀ i : Fin m, h (x i) = v i := by rfl

/-- Membership characterization for `traceClass`. -/
@[simp, grind =]
theorem mem_traceClass_iff {𝒳 : Type*} {ℋ : Set (𝒳 → ℤˣ)} {m : ℕ} {x : Fin m → 𝒳}
    {v : Fin m → ℤˣ} :
    v ∈ traceClass ℋ x ↔ ∃ h ∈ ℋ, ∀ i : Fin m, h (x i) = v i := by
  let _ := Classical.propDecidable
  rw [traceClass_def]
  simp

/-- `traceClass ℋ x` is nonempty if and only if `ℋ` is nonempty. -/
@[simp]
theorem traceClass_nonempty_iff {𝒳 : Type*} {ℋ : Set (𝒳 → ℤˣ)} {m : ℕ} (x : Fin m → 𝒳) :
    (traceClass ℋ x).Nonempty ↔ ℋ.Nonempty := by
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨h, hh⟩ ↦ ⟨fun i ↦ h (x i), ?_⟩⟩
  · obtain ⟨h, hh, _⟩ := mem_traceClass_iff.mp hv
    exact ⟨h, hh⟩
  · exact mem_traceClass_iff.mpr ⟨h, hh, fun _ ↦ rfl⟩

/-- Pulling back a bounded-VC-dimension binary class along `x : Fin m → 𝒳` preserves
`HasBinaryVCDimLe`. -/
theorem hasBinaryVCDimLe_traceClass {𝒳 : Type*} {ℋ : Set (𝒳 → ℤˣ)} {d : ℕ}
    (hvc : HasBinaryVCDimLe ℋ d) {m : ℕ} (x : Fin m → 𝒳) :
    HasBinaryVCDimLe (traceClass ℋ x : Set (Fin m → ℤˣ)) d := by
  classical
  rw [hasBinaryVCDimLe_iff]
  intro S hS_card
  by_cases hx_inj : Set.InjOn x (S : Set (Fin m))
  · let T : Finset 𝒳 := S.image x
    have hT_card : T.card = d + 1 := (Finset.card_image_of_injOn hx_inj).trans hS_card
    obtain ⟨fT, hfT⟩ := hasBinaryVCDimLe_iff.mp hvc T hT_card
    refine ⟨fun i ↦ fT ⟨x i.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem x i.2)⟩, fun v hv ↦ ?_⟩
    obtain ⟨h, hh, hvh⟩ := mem_traceClass_iff.mp (Finset.mem_coe.mp hv)
    obtain ⟨y, hy⟩ := hfT h hh
    obtain ⟨i, hiS, hxi⟩ := Finset.mem_image.mp (Finset.mem_coe.mp y.2)
    refine ⟨⟨i, hiS⟩, fun heq ↦ hy ?_⟩
    dsimp only at heq
    rw [← hxi, hvh i, heq]
    congr 1; exact Subtype.ext hxi
  · have hex : ∃ i ∈ S, ∃ j ∈ S, x i = x j ∧ i ≠ j := by
      simpa [Set.InjOn] using hx_inj
    rcases hex with ⟨i, hi, j, hj, hxi, hne⟩
    refine ⟨fun a ↦ if a.1 = i then 1 else -1, fun v hv ↦ ?_⟩
    obtain ⟨h, _, hvh⟩ := mem_traceClass_iff.mp (Finset.mem_coe.mp hv)
    have hv_eq : v i = v j := by rw [← hvh i, ← hvh j, hxi]
    by_cases hvi : v i = 1
    · refine ⟨⟨j, hj⟩, ?_⟩
      simp only [Ne.symm hne, ↓reduceIte]
      rw [← hv_eq, hvi]
      decide
    · refine ⟨⟨i, hi⟩, ?_⟩
      simp only [↓reduceIte]
      exact hvi

/-- The positive-coordinate finset family of `traceClass ℋ x` has `vcDim ≤ d`. -/
theorem vcDim_posFinsetFamily_traceClass_le {𝒳 : Type*} {ℋ : Set (𝒳 → ℤˣ)} {d : ℕ}
    (hvc : HasBinaryVCDimLe ℋ d) {m : ℕ} (x : Fin m → 𝒳) :
    (posFinsetFamily (traceClass ℋ x)).vcDim ≤ d :=
  vcDim_posFinsetFamily_le_of_hasBinaryVCDimLe (hasBinaryVCDimLe_traceClass hvc x)

/-- Re-indexing `x` by an equivalence `e : Fin m ≃ Fin m` transports `traceClass ℋ (x ∘ e)` via
coordinate permutation `v ↦ v ∘ e`. -/
theorem mem_traceClass_comp_equiv_iff {𝒳 : Type*} (ℋ : Set (𝒳 → ℤˣ)) {m : ℕ}
    (x : Fin m → 𝒳) (e : Fin m ≃ Fin m) (v : Fin m → ℤˣ) :
    v ∈ traceClass ℋ (x ∘ e) ↔ (v ∘ e.symm) ∈ traceClass ℋ x := by
  simp only [mem_traceClass_iff, Function.comp_apply]
  constructor
  · rintro ⟨h, hh, hv⟩
    exact ⟨h, hh, fun i ↦ by simpa using hv (e.symm i)⟩
  · rintro ⟨h, hh, hv⟩
    exact ⟨h, hh, fun i ↦ by simpa using hv (e i)⟩

/-- Empirical minimum risk `empMinBinaryRisk ℋ S` agrees with minimizing over `traceClass ℋ` on
the input tuple of `S`. -/
theorem empMinBinaryRisk_eq_traceClass_inf {𝒳 : Type*} {ℋ : Set (𝒳 → ℤˣ)} (hℋ : ℋ.Nonempty)
    {k : ℕ} (S : Fin k → 𝒳 × ℤˣ) :
    empMinBinaryRisk ℋ S =
      (k : ℝ)⁻¹ * (((traceClass ℋ (fun i ↦ (S i).1)).inf'
        ((traceClass_nonempty_iff _).mpr hℋ)
        (fun v ↦ (Finset.univ.filter fun i : Fin k ↦ v i ≠ (S i).2).card) : ℕ) : ℝ) := by
  classical
  let x : Fin k → 𝒳 := fun i ↦ (S i).1
  let F : Finset (Fin k → ℤˣ) := traceClass ℋ x
  have hF : F.Nonempty := (traceClass_nonempty_iff x).mpr hℋ
  let c : (Fin k → ℤˣ) → ℕ := fun v ↦ (Finset.univ.filter fun i : Fin k ↦ v i ≠ (S i).2).card
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := Finset.exists_min_image F c hF
  have hinf_eq : F.inf' hF c = c v₀ := le_antisymm (Finset.inf'_le c hv₀_mem)
    (Finset.le_inf' hF c fun v hv ↦ hv₀_min v hv)
  change empMinBinaryRisk ℋ S = (k : ℝ)⁻¹ * ((F.inf' hF c : ℕ) : ℝ)
  rw [hinf_eq]
  obtain ⟨h₀, hh₀, hvh₀⟩ := mem_traceClass_iff.mp hv₀_mem
  have hr₀ : empBinaryRisk S h₀ = (k : ℝ)⁻¹ * (c v₀ : ℝ) := by
    rw [empBinaryRisk_def]
    congr 3; ext i
    dsimp only [x] at hvh₀
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hvh₀ i]
  refine le_antisymm ?_ ?_
  · exact hr₀ ▸ empMinBinaryRisk_le S hh₀
  · rw [empMinBinaryRisk_def]
    refine le_csInf (hℋ.image _) ?_
    rintro _ ⟨h, hh, rfl⟩
    let v : Fin k → ℤˣ := fun i ↦ h (x i)
    have hv : v ∈ F := mem_traceClass_iff.mpr ⟨h, hh, fun _ ↦ rfl⟩
    have hle : c v₀ ≤ c v := hv₀_min v hv
    have hr : empBinaryRisk S h = (k : ℝ)⁻¹ * (c v : ℝ) := by
      rw [empBinaryRisk_def]
    rw [hr]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (inv_nonneg.mpr (Nat.cast_nonneg k))

/-- Countable trace-equivalence property for a binary hypothesis class: there is a countable
subclass $\mathcal{H}_0 \subseteq \mathcal{H}$ realizing the same finite traces on every finite
tuple of points. -/
def HasCountableTrace {𝒳 : Type*} (ℋ : Set (𝒳 → ℤˣ)) : Prop :=
  ∃ ℋ₀ ⊆ ℋ, ℋ₀.Countable ∧
    ∀ (m : ℕ) (x : Fin m → 𝒳) (h : 𝒳 → ℤˣ), h ∈ ℋ →
      ∃ h₀ ∈ ℋ₀, ∀ i : Fin m, h₀ (x i) = h (x i)

/-- Definitional expansion of `HasCountableTrace`. -/
lemma hasCountableTrace_def {𝒳 : Type*} (ℋ : Set (𝒳 → ℤˣ)) :
    HasCountableTrace ℋ = (∃ ℋ₀ ⊆ ℋ, ℋ₀.Countable ∧
      ∀ (m : ℕ) (x : Fin m → 𝒳) (h : 𝒳 → ℤˣ), h ∈ ℋ →
        ∃ h₀ ∈ ℋ₀, ∀ i : Fin m, h₀ (x i) = h (x i)) := by rfl

/-- Every countable binary hypothesis class satisfies `HasCountableTrace`. -/
theorem HasCountableTrace.of_countable {𝒳 : Type*} {ℋ : Set (𝒳 → ℤˣ)} (hcount : ℋ.Countable) :
    HasCountableTrace ℋ :=
  hasCountableTrace_def ℋ ▸ ⟨ℋ, Subset.rfl, hcount, fun _ _ h hh ↦ ⟨h, hh, fun _ ↦ rfl⟩⟩

/-- Under `HasCountableTrace ℋ` and hypothesis measurability, the trace realization set
`{x : Fin m → 𝒳 | v ∈ traceClass ℋ x}` is measurable for every `v : Fin m → ℤˣ`. -/
theorem HasCountableTrace.measurableSet_mem_traceClass {𝒳 : Type*} [MeasurableSpace 𝒳]
    {ℋ : Set (𝒳 → ℤˣ)} (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (htr : HasCountableTrace ℋ)
    {m : ℕ} (v : Fin m → ℤˣ) :
    MeasurableSet {x : Fin m → 𝒳 | v ∈ traceClass ℋ x} := by
  rw [hasCountableTrace_def] at htr
  obtain ⟨ℋ₀, hsub, hcount, happrox⟩ := htr
  have hset : {x : Fin m → 𝒳 | v ∈ traceClass ℋ x} =
      ⋃ h₀ : ℋ₀, ⋂ i : Fin m, {x : Fin m → 𝒳 | h₀.1 (x i) = v i} := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_traceClass_iff, Set.mem_iUnion, Set.mem_iInter,
      Subtype.exists]
    constructor
    · rintro ⟨h, hh, hhv⟩
      obtain ⟨h₀, hh₀, heq⟩ := happrox m x h hh
      exact ⟨h₀, hh₀, fun i ↦ (heq i).trans (hhv i)⟩
    · rintro ⟨h₀, hh₀, h0v⟩
      exact ⟨h₀, hsub hh₀, h0v⟩
  rw [hset]
  have : Countable ℋ₀ := hcount.to_subtype
  refine MeasurableSet.iUnion fun h₀ ↦ MeasurableSet.iInter fun i ↦ ?_
  have hm : Measurable (fun x : Fin m → 𝒳 ↦ h₀.1 (x i)) :=
    (hℋ_meas h₀.1 (hsub h₀.2)).comp (measurable_pi_apply i)
  have hsing : MeasurableSet ({v i} : Set ℤˣ) :=
    ⟨{(v i : ℤ)}, .of_discrete, by ext y; simp [Units.ext_iff]⟩
  exact hm hsing

/-- Under `HasCountableTrace ℋ` and hypothesis measurability, `{x | traceClass ℋ x = F}` is
measurable for every `F : Finset (Fin m → ℤˣ)`. -/
theorem HasCountableTrace.measurableSet_traceClass_eq {𝒳 : Type*} [MeasurableSpace 𝒳]
    {ℋ : Set (𝒳 → ℤˣ)} (hℋ_meas : ∀ h ∈ ℋ, Measurable h) (htr : HasCountableTrace ℋ)
    {m : ℕ} (F : Finset (Fin m → ℤˣ)) :
    MeasurableSet {x : Fin m → 𝒳 | traceClass ℋ x = F} := by
  have hset : {x : Fin m → 𝒳 | traceClass ℋ x = F} =
      (⋂ v ∈ F, {x : Fin m → 𝒳 | v ∈ traceClass ℋ x}) ∩
        (⋂ v ∈ (Finset.univ \ F), {x : Fin m → 𝒳 | v ∈ traceClass ℋ x}ᶜ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.ext_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨fun v hv ↦ (h v).mpr hv, fun v hnv hmem ↦ hnv ((h v).mp hmem)⟩,
      fun ⟨h1, h2⟩ v ↦ ⟨fun hv ↦ by by_contra hnv; exact h2 v hnv hv, h1 v⟩⟩
  rw [hset]
  exact (MeasurableSet.biInter F.countable_toSet fun v _ ↦
    htr.measurableSet_mem_traceClass hℋ_meas v).inter
    (MeasurableSet.biInter (Finset.univ \ F).countable_toSet fun v _ ↦
      (htr.measurableSet_mem_traceClass hℋ_meas v).compl)

end BinaryVCAndTraces

end

end Papers.arxiv_2608_06363
