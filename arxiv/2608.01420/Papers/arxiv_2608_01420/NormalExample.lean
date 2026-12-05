module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ratan Bahadur Thapa, "Local Second-Order
   Bounds for Aggregation-Order Variation in Density Fusion", arXiv:2608.01420,
   https://arxiv.org/abs/2608.01420. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2608_01420.PosteriorContrasts

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dominated Continuous Normal Example

Formalizes Example `\label{ex:normal}` (Section 6, lines 535–540) of Ratan Bahadur Thapa,
"Local Second-Order Bounds for Aggregation-Order Variation in Density Fusion" (`arXiv:2608.01420`).

## Main declarations

- `stdNormalDensity`, `probDensity_stdNormalDensity`, `scorePerturb_stdNormal_pInfBounded`:
  standard normal density on `ℝ` under Lebesgue `volume` and bounded score perturbations.
- `ex_normal`: equal-weight arithmetic-mean first-order aggregate and `ε^2` second-order
  functional contrast pairing.
- `ex_normal_nonvacuous`: concrete piecewise score perturbations on `{treeLeft3, treeRight3}`
  for `InformationTheory.klFun` realizing all hypotheses of `ex_normal` with nonzero leading
  contrast `∫ φ (B_T - B_{T'}) dx ≠ 0`.
- `ex_normal_tvDist_rotation`: non-vacuity instantiation of `prop_rotation_dist_of_seminorm` on
  `(ℝ, volume, stdNormalDensity)` with `tvDist volume` and strictly positive leading `ε^2` term.

## Source correspondence

- `\label{ex:normal}` (lines 535–540): `stdNormalDensity`, `probDensity_stdNormalDensity`,
  `scorePerturb_stdNormal_pInfBounded`, `ex_normal`, `ex_normal_nonvacuous`,
  `ex_normal_tvDist_rotation`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_01420

open Filter MeasureTheory Set
open scoped Topology Asymptotics BinaryTree

public section

/-! ### Dominated Continuous Normal Example (`\label{ex:normal}`, Section 6, lines 538–540) -/

/-- Standard normal probability density `p(x) = (2π)^{-1/2} exp(-x^2 / 2)` on `ℝ`. -/
noncomputable def stdNormalDensity : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 1

/-- Definitional equation for `stdNormalDensity`. -/
theorem stdNormalDensity_def :
    stdNormalDensity = ProbabilityTheory.gaussianPDFReal 0 1 := by
  unfold stdNormalDensity; rfl

/-- `stdNormalDensity` is a strictly positive probability density with respect to `volume`. -/
theorem probDensity_stdNormalDensity : ProbDensity volume stdNormalDensity := by
  rw [probDensity_iff, stdNormalDensity_def]
  refine ⟨ProbabilityTheory.measurable_gaussianPDFReal 0 1,
    fun x ↦ ProbabilityTheory.gaussianPDFReal_pos 0 1 x one_ne_zero,
    ProbabilityTheory.integrable_gaussianPDFReal 0 1,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero⟩

/-- Any bounded measurable score perturbation `u : ℝ → ℝ` induces a `‖·‖_{p,∞}`-bounded
density perturbation `h(x) = u(x) p(x)` with respect to `stdNormalDensity`. -/
theorem scorePerturb_stdNormal_pInfBounded {u : ℝ → ℝ}
    (hu_meas : Measurable u) (hu_bdd : ∃ M, ∀ x, |u x| ≤ M) :
    PInfBounded volume stdNormalDensity (fun x ↦ u x * stdNormalDensity x) := by
  have hp := (probDensity_iff volume stdNormalDensity).mp probDensity_stdNormalDensity
  obtain ⟨M, hM⟩ := hu_bdd
  refine PInfBounded.of_ae_le probDensity_stdNormalDensity
    (hu_meas.mul hp.1) (C := M)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [abs_mul, abs_of_pos (hp.2.1 x)]
  exact mul_le_mul_of_nonneg_right (hM x) (le_of_lt (hp.2.1 x))

/-- Example (`\label{ex:normal}`, Section 6, lines 538–540): for the standard normal density on
`ℝ` with equal weights `G_i = 1` and admissible local chart perturbations, the first-order root
aggregate is the arithmetic mean `(∑ i, h_i) / n`, and any bounded measurable functional
`∫ φ q dx` has second-order tree-variation term `ε^2 ∫ φ (B_T - B_{T'}) dx`. -/
theorem ex_normal {f : ℝ → ℝ} (hf : SmoothDivergenceGen f) {n : ℕ}
    {h B : Fin n → ℝ → ℝ} {fam : Fin n → ℝ → ℝ → ℝ} {U : Set (TreeN n)}
    (hfam : ∀ i, LocalChartPerturbation volume stdNormalDensity (h i) (B i) (fam i))
    (hU : IsAdmissibleTreeSet volume stdNormalDensity (fun _ ↦ 1) h U)
    {T T' : TreeN n} (hT : T ∈ U) (hT' : T' ∈ U)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_bdd : ∃ M, ∀ x, |φ x| ≤ M) :
    let BT : TreeN n → ℝ → ℝ := fun S ↦
      subtreeSecondCoeff volume f stdNormalDensity S.1 (fun _ ↦ 1)
        (fun i ↦ h (Fin.cast S.2 i)) (fun i ↦ B (Fin.cast S.2 i))
    (∀ x, subtreeFirstCoeff T.1 (fun _ ↦ 1) (fun i ↦ h (Fin.cast T.2 i)) x =
      (∑ i, h i x) / (n : ℝ)) ∧
    ((fun ε ↦
      (∫ x, φ x * (protocolOutput volume f T (fun _ ↦ 1) fam ε x -
        protocolOutput volume f T' (fun _ ↦ 1) fam ε x)) -
      ε ^ 2 * (∫ x, φ x * (BT T x - BT T' x))) =o[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 2)) := by
  intro BT
  have hp := probDensity_stdNormalDensity
  obtain ⟨hchart, _⟩ := thm_tree hp hf (fun _ ↦ zero_lt_one) hfam hU
  have hcT := (localChartPerturbation_iff volume stdNormalDensity _ _ _).mp (hchart T hT)
  have hcT' := (localChartPerturbation_iff volume stdNormalDensity _ _ _).mp (hchart T' hT')
  have hmean : ∀ x, subtreeFirstCoeff T.1 (fun _ ↦ 1) (fun i ↦ h (Fin.cast T.2 i)) x =
      (∑ i, h i x) / (n : ℝ) := by
    intro x
    rw [subtreeFirstCoeff_eq_weighted_avg T.1 (fun _ ↦ zero_lt_one) _ x]
    have hsum1 : ∑ i : Fin T.1.numLeaves, (1 : ℝ) * h (Fin.cast T.2 i) x = ∑ i : Fin n, h i x := by
      simpa using Fin.sum_congr' (fun i ↦ h i x) T.2
    have hsum2 : ∑ _ : Fin T.1.numLeaves, (1 : ℝ) = (n : ℝ) := by
      simp [T.2]
    rw [hsum1, hsum2]
  refine ⟨hmean, ?_⟩
  obtain ⟨M, hM⟩ := hφ_bdd
  set M₀ := max M 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hM₀ : ∀ x, |φ x| ≤ M₀ := fun x ↦ (hM x).trans (le_max_left M 1)
  have hsub : PInfLittleO2 volume stdNormalDensity (fun ε x ↦
      (protocolOutput volume f T (fun _ ↦ 1) fam ε x -
        (stdNormalDensity x + ε * ((∑ i, (1 : ℝ) * h i x) / (∑ _ : Fin n, (1 : ℝ))) +
          ε ^ 2 * BT T x)) -
      (protocolOutput volume f T' (fun _ ↦ 1) fam ε x -
        (stdNormalDensity x + ε * ((∑ i, (1 : ℝ) * h i x) / (∑ _ : Fin n, (1 : ℝ))) +
          ε ^ 2 * BT T' x))) := by
    simpa [sub_eq_add_neg] using
      hcT.2.2.2.2.2.add hp (hcT'.2.2.2.2.2.smul_const hp (-1))
  obtain ⟨hr_int, hr_o⟩ := pInfLittleO2_to_tvNorm_isLittleO hp hsub
  have hBT_int : Integrable (fun x ↦ BT T x - BT T' x) volume :=
    (hcT.2.1.sub hp hcT'.2.1).integrable hp
  have hφBT_int : Integrable (fun x ↦ φ x * (BT T x - BT T' x)) volume := by
    refine (hBT_int.norm.const_mul M₀).mono'
      (hφ_meas.aestronglyMeasurable.mul hBT_int.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM₀ x) (abs_nonneg _)
  rw [Asymptotics.isLittleO_iff] at hr_o ⊢
  intro c hc
  have hcM : 0 < c / M₀ := div_pos hc hM₀_pos
  filter_upwards [hr_int, hr_o hcM] with ε hε_int hε_o
  rw [Real.norm_of_nonneg (tvNorm_nonneg volume _)] at hε_o
  set r : ℝ → ℝ := fun x ↦
    (protocolOutput volume f T (fun _ ↦ 1) fam ε x -
      (stdNormalDensity x + ε * ((∑ i, (1 : ℝ) * h i x) / (∑ _ : Fin n, (1 : ℝ))) +
        ε ^ 2 * BT T x)) -
    (protocolOutput volume f T' (fun _ ↦ 1) fam ε x -
      (stdNormalDensity x + ε * ((∑ i, (1 : ℝ) * h i x) / (∑ _ : Fin n, (1 : ℝ))) +
        ε ^ 2 * BT T' x))
  have hφr_int : Integrable (fun x ↦ φ x * r x) volume := by
    refine (hε_int.norm.const_mul M₀).mono'
      (hφ_meas.aestronglyMeasurable.mul hε_int.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM₀ x) (abs_nonneg _)
  have hint_eq :
      (∫ x, φ x * (protocolOutput volume f T (fun _ ↦ 1) fam ε x -
        protocolOutput volume f T' (fun _ ↦ 1) fam ε x)) -
      ε ^ 2 * (∫ x, φ x * (BT T x - BT T' x)) =
      ∫ x, φ x * r x := by
    have hfn : (fun x ↦ φ x * (protocolOutput volume f T (fun _ ↦ 1) fam ε x -
        protocolOutput volume f T' (fun _ ↦ 1) fam ε x)) =
        fun x ↦ ε ^ 2 * (φ x * (BT T x - BT T' x)) + φ x * r x := by
      ext x
      dsimp only [r]
      ring
    rw [hfn, integral_add (hφBT_int.const_mul _) hφr_int, integral_const_mul]
    ring
  rw [hint_eq, Real.norm_eq_abs]
  calc |∫ x, φ x * r x|
      ≤ ∫ x, |φ x * r x| := abs_integral_le_integral_abs
    _ ≤ ∫ x, M₀ * |r x| := by
        refine integral_mono hφr_int.abs (hε_int.abs.const_mul M₀) fun x ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hM₀ x) (abs_nonneg _)
    _ = M₀ * tvNorm volume r := by
        rw [tvNorm_def, integral_const_mul]
    _ ≤ M₀ * (c / M₀ * ‖ε ^ 2‖) := mul_le_mul_of_nonneg_left hε_o (le_of_lt hM₀_pos)
    _ = c * ‖ε ^ 2‖ := by rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hM₀_pos)]

private lemma stdNormalDensity_neg (x : ℝ) :
    stdNormalDensity (-x) = stdNormalDensity x := by
  simp [stdNormalDensity_def, ProbabilityTheory.gaussianPDFReal_def]

private lemma normal_slice_integrable {s : Set ℝ} (hs : MeasurableSet s) :
    Integrable (s.indicator stdNormalDensity) volume :=
  ((probDensity_iff volume stdNormalDensity).mp probDensity_stdNormalDensity).2.2.1.indicator hs

private lemma normal_piecewise_integrable (c₀ c₁ c₂ : ℝ) :
    Integrable (fun x : ℝ ↦
      (if x < -1 then c₀ else if x ≤ 1 then c₁ else c₂) * stdNormalDensity x) volume := by
  have hp := (probDensity_iff volume stdNormalDensity).mp probDensity_stdNormalDensity
  have hmeas : Measurable (fun x : ℝ ↦
      (if x < -1 then c₀ else if x ≤ 1 then c₁ else c₂) * stdNormalDensity x) := by
    refine Measurable.mul ?_ hp.1
    exact Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Iic measurable_const measurable_const)
  set M := max |c₀| (max |c₁| |c₂|)
  refine (hp.2.2.1.const_mul M).mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro x
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hp.2.1 x)]
  refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (hp.2.1 x))
  split_ifs
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

private lemma normal_piecewise_integral (c₀ c₁ c₂ : ℝ) :
    ∫ x : ℝ, (if x < -1 then c₀ else if x ≤ 1 then c₁ else c₂) * stdNormalDensity x =
      (c₀ + c₂) * (∫ x : ℝ, (Ioi (1 : ℝ)).indicator stdNormalDensity x) +
        c₁ * (∫ x : ℝ, (Icc (-1 : ℝ) 1).indicator stdNormalDensity x) := by
  have hIio : (∫ x : ℝ, (Iio (-1 : ℝ)).indicator stdNormalDensity x) =
      ∫ x : ℝ, (Ioi (1 : ℝ)).indicator stdNormalDensity x := by
    have hneg : (fun x : ℝ ↦ (Iio (-1 : ℝ)).indicator stdNormalDensity (-x)) =
        (Ioi (1 : ℝ)).indicator stdNormalDensity := by
      ext x
      by_cases hx : 1 < x
      · have hx' : -x < -1 := by linarith
        simp [Set.indicator_of_mem, mem_Ioi.mpr hx, mem_Iio.mpr hx', stdNormalDensity_neg]
      · have hx' : ¬(-x < -1) := by linarith
        simp [Set.indicator_of_notMem, mem_Ioi, mem_Iio, hx, hx']
    calc ∫ x : ℝ, (Iio (-1 : ℝ)).indicator stdNormalDensity x
        = ∫ x : ℝ, (Iio (-1 : ℝ)).indicator stdNormalDensity (-x) :=
          (MeasureTheory.integral_neg_eq_self _ volume).symm
      _ = ∫ x : ℝ, (Ioi (1 : ℝ)).indicator stdNormalDensity x := congrArg (∫ x, · x) hneg
  have hfn : (fun x : ℝ ↦
        (if x < -1 then c₀ else if x ≤ 1 then c₁ else c₂) * stdNormalDensity x) =
      fun x : ℝ ↦ c₀ * (Iio (-1 : ℝ)).indicator stdNormalDensity x +
        (c₁ * (Icc (-1 : ℝ) 1).indicator stdNormalDensity x +
          c₂ * (Ioi (1 : ℝ)).indicator stdNormalDensity x) := by
    ext x
    simp only [Set.indicator_apply, mem_Iio, mem_Icc, mem_Ioi]
    by_cases h1 : x < -1
    · have hn2 : ¬ (-1 ≤ x ∧ x ≤ 1) := fun h ↦ by linarith [h.1]
      have hn3 : ¬ (1 < x) := fun h ↦ by linarith
      simp only [h1, ↓reduceIte, hn2, hn3, mul_zero, add_zero]
    · by_cases h2 : x ≤ 1
      · have hc2 : -1 ≤ x ∧ x ≤ 1 := ⟨not_lt.mp h1, h2⟩
        have hn3 : ¬ (1 < x) := fun h ↦ by linarith
        simp only [h1, h2, hc2, hn3, ↓reduceIte, and_self, mul_zero, zero_add, add_zero]
      · have hc3 : 1 < x := lt_of_not_ge h2
        simp only [h1, h2, hc3, ↓reduceIte, and_false, mul_zero, zero_add]
  have i0 := (normal_slice_integrable (measurableSet_Iio (a := (-1 : ℝ)))).const_mul c₀
  have i1 :=
    (normal_slice_integrable (measurableSet_Icc (a := (-1 : ℝ)) (b := (1 : ℝ)))).const_mul c₁
  have i2 := (normal_slice_integrable (measurableSet_Ioi (a := (1 : ℝ)))).const_mul c₂
  have hadd1 := integral_add i0 (i1.add i2)
  have hadd2 := integral_add i1 i2
  simp only [Pi.add_apply] at hadd1 hadd2
  rw [hfn, hadd1, hadd2,
    integral_const_mul, integral_const_mul, integral_const_mul, hIio]
  ring

private lemma normal_Ioi1_pos :
    0 < ∫ x : ℝ, (Ioi (1 : ℝ)).indicator stdNormalDensity x := by
  have hp := (probDensity_iff volume stdNormalDensity).mp probDensity_stdNormalDensity
  refine (MeasureTheory.integral_pos_iff_support_of_nonneg_ae ?_
    (normal_slice_integrable measurableSet_Ioi)).mpr ?_
  · exact Filter.Eventually.of_forall fun x ↦ Set.indicator_nonneg (fun y _ ↦ le_of_lt (hp.2.1 y)) x
  · have hsupp : Function.support ((Ioi (1 : ℝ)).indicator stdNormalDensity) = Ioi (1 : ℝ) := by
      ext x; simp [Function.mem_support, ne_of_gt (hp.2.1 x)]
    rw [hsupp, Real.volume_Ioi]
    simp

private lemma normal_Icc1_pos :
    0 < ∫ x : ℝ, (Icc (-1 : ℝ) 1).indicator stdNormalDensity x := by
  have hp := (probDensity_iff volume stdNormalDensity).mp probDensity_stdNormalDensity
  refine (MeasureTheory.integral_pos_iff_support_of_nonneg_ae ?_
    (normal_slice_integrable measurableSet_Icc)).mpr ?_
  · exact Filter.Eventually.of_forall fun x ↦ Set.indicator_nonneg (fun y _ ↦ le_of_lt (hp.2.1 y)) x
  · have hsupp :
        Function.support ((Icc (-1 : ℝ) 1).indicator stdNormalDensity) = Icc (-1 : ℝ) 1 := by
      ext x; simp [Function.mem_support, ne_of_gt (hp.2.1 x)]
    rw [hsupp, Real.volume_Icc]
    norm_num

/-- Non-vacuity witness for `ex_normal`: for `f = InformationTheory.klFun`
and `stdNormalDensity`, there exist three bounded zero-mean score perturbations, an admissible
tree set `{treeLeft3, treeRight3}`, and a bounded measurable functional `φ` satisfying all
hypotheses of `ex_normal` with a strictly nonzero second-order contrast `∫ φ (B_T - B_{T'}) dx`. -/
theorem ex_normal_nonvacuous :
    ∃ (h B : Fin 3 → ℝ → ℝ) (fam : Fin 3 → ℝ → ℝ → ℝ) (φ : ℝ → ℝ),
      (∀ i, LocalChartPerturbation volume stdNormalDensity (h i) (B i) (fam i)) ∧
      IsAdmissibleTreeSet volume stdNormalDensity (fun _ ↦ 1) h {treeLeft3, treeRight3} ∧
      Measurable φ ∧ (∃ M, ∀ x, |φ x| ≤ M) ∧
      (let BT : TreeN 3 → ℝ → ℝ := fun S ↦
        subtreeSecondCoeff volume InformationTheory.klFun stdNormalDensity S.1 (fun _ ↦ 1)
          (fun i ↦ h (Fin.cast S.2 i)) (fun i ↦ B (Fin.cast S.2 i))
      (∀ x, subtreeFirstCoeff treeLeft3.1 (fun _ ↦ 1)
          (fun i ↦ h (Fin.cast treeLeft3.2 i)) x = (∑ i, h i x) / (3 : ℝ)) ∧
      ((fun ε ↦
        (∫ x, φ x * (protocolOutput volume InformationTheory.klFun treeLeft3 (fun _ ↦ 1) fam ε x -
          protocolOutput volume InformationTheory.klFun treeRight3 (fun _ ↦ 1) fam ε x)) -
        ε ^ 2 * (∫ x, φ x * (BT treeLeft3 x - BT treeRight3 x))) =o[𝓝 (0 : ℝ)]
          (fun ε ↦ ε ^ 2)) ∧
      ∫ x, φ x * (BT treeLeft3 x - BT treeRight3 x) ≠ 0) := by
  set m₀ := ∫ x : ℝ, (Ioi (1 : ℝ)).indicator stdNormalDensity x
  set m₁ := ∫ x : ℝ, (Icc (-1 : ℝ) 1).indicator stdNormalDensity x
  have hm₀_pos : 0 < m₀ := normal_Ioi1_pos
  have hm₁_pos : 0 < m₁ := normal_Icc1_pos
  have hm₀_ne : m₀ ≠ 0 := ne_of_gt hm₀_pos
  have hm₁_ne : m₁ ≠ 0 := ne_of_gt hm₁_pos
  set r := m₀ / m₁
  have hr_pos : 0 < r := div_pos hm₀_pos hm₁_pos
  have hrm₁ : r * m₁ = m₀ := div_mul_cancel₀ m₀ hm₁_ne
  let pw : ℝ → ℝ → ℝ → ℝ → ℝ := fun c₀ c₁ c₂ x ↦
    if x < -1 then c₀ else if x ≤ 1 then c₁ else c₂
  let u : Fin 3 → ℝ → ℝ := ![pw 1 (-r) 0, pw 0 (-r) 1, pw (-1) (2 * r) (-1)]
  let h : Fin 3 → ℝ → ℝ := fun i x ↦ u i x * stdNormalDensity x
  let B : Fin 3 → ℝ → ℝ := fun _ _ ↦ 0
  let fam : Fin 3 → ℝ → ℝ → ℝ := fun i ε x ↦ stdNormalDensity x + ε * h i x
  let φ : ℝ → ℝ := pw 1 0 (-1)
  have hu0 : h 0 = fun x ↦ pw 1 (-r) 0 x * stdNormalDensity x := rfl
  have hu1 : h 1 = fun x ↦ pw 0 (-r) 1 x * stdNormalDensity x := rfl
  have hu2 : h 2 = fun x ↦ pw (-1) (2 * r) (-1) x * stdNormalDensity x := rfl
  have hpw_meas : ∀ c₀ c₁ c₂, Measurable (pw c₀ c₁ c₂) := fun c₀ c₁ c₂ ↦
    Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Iic measurable_const measurable_const)
  have hpw_bdd : ∀ c₀ c₁ c₂ x, |pw c₀ c₁ c₂ x| ≤ max |c₀| (max |c₁| |c₂|) := fun c₀ c₁ c₂ x ↦ by
    dsimp only [pw]; split_ifs
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hu_meas : ∀ i : Fin 3, Measurable (u i) := fun i ↦ by
    fin_cases i <;> exact hpw_meas _ _ _
  have hu_bdd : ∀ i : Fin 3, ∃ M, ∀ x, |u i x| ≤ M := fun i ↦ by
    fin_cases i
    · exact ⟨_, hpw_bdd 1 (-r) 0⟩
    · exact ⟨_, hpw_bdd 0 (-r) 1⟩
    · exact ⟨_, hpw_bdd (-1) (2 * r) (-1)⟩
  have hp_meas : Measurable stdNormalDensity :=
    ((probDensity_iff volume stdNormalDensity).mp probDensity_stdNormalDensity).1
  have hh_int0 : ∀ i : Fin 3, ∫ x, h i x = 0 := fun i ↦ by
    fin_cases i
    · rw [show h ⟨0, _⟩ = h 0 from rfl, hu0, normal_piecewise_integral]; linarith [hrm₁]
    · rw [show h ⟨1, _⟩ = h 1 from rfl, hu1, normal_piecewise_integral]; linarith [hrm₁]
    · rw [show h ⟨2, _⟩ = h 2 from rfl, hu2, normal_piecewise_integral]; linarith [hrm₁]
  have hfam : ∀ i : Fin 3, LocalChartPerturbation volume stdNormalDensity (h i) (B i) (fam i) := by
    intro i
    rw [localChartPerturbation_iff, pInfLittleO2_iff]
    have hrem : ∀ ε : ℝ, (fun x ↦ fam i ε x - (stdNormalDensity x + ε * h i x + ε ^ 2 * B i x)) =
        fun _ ↦ 0 := fun ε ↦ by ext x; simp [fam, B]
    refine ⟨scorePerturb_stdNormal_pInfBounded (hu_meas i) (hu_bdd i),
      PInfBounded.zero volume stdNormalDensity, hh_int0 i, by simp [B],
      fun ε ↦ hp_meas.add (measurable_const.mul ((hu_meas i).mul hp_meas)),
      Filter.Eventually.of_forall fun ε ↦ ?_, ?_⟩
    · rw [hrem ε]; exact PInfBounded.zero volume stdNormalDensity
    · simp_rw [hrem]
      have hnorm0 : (fun _ : ℝ ↦ pInfNorm volume stdNormalDensity (fun _ : ℝ ↦ 0)) =
          fun _ ↦ 0 := by ext _; rw [pInfNorm_def]; simp
      rw [hnorm0]; exact Asymptotics.isLittleO_zero _ _
  have hratio : ∀ (c₀ c₁ c₂ : ℝ) (x : ℝ),
      pw c₀ c₁ c₂ x * stdNormalDensity x / stdNormalDensity x = pw c₀ c₁ c₂ x := fun c₀ c₁ c₂ x ↦
    mul_div_cancel_right₀ _
      (ne_of_gt (((probDensity_iff volume stdNormalDensity).mp probDensity_stdNormalDensity).2.1 x))
  have hH12 : subtreeFirstCoeff (.nil △ .nil) (fun _ : Fin 2 ↦ 1)
      (fun i : Fin 2 ↦ h (Fin.castAdd 1 i)) =
      fun x ↦ pw (1 / 2) (-r) (1 / 2) x * stdNormalDensity x := by
    ext x
    refine (subtreeFirstCoeff_eq_weighted_avg (.nil △ .nil) (fun _ ↦ zero_lt_one) _ x).trans ?_
    change (∑ i : Fin 2, (1 : ℝ) * h (Fin.castAdd 1 i) x) / (∑ _ : Fin 2, (1 : ℝ)) = _
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    change (1 * h 0 x + 1 * h 1 x) / (1 + 1) = _
    rw [hu0, hu1]
    dsimp only [pw]
    split_ifs <;> ring
  have hH23 : subtreeFirstCoeff (.nil △ .nil) (fun _ : Fin 2 ↦ 1)
      (fun j : Fin 2 ↦ h (Fin.natAdd 1 j)) =
      fun x ↦ pw (-1 / 2) (r / 2) 0 x * stdNormalDensity x := by
    ext x
    refine (subtreeFirstCoeff_eq_weighted_avg (.nil △ .nil) (fun _ ↦ zero_lt_one) _ x).trans ?_
    change (∑ j : Fin 2, (1 : ℝ) * h (Fin.natAdd 1 j) x) / (∑ _ : Fin 2, (1 : ℝ)) = _
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    change (1 * h 1 x + 1 * h 2 x) / (1 + 1) = _
    rw [hu1, hu2]
    dsimp only [pw]
    split_ifs <;> ring
  have hquad_pw : ∀ a₀ a₁ a₂ b₀ b₁ b₂ : ℝ,
      quadraticMoment volume stdNormalDensity
        (fun x ↦ pw a₀ a₁ a₂ x * stdNormalDensity x)
        (fun x ↦ pw b₀ b₁ b₂ x * stdNormalDensity x) =
      ((b₀ - a₀) ^ 2 + (b₂ - a₂) ^ 2) * m₀ + (b₁ - a₁) ^ 2 * m₁ := by
    intro a₀ a₁ a₂ b₀ b₁ b₂
    rw [quadraticMoment_def]
    have hfn : (fun x ↦ (contrastRatio stdNormalDensity
          (fun x ↦ pw a₀ a₁ a₂ x * stdNormalDensity x)
          (fun x ↦ pw b₀ b₁ b₂ x * stdNormalDensity x) x) ^ 2 * stdNormalDensity x) =
        fun x ↦ (if x < -1 then (b₀ - a₀) ^ 2 else if x ≤ 1 then (b₁ - a₁) ^ 2 else
          (b₂ - a₂) ^ 2) * stdNormalDensity x := by
      ext x
      simp only [contrastRatio_apply, ratioPerturb_apply, hratio]
      dsimp only [pw]
      split_ifs <;> ring
    rw [hfn, normal_piecewise_integral]
  have hcubic_pw : ∀ a₀ a₁ a₂ b₀ b₁ b₂ : ℝ,
      cubicMoment volume stdNormalDensity
        (fun x ↦ pw a₀ a₁ a₂ x * stdNormalDensity x)
        (fun x ↦ pw b₀ b₁ b₂ x * stdNormalDensity x) =
      ((b₀ - a₀) ^ 3 + (b₂ - a₂) ^ 3) * m₀ + (b₁ - a₁) ^ 3 * m₁ := by
    intro a₀ a₁ a₂ b₀ b₁ b₂
    rw [cubicMoment_def]
    have hfn : (fun x ↦ (contrastRatio stdNormalDensity
          (fun x ↦ pw a₀ a₁ a₂ x * stdNormalDensity x)
          (fun x ↦ pw b₀ b₁ b₂ x * stdNormalDensity x) x) ^ 3 * stdNormalDensity x) =
        fun x ↦ (if x < -1 then (b₀ - a₀) ^ 3 else if x ≤ 1 then (b₁ - a₁) ^ 3 else
          (b₂ - a₂) ^ 3) * stdNormalDensity x := by
      ext x
      simp only [contrastRatio_apply, ratioPerturb_apply, hratio]
      dsimp only [pw]
      split_ifs <;> ring
    rw [hfn, normal_piecewise_integral]
  have hJ01 : quadraticMoment volume stdNormalDensity (h 0) (h 1) = 2 * m₀ := by
    rw [hu0, hu1]; exact (hquad_pw 1 (-r) 0 0 (-r) 1).trans (by ring)
  have hJ12 : quadraticMoment volume stdNormalDensity (h 1) (h 2) = (5 + 9 * r) * m₀ := by
    have hsq : (2 * r - -r) ^ 2 * m₁ = 9 * r * m₀ := by
      calc (2 * r - -r) ^ 2 * m₁ = 9 * r * (r * m₁) := by ring
        _ = 9 * r * m₀ := by rw [hrm₁]
    rw [hu1, hu2]; exact (hquad_pw 0 (-r) 1 (-1) (2 * r) (-1)).trans (by linarith)
  have hJ_L : quadraticMoment volume stdNormalDensity
      (subtreeFirstCoeff (.nil △ .nil) (fun _ : Fin 2 ↦ 1)
        (fun i : Fin 2 ↦ h (Fin.castAdd 1 i)))
      (h 2) = (9 / 2 + 9 * r) * m₀ := by
    have hsq : (2 * r - -r) ^ 2 * m₁ = 9 * r * m₀ := by
      calc (2 * r - -r) ^ 2 * m₁ = 9 * r * (r * m₁) := by ring
        _ = 9 * r * m₀ := by rw [hrm₁]
    rw [hH12, hu2]; exact (hquad_pw (1 / 2) (-r) (1 / 2) (-1) (2 * r) (-1)).trans (by linarith)
  have hJ_R : quadraticMoment volume stdNormalDensity (h 0)
      (subtreeFirstCoeff (.nil △ .nil) (fun _ : Fin 2 ↦ 1)
        (fun j : Fin 2 ↦ h (Fin.natAdd 1 j))) = (9 / 4 + 9 / 4 * r) * m₀ := by
    have hsq : (r / 2 - -r) ^ 2 * m₁ = 9 / 4 * r * m₀ := by
      calc (r / 2 - -r) ^ 2 * m₁ = (9 / 4 * r) * (r * m₁) := by ring
        _ = 9 / 4 * r * m₀ := by rw [hrm₁]
    rw [hH23, hu0]; exact (hquad_pw 1 (-r) 0 (-1 / 2) (r / 2) 0).trans (by linarith)
  have hadmL : IsAdmissibleTree volume stdNormalDensity treeLeft3.1 (fun _ ↦ 1) h := by
    refine ⟨⟨trivial, trivial, ?_⟩, trivial, ?_⟩
    · change 0 < quadraticMoment volume stdNormalDensity (h 0) (h 1)
      rw [hJ01]; positivity
    · change 0 < quadraticMoment volume stdNormalDensity
        (subtreeFirstCoeff (.nil △ .nil) (fun _ : Fin 2 ↦ 1)
          (fun i : Fin 2 ↦ h (Fin.castAdd 1 i))) (h 2)
      rw [hJ_L]; positivity
  have hadmR : IsAdmissibleTree volume stdNormalDensity treeRight3.1 (fun _ ↦ 1) h := by
    refine ⟨trivial, ⟨trivial, trivial, ?_⟩, ?_⟩
    · change 0 < quadraticMoment volume stdNormalDensity (h 1) (h 2)
      rw [hJ12]; positivity
    · change 0 < quadraticMoment volume stdNormalDensity (h 0)
        (subtreeFirstCoeff (.nil △ .nil) (fun _ : Fin 2 ↦ 1)
          (fun j : Fin 2 ↦ h (Fin.natAdd 1 j)))
      rw [hJ_R]; positivity
  have hU : IsAdmissibleTreeSet volume stdNormalDensity (fun _ ↦ 1) h {treeLeft3, treeRight3} := by
    rw [isAdmissibleTreeSet_iff]
    refine ⟨⟨treeLeft3, by simp⟩, ?_⟩
    rintro T (rfl | rfl)
    · exact hadmL
    · exact hadmR
  have hφ_meas : Measurable φ := hpw_meas 1 0 (-1)
  have hφ_bdd : ∃ M, ∀ x, |φ x| ≤ M := ⟨_, hpw_bdd 1 0 (-1)⟩
  obtain ⟨hfirst, hasymp⟩ := ex_normal smoothDivergenceGen_klFun hfam hU
    (by simp : treeLeft3 ∈ ({treeLeft3, treeRight3} : Set (TreeN 3)))
    (by simp : treeRight3 ∈ ({treeLeft3, treeRight3} : Set (TreeN 3)))
    hφ_meas hφ_bdd
  have hC01 : cubicMoment volume stdNormalDensity (h 0) (h 1) = 0 := by
    rw [hu0, hu1]; exact (hcubic_pw 1 (-r) 0 0 (-r) 1).trans (by ring)
  have hC12 : cubicMoment volume stdNormalDensity (h 1) (h 2) = (-9 + 27 * r ^ 2) * m₀ := by
    have hcb : (2 * r - -r) ^ 3 * m₁ = 27 * r ^ 2 * m₀ := by
      calc (2 * r - -r) ^ 3 * m₁ = 27 * r ^ 2 * (r * m₁) := by ring
        _ = 27 * r ^ 2 * m₀ := by rw [hrm₁]
    rw [hu1, hu2]; exact (hcubic_pw 0 (-r) 1 (-1) (2 * r) (-1)).trans (by linarith)
  have hC_R : cubicMoment volume stdNormalDensity (h 0)
      (subtreeFirstCoeff (.nil △ .nil) (fun _ : Fin 2 ↦ 1)
        (fun j : Fin 2 ↦ h (Fin.natAdd 1 j))) = (27 / 8 * (r ^ 2 - 1)) * m₀ := by
    have hcb : (r / 2 - -r) ^ 3 * m₁ = 27 / 8 * r ^ 2 * m₀ := by
      calc (r / 2 - -r) ^ 3 * m₁ = (27 / 8 * r ^ 2) * (r * m₁) := by ring
        _ = 27 / 8 * r ^ 2 * m₀ := by rw [hrm₁]
    rw [hH23, hu0]; exact (hcubic_pw 1 (-r) 0 (-1 / 2) (r / 2) 0).trans (by linarith)
  have hlr11 : leadingRoot (1 : ℝ) 1 = 1 / 2 := by
    rw [show (1 : ℝ) = 1 ^ 2 from by norm_num, leadingRoot_sq_weights zero_lt_one zero_lt_one]
    norm_num
  have hlr14 : leadingRoot (1 : ℝ) 4 = 2 / 3 := by
    rw [show (1 : ℝ) = 1 ^ 2 from by norm_num, show (4 : ℝ) = 2 ^ 2 from by norm_num,
      leadingRoot_sq_weights zero_lt_one (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have htau01 : tauCoeff volume InformationTheory.klFun stdNormalDensity 1 1 (h 0) (h 1) = 0 := by
    rw [tauCoeff_def]; dsimp only; rw [hC01]; simp
  set t12 := (9 - 27 * r ^ 2) / (24 * (5 + 9 * r))
  have htau12 : tauCoeff volume InformationTheory.klFun stdNormalDensity 1 1 (h 1) (h 2) = t12 := by
    rw [tauCoeff_def]; dsimp only [t12]
    rw [coeffA2_def, coeffA3_def, secondDerivAtOne_klFun, thirdDerivAtOne_klFun, hC12, hJ12, hlr11]
    field_simp [hm₀_ne, (by positivity : 5 + 9 * r ≠ 0)]
    ring
  have htau_R : tauCoeff volume InformationTheory.klFun stdNormalDensity 1 4 (h 0)
      (subtreeFirstCoeff (.nil △ .nil) (fun _ : Fin 2 ↦ 1)
        (fun j : Fin 2 ↦ h (Fin.natAdd 1 j))) = (1 - r) / 18 := by
    rw [tauCoeff_def]; dsimp only
    rw [hlr14, coeffA2_def, coeffA3_def, secondDerivAtOne_klFun, thirdDerivAtOne_klFun, hC_R, hJ_R]
    field_simp [hm₀_ne, (by positivity : 1 + r ≠ 0)]
    ring
  let BT : TreeN 3 → ℝ → ℝ := fun S ↦
    subtreeSecondCoeff volume InformationTheory.klFun stdNormalDensity S.1 (fun _ ↦ 1)
      (fun i ↦ h (Fin.cast S.2 i)) (fun i ↦ B (Fin.cast S.2 i))
  set tauL := tauCoeff volume InformationTheory.klFun stdNormalDensity 4 1
    (subtreeFirstCoeff (.nil △ .nil) (fun _ : Fin 2 ↦ 1)
      (fun i : Fin 2 ↦ h (Fin.castAdd 1 i))) (h 2)
  have hnilM : ∀ G : Fin BinaryTree.nil.numLeaves → ℝ,
      subtreeMass .nil G = G ⟨0, BinaryTree.numLeaves_pos .nil⟩ :=
    fun G ↦ subtreeMass_nil G
  have hnilF : ∀ (G : Fin BinaryTree.nil.numLeaves → ℝ)
      (h' : Fin BinaryTree.nil.numLeaves → ℝ → ℝ),
      subtreeFirstCoeff .nil G h' = h' ⟨0, BinaryTree.numLeaves_pos .nil⟩ :=
    fun G h' ↦ subtreeFirstCoeff_nil G h'
  have hnilS : ∀ (G : Fin BinaryTree.nil.numLeaves → ℝ)
      (h' B' : Fin BinaryTree.nil.numLeaves → ℝ → ℝ),
      subtreeSecondCoeff volume InformationTheory.klFun stdNormalDensity .nil G h' B' =
        B' ⟨0, BinaryTree.numLeaves_pos .nil⟩ :=
    fun G h' B' ↦ subtreeSecondCoeff_nil _ _ _ G h' B'
  have hm12 :
      subtreeMass (.nil △ .nil) (fun _ : Fin (.nil △ .nil).numLeaves ↦ (1 : ℝ)) = 2 := by
    rw [subtreeMass_eq_sum, Finset.sum_const, Finset.card_fin]
    simp [BinaryTree.numLeaves]
  have hBL12 : ∀ y, subtreeSecondCoeff volume InformationTheory.klFun stdNormalDensity (.nil △ .nil)
      (fun _ ↦ 1) (fun i : Fin 2 ↦ h (Fin.castAdd 1 i)) (fun _ _ ↦ 0) y = 0 := by
    intro y
    refine (congrFun (subtreeSecondCoeff_node volume InformationTheory.klFun stdNormalDensity
      .nil .nil (fun _ ↦ 1)
      (fun i : Fin ((BinaryTree.nil : BinaryTree Unit).numLeaves +
          (BinaryTree.nil : BinaryTree Unit).numLeaves) ↦
        h (Fin.castAdd 1 (Fin.cast (show (BinaryTree.nil : BinaryTree Unit).numLeaves +
          (BinaryTree.nil : BinaryTree Unit).numLeaves = 2 from rfl) i)))
      (fun _ _ ↦ 0)) y).trans ?_
    rw [secondOrderMerge_apply]
    simp only [hnilS, hnilF, hnilM, mul_zero, add_zero, zero_add]
    have hi0 : ∀ (p1 : (BinaryTree.nil : BinaryTree Unit).numLeaves +
          (BinaryTree.nil : BinaryTree Unit).numLeaves = 2)
        (p2 : 0 < (BinaryTree.nil : BinaryTree Unit).numLeaves),
        Fin.castAdd 1 (Fin.cast p1 (Fin.castAdd (BinaryTree.nil : BinaryTree Unit).numLeaves
          (⟨0, p2⟩ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves))) =
          (0 : Fin 3) := fun _ _ ↦ by
      apply Fin.ext; simp
    have hi1 : ∀ (p1 : (BinaryTree.nil : BinaryTree Unit).numLeaves +
          (BinaryTree.nil : BinaryTree Unit).numLeaves = 2)
        (p2 : 0 < (BinaryTree.nil : BinaryTree Unit).numLeaves),
        Fin.castAdd 1 (Fin.cast p1 (Fin.natAdd (BinaryTree.nil : BinaryTree Unit).numLeaves
          (⟨0, p2⟩ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves))) =
          (1 : Fin 3) := fun _ _ ↦ by
      apply Fin.ext; simp [BinaryTree.numLeaves]
    rw [show (1 : ℝ) ^ 2 = 1 from by norm_num, hi0, hi1, htau01, zero_mul]
  have hBR23 : ∀ y, subtreeSecondCoeff volume InformationTheory.klFun stdNormalDensity (.nil △ .nil)
      (fun _ ↦ 1) (fun j : Fin 2 ↦ h (Fin.natAdd 1 j)) (fun _ _ ↦ 0) y =
      t12 * (h 2 y - h 1 y) := by
    intro y
    refine (congrFun (subtreeSecondCoeff_node volume InformationTheory.klFun stdNormalDensity
      .nil .nil (fun _ ↦ 1)
      (fun j : Fin ((BinaryTree.nil : BinaryTree Unit).numLeaves +
          (BinaryTree.nil : BinaryTree Unit).numLeaves) ↦
        h (Fin.natAdd 1 (Fin.cast (show (BinaryTree.nil : BinaryTree Unit).numLeaves +
          (BinaryTree.nil : BinaryTree Unit).numLeaves = 2 from rfl) j)))
      (fun _ _ ↦ 0)) y).trans ?_
    rw [secondOrderMerge_apply]
    simp only [hnilS, hnilF, hnilM, mul_zero, add_zero, zero_add]
    have hj1 : ∀ (p1 : (BinaryTree.nil : BinaryTree Unit).numLeaves +
          (BinaryTree.nil : BinaryTree Unit).numLeaves = 2)
        (p2 : 0 < (BinaryTree.nil : BinaryTree Unit).numLeaves),
        Fin.natAdd 1 (Fin.cast p1 (Fin.castAdd (BinaryTree.nil : BinaryTree Unit).numLeaves
          (⟨0, p2⟩ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves))) =
          (1 : Fin 3) := fun _ _ ↦ by
      apply Fin.ext; simp
    have hj2 : ∀ (p1 : (BinaryTree.nil : BinaryTree Unit).numLeaves +
          (BinaryTree.nil : BinaryTree Unit).numLeaves = 2)
        (p2 : 0 < (BinaryTree.nil : BinaryTree Unit).numLeaves),
        Fin.natAdd 1 (Fin.cast p1 (Fin.natAdd (BinaryTree.nil : BinaryTree Unit).numLeaves
          (⟨0, p2⟩ : Fin (BinaryTree.nil : BinaryTree Unit).numLeaves))) =
          (2 : Fin 3) := fun _ _ ↦ by
      apply Fin.ext; simp [BinaryTree.numLeaves]
    rw [show (1 : ℝ) ^ 2 = 1 from by norm_num, hj1, hj2, htau12]
  have hBTL : ∀ x, BT treeLeft3 x =
      pw (-3 / 2 * tauL) (3 * r * tauL) (-3 / 2 * tauL) x * stdNormalDensity x := by
    intro x
    refine (congrFun (subtreeSecondCoeff_node volume InformationTheory.klFun stdNormalDensity
      (.nil △ .nil) .nil (fun _ ↦ 1)
      (fun i ↦ h (Fin.cast treeLeft3.2 i)) (fun _ _ ↦ 0)) x).trans ?_
    rw [secondOrderMerge_apply, hnilS, hnilF, hnilM]
    have hBL12' : subtreeSecondCoeff volume InformationTheory.klFun stdNormalDensity
        (.nil △ .nil) (fun i ↦ 1)
        (fun i ↦ h (Fin.cast treeLeft3.2 (Fin.castAdd BinaryTree.nil.numLeaves i)))
        (fun i x ↦ 0) x = 0 := hBL12 x
    have hH12' : subtreeFirstCoeff (.nil △ .nil) (fun i ↦ 1)
        (fun i ↦ h (Fin.cast treeLeft3.2 (Fin.castAdd BinaryTree.nil.numLeaves i))) =
        fun y ↦ pw (1 / 2) (-r) (1 / 2) y * stdNormalDensity y := hH12
    have htauL_eq : tauCoeff volume InformationTheory.klFun stdNormalDensity 4 1
        (fun y ↦ pw (1 / 2) (-r) (1 / 2) y * stdNormalDensity y) (h 2) = tauL := by
      dsimp only [tauL]; rw [← hH12]
    have h2' : ∀ (p : 0 < BinaryTree.nil.numLeaves), h (Fin.cast treeLeft3.2
        (Fin.natAdd (.nil △ .nil).numLeaves ⟨0, p⟩)) = h 2 := fun _ ↦ by
      congr 1
    rw [hBL12', h2', hm12, hH12']
    simp only [mul_zero, add_zero, zero_add]
    have h4 : ((2 : ℝ) ^ 2) = 4 := by norm_num
    have h1' : ((1 : ℝ) ^ 2) = 1 := by norm_num
    rw [h4, h1', htauL_eq, hu2]
    dsimp only [pw]
    split_ifs <;> ring
  have hBTR : ∀ x, BT treeRight3 x =
      pw (2 / 3 * t12 * (-1) + (1 - r) / 18 * (-3 / 2))
        (2 / 3 * t12 * (3 * r) + (1 - r) / 18 * (3 * r / 2))
        (2 / 3 * t12 * (-2)) x * stdNormalDensity x := by
    intro x
    refine (congrFun (subtreeSecondCoeff_node volume InformationTheory.klFun stdNormalDensity
      .nil (.nil △ .nil) (fun _ ↦ 1)
      (fun i ↦ h (Fin.cast treeRight3.2 i)) (fun _ _ ↦ 0)) x).trans ?_
    rw [secondOrderMerge_apply, hnilS, hnilF, hnilM]
    have h0' : ∀ (p : 0 < BinaryTree.nil.numLeaves), h (Fin.cast treeRight3.2
        (Fin.castAdd (.nil △ .nil).numLeaves ⟨0, p⟩)) = h 0 := fun _ ↦ by
      congr 1
    have hBR23' : subtreeSecondCoeff volume InformationTheory.klFun stdNormalDensity
        (.nil △ .nil) (fun j ↦ 1)
        (fun j ↦ h (Fin.cast treeRight3.2 (Fin.natAdd BinaryTree.nil.numLeaves j)))
        (fun j x ↦ 0) x = t12 * (h 2 x - h 1 x) := hBR23 x
    have hH23' : subtreeFirstCoeff (.nil △ .nil) (fun j ↦ 1)
        (fun j ↦ h (Fin.cast treeRight3.2 (Fin.natAdd BinaryTree.nil.numLeaves j))) =
        fun y ↦ pw (-1 / 2) (r / 2) 0 y * stdNormalDensity y := hH23
    have htauR_eq : tauCoeff volume InformationTheory.klFun stdNormalDensity 1 4 (h 0)
        (fun y ↦ pw (-1 / 2) (r / 2) 0 y * stdNormalDensity y) = (1 - r) / 18 := by
      rw [← hH23, htau_R]
    rw [hBR23', h0', hm12, hH23']
    have h1' : ((1 : ℝ) ^ 2) = 1 := by norm_num
    have h4 : ((2 : ℝ) ^ 2) = 4 := by norm_num
    rw [h1', h4, hlr14, htauR_eq, hu0, hu1, hu2]
    simp only [mul_zero, zero_add]
    dsimp only [pw]
    split_ifs <;> ring
  have hL_fn : (fun x ↦ φ x * BT treeLeft3 x) =
      fun x ↦ pw (-3 / 2 * tauL) 0 (3 / 2 * tauL) x * stdNormalDensity x := by
    ext x; rw [hBTL x]; dsimp only [φ, pw]; split_ifs <;> ring
  have hR_fn : (fun x ↦ φ x * BT treeRight3 x) =
      fun x ↦ pw (2 / 3 * t12 * (-1) + (1 - r) / 18 * (-3 / 2)) 0
        (-(2 / 3 * t12 * (-2))) x * stdNormalDensity x := by
    ext x; rw [hBTR x]; dsimp only [φ, pw]; split_ifs <;> ring
  have hint_L : ∫ x, φ x * BT treeLeft3 x = 0 := by
    rw [hL_fn, normal_piecewise_integral]; ring
  have hint_R :
      ∫ x, φ x * BT treeRight3 x = -((1 + 2 * r) / (6 * (5 + 9 * r))) * m₀ := by
    rw [hR_fn, normal_piecewise_integral]
    dsimp only [t12]
    field_simp [(by positivity : 5 + 9 * r ≠ 0)]
    ring
  have hint_diff : ∫ x, φ x * (BT treeLeft3 x - BT treeRight3 x) ≠ 0 := by
    have hL_int : Integrable (fun x ↦ φ x * BT treeLeft3 x) volume := by
      rw [hL_fn]; exact normal_piecewise_integrable _ _ _
    have hR_int : Integrable (fun x ↦ φ x * BT treeRight3 x) volume := by
      rw [hR_fn]; exact normal_piecewise_integrable _ _ _
    have hsub_fn : (fun x ↦ φ x * (BT treeLeft3 x - BT treeRight3 x)) =
        fun x ↦ φ x * BT treeLeft3 x - φ x * BT treeRight3 x := by ext x; ring
    rw [hsub_fn, integral_sub hL_int hR_int, hint_L, hint_R, zero_sub, neg_mul, neg_neg]
    exact ne_of_gt (mul_pos (div_pos (by positivity) (by positivity)) hm₀_pos)
  exact ⟨h, B, fam, φ, hfam, hU, hφ_meas, hφ_bdd, hfirst, hasymp, hint_diff⟩

/-- Non-vacuity instantiation of `prop_rotation_dist_of_seminorm` on `(ℝ, volume, stdNormalDensity)`
with `tvDist volume` and local-chart norm `(1 / 2 : ℝ) * tvNorm volume ·`, confirming a strictly
positive leading `ε^2` coefficient on `{treeLeft3, treeRight3}`. -/
theorem ex_normal_tvDist_rotation :
    ∃ (h B : Fin 3 → ℝ → ℝ) (fam : Fin 3 → ℝ → ℝ → ℝ),
      (∀ i, LocalChartPerturbation volume stdNormalDensity (h i) (B i) (fam i)) ∧
      IsAdmissibleTreeSet volume stdNormalDensity (fun _ ↦ 1) h {treeLeft3, treeRight3} ∧
      (fun ε ↦ tvDist volume
          (protocolOutput volume InformationTheory.klFun treeLeft3 (fun _ ↦ 1) fam ε)
          (protocolOutput volume InformationTheory.klFun treeRight3 (fun _ ↦ 1) fam ε) -
        ε ^ 2 * ((1 / 2 : ℝ) * tvNorm volume
          (rotationCurvature volume InformationTheory.klFun stdNormalDensity
            .nil .nil .nil rfl rfl (fun _ ↦ 1) h B))) =o[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 2) ∧
      0 < (1 / 2 : ℝ) * tvNorm volume
        (rotationCurvature volume InformationTheory.klFun stdNormalDensity
          .nil .nil .nil rfl rfl (fun _ ↦ 1) h B) := by
  obtain ⟨h, B, fam, φ, hfam, hU, hφ_meas, ⟨M, hM⟩, _, _, hint_diff⟩ := ex_normal_nonvacuous
  have hU' := (isAdmissibleTreeSet_iff volume stdNormalDensity (fun _ ↦ 1) h
    {treeLeft3, treeRight3}).mp hU
  have hadmL : IsAdmissibleTree volume stdNormalDensity ((.nil △ .nil) △ .nil)
      (fun _ ↦ (1 : ℝ)) (fun i ↦ h (Fin.cast rfl i)) :=
    hU'.2 treeLeft3 (by simp)
  have hadmR : IsAdmissibleTree volume stdNormalDensity (.nil △ (.nil △ .nil))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ h (Fin.cast rfl i)) :=
    hU'.2 treeRight3 (by simp)
  have hrot := prop_rotation_dist_of_seminorm .nil .nil .nil rfl rfl
    probDensity_stdNormalDensity smoothDivergenceGen_klFun (fun _ ↦ zero_lt_one) hfam
    hadmL hadmR (tvDist volume) (fun g ↦ (1 / 2 : ℝ) * tvNorm volume g) (fun _ _ ↦ rfl)
    (fun c g ↦ by simp only [tvNorm_def, abs_mul, integral_const_mul]; ring)
    (fun _ _ hg₁ hg₂ ↦ by linarith [tvNorm_add_pInfBounded probDensity_stdNormalDensity hg₁ hg₂])
    ⟨1 / 2, by positivity, fun g hg ↦
      mul_le_mul_of_nonneg_left (tvNorm_le_pInfNorm probDensity_stdNormalDensity hg)
        (by positivity)⟩
  set K : ℝ → ℝ := rotationCurvature volume InformationTheory.klFun stdNormalDensity
    .nil .nil .nil rfl rfl (fun _ ↦ 1) h B
  have hh_bdd : ∀ i, PInfBounded volume stdNormalDensity (h i) := fun i ↦
    ((localChartPerturbation_iff _ _ _ _ _).mp (hfam i)).1
  have hB_bdd : ∀ i, PInfBounded volume stdNormalDensity (B i) := fun i ↦
    ((localChartPerturbation_iff _ _ _ _ _).mp (hfam i)).2.1
  have hK_eq : K = fun ω ↦
      subtreeSecondCoeff volume InformationTheory.klFun stdNormalDensity
        ((.nil △ .nil) △ .nil) (fun _ ↦ (1 : ℝ)) (fun i ↦ h (Fin.cast rfl i))
        (fun i ↦ B (Fin.cast rfl i)) ω -
      subtreeSecondCoeff volume InformationTheory.klFun stdNormalDensity
        (.nil △ (.nil △ .nil)) (fun _ ↦ (1 : ℝ)) (fun i ↦ h (Fin.cast rfl i))
        (fun i ↦ B (Fin.cast rfl i)) ω :=
    funext fun ω ↦ rotationCurvature_apply _ _ _ _ _ _ _ _ _ _ _ ω
  have hK_bdd : PInfBounded volume stdNormalDensity K := by
    have hL := (subtreeCoeff_pInfBounded (f := InformationTheory.klFun)
      probDensity_stdNormalDensity ((.nil △ .nil) △ .nil)
      (G := fun _ ↦ (1 : ℝ)) (fun i ↦ hh_bdd (Fin.cast rfl i))
      (fun i ↦ hB_bdd (Fin.cast rfl i))).2
    have hR := (subtreeCoeff_pInfBounded (f := InformationTheory.klFun)
      probDensity_stdNormalDensity (.nil △ (.nil △ .nil))
      (G := fun _ ↦ (1 : ℝ)) (fun i ↦ hh_bdd (Fin.cast rfl i))
      (fun i ↦ hB_bdd (Fin.cast rfl i))).2
    rw [hK_eq]
    exact hL.sub probDensity_stdNormalDensity hR
  have hK_int : Integrable K volume := hK_bdd.integrable probDensity_stdNormalDensity
  set M₀ := max M 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hM₀ : ∀ x, |φ x| ≤ M₀ := fun x ↦ (hM x).trans (le_max_left M 1)
  have hφK_int : Integrable (fun x ↦ φ x * K x) volume := by
    refine (hK_int.norm.const_mul M₀).mono'
      (hφ_meas.aestronglyMeasurable.mul hK_int.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM₀ x) (abs_nonneg _)
  have hle : |∫ x, φ x * K x| ≤ M₀ * tvNorm volume K := by
    calc |∫ x, φ x * K x|
        ≤ ∫ x, |φ x * K x| := abs_integral_le_integral_abs
      _ ≤ ∫ x, M₀ * |K x| := by
          refine integral_mono hφK_int.abs (hK_int.abs.const_mul M₀) fun x ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hM₀ x) (abs_nonneg _)
      _ = M₀ * tvNorm volume K := by rw [tvNorm_def, integral_const_mul]
  have hint_K : ∫ x, φ x * K x ≠ 0 := by
    rw [hK_eq]
    exact hint_diff
  have hpos_int : 0 < |∫ x, φ x * K x| := abs_pos.mpr hint_K
  have htv_pos : 0 < tvNorm volume K := by nlinarith
  exact ⟨h, B, fam, hfam, hU, hrot, by positivity⟩

end

end Papers.arxiv_2608_01420
