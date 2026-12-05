module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralf Stephan, "Isaac's Condition (TU) is
   false", arXiv:2610.21899 (v1), https://arxiv.org/abs/2610.21899v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_21899/README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.DigitCharacteristicDecay
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Papers.arxiv_2610_21899.Defs
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fourier–Stieltjes Transforms and Homogeneous Self-Similar Measures

This module bridges the canonical definitions `fourierStieltjes`, `ssCoding`, and `ssMeasure` from
`Papers.arxiv_2610_21899.Defs` and the general homogeneous iterated-function-system machinery
from `PaperLib.Dynamics.IteratedFunctionSystem.DigitCharacteristicDecay` to the paper-facing
API used in `MosqueraShmerkin.lean` and `CantorEighth.lean` for Ralf Stephan, *"Isaac's Condition
(TU) is false"* (`arXiv:2610.21899v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_21899.fourierStieltjes_def`,
  `Papers.arxiv_2610_21899.fourierStieltjes_zero`,
  `Papers.arxiv_2610_21899.norm_fourierStieltjes_le_one`,
  `Papers.arxiv_2610_21899.fourierStieltjes_map`: Fourier–Stieltjes transform API for
  `fourierStieltjes` (`MeasureTheory.realMeasureFourier`).
* `Papers.arxiv_2610_21899.ssCoding_def`, `Papers.arxiv_2610_21899.summable_ssCoding`,
  `Papers.arxiv_2610_21899.continuous_ssCoding`,
  `Papers.arxiv_2610_21899.measurable_ssCoding`: series representation, summability,
  continuity, and measurability of `ssCoding`.
* `Papers.arxiv_2610_21899.ssMeasure_def`,
  `Papers.arxiv_2610_21899.isProbabilityMeasure_ssMeasure`,
  `Papers.arxiv_2610_21899.exists_lt_translations`: Bernoulli product representation,
  probability-measure instance, and distinct-translation witness for non-atomic `ssMeasure`.
* `Papers.arxiv_2610_21899.ssPrefix`, `Papers.arxiv_2610_21899.ssFinPrefix`,
  `Papers.arxiv_2610_21899.ssFinTrunc`, `Papers.arxiv_2610_21899.mergePrefix`: thin
  abbreviations for `Dynamics.homogCodingPrefix`, `Dynamics.homogFinPrefix`,
  `Dynamics.homogFinTrunc`, and `Dynamics.mergePrefix`, with geometric bounds and product-measure
  factorization (`map_mergePrefix_eq_infinitePi`).
* `Papers.arxiv_2610_21899.digitChar`,
  `Papers.arxiv_2610_21899.norm_fourierStieltjes_ssMeasure_le_prod`,
  `Papers.arxiv_2610_21899.norm_digitChar_le_one`,
  `Papers.arxiv_2610_21899.norm_digitChar_sub_le`,
  `Papers.arxiv_2610_21899.distInt_either_ge`,
  `Papers.arxiv_2610_21899.norm_digitChar_le_of_distInt`,
  `Papers.arxiv_2610_21899.fourierStieltjes_map_linearization`: one-step characteristic
  function, product bound, nearest-integer separation decay, and $C^2$ linearization estimate.

## Source correspondence

* `paper-Isaac-TU.tex`:
  * Ambient definitions of $\widehat{\mu}(u)$ and $\mu^p_{a,t}$ — `fourierStieltjes`, `ssCoding`,
    `ssMeasure`, `isProbabilityMeasure_ssMeasure`.
  * Multiscale product-measure and characteristic-function infrastructure for `\label{thm:ms}` —
    `exists_lt_translations`, `ssPrefix`, `ssFinPrefix`, `ssFinTrunc`, `mergePrefix`, `digitChar`,
    `distInt_either_ge`, `norm_fourierStieltjes_ssMeasure_le_prod`,
    `norm_digitChar_le_of_distInt`, `fourierStieltjes_map_linearization`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_21899

open Filter Finset MeasureTheory
open scoped ENNReal Topology

/-! ### Fourier–Stieltjes transform bridge -/

/-- Definitional unfolding of `fourierStieltjes`. -/
theorem fourierStieltjes_def (μ : Measure ℝ) (u : ℝ) :
    fourierStieltjes μ u = ∫ x : ℝ, Complex.exp (-2 * Real.pi * u * x * Complex.I) ∂μ := by
  rw [show fourierStieltjes μ u = MeasureTheory.realMeasureFourier μ u from rfl,
    MeasureTheory.realMeasureFourier_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  push_cast; ring

/-- At frequency `0`, the Fourier–Stieltjes transform of a probability measure equals `1`. -/
theorem fourierStieltjes_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    fourierStieltjes μ 0 = 1 := by
  simp [probReal_univ]

/-- The Fourier–Stieltjes transform of a probability measure has norm at most `1`. -/
theorem norm_fourierStieltjes_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : ℝ) :
    ‖fourierStieltjes μ u‖ ≤ 1 :=
  MeasureTheory.norm_realMeasureFourier_le_one μ u

/-- Change-of-variables formula for the Fourier–Stieltjes transform of a pushforward measure. -/
theorem fourierStieltjes_map {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ}
    (hf : AEMeasurable f μ) (u : ℝ) :
    fourierStieltjes (μ.map f) u =
      ∫ ω, Complex.exp (-2 * Real.pi * u * f ω * Complex.I) ∂μ := by
  rw [fourierStieltjes_def]
  exact integral_map hf (by fun_prop : Continuous fun x : ℝ ↦
    Complex.exp (-2 * Real.pi * u * x * Complex.I)).aestronglyMeasurable

/-! ### Homogeneous self-similar coding map and measure bridge -/

/-- Definitional unfolding of `ssCoding`. -/
theorem ssCoding_def {ι : Type*} (t : ι → ℝ) (a : ℝ) (ω : ℕ → ι) :
    ssCoding t a ω = ∑' k : ℕ, t (ω k) * a ^ (k + 1) := by
  rw [show ssCoding t a ω = Dynamics.affineSimCodingMap (fun _ ↦ a) (fun i ↦ a * t i) ω from rfl,
    Dynamics.affineSimCodingMap_def]
  refine tsum_congr fun k ↦ ?_
  rw [Finset.prod_const, Finset.card_range, pow_succ']; ring

private lemma summable_tmax_geom {ι : Type*} [Fintype ι] (t : ι → ℝ) {a : ℝ} (ha : |a| < 1) :
    Summable (fun k : ℕ ↦ (∑ i : ι, |t i|) * |a| ^ (k + 1)) := by
  have hgeom : Summable (fun k : ℕ ↦ ((∑ i : ι, |t i|) * |a|) * |a| ^ k) :=
    (summable_geometric_of_lt_one (abs_nonneg a) ha).mul_left ((∑ i : ι, |t i|) * |a|)
  exact hgeom.congr fun k ↦ by rw [pow_succ']; ring

private lemma abs_term_le_tmax {ι : Type*} [Fintype ι] (t : ι → ℝ) (a : ℝ) (ω : ℕ → ι) (k : ℕ) :
    ‖t (ω k) * a ^ (k + 1)‖ ≤ (∑ i : ι, |t i|) * |a| ^ (k + 1) := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ ↦ abs_nonneg (t i)) (Finset.mem_univ (ω k))) (by positivity)

/-- Summability of the homogeneous self-similar coding series when `|a| < 1`. -/
theorem summable_ssCoding {ι : Type*} [Finite ι] (t : ι → ℝ) {a : ℝ} (ha : |a| < 1)
    (ω : ℕ → ι) : Summable (fun k : ℕ ↦ t (ω k) * a ^ (k + 1)) := by
  cases nonempty_fintype ι
  exact Summable.of_norm_bounded (summable_tmax_geom t ha) (abs_term_le_tmax t a ω)

/-- Continuity of the homogeneous self-similar coding map on the product space `ℕ → ι` for a
finite discrete alphabet `ι` and contraction ratio `|a| < 1`. -/
theorem continuous_ssCoding {ι : Type*} [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι]
    (t : ι → ℝ) {a : ℝ} (ha : |a| < 1) : Continuous (ssCoding t a) := by
  cases nonempty_fintype ι
  simp_rw [show ssCoding t a = fun ω ↦ ∑' k : ℕ, t (ω k) * a ^ (k + 1) from
    funext (ssCoding_def t a)]
  exact continuous_tsum (fun k ↦ (continuous_of_discreteTopology.comp (continuous_apply k)).mul
    continuous_const) (summable_tmax_geom t ha) (fun k ω ↦ abs_term_le_tmax t a ω k)

/-- Measurability of the homogeneous self-similar coding map when `|a| < 1`. -/
theorem measurable_ssCoding {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (t : ι → ℝ) {a : ℝ} (ha : |a| < 1) :
    Measurable (ssCoding t a) := by
  refine measurable_of_tendsto_metrizable
    (f := fun n (ω : ℕ → ι) ↦ ∑ k ∈ Finset.range n, t (ω k) * a ^ (k + 1)) (fun n ↦ ?_) ?_
  · exact Finset.measurable_sum _ fun k _ ↦
      (Measurable.of_discrete.comp (measurable_pi_apply k)).mul measurable_const
  · rw [tendsto_pi_nhds]
    exact fun ω ↦ ssCoding_def t a ω ▸ (summable_ssCoding t ha ω).hasSum.tendsto_sum_nat

private lemma finset_sum_measure_apply {α β : Type*} [MeasurableSpace β]
    (s : Finset α) (m : α → Measure β) (A : Set β) :
    (∑ i ∈ s, m i) A = ∑ i ∈ s, m i A := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

private lemma sum_pmf_toReal {ι : Type*} [Fintype ι] (p : PMF ι) :
    ∑ i : ι, (p i).toReal = 1 := by
  have hsum : ∑ i : ι, p i = 1 := (tsum_fintype (L := .unconditional _) p).symm.trans p.tsum_coe
  rw [← ENNReal.toReal_sum (fun i _ ↦ p.apply_ne_top i), hsum, ENNReal.toReal_one]

private lemma pmf_toMeasure_eq_sum_dirac {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (p : PMF ι) :
    (∑ i : ι, ENNReal.ofReal (p i).toReal • Measure.dirac i) = p.toMeasure := by
  classical
  ext s hs
  rw [finset_sum_measure_apply, PMF.toMeasure_apply p hs, tsum_fintype (L := .unconditional _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' i hs,
    ENNReal.ofReal_toReal (p.apply_ne_top i), Set.indicator_apply, Set.indicator_apply]
  split_ifs <;> simp

private lemma pmf_toMeasure_eq_sum_dirac_discrete {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (p : PMF ι) :
    (∑ i : ι, ENNReal.ofReal (p i).toReal • Measure.dirac i) = p.toMeasure := by
  classical
  ext s hs
  rw [finset_sum_measure_apply, PMF.toMeasure_apply_fintype p s]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' i hs,
    ENNReal.ofReal_toReal (p.apply_ne_top i), Set.indicator_apply, Set.indicator_apply]
  split_ifs <;> simp

/-- Definitional unfolding of `ssMeasure`. -/
theorem ssMeasure_def {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (p : PMF ι) (t : ι → ℝ) (a : ℝ) :
    ssMeasure p t a = (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure).map (ssCoding t a) := by
  rw [show ssMeasure p t a =
      Dynamics.bernoulliSelfSimilarMeasure (fun _ ↦ a) (fun i ↦ a * t i) (fun i ↦ (p i).toReal)
      from rfl,
    Dynamics.bernoulliSelfSimilarMeasure_def, Dynamics.bernoulliSymMeasure_def,
    pmf_toMeasure_eq_sum_dirac_discrete p]

private lemma isProbabilityMeasure_bernoulliSymMeasure_pmf {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] (p : PMF ι) :
    IsProbabilityMeasure (Dynamics.bernoulliSymMeasure fun i ↦ (p i).toReal) := by
  have _ : IsProbabilityMeasure (∑ i : ι, ENNReal.ofReal (p i).toReal • Measure.dirac i) := by
    refine ⟨?_⟩
    rw [finset_sum_measure_apply]
    simp_rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one, ENNReal.ofReal_toReal (p.apply_ne_top _)]
    exact (tsum_fintype (L := .unconditional _) p).symm.trans p.tsum_coe
  rw [Dynamics.bernoulliSymMeasure_def]
  infer_instance

/-- The homogeneous self-similar measure `ssMeasure p t a` is a Borel probability measure on `ℝ`. -/
instance isProbabilityMeasure_ssMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (p : PMF ι) (t : ι → ℝ) (a : ℝ) : IsProbabilityMeasure (ssMeasure p t a) := by
  have _ := isProbabilityMeasure_bernoulliSymMeasure_pmf p
  rw [show ssMeasure p t a =
      Dynamics.bernoulliSelfSimilarMeasure (fun _ ↦ a) (fun i ↦ a * t i) (fun i ↦ (p i).toReal)
      from rfl,
    Dynamics.bernoulliSelfSimilarMeasure_def]
  infer_instance

/-- A non-atomic homogeneous self-similar measure admits two digits with strictly ordered
translations. -/
theorem exists_lt_translations {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    {p : PMF ι} {t : ι → ℝ} {a : ℝ}
    (hno : NullSingletonClass (ssMeasure p t a)) : ∃ i₁ i₂ : ι, t i₁ < t i₂ := by
  obtain ⟨i₀, -⟩ := p.support_nonempty
  by_contra! hle
  have heq : ∀ i : ι, t i = t i₀ := fun i ↦ le_antisymm (hle i₀ i) (hle i i₀)
  let c₀ : ℝ := Dynamics.affineSimCodingMap (fun _ ↦ a) (fun i ↦ a * t i) (fun _ ↦ i₀)
  have hcod : Dynamics.affineSimCodingMap (fun _ ↦ a) (fun i ↦ a * t i) = fun _ : ℕ → ι ↦ c₀ := by
    ext ω; dsimp [c₀]; simp_rw [Dynamics.affineSimCodingMap_def, heq]
  have _ := isProbabilityMeasure_bernoulliSymMeasure_pmf p
  have hmeas : ssMeasure p t a = Measure.dirac c₀ := by
    rw [show ssMeasure p t a =
        Dynamics.bernoulliSelfSimilarMeasure (fun _ ↦ a) (fun i ↦ a * t i) (fun i ↦ (p i).toReal)
        from rfl,
      Dynamics.bernoulliSelfSimilarMeasure_def, hcod, Measure.map_const, measure_univ, one_smul]
  have h0 : (ssMeasure p t a) {c₀} = 0 := hno.measure_singleton c₀
  rw [hmeas, Measure.dirac_apply' c₀ (measurableSet_singleton c₀)] at h0
  simp at h0

/-! ### Prefix sums, word truncations, and geometric tail bounds -/

/-- Finite prefix sum `∑ n < d, t (ω n) * a ^ (n + 1)` of an infinite digit sequence `ω`. -/
public noncomputable abbrev ssPrefix {ι : Type*} (t : ι → ℝ) (a : ℝ) (d : ℕ) (ω : ℕ → ι) : ℝ :=
  Dynamics.homogCodingPrefix (fun i ↦ a * t i) a d ω

/-- Definitional unfolding of `ssPrefix`. -/
theorem ssPrefix_def {ι : Type*} (t : ι → ℝ) (a : ℝ) (d : ℕ) (ω : ℕ → ι) :
    ssPrefix t a d ω = ∑ n ∈ Finset.range d, t (ω n) * a ^ (n + 1) := by
  dsimp [ssPrefix]
  rw [Dynamics.homogCodingPrefix_def]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [pow_succ']; ring

/-- Finite coded sum `∑ j : Fin k, t (w j) * a ^ (j + 1)` of a length-`k` digit word `w`. -/
public noncomputable abbrev ssFinPrefix {ι : Type*} (t : ι → ℝ) (a : ℝ) (k : ℕ) (w : Fin k → ι) :
    ℝ :=
  Dynamics.homogFinPrefix (fun i ↦ a * t i) a k w

/-- Definitional unfolding of `ssFinPrefix`. -/
theorem ssFinPrefix_def {ι : Type*} (t : ι → ℝ) (a : ℝ) (k : ℕ) (w : Fin k → ι) :
    ssFinPrefix t a k w = ∑ j : Fin k, t (w j) * a ^ ((j : ℕ) + 1) := by
  dsimp [ssFinPrefix]
  rw [Dynamics.homogFinPrefix_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']; ring

/-- Truncated coded sum of the first `d` coordinates of a length-`k` digit word `w`. -/
public noncomputable abbrev ssFinTrunc {ι : Type*} (t : ι → ℝ) (a : ℝ) {k : ℕ} (d : ℕ)
    (w : Fin k → ι) : ℝ :=
  Dynamics.homogFinTrunc (fun i ↦ a * t i) a d w

/-- Definitional unfolding of `ssFinTrunc`. -/
theorem ssFinTrunc_def {ι : Type*} (t : ι → ℝ) (a : ℝ) {k : ℕ} (d : ℕ) (w : Fin k → ι) :
    ssFinTrunc t a d w = ∑ j : Fin k, if (j : ℕ) < d then t (w j) * a ^ ((j : ℕ) + 1) else 0 := by
  dsimp [ssFinTrunc]
  rw [Dynamics.homogFinTrunc_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> [rw [pow_succ']; rfl]
  ring

/-- Uniform geometric bound on finite prefix sums `ssPrefix t a d ω`. -/
theorem abs_ssPrefix_le {ι : Type*} [Fintype ι] (t : ι → ℝ) {a : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < 1) (d : ℕ) (ω : ℕ → ι) :
    |ssPrefix t a d ω| ≤ 1 + (∑ i : ι, |t i|) * a / (1 - a) := by
  have h := Dynamics.abs_homogCodingPrefix_le (t := fun i ↦ a * t i) ha₀ ha₁ d ω
  have hsum : (∑ i : ι, |a * t i|) / (1 - a) = (∑ i : ι, |t i|) * a / (1 - a) := by
    simp_rw [abs_mul, abs_of_pos ha₀, ← Finset.mul_sum]; ring
  linarith

/-- Uniform geometric bound on the homogeneous self-similar coding map `ssCoding t a ω`. -/
theorem abs_ssCoding_le {ι : Type*} [Fintype ι] (t : ι → ℝ) {a : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < 1) (ω : ℕ → ι) :
    |ssCoding t a ω| ≤ 1 + (∑ i : ι, |t i|) * a / (1 - a) := by
  have h := Dynamics.abs_affineSimCodingMap_const_le (t := fun i ↦ a * t i) ha₀ ha₁ ω
  have hsum : (∑ i : ι, |a * t i|) / (1 - a) = (∑ i : ι, |t i|) * a / (1 - a) := by
    simp_rw [abs_mul, abs_of_pos ha₀, ← Finset.mul_sum]; ring
  linarith

/-- Decomposition of `ssCoding t a ω` into its `d`-digit prefix and scaled `d`-shifted tail. -/
theorem ssCoding_eq_ssPrefix_add_shift {ι : Type*} [Finite ι] (t : ι → ℝ) {a : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < 1) (d : ℕ) (ω : ℕ → ι) :
    ssCoding t a ω = ssPrefix t a d ω + a ^ d * ssCoding t a (fun n ↦ ω (d + n)) := by
  simpa [Nat.add_comm] using
    Dynamics.affineSimCodingMap_const_eq_prefix_add_shift (t := fun i ↦ a * t i) ha₀ ha₁ d ω

/-- Full-length truncation `ssFinTrunc t a k w` agrees with `ssFinPrefix t a k w`. -/
theorem ssFinPrefix_eq_ssFinTrunc {ι : Type*} (t : ι → ℝ) (a : ℝ) (k : ℕ) (w : Fin k → ι) :
    ssFinPrefix t a k w = ssFinTrunc t a k w :=
  Dynamics.homogFinPrefix_eq_homogFinTrunc le_rfl w

/-- Uniform geometric bound on truncated word sums `ssFinTrunc t a d w` (`d ≤ k`). -/
theorem abs_ssFinTrunc_le {ι : Type*} [Fintype ι] (_i₀ : ι) (t : ι → ℝ) {a : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < 1) {k d : ℕ} (_hdk : d ≤ k) (w : Fin k → ι) :
    |ssFinTrunc t a d w| ≤ 1 + (∑ i : ι, |t i|) * a / (1 - a) := by
  have h := Dynamics.abs_homogFinTrunc_le (t := fun i ↦ a * t i) ha₀ ha₁ d w
  have hsum : (∑ i : ι, |a * t i|) / (1 - a) = (∑ i : ι, |t i|) * a / (1 - a) := by
    simp_rw [abs_mul, abs_of_pos ha₀, ← Finset.mul_sum]; ring
  linarith

/-- Tail estimate between `ssFinPrefix t a k w` and its `d`-digit truncation
`ssFinTrunc t a d w`. -/
theorem abs_ssFinPrefix_sub_ssFinTrunc_le {ι : Type*} [Fintype ι] (_i₀ : ι) (t : ι → ℝ)
    {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) {k d : ℕ} (_hdk : d ≤ k) (w : Fin k → ι) :
    |ssFinPrefix t a k w - ssFinTrunc t a d w| ≤
      a ^ d * (1 + (∑ i : ι, |t i|) * a / (1 - a)) := by
  have h := Dynamics.abs_homogFinPrefix_sub_homogFinTrunc_le (t := fun i ↦ a * t i) ha₀ ha₁ d w
  have hsum : (∑ i : ι, |a * t i|) * a ^ d / (1 - a) =
      a ^ d * ((∑ i : ι, |t i|) * a / (1 - a)) := by
    simp_rw [abs_mul, abs_of_pos ha₀, ← Finset.mul_sum]; ring
  have had : 0 ≤ a ^ d := pow_nonneg ha₀.le d
  nlinarith

/-! ### Prefix-tail concatenation and product measure factorization -/

/-- Concatenation of a length-`k` prefix `q.1 : Fin k → ι` and infinite tail `q.2 : ℕ → ι`. -/
public abbrev mergePrefix {ι : Type*} (k : ℕ) (q : (Fin k → ι) × (ℕ → ι)) (n : ℕ) : ι :=
  Dynamics.mergePrefix k q n

/-- Definitional unfolding of `mergePrefix`. -/
theorem mergePrefix_def {ι : Type*} (k : ℕ) (q : (Fin k → ι) × (ℕ → ι)) (n : ℕ) :
    mergePrefix k q n = if hn : n < k then q.1 ⟨n, hn⟩ else q.2 (n - k) :=
  rfl

/-- Measurability of the prefix-tail concatenation map `mergePrefix k`. -/
theorem measurable_mergePrefix {ι : Type*} [MeasurableSpace ι] (k : ℕ) :
    Measurable (mergePrefix (ι := ι) k) :=
  Dynamics.measurable_mergePrefix k

/-- Pushing forward the product of `Measure.pi` on `Fin k → ι` and `Measure.infinitePi` on `ℕ → ι`
along `mergePrefix k` recovers `Measure.infinitePi`. -/
theorem map_mergePrefix_eq_infinitePi {ι : Type*} [Finite ι] [MeasurableSpace ι]
    (p : PMF ι) (k : ℕ) :
    ((Measure.pi fun _ : Fin k ↦ p.toMeasure).prod
      (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure)).map (mergePrefix k) =
      Measure.infinitePi fun _ : ℕ ↦ p.toMeasure := by
  cases nonempty_fintype ι
  rw [← pmf_toMeasure_eq_sum_dirac p]
  exact Dynamics.map_mergePrefix_eq_bernoulliSymMeasure
    (fun _ ↦ ENNReal.toReal_nonneg) (sum_pmf_toReal p) k

/-! ### One-step digit characteristic function, separation bounds, and linearization -/

/-- One-step Fourier characteristic function `∑ i, p(i) * exp(-2π i η t(i))` of the digit law. -/
public noncomputable abbrev digitChar {ι : Type*} [Fintype ι] (p : PMF ι) (t : ι → ℝ) (η : ℝ) : ℂ :=
  Dynamics.digitChar (fun i ↦ (p i).toReal) t η

/-- Definitional unfolding of `digitChar`. -/
theorem digitChar_def {ι : Type*} [Fintype ι] (p : PMF ι) (t : ι → ℝ) (η : ℝ) :
    digitChar p t η =
      ∑ i : ι, ((p i).toReal : ℂ) * Complex.exp (-2 * Real.pi * η * t i * Complex.I) :=
  rfl

/-- The one-step digit characteristic function has modulus at most `1`. -/
theorem norm_digitChar_le_one {ι : Type*} [Fintype ι] (p : PMF ι) (t : ι → ℝ) (η : ℝ) :
    ‖digitChar p t η‖ ≤ 1 :=
  Dynamics.norm_digitChar_le_one (fun _ ↦ ENNReal.toReal_nonneg) (sum_pmf_toReal p) η

/-- Lipschitz bound for the one-step digit characteristic function `digitChar p t`. -/
theorem norm_digitChar_sub_le {ι : Type*} [Fintype ι] (p : PMF ι) (t : ι → ℝ) (η₁ η₂ : ℝ) :
    ‖digitChar p t η₁ - digitChar p t η₂‖ ≤
      2 * Real.pi * (∑ i : ι, |t i|) * |η₁ - η₂| :=
  Dynamics.norm_digitChar_sub_le (fun _ ↦ ENNReal.toReal_nonneg) (sum_pmf_toReal p) η₁ η₂

private lemma ssCoding_mergePrefix {ι : Type*} [Finite ι] (t : ι → ℝ) {a : ℝ} (ha : |a| < 1)
    (k : ℕ) (w : Fin k → ι) (ω : ℕ → ι) :
    ssCoding t a (mergePrefix k (w, ω)) = ssFinPrefix t a k w + a ^ k * ssCoding t a ω := by
  rw [ssCoding_def, ← (summable_ssCoding t ha _).sum_add_tsum_nat_add k, ssFinPrefix_def,
    ← Fin.sum_univ_eq_sum_range, ssCoding_def, ← tsum_mul_left]
  dsimp [mergePrefix]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j _ ↦ by rw [Dynamics.mergePrefix_apply_lt k (w, ω) j.isLt])
    (tsum_congr fun n ↦ ?_)
  rw [Dynamics.mergePrefix_apply_ge k (w, ω) (Nat.le_add_left k n), Nat.add_sub_cancel,
    show n + k + 1 = k + (n + 1) by omega, pow_add]
  ring

private lemma norm_fourierStieltjes_ssMeasure_le_prod_nonpos {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] (p : PMF ι) (t : ι → ℝ) {a : ℝ}
    (ha : |a| < 1) (s : Finset ℕ) (ξ : ℝ) :
    ‖fourierStieltjes (ssMeasure p t a) ξ‖ ≤
      ∏ n ∈ s, ‖digitChar p t (a ^ (n + 1) * ξ)‖ := by
  classical
  let k : ℕ := s.sup id + 1
  let μ_k : Measure (Fin k → ι) := Measure.pi fun _ : Fin k ↦ p.toMeasure
  let ν : Measure (ℕ → ι) := Measure.infinitePi fun _ : ℕ ↦ p.toMeasure
  have hcod : Measurable (ssCoding t a) := measurable_ssCoding t ha
  have hmrg : Measurable (mergePrefix (ι := ι) k) := measurable_mergePrefix k
  have hcont : Continuous fun y : ℝ ↦ Complex.exp (-2 * Real.pi * ξ * y * Complex.I) := by
    fun_prop
  have hmE : AEStronglyMeasurable
      (fun ω₀ : ℕ → ι ↦ Complex.exp (-2 * Real.pi * ξ * ssCoding t a ω₀ * Complex.I))
      ((μ_k.prod ν).map (mergePrefix k)) :=
    hcont.aestronglyMeasurable.comp_measurable hcod
  rw [ssMeasure_def, fourierStieltjes_map ν hcod.aemeasurable ξ,
    show ν = (μ_k.prod ν).map (mergePrefix k) from (map_mergePrefix_eq_infinitePi p k).symm,
    integral_map hmrg.aemeasurable hmE]
  have hint : Integrable (fun q : (Fin k → ι) × (ℕ → ι) ↦
      Complex.exp (-2 * Real.pi * ξ * ssCoding t a (mergePrefix k q) * Complex.I))
      (μ_k.prod ν) := by
    refine Integrable.of_bound (hcont.aestronglyMeasurable.comp_measurable
      (hcod.comp hmrg)) 1 (Filter.Eventually.of_forall fun q ↦ ?_)
    rw [show (-2 : ℂ) * Real.pi * ξ * ssCoding t a (mergePrefix k q) * Complex.I =
      ((-2 * Real.pi * ξ * ssCoding t a (mergePrefix k q) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [integral_prod _ hint]
  have hsplit : ∀ (w : Fin k → ι) (ω : ℕ → ι),
      Complex.exp (-2 * Real.pi * ξ * ssCoding t a (mergePrefix k (w, ω)) * Complex.I) =
      Complex.exp (-2 * Real.pi * ξ * ssFinPrefix t a k w * Complex.I) *
      Complex.exp (-2 * Real.pi * (a ^ k * ξ) * ssCoding t a ω * Complex.I) := by
    intro w ω
    rw [ssCoding_mergePrefix t ha k w ω, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [hsplit, integral_const_mul, integral_mul_const]
  rw [norm_mul]
  have htail : ‖∫ ω : ℕ → ι,
      Complex.exp (-2 * Real.pi * (a ^ k * ξ) * ssCoding t a ω * Complex.I) ∂ν‖ ≤ 1 := by
    have _ : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
    have hle : ∀ᵐ ω : ℕ → ι ∂ν,
        ‖Complex.exp (-2 * Real.pi * (a ^ k * ξ) * ssCoding t a ω * Complex.I)‖ ≤ (1 : ℝ) := by
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      rw [show (-2 : ℂ) * Real.pi * (a ^ k * ξ) * ssCoding t a ω * Complex.I =
        ((-2 * Real.pi * (a ^ k * ξ) * ssCoding t a ω : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    simpa [probReal_univ] using norm_integral_le_of_norm_le_const hle
  have hhead : (∫ w : Fin k → ι,
      Complex.exp (-2 * Real.pi * ξ * ssFinPrefix t a k w * Complex.I) ∂μ_k) =
      ∏ n ∈ Finset.range k, digitChar p t (a ^ (n + 1) * ξ) := by
    have hexp : ∀ w : Fin k → ι,
        Complex.exp (-2 * Real.pi * ξ * ssFinPrefix t a k w * Complex.I) =
        ∏ j : Fin k, Complex.exp (-2 * Real.pi * ((a ^ ((j : ℕ) + 1) * ξ : ℝ) : ℂ) *
          t (w j) * Complex.I) := by
      intro w
      rw [ssFinPrefix_def, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, ← Complex.exp_sum]
      exact congrArg Complex.exp (Finset.sum_congr rfl fun j _ ↦ by push_cast; ring)
    simp_rw [hexp]
    rw [integral_fintype_prod_eq_prod (fun (j : Fin k) (x : ι) ↦
      Complex.exp (-2 * Real.pi * ((a ^ ((j : ℕ) + 1) * ξ : ℝ) : ℂ) * t x * Complex.I)),
      ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [integral_fintype Integrable.of_finite, digitChar_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.real, p.toMeasure_apply_singleton i (measurableSet_singleton i), Complex.real_smul]
  rw [hhead, norm_prod]
  have hsub : s ⊆ Finset.range k := fun n hn ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  have hdiff_le : (∏ n ∈ Finset.range k \ s, ‖digitChar p t (a ^ (n + 1) * ξ)‖) ≤ 1 := by
    induction (Finset.range k \ s) using Finset.induction_on with
    | empty => simp
    | insert n u hn ih =>
      rw [Finset.prod_insert hn]
      exact (mul_le_mul_of_nonneg_right (norm_digitChar_le_one p t _)
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans ((one_mul _).trans_le ih)
  have hrange : (∏ n ∈ Finset.range k, ‖digitChar p t (a ^ (n + 1) * ξ)‖) ≤
      ∏ n ∈ s, ‖digitChar p t (a ^ (n + 1) * ξ)‖ := by
    rw [← Finset.prod_sdiff hsub]
    exact (mul_le_mul_of_nonneg_right hdiff_le
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq (one_mul _)
  exact (mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) htail).trans hrange

/-- The modulus of the Fourier–Stieltjes transform of `ssMeasure p t a` is bounded above by the
product of `‖digitChar p t (a ^ (n + 1) * ξ)‖` over any finite coordinate set `s`. -/
theorem norm_fourierStieltjes_ssMeasure_le_prod {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (p : PMF ι) (t : ι → ℝ) {a : ℝ} (ha : |a| < 1)
    (s : Finset ℕ) (ξ : ℝ) :
    ‖fourierStieltjes (ssMeasure p t a) ξ‖ ≤
      ∏ n ∈ s, ‖digitChar p t (a ^ (n + 1) * ξ)‖ := by
  rcases lt_or_ge 0 a with ha₀ | _
  · have h := Dynamics.norm_realMeasureFourier_bernoulliSelfSimilarMeasure_le_prod
      (t := fun i ↦ a * t i) (fun _ ↦ ENNReal.toReal_nonneg) (sum_pmf_toReal p)
      ha₀ (abs_lt.mp ha).2 s ξ
    refine h.trans_eq (Finset.prod_congr rfl fun n _ ↦ congrArg norm ?_)
    rw [Dynamics.digitChar_def, digitChar_def]
    exact Finset.sum_congr rfl fun i _ ↦ by congr 2; push_cast; rw [pow_succ']; ring
  · exact norm_fourierStieltjes_ssMeasure_le_prod_nonpos p t ha s ξ

/-- If `2 * δ₀ ≤ |v₂ - v₁| ≤ 1 - 2 * δ₀`, then at least one of `v₁, v₂` lies at distance at least
`δ₀` from `ℤ`. -/
theorem distInt_either_ge {v₁ v₂ δ₀ : ℝ}
    (hlo : 2 * δ₀ ≤ |v₂ - v₁|) (hhi : |v₂ - v₁| ≤ 1 - 2 * δ₀) :
    δ₀ ≤ Real.distInt v₁ ∨ δ₀ ≤ Real.distInt v₂ :=
  Dynamics.distInt_either_ge hlo hhi

/-- Quantitative cancellation bound on `‖digitChar p t η‖` whenever `η * (t i₂ - t i₁)` is
separated from `ℤ` by at least `δ₀ > 0`. -/
theorem norm_digitChar_le_of_distInt {ι : Type*} [Fintype ι] (p : PMF ι) (t : ι → ℝ)
    {i₁ i₂ : ι} (hi₁₂ : i₁ ≠ i₂) {δ₀ η : ℝ} (hδ₀ : 0 < δ₀)
    (hdist : δ₀ ≤ Real.distInt (η * (t i₂ - t i₁))) :
    ‖digitChar p t η‖ ≤
      1 - 2 * (min (p i₁).toReal (p i₂).toReal) ^ 2 * Real.sin (Real.pi * δ₀) ^ 2 :=
  Dynamics.norm_digitChar_le_of_distInt (fun _ ↦ ENNReal.toReal_nonneg) (sum_pmf_toReal p)
    hi₁₂ hδ₀ hdist

/-- Multiscale $C^2$ linearization estimate for the Fourier–Stieltjes transform of the pushforward
`(ssMeasure p t a).map F` at scale `k`. -/
theorem fourierStieltjes_map_linearization {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (p : PMF ι) (t : ι → ℝ) {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    {F : ℝ → ℝ} (hDiffF : Differentiable ℝ F) (hDiffF' : Differentiable ℝ (deriv F))
    {M C₂ : ℝ} (hM : M = 1 + (∑ i : ι, |t i|) * a / (1 - a)) (hC₂ : 0 ≤ C₂)
    (hF''_le : ∀ z ∈ Set.Icc (-2 * M) (2 * M), |deriv (deriv F) z| ≤ C₂)
    (u : ℝ) (k : ℕ) :
    ‖fourierStieltjes ((ssMeasure p t a).map F) u‖ ≤
      (∫ w : Fin k → ι,
        ‖fourierStieltjes (ssMeasure p t a) (u * a ^ k * deriv F (ssFinPrefix t a k w))‖
        ∂Measure.pi (fun _ : Fin k ↦ p.toMeasure)) +
      2 * Real.pi * |u| * C₂ * M ^ 2 * a ^ (2 * k) := by
  have hM' : M = 1 + (∑ i : ι, |a * t i|) / (1 - a) := by
    rw [hM]; simp_rw [abs_mul, abs_of_pos ha₀, ← Finset.mul_sum]; ring
  have h := Dynamics.norm_realMeasureFourier_map_bernoulliSelfSimilarMeasure_linearization
    (t := fun i ↦ a * t i) (fun _ ↦ ENNReal.toReal_nonneg) (sum_pmf_toReal p)
    ha₀ ha₁ hDiffF hDiffF' hM' hC₂ hF''_le k u
  rwa [pmf_toMeasure_eq_sum_dirac p] at h

end Papers.arxiv_2610_21899
