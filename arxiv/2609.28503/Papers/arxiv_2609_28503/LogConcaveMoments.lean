module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ru Pei, "Uniform displacement bounds
   and Gibbs limits for periodic one-dimensional Riesz gases", arXiv:2609.28503 (v1),
   https://arxiv.org/abs/2609.28503. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.IsotropicConvex.LogConcaveMarginals
public import PaperLib.InformationTheory.Renyi.LogConcave
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

/-!
# One-Dimensional Log-Concave Survival, Moment, and Tail Bounds

Formalization (under standard Lean axioms) of the one-dimensional log-concave probability
estimates used in `arXiv:2609.28503v1`:

1. **Structural dichotomy & survival submultiplicativity** (`isLogConcaveMeasure_real_cases`,
   `logConcave_survival_mul_le`): for a log-concave probability measure $\nu$ supported on
   $[0, \infty)$, the survival function $S(t) = \nu((t, \infty))$ satisfies
   $S(x + y) \le S(x)\,S(y)$ for all $x, y \ge 0$, proved directly in the point-mass case and via
   the one-dimensional Prékopa–Leindler inequality in the density case.
2. **Nonnegative arc moment bounds** (`logConcave_nonneg_moments`): if $\nu$ is supported on
   $[0, \infty)$ with mean $\int x\,d\nu = k$, then $\int x^2\,d\nu \le 2 k^2$ and
   $\int |x|^{2 - a}\,d\nu \le 2^{(2 - a)/2} k^{2 - a}$ for $0 < a < 1$.
3. **Exponential displacement tail & MGF bound** (`logConcave_exp_tail_and_mgf`): if $\nu$ has
   mean $0$ and second moment at most $\sigma^2$ ($\sigma > 0$), then
   $\nu\{|x| > t\} \le 2 e^{-\kappa t / \sigma}$ for all $t \ge 0$ and
   $\int e^{\kappa |x| / (2 \sigma)}\,d\nu \le 3$ with $\kappa = (\log 3) / 4$.
4. **Weak limit atomlessness at zero** (`weakLimit_logConcave_no_atom_zero`): any weak limit
   $\nu$ of one-dimensional log-concave probability measures supported on $[0, \infty)$ with unit
   mean and bounded second moment satisfies $\nu(\{0\}) = 0$ and $\nu((0, \infty)) = 1$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2609_28503

/-! ### 1. Exponential Tail Rate Constant -/

/-- The exponential tail rate constant $\kappa = (\log 3) / 4$. -/
def expTailRate : ℝ := Real.log 3 / 4

/-- `expTailRate` is strictly positive. -/
theorem expTailRate_pos : 0 < expTailRate :=
  div_pos (Real.log_pos (by norm_num)) (by norm_num)

/-! ### 2. 1D Log-Concave Dichotomy and Survival Function Submultiplicativity -/

/-- Every one-dimensional log-concave probability measure `ν` on `ℝ` is either a Dirac mass
`Measure.dirac c` for some `c : ℝ`, or has a real-valued log-concave probability density `f`
with respect to Lebesgue measure. -/
theorem isLogConcaveMeasure_real_cases {ν : Measure ℝ}
    (hν : MeasureTheory.IsLogConcaveMeasure ν) :
    (∃ c : ℝ, ν = Measure.dirac c) ∨
      ∃ f : ℝ → ℝ, MeasureTheory.IsLogConcaveDensity f ∧
        ν = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) :=
  Or.inr ((MeasureTheory.isLogConcaveMeasure_iff_exists_isLogConcaveDensity ν).mp hν)

private lemma dirac_survival_mul_le {c x y : ℝ}
    (h0 : (Measure.dirac c) (Iio 0) = 0) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Measure.dirac c).real (Ioi (x + y)) ≤
      (Measure.dirac c).real (Ioi x) * (Measure.dirac c).real (Ioi y) := by
  have hc : 0 ≤ c := by
    by_contra hlt
    push Not at hlt
    have h1 : (Measure.dirac c) (Iio 0) = 1 := by simp [hlt]
    rw [h0] at h1
    exact zero_ne_one h1
  by_cases hxy : x + y < c
  · have hx' : x < c := by linarith
    have hy' : y < c := by linarith
    simp [measureReal_def, hxy, hx', hy']
  · have hlhs : (Measure.dirac c).real (Ioi (x + y)) = 0 := by
      simp [measureReal_def, hxy]
    rw [hlhs]
    exact mul_nonneg measureReal_nonneg measureReal_nonneg

private lemma isLogConcaveMeasure_singleton_zero {ν : Measure ℝ}
    (hν : MeasureTheory.IsLogConcaveMeasure ν) (a : ℝ) : ν {a} = 0 := by
  obtain ⟨_, f, _, _, rfl⟩ := hν
  rw [withDensity_apply f (measurableSet_singleton a),
    Measure.restrict_eq_zero.mpr (measure_singleton a), lintegral_zero_measure]

private lemma isLogConcaveMeasure_Ioi_zero_eq_one {ν : Measure ℝ}
    (hν : MeasureTheory.IsLogConcaveMeasure ν) (hν0 : ν (Iio 0) = 0) :
    ν (Ioi 0) = 1 := by
  have hprob := hν.isProbabilityMeasure
  have hIic : ν (Iic 0) = 0 := by
    rw [← Iio_union_right]
    exact measure_union_null hν0 (isLogConcaveMeasure_singleton_zero hν 0)
  have huniv : ν (Iic 0) + ν (Ioi 0) = 1 := by
    rw [← measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
      Iic_union_Ioi, hprob.measure_univ]
  rw [hIic, zero_add] at huniv
  exact huniv

private lemma isLogConcaveMeasure_survival_logConcave {ν : Measure ℝ}
    (hν : MeasureTheory.IsLogConcaveMeasure ν) :
    TauCeti.LogConcave (fun t : ℝ ↦ ν (Ioi t)) := by
  obtain ⟨φ, hφ, hν_eq⟩ :=
    (MeasureTheory.isLogConcaveMeasure_iff_exists_isLogConcaveDensity ν).mp hν
  let ψ : ℝ → ℝ := (interior (Function.support φ)).indicator φ
  let g : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (ψ u)
  have hg_meas : Measurable g := hφ.measurable_indicator_interior_support.ennreal_ofReal
  have hg_lc : TauCeti.LogConcave g := hφ.logConcave_indicator_interior_support
  have hνg : ν = volume.withDensity g := hν_eq.trans (withDensity_congr_ae
    (hφ.indicator_interior_support_ae_eq.symm.mono fun u hu ↦ congrArg ENNReal.ofReal hu))
  have hS_eq (t : ℝ) : ν (Ioi t) = ∫⁻ u, (Ioi t).indicator g u := by
    rw [hνg, withDensity_apply g measurableSet_Ioi, lintegral_indicator measurableSet_Ioi]
  refine TauCeti.logConcave_def.mpr fun t₁ t₂ a b ha hb hab ↦ ?_
  rcases ha.eq_or_lt with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · obtain rfl : a = 1 := by linarith
    simp
  obtain rfl : a = 1 - b := by linarith
  rw [hS_eq t₁, hS_eq t₂, hS_eq ((1 - b) • t₁ + b • t₂)]
  have hPL := TauCeti.Real.hasPrekopaLeindler_volume hb_pos.le (by linarith : b ≤ 1)
  rw [MeasureTheory.Measure.hasPrekopaLeindler_def] at hPL
  refine hPL
    (hg_meas.indicator measurableSet_Ioi) (hg_meas.indicator measurableSet_Ioi)
    (hg_meas.indicator measurableSet_Ioi) fun u₁ u₂ ↦ ?_
  by_cases hu₁ : u₁ ∈ Ioi t₁
  · by_cases hu₂ : u₂ ∈ Ioi t₂
    · have hu12 : (1 - b) • u₁ + b • u₂ ∈ Ioi ((1 - b) • t₁ + b • t₂) := by
        simp only [mem_Ioi, smul_eq_mul] at hu₁ hu₂ ⊢
        nlinarith
      rw [indicator_of_mem hu₁, indicator_of_mem hu₂, indicator_of_mem hu12]
      simpa only [smul_eq_mul] using
        hg_lc.rpow_mul_rpow_le (x := u₁) (y := u₂) ha_pos.le hb_pos.le hab
    · rw [indicator_of_notMem hu₂]
      simp only [ENNReal.zero_rpow_of_pos hb_pos, mul_zero]
      exact zero_le
  · rw [indicator_of_notMem hu₁]
    simp only [ENNReal.zero_rpow_of_pos ha_pos, zero_mul]
    exact zero_le

/-- For a one-dimensional log-concave probability measure `ν` on `ℝ` with `ν (Iio 0) = 0`, the
survival function `t ↦ ν.real (Ioi t)` is submultiplicative on `[0, ∞)`:
`ν.real (Ioi (x + y)) ≤ ν.real (Ioi x) * ν.real (Ioi y)` for all `x, y ≥ 0`. -/
theorem logConcave_survival_mul_le {ν : Measure ℝ}
    (hν : MeasureTheory.IsLogConcaveMeasure ν) (hν0 : ν (Iio 0) = 0)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ν.real (Ioi (x + y)) ≤ ν.real (Ioi x) * ν.real (Ioi y) := by
  have hprob := hν.isProbabilityMeasure
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [zero_add, measureReal_def, measureReal_def, isLogConcaveMeasure_Ioi_zero_eq_one hν hν0,
      ENNReal.toReal_one, one_mul]
  rcases hy.eq_or_lt with rfl | hy_pos
  · rw [add_zero, measureReal_def, measureReal_def, isLogConcaveMeasure_Ioi_zero_eq_one hν hν0,
      ENNReal.toReal_one, mul_one]
  have hxy_pos : 0 < x + y := by linarith
  let θ : ℝ := y / (x + y)
  have hθ0 : 0 ≤ θ := div_nonneg hy_pos.le hxy_pos.le
  have h1θ : 0 ≤ 1 - θ := by
    have : θ ≤ 1 := (div_le_one hxy_pos).mpr (by linarith)
    linarith
  have hcomb1 : (1 - θ) • (x + y) + θ • (0 : ℝ) = x := by
    simp only [smul_eq_mul, mul_zero, add_zero, θ]
    field_simp [hxy_pos.ne']
    ring
  have hcomb2 : θ • (x + y) + (1 - θ) • (0 : ℝ) = y := by
    simp only [smul_eq_mul, mul_zero, add_zero, θ]
    field_simp [hxy_pos.ne']
  have hSlc := isLogConcaveMeasure_survival_logConcave hν
  have h1 := hSlc.rpow_mul_rpow_le (x := x + y) (y := 0) h1θ hθ0 (sub_add_cancel 1 θ)
  have h2 := hSlc.rpow_mul_rpow_le (x := x + y) (y := 0) hθ0 h1θ (add_sub_cancel θ 1)
  rw [hcomb1] at h1
  rw [hcomb2] at h2
  have hprod : ν (Ioi (x + y)) * ν (Ioi 0) ≤ ν (Ioi x) * ν (Ioi y) := by
    calc ν (Ioi (x + y)) * ν (Ioi 0)
        = (ν (Ioi (x + y)) ^ (1 - θ) * ν (Ioi 0) ^ θ) *
            (ν (Ioi (x + y)) ^ θ * ν (Ioi 0) ^ (1 - θ)) := by
          rw [mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ h1θ hθ0,
            ← ENNReal.rpow_add_of_nonneg _ _ hθ0 h1θ, sub_add_cancel, add_sub_cancel,
            ENNReal.rpow_one, ENNReal.rpow_one]
      _ ≤ ν (Ioi x) * ν (Ioi y) := mul_le_mul' h1 h2
  rw [isLogConcaveMeasure_Ioi_zero_eq_one hν hν0, mul_one] at hprod
  simp only [measureReal_def]
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top ν _) (measure_ne_top ν _)) hprod

/-! ### 3. Layer-Cake Identities and Nonnegative Arc Moments (`\eqref{eq:arc-moments}`) -/

private lemma measurable_survival_real (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Measurable fun t : ℝ ↦ ν.real (Ioi t) :=
  Antitone.measurable fun _ _ h ↦ measureReal_mono (Ioi_subset_Ioi h) (measure_ne_top ν _)

private lemma ae_nonneg_of_Iio_zero {ν : Measure ℝ} (hν0 : ν (Iio 0) = 0) :
    ∀ᵐ x ∂ν, 0 ≤ x := by
  change ν {a : ℝ | ¬ 0 ≤ a} = 0
  rw [show {a : ℝ | ¬ 0 ≤ a} = Iio 0 by ext x; simp [not_le]]
  exact hν0

private lemma layerCake_Ioi_first_moment {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Iio 0) = 0) (hint1 : Integrable (id : ℝ → ℝ) ν) :
    IntegrableOn (fun t : ℝ ↦ ν.real (Ioi t)) (Ioi 0) volume ∧
      ∫ t in Ioi (0 : ℝ), ν.real (Ioi t) = ∫ x, x ∂ν := by
  let S : ℝ → ℝ := fun t ↦ ν.real (Ioi t)
  have hS_meas : Measurable S := measurable_survival_real ν
  have hS_nn : ∀ t, 0 ≤ S t := fun _ ↦ measureReal_nonneg
  have hae_nn : ∀ᵐ x ∂ν, 0 ≤ x := ae_nonneg_of_Iio_zero hν0
  let μI : Measure ℝ := volume.restrict (Ioi 0)
  have hprod_meas :
      Measurable (fun p : ℝ × ℝ ↦ (Ioi p.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1) :=
    measurable_const.indicator (measurableSet_lt measurable_snd measurable_fst)
  have hton := lintegral_prod (μ := ν) (ν := μI)
    (fun p : ℝ × ℝ ↦ (Ioi p.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1) hprod_meas.aemeasurable
  have hton_symm := lintegral_prod_symm (μ := ν) (ν := μI)
    (fun p : ℝ × ℝ ↦ (Ioi p.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1) hprod_meas.aemeasurable
  have hleft : (∫⁻ p : ℝ × ℝ, (Ioi p.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 ∂(ν.prod μI)) =
      ENNReal.ofReal (∫ x, x ∂ν) := by
    change (∫⁻ p : ℝ × ℝ, (Ioi p.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 ∂(ν.prod μI)) =
      ENNReal.ofReal (∫ x, id x ∂ν)
    rw [hton, ofReal_integral_eq_lintegral_ofReal hint1 hae_nn]
    refine lintegral_congr_ae (hae_nn.mono fun x _ ↦ ?_)
    have hIoo_meas : MeasurableSet (Ioo (0 : ℝ) x) := measurableSet_Ioo
    have hslice : (∫⁻ t : ℝ, (Ioi t).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μI) =
        ∫⁻ t in Ioo (0 : ℝ) x, (1 : ℝ≥0∞) := by
      dsimp only [μI]
      have heq : (∫⁻ t in Ioi (0 : ℝ), (Ioi t).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) =
          ∫⁻ t in Ioi (0 : ℝ), (Ioo (0 : ℝ) x).indicator (fun _ ↦ (1 : ℝ≥0∞)) t := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        by_cases htx : t < x
        · simp [mem_Ioi.mp ht, htx]
        · simp [mem_Ioi.mp ht, htx]
      rw [heq, lintegral_indicator hIoo_meas, Measure.restrict_restrict hIoo_meas,
        inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
    dsimp only
    rw [hslice, setLIntegral_const, Real.volume_Ioo, sub_zero, one_mul]
    rfl
  have hright : (∫⁻ p : ℝ × ℝ, (Ioi p.2).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 ∂(ν.prod μI)) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (S t) := by
    rw [hton_symm]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hind : (fun x : ℝ ↦ (Ioi t).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) =
        (Ioi t).indicator (1 : ℝ → ℝ≥0∞) := rfl
    dsimp only [S]
    rw [hind, lintegral_indicator_one measurableSet_Ioi, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top ν _)]
  have hlint_eq : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (S t)) = ENNReal.ofReal (∫ x, x ∂ν) :=
    hright.symm.trans hleft
  have hS_int : IntegrableOn S (Ioi 0) volume := by
    refine ⟨hS_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hS_nn), hlint_eq]
    exact ENNReal.ofReal_lt_top
  have hS_val : ∫ t in Ioi (0 : ℝ), S t = ∫ x, x ∂ν := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hS_int (Eventually.of_forall hS_nn)
    rw [hlint_eq] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi fun t _ ↦ hS_nn t)
      (integral_nonneg_of_ae hae_nn)).mp h1
  exact ⟨hS_int, hS_val⟩

private lemma layerCake_Ioi_second_moment {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Iio 0) = 0) (hint2 : Integrable (fun x : ℝ ↦ x ^ 2) ν) :
    IntegrableOn (fun t : ℝ ↦ t * ν.real (Ioi t)) (Ioi 0) volume ∧
      ∫ t in Ioi (0 : ℝ), t * ν.real (Ioi t) = (∫ x, x ^ 2 ∂ν) / 2 := by
  let S : ℝ → ℝ := fun t ↦ ν.real (Ioi t)
  have hS_meas : Measurable S := measurable_survival_real ν
  have hS_nn : ∀ t, 0 ≤ S t := fun _ ↦ measureReal_nonneg
  have hae_nn : ∀ᵐ x ∂ν, 0 ≤ x := ae_nonneg_of_Iio_zero hν0
  let μI : Measure ℝ := volume.restrict (Ioi 0)
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ (Ioi p.2).indicator (fun _ ↦ ENNReal.ofReal p.2) p.1
  have hF_meas : Measurable F :=
    (ENNReal.measurable_ofReal.comp measurable_snd).indicator
      (measurableSet_lt measurable_snd measurable_fst)
  have hton := lintegral_prod (μ := ν) (ν := μI) F hF_meas.aemeasurable
  have hton_symm := lintegral_prod_symm (μ := ν) (ν := μI) F hF_meas.aemeasurable
  have hleft : (∫⁻ p : ℝ × ℝ, F p ∂(ν.prod μI)) = ENNReal.ofReal ((∫ x, x ^ 2 ∂ν) / 2) := by
    rw [hton, ← integral_div, ofReal_integral_eq_lintegral_ofReal (hint2.div_const 2)
      (Eventually.of_forall fun x ↦ div_nonneg (sq_nonneg x) zero_le_two)]
    refine lintegral_congr_ae (hae_nn.mono fun x hx ↦ ?_)
    have hIoo_meas : MeasurableSet (Ioo (0 : ℝ) x) := measurableSet_Ioo
    have hint_id : IntegrableOn (fun t : ℝ ↦ t) (Ioo (0 : ℝ) x) volume :=
      ((continuous_id (X := ℝ)).intervalIntegrable 0 x).1.mono_set Set.Ioo_subset_Ioc_self
    have hslice : (∫⁻ t : ℝ, F (x, t) ∂μI) = ∫⁻ t in Ioo (0 : ℝ) x, ENNReal.ofReal t := by
      dsimp only [μI]
      have heq : (∫⁻ t in Ioi (0 : ℝ), F (x, t)) =
          ∫⁻ t in Ioi (0 : ℝ), (Ioo (0 : ℝ) x).indicator ENNReal.ofReal t := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        by_cases htx : t < x
        · simp [F, mem_Ioi.mp ht, htx]
        · simp [F, mem_Ioi.mp ht, htx]
      rw [heq, lintegral_indicator hIoo_meas, Measure.restrict_restrict hIoo_meas,
        inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
    dsimp only
    rw [hslice, ← ofReal_integral_eq_lintegral_ofReal hint_id
      (ae_restrict_of_forall_mem hIoo_meas fun _ ht ↦ ht.1.le),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx, integral_id]
    simp
  have hright : (∫⁻ p : ℝ × ℝ, F p ∂(ν.prod μI)) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t * S t) := by
    rw [hton_symm]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have hind : (fun x : ℝ ↦ F (x, t)) = (Ioi t).indicator (fun _ ↦ ENNReal.ofReal t) := rfl
    dsimp only [S]
    rw [hind, lintegral_indicator_const measurableSet_Ioi, ENNReal.ofReal_mul ht_pos.le,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν _), mul_comm]
  have hlint_eq : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t * S t)) =
      ENNReal.ofReal ((∫ x, x ^ 2 ∂ν) / 2) := hright.symm.trans hleft
  have htS_nn : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ t * S t :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      mul_nonneg (mem_Ioi.mp ht).le (hS_nn t)
  have htS_int : IntegrableOn (fun t : ℝ ↦ t * S t) (Ioi 0) volume := by
    refine ⟨(measurable_id.mul hS_meas).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal htS_nn, hlint_eq]
    exact ENNReal.ofReal_lt_top
  have htS_val : ∫ t in Ioi (0 : ℝ), t * S t = (∫ x, x ^ 2 ∂ν) / 2 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal htS_int htS_nn
    rw [hlint_eq] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ mul_nonneg (mem_Ioi.mp ht).le (hS_nn t))
      (div_nonneg (integral_nonneg fun x ↦ sq_nonneg x) zero_le_two)).mp h1
  exact ⟨htS_int, htS_val⟩

private lemma double_integral_survival_add {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hS_int : IntegrableOn (fun t : ℝ ↦ ν.real (Ioi t)) (Ioi 0) volume)
    (htS_int : IntegrableOn (fun t : ℝ ↦ t * ν.real (Ioi t)) (Ioi 0) volume) :
    ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), ν.real (Ioi (u + v)) =
      ∫ t in Ioi (0 : ℝ), t * ν.real (Ioi t) := by
  let S : ℝ → ℝ := fun t ↦ ν.real (Ioi t)
  have hS_meas : Measurable S := measurable_survival_real ν
  have hS_nn : ∀ t, 0 ≤ S t := fun _ ↦ measureReal_nonneg
  have hinner (u : ℝ) : (∫ v in Ioi (0 : ℝ), S (u + v)) = ∫ t in Ioi u, S t := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_left_eq_self (fun t ↦ (Ioi u).indicator S t) u]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    by_cases hv : 0 < v
    · have huv : u < u + v := by linarith
      simp [hv, huv]
    · have huv : ¬ (u < u + v) := by linarith
      simp [hv, huv]
  change (∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), S (u + v)) = ∫ t in Ioi (0 : ℝ), t * S t
  simp_rw [hinner]
  let μI : Measure ℝ := volume.restrict (Ioi 0)
  let G : ℝ × ℝ → ℝ≥0∞ := fun p ↦ (Ioi p.1).indicator (fun t ↦ ENNReal.ofReal (S t)) p.2
  have hG_meas : Measurable G :=
    (ENNReal.measurable_ofReal.comp (hS_meas.comp measurable_snd)).indicator
      (measurableSet_lt measurable_fst measurable_snd)
  have hton := lintegral_prod (μ := μI) (ν := μI) G hG_meas.aemeasurable
  have hton_symm := lintegral_prod_symm (μ := μI) (ν := μI) G hG_meas.aemeasurable
  have hG_left : (∫⁻ p : ℝ × ℝ, G p ∂(μI.prod μI)) =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (∫ t in Ioi u, S t) := by
    rw [hton]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu_pos : 0 < u := mem_Ioi.mp hu
    have hSu_int : IntegrableOn S (Ioi u) volume := hS_int.mono_set (Ioi_subset_Ioi hu_pos.le)
    have hIoi_u : MeasurableSet (Ioi u) := measurableSet_Ioi
    rw [ofReal_integral_eq_lintegral_ofReal hSu_int (Eventually.of_forall hS_nn),
      ← lintegral_indicator hIoi_u, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t ↦ ?_
    by_cases hut : u < t
    · simp [G, hut, lt_trans hu_pos hut]
    · simp [G, hut]
  have hG_right : (∫⁻ p : ℝ × ℝ, G p ∂(μI.prod μI)) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t * S t) := by
    rw [hton_symm]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have hIoo_meas : MeasurableSet (Ioo (0 : ℝ) t) := measurableSet_Ioo
    have hslice : (∫⁻ u : ℝ, G (u, t) ∂μI) = ∫⁻ u in Ioo (0 : ℝ) t, ENNReal.ofReal (S t) := by
      dsimp only [μI]
      have heq : (∫⁻ u in Ioi (0 : ℝ), G (u, t)) =
          ∫⁻ u in Ioi (0 : ℝ), (Ioo (0 : ℝ) t).indicator (fun _ ↦ ENNReal.ofReal (S t)) u := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
        by_cases hut : u < t
        · simp [G, mem_Ioi.mp hu, hut]
        · simp [G, mem_Ioi.mp hu, hut]
      rw [heq, lintegral_indicator hIoo_meas, Measure.restrict_restrict hIoo_meas,
        inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
    dsimp only [S]
    rw [hslice, setLIntegral_const, Real.volume_Ioo, sub_zero,
      mul_comm, ← ENNReal.ofReal_mul ht_pos.le]
  have hlint_eq : (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (∫ t in Ioi u, S t)) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t * S t) := hG_left.symm.trans hG_right
  let F_out : ℝ → ℝ := fun u ↦ ∫ t in Ioi u, (Ioi (0 : ℝ)).indicator S t
  have hF_int_all : Integrable ((Ioi (0 : ℝ)).indicator S) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hS_int
  have hF_nn_all : ∀ t : ℝ, 0 ≤ (Ioi (0 : ℝ)).indicator S t := fun t ↦
    indicator_nonneg (fun y _ ↦ hS_nn y) t
  have hF_meas : Measurable F_out := Antitone.measurable fun u₁ u₂ hu ↦
    setIntegral_mono_set hF_int_all.integrableOn (Eventually.of_forall hF_nn_all)
      (Eventually.of_forall (Ioi_subset_Ioi hu))
  have hF_eq : ∀ u ∈ Ioi (0 : ℝ), F_out u = ∫ t in Ioi u, S t := fun u hu ↦ by
    dsimp only [F_out]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    exact indicator_of_mem (lt_trans (mem_Ioi.mp hu) (mem_Ioi.mp ht)) S
  have hF_nn : ∀ u : ℝ, 0 ≤ F_out u := fun u ↦
    setIntegral_nonneg measurableSet_Ioi fun t _ ↦ hF_nn_all t
  have hlint_eq' : (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (F_out u)) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t * S t) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ congrArg ENNReal.ofReal (hF_eq u hu)]
    exact hlint_eq
  have htS_nn : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ t * S t :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ mul_nonneg (mem_Ioi.mp ht).le (hS_nn t)
  have hF_int : IntegrableOn F_out (Ioi 0) volume := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hF_nn), hlint_eq',
      ← ofReal_integral_eq_lintegral_ofReal htS_int htS_nn]
    exact ENNReal.ofReal_lt_top
  have hF_val : ∫ u in Ioi (0 : ℝ), F_out u = ∫ t in Ioi (0 : ℝ), t * S t := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hF_int (Eventually.of_forall hF_nn)
    rw [hlint_eq', ← ofReal_integral_eq_lintegral_ofReal htS_int htS_nn] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff
      (setIntegral_nonneg measurableSet_Ioi fun u _ ↦ hF_nn u)
      (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
        mul_nonneg (mem_Ioi.mp ht).le (hS_nn t))).mp h1
  rw [← hF_val]
  exact (setIntegral_congr_fun measurableSet_Ioi hF_eq).symm

private lemma integral_abs_rpow_le_rpow_integral_sq {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hint2 : Integrable (fun x : ℝ ↦ x ^ 2) ν) {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (hintp : Integrable (fun x : ℝ ↦ |x| ^ p) ν) :
    ∫ x, |x| ^ p ∂ν ≤ (∫ x, x ^ 2 ∂ν) ^ (p / 2) := by
  have hI2_nn : 0 ≤ ∫ x, x ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  rcases hI2_nn.eq_or_lt with hI2_zero | hI2_pos
  · have hae0 : ∀ᵐ x ∂ν, x ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint2).mp hI2_zero.symm
    have haep : ∀ᵐ x ∂ν, |x| ^ p = 0 := hae0.mono fun x hx ↦ by
      have hx0 : x = 0 := sq_eq_zero_iff.mp hx
      simp [hx0, hp0.ne']
    rw [integral_congr_ae haep, integral_zero, ← hI2_zero, Real.zero_rpow (by positivity)]
  · set s : ℝ := Real.sqrt (∫ x, x ^ 2 ∂ν)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hI2_pos
    have hs_sq : s ^ 2 = ∫ x, x ^ 2 ∂ν := Real.sq_sqrt hI2_nn
    set r : ℝ := p / 2
    have hr0 : 0 ≤ r := by positivity
    have h1r0 : 0 ≤ 1 - r := by dsimp only [r]; linarith
    have hyoung : ∀ x : ℝ, (|x| / s) ^ p ≤ r * (x ^ 2 / s ^ 2) + (1 - r) := fun x ↦ by
      have hu_nn : 0 ≤ |x| / s := div_nonneg (abs_nonneg x) hs_pos.le
      have hgm := Real.geom_mean_le_arith_mean2_weighted hr0 h1r0
        (sq_nonneg (|x| / s)) zero_le_one (add_sub_cancel r 1)
      rw [Real.one_rpow, mul_one, ← Real.rpow_natCast (|x| / s) 2,
        ← Real.rpow_mul hu_nn, show (2 : ℕ) * r = p by dsimp only [r]; norm_num; ring,
        Real.rpow_natCast, div_pow, sq_abs, mul_one] at hgm
      exact hgm
    have hscaled : (∫ x, |x| ^ p ∂ν) / s ^ p ≤ 1 := by
      have hint_lhs : Integrable (fun x : ℝ ↦ (|x| / s) ^ p) ν := by
        have heq : (fun x : ℝ ↦ (|x| / s) ^ p) = fun x ↦ (s ^ p)⁻¹ * |x| ^ p := by
          ext x; rw [div_rpow (abs_nonneg x) hs_pos.le, div_eq_mul_inv, mul_comm]
        rw [heq]
        exact hintp.const_mul _
      have hint_rhs : Integrable (fun x : ℝ ↦ r * (x ^ 2 / s ^ 2) + (1 - r)) ν :=
        ((hint2.div_const (s ^ 2)).const_mul r).add (integrable_const _)
      have hint_le := integral_mono hint_lhs hint_rhs hyoung
      have hlhs_eq : (∫ x, (|x| / s) ^ p ∂ν) = (∫ x, |x| ^ p ∂ν) / s ^ p := by
        have heq : (fun x : ℝ ↦ (|x| / s) ^ p) = fun x ↦ (s ^ p)⁻¹ * |x| ^ p := by
          ext x; rw [div_rpow (abs_nonneg x) hs_pos.le, div_eq_mul_inv, mul_comm]
        rw [heq, integral_const_mul, div_eq_mul_inv, mul_comm]
      have hrhs_eq : (∫ x, (r * (x ^ 2 / s ^ 2) + (1 - r)) ∂ν) = 1 := by
        rw [integral_add ((hint2.div_const (s ^ 2)).const_mul r) (integrable_const _),
          integral_const_mul, integral_div, integral_const, probReal_univ, one_smul, ← hs_sq,
          div_self (sq_pos_of_pos hs_pos).ne', mul_one, add_sub_cancel]
      linarith
    have hsp_pos : 0 < s ^ p := Real.rpow_pos_of_pos hs_pos p
    have hmul := (div_le_one hsp_pos).mp hscaled
    have hsp_eq : s ^ p = (∫ x, x ^ 2 ∂ν) ^ (p / 2) := by
      dsimp only [s]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hI2_nn]
      congr 1
      ring
    exact hmul.trans_eq hsp_eq

/-- **Nonnegative 1D log-concave arc moment bounds** (`\eqref{eq:arc-moments}`): for a
one-dimensional log-concave probability measure `ν` on `ℝ` supported on `[0, ∞)` with mean
`∫ x, x ∂ν = k`, we have `∫ x, x ^ 2 ∂ν ≤ 2 * k ^ 2` and
`∫ x, |x| ^ (2 - a) ∂ν ≤ 2 ^ ((2 - a) / 2) * k ^ (2 - a)` for all `0 < a < 1`. -/
theorem logConcave_nonneg_moments {ν : Measure ℝ}
    (hν : MeasureTheory.IsLogConcaveMeasure ν) (hν0 : ν (Iio 0) = 0)
    (hint1 : Integrable (id : ℝ → ℝ) ν) {k : ℝ} (hmean : ∫ x, x ∂ν = k)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Integrable (fun x : ℝ ↦ x ^ 2) ν ∧ ∫ x, x ^ 2 ∂ν ≤ 2 * k ^ 2 ∧
      Integrable (fun x : ℝ ↦ |x| ^ (2 - a)) ν ∧
      ∫ x, |x| ^ (2 - a) ∂ν ≤ 2 ^ ((2 - a) / 2) * k ^ (2 - a) := by
  have hprob := hν.isProbabilityMeasure
  have hae_nn : ∀ᵐ x ∂ν, 0 ≤ x := ae_nonneg_of_Iio_zero hν0
  have hk_nn : 0 ≤ k := hmean ▸ integral_nonneg_of_ae hae_nn
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) ν := by
    simpa [Real.norm_eq_abs, sq_abs] using hν.integrable_norm_pow 2
  obtain ⟨hS_int, hS_val⟩ := layerCake_Ioi_first_moment hν0 hint1
  obtain ⟨htS_int, htS_val⟩ := layerCake_Ioi_second_moment hν0 hint2
  have hdouble := double_integral_survival_add hS_int htS_int
  let S : ℝ → ℝ := fun t ↦ ν.real (Ioi t)
  have hS_nn : ∀ t, 0 ≤ S t := fun _ ↦ measureReal_nonneg
  have hinner_le (u : ℝ) (hu : 0 < u) :
      (∫ v in Ioi (0 : ℝ), S (u + v)) ≤ S u * ∫ v in Ioi (0 : ℝ), S v := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ?_ (hS_int.const_mul (S u)) measurableSet_Ioi fun v hv ↦
      logConcave_survival_mul_le hν hν0 hu.le (mem_Ioi.mp hv).le
    rw [← integrable_indicator_iff measurableSet_Ioi]
    have heq : (Ioi (0 : ℝ)).indicator (fun v : ℝ ↦ S (u + v)) =
        fun v ↦ (Ioi u).indicator S (u + v) := by
      ext v
      by_cases hv : 0 < v <;>
        simp [hv, show u < u + v ↔ 0 < v by constructor <;> intro h <;> linarith]
    rw [heq]
    exact ((integrable_indicator_iff measurableSet_Ioi).mpr
      (hS_int.mono_set (Ioi_subset_Ioi hu.le))).comp_add_left u
  have houter_le : (∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), S (u + v)) ≤
      (∫ u in Ioi (0 : ℝ), S u) * ∫ v in Ioi (0 : ℝ), S v := by
    have hinner_meas : Measurable fun u : ℝ ↦ ∫ v in Ioi (0 : ℝ), S (u + v) := by
      have hprod : Measurable fun p : ℝ × ℝ ↦ S (p.1 + p.2) :=
        (measurable_survival_real ν).comp (measurable_fst.add measurable_snd)
      exact hprod.stronglyMeasurable.integral_prod_right'.measurable
    have hinner_int : IntegrableOn (fun u : ℝ ↦ ∫ v in Ioi (0 : ℝ), S (u + v)) (Ioi 0) volume := by
      refine (hS_int.mul_const (∫ v in Ioi (0 : ℝ), S v)).mono' hinner_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ hS_nn _)]
      exact hinner_le u (mem_Ioi.mp hu)
    calc ∫ u in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), S (u + v)
        ≤ ∫ u in Ioi (0 : ℝ), S u * ∫ v in Ioi (0 : ℝ), S v :=
          setIntegral_mono_on hinner_int (hS_int.mul_const _) measurableSet_Ioi fun u hu ↦
            hinner_le u (mem_Ioi.mp hu)
      _ = (∫ u in Ioi (0 : ℝ), S u) * ∫ v in Ioi (0 : ℝ), S v := integral_mul_const _ _
  have hsq_le : ∫ x, x ^ 2 ∂ν ≤ 2 * k ^ 2 := by
    have h1 : (∫ x, x ^ 2 ∂ν) / 2 ≤ k ^ 2 := by
      rw [← htS_val, ← hdouble, ← hmean, ← hS_val, sq]
      exact houter_le
    linarith
  set p : ℝ := 2 - a
  have hp_pos : 0 < p := by linarith
  have hp2 : p ≤ 2 := by linarith
  have hmemLp2 : MemLp (id : ℝ → ℝ) 2 ν := by simpa using hν.memLp_id_nat 2
  have hmemLpp : MemLp (id : ℝ → ℝ) (ENNReal.ofReal p) ν :=
    hmemLp2.mono_exponent (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp2)
  have hintp : Integrable (fun x : ℝ ↦ |x| ^ p) ν := by
    simpa [ENNReal.toReal_ofReal hp_pos.le, Real.norm_eq_abs] using
      (integrable_norm_rpow_iff aestronglyMeasurable_id (ENNReal.ofReal_pos.mpr hp_pos).ne'
        ENNReal.ofReal_ne_top).mpr hmemLpp
  have hp_bound : ∫ x, |x| ^ p ∂ν ≤ 2 ^ (p / 2) * k ^ p := by
    have hpow := integral_abs_rpow_le_rpow_integral_sq hint2 hp_pos (by linarith) hintp
    have hpow' : (∫ x, x ^ 2 ∂ν) ^ (p / 2) ≤ (2 * k ^ 2) ^ (p / 2) :=
      Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hsq_le (by positivity)
    have halg : (2 * k ^ 2) ^ (p / 2) = 2 ^ (p / 2) * k ^ p := by
      rw [Real.mul_rpow zero_le_two (sq_nonneg k), ← Real.rpow_natCast k 2,
        ← Real.rpow_mul hk_nn, show (2 : ℕ) * (p / 2) = p by norm_num; ring]
    exact hpow.trans (hpow'.trans_eq halg)
  exact ⟨hint2, hsq_le, hintp, hp_bound⟩

/-! ### 4. Exponential Displacement Tail and MGF Bound -/

private lemma chebyshev_Ioi_Iic_two_sigma {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hint2 : Integrable (fun x : ℝ ↦ x ^ 2) ν) {σ : ℝ} (hσ : 0 < σ)
    (hvar : ∫ x, x ^ 2 ∂ν ≤ σ ^ 2) :
    ν.real (Ioi (2 * σ)) ≤ 1 / 4 ∧ 3 / 4 ≤ ν.real (Ioi (-2 * σ)) := by
  have hcheb_Ioi : ν.real (Ioi (2 * σ)) ≤ 1 / 4 := by
    have h1 : (2 * σ) ^ 2 * ν.real (Ioi (2 * σ)) ≤ ∫ x in Ioi (2 * σ), x ^ 2 ∂ν := by
      have hc : (∫ _ in Ioi (2 * σ), (2 * σ) ^ 2 ∂ν) = (2 * σ) ^ 2 * ν.real (Ioi (2 * σ)) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [← hc]
      refine setIntegral_mono_on (integrableOn_const (measure_ne_top ν _))
        hint2.integrableOn measurableSet_Ioi fun x hx ↦ ?_
      have hx' : 2 * σ ≤ x := (mem_Ioi.mp hx).le
      nlinarith
    have h2 : ∫ x in Ioi (2 * σ), x ^ 2 ∂ν ≤ ∫ x, x ^ 2 ∂ν :=
      setIntegral_le_integral hint2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
    nlinarith [sq_pos_of_pos hσ]
  have hcheb_Iic : ν.real (Iic (-2 * σ)) ≤ 1 / 4 := by
    have h1 : (2 * σ) ^ 2 * ν.real (Iic (-2 * σ)) ≤ ∫ x in Iic (-2 * σ), x ^ 2 ∂ν := by
      have hc : (∫ _ in Iic (-2 * σ), (2 * σ) ^ 2 ∂ν) = (2 * σ) ^ 2 * ν.real (Iic (-2 * σ)) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [← hc]
      refine setIntegral_mono_on (integrableOn_const (measure_ne_top ν _))
        hint2.integrableOn measurableSet_Iic fun x hx ↦ ?_
      have hx' : x ≤ -2 * σ := mem_Iic.mp hx
      nlinarith
    have h2 : ∫ x in Iic (-2 * σ), x ^ 2 ∂ν ≤ ∫ x, x ^ 2 ∂ν :=
      setIntegral_le_integral hint2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
    nlinarith [sq_pos_of_pos hσ]
  have hcomp : ν.real (Iic (-2 * σ)) + ν.real (Ioi (-2 * σ)) = 1 := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _),
      ← measure_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
      Iic_union_Ioi, measure_univ, ENNReal.toReal_one]
  exact ⟨hcheb_Ioi, by linarith⟩

private lemma logConcave_one_sided_tail_le {ν : Measure ℝ}
    (hν : MeasureTheory.IsLogConcaveMeasure ν)
    (hint2 : Integrable (fun x : ℝ ↦ x ^ 2) ν) {σ : ℝ} (hσ : 0 < σ)
    (hvar : ∫ x, x ^ 2 ∂ν ≤ σ ^ 2) {t : ℝ} (ht : 2 * σ ≤ t) :
    ν.real (Ioi t) ≤ Real.exp (-expTailRate * t / σ) := by
  have hprob := hν.isProbabilityMeasure
  obtain ⟨hS_hi, hS_lo⟩ := chebyshev_Ioi_Iic_two_sigma hint2 hσ hvar
  let S : ℝ → ℝ := fun u ↦ ν.real (Ioi u)
  have hS_nn : ∀ u, 0 ≤ S u := fun _ ↦ measureReal_nonneg
  have hSlc := isLogConcaveMeasure_survival_logConcave hν
  let d : ℝ := t + 2 * σ
  have hd : 0 < d := by linarith
  let α : ℝ := (t - 2 * σ) / d
  let β : ℝ := (4 * σ) / d
  have hα : 0 ≤ α := div_nonneg (by linarith) hd.le
  have hβ : 0 < β := div_pos (by linarith) hd
  have hαβ : α + β = 1 := by
    dsimp only [α, β, d]
    rw [← add_div, show t - 2 * σ + 4 * σ = t + 2 * σ by ring]
    exact div_self hd.ne'
  have hcomb : α * (-2 * σ) + β * t = 2 * σ := by
    dsimp only [α, β, d]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd.ne']
    ring
  have hconc_enn := hSlc.rpow_mul_rpow_le (x := -2 * σ) (y := t) hα hβ.le hαβ
  simp only [smul_eq_mul, hcomb] at hconc_enn
  have hconc_real : S (-2 * σ) ^ α * S t ^ β ≤ S (2 * σ) := by
    have hto := ENNReal.toReal_mono (measure_ne_top ν _) hconc_enn
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hto
    exact hto
  have hstep1 : (3 / 4 : ℝ) ^ α * S t ^ β ≤ 1 / 4 := by
    have h34 : (3 / 4 : ℝ) ^ α ≤ S (-2 * σ) ^ α :=
      Real.rpow_le_rpow (by norm_num) hS_lo hα
    exact (mul_le_mul_of_nonneg_right h34 (Real.rpow_nonneg (hS_nn t) β)).trans
      (hconc_real.trans hS_hi)
  have hstep2 := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg (by norm_num) α) (Real.rpow_nonneg (hS_nn t) β))
    hstep1 (inv_nonneg.mpr hβ.le)
  rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) α) (Real.rpow_nonneg (hS_nn t) β),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (hS_nn t),
    mul_inv_cancel₀ hβ.ne', Real.rpow_one] at hstep2
  have hαβ_ratio : α * β⁻¹ = (t - 2 * σ) / (4 * σ) := by
    dsimp only [α, β]
    field_simp [hd.ne', hσ.ne']
  have hβ_inv : β⁻¹ = 1 + (t - 2 * σ) / (4 * σ) := by
    dsimp only [β, d]
    field_simp [hσ.ne']
    ring
  rw [hαβ_ratio, hβ_inv] at hstep2
  set r : ℝ := (t - 2 * σ) / (4 * σ)
  have hr : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have h34_pos : 0 < (3 / 4 : ℝ) ^ r := Real.rpow_pos_of_pos (by norm_num) r
  have hSt_le : S t ≤ (1 / 4 : ℝ) * Real.exp (-expTailRate * (t - 2 * σ) / σ) := by
    calc S t
        = S t * (((3 / 4 : ℝ) ^ r) * ((3 / 4 : ℝ) ^ r)⁻¹) := by
          rw [mul_inv_cancel₀ h34_pos.ne', mul_one]
      _ = ((3 / 4 : ℝ) ^ r * S t) * ((3 / 4 : ℝ) ^ r)⁻¹ := by ring
      _ ≤ (1 / 4 : ℝ) ^ (1 + r) * ((3 / 4 : ℝ) ^ r)⁻¹ :=
          mul_le_mul_of_nonneg_right hstep2 (inv_nonneg.mpr h34_pos.le)
      _ = (1 / 4 : ℝ) * ((1 / 4 : ℝ) / (3 / 4 : ℝ)) ^ r := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_assoc, div_eq_mul_inv,
            Real.mul_rpow (by norm_num) (inv_nonneg.mpr (by norm_num)),
            ← Real.inv_rpow (by norm_num)]
          congr 1
          rw [Real.one_rpow, one_mul, ← Real.mul_rpow (by norm_num) (inv_nonneg.mpr (by norm_num)),
            show (4 : ℝ)⁻¹ * (3 / 4)⁻¹ = 1 * 4⁻¹ / (3 / 4) by norm_num]
      _ = (1 / 4 : ℝ) * Real.exp (-expTailRate * (t - 2 * σ) / σ) := by
          congr 1
          rw [show (1 / 4 : ℝ) / (3 / 4 : ℝ) = (3 : ℝ)⁻¹ by norm_num,
            Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3⁻¹), Real.log_inv]
          dsimp only [r, expTailRate]
          congr 1
          field_simp [hσ.ne']
  have hshift_le : (1 / 4 : ℝ) * Real.exp (-expTailRate * (t - 2 * σ) / σ) ≤
      Real.exp (-expTailRate * t / σ) := by
    have hexp_split : Real.exp (-expTailRate * (t - 2 * σ) / σ) =
        Real.exp (Real.log 3 / 2) * Real.exp (-expTailRate * t / σ) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [expTailRate]
      field_simp [hσ.ne']
      ring
    have hexp_le4 : Real.exp (Real.log 3 / 2) ≤ 4 := by
      have hlog : Real.log 3 / 2 ≤ Real.log 4 := by
        have h34 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
        have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        linarith
      exact (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (by norm_num))
    rw [hexp_split, ← mul_assoc]
    exact mul_le_of_le_one_left (Real.exp_nonneg _) (by linarith)
  exact hSt_le.trans hshift_le

/-- **Exponential displacement tail and MGF bound**: if `ν` is a
one-dimensional log-concave probability measure with mean `0` and second moment at most `σ ^ 2`
(`0 < σ`), then `ν.real {x | t < |x|} ≤ 2 * exp (-expTailRate * t / σ)` for all `t ≥ 0` and
`∫ x, exp (expTailRate * |x| / (2 * σ)) ∂ν ≤ 3`. -/
theorem logConcave_exp_tail_and_mgf {ν : Measure ℝ}
    (hν : MeasureTheory.IsLogConcaveMeasure ν)
    (hint1 : Integrable (id : ℝ → ℝ) ν) (hmean : ∫ x, x ∂ν = 0)
    (hint2 : Integrable (fun x : ℝ ↦ x ^ 2) ν) {σ : ℝ} (hσ : 0 < σ)
    (hvar : ∫ x, x ^ 2 ∂ν ≤ σ ^ 2) :
    (∀ t : ℝ, 0 ≤ t → ν.real {x : ℝ | t < |x|} ≤ 2 * Real.exp (-expTailRate * t / σ)) ∧
      Integrable (fun x : ℝ ↦ Real.exp (expTailRate * |x| / (2 * σ))) ν ∧
      ∫ x, Real.exp (expTailRate * |x| / (2 * σ)) ∂ν ≤ 3 := by
  have _ := hint1
  have _ := hmean
  have hprob := hν.isProbabilityMeasure
  have htail : ∀ t : ℝ, 0 ≤ t → ν.real {x : ℝ | t < |x|} ≤ 2 * Real.exp (-expTailRate * t / σ) := by
    intro t ht
    by_cases ht2 : 2 * σ ≤ t
    · let eNeg : ℝ ≃ₗ[ℝ] ℝ := LinearEquiv.neg ℝ
      let ν' : Measure ℝ := ν.map eNeg
      have hν' : MeasureTheory.IsLogConcaveMeasure ν' := hν.map_linearEquiv eNeg
      have heNeg_meas : Measurable (eNeg : ℝ → ℝ) := continuous_neg.measurable
      have hint2' : Integrable (fun x : ℝ ↦ x ^ 2) ν' := by
        rw [integrable_map_measure (by fun_prop) heNeg_meas.aemeasurable]
        exact hint2.congr (Eventually.of_forall fun x ↦ by simp [eNeg])
      have hvar' : ∫ x, x ^ 2 ∂ν' ≤ σ ^ 2 := by
        rw [integral_map heNeg_meas.aemeasurable (by fun_prop)]
        simpa [eNeg] using hvar
      have hneg_Ioi : ν'.real (Ioi t) = ν.real (Iio (-t)) := by
        simp only [ν', measureReal_def, Measure.map_apply heNeg_meas measurableSet_Ioi]
        congr 2
        ext x
        simp [eNeg, lt_neg]
      have hset_eq : {x : ℝ | t < |x|} = Ioi t ∪ Iio (-t) := by
        ext x
        simp only [mem_ofPred_eq, lt_abs, mem_union, mem_Ioi, mem_Iio, lt_neg]
      calc ν.real {x : ℝ | t < |x|}
          = ν.real (Ioi t ∪ Iio (-t)) := by rw [hset_eq]
        _ ≤ ν.real (Ioi t) + ν.real (Iio (-t)) := measureReal_union_le _ _
        _ = ν.real (Ioi t) + ν'.real (Ioi t) := by rw [hneg_Ioi]
        _ ≤ Real.exp (-expTailRate * t / σ) + Real.exp (-expTailRate * t / σ) :=
            add_le_add (logConcave_one_sided_tail_le hν hint2 hσ hvar ht2)
              (logConcave_one_sided_tail_le hν' hint2' hσ hvar' ht2)
        _ = 2 * Real.exp (-expTailRate * t / σ) := by ring
    · push Not at ht2
      have h1 : ν.real {x : ℝ | t < |x|} ≤ 1 := by
        simpa [measureReal_def] using
          measureReal_mono (subset_univ {x : ℝ | t < |x|}) (measure_ne_top ν _)
      have harg : -Real.log 2 ≤ -expTailRate * t / σ := by
        have h34 : Real.log 3 ≤ 2 * Real.log 2 := by
          have h := Real.log_le_log (by norm_num) (show (3 : ℝ) ≤ 2 ^ (2 : ℕ) by norm_num)
          rwa [Real.log_pow, Nat.cast_ofNat] at h
        have hmul : expTailRate * t ≤ Real.log 2 * σ := by
          have h1' : expTailRate * t ≤ expTailRate * (2 * σ) :=
            mul_le_mul_of_nonneg_left ht2.le expTailRate_pos.le
          have h2' : expTailRate * (2 * σ) = (Real.log 3 / 2) * σ := by
            dsimp only [expTailRate]; ring
          nlinarith
        have hdiv : expTailRate * t / σ ≤ Real.log 2 := (div_le_iff₀ hσ).mpr hmul
        have hneg_div : -expTailRate * t / σ = -(expTailRate * t / σ) := by ring
        linarith
      have hexp : 1 ≤ 2 * Real.exp (-expTailRate * t / σ) := by
        have h2 := Real.exp_le_exp.mpr harg
        rw [Real.exp_neg, Real.exp_log two_pos] at h2
        linarith
      exact h1.trans hexp
  set θ : ℝ := expTailRate / (2 * σ)
  have hθ : 0 < θ := div_pos expTailRate_pos (by positivity)
  have harg_eq : ∀ x : ℝ, expTailRate * |x| / (2 * σ) = θ * |x| := fun x ↦ by
    dsimp only [θ]; ring
  let μI : Measure ℝ := volume.restrict (Ioi 0)
  let K : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    {x : ℝ | p.2 < |x|}.indicator (fun _ ↦ ENNReal.ofReal (Real.exp (θ * p.2))) p.1
  have hK_meas : Measurable K :=
    (ENNReal.measurable_ofReal.comp
      ((continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
        measurable_snd)).indicator
      (measurableSet_lt measurable_snd (continuous_abs.measurable.comp measurable_fst))
  have hton := lintegral_prod (μ := ν) (ν := μI) K hK_meas.aemeasurable
  have hton_symm := lintegral_prod_symm (μ := ν) (ν := μI) K hK_meas.aemeasurable
  have hslice_x (x : ℝ) :
      ENNReal.ofReal (Real.exp (θ * |x|)) = 1 + ENNReal.ofReal θ * ∫⁻ t : ℝ, K (x, t) ∂μI := by
    have hcont : Continuous (fun s : ℝ ↦ Real.exp (θ * s)) :=
      continuous_exp.comp (continuous_const.mul continuous_id)
    have hftc : Real.exp (θ * |x|) = 1 + θ * ∫ t in Ioo (0 : ℝ) |x|, Real.exp (θ * t) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (abs_nonneg x)]
      let F : ℝ → ℝ := fun t ↦ Real.exp (θ * t) / θ
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) |x|, HasDerivAt F (Real.exp (θ * t)) t := fun t _ ↦ by
        have hd1 : HasDerivAt (fun s : ℝ ↦ θ * s) θ t := by
          simpa using (hasDerivAt_id t).const_mul θ
        convert (hd1.exp).div_const θ using 1
        field_simp [hθ.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 |x|)]
      dsimp only [F]
      rw [mul_zero, Real.exp_zero]
      field_simp [hθ.ne']
      ring
    have hIoo_meas : MeasurableSet (Ioo (0 : ℝ) |x|) := measurableSet_Ioo
    have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (θ * t)) (Ioo (0 : ℝ) |x|) volume :=
      (hcont.intervalIntegrable 0 |x|).1.mono_set Set.Ioo_subset_Ioc_self
    have hlint_slice : (∫⁻ t : ℝ, K (x, t) ∂μI) =
        ENNReal.ofReal (∫ t in Ioo (0 : ℝ) |x|, Real.exp (θ * t)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_exp
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
      dsimp only [μI]
      have heq : (∫⁻ t in Ioi (0 : ℝ), K (x, t)) =
          ∫⁻ t in Ioi (0 : ℝ), (Ioo (0 : ℝ) |x|).indicator
            (fun s ↦ ENNReal.ofReal (Real.exp (θ * s))) t := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        by_cases htx : t < |x|
        · simp [K, mem_Ioi.mp ht, htx]
        · simp [K, mem_Ioi.mp ht, htx]
      rw [heq, lintegral_indicator hIoo_meas, Measure.restrict_restrict hIoo_meas,
        inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
    rw [hftc, ENNReal.ofReal_add zero_le_one (mul_nonneg hθ.le
      (setIntegral_nonneg hIoo_meas fun _ _ ↦ (Real.exp_pos _).le)),
      ENNReal.ofReal_one, ENNReal.ofReal_mul hθ.le, hlint_slice]
  have hK_left : (∫⁻ x, ENNReal.ofReal (Real.exp (θ * |x|)) ∂ν) =
      1 + ENNReal.ofReal θ * ∫⁻ p : ℝ × ℝ, K p ∂(ν.prod μI) := by
    rw [lintegral_congr hslice_x, lintegral_add_left measurable_const, lintegral_const,
      measure_univ, mul_one, lintegral_const_mul _ hK_meas.lintegral_prod_right', hton]
  have hK_right : (∫⁻ p : ℝ × ℝ, K p ∂(ν.prod μI)) ≤ ENNReal.ofReal (2 / θ) := by
    rw [hton_symm]
    have hdom_int : ∫ t in Ioi (0 : ℝ), 2 * Real.exp (-θ * t) = 2 / θ := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -θ < 0) 0,
        mul_zero, Real.exp_zero, neg_div_neg_eq]
      ring
    have hdom_integrable : IntegrableOn (fun t : ℝ ↦ 2 * Real.exp (-θ * t)) (Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by linarith : -θ < 0) 0).const_mul 2
    rw [← hdom_int, ofReal_integral_eq_lintegral_ofReal hdom_integrable
      (Eventually.of_forall fun _ ↦ by positivity)]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := mem_Ioi.mp ht
    have hind_meas : MeasurableSet {x : ℝ | t < |x|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hK_t : (∫⁻ x, K (x, t) ∂ν) =
        ENNReal.ofReal (Real.exp (θ * t)) * ν {x : ℝ | t < |x|} := by
      have hind : (fun x : ℝ ↦ K (x, t)) =
          {x : ℝ | t < |x|}.indicator (fun _ ↦ ENNReal.ofReal (Real.exp (θ * t))) := rfl
      rw [hind, lintegral_indicator_const hind_meas]
    rw [hK_t, ← ENNReal.ofReal_toReal (measure_ne_top ν _), ← measureReal_def,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Real.exp (θ * t) * ν.real {x : ℝ | t < |x|}
        ≤ Real.exp (θ * t) * (2 * Real.exp (-expTailRate * t / σ)) :=
          mul_le_mul_of_nonneg_left (htail t ht_pos.le) (Real.exp_pos _).le
      _ = 2 * Real.exp (-θ * t) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          dsimp only [θ]
          field_simp [hσ.ne']
          ring
  have hlint_mgf : (∫⁻ x, ENNReal.ofReal (Real.exp (θ * |x|)) ∂ν) ≤ ENNReal.ofReal 3 := by
    calc (∫⁻ x, ENNReal.ofReal (Real.exp (θ * |x|)) ∂ν)
        = 1 + ENNReal.ofReal θ * ∫⁻ p : ℝ × ℝ, K p ∂(ν.prod μI) := hK_left
      _ ≤ 1 + ENNReal.ofReal θ * ENNReal.ofReal (2 / θ) :=
          add_le_add le_rfl (mul_le_mul_right hK_right _)
      _ = ENNReal.ofReal 3 := by
          rw [← ENNReal.ofReal_mul hθ.le, mul_div_cancel₀ _ hθ.ne', ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one zero_le_two]
          norm_num
  have hint_mgf : Integrable (fun x : ℝ ↦ Real.exp (expTailRate * |x| / (2 * σ))) ν := by
    simp_rw [harg_eq]
    refine ⟨(continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    exact hlint_mgf.trans_lt ENNReal.ofReal_lt_top
  have hmgf_le : ∫ x, Real.exp (expTailRate * |x| / (2 * σ)) ∂ν ≤ 3 := by
    simp_rw [harg_eq]
    have hint_mgf' : Integrable (fun x : ℝ ↦ Real.exp (θ * |x|)) ν := by
      simpa [harg_eq] using hint_mgf
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_mgf'
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    rw [← h1] at hlint_mgf
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint_mgf
  exact ⟨htail, hint_mgf, hmgf_le⟩

/-! ### 5. Weak Limit Atomlessness at Zero -/

private lemma logConcave_nonneg_unit_mean_Icc_le {μ : Measure ℝ}
    (hμ : MeasureTheory.IsLogConcaveMeasure μ) (hμ0 : μ (Iio 0) = 0)
    (hmean : ∫ x, x ∂μ = 1) {ε : ℝ} (hε : 0 < ε) :
    μ.real (Icc 0 ε) ≤ ε := by
  have hprob := hμ.isProbabilityMeasure
  let S : ℝ → ℝ := fun t ↦ μ.real (Ioi t)
  have hS_nn : ∀ t, 0 ≤ S t := fun _ ↦ measureReal_nonneg
  have hS0 : S 0 = 1 := by
    simp [S, measureReal_def, isLogConcaveMeasure_Ioi_zero_eq_one hμ hμ0]
  have hS_pow : ∀ m : ℕ, S ((m : ℝ) * ε) ≤ (S ε) ^ m := by
    intro m
    induction m with
    | zero => simp [hS0]
    | succ m ih =>
      have hadd : ((m + 1 : ℕ) : ℝ) * ε = (m : ℝ) * ε + ε := by push_cast; ring
      rw [hadd, pow_succ]
      exact (logConcave_survival_mul_le hμ hμ0 (mul_nonneg (Nat.cast_nonneg m) hε.le) hε.le).trans
        (mul_le_mul_of_nonneg_right ih (hS_nn ε))
  have hIcc_eq : μ.real (Icc 0 ε) = 1 - S ε := by
    have hdisj : Disjoint (Icc (0 : ℝ) ε) (Ioi ε) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
    have hunion : Icc (0 : ℝ) ε ∪ Ioi ε = Ioi 0 ∪ {0} := by
      ext x
      simp only [mem_union, mem_Icc, mem_Ioi, mem_singleton_iff]
      constructor
      · rintro (⟨hx0, _⟩ | hxε)
        · rcases hx0.eq_or_lt with rfl | hx_pos
          · exact Or.inr rfl
          · exact Or.inl hx_pos
        · exact Or.inl (lt_trans hε hxε)
      · rintro (hx0 | rfl)
        · rcases le_or_gt x ε with hxε | hxε
          · exact Or.inl ⟨hx0.le, hxε⟩
          · exact Or.inr hxε
        · exact Or.inl ⟨le_rfl, hε.le⟩
    have htot : μ.real (Icc 0 ε) + S ε = 1 := by
      simp only [S, measureReal_def]
      rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
        ← measure_union hdisj measurableSet_Ioi, hunion,
        measure_union (by simp) (measurableSet_singleton 0),
        isLogConcaveMeasure_Ioi_zero_eq_one hμ hμ0, isLogConcaveMeasure_singleton_zero hμ 0,
        add_zero, ENNReal.toReal_one]
    linarith
  rw [hIcc_eq]
  by_cases hp1 : 1 ≤ S ε
  · linarith
  push Not at hp1
  set p : ℝ := S ε
  have hp_nn : 0 ≤ p := hS_nn ε
  obtain ⟨hS_int, hS_val⟩ := layerCake_Ioi_first_moment hμ0 hμ.integrable_id
  have hIoi_union : Ioi (0 : ℝ) = ⋃ m : ℕ, Ioc ((m : ℝ) * ε) (((m + 1 : ℕ) : ℝ) * ε) := by
    ext x
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    constructor
    · intro hx
      have hceil_pos : 0 < ⌈x / ε⌉₊ := Nat.ceil_pos.mpr (div_pos hx hε)
      refine ⟨⌈x / ε⌉₊ - 1, ?_, ?_⟩
      · have hlt : ((⌈x / ε⌉₊ - 1 : ℕ) : ℝ) < x / ε :=
          Nat.lt_ceil.mp (Nat.sub_lt hceil_pos zero_lt_one)
        exact (lt_div_iff₀ hε).mp hlt
      · have hle : x / ε ≤ ((⌈x / ε⌉₊ - 1 + 1 : ℕ) : ℝ) := by
          rw [Nat.sub_add_cancel hceil_pos]
          exact Nat.le_ceil (x / ε)
        exact (div_le_iff₀ hε).mp hle
    · rintro ⟨m, hm1, _⟩
      exact lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg m) hε.le) hm1
  have hdisj : Pairwise fun m₁ m₂ : ℕ ↦
      Disjoint (Ioc ((m₁ : ℝ) * ε) (((m₁ + 1 : ℕ) : ℝ) * ε))
        (Ioc ((m₂ : ℝ) * ε) (((m₂ + 1 : ℕ) : ℝ) * ε)) := by
    intro m₁ m₂ hne
    wlog hlt : m₁ < m₂ generalizing m₁ m₂
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    refine Set.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
    have hm12 : (((m₁ + 1 : ℕ) : ℝ) * ε) ≤ (m₂ : ℝ) * ε :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)) hε.le
    linarith [ht1.2, ht2.1]
  have hlint_sum : ENNReal.ofReal 1 =
      ∑' m : ℕ, ∫⁻ t in Ioc ((m : ℝ) * ε) (((m + 1 : ℕ) : ℝ) * ε), ENNReal.ofReal (S t) := by
    have h1 : ENNReal.ofReal 1 = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (S t) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hS_int (Eventually.of_forall hS_nn), hS_val, hmean]
    rw [h1, hIoi_union, lintegral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj]
  have hterm_le (m : ℕ) :
      (∫⁻ t in Ioc ((m : ℝ) * ε) (((m + 1 : ℕ) : ℝ) * ε), ENNReal.ofReal (S t)) ≤
        ENNReal.ofReal (ε * p ^ m) := by
    have hpt : ∀ t ∈ Ioc ((m : ℝ) * ε) (((m + 1 : ℕ) : ℝ) * ε),
        ENNReal.ofReal (S t) ≤ ENNReal.ofReal (p ^ m) := fun t ht ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have hanti : S t ≤ S ((m : ℝ) * ε) :=
        measureReal_mono (Ioi_subset_Ioi ht.1.le) (measure_ne_top μ _)
      exact hanti.trans (hS_pow m)
    calc ∫⁻ t in Ioc ((m : ℝ) * ε) (((m + 1 : ℕ) : ℝ) * ε), ENNReal.ofReal (S t)
        ≤ ∫⁻ _ in Ioc ((m : ℝ) * ε) (((m + 1 : ℕ) : ℝ) * ε), ENNReal.ofReal (p ^ m) :=
          setLIntegral_mono' measurableSet_Ioc hpt
      _ = ENNReal.ofReal (p ^ m) * volume (Ioc ((m : ℝ) * ε) (((m + 1 : ℕ) : ℝ) * ε)) :=
          setLIntegral_const _ _
      _ = ENNReal.ofReal (ε * p ^ m) := by
          rw [Real.volume_Ioc, ← ENNReal.ofReal_mul (pow_nonneg hp_nn m)]
          congr 1
          push_cast
          ring
  have hsummable : Summable (fun m : ℕ ↦ ε * p ^ m) :=
    (summable_geometric_of_lt_one hp_nn hp1).mul_left ε
  have hgeom : (∑' m : ℕ, ε * p ^ m) = ε * (1 - p)⁻¹ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hp_nn hp1]
  have h1_le : (1 : ℝ) ≤ ε * (1 - p)⁻¹ := by
    have hle := hlint_sum.le.trans (tsum_le_tsum hterm_le)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg hε.le (pow_nonneg hp_nn m)) hsummable,
      hgeom, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hε.le (inv_nonneg.mpr (by linarith)))] at hle
    exact hle
  have h1p_pos : 0 < 1 - p := by linarith
  calc 1 - p = (1 - p) * 1 := (mul_one _).symm
    _ ≤ (1 - p) * (ε * (1 - p)⁻¹) := mul_le_mul_of_nonneg_left h1_le h1p_pos.le
    _ = ε := by field_simp [h1p_pos.ne']

private def tentBCF (a b c d : ℝ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x : ℝ ↦ max 0 (min 1 (min ((x - a) / (b - a)) ((d - x) / (d - c)))), by fun_prop⟩ 1
    fun x y ↦ by
      rw [Real.dist_eq, abs_le]
      have hx0 : 0 ≤ max (0 : ℝ) (min 1 (min ((x - a) / (b - a)) ((d - x) / (d - c)))) :=
        le_max_left _ _
      have hx1 : max (0 : ℝ) (min 1 (min ((x - a) / (b - a)) ((d - x) / (d - c)))) ≤ 1 :=
        max_le zero_le_one (min_le_left _ _)
      have hy0 : 0 ≤ max (0 : ℝ) (min 1 (min ((y - a) / (b - a)) ((d - y) / (d - c)))) :=
        le_max_left _ _
      have hy1 : max (0 : ℝ) (min 1 (min ((y - a) / (b - a)) ((d - y) / (d - c)))) ≤ 1 :=
        max_le zero_le_one (min_le_left _ _)
      change -1 ≤ max (0 : ℝ) (min 1 (min ((x - a) / (b - a)) ((d - x) / (d - c)))) -
        max (0 : ℝ) (min 1 (min ((y - a) / (b - a)) ((d - y) / (d - c)))) ∧
        max (0 : ℝ) (min 1 (min ((x - a) / (b - a)) ((d - x) / (d - c)))) -
          max (0 : ℝ) (min 1 (min ((y - a) / (b - a)) ((d - y) / (d - c)))) ≤ 1
      constructor <;> linarith

private lemma tentBCF_nonneg (a b c d x : ℝ) : 0 ≤ tentBCF a b c d x :=
  le_max_left _ _

private lemma tentBCF_le_one (a b c d x : ℝ) : tentBCF a b c d x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma tentBCF_eq_one_of_mem_Icc {a b c d x : ℝ} (hab : a < b) (hcd : c < d)
    (hx : x ∈ Icc b c) : tentBCF a b c d x = 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdc : 0 < d - c := sub_pos.mpr hcd
  have h1 : 1 ≤ (x - a) / (b - a) := (one_le_div hba).mpr (by linarith [hx.1])
  have h2 : 1 ≤ (d - x) / (d - c) := (one_le_div hdc).mpr (by linarith [hx.2])
  have hmin : min 1 (min ((x - a) / (b - a)) ((d - x) / (d - c))) = 1 :=
    min_eq_left (le_min h1 h2)
  change max (0 : ℝ) (min 1 (min ((x - a) / (b - a)) ((d - x) / (d - c)))) = 1
  rw [hmin]
  exact max_eq_right zero_le_one

private lemma tentBCF_eq_zero_of_notMem_Ioo {a b c d x : ℝ} (hab : a < b) (hcd : c < d)
    (hx : x ∉ Ioo a d) : tentBCF a b c d x = 0 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdc : 0 < d - c := sub_pos.mpr hcd
  simp only [mem_Ioo, not_and_or, not_lt] at hx
  have hle0 : min ((x - a) / (b - a)) ((d - x) / (d - c)) ≤ 0 := by
    rcases hx with hxa | hdx
    · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le)
    · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hdc.le)
  have hmin : min 1 (min ((x - a) / (b - a)) ((d - x) / (d - c))) ≤ 0 :=
    (min_le_right _ _).trans hle0
  change max (0 : ℝ) (min 1 (min ((x - a) / (b - a)) ((d - x) / (d - c)))) = 0
  exact max_eq_left hmin

private lemma measureReal_Icc_le_integral_tentBCF {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    μ.real (Icc b c) ≤ ∫ x, tentBCF a b c d x ∂μ := by
  have hle : (Icc b c).indicator (fun _ ↦ (1 : ℝ)) ≤ tentBCF a b c d := fun x ↦ by
    by_cases hx : x ∈ Icc b c
    · rw [indicator_of_mem hx, tentBCF_eq_one_of_mem_Icc hab hcd hx]
    · rw [indicator_of_notMem hx]
      exact tentBCF_nonneg a b c d x
  have hint_ind : Integrable ((Icc b c).indicator (fun _ ↦ (1 : ℝ))) μ :=
    Integrable.of_bound (μ := μ) (aestronglyMeasurable_const.indicator measurableSet_Icc) 1
      (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ Icc b c <;> simp [hx])
  have h1 := integral_mono hint_ind ((tentBCF a b c d).integrable μ) hle
  rw [integral_indicator measurableSet_Icc, setIntegral_const (1 : ℝ), smul_eq_mul, mul_one] at h1
  exact h1

private lemma integral_tentBCF_le_measureReal_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    ∫ x, tentBCF a b c d x ∂μ ≤ μ.real (Ioo a d) := by
  have hle : (tentBCF a b c d : ℝ → ℝ) ≤ (Ioo a d).indicator (fun _ ↦ (1 : ℝ)) := fun x ↦ by
    by_cases hx : x ∈ Ioo a d
    · rw [indicator_of_mem hx]
      exact tentBCF_le_one a b c d x
    · rw [indicator_of_notMem hx]
      exact (tentBCF_eq_zero_of_notMem_Ioo hab hcd hx).le
  have hint_ind : Integrable ((Ioo a d).indicator (fun _ ↦ (1 : ℝ))) μ :=
    Integrable.of_bound (μ := μ) (aestronglyMeasurable_const.indicator measurableSet_Ioo) 1
      (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ Ioo a d <;> simp [hx])
  have h1 := integral_mono ((tentBCF a b c d).integrable μ) hint_ind hle
  rw [integral_indicator measurableSet_Ioo, setIntegral_const (1 : ℝ), smul_eq_mul, mul_one] at h1
  exact h1

/-- **Atomlessness at zero for weak limits of 1D log-concave laws**: if `νs : ℕ → Measure ℝ`
are log-concave probability measures supported on `[0, ∞)` with mean `1` and second moment at
most `2`, converging weakly to a probability measure `ν` on `ℝ`, then `ν {0} = 0` and
`ν (Set.Ioi 0) = 1`. -/
theorem weakLimit_logConcave_no_atom_zero {νs : ℕ → Measure ℝ}
    (hlc : ∀ n, MeasureTheory.IsLogConcaveMeasure (νs n))
    (hnonneg : ∀ n, νs n (Set.Iio 0) = 0)
    (hmean : ∀ n, ∫ x, x ∂(νs n) = 1)
    (hsecond : ∀ n, ∫ x, x ^ 2 ∂(νs n) ≤ 2)
    {ν : Measure ℝ} (hprob : IsProbabilityMeasure ν)
    (hweak : ∀ f : BoundedContinuousFunction ℝ ℝ,
      Filter.Tendsto (fun n ↦ ∫ x, f x ∂(νs n)) Filter.atTop (nhds (∫ x, f x ∂ν))) :
    ν {0} = 0 ∧ ν (Set.Ioi 0) = 1 := by
  have hIoi_ge : ∀ (ε R : ℝ), 0 < ε → ε + 1 ≤ R → 1 - ε - 2 / R ^ 2 ≤ ν.real (Ioi 0) := by
    intro ε R hε hR
    have hR_pos : 0 < R := by linarith
    let f : BoundedContinuousFunction ℝ ℝ := tentBCF (ε / 2) ε R (R + 1)
    have hf_upper : ∫ x, f x ∂ν ≤ ν.real (Ioi 0) :=
      (integral_tentBCF_le_measureReal_Ioo (by linarith) (by linarith)).trans
        (measureReal_mono (fun x hx ↦ lt_trans (half_pos hε) hx.1) (measure_ne_top ν _))
    have hf_lower (n : ℕ) : 1 - ε - 2 / R ^ 2 ≤ ∫ x, f x ∂(νs n) := by
      have _ := (hlc n).isProbabilityMeasure
      have hIcc_le : (νs n).real (Icc 0 ε) ≤ ε :=
        logConcave_nonneg_unit_mean_Icc_le (hlc n) (hnonneg n) (hmean n) hε
      have hmid_le : (νs n).real (Icc ε R) ≤ ∫ x, f x ∂(νs n) :=
        measureReal_Icc_le_integral_tentBCF (by linarith) (by linarith)
      have htail_le : (νs n).real (Ioi R) ≤ 2 / R ^ 2 := by
        have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) (νs n) := by
          simpa [Real.norm_eq_abs, sq_abs] using (hlc n).integrable_norm_pow 2
        have hc : R ^ 2 * (νs n).real (Ioi R) ≤ ∫ x in Ioi R, x ^ 2 ∂(νs n) := by
          have hc' : (∫ _ in Ioi R, R ^ 2 ∂(νs n)) = R ^ 2 * (νs n).real (Ioi R) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
          rw [← hc']
          refine setIntegral_mono_on (integrableOn_const (measure_ne_top (νs n) _))
            hint2.integrableOn measurableSet_Ioi fun x hx ↦ ?_
          have hx' : R ≤ x := (mem_Ioi.mp hx).le
          nlinarith
        have htot2 : ∫ x in Ioi R, x ^ 2 ∂(νs n) ≤ ∫ x, x ^ 2 ∂(νs n) :=
          setIntegral_le_integral hint2 (Eventually.of_forall fun _ ↦ sq_nonneg _)
        have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR_pos
        rw [le_div_iff₀ hR2, mul_comm]
        linarith [hsecond n]
      have hcover : (1 : ℝ) ≤ (νs n).real (Icc 0 ε) + (νs n).real (Icc ε R) +
          (νs n).real (Ioi R) := by
        have huniv1 : (νs n).real univ = 1 := by simp [measureReal_def]
        rw [← huniv1]
        have hsub : (univ : Set ℝ) ⊆ Iio 0 ∪ (Icc 0 ε ∪ (Icc ε R ∪ Ioi R)) := by
          intro x _
          rcases lt_or_ge x 0 with hx0 | hx0
          · exact Or.inl hx0
          · rcases le_or_gt x ε with hxε | hxε
            · exact Or.inr (Or.inl ⟨hx0, hxε⟩)
            · rcases le_or_gt x R with hxR | hxR
              · exact Or.inr (Or.inr (Or.inl ⟨hxε.le, hxR⟩))
              · exact Or.inr (Or.inr (Or.inr hxR))
        have h0_real : (νs n).real (Iio 0) = 0 := by simp [measureReal_def, hnonneg n]
        calc (νs n).real univ
            ≤ (νs n).real (Iio 0 ∪ (Icc 0 ε ∪ (Icc ε R ∪ Ioi R))) :=
              measureReal_mono hsub (measure_ne_top (νs n) _)
          _ ≤ (νs n).real (Iio 0) + (νs n).real (Icc 0 ε ∪ (Icc ε R ∪ Ioi R)) :=
              measureReal_union_le _ _
          _ ≤ (νs n).real (Iio 0) + ((νs n).real (Icc 0 ε) +
                ((νs n).real (Icc ε R) + (νs n).real (Ioi R))) :=
              add_le_add le_rfl ((measureReal_union_le _ _).trans
                (add_le_add le_rfl (measureReal_union_le _ _)))
          _ = (νs n).real (Icc 0 ε) + (νs n).real (Icc ε R) + (νs n).real (Ioi R) := by
              rw [h0_real]; ring
      linarith
    have hlim_ge : 1 - ε - 2 / R ^ 2 ≤ ∫ x, f x ∂ν :=
      ge_of_tendsto (hweak f) (Eventually.of_forall hf_lower)
    linarith
  have hIoi_real : ν.real (Ioi 0) = 1 := by
    refine le_antisymm ?_ ?_
    · simpa [measureReal_def] using
        measureReal_mono (subset_univ (Ioi (0 : ℝ))) (measure_ne_top ν _)
    · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      set ε : ℝ := δ / 2
      have hε : 0 < ε := half_pos hδ
      set R : ℝ := max (ε + 1) (2 / Real.sqrt (δ / 2) + 1)
      have hR_ge1 : ε + 1 ≤ R := le_max_left _ _
      have hR_ge2 : 2 / Real.sqrt (δ / 2) + 1 ≤ R := le_max_right _ _
      have hsq_pos : 0 < Real.sqrt (δ / 2) := Real.sqrt_pos.mpr (half_pos hδ)
      have hR_pos : 0 < R := by linarith
      have hR_sq : 4 / (δ / 2) ≤ R ^ 2 := by
        have h1 : 2 / Real.sqrt (δ / 2) ≤ R := by linarith
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        rw [div_pow, Real.sq_sqrt (half_pos hδ).le] at h2
        linarith
      have htail_small : 2 / R ^ 2 ≤ δ / 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hR_pos)]
        rw [div_le_iff₀ (half_pos hδ)] at hR_sq
        nlinarith [half_pos hδ]
      have hge := hIoi_ge ε R hε hR_ge1
      dsimp only [ε] at hge
      linarith
  have hIoi_one : ν (Ioi 0) = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν (Ioi 0)), ← measureReal_def, hIoi_real,
      ENNReal.ofReal_one]
  have h0_zero : ν {0} = 0 := by
    have hdisj : Disjoint ({(0 : ℝ)}) (Ioi 0) := Set.disjoint_singleton_left.mpr (lt_irrefl 0)
    have hsum : ν {0} + ν (Ioi 0) ≤ ν univ := by
      rw [← measure_union hdisj measurableSet_Ioi]
      exact measure_mono (subset_univ _)
    rw [hIoi_one, hprob.measure_univ] at hsum
    exact nonpos_iff_eq_zero.mp (ENNReal.le_of_add_le_add_right ENNReal.one_ne_top
      (by rwa [zero_add]))
  exact ⟨h0_zero, hIoi_one⟩

end Papers.arxiv_2609_28503
