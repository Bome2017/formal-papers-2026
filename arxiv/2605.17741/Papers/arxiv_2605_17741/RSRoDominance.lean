module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumin Ma, Daniel Zhuoyu Long, Lijian Lu,
   "From Optimization to Satisficing: Robust Screening under Distributional Ambiguity",
   arXiv:2605.17741, https://arxiv.org/abs/2605.17741. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_17741/README.md.
-/

public import Papers.arxiv_2605_17741.BuyerSurplusPP
public import PaperLib.Statistics.Survival.MonotoneHazard
public import PaperLib.Statistics.Survival.HazardAging

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Repaired Hazard-Rate Sensitivity and RS–RO Dominance

Formalizes repaired **Appendix Lemma A-2** (`lem-ifr-sensitivity`) and **Theorem 5**
(`thm_universal-dominance-rs-ro`) of Shumin Ma, Daniel Zhuoyu Long, and Lijian Lu,
*From Optimization to Satisficing: Robust Screening under Distributional Ambiguity*
(`arXiv:2605.17741`), under standard Lean axioms: sensitivity factor `sensitivityTheta`,
monotone/convex hazard-rate classes (bridged to canonical `ProbabilityTheory.IsIFR` and
`ProbabilityTheory.hazardRate`), implicit differentiation of `isoRevLower`/`isoRevUpper`,
repaired Lemma A-2 + uniform sign counterexample, regular allocation single-crossing + boundary
remark at `v = 1`, and repaired Theorem 5 (buyer surplus dominance and payment single-crossing;
see `IHRCounterexample` for the explicit non-convex IHR counterexample).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal BigOperators

namespace Papers.arxiv_2605_17741

/-! ### 1. Iso-revenue sensitivity factor $\vartheta(\kappa)$ -/

/-- Iso-revenue sensitivity factor
$\vartheta(\kappa) = \frac{\kappa - \ln \kappa - 1}{1 / \kappa + \ln \kappa - 1}$. -/
noncomputable def sensitivityTheta (κ : ℝ) : ℝ :=
  (κ - Real.log κ - 1) / (1 / κ + Real.log κ - 1)

/-- Definitional unfolding of `sensitivityTheta`. -/
theorem sensitivityTheta_def (κ : ℝ) :
    sensitivityTheta κ = (κ - Real.log κ - 1) / (1 / κ + Real.log κ - 1) := by rfl

/-- Positivity of the denominator `1 / κ + log κ - 1` of `sensitivityTheta` for `1 < κ`. -/
theorem sensitivityTheta_den_pos {κ : ℝ} (hκ : 1 < κ) : 0 < 1 / κ + Real.log κ - 1 := by
  have hκ0 : 0 < κ := by linarith
  have hlog := Real.log_lt_sub_one_of_pos (one_div_pos.mpr hκ0)
    fun h ↦ by linarith [(div_eq_one_iff_eq hκ0.ne').mp h]
  rw [one_div]; rw [one_div, Real.log_inv] at hlog; linarith

/-- For every $\kappa > 1$, $\vartheta(\kappa) > 1$. -/
theorem one_lt_sensitivityTheta {κ : ℝ} (hκ : 1 < κ) : 1 < sensitivityTheta κ := by
  rw [sensitivityTheta_def, one_lt_div (sensitivityTheta_den_pos hκ)]
  suffices h : 0 < κ - κ⁻¹ - 2 * Real.log κ by rw [one_div]; linarith
  let g : ℝ → ℝ := fun t ↦ t - t⁻¹ - 2 * Real.log t
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (1 + (t ^ 2)⁻¹ - 2 / t) t := fun t ht ↦
    (((hasDerivAt_id t).sub (hasDerivAt_inv ht.out.ne')).sub
      ((Real.hasDerivAt_log ht.out.ne').const_mul 2)).congr_deriv (by ring)
  have hmono : StrictMonoOn g (Ici (1 : ℝ)) :=
    strictMonoOn_of_deriv_pos (convex_Ici 1)
      (fun t ht ↦ (hd t (zero_lt_one.trans_le ht)).continuousAt.continuousWithinAt) fun t ht ↦ by
        rw [interior_Ici] at ht; have ht0 : 0 < t := zero_lt_one.trans ht
        rw [(hd t ht0).deriv,
          show 1 + (t ^ 2)⁻¹ - 2 / t = (1 - t⁻¹) ^ 2 by field_simp [ht0.ne']; ring]
        exact sq_pos_of_ne_zero (sub_ne_zero.mpr fun h ↦ by
          linarith [inv_eq_one.mp h.symm, ht.out])
  simpa [g] using hmono (le_rfl : (1 : ℝ) ∈ Ici 1) hκ.le hκ

/-! ### 2. Increasing and convex hazard-rate classes -/

/-- `HasIncreasingHazardRate P₀ f` states that `P₀` has a regular density `f` continuous on
`(0, 1)` with non-decreasing hazard rate `x ↦ f x / ccdf P₀ x` on `(0, 1)`. -/
structure HasIncreasingHazardRate (P₀ : Measure ℝ) (f : ℝ → ℝ) : Prop
    extends HasRegularDensity P₀ f where
  /-- The density `f` is continuous on `(0, 1)`. -/
  continuousOn_f : ContinuousOn f (Ioo (0 : ℝ) 1)
  /-- The hazard rate `x ↦ f x / ccdf P₀ x` is non-decreasing on `(0, 1)`. -/
  monotoneOn_hazardRate : MonotoneOn (fun x ↦ f x / ccdf P₀ x) (Ioo (0 : ℝ) 1)

/-- `HasIncreasingConvexHazardRate P₀ f` strengthens `HasIncreasingHazardRate` by requiring that
the hazard rate `x ↦ f x / ccdf P₀ x` is convex on `(0, 1)`. -/
structure HasIncreasingConvexHazardRate (P₀ : Measure ℝ) (f : ℝ → ℝ) : Prop
    extends HasIncreasingHazardRate P₀ f where
  /-- The hazard rate `x ↦ f x / ccdf P₀ x` is convex on `(0, 1)`. -/
  convexOn_hazardRate : ConvexOn ℝ (Ioo (0 : ℝ) 1) (fun x ↦ f x / ccdf P₀ x)

/-- `uniformUnitDist` has increasing convex hazard rate $h(x) = (1 - x)^{-1}$ on `(0, 1)`. -/
theorem hasIncreasingConvexHazardRate_uniformUnitDist :
    HasIncreasingConvexHazardRate uniformUnitDist (fun _ ↦ 1) where
  toHasRegularDensity := hasRegularDensity_uniformUnitDist
  continuousOn_f := continuousOn_const
  monotoneOn_hazardRate := fun x hx y hy hxy ↦ by
    dsimp only; rw [ccdf_uniformUnitDist_of_mem_Icc ⟨hx.1.le, hx.2.le⟩,
      ccdf_uniformUnitDist_of_mem_Icc ⟨hy.1.le, hy.2.le⟩]
    exact one_div_le_one_div_of_le (sub_pos.mpr hy.2) (by linarith)
  convexOn_hazardRate := ⟨convex_Ioo 0 1, fun x hx y hy a b ha hb hab ↦ by
    have hxy : a * x + b * y ∈ Ioo (0 : ℝ) 1 := by
      simpa [smul_eq_mul] using convex_Ioo (0 : ℝ) 1 hx hy ha hb hab
    simp only [smul_eq_mul]; rw [ccdf_uniformUnitDist_of_mem_Icc ⟨hxy.1.le, hxy.2.le⟩,
      ccdf_uniformUnitDist_of_mem_Icc ⟨hx.1.le, hx.2.le⟩,
      ccdf_uniformUnitDist_of_mem_Icc ⟨hy.1.le, hy.2.le⟩]
    set u := 1 - x; set v := 1 - y
    have hu : 0 < u := sub_pos.mpr hx.2; have hv : 0 < v := sub_pos.mpr hy.2
    have hcomb : 1 - (a * x + b * y) = a * u + b * v := by dsimp [u, v]; nlinarith
    rw [hcomb, div_le_iff₀ (hcomb ▸ sub_pos.mpr hxy.2)]
    have hident : (a * (1 / u) + b * (1 / v)) * (a * u + b * v) - (a + b) ^ 2 =
        a * b * (u - v) ^ 2 / (u * v) := by field_simp [hu.ne', hv.ne']; ring
    rw [hab, one_pow] at hident; linarith [show 0 ≤ a * b * (u - v) ^ 2 / (u * v) by positivity]⟩

/-! ### 3. Differentiation of `postedRevenue`, `isoRevLower`, and `isoRevUpper` -/

/-- Under `HasRegularDensity P₀ f`, the complementary CDF `ccdf P₀` is continuous everywhere. -/
theorem continuous_ccdf_of_hasRegularDensity {P₀ : Measure ℝ} {f : ℝ → ℝ}
    (hf : HasRegularDensity P₀ f) : Continuous (ccdf P₀) := by
  have := hf.isUnitDist.isProbabilityMeasure; have := hf.noAtoms
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  rw [ContinuousAt, ← nhdsWithin_univ, ← Iio_union_Ici (a := x), nhdsWithin_union, tendsto_sup]
  exact ⟨leftCcdf_eq_ccdf_of_noAtoms P₀ x ▸ tendsto_ccdf_nhdsLT P₀ x, by
    rw [show ccdf P₀ = fun t ↦ 1 - ProbabilityTheory.cdf P₀ t from funext (ccdf_def P₀)]
    exact tendsto_const_nhds.sub ((ProbabilityTheory.cdf P₀).right_continuous x)⟩

private lemma ccdf_pos_of_hasRegularDensity {P₀ : Measure ℝ} {f : ℝ → ℝ}
    (hf : HasRegularDensity P₀ f) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < ccdf P₀ x := by
  have := hf.isUnitDist.isProbabilityMeasure; have := hf.noAtoms
  have hmono : StrictMonoOn (ProbabilityTheory.cdf P₀) (Icc (0 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (((continuous_const (y := (1 : ℝ))).sub (continuous_ccdf_of_hasRegularDensity hf)).congr
        fun t ↦ by dsimp; rw [ccdf_def]; ring).continuousOn fun t ht ↦ by
          rw [interior_Icc] at ht; rw [(hf.hasDerivAt_cdf t ht).deriv]; exact hf.density_pos t ht
  have hlt := hmono ⟨hx.1.le, hx.2.le⟩ ⟨zero_le_one, le_rfl⟩ hx.2
  rw [cdf_eq_one_of_one_le hf.isUnitDist le_rfl] at hlt; rw [ccdf_def]; linarith

/-- Under `HasRegularDensity P₀ f`, the canonical `ProbabilityTheory.hazardRate P₀ x` equals
`f x / ccdf P₀ x` on `(0, 1)`. -/
theorem HasRegularDensity.hazardRate_eq {P₀ : Measure ℝ} {f : ℝ → ℝ}
    (hf : HasRegularDensity P₀ f) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ProbabilityTheory.hazardRate P₀ x = f x / ccdf P₀ x :=
  ProbabilityTheory.hazardRate_eq_div_of_hasDerivAt (hf.hasDerivAt_cdf x hx)
    (ccdf_pos_of_hasRegularDensity hf hx)

/-- Under `HasIncreasingHazardRate P₀ f`, `ProbabilityTheory.hazardRate P₀ x = f x / ccdf P₀ x`
on `(0, 1)`. -/
theorem HasIncreasingHazardRate.hazardRate_eq {P₀ : Measure ℝ} {f : ℝ → ℝ}
    (h : HasIncreasingHazardRate P₀ f) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ProbabilityTheory.hazardRate P₀ x = f x / ccdf P₀ x :=
  h.toHasRegularDensity.hazardRate_eq hx

private lemma pos_survivalDomain_eq_Ioo {P₀ : Measure ℝ} {f : ℝ → ℝ}
    (hf : HasRegularDensity P₀ f) :
    {t : ℝ | 0 < t ∧ 0 < ProbabilityTheory.survivalFun P₀ t} = Ioo (0 : ℝ) 1 := by
  ext t; refine ⟨fun ht ↦ ⟨ht.1, by_contra fun hge ↦ ?_⟩,
    fun ht ↦ ⟨ht.1, ccdf_pos_of_hasRegularDensity hf ht⟩⟩
  have hz : ccdf P₀ t = 0 := ccdf_eq_zero_of_one_le hf.isUnitDist (not_lt.mp hge)
  rw [ccdf_eq_survivalFun] at hz; linarith [ht.2]

/-- Under `HasRegularDensity P₀ f`, canonical `ProbabilityTheory.IsIFR P₀` is equivalent to
monotonicity of `x ↦ f x / ccdf P₀ x` on `(0, 1)`. -/
theorem isIFR_iff_monotoneOn_hazardRate_of_hasRegularDensity {P₀ : Measure ℝ} {f : ℝ → ℝ}
    (hf : HasRegularDensity P₀ f) :
    ProbabilityTheory.IsIFR P₀ ↔ MonotoneOn (fun x ↦ f x / ccdf P₀ x) (Ioo (0 : ℝ) 1) := by
  have hiff := ProbabilityTheory.isIFR_iff_monotoneOn_hazard (μ := P₀) (f := f)
    (continuous_ccdf_of_hasRegularDensity hf).continuousOn
    fun t ht0 htS ↦ hf.hasDerivAt_cdf t ((pos_survivalDomain_eq_Ioo hf) ▸ ⟨ht0, htS⟩)
  rwa [pos_survivalDomain_eq_Ioo hf] at hiff

/-- Every `HasIncreasingHazardRate P₀ f` distribution satisfies canonical
`ProbabilityTheory.IsIFR`. -/
theorem HasIncreasingHazardRate.isIFR {P₀ : Measure ℝ} {f : ℝ → ℝ}
    (h : HasIncreasingHazardRate P₀ f) : ProbabilityTheory.IsIFR P₀ :=
  (isIFR_iff_monotoneOn_hazardRate_of_hasRegularDensity h.toHasRegularDensity).mpr
    h.monotoneOn_hazardRate

/-- Every `HasIncreasingConvexHazardRate P₀ f` distribution has convex canonical
`ProbabilityTheory.hazardRate P₀` on `(0, 1)` (and satisfies `ProbabilityTheory.IsIFR P₀`). -/
theorem HasIncreasingConvexHazardRate.convexOn_canonicalHazardRate {P₀ : Measure ℝ} {f : ℝ → ℝ}
    (h : HasIncreasingConvexHazardRate P₀ f) :
    ConvexOn ℝ (Ioo (0 : ℝ) 1) (ProbabilityTheory.hazardRate P₀) :=
  h.convexOn_hazardRate.congr fun _ hx ↦ (h.toHasIncreasingHazardRate.hazardRate_eq hx).symm

/-- Differentiability of `postedRevenue P₀` on `(0, 1)` under `HasRegularDensity P₀ f`:
$\mathcal{R}'_{P_0}(x) = \bar{P}_0(x) - x f(x)$. -/
theorem hasDerivAt_postedRevenue_of_hasRegularDensity {P₀ : Measure ℝ} {f : ℝ → ℝ}
    (hf : HasRegularDensity P₀ f) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (postedRevenue P₀) (ccdf P₀ x - x * f x) x := by
  have := hf.isUnitDist.isProbabilityMeasure; have := hf.noAtoms
  rw [show postedRevenue P₀ = fun y ↦ y * (1 - ProbabilityTheory.cdf P₀ y) from
    funext fun y ↦ by rw [postedRevenue_def, leftCcdf_eq_ccdf_of_noAtoms, ccdf_def]]
  exact ((hasDerivAt_id x).mul ((hf.hasDerivAt_cdf x hx).const_sub (1 : ℝ))).congr_deriv
    (by dsimp; rw [← ccdf_def]; ring)

/-- Interior and boundary monotonicity properties of `isoRevLower` and `isoRevUpper` for a
Myerson-regular distribution `P₀`. -/
theorem isoRev_endpoints_interior_and_mono {P₀ : Measure ℝ} (hreg : IsRegularDist P₀) :
    ∃ p₀ ∈ Ioo (0 : ℝ) 1,
      postedRevenue P₀ p₀ = maxPostedRevenue P₀ ∧
      StrictMonoOn (postedRevenue P₀) (Icc 0 p₀) ∧ StrictAntiOn (postedRevenue P₀) (Icc p₀ 1) ∧
      StrictMonoOn (isoRevLower P₀) (Icc 0 (maxPostedRevenue P₀)) ∧
      StrictAntiOn (isoRevUpper P₀) (Icc 0 (maxPostedRevenue P₀)) ∧
      (∀ c ∈ Icc (0 : ℝ) (maxPostedRevenue P₀),
        isoRevLower P₀ c ∈ Icc 0 p₀ ∧ isoRevUpper P₀ c ∈ Icc p₀ 1 ∧
        postedRevenue P₀ (isoRevLower P₀ c) = c ∧ postedRevenue P₀ (isoRevUpper P₀ c) = c) ∧
      (∀ c ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀),
        isoRevLower P₀ c ∈ Ioo 0 p₀ ∧ isoRevUpper P₀ c ∈ Ioo p₀ 1 ∧
        postedRevenue P₀ (isoRevLower P₀ c) = c ∧ postedRevenue P₀ (isoRevUpper P₀ c) = c) := by
  obtain ⟨f, hf⟩ := hreg; have := hf.isUnitDist.isProbabilityMeasure; have := hf.noAtoms
  obtain ⟨_, p₀, hp₀, hp₀_eq, hmono, hanti, hchar⟩ :=
    isoRev_characterization_of_isRegularDist ⟨f, hf⟩
  refine ⟨p₀, hp₀, hp₀_eq, hmono, hanti,
    fun c₁ hc₁ c₂ hc₂ hlt ↦ not_le.mp fun hge ↦ hlt.not_ge ((hchar c₁ hc₁).2.2.2.1 ▸
      (hchar c₂ hc₂).2.2.2.1 ▸ hmono.monotoneOn (hchar c₂ hc₂).1 (hchar c₁ hc₁).1 hge),
    fun c₁ hc₁ c₂ hc₂ hlt ↦ not_le.mp fun hle ↦ hlt.not_ge ((hchar c₁ hc₁).2.2.2.2.1 ▸
      (hchar c₂ hc₂).2.2.2.2.1 ▸ hanti.antitoneOn (hchar c₁ hc₁).2.1 (hchar c₂ hc₂).2.1 hle),
    fun c hc ↦ ⟨(hchar c hc).1, (hchar c hc).2.1, (hchar c hc).2.2.2.1, (hchar c hc).2.2.2.2.1⟩,
    fun c hc ↦ ?_⟩
  obtain ⟨hu_cc, hw_cc, _, hRu, hRw, -⟩ := hchar c ⟨hc.1.le, hc.2.le⟩
  exact ⟨⟨lt_of_le_of_ne hu_cc.1 fun h ↦ by
      rw [← h, postedRevenue_def, zero_mul] at hRu; linarith [hc.1],
    lt_of_le_of_ne hu_cc.2 fun h ↦ by rw [h, hp₀_eq] at hRu; linarith [hc.2]⟩,
    ⟨lt_of_le_of_ne hw_cc.1 fun h ↦ by rw [← h, hp₀_eq] at hRw; linarith [hc.2],
      lt_of_le_of_ne hw_cc.2 fun h ↦ by
        rw [h, postedRevenue_def, leftCcdf_eq_ccdf_of_noAtoms,
          ccdf_eq_zero_of_one_le hf.isUnitDist le_rfl, mul_zero] at hRw; linarith [hc.1]⟩,
    hRu, hRw⟩

/-- Under `HasRegularDensity P₀ f`, `deriv (postedRevenue P₀)` is strictly positive on `(0, p₀)`
and strictly negative on `(p₀, 1)` around the posted-revenue maximizer `p₀`. -/
theorem deriv_postedRevenue_sign_around_peak {P₀ : Measure ℝ} {f : ℝ → ℝ}
    (hf : HasRegularDensity P₀ f) {p₀ : ℝ} (hp₀ : p₀ ∈ Ioo (0 : ℝ) 1)
    (hp₀_eq : postedRevenue P₀ p₀ = maxPostedRevenue P₀) :
    (∀ x ∈ Ioo (0 : ℝ) p₀, 0 < deriv (postedRevenue P₀) x) ∧
    (∀ x ∈ Ioo p₀ 1, deriv (postedRevenue P₀) x < 0) := by
  have := hf.isUnitDist.isProbabilityMeasure
  have hp₀_d0 := (show IsLocalMax (postedRevenue P₀) p₀ by
      filter_upwards [Ioo_mem_nhds hp₀.1 hp₀.2] with x hx
      exact hp₀_eq.symm ▸ le_maxPostedRevenue P₀ ⟨hx.1.le, hx.2.le⟩).hasDerivAt_eq_zero
    (hasDerivAt_postedRevenue_of_hasRegularDensity hf hp₀)
  have hvirt0 : p₀ - ccdf P₀ p₀ / f p₀ = 0 := by field_simp [(hf.density_pos p₀ hp₀).ne']; linarith
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hp₀.2⟩
    have hv := hf.strictMonoOn_virtualVal hx01 hp₀ hx.2; dsimp only at hv
    rw [(hasDerivAt_postedRevenue_of_hasRegularDensity hf hx01).deriv]
    linarith [(lt_div_iff₀ (hf.density_pos x hx01)).mp (show x < ccdf P₀ x / f x by linarith)]
  · have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨hp₀.1.trans hx.1, hx.2⟩
    have hv := hf.strictMonoOn_virtualVal hp₀ hx01 hx.1; dsimp only at hv
    rw [(hasDerivAt_postedRevenue_of_hasRegularDensity hf hx01).deriv]
    linarith [(div_lt_iff₀ (hf.density_pos x hx01)).mp (show ccdf P₀ x / f x < x by linarith)]

/-- Under `HasRegularDensity P₀ f`, $\mathcal{R}'_{P_0}(u(c)) > 0$ for every $c \in (0, \Pi_0)$. -/
theorem deriv_postedRevenue_isoRevLower_pos {P₀ : Measure ℝ} {f : ℝ → ℝ}
    (hf : HasRegularDensity P₀ f) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀)) :
    0 < deriv (postedRevenue P₀) (isoRevLower P₀ c) := by
  obtain ⟨p₀, hp₀, hp₀_eq, _, _, _, _, _, hint⟩ := isoRev_endpoints_interior_and_mono ⟨f, hf⟩
  exact (deriv_postedRevenue_sign_around_peak hf hp₀ hp₀_eq).1 _ (hint c hc).1

/-- Under `HasRegularDensity P₀ f`, $\mathcal{R}'_{P_0}(w(c)) < 0$ for every $c \in (0, \Pi_0)$. -/
theorem deriv_postedRevenue_isoRevUpper_neg {P₀ : Measure ℝ} {f : ℝ → ℝ}
    (hf : HasRegularDensity P₀ f) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀)) :
    deriv (postedRevenue P₀) (isoRevUpper P₀ c) < 0 := by
  obtain ⟨p₀, hp₀, hp₀_eq, _, _, _, _, _, hint⟩ := isoRev_endpoints_interior_and_mono ⟨f, hf⟩
  exact (deriv_postedRevenue_sign_around_peak hf hp₀ hp₀_eq).2 _ (hint c hc).2.1

private lemma hasDerivAt_leftInv_of_strictMonoOn {f g : ℝ → ℝ} {a b c f' : ℝ}
    (hf : StrictMonoOn f (Icc a b)) (hg_mem : ∀ y ∈ Icc (f a) (f b), g y ∈ Icc a b)
    (hfg : ∀ y ∈ Icc (f a) (f b), f (g y) = y) (hc : c ∈ Ioo (f a) (f b))
    (hfd : HasDerivAt f f' (g c)) (hf' : f' ≠ 0) : HasDerivAt g (1 / f') c := by
  have hc_cc : c ∈ Icc (f a) (f b) := ⟨hc.1.le, hc.2.le⟩
  have hu_cc := hg_mem c hc_cc
  have ha_lt_u : a < g c :=
    lt_of_le_of_ne hu_cc.1 fun h ↦ by have := hfg c hc_cc; rw [← h] at this; linarith [hc.1]
  have hu_lt_b : g c < b :=
    lt_of_le_of_ne hu_cc.2 fun h ↦ by have := hfg c hc_cc; rw [h] at this; linarith [hc.2]
  have hab : a ≤ b := (ha_lt_u.trans hu_lt_b).le
  have hcont : ContinuousAt g c := Metric.continuousAt_iff.mpr fun ε hε ↦ by
    set l := max a (g c - ε); set r := min b (g c + ε)
    have hl : l ∈ Icc a b := ⟨le_max_left _ _, max_le hab (by linarith)⟩
    have hr : r ∈ Icc a b := ⟨le_min hab (by linarith), min_le_left _ _⟩
    have hfl : f l < c := hfg c hc_cc ▸ hf hl hu_cc (max_lt ha_lt_u (by linarith))
    have hfr : c < f r := hfg c hc_cc ▸ hf hu_cc hr (lt_min hu_lt_b (by linarith))
    refine ⟨min (c - f l) (f r - c), lt_min (sub_pos.mpr hfl) (sub_pos.mpr hfr), fun z hz ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hz ⊢
    have hlo : f l < z := by linarith [min_le_left (c - f l) (f r - c)]
    have hhi : z < f r := by linarith [min_le_right (c - f l) (f r - c)]
    have hz_cc : z ∈ Icc (f a) (f b) := ⟨(hf.monotoneOn ⟨le_rfl, hab⟩ hl hl.1).trans hlo.le,
      hhi.le.trans (hf.monotoneOn hr ⟨hab, le_rfl⟩ hr.2)⟩
    have h1 : l < g z := not_le.mp fun hle ↦ by
      linarith [hfg z hz_cc, hf.monotoneOn (hg_mem z hz_cc) hl hle]
    have h2 : g z < r := not_le.mp fun hle ↦ by
      linarith [hfg z hz_cc, hf.monotoneOn hr (hg_mem z hz_cc) hle]
    exact ⟨by linarith [le_max_right a (g c - ε)], by linarith [min_le_right b (g c + ε)]⟩
  simpa only [one_div] using hfd.of_local_left_inverse hcont hf'
    (by filter_upwards [Ioo_mem_nhds hc.1 hc.2] with y hy using hfg y ⟨hy.1.le, hy.2.le⟩)

/-- Implicit differentiation of the lower iso-revenue endpoint:
$u'(c) = 1 / \mathcal{R}'_{P_0}(u(c))$ for $c \in (0, \Pi_0)$. -/
theorem hasDerivAt_isoRevLower {P₀ : Measure ℝ} {f : ℝ → ℝ}
    (hf : HasRegularDensity P₀ f) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀)) :
    HasDerivAt (isoRevLower P₀) (1 / deriv (postedRevenue P₀) (isoRevLower P₀ c)) c := by
  obtain ⟨p₀, hp₀, hp₀_eq, hmono, _, _, _, hcc, hint⟩ := isoRev_endpoints_interior_and_mono ⟨f, hf⟩
  have hR0 : postedRevenue P₀ 0 = 0 := by simp [postedRevenue_def]
  have hR := hasDerivAt_postedRevenue_of_hasRegularDensity hf
    ⟨(hint c hc).1.1, (hint c hc).1.2.trans hp₀.2⟩
  exact hasDerivAt_leftInv_of_strictMonoOn hmono (fun y hy ↦ (hcc y (by rwa [hR0, hp₀_eq] at hy)).1)
    (fun y hy ↦ (hcc y (by rwa [hR0, hp₀_eq] at hy)).2.2.1) (by rwa [hR0, hp₀_eq])
    (hR.deriv ▸ hR) (deriv_postedRevenue_isoRevLower_pos hf hc).ne'

/-- Implicit differentiation of the upper iso-revenue endpoint:
$w'(c) = 1 / \mathcal{R}'_{P_0}(w(c))$ for $c \in (0, \Pi_0)$. -/
theorem hasDerivAt_isoRevUpper {P₀ : Measure ℝ} {f : ℝ → ℝ}
    (hf : HasRegularDensity P₀ f) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀)) :
    HasDerivAt (isoRevUpper P₀) (1 / deriv (postedRevenue P₀) (isoRevUpper P₀ c)) c := by
  have := hf.isUnitDist.isProbabilityMeasure; have := hf.noAtoms
  obtain ⟨p₀, hp₀, hp₀_eq, _, hanti, _, _, hcc, hint⟩ := isoRev_endpoints_interior_and_mono ⟨f, hf⟩
  have hR1 : postedRevenue P₀ 1 = 0 := by
    rw [postedRevenue_def, leftCcdf_eq_ccdf_of_noAtoms,
      ccdf_eq_zero_of_one_le hf.isUnitDist le_rfl, mul_zero]
  have hR := hasDerivAt_postedRevenue_of_hasRegularDensity hf
    ⟨hp₀.1.trans (hint c hc).2.1.1, (hint c hc).2.1.2⟩
  have hd_neg : HasDerivAt (fun y ↦ isoRevUpper P₀ (-y))
      (1 / -deriv (postedRevenue P₀) (isoRevUpper P₀ c)) (-c) :=
    hasDerivAt_leftInv_of_strictMonoOn (f := fun x ↦ -postedRevenue P₀ x)
      (fun _ hx _ hy hxy ↦ neg_lt_neg (hanti hx hy hxy))
      (fun y hy ↦ (hcc (-y) ⟨by linarith [hy.2, hR1], by linarith [hy.1, hp₀_eq]⟩).2.1)
      (fun y hy ↦ by
        rw [(hcc (-y) ⟨by linarith [hy.2, hR1], by linarith [hy.1, hp₀_eq]⟩).2.2.2, neg_neg])
      ⟨by linarith [hc.2, hp₀_eq], by linarith [hc.1, hR1]⟩
      (by simpa only [neg_neg] using (hR.deriv ▸ hR).neg)
      (neg_ne_zero.mpr (deriv_postedRevenue_isoRevUpper_neg hf hc).ne)
  simpa [Function.comp_def, neg_neg, div_neg] using
    (hd_neg.comp c (hasDerivAt_neg c)).congr_deriv (by ring)

/-! ### 4. Repaired Lemma A-2 and uniform sign counterexample -/

/-- **Repaired Appendix Lemma A-2 (`lem-ifr-sensitivity`)**: under an increasing and **convex**
hazard rate on `(0, 1)`, for every iso-revenue level $c \in (0, \Pi_0)$,
$\mathcal{R}'_{P_0}(u(c)) \le -\vartheta(w(c) / u(c)) \cdot \mathcal{R}'_{P_0}(w(c))$. -/
theorem lem_ifr_sensitivity_repaired {P₀ : Measure ℝ} {f : ℝ → ℝ}
    (hf : HasIncreasingConvexHazardRate P₀ f) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀)) :
    deriv (postedRevenue P₀) (isoRevLower P₀ c) ≤
      -sensitivityTheta (isoRevUpper P₀ c / isoRevLower P₀ c) *
        deriv (postedRevenue P₀) (isoRevUpper P₀ c) := by
  have := hf.isUnitDist.isProbabilityMeasure; have := hf.noAtoms
  obtain ⟨p₀, hp₀, _, _, _, _, _, _, hint⟩ :=
    isoRev_endpoints_interior_and_mono ⟨f, hf.toHasRegularDensity⟩
  obtain ⟨hu, hw, hRu, hRw⟩ := hint c hc
  set u := isoRevLower P₀ c; set w := isoRevUpper P₀ c; set κ := w / u
  let h : ℝ → ℝ := fun x ↦ f x / ccdf P₀ x
  have hu01 : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hp₀.2⟩
  have hw01 : w ∈ Ioo (0 : ℝ) 1 := ⟨hp₀.1.trans hw.1, hw.2⟩
  have huw : u < w := hu.2.trans hw.1; have hwu_pos : 0 < w - u := sub_pos.mpr huw
  have hκ : 1 < κ := (one_lt_div hu.1).mpr huw; have hκ0 : κ ≠ 0 := by linarith
  have hsub : Icc u w ⊆ Ioo (0 : ℝ) 1 := fun _ hx ↦ ⟨hu.1.trans_le hx.1, hx.2.trans_lt hw.2⟩
  have hcp : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < ccdf P₀ x := fun _ hx ↦
    ccdf_pos_of_hasRegularDensity hf.toHasRegularDensity hx
  have hcu_pos := hcp u hu01; have hcw_pos := hcp w hw01
  have hccdf_ratio : ccdf P₀ u / ccdf P₀ w = κ := by
    rw [postedRevenue_def, leftCcdf_eq_ccdf_of_noAtoms] at hRu hRw
    rw [div_eq_div_iff hcw_pos.ne' hu.1.ne']; linarith
  have hh_int : IntervalIntegrable h volume u w :=
    ((hf.continuousOn_f.mono hsub).div
      (continuous_ccdf_of_hasRegularDensity hf.toHasRegularDensity).continuousOn
      fun x hx ↦ (hcp x (hsub hx)).ne').intervalIntegrable_of_Icc huw.le
  have hint_eq : ∫ x in u..w, h x = Real.log κ := by
    have hG : ∀ x ∈ uIcc u w, HasDerivAt (fun t ↦ -Real.log (ccdf P₀ t)) (h x) x := fun x hx ↦ by
      rw [uIcc_of_le huw.le] at hx
      have hc_d : HasDerivAt (ccdf P₀) (-f x) x := by
        rw [show ccdf P₀ = fun t ↦ 1 - ProbabilityTheory.cdf P₀ t from funext fun _ ↦ ccdf_def _ _]
        exact (hf.hasDerivAt_cdf x (hsub hx)).const_sub 1
      exact ((hc_d.log (hcp x (hsub hx)).ne').neg).congr_deriv (by dsimp [h]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hh_int,
      ← hccdf_ratio, Real.log_div hcu_pos.ne' hcw_pos.ne']; ring
  set hbar := Real.log κ / (w - u)
  have hbar_le : hbar ≤ h w := by
    rw [div_le_iff₀ hwu_pos, ← hint_eq]
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
      intervalIntegral.integral_mono_on huw.le hh_int intervalIntegrable_const
        fun x hx ↦ hf.monotoneOn_hazardRate (hsub hx) hw01 hx.2
  have hbar_hh : hbar ≤ (h u + h w) / 2 := by
    rw [div_le_iff₀ hwu_pos, ← hint_eq]
    let c0 := (w * h u - u * h w) / (w - u); let c1 := (h w - h u) / (w - u)
    have hlin : IntervalIntegrable (fun x : ℝ ↦ c0 + c1 * x) volume u w :=
      (continuous_const.add (continuous_const.mul continuous_id')).intervalIntegrable u w
    have hpt : ∀ x ∈ Icc u w, h x ≤ c0 + c1 * x := fun x hx ↦ by
      have hconv := hf.convexOn_hazardRate.2 hu01 hw01
        (div_nonneg (sub_nonneg.mpr hx.2) hwu_pos.le) (div_nonneg (sub_nonneg.mpr hx.1) hwu_pos.le)
        (by field_simp [hwu_pos.ne']; ring)
      have hcomb : ((w - x) / (w - u)) • u + ((x - u) / (w - u)) • w = x := by
        simp only [smul_eq_mul]; field_simp [hwu_pos.ne']; ring
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv
      exact hconv.trans_eq (by dsimp only [h, c0, c1]; field_simp [hwu_pos.ne']; ring)
    refine (intervalIntegral.integral_mono_on huw.le hh_int hlin hpt).trans_eq ?_
    rw [intervalIntegral.integral_add intervalIntegrable_const
          ((continuous_id'.intervalIntegrable u w).const_mul c1),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp only [smul_eq_mul, c0, c1]; field_simp [hwu_pos.ne']; ring
  set a := 1 - u * hbar; set b := w * hbar - 1
  have hden0 := (sensitivityTheta_den_pos hκ).ne'
  have hb_eq : b = κ * (1 / κ + Real.log κ - 1) / (κ - 1) := by
    dsimp [b, hbar, κ]; field_simp [hu.1.ne', hwu_pos.ne', (hu.1.trans huw).ne']; ring
  have hb_pos : 0 < b :=
    hb_eq ▸ div_pos (mul_pos (by linarith) (sensitivityTheta_den_pos hκ)) (sub_pos.mpr hκ)
  have htheta_eq : sensitivityTheta κ = κ * a / b := by
    rw [sensitivityTheta_def, hb_eq, show a = (κ - 1 - Real.log κ) / (κ - 1) by
      dsimp [a, hbar, κ]; field_simp [hu.1.ne', hwu_pos.ne']]
    field_simp [hκ0, (sub_pos.mpr hκ).ne', hden0]; ring
  have hub_lt_wa : u * b < w * a := by
    have hb_lt : b < κ * a := (one_lt_div hb_pos).mp (htheta_eq ▸ one_lt_sensitivityTheta hκ)
    rw [show w = κ * u by dsimp [κ]; field_simp [hu.1.ne']]; nlinarith [hu.1]
  have hmain : 1 - u * h u ≤ (a / b) * (w * h w - 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hb_pos]
    set Δu := hbar - h u; set Δw := h w - hbar
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show Δu ≤ Δw by dsimp [Δu, Δw]; linarith) hu.1.le) hb_pos.le
    have h2 := mul_le_mul_of_nonneg_left hub_lt_wa.le (sub_nonneg.mpr hbar_le)
    nlinarith [show a + u * Δu = 1 - u * h u by dsimp [a, Δu]; ring,
      show b + w * Δw = w * h w - 1 by dsimp [b, Δw]; ring]
  have hdu : deriv (postedRevenue P₀) u = ccdf P₀ u * (1 - u * h u) := by
    rw [(hasDerivAt_postedRevenue_of_hasRegularDensity hf.toHasRegularDensity hu01).deriv]
    dsimp [h]; field_simp [hcu_pos.ne']
  have hdw : -deriv (postedRevenue P₀) w = ccdf P₀ w * (w * h w - 1) := by
    rw [(hasDerivAt_postedRevenue_of_hasRegularDensity hf.toHasRegularDensity hw01).deriv]
    dsimp [h]; field_simp [hcw_pos.ne']; ring
  have hcu : ccdf P₀ u = κ * ccdf P₀ w := by rw [← hccdf_ratio, div_mul_cancel₀ _ hcw_pos.ne']
  have hmul := mul_le_mul_of_nonneg_left hmain hcu_pos.le
  rw [← hdu, hcu] at hmul; rw [htheta_eq]
  exact hmul.trans_eq (by
    rw [show κ * ccdf P₀ w * (a / b * (w * h w - 1)) = (κ * a / b) * (ccdf P₀ w * (w * h w - 1))
      by ring, ← hdw]; ring)

/-- Counterexample to the literal positive-sign inequality in Eq. (`equ-ref-der-assumption`) of
Appendix Lemma A-2: on `uniformUnitDist`,
$\mathcal{R}'(u(c)) > 0 > \vartheta(w(c)/u(c)) \cdot \mathcal{R}'(w(c))$ for every
$c \in (0, 1 / 4)$. -/
theorem lem_ifr_sensitivity_sign_counterexample_uniform {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) (1 / 4)) :
    ¬ (deriv (postedRevenue uniformUnitDist) (isoRevLower uniformUnitDist c) ≤
      sensitivityTheta (isoRevUpper uniformUnitDist c / isoRevLower uniformUnitDist c) *
        deriv (postedRevenue uniformUnitDist) (isoRevUpper uniformUnitDist c)) := by
  have hc' : c ∈ Ioo (0 : ℝ) (maxPostedRevenue uniformUnitDist) := by
    rwa [maxPostedRevenue_uniformUnitDist]
  obtain ⟨_, _, _, _, _, _, _, _, hint⟩ :=
    isoRev_endpoints_interior_and_mono isRegularDist_uniformUnitDist
  have hκ : 1 < isoRevUpper uniformUnitDist c / isoRevLower uniformUnitDist c :=
    (one_lt_div (hint c hc').1.1).mpr ((hint c hc').1.2.trans (hint c hc').2.1.1)
  linarith [deriv_postedRevenue_isoRevLower_pos hasRegularDensity_uniformUnitDist hc',
    mul_neg_of_pos_of_neg (zero_lt_one.trans (one_lt_sensitivityTheta hκ))
      (deriv_postedRevenue_isoRevUpper_neg hasRegularDensity_uniformUnitDist hc')]

/-! ### 5. Single-interval regular decomposition and allocation single-crossing -/

/-- Closed-form ordering, fragility/scale identities, and allocation/payment formulas for the
regular RS–RO comparison at `0 < r < distMean P₀`. -/
theorem regular_rs_ro_setup {P₀ : Measure ℝ} (hreg : IsRegularDist P₀) {r : ℝ}
    (hr0 : 0 < r) (hrmu : r < distMean P₀) :
    let τ := roOptimalRev P₀ r; let kRS := rsOptimalFragility P₀ τ; let α := roOptimalAlpha P₀ r
    let piRS := piStar P₀ kRS; let uRS := isoRevLower P₀ piRS; let wRS := isoRevUpper P₀ piRS
    let uRO := isoRevLower P₀ τ; let wRO := isoRevUpper P₀ τ
    piRS ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀) ∧ τ ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀) ∧ piRS < τ ∧
    0 < uRS ∧ uRS < uRO ∧ uRO < wRO ∧ wRO < wRS ∧ wRS < 1 ∧ 0 < kRS ∧ kRS < α ∧
    kRS * Real.log (wRS / uRS) = 1 ∧ α * Real.log (wRO / uRO) = 1 ∧
    (∀ v, (optimalDirectMech P₀ kRS).q v = kRS * Real.log (min wRS (max uRS v) / uRS) ∧
      (optimalDirectMech P₀ kRS).m v = kRS * (min wRS (max uRS v) - uRS)) ∧
    (∀ v, (roOptimalMech P₀ r).q v = α * Real.log (min wRO (max uRO v) / uRO) ∧
      (roOptimalMech P₀ r).m v = α * (min wRO (max uRO v) - uRO)) := by
  have ⟨f, hf⟩ := hreg; have hP₀ := hf.isUnitDist
  set τ := roOptimalRev P₀ r; set kRS := rsOptimalFragility P₀ τ; set α := roOptimalAlpha P₀ r
  set piRS := piStar P₀ kRS; set uRS := isoRevLower P₀ piRS; set wRS := isoRevUpper P₀ piRS
  set uRO := isoRevLower P₀ τ; set wRO := isoRevUpper P₀ τ
  have hτ_Ioo : τ ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀) := by
    dsimp [τ]; rw [(roOptimalRev_eq_roMaxPostedRev hP₀ hr0 hrmu).2.2.1]
    exact roMaxPostedRev_mem_Ioo hP₀ hr0 hrmu
  have hmax : 0 < maxPostedRevenue P₀ := hτ_Ioo.1.trans hτ_Ioo.2
  have hkRS_pos : 0 < kRS := (minFragilityAdjRev_rsOptimalFragility hP₀ hτ_Ioo.1 hτ_Ioo.2).1
  have hpiRS_lt : piRS < τ := piStar_rsOptimalFragility_lt_roOptimalRev hP₀ hr0 hrmu
  have hpiRS_Ioo : piRS ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀) :=
    ⟨(piStar_pos_and_subdiff hP₀ hkRS_pos hmax).1, hpiRS_lt.trans hτ_Ioo.2⟩
  obtain ⟨_, _, _, _, _, hmono_u, hanti_w, _, hint⟩ := isoRev_endpoints_interior_and_mono hreg
  have huRS : 0 < uRS := (hint piRS hpiRS_Ioo).1.1
  have hu_lt : uRS < uRO :=
    hmono_u ⟨hpiRS_Ioo.1.le, hpiRS_Ioo.2.le⟩ ⟨hτ_Ioo.1.le, hτ_Ioo.2.le⟩ hpiRS_lt
  have huRO_lt_wRO : uRO < wRO := (hint τ hτ_Ioo).1.2.trans (hint τ hτ_Ioo).2.1.1
  have hw_lt : wRO < wRS :=
    hanti_w ⟨hpiRS_Ioo.1.le, hpiRS_Ioo.2.le⟩ ⟨hτ_Ioo.1.le, hτ_Ioo.2.le⟩ hpiRS_lt
  have hsum1 : ∀ {n : ℕ} (_ : n = 1) (g : Fin n → ℝ), ∑ i, g i = g ⟨0, by omega⟩ := by
    intro n hn g; subst hn; simp
  have hlog_RS : Real.log (wRS / uRS) = 1 / kRS := by
    have h1 := (prop_optimalPi_closed_form hP₀ hkRS_pos hmax
      (regularDisjointIsoIntervals hreg hpiRS_Ioo)).1
    rw [hsum1 (regularDisjointIsoIntervals_J hreg hpiRS_Ioo)] at h1
    simp only [regularDisjointIsoIntervals_u, regularDisjointIsoIntervals_w] at h1
    exact h1
  have hα_eq : α = 1 / Real.log (wRO / uRO) := by
    have h1 := (roOptimalMech_closed_form hP₀ hr0 hrmu
      (regularDisjointIsoIntervals hreg hτ_Ioo)).1
    rw [hsum1 (regularDisjointIsoIntervals_J hreg hτ_Ioo)] at h1
    simp only [regularDisjointIsoIntervals_u, regularDisjointIsoIntervals_w] at h1
    exact h1
  have hlog_RO_pos : 0 < Real.log (wRO / uRO) :=
    Real.log_pos ((one_lt_div (huRS.trans hu_lt)).mpr huRO_lt_wRO)
  have hlog_lt : Real.log (wRO / uRO) < Real.log (wRS / uRS) :=
    Real.log_lt_log (div_pos (huRS.trans (hu_lt.trans huRO_lt_wRO)) (huRS.trans hu_lt))
      (by rw [div_lt_div_iff₀ (huRS.trans hu_lt) huRS]; nlinarith)
  have hkRS_lt_α : kRS < α := by
    rw [hα_eq, lt_div_iff₀ hlog_RO_pos]
    simpa only [hlog_RS, mul_one_div_cancel hkRS_pos.ne'] using
      mul_lt_mul_of_pos_left hlog_lt hkRS_pos
  refine ⟨hpiRS_Ioo, hτ_Ioo, hpiRS_lt, huRS, hu_lt, huRO_lt_wRO, hw_lt, (hint piRS hpiRS_Ioo).2.1.2,
    hkRS_pos, hkRS_lt_α, by rw [hlog_RS, mul_one_div_cancel hkRS_pos.ne'],
    by rw [hα_eq, one_div_mul_cancel hlog_RO_pos.ne'], fun v ↦ ?_, fun v ↦ ?_⟩
  · have hcl := optimalDirectMech_eq_sum_clamped hP₀ hkRS_pos hmax
      (regularDisjointIsoIntervals hreg hpiRS_Ioo) v
    rw [hsum1 (regularDisjointIsoIntervals_J hreg hpiRS_Ioo),
      hsum1 (regularDisjointIsoIntervals_J hreg hpiRS_Ioo)] at hcl
    simp only [regularDisjointIsoIntervals_u, regularDisjointIsoIntervals_w] at hcl
    exact hcl
  · have hcl := (roOptimalMech_closed_form hP₀ hr0 hrmu
      (regularDisjointIsoIntervals hreg hτ_Ioo)).2.1 v
    rw [hsum1 (regularDisjointIsoIntervals_J hreg hτ_Ioo),
      hsum1 (regularDisjointIsoIntervals_J hreg hτ_Ioo)] at hcl
    simp only [regularDisjointIsoIntervals_u, regularDisjointIsoIntervals_w] at hcl
    exact hcl

private lemma clamped_singleCrossing {u₁ u₂ w₂ w₁ k₁ k₂ vc : ℝ} {g F₁ F₂ : ℝ → ℝ}
    (hu : u₁ < u₂) (huw : u₂ < w₂) (hw : w₂ < w₁) (hk₁ : 0 < k₁) (hk : k₁ < k₂)
    (hg : StrictMonoOn g (Icc u₁ w₁))
    (hF₁ : ∀ v, F₁ v = k₁ * (g (min w₁ (max u₁ v)) - g u₁))
    (hF₂ : ∀ v, F₂ v = k₂ * (g (min w₂ (max u₂ v)) - g u₂))
    (hvc : vc ∈ Ioo u₂ w₂) (hvc_eq : (k₂ - k₁) * g vc = k₂ * g u₂ - k₁ * g u₁)
    (htop : k₁ * (g w₁ - g u₁) ≤ k₂ * (g w₂ - g u₂)) :
    (∀ v, v ≤ vc → F₂ v ≤ F₁ v) ∧ (∀ v ∈ Ioo u₁ vc, F₂ v < F₁ v) ∧
    (∀ v, vc ≤ v → F₁ v ≤ F₂ v) ∧ (∀ v ∈ Ioo vc w₁, F₁ v < F₂ v) ∧
    (∀ v', (∀ v, v ≤ v' → F₂ v ≤ F₁ v) → (∀ v, v' ≤ v → F₁ v ≤ F₂ v) → v' = vc) := by
  have hu₁w₁ : u₁ < w₁ := hu.trans (huw.trans hw)
  have hdiff_in : ∀ v ∈ Icc u₂ w₂, F₁ v - F₂ v = (k₂ - k₁) * (g vc - g v) := fun v hv ↦ by
    rw [hF₁ v, hF₂ v, max_eq_right (hu.le.trans hv.1), min_eq_right (hv.2.trans hw.le),
      max_eq_right hv.1, min_eq_right hv.2]; linarith
  have hlo : ∀ v ∈ Ioo u₁ vc, F₂ v < F₁ v := fun v hv ↦ by
    rcases le_or_gt v u₂ with hle | hgt
    · rw [hF₂ v, max_eq_left hle, min_eq_right huw.le, sub_self, mul_zero,
        hF₁ v, max_eq_right hv.1.le, min_eq_right (hle.trans (huw.trans hw).le)]
      exact mul_pos hk₁ (sub_pos.mpr
        (hg ⟨le_rfl, hu₁w₁.le⟩ ⟨hv.1.le, (hv.2.trans (hvc.2.trans hw)).le⟩ hv.1))
    · have hgv := hg ⟨(hu.trans hgt).le, (hv.2.trans (hvc.2.trans hw)).le⟩
        ⟨(hu.trans hvc.1).le, (hvc.2.trans hw).le⟩ hv.2
      nlinarith [hdiff_in v ⟨hgt.le, hv.2.le.trans hvc.2.le⟩, sub_pos.mpr hk]
  have hhi : ∀ v ∈ Ioo vc w₁, F₁ v < F₂ v := fun v hv ↦ by
    rcases le_or_gt v w₂ with hle | hgt
    · have hgv := hg ⟨(hu.trans hvc.1).le, (hvc.2.trans hw).le⟩
        ⟨(hu.trans (hvc.1.trans hv.1)).le, hv.2.le⟩ hv.1
      nlinarith [hdiff_in v ⟨(hvc.1.trans hv.1).le, hle⟩, sub_pos.mpr hk]
    · rw [hF₂ v, max_eq_right (huw.le.trans hgt.le), min_eq_left hgt.le,
        hF₁ v, max_eq_right ((hu.trans huw).le.trans hgt.le), min_eq_right hv.2.le]
      have hgv := hg ⟨(hu.trans (huw.trans hgt)).le, hv.2.le⟩ ⟨hu₁w₁.le, le_rfl⟩ hv.2
      nlinarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hgv (g u₁)) hk₁]
  refine ⟨fun v hv ↦ ?_, hlo, fun v hv ↦ ?_, hhi, fun v' hv_le hv_ge ↦ ?_⟩
  · rcases le_or_gt v u₁ with h1 | h1
    · rw [hF₁ v, max_eq_left h1, min_eq_right hu₁w₁.le, sub_self, mul_zero,
        hF₂ v, max_eq_left (h1.trans hu.le), min_eq_right huw.le, sub_self, mul_zero]
    · rcases eq_or_lt_of_le hv with rfl | hlt
      · linarith [hdiff_in v ⟨hvc.1.le, hvc.2.le⟩]
      · exact (hlo v ⟨h1, hlt⟩).le
  · rcases le_or_gt w₁ v with h1 | h1
    · rw [hF₁ v, max_eq_right (hu₁w₁.le.trans h1), min_eq_left h1,
        hF₂ v, max_eq_right ((huw.trans hw).le.trans h1), min_eq_left (hw.le.trans h1)]; exact htop
    · rcases eq_or_lt_of_le hv with rfl | hlt
      · linarith [hdiff_in vc ⟨hvc.1.le, hvc.2.le⟩]
      · exact (hhi v ⟨hlt, h1⟩).le
  · rcases lt_trichotomy v' vc with hlt | hEq | hgt
    · have h1 : max u₁ v' < vc := max_lt (hu.trans hvc.1) hlt
      exact ((hlo ((max u₁ v' + vc) / 2) ⟨by linarith [le_max_left u₁ v'], by linarith⟩).not_ge
        (hv_ge _ (by linarith [le_max_right u₁ v']))).elim
    · exact hEq
    · have h1 : vc < min w₁ v' := lt_min (hvc.2.trans hw) hgt
      exact ((hhi ((vc + min w₁ v') / 2) ⟨by linarith, by linarith [min_le_left w₁ v']⟩).not_ge
        (hv_le _ (by linarith [min_le_right w₁ v']))).elim

/-- **Allocation single-crossing for every Myerson-regular distribution**: for every
`IsRegularDist P₀` and `0 < r < distMean P₀`, there is a unique crossing threshold
$v_q \in (u_{RO}^*, w_{RO}^*)$ such that $q_{RS}^*(v) \ge q_{RO}^*(v)$ for $v \le v_q$ (strict on
$(u_{RS}^*, v_q)$) and $q_{RS}^*(v) \le q_{RO}^*(v)$ for $v \ge v_q$ (strict on $(v_q, w_{RS}^*)$,
and $q_{RS}^*(v) = q_{RO}^*(v) = 1$ on $[w_{RS}^*, 1]$). -/
theorem thm_q_singleCrossing_regular {P₀ : Measure ℝ} (hreg : IsRegularDist P₀) {r : ℝ}
    (hr0 : 0 < r) (hrmu : r < distMean P₀) :
    let τ := roOptimalRev P₀ r; let kRS := rsOptimalFragility P₀ τ
    let qRS := (optimalDirectMech P₀ kRS).q; let qRO := (roOptimalMech P₀ r).q
    let uRS := isoRevLower P₀ (piStar P₀ kRS); let wRS := isoRevUpper P₀ (piStar P₀ kRS)
    let uRO := isoRevLower P₀ τ; let wRO := isoRevUpper P₀ τ
    ∃! v_q, v_q ∈ Ioo uRO wRO ∧
      (∀ v, v ≤ v_q → qRO v ≤ qRS v) ∧ (∀ v ∈ Ioo uRS v_q, qRO v < qRS v) ∧
      (∀ v, v_q ≤ v → qRS v ≤ qRO v) ∧ (∀ v ∈ Ioo v_q wRS, qRS v < qRO v) ∧
      (∀ v ∈ Icc wRS 1, qRS v = 1 ∧ qRO v = 1) := by
  obtain ⟨_, _, _, huRS, hu_lt, huRO_lt_wRO, hw_lt, _, hkRS, hkRS_lt_α, hkRS_log, hα_log,
    hRS_form, hRO_form⟩ := regular_rs_ro_setup hreg hr0 hrmu
  set τ := roOptimalRev P₀ r; set kRS := rsOptimalFragility P₀ τ; set α := roOptimalAlpha P₀ r
  set uRS := isoRevLower P₀ (piStar P₀ kRS); set wRS := isoRevUpper P₀ (piStar P₀ kRS)
  set uRO := isoRevLower P₀ τ; set wRO := isoRevUpper P₀ τ
  have huRO : 0 < uRO := huRS.trans hu_lt; have hwRO : 0 < wRO := huRO.trans huRO_lt_wRO
  have hwRS : 0 < wRS := hwRO.trans hw_lt; have hdiff_pos : 0 < α - kRS := sub_pos.mpr hkRS_lt_α
  let vq := Real.exp ((α * Real.log uRO - kRS * Real.log uRS) / (α - kRS))
  have hlog_vq : Real.log vq = (α * Real.log uRO - kRS * Real.log uRS) / (α - kRS) := Real.log_exp _
  have hvq_mem : vq ∈ Ioo uRO wRO := by
    rw [Real.log_div hwRS.ne' huRS.ne'] at hkRS_log; rw [Real.log_div hwRO.ne' huRO.ne'] at hα_log
    exact ⟨by rw [← Real.log_lt_log_iff huRO (Real.exp_pos _), hlog_vq, lt_div_iff₀ hdiff_pos]
              nlinarith [Real.log_lt_log huRS hu_lt],
      by rw [← Real.log_lt_log_iff (Real.exp_pos _) hwRO, hlog_vq, div_lt_iff₀ hdiff_pos]
         nlinarith [Real.log_lt_log hwRO hw_lt]⟩
  obtain ⟨hle_lo, hstrict_lo, hle_hi, hstrict_hi, huniq⟩ := clamped_singleCrossing
    (F₁ := (optimalDirectMech P₀ kRS).q) (F₂ := (roOptimalMech P₀ r).q) hu_lt huRO_lt_wRO
    hw_lt hkRS hkRS_lt_α (fun _ hx _ _ hxy ↦ Real.log_lt_log (huRS.trans_le hx.1) hxy)
    (fun v ↦ by
      rw [(hRS_form v).1,
        Real.log_div (lt_min hwRS (huRS.trans_le (le_max_left _ _))).ne' huRS.ne'])
    (fun v ↦ by
      rw [(hRO_form v).1,
        Real.log_div (lt_min hwRO (huRO.trans_le (le_max_left _ _))).ne' huRO.ne'])
    hvq_mem (by rw [hlog_vq, mul_div_cancel₀ _ hdiff_pos.ne'])
    (by rw [← Real.log_div hwRS.ne' huRS.ne', ← Real.log_div hwRO.ne' huRO.ne', hkRS_log, hα_log])
  exact ⟨vq, ⟨hvq_mem, hle_lo, hstrict_lo, hle_hi, hstrict_hi, fun v hv ↦
    ⟨by rw [(hRS_form v).1, max_eq_right ((hu_lt.trans (huRO_lt_wRO.trans hw_lt)).le.trans hv.1),
        min_eq_left hv.1, hkRS_log],
     by rw [(hRO_form v).1, max_eq_right ((huRO_lt_wRO.trans hw_lt).le.trans hv.1),
        min_eq_left (hw_lt.le.trans hv.1), hα_log]⟩⟩,
    fun v' hv' ↦ huniq v' hv'.2.1 hv'.2.2.2.1⟩

/-- **Boundary remark on the literal `iff` in Eq. (1112)**: for every regular distribution and
`0 < r < distMean P₀`, both mechanisms satisfy `q(1) = 1`, so no threshold `v_q ∈ [0, 1]` can
satisfy `qRO v ≤ qRS v ↔ v ≤ v_q` on all of `[0, 1]`. -/
theorem not_q_ge_iff_at_one_regular {P₀ : Measure ℝ} (hreg : IsRegularDist P₀) {r : ℝ}
    (hr0 : 0 < r) (hrmu : r < distMean P₀) :
    let τ := roOptimalRev P₀ r; let kRS := rsOptimalFragility P₀ τ
    (optimalDirectMech P₀ kRS).q 1 = 1 ∧ (roOptimalMech P₀ r).q 1 = 1 ∧
    ¬ ∃ v_q ∈ Icc (0 : ℝ) 1,
      ∀ v ∈ Icc (0 : ℝ) 1, (roOptimalMech P₀ r).q v ≤ (optimalDirectMech P₀ kRS).q v ↔ v ≤ v_q := by
  obtain ⟨_, _, _, huRS, hu_lt, huRO_lt_wRO, hw_lt, hwRS_lt1, _, _, _, _, _, _⟩ :=
    regular_rs_ro_setup hreg hr0 hrmu
  obtain ⟨vq, ⟨hvq_mem, _, _, _, hstrict_hi, htop⟩, _⟩ := thm_q_singleCrossing_regular hreg hr0 hrmu
  have h1 := htop 1 ⟨hwRS_lt1.le, le_rfl⟩
  refine ⟨h1.1, h1.2, fun ⟨v', hv'_mem, hiff⟩ ↦ ?_⟩
  have hv'_eq : v' = 1 :=
    le_antisymm hv'_mem.2 ((hiff 1 ⟨zero_le_one, le_rfl⟩).mp (by rw [h1.1, h1.2]))
  have hwRO_mem : isoRevUpper P₀ (roOptimalRev P₀ r) ∈ Icc (0 : ℝ) 1 :=
    ⟨(huRS.trans (hu_lt.trans huRO_lt_wRO)).le, (hw_lt.trans hwRS_lt1).le⟩
  exact (hstrict_hi _ ⟨hvq_mem.2, hw_lt⟩).not_ge ((hiff _ hwRO_mem).mpr (hv'_eq ▸ hwRO_mem.2))

/-! ### 6. Repaired Theorem 5: universal buyer surplus dominance and payment single-crossing -/

/-- Under `HasRegularDensity P₀ f` and the sign-corrected iso-revenue sensitivity condition,
$c \mapsto (w(c) - u(c)) / \ln(w(c) / u(c))$ is non-decreasing on $(0, \Pi_0)$. -/
theorem monotoneOn_isoRevWidth_div_log_of_sensitivity {P₀ : Measure ℝ} {f : ℝ → ℝ}
    (hf : HasRegularDensity P₀ f)
    (hsens : ∀ c ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀),
      deriv (postedRevenue P₀) (isoRevLower P₀ c) ≤
        -sensitivityTheta (isoRevUpper P₀ c / isoRevLower P₀ c) *
          deriv (postedRevenue P₀) (isoRevUpper P₀ c)) :
    MonotoneOn
      (fun c ↦ (isoRevUpper P₀ c - isoRevLower P₀ c) /
        Real.log (isoRevUpper P₀ c / isoRevLower P₀ c))
      (Ioo (0 : ℝ) (maxPostedRevenue P₀)) := by
  obtain ⟨_, _, _, _, _, _, _, _, hint⟩ := isoRev_endpoints_interior_and_mono ⟨f, hf⟩
  let φ : ℝ → ℝ := fun c ↦
    Real.log (isoRevUpper P₀ c / isoRevLower P₀ c) / (isoRevUpper P₀ c - isoRevLower P₀ c)
  have hφ_deriv : ∀ c ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀), ∃ d ≤ (0 : ℝ), HasDerivAt φ d c := by
    intro c hc; obtain ⟨hu, hw, _, _⟩ := hint c hc
    set u := isoRevLower P₀ c; set w := isoRevUpper P₀ c; set κ := w / u
    set Ru' := deriv (postedRevenue P₀) u; set Rw' := deriv (postedRevenue P₀) w
    have huw : u < w := hu.2.trans hw.1; have hw_pos : 0 < w := hu.1.trans huw
    have hwu_pos : 0 < w - u := sub_pos.mpr huw; have hκ : 1 < κ := (one_lt_div hu.1).mpr huw
    have hRu'_pos : 0 < Ru' := deriv_postedRevenue_isoRevLower_pos hf hc
    have hRw'_neg : Rw' < 0 := deriv_postedRevenue_isoRevUpper_neg hf hc
    have hdu := hasDerivAt_isoRevLower hf hc; have hdw := hasDerivAt_isoRevUpper hf hc
    have hlog_d : HasDerivAt (fun t ↦ Real.log (isoRevUpper P₀ t / isoRevLower P₀ t))
        ((1 / Rw') / w - (1 / Ru') / u) c :=
      ((hdw.div hdu hu.1.ne').log (div_pos hw_pos hu.1).ne').congr_deriv <| by
        change (((1 / Rw') * u - w * (1 / Ru')) / u ^ 2) / (w / u) = _
        field_simp [hu.1.ne', hw_pos.ne', hRu'_pos.ne', hRw'_neg.ne]
    set d := (((1 / Rw') / w - (1 / Ru') / u) * (w - u) -
        Real.log κ * (1 / Rw' - 1 / Ru')) / (w - u) ^ 2
    refine ⟨d, ?_, hlog_d.div (hdw.sub hdu) hwu_pos.ne'⟩
    set A := κ - Real.log κ - 1; set B := 1 / κ + Real.log κ - 1
    have hB_pos : 0 < B := sensitivityTheta_den_pos hκ
    have hBA : B * Ru' + A * Rw' ≤ 0 := by
      have hmul := mul_le_mul_of_nonneg_left (show Ru' ≤ -(A / B) * Rw' by
        simpa only [sensitivityTheta_def, A, B, κ, u, w, Ru', Rw'] using hsens c hc) hB_pos.le
      rw [show B * (-(A / B) * Rw') = -(A * Rw') by field_simp [hB_pos.ne']] at hmul; linarith
    rw [show d = (B * Ru' + A * Rw') / (-(Ru' * Rw') * (w - u) ^ 2) by
      dsimp only [d, A, B, κ]
      field_simp [hu.1.ne', hw_pos.ne', hwu_pos.ne', hRu'_pos.ne', hRw'_neg.ne]; ring]
    exact div_nonpos_of_nonpos_of_nonneg hBA (mul_nonneg (by nlinarith) (sq_nonneg _))
  have hφ_anti : AntitoneOn φ (Ioo (0 : ℝ) (maxPostedRevenue P₀)) :=
    antitoneOn_of_deriv_nonpos (convex_Ioo 0 (maxPostedRevenue P₀))
      (fun c hc ↦ (hφ_deriv c hc).choose_spec.2.continuousAt.continuousWithinAt)
      (fun c hc ↦
        (hφ_deriv c (interior_subset hc)).choose_spec.2.differentiableAt.differentiableWithinAt)
      (fun c hc ↦ by obtain ⟨d, hd_le, hd⟩ := hφ_deriv c (interior_subset hc); rwa [hd.deriv])
  intro c₁ hc₁ c₂ hc₂ hle; dsimp only
  have huw2 := (hint c₂ hc₂).1.2.trans (hint c₂ hc₂).2.1.1
  have hφ_pos : 0 < φ c₂ :=
    div_pos (Real.log_pos ((one_lt_div (hint c₂ hc₂).1.1).mpr huw2)) (sub_pos.mpr huw2)
  simpa only [φ, inv_div] using inv_anti₀ hφ_pos (hφ_anti hc₁ hc₂ hle)

/-- Repaired **Theorem 5** (`thm_universal-dominance-rs-ro`) dominance conclusion comparing RS and
RO at risk budget `r`: lower top payment, larger integrated allocation, weakly higher buyer
surplus for every $v \in [0, 1]$, and unique allocation and payment single-crossing thresholds
$v_q, v_m \in (u_{RO}^*, w_{RO}^*)$. -/
def RsRoDominance (P₀ : Measure ℝ) (r : ℝ) : Prop :=
  let τ := roOptimalRev P₀ r; let kRS := rsOptimalFragility P₀ τ
  let M_RS := optimalDirectMech P₀ kRS; let M_RO := roOptimalMech P₀ r
  let uRS := isoRevLower P₀ (piStar P₀ kRS); let wRS := isoRevUpper P₀ (piStar P₀ kRS)
  let uRO := isoRevLower P₀ τ; let wRO := isoRevUpper P₀ τ
  M_RS.m 1 ≤ M_RO.m 1 ∧ (∫ x in (0 : ℝ)..1, M_RO.q x) ≤ (∫ x in (0 : ℝ)..1, M_RS.q x) ∧
  (∀ v ∈ Icc (0 : ℝ) 1, M_RO.buyerSurplus v ≤ M_RS.buyerSurplus v) ∧
  (∃! v_q, v_q ∈ Ioo uRO wRO ∧
    (∀ v, v ≤ v_q → M_RO.q v ≤ M_RS.q v) ∧ (∀ v ∈ Ioo uRS v_q, M_RO.q v < M_RS.q v) ∧
    (∀ v, v_q ≤ v → M_RS.q v ≤ M_RO.q v) ∧ (∀ v ∈ Ioo v_q wRS, M_RS.q v < M_RO.q v) ∧
    (∀ v ∈ Icc wRS 1, M_RS.q v = 1 ∧ M_RO.q v = 1)) ∧
  (∃! v_m, v_m ∈ Ioo uRO wRO ∧
    (∀ v, v ≤ v_m → M_RO.m v ≤ M_RS.m v) ∧ (∀ v ∈ Ioo uRS v_m, M_RO.m v < M_RS.m v) ∧
    (∀ v, v_m ≤ v → M_RS.m v ≤ M_RO.m v) ∧ (∀ v ∈ Ioo v_m wRS, M_RS.m v < M_RO.m v) ∧
    (M_RS.m 1 < M_RO.m 1 → ∀ v ∈ Icc (0 : ℝ) 1, M_RO.m v ≤ M_RS.m v ↔ v ≤ v_m))

/-- Definitional unfolding of `RsRoDominance`. -/
theorem rsRoDominance_def (P₀ : Measure ℝ) (r : ℝ) :
    RsRoDominance P₀ r ↔
      let τ := roOptimalRev P₀ r; let kRS := rsOptimalFragility P₀ τ
      let M_RS := optimalDirectMech P₀ kRS; let M_RO := roOptimalMech P₀ r
      let uRS := isoRevLower P₀ (piStar P₀ kRS); let wRS := isoRevUpper P₀ (piStar P₀ kRS)
      let uRO := isoRevLower P₀ τ; let wRO := isoRevUpper P₀ τ
      M_RS.m 1 ≤ M_RO.m 1 ∧ (∫ x in (0 : ℝ)..1, M_RO.q x) ≤ (∫ x in (0 : ℝ)..1, M_RS.q x) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, M_RO.buyerSurplus v ≤ M_RS.buyerSurplus v) ∧
      (∃! v_q, v_q ∈ Ioo uRO wRO ∧
        (∀ v, v ≤ v_q → M_RO.q v ≤ M_RS.q v) ∧ (∀ v ∈ Ioo uRS v_q, M_RO.q v < M_RS.q v) ∧
        (∀ v, v_q ≤ v → M_RS.q v ≤ M_RO.q v) ∧ (∀ v ∈ Ioo v_q wRS, M_RS.q v < M_RO.q v) ∧
        (∀ v ∈ Icc wRS 1, M_RS.q v = 1 ∧ M_RO.q v = 1)) ∧
      (∃! v_m, v_m ∈ Ioo uRO wRO ∧
        (∀ v, v ≤ v_m → M_RO.m v ≤ M_RS.m v) ∧ (∀ v ∈ Ioo uRS v_m, M_RO.m v < M_RS.m v) ∧
        (∀ v, v_m ≤ v → M_RS.m v ≤ M_RO.m v) ∧ (∀ v ∈ Ioo v_m wRS, M_RS.m v < M_RO.m v) ∧
        (M_RS.m 1 < M_RO.m 1 → ∀ v ∈ Icc (0 : ℝ) 1, M_RO.m v ≤ M_RS.m v ↔ v ≤ v_m)) := by rfl

/-- **Repaired Theorem 5 (`thm_universal-dominance-rs-ro`) under the sensitivity condition**:
for any `HasRegularDensity P₀ f` satisfying
$\mathcal{R}'(u(c)) \le -\vartheta(w(c)/u(c)) \mathcal{R}'(w(c))$ on $(0, \Pi_0)$ and every
$r \in (0, \mu(P_0))$, `RsRoDominance P₀ r` holds. -/
theorem thm_rs_ro_dominance_of_sensitivity {P₀ : Measure ℝ} {f : ℝ → ℝ}
    (hf : HasRegularDensity P₀ f)
    (hsens : ∀ c ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀),
      deriv (postedRevenue P₀) (isoRevLower P₀ c) ≤
        -sensitivityTheta (isoRevUpper P₀ c / isoRevLower P₀ c) *
          deriv (postedRevenue P₀) (isoRevUpper P₀ c))
    {r : ℝ} (hr0 : 0 < r) (hrmu : r < distMean P₀) :
    RsRoDominance P₀ r := by
  have hreg : IsRegularDist P₀ := ⟨f, hf⟩; have hP₀ := hf.isUnitDist
  obtain ⟨hpiRS_Ioo, hτ_Ioo, hpiRS_lt, huRS, hu_lt, huRO_lt_wRO, hw_lt, hwRS_lt1, hkRS, hkRS_lt_α,
    hkRS_log, hα_log, hRS_form, hRO_form⟩ := regular_rs_ro_setup hreg hr0 hrmu
  set τ := roOptimalRev P₀ r; set kRS := rsOptimalFragility P₀ τ; set α := roOptimalAlpha P₀ r
  set M_RS := optimalDirectMech P₀ kRS; set M_RO := roOptimalMech P₀ r
  set uRS := isoRevLower P₀ (piStar P₀ kRS); set wRS := isoRevUpper P₀ (piStar P₀ kRS)
  set uRO := isoRevLower P₀ τ; set wRO := isoRevUpper P₀ τ
  have hzn_RS := isZeroNormalized_optimalDirectMech hP₀ hkRS (hτ_Ioo.1.trans hτ_Ioo.2)
  have hzn_RO := (roOptimalRev_eq_roMaxPostedRev hP₀ hr0 hrmu).1
  have hmRS1_val : M_RS.m 1 = kRS * (wRS - uRS) := by
    rw [(hRS_form 1).2, max_eq_right (hu_lt.trans (huRO_lt_wRO.trans (hw_lt.trans hwRS_lt1))).le,
      min_eq_left hwRS_lt1.le]
  have hmRO1_val : M_RO.m 1 = α * (wRO - uRO) := by
    rw [(hRO_form 1).2, max_eq_right (huRO_lt_wRO.trans (hw_lt.trans hwRS_lt1)).le,
      min_eq_left (hw_lt.trans hwRS_lt1).le]
  have hm1_le : M_RS.m 1 ≤ M_RO.m 1 := by
    rw [show M_RS.m 1 = (wRS - uRS) / Real.log (wRS / uRS) by
        rw [hmRS1_val, eq_div_iff (Real.log_pos ((one_lt_div huRS).mpr
          (hu_lt.trans (huRO_lt_wRO.trans hw_lt)))).ne']; linear_combination (wRS - uRS) * hkRS_log,
      show M_RO.m 1 = (wRO - uRO) / Real.log (wRO / uRO) by
        rw [hmRO1_val, eq_div_iff (Real.log_pos ((one_lt_div (huRS.trans hu_lt)).mpr
          huRO_lt_wRO)).ne']; linear_combination (wRO - uRO) * hα_log]
    exact monotoneOn_isoRevWidth_div_log_of_sensitivity hf hsens hpiRS_Ioo hτ_Ioo hpiRS_lt.le
  obtain ⟨vq, ⟨_, hq_le_lo, _, hq_le_hi, _, hq_top⟩, _⟩ :=
    thm_q_singleCrossing_regular hreg hr0 hrmu
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hint1_le : (∫ x in (0 : ℝ)..1, M_RO.q x) ≤ ∫ x in (0 : ℝ)..1, M_RS.q x := by
    have hRO1 := hzn_RO.buyerSurplus_eq_integral h1; have hRS1 := hzn_RS.buyerSurplus_eq_integral h1
    rw [DirectMechanism.buyerSurplus_def, (hq_top 1 ⟨hwRS_lt1.le, le_rfl⟩).2, one_mul] at hRO1
    rw [DirectMechanism.buyerSurplus_def, (hq_top 1 ⟨hwRS_lt1.le, le_rfl⟩).1, one_mul] at hRS1
    linarith
  have hsurp : ∀ v ∈ Icc (0 : ℝ) 1, M_RO.buyerSurplus v ≤ M_RS.buyerSurplus v := fun v hv ↦ by
    have hint : ∀ {M : DirectMechanism}, M.IsZeroNormalized → ∀ {a b : ℝ},
        a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → IntervalIntegrable M.q volume a b :=
      fun {_} hM {_ _} ha hb ↦ (hM.1.monotoneOn_q.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
    rw [hzn_RO.buyerSurplus_eq_integral hv, hzn_RS.buyerSurplus_eq_integral hv]
    rcases le_total v vq with hvvq | hvqv
    · exact intervalIntegral.integral_mono_on hv.1 (hint hzn_RO h0 hv) (hint hzn_RS h0 hv)
        fun x hx ↦ hq_le_lo x (hx.2.trans hvvq)
    · linarith [intervalIntegral.integral_add_adjacent_intervals (hint hzn_RS h0 hv)
          (hint hzn_RS hv h1),
        intervalIntegral.integral_add_adjacent_intervals (hint hzn_RO h0 hv) (hint hzn_RO hv h1),
        intervalIntegral.integral_mono_on hv.2 (hint hzn_RS hv h1) (hint hzn_RO hv h1)
          fun x hx ↦ hq_le_hi x (hvqv.trans hx.1)]
  have hdiff_pos : 0 < α - kRS := sub_pos.mpr hkRS_lt_α
  let vm := (α * uRO - kRS * uRS) / (α - kRS)
  have hvm_mem : vm ∈ Ioo uRO wRO := ⟨by dsimp [vm]; rw [lt_div_iff₀ hdiff_pos]; nlinarith, by
    dsimp [vm]; rw [div_lt_iff₀ hdiff_pos]
    have hlt := mul_lt_mul_of_pos_left (sub_lt_sub_right hw_lt uRS) hkRS
    linarith [hm1_le, hmRS1_val, hmRO1_val]⟩
  obtain ⟨hm_le_lo, hm_strict_lo, hm_le_hi, hm_strict_hi, hm_uniq⟩ :=
    clamped_singleCrossing (g := id) hu_lt huRO_lt_wRO hw_lt hkRS hkRS_lt_α
      (fun _ _ _ _ hxy ↦ hxy) (fun v ↦ (hRS_form v).2) (fun v ↦ (hRO_form v).2) hvm_mem
      (by dsimp [vm]; exact mul_div_cancel₀ _ hdiff_pos.ne')
      (by dsimp only [id]; linarith [hm1_le, hmRS1_val, hmRO1_val])
  exact ⟨hm1_le, hint1_le, hsurp, thm_q_singleCrossing_regular hreg hr0 hrmu,
    ⟨vm, ⟨hvm_mem, hm_le_lo, hm_strict_lo, hm_le_hi, hm_strict_hi, fun hstrict v _ ↦
      ⟨fun hle ↦ not_lt.mp fun hgt ↦ (lt_or_ge v wRS).elim
        (fun hlt ↦ (hm_strict_hi v ⟨hgt, hlt⟩).not_ge hle) fun hge ↦ by
          rw [(hRS_form v).2, max_eq_right ((hu_lt.trans (huRO_lt_wRO.trans hw_lt)).le.trans hge),
            min_eq_left hge, (hRO_form v).2, max_eq_right ((huRO_lt_wRO.trans hw_lt).le.trans hge),
            min_eq_left (hw_lt.le.trans hge)] at hle
          linarith [hstrict, hmRS1_val, hmRO1_val], hm_le_lo v⟩⟩,
      fun v' hv' ↦ hm_uniq v' hv'.2.1 hv'.2.2.2.1⟩⟩

/-- **Repaired Theorem 5 (`thm_universal-dominance-rs-ro`) under increasing convex hazard rate**:
corollary combining `lem_ifr_sensitivity_repaired` and `thm_rs_ro_dominance_of_sensitivity`. -/
theorem thm_rs_ro_dominance_of_increasingConvexHazardRate {P₀ : Measure ℝ} {f : ℝ → ℝ}
    (hf : HasIncreasingConvexHazardRate P₀ f) {r : ℝ} (hr0 : 0 < r) (hrmu : r < distMean P₀) :
    RsRoDominance P₀ r :=
  thm_rs_ro_dominance_of_sensitivity hf.toHasRegularDensity
    (fun _ hc ↦ lem_ifr_sensitivity_repaired hf hc) hr0 hrmu

/-- Instantiation of repaired **Theorem 5** on `uniformUnitDist` for every `0 < r < 1 / 2`. -/
theorem thm_rs_ro_dominance_uniformUnitDist {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    RsRoDominance uniformUnitDist r :=
  thm_rs_ro_dominance_of_increasingConvexHazardRate hasIncreasingConvexHazardRate_uniformUnitDist
    hr0 (by rw [distMean_uniformUnitDist]; exact hr1)

end Papers.arxiv_2605_17741
