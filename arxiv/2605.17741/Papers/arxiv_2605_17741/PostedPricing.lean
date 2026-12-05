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

public import Papers.arxiv_2605_17741.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Deterministic Posted Pricing under the Robust Satisficing Framework

Formalization of deterministic posted-price (PP) mechanisms within the distributionally robust
satisficing (RS) framework across general, continuous, Myerson-regular, uniform, and quadratic
reference distributions, formalized under standard Lean axioms.

## Main declarations

- **Fragility-adjusted PP revenue & bounds**: `ppFragilityAdjRev`, `ppMaxFragilityAdjRev`,
  `sInf_postedPrice_transport_eq_min`, `ppFragilityAdjRev_eq_add_setIntegral`,
  `ppFragilityAdjRev_eq_add_intervalIntegral`, `ppFragilityAdjRev_eq_mul_integral_ccdf`,
  `exists_isGreatest_ppFragilityAdjRev`, `div_add_one_mul_maxPostedRevenue_le_ppMaxFragilityAdjRev`,
  `ppMaxFragilityAdjRev_le_mul_log_maxPostedRevenue`, `ppMaxFragilityAdjRev_lt_maxPostedRevenue`,
  `tendsto_ppMaxFragilityAdjRev_atTop`.
- **General RS-PP equivalence**: `sInf_postedRevenue_add_wassersteinDist_eq`,
  `isRSPPFeasible_iff_le_ppFragilityAdjRev`, `rsPPOptimalFragility_eq_continuous`,
  `exists_isRSPPFeasible_iff_lt_maxPostedRevenue`, `not_exists_isRSPPFeasible_at_maxPostedRevenue`,
  `isLeast_rsPPOptimalFragility`, `ppMaxFragilityAdjRev_rsPPOptimalFragility`.
- **Myerson regularity & uniform/quadratic solutions**: `HasRegularDensity`, `IsRegularDist`,
  `hasRegularDensity_of_monotoneOn_hazardRate`, `isoRevLower`, `isoRevUpper`,
  `strictAntiOn_isoRevRatio_of_isRegularDist`, `existsUnique_isoRevRatio_eq`,
  `unique_max_ppFragilityAdjRev_of_isRegularDist`,
  `strictMonoOn_ppMaxFragilityAdjRev_of_isRegularDist`, `quadUnitDist`,
  `hasRegularDensity_quadUnitDist`, `ppMaxFragilityAdjRev_uniformUnitDist`,
  `rsPPOptimalFragility_uniformUnitDist`, `isRSPPFeasible_uniformUnitDist_opt`,
  `not_exists_isRSPPFeasible_uniformUnitDist_quarter`,
  `not_concaveOn_ppFragilityAdjRev_uniformUnitDist`.

## Source correspondence & errata

`robust-mechanism.tex`: Subsection 4.2.1 (`\label{sec-opt-PP-rs}`,
lines 634–709, Propositions 3–4) and Appendix proofs (lines 1593–1626; see `DiscretePostedPricing`
for Propositions 5–6). Errata: (1) for $\Pi_0 > 0$ and finite $k > 0$,
$\rho^{PP*}(k) \le k \ln(1 + 1/k)\Pi_0 < \Pi_0$, so $\tau = \Pi_0$ has no feasible finite $k > 0$
(strict $\tau < \Pi_0$ matches lines 1677, 1679); (2) $p \mapsto \rho^{PP}$ is not concave on
$[0, 1]$ without regularity.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_17741

/-! ### 1. Fragility-adjusted posted-price revenue and universal bounds -/

/-- Fragility-adjusted posted-price revenue $\rho^{PP}(p, k) = \int \min\{p, k(v - p)^+\}\,dP_0$. -/
noncomputable def ppFragilityAdjRev (P₀ : Measure ℝ) (p k : ℝ) : ℝ :=
  ∫ v, min p (k * max (v - p) 0) ∂P₀

/-- Definitional unfolding of `ppFragilityAdjRev`. -/
theorem ppFragilityAdjRev_def (P₀ : Measure ℝ) (p k : ℝ) :
    ppFragilityAdjRev P₀ p k = ∫ v, min p (k * max (v - p) 0) ∂P₀ := rfl

/-- Maximum fragility-adjusted posted-price revenue $\sup_{p \in [0,1]} \rho^{PP}(p,k)$. -/
noncomputable def ppMaxFragilityAdjRev (P₀ : Measure ℝ) (k : ℝ) : ℝ :=
  sSup ((fun p ↦ ppFragilityAdjRev P₀ p k) '' Icc (0 : ℝ) 1)

/-- Definitional unfolding of `ppMaxFragilityAdjRev`. -/
theorem ppMaxFragilityAdjRev_def (P₀ : Measure ℝ) (k : ℝ) :
    ppMaxFragilityAdjRev P₀ k = sSup ((fun p ↦ ppFragilityAdjRev P₀ p k) '' Icc (0 : ℝ) 1) := rfl

private theorem integrable_min_pp (P₀ : Measure ℝ) [IsFiniteMeasure P₀] (p : ℝ) {k : ℝ}
    (hk : 0 ≤ k) : Integrable (fun v : ℝ ↦ min p (k * max (v - p) 0)) P₀ := by
  have hcont : Continuous (fun v : ℝ ↦ min p (k * max (v - p) 0)) :=
    continuous_const.min (continuous_const.mul ((continuous_id.sub continuous_const).max
      continuous_const))
  refine (integrable_const |p|).mono' hcont.aestronglyMeasurable (.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs]
  have hk0 : 0 ≤ k * max (v - p) 0 := mul_nonneg hk (le_max_right _ _)
  rcases le_total p 0 with hp0 | hp0
  · rw [min_eq_left (hp0.trans hk0), abs_of_nonpos hp0]
  · rw [abs_of_nonneg (le_min hp0 hk0), abs_of_nonneg hp0]; exact min_le_left _ _

private theorem min_pp_le_transport_obj {p k : ℝ} (hp : 0 ≤ p) (hk : 0 ≤ k) (v x : ℝ) :
    min p (k * max (v - p) 0) ≤ (if p ≤ x then p else 0) + k * |x - v| := by
  have hk_abs : 0 ≤ k * |x - v| := mul_nonneg hk (abs_nonneg _)
  split_ifs with hpx
  · exact (min_le_left _ _).trans (le_add_of_nonneg_right hk_abs)
  · rw [zero_add]; rcases le_or_gt v p with hvp | hpv
    · rw [max_eq_right (sub_nonpos.mpr hvp), mul_zero, min_eq_right hp]; exact hk_abs
    · rw [max_eq_left (sub_nonneg.mpr hpv.le), abs_of_neg (by linarith [lt_of_not_ge hpx])]
      exact (min_le_right _ _).trans
        (mul_le_mul_of_nonneg_left (by linarith [lt_of_not_ge hpx]) hk)

/-- Pointwise inner transport minimization:
$\inf_{x \in [0, 1]} [p \mathbf{1}_{x \ge p} + k|x - v|] = \min\{p, k(v - p)^+\}$. -/
theorem sInf_postedPrice_transport_eq_min {p v k : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (hk : 0 ≤ k) :
    sInf ((fun x ↦ (if p ≤ x then p else 0) + k * |x - v|) '' Icc (0 : ℝ) 1) =
      min p (k * max (v - p) 0) := by
  let S := (fun x ↦ (if p ≤ x then p else 0) + k * |x - v|) '' Icc (0 : ℝ) 1
  have hlb : ∀ y ∈ S, min p (k * max (v - p) 0) ≤ y := by
    rintro _ ⟨x, _, rfl⟩; exact min_pp_le_transport_obj hp.1 hk v x
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
    (le_csInf ((nonempty_Icc.mpr zero_le_one).image _) hlb)
  rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
  · linarith [csInf_le ⟨_, hlb⟩ (⟨v, hv, by simp⟩ : (0 : ℝ) ∈ S),
      min_eq_left (mul_nonneg hk (le_max_right (v - 0) 0))]
  · rcases le_or_gt p (k * max (v - p) 0) with hmin | hmin
    · have hpv : p ≤ v := by
        by_contra h; rw [max_eq_right (by linarith), mul_zero] at hmin; linarith
      have hmem : p ∈ S := ⟨v, hv, by simp [hpv]⟩
      rw [min_eq_left hmin]; linarith [csInf_le ⟨_, hlb⟩ hmem]
    · rw [min_eq_right hmin.le]; rcases lt_or_ge v p with hvp | hpv
      · have hmem : (0 : ℝ) ∈ S := ⟨v, hv, by simp [not_le.mpr hvp]⟩
        rw [max_eq_right (sub_nonpos.mpr hvp.le), mul_zero]; linarith [csInf_le ⟨_, hlb⟩ hmem]
      · let ε := min p (δ / (k + 1))
        have hε_pos : 0 < ε := lt_min hp_pos (div_pos hδ (by linarith))
        have hx_mem : p - ε ∈ Icc (0 : ℝ) 1 :=
          ⟨by linarith [min_le_left p (δ / (k + 1))], by linarith [hp.2]⟩
        have hnot : ¬ p ≤ p - ε := by linarith
        have hmem : k * (v - p + ε) ∈ S := ⟨p - ε, hx_mem, by
          simp only [hnot, ↓reduceIte, zero_add]; rw [abs_of_neg (by linarith)]; ring⟩
        have hkε : k * ε ≤ δ := (mul_le_mul_of_nonneg_left (min_le_right _ _) hk).trans
          (by rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; nlinarith)
        rw [max_eq_left (sub_nonneg.mpr hpv)]; linarith [csInf_le ⟨_, hlb⟩ hmem]

private theorem ppFragilityAdjRev_zero_left (P₀ : Measure ℝ) {k : ℝ} (hk : 0 ≤ k) :
    ppFragilityAdjRev P₀ 0 k = 0 := by
  rw [ppFragilityAdjRev, show (fun v : ℝ ↦ min (0 : ℝ) (k * max (v - 0) 0)) = 0 from
    funext fun _ ↦ min_eq_left (mul_nonneg hk (le_max_right _ _))]; simp

private theorem ppFragilityAdjRev_zero_right (P₀ : Measure ℝ) {p : ℝ} (hp : 0 ≤ p) :
    ppFragilityAdjRev P₀ p 0 = 0 := by rw [ppFragilityAdjRev]; simp [min_eq_right hp]

private theorem ppFragilityAdjRev_nonneg (P₀ : Measure ℝ) {p k : ℝ} (hp : 0 ≤ p) (hk : 0 ≤ k) :
    0 ≤ ppFragilityAdjRev P₀ p k :=
  integral_nonneg fun _ ↦ le_min hp (mul_nonneg hk (le_max_right _ _))

private theorem min_pp_eq_indicator_add {p k : ℝ} (hp : 0 ≤ p) (hk : 0 < k) (v : ℝ) :
    min p (k * max (v - p) 0) =
      (Ico p ((1 + 1 / k) * p)).indicator (fun u ↦ k * (u - p)) v +
        (Ici ((1 + 1 / k) * p)).indicator (fun _ ↦ p) v := by
  have hp_le : p ≤ (1 + 1 / k) * p := by
    linarith [div_nonneg hp hk.le, show (1 + 1 / k) * p = p + p / k by ring]
  rcases lt_or_ge v p with hvp | hpv
  · rw [max_eq_right (sub_nonpos.mpr hvp.le), mul_zero, min_eq_right hp,
      indicator_of_notMem (show v ∉ Ico p ((1 + 1 / k) * p) from fun h ↦ hvp.not_ge h.1),
      indicator_of_notMem
        (show v ∉ Ici ((1 + 1 / k) * p) from fun h ↦ (hvp.trans_le hp_le).not_ge h), add_zero]
  · rw [max_eq_left (sub_nonneg.mpr hpv)]
    rcases lt_or_ge v ((1 + 1 / k) * p) with hhi | hhi
    · rw [min_eq_right ((lt_div_iff₀' hk).mp
          (by linarith [show (1 + 1 / k) * p = p + p / k by ring])).le,
        indicator_of_mem (show v ∈ Ico p ((1 + 1 / k) * p) from ⟨hpv, hhi⟩),
        indicator_of_notMem (show v ∉ Ici ((1 + 1 / k) * p) from not_le.mpr hhi), add_zero]
    · rw [min_eq_left ((div_le_iff₀' hk).mp
          (by linarith [show (1 + 1 / k) * p = p + p / k by ring])),
        indicator_of_notMem (show v ∉ Ico p ((1 + 1 / k) * p) from fun h ↦ h.2.not_ge hhi),
        indicator_of_mem (show v ∈ Ici ((1 + 1 / k) * p) from hhi), zero_add]

/-- Set-integral decomposition of `ppFragilityAdjRev P₀ p k` (`p ∈ [0, 1]`, `0 < k`). -/
theorem ppFragilityAdjRev_eq_add_setIntegral {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {p k : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hk : 0 < k) :
    ppFragilityAdjRev P₀ p k =
      (∫ v in Ico p ((1 + 1 / k) * p), k * (v - p) ∂P₀) +
        ∫ _ in Icc ((1 + 1 / k) * p) 1, p ∂P₀ := by
  have := hP₀.isProbabilityMeasure
  have hint1 : Integrable ((Ico p ((1 + 1 / k) * p)).indicator (fun u ↦ k * (u - p))) P₀ :=
    ((hP₀.integrable_id.sub (integrable_const p)).const_mul k).indicator measurableSet_Ico
  have hint2 : Integrable ((Ici ((1 + 1 / k) * p)).indicator (fun _ ↦ p)) P₀ :=
    (integrable_const p).indicator measurableSet_Ici
  have hIcc : ∫ _ in Ici ((1 + 1 / k) * p), p ∂P₀ = ∫ _ in Icc ((1 + 1 / k) * p) 1, p ∂P₀ := by
    rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (hP₀.ae_mem_Icc.mono fun v hv ↦ ?_)
    by_cases ha : (1 + 1 / k) * p ≤ v
    · rw [indicator_of_mem (Set.mem_Ici.mpr ha), indicator_of_mem (Set.mem_Icc.mpr ⟨ha, hv.2⟩)]
    · rw [indicator_of_notMem (Set.mem_Ici.mp.mt ha),
        indicator_of_notMem (show v ∉ Icc ((1 + 1 / k) * p) 1 from fun h ↦ ha h.1)]
  rw [ppFragilityAdjRev, funext (min_pp_eq_indicator_add hp.1 hk), integral_add hint1 hint2,
    integral_indicator measurableSet_Ico, integral_indicator measurableSet_Ici, hIcc]

/-- Interval-integral decomposition of `ppFragilityAdjRev P₀ p k` for atomless `P₀`. -/
theorem ppFragilityAdjRev_eq_add_intervalIntegral {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    [NullSingletonClass P₀] {p k : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hk : 0 < k) :
    ppFragilityAdjRev P₀ p k =
      (∫ v in p..((1 + 1 / k) * p), k * (v - p) ∂P₀) +
        ∫ _ in ((1 + 1 / k) * p)..1, p ∂P₀ := by
  have := hP₀.isProbabilityMeasure
  rw [ppFragilityAdjRev_eq_add_setIntegral hP₀ hp hk]
  set q := (1 + 1 / k) * p
  have hpq : p ≤ q := by linarith [div_nonneg hp.1 hk.le, show q = p + p / k by ring]
  have h1 : ∫ v in Ico p q, k * (v - p) ∂P₀ = ∫ v in p..q, k * (v - p) ∂P₀ := by
    rw [intervalIntegral.integral_of_le hpq, ← integral_indicator measurableSet_Ico,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [show ∀ᵐ v ∂P₀, v ≠ q by rw [ae_iff]; simp] with v hvq
    by_cases hvp : v = p
    · subst hvp; simp
    · by_cases hv_in : p < v ∧ v < q
      · rw [indicator_of_mem (Set.mem_Ico.mpr ⟨hv_in.1.le, hv_in.2⟩),
          indicator_of_mem (Set.mem_Ioc.mpr ⟨hv_in.1, hv_in.2.le⟩)]
      · rw [indicator_of_notMem (show v ∉ Ico p q from
            fun h ↦ hv_in ⟨lt_of_le_of_ne h.1 (Ne.symm hvp), h.2⟩),
          indicator_of_notMem (show v ∉ Ioc p q from
            fun h ↦ hv_in ⟨h.1, lt_of_le_of_ne h.2 hvq⟩)]
  have h2 : ∫ _ in Icc q 1, p ∂P₀ = ∫ _ in q..1, p ∂P₀ := by
    rcases le_or_gt q 1 with hq1 | hq1
    · rw [intervalIntegral.integral_of_le hq1, setIntegral_congr_set Ioc_ae_eq_Icc.symm]
    · rw [Icc_eq_empty (not_le.mpr hq1), setIntegral_empty,
        intervalIntegral.integral_of_ge hq1.le,
        setIntegral_measure_zero _ (measure_mono_null Ioc_subset_Ioi_self hP₀.measure_Ioi_one),
        neg_zero]
  rw [h1, h2]

/-- Clipped layer-cake CCDF representation of `ppFragilityAdjRev P₀ p k` (`p ∈ [0, 1]`, `0 < k`). -/
theorem ppFragilityAdjRev_eq_mul_integral_ccdf_min {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {p k : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hk : 0 < k) :
    ppFragilityAdjRev P₀ p k = k * ∫ x in p..(min 1 ((1 + 1 / k) * p)), ccdf P₀ x := by
  have := hP₀.isProbabilityMeasure
  set q := min 1 ((1 + 1 / k) * p)
  have hpq : p ≤ q := le_min hp.2
    (by linarith [div_nonneg hp.1 hk.le, show (1 + 1 / k) * p = p + p / k by ring])
  let μ : Measure ℝ := volume.restrict (Ioc p q)
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let g : ℝ → ℝ → ℝ := fun v x ↦ if x < v then 1 else 0
  have hg_eq : uncurry g = {z : ℝ × ℝ | z.2 < z.1}.indicator 1 := by
    funext ⟨v, x⟩; by_cases h : x < v
    · simp only [uncurry_apply_pair, g, h, ↓reduceIte]
      rw [indicator_of_mem (show (v, x) ∈ {z : ℝ × ℝ | z.2 < z.1} from h), Pi.one_apply]
    · simp only [uncurry_apply_pair, g, h, ↓reduceIte]
      rw [indicator_of_notMem (show (v, x) ∉ {z : ℝ × ℝ | z.2 < z.1} from h)]
  have hg_int : Integrable (uncurry g) (P₀.prod μ) :=
    (integrable_const (1 : ℝ)).mono'
      (hg_eq ▸ measurable_const.indicator
        (measurableSet_lt measurable_snd measurable_fst)).aestronglyMeasurable
      (.of_forall fun ⟨_, _⟩ ↦ by simp only [uncurry_apply_pair, g]; split_ifs <;> simp)
  have hlhs : k * (∫ v, (∫ x, g v x ∂μ) ∂P₀) = ppFragilityAdjRev P₀ p k := by
    rw [← integral_const_mul, ppFragilityAdjRev]
    refine integral_congr_ae (hP₀.ae_mem_Icc.mono fun v hv ↦ ?_); dsimp only
    have hinner : ∫ x, g v x ∂μ = max (min v q - p) 0 := by
      have hgeq : g v = (Iio v).indicator 1 := by
        funext x; simp only [g]; split_ifs with h
        · rw [indicator_of_mem (Set.mem_Iio.mpr h), Pi.one_apply]
        · rw [indicator_of_notMem (Set.mem_Iio.mp.mt h)]
      rw [hgeq, integral_indicator_one measurableSet_Iio,
        measureReal_restrict_apply measurableSet_Iio, measureReal_def]
      rcases le_or_gt v p with hvp | hpv
      · have hem : Iio v ∩ Ioc p q = ∅ := Subset.antisymm
          (fun _ hx ↦ absurd (hx.2.1.trans (lt_of_lt_of_le hx.1 hvp)) (lt_irrefl _))
          (empty_subset _)
        rw [hem, measure_empty, ENNReal.toReal_zero,
          max_eq_right (sub_nonpos.mpr ((min_le_left v q).trans hvp))]
      · rcases le_or_gt v q with hvq | hqv
        · have hs : Iio v ∩ Ioc p q = Ioo p v := Subset.antisymm
            (fun _ hx ↦ ⟨hx.2.1, hx.1⟩) (fun _ hx ↦ ⟨hx.2, hx.1, hx.2.le.trans hvq⟩)
          rw [hs, Real.volume_Ioo, min_eq_left hvq, ENNReal.toReal_ofReal']
        · have hs : Iio v ∩ Ioc p q = Ioc p q := Subset.antisymm
            (fun _ hx ↦ hx.2) (fun _ hx ↦ ⟨hx.2.trans_lt hqv, hx⟩)
          rw [hs, Real.volume_Ioc, min_eq_right hqv.le, ENNReal.toReal_ofReal']
    rw [hinner]
    rcases le_or_gt v p with hvp | hpv
    · rw [max_eq_right (sub_nonpos.mpr ((min_le_left v q).trans hvp)), mul_zero,
        max_eq_right (sub_nonpos.mpr hvp), mul_zero, min_eq_right hp.1]
    · rw [max_eq_left (sub_nonneg.mpr (le_min hpv.le hpq)), max_eq_left (sub_nonneg.mpr hpv.le)]
      rcases le_or_gt ((1 + 1 / k) * p) 1 with h1 | h1
      · have hq_eq : q = (1 + 1 / k) * p := min_eq_right h1
        have hkqp : k * (q - p) = p := by rw [hq_eq]; field_simp [hk.ne']; ring
        rcases le_or_gt v q with hvq | hqv
        · rw [min_eq_left hvq, min_eq_right (by linarith [mul_le_mul_of_nonneg_left hvq hk.le])]
        · rw [min_eq_right hqv.le, hkqp,
            min_eq_left (by linarith [mul_le_mul_of_nonneg_left hqv.le hk.le])]
      · have hle : k * (v - p) ≤ p := ((lt_div_iff₀' hk).mp
          (by linarith [hv.2.trans_lt h1, show (1 + 1 / k) * p = p + p / k by ring])).le
        rw [show q = 1 from min_eq_left h1.le, min_eq_left hv.2, min_eq_right hle]
  have hrhs : ∫ x, (∫ v, g v x ∂P₀) ∂μ = ∫ x in p..q, ccdf P₀ x := by
    rw [intervalIntegral.integral_of_le hpq]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
    have hgx : (fun v ↦ g v x) = (Ioi x).indicator 1 := by
      funext v; simp only [g]; split_ifs with h
      · rw [indicator_of_mem (Set.mem_Ioi.mpr h), Pi.one_apply]
      · rw [indicator_of_notMem (Set.mem_Ioi.mp.mt h)]
    rw [hgx, integral_indicator_one measurableSet_Ioi, ccdf_eq_measureReal_Ioi]
  rw [← hlhs, MeasureTheory.integral_integral_swap hg_int, hrhs]

/-- Unclipped CCDF representation:
`ppFragilityAdjRev P₀ p k = k * ∫ x in p..((1 + 1 / k) * p), ccdf P₀ x`. -/
theorem ppFragilityAdjRev_eq_mul_integral_ccdf {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {p k : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hk : 0 < k) :
    ppFragilityAdjRev P₀ p k = k * ∫ x in p..((1 + 1 / k) * p), ccdf P₀ x := by
  rw [ppFragilityAdjRev_eq_mul_integral_ccdf_min hP₀ hp hk]
  rcases le_or_gt ((1 + 1 / k) * p) 1 with h1 | h1
  · rw [min_eq_right h1]
  · rw [min_eq_left h1.le, ← intervalIntegral.integral_add_adjacent_intervals
      (antitone_ccdf P₀).intervalIntegrable
      (antitone_ccdf P₀).intervalIntegrable (b := 1) (c := (1 + 1 / k) * p)]
    have hzero : ∫ x in (1 : ℝ)..((1 + 1 / k) * p), ccdf P₀ x = 0 := by
      rw [intervalIntegral.integral_of_le h1.le]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ccdf_eq_zero_of_one_le hP₀ hx.1.le
    rw [hzero, add_zero]

private theorem abs_ppFragilityAdjRev_sub_le (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (p₁ p₂ : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    |ppFragilityAdjRev P₀ p₁ k - ppFragilityAdjRev P₀ p₂ k| ≤ (1 + k) * |p₁ - p₂| := by
  rw [ppFragilityAdjRev, ppFragilityAdjRev,
    ← integral_sub (integrable_min_pp P₀ p₁ hk) (integrable_min_pp P₀ p₂ hk)]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono ((integrable_min_pp P₀ p₁ hk).sub (integrable_min_pp P₀ p₂ hk)).abs
      (integrable_const ((1 + k) * |p₁ - p₂|)) fun v ↦ ?_).trans_eq
      (by rw [integral_const, probReal_univ, one_smul]))
  have hmax : |max (v - p₁) 0 - max (v - p₂) 0| ≤ |p₁ - p₂| :=
    (abs_max_sub_max_le_max _ _ _ _).trans_eq
      (by rw [sub_sub_sub_cancel_left, abs_sub_comm, sub_self, abs_zero,
        max_eq_left (abs_nonneg _)])
  calc |min p₁ (k * max (v - p₁) 0) - min p₂ (k * max (v - p₂) 0)|
      ≤ max |p₁ - p₂| |k * max (v - p₁) 0 - k * max (v - p₂) 0| := abs_min_sub_min_le_max _ _ _ _
    _ = max |p₁ - p₂| (k * |max (v - p₁) 0 - max (v - p₂) 0|) := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hk]
    _ ≤ max |p₁ - p₂| (k * |p₁ - p₂|) := max_le_max le_rfl (mul_le_mul_of_nonneg_left hmax hk)
    _ ≤ (1 + k) * |p₁ - p₂| := max_le (by nlinarith [abs_nonneg (p₁ - p₂)])
        (by nlinarith [abs_nonneg (p₁ - p₂)])

/-- Continuity of `p ↦ ppFragilityAdjRev P₀ p k` (`0 ≤ k`). -/
theorem continuous_ppFragilityAdjRev_left (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {k : ℝ} (hk : 0 ≤ k) : Continuous (fun p ↦ ppFragilityAdjRev P₀ p k) := by
  rw [Metric.continuous_iff]; intro p ε hε
  refine ⟨ε / (2 + k), div_pos hε (by linarith), fun p' hp' ↦ ?_⟩
  rw [Real.dist_eq] at hp' ⊢
  exact (abs_ppFragilityAdjRev_sub_le P₀ p' p hk).trans_lt
    ((mul_lt_mul_of_pos_left hp' (by linarith)).trans_le
      (by rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; nlinarith))

/-- Attainment of `ppMaxFragilityAdjRev P₀ k` on `[0, 1]` (`0 ≤ k`). -/
theorem exists_isGreatest_ppFragilityAdjRev (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {k : ℝ} (hk : 0 ≤ k) :
    ∃ p ∈ Icc (0 : ℝ) 1,
      IsGreatest ((fun p ↦ ppFragilityAdjRev P₀ p k) '' Icc (0 : ℝ) 1)
        (ppFragilityAdjRev P₀ p k) := by
  obtain ⟨p, hp, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (continuous_ppFragilityAdjRev_left P₀ hk).continuousOn
  exact ⟨p, hp, mem_image_of_mem _ hp, by rintro _ ⟨p', hp', rfl⟩; exact hmax hp'⟩

private theorem le_ppMaxFragilityAdjRev (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    {p k : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hk : 0 ≤ k) :
    ppFragilityAdjRev P₀ p k ≤ ppMaxFragilityAdjRev P₀ k := by
  obtain ⟨_, _, hgr⟩ := exists_isGreatest_ppFragilityAdjRev P₀ hk
  exact le_csSup hgr.bddAbove (mem_image_of_mem _ hp)

private theorem ppMaxFragilityAdjRev_zero (P₀ : Measure ℝ) : ppMaxFragilityAdjRev P₀ 0 = 0 := by
  have himg : (fun p ↦ ppFragilityAdjRev P₀ p 0) '' Icc (0 : ℝ) 1 = {0} := by
    ext y; simp only [mem_image, mem_singleton_iff]
    exact ⟨by rintro ⟨p, hp, rfl⟩; exact ppFragilityAdjRev_zero_right P₀ hp.1,
      fun hy ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [hy, ppFragilityAdjRev_zero_right P₀ le_rfl]⟩⟩
  rw [ppMaxFragilityAdjRev, himg, csSup_singleton]

/-- `ppMaxFragilityAdjRev P₀` is non-decreasing in `k` on `[0, ∞)`. -/
theorem monotoneOn_ppMaxFragilityAdjRev (P₀ : Measure ℝ) [IsProbabilityMeasure P₀] :
    MonotoneOn (ppMaxFragilityAdjRev P₀) (Ici (0 : ℝ)) := by
  intro k₁ hk₁ k₂ hk₂ hk12
  obtain ⟨p₁, hp₁, hgr₁⟩ := exists_isGreatest_ppFragilityAdjRev P₀ hk₁
  rw [ppMaxFragilityAdjRev_def P₀ k₁, hgr₁.csSup_eq]
  exact (integral_mono (integrable_min_pp P₀ p₁ hk₁) (integrable_min_pp P₀ p₁ hk₂) fun _ ↦
    min_le_min_left p₁ (mul_le_mul_of_nonneg_right hk12 (le_max_right _ _))).trans
    (le_ppMaxFragilityAdjRev P₀ hp₁ hk₂)

private theorem abs_ppMaxFragilityAdjRev_sub_le {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) :
    |ppMaxFragilityAdjRev P₀ k₁ - ppMaxFragilityAdjRev P₀ k₂| ≤ |k₁ - k₂| := by
  have := hP₀.isProbabilityMeasure
  have hpt : ∀ p ∈ Icc (0 : ℝ) 1,
      |ppFragilityAdjRev P₀ p k₁ - ppFragilityAdjRev P₀ p k₂| ≤ |k₁ - k₂| := fun p hp ↦ by
    rw [ppFragilityAdjRev, ppFragilityAdjRev,
      ← integral_sub (integrable_min_pp P₀ p hk₁) (integrable_min_pp P₀ p hk₂)]
    refine abs_integral_le_integral_abs.trans ((integral_mono_ae
      ((integrable_min_pp P₀ p hk₁).sub (integrable_min_pp P₀ p hk₂)).abs
      (integrable_const |k₁ - k₂|) (hP₀.ae_mem_Icc.mono fun v hv ↦ ?_)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul]))
    have hmv : max (v - p) 0 ≤ 1 := max_le (by linarith [hv.2, hp.1]) zero_le_one
    calc |min p (k₁ * max (v - p) 0) - min p (k₂ * max (v - p) 0)|
        ≤ max |p - p| |k₁ * max (v - p) 0 - k₂ * max (v - p) 0| := abs_min_sub_min_le_max _ _ _ _
      _ = |k₁ - k₂| * max (v - p) 0 := by
          rw [sub_self, abs_zero, ← sub_mul, abs_mul, abs_of_nonneg (le_max_right (v - p) 0),
            max_eq_right (by positivity)]
      _ ≤ |k₁ - k₂| := (mul_le_mul_of_nonneg_left hmv (abs_nonneg _)).trans_eq (mul_one _)
  obtain ⟨p₁, hp₁, hgr₁⟩ := exists_isGreatest_ppFragilityAdjRev P₀ hk₁
  obtain ⟨p₂, hp₂, hgr₂⟩ := exists_isGreatest_ppFragilityAdjRev P₀ hk₂
  rw [ppMaxFragilityAdjRev_def P₀ k₁, hgr₁.csSup_eq,
    ppMaxFragilityAdjRev_def P₀ k₂, hgr₂.csSup_eq, abs_le]
  exact ⟨by linarith [(abs_le.mp (hpt p₂ hp₂)).1, hgr₁.2 ⟨p₂, hp₂, rfl⟩],
    by linarith [(abs_le.mp (hpt p₁ hp₁)).2, hgr₂.2 ⟨p₁, hp₁, rfl⟩]⟩

/-- Continuity of `ppMaxFragilityAdjRev P₀` on `[0, ∞)`. -/
theorem continuousOn_ppMaxFragilityAdjRev {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) :
    ContinuousOn (ppMaxFragilityAdjRev P₀) (Ici (0 : ℝ)) := by
  rw [Metric.continuousOn_iff]; intro k hk ε hε
  exact ⟨ε, hε, fun k' hk' hd ↦ by
    rw [Real.dist_eq] at hd ⊢; exact (abs_ppMaxFragilityAdjRev_sub_le hP₀ hk' hk).trans_lt hd⟩

/-- Linear upper bound `ppMaxFragilityAdjRev P₀ k ≤ k * distMean P₀`. -/
theorem ppMaxFragilityAdjRev_le_mul_distMean {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {k : ℝ} (hk : 0 ≤ k) : ppMaxFragilityAdjRev P₀ k ≤ k * distMean P₀ := by
  have := hP₀.isProbabilityMeasure
  obtain ⟨p, hp, hgr⟩ := exists_isGreatest_ppFragilityAdjRev P₀ hk
  rw [ppMaxFragilityAdjRev_def, hgr.csSup_eq, ppFragilityAdjRev, distMean_def,
    ← integral_const_mul]
  exact integral_mono_ae (integrable_min_pp P₀ p hk) (hP₀.integrable_id.const_mul k)
    (hP₀.ae_mem_Icc.mono fun v hv ↦ (min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left (max_le (sub_le_self v hp.1) hv.1) hk))

/-- **Universal lower monopoly-revenue bound**:
`(k / (k + 1)) * maxPostedRevenue P₀ ≤ ppMaxFragilityAdjRev P₀ k`. -/
theorem div_add_one_mul_maxPostedRevenue_le_ppMaxFragilityAdjRev (P₀ : Measure ℝ)
    [IsProbabilityMeasure P₀] {k : ℝ} (hk : 0 ≤ k) :
    (k / (k + 1)) * maxPostedRevenue P₀ ≤ ppMaxFragilityAdjRev P₀ k := by
  obtain ⟨p₀, hp₀, hgr⟩ := exists_isGreatest_postedRevenue P₀
  rw [maxPostedRevenue_def, hgr.csSup_eq]
  let pk := (k / (k + 1)) * p₀
  have hpk_mem : pk ∈ Icc (0 : ℝ) 1 := ⟨by positivity [hp₀.1],
    (mul_le_of_le_one_left hp₀.1 ((div_le_one (by linarith)).mpr (by linarith))).trans hp₀.2⟩
  refine le_trans ?_ (le_ppMaxFragilityAdjRev P₀ hpk_mem hk)
  rw [show (k / (k + 1)) * postedRevenue P₀ p₀ = ∫ v, (Ici p₀).indicator (fun _ ↦ pk) v ∂P₀ by
    rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, ← leftCcdf_def,
      postedRevenue_def]; ring, ppFragilityAdjRev]
  refine integral_mono ((integrable_const pk).indicator measurableSet_Ici)
    (integrable_min_pp P₀ pk hk) fun v ↦ ?_
  by_cases hv : p₀ ≤ v
  · rw [indicator_of_mem (Set.mem_Ici.mpr hv)]
    have hsub : p₀ / (k + 1) ≤ v - pk := by
      have hdiff : p₀ - pk = p₀ / (k + 1) := by
        simp only [pk]; field_simp [show k + 1 ≠ 0 by linarith]; ring
      linarith
    refine le_min le_rfl ?_
    rw [max_eq_left ((div_nonneg hp₀.1 (by linarith)).trans hsub)]
    exact (show pk = k * (p₀ / (k + 1)) by simp only [pk]; ring).trans_le
      (mul_le_mul_of_nonneg_left hsub hk)
  · rw [indicator_of_notMem (Set.mem_Ici.mp.mt hv)]
    exact le_min hpk_mem.1 (mul_nonneg hk (le_max_right _ _))

/-- **Universal logarithmic upper monopoly-revenue bound**:
`ppMaxFragilityAdjRev P₀ k ≤ k * Real.log (1 + 1 / k) * maxPostedRevenue P₀`. -/
theorem ppMaxFragilityAdjRev_le_mul_log_maxPostedRevenue {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {k : ℝ} (hk : 0 < k) :
    ppMaxFragilityAdjRev P₀ k ≤ k * Real.log (1 + 1 / k) * maxPostedRevenue P₀ := by
  have := hP₀.isProbabilityMeasure
  obtain ⟨p, hp, hgr⟩ := exists_isGreatest_ppFragilityAdjRev P₀ hk.le
  rw [ppMaxFragilityAdjRev_def, hgr.csSup_eq]
  have hlog_pos : 0 ≤ Real.log (1 + 1 / k) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
  · rw [ppFragilityAdjRev_zero_left P₀ hk.le]
    exact mul_nonneg (mul_nonneg hk.le hlog_pos) (maxPostedRevenue_nonneg P₀)
  · rw [ppFragilityAdjRev_eq_mul_integral_ccdf_min hP₀ hp hk]
    set q := min 1 ((1 + 1 / k) * p)
    have hpq : p ≤ q := le_min hp.2
      (by linarith [div_nonneg hp.1 hk.le, show (1 + 1 / k) * p = p + p / k by ring])
    have hq_pos : 0 < q := hp_pos.trans_le hpq
    have hint_inv : IntervalIntegrable (fun x ↦ maxPostedRevenue P₀ * x⁻¹) volume p q := by
      refine (ContinuousOn.inv₀ continuousOn_id fun x hx ↦ ?_).intervalIntegrable.const_mul _
      rw [uIcc_of_le hpq] at hx; exact (hp_pos.trans_le hx.1).ne'
    have hbound : ∫ x in p..q, ccdf P₀ x ≤ maxPostedRevenue P₀ * Real.log (q / p) := by
      refine (intervalIntegral.integral_mono_on hpq (antitone_ccdf P₀).intervalIntegrable hint_inv
        fun x hx ↦ ?_).trans_eq ?_
      · have hx_pos : 0 < x := hp_pos.trans_le hx.1
        exact (le_div_iff₀' hx_pos).mpr
          ((mul_le_mul_of_nonneg_left (ccdf_le_leftCcdf P₀ x) hx_pos.le).trans
            (le_maxPostedRevenue P₀ ⟨hx_pos.le, hx.2.trans (min_le_left _ _)⟩))
      · rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hp_pos hq_pos]
    have hlog_le : Real.log (q / p) ≤ Real.log (1 + 1 / k) :=
      Real.log_le_log (div_pos hq_pos hp_pos) ((div_le_iff₀ hp_pos).mpr (min_le_right _ _))
    calc k * ∫ x in p..q, ccdf P₀ x
        ≤ k * (maxPostedRevenue P₀ * Real.log (q / p)) := mul_le_mul_of_nonneg_left hbound hk.le
      _ ≤ k * (maxPostedRevenue P₀ * Real.log (1 + 1 / k)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlog_le (maxPostedRevenue_nonneg P₀)) hk.le
      _ = k * Real.log (1 + 1 / k) * maxPostedRevenue P₀ := by ring

/-- **Strict monopoly gap at finite fragility**: `ppMaxFragilityAdjRev P₀ k < maxPostedRevenue P₀`
whenever `0 < maxPostedRevenue P₀` and `0 < k`. -/
theorem ppMaxFragilityAdjRev_lt_maxPostedRevenue {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    (hPi : 0 < maxPostedRevenue P₀) {k : ℝ} (hk : 0 < k) :
    ppMaxFragilityAdjRev P₀ k < maxPostedRevenue P₀ := by
  have hlt := Real.log_lt_sub_one_of_pos (x := 1 + 1 / k) (by positivity)
    (by linarith [one_div_pos.mpr hk])
  have hklog : k * Real.log (1 + 1 / k) < 1 := by
    have hmul := mul_lt_mul_of_pos_left hlt hk
    have : k * ((1 + 1 / k) - 1) = 1 := by field_simp [hk.ne']; ring
    linarith
  exact (ppMaxFragilityAdjRev_le_mul_log_maxPostedRevenue hP₀ hk).trans_lt
    (mul_lt_of_lt_one_left hPi hklog)

/-- Upper bound `ppMaxFragilityAdjRev P₀ k ≤ maxPostedRevenue P₀` (`0 ≤ k`). -/
theorem ppMaxFragilityAdjRev_le_maxPostedRevenue {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {k : ℝ} (hk : 0 ≤ k) : ppMaxFragilityAdjRev P₀ k ≤ maxPostedRevenue P₀ := by
  have := hP₀.isProbabilityMeasure
  rcases eq_or_lt_of_le hk with rfl | hk_pos
  · rw [ppMaxFragilityAdjRev_zero]; exact maxPostedRevenue_nonneg P₀
  · rcases eq_or_lt_of_le (maxPostedRevenue_nonneg P₀) with h0 | hPi
    · exact (ppMaxFragilityAdjRev_le_mul_log_maxPostedRevenue hP₀ hk_pos).trans
        (by rw [← h0, mul_zero])
    · exact (ppMaxFragilityAdjRev_lt_maxPostedRevenue hP₀ hPi hk_pos).le

/-- As `k → ∞`, `ppMaxFragilityAdjRev P₀ k` converges to `maxPostedRevenue P₀`. -/
theorem tendsto_ppMaxFragilityAdjRev_atTop {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀) :
    Tendsto (ppMaxFragilityAdjRev P₀) atTop (𝓝 (maxPostedRevenue P₀)) := by
  have := hP₀.isProbabilityMeasure
  have h1 : Tendsto (fun k : ℝ ↦ 1 - 1 / (k + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds))
  rw [sub_zero] at h1
  have h2 : Tendsto (fun k : ℝ ↦ k / (k + 1)) atTop (𝓝 1) := h1.congr' (by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with k hk
    have hk1 : k + 1 ≠ 0 := by linarith [hk.out]
    field_simp [hk1]; ring)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [one_mul] using h2.mul_const (maxPostedRevenue P₀)) tendsto_const_nhds ?_ ?_
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with k hk
    exact div_add_one_mul_maxPostedRevenue_le_ppMaxFragilityAdjRev P₀ hk
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with k hk
    exact ppMaxFragilityAdjRev_le_maxPostedRevenue hP₀ hk

/-! ### 2. Kantorovich transport reformulation and RS-PP equivalence -/

private theorem ppFragilityAdjRev_le_postedRevenue_add_wassersteinDist {P P₀ : Measure ℝ}
    (hP : IsUnitDist P) (hP₀ : IsUnitDist P₀) {p k : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hk : 0 ≤ k) :
    ppFragilityAdjRev P₀ p k ≤ postedRevenue P p + k * wassersteinDist P P₀ := by
  have := hP.isProbabilityMeasure; have := hP₀.isProbabilityMeasure
  rcases eq_or_lt_of_le hk with rfl | hk_pos
  · rw [ppFragilityAdjRev_zero_right P₀ hp.1, zero_mul, add_zero]
    exact postedRevenue_nonneg P hp.1
  · rw [ppFragilityAdjRev_eq_mul_integral_ccdf_min hP₀ hp hk_pos]
    set q := min 1 ((1 + 1 / k) * p)
    have hpq : p ≤ q := le_min hp.2
      (by linarith [div_nonneg hp.1 hk_pos.le, show (1 + 1 / k) * p = p + p / k by ring])
    have hint_diff : IntervalIntegrable (fun x ↦ |ccdf P x - ccdf P₀ x|) volume p q :=
      ((antitone_ccdf P).intervalIntegrable.sub (antitone_ccdf P₀).intervalIntegrable).norm
    have hint : ∫ x in p..q, ccdf P₀ x ≤
        (q - p) * leftCcdf P p + ∫ x in p..q, |ccdf P x - ccdf P₀ x| := by
      rw [show (q - p) * leftCcdf P p = ∫ _ in p..q, leftCcdf P p by
        rw [intervalIntegral.integral_const, smul_eq_mul],
        ← intervalIntegral.integral_add intervalIntegrable_const hint_diff]
      refine intervalIntegral.integral_mono_on hpq (antitone_ccdf P₀).intervalIntegrable
        (intervalIntegrable_const.add hint_diff) fun x hx ↦ ?_
      linarith [(antitone_ccdf P hx.1).trans (ccdf_le_leftCcdf P p),
        le_abs_self (ccdf P₀ x - ccdf P x), abs_sub_comm (ccdf P x) (ccdf P₀ x)]
    have hkqp : k * (q - p) ≤ p := (le_div_iff₀' hk_pos).mp
      (by linarith [min_le_right 1 ((1 + 1 / k) * p), show (1 + 1 / k) * p = p + p / k by ring])
    have hwass_part : ∫ x in p..q, |ccdf P x - ccdf P₀ x| ≤ wassersteinDist P P₀ := by
      rw [wassersteinDist_def, intervalIntegral.integral_of_le hpq,
        intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_mono_set ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (((antitone_ccdf P).intervalIntegrable.sub (antitone_ccdf P₀).intervalIntegrable).norm))
        (.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun x hx ↦ ⟨hp.1.trans_lt hx.1, hx.2.trans (min_le_left _ _)⟩)
    have hrev_le : k * ((q - p) * leftCcdf P p) ≤ postedRevenue P p := by
      rw [← mul_assoc, postedRevenue_def]
      exact mul_le_mul_of_nonneg_right hkqp (leftCcdf_nonneg P p)
    calc k * ∫ x in p..q, ccdf P₀ x
        ≤ k * ((q - p) * leftCcdf P p) + k * ∫ x in p..q, |ccdf P x - ccdf P₀ x| :=
          (mul_le_mul_of_nonneg_left hint hk_pos.le).trans_eq (mul_add _ _ _)
      _ ≤ postedRevenue P p + k * wassersteinDist P P₀ :=
          add_le_add hrev_le (mul_le_mul_of_nonneg_left hwass_part hk_pos.le)

private theorem exists_unitDist_postedRevenue_add_wassersteinDist_le {P₀ : Measure ℝ}
    (hP₀ : IsUnitDist P₀) {p k ε : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1) (hk : 0 < k)
    (hε0 : 0 < ε) (hεp : ε ≤ p) :
    ∃ P, IsUnitDist P ∧
      postedRevenue P p + k * wassersteinDist P P₀ ≤ ppFragilityAdjRev P₀ p k + k * ε := by
  have := hP₀.isProbabilityMeasure
  let A : Set ℝ := Ico p ((1 + 1 / k) * p)
  let T : ℝ → ℝ := A.piecewise (fun _ ↦ p - ε) id
  have hT_meas : Measurable T := measurable_const.piecewise measurableSet_Ico measurable_id
  let P : Measure ℝ := P₀.map T
  have hP_unit : IsUnitDist P := ⟨⟨by simp [P, Measure.map_apply hT_meas MeasurableSet.univ]⟩, by
    rw [Measure.map_apply hT_meas measurableSet_Icc.compl]
    refine measure_mono_null (fun v hv ↦ ?_) hP₀.2
    intro hv_in; apply hv
    by_cases hvA : v ∈ A
    · simp only [T, piecewise_eq_of_mem _ _ _ hvA]; exact ⟨by linarith, by linarith [hp.2]⟩
    · simp only [T, piecewise_eq_of_notMem _ _ _ hvA, id_eq]; exact hv_in⟩
  have hm_int := (isZeroNormalized_postedPriceMech ⟨hp.1.le, hp.2⟩).1.integrable_m hP_unit
  have hrev : postedRevenue P p = ∫ _ in Ici ((1 + 1 / k) * p), p ∂P₀ := by
    rw [← expectedRevenue_postedPriceMech p P, DirectMechanism.expectedRevenue_def,
      integral_map hT_meas.aemeasurable hm_int.aestronglyMeasurable,
      ← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    have hp_lt_q : p < (1 + 1 / k) * p :=
      by linarith [div_pos hp.1 hk, show (1 + 1 / k) * p = p + p / k by ring]
    by_cases hvA : v ∈ A
    · rw [indicator_of_notMem (not_le.mpr hvA.2)]
      simp [T, piecewise_eq_of_mem _ _ _ hvA, show ¬ p ≤ p - ε by linarith]
    · simp only [T, piecewise_eq_of_notMem _ _ _ hvA, id_eq, postedPriceMech_m]
      by_cases hge : (1 + 1 / k) * p ≤ v
      · rw [indicator_of_mem (Set.mem_Ici.mpr hge)]; simp [hp_lt_q.le.trans hge]
      · rw [indicator_of_notMem (Set.mem_Ici.mp.mt hge)]
        simp [show ¬ p ≤ v from fun hpv ↦ hvA ⟨hpv, lt_of_not_ge hge⟩]
  have hwass : wassersteinDist P P₀ ≤ (∫ v in A, (v - p) ∂P₀) + ε := by
    have hπ : TauCeti.IsCoupling (P₀.map (fun v ↦ (T v, v))) P P₀ :=
      ⟨Measure.fst_map_prodMk hT_meas measurable_id,
        (Measure.snd_map_prodMk hT_meas measurable_id).trans Measure.map_id⟩
    have hcost_le : TauCeti.wassersteinEDist 1 P P₀ ≤ ∫⁻ v, edist (T v) v ∂P₀ := by
      rw [TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist]
      exact (TauCeti.transportCost_le_lintegral hπ (fun z ↦ edist z.1 z.2)).trans_eq
        (lintegral_map (f := fun z : ℝ × ℝ ↦ edist z.1 z.2) measurable_edist
          (hT_meas.prodMk measurable_id))
    have hdist_int : Integrable (fun v ↦ |T v - v|) P₀ := by
      refine (integrable_const (2 : ℝ)).mono'
        (continuous_abs.measurable.comp (hT_meas.sub measurable_id)).aestronglyMeasurable
        (hP₀.ae_mem_Icc.mono fun v hv ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs]
      by_cases hvA : v ∈ A
      · simp only [T, piecewise_eq_of_mem _ _ _ hvA]
        rw [abs_le]; exact ⟨by linarith [hv.2, hp.1], by linarith [hv.1, hp.2]⟩
      · simp [T, piecewise_eq_of_notMem _ _ _ hvA]
    rw [← ofReal_wassersteinDist_eq_wassersteinEDist hP_unit hP₀,
      show (∫⁻ v, edist (T v) v ∂P₀) = ENNReal.ofReal (∫ v, |T v - v| ∂P₀) by
        rw [ofReal_integral_eq_lintegral_ofReal hdist_int (.of_forall fun _ ↦ abs_nonneg _)]
        exact lintegral_congr fun v ↦ by rw [edist_dist, Real.dist_eq]] at hcost_le
    have hA_int : Integrable (A.indicator (fun u : ℝ ↦ u - p)) P₀ :=
      (hP₀.integrable_id.sub (integrable_const p)).indicator measurableSet_Ico
    refine ((ENNReal.ofReal_le_ofReal_iff
      (integral_nonneg fun _ ↦ abs_nonneg _)).mp hcost_le).trans ?_
    rw [show (∫ v in A, (v - p) ∂P₀) + ε = ∫ v, (A.indicator (fun u ↦ u - p) v + ε) ∂P₀ by
      rw [integral_add hA_int (integrable_const ε), integral_indicator measurableSet_Ico,
        integral_const, probReal_univ, one_smul]]
    refine integral_mono hdist_int (hA_int.add (integrable_const ε)) fun v ↦ ?_
    by_cases hvA : v ∈ A
    · simp only [T, piecewise_eq_of_mem _ _ _ hvA, indicator_of_mem hvA]
      rw [abs_of_nonpos (by linarith [hvA.1])]; linarith
    · simp only [T, piecewise_eq_of_notMem _ _ _ hvA, id_eq, sub_self, abs_zero,
        indicator_of_notMem hvA, zero_add]; exact hε0.le
  have hdecomp : ppFragilityAdjRev P₀ p k =
      (∫ v in A, k * (v - p) ∂P₀) + ∫ _ in Ici ((1 + 1 / k) * p), p ∂P₀ := by
    rw [ppFragilityAdjRev_eq_add_setIntegral hP₀ ⟨hp.1.le, hp.2⟩ hk]; congr 1
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (hP₀.ae_mem_Icc.mono fun v hv ↦ ?_)
    by_cases ha : (1 + 1 / k) * p ≤ v
    · rw [indicator_of_mem (Set.mem_Icc.mpr ⟨ha, hv.2⟩), indicator_of_mem (Set.mem_Ici.mpr ha)]
    · rw [indicator_of_notMem (show v ∉ Icc ((1 + 1 / k) * p) 1 from fun h ↦ ha h.1),
        indicator_of_notMem (Set.mem_Ici.mp.mt ha)]
  refine ⟨P, hP_unit, (add_le_add hrev.le (mul_le_mul_of_nonneg_left hwass hk.le)).trans_eq ?_⟩
  rw [mul_add, ← integral_const_mul k, hdecomp]; ring

/-- **Worst-case Wasserstein revenue duality**:
$\inf_{P \in \mathcal{P}} [\mathcal{R}_P(p) + k \, d(P, P_0)] = \rho^{PP}(p, k)$. -/
theorem sInf_postedRevenue_add_wassersteinDist_eq {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {p k : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hk : 0 ≤ k) :
    sInf ((fun P ↦ postedRevenue P p + k * wassersteinDist P P₀) '' unitDistSet) =
      ppFragilityAdjRev P₀ p k := by
  let S := (fun P ↦ postedRevenue P p + k * wassersteinDist P P₀) '' unitDistSet
  have hlb : ∀ y ∈ S, ppFragilityAdjRev P₀ p k ≤ y := by
    rintro _ ⟨P, hP, rfl⟩; exact ppFragilityAdjRev_le_postedRevenue_add_wassersteinDist hP hP₀ hp hk
  refine le_antisymm ?_ (le_csInf ⟨_, ⟨P₀, hP₀, rfl⟩⟩ hlb)
  rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
  · have hmem : (0 : ℝ) ∈ S := ⟨P₀, hP₀, by simp [postedRevenue_def]⟩
    exact (csInf_le ⟨_, hlb⟩ hmem).trans_eq (ppFragilityAdjRev_zero_left P₀ hk).symm
  · rcases eq_or_lt_of_le hk with rfl | hk_pos
    · have hmem : (0 : ℝ) ∈ S := ⟨Measure.dirac 0, isUnitDist_dirac ⟨le_rfl, zero_le_one⟩, by
        simp [postedRevenue_def, leftCcdf_def, Measure.real,
          Measure.dirac_apply' _ measurableSet_Ici,
          not_le.mpr hp_pos]⟩
      exact (csInf_le ⟨_, hlb⟩ hmem).trans_eq (ppFragilityAdjRev_zero_right P₀ hp.1).symm
    · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      let ε := min p (δ / (k + 1))
      obtain ⟨P, hP, hle⟩ := exists_unitDist_postedRevenue_add_wassersteinDist_le hP₀
        ⟨hp_pos, hp.2⟩ hk_pos (lt_min hp_pos (div_pos hδ (by linarith)))
        (min_le_left p (δ / (k + 1)))
      have hkε : k * ε ≤ δ := (mul_le_mul_of_nonneg_left (min_le_right _ _) hk_pos.le).trans
        (by rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; nlinarith)
      exact (csInf_le ⟨_, hlb⟩ ⟨P, hP, rfl⟩).trans (hle.trans (by linarith))

/-- **Master RS-PP constraint characterization**: `(p, k)` is RS-PP-feasible iff
`p ∈ [0, 1]`, `0 < k`, and `τ ≤ ppFragilityAdjRev P₀ p k`. -/
theorem isRSPPFeasible_iff_le_ppFragilityAdjRev {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {τ p k : ℝ} :
    IsRSPPFeasible P₀ τ p k ↔ p ∈ Icc (0 : ℝ) 1 ∧ 0 < k ∧ τ ≤ ppFragilityAdjRev P₀ p k := by
  rw [isRSPPFeasible_iff]
  refine and_congr_right fun hp ↦ and_congr_right fun hk ↦ ?_
  rw [← sInf_postedRevenue_add_wassersteinDist_eq hP₀ hp hk.le]
  refine ⟨fun h ↦ le_csInf ⟨_, ⟨P₀, hP₀, rfl⟩⟩ (by rintro _ ⟨P, hP, rfl⟩; linarith [h P hP]),
    fun h P hP ↦ ?_⟩
  have hbd : BddBelow ((fun P ↦ postedRevenue P p + k * wassersteinDist P P₀) '' unitDistSet) :=
    ⟨ppFragilityAdjRev P₀ p k, by
      rintro _ ⟨Q, hQ, rfl⟩
      exact ppFragilityAdjRev_le_postedRevenue_add_wassersteinDist hQ hP₀ hp hk.le⟩
  linarith [csInf_le hbd (mem_image_of_mem _ hP)]

/-- Fragility `k` admits an RS-PP-feasible posted price iff
`0 < k` and `τ ≤ ppMaxFragilityAdjRev P₀ k`. -/
theorem exists_isRSPPFeasible_iff_le_ppMaxFragilityAdjRev {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {τ k : ℝ} :
    (∃ p, IsRSPPFeasible P₀ τ p k) ↔ 0 < k ∧ τ ≤ ppMaxFragilityAdjRev P₀ k := by
  have := hP₀.isProbabilityMeasure
  refine ⟨by rintro ⟨p, hp⟩; rw [isRSPPFeasible_iff_le_ppFragilityAdjRev hP₀] at hp
             exact ⟨hp.2.1, hp.2.2.trans (le_ppMaxFragilityAdjRev P₀ hp.1 hp.2.1.le)⟩, ?_⟩
  rintro ⟨hk, hτ⟩
  obtain ⟨p, hp, hgr⟩ := exists_isGreatest_ppFragilityAdjRev P₀ hk.le
  rw [ppMaxFragilityAdjRev_def, hgr.csSup_eq] at hτ
  exact ⟨p, (isRSPPFeasible_iff_le_ppFragilityAdjRev hP₀).mpr ⟨hp, hk, hτ⟩⟩

/-- Scalar reduction `rsPPOptimalFragility P₀ τ = sInf {k > 0 | τ ≤ ppMaxFragilityAdjRev P₀ k}`. -/
theorem rsPPOptimalFragility_eq_sInf_ppMaxFragilityAdjRev {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    (τ : ℝ) :
    rsPPOptimalFragility P₀ τ = sInf {k : ℝ | 0 < k ∧ τ ≤ ppMaxFragilityAdjRev P₀ k} := by
  rw [rsPPOptimalFragility_def]; congr 1; ext k
  exact exists_isRSPPFeasible_iff_le_ppMaxFragilityAdjRev hP₀

/-- **Equivalent RS-PP formulation under a continuous reference distribution**. -/
theorem rsPPOptimalFragility_eq_continuous {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    [NullSingletonClass P₀] (τ : ℝ) :
    rsPPOptimalFragility P₀ τ =
      sInf {k : ℝ | 0 < k ∧
        τ ≤ sSup ((fun p ↦ (∫ v in p..((1 + 1 / k) * p), k * (v - p) ∂P₀) +
          ∫ _ in ((1 + 1 / k) * p)..1, p ∂P₀) '' Icc (0 : ℝ) 1)} := by
  rw [rsPPOptimalFragility_eq_sInf_ppMaxFragilityAdjRev hP₀]; congr 1; ext k
  refine and_congr_right fun hk ↦ ?_
  rw [ppMaxFragilityAdjRev,
    image_congr (fun p hp ↦ ppFragilityAdjRev_eq_add_intervalIntegral hP₀ hp hk)]

/-- **Exact RS-PP feasibility threshold**: when `0 < maxPostedRevenue P₀`, an RS-PP-feasible pair
`(p, k)` exists iff `τ < maxPostedRevenue P₀`. -/
theorem exists_isRSPPFeasible_iff_lt_maxPostedRevenue {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    (hPi : 0 < maxPostedRevenue P₀) {τ : ℝ} :
    (∃ p k, IsRSPPFeasible P₀ τ p k) ↔ τ < maxPostedRevenue P₀ := by
  have := hP₀.isProbabilityMeasure
  refine ⟨fun ⟨p, k, hfeas⟩ ↦ ?_, fun hτ ↦ ?_⟩
  · rw [isRSPPFeasible_iff_le_ppFragilityAdjRev hP₀] at hfeas
    exact (hfeas.2.2.trans (le_ppMaxFragilityAdjRev P₀ hfeas.1 hfeas.2.1.le)).trans_lt
      (ppMaxFragilityAdjRev_lt_maxPostedRevenue hP₀ hPi hfeas.2.1)
  · rcases le_or_gt τ 0 with hτ0 | hτ_pos
    · exact ⟨0, 1, (isRSPPFeasible_iff_le_ppFragilityAdjRev hP₀).mpr ⟨⟨le_rfl, zero_le_one⟩,
        zero_lt_one, hτ0.trans (ppFragilityAdjRev_nonneg P₀ le_rfl zero_le_one)⟩⟩
    · let k := τ / (maxPostedRevenue P₀ - τ)
      have hk_pos : 0 < k := div_pos hτ_pos (sub_pos.mpr hτ)
      have hval : (k / (k + 1)) * maxPostedRevenue P₀ = τ := by
        simp only [k]; field_simp [show maxPostedRevenue P₀ - τ ≠ 0 by linarith, hPi.ne']; ring
      obtain ⟨p, hp⟩ := (exists_isRSPPFeasible_iff_le_ppMaxFragilityAdjRev hP₀).mpr
        ⟨hk_pos, hval ▸ div_add_one_mul_maxPostedRevenue_le_ppMaxFragilityAdjRev P₀ hk_pos.le⟩
      exact ⟨p, k, hp⟩

/-- **Boundary infeasibility at `τ = maxPostedRevenue P₀`** when `0 < maxPostedRevenue P₀`. -/
theorem not_exists_isRSPPFeasible_at_maxPostedRevenue {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    (hPi : 0 < maxPostedRevenue P₀) :
    ¬ ∃ p k, IsRSPPFeasible P₀ (maxPostedRevenue P₀) p k := by
  rw [exists_isRSPPFeasible_iff_lt_maxPostedRevenue hP₀ hPi]; exact lt_irrefl _

/-- **Attainment of minimum RS-PP fragility** for `0 < τ < maxPostedRevenue P₀`. -/
theorem isLeast_rsPPOptimalFragility {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {τ : ℝ} (hτ0 : 0 < τ) (hτPi : τ < maxPostedRevenue P₀) :
    IsLeast {k : ℝ | ∃ p, IsRSPPFeasible P₀ τ p k} (rsPPOptimalFragility P₀ τ) := by
  have hPi : 0 < maxPostedRevenue P₀ := hτ0.trans hτPi
  have hμ : 0 < distMean P₀ := hPi.trans_le (maxPostedRevenue_le_distMean hP₀)
  obtain ⟨p₁, k₁, hfeas₁⟩ := (exists_isRSPPFeasible_iff_lt_maxPostedRevenue hP₀ hPi).mpr hτPi
  have hne : {k : ℝ | ∃ p, IsRSPPFeasible P₀ τ p k}.Nonempty := ⟨k₁, p₁, hfeas₁⟩
  have hlb : ∀ k ∈ {k : ℝ | ∃ p, IsRSPPFeasible P₀ τ p k}, τ / distMean P₀ ≤ k := by
    rintro k ⟨p, hp⟩
    obtain ⟨hk, hle⟩ := (exists_isRSPPFeasible_iff_le_ppMaxFragilityAdjRev hP₀).mp ⟨p, hp⟩
    exact (div_le_iff₀ hμ).mpr (hle.trans (ppMaxFragilityAdjRev_le_mul_distMean hP₀ hk.le))
  have hk_pos : 0 < rsPPOptimalFragility P₀ τ := (div_pos hτ0 hμ).trans_le (le_csInf hne hlb)
  refine ⟨?_, fun k hk ↦ csInf_le ⟨0, fun k' hk' ↦ (div_pos hτ0 hμ).le.trans (hlb k' hk')⟩ hk⟩
  rw [Set.mem_ofPred_eq, exists_isRSPPFeasible_iff_le_ppMaxFragilityAdjRev hP₀]
  refine ⟨hk_pos, ?_⟩
  by_contra hlt; push Not at hlt
  set gap := τ - ppMaxFragilityAdjRev P₀ (rsPPOptimalFragility P₀ τ)
  obtain ⟨k', hk'_mem, hk'_lt⟩ := exists_lt_of_csInf_lt hne
    (show rsPPOptimalFragility P₀ τ < rsPPOptimalFragility P₀ τ + gap / 2 by
      linarith [sub_pos.mpr hlt])
  obtain ⟨hk'0, hk'τ⟩ := (exists_isRSPPFeasible_iff_le_ppMaxFragilityAdjRev hP₀).mp hk'_mem
  have hle_k : rsPPOptimalFragility P₀ τ ≤ k' :=
    csInf_le ⟨0, fun k'' hk'' ↦ (div_pos hτ0 hμ).le.trans (hlb k'' hk'')⟩ hk'_mem
  have hlip := abs_ppMaxFragilityAdjRev_sub_le hP₀ hk'0.le hk_pos.le
  rw [abs_of_nonneg (sub_nonneg.mpr hle_k)] at hlip
  linarith [(le_abs_self _).trans hlip]

/-- **Boundary saturation**: `ppMaxFragilityAdjRev P₀ (rsPPOptimalFragility P₀ τ) = τ`. -/
theorem ppMaxFragilityAdjRev_rsPPOptimalFragility {P₀ : Measure ℝ} (hP₀ : IsUnitDist P₀)
    {τ : ℝ} (hτ0 : 0 < τ) (hτPi : τ < maxPostedRevenue P₀) :
    ppMaxFragilityAdjRev P₀ (rsPPOptimalFragility P₀ τ) = τ := by
  have hleast := isLeast_rsPPOptimalFragility hP₀ hτ0 hτPi
  obtain ⟨hk_pos, hge⟩ := (exists_isRSPPFeasible_iff_le_ppMaxFragilityAdjRev hP₀).mp hleast.1
  have hsub := intermediate_value_Icc hk_pos.le
    ((continuousOn_ppMaxFragilityAdjRev hP₀).mono Icc_subset_Ici_self)
  rw [ppMaxFragilityAdjRev_zero] at hsub
  obtain ⟨k', hk'_mem, hk'_eq⟩ := hsub ⟨hτ0.le, hge⟩
  have hk'_pos : 0 < k' := lt_of_le_of_ne hk'_mem.1 fun h ↦ by
    rw [← h, ppMaxFragilityAdjRev_zero] at hk'_eq; linarith
  have hk_le : rsPPOptimalFragility P₀ τ ≤ k' :=
    hleast.2 ((exists_isRSPPFeasible_iff_le_ppMaxFragilityAdjRev hP₀).mpr ⟨hk'_pos, hk'_eq.ge⟩)
  rw [le_antisymm hk_le hk'_mem.2, hk'_eq]

/-! ### 3. Myerson regularity and optimal posted price -/

/-- `HasRegularDensity P₀ f` states that `P₀` is an atomless valuation distribution on `[0, 1]`
whose CDF has positive derivative `f` on `(0, 1)` and strictly increasing virtual valuation
`x ↦ x - ccdf P₀ x / f x` on `(0, 1)`. -/
structure HasRegularDensity (P₀ : Measure ℝ) (f : ℝ → ℝ) : Prop where
  /-- `P₀` is supported on `[0, 1]`. -/
  isUnitDist : IsUnitDist P₀
  /-- `P₀` assigns zero mass to singletons. -/
  noAtoms : NullSingletonClass P₀
  /-- `f` is the derivative of `cdf P₀` on `(0, 1)`. -/
  hasDerivAt_cdf : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (ProbabilityTheory.cdf P₀) (f x) x
  /-- The density `f` is strictly positive on `(0, 1)`. -/
  density_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < f x
  /-- Myerson's virtual valuation `x - ccdf P₀ x / f x` is strictly increasing on `(0, 1)`. -/
  strictMonoOn_virtualVal : StrictMonoOn (fun x ↦ x - ccdf P₀ x / f x) (Ioo (0 : ℝ) 1)

/-- A valuation distribution `P₀` on `[0, 1]` is Myerson-regular if it admits a regular density. -/
def IsRegularDist (P₀ : Measure ℝ) : Prop := ∃ f, HasRegularDensity P₀ f

/-- Definitional unfolding of `IsRegularDist`. -/
theorem isRegularDist_def (P₀ : Measure ℝ) :
    IsRegularDist P₀ = (∃ f, HasRegularDensity P₀ f) := rfl

/-- Characterization of `IsRegularDist`. -/
@[simp, grind =]
theorem isRegularDist_iff {P₀ : Measure ℝ} :
    IsRegularDist P₀ ↔ ∃ f, HasRegularDensity P₀ f := Iff.rfl

private theorem continuous_ccdf_of_noAtoms (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    [NullSingletonClass P₀] : Continuous (ccdf P₀) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  rw [ContinuousAt, ← nhdsWithin_univ, ← Iio_union_Ici (a := x), nhdsWithin_union, tendsto_sup]
  exact ⟨leftCcdf_eq_ccdf_of_noAtoms P₀ x ▸ tendsto_ccdf_nhdsLT P₀ x, by
    rw [show ccdf P₀ = fun t ↦ 1 - ProbabilityTheory.cdf P₀ t from funext (ccdf_def P₀)]
    exact tendsto_const_nhds.sub ((ProbabilityTheory.cdf P₀).right_continuous x)⟩

private theorem continuous_cdf_of_noAtoms (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    [NullSingletonClass P₀] : Continuous (ProbabilityTheory.cdf P₀) :=
  ((continuous_const (y := (1 : ℝ))).sub (continuous_ccdf_of_noAtoms P₀)).congr fun x ↦ by
    dsimp; rw [ccdf_def]; ring

private theorem continuous_postedRevenue_of_noAtoms (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    [NullSingletonClass P₀] : Continuous (postedRevenue P₀) :=
  (continuous_id.mul (continuous_ccdf_of_noAtoms P₀)).congr fun x ↦ by
    dsimp; rw [postedRevenue_def, leftCcdf_eq_ccdf_of_noAtoms]

private theorem strictAntiOn_ccdf_of_deriv_pos {P₀ : Measure ℝ} {f : ℝ → ℝ}
    (hP₀ : IsUnitDist P₀) [NullSingletonClass P₀]
    (hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (ProbabilityTheory.cdf P₀) (f x) x)
    (hf_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < f x) : StrictAntiOn (ccdf P₀) (Icc (0 : ℝ) 1) := by
  have := hP₀.isProbabilityMeasure
  have hmono : StrictMonoOn (ProbabilityTheory.cdf P₀) (Icc (0 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuous_cdf_of_noAtoms P₀).continuousOn
      fun x hx ↦ by rw [interior_Icc] at hx; rw [(hderiv x hx).deriv]; exact hf_pos x hx
  exact fun x hx y hy hxy ↦ by simp only [ccdf_def]; exact sub_lt_sub_left (hmono hx hy hxy) 1

/-- **Increasing hazard rate implies Myerson regularity**. -/
theorem hasRegularDensity_of_monotoneOn_hazardRate {P₀ : Measure ℝ} {f : ℝ → ℝ}
    (hP₀ : IsUnitDist P₀) [hno : NullSingletonClass P₀]
    (hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (ProbabilityTheory.cdf P₀) (f x) x)
    (hf_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < f x)
    (hhaz : MonotoneOn (fun x ↦ f x / ccdf P₀ x) (Ioo (0 : ℝ) 1)) :
    HasRegularDensity P₀ f := by
  have := hP₀.isProbabilityMeasure
  have hanti := strictAntiOn_ccdf_of_deriv_pos hP₀ hderiv hf_pos
  refine ⟨hP₀, hno, hderiv, hf_pos, fun x hx y hy hxy ↦ ?_⟩
  have hcx : 0 < ccdf P₀ x :=
    (ccdf_eq_zero_of_one_le hP₀ le_rfl) ▸ hanti ⟨hx.1.le, hx.2.le⟩ ⟨zero_le_one, le_rfl⟩ hx.2
  have hcy : 0 < ccdf P₀ y :=
    (ccdf_eq_zero_of_one_le hP₀ le_rfl) ▸ hanti ⟨hy.1.le, hy.2.le⟩ ⟨zero_le_one, le_rfl⟩ hy.2
  have hle : ccdf P₀ y / f y ≤ ccdf P₀ x / f x := by
    rw [div_le_div_iff₀ (hf_pos y hy) (hf_pos x hx)]
    linarith [(div_le_div_iff₀ hcx hcy).mp (hhaz hx hy hxy.le)]
  dsimp only; linarith

/-- Lower iso-revenue posted price $\inf \{p \in [0, 1] \mid \mathcal{R}_{P_0}(p) \ge c\}$. -/
noncomputable def isoRevLower (P₀ : Measure ℝ) (c : ℝ) : ℝ :=
  sInf {p : ℝ | p ∈ Icc (0 : ℝ) 1 ∧ c ≤ postedRevenue P₀ p}

/-- Definitional unfolding of `isoRevLower`. -/
theorem isoRevLower_def (P₀ : Measure ℝ) (c : ℝ) :
    isoRevLower P₀ c = sInf {p : ℝ | p ∈ Icc (0 : ℝ) 1 ∧ c ≤ postedRevenue P₀ p} := rfl

/-- Upper iso-revenue posted price $\sup \{p \in [0, 1] \mid \mathcal{R}_{P_0}(p) \ge c\}$. -/
noncomputable def isoRevUpper (P₀ : Measure ℝ) (c : ℝ) : ℝ :=
  sSup {p : ℝ | p ∈ Icc (0 : ℝ) 1 ∧ c ≤ postedRevenue P₀ p}

/-- Definitional unfolding of `isoRevUpper`. -/
theorem isoRevUpper_def (P₀ : Measure ℝ) (c : ℝ) :
    isoRevUpper P₀ c = sSup {p : ℝ | p ∈ Icc (0 : ℝ) 1 ∧ c ≤ postedRevenue P₀ p} := rfl

/-- Under `IsRegularDist P₀`, `postedRevenue P₀` is strictly unimodal around an interior monopoly
price `p₀ ∈ (0, 1)`, and `isoRevLower P₀ c`, `isoRevUpper P₀ c` are the sole posted prices in
`[0, 1]` yielding revenue `c ∈ [0, maxPostedRevenue P₀]`. -/
theorem isoRev_characterization_of_isRegularDist {P₀ : Measure ℝ} (hreg : IsRegularDist P₀) :
    0 < maxPostedRevenue P₀ ∧
      ∃ p₀ ∈ Ioo (0 : ℝ) 1,
        postedRevenue P₀ p₀ = maxPostedRevenue P₀ ∧
        StrictMonoOn (postedRevenue P₀) (Icc 0 p₀) ∧
        StrictAntiOn (postedRevenue P₀) (Icc p₀ 1) ∧
        ∀ c ∈ Icc (0 : ℝ) (maxPostedRevenue P₀),
          isoRevLower P₀ c ∈ Icc 0 p₀ ∧
          isoRevUpper P₀ c ∈ Icc p₀ 1 ∧
          isoRevLower P₀ c ≤ isoRevUpper P₀ c ∧
          postedRevenue P₀ (isoRevLower P₀ c) = c ∧
          postedRevenue P₀ (isoRevUpper P₀ c) = c ∧
          {p ∈ Icc (0 : ℝ) 1 | postedRevenue P₀ p = c} = {isoRevLower P₀ c, isoRevUpper P₀ c} := by
  obtain ⟨f, hf⟩ := hreg
  have := hf.isUnitDist.isProbabilityMeasure; have := hf.noAtoms
  have hanti_c := strictAntiOn_ccdf_of_deriv_pos hf.isUnitDist hf.hasDerivAt_cdf hf.density_pos
  have hPi : 0 < maxPostedRevenue P₀ := by
    have hc : 0 < ccdf P₀ (1 / 2) := (ccdf_eq_zero_of_one_le hf.isUnitDist le_rfl) ▸
      hanti_c (by norm_num) ⟨zero_le_one, le_rfl⟩ (by norm_num)
    refine (?_ : 0 < postedRevenue P₀ (1 / 2)).trans_le (le_maxPostedRevenue P₀ (by norm_num))
    rw [postedRevenue_def, leftCcdf_eq_ccdf_of_noAtoms]; positivity
  obtain ⟨p₀, hp₀_Icc, hgr⟩ := exists_isGreatest_postedRevenue P₀
  have hp₀_eq : postedRevenue P₀ p₀ = maxPostedRevenue P₀ := hgr.csSup_eq.symm
  have hR0 : postedRevenue P₀ 0 = 0 := by simp [postedRevenue_def]
  have hR1 : postedRevenue P₀ 1 = 0 := by
    rw [postedRevenue_def, leftCcdf_eq_ccdf_of_noAtoms,
      ccdf_eq_zero_of_one_le hf.isUnitDist le_rfl, mul_zero]
  have hp₀ : p₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hp₀_Icc.1 (fun h ↦ by rw [← h, hR0] at hp₀_eq; linarith),
      lt_of_le_of_ne hp₀_Icc.2 (fun h ↦ by rw [h, hR1] at hp₀_eq; linarith)⟩
  have hderiv_R : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (postedRevenue P₀) (-f x * (x - ccdf P₀ x / f x)) x := fun x hx ↦ by
    rw [show postedRevenue P₀ = fun y ↦ y * (1 - ProbabilityTheory.cdf P₀ y) from
      funext fun y ↦ by rw [postedRevenue_def, leftCcdf_eq_ccdf_of_noAtoms, ccdf_def]]
    refine ((hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub
      (hf.hasDerivAt_cdf x hx))).congr_deriv ?_
    dsimp; rw [← ccdf_def]; field_simp [(hf.density_pos x hx).ne']; ring
  have hloc : IsLocalMax (postedRevenue P₀) p₀ := by
    filter_upwards [Ioo_mem_nhds hp₀.1 hp₀.2] with x hx
    exact hgr.2 ⟨x, ⟨hx.1.le, hx.2.le⟩, rfl⟩
  have hvirt0 : p₀ - ccdf P₀ p₀ / f p₀ = 0 := by
    rcases mul_eq_zero.mp (hloc.hasDerivAt_eq_zero (hderiv_R p₀ hp₀)) with h | h
    · exfalso; linarith [hf.density_pos p₀ hp₀]
    · exact h
  have hcont := continuous_postedRevenue_of_noAtoms P₀
  have hmono : StrictMonoOn (postedRevenue P₀) (Icc 0 p₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 p₀) hcont.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hp₀.2⟩
    have hv := hf.strictMonoOn_virtualVal hx01 hp₀ hx.2
    dsimp only at hv; rw [(hderiv_R x hx01).deriv]; nlinarith [hf.density_pos x hx01, hvirt0]
  have hanti : StrictAntiOn (postedRevenue P₀) (Icc p₀ 1) := fun x hx y hy hxy ↦
    neg_lt_neg_iff.mp <| (strictMonoOn_of_deriv_pos (convex_Icc p₀ 1) hcont.neg.continuousOn
      fun z hz ↦ by
        rw [interior_Icc] at hz
        have hz01 : z ∈ Ioo (0 : ℝ) 1 := ⟨hp₀.1.trans hz.1, hz.2⟩
        have hv := hf.strictMonoOn_virtualVal hp₀ hz01 hz.1
        dsimp only at hv; rw [((hderiv_R z hz01).neg).deriv]
        nlinarith [hf.density_pos z hz01, hvirt0]) hx hy hxy
  refine ⟨hPi, p₀, hp₀, hp₀_eq, hmono, hanti, fun c hc ↦ ?_⟩
  obtain ⟨u, hu_mem, hu_eq⟩ :=
    (hR0 ▸ hp₀_eq ▸ intermediate_value_Icc hp₀.1.le hcont.continuousOn) hc
  obtain ⟨w, hw_mem, hw_eq⟩ :=
    (hR1 ▸ hp₀_eq ▸ intermediate_value_Icc' hp₀.2.le hcont.continuousOn) hc
  have huw : u ≤ w := hu_mem.2.trans hw_mem.1
  have hset : {p : ℝ | p ∈ Icc (0 : ℝ) 1 ∧ c ≤ postedRevenue P₀ p} = Icc u w := by
    ext p; simp only [Set.mem_ofPred_eq, mem_Icc]
    refine ⟨fun ⟨hp, hcp⟩ ↦ ⟨?_, ?_⟩,
      fun ⟨hup, hpw⟩ ↦ ⟨⟨hu_mem.1.trans hup, hpw.trans hw_mem.2⟩, ?_⟩⟩
    · by_contra hlt; push Not at hlt
      exact (hmono ⟨hp.1, hlt.le.trans hu_mem.2⟩ hu_mem hlt).not_ge (hu_eq ▸ hcp)
    · by_contra hgt; push Not at hgt
      exact (hanti hw_mem ⟨hw_mem.1.trans hgt.le, hp.2⟩ hgt).not_ge (hw_eq ▸ hcp)
    · rcases le_total p p₀ with hpp₀ | hp₀p
      · exact hu_eq ▸ hmono.monotoneOn hu_mem ⟨hu_mem.1.trans hup, hpp₀⟩ hup
      · exact hw_eq ▸ hanti.antitoneOn ⟨hp₀p, hpw.trans hw_mem.2⟩ hw_mem hpw
  rw [show isoRevLower P₀ c = u by rw [isoRevLower, hset, csInf_Icc huw],
    show isoRevUpper P₀ c = w by rw [isoRevUpper, hset, csSup_Icc huw]]
  refine ⟨hu_mem, hw_mem, huw, hu_eq, hw_eq, ?_⟩
  ext p; simp only [Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨hp, hpc⟩ ↦ ?_, ?_⟩
  · rcases le_total p p₀ with hpp₀ | hp₀p
    · left; by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hmono ⟨hp.1, hpp₀⟩ hu_mem hlt]
      · linarith [hmono hu_mem ⟨hp.1, hpp₀⟩ hgt]
    · right; by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hanti ⟨hp₀p, hp.2⟩ hw_mem hlt]
      · linarith [hanti hw_mem ⟨hp₀p, hp.2⟩ hgt]
  · rintro (rfl | rfl)
    · exact ⟨⟨hu_mem.1, hu_mem.2.trans hp₀.2.le⟩, hu_eq⟩
    · exact ⟨⟨hp₀.1.le.trans hw_mem.1, hw_mem.2⟩, hw_eq⟩

/-- For a Myerson-regular distribution `P₀`, the iso-revenue endpoint ratio
`c ↦ isoRevUpper P₀ c / isoRevLower P₀ c` is strictly decreasing on `(0, maxPostedRevenue P₀]`. -/
theorem strictAntiOn_isoRevRatio_of_isRegularDist {P₀ : Measure ℝ}
    (hreg : IsRegularDist P₀) :
    StrictAntiOn (fun c ↦ isoRevUpper P₀ c / isoRevLower P₀ c)
      (Ioc 0 (maxPostedRevenue P₀)) := by
  obtain ⟨_, p₀, hp₀, _, hmono, hanti, hchar⟩ := isoRev_characterization_of_isRegularDist hreg
  intro c₁ hc₁ c₂ hc₂ hc12
  have hc₁' : c₁ ∈ Icc 0 (maxPostedRevenue P₀) := ⟨hc₁.1.le, hc₁.2⟩
  have hc₂' : c₂ ∈ Icc 0 (maxPostedRevenue P₀) := ⟨hc₂.1.le, hc₂.2⟩
  have hlt_u : isoRevLower P₀ c₁ < isoRevLower P₀ c₂ := by
    by_contra hge; push Not at hge
    exact hc12.not_ge ((hchar c₁ hc₁').2.2.2.1 ▸ (hchar c₂ hc₂').2.2.2.1 ▸
      hmono.monotoneOn (hchar c₂ hc₂').1 (hchar c₁ hc₁').1 hge)
  have hlt_w : isoRevUpper P₀ c₂ < isoRevUpper P₀ c₁ := by
    by_contra hle; push Not at hle
    exact hc12.not_ge ((hchar c₁ hc₁').2.2.2.2.1 ▸ (hchar c₂ hc₂').2.2.2.2.1 ▸
      hanti.antitoneOn (hchar c₁ hc₁').2.1 (hchar c₂ hc₂').2.1 hle)
  have hu₁_pos : 0 < isoRevLower P₀ c₁ := lt_of_le_of_ne (hchar c₁ hc₁').1.1 fun h ↦ by
    have hR := (hchar c₁ hc₁').2.2.2.1
    rw [← h, postedRevenue_def, zero_mul] at hR; linarith [hc₁.1]
  dsimp only; rw [div_lt_div_iff₀ (hu₁_pos.trans hlt_u) hu₁_pos]
  nlinarith [hp₀.1.trans_le (hchar c₂ hc₂').2.1.1]

/-- **Unique iso-revenue ratio root**: under `IsRegularDist P₀` and `0 < k`, there is a unique
`c* ∈ (0, maxPostedRevenue P₀)` solving `isoRevUpper P₀ c* / isoRevLower P₀ c* = (k + 1) / k`. -/
theorem existsUnique_isoRevRatio_eq {P₀ : Measure ℝ} (hreg : IsRegularDist P₀) {k : ℝ}
    (hk : 0 < k) :
    ∃! c, c ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀) ∧
      isoRevUpper P₀ c / isoRevLower P₀ c = (k + 1) / k := by
  obtain ⟨f, hf⟩ := hreg
  have := hf.isUnitDist.isProbabilityMeasure; have := hf.noAtoms
  obtain ⟨hPi, p₀, hp₀, hp₀_eq, hmono, hanti, hchar⟩ :=
    isoRev_characterization_of_isRegularDist ⟨f, hf⟩
  have hanti_ratio := strictAntiOn_isoRevRatio_of_isRegularDist ⟨f, hf⟩
  let p₁ := (k / (k + 1)) * p₀
  have hp₁_pos : 0 < p₁ := mul_pos (div_pos hk (by linarith)) hp₀.1
  have hp₁_lt : p₁ < p₀ :=
    mul_lt_of_lt_one_left hp₀.1 ((div_lt_one (by linarith)).mpr (by linarith))
  let G : ℝ → ℝ := fun p ↦ postedRevenue P₀ (((k + 1) / k) * p) - postedRevenue P₀ p
  have hG_cont : Continuous G :=
    ((continuous_postedRevenue_of_noAtoms P₀).comp (continuous_const.mul continuous_id)).sub
      (continuous_postedRevenue_of_noAtoms P₀)
  have hGp₁ : 0 < G p₁ := by
    have hmul : ((k + 1) / k) * p₁ = p₀ := by
      simp only [p₁]; field_simp [hk.ne', show k + 1 ≠ 0 by linarith]
    simp only [G, hmul]; linarith [hmono ⟨hp₁_pos.le, hp₁_lt.le⟩ ⟨hp₀.1.le, le_rfl⟩ hp₁_lt]
  have hGp₀ : G p₀ < 0 := by
    simp only [G]; have hgt : p₀ < ((k + 1) / k) * p₀ := by
      rw [lt_mul_iff_one_lt_left hp₀.1, one_lt_div hk]; linarith
    rcases le_or_gt (((k + 1) / k) * p₀) 1 with hle1 | hgt1
    · linarith [hanti ⟨le_rfl, hp₀.2.le⟩ ⟨hgt.le, hle1⟩ hgt]
    · rw [postedRevenue_def, leftCcdf_eq_ccdf_of_noAtoms,
        ccdf_eq_zero_of_one_le hf.isUnitDist hgt1.le, mul_zero]; linarith [hp₀_eq ▸ hPi]
  obtain ⟨u, hu_Icc, hGu⟩ := intermediate_value_Icc' hp₁_lt.le hG_cont.continuousOn
    ⟨hGp₀.le, hGp₁.le⟩
  have hu_Ioo : u ∈ Ioo p₁ p₀ :=
    ⟨lt_of_le_of_ne hu_Icc.1 (fun h ↦ by rw [← h] at hGu; linarith),
      lt_of_le_of_ne hu_Icc.2 (fun h ↦ by rw [h] at hGu; linarith)⟩
  let c := postedRevenue P₀ u
  have hc_pos : 0 < c := (show postedRevenue P₀ 0 = 0 by simp [postedRevenue_def]) ▸
    hmono ⟨le_rfl, hp₀.1.le⟩ ⟨(hp₁_pos.trans hu_Ioo.1).le, hu_Ioo.2.le⟩ (hp₁_pos.trans hu_Ioo.1)
  have hc_lt : c < maxPostedRevenue P₀ :=
    hp₀_eq ▸ hmono ⟨(hp₁_pos.trans hu_Ioo.1).le, hu_Ioo.2.le⟩ ⟨hp₀.1.le, le_rfl⟩ hu_Ioo.2
  set w := ((k + 1) / k) * u
  have hRw : postedRevenue P₀ w = c := sub_eq_zero.mp hGu
  have hw_gt : p₀ < w := by
    have : ((k + 1) / k) * p₁ = p₀ := by
      simp only [p₁]; field_simp [hk.ne', show k + 1 ≠ 0 by linarith]
    exact this ▸ mul_lt_mul_of_pos_left hu_Ioo.1 (by positivity)
  have hw_lt1 : w < 1 := by
    by_contra hge; push Not at hge
    rw [postedRevenue_def, leftCcdf_eq_ccdf_of_noAtoms,
      ccdf_eq_zero_of_one_le hf.isUnitDist hge,
      mul_zero] at hRw; linarith
  obtain ⟨hu_c, hw_c, -, hRu_c, hRw_c, -⟩ := hchar c ⟨hc_pos.le, hc_lt.le⟩
  have hu_eq : isoRevLower P₀ c = u := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hmono hu_c ⟨(hp₁_pos.trans hu_Ioo.1).le, hu_Ioo.2.le⟩ hlt]
    · linarith [hmono ⟨(hp₁_pos.trans hu_Ioo.1).le, hu_Ioo.2.le⟩ hu_c hgt]
  have hw_eq : isoRevUpper P₀ c = w := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hanti hw_c ⟨hw_gt.le, hw_lt1.le⟩ hlt]
    · linarith [hanti ⟨hw_gt.le, hw_lt1.le⟩ hw_c hgt]
  have hrat_c : isoRevUpper P₀ c / isoRevLower P₀ c = (k + 1) / k := by
    rw [hu_eq, hw_eq, mul_div_cancel_right₀ _ (hp₁_pos.trans hu_Ioo.1).ne']
  refine ⟨c, ⟨⟨hc_pos, hc_lt⟩, hrat_c⟩, fun c' ⟨hc', hrat'⟩ ↦ ?_⟩
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt_r := hanti_ratio ⟨hc'.1, hc'.2.le⟩ ⟨hc_pos, hc_lt.le⟩ hlt
    dsimp only at hlt_r; linarith
  · have hgt_r := hanti_ratio ⟨hc_pos, hc_lt.le⟩ ⟨hc'.1, hc'.2.le⟩ hgt
    dsimp only at hgt_r; linarith

/-- **Optimal posted price under Myerson regularity**: `isoRevLower P₀ c` is the unique global
maximizer of `p ↦ ppFragilityAdjRev P₀ p k` on `[0, 1]`. -/
theorem unique_max_ppFragilityAdjRev_of_isRegularDist {P₀ : Measure ℝ} (hreg : IsRegularDist P₀)
    {k c : ℝ} (hk : 0 < k) (hc : c ∈ Ioo (0 : ℝ) (maxPostedRevenue P₀))
    (hrat : isoRevUpper P₀ c / isoRevLower P₀ c = (k + 1) / k) :
    isoRevLower P₀ c ∈ Ioo (0 : ℝ) (k / (k + 1)) ∧
      (∀ p ∈ Icc (0 : ℝ) 1, p ≠ isoRevLower P₀ c →
        ppFragilityAdjRev P₀ p k < ppFragilityAdjRev P₀ (isoRevLower P₀ c) k) ∧
      ppMaxFragilityAdjRev P₀ k = ppFragilityAdjRev P₀ (isoRevLower P₀ c) k ∧
      ppMaxFragilityAdjRev P₀ k = k * ∫ x in isoRevLower P₀ c..isoRevUpper P₀ c, ccdf P₀ x := by
  obtain ⟨f, hf⟩ := hreg
  have := hf.isUnitDist.isProbabilityMeasure; have := hf.noAtoms
  obtain ⟨_, p₀, hp₀, hp₀_eq, hmono_R, hanti_R, hchar⟩ :=
    isoRev_characterization_of_isRegularDist ⟨f, hf⟩
  obtain ⟨hu_mem, hw_mem, _, hRu, hRw, -⟩ := hchar c ⟨hc.1.le, hc.2.le⟩
  set u := isoRevLower P₀ c; set w := isoRevUpper P₀ c
  have hu_pos : 0 < u := lt_of_le_of_ne hu_mem.1 fun h ↦ by
    rw [← h, postedRevenue_def, zero_mul] at hRu; linarith [hc.1]
  have hw_lt1 : w < 1 := lt_of_le_of_ne hw_mem.2 fun h ↦ by
    rw [h, postedRevenue_def, leftCcdf_eq_ccdf_of_noAtoms,
      ccdf_eq_zero_of_one_le hf.isUnitDist le_rfl, mul_zero] at hRw; linarith [hc.1]
  have hw_eq : w = (1 + 1 / k) * u := by
    rw [(div_eq_iff hu_pos.ne').mp hrat]; field_simp [hk.ne']
  have hu_lt_q : u < k / (k + 1) := by
    rw [lt_div_iff₀' (by linarith)]
    have h1 : (k + 1) * u / k < 1 := by
      linarith [hw_lt1, show w = (k + 1) * u / k by rw [hw_eq]; field_simp [hk.ne']]
    exact ((div_lt_iff₀ hk).mp h1).trans_eq (one_mul k)
  have hu_lt_p₀ : u < p₀ :=
    lt_of_le_of_ne hu_mem.2 fun h ↦ by rw [h, hp₀_eq] at hRu; linarith [hc.2]
  have hp₀_lt_w : p₀ < w :=
    lt_of_le_of_ne hw_mem.1 fun h ↦ by rw [← h, hp₀_eq] at hRw; linarith [hc.2]
  have hccdf_cont := continuous_ccdf_of_noAtoms P₀
  let F : ℝ → ℝ := fun z ↦ ∫ x in (0 : ℝ)..z, ccdf P₀ x
  have hF_deriv : ∀ z : ℝ, HasDerivAt F (ccdf P₀ z) z := fun z ↦
    intervalIntegral.integral_hasDerivAt_right (hccdf_cont.intervalIntegrable 0 z)
      (hccdf_cont.stronglyMeasurableAtFilter volume (𝓝 z)) hccdf_cont.continuousAt
  have hρ_eq_F : ∀ p ∈ Icc (0 : ℝ) 1,
      ppFragilityAdjRev P₀ p k = k * (F ((1 + 1 / k) * p) - F p) := fun p hp ↦ by
    rw [ppFragilityAdjRev_eq_mul_integral_ccdf hf.isUnitDist hp hk]; congr 1
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hccdf_cont.intervalIntegrable (μ := volume) 0 p)
      (hccdf_cont.intervalIntegrable (μ := volume) p ((1 + 1 / k) * p))
    dsimp only [F]; linarith
  have hderiv_ρ : ∀ p ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun x ↦ ppFragilityAdjRev P₀ x k)
      (k * ((1 + 1 / k) * ccdf P₀ ((1 + 1 / k) * p) - ccdf P₀ p)) p := fun p hp ↦ by
    have hd1 : HasDerivAt (fun x ↦ F ((1 + 1 / k) * x))
        (ccdf P₀ ((1 + 1 / k) * p) * (1 + 1 / k)) p :=
      (hF_deriv ((1 + 1 / k) * p)).comp p (((hasDerivAt_id p).const_mul (1 + 1 / k)).congr_deriv
        (mul_one _))
    refine (((hd1.sub (hF_deriv p)).const_mul k).congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hp.1 hp.2] with x hx using hρ_eq_F x ⟨hx.1.le, hx.2.le⟩
  have hsign : ∀ p : ℝ, p * (k * ((1 + 1 / k) * ccdf P₀ ((1 + 1 / k) * p) - ccdf P₀ p)) =
      k * (postedRevenue P₀ ((1 + 1 / k) * p) - postedRevenue P₀ p) := fun p ↦ by
    rw [postedRevenue_def, postedRevenue_def, leftCcdf_eq_ccdf_of_noAtoms,
      leftCcdf_eq_ccdf_of_noAtoms]
    ring
  have hcont_ρ := continuous_ppFragilityAdjRev_left P₀ hk.le
  have hmono_lo : StrictMonoOn (fun p ↦ ppFragilityAdjRev P₀ p k) (Icc 0 u) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 u) hcont_ρ.continuousOn fun p hp ↦ ?_
    rw [interior_Icc] at hp
    have hp01 : p ∈ Ioo (0 : ℝ) 1 := ⟨hp.1, hp.2.trans (hu_lt_p₀.trans hp₀.2)⟩
    rw [(hderiv_ρ p hp01).deriv]
    have hp_lt_qp : p < (1 + 1 / k) * p :=
      by linarith [div_pos hp.1 hk, show (1 + 1 / k) * p = p + p / k by ring]
    have hqp_lt_w : (1 + 1 / k) * p < w := by
      rw [hw_eq]; exact mul_lt_mul_of_pos_left hp.2 (by positivity)
    have hRdiff : postedRevenue P₀ p < postedRevenue P₀ ((1 + 1 / k) * p) := by
      rcases le_or_gt ((1 + 1 / k) * p) p₀ with hle | hgt
      · exact hmono_R ⟨hp.1.le, hp_lt_qp.le.trans hle⟩ ⟨hp.1.le.trans hp_lt_qp.le, hle⟩ hp_lt_qp
      · linarith [hmono_R ⟨hp.1.le, (hp.2.trans hu_lt_p₀).le⟩ hu_mem hp.2,
          hanti_R ⟨hgt.le, (hqp_lt_w.trans hw_lt1).le⟩ hw_mem hqp_lt_w]
    have hpmul : 0 < p * (k * ((1 + 1 / k) * ccdf P₀ ((1 + 1 / k) * p) - ccdf P₀ p)) := by
      rw [hsign p]; exact mul_pos hk (sub_pos.mpr hRdiff)
    exact pos_of_mul_pos_right hpmul hp.1.le
  have hanti_hi : StrictAntiOn (fun p ↦ ppFragilityAdjRev P₀ p k) (Icc u 1) := by
    intro x hx y hy hxy
    refine neg_lt_neg_iff.mp <| (strictMonoOn_of_deriv_pos (convex_Icc u 1)
      hcont_ρ.neg.continuousOn fun p hp ↦ ?_) hx hy hxy
    rw [interior_Icc] at hp
    have hp01 : p ∈ Ioo (0 : ℝ) 1 := ⟨hu_pos.trans hp.1, hp.2⟩
    rw [((hderiv_ρ p hp01).neg).deriv]
    have hp_lt_qp : p < (1 + 1 / k) * p :=
      by linarith [div_pos hp01.1 hk, show (1 + 1 / k) * p = p + p / k by ring]
    have hw_lt_qp : w < (1 + 1 / k) * p := by
      rw [hw_eq]; exact mul_lt_mul_of_pos_left hp.1 (by positivity)
    have hRdiff : postedRevenue P₀ ((1 + 1 / k) * p) < postedRevenue P₀ p := by
      rcases le_or_gt 1 ((1 + 1 / k) * p) with hge1 | hlt1
      · rw [postedRevenue_def, leftCcdf_eq_ccdf_of_noAtoms,
          ccdf_eq_zero_of_one_le hf.isUnitDist hge1, mul_zero]
        have hanti_c :=
          strictAntiOn_ccdf_of_deriv_pos hf.isUnitDist hf.hasDerivAt_cdf hf.density_pos
        have hcp : 0 < ccdf P₀ p := (ccdf_eq_zero_of_one_le hf.isUnitDist le_rfl) ▸
          hanti_c ⟨hp01.1.le, hp01.2.le⟩ ⟨zero_le_one, le_rfl⟩ hp01.2
        rw [postedRevenue_def, leftCcdf_eq_ccdf_of_noAtoms]; exact mul_pos hp01.1 hcp
      · rcases lt_or_ge p p₀ with hplt | hpge
        · linarith [hanti_R hw_mem ⟨(hp₀_lt_w.trans hw_lt_qp).le, hlt1.le⟩ hw_lt_qp,
            hmono_R hu_mem ⟨hp01.1.le, hplt.le⟩ hp.1]
        · exact hanti_R ⟨hpge, hp01.2.le⟩ ⟨hpge.trans hp_lt_qp.le, hlt1.le⟩ hp_lt_qp
    have hneg_mul : p * (k * ((1 + 1 / k) * ccdf P₀ ((1 + 1 / k) * p) - ccdf P₀ p)) < 0 := by
      rw [hsign p]; exact mul_neg_of_pos_of_neg hk (sub_neg.mpr hRdiff)
    by_contra hle; push Not at hle
    linarith [mul_nonneg hp01.1.le (neg_nonpos.mp hle)]
  have hu_Icc : u ∈ Icc (0 : ℝ) 1 := ⟨hu_pos.le, (hu_lt_p₀.trans hp₀.2).le⟩
  have hmax : ∀ p ∈ Icc (0 : ℝ) 1, p ≠ u → ppFragilityAdjRev P₀ p k < ppFragilityAdjRev P₀ u k := by
    intro p hp hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmono_lo ⟨hp.1, hlt.le⟩ ⟨hu_pos.le, le_rfl⟩ hlt
    · exact hanti_hi ⟨le_rfl, hu_Icc.2⟩ ⟨hgt.le, hp.2⟩ hgt
  have hsup : ppMaxFragilityAdjRev P₀ k = ppFragilityAdjRev P₀ u k := by
    refine le_antisymm ?_ (le_ppMaxFragilityAdjRev P₀ hu_Icc hk.le)
    obtain ⟨p, hp, hgr⟩ := exists_isGreatest_ppFragilityAdjRev P₀ hk.le
    rw [ppMaxFragilityAdjRev_def, hgr.csSup_eq]
    rcases eq_or_ne p u with rfl | hne
    · exact le_rfl
    · exact (hmax p hp hne).le
  exact ⟨⟨hu_pos, hu_lt_q⟩, hmax, hsup,
    hsup.trans (hw_eq ▸ ppFragilityAdjRev_eq_mul_integral_ccdf hf.isUnitDist hu_Icc hk)⟩

/-- Under `IsRegularDist P₀`, `ppMaxFragilityAdjRev P₀` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_ppMaxFragilityAdjRev_of_isRegularDist {P₀ : Measure ℝ}
    (hreg : IsRegularDist P₀) : StrictMonoOn (ppMaxFragilityAdjRev P₀) (Ioi (0 : ℝ)) := by
  intro k₁ hk₁ k₂ hk₂ hk12
  obtain ⟨c₁, ⟨hc₁, hrat₁⟩, -⟩ := existsUnique_isoRevRatio_eq hreg hk₁
  obtain ⟨hu₁, -, hsup₁, -⟩ := unique_max_ppFragilityAdjRev_of_isRegularDist hreg hk₁ hc₁ hrat₁
  obtain ⟨f, hf⟩ := hreg
  have := hf.isUnitDist.isProbabilityMeasure; have := hf.noAtoms
  set u := isoRevLower P₀ c₁
  have hu_Icc : u ∈ Icc (0 : ℝ) 1 :=
    ⟨hu₁.1.le, (hu₁.2.trans ((div_lt_one (by linarith [hk₁.out])).mpr (by linarith))).le⟩
  rw [hsup₁]
  refine lt_of_lt_of_le ?_ (le_ppMaxFragilityAdjRev P₀ hu_Icc hk₂.out.le)
  set q₂ := (1 + 1 / k₂) * u with hq₂_def
  have hq₂_lt1 : q₂ < 1 := by
    have hlt : q₂ < (1 + 1 / k₁) * u :=
      mul_lt_mul_of_pos_right (add_lt_add_right (one_div_lt_one_div_of_lt hk₁ hk12) 1) hu₁.1
    have h1 := (lt_div_iff₀' (show (0 : ℝ) < k₁ + 1 by linarith [hk₁.out])).mp hu₁.2
    have h2 : (k₁ + 1) * u / k₁ < 1 := (div_lt_iff₀ hk₁).mpr (h1.trans_eq (one_mul k₁).symm)
    linarith [show (1 + 1 / k₁) * u = (k₁ + 1) * u / k₁ by field_simp [hk₁.out.ne']]
  have hu_lt_q₂ : u < q₂ := by
    linarith [div_pos hu₁.1 hk₂.out, show q₂ = u + u / k₂ by rw [hq₂_def]; ring]
  set a := (2 * u + q₂) / 3 with ha_def
  set b := (u + 2 * q₂) / 3 with hb_def
  have hab : a < b := by linarith [ha_def, hb_def]
  have hmono_cdf : StrictMonoOn (ProbabilityTheory.cdf P₀) (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuous_cdf_of_noAtoms P₀).continuousOn
      fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hf.hasDerivAt_cdf x hx).deriv]; exact hf.density_pos x hx
  have hmeas_pos : 0 < P₀.real (Ioc a b) := by
    have hd : Iic b \ Iic a = Ioc a b := by ext x; simp
    rw [← hd, measureReal_sdiff (Iic_subset_Iic.mpr hab.le) measurableSet_Iic,
      ← cdf_eq_real, ← cdf_eq_real, sub_pos]
    exact hmono_cdf ⟨by linarith [hu₁.1, ha_def], by linarith [ha_def]⟩
      ⟨by linarith [hu₁.1, hb_def], by linarith [hb_def]⟩ hab
  set δ := (k₂ - k₁) * (a - u) with hδ_def
  have hδ_pos : 0 < δ := mul_pos (sub_pos.mpr hk12) (by linarith [ha_def])
  have hdiff : δ * P₀.real (Ioc a b) ≤ ppFragilityAdjRev P₀ u k₂ - ppFragilityAdjRev P₀ u k₁ := by
    rw [ppFragilityAdjRev, ppFragilityAdjRev,
      ← integral_sub (integrable_min_pp P₀ u hk₂.out.le) (integrable_min_pp P₀ u hk₁.out.le),
      show δ * P₀.real (Ioc a b) = ∫ v, (Ioc a b).indicator (fun _ ↦ δ) v ∂P₀ by
        rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_comm]]
    refine integral_mono ((integrable_const δ).indicator measurableSet_Ioc)
      ((integrable_min_pp P₀ u hk₂.out.le).sub (integrable_min_pp P₀ u hk₁.out.le)) fun v ↦ ?_
    by_cases hv : v ∈ Ioc a b
    · rw [indicator_of_mem hv]
      have hvu : 0 ≤ v - u := by linarith [hv.1, ha_def]
      have hk2_lt : k₂ * (v - u) < u := (lt_div_iff₀' hk₂.out).mp
        (by linarith [hv.2, hb_def, show q₂ = u + u / k₂ by rw [hq₂_def]; ring])
      have hk1_lt : k₁ * (v - u) < u := (mul_le_mul_of_nonneg_right hk12.le hvu).trans_lt hk2_lt
      rw [max_eq_left hvu, min_eq_right hk2_lt.le, min_eq_right hk1_lt.le, hδ_def]
      nlinarith [hv.1]
    · rw [indicator_of_notMem hv]
      exact sub_nonneg.mpr
        (min_le_min_left u (mul_le_mul_of_nonneg_right hk12.le (le_max_right _ _)))
  linarith [mul_pos hδ_pos hmeas_pos]

/-! ### 4. Quadratic and uniform reference distributions -/

/-- `uniformUnitDist` satisfies `HasRegularDensity` with unit density `1`. -/
theorem hasRegularDensity_uniformUnitDist :
    HasRegularDensity uniformUnitDist (fun _ ↦ 1) := by
  refine ⟨isUnitDist_uniformUnitDist, inferInstance, fun x hx ↦ ?_, fun _ _ ↦ zero_lt_one, ?_⟩
  · refine (hasDerivAt_id x).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact cdf_uniformUnitDist_of_mem_Icc ⟨hy.1.le, hy.2.le⟩
  · intro x hx y hy hxy; dsimp only
    rw [ccdf_uniformUnitDist_of_mem_Icc ⟨hx.1.le, hx.2.le⟩,
      ccdf_uniformUnitDist_of_mem_Icc ⟨hy.1.le, hy.2.le⟩]; linarith

/-- `uniformUnitDist` is Myerson-regular. -/
theorem isRegularDist_uniformUnitDist : IsRegularDist uniformUnitDist :=
  ⟨_, hasRegularDensity_uniformUnitDist⟩

/-- Non-uniform quadratic valuation distribution on `[0, 1]` with CDF $P_0(x) = x^2$. -/
noncomputable def quadUnitDist : Measure ℝ :=
  (StieltjesFunction.mk (fun x ↦ min 1 (max 0 x ^ 2))
    (fun _ _ hxy ↦ min_le_min le_rfl (pow_le_pow_left₀ (le_max_left 0 _) (max_le_max le_rfl hxy) 2))
    (fun _ ↦ (continuous_const.min
      ((continuous_const.max continuous_id).pow 2)).continuousAt.continuousWithinAt)).measure

/-- `quadUnitDist` is an atomless regular distribution on `[0, 1]` with density `2x` on `(0, 1)`. -/
theorem hasRegularDensity_quadUnitDist :
    HasRegularDensity quadUnitDist (fun x ↦ 2 * x) := by
  let F : StieltjesFunction ℝ := ⟨fun x ↦ min 1 (max 0 x ^ 2),
    fun _ _ hxy ↦ min_le_min le_rfl (pow_le_pow_left₀ (le_max_left 0 _) (max_le_max le_rfl hxy) 2),
    fun _ ↦ (continuous_const.min
      ((continuous_const.max continuous_id).pow 2)).continuousAt.continuousWithinAt⟩
  have hdef : quadUnitDist = F.measure := rfl
  have hcont : Continuous F :=
    continuous_const.min ((continuous_const.max continuous_id).pow 2)
  have hF_Icc : ∀ x ∈ Icc (0 : ℝ) 1, F x = x ^ 2 := fun x hx ↦ by
    change min 1 (max 0 x ^ 2) = x ^ 2
    rw [max_eq_right hx.1, min_eq_right (by nlinarith [hx.1, hx.2])]
  have hbot : Tendsto F atBot (𝓝 0) := tendsto_const_nhds.congr' (by
    filter_upwards [Iic_mem_atBot (0 : ℝ)] with x hx
    change (0 : ℝ) = min 1 (max 0 x ^ 2); rw [max_eq_left hx]; norm_num)
  have htop : Tendsto F atTop (𝓝 1) := tendsto_const_nhds.congr' (by
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with x hx
    change (1 : ℝ) = min 1 (max 0 x ^ 2)
    rw [max_eq_right (zero_le_one.trans hx.out), min_eq_left (by nlinarith [hx.out])])
  have hIio : F.measure (Iio 0) = 0 := by
    rw [StieltjesFunction.measure_Iio F hbot 0,
      leftLim_eq_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds),
      hF_Icc 0 ⟨le_rfl, zero_le_one⟩]; norm_num
  have hIoi : F.measure (Ioi 1) = 0 := by
    rw [StieltjesFunction.measure_Ioi F htop 1, hF_Icc 1 ⟨zero_le_one, le_rfl⟩]; norm_num
  have hunit : IsUnitDist quadUnitDist := by
    rw [hdef]
    exact ⟨F.isProbabilityMeasure hbot htop,
      measure_mono_null
        (fun x hx ↦ by rwa [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx)
        (measure_union_null hIio hIoi)⟩
  have := hunit.isProbabilityMeasure
  have hno : NullSingletonClass quadUnitDist := ⟨fun x ↦ by
    rw [hdef, StieltjesFunction.measure_singleton,
      leftLim_eq_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds),
      sub_self, ENNReal.ofReal_zero]⟩
  have hcdf : ∀ x ∈ Icc (0 : ℝ) 1, ProbabilityTheory.cdf quadUnitDist x = x ^ 2 := fun x hx ↦ by
    rw [cdf_eq_real, measureReal_def, hdef, StieltjesFunction.measure_Iic F hbot x,
      sub_zero, hF_Icc x hx, ENNReal.toReal_ofReal (sq_nonneg x)]
  refine ⟨hunit, hno, fun x hx ↦ ?_, fun x hx ↦ by linarith [hx.1], fun x hx y hy hxy ↦ ?_⟩
  · refine (((hasDerivAt_id x).pow 2).congr_deriv (by dsimp; ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz using hcdf z ⟨hz.1.le, hz.2.le⟩
  · dsimp only
    rw [ccdf_def, hcdf x ⟨hx.1.le, hx.2.le⟩, ccdf_def, hcdf y ⟨hy.1.le, hy.2.le⟩]
    have hsimp : ∀ z > (0 : ℝ), z - (1 - z ^ 2) / (2 * z) = (3 / 2) * z - 1 / (2 * z) :=
      fun z hz ↦ by field_simp [hz.ne']; ring
    rw [hsimp x hx.1, hsimp y hy.1]
    have hinv : 1 / (2 * y) < 1 / (2 * x) :=
      one_div_lt_one_div_of_lt (by linarith [hx.1]) (by linarith)
    linarith

/-- Closed-form expression for `ppFragilityAdjRev uniformUnitDist p k` (`p ∈ [0, 1]`, `0 < k`). -/
theorem ppFragilityAdjRev_uniformUnitDist {p k : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hk : 0 < k) :
    ppFragilityAdjRev uniformUnitDist p k =
      if (1 + 1 / k) * p ≤ 1 then p - (1 + 1 / (2 * k)) * p ^ 2
      else (k / 2) * (1 - p) ^ 2 := by
  rw [ppFragilityAdjRev_eq_mul_integral_ccdf_min isUnitDist_uniformUnitDist hp hk]
  set q := min 1 ((1 + 1 / k) * p)
  have hpq : p ≤ q := le_min hp.2
    (by linarith [div_nonneg hp.1 hk.le, show (1 + 1 / k) * p = p + p / k by ring])
  have hq1 : q ≤ 1 := min_le_left _ _
  have heq : EqOn (ccdf uniformUnitDist) (fun x ↦ 1 - x) (uIcc p q) := fun x hx ↦ by
    rw [uIcc_of_le hpq] at hx
    exact ccdf_uniformUnitDist_of_mem_Icc ⟨hp.1.trans hx.1, hx.2.trans hq1⟩
  have hint : ∫ x in p..q, (1 - x) = (q - p) - (q ^ 2 - p ^ 2) / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        (continuous_id'.intervalIntegrable p q),
      intervalIntegral.integral_const, smul_eq_mul, mul_one, integral_id]
  rw [intervalIntegral.integral_congr heq, hint]
  split_ifs with hle
  · rw [show q = (1 + 1 / k) * p from min_eq_right hle]; field_simp [hk.ne']; ring
  · rw [show q = 1 from min_eq_left (le_of_not_ge hle)]; ring

/-- **Closed-form uniform RS-PP revenue and maximizer**: for `0 < k`, `k / (2 * k + 1)` is the
unique global maximizer of `p ↦ ppFragilityAdjRev uniformUnitDist p k` on `[0, 1]`, and
`ppMaxFragilityAdjRev uniformUnitDist k = k / (4 * k + 2)`. -/
theorem ppMaxFragilityAdjRev_uniformUnitDist {k : ℝ} (hk : 0 < k) :
    ppMaxFragilityAdjRev uniformUnitDist k = k / (4 * k + 2) ∧
      ppFragilityAdjRev uniformUnitDist (k / (2 * k + 1)) k = k / (4 * k + 2) ∧
      ∀ p ∈ Icc (0 : ℝ) 1, p ≠ k / (2 * k + 1) →
        ppFragilityAdjRev uniformUnitDist p k < k / (4 * k + 2) := by
  let p_opt := k / (2 * k + 1)
  have hp_opt_mem : p_opt ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by linarith)).mpr (by linarith)⟩
  have hval_opt : ppFragilityAdjRev uniformUnitDist p_opt k = k / (4 * k + 2) := by
    rw [ppFragilityAdjRev_uniformUnitDist hp_opt_mem hk]
    have hle : (1 + 1 / k) * p_opt ≤ 1 := by
      simp only [p_opt]; rw [← mul_div_assoc, div_le_one (by linarith)]
      field_simp [hk.ne']; linarith
    simp only [hle, ↓reduceIte, p_opt]
    field_simp [hk.ne', show 2 * k + 1 ≠ 0 by linarith, show 4 * k + 2 ≠ 0 by linarith]; ring
  have hlt : ∀ p ∈ Icc (0 : ℝ) 1, p ≠ p_opt →
      ppFragilityAdjRev uniformUnitDist p k < k / (4 * k + 2) := by
    intro p hp hne
    rw [ppFragilityAdjRev_uniformUnitDist hp hk]
    split_ifs with hle
    · have hdiff : k / (4 * k + 2) - (p - (1 + 1 / (2 * k)) * p ^ 2) =
          ((2 * k + 1) / (2 * k)) * (p - p_opt) ^ 2 := by
        simp only [p_opt]
        field_simp [hk.ne', show 2 * k + 1 ≠ 0 by linarith, show 4 * k + 2 ≠ 0 by linarith]; ring
      linarith [mul_pos (show (0 : ℝ) < (2 * k + 1) / (2 * k) by positivity)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]
    · have hp_gt : k / (k + 1) < p := by
        rw [div_lt_iff₀ (by linarith)]
        have := mul_lt_mul_of_pos_left (lt_of_not_ge hle) hk
        linarith [show k * ((1 + 1 / k) * p) = p * (k + 1) by field_simp [hk.ne']]
      have h1mp : 1 - p < 1 / (k + 1) := by
        have h1 : 1 - k / (k + 1) = 1 / (k + 1) := by
          field_simp [show k + 1 ≠ 0 by linarith]; ring
        linarith
      have hsq : (1 - p) ^ 2 < (1 / (k + 1)) ^ 2 := by
        nlinarith [hp.2, h1mp, show (0 : ℝ) < 1 / (k + 1) by positivity]
      have h1 : (k / 2) * (1 - p) ^ 2 < k / (2 * (k + 1) ^ 2) := by
        refine (mul_lt_mul_of_pos_left hsq (by positivity)).trans_eq ?_
        field_simp [show k + 1 ≠ 0 by linarith]
      have h2 : k / (2 * (k + 1) ^ 2) ≤ k / (4 * k + 2) := by
        rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith [sq_nonneg k]
      exact h1.trans_le h2
  refine ⟨?_, hval_opt, hlt⟩
  obtain ⟨p, hp, hgr⟩ := exists_isGreatest_ppFragilityAdjRev uniformUnitDist hk.le
  rw [ppMaxFragilityAdjRev_def, hgr.csSup_eq]
  rcases eq_or_ne p p_opt with rfl | hne
  · exact hval_opt
  · have hge := hgr.2 ⟨p_opt, hp_opt_mem, rfl⟩
    dsimp only at hge; linarith [hlt p hp hne]

/-- **Closed-form uniform RS-PP fragility**: for `τ ∈ (0, 1 / 4)`,
`rsPPOptimalFragility uniformUnitDist τ = 2 * τ / (1 - 4 * τ)`. -/
theorem rsPPOptimalFragility_uniformUnitDist {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) (1 / 4)) :
    rsPPOptimalFragility uniformUnitDist τ = 2 * τ / (1 - 4 * τ) := by
  have hPi : τ < maxPostedRevenue uniformUnitDist := by
    rw [maxPostedRevenue_uniformUnitDist]; exact hτ.2
  have hleast := isLeast_rsPPOptimalFragility isUnitDist_uniformUnitDist hτ.1 hPi
  obtain ⟨hk_pos, _⟩ :=
    (exists_isRSPPFeasible_iff_le_ppMaxFragilityAdjRev isUnitDist_uniformUnitDist).mp hleast.1
  have heq := ppMaxFragilityAdjRev_rsPPOptimalFragility isUnitDist_uniformUnitDist hτ.1 hPi
  rw [(ppMaxFragilityAdjRev_uniformUnitDist hk_pos).1] at heq
  set k := rsPPOptimalFragility uniformUnitDist τ
  have h1 : k = τ * (4 * k + 2) := (div_eq_iff (by linarith)).mp heq
  rw [eq_div_iff (by linarith [hτ.2])]; linarith

/-- **Closed-form uniform RS-PP optimal pair `(p, k) = (2τ, 2τ / (1 - 4τ))`**. -/
theorem isRSPPFeasible_uniformUnitDist_opt {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) (1 / 4)) :
    IsRSPPFeasible uniformUnitDist τ (2 * τ) (2 * τ / (1 - 4 * τ)) ∧
      ∀ p, IsRSPPFeasible uniformUnitDist τ p (2 * τ / (1 - 4 * τ)) → p = 2 * τ := by
  set k := 2 * τ / (1 - 4 * τ)
  have hk : 0 < k := div_pos (by linarith [hτ.1]) (by linarith [hτ.2])
  have hk_def : k * (1 - 4 * τ) = 2 * τ := div_mul_cancel₀ (2 * τ) (by linarith [hτ.2])
  have hden : (2 * k + 1) * (1 - 4 * τ) = 1 := by linarith
  have hp_eq : k / (2 * k + 1) = 2 * τ := by
    rw [div_eq_iff (by linarith)]; nlinarith [hτ.2]
  have hk_val : k / (4 * k + 2) = τ := by
    rw [div_eq_iff (by linarith)]; nlinarith [hτ.2]
  obtain ⟨-, hopt, hlt⟩ := ppMaxFragilityAdjRev_uniformUnitDist hk
  rw [hp_eq, hk_val] at hopt hlt
  refine ⟨(isRSPPFeasible_iff_le_ppFragilityAdjRev isUnitDist_uniformUnitDist).mpr
    ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hk, hopt.ge⟩, fun p hfeas ↦ ?_⟩
  obtain ⟨hp_mem, -, hle⟩ :=
    (isRSPPFeasible_iff_le_ppFragilityAdjRev isUnitDist_uniformUnitDist).mp hfeas
  by_contra hne; exact (hlt p hp_mem hne).not_ge hle

/-- **Infeasibility at `τ = 1 / 4` under `uniformUnitDist`**. -/
theorem not_exists_isRSPPFeasible_uniformUnitDist_quarter :
    ¬ ∃ p k, IsRSPPFeasible uniformUnitDist (1 / 4) p k := by
  have h := not_exists_isRSPPFeasible_at_maxPostedRevenue isUnitDist_uniformUnitDist
    (by rw [maxPostedRevenue_uniformUnitDist]; norm_num)
  rwa [maxPostedRevenue_uniformUnitDist] at h

/-- **Non-concavity of `p ↦ ppFragilityAdjRev uniformUnitDist p 1` on `[0, 1]`**. -/
theorem not_concaveOn_ppFragilityAdjRev_uniformUnitDist :
    ¬ ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun p ↦ ppFragilityAdjRev uniformUnitDist p 1) := by
  intro hconc
  have h6 : ppFragilityAdjRev uniformUnitDist (3 / 5) 1 = 2 / 25 := by
    rw [ppFragilityAdjRev_uniformUnitDist (by norm_num) zero_lt_one]; norm_num
  have h10 : ppFragilityAdjRev uniformUnitDist 1 1 = 0 := by
    rw [ppFragilityAdjRev_uniformUnitDist (by norm_num) zero_lt_one]; norm_num
  have h8 : ppFragilityAdjRev uniformUnitDist (4 / 5) 1 = 1 / 50 := by
    rw [ppFragilityAdjRev_uniformUnitDist (by norm_num) zero_lt_one]; norm_num
  have hineq := hconc.2 (show (3 / 5 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hineq
  rw [show (1 / 2 : ℝ) * (3 / 5) + (1 / 2) * 1 = 4 / 5 by norm_num, h6, h10, h8] at hineq
  norm_num at hineq

end Papers.arxiv_2605_17741
