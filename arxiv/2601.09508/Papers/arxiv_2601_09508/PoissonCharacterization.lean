module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Peyen, "Oracle-free Boltzmann Sampling
   for Powersets", arXiv:2601.09508 (v3), https://arxiv.org/abs/2601.09508. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09508.OccupancyMeasures
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Poisson Characterization from Uncorrelated Occupancy Indicators (Proposition 5, Part 2)

This module formalizes Section 3 Proposition 5, part 2 (, item 2) of
Jean C. Peyen, *Oracle-free Boltzmann Sampling for Powersets* (`arXiv:2601.09508v3`):
if the truncated occupancy indicators `occupancyInd M X ℓ` are pairwise uncorrelated
(`cov[ν'_ℓ, ν'_{ℓ'}] = 0` for all `ℓ ≠ ℓ'`) and the box frequencies `f` take infinitely many
nonzero values (so `f ℓ` accumulates at `0`), then the random ball count `M` necessarily follows
a Poisson distribution `poissonMeasure lam`.

## Main declarations

* `Papers.arxiv_2601_09508.eq_poissonMeasure_of_pgf_double_eq_sq`,
  `Papers.arxiv_2601_09508.hasLaw_poisson_of_pgf_double_eq_sq`,
  `Papers.arxiv_2601_09508.eq_poissonMeasure_of_analyticAt_one_of_pgf_double_eq_sq`,
  `Papers.arxiv_2601_09508.accPt_zero_range_iff_infinite_range_diff_zero`,
  `Papers.arxiv_2601_09508.infinite_support_iff_infinite_range_diff_zero`,
  `Papers.arxiv_2601_09508.IsOccupancyModel.exists_hasLaw_poisson_of_covariance_eq_zero`,
  `Papers.arxiv_2601_09508.IsOccupancyModel.exists_hasLaw_poisson_of_accPt`,
  `Papers.arxiv_2601_09508.IsOccupancyModel.exists_hasLaw_poisson_of_infinite_support`,
  `Papers.arxiv_2601_09508.eq_poissonMeasure_of_covariance_occupancyInd_occupancyModelMeasure`:
  functional-equation characterization of Poisson generating functions, equivalence of zero
  accumulation and infinite support for summable frequency families, and the converse Poisson
  characterization from pairwise uncorrelated occupancy indicators (Proposition 5, part 2).

## Source correspondence

* Section 3, Proposition 5, part 2 (, item 2, `main.tex`, lines 125,
  140–186) ↔ `eq_poissonMeasure_of_pgf_double_eq_sq`, `hasLaw_poisson_of_pgf_double_eq_sq`,
  `accPt_zero_range_iff_infinite_range_diff_zero`,
  `infinite_support_iff_infinite_range_diff_zero`,
  `IsOccupancyModel.exists_hasLaw_poisson_of_covariance_eq_zero`,
  `IsOccupancyModel.exists_hasLaw_poisson_of_accPt`,
  `IsOccupancyModel.exists_hasLaw_poisson_of_infinite_support`,
  `eq_poissonMeasure_of_covariance_occupancyInd_occupancyModelMeasure`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2601_09508

/-! ### Section 3, Proposition 5, Part 2: Poisson characterization -/

section PoissonCharacterization

private lemma pgf_continuousOn_Icc (μ : Measure ℕ) [IsFiniteMeasure μ] :
    ContinuousOn (TauCeti.Probability.pgf id μ) (Set.Icc (-1 : ℝ) 1) := by
  have hsum_one : Summable (fun n : ℕ ↦ μ.real {n}) := by
    simpa using (TauCeti.Probability.hasSum_pgf μ (t := 1) (by norm_num)).summable
  have hcont : ContinuousOn (fun t : ℝ ↦ ∑' n : ℕ, μ.real {n} * t ^ n) (Set.Icc (-1 : ℝ) 1) := by
    refine continuousOn_tsum (fun n ↦ by fun_prop) hsum_one fun n t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg, abs_pow]
    calc
      μ.real {n} * |t| ^ n ≤ μ.real {n} * 1 := by
        gcongr
        exact pow_le_one₀ (abs_nonneg t) (abs_le.mpr ht)
      _ = μ.real {n} := mul_one _
  refine hcont.congr fun t ht ↦ ?_
  exact TauCeti.Probability.pgf_eq_tsum μ (abs_le.mpr ht)

private lemma pgf_pos_of_Ioc (μ : Measure ℕ) [IsProbabilityMeasure μ] {x : ℝ}
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    0 < TauCeti.Probability.pgf id μ x := by
  have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  rw [TauCeti.Probability.pgf_eq_tsum μ hx_abs]
  have hsum_x : Summable (fun n : ℕ ↦ μ.real {n} * x ^ n) :=
    (TauCeti.Probability.hasSum_pgf μ hx_abs).summable
  have hsum_one : HasSum (fun n : ℕ ↦ μ.real {n}) 1 := by
    simpa [TauCeti.Probability.pgf_one, probReal_univ] using
      TauCeti.Probability.hasSum_pgf μ (t := 1) (by norm_num)
  have hne : ∃ n : ℕ, μ.real {n} ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : (fun n : ℕ ↦ μ.real {n}) = 0 := funext hall
    rw [hzero] at hsum_one
    exact zero_ne_one (hasSum_zero.unique hsum_one)
  rcases hne with ⟨n, hn⟩
  have hpos_n : 0 < μ.real {n} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
  have hterm_pos : 0 < μ.real {n} * x ^ n := mul_pos hpos_n (pow_pos hx.1 n)
  exact lt_of_lt_of_le hterm_pos
    (hsum_x.le_tsum n fun m _ ↦ mul_nonneg measureReal_nonneg (pow_nonneg hx.1.le m))

private lemma pgf_le_one_of_Icc (μ : Measure ℕ) [IsProbabilityMeasure μ] {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.Probability.pgf id μ x ≤ 1 := by
  have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  rw [TauCeti.Probability.pgf_eq_tsum μ hx_abs]
  have hsum_x : Summable (fun n : ℕ ↦ μ.real {n} * x ^ n) :=
    (TauCeti.Probability.hasSum_pgf μ hx_abs).summable
  have hsum_one : HasSum (fun n : ℕ ↦ μ.real {n}) 1 := by
    simpa [TauCeti.Probability.pgf_one, probReal_univ] using
      TauCeti.Probability.hasSum_pgf μ (t := 1) (by norm_num)
  rw [← hsum_one.tsum_eq]
  refine hsum_x.tsum_le_tsum (fun n ↦ ?_) hsum_one.summable
  calc
    μ.real {n} * x ^ n ≤ μ.real {n} * 1 := by
      gcongr
      exact pow_le_one₀ hx.1 hx.2
    _ = μ.real {n} := mul_one _

private lemma pgf_derivWithin_Iic_one_nonneg (μ : Measure ℕ) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : HasDerivWithinAt (TauCeti.Probability.pgf id μ) r (Set.Iic 1) 1) :
    0 ≤ r := by
  have hr_io : HasDerivWithinAt (TauCeti.Probability.pgf id μ) r (Set.Iio 1) 1 :=
    hr.mono Set.Iio_subset_Iic_self
  have hslope : Tendsto (slope (TauCeti.Probability.pgf id μ) 1) (𝓝[<] (1 : ℝ)) (𝓝 r) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hr_io).mono_left
      (nhdsWithin_mono 1 fun x (hx : x < 1) ↦ ⟨hx, hx.ne⟩)
  have hnonneg : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 ≤ slope (TauCeti.Probability.pgf id μ) 1 x := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with x hx
    rw [slope_def_field, TauCeti.Probability.pgf_one, probReal_univ]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr (pgf_le_one_of_Icc μ ⟨hx.1.le, hx.2.le⟩))
      (sub_nonpos.mpr hx.2.le)
  exact ge_of_tendsto hslope hnonneg

private lemma pgf_eq_poisson_of_Ioo_agree (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a < b) (ha : -1 ≤ a) (hb : b ≤ 1) (lam : ℝ≥0)
    (hagree : ∀ x ∈ Set.Ioo a b,
      TauCeti.Probability.pgf id μ x = Real.exp ((lam : ℝ) * (x - 1))) :
    μ = poissonMeasure lam := by
  have hmid_mem : (a + b) / 2 ∈ Set.Ioo (-1 : ℝ) 1 := by
    constructor <;> linarith
  have hev : TauCeti.Probability.pgf id μ =ᶠ[𝓝 ((a + b) / 2)]
      TauCeti.Probability.pgf id (poissonMeasure lam) := by
    have hIoo_nhds : Set.Ioo a b ∈ 𝓝 ((a + b) / 2) :=
      IsOpen.mem_nhds isOpen_Ioo ⟨by linarith, by linarith⟩
    filter_upwards [hIoo_nhds] with x hx
    rw [hagree x hx, TauCeti.Probability.pgf_poissonMeasure]
  have hEqOn : Set.EqOn (TauCeti.Probability.pgf id μ)
      (TauCeti.Probability.pgf id (poissonMeasure lam)) (Set.Ioo (-1 : ℝ) 1) :=
    (TauCeti.Probability.analyticOnNhd_pgf μ).eqOn_of_preconnected_of_eventuallyEq
      (TauCeti.Probability.analyticOnNhd_pgf (poissonMeasure lam))
      isPreconnected_Ioo hmid_mem hev
  exact TauCeti.Probability.measure_eq_of_pgf_eqOn hEqOn

/-- **Functional-equation characterization of Poisson laws**: if a probability measure `μ` on `ℕ`
has probability-generating function `G(t)` satisfying `G(1 - 2t) = G(1 - t)^2` for `t > 0`
sufficiently small and has left derivative `r` at `1`, then `μ = poissonMeasure r.toNNReal`. -/
theorem eq_poissonMeasure_of_pgf_double_eq_sq (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : HasDerivWithinAt (TauCeti.Probability.pgf id μ) r (Set.Iic 1) 1)
    (hfun : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      TauCeti.Probability.pgf id μ (1 - 2 * t) =
        TauCeti.Probability.pgf id μ (1 - t) ^ 2) :
    μ = poissonMeasure r.toNNReal := by
  have hr_nonneg : 0 ≤ r := pgf_derivWithin_Iic_one_nonneg μ hr
  rw [eventually_nhdsWithin_iff] at hfun
  rcases Metric.mem_nhds_iff.mp hfun with ⟨δ₀, hδ₀_pos, hδ₀⟩
  let δ : ℝ := min δ₀ (1 / 2 : ℝ)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by norm_num)
  have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
  have hdouble : ∀ t ∈ Set.Ioo (0 : ℝ) δ,
      TauCeti.Probability.pgf id μ (1 - 2 * t) =
        TauCeti.Probability.pgf id μ (1 - t) ^ 2 := by
    intro t ht
    refine hδ₀ (Metric.mem_ball.mpr ?_) ht.1
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact lt_of_lt_of_le ht.2 (min_le_left _ _)
  have hpow : ∀ (t : ℝ), t ∈ Set.Ioo (0 : ℝ) δ → ∀ k : ℕ,
      TauCeti.Probability.pgf id μ (1 - t) =
        (TauCeti.Probability.pgf id μ (1 - t / 2 ^ k)) ^ (2 ^ k) := by
    intro t ht k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_pos : (0 : ℝ) < 2 ^ k := by positivity
      have hhalf_mem : t / 2 ^ (k + 1) ∈ Set.Ioo (0 : ℝ) δ := by
        refine ⟨div_pos ht.1 (by positivity), ?_⟩
        calc
          t / 2 ^ (k + 1) ≤ t :=
            div_le_self ht.1.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
          _ < δ := ht.2
      have hd := hdouble (t / 2 ^ (k + 1)) hhalf_mem
      have h2eq : 2 * (t / 2 ^ (k + 1)) = t / 2 ^ k := by
        rw [pow_succ']
        field_simp
      rw [h2eq] at hd
      rw [ih, hd, ← pow_mul, pow_succ']
      ring_nf
  have hlog_deriv : HasDerivWithinAt (fun u : ℝ ↦ Real.log (TauCeti.Probability.pgf id μ (1 - u)))
      (-r) (Set.Ici 0) 0 := by
    have hsub : HasDerivWithinAt (fun u : ℝ ↦ 1 - u) (-1) (Set.Ici (0 : ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_sub 1 |>.hasDerivWithinAt
    have hmaps : Set.MapsTo (fun u : ℝ ↦ 1 - u) (Set.Ici (0 : ℝ)) (Set.Iic (1 : ℝ)) := by
      intro u hu
      exact sub_le_self 1 hu
    have hr' : HasDerivWithinAt (TauCeti.Probability.pgf id μ) r (Set.Iic 1) (1 - 0) := by
      simpa only [sub_zero] using hr
    have hcomp1 : HasDerivWithinAt (fun u : ℝ ↦ TauCeti.Probability.pgf id μ (1 - u))
        (r * (-1)) (Set.Ici (0 : ℝ)) 0 :=
      hr'.comp 0 hsub hmaps
    have hpgf1 : TauCeti.Probability.pgf id μ (1 - (0 : ℝ)) = 1 := by
      simp [TauCeti.Probability.pgf_one, probReal_univ]
    have hlog : HasDerivAt Real.log (1 : ℝ)⁻¹ (TauCeti.Probability.pgf id μ (1 - (0 : ℝ))) := by
      rw [hpgf1]
      exact Real.hasDerivAt_log one_ne_zero
    have hcomp2 : HasDerivWithinAt (Real.log ∘ fun u : ℝ ↦ TauCeti.Probability.pgf id μ (1 - u))
        ((1 : ℝ)⁻¹ * (r * (-1))) (Set.Ici (0 : ℝ)) 0 :=
      hlog.comp_hasDerivWithinAt 0 hcomp1
    simpa [Function.comp_def, mul_neg, mul_one, inv_one] using hcomp2
  have hlog_slope :
      Tendsto (slope (fun u : ℝ ↦ Real.log (TauCeti.Probability.pgf id μ (1 - u))) 0)
        (𝓝[>] (0 : ℝ)) (𝓝 (-r)) := by
    have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hlog_deriv
    refine h1.mono_left (nhdsWithin_mono 0 fun x (hx : 0 < x) ↦ ⟨hx.le, hx.ne'⟩)
  have hmain : ∀ t ∈ Set.Ioo (0 : ℝ) δ,
      TauCeti.Probability.pgf id μ (1 - t) = Real.exp (-r * t) := by
    intro t ht
    have ht_Ioc : 1 - t ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [ht.2, hδ_le], by linarith [ht.1]⟩
    have hGt_pos : 0 < TauCeti.Probability.pgf id μ (1 - t) := pgf_pos_of_Ioc μ ht_Ioc
    have hconst_log (k : ℕ) :
        Real.log (TauCeti.Probability.pgf id μ (1 - t)) =
          t * slope (fun u : ℝ ↦ Real.log (TauCeti.Probability.pgf id μ (1 - u))) 0
            (t / 2 ^ k) := by
      have hk_pos : (0 : ℝ) < 2 ^ k := by positivity
      have hsub_Ioc : 1 - t / 2 ^ k ∈ Set.Ioc (0 : ℝ) 1 := by
        have hle : t / 2 ^ k ≤ t :=
          div_le_self ht.1.le (one_le_pow₀ (by norm_num))
        exact ⟨by linarith [ht.2, hδ_le], by linarith [div_pos ht.1 hk_pos]⟩
      have hGsub_pos : 0 < TauCeti.Probability.pgf id μ (1 - t / 2 ^ k) :=
        pgf_pos_of_Ioc μ hsub_Ioc
      have hpow_k := congrArg Real.log (hpow t ht k)
      rw [Real.log_pow] at hpow_k
      have hslope_eq :
          slope (fun u : ℝ ↦ Real.log (TauCeti.Probability.pgf id μ (1 - u))) 0 (t / 2 ^ k) =
            Real.log (TauCeti.Probability.pgf id μ (1 - t / 2 ^ k)) / (t / 2 ^ k) := by
        rw [slope_def_field, sub_zero, sub_zero, TauCeti.Probability.pgf_one,
          probReal_univ, Real.log_one, sub_zero]
      rw [hslope_eq, hpow_k]
      have ht_ne : t ≠ 0 := ht.1.ne'
      push_cast
      field_simp
    have htend_seq : Tendsto (fun k : ℕ ↦ t / 2 ^ k) atTop (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun k ↦ div_pos ht.1 (by positivity)⟩
      simpa using
        (tendsto_const_nhds (x := t)).div_atTop
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    have hlim :
        Tendsto (fun k : ℕ ↦
          t * slope (fun u : ℝ ↦ Real.log (TauCeti.Probability.pgf id μ (1 - u))) 0
            (t / 2 ^ k))
          atTop (𝓝 (t * (-r))) :=
      (hlog_slope.comp htend_seq).const_mul t
    have hlog_eq : Real.log (TauCeti.Probability.pgf id μ (1 - t)) = -r * t := by
      have hconst_eq : (fun k : ℕ ↦
          t * slope (fun u : ℝ ↦ Real.log (TauCeti.Probability.pgf id μ (1 - u))) 0
            (t / 2 ^ k)) =
          fun _ ↦ Real.log (TauCeti.Probability.pgf id μ (1 - t)) :=
        funext fun k ↦ (hconst_log k).symm
      rw [hconst_eq] at hlim
      have huniq := tendsto_nhds_unique tendsto_const_nhds hlim
      linarith
    calc
      TauCeti.Probability.pgf id μ (1 - t) =
          Real.exp (Real.log (TauCeti.Probability.pgf id μ (1 - t))) := (Real.exp_log hGt_pos).symm
      _ = Real.exp (-r * t) := by rw [hlog_eq]
  refine pgf_eq_poisson_of_Ioo_agree μ (a := 1 - δ) (b := 1) (by linarith) (by linarith) le_rfl
    r.toNNReal fun x hx ↦ ?_
  have hx_mem : 1 - x ∈ Set.Ioo (0 : ℝ) δ := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hval := hmain (1 - x) hx_mem
  rw [sub_sub_cancel] at hval
  rw [hval, Real.coe_toNNReal r hr_nonneg]
  congr 1
  ring

/-- Functional-equation characterization for a random variable `M : Ω → ℕ`. -/
theorem hasLaw_poisson_of_pgf_double_eq_sq {Ω : Type*} [MeasurableSpace Ω]
    {M : Ω → ℕ} {P : Measure Ω} [IsProbabilityMeasure P] (hM : Measurable M)
    {r : ℝ} (hr : HasDerivWithinAt (TauCeti.Probability.pgf M P) r (Set.Iic 1) 1)
    (hfun : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      TauCeti.Probability.pgf M P (1 - 2 * t) =
        TauCeti.Probability.pgf M P (1 - t) ^ 2) :
    HasLaw M (poissonMeasure r.toNNReal) P := by
  have hmap : IsProbabilityMeasure (P.map M) := inferInstance
  have hr_map : HasDerivWithinAt (TauCeti.Probability.pgf id (P.map M)) r (Set.Iic 1) 1 := by
    have hfun_eq : TauCeti.Probability.pgf id (P.map M) = TauCeti.Probability.pgf M P :=
      funext (TauCeti.Probability.pgf_map hM.aemeasurable)
    rwa [hfun_eq]
  have hfun_map : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      TauCeti.Probability.pgf id (P.map M) (1 - 2 * t) =
        TauCeti.Probability.pgf id (P.map M) (1 - t) ^ 2 := by
    filter_upwards [hfun] with t ht
    simpa only [TauCeti.Probability.pgf_map hM.aemeasurable] using ht
  exact ⟨hM.aemeasurable, eq_poissonMeasure_of_pgf_double_eq_sq (P.map M) hr_map hfun_map⟩

/-- If `pgf id μ` is analytic at `1` and satisfies `G(1 - 2t) = G(1 - t)^2` at points
accumulating at `0` from the right, then `μ` is a Poisson distribution. -/
theorem eq_poissonMeasure_of_analyticAt_one_of_pgf_double_eq_sq (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (han : AnalyticAt ℝ (TauCeti.Probability.pgf id μ) 1)
    (hfreq : ∃ᶠ t in 𝓝[>] (0 : ℝ),
      TauCeti.Probability.pgf id μ (1 - 2 * t) =
        TauCeti.Probability.pgf id μ (1 - t) ^ 2) :
    ∃ lam : ℝ≥0, μ = poissonMeasure lam := by
  have han₁ : AnalyticAt ℝ (fun t : ℝ ↦ TauCeti.Probability.pgf id μ (1 - 2 * t)) 0 := by
    have haff : AnalyticAt ℝ (fun t : ℝ ↦ (1 : ℝ) - 2 * t) 0 :=
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    exact han.comp_of_eq haff (by norm_num)
  have han₂ : AnalyticAt ℝ (fun t : ℝ ↦ TauCeti.Probability.pgf id μ (1 - t) ^ 2) 0 := by
    have haff : AnalyticAt ℝ (fun t : ℝ ↦ (1 : ℝ) - t) 0 :=
      analyticAt_const.sub analyticAt_id
    exact (han.comp_of_eq haff (by norm_num)).pow 2
  have hfreq_ne : ∃ᶠ t in 𝓝[≠] (0 : ℝ),
      TauCeti.Probability.pgf id μ (1 - 2 * t) =
        TauCeti.Probability.pgf id μ (1 - t) ^ 2 :=
    hfreq.filter_mono (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx)
  have hev_nhds : (fun t : ℝ ↦ TauCeti.Probability.pgf id μ (1 - 2 * t)) =ᶠ[𝓝 0]
      (fun t : ℝ ↦ TauCeti.Probability.pgf id μ (1 - t) ^ 2) :=
    (han₁.frequently_eq_iff_eventually_eq han₂).mp hfreq_ne
  have hev_gt : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      TauCeti.Probability.pgf id μ (1 - 2 * t) =
        TauCeti.Probability.pgf id μ (1 - t) ^ 2 :=
    hev_nhds.filter_mono nhdsWithin_le_nhds
  have hderiv : HasDerivWithinAt (TauCeti.Probability.pgf id μ)
      (deriv (TauCeti.Probability.pgf id μ) 1) (Set.Iic 1) 1 :=
    han.differentiableAt.hasDerivAt.hasDerivWithinAt
  exact ⟨(deriv (TauCeti.Probability.pgf id μ) 1).toNNReal,
    eq_poissonMeasure_of_pgf_double_eq_sq μ hderiv hev_gt⟩

private lemma exists_seq_freq_pos_tendsto_zero {A : Type*} {f : A → ℝ}
    (hf_nonneg : ∀ ℓ : A, 0 ≤ f ℓ) (hf_sum : HasSum f 1)
    (hinf : Set.Infinite (Set.range f \ {0})) :
    ∃ seq : ℕ → A, Function.Injective seq ∧
      (∀ k : ℕ, 0 < f (seq k) ∧ f (seq k) < 1 / 2) ∧
      Tendsto (fun k : ℕ ↦ f (seq k)) atTop (𝓝 0) := by
  let S : Set ℝ := Set.range f \ {0}
  have _ : Infinite {y : ℝ // y ∈ S} := hinf.to_subtype
  let e : ℕ ↪ {y : ℝ // y ∈ S} := Infinite.natEmbedding {y : ℝ // y ∈ S}
  let g : {y : ℝ // y ∈ S} → A := fun y ↦ y.2.1.choose
  have hg_spec (y : {y : ℝ // y ∈ S}) : f (g y) = y.1 := y.2.1.choose_spec
  let seq₀ : ℕ → A := fun k ↦ g (e k)
  have hseq₀_val (k : ℕ) : f (seq₀ k) = (e k).1 := hg_spec (e k)
  have hseq₀_inj : Function.Injective seq₀ := by
    intro k₁ k₂ hEq
    have hval : (e k₁).1 = (e k₂).1 := by
      rw [← hseq₀_val k₁, ← hseq₀_val k₂, hEq]
    exact e.injective (Subtype.ext hval)
  have hsum_seq₀ : Summable (fun k : ℕ ↦ f (seq₀ k)) :=
    hf_sum.summable.comp_injective hseq₀_inj
  have htend₀ : Tendsto (fun k : ℕ ↦ f (seq₀ k)) atTop (𝓝 0) :=
    hsum_seq₀.tendsto_atTop_zero
  rcases Metric.tendsto_atTop.mp htend₀ (1 / 2) (by norm_num) with ⟨N, hN⟩
  refine ⟨fun k ↦ seq₀ (k + N), ?_, ?_, ?_⟩
  · intro k₁ k₂ hEq
    exact Nat.add_right_cancel (hseq₀_inj hEq)
  · intro k
    have hmem : (e (k + N)).1 ∈ S := (e (k + N)).2
    have hne0 : f (seq₀ (k + N)) ≠ 0 := by
      rw [hseq₀_val]
      exact hmem.2
    have hpos : 0 < f (seq₀ (k + N)) :=
      lt_of_le_of_ne (hf_nonneg _) (Ne.symm hne0)
    have hdist := hN (k + N) (Nat.le_add_left N k)
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hdist
    exact ⟨hpos, hdist⟩
  · exact htend₀.comp (tendsto_add_atTop_nat N)

private lemma poissonMeasure_of_analytic_shift_add (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {a0 : ℝ} (ha0_pos : 0 < a0) (ha0_lt : a0 < 1 / 2)
    {seq : ℕ → ℝ} (hseq_pos : ∀ m : ℕ, 0 < seq m) (hseq_lt : ∀ m : ℕ, seq m < 1 / 2)
    (hseq_tend : Tendsto seq atTop (𝓝 0))
    {H : ℝ → ℝ} (hH_analytic : AnalyticOnNhd ℝ H (Set.Ioo (-a0) (2 - a0)))
    (hG_eq_H : ∀ t ∈ Set.Icc (0 : ℝ) 1, TauCeti.Probability.pgf id μ (1 - t) = H t)
    (hG_shift_seq : ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      TauCeti.Probability.pgf id μ (1 - seq m - t) =
        TauCeti.Probability.pgf id μ (1 - seq m) * H t) :
    ∃ lam : ℝ≥0, μ = poissonMeasure lam := by
  let G : ℝ → ℝ := TauCeti.Probability.pgf id μ
  have hG_one : G 1 = 1 := by simp [G, TauCeti.Probability.pgf_one, probReal_univ]
  have hH_zero : H 0 = 1 := by
    rw [← hG_eq_H 0 ⟨le_rfl, zero_le_one⟩, sub_zero]
    exact hG_one
  have hH_add : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ s ∈ Set.Ioo (-a0) (1 / 2),
      H (s + t) = H s * H t := by
    intro t ht
    have hLHS_an : AnalyticOnNhd ℝ (fun s : ℝ ↦ H (s + t)) (Set.Ioo (-a0) (1 / 2)) := by
      intro s hs
      have hadd : AnalyticAt ℝ (fun u : ℝ ↦ u + t) s := analyticAt_id.add analyticAt_const
      have hmem : s + t ∈ Set.Ioo (-a0) (2 - a0) :=
        ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2, ha0_lt]⟩
      exact (hH_analytic (s + t) hmem).fun_comp (f := fun u : ℝ ↦ u + t) hadd
    have hRHS_an : AnalyticOnNhd ℝ (fun s : ℝ ↦ H s * H t) (Set.Ioo (-a0) (1 / 2)) := by
      intro s hs
      have hmem : s ∈ Set.Ioo (-a0) (2 - a0) := ⟨hs.1, by linarith [hs.2, ha0_lt]⟩
      exact (hH_analytic s hmem).mul analyticAt_const
    have hfreq_zero : ∃ᶠ s in 𝓝[≠] (0 : ℝ), H (s + t) = H s * H t := by
      have htend_ne : Tendsto seq atTop (𝓝[≠] (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
          (Filter.Eventually.of_forall fun m ↦ (hseq_pos m).ne')
      refine htend_ne.frequently (Filter.Eventually.frequently
        (Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩))
      have hm_Icc : seq m ∈ Set.Icc (0 : ℝ) 1 := ⟨(hseq_pos m).le, by linarith [hseq_lt m]⟩
      have hst_Icc : seq m + t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by linarith [hseq_pos m, ht.1], by linarith [hseq_lt m, ht.2]⟩
      have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
      rw [← hG_eq_H (seq m + t) hst_Icc, ← hG_eq_H (seq m) hm_Icc,
        show 1 - (seq m + t) = 1 - seq m - t by ring]
      exact hG_shift_seq m hm t ht_Icc
    have hEqOn := hLHS_an.eqOn_of_preconnected_of_frequently_eq hRHS_an
      isPreconnected_Ioo ⟨neg_lt_zero.mpr ha0_pos, by norm_num⟩ hfreq_zero
    intro s hs
    exact hEqOn hs
  have h0_I₀ : (0 : ℝ) ∈ Set.Ioo (-a0) (2 - a0) :=
    ⟨neg_lt_zero.mpr ha0_pos, by linarith [ha0_lt]⟩
  have hH_deriv_eq : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), deriv H t = deriv H 0 * H t := by
    intro t ht
    have ht_I₀ : t ∈ Set.Ioo (-a0) (2 - a0) :=
      ⟨by linarith [ht.1, ha0_pos], by linarith [ht.2, ha0_lt]⟩
    have hHt_diff : HasDerivAt H (deriv H t) t :=
      (hH_analytic t ht_I₀).differentiableAt.hasDerivAt
    have hH0_diff : HasDerivAt H (deriv H 0) 0 :=
      (hH_analytic 0 h0_I₀).differentiableAt.hasDerivAt
    have hLHS_deriv : HasDerivAt (fun s : ℝ ↦ H (s + t)) (deriv H t) 0 := by
      have hadd : HasDerivAt (fun s : ℝ ↦ s + t) 1 0 := (hasDerivAt_id (0 : ℝ)).add_const t
      have hHt_diff' : HasDerivAt H (deriv H t) ((fun s : ℝ ↦ s + t) 0) := by
        simpa only [zero_add] using hHt_diff
      simpa only [Function.comp_def, mul_one] using hHt_diff'.comp 0 hadd
    have hev_nhds : (fun s : ℝ ↦ H (s + t)) =ᶠ[𝓝 0] (fun s : ℝ ↦ H s * H t) := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo
        ⟨neg_lt_zero.mpr ha0_pos, (by norm_num : (0 : ℝ) < 1 / 2)⟩] with s hs
      exact hH_add t ⟨ht.1.le, ht.2.le⟩ s hs
    exact (hLHS_deriv.congr_of_eventuallyEq hev_nhds.symm).unique (hH0_diff.mul_const (H t))
  let lam : ℝ := -deriv H 0
  have hlam_nonneg : 0 ≤ lam := by
    have hH0_diff : HasDerivAt H (deriv H 0) 0 :=
      (hH_analytic 0 h0_I₀).differentiableAt.hasDerivAt
    have hslope : Tendsto (slope H 0) (𝓝[>] (0 : ℝ)) (𝓝 (deriv H 0)) :=
      (hasDerivAt_iff_tendsto_slope.mp hH0_diff).mono_left
        (nhdsWithin_mono 0 fun x (hx : 0 < x) ↦ hx.ne')
    have hnonpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope H 0 t ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
      rw [slope_def_field, sub_zero, hH_zero, ← hG_eq_H t ⟨ht.1.le, ht.2.le⟩]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (pgf_le_one_of_Icc μ ⟨by linarith [ht.2], by linarith [ht.1]⟩)) ht.1.le
    have hderiv_le : deriv H 0 ≤ 0 := le_of_tendsto hslope hnonpos
    dsimp [lam]; linarith
  let φ : ℝ → ℝ := fun t ↦ Real.exp (lam * t) * H t
  have hφ_diff : DifferentiableOn ℝ φ (Set.Ioo (0 : ℝ) (1 / 2)) := by
    intro t ht
    have ht_I₀ : t ∈ Set.Ioo (-a0) (2 - a0) :=
      ⟨by linarith [ht.1, ha0_pos], by linarith [ht.2, ha0_lt]⟩
    exact (((differentiableAt_id.const_mul lam).exp).mul
      (hH_analytic t ht_I₀).differentiableAt).differentiableWithinAt
  have hφ_deriv_zero : Set.EqOn (deriv φ) 0 (Set.Ioo (0 : ℝ) (1 / 2)) := by
    intro t ht
    have ht_I₀ : t ∈ Set.Ioo (-a0) (2 - a0) :=
      ⟨by linarith [ht.1, ha0_pos], by linarith [ht.2, ha0_lt]⟩
    have hlin : HasDerivAt (fun u : ℝ ↦ lam * u) lam t := by
      simpa using (hasDerivAt_id t).const_mul lam
    have hmul : HasDerivAt φ (Real.exp (lam * t) * lam * H t + Real.exp (lam * t) * deriv H t) t :=
      hlin.exp.mul (hH_analytic t ht_I₀).differentiableAt.hasDerivAt
    change deriv φ t = 0
    rw [hmul.deriv, hH_deriv_eq t ht]; dsimp [lam]; ring
  have hφ_const : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), φ t = 1 := by
    intro t ht
    have hcont0 : ContinuousWithinAt φ (Set.Ioi 0) 0 := by
      have hexp0 : ContinuousAt (fun u : ℝ ↦ Real.exp (lam * u)) 0 := by fun_prop
      exact (hexp0.mul (hH_analytic 0 h0_I₀).continuousAt).continuousWithinAt
    have hconst_ev : φ =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ φ t := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
      exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hφ_diff hφ_deriv_zero hs ht
    exact (tendsto_nhds_unique (tendsto_const_nhds.congr' hconst_ev.symm) hcont0).trans
      (by simp [φ, hH_zero])
  refine ⟨lam.toNNReal, pgf_eq_poisson_of_Ioo_agree μ (a := 1 / 2) (b := 1) (by norm_num)
    (by norm_num) le_rfl lam.toNNReal fun x hx ↦ ?_⟩
  have ht_mem : 1 - x ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hφ_eq := hφ_const (1 - x) ht_mem
  have hH_eq : H (1 - x) = Real.exp (-lam * (1 - x)) := by
    dsimp [φ] at hφ_eq
    calc
      H (1 - x) = Real.exp (-(lam * (1 - x))) * (Real.exp (lam * (1 - x)) * H (1 - x)) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
      _ = Real.exp (-lam * (1 - x)) := by rw [hφ_eq, mul_one]; ring_nf
  have hG_eq_x : G x = H (1 - x) := by
    simpa using hG_eq_H (1 - x) ⟨ht_mem.1.le, by linarith [ht_mem.2]⟩
  change G x = Real.exp ((lam.toNNReal : ℝ) * (x - 1))
  rw [hG_eq_x, hH_eq, Real.coe_toNNReal lam hlam_nonneg]
  congr 1; ring

/-- If the truncated occupancy indicators `occupancyInd M X ℓ` in an occupancy model are pairwise
uncorrelated (`cov[ν'_ℓ, ν'_{ℓ'}] = 0` for all `ℓ ≠ ℓ'`) and the frequencies `f` take infinitely
many nonzero values, then `M` follows a Poisson distribution `poissonMeasure lam` for some
`lam : ℝ≥0`. -/
theorem IsOccupancyModel.exists_hasLaw_poisson_of_covariance_eq_zero
    {Ω A : Type*} [MeasurableSpace Ω] {M : Ω → ℕ} {X : ℕ → Ω → A} {f : A → ℝ} {P : Measure Ω}
    (h : IsOccupancyModel M X f P)
    (hcov : ∀ ℓ ℓ' : A, ℓ ≠ ℓ' → cov[occupancyInd M X ℓ, occupancyInd M X ℓ'; P] = 0)
    (hinf : Set.Infinite (Set.range f \ {0})) :
    ∃ lam : ℝ≥0, HasLaw M (poissonMeasure lam) P := by
  have hP := h.isProbabilityMeasure
  let μ : Measure ℕ := P.map M
  have hμ : IsProbabilityMeasure μ := inferInstance
  let G : ℝ → ℝ := TauCeti.Probability.pgf id μ
  have hG_eq (t : ℝ) : TauCeti.Probability.pgf M P t = G t :=
    (TauCeti.Probability.pgf_map h.measurable_M.aemeasurable t).symm
  have hG_one : G 1 = 1 := by
    simp [G, TauCeti.Probability.pgf_one, probReal_univ]
  have hG_analytic : AnalyticOnNhd ℝ G (Set.Ioo (-1 : ℝ) 1) :=
    TauCeti.Probability.analyticOnNhd_pgf μ
  have hG_cont : ContinuousOn G (Set.Icc (-1 : ℝ) 1) := pgf_continuousOn_Icc μ
  have hG_mul {a b : A} (hab : a ≠ b) :
      G (1 - f a - f b) = G (1 - f a) * G (1 - f b) := by
    have hc := hcov a b hab
    rw [h.covariance_occupancyInd_of_ne hab, hG_eq, hG_eq, hG_eq,
      show 1 - (f a + f b) = 1 - f a - f b by ring] at hc
    exact sub_eq_zero.mp hc
  rcases exists_seq_freq_pos_tendsto_zero h.freq_nonneg h.hasSum_freq hinf with
    ⟨seq, hseq_inj, hseq_bnd, hseq_tend⟩
  let ℓ₀ : A := seq 0
  have hf0_pos : 0 < f ℓ₀ := (hseq_bnd 0).1
  have hf0_lt : f ℓ₀ < 1 / 2 := (hseq_bnd 0).2
  let c : ℝ := 1 - f ℓ₀
  have hGc_pos : 0 < G c := pgf_pos_of_Ioc μ ⟨by linarith, by linarith⟩
  have hGc_ne : G c ≠ 0 := hGc_pos.ne'
  let H : ℝ → ℝ := fun t ↦ G (c - t) / G c
  have hH_analytic : AnalyticOnNhd ℝ H (Set.Ioo (-f ℓ₀) (2 - f ℓ₀)) := by
    intro t ht
    have hsub_an : AnalyticAt ℝ (fun u : ℝ ↦ c - u) t := analyticAt_const.sub analyticAt_id
    have hct_mem : c - t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ((hG_analytic (c - t) hct_mem).fun_comp hsub_an).mul analyticAt_const
  have hH_seq {k : ℕ} (hk : 1 ≤ k) : G (1 - f (seq k)) = H (f (seq k)) := by
    have hne : ℓ₀ ≠ seq k := fun hEq ↦ by
      have hk0 : 0 = k := hseq_inj hEq
      omega
    have hmul := hG_mul hne
    change G (c - f (seq k)) = G c * G (1 - f (seq k)) at hmul
    dsimp [H]
    rw [hmul, mul_div_cancel_left₀ _ hGc_ne]
  have hG_shift_seq : ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      G (1 - f (seq m) - t) = G (1 - f (seq m)) * H t := by
    intro m hm
    let a : ℝ := max (-f ℓ₀) (-f (seq m))
    let b : ℝ := min (2 - f ℓ₀) (2 - f (seq m))
    have ha_neg : a < 0 := max_lt (neg_lt_zero.mpr hf0_pos) (neg_lt_zero.mpr (hseq_bnd m).1)
    have hb_gt : 1 < b := lt_min (by linarith [hf0_lt]) (by linarith [(hseq_bnd m).2])
    have hsub_V : Set.Icc (0 : ℝ) 1 ⊆ Set.Ioo a b := fun t ht ↦
      ⟨lt_of_lt_of_le ha_neg ht.1, lt_of_le_of_lt ht.2 hb_gt⟩
    have hLHS_an : AnalyticOnNhd ℝ (fun t : ℝ ↦ G (1 - f (seq m) - t)) (Set.Ioo a b) := by
      intro t ht
      have hsub : AnalyticAt ℝ (fun u : ℝ ↦ 1 - f (seq m) - u) t :=
        analyticAt_const.sub analyticAt_id
      have hmem : 1 - f (seq m) - t ∈ Set.Ioo (-1 : ℝ) 1 := by
        have ht_a : -f (seq m) < t := lt_of_le_of_lt (le_max_right _ _) ht.1
        have ht_b : t < 2 - f (seq m) := lt_of_lt_of_le ht.2 (min_le_right _ _)
        exact ⟨by linarith, by linarith⟩
      exact (hG_analytic _ hmem).comp hsub
    have hRHS_an : AnalyticOnNhd ℝ (fun t : ℝ ↦ G (1 - f (seq m)) * H t) (Set.Ioo a b) := by
      intro t ht
      have ht_mem : t ∈ Set.Ioo (-f ℓ₀) (2 - f ℓ₀) :=
        ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
      exact analyticAt_const.mul (hH_analytic t ht_mem)
    have hfreq_zero : ∃ᶠ t in 𝓝[≠] (0 : ℝ),
        G (1 - f (seq m) - t) = G (1 - f (seq m)) * H t := by
      have htend_ne : Tendsto (fun k : ℕ ↦ f (seq k)) atTop (𝓝[≠] (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
          (Filter.Eventually.of_forall fun k ↦ (hseq_bnd k).1.ne')
      refine htend_ne.frequently (Filter.Eventually.frequently
        (Filter.eventually_atTop.mpr ⟨m + 1, fun k hk ↦ ?_⟩))
      have hkm : seq m ≠ seq k := fun hEq ↦ by
        have hmk : m = k := hseq_inj hEq
        omega
      have hk1 : 1 ≤ k := by omega
      rw [hG_mul hkm, hH_seq hk1]
    have hEqOn := hLHS_an.eqOn_of_preconnected_of_frequently_eq hRHS_an
      isPreconnected_Ioo ⟨ha_neg, by linarith⟩ hfreq_zero
    intro t ht
    exact hEqOn (hsub_V ht)
  have hG_eq_H : ∀ t ∈ Set.Icc (0 : ℝ) 1, G (1 - t) = H t := by
    intro t ht
    have hLHS_lim : Tendsto (fun m : ℕ ↦ G (1 - f (seq m) - t)) atTop (𝓝 (G (1 - t))) := by
      have htend_arg : Tendsto (fun m : ℕ ↦ 1 - f (seq m) - t) atTop (𝓝 (1 - 0 - t)) :=
        ((tendsto_const_nhds.sub hseq_tend).sub tendsto_const_nhds)
      rw [sub_zero] at htend_arg
      have harg_Icc : ∀ m : ℕ, 1 - f (seq m) - t ∈ Set.Icc (-1 : ℝ) 1 := fun m ↦
        ⟨by linarith [(hseq_bnd m).2, ht.2], by linarith [(hseq_bnd m).1, ht.1]⟩
      exact (hG_cont (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_arg
          (Filter.Eventually.of_forall harg_Icc))
    have hRHS_lim : Tendsto (fun m : ℕ ↦ G (1 - f (seq m)) * H t) atTop (𝓝 (H t)) := by
      have htend_arg : Tendsto (fun m : ℕ ↦ 1 - f (seq m)) atTop (𝓝 (1 - 0 : ℝ)) :=
        tendsto_const_nhds.sub hseq_tend
      rw [sub_zero] at htend_arg
      have harg_Icc : ∀ m : ℕ, 1 - f (seq m) ∈ Set.Icc (-1 : ℝ) 1 := fun m ↦
        ⟨by linarith [(hseq_bnd m).2], by linarith [(hseq_bnd m).1]⟩
      have hG_lim : Tendsto (fun m : ℕ ↦ G (1 - f (seq m))) atTop (𝓝 (G 1)) :=
        (hG_cont 1 ⟨by norm_num, le_rfl⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_arg
            (Filter.Eventually.of_forall harg_Icc))
      rw [hG_one] at hG_lim
      simpa only [one_mul] using hG_lim.mul_const (H t)
    have hev_eq : (fun m : ℕ ↦ G (1 - f (seq m) - t)) =ᶠ[atTop]
        fun m : ℕ ↦ G (1 - f (seq m)) * H t :=
      Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ hG_shift_seq m hm t ht⟩
    exact tendsto_nhds_unique hLHS_lim (hRHS_lim.congr' hev_eq.symm)
  obtain ⟨lam, hμ_eq⟩ := poissonMeasure_of_analytic_shift_add μ hf0_pos hf0_lt
    (fun m ↦ (hseq_bnd m).1) (fun m ↦ (hseq_bnd m).2) hseq_tend
    hH_analytic hG_eq_H hG_shift_seq
  exact ⟨lam, h.measurable_M.aemeasurable, hμ_eq⟩

/-- For any summable real-valued family `f : A → ℝ`, `0` is an accumulation point of `Set.range f`
if and only if `f` takes infinitely many distinct nonzero values
(`(Set.range f \ {0}).Infinite`). -/
theorem accPt_zero_range_iff_infinite_range_diff_zero {A : Type*} {f : A → ℝ} (hsum : Summable f) :
    AccPt (0 : ℝ) (𝓟 (Set.range f)) ↔ (Set.range f \ {0}).Infinite := by
  constructor
  · intro hacc hfin
    have hacc' : AccPt (0 : ℝ) (𝓟 (Set.range f \ {0})) := by
      rw [accPt_iff_frequently] at hacc ⊢
      exact hacc.mono fun y ⟨hne, hy⟩ ↦ ⟨hne, hy, hne⟩
    exact (isClosed_iff_accPt.mp hfin.isClosed 0 hacc').2 rfl
  · intro hinf
    let S : Set ℝ := Set.range f \ {0}
    have _ : Infinite {y : ℝ // y ∈ S} := hinf.to_subtype
    let e : ℕ ↪ {y : ℝ // y ∈ S} := Infinite.natEmbedding {y : ℝ // y ∈ S}
    let seq : ℕ → A := fun k ↦ (e k).2.1.choose
    have hseq_val (k : ℕ) : f (seq k) = (e k).1 := (e k).2.1.choose_spec
    have hseq_inj : Function.Injective seq := fun k₁ k₂ hEq ↦
      e.injective (Subtype.ext (by rw [← hseq_val k₁, ← hseq_val k₂, hEq]))
    have htend : Tendsto (fun k : ℕ ↦ f (seq k)) atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hsum.comp_injective hseq_inj).tendsto_atTop_zero
        (Filter.Eventually.of_forall fun k ↦ by rw [hseq_val]; exact (e k).2.2)
    rw [accPt_iff_frequently_nhdsNE]
    exact htend.frequently (Filter.Eventually.frequently
      (Filter.Eventually.of_forall fun k ↦ ⟨seq k, rfl⟩))

/-- For any summable real-valued family `f : A → ℝ`, the support `Function.support f` is infinite if
and only if `f` takes infinitely many distinct nonzero values (`(Set.range f \ {0}).Infinite`). -/
theorem infinite_support_iff_infinite_range_diff_zero {A : Type*} {f : A → ℝ} (hsum : Summable f) :
    (Function.support f).Infinite ↔ (Set.range f \ {0}).Infinite := by
  constructor
  · intro hinf hfin
    have hfib : ∀ y ∈ Set.range f \ {0}, (f ⁻¹' {y}).Finite := fun y hy ↦ by
      have hne : (0 : ℝ) ≠ y := Ne.symm hy.2
      have hopen : {z : ℝ | z ≠ y} ∈ 𝓝 (0 : ℝ) := isOpen_ne.mem_nhds hne
      have hcof : {a : A | f a ≠ y} ∈ cofinite := hsum.tendsto_cofinite_zero hopen
      rw [Filter.mem_cofinite] at hcof
      exact hcof.subset fun a (ha : f a = y) (hna : a ∈ {x : A | f x ≠ y}) ↦ hna ha
    have hsub : Function.support f ⊆ ⋃ y ∈ Set.range f \ {0}, f ⁻¹' {y} := fun a ha ↦
      Set.mem_biUnion ⟨⟨a, rfl⟩, ha⟩ rfl
    exact hinf ((hfin.biUnion hfib).subset hsub)
  · intro hinf hfin
    refine hinf ((hfin.image f).subset fun y hy ↦ ?_)
    rcases hy.1 with ⟨a, rfl⟩
    exact ⟨a, hy.2, rfl⟩

/-- Converse Poisson characterization under `AccPt (0 : ℝ) (𝓟 (Set.range f))`: if the truncated
occupancy indicators in an occupancy model are pairwise uncorrelated and the values `f ℓ`
accumulate at `0`, then `M` follows a Poisson distribution. -/
theorem IsOccupancyModel.exists_hasLaw_poisson_of_accPt
    {Ω A : Type*} [MeasurableSpace Ω] {M : Ω → ℕ} {X : ℕ → Ω → A} {f : A → ℝ} {P : Measure Ω}
    (h : IsOccupancyModel M X f P)
    (hcov : ∀ ℓ ℓ' : A, ℓ ≠ ℓ' → cov[occupancyInd M X ℓ, occupancyInd M X ℓ'; P] = 0)
    (hacc : AccPt (0 : ℝ) (𝓟 (Set.range f))) :
    ∃ lam : ℝ≥0, HasLaw M (poissonMeasure lam) P :=
  h.exists_hasLaw_poisson_of_covariance_eq_zero hcov
    ((accPt_zero_range_iff_infinite_range_diff_zero h.hasSum_freq.summable).mp hacc)

/-- Converse Poisson characterization under `(Function.support f).Infinite`: if the truncated
occupancy indicators in an occupancy model are pairwise uncorrelated and infinitely many indices
`ℓ : A` have `f ℓ ≠ 0`, then `M` follows a Poisson distribution. -/
theorem IsOccupancyModel.exists_hasLaw_poisson_of_infinite_support
    {Ω A : Type*} [MeasurableSpace Ω] {M : Ω → ℕ} {X : ℕ → Ω → A} {f : A → ℝ} {P : Measure Ω}
    (h : IsOccupancyModel M X f P)
    (hcov : ∀ ℓ ℓ' : A, ℓ ≠ ℓ' → cov[occupancyInd M X ℓ, occupancyInd M X ℓ'; P] = 0)
    (hsupp : (Function.support f).Infinite) :
    ∃ lam : ℝ≥0, HasLaw M (poissonMeasure lam) P :=
  h.exists_hasLaw_poisson_of_covariance_eq_zero hcov
    ((infinite_support_iff_infinite_range_diff_zero h.hasSum_freq.summable).mp hsupp)

/-- Under the canonical product measure `occupancyModelMeasure μM f hf_nonneg hf_sum` on
`OccupancySpace A`, if the truncated occupancy indicators are pairwise uncorrelated and `f`
accumulates at `0`, then `μM` is a Poisson distribution `poissonMeasure lam`. -/
theorem eq_poissonMeasure_of_covariance_occupancyInd_occupancyModelMeasure {A : Type*}
    (μM : Measure ℕ) [IsProbabilityMeasure μM] (f : A → ℝ) (hf_nonneg : ∀ ℓ : A, 0 ≤ f ℓ)
    (hf_sum : HasSum f 1)
    (hcov : ∀ ℓ ℓ' : A, ℓ ≠ ℓ' →
      cov[occupancyInd Prod.fst (fun k (ω : OccupancySpace A) ↦ (ω.2 k).val) ℓ,
        occupancyInd Prod.fst (fun k (ω : OccupancySpace A) ↦ (ω.2 k).val) ℓ';
        occupancyModelMeasure μM f hf_nonneg hf_sum] = 0)
    (hacc : AccPt (0 : ℝ) (𝓟 (Set.range f))) :
    ∃ lam : ℝ≥0, μM = poissonMeasure lam := by
  have hMod := isOccupancyModel_occupancyModelMeasure μM f hf_nonneg hf_sum
  have hLaw := hasLaw_fst_occupancyModelMeasure μM f hf_nonneg hf_sum
  rcases hMod.exists_hasLaw_poisson_of_accPt hcov hacc with ⟨lam, hPois⟩
  exact ⟨lam, hLaw.map_eq.symm.trans hPois.map_eq⟩

end PoissonCharacterization

end Papers.arxiv_2601_09508
