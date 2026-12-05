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

public import Papers.arxiv_2609_28503.StationaryMatching

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Weak-Limit Interval Number Fluctuations and Fourier Averages

This module formalizes Corollary of Yan Ru Pei, "Uniform displacement bounds and Gibbs limits for
periodic one-dimensional Riesz gases" (`arXiv:2609.28503v1`), under standard Lean axioms.

## Main Declarations

- `number_fluctuations_and_fourier_bound_of_weak_limit`: uniform interval number variance bound
  $\mathrm{Var}\,\mu(I) \le V(C_a / \beta)$ across all bounded interval endpoint conventions and
  $L^2$ convergence of the reciprocal-lattice Fourier average $A_n$ with limiting second moment
  at least $(1 - 2\pi^2 C_a / \beta)_+^2$, strictly positive for $\beta > 2\pi^2 C_a$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28503

private lemma measurable_fourierAvg (n : ℕ) :
    Measurable (fun η : CountingMeasure ℝ ↦ fourierAvg η n) := by
  let I : Set ℝ := Icc (-(n : ℝ)) (n : ℝ)
  let φ : ℝ → ℂ := fun y ↦ Complex.exp (2 * Real.pi * Complex.I * (y : ℂ))
  have hφ_meas : Measurable φ :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul Complex.continuous_ofReal.measurable)
  let s : ℕ → SimpleFunc ℝ ℂ := SimpleFunc.approxOn φ hφ_meas Set.univ 0 trivial
  have hs_lim (y : ℝ) : Tendsto (fun k ↦ s k y) atTop (𝓝 (φ y)) :=
    SimpleFunc.tendsto_approxOn hφ_meas (Set.mem_univ y) (by simp)
  have hs_bd (k : ℕ) (y : ℝ) : ‖s k y‖ ≤ 2 := by
    have h1 := SimpleFunc.norm_approxOn_zero_le hφ_meas (Set.mem_univ (0 : ℂ)) y k
    have h2 : ‖φ y‖ = 1 := by
      have heq : φ y = Complex.exp (((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) := by
        dsimp [φ]; congr 1; push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    linarith
  have hs_meas (k : ℕ) :
      Measurable (fun η : CountingMeasure ℝ ↦ ∫ y in I, s k y ∂(η : Measure ℝ)) := by
    have heq (η : CountingMeasure ℝ) :
        ∫ y in I, s k y ∂(η : Measure ℝ) =
        ∑ c ∈ (s k).range, (((η : Measure ℝ).restrict I (s k ⁻¹' {c})).toReal) • c := by
      have hfin : IsFiniteMeasure ((η : Measure ℝ).restrict I) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
      exact SimpleFunc.integral_eq_sum (s k) (SimpleFunc.integrable_of_isFiniteMeasure (s k))
    simp_rw [heq]
    refine Finset.measurable_sum _ fun c _ ↦ ?_
    have hpre : MeasurableSet (s k ⁻¹' {c} ∩ I) :=
      ((s k).measurableSet_preimage {c}).inter measurableSet_Icc
    have hev (η : CountingMeasure ℝ) :
        (η : Measure ℝ).restrict I (s k ⁻¹' {c}) = (η : Measure ℝ) (s k ⁻¹' {c} ∩ I) :=
      Measure.restrict_apply ((s k).measurableSet_preimage {c})
    simp_rw [hev]
    exact (ENNReal.measurable_toReal.comp
      ((Measure.measurable_coe hpre).comp CountingMeasure.measurable_toMeasure)).smul_const c
  have hint_lim (η : CountingMeasure ℝ) :
      Tendsto (fun k ↦ ∫ y in I, s k y ∂(η : Measure ℝ)) atTop
        (𝓝 (∫ y in I, φ y ∂(η : Measure ℝ))) := by
    have hfin : IsFiniteMeasure ((η : Measure ℝ).restrict I) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ (2 : ℝ))
      (fun k ↦ (s k).aestronglyMeasurable) (integrable_const _)
      (fun k ↦ Eventually.of_forall (hs_bd k)) (Eventually.of_forall hs_lim)
  have hmain : Measurable (fun η : CountingMeasure ℝ ↦ ∫ y in I, φ y ∂(η : Measure ℝ)) :=
    measurable_of_tendsto_metrizable' atTop hs_meas (tendsto_pi_nhds.mpr hint_lim)
  have heq_f : (fun η : CountingMeasure ℝ ↦ fourierAvg η n) =
      fun η : CountingMeasure ℝ ↦ (2 * (n : ℂ))⁻¹ * ∫ y in I, φ y ∂(η : Measure ℝ) := by
    ext η; rw [fourierAvg_def]
  rw [heq_f]
  exact measurable_const.mul hmain

/-- **Interval number variance and Fourier average lower bound**: for every weak accumulation point
$\mu$ of $(\mu_N)_{N \ge 1}$ in `ProbabilityMeasure (CountingMeasure ℝ)`, every bounded interval
$I \subseteq \mathbb{R}$ (open, half-open, or closed) satisfies
$\mathrm{Var}_\mu(\xi(I)) \le V(C_a / \beta)$, and the reciprocal-lattice Fourier averages
$A_n(\xi) = (2n)^{-1} \int_{[-n, n]} e^{2\pi i y}\,\mathrm{d}\xi(y)$ converge in $L^2(\mu)$ to a
limit $A_\infty \in L^2(\mu)$ with
$\lim_{n \to \infty} \mathbb{E}_\mu|A_n|^2 = \mathbb{E}_\mu|A_\infty|^2 \ge
(1 - 2\pi^2 C_a / \beta)_+^2$, which is strictly positive whenever $\beta > 2\pi^2 C_a$. -/
theorem number_fluctuations_and_fourier_bound_of_weak_limit {a β : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hβ : 0 < β) {μ : ProbabilityMeasure (CountingMeasure ℝ)}
    (hμ : MapClusterPt μ atTop
      (fun n : ℕ ↦ periodicEnsembleProb a β ha0 (by omega : 1 ≤ n + 1))) :
    (∀ u v : ℝ, u ≤ v →
      variance (fun ω : CountingMeasure ℝ ↦ (ω : Measure ℝ).real (Ioo u v))
        (μ : Measure (CountingMeasure ℝ)) ≤ fluctuationBoundConst (constC a / β)) ∧
    (∀ u v : ℝ, u ≤ v →
      variance (fun ω : CountingMeasure ℝ ↦ (ω : Measure ℝ).real (Ioc u v))
        (μ : Measure (CountingMeasure ℝ)) ≤ fluctuationBoundConst (constC a / β)) ∧
    (∀ u v : ℝ, u ≤ v →
      variance (fun ω : CountingMeasure ℝ ↦ (ω : Measure ℝ).real (Ico u v))
        (μ : Measure (CountingMeasure ℝ)) ≤ fluctuationBoundConst (constC a / β)) ∧
    (∀ u v : ℝ, u ≤ v →
      variance (fun ω : CountingMeasure ℝ ↦ (ω : Measure ℝ).real (Icc u v))
        (μ : Measure (CountingMeasure ℝ)) ≤ fluctuationBoundConst (constC a / β)) ∧
    ∃ (A_inf : CountingMeasure ℝ → ℂ) (L_lim : ℝ),
      MemLp A_inf 2 (μ : Measure (CountingMeasure ℝ)) ∧
      Tendsto (fun n : ℕ ↦ eLpNorm (fun ω : CountingMeasure ℝ ↦ fourierAvg ω n - A_inf ω) 2
        (μ : Measure (CountingMeasure ℝ))) atTop (𝓝 0) ∧
      L_lim = ∫ ω : CountingMeasure ℝ, ‖A_inf ω‖ ^ 2 ∂(μ : Measure (CountingMeasure ℝ)) ∧
      Tendsto (fun n : ℕ ↦ ∫ ω : CountingMeasure ℝ, ‖fourierAvg ω n‖ ^ 2
        ∂(μ : Measure (CountingMeasure ℝ))) atTop (𝓝 L_lim) ∧
      (max 0 (1 - 2 * Real.pi ^ 2 * (constC a / β))) ^ 2 ≤ L_lim ∧
      (2 * Real.pi ^ 2 * constC a < β → 0 < L_lim) := by
  rcases ordered_lattice_matching_of_weak_limit ha0 ha1 hβ hμ with
    ⟨U, q, ξ, hU_meas, _, hq_meas, hξ_meas, hξ_law, hU_law, hindep, hq_shift,
      _, hmono, hξ_rep, _, _, _, _, _, _, hq0_sq, hq0_bd, _⟩
  let P₀ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
  have _ : IsProbabilityMeasure P₀ :=
    ProbabilityMeasure.isProbabilityMeasure_volume_restrict_Ico_zero_one
  let μm : Measure (CountingMeasure ℝ) := (μ : Measure (CountingMeasure ℝ))
  have _ : IsProbabilityMeasure μm := μ.prop
  have hU_law' : P₀.map U = volume.restrict (Ico 0 1) := hU_law.trans uniformUnit_def
  have hq_law := marginal_eq_of_shift_invariant hq_meas hq_shift
  have hq_indep : ∀ j : ℤ, IndepFun U (q j) P₀ :=
    fun j ↦ hindep.comp measurable_id (measurable_pi_apply j)
  have hvar_transfer {I : Set ℝ} (hIm : MeasurableSet I) :
      variance (fun ω : CountingMeasure ℝ ↦ (ω : Measure ℝ).real I) μm =
      variance (fun ω : ℝ ↦ (ξ ω : Measure ℝ).real I) P₀ := by
    have hm : Measurable fun ω : CountingMeasure ℝ ↦ (ω : Measure ℝ).real I :=
      ENNReal.measurable_toReal.comp
        ((Measure.measurable_coe hIm).comp CountingMeasure.measurable_toMeasure)
    rw [show μm = P₀.map ξ from hξ_law.symm, variance_map hm.aemeasurable hξ_meas.aemeasurable]
    rfl
  refine ⟨fun u v _ ↦ (hvar_transfer measurableSet_Ioo).trans_le
      (variance_measureReal_Ioo_le hU_meas hU_law' hq_meas hq_law hq_indep hq0_sq hq0_bd
        hmono hξ_rep u v),
    fun u v _ ↦ (hvar_transfer measurableSet_Ioc).trans_le
      (variance_measureReal_Ioc_le hU_meas hU_law' hq_meas hq_law hq_indep hq0_sq hq0_bd
        hmono hξ_rep u v),
    fun u v _ ↦ (hvar_transfer measurableSet_Ico).trans_le
      (variance_measureReal_Ico_le hU_meas hU_law' hq_meas hq_law hq_indep hq0_sq hq0_bd
        hmono hξ_rep u v),
    fun u v _ ↦ (hvar_transfer measurableSet_Icc).trans_le
      (variance_measureReal_Icc_le hU_meas hU_law' hq_meas hq_law hq_indep hq0_sq hq0_bd
        hmono hξ_rep u v), ?_⟩
  have hconv_P0 := tendsto_eLpNorm_fourierAvg_sub_condExp hU_meas hU_law' hq_meas hq_shift
    hq_indep hq0_sq hmono hξ_rep
  let Z : ℝ → ℂ := fun ω ↦ Complex.exp (2 * Real.pi * Complex.I * (q 0 ω : ℂ))
  let W : ℝ → ℂ := fun ω ↦ Complex.exp (2 * Real.pi * Complex.I * (U ω : ℂ)) *
    P₀[Z | shiftInvariantSigma q] ω
  have hnorm_phase (r : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
    have heq : 2 * Real.pi * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  have hZ_mem : MemLp Z 2 P₀ := MemLp.of_bound
    (Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hq_meas 0)))
    ).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ (hnorm_phase (q 0 ω)).le)
  have hC_mem : MemLp (P₀[Z | shiftInvariantSigma q]) 2 P₀ := hZ_mem.condExp one_le_two
  have hW_mem : MemLp W 2 P₀ := hC_mem.of_le
    ((Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hU_meas))
    ).aestronglyMeasurable.mul hC_mem.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ by dsimp [W]; rw [norm_mul, hnorm_phase, one_mul])
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hconv_P0.eventually (gt_mem_nhds ENNReal.zero_lt_top))
  have hmem_P0 (n : ℕ) (hn : N₀ ≤ n) : MemLp (fun ω ↦ fourierAvg (ξ ω) n) 2 P₀ :=
    (hW_mem.add (hN₀ n hn)).ae_eq (Eventually.of_forall fun ω ↦ by dsimp; ring)
  have hmem_μ (k : ℕ) : MemLp (fun ω : CountingMeasure ℝ ↦ fourierAvg ω (k + N₀)) 2 μm := by
    rw [show μm = P₀.map ξ from hξ_law.symm,
      memLp_map_measure_iff (measurable_fourierAvg (k + N₀)).aestronglyMeasurable
        hξ_meas.aemeasurable]
    exact hmem_P0 (k + N₀) (Nat.le_add_left N₀ k)
  let g (k : ℕ) : Lp ℂ 2 μm := (hmem_μ k).toLp (fun ω ↦ fourierAvg ω (k + N₀))
  have hdist_g (j k : ℕ) : dist (g j) (g k) =
      (eLpNorm (fun ω ↦ fourierAvg (ξ ω) (j + N₀) - fourierAvg (ξ ω) (k + N₀)) 2 P₀).toReal := by
    rw [Lp.dist_edist, Lp.edist_toLp_toLp]
    congr 1
    have hsub_meas : AEStronglyMeasurable
        (fun ω : CountingMeasure ℝ ↦ fourierAvg ω (j + N₀) - fourierAvg ω (k + N₀)) (P₀.map ξ) :=
      ((measurable_fourierAvg (j + N₀)).sub (measurable_fourierAvg (k + N₀))).aestronglyMeasurable
    have h1 := eLpNorm_map_measure (p := 2) hsub_meas hξ_meas.aemeasurable
    change eLpNorm (fun ω ↦ fourierAvg ω (j + N₀) - fourierAvg ω (k + N₀)) 2 μm =
      eLpNorm ((fun ω ↦ fourierAvg ω (j + N₀) - fourierAvg ω (k + N₀)) ∘ ξ) 2 P₀
    rw [show μm = P₀.map ξ from hξ_law.symm]
    exact h1
  have hCauchy : CauchySeq g := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hconv_P0.eventually (gt_mem_nhds hε2))
    refine ⟨N₁, fun j hj k hk ↦ ?_⟩
    rw [hdist_g j k]
    have htri : eLpNorm (fun ω ↦ fourierAvg (ξ ω) (j + N₀) - fourierAvg (ξ ω) (k + N₀)) 2 P₀ ≤
        eLpNorm (fun ω ↦ fourierAvg (ξ ω) (j + N₀) - W ω) 2 P₀ +
        eLpNorm (fun ω ↦ fourierAvg (ξ ω) (k + N₀) - W ω) 2 P₀ := by
      have heq : (fun ω ↦ fourierAvg (ξ ω) (j + N₀) - fourierAvg (ξ ω) (k + N₀)) =
          (fun ω ↦ fourierAvg (ξ ω) (j + N₀) - W ω) +
          (-(fun ω ↦ fourierAvg (ξ ω) (k + N₀) - W ω)) := by
        ext ω; simp [sub_eq_add_neg]
      rw [heq]
      exact (eLpNorm_add_le one_le_two).trans (by rw [eLpNorm_neg])
    have hlt : eLpNorm (fun ω ↦ fourierAvg (ξ ω) (j + N₀) - fourierAvg (ξ ω) (k + N₀)) 2 P₀ <
        ENNReal.ofReal ε :=
      htri.trans_lt ((ENNReal.add_lt_add (hN₁ (j + N₀) (by omega)) (hN₁ (k +
        N₀) (by omega))).trans_eq
        (by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]))
    exact (ENNReal.toReal_lt_toReal (lt_trans hlt ENNReal.ofReal_lt_top).ne
      ENNReal.ofReal_ne_top).mpr hlt |>.trans_eq (ENNReal.toReal_ofReal hε.le)
  obtain ⟨A_Lp, hA_tend⟩ := cauchySeq_tendsto_of_complete hCauchy
  let A_inf : CountingMeasure ℝ → ℂ := A_Lp
  have hA_mem : MemLp A_inf 2 μm := Lp.memLp A_Lp
  have hA_eLpNorm : Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ fourierAvg ω n - A_inf ω) 2 μm)
      atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat N₀]
    have hed : Tendsto (fun k : ℕ ↦ edist (g k) A_Lp) atTop (𝓝 0) := by
      have h1 := (Metric.tendsto_nhds.mp hA_tend)
      rw [ENNReal.tendsto_atTop_zero]
      intro δ hδ
      by_cases hδ_top : δ = ∞
      · exact ⟨0, fun _ _ ↦ hδ_top ▸ le_top⟩
      · obtain ⟨K, hK⟩ := eventually_atTop.mp (h1 δ.toReal (ENNReal.toReal_pos hδ.ne' hδ_top))
        refine ⟨K, fun k hk ↦ ?_⟩
        rw [← ENNReal.ofReal_toReal (edist_ne_top (g k) A_Lp), ← Lp.dist_edist]
        exact (ENNReal.ofReal_le_ofReal (hK k hk).le).trans_eq (ENNReal.ofReal_toReal hδ_top)
    refine hed.congr fun k ↦ ?_
    rw [Lp.edist_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [(hmem_μ k).coeFn_toLp] with ω hω
    change (g k : CountingMeasure ℝ → ℂ) ω - A_inf ω = fourierAvg ω (k + N₀) - A_inf ω
    rw [hω]
  obtain ⟨hlim_fourier, hlow_fourier⟩ :=
    tendsto_integral_norm_sq_fourierAvg_and_bound hU_meas hU_law' hq_meas hq_shift hq_indep
      hq0_sq hq0_bd hmono hξ_rep
  have hlim_μ : Tendsto (fun n : ℕ ↦ ∫ ω : CountingMeasure ℝ, ‖fourierAvg ω n‖ ^ 2 ∂μm)
      atTop (𝓝 (∫ ω, ‖P₀[Z | shiftInvariantSigma q] ω‖ ^ 2 ∂P₀)) := by
    refine hlim_fourier.congr fun n ↦ ?_
    have hm_sq : Measurable fun ω : CountingMeasure ℝ ↦ ‖fourierAvg ω n‖ ^ 2 :=
      (continuous_norm.pow 2).measurable.comp (measurable_fourierAvg n)
    rw [show μm = P₀.map ξ from hξ_law.symm,
      integral_map hξ_meas.aemeasurable hm_sq.aestronglyMeasurable]
  have hlim_A : Tendsto (fun n : ℕ ↦ ∫ ω : CountingMeasure ℝ, ‖fourierAvg ω n‖ ^ 2 ∂μm)
      atTop (𝓝 (∫ ω : CountingMeasure ℝ, ‖A_inf ω‖ ^ 2 ∂μm)) := by
    rw [← tendsto_add_atTop_iff_nat N₀]
    have hnorm_tend : Tendsto (fun k : ℕ ↦ ‖g k‖ ^ 2) atTop (𝓝 (‖A_Lp‖ ^ 2)) :=
      (hA_tend.norm).pow 2
    have hsq_eq (f : Lp ℂ 2 μm) : ‖f‖ ^ 2 = ∫ ω, ‖(f : CountingMeasure ℝ → ℂ) ω‖ ^ 2 ∂μm := by
      have hmem := Lp.memLp f
      rw [Lp.norm_def, hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top,
        ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (by positivity)]
      simp_rw [Real.rpow_two]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
      norm_num
    rw [hsq_eq A_Lp] at hnorm_tend
    refine hnorm_tend.congr fun k ↦ ?_
    rw [hsq_eq (g k)]
    refine integral_congr_ae ?_
    filter_upwards [(hmem_μ k).coeFn_toLp] with ω hω
    rw [hω]
  have hL_eq : (∫ ω, ‖P₀[Z | shiftInvariantSigma q] ω‖ ^ 2 ∂P₀) =
      ∫ ω : CountingMeasure ℝ, ‖A_inf ω‖ ^ 2 ∂μm :=
    tendsto_nhds_unique hlim_μ hlim_A
  refine ⟨A_inf, _, hA_mem, hA_eLpNorm, hL_eq, hlim_μ, hlow_fourier, fun htemp ↦ ?_⟩
  have hK_lt : 2 * Real.pi ^ 2 * (constC a / β) < 1 := by
    rw [← mul_div_assoc, div_lt_one hβ]
    exact htemp
  exact pos_limit_integral_norm_sq_fourierAvg_of_lt hU_meas hU_law' hq_meas hq_shift hq_indep
    hq0_sq hq0_bd hmono hξ_rep hK_lt

end Papers.arxiv_2609_28503
