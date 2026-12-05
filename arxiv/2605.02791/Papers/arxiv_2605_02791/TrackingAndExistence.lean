module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Scagliotti, Thomas M. Surowiec,
   "Risk-Averse Ensemble Control for Control-Affine Systems", arXiv:2605.02791,
   https://arxiv.org/abs/2605.02791v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02791.EnsembleTrajectories
public import Papers.arxiv_2605_02791.NemytskijOperators

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Reduced Tracking Objective, Running Control Cost, and Existence of Optimal Controls

Formalization of the reduced tracking functional $\mathcal{J}_u$, its Bochner-integral
representation and weak-to-strong continuity, convexity and weak lower semicontinuity of the
integral running cost $\rho$, and the direct-method existence theorem for risk-averse ensemble
optimal control (`arXiv:2605.02791`, Sections 3 and 4 / Theorem 4.1), proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2605_02791.integrable_uncurry_of_continuousOn_of_bound`,
  `Papers.arxiv_2605_02791.coeFn_radonIntegralCLM_Lp_ae`: general Fubini / product-integrability
  identification for Radon-measure Bochner integrals of $C^0([0, T], L^1_\mu(\Theta, E))$ paths.
* `Papers.arxiv_2605_02791.trackingPath`, `Papers.arxiv_2605_02791.trackingTerm`,
  `Papers.arxiv_2605_02791.coeFn_trackingTerm_ae`,
  `Papers.arxiv_2605_02791.ae_le_trackingTerm_of_lowerBound`,
  `Papers.arxiv_2605_02791.tendsto_trackingTerm_of_weakTendsto`: well-posedness, pointwise
  representation, uniform lower bound, and weak-to-strong continuity of $u \mapsto \mathcal{J}_u$.
* `Papers.arxiv_2605_02791.integrable_runningCost_integrand`,
  `Papers.arxiv_2605_02791.runningCost_lower_bound`,
  `Papers.arxiv_2605_02791.runningCost_upper_bound`,
  `Papers.arxiv_2605_02791.convexOn_runningCost`,
  `Papers.arxiv_2605_02791.continuous_runningCost`,
  `Papers.arxiv_2605_02791.weak_lsc_runningCost`: integrability, coercivity/growth bounds,
  convexity, norm continuity, and weak sequential lower semicontinuity of $\rho$.
* `Papers.arxiv_2605_02791.exists_minimizer_ensembleObjective`: existence of an optimal
  control $u^\star \in \mathcal{U}$ minimizing $\mathcal{I}(u) = \mathcal{R}(\mathcal{J}_u) +
  \alpha \rho(u)$.

## Source correspondence

* `main.tex` (`arXiv:2605.02791`, lines 508–772):
  * `\label{eq:def_Bochner_term}`, `\label{eq:def_tracking_term}`, `\label{lem:Bochner_integr}`:
    `trackingPath`, `trackingTerm`, `coeFn_trackingTerm_ae`, `ae_le_trackingTerm_of_lowerBound`
  * `\label{prop:continuity_tracking}`, `\label{eq:J_strong_conv}`:
    `tendsto_trackingTerm_of_weakTendsto`
  * `\label{ass:running_cost}`, `\label{eq:growth_f}`, `\label{eq:lsc_running}`:
    `integrable_runningCost_integrand`, `runningCost_lower_bound`, `runningCost_upper_bound`,
    `convexOn_runningCost`, `continuous_runningCost`, `weak_lsc_runningCost`
  * `\label{thm:Existence}`, `\label{eq:estimate_exist_1}`, `\label{eq:estimate_exist_2}`,
    `\label{eq:lsc_1}`, `\label{eq:lsc_risk}`: `exists_minimizer_ensembleObjective`

## Formalization notes

* None. Note that `\label{eq:estimate_exist_1}` (`main.tex:726`) omits the factor $\nu([0, T])$ in
  $\mathcal{R}(c_a)$ and `\label{thm:Existence}` tacitly assumes $\mathcal{U} \neq \emptyset$; both
  are handled transparently via `constL1 μ (c_a * ν.real (Icc 0 T))` and `hUne : U.Nonempty`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_02791

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

/-! ### 1. Product Integrability and Fubini Representation for `radonIntegralCLM` -/

private def timeGrid (T : ℝ) (N j : ℕ) : ℝ := (j : ℝ) / ((N : ℝ) + 1) * T

private def timeIdx (T : ℝ) (N : ℕ) (t : ℝ) : ℕ := min N ⌊((N : ℝ) + 1) * t / T⌋₊

private lemma timeGrid_mem_Icc {T : ℝ} (hT : 0 ≤ T) (N : ℕ) {j : ℕ} (hj : j ≤ N) :
    timeGrid T N j ∈ Icc 0 T := by
  refine ⟨by dsimp [timeGrid]; positivity, ?_⟩
  dsimp [timeGrid]
  have h1 : (j : ℝ) / ((N : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast hj.trans (Nat.le_succ N))
  nlinarith

private lemma abs_timeGrid_sub_le {T : ℝ} (hT : 0 < T) (N : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    |timeGrid T N (timeIdx T N t) - t| ≤ T / ((N : ℝ) + 1) := by
  set u := ((N : ℝ) + 1) * t / T
  have hu0 : 0 ≤ u := by positivity [ht.1]
  have hbnd : u - 1 ≤ (timeIdx T N t : ℝ) ∧ (timeIdx T N t : ℝ) ≤ u := by
    by_cases hfl : ⌊u⌋₊ ≤ N
    · rw [show timeIdx T N t = ⌊u⌋₊ from min_eq_right hfl]
      exact ⟨by linarith [Nat.lt_floor_add_one u], Nat.floor_le hu0⟩
    · have hfl' : (N : ℝ) + 1 ≤ ⌊u⌋₊ := by exact_mod_cast Nat.succ_le_of_lt (not_le.mp hfl)
      rw [show timeIdx T N t = N from min_eq_left (Nat.le_of_succ_le (not_le.mp hfl))]
      have hu1 : u ≤ (N : ℝ) + 1 := (div_le_iff₀ hT).mpr (by nlinarith [ht.2])
      exact ⟨by linarith, by linarith [hfl'.trans (Nat.floor_le hu0)]⟩
  have hdiff : timeGrid T N (timeIdx T N t) - t =
      ((timeIdx T N t : ℝ) - u) * (T / ((N : ℝ) + 1)) := by
    have hpos1 : (N : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [timeGrid, u]
    field_simp [hT.ne', hpos1]
  rw [hdiff, abs_le]
  exact ⟨by nlinarith [hbnd.1, show 0 ≤ T / ((N : ℝ) + 1) by positivity],
    by nlinarith [hbnd.2, show 0 ≤ T / ((N : ℝ) + 1) by positivity]⟩

private lemma measurable_timeIdx (T : ℝ) (N : ℕ) : Measurable (timeIdx T N) :=
  measurable_const.min (Nat.measurable_floor.comp ((measurable_id.const_mul _).div_const T))

/-- Joint product integrability on `((ν.restrict (Icc 0 T)).prod μ)` for a family $f(t, \theta)$
that is `AEStronglyMeasurable` in $\theta$ at every time $t \in [0, T]$, continuous in $t$ on
$[0, T]$ for $\mu$-a.e. $\theta$, and dominated uniformly in $t$ by an integrable function of
$\theta$. -/
theorem integrable_uncurry_of_continuousOn_of_bound {Θ E : Type*} [MeasurableSpace Θ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν]
    {μ : Measure Θ} [SFinite μ] {f : ℝ → Θ → E}
    (hmeas : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (f t) μ)
    (hcont : ∀ᵐ θ ∂μ, ContinuousOn (fun t ↦ f t θ) (Icc 0 T))
    (hdom : ∃ dom : Θ → ℝ, Integrable dom μ ∧
      ∀ᵐ θ ∂μ, ∀ t ∈ Icc 0 T, ‖f t θ‖ ≤ dom θ) :
    Integrable (Function.uncurry f) ((ν.restrict (Icc 0 T)).prod μ) := by
  obtain ⟨dom, hdom_int, hdom_le⟩ := hdom
  set νT := ν.restrict (Icc 0 T)
  rcases lt_trichotomy T 0 with hT_lt | rfl | hT_pos
  · have hν0 : νT = 0 := by simp [νT, Icc_eq_empty (not_le.mpr hT_lt)]
    rw [hν0, Measure.zero_prod]
    exact integrable_zero_measure
  · have hmeas_p : AEStronglyMeasurable (Function.uncurry f) (νT.prod μ) := by
      refine (hmeas 0 (by simp)).comp_snd.congr ?_
      have hfst : ∀ᵐ p ∂(νT.prod μ), p.1 = 0 :=
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).mono
          fun p hp ↦ by simpa [Icc_self] using hp
      filter_upwards [hfst] with p hp
      dsimp [Function.uncurry]
      rw [hp]
    refine (hdom_int.comp_snd νT).mono' hmeas_p ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
      Measure.quasiMeasurePreserving_snd.ae hdom_le] with p hp1 hp2
    exact hp2 p.1 hp1
  · let fN (N : ℕ) (p : ℝ × Θ) : E :=
      ∑ j ∈ Finset.range (N + 1),
        ({t : ℝ | timeIdx T N t = j}.indicator (fun _ ↦ (1 : ℝ)) p.1) •
          f (timeGrid T N j) p.2
    have hmeasN (N : ℕ) : AEStronglyMeasurable (fN N) (νT.prod μ) := by
      refine Finset.aestronglyMeasurable_fun_sum _ fun j hj ↦ ?_
      have hj_mem : timeGrid T N j ∈ Icc 0 T :=
        timeGrid_mem_Icc hT_pos.le N (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      have h1 : AEStronglyMeasurable
          (fun p : ℝ × Θ ↦ {t : ℝ | timeIdx T N t = j}.indicator (fun _ ↦ (1 : ℝ)) p.1)
          (νT.prod μ) :=
        ((measurable_const.indicator
          ((measurable_timeIdx T N) (measurableSet_singleton j))).comp measurable_fst
          ).aestronglyMeasurable
      exact h1.smul ((hmeas (timeGrid T N j) hj_mem).comp_snd)
    have hlim : ∀ᵐ p ∂(νT.prod μ), Tendsto (fun N ↦ fN N p) atTop (𝓝 (Function.uncurry f p)) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
        Measure.quasiMeasurePreserving_snd.ae hcont] with p hp1 hp2
      have hgrid_tend : Tendsto (fun N ↦ timeGrid T N (timeIdx T N p.1)) atTop (𝓝 p.1) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun N ↦ abs_timeGrid_sub_le hT_pos N hp1) ?_
        simpa [div_eq_mul_inv] using
          tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hgrid_mem : ∀ N, timeGrid T N (timeIdx T N p.1) ∈ Icc 0 T := fun N ↦
        timeGrid_mem_Icc hT_pos.le N (min_le_left _ _)
      have hfn_eq (N : ℕ) : fN N p = f (timeGrid T N (timeIdx T N p.1)) p.2 := by
        dsimp [fN]
        rw [Finset.sum_eq_single (timeIdx T N p.1)]
        · simp
        · intro b _ hb
          simp [Ne.symm hb]
        · intro hmem
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _))) hmem
      simp_rw [hfn_eq]
      exact (hp2 p.1 hp1).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hgrid_tend (Eventually.of_forall hgrid_mem))
    refine (hdom_int.comp_snd νT).mono' (aestronglyMeasurable_of_tendsto_ae atTop hmeasN hlim) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
      Measure.quasiMeasurePreserving_snd.ae hdom_le] with p hp1 hp2
    exact hp2 p.1 hp1

/-- Fubini pointwise $\mu$-a.e. representation for `radonIntegralCLM` applied to a continuous path
$W \in C^0([0, T], L^1_\mu(\Theta, E))$ whose time slices agree $\mu$-a.e. with a jointly
integrable family $f : [0, T] \times \Theta \to E$. -/
theorem coeFn_radonIntegralCLM_Lp_ae {Θ E : Type*} [MeasurableSpace Θ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} {ν : Measure ℝ} [IsFiniteMeasure ν] {μ : Measure Θ} [SFinite μ]
    (W : C(Icc (0 : ℝ) T, Lp E 1 μ)) {f : ℝ → Θ → E}
    (hf_int : Integrable (Function.uncurry f) ((ν.restrict (Icc 0 T)).prod μ))
    (hW_ae : ∀ t (ht : t ∈ Icc 0 T), (W ⟨t, ht⟩ : Θ → E) =ᵐ[μ] f t) :
    ((radonIntegralCLM T ν W : Lp E 1 μ) : Θ → E) =ᵐ[μ] fun θ ↦ ∫ t in Icc 0 T, f t θ ∂ν := by
  let Φ (s : Set Θ) : Lp E 1 μ →L[ℝ] E :=
    LinearMap.mkContinuous
      { toFun := fun X ↦ ∫ θ in s, X θ ∂μ
        map_add' := fun X Y ↦ (integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_add X Y))).trans
          (integral_add (L1.integrable_coeFn X).integrableOn
            (L1.integrable_coeFn Y).integrableOn)
        map_smul' := fun c X ↦ (integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c X))).trans
          (integral_smul c (X : Θ → E)) }
      1 (fun X ↦ by
        rw [one_mul]
        calc ‖∫ θ in s, X θ ∂μ‖
          _ ≤ ∫ θ in s, ‖X θ‖ ∂μ := norm_integral_le_integral_norm _
          _ ≤ ∫ θ, ‖X θ‖ ∂μ := setIntegral_le_integral (L1.integrable_coeFn X).norm
              (Eventually.of_forall fun _ ↦ norm_nonneg _)
          _ = ‖X‖ := (L1.norm_eq_integral_norm X).symm)
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ (fun θ ↦ ∫ t in Icc 0 T, f t θ ∂ν)
    (L1.integrable_coeFn (radonIntegralCLM T ν W : Lp E 1 μ)) hf_int.integral_prod_right
    fun s _ hμs ↦ ?_
  calc ∫ θ in s, ((radonIntegralCLM T ν W : Lp E 1 μ) : Θ → E) θ ∂μ
    _ = Φ s (radonIntegralCLM T ν W) := rfl
    _ = Φ s (∫ t in Icc 0 T, extendZeroIcc T W t ∂ν) := by rw [radonIntegralCLM_apply]
    _ = ∫ t in Icc 0 T, Φ s (extendZeroIcc T W t) ∂ν :=
        ((Φ s).integral_comp_comm (integrableOn_extendZeroIcc T ν W)).symm
    _ = ∫ t in Icc 0 T, ∫ θ in s, f t θ ∂μ ∂ν := by
        refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
        change ∫ θ in s, ((extendZeroIcc T W t : Lp E 1 μ) : Θ → E) θ ∂μ = ∫ θ in s, f t θ ∂μ
        rw [extendZeroIcc_of_mem W ht]
        exact integral_congr_ae (ae_restrict_of_ae (hW_ae t ht))
    _ = ∫ θ in s, ∫ t in Icc 0 T, f t θ ∂ν ∂μ := by
        have _ : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs.ne
        exact integral_integral_swap
          (hf_int.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))

/-! ### 2. Tracking Path $S^u$ and Reduced Tracking Functional $\mathcal{J}_u$ -/

section TrackingDefs

/-- Time-indexed Nemytskij tracking path $S^u_t = a(t, X^u_t(\cdot), \cdot) \in L^1_\mu(\Theta)$
(`\label{eq:def_Bochner_term}`, `\label{lem:Bochner_integr}`). -/
def trackingPath (T : ℝ) {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) [IsProbabilityMeasure μ]
    {n k : ℕ} (p₀ p₁ : ℝ) (hp₁₀ : p₁ ≤ p₀)
    [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n)
    (a : ℝ → StateVec n → Θ → ℝ) (u : ℝ → ControlVec k) :
    C(Icc (0 : ℝ) T, Lp ℝ 1 μ) :=
  nemytskijACont T μ p₁ a
    (ensembleTrajLp1 T μ (ENNReal.one_le_ofReal.mp Fact.out) hp₁₀ F x₀ u)

theorem trackingPath_def (T : ℝ) {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    [IsProbabilityMeasure μ] {n k : ℕ} (p₀ p₁ : ℝ) (hp₁₀ : p₁ ≤ p₀)
    [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n)
    (a : ℝ → StateVec n → Θ → ℝ) (u : ℝ → ControlVec k) :
    trackingPath T μ p₀ p₁ hp₁₀ F x₀ a u =
      nemytskijACont T μ p₁ a
        (ensembleTrajLp1 T μ (ENNReal.one_le_ofReal.mp Fact.out) hp₁₀ F x₀ u) := by rfl

@[simp, grind =]
theorem trackingPath_apply (T : ℝ) {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    [IsProbabilityMeasure μ] {n k : ℕ} (p₀ p₁ : ℝ) (hp₁₀ : p₁ ≤ p₀)
    [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n)
    (a : ℝ → StateVec n → Θ → ℝ) (u : ℝ → ControlVec k) (t : Icc (0 : ℝ) T) :
    trackingPath T μ p₀ p₁ hp₁₀ F x₀ a u t =
      nemytskijACont T μ p₁ a
        (ensembleTrajLp1 T μ (ENNReal.one_le_ofReal.mp Fact.out) hp₁₀ F x₀ u) t := by rfl

/-- Reduced random tracking functional $\mathcal{J}_u = \int_{[0, T]} S^u_t \, d\nu(t) \in
L^1_\mu(\Theta, \mathbb{R})$ (`\label{eq:def_tracking_term}`, `\label{lem:Bochner_integr}`). -/
def trackingTerm (T : ℝ) {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) [IsProbabilityMeasure μ]
    (ν : Measure ℝ) [IsFiniteMeasure ν] {n k : ℕ} (p₀ p₁ : ℝ) (hp₁₀ : p₁ ≤ p₀)
    [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n)
    (a : ℝ → StateVec n → Θ → ℝ) {q : ℝ} (u : ControlLp T k q) : Lp ℝ 1 μ :=
  radonIntegralCLM T ν (trackingPath T μ p₀ p₁ hp₁₀ F x₀ a u)

theorem trackingTerm_def (T : ℝ) {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    [IsProbabilityMeasure μ] (ν : Measure ℝ) [IsFiniteMeasure ν] {n k : ℕ} (p₀ p₁ : ℝ)
    (hp₁₀ : p₁ ≤ p₀) [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n)
    (a : ℝ → StateVec n → Θ → ℝ) {q : ℝ} (u : ControlLp T k q) :
    trackingTerm T μ ν p₀ p₁ hp₁₀ F x₀ a u =
      radonIntegralCLM T ν (trackingPath T μ p₀ p₁ hp₁₀ F x₀ a u) := by rfl

@[simp, grind =]
theorem trackingTerm_apply (T : ℝ) {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    [IsProbabilityMeasure μ] (ν : Measure ℝ) [IsFiniteMeasure ν] {n k : ℕ} (p₀ p₁ : ℝ)
    (hp₁₀ : p₁ ≤ p₀) [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n)
    (a : ℝ → StateVec n → Θ → ℝ) {q : ℝ} (u : ControlLp T k q) :
    trackingTerm T μ ν p₀ p₁ hp₁₀ F x₀ a u =
      radonIntegralCLM T ν (trackingPath T μ p₀ p₁ hp₁₀ F x₀ a u) := by rfl

end TrackingDefs

section TrackingProps

variable {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} [IsProbabilityMeasure μ]
  {ν : Measure ℝ} [IsFiniteMeasure ν] {n k : ℕ} {T q p₀ p₁ : ℝ}

/-- Slicewise $\mu$-a.e. identification $S^u_t(\theta) = a(t, x_u^\theta(t), \theta)$. -/
theorem coeFn_trackingPath_ae (hT : 0 < T) (hq : 1 < q) (hp₁₀ : p₁ ≤ p₀)
    [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ)
    {x₀ : Θ → StateVec n} (hx₀ : InitialDataAssumption x₀ μ p₀)
    {a : ℝ → StateVec n → Θ → ℝ} (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    (u : ControlLp T k q) (t : Icc (0 : ℝ) T) :
    (trackingPath T μ p₀ p₁ hp₁₀ F x₀ a u t : Θ → ℝ) =ᵐ[μ]
      fun θ ↦ a t.1 (pointwiseTraj T F x₀ u θ t.1) θ := by
  have hp₁ : 1 ≤ p₁ := ENNReal.one_le_ofReal.mp Fact.out
  rw [trackingPath_apply, nemytskijACont_apply ha]
  filter_upwards [coeFn_nemytskijSlice ha t.2 (ensembleTrajLp1 T μ hp₁ hp₁₀ F x₀ u t),
    coeFn_ensembleTrajLp1_ae hT hq hp₁ hp₁₀ hF hx₀ u t] with θ h1 h2
  rw [h1, h2]

/-- Joint product integrability of $(t, \theta) \mapsto a(t, x_u^\theta(t), \theta)$ on
$[0, T] \times \Theta$ with respect to $(\nu|_{[0, T]}) \otimes \mu$. -/
theorem integrable_uncurry_tracking (hT : 0 < T) (hq : 1 < q) (hp₁₀ : p₁ ≤ p₀)
    [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ)
    {x₀ : Θ → StateVec n} (hx₀ : InitialDataAssumption x₀ μ p₀)
    {a : ℝ → StateVec n → Θ → ℝ} (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    (u : ControlLp T k q) :
    Integrable (fun p : ℝ × Θ ↦ a p.1 (pointwiseTraj T F x₀ u p.2 p.1) p.2)
      ((ν.restrict (Icc 0 T)).prod μ) := by
  have hp₁ : 1 ≤ p₁ := ENNReal.one_le_ofReal.mp Fact.out
  obtain ⟨L, C, hFLC⟩ := fieldAssumptions_iff.mp hF
  obtain ⟨_, hx₀_mem⟩ := initialDataAssumption_iff.mp hx₀
  obtain ⟨C_lip, g_lip, g_bar_a, hC_lip, hg_lip_nn, hg_lip_mem, hg_bar_nn, hg_bar_int, hbound⟩ :=
    ae_bound_admissibleIntegrand ha
  have ha' := ha
  rw [admissibleIntegrandAssumptions_iff] at ha'
  rcases ha' with ⟨_, hp₁_gt2, _, _, ha_cont, _, _, _, _, _, _, _⟩
  let dom₀ (θ : Θ) : ℝ :=
    (‖x₀ θ‖ + C * controlCoordL1 T u) * Real.exp (L * controlCoordL1 T u)
  have hdom₀_mem : MemLp dom₀ (ENNReal.ofReal p₁) μ :=
    ((hx₀_mem.norm.add (memLp_const (C * controlCoordL1 T u))).mul_const _).mono_exponent
      (ENNReal.ofReal_le_ofReal hp₁₀)
  have hdom₀_p1 : Integrable (fun θ ↦ dom₀ θ ^ p₁) μ := by
    have h1 := (hdom₀_mem.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top)
    rw [ENNReal.toReal_ofReal (by linarith)] at h1
    refine h1.congr (Eventually.of_forall fun θ ↦ ?_)
    have hnn : 0 ≤ dom₀ θ := by
      have _ := controlCoordL1_nonneg T u
      have hC0 : 0 ≤ C := (fieldAssumptionsWith_iff.mp hFLC).2.1.le
      dsimp [dom₀]
      positivity
    dsimp only
    rw [Real.norm_of_nonneg hnn]
  have _ : ENNReal.HolderTriple (ENNReal.ofReal (conjugateExp p₁)) (ENNReal.ofReal p₁) 1 :=
    holderTriple_conj_self (by linarith : 1 < p₁)
  have hmul_int : Integrable (fun θ ↦ g_lip θ * dom₀ θ) μ :=
    memLp_one_iff_integrable.mp (hg_lip_mem.smul hdom₀_mem : MemLp _ 1 μ)
  let dom (θ : Θ) : ℝ := C_lip * dom₀ θ ^ p₁ + 2 * (g_lip θ * dom₀ θ) + g_bar_a θ
  have hdom_int : Integrable dom μ :=
    ((hdom₀_p1.const_mul C_lip).add (hmul_int.const_mul 2)).add hg_bar_int
  refine integrable_uncurry_of_continuousOn_of_bound (μ := μ)
    (f := fun t θ ↦ a t (pointwiseTraj T F x₀ u θ t) θ)
    (fun t ht ↦ (Lp.aestronglyMeasurable
      (trackingPath T μ p₀ p₁ hp₁₀ F x₀ a u ⟨t, ht⟩)).congr
      (coeFn_trackingPath_ae hT hq hp₁₀ hF hx₀ ha u ⟨t, ht⟩)) ?_ ⟨dom, hdom_int, ?_⟩
  · filter_upwards [ha_cont, hFLC.ae_goodFieldParam] with θ hθ_a hθ_F
    have htraj_cont : Continuous (fun t : Icc (0 : ℝ) T ↦ pointwiseTraj T F x₀ u θ t.1) :=
      continuousOn_iff_continuous_domRestrict.mp (continuousOn_pointwiseTraj hT.le x₀ hθ_F hq u)
    exact continuousOn_iff_continuous_domRestrict.mpr
      (hθ_a.comp (continuous_id.prodMk htraj_cont))
  · filter_upwards [hbound, ae_norm_pointwiseTraj_le hT.le x₀ hFLC hq, hg_lip_nn]
      with θ hθ htraj hg_nn t ht
    have hle := htraj u t ht
    have ha_le := hθ t ht (pointwiseTraj T F x₀ u θ t)
    have hrpow : ‖pointwiseTraj T F x₀ u θ t‖ ^ p₁ ≤ dom₀ θ ^ p₁ :=
      Real.rpow_le_rpow (norm_nonneg _) hle (by linarith)
    have hlin : g_lip θ * ‖pointwiseTraj T F x₀ u θ t‖ ≤ g_lip θ * dom₀ θ :=
      mul_le_mul_of_nonneg_left hle hg_nn
    rw [Real.norm_eq_abs]
    dsimp [dom]
    nlinarith [ha_le, hrpow, hlin, hC_lip]

/-- Pointwise $\mu$-a.e. identity $\mathcal{J}_u(\theta) = \int_{[0, T]} a(t, x_u^\theta(t),
\theta)\,d\nu(t)$ (`\label{lem:Bochner_integr}`, `main.tex:591-597`). -/
theorem coeFn_trackingTerm_ae (hT : 0 < T) (hq : 1 < q) (hp₁₀ : p₁ ≤ p₀)
    [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ)
    {x₀ : Θ → StateVec n} (hx₀ : InitialDataAssumption x₀ μ p₀)
    {a : ℝ → StateVec n → Θ → ℝ} (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    (u : ControlLp T k q) :
    (trackingTerm T μ ν p₀ p₁ hp₁₀ F x₀ a u : Θ → ℝ) =ᵐ[μ]
      fun θ ↦ ∫ t in Icc 0 T, a t (pointwiseTraj T F x₀ u θ t) θ ∂ν := by
  rw [trackingTerm_def]
  exact coeFn_radonIntegralCLM_Lp_ae (trackingPath T μ p₀ p₁ hp₁₀ F x₀ a u)
    (integrable_uncurry_tracking hT hq hp₁₀ hF hx₀ ha u)
    fun t ht ↦ coeFn_trackingPath_ae hT hq hp₁₀ hF hx₀ ha u ⟨t, ht⟩

/-- Uniform $\mu$-a.e. lower bound $\mathcal{J}_u \ge c_a\,\nu([0, T])$ when $a(t, x, \theta) \ge
c_a$ on $[0, T]$ (`main.tex:726`, `\label{ass:risk_ingred}`). -/
theorem ae_le_trackingTerm_of_lowerBound (hT : 0 < T) (hq : 1 < q) (hp₁₀ : p₁ ≤ p₀)
    [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ)
    {x₀ : Θ → StateVec n} (hx₀ : InitialDataAssumption x₀ μ p₀)
    {a : ℝ → StateVec n → Θ → ℝ} (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    {c_a : ℝ} (hc_a : ∀ᵐ θ ∂μ, ∀ t ∈ Icc 0 T, ∀ x : StateVec n, c_a ≤ a t x θ)
    (u : ControlLp T k q) :
    (constL1 μ (c_a * ν.real (Icc 0 T)) : Θ → ℝ) ≤ᵐ[μ]
      (trackingTerm T μ ν p₀ p₁ hp₁₀ F x₀ a u : Θ → ℝ) := by
  have hf_int := integrable_uncurry_tracking (ν := ν) hT hq hp₁₀ hF hx₀ ha u
  filter_upwards [coeFn_constL1 μ (c_a * ν.real (Icc 0 T)),
    coeFn_trackingTerm_ae (ν := ν) hT hq hp₁₀ hF hx₀ ha u, hc_a, hf_int.prod_left_ae]
    with θ hc hJ hca hθ_int
  rw [hc, Function.const_apply, hJ]
  have hconst : ∫ _ in Icc 0 T, c_a ∂ν = c_a * ν.real (Icc 0 T) := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [← hconst]
  exact integral_mono_ae (integrableOn_const (measure_lt_top ν (Icc 0 T)).ne) hθ_int
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hca t ht _)

/-- Complete continuity (weak-to-strong sequential continuity) of $u \mapsto \mathcal{J}_u \in
L^1_\mu(\Theta, \mathbb{R})$ (`\label{prop:continuity_tracking}`, `\label{eq:J_strong_conv}`). -/
theorem tendsto_trackingTerm_of_weakTendsto (hT : 0 < T) (hq : 1 < q) (hp₁₀ : p₁ ≤ p₀)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ)
    {x₀ : Θ → StateVec n} (hx₀ : InitialDataAssumption x₀ μ p₀)
    {a : ℝ → StateVec n → Θ → ℝ} (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    {uSeq : ℕ → ControlLp T k q} {uInf : ControlLp T k q} (hw : WeakTendsto uSeq uInf) :
    Tendsto (fun m ↦ trackingTerm T μ ν p₀ p₁ hp₁₀ F x₀ a (uSeq m)) atTop
      (𝓝 (trackingTerm T μ ν p₀ p₁ hp₁₀ F x₀ a uInf)) := by
  have hp₁ : 1 ≤ p₁ := ENNReal.one_le_ofReal.mp Fact.out
  have htraj := tendsto_ensembleTrajLp1_of_weakTendsto hT hq hp₁ hp₁₀ hF hx₀ hw
  have hpath : Tendsto (fun m ↦ trackingPath T μ p₀ p₁ hp₁₀ F x₀ a (uSeq m)) atTop
      (𝓝 (trackingPath T μ p₀ p₁ hp₁₀ F x₀ a uInf)) :=
    ((continuous_nemytskijACont ha).tendsto _).comp htraj
  simpa only [trackingTerm_def, Function.comp_def] using
    ((radonIntegralCLM (E := Lp ℝ 1 μ) T ν).continuous.tendsto _).comp hpath

end TrackingProps

/-! ### 3. Running Control Cost $\rho$: Integrability, Bounds, Continuity, and Weak LSC -/

section RunningCost

private theorem aestronglyMeasurable_caratheodory_ae {α X E : Type*} [MeasurableSpace α]
    [TopologicalSpace X] [NormedAddCommGroup E] {μ : Measure α} (G : α → X → E)
    (hmeas : ∀ x : X, AEStronglyMeasurable (fun t ↦ G t x) μ)
    (hcont : ∀ᵐ t ∂μ, Continuous (G t))
    {u : α → X} (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun t ↦ G t (u t)) μ := by
  let u₀ := hu.mk u
  have hu₀_sm : StronglyMeasurable u₀ := hu.stronglyMeasurable_mk
  have happrox_meas : ∀ m : ℕ, AEStronglyMeasurable (fun t ↦ G t (hu₀_sm.approx m t)) μ := by
    intro m
    let s := hu₀_sm.approx m
    have hsum : (fun t ↦ G t (s t)) =
        fun t ↦ ∑ v ∈ s.range, (s ⁻¹' {v}).indicator (fun τ ↦ G τ v) t := by
      ext t
      rw [Finset.sum_eq_single (s t)]
      · simp
      · intro v _ hv
        simp [Set.indicator_of_notMem, hv.symm]
      · intro hmem
        exact absurd (s.mem_range_self t) hmem
    rw [hsum]
    exact Finset.aestronglyMeasurable_fun_sum _ fun v _ ↦
      (hmeas v).indicator (s.measurableSet_fiber v)
  have happrox_lim : ∀ᵐ t ∂μ,
      Tendsto (fun m ↦ G t (hu₀_sm.approx m t)) atTop (𝓝 (G t (u₀ t))) := by
    filter_upwards [hcont] with t ht
    exact (ht.tendsto (u₀ t)).comp (hu₀_sm.tendsto_approx t)
  exact (aestronglyMeasurable_of_tendsto_ae atTop happrox_meas happrox_lim).congr
    (hu.ae_eq_mk.mono fun t ht ↦ congrArg (G t) ht.symm)

/-- For every $u \in L^q([0, T], \mathbb{R}^k)$, the running cost integrand $t \mapsto f(t, u(t))$
is integrable on $[0, T]$ (`\label{ass:running_cost}`). -/
theorem integrable_runningCost_integrand {k : ℕ} {T q : ℝ}
    {f : ℝ → ControlVec k → ℝ} (hf : ControlCostAssumptions T q f) (u : ControlLp T k q) :
    Integrable (fun t ↦ f t (u t)) (timeMeasure T) := by
  rw [controlCostAssumptions_iff] at hf
  rcases hf with ⟨hq, hf_meas, hf_cont,
    ⟨gMinus, C', hC', hg_nn, hg_int, hlow⟩, _, ⟨C'', h, hC'', hh_nn, hh_int, hupp⟩⟩
  have hmeas : AEStronglyMeasurable (fun t ↦ f t (u t)) (timeMeasure T) :=
    aestronglyMeasurable_caratheodory_ae f hf_meas
      (hf_cont.mono fun _ ht ↦ ht.1) (Lp.aestronglyMeasurable u)
  have hu_rpow : Integrable (fun t ↦ ‖u t‖ ^ q) (timeMeasure T) := by
    have h1 := (Lp.memLp u).integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal (by linarith)] at h1
  refine ((hg_int.add hh_int).add (hu_rpow.const_mul C'')).mono' hmeas ?_
  filter_upwards [hg_nn, hh_nn, hlow, hupp] with t hg0 hh0 h1 h2
  have h1' := h1 (u t)
  have h2' := h2 (u t)
  have hrpow0 : 0 ≤ ‖u t‖ ^ q := Real.rpow_nonneg (norm_nonneg _) _
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [hg0, hh0, h1', mul_nonneg hC'.le hrpow0, mul_nonneg hC''.le hrpow0]
  · linarith [hg0, hh0, h2', mul_nonneg hC'.le hrpow0, mul_nonneg hC''.le hrpow0]

/-- Lower coercivity bound $C' \|u\|_{L^q}^q - \int_{[0, T]} g^-(t)\,dt \le \rho(u)$
(`\label{eq:growth_f}`, `\label{eq:estimate_exist_1}`). -/
theorem runningCost_lower_bound {k : ℕ} {T q : ℝ}
    {f : ℝ → ControlVec k → ℝ} (hf : ControlCostAssumptions T q f) :
    ∃ (gMinus : ℝ → ℝ) (C' : ℝ), 0 < C' ∧ (∀ᵐ t ∂timeMeasure T, 0 ≤ gMinus t) ∧
      Integrable gMinus (timeMeasure T) ∧
      ∀ u : ControlLp T k q,
        C' * ‖u‖ ^ q - ∫ t, gMinus t ∂timeMeasure T ≤ runningCost T q f u := by
  have hf' := hf
  rw [controlCostAssumptions_iff] at hf'
  rcases hf' with ⟨hq, _, _, ⟨gMinus, C', hC', hg_nn, hg_int, hlow⟩, _, _⟩
  refine ⟨gMinus, C', hC', hg_nn, hg_int, fun u ↦ ?_⟩
  have hu_rpow_int : Integrable (fun t ↦ ‖u t‖ ^ q) (timeMeasure T) := by
    have h1 := (Lp.memLp u).integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal (by linarith)] at h1
  have hu_norm_eq : ∫ t, ‖u t‖ ^ q ∂timeMeasure T = ‖u‖ ^ q := by
    have h1 := Lp.integral_norm_rpow_eq_norm_rpow (m := timeMeasure T)
      (by simp; linarith) ENNReal.ofReal_ne_top u
    rwa [ENNReal.toReal_ofReal (by linarith)] at h1
  rw [runningCost_apply, ← hu_norm_eq, ← integral_const_mul,
    ← integral_sub (hu_rpow_int.const_mul _) hg_int]
  exact integral_mono_ae ((hu_rpow_int.const_mul _).sub hg_int)
    (integrable_runningCost_integrand hf u) (hlow.mono fun t ht ↦ ht (u t))

/-- Upper polynomial growth bound $\rho(u) \le \int_{[0, T]} h(t)\,dt + C'' \|u\|_{L^q}^q$. -/
theorem runningCost_upper_bound {k : ℕ} {T q : ℝ}
    {f : ℝ → ControlVec k → ℝ} (hf : ControlCostAssumptions T q f) :
    ∃ (C'' : ℝ) (h : ℝ → ℝ), 0 < C'' ∧ (∀ᵐ t ∂timeMeasure T, 0 ≤ h t) ∧
      Integrable h (timeMeasure T) ∧
      ∀ u : ControlLp T k q,
        runningCost T q f u ≤ ∫ t, h t ∂timeMeasure T + C'' * ‖u‖ ^ q := by
  have hf' := hf
  rw [controlCostAssumptions_iff] at hf'
  rcases hf' with ⟨hq, _, _, _, _, ⟨C'', h, hC'', hh_nn, hh_int, hupp⟩⟩
  refine ⟨C'', h, hC'', hh_nn, hh_int, fun u ↦ ?_⟩
  have hu_rpow_int : Integrable (fun t ↦ ‖u t‖ ^ q) (timeMeasure T) := by
    have h1 := (Lp.memLp u).integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal (by linarith)] at h1
  have hu_norm_eq : ∫ t, ‖u t‖ ^ q ∂timeMeasure T = ‖u‖ ^ q := by
    have h1 := Lp.integral_norm_rpow_eq_norm_rpow (m := timeMeasure T)
      (by simp; linarith) ENNReal.ofReal_ne_top u
    rwa [ENNReal.toReal_ofReal (by linarith)] at h1
  rw [runningCost_apply, ← hu_norm_eq, ← integral_const_mul, ← integral_add hh_int
    (hu_rpow_int.const_mul _)]
  exact integral_mono_ae (integrable_runningCost_integrand hf u)
    (hh_int.add (hu_rpow_int.const_mul _)) (hupp.mono fun t ht ↦ ht (u t))

/-- Convexity of $\rho : L^q([0, T], \mathbb{R}^k) \to \mathbb{R}$ (`main.tex:696`). -/
theorem convexOn_runningCost {k : ℕ} {T q : ℝ}
    {f : ℝ → ControlVec k → ℝ} (hf : ControlCostAssumptions T q f) :
    ConvexOn ℝ univ (runningCost T q f) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  have hf_cont := (controlCostAssumptions_iff.mp hf).2.2.1
  have hi12 := integrable_runningCost_integrand hf (a • u₁ + b • u₂)
  have hi1 := integrable_runningCost_integrand hf u₁
  have hi2 := integrable_runningCost_integrand hf u₂
  simp only [runningCost_apply, smul_eq_mul]
  rw [← integral_const_mul a, ← integral_const_mul b, ← integral_add (hi1.const_mul a)
    (hi2.const_mul b)]
  refine integral_mono_ae hi12 ((hi1.const_mul a).add (hi2.const_mul b)) ?_
  filter_upwards [hf_cont, Lp.coeFn_add (a • u₁) (b • u₂), Lp.coeFn_smul a u₁,
    Lp.coeFn_smul b u₂] with t ⟨_, hconv⟩ hadd hs1 hs2
  rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply]
  exact hconv.2 trivial trivial ha hb hab

/-- Norm continuity of $\rho : L^q([0, T], \mathbb{R}^k) \to \mathbb{R}$ (`main.tex:696`). -/
theorem continuous_runningCost {k : ℕ} {T q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    {f : ℝ → ControlVec k → ℝ} (hf : ControlCostAssumptions T q f) :
    Continuous (runningCost T q f) := by
  have hq : 1 < q := (controlCostAssumptions_iff.mp hf).1
  obtain ⟨C'', h, hC'', _, _, hupp⟩ := runningCost_upper_bound hf
  have hbdd : (𝓝 (0 : ControlLp T k q)).IsBoundedUnder (· ≤ ·) (runningCost T q f) := by
    refine ⟨∫ t, h t ∂timeMeasure T + C'', eventually_map.mpr ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ControlLp T k q) zero_lt_one] with u hu
    rw [mem_ball_zero_iff] at hu
    have hrpow : ‖u‖ ^ q ≤ 1 := Real.rpow_le_one (norm_nonneg u) hu.le (by linarith)
    exact (hupp u).trans (by nlinarith [hrpow, hC''])
  have hiff := ((convexOn_runningCost hf).continuousOn_tfae isOpen_univ univ_nonempty).out 4 2
  exact continuousOn_univ.mp (hiff.mp ⟨0, trivial, hbdd⟩)

private lemma isBoundedUnder_ge_runningCost {k : ℕ} {T q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    {f : ℝ → ControlVec k → ℝ} (hf : ControlCostAssumptions T q f)
    (uSeq : ℕ → ControlLp T k q) :
    atTop.IsBoundedUnder (· ≥ ·) (fun m ↦ runningCost T q f (uSeq m)) := by
  have hq : 1 < q := (controlCostAssumptions_iff.mp hf).1
  obtain ⟨gMinus, C', hC', _, _, hlow⟩ := runningCost_lower_bound hf
  refine ⟨- ∫ t, gMinus t ∂timeMeasure T, eventually_map.mpr (Eventually.of_forall fun m ↦ ?_)⟩
  have hnn : 0 ≤ C' * ‖uSeq m‖ ^ q := mul_nonneg hC'.le (Real.rpow_nonneg (norm_nonneg _) _)
  linarith [hlow (uSeq m)]

/-- Weak sequential lower semicontinuity of the running control cost $\rho$
(`\label{eq:lsc_running}`, `main.tex:763-768`) via Mazur's lemma on convex norm-closed sublevel
sets. -/
theorem weak_lsc_runningCost {k : ℕ} {T q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    {f : ℝ → ControlVec k → ℝ} (hf : ControlCostAssumptions T q f)
    {uSeq : ℕ → ControlLp T k q} {uInf : ControlLp T k q} (hw : WeakTendsto uSeq uInf) :
    runningCost T q f uInf ≤ liminf (fun m ↦ runningCost T q f (uSeq m)) atTop := by
  have hq : 1 < q := (controlCostAssumptions_iff.mp hf).1
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp
    (weakTendsto_iff.mp hw).isBounded_range_of_toWeakSpace
  obtain ⟨C'', h, hC'', _, _, hupp⟩ := runningCost_upper_bound hf
  have hcobdd : atTop.IsCoboundedUnder (· ≥ ·) (fun m ↦ runningCost T q f (uSeq m)) := by
    have hbdd_le : atTop.IsBoundedUnder (· ≤ ·) (fun m ↦ runningCost T q f (uSeq m)) := by
      refine ⟨∫ t, h t ∂timeMeasure T + C'' * (max R 0) ^ q,
        eventually_map.mpr (Eventually.of_forall fun m ↦ ?_)⟩
      have hnorm : ‖uSeq m‖ ≤ max R 0 := (hR _ (mem_range_self m)).trans (le_max_left _ _)
      have hrpow : ‖uSeq m‖ ^ q ≤ (max R 0) ^ q :=
        Real.rpow_le_rpow (norm_nonneg _) hnorm (by linarith)
      exact (hupp (uSeq m)).trans (by nlinarith [hrpow, hC''])
    exact hbdd_le.isCobounded_flip
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set L := liminf (fun m ↦ runningCost T q f (uSeq m)) atTop
  have hfreq : ∃ᶠ m in atTop, runningCost T q f (uSeq m) < L + ε :=
    frequently_lt_of_liminf_lt hcobdd (lt_add_of_pos_right L hε)
  obtain ⟨σ, hσ_mono, hσ_lt⟩ := extraction_of_frequently_atTop hfreq
  have hw_sub : Tendsto (fun j ↦ toWeakSpace ℝ (ControlLp T k q) (uSeq (σ j))) atTop
      (𝓝 (toWeakSpace ℝ (ControlLp T k q) uInf)) :=
    (weakTendsto_iff.mp hw).comp hσ_mono.tendsto_atTop
  have hconv : Convex ℝ {u : ControlLp T k q | runningCost T q f u ≤ L + ε} := by
    simpa using (convexOn_runningCost hf).convex_le (L + ε)
  have hclosed : IsClosed {u : ControlLp T k q | runningCost T q f u ≤ L + ε} :=
    isClosed_Iic.preimage (continuous_runningCost hf)
  exact Convex.mem_of_tendsto_weak hconv hclosed (fun j ↦ (hσ_lt j).le) hw_sub

end RunningCost

/-! ### 4. Existence of Optimal Controls (Theorem 4.1, `\label{thm:Existence}`) -/

section Existence

/-- Existence of an optimal control $u^\star \in \mathcal{U}$ minimizing the risk-averse ensemble
objective $\mathcal{I}(u) = \mathcal{R}(\mathcal{J}_u) + \alpha \rho(u)$ over any nonempty weakly
closed admissible set $\mathcal{U} \subseteq L^q([0, T], \mathbb{R}^k)$ (`\label{thm:Existence}`,
`main.tex:710-771`). -/
theorem exists_minimizer_ensembleObjective {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ}
    [IsProbabilityMeasure μ] {ν : Measure ℝ} [IsFiniteMeasure ν] {n k : ℕ} {T q p₀ p₁ : ℝ}
    (hT : 0 < T) (hq : 1 < q) (hp₁₀ : p₁ ≤ p₀)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ)
    {x₀ : Θ → StateVec n} (hx₀ : InitialDataAssumption x₀ μ p₀)
    {a : ℝ → StateVec n → Θ → ℝ} (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    {R : Lp ℝ 1 μ → EReal} (hR : RiskMeasureAssumptions μ R)
    {f : ℝ → ControlVec k → ℝ} (hf : ControlCostAssumptions T q f)
    {α : ℝ} (hα : 0 < α) {U : Set (ControlLp T k q)} (hUne : U.Nonempty)
    (hU : IsWeaklyClosed U) :
    ∃ uStar ∈ U, ∀ u ∈ U,
      ensembleObjective T q μ R (trackingTerm T μ ν p₀ p₁ hp₁₀ F x₀ a) f α uStar ≤
        ensembleObjective T q μ R (trackingTerm T μ ν p₀ p₁ hp₁₀ F x₀ a) f α u := by
  let J : ControlLp T k q → Lp ℝ 1 μ := trackingTerm T μ ν p₀ p₁ hp₁₀ F x₀ a
  let I : ControlLp T k q → EReal := ensembleObjective T q μ R J f α
  by_cases htop : ∀ u ∈ U, I u = ⊤
  · obtain ⟨u₀, hu₀⟩ := hUne
    exact ⟨u₀, hu₀, fun u hu ↦ show I u₀ ≤ I u from by rw [htop u hu]; exact le_top⟩
  push Not at htop
  obtain ⟨u₀, hu₀, hu₀_ne⟩ := htop
  have hR' := hR
  rw [riskMeasureAssumptions_iff] at hR'
  rcases hR' with ⟨hR_nbot, _, _, hR_mono, hR_const, hR_lsc, _⟩
  have ha' := ha
  rw [admissibleIntegrandAssumptions_iff] at ha'
  obtain ⟨c_a, hc_a⟩ := ha'.2.2.2.1
  let Wc := constL1 μ (c_a * ν.real (Icc 0 T))
  have hWc_fin : R Wc ≠ ⊤ ∧ R Wc ≠ ⊥ := ⟨(hR_const _).ne, hR_nbot Wc⟩
  set r₀ : ℝ := (R Wc).toReal
  have hr₀_eq : (r₀ : EReal) = R Wc := EReal.coe_toReal hWc_fin.1 hWc_fin.2
  have hr₀_le (u : ControlLp T k q) : (r₀ : EReal) ≤ R (J u) :=
    hr₀_eq ▸ hR_mono (J u) Wc (ae_le_trackingTerm_of_lowerBound hT hq hp₁₀ hF hx₀ ha hc_a u)
  obtain ⟨gMinus, C', hC', _, _, hlow⟩ := runningCost_lower_bound hf
  let G : ℝ := ∫ t, gMinus t ∂timeMeasure T
  have hI_nbot (u : ControlLp T k q) : I u ≠ ⊥ := by
    simp only [I, ensembleObjective_apply]
    exact EReal.add_ne_bot_iff.mpr ⟨hR_nbot (J u), EReal.coe_ne_bot _⟩
  have hI_lower (u : ControlLp T k q) :
      ((r₀ + α * (C' * ‖u‖ ^ q - G) : ℝ) : EReal) ≤ I u := by
    simp only [I, ensembleObjective_apply]
    rw [EReal.coe_add]
    exact add_le_add (hr₀_le u)
      (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left (hlow u) hα.le))
  have hI_lower_const (u : ControlLp T k q) : ((r₀ - α * G : ℝ) : EReal) ≤ I u := by
    refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (hI_lower u)
    have hnn : 0 ≤ α * C' * ‖u‖ ^ q :=
      mul_nonneg (mul_nonneg hα.le hC'.le) (Real.rpow_nonneg (norm_nonneg u) q)
    linarith
  set mInf : EReal := sInf (I '' U)
  have hmInf_le : mInf ≤ I u₀ := sInf_le (mem_image_of_mem I hu₀)
  have hmInf_ge : ((r₀ - α * G : ℝ) : EReal) ≤ mInf := by
    refine le_sInf ?_
    rintro _ ⟨u, _, rfl⟩
    exact hI_lower_const u
  have hmInf_ne_top : mInf ≠ ⊤ := ne_top_of_le_ne_top hu₀_ne hmInf_le
  have hmInf_ne_bot : mInf ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hmInf_ge
  set m₀ : ℝ := mInf.toReal
  have hm₀_eq : (m₀ : EReal) = mInf := EReal.coe_toReal hmInf_ne_top hmInf_ne_bot
  have hseq_ex (m : ℕ) : ∃ u ∈ U, I u < ((m₀ + 1 / ((m : ℝ) + 1) : ℝ) : EReal) := by
    have hlt : mInf < ((m₀ + 1 / ((m : ℝ) + 1) : ℝ) : EReal) := by
      rw [← hm₀_eq, EReal.coe_lt_coe_iff]
      linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
    obtain ⟨_, ⟨u, hu, rfl⟩, hIu⟩ := sInf_lt_iff.mp hlt
    exact ⟨u, hu, hIu⟩
  choose uSeq huSeqU huSeq_lt using hseq_ex
  let rad : ℝ := (max ((m₀ + 1 - r₀ + α * G) / (α * C')) 0) ^ (1 / q)
  have huSeq_ball (m : ℕ) : uSeq m ∈ closedBall (0 : ControlLp T k q) rad := by
    rw [mem_closedBall_zero_iff]
    have hI_le1 : I (uSeq m) ≤ ((m₀ + 1 : ℝ) : EReal) := by
      refine (huSeq_lt m).le.trans (EReal.coe_le_coe_iff.mpr ?_)
      have h1 : 1 / ((m : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith
    have hreal : r₀ + α * (C' * ‖uSeq m‖ ^ q - G) ≤ m₀ + 1 :=
      EReal.coe_le_coe_iff.mp ((hI_lower (uSeq m)).trans hI_le1)
    have hpow_le : ‖uSeq m‖ ^ q ≤ max ((m₀ + 1 - r₀ + α * G) / (α * C')) 0 := by
      refine le_trans ?_ (le_max_left _ 0)
      rw [le_div_iff₀ (mul_pos hα hC')]
      linarith
    have hq0 : 0 < q := by linarith
    calc ‖uSeq m‖ = (‖uSeq m‖ ^ q) ^ (1 / q) := by
          rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hq0.ne']
      _ ≤ rad := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow_le (by positivity)
  have hsurj : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (ControlLp T k q)) :=
    MeasureTheory.Lp.surjective_inclusionInDoubleDual
      (ENNReal.one_lt_ofReal.mpr hq) ENNReal.ofReal_ne_top
  have hcomp : IsSeqCompact (toWeakSpace ℝ (ControlLp T k q) '' closedBall 0 rad) :=
    TauCeti.isCompact_toWeakSpace_iff_isSeqCompact.mp
      (TauCeti.isCompact_toWeakSpace_closedBall hsurj 0 rad)
  obtain ⟨_, ⟨uStar, _, rfl⟩, σ, hσ_mono, hw_sub⟩ :=
    hcomp (fun m ↦ mem_image_of_mem (toWeakSpace ℝ (ControlLp T k q)) (huSeq_ball m))
  have hw_star : WeakTendsto (fun j ↦ uSeq (σ j)) uStar := weakTendsto_iff.mpr hw_sub
  have huStarU : uStar ∈ U := hU.mem_of_weakTendsto (fun j ↦ huSeqU (σ j)) hw_star
  have hJ_tend : Tendsto (fun j ↦ J (uSeq (σ j))) atTop (𝓝 (J uStar)) :=
    tendsto_trackingTerm_of_weakTendsto hT hq hp₁₀ hF hx₀ ha hw_star
  have hrho_lsc : runningCost T q f uStar ≤
      liminf (fun j ↦ runningCost T q f (uSeq (σ j))) atTop :=
    weak_lsc_runningCost hf hw_star
  have hR_fin : R (J uStar) < ⊤ := by
    by_contra! hnot
    have htop_R : R (J uStar) = ⊤ := top_le_iff.mp hnot
    let y : ℝ := m₀ + 1 - α * (runningCost T q f uStar - 1)
    have hev_R : ∀ᶠ j in atTop, (y : EReal) < R (J (uSeq (σ j))) :=
      hJ_tend.eventually (hR_lsc (J uStar) (y : EReal)
        (show (y : EReal) < R (J uStar) from by rw [htop_R]; exact EReal.coe_lt_top y))
    have hev_rho : ∀ᶠ j in atTop,
        runningCost T q f uStar - 1 < runningCost T q f (uSeq (σ j)) :=
      eventually_lt_of_lt_liminf (sub_one_lt _ |>.trans_le hrho_lsc)
        (isBoundedUnder_ge_runningCost hf _)
    obtain ⟨j, hjR, hjrho⟩ := (hev_R.and hev_rho).exists
    have hlt1 : ((m₀ + 1 : ℝ) : EReal) < I (uSeq (σ j)) := by
      have hsum : m₀ + 1 < y + α * runningCost T q f (uSeq (σ j)) := by
        dsimp [y]
        nlinarith
      calc ((m₀ + 1 : ℝ) : EReal)
        _ < ((y + α * runningCost T q f (uSeq (σ j)) : ℝ) : EReal) :=
            EReal.coe_lt_coe_iff.mpr hsum
        _ = (y : EReal) + ((α * runningCost T q f (uSeq (σ j)) : ℝ) : EReal) :=
            EReal.coe_add _ _
        _ ≤ R (J (uSeq (σ j))) + ((α * runningCost T q f (uSeq (σ j)) : ℝ) : EReal) := by
            gcongr
        _ = I (uSeq (σ j)) := by simp only [I, ensembleObjective_apply]
    have hle1 : I (uSeq (σ j)) ≤ ((m₀ + 1 : ℝ) : EReal) :=
      (huSeq_lt (σ j)).le.trans (EReal.coe_le_coe_iff.mpr (by
        have h1 : 1 / ((σ j : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        linarith))
    exact hlt1.not_ge hle1
  set rStar : ℝ := (R (J uStar)).toReal
  have hrStar_eq : (rStar : EReal) = R (J uStar) :=
    EReal.coe_toReal hR_fin.ne (hR_nbot (J uStar))
  have hI_le_m0 : I uStar ≤ mInf := by
    rw [← hm₀_eq]
    simp only [I, ensembleObjective_apply]
    rw [← hrStar_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev_R : ∀ᶠ j in atTop, ((rStar - ε / 3 : ℝ) : EReal) < R (J (uSeq (σ j))) :=
      hJ_tend.eventually (hR_lsc (J uStar) ((rStar - ε / 3 : ℝ) : EReal)
        (show ((rStar - ε / 3 : ℝ) : EReal) < R (J uStar) from by
          rw [← hrStar_eq, EReal.coe_lt_coe_iff]; linarith))
    have hev_rho : ∀ᶠ j in atTop,
        runningCost T q f uStar - (ε / 3) / α < runningCost T q f (uSeq (σ j)) :=
      eventually_lt_of_lt_liminf
        ((sub_lt_self _ (div_pos (by linarith) hα)).trans_le hrho_lsc)
        (isBoundedUnder_ge_runningCost hf _)
    have hev_idx : ∀ᶠ j in atTop, 1 / ((σ j : ℝ) + 1) < ε / 3 := by
      have hdiv : Tendsto (fun j ↦ (1 : ℝ) / ((σ j : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ_mono.tendsto_atTop
      exact hdiv.eventually (gt_mem_nhds (by linarith))
    obtain ⟨j, hjR, hjrho, hjidx⟩ := (hev_R.and (hev_rho.and hev_idx)).exists
    have hR_real_lt : (rStar - ε / 3 : ℝ) + α * runningCost T q f (uSeq (σ j)) < m₀ + ε / 3 := by
      have h1 : (((rStar - ε / 3) + α * runningCost T q f (uSeq (σ j)) : ℝ) : EReal) <
          I (uSeq (σ j)) := by
        rw [EReal.coe_add]
        have heq_I : I (uSeq (σ j)) = R (J (uSeq (σ j))) +
            ((α * runningCost T q f (uSeq (σ j)) : ℝ) : EReal) :=
          ensembleObjective_apply T q μ R J f α (uSeq (σ j))
        rw [heq_I]
        exact EReal.add_lt_add_right_coe hjR _
      have h2 : I (uSeq (σ j)) < ((m₀ + ε / 3 : ℝ) : EReal) :=
        (huSeq_lt (σ j)).trans (EReal.coe_lt_coe_iff.mpr (by linarith))
      exact EReal.coe_lt_coe_iff.mp (h1.trans h2)
    have halpha : α * (runningCost T q f uStar - (ε / 3) / α) <
        α * runningCost T q f (uSeq (σ j)) :=
      mul_lt_mul_of_pos_left hjrho hα
    have hcancel : α * ((ε / 3) / α) = ε / 3 := mul_div_cancel₀ (ε / 3) hα.ne'
    nlinarith
  exact ⟨uStar, huStarU, fun u hu ↦ hI_le_m0.trans (sInf_le (mem_image_of_mem I hu))⟩

end Existence

end Papers.arxiv_2605_02791
