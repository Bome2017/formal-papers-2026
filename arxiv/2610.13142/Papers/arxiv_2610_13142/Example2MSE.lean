module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiaki Inoue, Michel Mandjes, Liron
   Ravner, "Structure-Aware Online Optimization of the Age of Information with Unknown System
   Statistics", arXiv:2610.13142 (v1), https://arxiv.org/abs/2610.13142. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_13142.Example2
public import Papers.arxiv_2610_13142.Example2Mixing

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi

/-!
# Example 2 (Part II): Lemma 8 ($O(1/n)$ Z-Estimator MSE and Conditional Filtration Bound)

This module formalizes Lemma 8 of Example 2 ($M+M/GI/1$ queue with
unknown background Poisson arrival rate $\lambda_{\mathrm{bg}}$) under standard Lean axioms:

* **Uniform sojourn-time curvature lower bound**: uniform positivity of the second moment
  $\mathbb{E}[D^2 e^{-(\lambda + x)D}] \ge m_0 > 0$ across $\lambda \in [\lambda_{\min},
  \lambda_{\max}]$ and $x \in (-\lambda, \lambda_{\mathrm{bg}}]$ from the idle-queue atom
  $\mathbb{P}(W = 0) = 1 - (\lambda + \lambda_{\mathrm{bg}})\mathbb{E}[H]$.
* **Concavity and slope stability of the estimating equation**: deterministic inverse-slope
  bound $|\ell - \lambda_{\mathrm{bg}}| \le c_0^{-1} |w(\ell)|$ on $[0, 1/\mathbb{E}[H] -
  \epsilon - \lambda_{\max}]$, dominating the squared error of the truncated $Z$-estimator
  `bgTruncEstimator` pointwise by the supremum over $\ell \in \Theta_\epsilon$ of the squared
  centered empirical sojourn process.
* **Lemma 8 (`bg_theta_MSE`, `bg_condExp_theta_MSE`)**: uniform $O(1/n)$ mean-squared error
  bound via `lem_D_mixing_part2` and $\mathcal{F}_k$-conditional MSE bound for
  `RegularityAssumptions`.

## Source correspondence

* `arXiv:2610.13142v1`, Section IV-B and Appendix C
  (`\begin{proof}[Proof of Lemma~\ref{lem:theta_BG}]`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped MeasureTheory ProbabilityTheory ENNReal

namespace Papers.arxiv_2610_13142

/-! ### Stability, Uniform Curvature, and Slope Lower Bound for the Z-Estimator -/

private lemma ae_nonneg_of_Iio_zero {μ : Measure ℝ} (hsupp : μ (Set.Iio 0) = 0) :
    ∀ᵐ u ∂μ, 0 ≤ u := by
  rwa [ae_iff, show {u : ℝ | ¬ (0 : ℝ) ≤ u} = Set.Iio 0 by ext u; simp]

private lemma norm_fin1_sq (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ ^ 2 = (v 0) ^ 2 := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sq_sqrt (sq_nonneg _)]

private lemma sq_mul_exp_neg_mul_le {θ u : ℝ} (hθ : 0 < θ) (hu : 0 ≤ u) :
    u ^ 2 * Real.exp (-(θ * u)) ≤ 4 / θ ^ 2 := by
  have h1 : (θ / 2) * u ≤ Real.exp ((θ / 2) * u) := by
    linarith [Real.add_one_le_exp ((θ / 2) * u)]
  have h2 : (θ / 2) * u * Real.exp (-((θ / 2) * u)) ≤ 1 := by
    calc (θ / 2) * u * Real.exp (-((θ / 2) * u))
        ≤ Real.exp ((θ / 2) * u) * Real.exp (-((θ / 2) * u)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul : u * Real.exp (-((θ / 2) * u)) ≤ 2 / θ := by
    rw [le_div_iff₀ hθ]
    have h2' := mul_le_mul_of_nonneg_left h2 (zero_le_two : (0 : ℝ) ≤ 2)
    linarith
  have hsq : (u * Real.exp (-((θ / 2) * u))) ^ 2 ≤ (2 / θ) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hu (Real.exp_pos _).le) hmul 2
  calc u ^ 2 * Real.exp (-(θ * u))
      = (u * Real.exp (-((θ / 2) * u))) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    _ ≤ (2 / θ) ^ 2 := hsq
    _ = 4 / θ ^ 2 := by ring

private lemma bg_subcrit_data {μH : Measure ℝ} (hsupp : μH (Set.Iio 0) = 0)
    {lamMin lamMax lamBg ε : ℝ} (hlamMin : 0 < lamMin) (hlamLe : lamMin ≤ lamMax)
    (hlamBg : 0 ≤ lamBg) (hε : 0 < ε) (hle : lamBg + lamMax ≤ (∫ h, h ∂μH)⁻¹ - ε) :
    0 < ∫ h, h ∂μH ∧ mg1TrafficIntensity (lamMax + lamBg) μH < 1 ∧
      0 ≤ (∫ h, h ∂μH)⁻¹ - ε - lamMax ∧ lamBg ≤ (∫ h, h ∂μH)⁻¹ - ε - lamMax := by
  have hm1_nn : 0 ≤ ∫ h, h ∂μH := integral_nonneg_of_ae (ae_nonneg_of_Iio_zero hsupp)
  have hinv_pos : 0 < (∫ h, h ∂μH)⁻¹ := by linarith
  have hm1_pos : 0 < ∫ h, h ∂μH := hm1_nn.lt_of_ne' fun h ↦ by simp [h] at hinv_pos
  have hrho : mg1TrafficIntensity (lamMax + lamBg) μH < 1 := by
    rw [mg1TrafficIntensity_def]
    have hsum : lamMax + lamBg ≤ (∫ h, h ∂μH)⁻¹ - ε := by linarith
    calc (lamMax + lamBg) * ∫ h, h ∂μH
        ≤ ((∫ h, h ∂μH)⁻¹ - ε) * ∫ h, h ∂μH := mul_le_mul_of_nonneg_right hsum hm1_pos.le
      _ = 1 - ε * ∫ h, h ∂μH := by rw [sub_mul, inv_mul_cancel₀ hm1_pos.ne']
      _ < 1 := by linarith [mul_pos hε hm1_pos]
  exact ⟨hm1_pos, hrho, by linarith, by linarith⟩

private noncomputable def bgCurvatureLB (μH : Measure ℝ) (lamMax lamBg : ℝ) : ℝ :=
  (1 - (lamMax + lamBg) * ∫ h, h ∂μH) *
    ∫ h, h ^ 2 * Real.exp (-((lamMax + lamBg) * h)) ∂μH

private lemma bgCurvatureLB_pos {μH : Measure ℝ}
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH) {lamMax lamBg : ℝ}
    (hm1 : 0 < ∫ h, h ∂μH) (hΛ : 0 ≤ lamMax + lamBg)
    (hrho : mg1TrafficIntensity (lamMax + lamBg) μH < 1) :
    0 < bgCurvatureLB μH lamMax lamBg := by
  let f : ℝ → ℝ := fun h ↦ h ^ 2 * Real.exp (-((lamMax + lamBg) * h))
  have hf_int : Integrable f μH := by
    refine hH2.integrable_sq.mono' (by fun_prop : Continuous f).aestronglyMeasurable ?_
    filter_upwards [ae_nonneg_of_Iio_zero hsupp] with h hh
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg h) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (sq_nonneg h)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hΛ hh)))
  have hf_pos : 0 < ∫ h, f h ∂μH := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun h ↦ mul_nonneg (sq_nonneg h) (Real.exp_pos _).le) hf_int]
    rw [show Function.support f = ({0} : Set ℝ)ᶜ by ext h; simp [f, (Real.exp_pos _).ne']]
    by_contra! hzero
    have hae0 : ∀ᵐ h ∂μH, h = 0 :=
      ae_iff.mpr (by simpa [Set.compl_def] using le_antisymm hzero bot_le)
    have hm0 : ∫ h, h ∂μH = 0 := (integral_congr_ae hae0).trans (integral_zero ℝ ℝ)
    linarith
  rw [mg1TrafficIntensity_def] at hrho
  exact mul_pos (sub_pos.mpr hrho) hf_pos

private lemma bgCurvatureLB_le_serviceLaplaceDeriv2 {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH) {lamMin lamMax lamBg lam θ : ℝ}
    (hlamMin : 0 < lamMin) (hlam : lam ∈ allowableInterval lamMin lamMax) (hlamBg : 0 ≤ lamBg)
    (hrho : mg1TrafficIntensity (lamMax + lamBg) μH < 1)
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ lamMax + lamBg) :
    bgCurvatureLB μH lamMax lamBg ≤
      ProbabilityTheory.serviceLaplaceDeriv2 (ProbabilityTheory.mg1SojournLaw (lam + lamBg) μH)
        θ := by
  have hlam' := mem_allowableInterval_iff.mp hlam
  have hm1_nn : 0 ≤ ∫ h, h ∂μH := integral_nonneg_of_ae (ae_nonneg_of_Iio_zero hsupp)
  have hΛ_pos : 0 < lam + lamBg := by linarith
  have hrhoΛ : mg1TrafficIntensity (lam + lamBg) μH < 1 := by
    simp only [mg1TrafficIntensity_def] at hrho ⊢
    exact (mul_le_mul_of_nonneg_right (by linarith [hlam'.2]) hm1_nn).trans_lt hrho
  let π := ProbabilityTheory.mg1StationaryWait (lam + lamBg) μH
  let ν := ProbabilityTheory.mg1SojournLaw (lam + lamBg) μH
  have _ : IsProbabilityMeasure π := ProbabilityTheory.isProbabilityMeasure_mg1StationaryWait hΛ_pos
  have _ : IsProbabilityMeasure ν := ProbabilityTheory.isProbabilityMeasure_mg1SojournLaw hΛ_pos
  let f : ℝ → ℝ := fun d ↦ d ^ 2 * Real.exp (-(θ * d))
  have hf_int_ν : Integrable f ν := by
    refine Integrable.of_bound (by fun_prop : Continuous f).aestronglyMeasurable (4 / θ ^ 2) ?_
    filter_upwards [ae_nonneg_of_Iio_zero
      (ProbabilityTheory.mg1SojournLaw_Iio_zero hsupp hΛ_pos)] with d hd
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg d) (Real.exp_pos _).le)]
    exact sq_mul_exp_neg_mul_le hθ_pos hd
  have hmap_eq : ProbabilityTheory.serviceLaplaceDeriv2 ν θ =
      ∫ p : ℝ × ℝ, f (p.1 + p.2) ∂(π.prod μH) := by
    dsimp only [ν]
    rw [ProbabilityTheory.serviceLaplaceDeriv2_apply, ProbabilityTheory.mg1SojournLaw_def]
    exact integral_map (continuous_fst.add continuous_snd).aemeasurable
      (by fun_prop : Continuous f).aestronglyMeasurable
  have hf_prod_int : Integrable (fun p : ℝ × ℝ ↦ f (p.1 + p.2)) (π.prod μH) := by
    dsimp only [ν] at hf_int_ν
    rw [ProbabilityTheory.mg1SojournLaw_def] at hf_int_ν
    exact (integrable_map_measure (by fun_prop : Continuous f).aestronglyMeasurable
      (continuous_fst.add continuous_snd).aemeasurable).mp hf_int_ν
  have hf_int_μH : Integrable f μH := by
    refine hH2.integrable_sq.mono' (by fun_prop : Continuous f).aestronglyMeasurable ?_
    filter_upwards [ae_nonneg_of_Iio_zero hsupp] with h hh
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg h) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (sq_nonneg h)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hθ_pos.le hh)))
  let ind0 : ℝ → ℝ := ({0} : Set ℝ).indicator 1
  have hind0_int : Integrable ind0 π :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_singleton 0)
  have hg_prod_int : Integrable (fun p : ℝ × ℝ ↦ ind0 p.1 * f p.2) (π.prod μH) :=
    hind0_int.mul_prod hf_int_μH
  have hg_prod_eq : ∫ p : ℝ × ℝ, ind0 p.1 * f p.2 ∂(π.prod μH) =
      π.real {0} * ∫ h, f h ∂μH := by
    rw [integral_prod_mul]
    dsimp only [ind0]
    rw [integral_indicator_one (measurableSet_singleton (0 : ℝ))]
  have hmono_prod : ∫ p : ℝ × ℝ, ind0 p.1 * f p.2 ∂(π.prod μH) ≤
      ∫ p : ℝ × ℝ, f (p.1 + p.2) ∂(π.prod μH) := by
    refine integral_mono hg_prod_int hf_prod_int fun p ↦ ?_
    by_cases hp : p.1 = 0
    · dsimp only [ind0]
      rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr hp), Pi.one_apply, one_mul, hp, zero_add]
    · dsimp only [ind0]
      rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hp), zero_mul]
      exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hpi0_eq : π.real {0} = 1 - (lam + lamBg) * ∫ h, h ∂μH := by
    rw [ProbabilityTheory.mg1StationaryWait_real_singleton_zero hsupp hΛ_pos
      (hH2.integrable one_le_two) hrhoΛ, ProbabilityTheory.mg1TrafficIntensity_def]
  have hf_μH_ge : ∫ h, h ^ 2 * Real.exp (-((lamMax + lamBg) * h)) ∂μH ≤ ∫ h, f h ∂μH := by
    have hΛM_nn : 0 ≤ lamMax + lamBg := by linarith
    have hf_max_int : Integrable (fun h ↦ h ^ 2 * Real.exp (-((lamMax + lamBg) * h))) μH := by
      refine hH2.integrable_sq.mono' (by fun_prop) ?_
      filter_upwards [ae_nonneg_of_Iio_zero hsupp] with h hh
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg h) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right (sq_nonneg h)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hΛM_nn hh)))
    refine integral_mono_ae hf_max_int hf_int_μH ?_
    filter_upwards [ae_nonneg_of_Iio_zero hsupp] with h hh
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hθ_le hh))) (sq_nonneg h)
  have hpi0_ge : 1 - (lamMax + lamBg) * ∫ h, h ∂μH ≤ π.real {0} := by
    rw [hpi0_eq]; nlinarith [hlam'.2, hm1_nn]
  have hpi0_lb_nn : 0 ≤ 1 - (lamMax + lamBg) * ∫ h, h ∂μH := by
    rw [ProbabilityTheory.mg1TrafficIntensity_def] at hrho; linarith
  have hf_max_nn : 0 ≤ ∫ h, h ^ 2 * Real.exp (-((lamMax + lamBg) * h)) ∂μH :=
    integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  rw [hmap_eq]
  calc bgCurvatureLB μH lamMax lamBg
      = (1 - (lamMax + lamBg) * ∫ h, h ∂μH) *
          ∫ h, h ^ 2 * Real.exp (-((lamMax + lamBg) * h)) ∂μH := rfl
    _ ≤ π.real {0} * ∫ h, f h ∂μH := mul_le_mul hpi0_ge hf_μH_ge hf_max_nn (by positivity)
    _ = ∫ p : ℝ × ℝ, ind0 p.1 * f p.2 ∂(π.prod μH) := hg_prod_eq.symm
    _ ≤ ∫ p : ℝ × ℝ, f (p.1 + p.2) ∂(π.prod μH) := hmono_prod

private lemma integrable_id_mg1SojournLaw {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH) {Λ : ℝ} (hΛ : 0 < Λ)
    (hrho : mg1TrafficIntensity Λ μH < 1) :
    Integrable id (ProbabilityTheory.mg1SojournLaw Λ μH) := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.mg1StationaryWait Λ μH) :=
    ProbabilityTheory.isProbabilityMeasure_mg1StationaryWait hΛ
  have hW : Integrable id (ProbabilityTheory.mg1StationaryWait Λ μH) :=
    ProbabilityTheory.integrable_id_mg1StationaryWait hsupp hΛ hH2 hrho
  have hprod : Integrable (fun p : ℝ × ℝ ↦ p.1 + p.2)
      ((ProbabilityTheory.mg1StationaryWait Λ μH).prod μH) :=
    (hW.comp_fst μH).add ((hH2.integrable one_le_two).comp_snd _)
  rw [ProbabilityTheory.mg1SojournLaw_def]
  exact (integrable_map_measure aestronglyMeasurable_id
    (continuous_fst.add continuous_snd).aemeasurable).mpr hprod

private lemma bg_slope_bound_aux {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH) {lamMin lamMax lamBg ε lam : ℝ}
    (hlamMin : 0 < lamMin) (hlam : lam ∈ allowableInterval lamMin lamMax) (hlamBg : 0 ≤ lamBg)
    (hε : 0 < ε) (hle : lamBg + lamMax ≤ (∫ h, h ∂μH)⁻¹ - ε) :
    let lamBgMax : ℝ := (∫ h, h ∂μH)⁻¹ - ε - lamMax
    let m₀ : ℝ := bgCurvatureLB μH lamMax lamBg
    let c₀ : ℝ := (1 / 2) * lamMin * m₀
    let wFun : ℝ → ℝ := fun x ↦
      1 - (lam + x) * ∫ h, h ∂μH -
        ProbabilityTheory.serviceLaplace (ProbabilityTheory.mg1SojournLaw (lam + lamBg) μH)
          (lam + x)
    (c₀ * lamBg ≤ wFun 0) ∧
      (∀ l ∈ Set.Icc 0 lamBgMax, c₀ * |l - lamBg| ≤ |wFun l|) ∧
      (wFun lamBgMax ≤ -(c₀ * (lamBgMax - lamBg))) := by
  intro lamBgMax m₀ c₀ wFun
  have hlam' := mem_allowableInterval_iff.mp hlam
  obtain ⟨hm1_pos, hrhoMax, hBgMax_nn, hlamBg_le⟩ :=
    bg_subcrit_data hsupp hlamMin (hlam'.1.trans hlam'.2) hlamBg hε hle
  have hΛ_pos : 0 < lam + lamBg := by linarith
  have hrhoΛ : mg1TrafficIntensity (lam + lamBg) μH < 1 := by
    simp only [mg1TrafficIntensity_def] at hrhoMax ⊢
    exact (mul_le_mul_of_nonneg_right (by linarith [hlam'.2]) hm1_pos.le).trans_lt hrhoMax
  let ν := ProbabilityTheory.mg1SojournLaw (lam + lamBg) μH
  have _ : IsProbabilityMeasure ν := ProbabilityTheory.isProbabilityMeasure_mg1SojournLaw hΛ_pos
  have hν_supp := ProbabilityTheory.mg1SojournLaw_Iio_zero hsupp hΛ_pos
  have hν_int := integrable_id_mg1SojournLaw hsupp hH2 hΛ_pos hrhoΛ
  have hm₀_pos : 0 < m₀ := bgCurvatureLB_pos hsupp hH2 hm1_pos (by linarith) hrhoMax
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hw_neg_lam : wFun (-lam) = 0 := by
    dsimp only [wFun]
    rw [add_neg_cancel, zero_mul, sub_zero, ProbabilityTheory.serviceLaplace_zero, sub_self]
  have hw_lamBg : wFun lamBg = 0 := by
    dsimp only [wFun]
    rw [ProbabilityTheory.serviceLaplace_apply,
      integral_exp_neg_mg1SojournLaw_totalRate hsupp (hH2.integrable one_le_two) hΛ_pos hrhoΛ]
    ring
  have hw_cont : ContinuousOn wFun (Set.Ici (-lam)) := by
    have hL_cont : ContinuousOn (fun x ↦ ProbabilityTheory.serviceLaplace ν (lam + x))
        (Set.Ici (-lam)) :=
      (ProbabilityTheory.lipschitzOnWith_serviceLaplace hν_supp hν_int).continuousOn.comp
        (continuous_const.add continuous_id).continuousOn fun x hx ↦ by
          change 0 ≤ lam + x; linarith [Set.mem_Ici.mp hx]
    exact ((continuousOn_const.sub ((continuousOn_const.add continuousOn_id).mul
      continuousOn_const))).sub hL_cont
  let wDeriv : ℝ → ℝ := fun x ↦ -(∫ h, h ∂μH) - ProbabilityTheory.serviceLaplaceDeriv1 ν (lam + x)
  have hw_deriv : ∀ x ∈ Set.Ioi (-lam), HasDerivAt wFun (wDeriv x) x := fun x hx ↦ by
    have hx' : 0 < lam + x := by linarith [Set.mem_Ioi.mp hx]
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - (lam + t) * ∫ h, h ∂μH) (-(∫ h, h ∂μH)) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ lam + t) 1 x := (hasDerivAt_id x).const_add lam
      exact ((hlin.mul_const (∫ h, h ∂μH)).const_sub 1).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ ProbabilityTheory.serviceLaplace ν (lam + t))
        (ProbabilityTheory.serviceLaplaceDeriv1 ν (lam + x)) x :=
      ((ProbabilityTheory.hasDerivAt_serviceLaplace hν_supp hx').comp x
        ((hasDerivAt_id x).const_add lam)).congr_deriv (by ring)
    exact h1.sub h2
  have hw'_deriv : ∀ x ∈ Set.Ioi (-lam),
      HasDerivAt wDeriv (-(ProbabilityTheory.serviceLaplaceDeriv2 ν (lam + x))) x := fun x hx ↦ by
    have hx' : 0 < lam + x := by linarith [Set.mem_Ioi.mp hx]
    have h2 := ((ProbabilityTheory.hasDerivAt_serviceLaplaceDeriv1 hν_supp hx').comp x
      ((hasDerivAt_id x).const_add lam)).congr_deriv (by ring)
    exact ((hasDerivAt_const x (-(∫ h, h ∂μH))).sub h2).congr_deriv (by ring)
  let q : ℝ → ℝ := fun x ↦ wFun x - (m₀ / 2) * (x + lam) * (lamBg - x)
  have hq_cont : ContinuousOn q (Set.Icc (-lam) lamBg) := by
    refine (hw_cont.mono fun x (hx : x ∈ Set.Icc (-lam) lamBg) ↦ hx.1).sub ?_
    exact (((continuous_const.mul (continuous_id.add continuous_const)).mul
      (continuous_const.sub continuous_id))).continuousOn
  have hq_neg_lam : q (-lam) = 0 := by dsimp [q]; rw [hw_neg_lam]; ring
  have hq_lamBg : q lamBg = 0 := by dsimp [q]; rw [hw_lamBg]; ring
  let qDeriv : ℝ → ℝ := fun x ↦ wDeriv x - (m₀ / 2) * (lamBg - lam - 2 * x)
  have hq_deriv : ∀ x ∈ Set.Ioi (-lam), HasDerivAt q (qDeriv x) x := fun x hx ↦ by
    have hquad : HasDerivAt (fun t : ℝ ↦ (m₀ / 2) * (t + lam) * (lamBg - t))
        ((m₀ / 2) * (lamBg - lam - 2 * x)) x := by
      have ha : HasDerivAt (fun t : ℝ ↦ t + lam) 1 x := (hasDerivAt_id x).add_const lam
      have hb : HasDerivAt (fun t : ℝ ↦ lamBg - t) (-1) x := (hasDerivAt_id x).const_sub lamBg
      exact (((ha.const_mul (m₀ / 2)).mul hb)).congr_deriv (by ring)
    exact (hw_deriv x hx).sub hquad
  have hq_conv_neg : ConvexOn ℝ (Set.Icc (-lam) lamBg) (fun x ↦ -(q x)) := by
    have hint : interior (Set.Icc (-lam) lamBg) = Set.Ioo (-lam) lamBg := interior_Icc
    refine convexOn_of_deriv2_nonneg (convex_Icc (-lam) lamBg) hq_cont.neg ?_ ?_ ?_
    · rw [hint]; exact fun x hx ↦ (hq_deriv x hx.1).neg.differentiableAt.differentiableWithinAt
    · rw [hint]
      have hderiv_eq :
          EqOn (deriv fun t ↦ -(q t)) (fun t ↦ -(qDeriv t)) (Set.Ioo (-lam) lamBg) :=
        fun x hx ↦ (hq_deriv x hx.1).neg.deriv
      intro x hx
      have hsub : HasDerivAt (fun t ↦ -(qDeriv t))
          (ProbabilityTheory.serviceLaplaceDeriv2 ν (lam + x) - m₀) x := by
        have hlin : HasDerivAt (fun t : ℝ ↦ (m₀ / 2) * (lamBg - lam - 2 * t)) (-m₀) x := by
          have := ((hasDerivAt_id x).const_mul (2 : ℝ)).const_sub (lamBg - lam)
          exact (this.const_mul (m₀ / 2)).congr_deriv (by ring)
        exact ((hw'_deriv x hx.1).sub hlin).neg.congr_deriv (by ring)
      have hdiff :=
        hsub.congr_of_eventuallyEq (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) hderiv_eq)
      exact hdiff.differentiableAt.differentiableWithinAt
    · rw [hint]
      intro x hx
      have hderiv_eq :
          EqOn (deriv fun t ↦ -(q t)) (fun t ↦ -(qDeriv t)) (Set.Ioo (-lam) lamBg) :=
        fun t ht ↦ (hq_deriv t ht.1).neg.deriv
      have hsub : HasDerivAt (fun t ↦ -(qDeriv t))
          (ProbabilityTheory.serviceLaplaceDeriv2 ν (lam + x) - m₀) x := by
        have hlin : HasDerivAt (fun t : ℝ ↦ (m₀ / 2) * (lamBg - lam - 2 * t)) (-m₀) x := by
          have := ((hasDerivAt_id x).const_mul (2 : ℝ)).const_sub (lamBg - lam)
          exact (this.const_mul (m₀ / 2)).congr_deriv (by ring)
        exact ((hw'_deriv x hx.1).sub hlin).neg.congr_deriv (by ring)
      have h2eq : deriv^[2] (fun t ↦ -(q t)) x =
          ProbabilityTheory.serviceLaplaceDeriv2 ν (lam + x) - m₀ := by
        change deriv (deriv fun t ↦ -(q t)) x = _
        exact (hsub.congr_of_eventuallyEq
          (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) hderiv_eq)).deriv
      rw [h2eq, sub_nonneg]
      exact bgCurvatureLB_le_serviceLaplaceDeriv2 hsupp hH2 hlamMin hlam hlamBg hrhoMax
        (by linarith [hx.1]) (by linarith [hx.2, hlam'.2])
  have hq_nonneg : ∀ x ∈ Set.Icc (-lam) lamBg, 0 ≤ q x := by
    intro x hx
    have hden : 0 < lamBg + lam := by linarith [hlam'.1]
    have ha : 0 ≤ (lamBg - x) / (lamBg + lam) := div_nonneg (sub_nonneg.mpr hx.2) hden.le
    have hb : 0 ≤ (x + lam) / (lamBg + lam) := div_nonneg (by linarith [hx.1]) hden.le
    have hab : (lamBg - x) / (lamBg + lam) + (x + lam) / (lamBg + lam) = 1 := by
      field_simp [hden.ne']; ring
    have hcomb :
        ((lamBg - x) / (lamBg + lam)) * (-lam) + ((x + lam) / (lamBg + lam)) * lamBg = x := by
      field_simp [hden.ne']; ring
    have hc := hq_conv_neg.2 (Set.left_mem_Icc.mpr (by linarith [hlam'.1]))
      (Set.right_mem_Icc.mpr (by linarith [hlam'.1])) ha hb hab
    simp only [smul_eq_mul, hcomb, hq_neg_lam, hq_lamBg, neg_zero, mul_zero, add_zero] at hc
    linarith
  have hw'_lamBg : wDeriv lamBg ≤ -c₀ := by
    have hq_deriv_le : qDeriv lamBg ≤ 0 := by
      have htend : Tendsto (fun x ↦ (q x - q lamBg) / (x - lamBg))
          (𝓝[<] lamBg) (𝓝 (qDeriv lamBg)) := by
        have ht := (hasDerivAt_iff_tendsto_slope.mp
          (hq_deriv lamBg (by change -lam < lamBg; linarith [hlam'.1]))).mono_left
            (nhdsLT_le_nhdsNE lamBg)
        have hslope_eq : (fun x ↦ (q x - q lamBg) / (x - lamBg)) = slope q lamBg := by
          ext x; rw [slope_def_field]
        rw [hslope_eq]
        exact ht
      have hev : ∀ᶠ x in 𝓝[<] lamBg, (q x - q lamBg) / (x - lamBg) ≤ 0 := by
        filter_upwards [Ioo_mem_nhdsLT (by linarith [hlam'.1] : -lam < lamBg)] with x hx
        have hqx := hq_nonneg x ⟨hx.1.le, hx.2.le⟩
        rw [hq_lamBg, sub_zero]
        exact div_nonpos_of_nonneg_of_nonpos hqx (sub_nonpos.mpr hx.2.le)
      exact le_of_tendsto htend hev
    have hqd : qDeriv lamBg = wDeriv lamBg + (m₀ / 2) * (lam + lamBg) := by
      dsimp [qDeriv]; ring
    have hc0_le : c₀ ≤ (m₀ / 2) * (lam + lamBg) := by
      dsimp [c₀]; nlinarith [hlam'.1, hm₀_pos]
    linarith
  have hw'_anti : AntitoneOn wDeriv (Set.Ioi (-lam)) := by
    have hmono_neg : MonotoneOn (fun x ↦ -(wDeriv x)) (Set.Ioi (-lam)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioi (-lam))
        (fun x hx ↦ (hw'_deriv x hx).neg.continuousAt.continuousWithinAt) ?_
        fun x hx ↦ ?_
      · exact fun x hx ↦
          (hw'_deriv x (interior_Ioi.subset hx)).neg.differentiableAt.differentiableWithinAt
      · have hx' : x ∈ Set.Ioi (-lam) := interior_Ioi.subset hx
        have hdw : deriv (fun t ↦ -wDeriv t) x =
            ProbabilityTheory.serviceLaplaceDeriv2 ν (lam + x) :=
          ((hw'_deriv x hx').neg.congr_deriv (neg_neg _)).deriv
        rw [hdw]
        exact ProbabilityTheory.serviceLaplaceDeriv2_nonneg ν (lam + x)
    intro x hx y hy hxy
    exact neg_le_neg_iff.mp (hmono_neg hx hy hxy)
  have hleft : ∀ l ∈ Set.Icc 0 lamBg, c₀ * (lamBg - l) ≤ wFun l := fun l hl ↦ by
    have hq := hq_nonneg l ⟨by linarith [hl.1, hlam'.1], hl.2⟩
    have hquad : c₀ * (lamBg - l) ≤ (m₀ / 2) * (l + lam) * (lamBg - l) := by
      dsimp [c₀]
      have h1 : lamMin ≤ l + lam := by linarith [hl.1, hlam'.1]
      have h2 : 0 ≤ (m₀ / 2) * (lamBg - l) := mul_nonneg (by positivity) (sub_nonneg.mpr hl.2)
      nlinarith
    dsimp [q] at hq; linarith
  have hright : ∀ l, lamBg ≤ l → wFun l ≤ -(c₀ * (l - lamBg)) := fun l hl ↦ by
    rcases hl.eq_or_lt with rfl | hlt
    · simp [hw_lamBg]
    · have hcont_l : ContinuousOn wFun (Set.Icc lamBg l) :=
        hw_cont.mono fun x hx ↦ by change -lam ≤ x; linarith [hx.1, hlam'.1]
      have hdiff_l : ∀ x ∈ Set.Ioo lamBg l, HasDerivAt wFun (wDeriv x) x := fun x hx ↦
        hw_deriv x (by change -lam < x; linarith [hx.1, hlam'.1])
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope wFun wDeriv hlt hcont_l hdiff_l
      have hξ_deriv : wDeriv ξ ≤ -c₀ :=
        (hw'_anti (by change -lam < lamBg; linarith [hlam'.1])
          (by change -lam < ξ; linarith [hξ.1, hlam'.1]) hξ.1.le).trans hw'_lamBg
      have hw_diff : wFun l - wFun lamBg = wDeriv ξ * (l - lamBg) := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
      rw [hw_lamBg, sub_zero] at hw_diff
      have hprod : wDeriv ξ * (l - lamBg) ≤ (-c₀) * (l - lamBg) :=
        mul_le_mul_of_nonneg_right hξ_deriv (sub_nonneg.mpr hl)
      linarith
  refine ⟨?_, fun l hl ↦ ?_, hright lamBgMax hlamBg_le⟩
  · simpa only [sub_zero] using hleft 0 ⟨le_rfl, hlamBg⟩
  · rcases le_total l lamBg with hle_l | hge_l
    · have h1 := hleft l ⟨hl.1, hle_l⟩
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_l)]
      exact h1.trans (le_abs_self _)
    · have h1 := hright l hge_l
      rw [abs_of_nonneg (sub_nonneg.mpr hge_l)]
      exact (by linarith : c₀ * (l - lamBg) ≤ -(wFun l)).trans (neg_le_abs _)

private lemma bg_pointwise_sq_error_le {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH) {lamMin lamMax lamBg ε lam d₀ : ℝ}
    (hlamMin : 0 < lamMin) (hlam : lam ∈ allowableInterval lamMin lamMax) (hlamBg : 0 ≤ lamBg)
    (hε : 0 < ε) (hle : lamBg + lamMax ≤ (∫ h, h ∂μH)⁻¹ - ε) {n : ℕ} (hn : 0 < n)
    (v : mmg1EpochStepSpace) :
    let lamBgMax : ℝ := (∫ h, h ∂μH)⁻¹ - ε - lamMax
    let c₀ : ℝ := (1 / 2) * lamMin * bgCurvatureLB μH lamMax lamBg
    let D : Fin n → ℝ := fun i ↦ mmg1TaggedSojournFromDelay d₀ lam lamBg v i.1
    ‖bgTrueParam1 lamBg - bgTruncEstimator μH lamMax ε lam D‖ ^ 2 ≤
      c₀ ^ (-2 : ℤ) * sSup ((fun l ↦ (mmg1TaggedCenteredEmpiricalFromDelay μH d₀ lam lamBg
        (fun d ↦ Real.exp (-((lam + l) * d))) n v) ^ 2) '' Set.Icc 0 lamBgMax) := by
  intro lamBgMax c₀ D
  have hlam' := mem_allowableInterval_iff.mp hlam
  obtain ⟨hm1_pos, hrhoMax, hBgMax_nn, hlamBg_le⟩ :=
    bg_subcrit_data hsupp hlamMin (hlam'.1.trans hlam'.2) hlamBg hε hle
  have hm₀_pos : 0 < bgCurvatureLB μH lamMax lamBg :=
    bgCurvatureLB_pos hsupp hH2 hm1_pos (by linarith) hrhoMax
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hlam_pos : 0 < lam := hlamMin.trans_le hlam'.1
  have hrho_lam : lam * ∫ h, h ∂μH < 1 := by
    rw [mg1TrafficIntensity_def] at hrhoMax
    nlinarith [hlam'.2, hm1_pos]
  have hD_nn : ∀ i : Fin n, 0 ≤ D i := fun i ↦ mmg1TaggedSojournFromDelay_nonneg d₀ lam lamBg v i.1
  let Z : ℝ → ℝ := fun l ↦
    mmg1TaggedCenteredEmpiricalFromDelay μH d₀ lam lamBg
      (fun d ↦ Real.exp (-((lam + l) * d))) n v
  let wFun : ℝ → ℝ := fun x ↦
    1 - (lam + x) * ∫ h, h ∂μH -
      ProbabilityTheory.serviceLaplace
        (ProbabilityTheory.mg1SojournLaw (lam + lamBg) μH) (lam + x)
  have hw_sub_emp : ∀ l : ℝ, wFun l - bgEmpPsi μH lam D l = Z l := fun l ↦ by
    dsimp only [wFun, Z]
    rw [bgEmpPsi_eq_one_sub μH lam hn D l, mmg1TaggedCenteredEmpiricalFromDelay_apply,
      mg1StationarySojournMean_apply, TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul,
      Fintype.card_fin, ProbabilityTheory.serviceLaplace_apply]
    have hsum_fin : ∑ i : Fin n, Real.exp (-((lam + l) * D i)) =
        ∑ m ∈ Finset.range n,
          Real.exp (-((lam + l) * mmg1TaggedSojournFromDelay d₀ lam lamBg v m)) := by
      dsimp only [D]
      exact Fin.sum_univ_eq_sum_range
        (fun m ↦ Real.exp (-((lam + l) * mmg1TaggedSojournFromDelay d₀ lam lamBg v m))) n
    have hmean : ∑ m ∈ Finset.range n,
          (Real.exp (-((lam + l) * mmg1TaggedSojournFromDelay d₀ lam lamBg v m)) -
            ∫ d, Real.exp (-((lam + l) * d)) ∂(ProbabilityTheory.mg1SojournLaw (lam + lamBg) μH)) =
        (∑ m ∈ Finset.range n,
          Real.exp (-((lam + l) * mmg1TaggedSojournFromDelay d₀ lam lamBg v m))) -
          (n : ℝ) *
            ∫ d, Real.exp (-((lam + l) * d))
              ∂(ProbabilityTheory.mg1SojournLaw (lam + lamBg) μH) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum_fin, hmean]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn_ne]; ring
  have hZ_bdd : BddAbove ((fun l ↦ (Z l) ^ 2) '' Set.Icc 0 lamBgMax) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨l, hl, rfl⟩
    have hΛ_pos : 0 < lam + lamBg := by linarith
    have _ : IsProbabilityMeasure (ProbabilityTheory.mg1SojournLaw (lam + lamBg) μH) :=
      ProbabilityTheory.isProbabilityMeasure_mg1SojournLaw hΛ_pos
    have hmean_mem : mg1StationarySojournMean μH (lam + lamBg)
        (fun d ↦ Real.exp (-((lam + l) * d))) ∈ Set.Icc 0 1 := by
      refine (mg1StationarySojournMean_mem_Icc hsupp hΛ_pos (by fun_prop) fun d hd ↦ ?_).2
      exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [hl.1])⟩
    have hZ_abs : |Z l| ≤ 1 := by
      dsimp only [Z]
      rw [mmg1TaggedCenteredEmpiricalFromDelay_apply, abs_mul, abs_of_nonneg (by positivity)]
      have hterm (m : ℕ) :
          |Real.exp (-((lam + l) * mmg1TaggedSojournFromDelay d₀ lam lamBg v m)) -
            mg1StationarySojournMean μH (lam + lamBg)
              (fun d ↦ Real.exp (-((lam + l) * d)))| ≤ 1 := by
        have hdm := mmg1TaggedSojournFromDelay_nonneg d₀ lam lamBg v m
        have he1 :
            Real.exp (-((lam + l) * mmg1TaggedSojournFromDelay d₀ lam lamBg v m)) ∈
              Set.Icc 0 1 :=
          ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [hl.1])⟩
        exact abs_le.mpr ⟨by linarith [he1.1, hmean_mem.2], by linarith [he1.2, hmean_mem.1]⟩
      calc (1 / (n : ℝ)) * |∑ m ∈ Finset.range n, _|
          ≤ (1 / (n : ℝ)) * ∑ _ ∈ Finset.range n, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun m _ ↦ hterm m)) (by positivity)
        _ = 1 := by
            simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [Nat.cast_ne_zero.mpr hn.ne']
    dsimp only
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hZ_abs
  obtain ⟨hw0, hslope, hwMax⟩ := bg_slope_bound_aux hsupp hH2 hlamMin hlam hlamBg hε hle
  let lHat : ℝ := (bgTruncEstimator μH lamMax ε lam D) 0
  have hlHat_eq : lHat = min (bgRawEstimator μH lam D) lamBgMax := bgTruncEstimator_zero _ _ _ _ _
  have hnorm_eq : ‖bgTrueParam1 lamBg - bgTruncEstimator μH lamMax ε lam D‖ ^ 2 =
      |lamBg - lHat| ^ 2 := by
    rw [norm_fin1_sq, PiLp.sub_apply, bgTrueParam1_zero, sq_abs]
  have hlin : ∃ l₀ ∈ Set.Icc 0 lamBgMax, c₀ * |lamBg - lHat| ≤ |Z l₀| := by
    by_cases hpsi0 : bgEmpPsi μH lam D 0 < 0
    · have hlRaw0 : bgRawEstimator μH lam D = 0 := bgRawEstimator_eq_zero_of_neg hpsi0
      have hlHat0 : lHat = 0 := by rw [hlHat_eq, hlRaw0, min_eq_left hBgMax_nn]
      refine ⟨0, ⟨le_rfl, hBgMax_nn⟩, ?_⟩
      rw [hlHat0, sub_zero, abs_of_nonneg hlamBg]
      have h1 : c₀ * lamBg ≤ wFun 0 - bgEmpPsi μH lam D 0 := by
        dsimp only [c₀, wFun] at hw0 ⊢; linarith
      rw [hw_sub_emp 0] at h1
      exact h1.trans (le_abs_self _)
    · push Not at hpsi0
      by_cases htrunc : bgRawEstimator μH lam D ≤ lamBgMax
      · have hlHat_raw : lHat = bgRawEstimator μH lam D := by rw [hlHat_eq, min_eq_left htrunc]
        have hlHat_mem : lHat ∈ Set.Icc 0 lamBgMax := by
          rw [hlHat_raw]; exact ⟨bgRawEstimator_nonneg _ _ _, htrunc⟩
        have hpsi_zero : bgEmpPsi μH lam D lHat = 0 := by
          rw [hlHat_raw]
          exact bgEmpPsi_bgRawEstimator_eq_zero hn hlam_pos hm1_pos hrho_lam hD_nn hpsi0
        refine ⟨lHat, hlHat_mem, ?_⟩
        rw [abs_sub_comm, ← hw_sub_emp lHat, hpsi_zero, sub_zero]
        exact hslope lHat hlHat_mem
      · push Not at htrunc
        rcases hBgMax_nn.eq_or_lt with h0 | hBgMax_pos
        · have hlBg0 : lamBg = 0 := le_antisymm (hlamBg_le.trans h0.symm.le) hlamBg
          have hlHat0 : lHat = 0 := by
            rw [hlHat_eq]
            dsimp only [lamBgMax]
            rw [← h0, min_eq_right (bgRawEstimator_nonneg _ _ _)]
          refine ⟨0, ⟨le_rfl, hBgMax_nn⟩, ?_⟩
          rw [hlBg0, hlHat0, sub_zero, abs_zero, mul_zero]; exact abs_nonneg _
        · have hlHat_max : lHat = lamBgMax := by rw [hlHat_eq, min_eq_right htrunc.le]
          have hpsi_nn : 0 ≤ bgEmpPsi μH lam D lamBgMax :=
            (bgRawEstimator_ge_iff hBgMax_pos hn hlam_pos hm1_pos hrho_lam hD_nn).mp htrunc.le
          refine ⟨lamBgMax, ⟨hBgMax_nn, le_rfl⟩, ?_⟩
          rw [hlHat_max, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlamBg_le)]
          have h1 : c₀ * (lamBgMax - lamBg) ≤ -(wFun lamBgMax - bgEmpPsi μH lam D lamBgMax) := by
            dsimp only [c₀, lamBgMax, wFun] at hwMax ⊢; linarith
          rw [hw_sub_emp lamBgMax] at h1
          exact h1.trans (neg_le_abs _)
  obtain ⟨l₀, hl₀_mem, hlin_bd⟩ := hlin
  have hsq_bd : |lamBg - lHat| ^ 2 ≤ c₀ ^ (-2 : ℤ) * (Z l₀) ^ 2 := by
    have hdiv : |lamBg - lHat| ≤ c₀⁻¹ * |Z l₀| := by
      rw [← mul_le_mul_iff_right₀ hc₀_pos]
      calc c₀ * |lamBg - lHat| ≤ |Z l₀| := hlin_bd
        _ = c₀ * (c₀⁻¹ * |Z l₀|) := by field_simp [hc₀_pos.ne']
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiv 2
    rw [mul_pow] at hsq
    nth_rw 2 [sq_abs] at hsq
    have hpow : c₀ ^ (-2 : ℤ) = (c₀⁻¹) ^ 2 := by
      rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast, inv_pow]
    rwa [hpow]
  rw [hnorm_eq]
  exact hsq_bd.trans (mul_le_mul_of_nonneg_left
    (le_csSup hZ_bdd ⟨l₀, hl₀_mem, rfl⟩) (zpow_nonneg hc₀_pos.le _))

/-! ### Conditional-Expectation Freezing Helper for Adapted `(λ_k, d_k)` -/

private lemma integrable_and_condExp_le_of_indep_prod {Ω α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {X : Ω → α} (hX : Measurable[m] X) {K : Set α} (hXK : ∀ ω, X ω ∈ K)
    {Y : Ω → β} (hY : Measurable Y)
    (hIndep : ProbabilityTheory.Indep m (MeasurableSpace.comap Y inferInstance) P)
    {Φ : α → β → ℝ}
    (hΦ_meas : Measurable ((K ×ˢ Set.univ).indicator (Function.uncurry Φ)))
    (hΦ_nn : ∀ x ∈ K, ∀ y, 0 ≤ Φ x y) {B : ℝ} (hB : 0 ≤ B)
    (hΦ_bd : ∀ x ∈ K, Integrable (fun ω ↦ Φ x (Y ω)) P ∧ ∫ ω, Φ x (Y ω) ∂P ≤ B) :
    Integrable (fun ω ↦ Φ (X ω) (Y ω)) P ∧
      (P[fun ω ↦ Φ (X ω) (Y ω) | m] ≤ᵐ[P] fun _ ↦ B) := by
  classical
  let Φ' : α → β → ℝ := fun x y ↦ K.indicator (fun x' ↦ Φ x' y) x
  have hΦ'_meas : Measurable (Function.uncurry Φ') := by
    rwa [show Function.uncurry Φ' = (K ×ˢ Set.univ).indicator (Function.uncurry Φ) by
      ext ⟨x, y⟩; by_cases hx : x ∈ K <;> simp [Φ', hx]]
  have hΦ'_eq : ∀ ω, Φ' (X ω) (Y ω) = Φ (X ω) (Y ω) := fun ω ↦ Set.indicator_of_mem (hXK ω) _
  have hXmΩ : Measurable X := hX.mono hm le_rfl
  have hSetBound : ∀ s : Set Ω, MeasurableSet[m] s →
      ∫⁻ ω in s, ENNReal.ofReal (Φ (X ω) (Y ω)) ∂P ≤ ENNReal.ofReal B * P s := by
    intro s hs
    let indS : Ω → ℝ := s.indicator 1
    have hindSm : Measurable[m] indS :=
      (@stronglyMeasurable_const Ω ℝ m _ 1).measurable.indicator hs
    let W : Ω → α × ℝ := fun ω ↦ (X ω, indS ω)
    have hWm : Measurable[m] W := hX.prodMk hindSm
    have hWmΩ : Measurable W := hWm.mono hm le_rfl
    have hIndWY : IndepFun W Y P := (ProbabilityTheory.IndepFun_iff_Indep W Y P).mpr
      (ProbabilityTheory.indep_of_indep_of_le_left hIndep hWm.comap_le)
    have hMapProd : P.map (fun ω ↦ (W ω, Y ω)) = (P.map W).prod (P.map Y) :=
      (indepFun_iff_map_prod_eq_prod_map_map hWmΩ.aemeasurable hY.aemeasurable).mp hIndWY
    let ψ : (α × ℝ) × β → ℝ≥0∞ :=
      fun p ↦ ENNReal.ofReal (max p.1.2 0) * ENNReal.ofReal (Φ' p.1.1 p.2)
    have hψ_meas : Measurable ψ :=
      ((measurable_snd.comp measurable_fst).max measurable_const).ennreal_ofReal.mul
        (hΦ'_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).ennreal_ofReal
    have hLhsEq : ∫⁻ ω in s, ENNReal.ofReal (Φ (X ω) (Y ω)) ∂P = ∫⁻ ω, ψ (W ω, Y ω) ∂P := by
      rw [← lintegral_indicator (hm s hs)]
      refine lintegral_congr fun ω ↦ ?_
      by_cases hω : ω ∈ s <;> simp [W, indS, ψ, hω, hΦ'_eq ω]
    have _ : IsProbabilityMeasure (P.map W) :=
      (Measure.isProbabilityMeasure_map_iff hWmΩ.aemeasurable).mpr inferInstance
    have _ : IsProbabilityMeasure (P.map Y) :=
      (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
    rw [hLhsEq, ← lintegral_map hψ_meas (hWmΩ.prodMk hY), hMapProd,
      lintegral_prod ψ hψ_meas.aemeasurable]
    have hInner : ∀ z : α × ℝ,
        ∫⁻ y, ψ (z, y) ∂(P.map Y) ≤ ENNReal.ofReal (max z.2 0) * ENNReal.ofReal B := fun z ↦ by
      simp only [ψ]
      have hslice : Measurable (Φ' z.1) := hΦ'_meas.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_const_mul _ hslice.ennreal_ofReal]; gcongr
      by_cases hz : z.1 ∈ K
      · have hbd := hΦ_bd z.1 hz
        have hMeasSlice : Measurable (Φ z.1) :=
          (show Φ' z.1 = Φ z.1 by ext y; simp [Φ', hz]) ▸ hslice
        have hIntMap : Integrable (Φ z.1) (P.map Y) :=
          (integrable_map_measure hMeasSlice.aestronglyMeasurable hY.aemeasurable).mpr hbd.1
        rw [show (fun y ↦ ENNReal.ofReal (Φ' z.1 y)) = fun y ↦ ENNReal.ofReal (Φ z.1 y) by
          ext y; simp [Φ', hz],
          ← ofReal_integral_eq_lintegral_ofReal hIntMap
            (Filter.Eventually.of_forall (hΦ_nn z.1 hz)),
          integral_map hY.aemeasurable hMeasSlice.aestronglyMeasurable]
        exact ENNReal.ofReal_le_ofReal hbd.2
      · simp [Φ', hz]
    calc ∫⁻ z, ∫⁻ y, ψ (z, y) ∂(P.map Y) ∂(P.map W)
        ≤ ∫⁻ z, ENNReal.ofReal (max z.2 0) * ENNReal.ofReal B ∂(P.map W) := lintegral_mono hInner
      _ = (∫⁻ ω, ENNReal.ofReal (max (indS ω) 0) ∂P) * ENNReal.ofReal B := by
          rw [lintegral_mul_const _ ((measurable_snd.max measurable_const).ennreal_ofReal),
            lintegral_map ((measurable_snd.max measurable_const).ennreal_ofReal) hWmΩ]
      _ = ENNReal.ofReal B * P s := by
          rw [mul_comm, show (fun ω ↦ ENNReal.ofReal (max (indS ω) 0)) = s.indicator 1 by
            ext ω; by_cases hω : ω ∈ s <;> simp [indS, hω], lintegral_indicator_one (hm s hs)]
  have hMeasComp : Measurable (fun ω ↦ Φ (X ω) (Y ω)) := by
    rw [show (fun ω ↦ Φ (X ω) (Y ω)) = fun ω ↦ Φ' (X ω) (Y ω) from funext fun ω ↦ (hΦ'_eq ω).symm]
    exact hΦ'_meas.comp (hXmΩ.prodMk hY)
  have hInt : Integrable (fun ω ↦ Φ (X ω) (Y ω)) P := by
    refine ⟨hMeasComp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun ω ↦ hΦ_nn (X ω) (hXK ω) (Y ω))]
    have hUniv := hSetBound Set.univ MeasurableSet.univ
    rw [Measure.restrict_univ, measure_univ, mul_one] at hUniv
    exact lt_of_le_of_lt hUniv ENNReal.ofReal_lt_top
  refine ⟨hInt, ?_⟩
  have _ : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  refine ae_le_of_ae_le_trim (ae_le_of_forall_setIntegral_le
    (integrable_condExp.trim hm stronglyMeasurable_condExp)
    ((integrable_const B).trim hm stronglyMeasurable_const) fun s hs _ ↦ ?_)
  rw [← setIntegral_trim hm stronglyMeasurable_condExp hs,
    ← setIntegral_trim hm stronglyMeasurable_const hs, setIntegral_condExp hm hInt hs,
    setIntegral_const, smul_eq_mul, mul_comm,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω ↦ hΦ_nn (X ω) (hXK ω) (Y ω))
      hInt.integrableOn.aestronglyMeasurable]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P s))
    (hSetBound s hs)).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB, measureReal_def])

private lemma integrable_and_condExp_le_of_hasLaw_indep {Ω α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {X : Ω → α} (hX : Measurable[m] X) {K : Set α} (hXK : ∀ ω, X ω ∈ K)
    {Y : Ω → β} (hY : Measurable Y) {ν : Measure β} (hLaw : HasLaw Y ν P)
    (hIndep : ProbabilityTheory.Indep m (MeasurableSpace.comap Y inferInstance) P)
    {Φ : α → β → ℝ}
    (hΦ_meas : Measurable ((K ×ˢ Set.univ).indicator (Function.uncurry Φ)))
    (hΦ_slice_meas : ∀ x ∈ K, Measurable (Φ x))
    (hΦ_nn : ∀ x ∈ K, ∀ y, 0 ≤ Φ x y) {B : ℝ} (hB : 0 ≤ B)
    (hΦ_bd : ∀ x ∈ K, Integrable (Φ x) ν ∧ ∫ y, Φ x y ∂ν ≤ B) :
    Integrable (fun ω ↦ Φ (X ω) (Y ω)) P ∧
      (P[fun ω ↦ Φ (X ω) (Y ω) | m] ≤ᵐ[P] fun _ ↦ B) := by
  refine integrable_and_condExp_le_of_indep_prod hm hX hXK hY hIndep hΦ_meas hΦ_nn hB
    fun x hx ↦ ?_
  obtain ⟨hInt_ν, hLe_ν⟩ := hΦ_bd x hx
  have hInt_P : Integrable (fun ω ↦ Φ x (Y ω)) P := hLaw.integrable_comp hInt_ν
  have hEq : ∫ ω, Φ x (Y ω) ∂P = ∫ y, Φ x y ∂ν :=
    hLaw.integral_comp (hΦ_slice_meas x hx).aestronglyMeasurable
  exact ⟨hInt_P, hEq.trans_le hLe_ν⟩

/-! ### Lemma 8: Single-Epoch and Conditional MSE Bounds -/

private lemma mul_exp_neg_mul_le_inv' {s d : ℝ} (hs : 0 < s) (_hd : 0 ≤ d) :
    d * Real.exp (-(s * d)) ≤ (Real.exp 1 * s)⁻¹ := by
  have h1 : s * d * Real.exp (-(s * d)) ≤ (Real.exp 1)⁻¹ :=
    calc s * d * Real.exp (-(s * d))
        ≤ Real.exp (s * d - 1) * Real.exp (-(s * d)) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (s * d - 1)])
            (Real.exp_pos _).le
      _ = (Real.exp 1)⁻¹ := by
          rw [← Real.exp_add, show s * d - 1 + -(s * d) = -1 by ring, Real.exp_neg]
  have hdiv : (s * (d * Real.exp (-(s * d)))) / s ≤ (Real.exp 1)⁻¹ / s := by
    simpa only [mul_assoc] using div_le_div_of_nonneg_right h1 hs.le
  simpa only [mul_div_cancel_left₀ _ hs.ne', div_eq_mul_inv, mul_inv, mul_comm] using hdiv

/-- **Lemma 8 (`\label{lem:theta_BG}`, boundary-inclusive single-epoch form)**: for
$\lambda_{\mathrm{bg}} + \lambda_{\max} \le 1/\mathbb{E}[H] - \epsilon$ with
$\mathbb{E}[H^2] < \infty$, there exists $C_2 > 0$ such that for all $\lambda \in
[\lambda_{\min}, \lambda_{\max}]$, $d_0 \in [0, w]$, and $n \ge 1$, the MSE of the truncated
$Z$-estimator `bgTruncEstimator` over a coupled tagged $M(\lambda)+M(\lambda_{\mathrm{bg}})/GI/1$
sojourn trajectory is at most $C_2 / n$.
-/
theorem bg_theta_MSE_of_le {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH) {lamMin lamMax lamBg w ε : ℝ}
    (hlamMin : 0 < lamMin) (hlamLe : lamMin ≤ lamMax) (hlamBg : 0 ≤ lamBg) (hw : 0 ≤ w)
    (hε : 0 < ε) (hle : lamBg + lamMax ≤ (∫ h, h ∂μH)⁻¹ - ε) :
    ∃ C₂ > 0, ∀ lam ∈ allowableInterval lamMin lamMax, ∀ d₀ ∈ Set.Icc 0 w, ∀ n ≥ 1,
      Integrable (fun v : mmg1EpochStepSpace ↦
        ‖bgTrueParam1 lamBg - bgTruncEstimator μH lamMax ε lam
          (fun i : Fin n ↦ mmg1TaggedSojournFromDelay d₀ lam lamBg v i.1)‖ ^ 2)
        (mmg1BaseLaw μH) ∧
      ∫ v : mmg1EpochStepSpace,
        ‖bgTrueParam1 lamBg - bgTruncEstimator μH lamMax ε lam
          (fun i : Fin n ↦ mmg1TaggedSojournFromDelay d₀ lam lamBg v i.1)‖ ^ 2
        ∂(mmg1BaseLaw μH) ≤ C₂ / (n : ℝ) := by
  obtain ⟨hm1_pos, hrhoMax, hBgMax_nn, _⟩ :=
    bg_subcrit_data hsupp hlamMin hlamLe hlamBg hε hle
  let lamBgMax : ℝ := (∫ h, h ∂μH)⁻¹ - ε - lamMax
  let f : ℝ → ℝ → ℝ → ℝ := fun l d lam ↦ Real.exp (-((lam + l) * d))
  let df : ℝ → ℝ → ℝ → ℝ := fun l d lam ↦ -d * Real.exp (-((lam + l) * d))
  obtain ⟨K₂, hK₂_pos, hK₂⟩ := lem_D_mixing_part2 hsupp hH2 hlamMin hlamLe hlamBg hrhoMax hw
    hBgMax_nn f df (fun _ _ _ _ ↦ by fun_prop)
    (fun lam hlam l hl d _hd ↦ by
      have hlam' := mem_allowableInterval_iff.mp hlam
      exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [hlam'.1, hl.1])⟩)
    (fun _ _ ↦ by fun_prop)
    (fun lam _ d _ l _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ -((lam + t) * d)) (-d) l :=
        ((hasDerivAt_neg ((lam + l) * d)).comp l
          (((hasDerivAt_id' l).const_add lam).mul_const d)).congr_deriv (by ring)
      have hexp := (Real.hasDerivAt_exp (-((lam + l) * d))).comp l hlin
      refine (hexp.hasDerivWithinAt (s := Set.Icc 0 lamBgMax)).congr_deriv ?_
      dsimp only [df]; ring)
    (fun lam hlam l hl d hd ↦ by
      have hlam' := mem_allowableInterval_iff.mp hlam
      have hle_s : lamMin * d ≤ (lam + l) * d := by nlinarith [hlam'.1, hl.1]
      dsimp only [df]
      rw [abs_mul, abs_neg, abs_of_nonneg hd, abs_of_pos (Real.exp_pos _)]
      calc d * Real.exp (-((lam + l) * d))
          ≤ d * Real.exp (-(lamMin * d)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hle_s)) hd
        _ ≤ (Real.exp 1 * lamMin)⁻¹ := mul_exp_neg_mul_le_inv' hlamMin hd)
  let c₀ : ℝ := (1 / 2) * lamMin * bgCurvatureLB μH lamMax lamBg
  have hm₀_pos : 0 < bgCurvatureLB μH lamMax lamBg :=
    bgCurvatureLB_pos hsupp hH2 hm1_pos (by linarith) hrhoMax
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let C₂ : ℝ := c₀ ^ (-2 : ℤ) * K₂
  have hC₂_pos : 0 < C₂ := by positivity
  refine ⟨C₂, hC₂_pos, fun lam hlam d₀ hd₀ n hn ↦ ?_⟩
  obtain ⟨hSup_int, hSup_le⟩ := hK₂ lam hlam d₀ hd₀ n hn
  let errSq : mmg1EpochStepSpace → ℝ := fun v ↦
    ‖bgTrueParam1 lamBg - bgTruncEstimator μH lamMax ε lam
      (fun i : Fin n ↦ mmg1TaggedSojournFromDelay d₀ lam lamBg v i.1)‖ ^ 2
  have herr_meas : Measurable errSq := by
    have hD_meas : Measurable (fun v : mmg1EpochStepSpace ↦
        (lam, fun i : Fin n ↦ mmg1TaggedSojournFromDelay d₀ lam lamBg v i.1)) :=
      measurable_const.prodMk (measurable_pi_iff.mpr fun i ↦
        measurable_mmg1TaggedSojournFromDelay d₀ lam lamBg i.1)
    exact ((measurable_const.sub ((measurable_bgTruncEstimator_prod μH lamMax ε n).comp
      hD_meas)).norm).pow_const 2
  have hpt : ∀ v : mmg1EpochStepSpace, errSq v ≤
      c₀ ^ (-2 : ℤ) * sSup ((fun l ↦ (mmg1TaggedCenteredEmpiricalFromDelay μH d₀ lam lamBg
        (fun d ↦ Real.exp (-((lam + l) * d))) n v) ^ 2) '' Set.Icc 0 lamBgMax) :=
    bg_pointwise_sq_error_le hsupp hH2 hlamMin hlam hlamBg hε hle hn
  have hErr_int : Integrable errSq (mmg1BaseLaw μH) :=
    (hSup_int.const_mul (c₀ ^ (-2 : ℤ))).mono' herr_meas.aestronglyMeasurable
      (Eventually.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hpt v)
  refine ⟨hErr_int, ?_⟩
  calc ∫ v, errSq v ∂(mmg1BaseLaw μH)
      ≤ ∫ v, c₀ ^ (-2 : ℤ) * sSup ((fun l ↦ (mmg1TaggedCenteredEmpiricalFromDelay μH d₀ lam lamBg
          (fun d ↦ Real.exp (-((lam + l) * d))) n v) ^ 2) '' Set.Icc 0 lamBgMax)
          ∂(mmg1BaseLaw μH) :=
        integral_mono hErr_int (hSup_int.const_mul _) hpt
    _ = c₀ ^ (-2 : ℤ) * ∫ v, sSup ((fun l ↦ (mmg1TaggedCenteredEmpiricalFromDelay μH d₀ lam lamBg
          (fun d ↦ Real.exp (-((lam + l) * d))) n v) ^ 2) '' Set.Icc 0 lamBgMax)
          ∂(mmg1BaseLaw μH) := integral_const_mul _ _
    _ ≤ c₀ ^ (-2 : ℤ) * (K₂ / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hSup_le (zpow_nonneg hc₀_pos.le _)
    _ = C₂ / (n : ℝ) := by dsimp [C₂]; ring

/-- **Lemma 8 (`\label{lem:theta_BG}`, single-epoch form)**: under $\lambda_{\mathrm{bg}} +
\lambda_{\max} < 1/\mathbb{E}[H] - \epsilon$ and $\mathbb{E}[H^2] < \infty$, the mean-squared
error of `bgTruncEstimator` is uniformly bounded by $C_2 / n$ across $\lambda \in [\lambda_{\min},
\lambda_{\max}]$, $d_0 \in [0, w]$, and $n \ge 1$. -/
theorem bg_theta_MSE {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH) {lamMin lamMax lamBg w ε : ℝ}
    (hlamMin : 0 < lamMin) (hlamLe : lamMin ≤ lamMax) (hlamBg : 0 ≤ lamBg) (hw : 0 ≤ w)
    (hε : 0 < ε) (hlt : lamBg + lamMax < (∫ h, h ∂μH)⁻¹ - ε) :
    ∃ C₂ > 0, ∀ lam ∈ allowableInterval lamMin lamMax, ∀ d₀ ∈ Set.Icc 0 w, ∀ n ≥ 1,
      Integrable (fun v : mmg1EpochStepSpace ↦
        ‖bgTrueParam1 lamBg - bgTruncEstimator μH lamMax ε lam
          (fun i : Fin n ↦ mmg1TaggedSojournFromDelay d₀ lam lamBg v i.1)‖ ^ 2)
        (mmg1BaseLaw μH) ∧
      ∫ v : mmg1EpochStepSpace,
        ‖bgTrueParam1 lamBg - bgTruncEstimator μH lamMax ε lam
          (fun i : Fin n ↦ mmg1TaggedSojournFromDelay d₀ lam lamBg v i.1)‖ ^ 2
        ∂(mmg1BaseLaw μH) ≤ C₂ / (n : ℝ) :=
  bg_theta_MSE_of_le hsupp hH2 hlamMin hlamLe hlamBg hw hε hlt.le

private noncomputable def bgEpochErrSq (μH : Measure ℝ) (lamMax ε lamBg : ℝ) (n : ℕ)
    (p : ℝ × ℝ) (v : mmg1EpochStepSpace) : ℝ :=
  ‖bgTrueParam1 lamBg - bgTruncEstimator μH lamMax ε p.1
    (fun i : Fin n ↦ mmg1TaggedSojournFromDelay p.2 p.1 lamBg v i.1)‖ ^ 2

private lemma measurable_bgEpochErrSq (μH : Measure ℝ) (lamMax ε lamBg : ℝ) (n : ℕ) :
    Measurable (Function.uncurry (bgEpochErrSq μH lamMax ε lamBg n)) := by
  have hD : Measurable (fun q : (ℝ × ℝ) × mmg1EpochStepSpace ↦
      (q.1.1, fun i : Fin n ↦ mmg1TaggedSojournFromDelay q.1.2 q.1.1 lamBg q.2 i.1)) :=
    measurable_fst.fst.prodMk (measurable_pi_iff.mpr fun i ↦
      (measurable_mmg1TaggedSojournFromDelay_tuple lamBg i.1).comp
        (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd)))
  exact ((measurable_const.sub ((measurable_bgTruncEstimator_prod μH lamMax ε n).comp
    hD)).norm).pow_const 2

private lemma measurable_bgEpochErrSq_slice (μH : Measure ℝ) (lamMax ε lamBg : ℝ) (n : ℕ)
    (p : ℝ × ℝ) : Measurable (bgEpochErrSq μH lamMax ε lamBg n p) := by
  have hD : Measurable (fun v : mmg1EpochStepSpace ↦
      (p.1, fun i : Fin n ↦ mmg1TaggedSojournFromDelay p.2 p.1 lamBg v i.1)) :=
    measurable_const.prodMk (measurable_pi_iff.mpr fun i ↦
      measurable_mmg1TaggedSojournFromDelay p.2 p.1 lamBg i.1)
  exact ((measurable_const.sub ((measurable_bgTruncEstimator_prod μH lamMax ε n).comp
    hD)).norm).pow_const 2

/-- **Lemma 8 (`\label{lem:theta_BG}`, conditional filtration MSE bound)**: when epoch driving
paths `U k` have law `mmg1BaseLaw μH` independent of $\mathcal{F}_k$, while the generation rate
$\lambda^{\langle k \rangle} \in [\lambda_{\min}, \lambda_{\max}]$ and post-recovery initial
delay $d_0^{\langle k \rangle} \in [0, w]$ are $\mathcal{F}_k$-measurable, there exists
$C_2 > 0$ such that $\mathbb{E}[\|\theta_{\lambda^{\langle k \rangle}} -
\hat{\theta}^{\langle k \rangle}\|^2 \mid \mathcal{F}_k] \le C_2 / n^{\langle k \rangle}$
almost surely for all $k$. -/
theorem bg_condExp_theta_MSE_of_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH) {lamMin lamMax lamBg w ε : ℝ}
    (hlamMin : 0 < lamMin) (hlamLe : lamMin ≤ lamMax) (hlamBg : 0 ≤ lamBg) (hw : 0 ≤ w)
    (hε : 0 < ε) (hle : lamBg + lamMax ≤ (∫ h, h ∂μH)⁻¹ - ε)
    {ℱ : Filtration ℕ mΩ} {lamStep dStep : ℕ → Ω → ℝ} {nStep : ℕ → ℕ}
    {U : ℕ → Ω → mmg1EpochStepSpace}
    (hnStep_pos : ∀ k, 0 < nStep k)
    (hlamStep_meas : ∀ k, StronglyMeasurable[ℱ k] (lamStep k))
    (hlamStep_mem : ∀ k ω, lamStep k ω ∈ allowableInterval lamMin lamMax)
    (hdStep_meas : ∀ k, StronglyMeasurable[ℱ k] (dStep k))
    (hdStep_mem : ∀ k ω, dStep k ω ∈ Set.Icc 0 w)
    (hU_meas : ∀ k, Measurable[ℱ (k + 1)] (U k))
    (hU_law : ∀ k, HasLaw (U k) (mmg1BaseLaw μH) P)
    (hU_indep : ∀ k, ProbabilityTheory.Indep (ℱ k)
      (MeasurableSpace.comap (U k) inferInstance) P) :
    ∃ C₂ > 0, ∀ k : ℕ,
      let θHat : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦
        bgTruncEstimator μH lamMax ε (lamStep k ω)
          (fun i : Fin (nStep k) ↦
            mmg1TaggedSojournFromDelay (dStep k ω) (lamStep k ω) lamBg (U k ω) i.1)
      Integrable (fun ω ↦ ‖bgTrueParam1 lamBg - θHat ω‖ ^ 2) P ∧
        (P[fun ω ↦ ‖bgTrueParam1 lamBg - θHat ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
          fun _ ↦ C₂ / (nStep k : ℝ)) := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := bg_theta_MSE_of_le hsupp hH2 hlamMin hlamLe hlamBg hw hε hle
  refine ⟨C₂, hC₂_pos, fun k ↦ ?_⟩
  let K : Set (ℝ × ℝ) := allowableInterval lamMin lamMax ×ˢ Set.Icc 0 w
  have hK_meas : MeasurableSet K :=
    (allowableInterval_eq_Icc lamMin lamMax ▸ measurableSet_Icc).prod measurableSet_Icc
  let X : Ω → ℝ × ℝ := fun ω ↦ (lamStep k ω, dStep k ω)
  have hX_meas : Measurable[ℱ k] X := (hlamStep_meas k).measurable.prodMk (hdStep_meas k).measurable
  have hXK : ∀ ω, X ω ∈ K := fun ω ↦ ⟨hlamStep_mem k ω, hdStep_mem k ω⟩
  have hUk_meas : Measurable (U k) := (hU_meas k).mono (ℱ.le (k + 1)) le_rfl
  have hΦ_meas := measurable_bgEpochErrSq μH lamMax ε lamBg (nStep k)
  have hΦ_ind_meas : Measurable ((K ×ˢ Set.univ).indicator
      (Function.uncurry (bgEpochErrSq μH lamMax ε lamBg (nStep k)))) :=
    hΦ_meas.indicator (hK_meas.prod MeasurableSet.univ)
  have hGoalEq :
      (fun ω ↦ ‖bgTrueParam1 lamBg - bgTruncEstimator μH lamMax ε (lamStep k ω)
        (fun i : Fin (nStep k) ↦
          mmg1TaggedSojournFromDelay (dStep k ω) (lamStep k ω) lamBg (U k ω) i.1)‖ ^ 2) =
      fun ω ↦ bgEpochErrSq μH lamMax ε lamBg (nStep k) (X ω) (U k ω) := by
    ext ω; dsimp only [bgEpochErrSq, X]
  dsimp only
  rw [hGoalEq]
  refine integrable_and_condExp_le_of_hasLaw_indep (hm := ℱ.le k) (X := X) (K := K)
    hX_meas hXK (Y := U k) hUk_meas (hU_law k) (hU_indep k)
    (Φ := bgEpochErrSq μH lamMax ε lamBg (nStep k)) hΦ_ind_meas
    (fun p _ ↦ measurable_bgEpochErrSq_slice μH lamMax ε lamBg (nStep k) p)
    (fun _ _ _ ↦ sq_nonneg _) (div_nonneg hC₂_pos.le (Nat.cast_nonneg _)) fun p hp ↦ ?_
  obtain ⟨hInt_base, hLe_base⟩ := hC₂ p.1 hp.1 p.2 hp.2 (nStep k) (hnStep_pos k)
  have hSlice_eq :
      (fun v : mmg1EpochStepSpace ↦
        ‖bgTrueParam1 lamBg - bgTruncEstimator μH lamMax ε p.1
          (fun i : Fin (nStep k) ↦ mmg1TaggedSojournFromDelay p.2 p.1 lamBg v i.1)‖ ^ 2) =
      bgEpochErrSq μH lamMax ε lamBg (nStep k) p := rfl
  rw [← hSlice_eq]
  exact ⟨hInt_base, hLe_base⟩

/-- **Lemma 8 (`\label{lem:theta_BG}`, conditional filtration MSE bound under strict margin)**:
specialization of `bg_condExp_theta_MSE_of_le` under $\lambda_{\mathrm{bg}} + \lambda_{\max} <
1/\mathbb{E}[H] - \epsilon$. -/
theorem bg_condExp_theta_MSE {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {μH : Measure ℝ} [IsProbabilityMeasure μH]
    (hsupp : μH (Set.Iio 0) = 0) (hH2 : MemLp id 2 μH) {lamMin lamMax lamBg w ε : ℝ}
    (hlamMin : 0 < lamMin) (hlamLe : lamMin ≤ lamMax) (hlamBg : 0 ≤ lamBg) (hw : 0 ≤ w)
    (hε : 0 < ε) (hlt : lamBg + lamMax < (∫ h, h ∂μH)⁻¹ - ε)
    {ℱ : Filtration ℕ mΩ} {lamStep dStep : ℕ → Ω → ℝ} {nStep : ℕ → ℕ}
    {U : ℕ → Ω → mmg1EpochStepSpace}
    (hnStep_pos : ∀ k, 0 < nStep k)
    (hlamStep_meas : ∀ k, StronglyMeasurable[ℱ k] (lamStep k))
    (hlamStep_mem : ∀ k ω, lamStep k ω ∈ allowableInterval lamMin lamMax)
    (hdStep_meas : ∀ k, StronglyMeasurable[ℱ k] (dStep k))
    (hdStep_mem : ∀ k ω, dStep k ω ∈ Set.Icc 0 w)
    (hU_meas : ∀ k, Measurable[ℱ (k + 1)] (U k))
    (hU_law : ∀ k, HasLaw (U k) (mmg1BaseLaw μH) P)
    (hU_indep : ∀ k, ProbabilityTheory.Indep (ℱ k)
      (MeasurableSpace.comap (U k) inferInstance) P) :
    ∃ C₂ > 0, ∀ k : ℕ,
      let θHat : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦
        bgTruncEstimator μH lamMax ε (lamStep k ω)
          (fun i : Fin (nStep k) ↦
            mmg1TaggedSojournFromDelay (dStep k ω) (lamStep k ω) lamBg (U k ω) i.1)
      Integrable (fun ω ↦ ‖bgTrueParam1 lamBg - θHat ω‖ ^ 2) P ∧
        (P[fun ω ↦ ‖bgTrueParam1 lamBg - θHat ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
          fun _ ↦ C₂ / (nStep k : ℝ)) :=
  bg_condExp_theta_MSE_of_le hsupp hH2 hlamMin hlamLe hlamBg hw hε hlt.le hnStep_pos hlamStep_meas
    hlamStep_mem hdStep_meas hdStep_mem hU_meas hU_law hU_indep

end Papers.arxiv_2610_13142
