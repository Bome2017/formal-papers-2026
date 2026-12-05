module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Mourrat, Loucas
   Pillaud-Vivien, "Oscillating solutions to the mean-field Langevin descent-ascent flow",
   arXiv:2604.11134, https://arxiv.org/abs/2604.11134. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2604_11134.Bootstrap

import PaperLib.Probability.BrownianMotion.BesselProcess
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Main Oscillation Theorem and Joint Non-Vacuity Witnesses for MFL-DA

Main non-convergence and limit-cycle tracking theorem (`Theorem 1.1`, `\label{t.main}`) and
constructive joint non-vacuity witnesses for Jean-Christophe Mourrat and Loucas Pillaud-Vivien,
*Oscillating solutions to the mean-field Langevin descent-ascent flow* (`arXiv:2604.11134`,
`wasserstein_gda.tex`).

## Main declarations

- `deterministic_limitCycle_init_satisfies_bootstrap`: shows that deterministic initializations on
  $\mathscr{C}_\alpha$ jointly satisfy every initial hypothesis of the bootstrap induction.
- `main_oscillating_mfl_da`: Theorem 1.1 (`\label{t.main}`), establishing uniform-in-window
  mean-square tracking $\mathbb{E}[|X_t - \bar m_t|^2] + \mathbb{E}[|Y_t - \bar n_t|^2] \le \delta$,
  permanent separation from the origin with full clockwise/counterclockwise oscillation of the means
  $(m_t, n_t)$, and non-convergence of the marginal laws $(\mu_t, \nu_t)$ as $t \to \infty$.
- `exists_det_mfl_da_solution`: canonical two-dimensional Wiener-space realization of an
  `IsMFLDASolution` (`\label{e.SDEexplicit}`) at $\varepsilon = 0$ initialized on
  $\mathscr{C}_\alpha$ with independent Brownian drivers `(B, B')`.
- `exists_wiener_diffusion_witness`: canonical two-dimensional Wiener-space witness for arbitrary
  $\varepsilon \ge 0$ realizing the stochastic diffusion term $\sqrt{2\varepsilon} \, dB_t$ and
  $\sqrt{2\varepsilon} \, dB'_t$ as genuine Itô processes driven by independent Brownian motions.

## Source correspondence

- Theorem 1.1 (`\label{t.main}`) in Section 1 and Section 3 of
  `wasserstein_gda.tex`.
- Section 4 (`\label{s.experiments}`) contains numerical Euler–Maruyama particle simulations and
  plots (no formal mathematical theorems).

-/

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2604_11134

public section

/-! ### Mean-square decomposition, limit-cycle crossings, and weak non-convergence helpers -/

private lemma sq_sub_integral_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : Integrable f P) (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) (c : ℝ) :
    let m : ℝ := ∫ ω, f ω ∂P
    Integrable (fun ω ↦ (f ω - c) ^ 2) P ∧
      ∫ ω, (f ω - c) ^ 2 ∂P = (∫ ω, (f ω - m) ^ 2 ∂P) + (m - c) ^ 2 := by
  intro m
  have hint_c : Integrable (fun ω ↦ (f ω - c) ^ 2) P := by
    have hpt (ω : Ω) : f ω ^ 2 - 2 * c * f ω + c ^ 2 = (f ω - c) ^ 2 := by ring
    exact (((hf2.sub (hf.const_mul (2 * c))).add (integrable_const (c ^ 2))).congr
      (.of_forall hpt))
  have hint_m : Integrable (fun ω ↦ (f ω - m) ^ 2) P := by
    have hpt (ω : Ω) : f ω ^ 2 - 2 * m * f ω + m ^ 2 = (f ω - m) ^ 2 := by ring
    exact (((hf2.sub (hf.const_mul (2 * m))).add (integrable_const (m ^ 2))).congr
      (.of_forall hpt))
  have hval (d : ℝ) : ∫ ω, (f ω - d) ^ 2 ∂P = (∫ ω, f ω ^ 2 ∂P) - 2 * d * m + d ^ 2 := by
    have hpt (ω : Ω) : (f ω - d) ^ 2 = f ω ^ 2 - 2 * d * f ω + d ^ 2 := by ring
    simp_rw [hpt]
    rw [integral_add (f := fun ω ↦ f ω ^ 2 - 2 * d * f ω) (g := fun _ ↦ d ^ 2)
        (hf2.sub (hf.const_mul (2 * d))) (integrable_const (d ^ 2)),
      integral_sub (f := fun ω ↦ f ω ^ 2) (g := fun ω ↦ 2 * d * f ω)
        hf2 (hf.const_mul (2 * d)),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine ⟨hint_c, ?_⟩
  rw [hval c, hval m]
  ring

private lemma limitCycle_crossing_times {α : ℝ} (hα : 1 ≤ α)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ_traj : IsDetTrajectory α γ)
    (hγ_range : Set.range γ = limitCycle α)
    (hγ_per : Function.Periodic γ (limitCyclePeriod α)) (t₀ : ℝ) :
    ∃ t₁ ∈ Set.Icc t₀ (t₀ + limitCyclePeriod α),
    ∃ t₂ ∈ Set.Icc t₀ (t₀ + limitCyclePeriod α),
    ∃ t₃ ∈ Set.Icc t₀ (t₀ + limitCyclePeriod α),
    ∃ t₄ ∈ Set.Icc t₀ (t₀ + limitCyclePeriod α),
      Real.sqrt 3 ≤ γ t₁ 0 ∧ γ t₂ 0 ≤ -Real.sqrt 3 ∧
      Real.sqrt 3 ≤ γ t₃ 1 ∧ γ t₄ 1 ≤ -Real.sqrt 3 := by
  set T := limitCyclePeriod α
  have hT : 0 < T := limitCyclePeriod_pos hα
  set rStar := limitCycleInitRadius α
  have hr_mem := limitCycleInitRadius_mem_Icc hα
  set pStar := planarPt rStar 0
  have hpStar_mem : pStar ∈ limitCycle α := by
    rw [limitCycle_eq_image_Icc hα]
    exact ⟨0, ⟨le_rfl, hT.le⟩, limitCycleTrajectory_zero⟩
  rw [← hγ_range] at hpStar_mem
  obtain ⟨u₀, hu₀⟩ := hpStar_mem
  have hshift_eq : ∀ s ∈ Set.Icc 0 T, γ (u₀ + s) = limitCycleTrajectory α s := by
    intro s hs
    have hfwd : IsForwardDetTrajectory α (fun u ↦ γ (u + u₀)) :=
      (isForwardDetTrajectory_iff α _).mpr fun u _ ↦ (hγ_traj.shift u₀ u).hasDerivWithinAt
    have h0 : γ (0 + u₀) = pStar := by rw [zero_add]; exact hu₀
    have heq := eqOn_detTrajectory_of_isForwardDetTrajectory h0 hfwd hs.1
    rw [add_comm s u₀] at heq
    rw [heq, ← limitCycleTrajectory_eq_detTrajectory_of_mem_Icc hα hs]
  have hu1 : γ u₀ 0 = rStar := by
    have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hu₀
    simpa [pStar] using h
  have hu2 : γ (u₀ + T / 2) 0 = -rStar := by
    have h := hshift_eq (T / 2) ⟨by positivity, by linarith⟩
    rw [show (T / 2 : ℝ) = 0 + T / 2 by ring, limitCycleTrajectory_add_half_period hα 0,
      limitCycleTrajectory_zero] at h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    simpa [pStar] using h0
  have hu3 : γ (u₀ + T / 4) 1 = rStar := by
    have h := hshift_eq (T / 4) ⟨by positivity, by linarith⟩
    rw [show (T / 4 : ℝ) = 0 + T / 4 by ring, limitCycleTrajectory_add_quarter_period hα 0,
      limitCycleTrajectory_zero] at h
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
    simpa [pStar] using h1
  have hu4 : γ (u₀ + 3 * T / 4) 1 = -rStar := by
    have h := hshift_eq (3 * T / 4) ⟨by positivity, by linarith⟩
    have harg : limitCycleTrajectory α (3 * T / 4) = -rot90 (limitCycleTrajectory α 0) := by
      rw [show (3 * T / 4 : ℝ) = T / 4 + T / 2 by ring,
        limitCycleTrajectory_add_half_period hα (T / 4),
        show (T / 4 : ℝ) = 0 + T / 4 by ring,
        limitCycleTrajectory_add_quarter_period hα 0]
    rw [harg, limitCycleTrajectory_zero] at h
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
    simpa [pStar] using h1
  have wrapWindow : ∀ u : ℝ, ∃ t ∈ Set.Icc t₀ (t₀ + T), γ t = γ u := by
    intro u
    let m : ℤ := ⌊(u - t₀) / T⌋
    let t : ℝ := u - (m : ℝ) * T
    have hfl := Int.floor_le ((u - t₀) / T)
    have hlt := Int.lt_floor_add_one ((u - t₀) / T)
    have hm_le : (m : ℝ) * T ≤ u - t₀ := (le_div_iff₀ hT).mp hfl
    have hm_lt : u - t₀ < ((m : ℝ) + 1) * T := (div_lt_iff₀ hT).mp hlt
    have ht_mem : t ∈ Set.Icc t₀ (t₀ + T) := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
    have hper : γ (t + (m : ℝ) * T) = γ t := by
      simpa [zsmul_eq_mul] using (hγ_per.int_mul m t)
    refine ⟨t, ht_mem, ?_⟩
    rw [← hper]
    congr 1
    dsimp [t]
    ring
  obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := wrapWindow u₀
  obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ := wrapWindow (u₀ + T / 2)
  obtain ⟨t₃, ht₃_mem, ht₃_eq⟩ := wrapWindow (u₀ + T / 4)
  obtain ⟨t₄, ht₄_mem, ht₄_eq⟩ := wrapWindow (u₀ + 3 * T / 4)
  refine ⟨t₁, ht₁_mem, t₂, ht₂_mem, t₃, ht₃_mem, t₄, ht₄_mem, ?_, ?_, ?_, ?_⟩
  · rw [ht₁_eq, hu1]; exact hr_mem.1
  · rw [ht₂_eq, hu2]; linarith [hr_mem.1]
  · rw [ht₃_eq, hu3]; exact hr_mem.1
  · rw [ht₄_eq, hu4]; linarith [hr_mem.1]

private noncomputable def truncLinearBC (B : ℝ) (hB : 0 ≤ B) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x : ℝ ↦ max (-B) (min B x), continuous_const.max (continuous_const.min continuous_id)⟩
    (2 * B) fun x y ↦ by
      have hbd (z : ℝ) : |max (-B) (min B z)| ≤ B := by
        rw [abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      rw [Real.dist_eq]
      change |max (-B) (min B x) - max (-B) (min B y)| ≤ 2 * B
      exact (abs_sub _ _).trans (by linarith [hbd x, hbd y])

private lemma truncLinearBC_apply (B : ℝ) (hB : 0 ≤ B) (x : ℝ) :
    truncLinearBC B hB x = max (-B) (min B x) := rfl

private lemma abs_truncLinearBC_sub_le (B : ℝ) (hB : 0 < B) (x : ℝ) :
    |truncLinearBC B hB.le x - x| ≤ x ^ 2 / B := by
  rw [truncLinearBC_apply]
  rcases le_total x (-B) with hxlo | hxlo
  · have hmin : min B x = x := min_eq_right (by linarith)
    have hmax : max (-B) x = -B := max_eq_left hxlo
    rw [hmin, hmax]
    have hpos : 0 ≤ -B - x := by linarith
    rw [abs_of_nonneg hpos, le_div_iff₀ hB]
    nlinarith
  · rcases le_total x B with hxhi | hxhi
    · have hmin : min B x = x := min_eq_right hxhi
      have hmax : max (-B) x = x := max_eq_right hxlo
      rw [hmin, hmax, sub_self, abs_zero]
      positivity
    · have hmin : min B x = B := min_eq_left hxhi
      have hmax : max (-B) B = B := max_eq_right (by linarith)
      rw [hmin, hmax]
      have hnonpos : B - x ≤ 0 := by linarith
      rw [abs_of_nonpos hnonpos, le_div_iff₀ hB]
      nlinarith

private lemma not_tendsto_measure_of_oscillating_mean {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ}
    (hZ_meas : ∀ t : ℝ≥0, StronglyMeasurable (Z t))
    (hZ1 : ∀ t : ℝ≥0, Integrable (Z t) P)
    (hZ2 : ∀ t : ℝ≥0, Integrable (fun ω ↦ Z t ω ^ 2) P)
    (hZ2_le : ∀ t : ℝ≥0, ∫ ω, Z t ω ^ 2 ∂P ≤ 8)
    {T : ℝ}
    (hosc : ∀ t₀ : ℝ≥0,
      ∃ t₁ ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + T),
      ∃ t₂ ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + T),
        3 / 2 ≤ meanProcess P Z t₁.toNNReal ∧ meanProcess P Z t₂.toNNReal ≤ -3 / 2) :
    ¬ ∃ μ_inf : ProbabilityMeasure ℝ,
      Tendsto (fun t : ℝ≥0 ↦ (P.toProbabilityMeasure).map (Z t)) atTop (𝓝 μ_inf) := by
  rintro ⟨μ_inf, hlim⟩
  let φ : ℝ →ᵇ ℝ := truncLinearBC 32 (by norm_num)
  have htend := (MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) φ
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨t₀, ht₀⟩ := htend (1 / 4) (by norm_num)
  obtain ⟨t₁, ht₁_mem, t₂, ht₂_mem, hm₁, hm₂⟩ := hosc t₀
  have hint_diff (t : ℝ≥0) :
      |∫ y, φ y ∂(((P.toProbabilityMeasure).map (Z t) : ProbabilityMeasure ℝ) : Measure ℝ) -
          meanProcess P Z t| ≤ 1 / 4 := by
    have hmap :
        ∫ y, φ y ∂(((P.toProbabilityMeasure).map (Z t) : ProbabilityMeasure ℝ) : Measure ℝ) =
          ∫ ω, φ (Z t ω) ∂P := by
      rw [ProbabilityMeasure.toMeasure_map]
      exact MeasureTheory.integral_map (hZ_meas t).measurable.aemeasurable
        (φ.continuous.stronglyMeasurable.aestronglyMeasurable)
    have hφ_int : Integrable (fun ω ↦ φ (Z t ω)) P :=
      (integrable_const (32 : ℝ)).mono'
        ((φ.continuous.measurable.comp (hZ_meas t).measurable).aestronglyMeasurable)
        (.of_forall fun ω ↦ by
          change |truncLinearBC 32 (by norm_num) (Z t ω)| ≤ 32
          rw [truncLinearBC_apply, abs_le]
          exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)
    have hsub_int : Integrable (fun ω ↦ φ (Z t ω) - Z t ω) P := hφ_int.sub (hZ1 t)
    have hsq_int : Integrable (fun ω ↦ Z t ω ^ 2 / 32) P := (hZ2 t).div_const 32
    rw [hmap, meanProcess_apply, ← integral_sub hφ_int (hZ1 t)]
    refine abs_integral_le_integral_abs.trans ?_
    have hpt : ∫ ω, |φ (Z t ω) - Z t ω| ∂P ≤ ∫ ω, Z t ω ^ 2 / 32 ∂P :=
      integral_mono_ae hsub_int.abs hsq_int
        (.of_forall fun ω ↦ abs_truncLinearBC_sub_le 32 (by norm_num) (Z t ω))
    have hdiv : ∫ ω, Z t ω ^ 2 / 32 ∂P ≤ 1 / 4 := by
      rw [integral_div]
      linarith [hZ2_le t]
    exact hpt.trans hdiv
  have ht₁_ge : t₀ ≤ t₁.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (t₀.coe_nonneg.trans ht₁_mem.1)]
    exact ht₁_mem.1
  have ht₂_ge : t₀ ≤ t₂.toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (t₀.coe_nonneg.trans ht₂_mem.1)]
    exact ht₂_mem.1
  have hd₁ := ht₀ t₁.toNNReal ht₁_ge
  have hd₂ := ht₀ t₂.toNNReal ht₂_ge
  rw [Real.dist_eq] at hd₁ hd₂
  have hi₁ := hint_diff t₁.toNNReal
  have hi₂ := hint_diff t₂.toNNReal
  linarith [abs_le.mp hi₁, abs_le.mp hi₂, abs_le.mp hd₁.le, abs_le.mp hd₂.le]

/-! ### Joint bootstrap-hypothesis satisfaction and Theorem 1.1 (`\label{t.main}`) -/

/-- Deterministic initial conditions on the limit cycle $\mathscr{C}_\alpha$ jointly satisfy
every initial bound required by the inductive bootstrap theorem. -/
theorem deterministic_limitCycle_init_satisfies_bootstrap {α : ℝ} (hα : 1 ≤ α) (k : ℝ)
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ≥0 → Ω → ℝ}
    (hdet : ∃ p₀ ∈ limitCycle α, ∀ᵐ ω ∂P, X 0 ω = p₀ 0 ∧ Y 0 ω = p₀ 1) :
    (∀ᵐ ω ∂P, X 0 ω ^ 2 + Y 0 ω ^ 2 ≤ 8) ∧
    ∫ ω, centeredProcess P X 0 ω ^ 2 ∂P ≤ α ^ (-k) ∧
    ∫ ω, centeredProcess P Y 0 ω ^ 2 ∂P ≤ α ^ (-k) ∧
    Metric.infDist (planarPt (meanProcess P X 0) (meanProcess P Y 0))
      (limitCycle α) ≤ α ^ (1 - k) := by
  obtain ⟨p₀, hp₀_mem, hp₀_ae⟩ := hdet
  have hp₀_ann : p₀ ∈ annulus := limitCycle_subset_annulus hα hp₀_mem
  rw [mem_annulus_iff, norm_sq_eq_sum_sq] at hp₀_ann
  have hinit8 : ∀ᵐ ω ∂P, X 0 ω ^ 2 + Y 0 ω ^ 2 ≤ 8 := by
    filter_upwards [hp₀_ae] with ω hω
    rw [hω.1, hω.2]
    linarith [hp₀_ann.2]
  have hmX0 : meanProcess P X 0 = p₀ 0 := by
    rw [meanProcess_apply, integral_congr_ae (hp₀_ae.mono fun _ h ↦ h.1),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hmY0 : meanProcess P Y 0 = p₀ 1 := by
    rw [meanProcess_apply, integral_congr_ae (hp₀_ae.mono fun _ h ↦ h.2),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hvarX0 : ∫ ω, centeredProcess P X 0 ω ^ 2 ∂P = 0 := by
    have hae : (fun ω ↦ centeredProcess P X 0 ω ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hp₀_ae] with ω hω
      rw [centeredProcess_apply, hmX0, hω.1, sub_self, zero_pow two_ne_zero]
    rw [integral_congr_ae hae, integral_zero]
  have hvarY0 : ∫ ω, centeredProcess P Y 0 ω ^ 2 ∂P = 0 := by
    have hae : (fun ω ↦ centeredProcess P Y 0 ω ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hp₀_ae] with ω hω
      rw [centeredProcess_apply, hmY0, hω.2, sub_self, zero_pow two_ne_zero]
    rw [integral_congr_ae hae, integral_zero]
  have hdist0 : Metric.infDist (planarPt (meanProcess P X 0) (meanProcess P Y 0))
      (limitCycle α) = 0 := by
    rw [hmX0, hmY0, planarPt_self]
    exact Metric.infDist_zero_of_mem hp₀_mem
  have hα_pos : 0 < α := by linarith
  refine ⟨hinit8, ?_, ?_, ?_⟩
  · rw [hvarX0]; exact Real.rpow_nonneg hα_pos.le _
  · rw [hvarY0]; exact Real.rpow_nonneg hα_pos.le _
  · rw [hdist0]; exact Real.rpow_nonneg hα_pos.le _

/-- For every accuracy parameter $\delta \in (0, 1]$, sufficiently large coupling $\alpha \ge 1$,
and sufficiently small regularization $\varepsilon > 0$, any MFL-DA solution initialized
deterministically on the deterministic limit cycle $\mathscr{C}_\alpha$ tracks a parameterization
of $\mathscr{C}_\alpha$ in mean square within $\delta$ on every period window
$[t_0, t_0 + T_\alpha]$, keeps its mean away from the origin while oscillating across $[-1, 1]$
in both coordinates, and has non-convergent marginal laws $\mu_t, \nu_t$ as $t \to \infty$. -/
theorem main_oscillating_mfl_da :
    ∀ δ : ℝ, δ ∈ Set.Ioc (0 : ℝ) 1 →
      ∃ α₀ : ℝ, 1 ≤ α₀ ∧ ∀ α : ℝ, α₀ ≤ α →
        ∃ ε₀ : ℝ, ε₀ ∈ Set.Ioc (0 : ℝ) 1 ∧ ∀ ε : ℝ, ε ∈ Set.Ioc (0 : ℝ) ε₀ →
          ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
            {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
            {X Y : ℝ≥0 → Ω → ℝ},
            IsMFLDASolution ℱ B B' P α ε X Y →
            (∃ p₀ ∈ limitCycle α, ∀ᵐ ω ∂P, X 0 ω = p₀ 0 ∧ Y 0 ω = p₀ 1) →
            (∀ t₀ : ℝ≥0, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
              IsDetTrajectory α γ ∧ Set.range γ = limitCycle α ∧
              Function.Periodic γ (limitCyclePeriod α) ∧
              ∀ t ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + limitCyclePeriod α),
                Integrable (fun ω ↦ (X t.toNNReal ω - γ t 0) ^ 2) P ∧
                Integrable (fun ω ↦ (Y t.toNNReal ω - γ t 1) ^ 2) P ∧
                (∫ ω, (X t.toNNReal ω - γ t 0) ^ 2 ∂P) +
                  (∫ ω, (Y t.toNNReal ω - γ t 1) ^ 2 ∂P) ≤ δ) ∧
            ((∀ t : ℝ≥0, 3 / 2 ≤ ‖planarPt (meanProcess P X t) (meanProcess P Y t)‖) ∧
              ∀ t₀ : ℝ≥0,
                ∃ t₁ ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + limitCyclePeriod α),
                ∃ t₂ ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + limitCyclePeriod α),
                ∃ t₃ ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + limitCyclePeriod α),
                ∃ t₄ ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + limitCyclePeriod α),
                  1 ≤ meanProcess P X t₁.toNNReal ∧ meanProcess P X t₂.toNNReal ≤ -1 ∧
                  1 ≤ meanProcess P Y t₃.toNNReal ∧ meanProcess P Y t₄.toNNReal ≤ -1) ∧
            ((¬ ∃ μ_inf : ProbabilityMeasure ℝ,
                Tendsto (fun t : ℝ≥0 ↦ (P.toProbabilityMeasure).map (X t)) atTop (𝓝 μ_inf)) ∧
              (¬ ∃ ν_inf : ProbabilityMeasure ℝ,
                Tendsto (fun t : ℝ≥0 ↦ (P.toProbabilityMeasure).map (Y t)) atTop (𝓝 ν_inf))) := by
  intro δ hδ
  obtain ⟨α_boot, hα_boot1, hboot_α⟩ := bootstrap_all_times 2 (by norm_num)
  let α₀ : ℝ := max α_boot (max (5 * bootstrapCycleConst) ((4 + bootstrapCycleConst ^ 2) / δ + 1))
  have hα₀1 : 1 ≤ α₀ := hα_boot1.trans (le_max_left _ _)
  refine ⟨α₀, hα₀1, fun α hα ↦ ?_⟩
  have hα_boot : α_boot ≤ α := (le_max_left _ _).trans hα
  have hα1 : 1 ≤ α := hα₀1.trans hα
  have hα_pos : 0 < α := by linarith
  have hα_5c : 5 * bootstrapCycleConst ≤ α :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hα)
  have hα_sq_δ : (4 + bootstrapCycleConst ^ 2) / δ + 1 ≤ α :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hα)
  obtain ⟨ε₀, hε₀_mem, hboot_ε⟩ := hboot_α α hα_boot
  refine ⟨ε₀, hε₀_mem, fun ε hε {Ω mΩ ℱ B B' P} _ {X Y} hsol hdet ↦ ?_⟩
  have hε1 : ε ∈ Set.Ioc (0 : ℝ) 1 := ⟨hε.1, hε.2.trans hε₀_mem.2⟩
  obtain ⟨hinit8, hx0, hy0, hp0⟩ :=
    deterministic_limitCycle_init_satisfies_bootstrap hα1 2 hdet
  obtain ⟨hall, hwin⟩ := hboot_ε ε hε hsol hinit8 hx0 hy0 hp0
  have hC_inv : bootstrapCycleConst * α ^ (1 - (2 : ℝ)) ≤ 1 / 5 := by
    have hexp : α ^ (1 - (2 : ℝ)) = α⁻¹ := by
      rw [show (1 - (2 : ℝ)) = (-1 : ℝ) by ring, Real.rpow_neg_one]
    rw [hexp, ← div_eq_mul_inv, div_le_iff₀ hα_pos]
    linarith
  have hC_sq_δ : (4 + bootstrapCycleConst ^ 2) * α ^ (-(2 : ℝ)) ≤ δ := by
    have hα_sq : (4 + bootstrapCycleConst ^ 2) / δ ≤ α ^ 2 := by
      have h1 : α ≤ α ^ 2 := by nlinarith
      linarith
    have hrpow : α ^ (-(2 : ℝ)) = (α ^ 2)⁻¹ := by
      rw [Real.rpow_neg hα_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hrpow, ← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos hα_pos)]
    exact (div_le_iff₀ hδ.1).mp hα_sq |>.trans_eq (by ring)
  have htrack_res : ∀ t₀ : ℝ≥0, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      IsDetTrajectory α γ ∧ Set.range γ = limitCycle α ∧
      Function.Periodic γ (limitCyclePeriod α) ∧
      ∀ t ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + limitCyclePeriod α),
        Integrable (fun ω ↦ (X t.toNNReal ω - γ t 0) ^ 2) P ∧
        Integrable (fun ω ↦ (Y t.toNNReal ω - γ t 1) ^ 2) P ∧
        (∫ ω, (X t.toNNReal ω - γ t 0) ^ 2 ∂P) +
          (∫ ω, (Y t.toNNReal ω - γ t 1) ^ 2 ∂P) ≤ δ := by
    intro t₀
    obtain ⟨γ, hγ_traj, hγ_range, hγ_per, hγ_track⟩ := hwin t₀
    refine ⟨γ, hγ_traj, hγ_range, hγ_per, fun t ht ↦ ?_⟩
    obtain ⟨-, -, hXq, hYq, -, -⟩ :=
      centered_process_integrable_up_to_six hε.1.le hsol hinit8 t.toNNReal
    have hX1 : Integrable (X t.toNNReal) P := by simpa using hXq 1 (by omega)
    have hX2 : Integrable (fun ω ↦ X t.toNNReal ω ^ 2) P := hXq 2 (by omega)
    have hY1 : Integrable (Y t.toNNReal) P := by simpa using hYq 1 (by omega)
    have hY2 : Integrable (fun ω ↦ Y t.toNNReal ω ^ 2) P := hYq 2 (by omega)
    obtain ⟨hintX, heqX⟩ := sq_sub_integral_eq hX1 hX2 (γ t 0)
    obtain ⟨hintY, heqY⟩ := sq_sub_integral_eq hY1 hY2 (γ t 1)
    have hvX := (hall t.toNNReal).1
    have hvY := (hall t.toNNReal).2.1
    have hdist_sq : (meanProcess P X t.toNNReal - γ t 0) ^ 2 +
        (meanProcess P Y t.toNNReal - γ t 1) ^ 2 ≤ bootstrapCycleConst ^ 2 * α ^ (-(2 : ℝ)) := by
      have hnorm := hγ_track t ht
      have hsq : ‖planarPt (meanProcess P X t.toNNReal) (meanProcess P Y t.toNNReal) - γ t‖ ^ 2 ≤
          (bootstrapCycleConst * α ^ (1 - (2 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have hnorm_sum : ‖planarPt (meanProcess P X t.toNNReal) (meanProcess P Y t.toNNReal) -
            γ t‖ ^ 2 =
          (meanProcess P X t.toNNReal - γ t 0) ^ 2 +
            (meanProcess P Y t.toNNReal - γ t 1) ^ 2 := by
        simp [norm_sq_eq_sum_sq, PiLp.sub_apply]
      have hrpow_sq : (bootstrapCycleConst * α ^ (1 - (2 : ℝ))) ^ 2 =
          bootstrapCycleConst ^ 2 * α ^ (-(2 : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast (α ^ (1 - (2 : ℝ))) 2, ← Real.rpow_mul hα_pos.le]
        congr 1; congr 1; push_cast; ring
      rw [hnorm_sum, hrpow_sq] at hsq
      exact hsq
    refine ⟨hintX, hintY, ?_⟩
    rw [heqX, heqY]
    change (∫ ω, centeredProcess P X t.toNNReal ω ^ 2 ∂P) +
        (meanProcess P X t.toNNReal - γ t 0) ^ 2 +
        ((∫ ω, centeredProcess P Y t.toNNReal ω ^ 2 ∂P) +
          (meanProcess P Y t.toNNReal - γ t 1) ^ 2) ≤ δ
    linarith
  have hsqrt3_gt : 17 / 10 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have haway : ∀ t : ℝ≥0, 3 / 2 ≤ ‖planarPt (meanProcess P X t) (meanProcess P Y t)‖ := by
    intro t
    obtain ⟨γ, _, hγ_range, _, hγ_track⟩ := hwin t
    have ht_mem : (t : ℝ) ∈ Set.Icc (t : ℝ) ((t : ℝ) + limitCyclePeriod α) :=
      ⟨le_rfl, by linarith [limitCyclePeriod_pos hα1]⟩
    have hdiff := (hγ_track (t : ℝ) ht_mem).trans hC_inv
    rw [Real.toNNReal_coe] at hdiff
    have hγ_mem : γ (t : ℝ) ∈ annulus := limitCycle_subset_annulus hα1 (hγ_range ▸ ⟨t, rfl⟩)
    rw [mem_annulus_iff] at hγ_mem
    have hγ_norm : Real.sqrt 3 ≤ ‖γ (t : ℝ)‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hγ_mem.1
    have htri := norm_sub_norm_le (γ (t : ℝ)) (planarPt (meanProcess P X t) (meanProcess P Y t))
    rw [norm_sub_rev] at htri
    linarith
  have hosc_strong : ∀ t₀ : ℝ≥0,
      ∃ t₁ ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + limitCyclePeriod α),
      ∃ t₂ ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + limitCyclePeriod α),
      ∃ t₃ ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + limitCyclePeriod α),
      ∃ t₄ ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + limitCyclePeriod α),
        3 / 2 ≤ meanProcess P X t₁.toNNReal ∧ meanProcess P X t₂.toNNReal ≤ -3 / 2 ∧
        3 / 2 ≤ meanProcess P Y t₃.toNNReal ∧ meanProcess P Y t₄.toNNReal ≤ -3 / 2 := by
    intro t₀
    obtain ⟨γ, hγ_traj, hγ_range, hγ_per, hγ_track⟩ := hwin t₀
    obtain ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, t₄, ht₄, hc₁, hc₂, hc₃, hc₄⟩ :=
      limitCycle_crossing_times hα1 hγ_traj hγ_range hγ_per t₀
    have hcomp (t : ℝ) (ht : t ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + limitCyclePeriod α)) :
        |meanProcess P X t.toNNReal - γ t 0| ≤ 1 / 5 ∧
        |meanProcess P Y t.toNNReal - γ t 1| ≤ 1 / 5 := by
      have hn := (hγ_track t ht).trans hC_inv
      exact ⟨(PiLp.norm_apply_le _ 0).trans hn, (PiLp.norm_apply_le _ 1).trans hn⟩
    refine ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, t₄, ht₄, ?_, ?_, ?_, ?_⟩
    · linarith [(abs_le.mp (hcomp t₁ ht₁).1).1]
    · linarith [(abs_le.mp (hcomp t₂ ht₂).1).2]
    · linarith [(abs_le.mp (hcomp t₃ ht₃).2).1]
    · linarith [(abs_le.mp (hcomp t₄ ht₄).2).2]
  have hosc : ∀ t₀ : ℝ≥0,
      ∃ t₁ ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + limitCyclePeriod α),
      ∃ t₂ ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + limitCyclePeriod α),
      ∃ t₃ ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + limitCyclePeriod α),
      ∃ t₄ ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + limitCyclePeriod α),
        1 ≤ meanProcess P X t₁.toNNReal ∧ meanProcess P X t₂.toNNReal ≤ -1 ∧
        1 ≤ meanProcess P Y t₃.toNNReal ∧ meanProcess P Y t₄.toNNReal ≤ -1 := by
    intro t₀
    obtain ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, t₄, ht₄, h1, h2, h3, h4⟩ := hosc_strong t₀
    exact ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, t₄, ht₄, by linarith, by linarith, by linarith, by linarith⟩
  have hX_meas (t : ℝ≥0) : StronglyMeasurable (X t) :=
    (hsol.isItoProcess_X.stronglyAdapted_X t).mono (ℱ.le t)
  have hY_meas (t : ℝ≥0) : StronglyMeasurable (Y t) :=
    (hsol.isItoProcess_Y.stronglyAdapted_X t).mono (ℱ.le t)
  have hinit_int2 : Integrable (fun ω ↦ X 0 ω ^ 2 + Y 0 ω ^ 2) P :=
    (ae_init_sq_sum_le_eight hsol hinit8).1
  have hinit_le8 : ∫ ω, (X 0 ω ^ 2 + Y 0 ω ^ 2) ∂P ≤ 8 :=
    (ae_init_sq_sum_le_eight hsol hinit8).2
  have h2mom (t : ℝ≥0) := second_moment_control hα_pos.le hε1 hsol hinit_int2 t
  have hX_int (t : ℝ≥0) : Integrable (X t) P := by
    simpa using (centered_process_integrable_up_to_six hε.1.le hsol hinit8 t).2.2.1 1 (by omega)
  have Y_int (t : ℝ≥0) : Integrable (Y t) P := by
    simpa using (centered_process_integrable_up_to_six hε.1.le hsol hinit8 t).2.2.2.1 1 (by omega)
  have hX2_int (t : ℝ≥0) : Integrable (fun ω ↦ X t ω ^ 2) P :=
    (centered_process_integrable_up_to_six hε.1.le hsol hinit8 t).2.2.1 2 (by omega)
  have hY2_int (t : ℝ≥0) : Integrable (fun ω ↦ Y t ω ^ 2) P :=
    (centered_process_integrable_up_to_six hε.1.le hsol hinit8 t).2.2.2.1 2 (by omega)
  have hX2_le (t : ℝ≥0) : ∫ ω, X t ω ^ 2 ∂P ≤ 8 := by
    have hnn : 0 ≤ ∫ ω, Y t ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hsum := (h2mom t).2
    rw [integral_add (hX2_int t) (hY2_int t), max_eq_left hinit_le8] at hsum
    linarith
  have hY2_le (t : ℝ≥0) : ∫ ω, Y t ω ^ 2 ∂P ≤ 8 := by
    have hnn : 0 ≤ ∫ ω, X t ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hsum := (h2mom t).2
    rw [integral_add (hX2_int t) (hY2_int t), max_eq_left hinit_le8] at hsum
    linarith
  have hnonconv_X : ¬ ∃ μ_inf : ProbabilityMeasure ℝ,
      Tendsto (fun t : ℝ≥0 ↦ (P.toProbabilityMeasure).map (X t)) atTop (𝓝 μ_inf) :=
    not_tendsto_measure_of_oscillating_mean hX_meas hX_int hX2_int hX2_le
      fun t₀ ↦ by
        obtain ⟨t₁, ht₁, t₂, ht₂, _, _, _, _, h1, h2, _, _⟩ := hosc_strong t₀
        exact ⟨t₁, ht₁, t₂, ht₂, h1, h2⟩
  have hnonconv_Y : ¬ ∃ ν_inf : ProbabilityMeasure ℝ,
      Tendsto (fun t : ℝ≥0 ↦ (P.toProbabilityMeasure).map (Y t)) atTop (𝓝 ν_inf) :=
    not_tendsto_measure_of_oscillating_mean hY_meas Y_int hY2_int hY2_le
      fun t₀ ↦ by
        obtain ⟨_, _, _, _, t₃, ht₃, t₄, ht₄, _, _, h3, h4⟩ := hosc_strong t₀
        exact ⟨t₃, ht₃, t₄, ht₄, h3, h4⟩
  exact ⟨htrack_res, ⟨haway, hosc⟩, ⟨hnonconv_X, hnonconv_Y⟩⟩

/-! ### Constructive joint non-vacuity witnesses on canonical 2D Wiener space -/

/-- Canonical two-dimensional Wiener-space realization of the deterministic ($\varepsilon = 0$)
MFL-DA flow initialized on the limit cycle $\mathscr{C}_\alpha$, together with genuinely
independent Brownian drivers `(B, B')`. -/
theorem exists_det_mfl_da_solution {α : ℝ} (hα : 1 ≤ α) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (B B' : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y : ℝ≥0 → Ω → ℝ),
      IsMFLDASolution ℱ B B' P α 0 X Y ∧
        IndepFun (fun ω t ↦ B t ω) (fun ω t ↦ B' t ω) P ∧
        (∃ p₀ ∈ limitCycle α, ∀ᵐ ω ∂P, X 0 ω = p₀ 0 ∧ Y 0 ω = p₀ 1) := by
  let Ω := Fin 2 → ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := piGluedWienerMeasure (Fin 2)
  let B : ℝ≥0 → Ω → ℝ := piGluedWienerProcess (Fin 2) 0
  let B' : ℝ≥0 → Ω → ℝ := piGluedWienerProcess (Fin 2) 1
  have hmeas_joint : ∀ t : ℝ≥0,
      StronglyMeasurable (fun ω (i : Fin 2) ↦ piGluedWienerProcess (Fin 2) i t ω) :=
    fun t ↦ (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess t).comp (measurable_pi_apply i)).stronglyMeasurable
  let ℱ := Filtration.natural (fun u ω (i : Fin 2) ↦ piGluedWienerProcess (Fin 2) i u ω)
    hmeas_joint
  have hfilt := isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)
  have hB : IsFilteredPreBrownianReal ℱ B P := hfilt.coord_isFilteredPreBrownianReal 0
  have hB' : IsFilteredPreBrownianReal ℱ B' P := hfilt.coord_isFilteredPreBrownianReal 1
  have hindep_BM := isIndepBrownian_piGluedWienerProcess (Fin 2)
  have hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω) := hindep_BM.ae_continuous 0
  have hcB' : ∀ᵐ ω ∂P, Continuous (fun t ↦ B' t ω) := hindep_BM.ae_continuous 1
  let γ := limitCycleTrajectory α
  have hγ : IsDetTrajectory α γ := isDetTrajectory_limitCycleTrajectory hα
  let X : ℝ≥0 → Ω → ℝ := fun t _ ↦ γ t 0
  let Y : ℝ≥0 → Ω → ℝ := fun t _ ↦ γ t 1
  have hmX (t : ℝ≥0) : meanProcess P X t = γ t 0 := by
    simp only [meanProcess_apply, X, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hmY (t : ℝ≥0) : meanProcess P Y t = γ t 1 := by
    simp only [meanProcess_apply, Y, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hγ_cont : Continuous γ := hγ.continuous
  have hγ0_cont : Continuous (fun s : ℝ ↦ γ s 0) :=
    ((continuous_apply 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).comp hγ_cont
  have hγ1_cont : Continuous (fun s : ℝ ↦ γ s 1) :=
    ((continuous_apply 1).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).comp hγ_cont
  have hgX_cont : Continuous (fun t : ℝ≥0 ↦ driftVec α (γ t) 0) := by
    have h0 : Continuous (fun t : ℝ≥0 ↦ γ t 0) := hγ0_cont.comp NNReal.continuous_coe
    have h1 : Continuous (fun t : ℝ≥0 ↦ γ t 1) := hγ1_cont.comp NNReal.continuous_coe
    simp only [driftVec_apply_zero]
    fun_prop
  have hgY_cont : Continuous (fun t : ℝ≥0 ↦ driftVec α (γ t) 1) := by
    have h0 : Continuous (fun t : ℝ≥0 ↦ γ t 0) := hγ0_cont.comp NNReal.continuous_coe
    have h1 : Continuous (fun t : ℝ≥0 ↦ γ t 1) := hγ1_cont.comp NNReal.continuous_coe
    simp only [driftVec_apply_one]
    fun_prop
  have hIocX (t : ℝ≥0) : γ t 0 = γ 0 0 + ∫ s in Ioc (0 : ℝ) t, driftVec α (γ s.toNNReal) 0 := by
    have hint : IntervalIntegrable (fun s : ℝ ↦ driftVec α (γ s) 0) volume 0 (t : ℝ) := by
      have hc : Continuous (fun s : ℝ ↦ driftVec α (γ s) 0) := by
        simp only [driftVec_apply_zero]
        fun_prop
      exact hc.intervalIntegrable _ _
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ ↦ γ u 0) (driftVec α (γ s) 0) s := by
      intro s _
      exact (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.comp_hasDerivAt s (hγ s)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [intervalIntegral.integral_of_le t.coe_nonneg] at hftc
    have hcongr : ∫ s in Ioc (0 : ℝ) t, driftVec α (γ s) 0 =
        ∫ s in Ioc (0 : ℝ) t, driftVec α (γ s.toNNReal) 0 :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        simp only [Real.coe_toNNReal s hs.1.le]
    rw [← hcongr]
    linarith
  have hIocY (t : ℝ≥0) : γ t 1 = γ 0 1 + ∫ s in Ioc (0 : ℝ) t, driftVec α (γ s.toNNReal) 1 := by
    have hint : IntervalIntegrable (fun s : ℝ ↦ driftVec α (γ s) 1) volume 0 (t : ℝ) := by
      have hc : Continuous (fun s : ℝ ↦ driftVec α (γ s) 1) := by
        simp only [driftVec_apply_one]
        fun_prop
      exact hc.intervalIntegrable _ _
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ ↦ γ u 1) (driftVec α (γ s) 1) s := by
      intro s _
      exact (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt.comp_hasDerivAt s (hγ s)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [intervalIntegral.integral_of_le t.coe_nonneg] at hftc
    have hcongr : ∫ s in Ioc (0 : ℝ) t, driftVec α (γ s) 1 =
        ∫ s in Ioc (0 : ℝ) t, driftVec α (γ s.toNNReal) 1 :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        simp only [Real.coe_toNNReal s hs.1.le]
    rw [← hcongr]
    linarith
  have hitoX0 := isItoProcess_of_integral_Ioc hB hcB hgX_cont hIocX
  have hitoY0 := isItoProcess_of_integral_Ioc hB' hcB' hgY_cont hIocY
  have hdriftX_eq : (fun (t : ℝ≥0) (_ : Ω) ↦ driftVec α (γ t) 0) =
      fun t ω ↦ -α * meanProcess P Y t + X t ω - X t ω ^ 3 / 3 := by
    ext t ω; simp only [driftVec_apply_zero, hmY t, X]
  have hdriftY_eq : (fun (t : ℝ≥0) (_ : Ω) ↦ driftVec α (γ t) 1) =
      fun t ω ↦ α * meanProcess P X t + Y t ω - Y t ω ^ 3 / 3 := by
    ext t ω; simp only [driftVec_apply_one, hmX t, Y]
  have hdiff0_eq : (0 : ℝ≥0 → Ω → ℝ) = fun _ _ ↦ Real.sqrt (2 * 0) := by
    ext t ω; simp
  have hsol : IsMFLDASolution ℱ B B' P α 0 X Y := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← hdriftX_eq, ← hdiff0_eq]; exact hitoX0
    · rw [← hdriftY_eq, ← hdiff0_eq]; exact hitoY0
    · simp only [meanProcess_def, X, integral_const, probReal_univ, smul_eq_mul, one_mul]
      exact hγ0_cont.comp NNReal.continuous_coe
    · simp only [meanProcess_def, Y, integral_const, probReal_univ, smul_eq_mul, one_mul]
      exact hγ1_cont.comp NNReal.continuous_coe
  have hindep : IndepFun (fun ω t ↦ B t ω) (fun ω t ↦ B' t ω) P :=
    (isIndepPreBrownian_piGluedWienerProcess (Fin 2)).iIndepFun.indepFun
      (show (0 : Fin 2) ≠ 1 by decide)
  have hp0_mem : γ 0 ∈ limitCycle α := by
    rw [limitCycle_eq_image_Icc hα]
    exact ⟨0, ⟨le_rfl, (limitCyclePeriod_pos hα).le⟩, rfl⟩
  refine ⟨Ω, inferInstance, ℱ, B, B', P, inferInstance, X, Y, hsol, hindep,
    ⟨γ 0, hp0_mem, .of_forall fun _ ↦ ⟨rfl, rfl⟩⟩⟩

/-- Canonical two-dimensional Wiener-space diffusion witness for every $\varepsilon \ge 0$: the
scaled independent Brownian motions $(\sqrt{2\varepsilon}\,B, \sqrt{2\varepsilon}\,B')$ are
genuine zero-drift Itô processes with diffusion coefficient $\sqrt{2\varepsilon}$ satisfying
$(\sqrt{2\varepsilon})^2 = 2\varepsilon$. -/
theorem exists_wiener_diffusion_witness {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (B B' : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (W₁ W₂ : ℝ≥0 → Ω → ℝ),
      IsItoProcess ℱ B P W₁ 0 (fun _ _ ↦ Real.sqrt (2 * ε)) ∧
      IsItoProcess ℱ B' P W₂ 0 (fun _ _ ↦ Real.sqrt (2 * ε)) ∧
      IndepFun (fun ω t ↦ B t ω) (fun ω t ↦ B' t ω) P ∧
      Real.sqrt (2 * ε) ^ 2 = 2 * ε := by
  let Ω := Fin 2 → ℕ → C(unitInterval, ℝ)
  let P : Measure Ω := piGluedWienerMeasure (Fin 2)
  let B : ℝ≥0 → Ω → ℝ := piGluedWienerProcess (Fin 2) 0
  let B' : ℝ≥0 → Ω → ℝ := piGluedWienerProcess (Fin 2) 1
  have hmeas_joint : ∀ t : ℝ≥0,
      StronglyMeasurable (fun ω (i : Fin 2) ↦ piGluedWienerProcess (Fin 2) i t ω) :=
    fun t ↦ (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess t).comp (measurable_pi_apply i)).stronglyMeasurable
  let ℱ := Filtration.natural (fun u ω (i : Fin 2) ↦ piGluedWienerProcess (Fin 2) i u ω)
    hmeas_joint
  have hfilt := isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)
  have hB : IsFilteredPreBrownianReal ℱ B P := hfilt.coord_isFilteredPreBrownianReal 0
  have hB' : IsFilteredPreBrownianReal ℱ B' P := hfilt.coord_isFilteredPreBrownianReal 1
  have hindep_BM := isIndepBrownian_piGluedWienerProcess (Fin 2)
  have hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω) := hindep_BM.ae_continuous 0
  have hcB' : ∀ᵐ ω ∂P, Continuous (fun t ↦ B' t ω) := hindep_BM.ae_continuous 1
  have hBp : IsStronglyPredictable ℱ B :=
    MeasureTheory.StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ (hB.adapted t).stronglyMeasurable) fun ω ↦ continuous_gluedWienerProcess (ω 0)
  have hB'p : IsStronglyPredictable ℱ B' :=
    MeasureTheory.StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ (hB'.adapted t).stronglyMeasurable) fun ω ↦ continuous_gluedWienerProcess (ω 1)
  let c : ℝ := Real.sqrt (2 * ε)
  have hF : ContDiff ℝ 2 (fun x : ℝ ↦ c * x) := contDiff_const.mul contDiff_id
  have hd1 : deriv (fun x : ℝ ↦ c * x) = fun _ ↦ c := by
    ext x
    simp
  have hW₁ : IsItoProcess ℱ B P (fun t ω ↦ c * B t ω) 0 (fun _ _ ↦ c) := by
    have hcomp := (IsItoProcess.of_brownian hB hcB hBp).comp_contDiff hF
    have hμ : (fun (t : ℝ≥0) (ω : Ω) ↦
        deriv (fun x ↦ c * x) (B t ω) * (0 : ℝ≥0 → Ω → ℝ) t ω +
          (1 / 2 : ℝ) * deriv (deriv (fun x ↦ c * x)) (B t ω) *
            ((1 : ℝ≥0 → Ω → ℝ) t ω) ^ 2) = 0 := by
      ext t ω; simp [hd1]
    have hσ : (fun (t : ℝ≥0) (ω : Ω) ↦
        deriv (fun x ↦ c * x) (B t ω) * (1 : ℝ≥0 → Ω → ℝ) t ω) = fun _ _ ↦ c := by
      ext t ω; simp [hd1]
    rwa [hμ, hσ] at hcomp
  have hW₂ : IsItoProcess ℱ B' P (fun t ω ↦ c * B' t ω) 0 (fun _ _ ↦ c) := by
    have hcomp := (IsItoProcess.of_brownian hB' hcB' hB'p).comp_contDiff hF
    have hμ : (fun (t : ℝ≥0) (ω : Ω) ↦
        deriv (fun x ↦ c * x) (B' t ω) * (0 : ℝ≥0 → Ω → ℝ) t ω +
          (1 / 2 : ℝ) * deriv (deriv (fun x ↦ c * x)) (B' t ω) *
            ((1 : ℝ≥0 → Ω → ℝ) t ω) ^ 2) = 0 := by
      ext t ω; simp [hd1]
    have hσ : (fun (t : ℝ≥0) (ω : Ω) ↦
        deriv (fun x ↦ c * x) (B' t ω) * (1 : ℝ≥0 → Ω → ℝ) t ω) = fun _ _ ↦ c := by
      ext t ω; simp [hd1]
    rwa [hμ, hσ] at hcomp
  have hindep : IndepFun (fun ω t ↦ B t ω) (fun ω t ↦ B' t ω) P :=
    (isIndepPreBrownian_piGluedWienerProcess (Fin 2)).iIndepFun.indepFun
      (show (0 : Fin 2) ≠ 1 by decide)
  exact ⟨Ω, inferInstance, ℱ, B, B', P, inferInstance,
    fun t ω ↦ c * B t ω, fun t ω ↦ c * B' t ω, hW₁, hW₂, hindep,
    Real.sq_sqrt (by linarith)⟩

end

end Papers.arxiv_2604_11134
