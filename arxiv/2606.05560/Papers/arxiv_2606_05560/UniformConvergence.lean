module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuo Matsubara, Peiwen Jiang, Minh-Ngoc
   Tran, Wilson Ye Chen, "Wasserstein Exponential Smoothing for Distributional Time Series
   Forecasting", arXiv:2606.05560 (v2), https://arxiv.org/abs/2606.05560. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05560.PointwiseConvergence

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Borel
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Separable

/-!
# Uniform Convergence in Probability of the WES Predictive Loss

Formalization of Proposition 4 (`\label{thm:uniform_convergence}`, Section 4.2, proof in
`\label{apx:proof_uniform_convergence}`, Appendix C.5) of Takuo Matsubara, Peiwen
Jiang, Minh-Ngoc Tran, and Wilson Ye Chen, *Wasserstein Exponential Smoothing for Distributional
Time Series Forecasting* (`arXiv:2606.05560v2`).

## Main declarations

* `Papers.arxiv_2606_05560.measurable_wesPredictiveLoss`: measurability of the empirical
  predictive Wasserstein loss `ω ↦ wesPredictiveLoss μ₀_theta (wesObservable E θ_* μ₀) θ T ω`
  at any fixed `θ ∈ [0, 1]`.
* `Papers.arxiv_2606_05560.continuousOn_wesLimitLoss` and
  `Papers.arxiv_2606_05560.cesaro_residualCumulativeSecondMoment_equicontinuous`: continuity of
  the limiting predictive loss `wesLimitLoss C_inf θ_*` on compact subsets of `(0, 1)` and
  uniform Lipschitz equicontinuity of the finite-horizon Cesàro averages
  $\frac{1}{T}\sum_{t=0}^{T-1} m_t^\theta$ (`\label{apx:limiting_con}`, proving the true
  $2(t - i)$ exponent bound; see `README.md#formalization-notes` and `Errata.lean`).
* `Papers.arxiv_2606_05560.wesLipschitzCoeff`,
  `Papers.arxiv_2606_05560.isStochLipschitzOn_wesPredictiveLoss`, and
  `Papers.arxiv_2606_05560.WesStandingAssumption.isStochBounded_wesLipschitzCoeff`: explicit
  measurable stochastic Lipschitz coefficient on compact sets $K \subseteq (0, 1)$ together with
  its uniform $L^1$ bound (`\label{apx:stochastic_eqcon_1}`, `\label{apx:stochastic_eqcon_2}`).
* `Papers.arxiv_2606_05560.WesStandingAssumption.exists_uniform_envelope_wesPredictiveLoss` and
  `Papers.arxiv_2606_05560.WesStandingAssumption.tendsto_measureReal_sup_wesPredictiveLoss`:
  uniform convergence in probability of $L_T(\theta)$ to $L_\infty(\theta)$ on every compact
  $K \subseteq (0, 1)$ (`\label{thm:uniform_convergence}`).

## Source correspondence

From `{main.tex,appendix.tex}` (`arXiv:2606.05560v2`):

* Section 4.2, Appendix C.5 (`\label{thm:uniform_convergence}`,
  `\label{apx:proof_uniform_convergence}`):
  `Papers.arxiv_2606_05560.WesStandingAssumption.exists_uniform_envelope_wesPredictiveLoss`,
  `Papers.arxiv_2606_05560.WesStandingAssumption.tendsto_measureReal_sup_wesPredictiveLoss`.
* Appendices C.5.1–C.5.2 (`\label{apx:stochastic_eqcon_1}`, `\label{apx:stochastic_eqcon_2}`):
  `Papers.arxiv_2606_05560.wesLipschitzCoeff`,
  `Papers.arxiv_2606_05560.isStochLipschitzOn_wesPredictiveLoss`,
  `Papers.arxiv_2606_05560.WesStandingAssumption.isStochBounded_wesLipschitzCoeff`.
* Appendix C.5.3 (`\label{apx:limiting_con}`):
  `Papers.arxiv_2606_05560.continuousOn_wesLimitLoss`,
  `Papers.arxiv_2606_05560.cesaro_residualCumulativeSecondMoment_equicontinuous`.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_05560

/-! ### 1. Measurability and Elementary Geometric / Cauchy–Schwarz Bounds -/

/-- Measurability of the empirical predictive loss
`ω ↦ wesPredictiveLoss μ₀_theta (wesObservable E θ_* μ₀) θ T ω` for any fixed `θ ∈ [0, 1]`. -/
theorem measurable_wesPredictiveLoss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) {θ_star : ℝ} (hθ_star : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (T : ℕ) :
    Measurable (wesPredictiveLoss μ₀_theta (wesObservable E θ_star μ₀) θ T) := by
  by_cases hT : T = 0
  · subst hT
    have hz : wesPredictiveLoss μ₀_theta (wesObservable E θ_star μ₀) θ 0 = fun _ ↦ 0 :=
      funext fun ω ↦ wesPredictiveLoss_zero _ _ _ ω
    rw [hz]
    exact measurable_const
  · have hpos : 0 < T := Nat.pos_of_ne_zero hT
    have heq : wesPredictiveLoss μ₀_theta (wesObservable E θ_star μ₀) θ T =
        fun ω ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          dist (wesFilter μ₀_theta θ (fun k ↦ wesObservable E θ_star μ₀ k ω) t)
            (wesObservable E θ_star μ₀ (t + 1) ω) ^ 2 :=
      funext fun ω ↦ wesPredictiveLoss_of_pos _ _ _ hpos ω
    rw [heq]
    have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
    have : BorelSpace (TauCeti.WassersteinSpace 2 ℝ) := TauCeti.WassersteinSpace.instBorelSpace
    have hsep : TopologicalSpace.SeparableSpace (TauCeti.WassersteinSpace 2 ℝ) :=
      TauCeti.WassersteinSpace.separableSpace ENNReal.ofNat_ne_top
    have : SecondCountableTopology (TauCeti.WassersteinSpace 2 ℝ) :=
      UniformSpace.secondCountable_of_separable _
    refine measurable_const.mul (Finset.measurable_sum _ fun t _ ↦ ?_)
    have hfilter : Measurable
        (fun ω ↦ wesFilter μ₀_theta θ (fun k ↦ wesObservable E θ_star μ₀ k ω) t) :=
      (measurable_wesFilter_history E μ₀_theta hθ
        (fun s ↦ measurable_wesObservable_history E hθ_star μ₀ s) t).mono
        (wesHistorySigma_le E t) le_rfl
    have hobs : Measurable (wesObservable E θ_star μ₀ (t + 1)) :=
      measurable_wesObservable E hθ_star μ₀ (t + 1)
    exact (continuous_dist.measurable.comp (hfilter.prodMk hobs)).pow_const 2

private lemma abs_pow_sub_pow_le :
    ∀ (n : ℕ) {x y w : ℝ}, 0 ≤ x → x ≤ w → 0 ≤ y → y ≤ w →
      |x ^ n - y ^ n| ≤ (n : ℝ) * w ^ (n - 1) * |x - y|
  | 0, _, _, _, _, _, _, _ => by simp
  | 1, _, _, _, _, _, _, _ => by simp
  | k + 2, x, y, w, hx0, hxw, hy0, hyw => by
      have ih := abs_pow_sub_pow_le (k + 1) hx0 hxw hy0 hyw
      simp only [Nat.add_sub_cancel] at ih ⊢
      have hdecomp : x ^ (k + 2) - y ^ (k + 2) =
          (x - y) * x ^ (k + 1) + y * (x ^ (k + 1) - y ^ (k + 1)) := by
        ring
      have hw0 : 0 ≤ w := hx0.trans hxw
      have hxpow : |x ^ (k + 1)| ≤ w ^ (k + 1) := by
        rw [abs_of_nonneg (pow_nonneg hx0 _)]
        exact pow_le_pow_left₀ hx0 hxw (k + 1)
      calc |x ^ (k + 2) - y ^ (k + 2)|
          = |(x - y) * x ^ (k + 1) + y * (x ^ (k + 1) - y ^ (k + 1))| := by rw [hdecomp]
        _ ≤ |(x - y) * x ^ (k + 1)| + |y * (x ^ (k + 1) - y ^ (k + 1))| := abs_add_le _ _
        _ = |x - y| * |x ^ (k + 1)| + |y| * |x ^ (k + 1) - y ^ (k + 1)| := by
            rw [abs_mul, abs_mul]
        _ ≤ |x - y| * w ^ (k + 1) +
              w * (((k + 1 : ℕ) : ℝ) * w ^ k * |x - y|) := by
            gcongr
            rwa [abs_of_nonneg hy0]
        _ = ((k + 2 : ℕ) : ℝ) * w ^ (k + 1) * |x - y| := by
            push_cast
            rw [pow_succ']
            ring

private lemma geom_sum_le_inv_sub {w θ_min : ℝ} (hw0 : 0 ≤ w) (hsum1 : w + θ_min = 1)
    (hθ_pos : 0 < θ_min) (n : ℕ) :
    (∑ k ∈ Finset.range n, w ^ k) ≤ 1 / θ_min := by
  have hid : θ_min * ∑ k ∈ Finset.range n, w ^ k = 1 - w ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have hw_eq : θ_min = 1 - w := by linarith
        calc 1 - w ^ n + θ_min * w ^ n
            = 1 - w ^ n + (1 - w) * w ^ n := by rw [hw_eq]
          _ = 1 - w ^ (n + 1) := by rw [pow_succ']; ring
  have hle : θ_min * ∑ k ∈ Finset.range n, w ^ k ≤ 1 := by
    rw [hid]
    exact sub_le_self 1 (pow_nonneg hw0 n)
  exact (le_div_iff₀' hθ_pos).2 hle

private lemma nat_mul_pow_sub_one_le {n : ℕ} {w θ_min : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hθ_pos : 0 < θ_min) (hsum1 : w + θ_min = 1) :
    (n : ℝ) * w ^ (n - 1) ≤ 1 / θ_min := by
  cases n with
  | zero =>
      simp only [Nat.cast_zero, zero_mul]
      positivity
  | succ m =>
      simp only [Nat.add_sub_cancel]
      have hterm : (∑ _k ∈ Finset.range (m + 1), w ^ m) ≤ ∑ k ∈ Finset.range (m + 1), w ^ k := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        exact pow_le_pow_of_le_one hw0 hw1 (by omega)
      have hcard : ∑ _k ∈ Finset.range (m + 1), w ^ m = ((m + 1 : ℕ) : ℝ) * w ^ m := by
        simp
      rw [← hcard]
      exact hterm.trans (geom_sum_le_inv_sub hw0 hsum1 hθ_pos (m + 1))

private lemma sum_succ_mul_pow_le {w θ_min : ℝ} (hw0 : 0 ≤ w) (hsum1 : w + θ_min = 1)
    (hθ_pos : 0 < θ_min) (n : ℕ) :
    (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * w ^ k) ≤ 1 / θ_min ^ 2 := by
  have hid : θ_min * (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * w ^ k) + (n : ℝ) * w ^ n =
      ∑ k ∈ Finset.range n, w ^ k := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, Finset.sum_range_succ]
        have hstep : θ_min * (((n + 1 : ℕ) : ℝ) * w ^ n) + ((n + 1 : ℕ) : ℝ) * w ^ (n + 1) =
            (n : ℝ) * w ^ n + w ^ n := by
          rw [pow_succ]
          push_cast
          calc θ_min * ((n + 1) * w ^ n) + (n + 1) * (w ^ n * w)
              = (n + 1) * (w + θ_min) * w ^ n := by ring
            _ = (n + 1) * 1 * w ^ n := by rw [hsum1]
            _ = n * w ^ n + w ^ n := by ring
        linarith
  have hmul : θ_min * (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * w ^ k) ≤ 1 / θ_min := by
    have hn0 : 0 ≤ (n : ℝ) * w ^ n := mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hw0 n)
    calc θ_min * (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * w ^ k)
        ≤ θ_min * (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * w ^ k) + (n : ℝ) * w ^ n :=
          le_add_of_nonneg_right hn0
      _ = ∑ k ∈ Finset.range n, w ^ k := hid
      _ ≤ 1 / θ_min := geom_sum_le_inv_sub hw0 hsum1 hθ_pos n
  calc (∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) * w ^ k)
      ≤ (1 / θ_min) / θ_min := (le_div_iff₀' hθ_pos).2 hmul
    _ = 1 / θ_min ^ 2 := by ring

private lemma sum_weighted_sq_le {s : Finset ℕ} {a f : ℕ → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i * f i) ^ 2 ≤ (∑ i ∈ s, a i) * ∑ i ∈ s, a i * f i ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i ↦ Real.sqrt (a i)) (fun i ↦ Real.sqrt (a i) * f i)
  have h1 : ∑ i ∈ s, Real.sqrt (a i) * (Real.sqrt (a i) * f i) = ∑ i ∈ s, a i * f i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (ha i hi)]
  have h2 : ∑ i ∈ s, Real.sqrt (a i) ^ 2 = ∑ i ∈ s, a i := by
    refine Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (ha i hi)
  have h3 : ∑ i ∈ s, (Real.sqrt (a i) * f i) ^ 2 = ∑ i ∈ s, a i * f i ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mul_pow, Real.sq_sqrt (ha i hi)]
  rwa [h1, h2, h3] at hcs

private lemma sum_Icc_pow_sub_le {w θ_min : ℝ} (hw0 : 0 ≤ w) (hsum1 : w + θ_min = 1)
    (hθ_pos : 0 < θ_min) (t : ℕ) :
    (∑ i ∈ Finset.Icc 1 t, w ^ (t - i)) ≤ 1 / θ_min := by
  have hrefl : (∑ i ∈ Finset.Icc 1 t, w ^ (t - i)) = ∑ k ∈ Finset.range t, w ^ k := by
    refine Finset.sum_bij (fun i _ ↦ t - i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rw [Finset.mem_range]
      omega
    · intro i₁ hi₁ i₂ hi₂ h
      rw [Finset.mem_Icc] at hi₁ hi₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨t - k, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro _ _
      rfl
  rw [hrefl]
  exact geom_sum_le_inv_sub hw0 hsum1 hθ_pos t

private lemma sum_Icc_sub_mul_pow_le {w θ_min : ℝ} (hw0 : 0 ≤ w) (hsum1 : w + θ_min = 1)
    (hθ_pos : 0 < θ_min) (t : ℕ) :
    (∑ i ∈ Finset.Icc 1 t, ((t - i : ℕ) : ℝ) * w ^ (t - i - 1)) ≤ 1 / θ_min ^ 2 := by
  cases t with
  | zero =>
      simp only [Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1), Finset.sum_empty]
      positivity
  | succ m =>
      have hrefl : (∑ i ∈ Finset.Icc 1 (m + 1),
          ((m + 1 - i : ℕ) : ℝ) * w ^ (m + 1 - i - 1)) =
          ∑ k ∈ Finset.range (m + 1), (k : ℝ) * w ^ (k - 1) := by
        refine Finset.sum_bij (fun i _ ↦ m + 1 - i) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_Icc] at hi
          rw [Finset.mem_range]
          omega
        · intro i₁ hi₁ i₂ hi₂ h
          rw [Finset.mem_Icc] at hi₁ hi₂
          omega
        · intro k hk
          rw [Finset.mem_range] at hk
          exact ⟨m + 1 - k, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
        · intro _ _
          rfl
      rw [hrefl, Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel]
      exact sum_succ_mul_pow_le hw0 hsum1 hθ_pos m

/-! ### 2. Continuity of $L_\infty(\theta)$ and Finite-Horizon Equicontinuity
(`\label{apx:limiting_con}`) -/

/-- Continuity of the limiting predictive loss `wesLimitLoss C_inf θ_*` on any subset
`K ⊆ (0, 1)`. -/
theorem continuousOn_wesLimitLoss (C_inf θ_star : ℝ) {K : Set ℝ} (hK : K ⊆ Ioo (0 : ℝ) 1) :
    ContinuousOn (wesLimitLoss C_inf θ_star) K := by
  have hne : ∀ θ ∈ K, θ * (2 - θ) ≠ 0 := fun θ hθ ↦ by
    have hmem := hK hθ
    nlinarith [hmem.1, hmem.2]
  have hcont : ContinuousOn (fun θ : ℝ ↦ (C_inf / (θ * (2 - θ))) * (θ - θ_star) ^ 2 + C_inf) K :=
    ((continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
      hne).mul ((continuousOn_id.sub continuousOn_const).pow 2)).add continuousOn_const
  have heq : wesLimitLoss C_inf θ_star =
      fun θ : ℝ ↦ (C_inf / (θ * (2 - θ))) * (θ - θ_star) ^ 2 + C_inf :=
    funext (wesLimitLoss_def C_inf θ_star)
  rwa [heq]

/-- Uniform Lipschitz equicontinuity of the finite-horizon Cesàro averages
$f_T(\theta) = \frac{1}{T}\sum_{t=0}^{T-1} m_t^\theta$ on any subset $K \subseteq [\theta_{\min},
1)$ (`\label{apx:limiting_con}`, corrected for the $2(t - i)$ exponent). -/
theorem cesaro_residualCumulativeSecondMoment_equicontinuous {σ : ℕ → ℝ} {σBound θ_min : ℝ}
    (hσ_nonneg : ∀ t, 0 ≤ σ t) (hσ_le : ∀ t, σ t ≤ σBound) (hθ_pos : 0 < θ_min)
    (hθ_lt : θ_min < 1) {K : Set ℝ} (hK_sub : K ⊆ Ioo (0 : ℝ) 1) (hK_min : ∀ θ ∈ K, θ_min ≤ θ)
    {T : ℕ} (hT : 1 ≤ T) {θ θ' : ℝ} (hθ : θ ∈ K) (hθ' : θ' ∈ K) :
    |(1 / (T : ℝ)) * ∑ t ∈ Finset.range T, residualCumulativeSecondMoment σ θ t -
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, residualCumulativeSecondMoment σ θ' t| ≤
      (2 * σBound ^ 2 / (θ_min * (2 - θ_min)) ^ 2) * |θ - θ'| := by
  let w₂ : ℝ := (1 - θ_min) ^ 2
  let α : ℝ := θ_min * (2 - θ_min)
  have hw₂_nonneg : 0 ≤ w₂ := sq_nonneg _
  have hα_pos : 0 < α := by nlinarith
  have hsum1 : w₂ + α = 1 := by
    dsimp only [w₂, α]
    ring
  have hθ_mem := hK_sub hθ
  have hθ'_mem := hK_sub hθ'
  have h_each : ∀ t : ℕ,
      |residualCumulativeSecondMoment σ θ t - residualCumulativeSecondMoment σ θ' t| ≤
        (2 * σBound ^ 2 / α ^ 2) * |θ - θ'| := by
    intro t
    rw [residualCumulativeSecondMoment_eq_sum, residualCumulativeSecondMoment_eq_sum,
      ← Finset.sum_sub_distrib]
    have hpow2_bound : ∀ {k : ℕ},
        |(1 - θ) ^ (2 * k) - (1 - θ') ^ (2 * k)| ≤
          (k : ℝ) * w₂ ^ (k - 1) * (2 * |θ - θ'|) := by
      intro k
      have hx0 : 0 ≤ (1 - θ) ^ 2 := sq_nonneg _
      have hy0 : 0 ≤ (1 - θ') ^ 2 := sq_nonneg _
      have hxw : (1 - θ) ^ 2 ≤ w₂ := by
        dsimp only [w₂]
        have h1 : 0 ≤ 1 - θ := sub_nonneg.2 hθ_mem.2.le
        have h2 : 1 - θ ≤ 1 - θ_min := sub_le_sub_left (hK_min θ hθ) 1
        exact pow_le_pow_left₀ h1 h2 2
      have hyw : (1 - θ') ^ 2 ≤ w₂ := by
        dsimp only [w₂]
        have h1 : 0 ≤ 1 - θ' := sub_nonneg.2 hθ'_mem.2.le
        have h2 : 1 - θ' ≤ 1 - θ_min := sub_le_sub_left (hK_min θ' hθ') 1
        exact pow_le_pow_left₀ h1 h2 2
      have hdiff_sq : |(1 - θ) ^ 2 - (1 - θ') ^ 2| ≤ 2 * |θ - θ'| := by
        have hfact : (1 - θ) ^ 2 - (1 - θ') ^ 2 = (θ' - θ) * ((1 - θ) + (1 - θ')) := by ring
        have hsum_le : |(1 - θ) + (1 - θ')| ≤ 2 := by
          rw [abs_of_nonneg (by linarith [hθ_mem.2, hθ'_mem.2])]
          linarith [hθ_mem.1, hθ'_mem.1]
        rw [hfact, abs_mul, abs_sub_comm θ' θ]
        calc |θ - θ'| * |(1 - θ) + (1 - θ')| ≤ |θ - θ'| * 2 := by gcongr
          _ = 2 * |θ - θ'| := by ring
      calc |(1 - θ) ^ (2 * k) - (1 - θ') ^ (2 * k)|
          = |((1 - θ) ^ 2) ^ k - ((1 - θ') ^ 2) ^ k| := by rw [pow_mul, pow_mul]
        _ ≤ (k : ℝ) * w₂ ^ (k - 1) * |(1 - θ) ^ 2 - (1 - θ') ^ 2| :=
            abs_pow_sub_pow_le k hx0 hxw hy0 hyw
        _ ≤ (k : ℝ) * w₂ ^ (k - 1) * (2 * |θ - θ'|) := by gcongr
    have hsum_bound :
        |∑ i ∈ Finset.Icc 1 t, ((1 - θ) ^ (2 * (t - i)) * σ i ^ 2 -
          (1 - θ') ^ (2 * (t - i)) * σ i ^ 2)| ≤
          (∑ i ∈ Finset.Icc 1 t, ((t - i : ℕ) : ℝ) * w₂ ^ (t - i - 1)) *
            σBound ^ 2 * (2 * |θ - θ'|) := by
      calc |∑ i ∈ Finset.Icc 1 t, ((1 - θ) ^ (2 * (t - i)) * σ i ^ 2 -
              (1 - θ') ^ (2 * (t - i)) * σ i ^ 2)|
          ≤ ∑ i ∈ Finset.Icc 1 t, |((1 - θ) ^ (2 * (t - i)) -
              (1 - θ') ^ (2 * (t - i))) * σ i ^ 2| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
              rw [sub_mul]
        _ ≤ ∑ i ∈ Finset.Icc 1 t,
              (((t - i : ℕ) : ℝ) * w₂ ^ (t - i - 1) * (2 * |θ - θ'|)) * σBound ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (sq_nonneg (σ i))]
              have hσ2 : σ i ^ 2 ≤ σBound ^ 2 := by
                gcongr
                · exact hσ_nonneg i
                · exact hσ_le i
              exact mul_le_mul hpow2_bound hσ2 (sq_nonneg _) (by positivity)
        _ = (∑ i ∈ Finset.Icc 1 t, ((t - i : ℕ) : ℝ) * w₂ ^ (t - i - 1)) *
              σBound ^ 2 * (2 * |θ - θ'|) := by
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hcoeff_le : (∑ i ∈ Finset.Icc 1 t, ((t - i : ℕ) : ℝ) * w₂ ^ (t - i - 1)) ≤
        1 / α ^ 2 :=
      sum_Icc_sub_mul_pow_le hw₂_nonneg hsum1 hα_pos t
    calc |∑ i ∈ Finset.Icc 1 t, ((1 - θ) ^ (2 * (t - i)) * σ i ^ 2 -
            (1 - θ') ^ (2 * (t - i)) * σ i ^ 2)|
        ≤ (∑ i ∈ Finset.Icc 1 t, ((t - i : ℕ) : ℝ) * w₂ ^ (t - i - 1)) *
            σBound ^ 2 * (2 * |θ - θ'|) := hsum_bound
      _ ≤ (1 / α ^ 2) * σBound ^ 2 * (2 * |θ - θ'|) := by gcongr
      _ = (2 * σBound ^ 2 / α ^ 2) * |θ - θ'| := by ring
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have hcomb :
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, residualCumulativeSecondMoment σ θ t -
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, residualCumulativeSecondMoment σ θ' t =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        (residualCumulativeSecondMoment σ θ t - residualCumulativeSecondMoment σ θ' t) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  rw [hcomb, abs_mul, abs_of_pos (one_div_pos.2 hT_pos)]
  calc (1 / (T : ℝ)) * |∑ t ∈ Finset.range T,
          (residualCumulativeSecondMoment σ θ t - residualCumulativeSecondMoment σ θ' t)|
      ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          |residualCumulativeSecondMoment σ θ t - residualCumulativeSecondMoment σ θ' t| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (1 / (T : ℝ)) * ∑ _t ∈ Finset.range T, (2 * σBound ^ 2 / α ^ 2) * |θ - θ'| := by
          gcongr with t _
          exact h_each t
    _ = (1 / (T : ℝ)) * ((T : ℝ) * ((2 * σBound ^ 2 / α ^ 2) * |θ - θ'|)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ = (2 * σBound ^ 2 / (θ_min * (2 - θ_min)) ^ 2) * |θ - θ'| := by
          dsimp only [α]
          field_simp [hT_pos.ne']

/-! ### 3. Stochastic Lipschitz Equicontinuity of $L_T(\theta)$
(`\label{apx:stochastic_eqcon_1}`, `\label{apx:stochastic_eqcon_2}`) -/

private def wesLipschitzTerm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) (θ_star : ℝ)
    (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ) (θ_min : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  let Δ₀ : QuantileL2 :=
    TauCeti.WassersteinSpace.quantileLp μ₀_theta - TauCeti.WassersteinSpace.quantileLp μ₀
  let F := quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀)
  let mgSq := (1 / θ_min) * ∑ i ∈ Finset.Icc 1 t, (1 - θ_min) ^ (t - i) * ‖F i ω‖ ^ 2
  let mgDerivSq := (1 / θ_min ^ 2) *
    ∑ i ∈ Finset.Icc 1 t, ((t - i : ℕ) : ℝ) * (1 - θ_min) ^ (t - i - 1) * ‖F i ω‖ ^ 2
  (3 * (‖Δ₀‖ ^ 2 / θ_min ^ 2 + mgSq + mgDerivSq)) +
    (3 * (‖Δ₀‖ ^ 2 + mgSq + ‖F (t + 1) ω‖ ^ 2))

private lemma wesLipschitzTerm_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) (θ_star : ℝ)
    (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ) {θ_min : ℝ} (hθ_pos : 0 < θ_min)
    (hθ_lt : θ_min < 1) (t : ℕ) (ω : Ω) :
    0 ≤ wesLipschitzTerm E θ_star μ₀ μ₀_theta θ_min t ω := by
  unfold wesLipschitzTerm
  have h1θ : 0 ≤ 1 - θ_min := by linarith
  have hmg1 : 0 ≤ (1 / θ_min) *
      ∑ i ∈ Finset.Icc 1 t, (1 - θ_min) ^ (t - i) *
        ‖quantileResidualLp (wesPredictor E θ_star μ₀)
          (wesObservable E θ_star μ₀) i ω‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ by positivity)
  have hmg2 : 0 ≤ (1 / θ_min ^ 2) *
      ∑ i ∈ Finset.Icc 1 t, ((t - i : ℕ) : ℝ) * (1 - θ_min) ^ (t - i - 1) *
        ‖quantileResidualLp (wesPredictor E θ_star μ₀)
          (wesObservable E θ_star μ₀) i ω‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ by positivity)
  positivity

private lemma measurable_wesLipschitzTerm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) {θ_star : ℝ} (hθ_star : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ) (θ_min : ℝ) (t : ℕ) :
    Measurable (wesLipschitzTerm E θ_star μ₀ μ₀_theta θ_min t) := by
  have hF_meas : ∀ {i : ℕ}, 1 ≤ i → Measurable (fun ω ↦
      ‖quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀) i ω‖ ^ 2) :=
    fun {i} hi ↦ by
      have hsm := (stronglyMeasurable_quantileResidualLp_wesProcess E hθ_star μ₀ hi).mono
        (wesHistorySigma_le E i)
      exact ((continuous_norm.pow 2).comp_stronglyMeasurable hsm).measurable
  have hmg1 : Measurable (fun ω ↦ (1 / θ_min) *
      ∑ i ∈ Finset.Icc 1 t, (1 - θ_min) ^ (t - i) *
        ‖quantileResidualLp (wesPredictor E θ_star μ₀)
          (wesObservable E θ_star μ₀) i ω‖ ^ 2) :=
    measurable_const.mul (Finset.measurable_sum _ fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      exact measurable_const.mul (hF_meas hi.1))
  have hmg2 : Measurable (fun ω ↦ (1 / θ_min ^ 2) *
      ∑ i ∈ Finset.Icc 1 t, ((t - i : ℕ) : ℝ) * (1 - θ_min) ^ (t - i - 1) *
        ‖quantileResidualLp (wesPredictor E θ_star μ₀)
          (wesObservable E θ_star μ₀) i ω‖ ^ 2) :=
    measurable_const.mul (Finset.measurable_sum _ fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      exact measurable_const.mul (hF_meas hi.1))
  let Δ₀ : QuantileL2 :=
    TauCeti.WassersteinSpace.quantileLp μ₀_theta - TauCeti.WassersteinSpace.quantileLp μ₀
  have hc1 : Measurable (fun _ : Ω ↦ ‖Δ₀‖ ^ 2 / θ_min ^ 2) := measurable_const
  have hc2 : Measurable (fun _ : Ω ↦ ‖Δ₀‖ ^ 2) := measurable_const
  have h1 := ((hc1.add hmg1).add hmg2).const_mul 3
  have h2 := ((hc2.add hmg1).add (hF_meas (Nat.le_add_left 1 t))).const_mul 3
  exact h1.add h2

/-- Explicit measurable stochastic Lipschitz constant for `wesPredictiveLoss` on compact sets
bounded below by `θ_min ∈ (0, 1)` (`\label{apx:stochastic_eqcon_1}`,
`\label{apx:stochastic_eqcon_2}`). -/
def wesLipschitzCoeff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) (θ_star : ℝ)
    (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ) (θ_min : ℝ) (T : ℕ) (ω : Ω) : ℝ :=
  if T = 0 then 0
  else (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
    wesLipschitzTerm E θ_star μ₀ μ₀_theta θ_min t ω

private lemma wesLipschitzCoeff_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) (θ_star : ℝ)
    (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ) {θ_min : ℝ} (hθ_pos : 0 < θ_min)
    (hθ_lt : θ_min < 1) (T : ℕ) (ω : Ω) :
    0 ≤ wesLipschitzCoeff E θ_star μ₀ μ₀_theta θ_min T ω := by
  unfold wesLipschitzCoeff
  split_ifs with hT
  · exact le_rfl
  · exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun t _ ↦ wesLipschitzTerm_nonneg E θ_star μ₀ μ₀_theta hθ_pos hθ_lt t ω)

/-- Measurability of `wesLipschitzCoeff`. -/
theorem measurable_wesLipschitzCoeff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) {θ_star : ℝ} (hθ_star : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ) (θ_min : ℝ) (T : ℕ) :
    Measurable (wesLipschitzCoeff E θ_star μ₀ μ₀_theta θ_min T) := by
  by_cases hT : T = 0
  · subst hT
    have hz : wesLipschitzCoeff E θ_star μ₀ μ₀_theta θ_min 0 = fun _ ↦ 0 :=
      funext fun ω ↦ by simp [wesLipschitzCoeff]
    rw [hz]
    exact measurable_const
  · have heq : wesLipschitzCoeff E θ_star μ₀ μ₀_theta θ_min T =
        fun ω ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          wesLipschitzTerm E θ_star μ₀ μ₀_theta θ_min t ω :=
      funext fun ω ↦ by simp [wesLipschitzCoeff, hT]
    rw [heq]
    exact measurable_const.mul (Finset.measurable_sum _ fun t _ ↦
      measurable_wesLipschitzTerm E hθ_star μ₀ μ₀_theta θ_min t)

/-- The empirical predictive loss satisfies `IsStochLipschitzOn` with coefficient
`wesLipschitzCoeff` on any subset `K ⊆ (0, 1)` bounded below by `θ_min ∈ (0, 1)`
(`\label{apx:stochastic_eqcon_1}`). -/
theorem isStochLipschitzOn_wesPredictiveLoss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (E : ℕ → RandomPushforwardMap P) {θ_star : ℝ} (hθ_star : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ) {θ_min : ℝ} (hθ_pos : 0 < θ_min)
    (hθ_lt : θ_min < 1) {K : Set ℝ} (hK_sub : K ⊆ Ioo (0 : ℝ) 1)
    (hK_min : ∀ θ ∈ K, θ_min ≤ θ) :
    IsStochLipschitzOn
      (fun T θ ω ↦ wesPredictiveLoss μ₀_theta (wesObservable E θ_star μ₀) θ T ω)
      K (wesLipschitzCoeff E θ_star μ₀ μ₀_theta θ_min) := by
  intro T ω θ hθ θ' hθ'
  by_cases hT : T = 0
  · subst hT
    dsimp only
    rw [wesPredictiveLoss_zero, wesPredictiveLoss_zero]
    simp [wesLipschitzCoeff]
  · have hT_pos : 0 < T := Nat.pos_of_ne_zero hT
    have hθ_mem := hK_sub hθ
    have hθ'_mem := hK_sub hθ'
    have hθ_icc : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ_mem.1.le, hθ_mem.2.le⟩
    have hθ'_icc : θ' ∈ Icc (0 : ℝ) 1 := ⟨hθ'_mem.1.le, hθ'_mem.2.le⟩
    let w : ℝ := 1 - θ_min
    have hw0 : 0 ≤ w := by linarith
    have hw1 : w ≤ 1 := by linarith
    have hsum1 : w + θ_min = 1 := by
      dsimp only [w]
      ring
    let Δ₀ : QuantileL2 :=
      TauCeti.WassersteinSpace.quantileLp μ₀_theta - TauCeti.WassersteinSpace.quantileLp μ₀
    let F := quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀)
    let R : ℝ → ℕ → QuantileL2 := fun r t ↦
      TauCeti.WassersteinSpace.quantileLp
          (wesFilter μ₀_theta r (fun k ↦ wesObservable E θ_star μ₀ k ω) t) -
        TauCeti.WassersteinSpace.quantileLp (wesObservable E θ_star μ₀ (t + 1) ω)
    have hR_bound : ∀ {r : ℝ}, r ∈ K → ∀ t : ℕ,
        ‖R r t‖ ^ 2 ≤ 3 * (‖Δ₀‖ ^ 2 +
          (1 / θ_min) * ∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖ ^ 2 +
          ‖F (t + 1) ω‖ ^ 2) := by
      intro r hr t
      have hr_mem := hK_sub hr
      have hr_icc : r ∈ Icc (0 : ℝ) 1 := ⟨hr_mem.1.le, hr_mem.2.le⟩
      have hdecomp : R r t = (1 - r) ^ t • Δ₀ + (r - θ_star) •
          quantileResidualCumulative (wesPredictor E θ_star μ₀)
            (wesObservable E θ_star μ₀) r t ω -
          F (t + 1) ω :=
        model_quantile_decomposition E hθ_star hr_icc μ₀ μ₀_theta t ω
      have hr1_abs : |(1 - r) ^ t| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg (by linarith [hr_mem.2]) t)]
        exact pow_le_one₀ (by linarith [hr_mem.2]) (by linarith [hr_mem.1])
      have hr_star_abs : |r - θ_star| ≤ 1 := abs_le.2 ⟨by linarith [hr_mem.1, hθ_star.2],
        by linarith [hr_mem.2, hθ_star.1]⟩
      have hG_le : ‖quantileResidualCumulative (wesPredictor E θ_star μ₀)
            (wesObservable E θ_star μ₀) r t ω‖ ≤
          ∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖ := by
        rw [quantileResidualCumulative_eq_sum]
        calc ‖∑ i ∈ Finset.Icc 1 t, (1 - r) ^ (t - i) • F i ω‖
            ≤ ∑ i ∈ Finset.Icc 1 t, ‖(1 - r) ^ (t - i) • F i ω‖ := norm_sum_le _ _
          _ = ∑ i ∈ Finset.Icc 1 t, |(1 - r) ^ (t - i)| * ‖F i ω‖ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖ := by
              refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              rw [abs_of_nonneg (pow_nonneg (by linarith [hr_mem.2]) _)]
              exact pow_le_pow_left₀ (by linarith [hr_mem.2]) (by linarith [hK_min r hr]) _
      have hG_sq : (∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖) ^ 2 ≤
          (1 / θ_min) * ∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖ ^ 2 := by
        have hcs := sum_weighted_sq_le (s := Finset.Icc 1 t)
          (a := fun i ↦ w ^ (t - i)) (f := fun i ↦ ‖F i ω‖) (fun i _ ↦ pow_nonneg hw0 _)
        have hpow_le := sum_Icc_pow_sub_le hw0 hsum1 hθ_pos t
        calc (∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖) ^ 2
            ≤ (∑ i ∈ Finset.Icc 1 t, w ^ (t - i)) *
                ∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖ ^ 2 := hcs
          _ ≤ (1 / θ_min) * ∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖ ^ 2 := by
              gcongr
      let S := ‖Δ₀‖ + (∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖) + ‖F (t + 1) ω‖
      have hR_le_S : ‖R r t‖ ≤ S := by
        rw [hdecomp]
        have htri1 : ‖(1 - r) ^ t • Δ₀ + (r - θ_star) •
              quantileResidualCumulative (wesPredictor E θ_star μ₀)
                (wesObservable E θ_star μ₀) r t ω - F (t + 1) ω‖ ≤
            ‖(1 - r) ^ t • Δ₀‖ + ‖(r - θ_star) •
              quantileResidualCumulative (wesPredictor E θ_star μ₀)
                (wesObservable E θ_star μ₀) r t ω‖ + ‖F (t + 1) ω‖ :=
          calc ‖(1 - r) ^ t • Δ₀ + (r - θ_star) •
                  quantileResidualCumulative (wesPredictor E θ_star μ₀)
                    (wesObservable E θ_star μ₀) r t ω - F (t + 1) ω‖
              ≤ ‖(1 - r) ^ t • Δ₀ + (r - θ_star) •
                  quantileResidualCumulative (wesPredictor E θ_star μ₀)
                    (wesObservable E θ_star μ₀) r t ω‖ + ‖F (t + 1) ω‖ := norm_sub_le _ _
            _ ≤ ‖(1 - r) ^ t • Δ₀‖ + ‖(r - θ_star) •
                  quantileResidualCumulative (wesPredictor E θ_star μ₀)
                    (wesObservable E θ_star μ₀) r t ω‖ + ‖F (t + 1) ω‖ := by
                gcongr
                exact norm_add_le _ _
        have h1 : ‖(1 - r) ^ t • Δ₀‖ ≤ ‖Δ₀‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_of_le_one_left (norm_nonneg _) hr1_abs)
        have h2 : ‖(r - θ_star) • quantileResidualCumulative (wesPredictor E θ_star μ₀)
              (wesObservable E θ_star μ₀) r t ω‖ ≤
            ∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_of_le_one_left (norm_nonneg _) hr_star_abs).trans hG_le
        dsimp only [S]
        linarith
      calc ‖R r t‖ ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hR_le_S 2
        _ ≤ 3 * (‖Δ₀‖ ^ 2 + (∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖) ^ 2 +
              ‖F (t + 1) ω‖ ^ 2) := by
            dsimp only [S]
            nlinarith [sq_nonneg (‖Δ₀‖ - ∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖),
              sq_nonneg (‖Δ₀‖ - ‖F (t + 1) ω‖),
              sq_nonneg ((∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖) - ‖F (t + 1) ω‖)]
        _ ≤ 3 * (‖Δ₀‖ ^ 2 + (1 / θ_min) * ∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖ ^ 2 +
              ‖F (t + 1) ω‖ ^ 2) := by gcongr
    have hdiff_bound : ∀ t : ℕ,
        ‖R θ t - R θ' t‖ ≤ |θ - θ'| *
          (‖Δ₀‖ / θ_min + (∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖) +
            ∑ i ∈ Finset.Icc 1 t, ((t - i : ℕ) : ℝ) * w ^ (t - i - 1) * ‖F i ω‖) := by
      intro t
      have hd1 := model_quantile_decomposition E hθ_star hθ_icc μ₀ μ₀_theta t ω
      have hd2 := model_quantile_decomposition E hθ_star hθ'_icc μ₀ μ₀_theta t ω
      let Gθ := quantileResidualCumulative (wesPredictor E θ_star μ₀)
        (wesObservable E θ_star μ₀) θ t ω
      let Gθ' := quantileResidualCumulative (wesPredictor E θ_star μ₀)
        (wesObservable E θ_star μ₀) θ' t ω
      have hsplit : R θ t - R θ' t =
          ((1 - θ) ^ t - (1 - θ') ^ t) • Δ₀ + (θ - θ') • Gθ + (θ' - θ_star) • (Gθ - Gθ') := by
        dsimp only [R, Gθ, Gθ']
        rw [hd1, hd2, sub_smul, smul_sub]
        module
      have hterm1 : ‖((1 - θ) ^ t - (1 - θ') ^ t) • Δ₀‖ ≤ |θ - θ'| * (‖Δ₀‖ / θ_min) := by
        rw [norm_smul, Real.norm_eq_abs]
        have hpow := abs_pow_sub_pow_le t (by linarith [hθ_mem.2])
          (sub_le_sub_left (hK_min θ hθ) 1) (by linarith [hθ'_mem.2])
          (sub_le_sub_left (hK_min θ' hθ') 1)
        have hsub_eq : |(1 - θ) - (1 - θ')| = |θ - θ'| := by
          rw [show (1 - θ) - (1 - θ') = -(θ - θ') by ring, abs_neg]
        rw [hsub_eq] at hpow
        have hnat := nat_mul_pow_sub_one_le (n := t) hw0 hw1 hθ_pos hsum1
        calc |(1 - θ) ^ t - (1 - θ') ^ t| * ‖Δ₀‖
            ≤ ((t : ℝ) * w ^ (t - 1) * |θ - θ'|) * ‖Δ₀‖ := by gcongr
          _ ≤ ((1 / θ_min) * |θ - θ'|) * ‖Δ₀‖ := by gcongr
          _ = |θ - θ'| * (‖Δ₀‖ / θ_min) := by ring
      have hterm2 : ‖(θ - θ') • Gθ‖ ≤
          |θ - θ'| * ∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        dsimp only [Gθ]
        rw [quantileResidualCumulative_eq_sum]
        calc ‖∑ i ∈ Finset.Icc 1 t, (1 - θ) ^ (t - i) • F i ω‖
            ≤ ∑ i ∈ Finset.Icc 1 t, ‖(1 - θ) ^ (t - i) • F i ω‖ := norm_sum_le _ _
          _ = ∑ i ∈ Finset.Icc 1 t, |(1 - θ) ^ (t - i)| * ‖F i ω‖ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖ := by
              refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              rw [abs_of_nonneg (pow_nonneg (by linarith [hθ_mem.2]) _)]
              exact pow_le_pow_left₀ (by linarith [hθ_mem.2]) (by linarith [hK_min θ hθ]) _
      have hterm3 : ‖(θ' - θ_star) • (Gθ - Gθ')‖ ≤
          |θ - θ'| * ∑ i ∈ Finset.Icc 1 t, ((t - i : ℕ) : ℝ) * w ^ (t - i - 1) * ‖F i ω‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hstar_le : |θ' - θ_star| ≤ 1 := abs_le.2 ⟨by linarith [hθ'_mem.1, hθ_star.2],
          by linarith [hθ'_mem.2, hθ_star.1]⟩
        have hGdiff_eq : Gθ - Gθ' =
            ∑ i ∈ Finset.Icc 1 t, ((1 - θ) ^ (t - i) - (1 - θ') ^ (t - i)) • F i ω := by
          dsimp only [Gθ, Gθ']
          rw [quantileResidualCumulative_eq_sum, quantileResidualCumulative_eq_sum,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sub_smul]
        have hGdiff_le : ‖Gθ - Gθ'‖ ≤
            |θ - θ'| * ∑ i ∈ Finset.Icc 1 t, ((t - i : ℕ) : ℝ) * w ^ (t - i - 1) * ‖F i ω‖ := by
          rw [hGdiff_eq]
          calc ‖∑ i ∈ Finset.Icc 1 t, ((1 - θ) ^ (t - i) - (1 - θ') ^ (t - i)) • F i ω‖
              ≤ ∑ i ∈ Finset.Icc 1 t,
                  ‖((1 - θ) ^ (t - i) - (1 - θ') ^ (t - i)) • F i ω‖ := norm_sum_le _ _
            _ = ∑ i ∈ Finset.Icc 1 t,
                  |(1 - θ) ^ (t - i) - (1 - θ') ^ (t - i)| * ‖F i ω‖ := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [norm_smul, Real.norm_eq_abs]
            _ ≤ ∑ i ∈ Finset.Icc 1 t,
                  (((t - i : ℕ) : ℝ) * w ^ (t - i - 1) * |θ - θ'|) * ‖F i ω‖ := by
                refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                have hpow := abs_pow_sub_pow_le (t - i) (by linarith [hθ_mem.2])
                  (sub_le_sub_left (hK_min θ hθ) 1) (by linarith [hθ'_mem.2])
                  (sub_le_sub_left (hK_min θ' hθ') 1)
                have hsub_eq : |(1 - θ) - (1 - θ')| = |θ - θ'| := by
                  rw [show (1 - θ) - (1 - θ') = -(θ - θ') by ring, abs_neg]
                rwa [hsub_eq] at hpow
            _ = |θ - θ'| *
                  ∑ i ∈ Finset.Icc 1 t, ((t - i : ℕ) : ℝ) * w ^ (t - i - 1) * ‖F i ω‖ := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ by ring
        exact (mul_le_of_le_one_left (norm_nonneg _) hstar_le).trans hGdiff_le
      calc ‖R θ t - R θ' t‖
          ≤ ‖((1 - θ) ^ t - (1 - θ') ^ t) • Δ₀ + (θ - θ') • Gθ‖ +
              ‖(θ' - θ_star) • (Gθ - Gθ')‖ := by
              rw [hsplit]
              exact norm_add_le _ _
        _ ≤ ‖((1 - θ) ^ t - (1 - θ') ^ t) • Δ₀‖ + ‖(θ - θ') • Gθ‖ +
              ‖(θ' - θ_star) • (Gθ - Gθ')‖ := by
              gcongr
              exact norm_add_le _ _
        _ ≤ |θ - θ'| * (‖Δ₀‖ / θ_min) +
              |θ - θ'| * ∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖ +
              |θ - θ'| * ∑ i ∈ Finset.Icc 1 t, ((t - i : ℕ) : ℝ) * w ^ (t - i - 1) * ‖F i ω‖ :=
              add_le_add (add_le_add hterm1 hterm2) hterm3
        _ = |θ - θ'| * (‖Δ₀‖ / θ_min + (∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖) +
              ∑ i ∈ Finset.Icc 1 t, ((t - i : ℕ) : ℝ) * w ^ (t - i - 1) * ‖F i ω‖) := by ring
    have hterm_sq_diff : ∀ t : ℕ,
        |‖R θ t‖ ^ 2 - ‖R θ' t‖ ^ 2| ≤
          ((3 * (‖Δ₀‖ ^ 2 / θ_min ^ 2 +
            (1 / θ_min) * ∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖ ^ 2 +
            (1 / θ_min ^ 2) * ∑ i ∈ Finset.Icc 1 t,
              ((t - i : ℕ) : ℝ) * w ^ (t - i - 1) * ‖F i ω‖ ^ 2)) +
          (3 * (‖Δ₀‖ ^ 2 +
            (1 / θ_min) * ∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖ ^ 2 +
            ‖F (t + 1) ω‖ ^ 2))) * |θ - θ'| := by
      intro t
      let d := ‖Δ₀‖ / θ_min + (∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖) +
        ∑ i ∈ Finset.Icc 1 t, ((t - i : ℕ) : ℝ) * w ^ (t - i - 1) * ‖F i ω‖
      let mgSq := (1 / θ_min) * ∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖ ^ 2
      let mgDerivSq := (1 / θ_min ^ 2) *
        ∑ i ∈ Finset.Icc 1 t, ((t - i : ℕ) : ℝ) * w ^ (t - i - 1) * ‖F i ω‖ ^ 2
      let S_sq := 3 * (‖Δ₀‖ ^ 2 + mgSq + ‖F (t + 1) ω‖ ^ 2)
      have hS_sq0 : 0 ≤ S_sq := by
        have hmg0 : 0 ≤ mgSq :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ by positivity)
        positivity
      have hd_nonneg : 0 ≤ d := by
        have hs1 : 0 ≤ ∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖ :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg hw0 _) (norm_nonneg _)
        have hs2 : 0 ≤ ∑ i ∈ Finset.Icc 1 t, ((t - i : ℕ) : ℝ) * w ^ (t - i - 1) * ‖F i ω‖ :=
          Finset.sum_nonneg fun i _ ↦ by positivity
        positivity
      have h1 : |‖R θ t‖ ^ 2 - ‖R θ' t‖ ^ 2| ≤ ‖R θ t - R θ' t‖ * (‖R θ t‖ + ‖R θ' t‖) := by
        rw [show ‖R θ t‖ ^ 2 - ‖R θ' t‖ ^ 2 = (‖R θ t‖ - ‖R θ' t‖) * (‖R θ t‖ + ‖R θ' t‖) by ring,
          abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _)
          (add_nonneg (norm_nonneg _) (norm_nonneg _))
      have h2 : ‖R θ t‖ + ‖R θ' t‖ ≤ 2 * Real.sqrt S_sq := by
        have ha : ‖R θ t‖ ≤ Real.sqrt S_sq := Real.le_sqrt_of_sq_le (hR_bound hθ t)
        have hb : ‖R θ' t‖ ≤ Real.sqrt S_sq := Real.le_sqrt_of_sq_le (hR_bound hθ' t)
        linarith
      have h3 : d ^ 2 ≤ 3 * (‖Δ₀‖ ^ 2 / θ_min ^ 2 + mgSq + mgDerivSq) := by
        have ha2 : (‖Δ₀‖ / θ_min) ^ 2 = ‖Δ₀‖ ^ 2 / θ_min ^ 2 := by ring
        have hb2 : (∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖) ^ 2 ≤ mgSq := by
          have hcs := sum_weighted_sq_le (s := Finset.Icc 1 t)
            (a := fun i ↦ w ^ (t - i)) (f := fun i ↦ ‖F i ω‖) (fun i _ ↦ pow_nonneg hw0 _)
          have hpow := sum_Icc_pow_sub_le hw0 hsum1 hθ_pos t
          calc (∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖) ^ 2
              ≤ (∑ i ∈ Finset.Icc 1 t, w ^ (t - i)) *
                  ∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖ ^ 2 := hcs
            _ ≤ mgSq := by
                dsimp only [mgSq]
                gcongr
        have hc2 : (∑ i ∈ Finset.Icc 1 t,
              ((t - i : ℕ) : ℝ) * w ^ (t - i - 1) * ‖F i ω‖) ^ 2 ≤ mgDerivSq := by
          have hcs := sum_weighted_sq_le (s := Finset.Icc 1 t)
            (a := fun i ↦ ((t - i : ℕ) : ℝ) * w ^ (t - i - 1)) (f := fun i ↦ ‖F i ω‖)
            (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hw0 _))
          have hpow := sum_Icc_sub_mul_pow_le hw0 hsum1 hθ_pos t
          calc (∑ i ∈ Finset.Icc 1 t, ((t - i : ℕ) : ℝ) * w ^ (t - i - 1) * ‖F i ω‖) ^ 2
              = (∑ i ∈ Finset.Icc 1 t, (((t - i : ℕ) : ℝ) * w ^ (t - i - 1)) * ‖F i ω‖) ^ 2 := rfl
            _ ≤ (∑ i ∈ Finset.Icc 1 t, ((t - i : ℕ) : ℝ) * w ^ (t - i - 1)) *
                  ∑ i ∈ Finset.Icc 1 t, (((t - i : ℕ) : ℝ) * w ^ (t - i - 1)) * ‖F i ω‖ ^ 2 := hcs
            _ ≤ mgDerivSq := by
                dsimp only [mgDerivSq]
                have heq : (∑ i ∈ Finset.Icc 1 t,
                      (((t - i : ℕ) : ℝ) * w ^ (t - i - 1)) * ‖F i ω‖ ^ 2) =
                    ∑ i ∈ Finset.Icc 1 t, ((t - i : ℕ) : ℝ) * w ^ (t - i - 1) * ‖F i ω‖ ^ 2 :=
                  Finset.sum_congr rfl fun i _ ↦ by ring
                rw [heq]
                gcongr
        let x₁ := ‖Δ₀‖ / θ_min
        let x₂ := ∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖
        let x₃ := ∑ i ∈ Finset.Icc 1 t, ((t - i : ℕ) : ℝ) * w ^ (t - i - 1) * ‖F i ω‖
        have htri : (x₁ + x₂ + x₃) ^ 2 ≤ 3 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) := by
          nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (x₁ - x₃), sq_nonneg (x₂ - x₃)]
        calc d ^ 2 = (x₁ + x₂ + x₃) ^ 2 := rfl
          _ ≤ 3 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) := htri
          _ ≤ 3 * (‖Δ₀‖ ^ 2 / θ_min ^ 2 + mgSq + mgDerivSq) := by
              have hx₁ : x₁ ^ 2 = ‖Δ₀‖ ^ 2 / θ_min ^ 2 := ha2
              linarith
      have h4 : 2 * d * Real.sqrt S_sq ≤ d ^ 2 + S_sq := by
        nlinarith [sq_nonneg (d - Real.sqrt S_sq), Real.sq_sqrt hS_sq0]
      calc |‖R θ t‖ ^ 2 - ‖R θ' t‖ ^ 2|
          ≤ ‖R θ t - R θ' t‖ * (‖R θ t‖ + ‖R θ' t‖) := h1
        _ ≤ (|θ - θ'| * d) * (2 * Real.sqrt S_sq) :=
            mul_le_mul (hdiff_bound t) h2 (add_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_nonneg (abs_nonneg _) hd_nonneg)
        _ = (2 * d * Real.sqrt S_sq) * |θ - θ'| := by ring
        _ ≤ (d ^ 2 + S_sq) * |θ - θ'| := by gcongr
        _ ≤ ((3 * (‖Δ₀‖ ^ 2 / θ_min ^ 2 + mgSq + mgDerivSq)) + S_sq) * |θ - θ'| := by gcongr
    dsimp only
    rw [wesPredictiveLoss_eq_sum_norm_sq μ₀_theta (wesObservable E θ_star μ₀) θ hT_pos ω,
      wesPredictiveLoss_eq_sum_norm_sq μ₀_theta (wesObservable E θ_star μ₀) θ' hT_pos ω,
      ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (one_div_nonneg.2 (Nat.cast_nonneg T)), Real.dist_eq]
    calc (1 / (T : ℝ)) * |∑ t ∈ Finset.range T, (‖R θ t‖ ^ 2 - ‖R θ' t‖ ^ 2)|
        ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, |‖R θ t‖ ^ 2 - ‖R θ' t‖ ^ 2| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
            ((3 * (‖Δ₀‖ ^ 2 / θ_min ^ 2 +
              (1 / θ_min) * ∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖ ^ 2 +
              (1 / θ_min ^ 2) * ∑ i ∈ Finset.Icc 1 t,
                ((t - i : ℕ) : ℝ) * w ^ (t - i - 1) * ‖F i ω‖ ^ 2)) +
            (3 * (‖Δ₀‖ ^ 2 +
              (1 / θ_min) * ∑ i ∈ Finset.Icc 1 t, w ^ (t - i) * ‖F i ω‖ ^ 2 +
              ‖F (t + 1) ω‖ ^ 2))) * |θ - θ'| := by
          gcongr with t _
          exact hterm_sq_diff t
      _ = wesLipschitzCoeff E θ_star μ₀ μ₀_theta θ_min T ω * |θ - θ'| := by
          unfold wesLipschitzCoeff wesLipschitzTerm
          simp only [hT, ↓reduceIte, ← Finset.sum_mul]
          dsimp only [w, Δ₀, F]
          ring

private lemma integrable_and_integral_wesLipschitzTerm_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E)
    {θ_star : ℝ} (hθ_star : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ) {θ_min : ℝ} (hθ_pos : 0 < θ_min)
    (hθ_lt : θ_min < 1) (t : ℕ) :
    let Δ₀ : QuantileL2 :=
      TauCeti.WassersteinSpace.quantileLp μ₀_theta - TauCeti.WassersteinSpace.quantileLp μ₀
    Integrable (wesLipschitzTerm E θ_star μ₀ μ₀_theta θ_min t) P ∧
      ∫ ω, wesLipschitzTerm E θ_star μ₀ μ₀_theta θ_min t ω ∂P ≤
        3 * (‖Δ₀‖ ^ 2 / θ_min ^ 2 + hE.σBound ^ 2 / θ_min ^ 2 +
          hE.σBound ^ 2 / θ_min ^ 4) +
        3 * (‖Δ₀‖ ^ 2 + hE.σBound ^ 2 / θ_min ^ 2 + hE.σBound ^ 2) := by
  have := hE.isProbabilityMeasure
  let Δ₀ : QuantileL2 :=
    TauCeti.WassersteinSpace.quantileLp μ₀_theta - TauCeti.WassersteinSpace.quantileLp μ₀
  let F := quantileResidualLp (wesPredictor E θ_star μ₀) (wesObservable E θ_star μ₀)
  have hσBound0 : 0 ≤ hE.σBound := hE.σBound_nonneg
  have h1θ : 0 ≤ 1 - θ_min := by linarith
  have hsum1 : (1 - θ_min) + θ_min = 1 := by ring
  have hmg1_int : Integrable (fun ω ↦ (1 / θ_min) *
      ∑ i ∈ Finset.Icc 1 t, (1 - θ_min) ^ (t - i) * ‖F i ω‖ ^ 2) P :=
    (MeasureTheory.integrable_finsetSum _ fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      exact (hE.integrable_quantileResidualLp hθ_star μ₀ hi.1).2.1.const_mul _).const_mul _
  have hmg2_int : Integrable (fun ω ↦ (1 / θ_min ^ 2) *
      ∑ i ∈ Finset.Icc 1 t,
        ((t - i : ℕ) : ℝ) * (1 - θ_min) ^ (t - i - 1) * ‖F i ω‖ ^ 2) P :=
    (MeasureTheory.integrable_finsetSum _ fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      exact (hE.integrable_quantileResidualLp hθ_star μ₀ hi.1).2.1.const_mul _).const_mul _
  have hFt1_int : Integrable (fun ω ↦ ‖F (t + 1) ω‖ ^ 2) P :=
    (hE.integrable_quantileResidualLp hθ_star μ₀ (Nat.le_add_left 1 t)).2.1
  have hc1 : Integrable (fun _ : Ω ↦ ‖Δ₀‖ ^ 2 / θ_min ^ 2) P := integrable_const _
  have hc2 : Integrable (fun _ : Ω ↦ ‖Δ₀‖ ^ 2) P := integrable_const _
  have hpart1_int : Integrable (fun ω ↦
      3 * (‖Δ₀‖ ^ 2 / θ_min ^ 2 +
        (1 / θ_min) * ∑ i ∈ Finset.Icc 1 t, (1 - θ_min) ^ (t - i) * ‖F i ω‖ ^ 2 +
        (1 / θ_min ^ 2) * ∑ i ∈ Finset.Icc 1 t,
          ((t - i : ℕ) : ℝ) * (1 - θ_min) ^ (t - i - 1) * ‖F i ω‖ ^ 2)) P :=
    ((hc1.fun_add hmg1_int).fun_add hmg2_int).const_mul 3
  have hpart2_int : Integrable (fun ω ↦
      3 * (‖Δ₀‖ ^ 2 +
        (1 / θ_min) * ∑ i ∈ Finset.Icc 1 t, (1 - θ_min) ^ (t - i) * ‖F i ω‖ ^ 2 +
        ‖F (t + 1) ω‖ ^ 2)) P :=
    ((hc2.fun_add hmg1_int).fun_add hFt1_int).const_mul 3
  have hint_term : Integrable (wesLipschitzTerm E θ_star μ₀ μ₀_theta θ_min t) P :=
    hpart1_int.fun_add hpart2_int
  refine ⟨hint_term, ?_⟩
  have hE_mg1 : ∫ ω, (1 / θ_min) *
      ∑ i ∈ Finset.Icc 1 t, (1 - θ_min) ^ (t - i) * ‖F i ω‖ ^ 2 ∂P ≤
      hE.σBound ^ 2 / θ_min ^ 2 := by
    rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      exact (hE.integrable_quantileResidualLp hθ_star μ₀ hi.1).2.1.const_mul _]
    calc (1 / θ_min) * ∑ i ∈ Finset.Icc 1 t,
          ∫ ω, (1 - θ_min) ^ (t - i) * ‖F i ω‖ ^ 2 ∂P
        = (1 / θ_min) * ∑ i ∈ Finset.Icc 1 t, (1 - θ_min) ^ (t - i) * hE.σ i ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Finset.mem_Icc] at hi
            rw [integral_const_mul,
              (hE.condExp_norm_sq_and_fourth_quantileResidualLp hθ_star μ₀ hi.1).2.1]
      _ ≤ (1 / θ_min) * ∑ i ∈ Finset.Icc 1 t, (1 - θ_min) ^ (t - i) * hE.σBound ^ 2 := by
            gcongr with i _
            · exact hE.σ_nonneg i
            · exact hE.σ_le_σBound i
      _ = (1 / θ_min) * ((∑ i ∈ Finset.Icc 1 t, (1 - θ_min) ^ (t - i)) * hE.σBound ^ 2) := by
            rw [Finset.sum_mul]
      _ ≤ (1 / θ_min) * ((1 / θ_min) * hE.σBound ^ 2) := by
            gcongr
            exact sum_Icc_pow_sub_le h1θ hsum1 hθ_pos t
      _ = hE.σBound ^ 2 / θ_min ^ 2 := by ring
  have hE_mg2 : ∫ ω, (1 / θ_min ^ 2) *
      ∑ i ∈ Finset.Icc 1 t,
        ((t - i : ℕ) : ℝ) * (1 - θ_min) ^ (t - i - 1) * ‖F i ω‖ ^ 2 ∂P ≤
      hE.σBound ^ 2 / θ_min ^ 4 := by
    rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      exact (hE.integrable_quantileResidualLp hθ_star μ₀ hi.1).2.1.const_mul _]
    calc (1 / θ_min ^ 2) * ∑ i ∈ Finset.Icc 1 t,
          ∫ ω, ((t - i : ℕ) : ℝ) * (1 - θ_min) ^ (t - i - 1) * ‖F i ω‖ ^ 2 ∂P
        = (1 / θ_min ^ 2) * ∑ i ∈ Finset.Icc 1 t,
            ((t - i : ℕ) : ℝ) * (1 - θ_min) ^ (t - i - 1) * hE.σ i ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Finset.mem_Icc] at hi
            rw [integral_const_mul,
              (hE.condExp_norm_sq_and_fourth_quantileResidualLp hθ_star μ₀ hi.1).2.1]
      _ ≤ (1 / θ_min ^ 2) * ∑ i ∈ Finset.Icc 1 t,
            ((t - i : ℕ) : ℝ) * (1 - θ_min) ^ (t - i - 1) * hE.σBound ^ 2 := by
            gcongr with i _
            · exact hE.σ_nonneg i
            · exact hE.σ_le_σBound i
      _ = (1 / θ_min ^ 2) *
            ((∑ i ∈ Finset.Icc 1 t, ((t - i : ℕ) : ℝ) * (1 - θ_min) ^ (t - i - 1)) *
              hE.σBound ^ 2) := by
            rw [Finset.sum_mul]
      _ ≤ (1 / θ_min ^ 2) * ((1 / θ_min ^ 2) * hE.σBound ^ 2) := by
            gcongr
            exact sum_Icc_sub_mul_pow_le h1θ hsum1 hθ_pos t
      _ = hE.σBound ^ 2 / θ_min ^ 4 := by ring
  have hE_Ft1 : ∫ ω, ‖F (t + 1) ω‖ ^ 2 ∂P ≤ hE.σBound ^ 2 := by
    rw [(hE.condExp_norm_sq_and_fourth_quantileResidualLp hθ_star μ₀ (Nat.le_add_left 1 t)).2.1]
    gcongr
    · exact hE.σ_nonneg (t + 1)
    · exact hE.σ_le_σBound (t + 1)
  unfold wesLipschitzTerm
  dsimp only
  rw [integral_add hpart1_int hpart2_int, integral_const_mul, integral_const_mul,
    integral_add (hc1.fun_add hmg1_int) hmg2_int,
    integral_add hc1 hmg1_int,
    integral_add (hc2.fun_add hmg1_int) hFt1_int,
    integral_add hc2 hmg1_int,
    integral_const, integral_const, probReal_univ, smul_eq_mul, one_mul, smul_eq_mul, one_mul]
  linarith

/-- Uniform $L^1$ bound proving that `wesLipschitzCoeff` is stochastically bounded (`O_p(1)`)
under `WesStandingAssumption` (`\label{apx:stochastic_eqcon_2}`). -/
theorem WesStandingAssumption.isStochBounded_wesLipschitzCoeff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : ℕ → RandomPushforwardMap P} (hE : WesStandingAssumption P E)
    {θ_star : ℝ} (hθ_star : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ) {θ_min : ℝ} (hθ_pos : 0 < θ_min)
    (hθ_lt : θ_min < 1) :
    IsStochBounded P (wesLipschitzCoeff E θ_star μ₀ μ₀_theta θ_min) := by
  have := hE.isProbabilityMeasure
  let Δ₀ : QuantileL2 :=
    TauCeti.WassersteinSpace.quantileLp μ₀_theta - TauCeti.WassersteinSpace.quantileLp μ₀
  let B : ℝ := 3 * (‖Δ₀‖ ^ 2 / θ_min ^ 2 + hE.σBound ^ 2 / θ_min ^ 2 +
      hE.σBound ^ 2 / θ_min ^ 4) +
    3 * (‖Δ₀‖ ^ 2 + hE.σBound ^ 2 / θ_min ^ 2 + hE.σBound ^ 2)
  have hσBound0 : 0 ≤ hE.σBound := hE.σBound_nonneg
  refine ProbabilityTheory.isStochBounded_of_integral_le
    (wesLipschitzCoeff E θ_star μ₀ μ₀_theta θ_min) (B := B)
    (Eventually.of_forall fun T ↦ ?_)
  by_cases hT : T = 0
  · subst hT
    have hz : wesLipschitzCoeff E θ_star μ₀ μ₀_theta θ_min 0 = fun _ ↦ 0 :=
      funext fun ω ↦ by simp [wesLipschitzCoeff]
    rw [hz]
    refine ⟨integrable_zero _ _ _, ?_⟩
    simp only [abs_zero, integral_zero]
    positivity
  · have hterm := fun t : ℕ ↦
      integrable_and_integral_wesLipschitzTerm_le hE hθ_star μ₀ μ₀_theta hθ_pos hθ_lt t
    have h_eq : wesLipschitzCoeff E θ_star μ₀ μ₀_theta θ_min T =
        fun ω ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          wesLipschitzTerm E θ_star μ₀ μ₀_theta θ_min t ω :=
      funext fun ω ↦ by simp [wesLipschitzCoeff, hT]
    have hint : Integrable (wesLipschitzCoeff E θ_star μ₀ μ₀_theta θ_min T) P := by
      rw [h_eq]
      exact (MeasureTheory.integrable_finsetSum _ fun t _ ↦ (hterm t).1).const_mul _
    refine ⟨hint, ?_⟩
    have habs_eq : (fun ω ↦ |wesLipschitzCoeff E θ_star μ₀ μ₀_theta θ_min T ω|) =
        wesLipschitzCoeff E θ_star μ₀ μ₀_theta θ_min T :=
      funext fun ω ↦ abs_of_nonneg (wesLipschitzCoeff_nonneg E θ_star μ₀ μ₀_theta hθ_pos hθ_lt T ω)
    rw [habs_eq, h_eq, integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun t _ ↦ (hterm t).1]
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hT)
    calc (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          ∫ ω, wesLipschitzTerm E θ_star μ₀ μ₀_theta θ_min t ω ∂P
        ≤ (1 / (T : ℝ)) * ∑ _t ∈ Finset.range T, B := by
          gcongr with t _
          exact (hterm t).2
      _ = (1 / (T : ℝ)) * ((T : ℝ) * B) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = B := by field_simp [hT_pos.ne']

/-! ### 4. Uniform Convergence in Probability (`\label{thm:uniform_convergence}`,
`main.tex:571-573`) -/

/-- **Uniform Convergence in Probability (Measurable Discrepancy Envelope)**
(`\label{thm:uniform_convergence}`, `main.tex:571-573`):
for every compact subset $K \subseteq (0, 1)$, under `WesStandingAssumption` and existence of the
Cesàro variance limit $C_\infty = \lim_{T \to \infty} \frac{1}{T} \sum_{t=1}^T \sigma_t^2$,
there exists a sequence of measurable uniform discrepancy envelopes $U_T(\omega)$ satisfying
$|L_T(\theta, \omega) - L_\infty(\theta)| \le U_T(\omega)$ for all $\theta \in K$ and
$U_T \overset{p}{\longrightarrow} 0$. -/
theorem WesStandingAssumption.exists_uniform_envelope_wesPredictiveLoss
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : ℕ → RandomPushforwardMap P}
    (hE : WesStandingAssumption P E) {θ_star : ℝ} (hθ_star : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ) {C_inf : ℝ}
    (hcesaro : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ i ∈ Finset.Icc 1 T, hE.σ i ^ 2)
      atTop (nhds C_inf))
    {K : Set ℝ} (hK : IsCompact K) (hK_sub : K ⊆ Ioo (0 : ℝ) 1) :
    ∃ U : ℕ → Ω → ℝ, (∀ T, Measurable (U T)) ∧
      (∀ T ω, ∀ θ ∈ K,
        |wesPredictiveLoss μ₀_theta (wesObservable E θ_star μ₀) θ T ω -
          wesLimitLoss C_inf θ_star θ| ≤ U T ω) ∧
      TendstoInMeasure P U atTop (fun _ ↦ (0 : ℝ)) := by
  have := hE.isProbabilityMeasure
  by_cases hK_ne : K.Nonempty
  · obtain ⟨θ_min, hθ_minK, hθ_min_le⟩ := hK.exists_isMinOn hK_ne continuousOn_id
    have hθ_min_mem := hK_sub hθ_minK
    exact ProbabilityTheory.exists_measurable_envelope_tendstoInMeasure_of_isCompact P hK
      (continuousOn_wesLimitLoss C_inf θ_star hK_sub)
      (fun T θ hθ ↦ measurable_wesPredictiveLoss E hθ_star μ₀ μ₀_theta
        ⟨(hK_sub hθ).1.le, (hK_sub hθ).2.le⟩ T)
      (fun θ hθ ↦ (hE.tendstoInMeasure_wesPredictiveLoss hθ_star μ₀ μ₀_theta
        (hK_sub hθ).1 (hK_sub hθ).2 hcesaro).1)
      (hE.isStochBounded_wesLipschitzCoeff hθ_star μ₀ μ₀_theta hθ_min_mem.1 hθ_min_mem.2)
      (isStochLipschitzOn_wesPredictiveLoss E hθ_star μ₀ μ₀_theta hθ_min_mem.1 hθ_min_mem.2
        hK_sub hθ_min_le)
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    subst hK_ne
    refine ⟨fun _ _ ↦ 0, fun _ ↦ measurable_const, fun _ _ _ hθ ↦ False.elim hθ,
      ProbabilityTheory.tendstoInMeasure_const_of_tendsto P tendsto_const_nhds⟩

/-- **Uniform Convergence in Probability (`\label{thm:uniform_convergence}`,
`main.tex:571-573`)**:
under `WesStandingAssumption` and existence of the Cesàro variance limit $C_\infty$, for every
compact $K \subseteq (0, 1)$ and every $\varepsilon > 0$,
$$\mathbb{P}\!\left(\sup_{\theta \in K} |L_T(\theta) - L_\infty(\theta)| \ge \varepsilon\right)
\longrightarrow 0 \quad \text{as } T \to \infty.$$ -/
theorem WesStandingAssumption.tendsto_measureReal_sup_wesPredictiveLoss
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {E : ℕ → RandomPushforwardMap P}
    (hE : WesStandingAssumption P E) {θ_star : ℝ} (hθ_star : θ_star ∈ Icc (0 : ℝ) 1)
    (μ₀ μ₀_theta : TauCeti.WassersteinSpace 2 ℝ) {C_inf : ℝ}
    (hcesaro : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ i ∈ Finset.Icc 1 T, hE.σ i ^ 2)
      atTop (nhds C_inf))
    {K : Set ℝ} (hK : IsCompact K) (hK_sub : K ⊆ Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℕ ↦
        P.real {ω | ε ≤ sSup ((fun θ ↦
          |wesPredictiveLoss μ₀_theta (wesObservable E θ_star μ₀) θ T ω -
            wesLimitLoss C_inf θ_star θ|) '' K)})
      atTop (nhds 0) ∧
    Tendsto (fun T : ℕ ↦
        P.real {ω | ∃ θ ∈ K,
          ε ≤ |wesPredictiveLoss μ₀_theta (wesObservable E θ_star μ₀) θ T ω -
            wesLimitLoss C_inf θ_star θ|})
      atTop (nhds 0) := by
  have := hE.isProbabilityMeasure
  obtain ⟨U, _, hU_bound, hU_tend⟩ :=
    hE.exists_uniform_envelope_wesPredictiveLoss
      hθ_star μ₀ μ₀_theta hcesaro hK hK_sub
  have hU_prob : Tendsto (fun T : ℕ ↦ P.real {ω | ε ≤ U T ω}) atTop (nhds 0) := by
    have ht := (tendstoInMeasure_iff_measureReal_dist.1 hU_tend) ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ measureReal_mono fun ω hω ↦ ?_) ht
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero] at hω ⊢
    exact hω.trans (le_abs_self _)
  refine ⟨?_, ?_⟩
  · refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ measureReal_mono fun ω hω ↦ ?_)
      hU_prob
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_cases hK_ne : K.Nonempty
    · have hs_le : sSup ((fun θ ↦
          |wesPredictiveLoss μ₀_theta (wesObservable E θ_star μ₀) θ T ω -
            wesLimitLoss C_inf θ_star θ|) '' K) ≤ U T ω := by
        refine csSup_le (hK_ne.image _) ?_
        rintro _ ⟨θ, hθK, rfl⟩
        exact hU_bound T ω θ hθK
      exact hω.trans hs_le
    · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
      subst hK_ne
      simp only [Set.image_empty, Real.sSup_empty] at hω
      exact False.elim (by linarith)
  · refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun T ↦ measureReal_mono fun ω hω ↦ ?_)
      hU_prob
    obtain ⟨θ, hθK, hθ_ge⟩ := hω
    exact hθ_ge.trans (hU_bound T ω θ hθK)

end Papers.arxiv_2606_05560
