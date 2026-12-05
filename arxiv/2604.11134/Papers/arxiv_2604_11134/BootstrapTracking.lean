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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2604_11134.BootstrapVariance
public import Papers.arxiv_2604_11134.Lyapunov

import PaperLib.Analysis.NormedSpace.Smoothness
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Limit-Cycle Distance Barrier, Cycle Tracking, and Period Averages (Theorem 3.3, Steps 2–3)

Mean trajectory remainder estimates, squared-distance Lyapunov barrier (Step 2), Gronwall
deterministic limit-cycle trajectory tracking (Step 3), and period-shifted coordinate average and
second-moment bounds for Theorem 3.3 (`\label{t.bootstrap}`) in Section 3 of Jean-Christophe
Mourrat and Loucas Pillaud-Vivien, *Oscillating solutions to the mean-field Langevin
descent-ascent flow* (`arXiv:2604.11134`, `wasserstein_gda.tex`).

## Main declarations

- `meanRemainder`, `meanRemainder_apply_zero`, `meanRemainder_apply_one`: fluctuation remainder
  vector $R_t$ in $\partial_t p_t = F_\alpha(p_t) + R_t$.
- `bootstrap_step2_dist`: Lyapunov barrier $\mathrm{dist}(p_t, \mathscr{C}_\alpha) \le \alpha^{1-k}$
  over $[t_0, t_0 + T]$ (Step 2 of `\label{t.bootstrap}`).
- `bootstrapCycleConst`, `bootstrap_step3_cycle_tracking`: Gronwall tracking $|p_t - \bar p_t| \le
  C \alpha^{1-k}$ along the nearest limit-cycle trajectory $\bar p_t$ (Step 3 of
  `\label{t.bootstrap}`).
- `period_shifted_mean_and_sq_bounds`: coordinate period-average estimates `(3.14)` for $m_t$ and
  $n_t$ over $[t_0, t_0 + T_\alpha]$.

## Source correspondence

- Proof of Theorem 3.3 (`\label{t.bootstrap}`, Steps 2–3 and equations `(3.9)`, `(3.11)–(3.14)`)
  in Section 3 of `wasserstein_gda.tex`.

-/

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2604_11134

public section

/-! ### Mean trajectory remainder and Lyapunov distance barrier -/

/-- Fluctuation remainder $R_t = \frac{1}{3}(m_t^3 - \mathbb{E}[X_t^3],
n_t^3 - \mathbb{E}[Y_t^3])$ in $\partial_t p_t = F_\alpha(p_t) + R_t$. -/
@[expose] noncomputable def meanRemainder {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (X Y : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : EuclideanSpace ℝ (Fin 2) :=
  planarPt
    (-meanProcess P X t * (∫ ω, centeredProcess P X t ω ^ 2 ∂P) -
      (∫ ω, centeredProcess P X t ω ^ 3 ∂P) / 3)
    (-meanProcess P Y t * (∫ ω, centeredProcess P Y t ω ^ 2 ∂P) -
      (∫ ω, centeredProcess P Y t ω ^ 3 ∂P) / 3)

lemma meanRemainder_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (X Y : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    meanRemainder P X Y t =
      planarPt
        (-meanProcess P X t * (∫ ω, centeredProcess P X t ω ^ 2 ∂P) -
          (∫ ω, centeredProcess P X t ω ^ 3 ∂P) / 3)
        (-meanProcess P Y t * (∫ ω, centeredProcess P Y t ω ^ 2 ∂P) -
          (∫ ω, centeredProcess P Y t ω ^ 3 ∂P) / 3) :=
  rfl

@[simp]
lemma meanRemainder_apply_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (X Y : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    meanRemainder P X Y t 0 =
      -meanProcess P X t * (∫ ω, centeredProcess P X t ω ^ 2 ∂P) -
        (∫ ω, centeredProcess P X t ω ^ 3 ∂P) / 3 :=
  rfl

@[simp]
lemma meanRemainder_apply_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (X Y : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    meanRemainder P X Y t 1 =
      -meanProcess P Y t * (∫ ω, centeredProcess P Y t ω ^ 2 ∂P) -
        (∫ ω, centeredProcess P Y t ω ^ 3 ∂P) / 3 :=
  rfl

private lemma planarPt_smul_add (a b : ℝ) :
    planarPt a b = a • planarPt 1 0 + b • planarPt 0 1 := by
  ext i
  fin_cases i <;> simp

/-- Right-sided derivative of the planar mean trajectory $p_t = (m_t, n_t)$:
$\partial_t p_t = F_\alpha(p_t) + R_t$. -/
lemma hasDerivWithinAt_meanPt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α ε : ℝ} (hε : 0 ≤ ε) {X Y : ℝ≥0 → Ω → ℝ}
    (hsol : IsMFLDASolution ℱ B B' P α ε X Y)
    (hinit : ∀ᵐ ω ∂P, X 0 ω ^ 2 + Y 0 ω ^ 2 ≤ 8) (s : ℝ≥0) :
    HasDerivWithinAt
      (fun u : ℝ ↦ planarPt (meanProcess P X u.toNNReal) (meanProcess P Y u.toNNReal))
      (driftVec α (planarPt (meanProcess P X s) (meanProcess P Y s)) +
        meanRemainder P X Y s) (Set.Ici 0) s := by
  have hint4 := (ae_init_even_moment_bound hsol hinit 2).1
  have hdx := hasDerivWithinAt_meanProcess_X hε hsol (by simpa using hint4) s
  have hdy := hasDerivWithinAt_meanProcess_Y hε hsol (by simpa using hint4) s
  obtain ⟨-, -, hXq, hYq, -, -⟩ := centered_process_integrable_up_to_six hε hsol hinit s
  have hdecX :
      -(∫ ω, X s ω ^ 3 ∂P) / 3 =
        -(meanProcess P X s ^ 3 / 3) -
          meanProcess P X s * (∫ ω, (X s ω - meanProcess P X s) ^ 2 ∂P) -
          (∫ ω, (X s ω - meanProcess P X s) ^ 3 ∂P) / 3 :=
    mean_cube_decomp_div_three (by simpa only [pow_one] using hXq 1 (by omega))
      (hXq 2 (by omega)) (hXq 3 (by omega))
  have hdecY :
      -(∫ ω, Y s ω ^ 3 ∂P) / 3 =
        -(meanProcess P Y s ^ 3 / 3) -
          meanProcess P Y s * (∫ ω, (Y s ω - meanProcess P Y s) ^ 2 ∂P) -
          (∫ ω, (Y s ω - meanProcess P Y s) ^ 3 ∂P) / 3 :=
    mean_cube_decomp_div_three (by simpa only [pow_one] using hYq 1 (by omega))
      (hYq 2 (by omega)) (hYq 3 (by omega))
  have hsx : HasDerivWithinAt (fun u : ℝ ↦ meanProcess P X u.toNNReal • planarPt 1 0)
      ((-α * meanProcess P Y s + meanProcess P X s - (∫ ω, X s ω ^ 3 ∂P) / 3) •
        planarPt 1 0) (Set.Ici 0) s := by
    have hs := hdx.smul (hasDerivWithinAt_const (s : ℝ) (Set.Ici (0 : ℝ)) (planarPt 1 0))
    refine hs.congr_deriv ?_
    simp only [smul_zero, zero_add]
  have hsy : HasDerivWithinAt (fun u : ℝ ↦ meanProcess P Y u.toNNReal • planarPt 0 1)
      ((α * meanProcess P X s + meanProcess P Y s - (∫ ω, Y s ω ^ 3 ∂P) / 3) •
        planarPt 0 1) (Set.Ici 0) s := by
    have hs := hdy.smul (hasDerivWithinAt_const (s : ℝ) (Set.Ici (0 : ℝ)) (planarPt 0 1))
    refine hs.congr_deriv ?_
    simp only [smul_zero, zero_add]
  have hs_eq : (fun u : ℝ ↦ planarPt (meanProcess P X u.toNNReal) (meanProcess P Y u.toNNReal)) =
      (fun u : ℝ ↦ meanProcess P X u.toNNReal • planarPt 1 0) +
        (fun u : ℝ ↦ meanProcess P Y u.toNNReal • planarPt 0 1) :=
    funext fun u ↦ planarPt_smul_add _ _
  have hadd := hs_eq ▸ hsx.add hsy
  refine hadd.congr_deriv ?_
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      planarPt_apply_zero, planarPt_apply_one, driftVec_apply_zero, meanRemainder_apply_zero,
      centeredProcess_apply]
    linarith [hdecX]
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      planarPt_apply_zero, planarPt_apply_one, driftVec_apply_one, meanRemainder_apply_one,
      centeredProcess_apply]
    linarith [hdecY]

/-- Euclidean norm bound on the fluctuation remainder $R_t$ from second and third centered
moment bounds. -/
lemma norm_meanRemainder_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α ε k C_r : ℝ} (hα : 1 ≤ α) (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {X Y : ℝ≥0 → Ω → ℝ}
    (hsol : IsMFLDASolution ℱ B B' P α ε X Y)
    (hinit : ∀ᵐ ω ∂P, X 0 ω ^ 2 + Y 0 ω ^ 2 ≤ 8) (t : ℝ≥0)
    (hx2 : ∫ ω, centeredProcess P X t ω ^ 2 ∂P ≤ 2 * α ^ (-k))
    (hy2 : ∫ ω, centeredProcess P Y t ω ^ 2 ∂P ≤ 2 * α ^ (-k))
    (hx3 : ∫ ω, |centeredProcess P X t ω| ^ 3 ∂P ≤ C_r * α ^ (1 / 2 - k))
    (hy3 : ∫ ω, |centeredProcess P Y t ω| ^ 3 ∂P ≤ C_r * α ^ (1 / 2 - k)) :
    ‖meanRemainder P X Y t‖ ≤ Real.sqrt 2 * (6 + C_r / 3) * α ^ (1 / 2 - k) := by
  have hm_bd := mean_abs_le_three_of_init (by linarith) hε hsol hinit t
  have hpow_le : α ^ (-k) ≤ α ^ (1 / 2 - k) := Real.rpow_le_rpow_of_exponent_le hα (by linarith)
  have h0 : |meanRemainder P X Y t 0| ≤ (6 + C_r / 3) * α ^ (1 / 2 - k) := by
    simp only [meanRemainder_apply_zero]
    have h1 : |-meanProcess P X t * (∫ ω, centeredProcess P X t ω ^ 2 ∂P)| ≤
        6 * α ^ (1 / 2 - k) := by
      rw [abs_mul, abs_neg, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      calc |meanProcess P X t| * (∫ ω, centeredProcess P X t ω ^ 2 ∂P)
        _ ≤ 3 * (2 * α ^ (-k)) := mul_le_mul hm_bd.2.1 hx2 (integral_nonneg fun _ ↦ sq_nonneg _)
            (by norm_num)
        _ = 6 * α ^ (-k) := by ring
        _ ≤ 6 * α ^ (1 / 2 - k) := by gcongr
    have h2 : |(∫ ω, centeredProcess P X t ω ^ 3 ∂P) / 3| ≤ (C_r / 3) * α ^ (1 / 2 - k) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have ha : |∫ ω, centeredProcess P X t ω ^ 3 ∂P| ≤ C_r * α ^ (1 / 2 - k) := by
        refine (abs_integral_le_integral_abs).trans ?_
        have heq : ∫ ω, |centeredProcess P X t ω ^ 3| ∂P =
            ∫ ω, |centeredProcess P X t ω| ^ 3 ∂P :=
          integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [abs_pow])
        exact heq ▸ hx3
      linarith
    calc |-meanProcess P X t * (∫ ω, centeredProcess P X t ω ^ 2 ∂P) -
          (∫ ω, centeredProcess P X t ω ^ 3 ∂P) / 3|
      _ ≤ |-meanProcess P X t * (∫ ω, centeredProcess P X t ω ^ 2 ∂P)| +
          |(∫ ω, centeredProcess P X t ω ^ 3 ∂P) / 3| := abs_sub _ _
      _ ≤ (6 + C_r / 3) * α ^ (1 / 2 - k) := by linarith
  have h1 : |meanRemainder P X Y t 1| ≤ (6 + C_r / 3) * α ^ (1 / 2 - k) := by
    simp only [meanRemainder_apply_one]
    have h1a : |-meanProcess P Y t * (∫ ω, centeredProcess P Y t ω ^ 2 ∂P)| ≤
        6 * α ^ (1 / 2 - k) := by
      rw [abs_mul, abs_neg, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      calc |meanProcess P Y t| * (∫ ω, centeredProcess P Y t ω ^ 2 ∂P)
        _ ≤ 3 * (2 * α ^ (-k)) := mul_le_mul hm_bd.2.2 hy2 (integral_nonneg fun _ ↦ sq_nonneg _)
            (by norm_num)
        _ = 6 * α ^ (-k) := by ring
        _ ≤ 6 * α ^ (1 / 2 - k) := by gcongr
    have h2a : |(∫ ω, centeredProcess P Y t ω ^ 3 ∂P) / 3| ≤ (C_r / 3) * α ^ (1 / 2 - k) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have ha : |∫ ω, centeredProcess P Y t ω ^ 3 ∂P| ≤ C_r * α ^ (1 / 2 - k) := by
        refine (abs_integral_le_integral_abs).trans ?_
        have heq : ∫ ω, |centeredProcess P Y t ω ^ 3| ∂P =
            ∫ ω, |centeredProcess P Y t ω| ^ 3 ∂P :=
          integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [abs_pow])
        exact heq ▸ hy3
      linarith
    calc |-meanProcess P Y t * (∫ ω, centeredProcess P Y t ω ^ 2 ∂P) -
          (∫ ω, centeredProcess P Y t ω ^ 3 ∂P) / 3|
      _ ≤ |-meanProcess P Y t * (∫ ω, centeredProcess P Y t ω ^ 2 ∂P)| +
          |(∫ ω, centeredProcess P Y t ω ^ 3 ∂P) / 3| := abs_sub _ _
      _ ≤ (6 + C_r / 3) * α ^ (1 / 2 - k) := by linarith
  have hsq : ‖meanRemainder P X Y t‖ ^ 2 ≤
      (Real.sqrt 2 * (6 + C_r / 3) * α ^ (1 / 2 - k)) ^ 2 := by
    rw [norm_sq_eq_sum_sq]
    have h0sq : meanRemainder P X Y t 0 ^ 2 ≤ ((6 + C_r / 3) * α ^ (1 / 2 - k)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
    have h1sq : meanRemainder P X Y t 1 ^ 2 ≤ ((6 + C_r / 3) * α ^ (1 / 2 - k)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc meanRemainder P X Y t 0 ^ 2 + meanRemainder P X Y t 1 ^ 2
      _ ≤ ((6 + C_r / 3) * α ^ (1 / 2 - k)) ^ 2 + ((6 + C_r / 3) * α ^ (1 / 2 - k)) ^ 2 :=
          add_le_add h0sq h1sq
      _ = (Real.sqrt 2) ^ 2 * ((6 + C_r / 3) * α ^ (1 / 2 - k)) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]; ring
      _ = (Real.sqrt 2 * (6 + C_r / 3) * α ^ (1 / 2 - k)) ^ 2 := by ring
  have hcr_nn : 0 ≤ C_r := by
    have h0_nn : 0 ≤ ∫ ω, |centeredProcess P X t ω| ^ 3 ∂P :=
      integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
    have hrpow_pos : 0 < α ^ (1 / 2 - k) := Real.rpow_pos_of_pos (by linarith) _
    by_contra! hneg
    have : C_r * α ^ (1 / 2 - k) < 0 := mul_neg_of_neg_of_pos hneg hrpow_pos
    linarith
  nlinarith [norm_nonneg (meanRemainder P X Y t),
    show 0 ≤ Real.sqrt 2 * (6 + C_r / 3) * α ^ (1 / 2 - k) by positivity]

/-- Lyapunov distance barrier over $[t_0, t_0 + T]$: if the fluctuation remainder is bounded
by $C_R \alpha^{1/2 - k}$ on $[t_0, t_0 + T]$, $\mathrm{dist}(p_{t_0}, \mathscr{C}_\alpha) \le
\alpha^{1-k}$, and $\alpha$ is sufficiently large, then $\mathrm{dist}(p_t, \mathscr{C}_\alpha)
\le \alpha^{1-k}$ holds throughout $[t_0, t_0 + T]$. -/
theorem bootstrap_step2_dist {δ_lyap c_lyap α_lyap C_R α ε k : ℝ}
    (hc : 0 < c_lyap) (hα_lyap : 1 ≤ α_lyap)
    (hlyap : ∀ C : Set (EuclideanSpace ℝ (Fin 2)), IsPeriodicOrbit α C → C ⊆ annulus →
      ∀ z : EuclideanSpace ℝ (Fin 2), Metric.infDist z C ^ 2 ≤ δ_lyap →
        z ∈ Metric.unpSet C ∧
        HasFDerivAt (fun y ↦ Metric.infDist y C ^ 2)
          ((2 : ℝ) • innerSL ℝ (z - Metric.nearestPointProj C z)) z ∧
        inner ℝ (z - Metric.nearestPointProj C z)
          (driftVec α (Metric.nearestPointProj C z)) = 0 ∧
        inner ℝ (driftVec α z) ((2 : ℝ) • (z - Metric.nearestPointProj C z)) ≤
          -c_lyap * Metric.infDist z C ^ 2)
    (hα : α_lyap ≤ α) (hα_pos_dist : α ^ (2 - 2 * k) ≤ δ_lyap / 2)
    (hα_aff : 4 * C_R ^ 2 / c_lyap ^ 2 ≤ α)
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ≥0 → Ω → ℝ} (hsol : IsMFLDASolution ℱ B B' P α ε X Y)
    (hinit : ∀ᵐ ω ∂P, X 0 ω ^ 2 + Y 0 ω ^ 2 ≤ 8)
    {t₀ : ℝ≥0} {T : ℝ}
    (hR_bd : ∀ s : ℝ≥0, (s : ℝ) ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + T) →
      ‖meanRemainder P X Y s‖ ≤ C_R * α ^ (1 / 2 - k))
    (hp₀ : Metric.infDist (planarPt (meanProcess P X t₀) (meanProcess P Y t₀))
      (limitCycle α) ≤ α ^ (1 - k)) :
    ∀ t ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + T),
      Metric.infDist (planarPt (meanProcess P X t.toNNReal) (meanProcess P Y t.toNNReal))
        (limitCycle α) ≤ α ^ (1 - k) := by
  classical
  have hα1 : 1 ≤ α := hα_lyap.trans hα
  have hα_pos : 0 < α := by linarith
  let p : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦
    planarPt (meanProcess P X u.toNNReal) (meanProcess P Y u.toNNReal)
  let V : ℝ → ℝ := fun u ↦ Metric.infDist (p u) (limitCycle α) ^ 2
  have hp_cont : Continuous p := by
    have hX := hsol.continuous_mean_X.comp continuous_real_toNNReal
    have hY := hsol.continuous_mean_Y.comp continuous_real_toNNReal
    have hp_eq : p = fun u ↦ meanProcess P X u.toNNReal • planarPt 1 0 +
        meanProcess P Y u.toNNReal • planarPt 0 1 :=
      funext fun u ↦ planarPt_smul_add _ _
    rw [hp_eq]
    exact (hX.smul continuous_const).add (hY.smul continuous_const)
  have hV_cont : Continuous V := (Metric.continuous_infDist_pt (limitCycle α)).comp hp_cont |>.pow 2
  have hV_init : V (t₀ : ℝ) ≤ α ^ (2 - 2 * k) := by
    dsimp [V, p]
    rw [Real.toNNReal_coe]
    have hpow : (α ^ (1 - k)) ^ 2 = α ^ (2 - 2 * k) := by
      rw [← Real.rpow_natCast (α ^ (1 - k)) 2, ← Real.rpow_mul hα_pos.le]
      congr 1; push_cast; ring
    rw [← hpow]
    exact pow_le_pow_left₀ Metric.infDist_nonneg hp₀ 2
  intro t ht
  have hVt_le : V t ≤ α ^ (2 - 2 * k) := by
    by_contra! hgt
    let S : Set ℝ := Set.Icc (t₀ : ℝ) t ∩ {s : ℝ | δ_lyap ≤ V s}
    let tstar : ℝ := if S.Nonempty then sInf S else t
    have htstar_Icc : tstar ∈ Set.Icc (t₀ : ℝ) t := by
      dsimp [tstar]
      split_ifs with hne
      · have hcl : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hV_cont)
        exact (hcl.csInf_mem hne ⟨t₀, fun _ hs ↦ hs.1.1⟩).1
      · exact ⟨ht.1, le_rfl⟩
    have htstar_gt : α ^ (2 - 2 * k) < V tstar := by
      dsimp [tstar]
      split_ifs with hne
      · have hcl : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hV_cont)
        have hm : δ_lyap ≤ V (sInf S) := (hcl.csInf_mem hne ⟨t₀, fun _ hs ↦ hs.1.1⟩).2
        linarith [Real.rpow_pos_of_pos hα_pos (2 - 2 * k)]
      · exact hgt
    have htstar_δ : ∀ s ∈ Set.Ico (t₀ : ℝ) tstar, V s ≤ δ_lyap := by
      intro s hs
      dsimp [tstar] at hs
      split_ifs at hs with hne
      · have hnot : s ∉ S := notMem_of_lt_csInf hs.2 ⟨t₀, fun _ hr ↦ hr.1.1⟩
        have hsInf : sInf S ≤ t := by simpa [tstar, hne] using htstar_Icc.2
        by_contra! hlt
        exact hnot ⟨⟨hs.1, hs.2.le.trans hsInf⟩, hlt.le⟩
      · have hnot : s ∉ S := fun hmem ↦ hne ⟨s, hmem⟩
        by_contra! hlt
        exact hnot ⟨⟨hs.1, hs.2.le⟩, hlt.le⟩
    let B_aff : ℝ := (4 * C_R ^ 2 / c_lyap ^ 2) * α ^ (1 - 2 * k)
    have hB_aff_le : B_aff ≤ α ^ (2 - 2 * k) := by
      have hexp : α ^ (2 - 2 * k) = α * α ^ (1 - 2 * k) := by
        rw [show (2 - 2 * k : ℝ) = 1 + (1 - 2 * k) by ring, Real.rpow_add hα_pos, Real.rpow_one]
      rw [hexp]
      dsimp [B_aff]
      exact mul_le_mul_of_nonneg_right hα_aff (Real.rpow_nonneg hα_pos.le _)
    let W : ℝ → ℝ := fun s ↦ V s - B_aff
    have hW_cont : ContinuousOn W (Set.Icc (t₀ : ℝ) tstar) :=
      (hV_cont.sub continuous_const).continuousOn
    let W' : ℝ → ℝ := fun s ↦
      inner ℝ (driftVec α (p s) + meanRemainder P X Y s.toNNReal)
        ((2 : ℝ) • (p s - Metric.nearestPointProj (limitCycle α) (p s)))
    have hWd : ∀ s ∈ Set.Ico (t₀ : ℝ) tstar, HasDerivWithinAt W (W' s) (Set.Ici s) s := by
      intro s hs
      have hs_nn : 0 ≤ s := t₀.coe_nonneg.trans hs.1
      obtain ⟨hz_unp, hfderiv, -, -⟩ := hlyap (limitCycle α) (isPeriodicOrbit_limitCycle hα1)
        (limitCycle_subset_annulus hα1) (p s) (htstar_δ s hs)
      have hp_d := hasDerivWithinAt_meanPt hε.1.le hsol hinit s.toNNReal
      rw [Real.coe_toNNReal s hs_nn] at hp_d
      have hp_eq_s : planarPt (meanProcess P X s.toNNReal) (meanProcess P Y s.toNNReal) = p s := rfl
      have hV_d := hfderiv.comp_hasDerivWithinAt s (hp_d.mono (Set.Ici_subset_Ici.mpr hs_nn))
      refine (hV_d.sub_const B_aff).congr_deriv ?_
      dsimp [W', p]
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_right]
      rw [real_inner_comm]
    have hWle : ∀ s ∈ Set.Ico (t₀ : ℝ) tstar, W' s ≤ -(c_lyap / 2) * W s := by
      intro s hs
      have hs_nn : 0 ≤ s := t₀.coe_nonneg.trans hs.1
      obtain ⟨hz_unp, -, -, hdrift_lyap⟩ := hlyap (limitCycle α) (isPeriodicOrbit_limitCycle hα1)
        (limitCycle_subset_annulus hα1) (p s) (htstar_δ s hs)
      have hdist_eq : ‖p s - Metric.nearestPointProj (limitCycle α) (p s)‖ =
          Metric.infDist (p s) (limitCycle α) := by
        rw [← dist_eq_norm]
        exact Metric.dist_nearestPointProj_of_mem_unpSet hz_unp
      have hrem_cs :
          inner ℝ (meanRemainder P X Y s.toNNReal)
            ((2 : ℝ) • (p s - Metric.nearestPointProj (limitCycle α) (p s))) ≤
          2 * ‖meanRemainder P X Y s.toNNReal‖ * Metric.infDist (p s) (limitCycle α) := by
        rw [real_inner_smul_right]
        have hcs := real_inner_le_norm (meanRemainder P X Y s.toNNReal)
          (p s - Metric.nearestPointProj (limitCycle α) (p s))
        rw [hdist_eq] at hcs
        linarith
      have hs_coe : (s.toNNReal : ℝ) ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + T) := by
        rw [Real.coe_toNNReal s hs_nn]
        exact ⟨hs.1, hs.2.le.trans (htstar_Icc.2.trans ht.2)⟩
      have hR_s : ‖meanRemainder P X Y s.toNNReal‖ ≤ C_R * α ^ (1 / 2 - k) := hR_bd _ hs_coe
      have hR_sq : ‖meanRemainder P X Y s.toNNReal‖ ^ 2 ≤ C_R ^ 2 * α ^ (1 - 2 * k) := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hR_s 2
        have heq : (C_R * α ^ (1 / 2 - k)) ^ 2 = C_R ^ 2 * α ^ (1 - 2 * k) := by
          rw [mul_pow, ← Real.rpow_natCast (α ^ (1 / 2 - k)) 2, ← Real.rpow_mul hα_pos.le]
          congr 1; congr 1; push_cast; ring
        exact h1.trans_eq heq
      have hyoung : 2 * ‖meanRemainder P X Y s.toNNReal‖ * Metric.infDist (p s) (limitCycle α) ≤
          (c_lyap / 2) * V s + (2 / c_lyap) * ‖meanRemainder P X Y s.toNNReal‖ ^ 2 := by
        have hsq := sq_nonneg (Real.sqrt (c_lyap / 2) * Metric.infDist (p s) (limitCycle α) -
          Real.sqrt (2 / c_lyap) * ‖meanRemainder P X Y s.toNNReal‖)
        have h1 : Real.sqrt (c_lyap / 2) * Real.sqrt (2 / c_lyap) = 1 := by
          rw [← Real.sqrt_mul (by positivity), show (c_lyap / 2) * (2 / c_lyap) = 1 by
            field_simp [hc.ne'], Real.sqrt_one]
        have h2 : (Real.sqrt (c_lyap / 2) * Metric.infDist (p s) (limitCycle α) -
            Real.sqrt (2 / c_lyap) * ‖meanRemainder P X Y s.toNNReal‖) ^ 2 =
            (c_lyap / 2) * V s + (2 / c_lyap) * ‖meanRemainder P X Y s.toNNReal‖ ^ 2 -
            2 * ‖meanRemainder P X Y s.toNNReal‖ * Metric.infDist (p s) (limitCycle α) := by
          dsimp [V]
          calc _ = Real.sqrt (c_lyap / 2) ^ 2 * Metric.infDist (p s) (limitCycle α) ^ 2 +
                Real.sqrt (2 / c_lyap) ^ 2 * ‖meanRemainder P X Y s.toNNReal‖ ^ 2 -
                2 * (Real.sqrt (c_lyap / 2) * Real.sqrt (2 / c_lyap)) *
                  ‖meanRemainder P X Y s.toNNReal‖ * Metric.infDist (p s) (limitCycle α) := by ring
            _ = _ := by
                rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), h1]; ring
        linarith
      have haff_eq : (2 / c_lyap) * (C_R ^ 2 * α ^ (1 - 2 * k)) = (c_lyap / 2) * B_aff := by
        dsimp [B_aff]; field_simp [hc.ne']; ring
      have hrem_bound :
          (2 / c_lyap) * ‖meanRemainder P X Y s.toNNReal‖ ^ 2 ≤ (c_lyap / 2) * B_aff :=
        (mul_le_mul_of_nonneg_left hR_sq (by positivity)).trans_eq haff_eq
      have hsplit : W' s = inner ℝ (driftVec α (p s))
            ((2 : ℝ) • (p s - Metric.nearestPointProj (limitCycle α) (p s))) +
          inner ℝ (meanRemainder P X Y s.toNNReal)
            ((2 : ℝ) • (p s - Metric.nearestPointProj (limitCycle α) (p s))) := by
        dsimp [W']; exact inner_add_left _ _ _
      dsimp [W]
      linarith [hsplit, hdrift_lyap, hrem_cs, hyoung, hrem_bound]
    have hcomp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hW_cont hWd hWle
      ⟨htstar_Icc.1, le_rfl⟩
    have hexp_le1 : Real.exp (-((c_lyap / 2) * (tstar - t₀))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity)
        (sub_nonneg.mpr htstar_Icc.1)))
    have hexp_nn : 0 ≤ Real.exp (-((c_lyap / 2) * (tstar - t₀))) := (Real.exp_pos _).le
    have hW0_le : W (t₀ : ℝ) ≤ α ^ (2 - 2 * k) - B_aff := by dsimp [W]; linarith
    have hmax : (W (t₀ : ℝ)) * Real.exp (-((c_lyap / 2) * (tstar - t₀))) ≤
        max (α ^ (2 - 2 * k) - B_aff) 0 := by
      by_cases hneg : W (t₀ : ℝ) ≤ 0
      · exact (mul_nonpos_of_nonpos_of_nonneg hneg hexp_nn).trans (le_max_right _ _)
      · push Not at hneg
        calc W (t₀ : ℝ) * Real.exp (-((c_lyap / 2) * (tstar - t₀)))
          _ ≤ W (t₀ : ℝ) * 1 := mul_le_mul_of_nonneg_left hexp_le1 hneg.le
          _ = W (t₀ : ℝ) := mul_one _
          _ ≤ max (α ^ (2 - 2 * k) - B_aff) 0 := hW0_le.trans (le_max_left _ _)
    have hVtstar : V tstar ≤ max (α ^ (2 - 2 * k)) B_aff := by
      dsimp [W] at hcomp hmax
      rcases le_max_iff.mp (hcomp.trans hmax) with h1 | h2
      · exact (by linarith : V tstar ≤ α ^ (2 - 2 * k)).trans (le_max_left _ _)
      · exact (by linarith : V tstar ≤ B_aff).trans (le_max_right _ _)
    have hmax_le : max (α ^ (2 - 2 * k)) B_aff ≤ α ^ (2 - 2 * k) := max_le le_rfl hB_aff_le
    linarith
  have hp_nn : 0 ≤ Metric.infDist (p t) (limitCycle α) := Metric.infDist_nonneg
  have hα_1k_nn : 0 ≤ α ^ (1 - k) := Real.rpow_nonneg hα_pos.le _
  have hsq_eq : (α ^ (1 - k)) ^ 2 = α ^ (2 - 2 * k) := by
    rw [← Real.rpow_natCast (α ^ (1 - k)) 2, ← Real.rpow_mul hα_pos.le]
    congr 1; push_cast; ring
  dsimp [V, p] at hVt_le
  rw [← sq_le_sq₀ hp_nn hα_1k_nn, hsq_eq]
  exact hVt_le

/-! ### Gronwall deterministic-cycle tracking and period averages -/

/-- Universal cycle-tracking constant $C = 2 e^{40\sqrt{2}\pi}$. -/
@[expose] noncomputable def bootstrapCycleConst : ℝ :=
  2 * Real.exp (40 * Real.sqrt 2 * Real.pi)

lemma bootstrapCycleConst_def :
    bootstrapCycleConst = 2 * Real.exp (40 * Real.sqrt 2 * Real.pi) := rfl

/-- Positivity of the universal cycle-tracking constant `bootstrapCycleConst`. -/
lemma bootstrapCycleConst_pos : 0 < bootstrapCycleConst := by
  dsimp [bootstrapCycleConst]; positivity

/-- Deterministic limit-cycle tracking over $[t_0, t_0 + T]$: if the nearest-point projection
$\bar p_{t_0} = \pi_{\mathscr{C}_\alpha}(p_{t_0})$ is unique, $\mathrm{dist}(p_{t_0},
\mathscr{C}_\alpha) \le \alpha^{1-k}$, and the fluctuation remainder $R_s$ satisfies $\|R_s\| \le
C_R \alpha^{1/2 - k} \le \alpha^{1-k}$ on $[t_0, t_0 + T]$, then $p_t$ stays within
$\mathrm{bootstrapCycleConst} \cdot \alpha^{1-k}$ of $\bar p_t = \mathrm{detTrajectory}_\alpha(\bar
p_{t_0}, t - t_0)$. -/
theorem bootstrap_step3_cycle_tracking {C_R α ε k : ℝ} (hα : 1 ≤ α)
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (hC_R_le : C_R * α ^ (1 / 2 - k) ≤ α ^ (1 - k))
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ≥0 → Ω → ℝ} (hsol : IsMFLDASolution ℱ B B' P α ε X Y)
    (hinit : ∀ᵐ ω ∂P, X 0 ω ^ 2 + Y 0 ω ^ 2 ≤ 8)
    {t₀ : ℝ≥0} {T : ℝ} (hT_hi : T ≤ 4 * Real.pi / (2 * α - 1))
    (hp₀_dist : Metric.infDist (planarPt (meanProcess P X t₀) (meanProcess P Y t₀))
      (limitCycle α) ≤ α ^ (1 - k))
    (hp₀_unp : planarPt (meanProcess P X t₀) (meanProcess P Y t₀) ∈
      Metric.unpSet (limitCycle α))
    (hR_bd : ∀ s : ℝ≥0, (s : ℝ) ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + T) →
      ‖meanRemainder P X Y s‖ ≤ C_R * α ^ (1 / 2 - k)) :
    let p₀ := planarPt (meanProcess P X t₀) (meanProcess P Y t₀)
    let barP₀ := Metric.nearestPointProj (limitCycle α) p₀
    let barP : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ detTrajectory α barP₀ (t - t₀)
    ∀ t ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + T),
      ‖planarPt (meanProcess P X t.toNNReal) (meanProcess P Y t.toNNReal) - barP t‖ ≤
        bootstrapCycleConst * α ^ (1 - k) := by
  intro p₀ barP₀ barP t ht
  have hα_pos : 0 < α := by linarith
  let p : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦
    planarPt (meanProcess P X u.toNNReal) (meanProcess P Y u.toNNReal)
  let d : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ p u - barP u
  let B_R : ℝ := C_R * α ^ (1 / 2 - k)
  let L_α : ℝ := Real.sqrt 2 * (α + 1 + 8)
  have hL_ge1 : 1 ≤ L_α := by
    have hsqrt2 : 1 ≤ Real.sqrt 2 := (Real.sqrt_one) ▸ Real.sqrt_le_sqrt (by norm_num)
    dsimp [L_α]; nlinarith
  have hbarP₀_mem : barP₀ ∈ limitCycle α := Metric.nearestPointProj_mem_of_mem_unpSet hp₀_unp
  have hbarP₀_ann : barP₀ ∈ annulus := limitCycle_subset_annulus hα hbarP₀_mem
  have hd_init : ‖d (t₀ : ℝ)‖ ≤ α ^ (1 - k) := by
    have hbar : barP₀ = Metric.nearestPointProj (limitCycle α) p₀ := rfl
    dsimp [d, p, barP]
    rw [Real.toNNReal_coe, sub_self, detTrajectory_zero, ← dist_eq_norm, hbar]
    exact (Metric.dist_nearestPointProj_of_mem_unpSet hp₀_unp).le.trans hp₀_dist
  have hbarP_deriv : ∀ s ∈ Set.Ici (t₀ : ℝ),
      HasDerivWithinAt barP (driftVec α (barP s)) (Set.Ici s) s := by
    intro s hs
    have h1 := (isForwardDetTrajectory_iff α (detTrajectory α barP₀)).mp
      (isForwardDetTrajectory_detTrajectory α barP₀) (s - t₀) (sub_nonneg.mpr hs)
    have hsub : HasDerivWithinAt (fun u : ℝ ↦ u - t₀) 1 (Set.Ici s) s :=
      ((hasDerivAt_id s).sub_const (t₀ : ℝ)).hasDerivWithinAt
    have hcomp := HasDerivWithinAt.scomp s h1 hsub
      (fun u (hu : s ≤ u) ↦ sub_nonneg.mpr (hs.trans hu))
    rwa [one_smul] at hcomp
  have hp_cont : Continuous p := by
    have hX := hsol.continuous_mean_X.comp continuous_real_toNNReal
    have hY := hsol.continuous_mean_Y.comp continuous_real_toNNReal
    have hp_eq : p = fun u ↦ meanProcess P X u.toNNReal • planarPt 1 0 +
        meanProcess P Y u.toNNReal • planarPt 0 1 :=
      funext fun u ↦ planarPt_smul_add _ _
    rw [hp_eq]
    exact (hX.smul continuous_const).add (hY.smul continuous_const)
  have hbarP_cont : ContinuousOn barP (Set.Ici (t₀ : ℝ)) := by
    intro s hs
    have h1 := (isForwardDetTrajectory_detTrajectory α barP₀).continuousOn.comp
      (continuous_id.sub continuous_const).continuousOn
      (fun u (hu : u ∈ Set.Ici (t₀ : ℝ)) ↦ show 0 ≤ u - (t₀ : ℝ) from sub_nonneg.mpr hu)
    exact h1 s hs
  let V : ℝ → ℝ := fun u ↦ ‖d u‖ + B_R
  have hV_cont : ContinuousOn V (Set.Icc (t₀ : ℝ) t) :=
    ((hp_cont.continuousOn.sub (hbarP_cont.mono Set.Icc_subset_Ici_self)).norm).add
      continuousOn_const
  let V' : ℝ → ℝ := fun s ↦
    NormedSpace.normTangentPos (d s)
      (driftVec α (p s) - driftVec α (barP s) + meanRemainder P X Y s.toNNReal)
  have hVd : ∀ s ∈ Set.Ico (t₀ : ℝ) t, HasDerivWithinAt V (V' s) (Set.Ici s) s := by
    intro s hs
    have hs_nn : 0 ≤ s := t₀.coe_nonneg.trans hs.1
    have hp_d := (hasDerivWithinAt_meanPt hε.1.le hsol hinit s.toNNReal).mono
      (Set.Ici_subset_Ici.mpr hs_nn)
    rw [Real.coe_toNNReal s hs_nn] at hp_d
    have hp_eq_s : planarPt (meanProcess P X s.toNNReal) (meanProcess P Y s.toNNReal) = p s := rfl
    have hd_d : HasDerivWithinAt d
        (driftVec α (p s) - driftVec α (barP s) + meanRemainder P X Y s.toNNReal)
        (Set.Ici s) s := by
      refine (hp_d.sub (hbarP_deriv s hs.1)).congr_deriv ?_
      change driftVec α (p s) + meanRemainder P X Y s.toNNReal - driftVec α (barP s) =
        driftVec α (p s) - driftVec α (barP s) + meanRemainder P X Y s.toNNReal
      abel
    exact (ODE.hasDerivWithinAt_norm hd_d).add_const B_R
  have hVle : ∀ s ∈ Set.Ico (t₀ : ℝ) t, V' s ≤ -(-L_α) * V s := by
    intro s hs
    have hs_nn : 0 ≤ s := t₀.coe_nonneg.trans hs.1
    have hs_Icc : (s.toNNReal : ℝ) ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + T) := by
      rw [Real.coe_toNNReal s hs_nn]
      exact ⟨hs.1, hs.2.le.trans ht.2⟩
    have hnt := NormedSpace.normTangentPos_le_norm (d s)
      (driftVec α (p s) - driftVec α (barP s) + meanRemainder P X Y s.toNNReal)
    have hp_s_norm : ‖p s‖ ≤ Real.sqrt 8 := by
      have hm := (mean_abs_le_three_of_init hα_pos.le hε hsol hinit s.toNNReal).1
      dsimp [p]
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_planarPt]
      exact Real.sqrt_le_sqrt hm
    have hbarP_s_norm : ‖barP s‖ ≤ Real.sqrt 8 := by
      have hmem := detTrajectory_mem_annulus_of_mem α hbarP₀_ann (sub_nonneg.mpr hs.1)
      rw [mem_annulus_iff] at hmem
      dsimp [barP]
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (by linarith [hmem.2])
    have hlip : ‖driftVec α (p s) - driftVec α (barP s)‖ ≤ L_α * ‖d s‖ := by
      have h := norm_driftVec_sub_le_of_ball (α := α) (R := Real.sqrt 8) hbarP_s_norm hp_s_norm
      have hL_eq : Real.sqrt 2 * (|α| + 1 + (Real.sqrt 8) ^ 2) = L_α := by
        rw [abs_of_pos hα_pos, Real.sq_sqrt (by norm_num)]
      simpa [d, ← hL_eq] using h
    have hR_s : ‖meanRemainder P X Y s.toNNReal‖ ≤ B_R := hR_bd _ hs_Icc
    have hB_nn : 0 ≤ B_R := (norm_nonneg _).trans hR_s
    calc V' s
      _ ≤ ‖driftVec α (p s) - driftVec α (barP s) + meanRemainder P X Y s.toNNReal‖ := hnt
      _ ≤ ‖driftVec α (p s) - driftVec α (barP s)‖ + ‖meanRemainder P X Y s.toNNReal‖ :=
          norm_add_le _ _
      _ ≤ L_α * ‖d s‖ + B_R := add_le_add hlip hR_s
      _ ≤ L_α * ‖d s‖ + L_α * B_R := by nlinarith
      _ = -(-L_α) * V s := by dsimp [V]; ring
  have hcomp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hVd hVle
    ⟨ht.1, le_rfl⟩
  have hB_nn : 0 ≤ B_R :=
    (norm_nonneg _).trans (hR_bd t₀ ⟨le_rfl, by linarith [ht.1, ht.2]⟩)
  have hLT : L_α * (t - t₀) ≤ 40 * Real.sqrt 2 * Real.pi := by
    have h2a : α ≤ 2 * α - 1 := by linarith
    have hT_le : T ≤ 4 * Real.pi / α :=
      hT_hi.trans (div_le_div_of_nonneg_left (by positivity) hα_pos h2a)
    have ht_le : t - t₀ ≤ 4 * Real.pi / α := by linarith [ht.2]
    have hL_le : L_α ≤ 10 * Real.sqrt 2 * α := by
      dsimp [L_α]; nlinarith [Real.sqrt_nonneg 2]
    calc L_α * (t - t₀)
      _ ≤ (10 * Real.sqrt 2 * α) * (4 * Real.pi / α) :=
          mul_le_mul hL_le ht_le (sub_nonneg.mpr ht.1) (by positivity)
      _ = 40 * Real.sqrt 2 * Real.pi := by field_simp [hα_pos.ne']; ring
  have hexp_le : Real.exp (-(-L_α * (t - t₀))) ≤ Real.exp (40 * Real.sqrt 2 * Real.pi) := by
    rw [neg_mul, neg_neg]; exact Real.exp_le_exp.mpr hLT
  have hV0_le : V (t₀ : ℝ) ≤ 2 * α ^ (1 - k) := by
    dsimp [V]
    linarith [hd_init, hC_R_le]
  calc ‖p t - barP t‖
    _ ≤ V t := by dsimp [V, d]; linarith
    _ ≤ V (t₀ : ℝ) * Real.exp (-(-L_α * (t - t₀))) := hcomp
    _ ≤ (2 * α ^ (1 - k)) * Real.exp (40 * Real.sqrt 2 * Real.pi) :=
        mul_le_mul hV0_le hexp_le (Real.exp_pos _).le (by positivity)
    _ = bootstrapCycleConst * α ^ (1 - k) := by dsimp [bootstrapCycleConst]; ring

/-- Period-shifted coordinate average and second-moment bounds derived from limit-cycle tracking
over $[t_0, t_0 + T_\alpha]$. -/
lemma period_shifted_mean_and_sq_bounds {α k : ℝ} (hα : 1 ≤ α)
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} (hp_cont : Continuous p)
    {t₀ : ℝ} {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀_mem : p₀ ∈ limitCycle α)
    (htrack : ∀ t ∈ Set.Icc t₀ (t₀ + limitCyclePeriod α),
      ‖p t - detTrajectory α p₀ (t - t₀)‖ ≤ bootstrapCycleConst * α ^ (1 - k))
    (hsmall : 6 * bootstrapCycleConst * α ^ (1 - k) ≤ 1 / 4)
    (hp_norm : ∀ t ∈ Set.Icc t₀ (t₀ + limitCyclePeriod α), ‖p t‖ ≤ Real.sqrt 8)
    (i : Fin 2) :
    |∫ t in t₀..(t₀ + limitCyclePeriod α), p t i| ≤
        bootstrapCycleConst * limitCyclePeriod α * α ^ (1 - k) ∧
      5 / 4 ≤ (1 / limitCyclePeriod α) *
        ∫ t in t₀..(t₀ + limitCyclePeriod α), p t i ^ 2 := by
  set T := limitCyclePeriod α
  have hT_pos : 0 < T := limitCyclePeriod_pos hα
  rw [limitCycle_eq_image_Icc hα] at hp₀_mem
  obtain ⟨τ₀, -, hτ₀⟩ := hp₀_mem
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ limitCycleTrajectory α (s + τ₀)
  have hγ_traj : IsDetTrajectory α γ := (isDetTrajectory_limitCycleTrajectory hα).shift τ₀
  have hγ_per : Function.Periodic γ T := fun s ↦ by
    dsimp [γ]
    rw [show s + T + τ₀ = (s + τ₀) + T by ring]
    exact periodic_limitCycleTrajectory hα (s + τ₀)
  have hγ_range : Set.range γ = limitCycle α := by
    apply limitCycle_unique hα
    refine ⟨γ, T, hT_pos, hγ_traj, hγ_per, fun t ↦ ?_, rfl⟩
    have hmem := limitCycleTrajectory_mem_annulus hα (t + τ₀)
    intro h0
    change γ t ∈ annulus at hmem
    rw [mem_annulus_iff, h0, norm_zero] at hmem
    norm_num at hmem
  obtain ⟨⟨hm0, hm1⟩, hsq_eq, hsq_bounds⟩ :=
    square_average_limitCycle hα hγ_traj hγ_range hγ_per
  have hγ_eq_det : ∀ s ≥ 0, detTrajectory α p₀ s = γ s := fun s hs ↦ by
    have hfwd : IsForwardDetTrajectory α γ :=
      (isForwardDetTrajectory_iff α γ).mpr fun u _ ↦ (hγ_traj u).hasDerivWithinAt
    have hγ0 : γ 0 = p₀ := by dsimp [γ]; rw [zero_add]; exact hτ₀
    exact (eqOn_detTrajectory_of_isForwardDetTrajectory hγ0 hfwd hs).symm
  have hγ_mean_0 : ∫ s in (0 : ℝ)..T, γ s i = 0 := by
    fin_cases i
    · change ∫ s in (0 : ℝ)..T, γ s 0 = 0
      exact (mul_eq_zero.mp hm0).resolve_left (one_div_ne_zero hT_pos.ne')
    · change ∫ s in (0 : ℝ)..T, γ s 1 = 0
      exact (mul_eq_zero.mp hm1).resolve_left (one_div_ne_zero hT_pos.ne')
  have hγ_sq_ge : (3 / 2 : ℝ) * T ≤ ∫ s in (0 : ℝ)..T, γ s i ^ 2 := by
    have hi : 3 / 2 ≤ (1 / T) * ∫ s in (0 : ℝ)..T, γ s i ^ 2 := by
      fin_cases i
      · change 3 / 2 ≤ (1 / T) * ∫ s in (0 : ℝ)..T, γ s 0 ^ 2
        exact hsq_bounds.1
      · change 3 / 2 ≤ (1 / T) * ∫ s in (0 : ℝ)..T, γ s 1 ^ 2
        rw [← hsq_eq]; exact hsq_bounds.1
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hT_pos] at hi
    exact hi
  have hpi_cont : Continuous (fun t ↦ p t i) :=
    ((continuous_apply i).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).comp hp_cont
  have hγi_cont : Continuous (fun s ↦ γ s i) :=
    ((continuous_apply i).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous).comp hγ_traj.continuous
  have hshift1 : ∫ t in t₀..(t₀ + T), γ (t - t₀) i = 0 := by
    rw [intervalIntegral.integral_comp_sub_right (fun s ↦ γ s i) t₀, sub_self,
      add_sub_cancel_left, hγ_mean_0]
  have hshift2 : (3 / 2 : ℝ) * T ≤ ∫ t in t₀..(t₀ + T), γ (t - t₀) i ^ 2 := by
    rw [intervalIntegral.integral_comp_sub_right (fun s ↦ γ s i ^ 2) t₀, sub_self,
      add_sub_cancel_left]
    exact hγ_sq_ge
  have hint_p : IntervalIntegrable (fun t ↦ p t i) volume t₀ (t₀ + T) :=
    hpi_cont.intervalIntegrable _ _
  have hint_γ : IntervalIntegrable (fun t ↦ γ (t - t₀) i) volume t₀ (t₀ + T) :=
    (hγi_cont.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have hdiff_le : ∀ t ∈ Set.Icc t₀ (t₀ + T),
      |p t i - γ (t - t₀) i| ≤ bootstrapCycleConst * α ^ (1 - k) := by
    intro t ht
    have h0 : 0 ≤ t - t₀ := sub_nonneg.mpr ht.1
    have hcomp := (PiLp.norm_apply_le (p t - detTrajectory α p₀ (t - t₀)) i).trans (htrack t ht)
    rw [PiLp.sub_apply, hγ_eq_det (t - t₀) h0] at hcomp
    exact hcomp
  have hmean_abs : |∫ t in t₀..(t₀ + T), p t i| ≤
      bootstrapCycleConst * T * α ^ (1 - k) := by
    have heq : ∫ t in t₀..(t₀ + T), p t i = ∫ t in t₀..(t₀ + T), (p t i - γ (t - t₀) i) := by
      rw [intervalIntegral.integral_sub hint_p hint_γ, hshift1, sub_zero]
    rw [heq]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t₀ + T)
      (C := bootstrapCycleConst * α ^ (1 - k)) fun t ht ↦ by
      rw [Real.norm_eq_abs]
      rw [Set.uIoc_of_le (by linarith)] at ht
      exact hdiff_le t ⟨ht.1.le, ht.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ t₀ + T - t₀)] at h1
    nlinarith
  have hsq_diff_le : ∀ t ∈ Set.Icc t₀ (t₀ + T),
      γ (t - t₀) i ^ 2 - 6 * bootstrapCycleConst * α ^ (1 - k) ≤ p t i ^ 2 := by
    intro t ht
    have hp_abs : |p t i| ≤ Real.sqrt 8 :=
      (PiLp.norm_apply_le (p t) i).trans (hp_norm t ht)
    have hγ_mem : γ (t - t₀) ∈ annulus :=
      limitCycle_subset_annulus hα (hγ_range ▸ ⟨t - t₀, rfl⟩)
    have hγ_abs : |γ (t - t₀) i| ≤ Real.sqrt 6 := by
      rw [mem_annulus_iff] at hγ_mem
      have hn : ‖γ (t - t₀)‖ ≤ Real.sqrt 6 := by
        rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hγ_mem.2
      exact (PiLp.norm_apply_le _ i).trans hn
    have hsqrt_sum : Real.sqrt 8 + Real.sqrt 6 ≤ 6 := by
      have h8 : Real.sqrt 8 < 3 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have h6 : Real.sqrt 6 < 3 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hsum_abs : |p t i + γ (t - t₀) i| ≤ 6 :=
      (abs_add_le _ _).trans (by linarith)
    have hsq_abs : |γ (t - t₀) i ^ 2 - p t i ^ 2| ≤ 6 * bootstrapCycleConst * α ^ (1 - k) := by
      have hfac : γ (t - t₀) i ^ 2 - p t i ^ 2 =
          -(p t i - γ (t - t₀) i) * (p t i + γ (t - t₀) i) := by ring
      rw [hfac, abs_mul, abs_neg]
      exact (mul_le_mul (hdiff_le t ht) hsum_abs (abs_nonneg _)
        (mul_nonneg bootstrapCycleConst_pos.le (Real.rpow_nonneg (by linarith) _))).trans_eq
        (by ring)
    linarith [(abs_le.mp hsq_abs).2]
  have hint_p2 : IntervalIntegrable (fun t ↦ p t i ^ 2) volume t₀ (t₀ + T) :=
    (hpi_cont.pow 2).intervalIntegrable _ _
  have hint_γ2 : IntervalIntegrable (fun t ↦ γ (t - t₀) i ^ 2 -
      6 * bootstrapCycleConst * α ^ (1 - k)) volume t₀ (t₀ + T) :=
    ((hγi_cont.comp (continuous_id.sub continuous_const)).pow 2).sub continuous_const
      |>.intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on (by linarith : t₀ ≤ t₀ + T) hint_γ2 hint_p2
    hsq_diff_le
  rw [intervalIntegral.integral_sub
      (f := fun t ↦ γ (t - t₀) i ^ 2)
      (g := fun _ ↦ 6 * bootstrapCycleConst * α ^ (1 - k))
      (((hγi_cont.comp (continuous_id.sub continuous_const)).pow 2).intervalIntegrable _ _)
      intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hsq_int_ge : (5 / 4 : ℝ) * T ≤ ∫ t in t₀..(t₀ + T), p t i ^ 2 := by
    have hconst : (6 * bootstrapCycleConst * α ^ (1 - k)) * T ≤ (1 / 4 : ℝ) * T :=
      mul_le_mul_of_nonneg_right hsmall hT_pos.le
    nlinarith
  refine ⟨hmean_abs, ?_⟩
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hT_pos]
  exact hsq_int_ge

end

end Papers.arxiv_2604_11134
