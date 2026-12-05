module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balazs Hoffmann, Miklos Rasonyi,
   "Exponential investors with weakly mean-reverting prices", arXiv:2610.08631 (v1),
   https://arxiv.org/abs/2610.08631v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.AdditiveNoise
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import Papers.arxiv_2610_08631.ItoAlgebra
public import Papers.arxiv_2610_08631.SmoothedPower

import PaperLib.Probability.StochasticCalculus.ItoProcess
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic

/-!
# Strong Well-Posedness of the Weak Mean-Reverting SDE (Section 2, Equation (2.2))

This module formalizes pathwise existence, pathwise uniqueness, strong adaptedness, and the
`IsItoProcess` characterization for the weak mean-reverting stochastic differential equation (2.2)
of Balázs Hoffmann and Miklós Rásonyi,
*"Exponential investors with weakly mean-reverting prices"* (`arXiv:2610.08631v1`):
$$dX_t = -\alpha\,\mathrm{sgn}(X_t)|X_t|^\beta\,dt + dB_t, \qquad X_0 = 0,$$
for $0 < \beta < 1$ and $\alpha > 0$. Because the drift $b(x) = -\alpha\,\mathrm{sgn}(x)|x|^\beta$
is not Lipschitz at the origin, we construct the solution as the locally uniform limit of
Picard solutions for the smoothed-power Lipschitz drifts $b_n(x) = -\alpha\,\varphi_{1/(n+1)}(x)$
from Lemma 5.1 and establish uniqueness via the one-sided Lipschitz (dissipativity) inequality
$(b(x) - b(y))(x - y) \le 0$.

## Main Definitions

* `Papers.arxiv_2610_08631.weakMeanRevDrift`: $b(x) = -\alpha\,\mathrm{sgn}(x)|x|^\beta$.
* `Papers.arxiv_2610_08631.weakMeanRevPath`: pathwise solution map $w \mapsto X$ driven by
  continuous trajectories $w : \mathbb{R}_{\ge 0} \to \mathbb{R}$.
* `Papers.arxiv_2610_08631.weakMeanRevFactor`: the unique strong solution
  $X_t(\omega) = \mathrm{weakMeanRevPath}(\alpha, \beta, B(\cdot, \omega))_t$.

## Main Results

* `Papers.arxiv_2610_08631.weakMeanRevDrift_mul_sub_nonpos`: dissipativity
  $(b(x)-b(y))(x-y) \le 0$.
* `Papers.arxiv_2610_08631.solvesPathwiseAdditiveSDE_weakMeanRevPath`,
  `Papers.arxiv_2610_08631.eq_weakMeanRevPath_of_solvesPathwiseAdditiveSDE`,
  `Papers.arxiv_2610_08631.existsUnique_solvesPathwiseAdditiveSDE_weakMeanRev`: global pathwise
  existence and uniqueness for (2.2).
* `Papers.arxiv_2610_08631.isItoProcess_weakMeanRevFactor`: $(X_t)_{t \ge 0}$ is a continuous
  Brownian Itô process with drift $-\alpha\,\mathrm{sgn}(X_t)|X_t|^\beta$ and unit diffusion.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2610_08631

/-- Mean-reverting drift $b(x) = -\alpha\,\mathrm{sgn}(x)|x|^\beta$ from (2.2). -/
noncomputable def weakMeanRevDrift (α β x : ℝ) : ℝ :=
  -α * signedPower β x

/-- Definitional unfolding lemma for `weakMeanRevDrift`. -/
theorem weakMeanRevDrift_def (α β x : ℝ) :
    weakMeanRevDrift α β x = -α * signedPower β x := rfl

theorem continuous_weakMeanRevDrift (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    Continuous (weakMeanRevDrift α β) :=
  continuous_const.mul (continuous_signedPower hβ)

/-- One-sided Lipschitz (dissipativity) inequality for $b(x) = -\alpha\,\mathrm{sgn}(x)|x|^\beta$
when $\alpha \ge 0$ and $\beta > 0$: $(b(x) - b(y))(x - y) \le 0$. -/
theorem weakMeanRevDrift_mul_sub_nonpos {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 < β) (x y : ℝ) :
    (weakMeanRevDrift α β x - weakMeanRevDrift α β y) * (x - y) ≤ 0 := by
  have hmono : Monotone (signedPower β) := monotone_signedPower hβ
  have hle : (signedPower β x - signedPower β y) * (x - y) ≥ 0 := by
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono hxy)) (sub_nonpos.mpr hxy)
    · exact mul_nonneg (sub_nonneg.mpr (hmono hyx)) (sub_nonneg.mpr hyx)
  have heq : (weakMeanRevDrift α β x - weakMeanRevDrift α β y) * (x - y) =
      -α * ((signedPower β x - signedPower β y) * (x - y)) := by
    unfold weakMeanRevDrift; ring
  rw [heq]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) hle

private noncomputable def smoothedDriftApprox (α β : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  -α * smoothedPower β (1 / ((n : ℝ) + 1)) x

private noncomputable def driftApproxErr (α β : ℝ) (n : ℕ) : ℝ :=
  α * (smoothBoundM β (1 / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1)) +
    (1 / ((n : ℝ) + 1)) ^ β)

private lemma lipschitz_smoothedDriftApprox {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (n : ℕ) (x y : ℝ) :
    |smoothedDriftApprox α β n x - smoothedDriftApprox α β n y| ≤
      (α * smoothBoundM β (1 / ((n : ℝ) + 1))) * |x - y| := by
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  unfold smoothedDriftApprox
  have heq : -α * smoothedPower β (1 / ((n : ℝ) + 1)) x -
      -α * smoothedPower β (1 / ((n : ℝ) + 1)) y =
      -α * (smoothedPower β (1 / ((n : ℝ) + 1)) x - smoothedPower β (1 / ((n : ℝ) + 1)) y) := by
    ring
  rw [heq, abs_mul, abs_neg, abs_of_pos hα, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_smoothedPower_sub_le hβ0 hβ1 hε x y) hα.le

private lemma abs_smoothedDriftApprox_sub_le {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (n : ℕ) (x : ℝ) :
    |smoothedDriftApprox α β n x - weakMeanRevDrift α β x| ≤ driftApproxErr α β n := by
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  unfold smoothedDriftApprox weakMeanRevDrift driftApproxErr
  have heq : -α * smoothedPower β (1 / ((n : ℝ) + 1)) x - -α * signedPower β x =
      -α * (smoothedPower β (1 / ((n : ℝ) + 1)) x - signedPower β x) := by
    ring
  rw [heq, abs_mul, abs_neg, abs_of_pos hα]
  exact mul_le_mul_of_nonneg_left (abs_smoothedPower_sub_signedPower_le hβ0 hβ1 hε x) hα.le

private lemma smoothBoundM_mul_le (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    smoothBoundM β ε * ε ≤
      (|(15 - 8 * β + β ^ 2) / 8| + 3 * |(β - 1) * (5 - β) / 4| +
        5 * |(β - 1) * (β - 3) / 8| + |β|) * ε ^ β := by
  have h1 : ε ^ (β - 1) * ε = ε ^ β := by
    rw [← Real.rpow_add_one hε.ne' (β - 1)]; ring_nf
  have h3 : ε ^ (β - 3) * ε ^ 2 * ε = ε ^ β := by
    rw [← Real.rpow_natCast ε 2, ← Real.rpow_add hε (β - 3), ← Real.rpow_add_one hε.ne']; ring_nf
  have h5 : ε ^ (β - 5) * ε ^ 4 * ε = ε ^ β := by
    rw [← Real.rpow_natCast ε 4, ← Real.rpow_add hε (β - 5), ← Real.rpow_add_one hε.ne']; ring_nf
  have hp : 0 ≤ ε ^ β := Real.rpow_nonneg hε.le β
  have hA : |smoothCoeffA β ε| * ε = |(15 - 8 * β + β ^ 2) / 8| * ε ^ β := by
    rw [smoothCoeffA_def, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε _), mul_assoc, h1]
  have hB : 3 * |smoothCoeffB β ε| * ε ^ 2 * ε = 3 * |(β - 1) * (5 - β) / 4| * ε ^ β := by
    rw [smoothCoeffB_def, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε _)]
    calc 3 * (|(β - 1) * (5 - β) / 4| * ε ^ (β - 3)) * ε ^ 2 * ε
        = 3 * |(β - 1) * (5 - β) / 4| * (ε ^ (β - 3) * ε ^ 2 * ε) := by ring
      _ = 3 * |(β - 1) * (5 - β) / 4| * ε ^ β := by rw [h3]
  have hC : 5 * |smoothCoeffC β ε| * ε ^ 4 * ε = 5 * |(β - 1) * (β - 3) / 8| * ε ^ β := by
    rw [smoothCoeffC_def, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε _)]
    calc 5 * (|(β - 1) * (β - 3) / 8| * ε ^ (β - 5)) * ε ^ 4 * ε
        = 5 * |(β - 1) * (β - 3) / 8| * (ε ^ (β - 5) * ε ^ 4 * ε) := by ring
      _ = 5 * |(β - 1) * (β - 3) / 8| * ε ^ β := by rw [h5]
  have hD : β * ε ^ (β - 1) * ε ≤ |β| * ε ^ β := by
    rw [mul_assoc, h1]
    exact mul_le_mul_of_nonneg_right (le_abs_self β) hp
  rw [smoothBoundM_def, max_mul_of_nonneg _ _ hε.le]
  refine max_le ?_ ?_
  · calc (|smoothCoeffA β ε| + 3 * |smoothCoeffB β ε| * ε ^ 2 +
          5 * |smoothCoeffC β ε| * ε ^ 4) * ε
        = |smoothCoeffA β ε| * ε + 3 * |smoothCoeffB β ε| * ε ^ 2 * ε +
            5 * |smoothCoeffC β ε| * ε ^ 4 * ε := by ring
      _ = (|(15 - 8 * β + β ^ 2) / 8| + 3 * |(β - 1) * (5 - β) / 4| +
            5 * |(β - 1) * (β - 3) / 8|) * ε ^ β := by rw [hA, hB, hC]; ring
      _ ≤ (|(15 - 8 * β + β ^ 2) / 8| + 3 * |(β - 1) * (5 - β) / 4| +
            5 * |(β - 1) * (β - 3) / 8| + |β|) * ε ^ β := by
          refine mul_le_mul_of_nonneg_right ?_ hp
          linarith [abs_nonneg β]
  · calc β * ε ^ (β - 1) * ε ≤ |β| * ε ^ β := hD
      _ ≤ (|(15 - 8 * β + β ^ 2) / 8| + 3 * |(β - 1) * (5 - β) / 4| +
            5 * |(β - 1) * (β - 3) / 8| + |β|) * ε ^ β := by
          refine mul_le_mul_of_nonneg_right ?_ hp
          have h0 : 0 ≤ |(15 - 8 * β + β ^ 2) / 8| + 3 * |(β - 1) * (5 - β) / 4| +
              5 * |(β - 1) * (β - 3) / 8| := by positivity
          linarith

private lemma tendsto_driftApproxErr {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) :
    Tendsto (driftApproxErr α β) atTop (𝓝 0) := by
  let C : ℝ := α * (|(15 - 8 * β + β ^ 2) / 8| + 3 * |(β - 1) * (5 - β) / 4| +
    5 * |(β - 1) * (β - 3) / 8| + |β| + 1)
  have hpow : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ β) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) ^ β = 0 := Real.zero_rpow hβ0.ne'
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact (h0 ▸ (Real.continuous_rpow_const hβ0.le).continuousAt.tendsto).comp hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [one_div] using hpow.const_mul C) (fun n ↦ ?_) (fun n ↦ ?_)
  · have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    unfold driftApproxErr
    exact mul_nonneg hα.le (add_nonneg
      (mul_nonneg (smoothBoundM_pos hβ0 hε).le hε.le) (Real.rpow_nonneg hε.le β))
  · have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    unfold driftApproxErr
    have hm := smoothBoundM_mul_le β hε
    calc α * (smoothBoundM β (1 / ((n : ℝ) + 1)) * (1 / ((n : ℝ) + 1)) +
          (1 / ((n : ℝ) + 1)) ^ β)
        ≤ α * ((|(15 - 8 * β + β ^ 2) / 8| + 3 * |(β - 1) * (5 - β) / 4| +
            5 * |(β - 1) * (β - 3) / 8| + |β|) * (1 / ((n : ℝ) + 1)) ^ β +
            (1 / ((n : ℝ) + 1)) ^ β) := by gcongr
      _ = C * (1 / ((n : ℝ) + 1)) ^ β := by dsimp only [C]; ring
      _ = C * ((n : ℝ) + 1)⁻¹ ^ β := by rw [one_div]

private noncomputable def weakMeanRevApprox (α β : ℝ) (w : ℝ≥0 → ℝ) (n : ℕ) : ℝ≥0 → ℝ :=
  pathwiseAdditiveSDESolution (smoothedDriftApprox α β n) 0 w

private lemma continuous_weakMeanRevApprox {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    {w : ℝ≥0 → ℝ} (hw : Continuous w) (n : ℕ) :
    Continuous (weakMeanRevApprox α β w n) :=
  (solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution
    (mul_nonneg hα.le (smoothBoundM_pos hβ0 (by positivity)).le)
    (lipschitz_smoothedDriftApprox hα hβ0 hβ1 n) 0 hw).continuous

private lemma sq_weakMeanRevApprox_sub_le {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    {w : ℝ≥0 → ℝ} (hw : Continuous w) (n m : ℕ) (T : ℝ≥0) :
    (weakMeanRevApprox α β w n T - weakMeanRevApprox α β w m T) ^ 2 ≤
      (T : ℝ) * Real.exp T * (driftApproxErr α β n + driftApproxErr α β m) ^ 2 := by
  have hεn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hεm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have hsn := solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution
    (mul_nonneg hα.le (smoothBoundM_pos hβ0 hεn).le)
    (lipschitz_smoothedDriftApprox hα hβ0 hβ1 n) 0 hw
  have hsm := solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution
    (mul_nonneg hα.le (smoothBoundM_pos hβ0 hεm).le)
    (lipschitz_smoothedDriftApprox hα hβ0 hβ1 m) 0 hw
  let u : ℝ → ℝ := fun s ↦ weakMeanRevApprox α β w n s.toNNReal
  let v : ℝ → ℝ := fun s ↦ weakMeanRevApprox α β w m s.toNNReal
  let bn : ℝ → ℝ := smoothedDriftApprox α β n
  let bm : ℝ → ℝ := smoothedDriftApprox α β m
  have hbn_cont : Continuous bn := continuous_const.mul (contDiff_smoothedPower hεn).continuous
  have hbm_cont : Continuous bm := continuous_const.mul (contDiff_smoothedPower hεm).continuous
  have hf_cont : Continuous (fun s : ℝ ↦ bn (u s) - bm (v s)) :=
    (hbn_cont.comp (hsn.continuous.comp continuous_real_toNNReal)).sub
      (hbm_cont.comp (hsm.continuous.comp continuous_real_toNNReal))
  let D : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (bn (u s) - bm (v s))
  have hD_deriv : ∀ t : ℝ, HasDerivAt D (bn (u t) - bm (v t)) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 t)
      hf_cont.stronglyMeasurable.stronglyMeasurableAtFilter hf_cont.continuousAt
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t) * D t ^ 2
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g (Real.exp (-t) * (2 * D t * (bn (u t) - bm (v t)) - D t ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have h2 : HasDerivAt (fun r : ℝ ↦ D r ^ 2) (2 * D t * (bn (u t) - bm (v t))) t := by
      have hpow := (hasDerivAt_pow 2 (D t)).comp t (hD_deriv t)
      simpa [Function.comp_def, pow_one, mul_assoc] using hpow
    convert h1.mul h2 using 1
    ring
  have hD_eq : ∀ t : ℝ, 0 ≤ t → D t = u t - v t := by
    intro t ht
    have h1 := hsn.eq_at t.toNNReal
    have h2 := hsm.eq_at t.toNNReal
    change u t = 0 + (∫ s in (0 : ℝ)..(t.toNNReal : ℝ), bn (u s)) + (w t.toNNReal - w 0) at h1
    change v t = 0 + (∫ s in (0 : ℝ)..(t.toNNReal : ℝ), bm (v s)) + (w t.toNNReal - w 0) at h2
    rw [Real.coe_toNNReal t ht] at h1 h2
    have hsub : ∫ s in (0 : ℝ)..t, (bn (u s) - bm (v s)) =
        (∫ s in (0 : ℝ)..t, bn (u s)) - ∫ s in (0 : ℝ)..t, bm (v s) :=
      intervalIntegral.integral_sub
        ((hbn_cont.comp (hsn.continuous.comp continuous_real_toNNReal)).intervalIntegrable 0 t)
        ((hbm_cont.comp (hsm.continuous.comp continuous_real_toNNReal)).intervalIntegrable 0 t)
    dsimp only [D]
    linarith
  have hg_bound : ∀ t ∈ Icc (0 : ℝ) (T : ℝ),
      Real.exp (-t) * (2 * D t * (bn (u t) - bm (v t)) - D t ^ 2) ≤
        (driftApproxErr α β n + driftApproxErr α β m) ^ 2 := by
    intro t ht
    rw [hD_eq t ht.1]
    set x := u t
    set y := v t
    set b := weakMeanRevDrift α β
    have hmono : 2 * (x - y) * (b x - b y) ≤ 0 := by
      have := weakMeanRevDrift_mul_sub_nonpos hα.le hβ0 x y
      nlinarith
    have herr_n : |bn x - b x| ≤ driftApproxErr α β n :=
      abs_smoothedDriftApprox_sub_le hα hβ0 hβ1 n x
    have herr_m : |bm y - b y| ≤ driftApproxErr α β m :=
      abs_smoothedDriftApprox_sub_le hα hβ0 hβ1 m y
    have herr_sum : |(bn x - b x) - (bm y - b y)| ≤
        driftApproxErr α β n + driftApproxErr α β m :=
      (abs_sub _ _).trans (add_le_add herr_n herr_m)
    have hsq : 2 * (x - y) * ((bn x - b x) - (bm y - b y)) ≤
        (x - y) ^ 2 + (driftApproxErr α β n + driftApproxErr α β m) ^ 2 := by
      have h1 : 2 * (x - y) * ((bn x - b x) - (bm y - b y)) ≤
          (x - y) ^ 2 + ((bn x - b x) - (bm y - b y)) ^ 2 := by
        nlinarith [sq_nonneg ((x - y) - ((bn x - b x) - (bm y - b y)))]
      have h2 : ((bn x - b x) - (bm y - b y)) ^ 2 ≤
          (driftApproxErr α β n + driftApproxErr α β m) ^ 2 := by
        calc ((bn x - b x) - (bm y - b y)) ^ 2
            = |(bn x - b x) - (bm y - b y)| ^ 2 := (sq_abs _).symm
          _ ≤ (driftApproxErr α β n + driftApproxErr α β m) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) herr_sum 2
      linarith
    have hid : 2 * (x - y) * (bn x - bm y) - (x - y) ^ 2 =
        2 * (x - y) * (b x - b y) +
          (2 * (x - y) * ((bn x - b x) - (bm y - b y)) - (x - y) ^ 2) := by
      ring
    have hlin : 2 * (x - y) * (bn x - bm y) - (x - y) ^ 2 ≤
        (driftApproxErr α β n + driftApproxErr α β m) ^ 2 := by
      linarith
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
    calc Real.exp (-t) * (2 * (x - y) * (bn x - bm y) - (x - y) ^ 2)
        ≤ Real.exp (-t) * (driftApproxErr α β n + driftApproxErr α β m) ^ 2 :=
          mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le
      _ ≤ 1 * (driftApproxErr α β n + driftApproxErr α β m) ^ 2 :=
          mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)
      _ = (driftApproxErr α β n + driftApproxErr α β m) ^ 2 := one_mul _
  have hD_cont : Continuous D :=
    intervalIntegral.continuous_primitive (fun a b ↦ hf_cont.intervalIntegrable a b) 0
  have hg'_cont : Continuous (fun t : ℝ ↦
      Real.exp (-t) * (2 * D t * (bn (u t) - bm (v t)) - D t ^ 2)) :=
    (Real.continuous_exp.comp continuous_neg).mul
      (((continuous_const.mul hD_cont).mul hf_cont).sub (hD_cont.pow 2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg_deriv t)
    (hg'_cont.intervalIntegrable 0 (T : ℝ))
  have hint_le : ∫ t in (0 : ℝ)..(T : ℝ),
      Real.exp (-t) * (2 * D t * (bn (u t) - bm (v t)) - D t ^ 2) ≤
      (T : ℝ) * (driftApproxErr α β n + driftApproxErr α β m) ^ 2 := by
    have hle := intervalIntegral.integral_mono_on T.coe_nonneg
      (hg'_cont.intervalIntegrable 0 (T : ℝ))
      (intervalIntegrable_const (μ := volume)
        (c := (driftApproxErr α β n + driftApproxErr α β m) ^ 2))
      hg_bound
    simpa [smul_eq_mul] using hle
  have hg0 : g 0 = 0 := by simp [g, D]
  have hgT : g (T : ℝ) ≤ (T : ℝ) * (driftApproxErr α β n + driftApproxErr α β m) ^ 2 := by
    linarith
  have hDT : D (T : ℝ) = weakMeanRevApprox α β w n T - weakMeanRevApprox α β w m T := by
    simpa [u, v, Real.toNNReal_coe] using hD_eq (T : ℝ) T.coe_nonneg
  rw [← hDT]
  calc D (T : ℝ) ^ 2 = Real.exp (T : ℝ) * g (T : ℝ) := by
        dsimp only [g]; rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (T : ℝ) * ((T : ℝ) * (driftApproxErr α β n + driftApproxErr α β m) ^ 2) :=
        mul_le_mul_of_nonneg_left hgT (Real.exp_pos _).le
    _ = (T : ℝ) * Real.exp (T : ℝ) * (driftApproxErr α β n + driftApproxErr α β m) ^ 2 := by
        ring

/-- Canonical pathwise solution map $w \mapsto X$ of the weak mean-reverting SDE
$X_t = \int_0^t (-\alpha\,\mathrm{sgn}(X_s)|X_s|^\beta)\,ds + (w_t - w_0)$, obtained as the
locally uniform limit of smoothed-power Lipschitz SDE solutions. -/
noncomputable def weakMeanRevPath (α β : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  limUnder atTop (fun n : ℕ ↦
    pathwiseAdditiveSDESolution (fun x ↦ -α * smoothedPower β (1 / ((n : ℝ) + 1)) x) 0 w t)

private lemma weakMeanRevPath_eq_limUnder (α β : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) :
    weakMeanRevPath α β w t = limUnder atTop (fun n : ℕ ↦ weakMeanRevApprox α β w n t) := rfl

private lemma tendstoUniformlyOn_weakMeanRevApprox {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β < 1) {w : ℝ≥0 → ℝ} (hw : Continuous w) (T : ℝ≥0) :
    TendstoUniformlyOn (fun n ↦ weakMeanRevApprox α β w n) (weakMeanRevPath α β w) atTop
      (Icc 0 T) := by
  have hcauchy : UniformCauchySeqOn (fun n ↦ weakMeanRevApprox α β w n) atTop (Icc 0 T) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro η hη
    let M : ℝ := Real.sqrt ((T : ℝ) * Real.exp (T : ℝ)) + 1
    have hM : 0 < M := by positivity
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_driftApproxErr hα hβ0))
      (η / (2 * M)) (by positivity)
    refine ⟨N, fun n hn m hm t ht ↦ ?_⟩
    rw [Real.dist_eq]
    have hdn : driftApproxErr α β n < η / (2 * M) := by
      simpa [Real.dist_eq, abs_of_nonneg (le_trans (abs_nonneg _)
        (abs_smoothedDriftApprox_sub_le hα hβ0 hβ1 n 0))] using hN n hn
    have hdm : driftApproxErr α β m < η / (2 * M) := by
      simpa [Real.dist_eq, abs_of_nonneg (le_trans (abs_nonneg _)
        (abs_smoothedDriftApprox_sub_le hα hβ0 hβ1 m 0))] using hN m hm
    have hsq := sq_weakMeanRevApprox_sub_le hα hβ0 hβ1 hw n m t
    have hM_le : Real.sqrt ((t : ℝ) * Real.exp (t : ℝ)) ≤ M := by
      have ht_le : (t : ℝ) * Real.exp (t : ℝ) ≤ (T : ℝ) * Real.exp (T : ℝ) :=
        mul_le_mul ht.2 (Real.exp_le_exp.mpr ht.2) (Real.exp_pos _).le T.coe_nonneg
      exact (Real.sqrt_le_sqrt ht_le).trans (by linarith)
    have habs : |weakMeanRevApprox α β w n t - weakMeanRevApprox α β w m t| ≤
        Real.sqrt ((t : ℝ) * Real.exp (t : ℝ)) *
          (driftApproxErr α β n + driftApproxErr α β m) := by
      rw [← Real.sqrt_sq_eq_abs]
      refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (add_nonneg
        (le_trans (abs_nonneg _) (abs_smoothedDriftApprox_sub_le hα hβ0 hβ1 n 0))
        (le_trans (abs_nonneg _) (abs_smoothedDriftApprox_sub_le hα hβ0 hβ1 m 0)))]
    have hsum : driftApproxErr α β n + driftApproxErr α β m < η / M := by
      have hdiv : η / (2 * M) + η / (2 * M) = η / M := by ring
      linarith [add_lt_add hdn hdm]
    calc |weakMeanRevApprox α β w n t - weakMeanRevApprox α β w m t|
        ≤ Real.sqrt ((t : ℝ) * Real.exp (t : ℝ)) *
            (driftApproxErr α β n + driftApproxErr α β m) := habs
      _ ≤ M * (driftApproxErr α β n + driftApproxErr α β m) :=
          mul_le_mul_of_nonneg_right hM_le (add_nonneg
            (le_trans (abs_nonneg _) (abs_smoothedDriftApprox_sub_le hα hβ0 hβ1 n 0))
            (le_trans (abs_nonneg _) (abs_smoothedDriftApprox_sub_le hα hβ0 hβ1 m 0)))
      _ < M * (η / M) := mul_lt_mul_of_pos_left hsum hM
      _ = η := mul_div_cancel₀ η hM.ne'
  refine hcauchy.tendstoUniformlyOn_of_tendsto fun t ht ↦ ?_
  have hc_pt : CauchySeq (fun n ↦ weakMeanRevApprox α β w n t) :=
    hcauchy.cauchySeq ht
  simpa only [weakMeanRevPath_eq_limUnder] using hc_pt.tendsto_limUnder

/-- Global pathwise existence for the weak mean-reverting SDE (2.2) driven by any continuous
trajectory $w : \mathbb{R}_{\ge 0} \to \mathbb{R}$. -/
theorem solvesPathwiseAdditiveSDE_weakMeanRevPath {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β < 1) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    SolvesPathwiseAdditiveSDE (weakMeanRevDrift α β) 0 w (weakMeanRevPath α β w) := by
  have hcontOn : ∀ T : ℝ≥0, ContinuousOn (weakMeanRevPath α β w) (Icc (0 : ℝ≥0) T) := fun T ↦
    (tendstoUniformlyOn_weakMeanRevApprox hα hβ0 hβ1 hw T).continuousOn
      (Frequently.of_forall fun n ↦ (continuous_weakMeanRevApprox hα hβ0 hβ1 hw n).continuousOn)
  have hcont : Continuous (weakMeanRevPath α β w) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hnhds : Icc (0 : ℝ≥0) (t + 1) ∈ 𝓝 t :=
      mem_of_superset (Iio_mem_nhds (lt_add_one t)) fun s hs ↦ ⟨bot_le, le_of_lt hs⟩
    exact (hcontOn (t + 1)).continuousAt hnhds
  refine ⟨hcont, fun T ↦ ?_⟩
  have hconv_T := (tendstoUniformlyOn_weakMeanRevApprox hα hβ0 hβ1 hw T).tendsto_at
    ⟨bot_le, le_rfl⟩
  have hdrift_unif : TendstoUniformlyOn
      (fun n (s : ℝ) ↦ smoothedDriftApprox α β n (weakMeanRevApprox α β w n s.toNNReal))
      (fun s : ℝ ↦ weakMeanRevDrift α β (weakMeanRevPath α β w s.toNNReal))
      atTop (Icc 0 (T : ℝ)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    have hcont_b : Continuous (weakMeanRevDrift α β) := continuous_weakMeanRevDrift α hβ0
    obtain ⟨M_path, hM_path⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcontOn T)
    obtain ⟨δ, hδ, hunif_b⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc (a := -(|M_path| + 1)) (b := |M_path| + 1)).uniformContinuousOn_of_continuous
        hcont_b.continuousOn) (η / 2) (by positivity)
    let δ' : ℝ := min δ 1
    have hδ' : 0 < δ' := lt_min hδ zero_lt_one
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (tendsto_driftApproxErr hα hβ0))
      (η / 2) (by positivity)
    have hunif_T := Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_weakMeanRevApprox hα hβ0 hβ1 hw T) δ' hδ'
    rw [eventually_atTop] at hunif_T ⊢
    obtain ⟨N₂, hN₂⟩ := hunif_T
    refine ⟨max N₁ N₂, fun n hn s hs ↦ ?_⟩
    have hs_nn : s.toNNReal ∈ Icc 0 T :=
      ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
    have h1 : |smoothedDriftApprox α β n (weakMeanRevApprox α β w n s.toNNReal) -
        weakMeanRevDrift α β (weakMeanRevApprox α β w n s.toNNReal)| < η / 2 := by
      have hle := abs_smoothedDriftApprox_sub_le hα hβ0 hβ1 n
        (weakMeanRevApprox α β w n s.toNNReal)
      have hn1 : driftApproxErr α β n < η / 2 := by
        simpa [Real.dist_eq, abs_of_nonneg (le_trans (abs_nonneg _) hle)] using
          hN₁ n (le_trans (le_max_left _ _) hn)
      exact hle.trans_lt hn1
    have h2 : |weakMeanRevDrift α β (weakMeanRevApprox α β w n s.toNNReal) -
        weakMeanRevDrift α β (weakMeanRevPath α β w s.toNNReal)| < η / 2 := by
      have hdist := hN₂ n (le_trans (le_max_right _ _) hn) s.toNNReal hs_nn
      have hdist_lt1 : |weakMeanRevApprox α β w n s.toNNReal -
          weakMeanRevPath α β w s.toNNReal| < 1 := by
        rw [abs_sub_comm, ← Real.dist_eq]
        exact hdist.trans_le (min_le_right _ _)
      have hdist_ltδ : dist (weakMeanRevApprox α β w n s.toNNReal)
          (weakMeanRevPath α β w s.toNNReal) < δ := by
        rw [dist_comm]
        exact hdist.trans_le (min_le_left _ _)
      have hX_bnd : |weakMeanRevPath α β w s.toNNReal| ≤ |M_path| := by
        have h1 : |weakMeanRevPath α β w s.toNNReal| ≤ M_path := by
          simpa [Real.norm_eq_abs] using hM_path s.toNNReal hs_nn
        exact h1.trans (le_abs_self _)
      have hXn_bnd : |weakMeanRevApprox α β w n s.toNNReal| ≤ |M_path| + 1 := by
        have htri := abs_sub_abs_le_abs_sub (weakMeanRevApprox α β w n s.toNNReal)
          (weakMeanRevPath α β w s.toNNReal)
        linarith
      have hmem1 : weakMeanRevApprox α β w n s.toNNReal ∈
          Icc (-(|M_path| + 1)) (|M_path| + 1) := abs_le.mp hXn_bnd
      have hmem2 : weakMeanRevPath α β w s.toNNReal ∈
          Icc (-(|M_path| + 1)) (|M_path| + 1) :=
        abs_le.mp (hX_bnd.trans (by linarith))
      simpa [Real.dist_eq] using hunif_b _ hmem1 _ hmem2 hdist_ltδ
    rw [Real.dist_eq]
    calc |weakMeanRevDrift α β (weakMeanRevPath α β w s.toNNReal) -
          smoothedDriftApprox α β n (weakMeanRevApprox α β w n s.toNNReal)|
        = |smoothedDriftApprox α β n (weakMeanRevApprox α β w n s.toNNReal) -
            weakMeanRevDrift α β (weakMeanRevPath α β w s.toNNReal)| := abs_sub_comm _ _
      _ ≤ |smoothedDriftApprox α β n (weakMeanRevApprox α β w n s.toNNReal) -
            weakMeanRevDrift α β (weakMeanRevApprox α β w n s.toNNReal)| +
          |weakMeanRevDrift α β (weakMeanRevApprox α β w n s.toNNReal) -
            weakMeanRevDrift α β (weakMeanRevPath α β w s.toNNReal)| := abs_sub_le _ _ _
      _ < η / 2 + η / 2 := add_lt_add h1 h2
      _ = η := add_halves η
  have hint_conv : Tendsto
      (fun n : ℕ ↦ ∫ s in (0 : ℝ)..(T : ℝ),
        smoothedDriftApprox α β n (weakMeanRevApprox α β w n s.toNNReal))
      atTop
      (𝓝 (∫ s in (0 : ℝ)..(T : ℝ),
        weakMeanRevDrift α β (weakMeanRevPath α β w s.toNNReal))) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    have hpos : 0 < (T : ℝ) + 1 := by positivity
    rw [Metric.tendstoUniformlyOn_iff] at hdrift_unif
    filter_upwards [hdrift_unif (η / ((T : ℝ) + 1)) (div_pos hη hpos)] with n hn
    have hεn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hin : IntervalIntegrable
        (fun s : ℝ ↦ smoothedDriftApprox α β n (weakMeanRevApprox α β w n s.toNNReal))
        volume 0 (T : ℝ) :=
      ((continuous_const.mul (contDiff_smoothedPower hεn).continuous).comp
        ((continuous_weakMeanRevApprox hα hβ0 hβ1 hw n).comp
          continuous_real_toNNReal)).intervalIntegrable 0 (T : ℝ)
    have hiX : IntervalIntegrable
        (fun s : ℝ ↦ weakMeanRevDrift α β (weakMeanRevPath α β w s.toNNReal))
        volume 0 (T : ℝ) :=
      ((continuous_weakMeanRevDrift α hβ0).comp
        (hcont.comp continuous_real_toNNReal)).intervalIntegrable 0 (T : ℝ)
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hin hiX]
    have hnorm : ‖∫ s in (0 : ℝ)..(T : ℝ),
        (smoothedDriftApprox α β n (weakMeanRevApprox α β w n s.toNNReal) -
          weakMeanRevDrift α β (weakMeanRevPath α β w s.toNNReal))‖ ≤
        (η / ((T : ℝ) + 1)) * |(T : ℝ) - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [uIoc_of_le T.coe_nonneg] at hs
      rw [Real.norm_eq_abs, abs_sub_comm, ← Real.dist_eq]
      exact (hn s ⟨hs.1.le, hs.2⟩).le
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg T.coe_nonneg] at hnorm
    have hlt : (η / ((T : ℝ) + 1)) * (T : ℝ) < η := by
      calc (η / ((T : ℝ) + 1)) * (T : ℝ)
          = η * ((T : ℝ) / ((T : ℝ) + 1)) := by ring
        _ < η * 1 := mul_lt_mul_of_pos_left ((div_lt_one hpos).mpr (by linarith)) hη
        _ = η := mul_one η
    exact hnorm.trans_lt hlt
  have hrhs_conv : Tendsto
      (fun n : ℕ ↦ 0 + (∫ s in (0 : ℝ)..(T : ℝ),
        smoothedDriftApprox α β n (weakMeanRevApprox α β w n s.toNNReal)) + (w T - w 0))
      atTop
      (𝓝 (0 + (∫ s in (0 : ℝ)..(T : ℝ),
        weakMeanRevDrift α β (weakMeanRevPath α β w s.toNNReal)) + (w T - w 0))) :=
    (tendsto_const_nhds.add hint_conv).add tendsto_const_nhds
  have heq_n : ∀ n : ℕ, weakMeanRevApprox α β w n T =
      0 + (∫ s in (0 : ℝ)..(T : ℝ),
        smoothedDriftApprox α β n (weakMeanRevApprox α β w n s.toNNReal)) + (w T - w 0) :=
    fun n ↦ (solvesPathwiseAdditiveSDE_pathwiseAdditiveSDESolution
      (mul_nonneg hα.le (smoothBoundM_pos hβ0 (by positivity)).le)
      (lipschitz_smoothedDriftApprox hα hβ0 hβ1 n) 0 hw).eq_at T
  exact tendsto_nhds_unique hconv_T (hrhs_conv.congr fun n ↦ (heq_n n).symm)

/-- Global pathwise uniqueness for the weak mean-reverting SDE (2.2) via dissipativity of the
drift $-\alpha\,\mathrm{sgn}(x)|x|^\beta$. -/
theorem eq_weakMeanRevPath_of_solvesPathwiseAdditiveSDE {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β)
    (hβ1 : β < 1) {w Y : ℝ≥0 → ℝ} (hw : Continuous w)
    (hY : SolvesPathwiseAdditiveSDE (weakMeanRevDrift α β) 0 w Y) :
    Y = weakMeanRevPath α β w := by
  have hX := solvesPathwiseAdditiveSDE_weakMeanRevPath hα hβ0 hβ1 hw
  ext T
  let b := weakMeanRevDrift α β
  have hb_cont : Continuous b := continuous_weakMeanRevDrift α hβ0
  let u : ℝ → ℝ := fun s ↦ Y s.toNNReal
  let v : ℝ → ℝ := fun s ↦ weakMeanRevPath α β w s.toNNReal
  have hf_cont : Continuous (fun s : ℝ ↦ b (u s) - b (v s)) :=
    (hb_cont.comp (hY.continuous.comp continuous_real_toNNReal)).sub
      (hb_cont.comp (hX.continuous.comp continuous_real_toNNReal))
  let D : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (b (u s) - b (v s))
  have hD_deriv : ∀ t : ℝ, HasDerivAt D (b (u t) - b (v t)) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 t)
      hf_cont.stronglyMeasurable.stronglyMeasurableAtFilter hf_cont.continuousAt
  have hD_eq : ∀ t : ℝ, 0 ≤ t → D t = u t - v t := by
    intro t ht
    have h1 := hY.eq_at t.toNNReal
    have h2 := hX.eq_at t.toNNReal
    change u t = 0 + (∫ s in (0 : ℝ)..(t.toNNReal : ℝ), b (u s)) + (w t.toNNReal - w 0) at h1
    change v t = 0 + (∫ s in (0 : ℝ)..(t.toNNReal : ℝ), b (v s)) + (w t.toNNReal - w 0) at h2
    rw [Real.coe_toNNReal t ht] at h1 h2
    have hsub : ∫ s in (0 : ℝ)..t, (b (u s) - b (v s)) =
        (∫ s in (0 : ℝ)..t, b (u s)) - ∫ s in (0 : ℝ)..t, b (v s) :=
      intervalIntegral.integral_sub
        ((hb_cont.comp (hY.continuous.comp continuous_real_toNNReal)).intervalIntegrable 0 t)
        ((hb_cont.comp (hX.continuous.comp continuous_real_toNNReal)).intervalIntegrable 0 t)
    dsimp only [D]
    linarith
  have hsq_deriv : ∀ t : ℝ, HasDerivAt (fun r ↦ D r ^ 2) (2 * D t * (b (u t) - b (v t))) t :=
    fun t ↦ by
      have hpow := (hasDerivAt_pow 2 (D t)).comp t (hD_deriv t)
      simpa [Function.comp_def, pow_one, mul_assoc] using hpow
  have hD_cont : Continuous D :=
    intervalIntegral.continuous_primitive (fun a b ↦ hf_cont.intervalIntegrable a b) 0
  have hsq_cont : Continuous (fun t : ℝ ↦ 2 * D t * (b (u t) - b (v t))) :=
    (continuous_const.mul hD_cont).mul hf_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hsq_deriv t)
    (hsq_cont.intervalIntegrable 0 (T : ℝ))
  have hint_nonpos : ∫ t in (0 : ℝ)..(T : ℝ), 2 * D t * (b (u t) - b (v t)) ≤ 0 := by
    have hle := intervalIntegral.integral_mono_on T.coe_nonneg
      (hsq_cont.intervalIntegrable 0 (T : ℝ))
      (intervalIntegrable_const (μ := volume) (c := (0 : ℝ)))
      fun t ht ↦ by
        rw [hD_eq t ht.1]
        have hdis := weakMeanRevDrift_mul_sub_nonpos hα.le hβ0 (u t) (v t)
        change (b (u t) - b (v t)) * (u t - v t) ≤ 0 at hdis
        nlinarith
    simpa using hle
  have hD0 : D 0 ^ 2 = 0 := by simp [D]
  have hDT_sq : D (T : ℝ) ^ 2 ≤ 0 := by linarith
  have hDT0 : D (T : ℝ) = 0 := sq_eq_zero_iff.mp (le_antisymm hDT_sq (sq_nonneg _))
  have hDT_eq : D (T : ℝ) = Y T - weakMeanRevPath α β w T := by
    simpa [u, v, Real.toNNReal_coe] using hD_eq (T : ℝ) T.coe_nonneg
  linarith

/-- Global pathwise existence and uniqueness for the weak mean-reverting SDE (2.2). -/
theorem existsUnique_solvesPathwiseAdditiveSDE_weakMeanRev {α β : ℝ} (hα : 0 < α)
    (hβ0 : 0 < β) (hβ1 : β < 1) {w : ℝ≥0 → ℝ} (hw : Continuous w) :
    ∃! Y : ℝ≥0 → ℝ, SolvesPathwiseAdditiveSDE (weakMeanRevDrift α β) 0 w Y :=
  ⟨weakMeanRevPath α β w, solvesPathwiseAdditiveSDE_weakMeanRevPath hα hβ0 hβ1 hw,
    fun _ hY ↦ eq_weakMeanRevPath_of_solvesPathwiseAdditiveSDE hα hβ0 hβ1 hw hY⟩

/-- The canonical unique strong solution $(X_t)_{t \ge 0}$ of the weak mean-reverting SDE (2.2):
$dX_t = -\alpha\,\mathrm{sgn}(X_t)|X_t|^\beta\,dt + dB_t$, $X_0 = 0$. -/
noncomputable def weakMeanRevFactor (α β : ℝ) {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  weakMeanRevPath α β (fun s ↦ B s ω) t

/-- Definitional unfolding lemma for `weakMeanRevFactor`. -/
theorem weakMeanRevFactor_def (α β : ℝ) {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) :
    weakMeanRevFactor α β B = fun t ω ↦ weakMeanRevPath α β (fun s ↦ B s ω) t := rfl

section FilteredModel

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

theorem continuous_weakMeanRevFactor {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hcB : ∀ ω, Continuous (fun t ↦ B t ω)) (ω : Ω) :
    Continuous (fun t ↦ weakMeanRevFactor α β B t ω) :=
  (solvesPathwiseAdditiveSDE_weakMeanRevPath hα hβ0 hβ1 (hcB ω)).continuous

theorem weakMeanRevFactor_zero {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hcB : ∀ ω, Continuous (fun t ↦ B t ω)) (ω : Ω) :
    weakMeanRevFactor α β B 0 ω = 0 := by
  have heq := (solvesPathwiseAdditiveSDE_weakMeanRevPath hα hβ0 hβ1 (hcB ω)).eq_at 0
  simpa [weakMeanRevFactor] using heq

theorem stronglyAdapted_weakMeanRevFactor (hB : IsFilteredPreBrownianReal ℱ B P)
    (hcB : ∀ ω, Continuous (fun t ↦ B t ω)) {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) :
    StronglyAdapted ℱ (weakMeanRevFactor α β B) := by
  have hB_adap : StronglyAdapted ℱ B := fun t ↦ (hB.adapted t).stronglyMeasurable
  intro t
  let : MeasurableSpace Ω := ℱ t
  refine stronglyMeasurable_of_tendsto atTop
    (fun n ↦ stronglyAdapted_pathwiseAdditiveSDESolution
      (mul_nonneg hα.le (smoothBoundM_pos hβ0 (by positivity)).le)
      (lipschitz_smoothedDriftApprox hα hβ0 hβ1 n) 0 hB_adap hcB t)
    (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  exact (tendstoUniformlyOn_weakMeanRevApprox hα hβ0 hβ1 (hcB ω) t).tendsto_at ⟨bot_le, le_rfl⟩

/-- The strong solution $(X_t)_{t \ge 0}$ of (2.2) is a continuous Brownian Itô process with
drift $-\alpha\,\mathrm{sgn}(X_t)|X_t|^\beta$ and unit diffusion. -/
theorem isItoProcess_weakMeanRevFactor (hB : IsFilteredPreBrownianReal ℱ B P)
    (hcB : ∀ ω, Continuous (fun t ↦ B t ω)) {α β : ℝ} (hα : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) :
    IsItoProcess ℱ B P (weakMeanRevFactor α β B)
      (fun t ω ↦ weakMeanRevDrift α β (weakMeanRevFactor α β B t ω)) 1 := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let X := weakMeanRevFactor α β B
  have hX_adap := stronglyAdapted_weakMeanRevFactor hB hcB hα hβ0 hβ1
  have hX_cont : ∀ ω, Continuous (fun t ↦ X t ω) := continuous_weakMeanRevFactor hα hβ0 hβ1 hcB
  have hb_cont : Continuous (weakMeanRevDrift α β) := continuous_weakMeanRevDrift α hβ0
  have hbX_pred : IsStronglyPredictable ℱ (fun t ω ↦ weakMeanRevDrift α β (X t ω)) :=
    StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ hb_cont.comp_stronglyMeasurable (hX_adap t))
      fun ω ↦ hb_cont.comp (hX_cont ω)
  refine ⟨hB, .of_forall hcB, hX_adap.isStronglyPredictable_of_continuous hX_cont,
    .of_forall hX_cont, hbX_pred,
    .of_forall fun ω T ↦
      (hb_cont.comp (hX_cont ω)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self,
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [hB.eval_zero_ae_eq_zero,
    hB.localItoIntegral_const_indist (.of_forall hcB)
      (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] (fun _ : Ω ↦ (1 : ℝ)))]
    with ω hB0 hB1 t
  have h1 : hB.localItoIntegral 1 t ω = B t ω := by
    change hB.localItoIntegral (fun _ _ ↦ (1 : ℝ)) t ω = B t ω
    have h1' : hB.localItoIntegral (fun _ _ ↦ (1 : ℝ)) t ω = 1 * (B t ω - B 0 ω) := hB1 t
    simpa [hB0] using h1'
  have hsde := (solvesPathwiseAdditiveSDE_weakMeanRevPath hα hβ0 hβ1 (hcB ω)).eq_at t
  have hint : ∫ s in Ioc 0 t, weakMeanRevDrift α β (X s ω) ∂nnvolume =
      ∫ s in (0 : ℝ)..(t : ℝ), weakMeanRevDrift α β (X s.toNNReal ω) := by
    rw [nnvolume_def, ← timeMeasure_def, TauCeti.Probability.integral_timeMeasure_eq_setIntegral,
      ← intervalIntegral.integral_of_le t.coe_nonneg]
  rw [weakMeanRevFactor_zero hα hβ0 hβ1 hcB ω, h1, hint]
  simpa [X, weakMeanRevFactor, hB0] using hsde

end FilteredModel

end Papers.arxiv_2610_08631
