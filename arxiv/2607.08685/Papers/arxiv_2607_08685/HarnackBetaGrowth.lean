module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunyi (Mark) Ma, "A Short Proof of Optimal
   Regularity for minimizers of the Alt-Phillips Problem", arXiv:2607.08685,
   https://arxiv.org/abs/2607.08685. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FreeBoundary.Rescaling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2607_08685.Defs
public import TauCeti.Geometry.Manifold.Instances.OpenBall.Basic
public import TauCeti.Geometry.Manifold.Instances.OpenBall.Diffeomorph
public import TauCeti.MeasureTheory.Function.PreciseRepresentative

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2607_08685.Dichotomy
import Papers.arxiv_2607_08685.HolderRegularity
import Papers.arxiv_2607_08685.StayingAwayFromZero
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Harnack Inequality and $\beta$-Growth Rate for Alt--Phillips Minimizers

Formalizes Proposition `prop:Harnack_and_beta_growth` from Section 3 of
`main.tex` (`arXiv:2607.08685`) under standard Lean axioms.

For any dimension $d \ge 1$ and exponent $\gamma \in (0, 1)$ with $\beta = \frac{2}{2 - \gamma}$,
there exist universal constants $c_H \in (0, 1)$, $C_H \ge 1$, and $\eta_H \in (0, 1/2)$ depending
only on $d$ and $\gamma$ such that every nonnegative local minimizer $u \in W^{1,2}(B_1)$ of
$\mathcal{J}^\gamma_\lambda$ ($\lambda \in [0, 1]$) satisfying $\fint_{B_1} u^2 \le 1$ obeys
either the interior Harnack inequality
$$c_H u^*(0) \le u^*(x) \le C_H u^*(0) \qquad
  \text{for all } \|x\| \le \eta_H u^*(0)^{1/\beta}$$
when $u^*(0) > 0$, or the $\beta$-growth decay estimate
$$\left(\fint_{B_r} u^2\right)^{1/2} \le C_H r^\beta \qquad \text{for all } 0 < r < 1/2$$
when $u^*(0) = 0$, where $u^*$ denotes the precise representative of $u$.

## Main declarations

All public declarations are in `Papers.arxiv_2607_08685`:

* `harnack_and_beta_growth_lambda`: the $\lambda$-parameterized Harnack inequality and
  $\beta$-growth dichotomy for $\lambda \in [0, 1]$.
* `harnack_and_beta_growth`: the Alt--Phillips minimizer specialization ($\lambda = 1$).

## Source correspondence

Corresponds to Proposition `prop:Harnack_and_beta_growth` in Section 3 of
`main.tex` (`arXiv:2607.08685`).

-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.MeasureTheory TauCeti.PDE PDE
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

namespace Papers.arxiv_2607_08685

/-! ### Dyadic rescaling and ball average comparison helpers -/

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

section DyadicRescalingHelpers

private lemma dyadicRadius_pos (k : ℕ) : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity

private lemma dyadicRadius_le_one (k : ℕ) : (1 / 2 : ℝ) ^ k ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private lemma dyadicRadius_ball_cond (d k : ℕ) :
    dist (0 : Euc d) 0 + (1 / 2 : ℝ) ^ k ≤ 1 := by
  simpa only [dist_self, zero_add] using dyadicRadius_le_one k

private lemma rescaled_unitBall_nonneg_ae {d : ℕ}
    {u : W1p volume (unitBallOpens (Euc d)) 2}
    (hu_nonneg : ∀ᵐ x ∂volume.restrict (unitBallOpens (Euc d)), 0 ≤ W1p.value u x)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hball : dist (0 : Euc d) 0 + r ≤ 1)
    {σ : ℝ} (hσ : 0 ≤ σ) :
    ∀ᵐ y ∂volume.restrict (unitBallOpens (Euc d)),
      0 ≤ W1p.value (rescaledUnitBallW1p u 0 r hr hball σ 0) y := by
  have hsub : Metric.ball ((0 : Euc d) + r • 0) (r * 1) ⊆
      (unitBallOpens (Euc d) : Set (Euc d)) := by
    rw [smul_zero, add_zero, mul_one, coe_unitBallOpens]
    exact Metric.ball_subset_ball hr1
  have hmax : (W1p.value u : Euc d → ℝ) =ᵐ[
      volume.restrict (Metric.ball ((0 : Euc d) + r • 0) (r * 1))]
      fun x => max (W1p.value u x) 0 :=
    (ae_restrict_of_ae_restrict_of_subset hsub hu_nonneg).mono fun x hx => (max_eq_left hx).symm
  have hpull := ae_restrict_ball_add_smul (0 : Euc d) 0 hr 1 hmax
  rw [← coe_unitBallOpens (Euc d)] at hpull
  filter_upwards [value_rescaledUnitBallW1p_ae u 0 hr hball σ 0, hpull] with y hy_val hy_max
  rw [hy_val, sub_zero, hy_max]
  exact mul_nonneg hσ (le_max_right _ _)

private lemma sqrt_setAverage_ball_rescaledUnitBall_eq {d : ℕ}
    (u : W1p volume (unitBallOpens (Euc d)) 2)
    {r : ℝ} (hr : 0 < r) (hball : dist (0 : Euc d) 0 + r ≤ 1)
    {σ : ℝ} (hσ : 0 ≤ σ) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    Real.sqrt (⨍ y in Metric.ball (0 : Euc d) s,
      (W1p.value (rescaledUnitBallW1p u 0 r hr hball σ 0) y) ^ 2 ∂volume) =
      σ * Real.sqrt (⨍ x in Metric.ball (0 : Euc d) (r * s),
        (W1p.value u x) ^ 2 ∂volume) := by
  have hsub : Metric.ball (0 : Euc d) s ⊆ (unitBallOpens (Euc d) : Set (Euc d)) := by
    rw [coe_unitBallOpens]
    exact Metric.ball_subset_ball hs1
  have hae : (fun y => (W1p.value (rescaledUnitBallW1p u 0 r hr hball σ 0) y) ^ 2) =ᵐ[
      volume.restrict (Metric.ball (0 : Euc d) s)]
      fun y => σ ^ 2 * (W1p.value u (0 + r • y)) ^ 2 := by
    refine (ae_restrict_of_ae_restrict_of_subset hsub
      (value_rescaledUnitBallW1p_ae u 0 hr hball σ 0)).mono fun y hy => ?_
    dsimp only at hy ⊢
    rw [hy, sub_zero, mul_pow]
  rw [average_congr hae]
  simp_rw [← smul_eq_mul (a := σ ^ 2)]
  rw [average_const_smul, smul_eq_mul,
    setAverage_ball_add_smul 0 0 hr hs0 (fun x => (W1p.value u x) ^ 2),
    smul_zero, add_zero, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ]

private lemma rpow_neg_mul_sqrt_setAverage_ball_le {d : ℕ}
    (u : W1p volume (unitBallOpens (Euc d)) 2) (β : ℝ) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hR1 : R ≤ 1) :
    r ^ (-β) * Real.sqrt (⨍ x in Metric.ball (0 : Euc d) r,
      (W1p.value u x) ^ 2 ∂volume) ≤
      (R / r) ^ (β + (d : ℝ) / 2) *
        (R ^ (-β) * Real.sqrt (⨍ x in Metric.ball (0 : Euc d) R,
          (W1p.value u x) ^ 2 ∂volume)) := by
  have hR : 0 < R := hr.trans_le hrR
  set V₁ : ℝ := volume.real (Metric.ball (0 : Euc d) 1)
  have hV₁_pos : 0 < V₁ := measureReal_ball_pos volume 0 one_pos
  have hVr : volume.real (Metric.ball (0 : Euc d) r) = r ^ d * V₁ := by
    dsimp only [V₁]
    rw [Measure.addHaar_real_ball_of_pos volume (0 : Euc d) hr, finrank_euclideanSpace_fin]
  have hVR : volume.real (Metric.ball (0 : Euc d) R) = R ^ d * V₁ := by
    dsimp only [V₁]
    rw [Measure.addHaar_real_ball_of_pos volume (0 : Euc d) hR, finrank_euclideanSpace_fin]
  have hint_R : IntegrableOn (fun x => (W1p.value u x) ^ 2)
      (Metric.ball (0 : Euc d) R) volume :=
    (by simpa only [coe_unitBallOpens] using Lp.memLp (W1p.value u) :
      MemLp (W1p.value u) 2 (volume.restrict (Metric.ball 0 1))).integrable_sq.mono_measure
      (Measure.restrict_mono (Metric.ball_subset_ball hR1) le_rfl)
  have hint_le : ∫ x in Metric.ball (0 : Euc d) r, (W1p.value u x) ^ 2 ≤
      ∫ x in Metric.ball (0 : Euc d) R, (W1p.value u x) ^ 2 :=
    setIntegral_mono_set hint_R (ae_of_all _ fun _ => sq_nonneg _)
      (Metric.ball_subset_ball hrR).eventuallySubset
  have havg_le : ⨍ x in Metric.ball (0 : Euc d) r, (W1p.value u x) ^ 2 ∂volume ≤
      ((R / r) ^ ((d : ℝ) / 2)) ^ 2 *
        ⨍ x in Metric.ball (0 : Euc d) R, (W1p.value u x) ^ 2 ∂volume := by
    have h2d : ((R / r) ^ ((d : ℝ) / 2)) ^ 2 = (R / r) ^ d := by
      rw [← Real.rpow_two, ← Real.rpow_mul (div_nonneg hR.le hr.le)]
      have hexp : ((d : ℝ) / 2) * 2 = d := by ring
      rw [hexp, Real.rpow_natCast]
    rw [h2d, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hVr, hVR]
    calc (r ^ d * V₁)⁻¹ * ∫ x in Metric.ball (0 : Euc d) r, (W1p.value u x) ^ 2
        ≤ (r ^ d * V₁)⁻¹ * ∫ x in Metric.ball (0 : Euc d) R, (W1p.value u x) ^ 2 := by gcongr
      _ = (R / r) ^ d * ((R ^ d * V₁)⁻¹ *
            ∫ x in Metric.ball (0 : Euc d) R, (W1p.value u x) ^ 2) := by
          rw [div_pow]; field_simp [hV₁_pos.ne', (pow_pos hr d).ne', (pow_pos hR d).ne']
  have hsqrt_le := (Real.sqrt_le_sqrt havg_le).trans_eq (by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.rpow_nonneg (div_nonneg hR.le hr.le) _)])
  have hrpow_eq : r ^ (-β) * (R / r) ^ ((d : ℝ) / 2) =
      (R / r) ^ (β + (d : ℝ) / 2) * R ^ (-β) := by
    have hsplit : r ^ (-β) = (R / r) ^ β * R ^ (-β) := by
      rw [Real.div_rpow hR.le hr.le, Real.rpow_neg hr.le, Real.rpow_neg hR.le]
      field_simp [(Real.rpow_pos_of_pos hr β).ne', (Real.rpow_pos_of_pos hR β).ne']
    rw [hsplit, Real.rpow_add (div_pos hR hr)]; ring
  calc r ^ (-β) * Real.sqrt (⨍ x in Metric.ball (0 : Euc d) r, (W1p.value u x) ^ 2 ∂volume)
      ≤ r ^ (-β) * ((R / r) ^ ((d : ℝ) / 2) *
          Real.sqrt (⨍ x in Metric.ball (0 : Euc d) R, (W1p.value u x) ^ 2 ∂volume)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (Real.rpow_nonneg hr.le _)
    _ = (R / r) ^ (β + (d : ℝ) / 2) *
          (R ^ (-β) * Real.sqrt (⨍ x in Metric.ball (0 : Euc d) R,
            (W1p.value u x) ^ 2 ∂volume)) := by
        rw [← mul_assoc, hrpow_eq, mul_assoc]

end DyadicRescalingHelpers

/-! ### $\beta$-growth interpolation and vanishing at the origin -/

section BetaGrowthAndContinuityHelpers

private lemma exists_dyadic_bracket {r : ℝ} (hr0 : 0 < r) (hr_half : r < 1 / 2) :
    ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) < r ∧ r ≤ (1 / 2 : ℝ) ^ k := by
  classical
  have hex : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < r := exists_pow_lt_of_lt_one hr0 (by norm_num)
  set n : ℕ := Nat.find hex
  have hn_spec : (1 / 2 : ℝ) ^ n < r := Nat.find_spec hex
  have hn_ne : n ≠ 0 := by
    intro h0; rw [h0, pow_zero] at hn_spec; linarith only [hr_half, hn_spec]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
  have hk_lt : k < n := by rw [hk]; exact Nat.lt_succ_self k
  refine ⟨k, ?_, not_lt.1 (Nat.find_min hex hk_lt)⟩
  rwa [← Nat.succ_eq_add_one, ← hk]

private lemma tendsto_setAverage_closedBall_of_continuousOn_unitBall {d : ℕ}
    (u : W1p volume (unitBallOpens (Euc d)) 2) {uStar : Euc d → ℝ}
    (hcont : ContinuousOn uStar (Metric.ball (0 : Euc d) 1))
    (hae : (W1p.value u : Euc d → ℝ)
      =ᵐ[volume.restrict (Metric.ball (0 : Euc d) 1)] uStar) :
    Tendsto (fun r => ⨍ x in Metric.closedBall (0 : Euc d) r,
      W1p.value u x ∂volume) (𝓝[>] 0) (𝓝 (uStar 0)) := by
  have hV : Metric.ball (0 : Euc d) 1 ∈ 𝓝 (0 : Euc d) :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos)
  have hf : IntegrableAtFilter (W1p.value u) (𝓝 (0 : Euc d)) volume :=
    W1p.integrableAtFilter_value_of_mem u
      (by rw [coe_unitBallOpens]; exact Metric.mem_ball_self one_pos)
  have hg : ContinuousAt uStar 0 := hcont.continuousAt hV
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_ball.mem_iff.1
    (inter_mem hV (hg.preimage_mem_nhds (Metric.closedBall_mem_nhds (uStar 0) (half_pos hε))))
  have hfg : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : Euc d) δ),
      W1p.value u y ∈ Metric.closedBall (uStar 0) (ε / 2) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ hy => (hsub hy).1) hae,
      self_mem_ae_restrict measurableSet_ball] with y hy hyδ
    exact hy ▸ (hsub hyδ).2
  filter_upwards [eventually_setAverage_closedBall_mem (convex_closedBall _ _)
    Metric.isClosed_closedBall hδ hf hfg] with r hr
  exact (Metric.mem_closedBall.1 hr).trans_lt (half_lt_self hε)

private lemma preciseRepresentative_origin_eq_zero_of_beta_growth {d : ℕ}
    (u : W1p volume (unitBallOpens (Euc d)) 2) {β CH : ℝ} (hβ : 0 < β)
    (hcont : ContinuousOn (preciseRepresentative volume (W1p.value u))
      (Metric.ball (0 : Euc d) 1))
    (hae : (W1p.value u : Euc d → ℝ)
      =ᵐ[volume.restrict (Metric.ball (0 : Euc d) 1)]
      preciseRepresentative volume (W1p.value u))
    (hgrowth : ∀ r : ℝ, 0 < r → r < 1 / 2 →
      Real.sqrt (⨍ x in Metric.ball (0 : Euc d) r,
        (W1p.value u x) ^ 2 ∂volume) ≤ CH * r ^ β) :
    preciseRepresentative volume (W1p.value u) 0 = 0 := by
  have hlim1 := tendsto_setAverage_closedBall_of_continuousOn_unitBall u hcont hae
  have hlim_zero : Tendsto (fun r : ℝ => CH * r ^ β) (𝓝[>] 0) (𝓝 0) := by
    have hcont_pow : Continuous fun r : ℝ => CH * r ^ β :=
      continuous_const.mul (Real.continuous_rpow_const hβ.le)
    simpa [Real.zero_rpow hβ.ne'] using
      hcont_pow.continuousWithinAt.tendsto (x := 0) (s := Set.Ioi 0)
  have hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖(⨍ x in Metric.closedBall (0 : Euc d) r, W1p.value u x ∂volume) - 0‖ ≤
        CH * r ^ β := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
    have hr0 : 0 < r := hr.1
    have hr_half : r < 1 / 2 := hr.2
    have hcb_eq_b : ⨍ x in Metric.closedBall (0 : Euc d) r,
        W1p.value u x ∂volume =
        ⨍ x in Metric.ball (0 : Euc d) r, W1p.value u x ∂volume := by
      have hae_set := Measure.addHaar_closedBall_ae_eq_ball_of_ne_zero volume
        (0 : Euc d) r hr0.ne'
      rw [setAverage_eq, setAverage_eq, Measure.restrict_congr_set hae_set,
        measureReal_congr hae_set]
    rw [sub_zero, hcb_eq_b, Real.norm_eq_abs]
    have hsub1 : Metric.ball (0 : Euc d) r ⊆ Metric.ball 0 1 :=
      Metric.ball_subset_ball (hr_half.le.trans (by norm_num))
    have hu_mem : MemLp (W1p.value u) 2 (volume.restrict (Metric.ball 0 1)) := by
      simpa only [coe_unitBallOpens] using Lp.memLp (W1p.value u)
    have hint1 : IntegrableOn (W1p.value u) (Metric.ball 0 r) volume :=
      MeasureTheory.MemLp.integrableOn_of_subset hu_mem one_le_two hsub1 measure_ball_lt_top.ne
    have hint2 : IntegrableOn (fun x => ‖W1p.value u x‖ ^ 2) (Metric.ball 0 r) volume := by
      simpa only [sub_zero, Real.norm_eq_abs, sq_abs] using
        MeasureTheory.MemLp.integrableOn_norm_sub_sq_of_subset
          hu_mem hsub1 measure_ball_lt_top.ne (0 : ℝ)
    have hcs := sq_setAverage_norm_le_setAverage_norm_sq
      (measure_ball_pos volume (0 : Euc d) hr0).ne'
      measure_ball_lt_top.ne hint1 hint2
    simp only [Real.norm_eq_abs, sq_abs] at hcs
    have havg_abs : |⨍ x in Metric.ball (0 : Euc d) r, W1p.value u x ∂volume| ≤
        ⨍ x in Metric.ball (0 : Euc d) r, |W1p.value u x| ∂volume := by
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, abs_mul,
        abs_of_nonneg (inv_nonneg.2 measureReal_nonneg)]
      have hni : |∫ x in Metric.ball (0 : Euc d) r, W1p.value u x ∂volume| ≤
          ∫ x in Metric.ball (0 : Euc d) r, |W1p.value u x| ∂volume := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun x => W1p.value u x)
      exact mul_le_mul_of_nonneg_left hni (inv_nonneg.2 measureReal_nonneg)
    have hsq_le : |⨍ x in Metric.ball (0 : Euc d) r, W1p.value u x ∂volume| ^ 2 ≤
        ⨍ x in Metric.ball (0 : Euc d) r, (W1p.value u x) ^ 2 ∂volume :=
      (pow_le_pow_left₀ (abs_nonneg _) havg_abs 2).trans hcs
    exact (Real.le_sqrt_of_sq_le hsq_le).trans (hgrowth r hr0 hr_half)
  have hlim2 : Tendsto (fun r => ⨍ x in Metric.closedBall (0 : Euc d) r,
      W1p.value u x ∂volume) (𝓝[>] 0) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero'
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) hbound hlim_zero)
  exact tendsto_nhds_unique hlim1 hlim2

end BetaGrowthAndContinuityHelpers

/-! ### Stopping-time rescaling and Harnack comparison helpers -/

section StoppingRescaleHelpers

private lemma stopping_rescaled_potential_bound {γ lam η a : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (ha : 1 ≤ a) (z : ℝ) :
    0 ≤ lam * η ^ 2 * a ^ (γ - 1) * (max z 0) ^ γ ∧
      lam * η ^ 2 * a ^ (γ - 1) * (max z 0) ^ γ ≤ 1 * (1 + z ^ 2) := by
  have ha_pos : 0 < a := by linarith only [ha]
  have hη_sq_nonneg : 0 ≤ η ^ 2 := sq_nonneg η
  have hη_sq_le : η ^ 2 ≤ 1 := by nlinarith only [hη0, hη1]
  have ha_rpow_nonneg : 0 ≤ a ^ (γ - 1) := Real.rpow_nonneg ha_pos.le _
  have ha_rpow_le : a ^ (γ - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ha (by linarith only [hγ1])
  have hpos_rpow : 0 ≤ (max z 0) ^ γ := Real.rpow_nonneg (le_max_right z 0) γ
  have hcoeff_nonneg : 0 ≤ lam * η ^ 2 * a ^ (γ - 1) :=
    mul_nonneg (mul_nonneg hlam.1 hη_sq_nonneg) ha_rpow_nonneg
  refine ⟨mul_nonneg hcoeff_nonneg hpos_rpow, ?_⟩
  have hlam_η : lam * η ^ 2 ≤ 1 := by nlinarith only [hlam.1, hlam.2, hη_sq_nonneg, hη_sq_le]
  have hcoeff_le : lam * η ^ 2 * a ^ (γ - 1) ≤ 1 := by
    nlinarith only [hlam.1, hη_sq_nonneg, hlam_η, ha_rpow_nonneg, ha_rpow_le]
  have h1 : lam * η ^ 2 * a ^ (γ - 1) * (max z 0) ^ γ ≤ (max z 0) ^ γ := by
    nlinarith only [hcoeff_nonneg, hcoeff_le, hpos_rpow]
  have h2 : (max z 0) ^ γ ≤ 1 + z ^ 2 := by
    simpa [altPhillipsPotential_apply] using
      altPhillipsPotential_le_one_add_sq hγ0 hγ1 (0 : Euc 1) z
  linarith only [h1, h2]

private lemma isPerturbedDirichletMinimizer_stopping_rescaled {d : ℕ}
    {γ lam η a : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hη : 0 < η) (hball_η : dist (0 : Euc d) 0 + η ≤ 1) (ha : 0 < a)
    {u_k : W1p volume (unitBallOpens (Euc d)) 2}
    (hu_k_min : IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ) lam
      (unitBallOpens (Euc d)) u_k) :
    IsPerturbedDirichletMinimizer
      (fun _ z => lam * η ^ 2 * a ^ (γ - 1) * (max z 0) ^ γ) a⁻¹ (unitBallOpens (Euc d))
      (rescaledUnitBallW1p u_k 0 η hη hball_η a⁻¹ 0) := by
  have hres := isPerturbedDirichletMinimizer_altPhillipsPotential_rescaled
    hγ0 hγ1 hu_k_min hη hball_η (inv_pos.2 ha)
  have hexp : (a⁻¹) ^ (2 - γ) = a⁻¹ * a ^ (γ - 1) := by
    rw [Real.inv_rpow ha.le, ← Real.rpow_neg ha.le,
      show -(2 - γ) = (-1 : ℝ) + (γ - 1) by ring, Real.rpow_add ha,
      show (-1 : ℝ) = -(1 : ℝ) by norm_num, Real.rpow_neg ha.le, Real.rpow_one]
  let F₁ : Euc d → ℝ → ℝ :=
    fun _ z => lam * η ^ 2 * a ^ (γ - 1) * (max z 0) ^ γ
  have heq_energy : ∀ v : W1p volume (unitBallOpens (Euc d)) 2,
      perturbedDirichletEnergy (altPhillipsPotential γ) ((a⁻¹) ^ (2 - γ) * η ^ 2 * lam)
        (unitBallOpens (Euc d)) v =
      perturbedDirichletEnergy F₁ a⁻¹ (unitBallOpens (Euc d)) v := by
    intro v
    rw [perturbedDirichletEnergy_def, perturbedDirichletEnergy_def]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [F₁]
    rw [altPhillipsPotential_apply, hexp]
    ring
  rw [isPerturbedDirichletMinimizer_def] at hres ⊢
  intro v hv
  rw [← heq_energy, ← heq_energy]
  exact hres v hv

private lemma setAverage_stopping_rescaled_sub_sq_le {d : ℕ}
    (u_k : W1p volume (unitBallOpens (Euc d)) 2)
    {η : ℝ} (hη0 : 0 < η) (hball_η : dist (0 : Euc d) 0 + η ≤ 1)
    {a m εStar : ℝ} (ha : 0 < a)
    (hm_avg : Real.sqrt (⨍ x in Metric.ball (0 : Euc d) η,
      (W1p.value u_k x - m) ^ 2 ∂volume) ≤ εStar * a) :
    Real.sqrt (⨍ y in Metric.ball (0 : Euc d) 1,
      (W1p.value (rescaledUnitBallW1p u_k 0 η hη0 hball_η a⁻¹ 0) y - m / a) ^ 2 ∂volume) ≤
      εStar := by
  set ũ_k := rescaledUnitBallW1p u_k 0 η hη0 hball_η a⁻¹ 0
  have hae : (fun y => (W1p.value ũ_k y - m / a) ^ 2) =ᵐ[
      volume.restrict (Metric.ball (0 : Euc d) 1)]
      fun y => (a⁻¹) ^ 2 * (W1p.value u_k (0 + η • y) - m) ^ 2 := by
    have hval : (W1p.value ũ_k : Euc d → ℝ) =ᵐ[
        volume.restrict (Metric.ball 0 1)]
        fun y => a⁻¹ * (W1p.value u_k (0 + η • y) - 0) := by
      simpa only [coe_unitBallOpens] using
        value_rescaledUnitBallW1p_ae u_k 0 hη0 hball_η a⁻¹ 0
    refine hval.mono fun y hy => ?_
    dsimp only at hy ⊢
    rw [hy, sub_zero]
    have hmul : a⁻¹ * W1p.value u_k (0 + η • y) - m / a =
        a⁻¹ * (W1p.value u_k (0 + η • y) - m) := by field_simp [ha.ne']
    rw [hmul, mul_pow]
  rw [average_congr hae]
  simp_rw [← smul_eq_mul (a := (a⁻¹) ^ 2)]
  rw [average_const_smul, smul_eq_mul,
    setAverage_ball_add_smul 0 0 hη0 one_pos (fun x => (W1p.value u_k x - m) ^ 2),
    smul_zero, add_zero, mul_one, Real.sqrt_mul (sq_nonneg a⁻¹),
    Real.sqrt_sq (inv_nonneg.2 ha.le)]
  calc a⁻¹ * Real.sqrt (⨍ x in Metric.ball (0 : Euc d) η,
        (W1p.value u_k x - m) ^ 2 ∂volume)
      ≤ a⁻¹ * (εStar * a) := mul_le_mul_of_nonneg_left hm_avg (inv_nonneg.2 ha.le)
    _ = εStar := by field_simp [ha.ne']

private lemma harnack_on_eta_half_rk_ball {d : ℕ}
    (u : W1p volume (unitBallOpens (Euc d)) 2)
    {r_k : ℝ} (hr_k : 0 < r_k) (hball_k : dist (0 : Euc d) 0 + r_k ≤ 1)
    {β : ℝ} {η : ℝ} (hη0 : 0 < η) (hη_half : η < 1 / 2)
    (hball_η : dist (0 : Euc d) 0 + η ≤ 1)
    {a_k c₀ C₀ : ℝ} (ha_k : 0 < a_k)
    (hũ_cont : ContinuousOn
      (preciseRepresentative volume
        (W1p.value (rescaledUnitBallW1p
          (rescaledUnitBallW1p u 0 r_k hr_k hball_k (r_k ^ (-β)) 0)
          0 η hη0 hball_η a_k⁻¹ 0)))
      (Metric.ball (0 : Euc d) (1 / 2)))
    (hũ_bds : ∀ y ∈ Metric.ball (0 : Euc d) (1 / 2),
      (1 / 4 : ℝ) * c₀ ≤
        preciseRepresentative volume
          (W1p.value (rescaledUnitBallW1p
            (rescaledUnitBallW1p u 0 r_k hr_k hball_k (r_k ^ (-β)) 0)
            0 η hη0 hball_η a_k⁻¹ 0)) y ∧
      preciseRepresentative volume
        (W1p.value (rescaledUnitBallW1p
          (rescaledUnitBallW1p u 0 r_k hr_k hball_k (r_k ^ (-β)) 0)
          0 η hη0 hball_η a_k⁻¹ 0)) y ≤ 4 * C₀) :
    ∀ x : Euc d, ‖x‖ < (η / 2) * r_k →
      (1 / 4 : ℝ) * c₀ * (r_k ^ β * a_k) ≤ preciseRepresentative volume (W1p.value u) x ∧
        preciseRepresentative volume (W1p.value u) x ≤ 4 * C₀ * (r_k ^ β * a_k) := by
  set u_k := rescaledUnitBallW1p u 0 r_k hr_k hball_k (r_k ^ (-β)) 0
  set ũ_k := rescaledUnitBallW1p u_k 0 η hη0 hball_η a_k⁻¹ 0
  set uStar := preciseRepresentative volume (W1p.value u)
  set u_kStar := preciseRepresentative volume (W1p.value u_k)
  set ũ_kStar := preciseRepresentative volume (W1p.value ũ_k)
  have hu_k_eq : ∀ y ∈ Metric.ball (0 : Euc d) (1 / 2),
      u_kStar (η • y) = a_k * ũ_kStar y := by
    intro y hy
    have hrec := (preciseRepresentative_rescaledUnitBallW1p_eq_of_continuousOn
      (inv_ne_zero ha_k.ne') (by norm_num : (1 / 2 : ℝ) ≤ 1) hũ_cont hy).2
    simpa only [u_kStar, ũ_kStar, ũ_k, zero_add, inv_inv, add_zero] using hrec
  have hu_k_cont : ContinuousOn u_kStar (Metric.ball (0 : Euc d) (η / 2)) := by
    have hmaps : MapsTo (fun z : Euc d => η⁻¹ • z)
        (Metric.ball (0 : Euc d) (η / 2))
        (Metric.ball (0 : Euc d) (1 / 2)) := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hη0.le), inv_mul_lt_iff₀ hη0]
      linarith only [hz]
    have hcont_aff : ContinuousOn (fun z : Euc d => a_k * ũ_kStar (η⁻¹ • z))
        (Metric.ball (0 : Euc d) (η / 2)) :=
      continuousOn_const.mul (hũ_cont.comp (continuous_id.const_smul η⁻¹).continuousOn hmaps)
    refine hcont_aff.congr fun z hz => ?_
    have h1 := hu_k_eq (η⁻¹ • z) (hmaps hz)
    dsimp only [u_kStar, ũ_kStar] at h1 ⊢
    rw [smul_inv_smul₀ hη0.ne'] at h1
    exact h1
  have hη_half_le : η / 2 ≤ 1 := by linarith only [hη_half]
  have hr_k_pow_ne : r_k ^ (-β) ≠ 0 := (Real.rpow_pos_of_pos hr_k _).ne'
  have hu_eq : ∀ z ∈ Metric.ball (0 : Euc d) (η / 2),
      uStar (r_k • z) = r_k ^ β * u_kStar z := by
    intro z hz
    have hrec := (preciseRepresentative_rescaledUnitBallW1p_eq_of_continuousOn
      hr_k_pow_ne hη_half_le hu_k_cont hz).2
    change uStar (0 + r_k • z) = (r_k ^ (-β))⁻¹ * u_kStar z + 0 at hrec
    rw [zero_add, add_zero, Real.rpow_neg hr_k.le, inv_inv] at hrec
    exact hrec
  intro x hx
  set z : Euc d := r_k⁻¹ • x
  set y : Euc d := η⁻¹ • z
  have hz_mem : z ∈ Metric.ball (0 : Euc d) (η / 2) := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_k.le),
      inv_mul_lt_iff₀ hr_k, mul_comm r_k (η / 2)]
    exact hx
  have hy_mem : y ∈ Metric.ball (0 : Euc d) (1 / 2) := by
    rw [Metric.mem_ball, dist_zero_right] at hz_mem ⊢
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hη0.le), inv_mul_lt_iff₀ hη0]
    linarith only [hz_mem]
  have huStar_x : uStar x = (r_k ^ β * a_k) * ũ_kStar y := by
    calc uStar x = uStar (r_k • z) := by rw [smul_inv_smul₀ hr_k.ne']
      _ = r_k ^ β * u_kStar z := hu_eq z hz_mem
      _ = r_k ^ β * u_kStar (η • y) := by rw [smul_inv_smul₀ hη0.ne']
      _ = r_k ^ β * (a_k * ũ_kStar y) := by rw [hu_k_eq y hy_mem]
      _ = (r_k ^ β * a_k) * ũ_kStar y := by ring
  obtain ⟨hlow, hhigh⟩ := hũ_bds y hy_mem
  have hscale_pos : 0 < r_k ^ β * a_k := mul_pos (Real.rpow_pos_of_pos hr_k β) ha_k
  rw [huStar_x]
  exact ⟨by nlinarith only [hlow, hscale_pos], by nlinarith only [hhigh, hscale_pos]⟩

private lemma dyadic_beta_growth_of_seq_bound {d : ℕ} (hd : 0 < d) {γ lam : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {u : W1p volume (unitBallOpens (Euc d)) 2}
    (hu_min : IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ) lam
      (unitBallOpens (Euc d)) u)
    {Cbar M_stop CH : ℝ} (hCH : Cbar * M_stop ≤ CH)
    (hCbar : Cbar = (2 : ℝ) ^ (altPhillipsExponent γ + (d : ℝ) / 2))
    (ha_le : ∀ k : ℕ, ((1 / 2 : ℝ) ^ k) ^ (-altPhillipsExponent γ) *
      Real.sqrt (⨍ x in Metric.ball (0 : Euc d) ((1 / 2 : ℝ) ^ k),
        (W1p.value u x) ^ 2 ∂volume) ≤ M_stop) :
    preciseRepresentative volume (W1p.value u) 0 = 0 ∧
      ∀ r : ℝ, 0 < r → r < 1 / 2 →
        Real.sqrt (⨍ x in Metric.ball (0 : Euc d) r,
          (W1p.value u x) ^ 2 ∂volume) ≤ CH * r ^ altPhillipsExponent γ := by
  set β : ℝ := altPhillipsExponent γ
  have hβ_pos : 0 < β := altPhillipsExponent_pos hγ1
  have hgrowth : ∀ r : ℝ, 0 < r → r < 1 / 2 →
      Real.sqrt (⨍ x in Metric.ball (0 : Euc d) r,
        (W1p.value u x) ^ 2 ∂volume) ≤ CH * r ^ β := by
    intro r hr0 hr_half
    obtain ⟨k, hk_low, hk_high⟩ := exists_dyadic_bracket hr0 hr_half
    have hbd := rpow_neg_mul_sqrt_setAverage_ball_le u β hr0 hk_high (dyadicRadius_le_one k)
    have hratio_le : (1 / 2 : ℝ) ^ k / r ≤ 2 := by
      rw [pow_succ] at hk_low; rw [div_le_iff₀ hr0]; linarith only [hk_low]
    have hpow_le : ((1 / 2 : ℝ) ^ k / r) ^ (β + (d : ℝ) / 2) ≤ Cbar := by
      rw [hCbar]
      exact Real.rpow_le_rpow (div_nonneg (dyadicRadius_pos k).le hr0.le) hratio_le (by positivity)
    have hCbar_nn : 0 ≤ Cbar := by rw [hCbar]; positivity
    have hscaled : r ^ (-β) * Real.sqrt (⨍ x in Metric.ball (0 : Euc d) r,
        (W1p.value u x) ^ 2 ∂volume) ≤ CH :=
      calc r ^ (-β) * Real.sqrt (⨍ x in Metric.ball (0 : Euc d) r,
            (W1p.value u x) ^ 2 ∂volume)
          ≤ ((1 / 2 : ℝ) ^ k / r) ^ (β + (d : ℝ) / 2) * (((1 / 2 : ℝ) ^ k) ^ (-β) *
              Real.sqrt (⨍ x in Metric.ball (0 : Euc d) ((1 / 2 : ℝ) ^ k),
                (W1p.value u x) ^ 2 ∂volume)) := hbd
        _ ≤ Cbar * M_stop := mul_le_mul hpow_le (ha_le k) (by positivity) hCbar_nn
        _ ≤ CH := hCH
    have hrβ_pos : 0 < r ^ β := Real.rpow_pos_of_pos hr0 β
    calc Real.sqrt (⨍ x in Metric.ball (0 : Euc d) r,
          (W1p.value u x) ^ 2 ∂volume)
        = r ^ β * (r ^ (-β) * Real.sqrt (⨍ x in Metric.ball (0 : Euc d) r,
            (W1p.value u x) ^ 2 ∂volume)) := by
          rw [← mul_assoc, Real.rpow_neg hr0.le, mul_inv_cancel₀ hrβ_pos.ne', one_mul]
      _ ≤ r ^ β * CH := mul_le_mul_of_nonneg_left hscaled hrβ_pos.le
      _ = CH * r ^ β := mul_comm _ _
  obtain ⟨_, _, hholder_u⟩ :=
    holder_cor_lambda hd hγ0 hγ1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨_, _, hcont, hae, _⟩ := hholder_u hlam hu_min
  exact ⟨preciseRepresentative_origin_eq_zero_of_beta_growth u hβ_pos hcont hae hgrowth, hgrowth⟩

private lemma harnack_of_ball_bounds {d : ℕ} {γ : ℝ} (hγ1 : γ < 1)
    {u : W1p volume (unitBallOpens (Euc d)) 2} {r_k a_k c₀ C₀ η M_stop cH CH ηH : ℝ}
    (hr_k_pos : 0 < r_k) (hr_k_le : r_k ≤ 1) (ha_k_M : a_k ≤ M_stop)
    (hc₀_pos : 0 < c₀) (hC₀_pos : 0 < C₀) (hη0 : 0 < η) (hη_half : η < 1 / 2)
    (hcH : cH = c₀ / (16 * C₀)) (hCH : 16 * C₀ / c₀ ≤ CH)
    (hηH : ηH ≤ (η / 4) * (4 * C₀ * M_stop) ^ (-1 / altPhillipsExponent γ))
    (hM_stop_pos : 0 < M_stop)
    (hball_est : ∀ x : Euc d, ‖x‖ < (η / 2) * r_k →
      (1 / 4 : ℝ) * c₀ * (r_k ^ altPhillipsExponent γ * a_k) ≤
        preciseRepresentative volume (W1p.value u) x ∧
      preciseRepresentative volume (W1p.value u) x ≤
        4 * C₀ * (r_k ^ altPhillipsExponent γ * a_k))
    (hS_pos : 0 < r_k ^ altPhillipsExponent γ * a_k) :
    let uStar := preciseRepresentative volume (W1p.value u)
    0 < uStar 0 ∧
      ∀ x : Euc d,
        ‖x‖ ≤ ηH * (uStar 0) ^ (1 / altPhillipsExponent γ) →
        x ∈ (unitBallOpens (Euc d) : Set (Euc d)) ∧
        cH * uStar 0 ≤ uStar x ∧ uStar x ≤ CH * uStar 0 := by
  set β : ℝ := altPhillipsExponent γ
  have hβ_pos : 0 < β := altPhillipsExponent_pos hγ1
  set K₀ : ℝ := 4 * C₀ * M_stop
  have hK₀_pos : 0 < K₀ := by positivity
  set S : ℝ := r_k ^ β * a_k
  have h0_mem : ‖(0 : Euc d)‖ < (η / 2) * r_k := by
    rw [norm_zero]; exact mul_pos (half_pos hη0) hr_k_pos
  obtain ⟨h0_low, h0_high⟩ := hball_est 0 h0_mem
  set uStar := preciseRepresentative volume (W1p.value u)
  have huStar0_pos : 0 < uStar 0 :=
    lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hc₀_pos) hS_pos) h0_low
  refine ⟨huStar0_pos, fun x hx => ?_⟩
  have huStar0_le_K : uStar 0 ≤ K₀ * r_k ^ β := by
    calc uStar 0 ≤ 4 * C₀ * (r_k ^ β * a_k) := h0_high
      _ ≤ 4 * C₀ * (r_k ^ β * M_stop) := by gcongr
      _ = K₀ * r_k ^ β := by dsimp only [K₀]; ring
  have huStar0_rpow : (uStar 0) ^ (1 / β) ≤ K₀ ^ (1 / β) * r_k := by
    calc (uStar 0) ^ (1 / β) ≤ (K₀ * r_k ^ β) ^ (1 / β) :=
          Real.rpow_le_rpow huStar0_pos.le huStar0_le_K (one_div_pos.2 hβ_pos).le
      _ = K₀ ^ (1 / β) * (r_k ^ β) ^ (1 / β) :=
          Real.mul_rpow hK₀_pos.le (Real.rpow_nonneg hr_k_pos.le _)
      _ = K₀ ^ (1 / β) * r_k := by
          rw [← Real.rpow_mul hr_k_pos.le, mul_one_div_cancel hβ_pos.ne', Real.rpow_one]
  have hx_eta_quarter : ‖x‖ ≤ (η / 4) * r_k := by
    have hrhs_nn : 0 ≤ (η / 4) * K₀ ^ (-1 / β) :=
      mul_nonneg (div_nonneg hη0.le (by norm_num)) (Real.rpow_nonneg hK₀_pos.le _)
    have hK₀_inv : K₀ ^ (-1 / β) * K₀ ^ (1 / β) = 1 := by
      rw [← Real.rpow_add hK₀_pos, neg_div, neg_add_cancel, Real.rpow_zero]
    calc ‖x‖ ≤ ηH * (uStar 0) ^ (1 / β) := hx
      _ ≤ ((η / 4) * K₀ ^ (-1 / β)) * (K₀ ^ (1 / β) * r_k) :=
          mul_le_mul hηH huStar0_rpow (Real.rpow_nonneg huStar0_pos.le _) hrhs_nn
      _ = (η / 4) * (K₀ ^ (-1 / β) * K₀ ^ (1 / β)) * r_k := by ring
      _ = (η / 4) * r_k := by rw [hK₀_inv, mul_one]
  have hx_eta_half : ‖x‖ < (η / 2) * r_k :=
    hx_eta_quarter.trans_lt (mul_lt_mul_of_pos_right (by linarith only [hη0]) hr_k_pos)
  have hx_unit : x ∈ (unitBallOpens (Euc d) : Set (Euc d)) := by
    rw [coe_unitBallOpens, Metric.mem_ball, dist_zero_right]
    have h1 : (η / 2) * r_k < (1 / 4 : ℝ) * 1 := by
      nlinarith only [hη0, hη_half, hr_k_pos, hr_k_le]
    linarith only [hx_eta_half, h1]
  obtain ⟨hx_low, hx_high⟩ := hball_est x hx_eta_half
  have hcH_pos : 0 < cH := by rw [hcH]; exact div_pos hc₀_pos (by positivity)
  refine ⟨hx_unit, ?_, ?_⟩
  · calc cH * uStar 0 ≤ cH * (4 * C₀ * S) := mul_le_mul_of_nonneg_left h0_high hcH_pos.le
      _ = (1 / 4 : ℝ) * c₀ * S := by rw [hcH]; field_simp [hC₀_pos.ne']; ring
      _ ≤ uStar x := hx_low
  · calc uStar x ≤ 4 * C₀ * S := hx_high
      _ = (16 * C₀ / c₀) * ((1 / 4 : ℝ) * c₀ * S) := by field_simp [hc₀_pos.ne']; ring
      _ ≤ (16 * C₀ / c₀) * uStar 0 :=
          mul_le_mul_of_nonneg_left h0_low (div_nonneg (by positivity) hc₀_pos.le)
      _ ≤ CH * uStar 0 := mul_le_mul_of_nonneg_right hCH huStar0_pos.le

end StoppingRescaleHelpers

/-! ### Main Harnack Inequality and $\beta$-Growth Theorems -/

/-- **Harnack inequality and $\beta$-growth rate for $\lambda$-Alt--Phillips minimizers
(`prop:Harnack_and_beta_growth` for $\lambda \in [0, 1]$).** For any dimension $d \ge 1$ and
exponent $\gamma \in (0, 1)$ with $\beta = \frac{2}{2 - \gamma}$, there exist universal constants
$c_H \in (0, 1)$, $C_H \ge 1$, and $\eta_H \in (0, 1/2)$ depending only on $d$ and $\gamma$ such
that any nonnegative local minimizer $u \in W^{1,2}(B_1)$ of
`perturbedDirichletEnergy (fun _ z => (max z 0) ^ γ) lam` on
`unitBallOpens (EuclideanSpace ℝ (Fin d))` with $\lambda \in [0, 1]$ and $\fint_{B_1} u^2 \le 1$
satisfies either $u^*(0) > 0$ and
$$c_H u^*(0) \le u^*(x) \le C_H u^*(0) \qquad
  \text{for all } \|x\| \le \eta_H u^*(0)^{1/\beta},$$
or $u^*(0) = 0$ and
$$\left(\fint_{B_r} u^2\right)^{1/2} \le C_H r^\beta \qquad \text{for all } 0 < r < 1/2,$$
where $u^* = \mathrm{preciseRepresentative}\,\mathrm{volume}\,(W^{1,2}.\mathrm{value}\,u)$. -/
theorem harnack_and_beta_growth_lambda {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ cH : ℝ, cH ∈ Set.Ioo 0 1 ∧ ∃ CH : ℝ, 1 ≤ CH ∧ ∃ ηH : ℝ, ηH ∈ Set.Ioo 0 (1 / 2) ∧
      ∀ {lam : ℝ}, lam ∈ Set.Icc (0 : ℝ) 1 →
      ∀ {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2},
        (∀ᵐ x ∂volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin d))),
          0 ≤ W1p.value u x) →
        (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
          (W1p.value u x) ^ 2 ∂volume) ≤ 1 →
        IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ) lam
          (unitBallOpens (EuclideanSpace ℝ (Fin d))) u →
        let uStar := preciseRepresentative volume (W1p.value u)
        (0 < uStar 0 ∧
          ∀ x : EuclideanSpace ℝ (Fin d),
            ‖x‖ ≤ ηH * (uStar 0) ^ (1 / altPhillipsExponent γ) →
            x ∈ (unitBallOpens (EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d))) ∧
            cH * uStar 0 ≤ uStar x ∧ uStar x ≤ CH * uStar 0) ∨
        (uStar 0 = 0 ∧
          ∀ r : ℝ, 0 < r → r < 1 / 2 →
            Real.sqrt (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
              (W1p.value u x) ^ 2 ∂volume) ≤ CH * r ^ altPhillipsExponent γ) := by
  classical
  set β : ℝ := altPhillipsExponent γ
  have hβ_pos : 0 < β := altPhillipsExponent_pos hγ1
  obtain ⟨C₀, hC₀, η_fn, hη_fn, c₀_fn, hc₀_fn, hdich⟩ :=
    dichotomy_argument_lambda hd hγ0 hγ1
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  set c₀ : ℝ := c₀_fn (1 / 2)
  have hc₀ : c₀ ∈ Set.Ioo 0 1 := hc₀_fn hhalf_pos le_rfl
  have hc₀_pos : 0 < c₀ := hc₀.1
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀
  obtain ⟨εStar, hεStar, δStar, hδStar, hstay⟩ :=
    staying_away_from_zero hd hc₀_pos hc₀.2.le hC₀ (le_rfl : (1 : ℝ) ≤ 1)
  set η : ℝ := η_fn εStar
  have hη : η ∈ Set.Ioo 0 (1 / 2) := hη_fn hεStar.1 hεStar.2
  obtain ⟨aStar, _, hdich_u⟩ := hdich hεStar.1 hεStar.2 hhalf_pos le_rfl
  set A : ℝ := max aStar (max δStar⁻¹ 1)
  have hA1 : 1 ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have haStar_A : aStar ≤ A := le_max_left _ _
  have hA_pos : 0 < A := by linarith only [hA1]
  have hA_inv_δStar : A⁻¹ ≤ δStar :=
    (inv_anti₀ (inv_pos.2 hδStar.1) ((le_max_left _ _).trans (le_max_right _ _))).trans_eq
      (inv_inv δStar)
  set Cbar : ℝ := (2 : ℝ) ^ (β + (d : ℝ) / 2)
  have hCbar_ge : 1 ≤ Cbar := Real.one_le_rpow (by norm_num) (by positivity)
  set M_stop : ℝ := Cbar * A + 1
  have hM_stop_ge : 1 ≤ M_stop := by nlinarith only [hCbar_ge, hA1]
  set cH : ℝ := c₀ / (16 * C₀)
  have hcH_lt : cH < 1 := by rw [div_lt_one (by positivity)]; linarith only [hc₀.2, hC₀]
  set CH : ℝ := max (Cbar * M_stop) (16 * C₀ / c₀)
  have hCH_ge : 1 ≤ CH := (by nlinarith only [hCbar_ge, hM_stop_ge] : 1 ≤ Cbar * M_stop).trans
    (le_max_left _ _)
  set ηH : ℝ := min (1 / 4) ((η / 4) * (4 * C₀ * M_stop) ^ (-1 / β))
  have hηH_pos : 0 < ηH := lt_min (by norm_num)
    (mul_pos (by linarith only [hη.1]) (Real.rpow_pos_of_pos (by positivity) _))
  refine ⟨cH, ⟨div_pos hc₀_pos (by positivity), hcH_lt⟩, CH, hCH_ge,
    ηH, ⟨hηH_pos, (min_le_left _ _).trans_lt (by norm_num)⟩,
    fun {lam} hlam {u} hu_nonneg hu_L2 hu_min => ?_⟩
  dsimp only
  let rSeq : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k
  let uSeq : ℕ → W1p volume (unitBallOpens (Euc d)) 2 := fun k =>
    rescaledUnitBallW1p u 0 (rSeq k) (dyadicRadius_pos k) (dyadicRadius_ball_cond d k)
      ((rSeq k) ^ (-β)) 0
  let aSeq : ℕ → ℝ := fun k => Real.sqrt
    (⨍ x in Metric.ball (0 : Euc d) 1, (W1p.value (uSeq k) x) ^ 2 ∂volume)
  have haSeq_eq : ∀ k : ℕ, aSeq k = (rSeq k) ^ (-β) *
      Real.sqrt (⨍ x in Metric.ball (0 : Euc d) (rSeq k),
        (W1p.value u x) ^ 2 ∂volume) := fun k => by
    simpa only [aSeq, uSeq, mul_one] using
      sqrt_setAverage_ball_rescaledUnitBall_eq u (dyadicRadius_pos k) (dyadicRadius_ball_cond d k)
        (Real.rpow_nonneg (dyadicRadius_pos k).le _) one_pos le_rfl
  have haSeq_zero : aSeq 0 ≤ 1 := by
    rw [haSeq_eq 0]; simp only [rSeq, pow_zero, Real.one_rpow, one_mul]
    exact (Real.sqrt_le_sqrt hu_L2).trans_eq Real.sqrt_one
  have haSeq_step : ∀ k : ℕ, aSeq (k + 1) ≤ Cbar * aSeq k := fun k => by
    rw [haSeq_eq (k + 1), haSeq_eq k]
    have hratio : rSeq k / rSeq (k + 1) = 2 := by
      dsimp only [rSeq]; rw [pow_succ]; field_simp [(dyadicRadius_pos k).ne']
    have hbd := rpow_neg_mul_sqrt_setAverage_ball_le u β (dyadicRadius_pos (k + 1))
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)) (dyadicRadius_le_one k)
    rwa [hratio] at hbd
  by_cases hAll : ∀ k : ℕ, aSeq k ≤ Cbar * A + (1 / 2 : ℝ) ^ k
  · refine Or.inr (dyadic_beta_growth_of_seq_bound hd hγ0 hγ1 hlam hu_min
      (le_max_left _ _) rfl fun k => ?_)
    rw [← haSeq_eq k]; linarith only [hAll k, dyadicRadius_le_one k]
  · refine Or.inl ?_
    have hex : ∃ k : ℕ, ¬ (aSeq k ≤ Cbar * A + (1 / 2 : ℝ) ^ k) := not_forall.1 hAll
    set mIdx : ℕ := Nat.find hex
    have hm_spec : ¬ (aSeq mIdx ≤ Cbar * A + (1 / 2) ^ mIdx) := Nat.find_spec hex
    have hm_ne : mIdx ≠ 0 := fun h0 =>
      hm_spec (by rw [h0, pow_zero]; exact haSeq_zero.trans (by nlinarith only [hCbar_ge, hA1]))
    obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    have hk_lt : k < mIdx := by rw [hk_eq]; exact Nat.lt_succ_self k
    have hk_in : aSeq k ≤ Cbar * A + (1 / 2 : ℝ) ^ k := not_not.1 (Nat.find_min hex hk_lt)
    have hk_out : Cbar * A + (1 / 2 : ℝ) ^ (k + 1) < aSeq (k + 1) := by
      have h := hm_spec; rw [hk_eq] at h; exact not_le.1 h
    have ha_k_gt : A < aSeq k := by
      by_contra! hle
      have h1 : Cbar * aSeq k ≤ Cbar * A := mul_le_mul_of_nonneg_left hle (by positivity)
      linarith only [hk_out, haSeq_step k, h1, dyadicRadius_pos (k + 1)]
    have ha_k_pos : 0 < aSeq k := hA_pos.trans ha_k_gt
    set r_k : ℝ := rSeq k
    set u_k : W1p volume (unitBallOpens (Euc d)) 2 := uSeq k
    set a_k : ℝ := aSeq k
    have hu_k_nonneg : ∀ᵐ x ∂volume.restrict (unitBallOpens (Euc d)), 0 ≤ W1p.value u_k x :=
      rescaled_unitBall_nonneg_ae hu_nonneg (dyadicRadius_pos k) (dyadicRadius_le_one k)
        (dyadicRadius_ball_cond d k) (Real.rpow_nonneg (dyadicRadius_pos k).le _)
    have hu_k_min : IsPerturbedDirichletMinimizer (fun _ z => (max z 0) ^ γ) lam
        (unitBallOpens (Euc d)) u_k :=
      isPerturbedDirichletMinimizer_altPhillips_rescaledUnitBallW1p
        hγ0 hγ1 hu_min (dyadicRadius_pos k) (dyadicRadius_ball_cond d k)
    obtain hdich1 | ⟨m, _, hm_low, hm_high, hm_avg⟩ :=
      hdich_u hlam hu_k_nonneg rfl (haStar_A.trans ha_k_gt.le) hu_k_min
    · exfalso
      have hhalf_eq : (1 / 2 : ℝ) ^ (-β) *
          Real.sqrt (⨍ x in Metric.ball (0 : Euc d) (1 / 2),
            (W1p.value u_k x) ^ 2 ∂volume) = aSeq (k + 1) := by
        rw [sqrt_setAverage_ball_rescaledUnitBall_eq u (dyadicRadius_pos k)
          (dyadicRadius_ball_cond d k) (Real.rpow_nonneg (dyadicRadius_pos k).le _)
          (by norm_num) (by norm_num), haSeq_eq (k + 1)]
        have hr_succ : r_k * (1 / 2 : ℝ) = rSeq (k + 1) := by dsimp only [r_k, rSeq]; rw [pow_succ]
        have hrpow : (1 / 2 : ℝ) ^ (-β) * r_k ^ (-β) = rSeq (k + 1) ^ (-β) := by
          rw [← Real.mul_rpow (by norm_num) (dyadicRadius_pos k).le, mul_comm (1 / 2 : ℝ) r_k,
            hr_succ]
        rw [hr_succ, ← mul_assoc, hrpow]
      have hCbarA_nn : 0 ≤ Cbar * A := mul_nonneg (by positivity) hA_pos.le
      have hle_next : aSeq (k + 1) ≤ Cbar * A + (1 / 2 : ℝ) ^ (k + 1) :=
        calc aSeq (k + 1)
            = (1 / 2 : ℝ) ^ (-β) *
                Real.sqrt (⨍ x in Metric.ball (0 : Euc d) (1 / 2),
                  (W1p.value u_k x) ^ 2 ∂volume) := hhalf_eq.symm
          _ ≤ (1 / 2 : ℝ) * a_k := hdich1
          _ ≤ (1 / 2 : ℝ) * (Cbar * A + (1 / 2 : ℝ) ^ k) := by gcongr
          _ = (1 / 2 : ℝ) * (Cbar * A) + (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
          _ ≤ Cbar * A + (1 / 2 : ℝ) ^ (k + 1) := by linarith only [hCbarA_nn]
      linarith only [hk_out, hle_next]
    · have hball_η : dist (0 : Euc d) 0 + η ≤ 1 := by
        simpa only [dist_self, zero_add] using hη.2.le.trans (by norm_num)
      let F_k : Euc d → ℝ → ℝ :=
        fun _ z => lam * η ^ 2 * a_k ^ (γ - 1) * (max z 0) ^ γ
      have hF_meas : Measurable (Function.uncurry F_k) :=
        (continuous_const.mul
          ((continuous_snd.max continuous_const).rpow_const fun _ => Or.inr hγ0.le)).measurable
      obtain ⟨hũ_cont, hũ_bds⟩ := hstay hF_meas
        (fun _ z => stopping_rescaled_potential_bound hγ0 hγ1 hlam hη.1
          (hη.2.le.trans (by norm_num)) (hA1.trans ha_k_gt.le) z)
        ⟨inv_pos.2 ha_k_pos, (inv_anti₀ hA_pos ha_k_gt.le).trans hA_inv_δStar⟩
        (setAverage_stopping_rescaled_sub_sq_le u_k hη.1 hball_η ha_k_pos hm_avg)
        ⟨(le_div_iff₀ ha_k_pos).2 hm_low, (div_le_iff₀ ha_k_pos).2 hm_high⟩
        (isPerturbedDirichletMinimizer_stopping_rescaled hγ0 hγ1 hη.1 hball_η ha_k_pos hu_k_min)
      exact harnack_of_ball_bounds hγ1 (dyadicRadius_pos k) (dyadicRadius_le_one k)
        (by linarith only [hk_in, dyadicRadius_le_one k]) hc₀_pos hC₀_pos hη.1 hη.2 rfl
        (le_max_right _ _) (min_le_right _ _) (by linarith only [hM_stop_ge])
        (harnack_on_eta_half_rk_ball u (dyadicRadius_pos k) (dyadicRadius_ball_cond d k)
          hη.1 hη.2 hball_η ha_k_pos hũ_cont hũ_bds)
        (mul_pos (Real.rpow_pos_of_pos (dyadicRadius_pos k) β) ha_k_pos)

/-- **Harnack inequality and $\beta$-growth rate for Alt--Phillips minimizers
(`prop:Harnack_and_beta_growth`).** For any dimension $d \ge 1$ and exponent $\gamma \in (0, 1)$
with $\beta = \frac{2}{2 - \gamma}$, there exist universal constants $c_H \in (0, 1)$,
$C_H \ge 1$, and $\eta_H \in (0, 1/2)$ depending only on $d$ and $\gamma$ such that any nonnegative
local minimizer $u \in W^{1,2}(B_1)$ of
`altPhillipsEnergy γ (unitBallOpens (EuclideanSpace ℝ (Fin d)))` satisfying
$\fint_{B_1} u^2 \le 1$ obeys either $u^*(0) > 0$ and
$$c_H u^*(0) \le u^*(x) \le C_H u^*(0) \qquad
  \text{for all } \|x\| \le \eta_H u^*(0)^{1/\beta},$$
or $u^*(0) = 0$ and
$$\left(\fint_{B_r} u^2\right)^{1/2} \le C_H r^\beta \qquad \text{for all } 0 < r < 1/2,$$
where $u^* = \mathrm{preciseRepresentative}\,\mathrm{volume}\,(W^{1,2}.\mathrm{value}\,u)$. -/
theorem harnack_and_beta_growth {d : ℕ} (hd : 0 < d) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ cH : ℝ, cH ∈ Set.Ioo 0 1 ∧ ∃ CH : ℝ, 1 ≤ CH ∧ ∃ ηH : ℝ, ηH ∈ Set.Ioo 0 (1 / 2) ∧
      ∀ {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2},
        (∀ᵐ x ∂volume.restrict (unitBallOpens (EuclideanSpace ℝ (Fin d))),
          0 ≤ W1p.value u x) →
        (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
          (W1p.value u x) ^ 2 ∂volume) ≤ 1 →
        IsAltPhillipsMinimizer γ (unitBallOpens (EuclideanSpace ℝ (Fin d))) u →
        let uStar := preciseRepresentative volume (W1p.value u)
        (0 < uStar 0 ∧
          ∀ x : EuclideanSpace ℝ (Fin d),
            ‖x‖ ≤ ηH * (uStar 0) ^ (1 / altPhillipsExponent γ) →
            x ∈ (unitBallOpens (EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d))) ∧
            cH * uStar 0 ≤ uStar x ∧ uStar x ≤ CH * uStar 0) ∨
        (uStar 0 = 0 ∧
          ∀ r : ℝ, 0 < r → r < 1 / 2 →
            Real.sqrt (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
              (W1p.value u x) ^ 2 ∂volume) ≤ CH * r ^ altPhillipsExponent γ) := by
  obtain ⟨cH, hcH, CH, hCH, ηH, hηH, hmain⟩ := harnack_and_beta_growth_lambda hd hγ0 hγ1
  exact ⟨cH, hcH, CH, hCH, ηH, hηH, fun hu_nonneg hu_L2 hu_min =>
    hmain ⟨zero_le_one, le_rfl⟩ hu_nonneg hu_L2 ((isAltPhillipsMinimizer_def γ _ _).1 hu_min)⟩

end Papers.arxiv_2607_08685
