module

/- Source paper attribution (adapted work):
Title: Pure-swirl loss of boundedness under $L^1_tL^2_x$ forcing: exact mixed-norm ranges
Authors: Hugo Beirão da Veiga, Jiaqi Yang
Source: arXiv:2608.11553 (August 2026), https://arxiv.org/abs/2608.11553
Copyright: Copyright (c) 2026 Hugo Beirão da Veiga, Jiaqi Yang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2608_11553.ForceRates

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Two-Sided Spatial $L^\infty(D)$ and Enstrophy Rates

Pointwise radial estimates and slice $L^m(D)$ integrability for the constructed pure-swirl
velocity $v(x, t) = W(r, t) e_\theta$, two-sided spatial $L^\infty(D)$ blow-up rate
`\eqref{eq:velocity-rate}`, and two-sided enstrophy rate `\eqref{eq:gradient-rate}`.

## Main declarations

* `abs_swirlAmp_le`, `abs_swirlAmp_le_rpow_add_self`, `abs_swirlAmp_outer_ge`: pointwise radial
  bounds for $W(r, t)$.
* `continuousOn_swirlAmp_Ioi`, `continuousOn_swirlAmp_Ioo`, `integrableOn_radial_swirlAmp_rpow`,
  `swirlVel_memLp_slice`: continuity and slice $L^m(D)$ membership for $t < T$.
* `velocity_eLpNorm_top_upper`, `velocity_eLpNorm_top_lower`, `velocity_eLpNorm_top_rate`,
  `tendsto_eLpNorm_top_swirlVel_atTop`: $L^\infty(D)$ blow-up rate `\eqref{eq:velocity-rate}`.
* `enstrophy_eq_integral`, `enstrophy_upper`, `enstrophy_lower`, `enstrophy_rate`: enstrophy rate
  `\eqref{eq:gradient-rate}`.

## Source correspondence (`main.tex`)

* Section 4, Lemma `\label{lem:velocity-rates}`
  (`\eqref{eq:velocity-rate}`--`\eqref{eq:gradient-rate}`): `velocity_eLpNorm_top_rate`,
  `enstrophy_rate`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_11553

open Filter IncompressibleNavierStokes MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

/-! ### 1. Pointwise radial bounds, measurability, and slice integrability for `W` -/

/-- Pointwise radial bound $|W(r, t)| \le C r^{\alpha + 1}/(r^2 + T - t) + \beta r$ on
$[0, \infty) \times (-\infty, T)$. -/
theorem abs_swirlAmp_le (P : AnnularBump) {α : ℝ} (hα0 : 0 < α) :
    ∃ C > 0, ∀ r : ℝ, 0 ≤ r → ∀ t : ℝ, t < P.T →
      |swirlAmp P α r t| ≤ C * (r ^ (α + 1) / (r ^ 2 + (P.T - t))) + P.beta * r := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := P.scaledPhi_pointwise
  refine ⟨C₀, hC₀_pos, fun r hr t ht ↦ ?_⟩
  rw [swirlAmp_def]
  have hrpow_nonneg : 0 ≤ r ^ α := Real.rpow_nonneg hr α
  have hphi := (hC₀ r hr t ht).1
  have hmul : r ^ α * (C₀ * (r / (r ^ 2 + (P.T - t)))) =
      C₀ * (r ^ (α + 1) / (r ^ 2 + (P.T - t))) := by
    by_cases hr0 : r = 0
    · subst hr0
      rw [Real.zero_rpow hα0.ne', Real.zero_rpow (by linarith)]
      ring
    · rw [Real.rpow_add_one' hr (by linarith)]
      ring
  calc |r ^ α * P.scaledPhi r t + P.beta * r|
      ≤ |r ^ α * P.scaledPhi r t| + |P.beta * r| := abs_add_le _ _
    _ = r ^ α * |P.scaledPhi r t| + P.beta * r := by
        rw [abs_mul, abs_mul, abs_of_nonneg hrpow_nonneg, abs_of_pos P.beta_pos, abs_of_nonneg hr]
    _ ≤ r ^ α * (C₀ * (r / (r ^ 2 + (P.T - t)))) + P.beta * r := by gcongr
    _ = C₀ * (r ^ (α + 1) / (r ^ 2 + (P.T - t))) + P.beta * r := by rw [hmul]

/-- Time-uniform radial domination $|W(r, t)| \le C (r^{\alpha - 1} + r)$ for $r > 0$, $t < T$. -/
theorem abs_swirlAmp_le_rpow_add_self (P : AnnularBump) {α : ℝ} (hα0 : 0 < α) :
    ∃ C > 0, ∀ r : ℝ, 0 < r → ∀ t : ℝ, t < P.T →
      |swirlAmp P α r t| ≤ C * (r ^ (α - 1) + r) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := abs_swirlAmp_le P hα0
  refine ⟨max C₀ P.beta, lt_of_lt_of_le hC₀_pos (le_max_left _ _), fun r hr t ht ↦ ?_⟩
  have hs_pos : 0 < P.T - t := sub_pos.mpr ht
  have hden_ge : r ^ 2 ≤ r ^ 2 + (P.T - t) := le_add_of_nonneg_right hs_pos.le
  have hquot : r ^ (α + 1) / (r ^ 2 + (P.T - t)) ≤ r ^ (α - 1) := by
    calc r ^ (α + 1) / (r ^ 2 + (P.T - t))
        ≤ r ^ (α + 1) / r ^ 2 :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hr.le _) (sq_pos_of_pos hr) hden_ge
      _ = r ^ (α - 1) := by
          rw [← Real.rpow_natCast r 2, ← Real.rpow_sub hr]
          congr 1; ring
  calc |swirlAmp P α r t|
      ≤ C₀ * (r ^ (α + 1) / (r ^ 2 + (P.T - t))) + P.beta * r := hC₀ r hr.le t ht
    _ ≤ max C₀ P.beta * r ^ (α - 1) + max C₀ P.beta * r := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = max C₀ P.beta * (r ^ (α - 1) + r) := by ring

private lemma abs_deriv_swirlAmp_add_div_le (P : AnnularBump) {α : ℝ} (hα0 : 0 < α) :
    ∃ C > 0, ∀ r : ℝ, 0 < r → ∀ t : ℝ, t < P.T →
      |deriv (fun ρ ↦ swirlAmp P α ρ t) r| + |swirlAmp P α r t| / r ≤
        C * (r ^ α / (r ^ 2 + (P.T - t))) + 2 * P.beta := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := P.scaledPhi_pointwise
  refine ⟨(α + 2) * C₀, by positivity, fun r hr t ht ↦ ?_⟩
  obtain ⟨hphi, hdphi⟩ := hC₀ r hr.le t ht
  have hr_sub : r ^ (α - 1) * r = r ^ α := by
    rw [← Real.rpow_add_one' hr.le (by linarith)]
    congr 1; ring
  have hr_add : r ^ (α + 1) / r = r ^ α := by
    rw [Real.rpow_add_one' hr.le (by linarith), mul_div_cancel_right₀ _ hr.ne']
  have h1 : |α * r ^ (α - 1) * P.scaledPhi r t| ≤ α * C₀ * (r ^ α / (r ^ 2 + (P.T - t))) := by
    rw [abs_mul, abs_mul, abs_of_pos hα0, abs_of_pos (Real.rpow_pos_of_pos hr (α - 1))]
    calc α * r ^ (α - 1) * |P.scaledPhi r t|
        ≤ α * r ^ (α - 1) * (C₀ * (r / (r ^ 2 + (P.T - t)))) := by gcongr
      _ = α * C₀ * ((r ^ (α - 1) * r) / (r ^ 2 + (P.T - t))) := by ring
      _ = α * C₀ * (r ^ α / (r ^ 2 + (P.T - t))) := by rw [hr_sub]
  have h2 : |r ^ α * deriv (fun ρ ↦ P.scaledPhi ρ t) r| ≤ C₀ * (r ^ α / (r ^ 2 + (P.T - t))) := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr α)]
    calc r ^ α * |deriv (fun ρ ↦ P.scaledPhi ρ t) r|
        ≤ r ^ α * (C₀ / (r ^ 2 + (P.T - t))) := by gcongr
      _ = C₀ * (r ^ α / (r ^ 2 + (P.T - t))) := by ring
  have hdW : |deriv (fun ρ ↦ swirlAmp P α ρ t) r| ≤
      (α + 1) * C₀ * (r ^ α / (r ^ 2 + (P.T - t))) + P.beta := by
    rw [deriv_r_swirlAmp hr ht]
    calc |α * r ^ (α - 1) * P.scaledPhi r t + r ^ α * deriv (fun ρ ↦ P.scaledPhi ρ t) r + P.beta|
        ≤ |α * r ^ (α - 1) * P.scaledPhi r t + r ^ α * deriv (fun ρ ↦ P.scaledPhi ρ t) r| +
            |P.beta| := abs_add_le _ _
      _ ≤ |α * r ^ (α - 1) * P.scaledPhi r t| + |r ^ α * deriv (fun ρ ↦ P.scaledPhi ρ t) r| +
            |P.beta| := by gcongr; exact abs_add_le _ _
      _ ≤ α * C₀ * (r ^ α / (r ^ 2 + (P.T - t))) + C₀ * (r ^ α / (r ^ 2 + (P.T - t))) +
            P.beta := by
          rw [abs_of_pos P.beta_pos]; gcongr
      _ = (α + 1) * C₀ * (r ^ α / (r ^ 2 + (P.T - t))) + P.beta := by ring
  have hW_div : |swirlAmp P α r t| / r ≤ C₀ * (r ^ α / (r ^ 2 + (P.T - t))) + P.beta := by
    rw [swirlAmp_def]
    have habs : |r ^ α * P.scaledPhi r t + P.beta * r| ≤
        C₀ * (r ^ (α + 1) / (r ^ 2 + (P.T - t))) + P.beta * r := by
      have hm : r ^ α * (C₀ * (r / (r ^ 2 + (P.T - t)))) =
          C₀ * (r ^ (α + 1) / (r ^ 2 + (P.T - t))) := by
        rw [Real.rpow_add_one' hr.le (by linarith)]; ring
      calc |r ^ α * P.scaledPhi r t + P.beta * r|
          ≤ |r ^ α * P.scaledPhi r t| + |P.beta * r| := abs_add_le _ _
        _ = r ^ α * |P.scaledPhi r t| + P.beta * r := by
            rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr α),
              abs_of_pos P.beta_pos, abs_of_pos hr]
        _ ≤ r ^ α * (C₀ * (r / (r ^ 2 + (P.T - t)))) + P.beta * r := by gcongr
        _ = C₀ * (r ^ (α + 1) / (r ^ 2 + (P.T - t))) + P.beta * r := by rw [hm]
    calc |r ^ α * P.scaledPhi r t + P.beta * r| / r
        ≤ (C₀ * (r ^ (α + 1) / (r ^ 2 + (P.T - t))) + P.beta * r) / r :=
          div_le_div_of_nonneg_right habs hr.le
      _ = C₀ * ((r ^ (α + 1) / r) / (r ^ 2 + (P.T - t))) + P.beta * (r / r) := by ring
      _ = C₀ * (r ^ α / (r ^ 2 + (P.T - t))) + P.beta := by rw [hr_add, div_self hr.ne', mul_one]
  linarith

/-- Outer lower bound $|W(r, t)| \ge (\beta / 2) r^{\alpha - 1}$ when $b R(t) \le r$ and
$r^{2 - \alpha} \le 1/2$. -/
theorem abs_swirlAmp_outer_ge {P : AnnularBump} {α r t : ℝ} (hr_pos : 0 < r) (ht : t < P.T)
    (hr_ge_bR : P.b * P.rescaleR t ≤ r) (hr_sub_le : r ^ (2 - α) ≤ 1 / 2) :
    (P.beta / 2) * r ^ (α - 1) ≤ |swirlAmp P α r t| := by
  rw [swirlAmp_outer ht hr_ge_bR]
  have h1 : P.beta * (r - r ^ (α - 1)) = -(P.beta * r ^ (α - 1) * (1 - r ^ (2 - α))) := by
    have hprod : r ^ (α - 1) * r ^ (2 - α) = r := by
      rw [← Real.rpow_add hr_pos, show α - 1 + (2 - α) = 1 by ring, Real.rpow_one]
    calc P.beta * (r - r ^ (α - 1))
        = P.beta * (r ^ (α - 1) * r ^ (2 - α) - r ^ (α - 1)) := by rw [hprod]
      _ = -(P.beta * r ^ (α - 1) * (1 - r ^ (2 - α))) := by ring
  have hsub_nonneg : 0 ≤ 1 - r ^ (2 - α) := by linarith
  rw [h1, abs_neg, abs_of_nonneg (by positivity [P.beta_pos, Real.rpow_pos_of_pos hr_pos (α - 1)])]
  calc (P.beta / 2) * r ^ (α - 1)
      = P.beta * r ^ (α - 1) * (1 / 2) := by ring
    _ ≤ P.beta * r ^ (α - 1) * (1 - r ^ (2 - α)) :=
        mul_le_mul_of_nonneg_left (by linarith)
          (by positivity [P.beta_pos, Real.rpow_pos_of_pos hr_pos (α - 1)])

/-- Continuity of $r \mapsto W(r, t)$ on $(0, \infty)$ for $t < T$. -/
theorem continuousOn_swirlAmp_Ioi (P : AnnularBump) (α : ℝ) {t : ℝ} (ht : t < P.T) :
    ContinuousOn (fun r ↦ swirlAmp P α r t) (Ioi 0) :=
  fun _ hr ↦ ((contDiffAt_swirlAmp_r hr ht).continuousAt).continuousWithinAt

/-- Continuity of $r \mapsto W(r, t)$ on $(0, 1)$ for $t < T$. -/
theorem continuousOn_swirlAmp_Ioo (P : AnnularBump) (α : ℝ) {t : ℝ} (ht : t < P.T) :
    ContinuousOn (fun r ↦ swirlAmp P α r t) (Ioo 0 1) :=
  (continuousOn_swirlAmp_Ioi P α ht).mono Ioo_subset_Ioi_self

/-- Radial integrability of $r \mapsto r |W(r, t)|^m$ on $(0, 1)$ for $t < T$ and $m \ge 1$. -/
theorem integrableOn_radial_swirlAmp_rpow (P : AnnularBump) (α m : ℝ) {t : ℝ} (ht : t < P.T)
    (hm : 1 ≤ m) :
    IntegrableOn (fun r ↦ r * |swirlAmp P α r t| ^ m) (Ioo 0 1) volume := by
  have hm_pos : 0 < m := by linarith
  have hcont_Ioi : ContinuousOn (fun r ↦ r * |swirlAmp P α r t| ^ m) (Ioi 0) :=
    continuousOn_id.mul ((continuousOn_swirlAmp_Ioi P α ht).abs.rpow_const
      fun _ _ ↦ Or.inr hm_pos.le)
  have hcont_Icc : ContinuousOn (fun r ↦ r * |swirlAmp P α r t| ^ m) (Icc 0 1) := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0
      let δ : ℝ := min (1 / 2) (P.a * P.rescaleR t)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (mul_pos P.a_pos (P.rescaleR_pos ht))
      have hev : (fun ρ ↦ ρ * |swirlAmp P α ρ t| ^ m) =ᶠ[𝓝[Icc 0 1] 0]
          fun ρ ↦ ρ * |P.beta * ρ| ^ m := by
        filter_upwards [nhdsWithin_mono (0 : ℝ) Icc_subset_Ici_self
          (Icc_mem_nhdsGE hδ_pos)] with ρ hρ
        rw [swirlAmp_inner ht (hρ.2.trans (min_le_right _ _))]
      have hcont0 : ContinuousAt (fun ρ : ℝ ↦ ρ * |P.beta * ρ| ^ m) 0 :=
        continuousAt_id.mul (((continuousAt_const.mul continuousAt_id).abs).rpow_const
          (Or.inr hm_pos.le))
      exact hcont0.continuousWithinAt.congr_of_eventuallyEq hev (by simp [swirlAmp_inner ht
        (mul_nonneg P.a_pos.le (P.rescaleR_pos ht).le)])
    · have hr_pos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
      exact (hcont_Ioi.continuousAt (isOpen_Ioi.mem_nhds hr_pos)).continuousWithinAt
  have hcont_uIcc : ContinuousOn (fun r ↦ r * |swirlAmp P α r t| ^ m) (uIcc 0 1) := by
    rwa [uIcc_of_le zero_le_one]
  have hi : IntervalIntegrable (fun r ↦ r * |swirlAmp P α r t| ^ m) volume 0 1 :=
    hcont_uIcc.intervalIntegrable
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    integrableOn_Ioc_iff_integrableOn_Ioo] at hi
  exact hi

/-- Spatial $L^m(D)$ membership of $v(\cdot, t)$ for every $t < T$ and $1 \le m < \infty$. -/
theorem swirlVel_memLp_slice (P : AnnularBump) (α m : ℝ) {t : ℝ} (ht : t < P.T) (hm : 1 ≤ m) :
    MemLp (fun x ↦ swirlVel P α (x, t)) (ENNReal.ofReal m) cylDomainMeas := by
  rw [show (fun x ↦ swirlVel P α (x, t)) = pureSwirlVec (fun r ↦ swirlAmp P α r t) from rfl,
    memLp_pureSwirlVec_iff
      ((continuousOn_swirlAmp_Ioo P α ht).aestronglyMeasurable measurableSet_Ioo) hm]
  exact integrableOn_radial_swirlAmp_rpow P α m ht hm

private lemma bddAbove_swirlAmp_Ioo (P : AnnularBump) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℝ} (ht : t < P.T) :
    BddAbove ((fun r ↦ |swirlAmp P α r t|) '' Ioo (0 : ℝ) 1) := by
  obtain ⟨C, hC_pos, hC⟩ := abs_swirlAmp_le P hα0
  have hs_pos : 0 < P.T - t := sub_pos.mpr ht
  refine ⟨C * (1 / (P.T - t)) + P.beta, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  have hr_pow_le : r ^ (α + 1) ≤ 1 := Real.rpow_le_one hr.1.le hr.2.le (by linarith)
  have hden_ge : P.T - t ≤ r ^ 2 + (P.T - t) := le_add_of_nonneg_left (sq_nonneg r)
  have hquot : r ^ (α + 1) / (r ^ 2 + (P.T - t)) ≤ 1 / (P.T - t) :=
    div_le_div₀ zero_le_one hr_pow_le hs_pos hden_ge
  calc |swirlAmp P α r t|
      ≤ C * (r ^ (α + 1) / (r ^ 2 + (P.T - t))) + P.beta * r := hC r hr.1.le t ht
    _ ≤ C * (1 / (P.T - t)) + P.beta * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hquot hC_pos.le)
          (mul_le_mul_of_nonneg_left hr.2.le P.beta_pos.le)
    _ = C * (1 / (P.T - t)) + P.beta := by ring

/-! ### 2. Lemma 4.2: $L^\infty(D)$, enstrophy, and uniform $L^2(D)$ rates -/

/-- Upper spatial $L^\infty(D)$ bound in `\eqref{eq:velocity-rate}` for $0 \le t < T$. -/
theorem velocity_eLpNorm_top_upper (P : AnnularBump) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ t ∈ Ico 0 P.T,
      (eLpNorm (fun x ↦ swirlVel P α (x, t)) ∞ cylDomainMeas).toReal ≤
        C * (P.T - t) ^ (-(1 - α) / 2) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := abs_swirlAmp_le P hα0
  let C : ℝ := C₀ + P.beta * P.T ^ ((1 - α) / 2)
  have hC_pos : 0 < C := by positivity [P.beta_pos, Real.rpow_pos_of_pos P.T_pos ((1 - α) / 2)]
  refine ⟨C, hC_pos, fun t ht ↦ ?_⟩
  have hs_pos : 0 < P.T - t := sub_pos.mpr ht.2
  have hs_le_T : P.T - t ≤ P.T := sub_le_self P.T ht.1
  have hsw : (fun x ↦ swirlVel P α (x, t)) = pureSwirlVec (fun r ↦ swirlAmp P α r t) := rfl
  rw [hsw, eLpNorm_top_pureSwirlVec_of_continuousOn (continuousOn_swirlAmp_Ioo P α ht.2)
    (bddAbove_swirlAmp_Ioo P hα0 hα1 ht.2)]
  refine csSup_le (nonempty_Ioo.mpr zero_lt_one |>.image _) ?_
  rintro _ ⟨r, hr, rfl⟩
  let y : ℝ := r / Real.sqrt (P.T - t)
  have hy_pos : 0 < y := div_pos hr.1 (Real.sqrt_pos.mpr hs_pos)
  have hr_eq : r = Real.sqrt (P.T - t) * y := by
    dsimp [y]; rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hs_pos).ne']
  have hy_quot : y ^ (α + 1) / (y ^ 2 + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    rcases le_or_gt y 1 with hy1 | hy1
    · exact (Real.rpow_le_one hy_pos.le hy1 (by linarith)).trans (by linarith [sq_nonneg y])
    · have hpow2 : y ^ (α + 1) ≤ y ^ 2 := by
        rw [← Real.rpow_natCast y 2]
        exact Real.rpow_le_rpow_of_exponent_le hy1.le (by norm_num; linarith)
      linarith
  have hterm1 : r ^ (α + 1) / (r ^ 2 + (P.T - t)) ≤ (P.T - t) ^ (-(1 - α) / 2) := by
    have hsqrt_pow : Real.sqrt (P.T - t) = (P.T - t) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
    have hnum : r ^ (α + 1) = (P.T - t) ^ ((α + 1) / 2) * y ^ (α + 1) := by
      rw [hr_eq, Real.mul_rpow (Real.sqrt_nonneg _) hy_pos.le, hsqrt_pow,
        ← Real.rpow_mul hs_pos.le]
      congr 2; ring
    have hden : r ^ 2 + (P.T - t) = (P.T - t) * (y ^ 2 + 1) := by
      rw [hr_eq, mul_pow, Real.sq_sqrt hs_pos.le]; ring
    have hcomb : (P.T - t) ^ ((α + 1) / 2) / (P.T - t) = (P.T - t) ^ (-(1 - α) / 2) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hs_pos]
      congr 1; ring
    rw [hnum, hden, mul_div_mul_comm, hcomb]
    calc (P.T - t) ^ (-(1 - α) / 2) * (y ^ (α + 1) / (y ^ 2 + 1))
        ≤ (P.T - t) ^ (-(1 - α) / 2) * 1 :=
          mul_le_mul_of_nonneg_left hy_quot (Real.rpow_nonneg hs_pos.le _)
      _ = (P.T - t) ^ (-(1 - α) / 2) := mul_one _
  have hterm2 : r ≤ P.T ^ ((1 - α) / 2) * (P.T - t) ^ (-(1 - α) / 2) := by
    have h1 : (1 : ℝ) = (P.T - t) ^ ((1 - α) / 2) * (P.T - t) ^ (-(1 - α) / 2) := by
      rw [← Real.rpow_add hs_pos, show (1 - α) / 2 + -(1 - α) / 2 = 0 by ring, Real.rpow_zero]
    have hpow_le : (P.T - t) ^ ((1 - α) / 2) ≤ P.T ^ ((1 - α) / 2) :=
      Real.rpow_le_rpow hs_pos.le hs_le_T (by linarith)
    calc r ≤ 1 := hr.2.le
      _ = (P.T - t) ^ ((1 - α) / 2) * (P.T - t) ^ (-(1 - α) / 2) := h1
      _ ≤ P.T ^ ((1 - α) / 2) * (P.T - t) ^ (-(1 - α) / 2) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hs_pos.le _)
  calc |swirlAmp P α r t|
      ≤ C₀ * (r ^ (α + 1) / (r ^ 2 + (P.T - t))) + P.beta * r := hC₀ r hr.1.le t ht.2
    _ ≤ C₀ * (P.T - t) ^ (-(1 - α) / 2) +
          P.beta * (P.T ^ ((1 - α) / 2) * (P.T - t) ^ (-(1 - α) / 2)) := by
        gcongr
        exact P.beta_pos.le
    _ = C * (P.T - t) ^ (-(1 - α) / 2) := by dsimp [C]; ring

/-- Lower spatial $L^\infty(D)$ bound in `\eqref{eq:velocity-rate}` near $t \uparrow T$. -/
theorem velocity_eLpNorm_top_lower (P : AnnularBump) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ c > 0, ∃ t₀ < P.T, 0 ≤ t₀ ∧ ∀ t ∈ Ioo t₀ P.T,
      c * (P.T - t) ^ (-(1 - α) / 2) ≤
        (eLpNorm (fun x ↦ swirlVel P α (x, t)) ∞ cylDomainMeas).toReal := by
  let ρ₀ : ℝ := 2 * P.b
  have hρ₀_pos : 0 < ρ₀ := by dsimp [ρ₀]; positivity [P.b_pos]
  let r₀ : ℝ := min (1 / 2) ((1 / 2 : ℝ) ^ (1 / (2 - α)))
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  let δ : ℝ := r₀ ^ 2 / (2 * ρ₀ ^ 2)
  have hδ_pos : 0 < δ := by positivity
  let t₀ : ℝ := max 0 (P.T - δ)
  have ht₀_lt : t₀ < P.T := max_lt P.T_pos (by linarith)
  let c : ℝ := (P.beta / 2) * (ρ₀ * Real.sqrt 2) ^ (α - 1)
  refine ⟨c, by positivity [P.beta_pos], t₀, ht₀_lt, le_max_left _ _, fun t ht ↦ ?_⟩
  have hs_pos : 0 < P.T - t := sub_pos.mpr ht.2
  have hs_lt_δ : P.T - t < δ := by
    have hge : P.T - δ < t := lt_of_le_of_lt (le_max_right _ _) ht.1
    linarith
  let r : ℝ := ρ₀ * P.rescaleR t
  have hr_pos : 0 < r := mul_pos hρ₀_pos (P.rescaleR_pos ht.2)
  have hr_le_r₀ : r ≤ r₀ := by
    have hsq : r ^ 2 ≤ r₀ ^ 2 := by
      dsimp [r, δ] at *
      rw [mul_pow, P.rescaleR_sq ht.2.le]
      have hmul : ρ₀ ^ 2 * (2 * (P.T - t)) ≤ ρ₀ ^ 2 * (2 * (r₀ ^ 2 / (2 * ρ₀ ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs_lt_δ.le zero_le_two) (sq_nonneg _)
      have hsimpl : ρ₀ ^ 2 * (2 * (r₀ ^ 2 / (2 * ρ₀ ^ 2))) = r₀ ^ 2 := by
        field_simp [hρ₀_pos.ne']
      linarith
    nlinarith
  have hr_lt_one : r < 1 := hr_le_r₀.trans_lt (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
  have hr_ge_bR : P.b * P.rescaleR t ≤ r := by
    dsimp [r, ρ₀]
    nlinarith [P.b_pos, P.rescaleR_pos ht.2]
  have hr_sub_le : r ^ (2 - α) ≤ 1 / 2 := by
    calc r ^ (2 - α) ≤ r₀ ^ (2 - α) := Real.rpow_le_rpow hr_pos.le hr_le_r₀ (by linarith)
      _ ≤ ((1 / 2 : ℝ) ^ (1 / (2 - α))) ^ (2 - α) :=
          Real.rpow_le_rpow hr₀_pos.le (min_le_right _ _) (by linarith)
      _ = 1 / 2 := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by linarith), Real.rpow_one]
  have hW_ge : (P.beta / 2) * r ^ (α - 1) ≤ |swirlAmp P α r t| :=
    abs_swirlAmp_outer_ge hr_pos ht.2 hr_ge_bR hr_sub_le
  have hr_pow_eq : r ^ (α - 1) = (ρ₀ * Real.sqrt 2) ^ (α - 1) * (P.T - t) ^ (-(1 - α) / 2) := by
    have hr_eq : r = (ρ₀ * Real.sqrt 2) * (P.T - t) ^ ((1 : ℝ) / 2) := by
      dsimp [r]
      rw [P.rescaleR_def, Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow (P.T - t)]
      ring
    rw [hr_eq, Real.mul_rpow (by positivity) (Real.rpow_nonneg hs_pos.le _),
      ← Real.rpow_mul hs_pos.le]
    congr 2; ring
  have hsw : (fun x ↦ swirlVel P α (x, t)) = pureSwirlVec (fun ρ ↦ swirlAmp P α ρ t) := rfl
  rw [hsw, eLpNorm_top_pureSwirlVec_of_continuousOn (continuousOn_swirlAmp_Ioo P α ht.2)
    (bddAbove_swirlAmp_Ioo P hα0 hα1 ht.2)]
  calc c * (P.T - t) ^ (-(1 - α) / 2)
      = (P.beta / 2) * r ^ (α - 1) := by rw [hr_pow_eq]; dsimp [c]; ring
    _ ≤ |swirlAmp P α r t| := hW_ge
    _ ≤ sSup ((fun ρ ↦ |swirlAmp P α ρ t|) '' Ioo (0 : ℝ) 1) :=
        le_csSup (bddAbove_swirlAmp_Ioo P hα0 hα1 ht.2) ⟨r, ⟨hr_pos, hr_lt_one⟩, rfl⟩

/-- Two-sided spatial $L^\infty(D)$ velocity rate `\eqref{eq:velocity-rate}` for
$0 < \alpha < 1$. -/
theorem velocity_eLpNorm_top_rate (P : AnnularBump) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ c C t₀ : ℝ, 0 < c ∧ 0 < C ∧ t₀ < P.T ∧ 0 ≤ t₀ ∧ ∀ t ∈ Ioo t₀ P.T,
      c * (P.T - t) ^ (-(1 - α) / 2) ≤
        (eLpNorm (fun x ↦ swirlVel P α (x, t)) ∞ cylDomainMeas).toReal ∧
      (eLpNorm (fun x ↦ swirlVel P α (x, t)) ∞ cylDomainMeas).toReal ≤
        C * (P.T - t) ^ (-(1 - α) / 2) := by
  obtain ⟨C, hC, hup⟩ := velocity_eLpNorm_top_upper P hα0 hα1
  obtain ⟨c, hc, t₀, ht₀, ht₀0, hlow⟩ := velocity_eLpNorm_top_lower P hα0 hα1
  exact ⟨c, C, t₀, hc, hC, ht₀, ht₀0, fun t ht ↦ ⟨hlow t ht, hup t ⟨ht₀0.trans ht.1.le, ht.2⟩⟩⟩

/-- Terminal loss of boundedness `\eqref{eq:Linfty-blowup}`:
$\lim_{t \uparrow T} \|v(t)\|_{L^\infty(D)} = \infty$. -/
theorem tendsto_eLpNorm_top_swirlVel_atTop (P : AnnularBump) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun t ↦ eLpNorm (fun x ↦ swirlVel P α (x, t)) ∞ cylDomainMeas) (𝓝[<] P.T) (𝓝 ∞) := by
  obtain ⟨c, hc, t₀, ht₀, _, hlow⟩ := velocity_eLpNorm_top_lower P hα0 hα1
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro M
  let p : ℝ := (1 - α) / 2
  have hp_pos : 0 < p := by dsimp [p]; linarith
  let K : ℝ := (M : ℝ) + 1
  have hK_pos : 0 < K := by positivity
  let δ : ℝ := (c / K) ^ (1 / p)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hc hK_pos) _
  filter_upwards [Ioo_mem_nhdsLT (max_lt ht₀ (sub_lt_self P.T hδ_pos))] with t ht
  have ht_mem : t ∈ Ioo t₀ P.T := ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, ht.2⟩
  have hs_pos : 0 < P.T - t := sub_pos.mpr ht.2
  have hs_lt_δ : P.T - t < δ := by
    have hge : P.T - δ < t := lt_of_le_of_lt (le_max_right _ _) ht.1
    linarith
  have hpow_lt : (P.T - t) ^ p < c / K := by
    calc (P.T - t) ^ p < δ ^ p := Real.rpow_lt_rpow hs_pos.le hs_lt_δ hp_pos
      _ = c / K := by
          dsimp [δ]
          rw [← Real.rpow_mul (div_pos hc hK_pos).le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hlow_t := hlow t ht_mem
  have hexp_eq : (P.T - t) ^ (-(1 - α) / 2) = ((P.T - t) ^ p)⁻¹ := by
    dsimp [p]
    rw [← Real.rpow_neg hs_pos.le]
    congr 1; ring
  have hK_lt : (M : ℝ) < (eLpNorm (fun x ↦ swirlVel P α (x, t)) ∞ cylDomainMeas).toReal := by
    rw [hexp_eq] at hlow_t
    have hgt : K < c * ((P.T - t) ^ p)⁻¹ := by
      rw [← div_eq_mul_inv, lt_div_iff₀ (Real.rpow_pos_of_pos hs_pos p)]
      have hmul := (lt_div_iff₀ hK_pos).mp hpow_lt
      linarith
    dsimp [K] at hgt
    linarith
  have hfin : eLpNorm (fun x ↦ swirlVel P α (x, t)) (∞ : ℝ≥0∞) cylDomainMeas ≠ (∞ : ℝ≥0∞) := by
    by_contra hinf
    have h0 : (eLpNorm (fun x ↦ swirlVel P α (x, t)) (∞ : ℝ≥0∞) cylDomainMeas).toReal = 0 := by
      simp [hinf]
    have hM0 : (M : ℝ) < 0 := by linarith
    linarith [NNReal.coe_nonneg M]
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.coe_lt_ofReal.mpr hK_lt

private lemma continuousOn_enstrophyRadial (P : AnnularBump) (α : ℝ) {t : ℝ} (ht : t < P.T) :
    ContinuousOn (fun r ↦ deriv (fun ρ ↦ swirlAmp P α ρ t) r ^ 2 + swirlAmp P α r t ^ 2 / r ^ 2)
      (Ioi 0) := by
  have hW_cd : ContDiffOn ℝ ∞ (fun ρ ↦ swirlAmp P α ρ t) (Ioi 0) :=
    fun _ hr ↦ (contDiffAt_swirlAmp_r hr ht).contDiffWithinAt
  have hdW_cont : ContinuousOn (deriv (fun ρ ↦ swirlAmp P α ρ t)) (Ioi 0) :=
    ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mp hW_cd).2.continuousOn
  exact ((hdW_cont.pow 2).add ((hW_cd.continuousOn.pow 2).div (continuousOn_id.pow 2)
    fun _ hr ↦ (sq_pos_of_pos hr).ne'))

private lemma integrableOn_enstrophyRadial (P : AnnularBump) (α : ℝ) {t : ℝ} (ht : t < P.T) :
    IntegrableOn (fun r ↦ r * (deriv (fun ρ ↦ swirlAmp P α ρ t) r ^ 2 +
      swirlAmp P α r t ^ 2 / r ^ 2)) (Ioo 0 1) volume := by
  let g : ℝ → ℝ := fun r ↦
    deriv (fun ρ ↦ swirlAmp P α ρ t) r ^ 2 + swirlAmp P α r t ^ 2 / r ^ 2
  have hcont_g : ContinuousOn g (Ioi 0) := continuousOn_enstrophyRadial P α ht
  have hcont_Icc : ContinuousOn (fun r ↦ r * g r) (Icc 0 1) := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0
      let δ : ℝ := min (1 / 2) ((P.a / 2) * P.rescaleR t)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity [P.a_pos, P.rescaleR_pos ht])
      have hev : (fun ρ ↦ ρ * g ρ) =ᶠ[𝓝[Icc 0 1] 0] fun ρ ↦ 2 * P.beta ^ 2 * ρ := by
        filter_upwards [nhdsWithin_mono (0 : ℝ) Icc_subset_Ici_self
          (Icc_mem_nhdsGE hδ_pos)] with ρ hρ
        by_cases hρ0 : ρ = 0
        · subst hρ0; simp
        · have hρ_lt : ρ < P.a * P.rescaleR t := by
            have hle : ρ ≤ (P.a / 2) * P.rescaleR t := hρ.2.trans (min_le_right _ _)
            nlinarith [P.a_pos, P.rescaleR_pos ht]
          have hW_ev : (fun u ↦ swirlAmp P α u t) =ᶠ[𝓝 ρ] fun u ↦ P.beta * u :=
            Filter.eventually_of_mem (Iio_mem_nhds hρ_lt) fun u hu ↦ swirlAmp_inner ht hu.le
          have hd_eq : deriv (fun u ↦ swirlAmp P α u t) ρ = P.beta := by
            rw [hW_ev.deriv_eq]
            simp
          dsimp only [g]
          rw [hd_eq, swirlAmp_inner ht hρ_lt.le]
          field_simp [hρ0]
          ring
      exact (continuousAt_const.mul continuousAt_id).continuousWithinAt.congr_of_eventuallyEq
        hev (by simp)
    · have hr_pos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
      exact (continuousAt_id.mul (hcont_g.continuousAt (isOpen_Ioi.mem_nhds hr_pos)))
        |>.continuousWithinAt
  have hcont_uIcc : ContinuousOn (fun r ↦ r * g r) (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
  have hi : IntervalIntegrable (fun r ↦ r * g r) volume 0 1 := hcont_uIcc.intervalIntegrable
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    integrableOn_Ioc_iff_integrableOn_Ioo] at hi
  exact hi

/-- Exact cylindrical integral formula for the spatial Dirichlet norm $\|\nabla v(t)\|_{L^2(D)}^2$
for $t < T$. -/
theorem enstrophy_eq_integral (P : AnnularBump) (α : ℝ) {t : ℝ} (ht : t < P.T) :
    (∫ x in cylinderSet, velGradNormSq (velGradOfField (fun y ↦ swirlVel P α (y, t)) x)) =
      2 * Real.pi * ∫ r in (0 : ℝ)..1,
        r * (deriv (fun ρ ↦ swirlAmp P α ρ t) r ^ 2 + swirlAmp P α r t ^ 2 / r ^ 2) := by
  let g : ℝ → ℝ := fun r ↦
    deriv (fun ρ ↦ swirlAmp P α ρ t) r ^ 2 + swirlAmp P α r t ^ 2 / r ^ 2
  have hcont_g : ContinuousOn g (Ioo 0 1) :=
    (continuousOn_enstrophyRadial P α ht).mono Ioo_subset_Ioi_self
  have hae : ∀ᵐ x ∂volume, x ∈ cylinderSet →
      velGradNormSq (velGradOfField (fun y ↦ swirlVel P α (y, t)) x) =
        g (TauCeti.PDE.cylRadius x) := by
    have hnot_zero : ∀ᵐ x ∂cylDomainMeas, TauCeti.PDE.cylRadius x ≠ 0 :=
      ae_iff.mpr (by simpa [ne_eq, not_not] using cylDomainMeas_cylRadius_eq_zero)
    rw [cylDomainMeas_def, ae_restrict_iff' measurableSet_cylinderSet] at hnot_zero
    filter_upwards [hnot_zero] with x hx_mem hxD
    have hr_ne : TauCeti.PDE.cylRadius x ≠ 0 := hx_mem hxD
    have hr_pos : 0 < TauCeti.PDE.cylRadius x := (TauCeti.PDE.cylRadius_ne_zero_iff x).mp hr_ne
    have hW_diff : DifferentiableAt ℝ (fun ρ ↦ swirlAmp P α ρ t) (TauCeti.PDE.cylRadius x) :=
      (contDiffAt_swirlAmp_r hr_pos ht).differentiableAt (by simp)
    have hsw : (fun y ↦ swirlVel P α (y, t)) = pureSwirlVec (fun ρ ↦ swirlAmp P α ρ t) := rfl
    rw [hsw]
    exact velGradNormSq_pureSwirlVec hr_ne hW_diff
  rw [setIntegral_congr_ae measurableSet_cylinderSet hae,
    setIntegral_cylinderSet_radial (hcont_g.aestronglyMeasurable measurableSet_Ioo),
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- Upper enstrophy bound in `\eqref{eq:gradient-rate}` for $0 \le t < T$. -/
theorem enstrophy_upper (P : AnnularBump) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ t ∈ Ico 0 P.T,
      (∫ x in cylinderSet, velGradNormSq (velGradOfField (fun y ↦ swirlVel P α (y, t)) x)) ≤
        C * (P.T - t) ^ (α - 1) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := abs_deriv_swirlAmp_add_div_le P hα0
  let K : ℝ := 2 * Real.pi *
    (2 * C₁ ^ 2 * (1 / (2 * α + 2) + 1 / (2 * (1 - α))) + 4 * P.beta ^ 2 * P.T ^ (1 - α))
  have hK_pos : 0 < K := by
    positivity [Real.pi_pos, P.beta_pos, Real.rpow_pos_of_pos P.T_pos (1 - α),
      show 0 < 1 - α by linarith]
  refine ⟨K, hK_pos, fun t ht ↦ ?_⟩
  have hs_pos : 0 < P.T - t := sub_pos.mpr ht.2
  have hs_le_T : P.T - t ≤ P.T := sub_le_self P.T ht.1
  rw [enstrophy_eq_integral P α ht.2]
  let g : ℝ → ℝ := fun r ↦
    deriv (fun ρ ↦ swirlAmp P α ρ t) r ^ 2 + swirlAmp P α r t ^ 2 / r ^ 2
  let h : ℝ → ℝ := fun r ↦ r * (r ^ α / (r ^ 2 + (P.T - t))) ^ 2
  have hpt : ∀ r ∈ Ioo (0 : ℝ) 1,
      r * g r ≤ 2 * C₁ ^ 2 * h r + 8 * P.beta ^ 2 * r := by
    intro r hr
    have hr_pos : 0 < r := hr.1
    have hsum := hC₁ r hr_pos t ht.2
    have hsq1 : deriv (fun ρ ↦ swirlAmp P α ρ t) r ^ 2 + swirlAmp P α r t ^ 2 / r ^ 2 ≤
        (|deriv (fun ρ ↦ swirlAmp P α ρ t) r| + |swirlAmp P α r t| / r) ^ 2 := by
      have h1 : deriv (fun ρ ↦ swirlAmp P α ρ t) r ^ 2 =
          |deriv (fun ρ ↦ swirlAmp P α ρ t) r| ^ 2 := (sq_abs _).symm
      have h2 : swirlAmp P α r t ^ 2 / r ^ 2 = (|swirlAmp P α r t| / r) ^ 2 := by
        rw [div_pow, sq_abs]
      rw [h1, h2]
      nlinarith [abs_nonneg (deriv (fun ρ ↦ swirlAmp P α ρ t) r),
        div_nonneg (abs_nonneg (swirlAmp P α r t)) hr_pos.le]
    have hsq2 : (C₁ * (r ^ α / (r ^ 2 + (P.T - t))) + 2 * P.beta) ^ 2 ≤
        2 * C₁ ^ 2 * (r ^ α / (r ^ 2 + (P.T - t))) ^ 2 + 8 * P.beta ^ 2 := by
      nlinarith [sq_nonneg (C₁ * (r ^ α / (r ^ 2 + (P.T - t))) - 2 * P.beta)]
    have hle : g r ≤ 2 * C₁ ^ 2 * (r ^ α / (r ^ 2 + (P.T - t))) ^ 2 + 8 * P.beta ^ 2 :=
      hsq1.trans ((pow_le_pow_left₀ (by positivity) hsum 2).trans hsq2)
    calc r * g r ≤ r * (2 * C₁ ^ 2 * (r ^ α / (r ^ 2 + (P.T - t))) ^ 2 + 8 * P.beta ^ 2) :=
          mul_le_mul_of_nonneg_left hle hr_pos.le
      _ = 2 * C₁ ^ 2 * h r + 8 * P.beta ^ 2 * r := by dsimp [h]; ring
  have hint_h : IntegrableOn h (Ioo 0 1) volume := by
    have hcont : ContinuousOn h (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      intro r _
      exact (continuous_id.mul (((continuous_id.rpow_const fun _ ↦ Or.inr hα0.le).div
        ((continuous_id.pow 2).add continuous_const)
        fun x ↦ ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) hs_pos)).pow 2)).continuousWithinAt
    have hi : IntervalIntegrable h volume 0 1 := hcont.intervalIntegrable
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      integrableOn_Ioc_iff_integrableOn_Ioo] at hi
    exact hi
  have hint_lin : IntegrableOn (fun r : ℝ ↦ 8 * P.beta ^ 2 * r) (Ioo 0 1) volume :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
      |> (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      |> (integrableOn_Ioc_iff_integrableOn_Ioo).mp
  have hint_lin_val : ∫ r in Ioo (0 : ℝ) 1, 8 * P.beta ^ 2 * r = 4 * P.beta ^ 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const_mul, integral_id]
    ring
  have hh_le : ∫ r in Ioo (0 : ℝ) 1, h r ≤
      (1 / (2 * α + 2) + 1 / (2 * (1 - α))) * (P.T - t) ^ (α - 1) := by
    let δ : ℝ := min 1 (Real.sqrt (P.T - t))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.sqrt_pos.mpr hs_pos)
    have hδ_le_one : δ ≤ 1 := min_le_left _ _
    have hsplit : ∫ r in Ioo (0 : ℝ) 1, h r =
        (∫ r in Ioo (0 : ℝ) δ, h r) + ∫ r in Ioo δ 1, h r := by
      have h1 : IntervalIntegrable h volume 0 δ :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le).mpr
          ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr
            (hint_h.mono_set (Ioo_subset_Ioo_right hδ_le_one)))
      have h2 : IntervalIntegrable h volume δ 1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_le_one).mpr
          ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr
            (hint_h.mono_set (Ioo_subset_Ioo_left hδ_pos.le)))
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ_pos.le,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ_le_one,
        intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hleft : ∫ r in Ioo (0 : ℝ) δ, h r ≤ (1 / (2 * α + 2)) * (P.T - t) ^ (α - 1) := by
      have hdom : ∀ r ∈ Ioo (0 : ℝ) δ, h r ≤ (P.T - t) ^ (-2 : ℝ) * r ^ (2 * α + 1) := by
        intro r hr
        have hr_pos : 0 < r := hr.1
        have hden : P.T - t ≤ r ^ 2 + (P.T - t) := le_add_of_nonneg_left (sq_nonneg r)
        have hquot : r ^ α / (r ^ 2 + (P.T - t)) ≤ r ^ α / (P.T - t) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hr_pos.le α) hs_pos hden
        have hr_pow : r ^ (α * (2 : ℕ)) * r = r ^ (2 * α + 1) := by
          rw [← Real.rpow_add_one hr_pos.ne']
          congr 1; push_cast; ring
        calc h r ≤ r * (r ^ α / (P.T - t)) ^ 2 := by dsimp [h]; gcongr
          _ = (P.T - t) ^ (-2 : ℝ) * (r ^ (α * (2 : ℕ)) * r) := by
              rw [div_pow, ← Real.rpow_natCast (r ^ α) 2, ← Real.rpow_mul hr_pos.le,
                ← Real.rpow_natCast (P.T - t) 2, div_eq_mul_inv, ← Real.rpow_neg hs_pos.le]
              ring
          _ = (P.T - t) ^ (-2 : ℝ) * r ^ (2 * α + 1) := by rw [hr_pow]
      have hint_dom : IntegrableOn (fun r : ℝ ↦ (P.T - t) ^ (-2 : ℝ) * r ^ (2 * α + 1))
          (Ioo 0 δ) volume :=
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2 * α + 1)).const_mul _)
          |> (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le).mp
          |> (integrableOn_Ioc_iff_integrableOn_Ioo).mp
      have hle1 : ∫ r in Ioo (0 : ℝ) δ, h r ≤
          ∫ r in Ioo (0 : ℝ) δ, (P.T - t) ^ (-2 : ℝ) * r ^ (2 * α + 1) :=
        setIntegral_mono_on (hint_h.mono_set (Ioo_subset_Ioo_right hδ_le_one)) hint_dom
          measurableSet_Ioo hdom
      have heval : ∫ r in Ioo (0 : ℝ) δ, (P.T - t) ^ (-2 : ℝ) * r ^ (2 * α + 1) =
          (1 / (2 * α + 2)) * (P.T - t) ^ (-2 : ℝ) * δ ^ (2 * α + 2) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ_pos.le,
          intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
          Real.zero_rpow (by linarith), sub_zero]
        ring
      have hδ_pow : δ ^ (2 * α + 2) ≤ (P.T - t) ^ (α + 1) := by
        calc δ ^ (2 * α + 2) ≤ (Real.sqrt (P.T - t)) ^ (2 * α + 2) :=
              Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) (by linarith)
          _ = (P.T - t) ^ (α + 1) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs_pos.le]
              congr 1; ring
      calc ∫ r in Ioo (0 : ℝ) δ, h r
          ≤ (1 / (2 * α + 2)) * (P.T - t) ^ (-2 : ℝ) * δ ^ (2 * α + 2) := hle1.trans_eq heval
        _ ≤ (1 / (2 * α + 2)) * (P.T - t) ^ (-2 : ℝ) * (P.T - t) ^ (α + 1) := by gcongr
        _ = (1 / (2 * α + 2)) * (P.T - t) ^ (α - 1) := by
            rw [mul_assoc, ← Real.rpow_add hs_pos]
            congr 2; ring
    have hright : ∫ r in Ioo δ 1, h r ≤ (1 / (2 * (1 - α))) * (P.T - t) ^ (α - 1) := by
      rcases le_or_gt 1 (Real.sqrt (P.T - t)) with hge1 | hlt1
      · have hδ1 : δ = 1 := min_eq_left hge1
        rw [hδ1, Ioo_self, setIntegral_empty]
        positivity [Real.rpow_nonneg hs_pos.le (α - 1), show 0 < 1 - α by linarith]
      · have hδ_eq : δ = Real.sqrt (P.T - t) := min_eq_right hlt1.le
        have hint_Ioi : IntegrableOn (fun r : ℝ ↦ r ^ (2 * α - 3)) (Ioi δ) volume :=
          integrableOn_Ioi_rpow_of_lt (by linarith) hδ_pos
        have hdom : ∀ r ∈ Ioo δ 1, h r ≤ r ^ (2 * α - 3) := by
          intro r hr
          have hr_pos : 0 < r := lt_trans hδ_pos hr.1
          have hden : r ^ 2 ≤ r ^ 2 + (P.T - t) := le_add_of_nonneg_right hs_pos.le
          have hquot : r ^ α / (r ^ 2 + (P.T - t)) ≤ r ^ α / r ^ 2 :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hr_pos.le α) (sq_pos_of_pos hr_pos) hden
          have hr_pow : r ^ (α * (2 : ℕ)) * r ^ (-((2 * 2 : ℕ) : ℝ)) * r =
              r ^ (2 * α - 3) := by
            rw [← Real.rpow_add hr_pos, ← Real.rpow_add_one hr_pos.ne']
            congr 1; push_cast; ring
          calc h r ≤ r * (r ^ α / r ^ 2) ^ 2 := by dsimp [h]; gcongr
            _ = r ^ (α * (2 : ℕ)) * r ^ (-((2 * 2 : ℕ) : ℝ)) * r := by
                rw [div_pow, ← pow_mul, ← Real.rpow_natCast (r ^ α) 2, ← Real.rpow_mul hr_pos.le,
                  ← Real.rpow_natCast r (2 * 2), div_eq_mul_inv, ← Real.rpow_neg hr_pos.le]
                ring
            _ = r ^ (2 * α - 3) := hr_pow
        have hle1 : ∫ r in Ioo δ 1, h r ≤ ∫ r in Ioo δ 1, r ^ (2 * α - 3) :=
          setIntegral_mono_on (hint_h.mono_set (Ioo_subset_Ioo_left hδ_pos.le))
            (hint_Ioi.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo hdom
        have hle2 : ∫ r in Ioo δ 1, r ^ (2 * α - 3) ≤ ∫ r in Ioi δ, r ^ (2 * α - 3) :=
          setIntegral_mono_set hint_Ioi
            (ae_restrict_mem measurableSet_Ioi |>.mono fun r hr ↦
              Real.rpow_nonneg (lt_trans hδ_pos hr).le _)
            (Eventually.of_forall Ioo_subset_Ioi_self)
        have heval : ∫ r in Ioi δ, r ^ (2 * α - 3) = (1 / (2 * (1 - α))) * (P.T - t) ^ (α - 1) := by
          rw [integral_Ioi_rpow_of_lt (by linarith) hδ_pos, hδ_eq, Real.sqrt_eq_rpow,
            ← Real.rpow_mul hs_pos.le]
          have hexp : ((1 : ℝ) / 2) * (2 * α - 3 + 1) = α - 1 := by ring
          rw [hexp]
          have hneg : 2 * α - 3 + 1 = -(2 * (1 - α)) := by ring
          have h1a : 1 - α ≠ 0 := by linarith
          rw [hneg]
          field_simp [h1a]
        exact (hle1.trans hle2).trans_eq heval
    linarith
  have hbeta_le : 4 * P.beta ^ 2 ≤ 4 * P.beta ^ 2 * P.T ^ (1 - α) * (P.T - t) ^ (α - 1) := by
    have hpow : P.T ^ (α - 1) ≤ (P.T - t) ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos hs_pos hs_le_T (by linarith)
    have h1 : (1 : ℝ) = P.T ^ (1 - α) * P.T ^ (α - 1) := by
      rw [← Real.rpow_add P.T_pos, show 1 - α + (α - 1) = 0 by ring, Real.rpow_zero]
    calc 4 * P.beta ^ 2 = 4 * P.beta ^ 2 * (P.T ^ (1 - α) * P.T ^ (α - 1)) := by rw [← h1, mul_one]
      _ ≤ 4 * P.beta ^ 2 * (P.T ^ (1 - α) * (P.T - t) ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg P.T_pos.le _))
            (by positivity [P.beta_pos])
      _ = 4 * P.beta ^ 2 * P.T ^ (1 - α) * (P.T - t) ^ (α - 1) := by ring
  have hint_mono : ∫ r in (0 : ℝ)..1, r * g r ≤
      2 * C₁ ^ 2 * (∫ r in Ioo (0 : ℝ) 1, h r) + ∫ r in Ioo (0 : ℝ) 1, 8 * P.beta ^ 2 * r := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul, ← integral_add ((hint_h.const_mul (2 * C₁ ^ 2))) hint_lin]
    exact setIntegral_mono_on (integrableOn_enstrophyRadial P α ht.2)
      ((hint_h.const_mul (2 * C₁ ^ 2)).add hint_lin) measurableSet_Ioo hpt
  have hinner_le : ∫ r in (0 : ℝ)..1, r * g r ≤
      2 * C₁ ^ 2 * ((1 / (2 * α + 2) + 1 / (2 * (1 - α))) * (P.T - t) ^ (α - 1)) +
        4 * P.beta ^ 2 * P.T ^ (1 - α) * (P.T - t) ^ (α - 1) := by
    have hC_mul : 2 * C₁ ^ 2 * (∫ r in Ioo (0 : ℝ) 1, h r) ≤
        2 * C₁ ^ 2 * ((1 / (2 * α + 2) + 1 / (2 * (1 - α))) * (P.T - t) ^ (α - 1)) :=
      mul_le_mul_of_nonneg_left hh_le (by positivity)
    linarith [hint_mono, hint_lin_val, hbeta_le]
  calc 2 * Real.pi * ∫ r in (0 : ℝ)..1, r * g r
      ≤ 2 * Real.pi * (2 * C₁ ^ 2 * ((1 / (2 * α + 2) + 1 / (2 * (1 - α))) * (P.T - t) ^ (α - 1)) +
          4 * P.beta ^ 2 * P.T ^ (1 - α) * (P.T - t) ^ (α - 1)) :=
        mul_le_mul_of_nonneg_left hinner_le (by positivity [Real.pi_pos])
    _ = K * (P.T - t) ^ (α - 1) := by dsimp [K]; ring

/-- Lower enstrophy bound in `\eqref{eq:gradient-rate}` near $t \uparrow T$. -/
theorem enstrophy_lower (P : AnnularBump) {α : ℝ} (_hα0 : 0 < α) (hα1 : α < 1) :
    ∃ c > 0, ∃ t₀ < P.T, 0 ≤ t₀ ∧ ∀ t ∈ Ioo t₀ P.T,
      c * (P.T - t) ^ (α - 1) ≤
        (∫ x in cylinderSet, velGradNormSq (velGradOfField (fun y ↦ swirlVel P α (y, t)) x)) := by
  let r₀ : ℝ := min (1 / 2) ((1 / 2 : ℝ) ^ (1 / (2 - α)))
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  let δ : ℝ := r₀ ^ 2 / (8 * P.b ^ 2)
  have hδ_pos : 0 < δ := by positivity [P.b_pos]
  let t₀ : ℝ := max 0 (P.T - δ)
  have ht₀_lt : t₀ < P.T := max_lt P.T_pos (by linarith)
  let c : ℝ := 2 * Real.pi * (P.beta ^ 2 / 4) *
    ((1 - (2 : ℝ) ^ (2 * α - 2)) / (2 * (1 - α))) * (P.b * Real.sqrt 2) ^ (2 * α - 2)
  have hc_pos : 0 < c := by
    have h2_lt1 : (2 : ℝ) ^ (2 * α - 2) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    positivity [Real.pi_pos, P.beta_pos, P.b_pos, show 0 < 1 - α by linarith,
      show 0 < 1 - (2 : ℝ) ^ (2 * α - 2) by linarith]
  refine ⟨c, hc_pos, t₀, ht₀_lt, le_max_left _ _, fun t ht ↦ ?_⟩
  have hs_pos : 0 < P.T - t := sub_pos.mpr ht.2
  have hs_lt_δ : P.T - t < δ := by
    have hge : P.T - δ < t := lt_of_le_of_lt (le_max_right _ _) ht.1
    linarith
  let a₀ : ℝ := P.b * P.rescaleR t
  have ha₀_pos : 0 < a₀ := mul_pos P.b_pos (P.rescaleR_pos ht.2)
  have ha₀_le_half_r₀ : a₀ ≤ r₀ / 2 := by
    have hsq : a₀ ^ 2 ≤ (r₀ / 2) ^ 2 := by
      dsimp [a₀, δ] at *
      rw [mul_pow, P.rescaleR_sq ht.2.le]
      have hmul : P.b ^ 2 * (2 * (P.T - t)) ≤ P.b ^ 2 * (2 * (r₀ ^ 2 / (8 * P.b ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs_lt_δ.le zero_le_two) (sq_nonneg _)
      have hsimpl : P.b ^ 2 * (2 * (r₀ ^ 2 / (8 * P.b ^ 2))) = (r₀ / 2) ^ 2 := by
        field_simp [P.b_pos.ne']
        norm_num
      linarith
    nlinarith
  have ha₀_lt_r₀ : a₀ < r₀ := by linarith
  have hr₀_lt_one : r₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  rw [enstrophy_eq_integral P α ht.2, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  have hsub : ∫ r in Ioo a₀ r₀, (P.beta ^ 2 / 4) * r ^ (2 * α - 3) ≤
      ∫ r in Ioo (0 : ℝ) 1,
        r * (deriv (fun ρ ↦ swirlAmp P α ρ t) r ^ 2 + swirlAmp P α r t ^ 2 / r ^ 2) := by
    have hdom : ∀ r ∈ Ioo a₀ r₀,
        (P.beta ^ 2 / 4) * r ^ (2 * α - 3) ≤
          r * (deriv (fun ρ ↦ swirlAmp P α ρ t) r ^ 2 + swirlAmp P α r t ^ 2 / r ^ 2) := by
      intro r hr
      have hr_pos : 0 < r := lt_trans ha₀_pos hr.1
      have hr_le_r₀ : r ≤ r₀ := hr.2.le
      have hr_sub_le : r ^ (2 - α) ≤ 1 / 2 := by
        calc r ^ (2 - α) ≤ r₀ ^ (2 - α) := Real.rpow_le_rpow hr_pos.le hr_le_r₀ (by linarith)
          _ ≤ ((1 / 2 : ℝ) ^ (1 / (2 - α))) ^ (2 - α) :=
              Real.rpow_le_rpow hr₀_pos.le (min_le_right _ _) (by linarith)
          _ = 1 / 2 := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by linarith), Real.rpow_one]
      have hW_ge : (P.beta / 2) * r ^ (α - 2) ≤ |swirlAmp P α r t| / r := by
        have hW0 := abs_swirlAmp_outer_ge hr_pos ht.2 hr.1.le hr_sub_le
        have hdiv : r ^ (α - 1) / r = r ^ (α - 2) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hr_pos]
          congr 1; ring
        calc (P.beta / 2) * r ^ (α - 2)
            = ((P.beta / 2) * r ^ (α - 1)) / r := by rw [← hdiv]; ring
          _ ≤ |swirlAmp P α r t| / r := div_le_div_of_nonneg_right hW0 hr_pos.le
      have hsq_ge : (P.beta ^ 2 / 4) * r ^ (2 * α - 4) ≤ swirlAmp P α r t ^ 2 / r ^ 2 := by
        have hpow := pow_le_pow_left₀ (by positivity [P.beta_pos]) hW_ge 2
        rw [div_pow, sq_abs] at hpow
        calc (P.beta ^ 2 / 4) * r ^ (2 * α - 4)
            = ((P.beta / 2) * r ^ (α - 2)) ^ 2 := by
                rw [mul_pow, ← Real.rpow_natCast (r ^ (α - 2)) 2, ← Real.rpow_mul hr_pos.le]
                congr 2 <;> ring
          _ ≤ swirlAmp P α r t ^ 2 / r ^ 2 := hpow
      calc (P.beta ^ 2 / 4) * r ^ (2 * α - 3)
          = r * ((P.beta ^ 2 / 4) * r ^ (2 * α - 4)) := by
              rw [mul_comm r, mul_assoc, ← Real.rpow_add_one hr_pos.ne']
              congr 2; ring
        _ ≤ r * (swirlAmp P α r t ^ 2 / r ^ 2) := mul_le_mul_of_nonneg_left hsq_ge hr_pos.le
        _ ≤ r * (deriv (fun ρ ↦ swirlAmp P α ρ t) r ^ 2 + swirlAmp P α r t ^ 2 / r ^ 2) := by
              gcongr
              exact le_add_of_nonneg_left (sq_nonneg _)
    have hint_sub : IntegrableOn (fun r : ℝ ↦ (P.beta ^ 2 / 4) * r ^ (2 * α - 3))
        (Ioo a₀ r₀) volume :=
      ((intervalIntegral.intervalIntegrable_rpow
        (Or.inr (notMem_uIcc_of_lt ha₀_pos (ha₀_pos.trans ha₀_lt_r₀)))).const_mul _)
        |> (intervalIntegrable_iff_integrableOn_Ioc_of_le ha₀_lt_r₀.le).mp
        |> (integrableOn_Ioc_iff_integrableOn_Ioo).mp
    have hle1 : ∫ r in Ioo a₀ r₀, (P.beta ^ 2 / 4) * r ^ (2 * α - 3) ≤
        ∫ r in Ioo a₀ r₀,
          r * (deriv (fun ρ ↦ swirlAmp P α ρ t) r ^ 2 + swirlAmp P α r t ^ 2 / r ^ 2) :=
      setIntegral_mono_on hint_sub
        ((integrableOn_enstrophyRadial P α ht.2).mono_set (Ioo_subset_Ioo ha₀_pos.le hr₀_lt_one.le))
        measurableSet_Ioo hdom
    have hle2 : ∫ r in Ioo a₀ r₀,
          r * (deriv (fun ρ ↦ swirlAmp P α ρ t) r ^ 2 + swirlAmp P α r t ^ 2 / r ^ 2) ≤
        ∫ r in Ioo (0 : ℝ) 1,
          r * (deriv (fun ρ ↦ swirlAmp P α ρ t) r ^ 2 + swirlAmp P α r t ^ 2 / r ^ 2) :=
      setIntegral_mono_set (integrableOn_enstrophyRadial P α ht.2)
        (ae_restrict_mem measurableSet_Ioo |>.mono fun r hr ↦ by
          positivity [hr.1.le, sq_nonneg (deriv (fun ρ ↦ swirlAmp P α ρ t) r),
            div_nonneg (sq_nonneg (swirlAmp P α r t)) (sq_nonneg r)])
        (Eventually.of_forall (Ioo_subset_Ioo ha₀_pos.le hr₀_lt_one.le))
    exact hle1.trans hle2
  have heval : ∫ r in Ioo a₀ r₀, (P.beta ^ 2 / 4) * r ^ (2 * α - 3) =
      (P.beta ^ 2 / 4) * ((a₀ ^ (2 * α - 2) - r₀ ^ (2 * α - 2)) / (2 * (1 - α))) := by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ha₀_lt_r₀.le,
      integral_rpow (Or.inr ⟨by linarith, notMem_uIcc_of_lt ha₀_pos (ha₀_pos.trans ha₀_lt_r₀)⟩)]
    have hexp : 2 * α - 3 + 1 = 2 * α - 2 := by ring
    rw [hexp]
    have hneg : 2 * α - 2 = -(2 * (1 - α)) := by ring
    have h1a : 1 - α ≠ 0 := by linarith
    rw [hneg]
    congr 1
    field_simp [h1a]
    ring
  have hr₀_pow_le : r₀ ^ (2 * α - 2) ≤ (2 : ℝ) ^ (2 * α - 2) * a₀ ^ (2 * α - 2) := by
    have hprod : 2 * a₀ ≤ r₀ := by linarith
    have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos zero_lt_two ha₀_pos) hprod
      (by linarith : 2 * α - 2 ≤ 0)
    rwa [Real.mul_rpow zero_le_two ha₀_pos.le] at hpow
  have ha₀_pow : a₀ ^ (2 * α - 2) = (P.b * Real.sqrt 2) ^ (2 * α - 2) * (P.T - t) ^ (α - 1) := by
    have ha₀_eq : a₀ = (P.b * Real.sqrt 2) * (P.T - t) ^ ((1 : ℝ) / 2) := by
      dsimp [a₀]
      rw [P.rescaleR_def, Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow (P.T - t)]
      ring
    rw [ha₀_eq, Real.mul_rpow (by positivity [P.b_pos]) (Real.rpow_nonneg hs_pos.le _),
      ← Real.rpow_mul hs_pos.le]
    congr 2; ring
  calc c * (P.T - t) ^ (α - 1)
      = 2 * Real.pi * ((P.beta ^ 2 / 4) *
          (((1 - (2 : ℝ) ^ (2 * α - 2)) * a₀ ^ (2 * α - 2)) / (2 * (1 - α)))) := by
        rw [ha₀_pow]; dsimp [c]; ring
    _ ≤ 2 * Real.pi * ((P.beta ^ 2 / 4) *
          ((a₀ ^ (2 * α - 2) - r₀ ^ (2 * α - 2)) / (2 * (1 - α)))) := by
        gcongr; linarith
    _ = 2 * Real.pi * ∫ r in Ioo a₀ r₀, (P.beta ^ 2 / 4) * r ^ (2 * α - 3) := by rw [heval]
    _ ≤ 2 * Real.pi * ∫ r in Ioo (0 : ℝ) 1,
          r * (deriv (fun ρ ↦ swirlAmp P α ρ t) r ^ 2 + swirlAmp P α r t ^ 2 / r ^ 2) :=
        mul_le_mul_of_nonneg_left hsub (by positivity [Real.pi_pos])

/-- Two-sided enstrophy rate `\eqref{eq:gradient-rate}` for $0 < \alpha < 1$. -/
theorem enstrophy_rate (P : AnnularBump) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ c C t₀ : ℝ, 0 < c ∧ 0 < C ∧ t₀ < P.T ∧ 0 ≤ t₀ ∧ ∀ t ∈ Ioo t₀ P.T,
      c * (P.T - t) ^ (α - 1) ≤
        (∫ x in cylinderSet, velGradNormSq (velGradOfField (fun y ↦ swirlVel P α (y, t)) x)) ∧
      (∫ x in cylinderSet, velGradNormSq (velGradOfField (fun y ↦ swirlVel P α (y, t)) x)) ≤
        C * (P.T - t) ^ (α - 1) := by
  obtain ⟨C, hC, hup⟩ := enstrophy_upper P hα0 hα1
  obtain ⟨c, hc, t₀, ht₀, ht₀0, hlow⟩ := enstrophy_lower P hα0 hα1
  exact ⟨c, C, t₀, hc, hC, ht₀, ht₀0, fun t ht ↦ ⟨hlow t ht, hup t ⟨ht₀0.trans ht.1.le, ht.2⟩⟩⟩


end Papers.arxiv_2608_11553
