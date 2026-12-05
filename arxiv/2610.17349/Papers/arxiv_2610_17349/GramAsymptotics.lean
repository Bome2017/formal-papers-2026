module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Dundulis, Ramūnas Garunkštis,
   Antanas Laurinčikas, Raivydas Šimėnas, "Higher derivatives of the Gram function",
   arXiv:2610.17349, https://arxiv.org/abs/2610.17349. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17349.ThetaAndS

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The Gram Function $t_u$ and Its Value and First-Derivative Asymptotics

This module defines the Gram function $t_u$ (`gram`) as the inverse of `RiemannSiegel.theta`
on $[7, \infty)$ solving $\vartheta(t_u) = (u - 1)\pi$ (`eq:gramimplicit`), establishes strict
monotonicity of $\vartheta$ on $[7, \infty)$, $C^\infty$ regularity of $t_u$ on
$(u_0, \infty)$ where $u_0 = \vartheta(7)/\pi + 1$, the value asymptotic (`eq:gramestimate`),
and the first-derivative asymptotic (`eq:gramfirstder`).

## Main declarations

- `Papers.arxiv_2610_17349.gramThreshold`, `Papers.arxiv_2610_17349.gram`,
  `Papers.arxiv_2610_17349.gram_def`, `Papers.arxiv_2610_17349.gramLeading`.
- `Papers.arxiv_2610_17349.deriv_theta_pos_of_seven_le`,
  `Papers.arxiv_2610_17349.strictMonoOn_theta_Ici_seven`.
- `Papers.arxiv_2610_17349.gram_mem_Ici`, `Papers.arxiv_2610_17349.theta_gram`
  (`eq:gramimplicit`), `Papers.arxiv_2610_17349.tendsto_gram_atTop`.
- `Papers.arxiv_2610_17349.contDiffOn_gram`, `Papers.arxiv_2610_17349.deriv_gram_eq`.
- `Papers.arxiv_2610_17349.isLittleO_gram_sub` (`eq:gramestimate`),
  `Papers.arxiv_2610_17349.isLittleO_deriv_gram_sub` (`eq:gramfirstder`).

## Source correspondence

Compiled source `gramderivatives.tex` (`arXiv:2610.17349`):
- Section 1 (`eq:gramimplicit`–`eq:gramfirstder`, lines 175–191): definition of $t_u$,
  `eq:gramestimate`, and `eq:gramfirstder`.
- Section 4 (`Using AI and Lean`, lines 507–517): `gram`, `gramLeading`.
-/

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2610_17349

public section

/-! ### Definition of the Gram function (`eq:gramimplicit`) -/

/-- Lower threshold $u_0 = \vartheta(7)/\pi + 1$ above which $t_u \ge 7$ is uniquely defined. -/
@[expose] noncomputable def gramThreshold : ℝ :=
  RiemannSiegel.theta 7 / Real.pi + 1

/-- Definitional formula for `gramThreshold`. -/
theorem gramThreshold_def :
    gramThreshold = RiemannSiegel.theta 7 / Real.pi + 1 := rfl

/-- The continuous Gram function $t_u$ defined as the inverse of $\vartheta$ on $[7, \infty)$
satisfying $\vartheta(t_u) = (u - 1)\pi$ (`eq:gramimplicit`). -/
@[expose] noncomputable def gram (u : ℝ) : ℝ :=
  Function.invFunOn RiemannSiegel.theta (Ici 7) ((u - 1) * Real.pi)

@[simp]
theorem gram_def (u : ℝ) :
    gram u = Function.invFunOn RiemannSiegel.theta (Ici 7) ((u - 1) * Real.pi) := rfl

/-- Leading asymptotic coefficient $(-1)^{n+1} 2\pi (n-2)! / (u^{n-1} \log^2 u)$ of $t_u^{(n)}$. -/
@[expose] noncomputable def gramLeading (n : ℕ) (u : ℝ) : ℝ :=
  (-1 : ℝ) ^ (n + 1) * (2 * Real.pi) * ((n - 2).factorial : ℝ) /
    (u ^ (n - 1) * Real.log u ^ 2)

/-- Definitional formula for `gramLeading`. -/
theorem gramLeading_def (n : ℕ) (u : ℝ) :
    gramLeading n u =
      (-1 : ℝ) ^ (n + 1) * (2 * Real.pi) * ((n - 2).factorial : ℝ) /
        (u ^ (n - 1) * Real.log u ^ 2) := rfl

/-! ### Monotonicity of $\vartheta(t)$ for $t \ge 7$ and basic properties of $t_u$ -/

/-- For every $t \ge 7$, $\vartheta'(t) > 0$. -/
theorem deriv_theta_pos_of_seven_le {t : ℝ} (ht : 7 ≤ t) :
    0 < deriv RiemannSiegel.theta t := by
  have ht0 : 0 < t := by linarith
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpi_lt : 2 * Real.pi < 6.3 := by linarith [Real.pi_lt_d2]
  have hratio : 10 / 9 ≤ t / (2 * Real.pi) := by
    rw [le_div_iff₀ hpi]
    linarith
  have hlog : 1 / 10 ≤ Real.log (t / (2 * Real.pi)) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos ht0 hpi)
    have hinv : (t / (2 * Real.pi))⁻¹ ≤ 9 / 10 := by
      rw [inv_le_comm₀ (div_pos ht0 hpi) (by norm_num)]
      linarith
    linarith
  have herr := abs_deriv_theta_sub_log_le (by linarith : 1 ≤ t)
  have herr_lt : 17 / (16 * t ^ 2) < 1 / 20 := by
    have hsq : 49 ≤ t ^ 2 := by nlinarith
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have habs := (abs_le.mp herr).1
  linarith

/-- $\vartheta$ is strictly increasing on $[7, \infty)$. -/
theorem strictMonoOn_theta_Ici_seven :
    StrictMonoOn RiemannSiegel.theta (Ici 7) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 7) RiemannSiegel.continuous_theta.continuousOn ?_
  intro x hx
  rw [interior_Ici] at hx
  exact deriv_theta_pos_of_seven_le (le_of_lt hx)

private lemma exists_theta_eq {u : ℝ} (hu : gramThreshold ≤ u) :
    ∃ t ∈ Ici (7 : ℝ), RiemannSiegel.theta t = (u - 1) * Real.pi := by
  have hlo : RiemannSiegel.theta 7 ≤ (u - 1) * Real.pi := by
    dsimp [gramThreshold] at hu
    have hpi : 0 < Real.pi := Real.pi_pos
    have h1 : RiemannSiegel.theta 7 / Real.pi ≤ u - 1 := by linarith
    exact (div_le_iff₀ hpi).mp h1
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (RiemannSiegel.tendsto_theta_atTop.eventually_ge_atTop ((u - 1) * Real.pi))
  let b : ℝ := max 7 B
  have hb7 : 7 ≤ b := le_max_left 7 B
  have hhi : (u - 1) * Real.pi ≤ RiemannSiegel.theta b := hB b (le_max_right 7 B)
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc hb7
    RiemannSiegel.continuous_theta.continuousOn ⟨hlo, hhi⟩
  exact ⟨t, ht_mem.1, ht_eq⟩

/-- For $u \ge \vartheta(7)/\pi + 1$, $t_u \ge 7$. -/
theorem gram_mem_Ici {u : ℝ} (hu : gramThreshold ≤ u) :
    7 ≤ gram u :=
  Function.invFunOn_mem (exists_theta_eq hu)

/-- **Equation (`eq:gramimplicit`)**: For $u \ge \vartheta(7)/\pi + 1$,
$\vartheta(t_u) = (u - 1)\pi$. -/
theorem theta_gram {u : ℝ} (hu : gramThreshold ≤ u) :
    RiemannSiegel.theta (gram u) = (u - 1) * Real.pi :=
  Function.invFunOn_eq (exists_theta_eq hu)

/-- Left inverse property $t_{\vartheta(t)/\pi + 1} = t$ for $t \ge 7$. -/
theorem gram_theta {t : ℝ} (ht : 7 ≤ t) :
    gram (RiemannSiegel.theta t / Real.pi + 1) = t := by
  have harg : (RiemannSiegel.theta t / Real.pi + 1 - 1) * Real.pi = RiemannSiegel.theta t := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [gram_def, harg]
  exact strictMonoOn_theta_Ici_seven.injOn.leftInvOn_invFunOn ht

/-- $t_u$ is strictly increasing on $[u_0, \infty)$. -/
theorem strictMonoOn_gram :
    StrictMonoOn gram (Ici gramThreshold) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  by_contra hle
  push Not at hle
  have hmono := strictMonoOn_theta_Ici_seven.monotoneOn (gram_mem_Ici hu₂) (gram_mem_Ici hu₁) hle
  rw [theta_gram hu₂, theta_gram hu₁] at hmono
  have : (u₁ - 1) * Real.pi < (u₂ - 1) * Real.pi :=
    mul_lt_mul_of_pos_right (by linarith) Real.pi_pos
  linarith

/-- $t_u \to +\infty$ as $u \to +\infty$. -/
theorem tendsto_gram_atTop :
    Tendsto gram atTop atTop := by
  rw [tendsto_atTop]
  intro M
  let T : ℝ := max 7 M
  have hT7 : 7 ≤ T := le_max_left 7 M
  let U : ℝ := RiemannSiegel.theta T / Real.pi + 1
  have hU0 : gramThreshold ≤ U := by
    dsimp [gramThreshold, U]
    have hle := strictMonoOn_theta_Ici_seven.monotoneOn (le_rfl : (7 : ℝ) ∈ Ici 7) hT7 hT7
    exact add_le_add_left (div_le_div_of_nonneg_right hle Real.pi_pos.le) 1
  filter_upwards [eventually_ge_atTop U] with u hu
  have hu0 : gramThreshold ≤ u := le_trans hU0 hu
  have hmon := strictMonoOn_gram.monotoneOn hU0 hu0 hu
  rw [gram_theta hT7] at hmon
  exact le_trans (le_max_right 7 M) hmon

/-! ### Smoothness and first derivative of $t_u$ -/

private lemma gram_eventuallyEq_localInverse {u : ℝ} (hu : gramThreshold < u) :
    ∃ (hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) RiemannSiegel.theta (gram u))
      (f' : ℝ ≃L[ℝ] ℝ) (hf' : HasFDerivAt RiemannSiegel.theta (f' : ℝ →L[ℝ] ℝ) (gram u)),
      gram =ᶠ[nhds u] fun v : ℝ ↦ hf.localInverse hf' (by simp) ((v - 1) * Real.pi) := by
  have hu0 : gramThreshold ≤ u := le_of_lt hu
  have ht7 : 7 < gram u := by
    refine lt_of_le_of_ne (gram_mem_Ici hu0) fun heq ↦ ?_
    have hth := theta_gram hu0
    rw [← heq] at hth
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hu_eq : u = gramThreshold := by
      dsimp [gramThreshold]
      calc
        u = (u - 1) * Real.pi / Real.pi + 1 := by field_simp [hpi]; ring
        _ = RiemannSiegel.theta 7 / Real.pi + 1 := by rw [hth]
    linarith
  have hf : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) RiemannSiegel.theta (gram u) :=
    contDiffOn_riemannSiegelTheta.contDiffAt (Ioi_mem_nhds (by linarith))
  let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ
    (Units.mk0 (deriv RiemannSiegel.theta (gram u))
      (ne_of_gt (deriv_theta_pos_of_seven_le (le_of_lt ht7))))
  have hf' : HasFDerivAt RiemannSiegel.theta (f' : ℝ →L[ℝ] ℝ) (gram u) := by
    have hd : HasDerivAt RiemannSiegel.theta (deriv RiemannSiegel.theta (gram u)) (gram u) :=
      (RiemannSiegel.differentiable_theta (gram u)).hasDerivAt
    convert hd.hasFDerivAt using 1
    ext
    simp [f', ContinuousLinearEquiv.unitsEquivAut, mul_comm]
  refine ⟨hf, f', hf', ?_⟩
  let g := hf.localInverse hf' (by simp)
  have hg_cont : ContinuousAt g (RiemannSiegel.theta (gram u)) :=
    (hf.to_localInverse hf' (by simp)).continuousAt
  have hlin_cont : ContinuousAt (fun v : ℝ ↦ (v - 1) * Real.pi) u := by fun_prop
  have hcomp_cont : ContinuousAt (fun v : ℝ ↦ g ((v - 1) * Real.pi)) u :=
    hg_cont.comp_of_eq hlin_cont (theta_gram hu0).symm
  have hg_at_u : g ((u - 1) * Real.pi) = gram u := by
    rw [← theta_gram hu0]
    exact hf.localInverse_apply_image hf' (by simp)
  have hgt7_nhds : ∀ᶠ v in nhds u, 7 < g ((v - 1) * Real.pi) :=
    hcomp_cont.tendsto.eventually (Ioi_mem_nhds (by rw [hg_at_u]; exact ht7))
  have hright : ∀ᶠ y in nhds (RiemannSiegel.theta (gram u)), RiemannSiegel.theta (g y) = y :=
    (hf.hasStrictFDerivAt hf' (by simp)).eventually_right_inverse
  have hright_u : ∀ᶠ v in nhds u,
      RiemannSiegel.theta (g ((v - 1) * Real.pi)) = (v - 1) * Real.pi := by
    have hright' : ∀ᶠ y in nhds ((u - 1) * Real.pi), RiemannSiegel.theta (g y) = y := by
      rwa [theta_gram hu0] at hright
    exact hlin_cont.tendsto.eventually hright'
  filter_upwards [hgt7_nhds, hright_u] with v hv7 hveq
  have hv_mem : g ((v - 1) * Real.pi) ∈ Ici (7 : ℝ) := le_of_lt hv7
  dsimp only [g] at hv_mem hveq ⊢
  rw [gram_def]
  conv_lhs => rw [← hveq]
  exact strictMonoOn_theta_Ici_seven.injOn.leftInvOn_invFunOn hv_mem

/-- $t_u$ is $C^\infty$ on $(u_0, \infty)$. -/
theorem contDiffOn_gram :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) gram (Ioi gramThreshold) := by
  intro u (hu : gramThreshold < u)
  obtain ⟨hf, f', hf', hev⟩ := gram_eventuallyEq_localInverse hu
  have hinv_cont : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (hf.localInverse hf' (by simp)) ((u - 1) * Real.pi) := by
    rw [← theta_gram (le_of_lt hu)]
    exact hf.to_localInverse hf' (by simp)
  have hloc : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun v : ℝ ↦ hf.localInverse hf' (by simp) ((v - 1) * Real.pi)) u :=
    hinv_cont.comp u ((contDiffAt_id.sub contDiffAt_const).mul contDiffAt_const)
  exact (hloc.congr_of_eventuallyEq hev).contDiffWithinAt

/-- First derivative $t_u' = \pi / \vartheta'(t_u)$ for $u > u_0$. -/
theorem deriv_gram_eq {u : ℝ} (hu : gramThreshold < u) :
    deriv gram u = Real.pi / deriv RiemannSiegel.theta (gram u) := by
  have hdiff_gram : DifferentiableAt ℝ gram u :=
    (contDiffOn_gram.contDiffAt (Ioi_mem_nhds hu)).differentiableAt (by decide)
  have hdiff_theta : DifferentiableAt ℝ RiemannSiegel.theta (gram u) :=
    RiemannSiegel.differentiable_theta (gram u)
  have hcomp : HasDerivAt (fun v : ℝ ↦ RiemannSiegel.theta (gram v))
      (deriv RiemannSiegel.theta (gram u) * deriv gram u) u :=
    HasDerivAt.comp u hdiff_theta.hasDerivAt hdiff_gram.hasDerivAt
  have hev : (fun v : ℝ ↦ RiemannSiegel.theta (gram v)) =ᶠ[nhds u]
      fun v : ℝ ↦ (v - 1) * Real.pi := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact theta_gram (le_of_lt hv)
  have hlin : HasDerivAt (fun v : ℝ ↦ (v - 1) * Real.pi) Real.pi u := by
    simpa using ((hasDerivAt_id u).sub_const 1).mul_const Real.pi
  have heq_deriv : deriv RiemannSiegel.theta (gram u) * deriv gram u = Real.pi :=
    (hcomp.congr_of_eventuallyEq hev.symm).unique hlin
  have hpos := deriv_theta_pos_of_seven_le (gram_mem_Ici (le_of_lt hu))
  exact eq_div_of_mul_eq (ne_of_gt hpos) (by linarith [heq_deriv])

/-! ### Value and first-derivative asymptotics (`eq:gramestimate` and `eq:gramfirstder`) -/

private lemma abs_log_one_sub_le_of_le_half {r : ℝ} (hr : r ≤ 1 / 2) :
    |Real.log (1 - r)| ≤ 2 * |r| := by
  have hpos : 0 < 1 - r := by linarith
  have hup : Real.log (1 - r) ≤ -r := by
    have h := Real.log_le_sub_one_of_pos hpos
    linarith
  have hlo : -2 * |r| ≤ Real.log (1 - r) := by
    have h := Real.one_sub_inv_le_log_of_pos hpos
    have hmul : 1 ≤ (1 - r) * (1 + 2 * |r|) := by
      rcases le_total 0 r with hr0 | hr0
      · rw [abs_of_nonneg hr0]
        nlinarith
      · rw [abs_of_nonpos hr0]
        nlinarith
    have hinv : (1 - r)⁻¹ ≤ 1 + 2 * |r| := by
      calc
        (1 - r)⁻¹ ≤ (1 - r)⁻¹ * ((1 - r) * (1 + 2 * |r|)) :=
          le_mul_of_one_le_right (by positivity) hmul
        _ = 1 + 2 * |r| := by field_simp [hpos.ne']
    linarith [neg_abs_le r]
  rw [abs_le]
  refine ⟨by linarith, ?_⟩
  linarith [neg_le_abs r]

private lemma gram_ratio_err_eventually :
    ∀ᶠ u in atTop,
      |2 * Real.pi * u / gram u - (Real.log (gram u) - Real.log (2 * Real.pi) - 1)| ≤
        16 / gram u := by
  have hpi : 0 < 2 * Real.pi := by positivity
  filter_upwards [eventually_ge_atTop (max gramThreshold 1)] with u hu
  have hu0 : gramThreshold ≤ u := le_trans (le_max_left _ _) hu
  have ht7 : 7 ≤ gram u := gram_mem_Ici hu0
  have ht0 : 0 < gram u := by linarith
  have hst := RiemannSiegel.abs_theta_sub_asymp_le ht0
  rw [theta_gram hu0, Real.log_div ht0.ne' (by positivity),
    Real.log_mul hpi.ne' (Real.exp_ne_zero 1), Real.log_exp] at hst
  have hdiff : 2 * Real.pi * u / gram u - (Real.log (gram u) - Real.log (2 * Real.pi) - 1) =
      (2 / gram u) * ((u - 1) * Real.pi -
        ((gram u / 2) * (Real.log (gram u) - (Real.log (2 * Real.pi) + 1)) -
          Real.pi / 8)) + (7 * Real.pi / 4) / gram u := by
    field_simp [ht0.ne']
    ring
  rw [hdiff]
  have hpi_lt : 7 * Real.pi / 4 ≤ 6 := by linarith [Real.pi_lt_d2]
  have h7pi_nn : 0 ≤ (7 * Real.pi / 4) / gram u := by
    have := Real.pi_pos
    positivity
  calc
    |(2 / gram u) * ((u - 1) * Real.pi -
          ((gram u / 2) * (Real.log (gram u) - (Real.log (2 * Real.pi) + 1)) -
            Real.pi / 8)) + (7 * Real.pi / 4) / gram u|
        ≤ |(2 / gram u) * ((u - 1) * Real.pi -
            ((gram u / 2) * (Real.log (gram u) - (Real.log (2 * Real.pi) + 1)) -
              Real.pi / 8))| + |(7 * Real.pi / 4) / gram u| := abs_add_le _ _
    _ = (2 / gram u) * |(u - 1) * Real.pi -
            ((gram u / 2) * (Real.log (gram u) - (Real.log (2 * Real.pi) + 1)) -
              Real.pi / 8)| + (7 * Real.pi / 4) / gram u := by
          rw [abs_mul, abs_of_pos (by positivity), abs_of_nonneg h7pi_nn]
    _ ≤ (2 / gram u) * (5 / gram u) + 6 / gram u := by gcongr
    _ = 10 / gram u ^ 2 + 6 / gram u := by ring
    _ ≤ 10 / gram u + 6 / gram u := by
          have hsq : gram u ≤ gram u ^ 2 := by nlinarith
          gcongr
    _ = 16 / gram u := by ring

private lemma gram_log_bounds_eventually :
    ∀ᶠ u in atTop,
      (1 / 2) * Real.log u ≤ Real.log (gram u) ∧ Real.log (gram u) ≤ 2 * Real.log u ∧
      (gram u)⁻¹ ≤ (2 / Real.pi) * (Real.log u / u) := by
  have h_large : ∀ᶠ u in atTop,
      Real.exp (2 * (Real.log (2 * Real.pi) + 5)) ≤ gram u ∧ Real.exp 64 ≤ u :=
    (tendsto_gram_atTop.eventually_ge_atTop _).and (eventually_ge_atTop (Real.exp 64))
  filter_upwards [gram_ratio_err_eventually, h_large,
    eventually_ge_atTop (max gramThreshold 1)] with u herr hlt hu
  have hu0 : gramThreshold ≤ u := le_trans (le_max_left _ _) hu
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 64) hlt.2
  have ht7 : 7 ≤ gram u := gram_mem_Ici hu0
  have ht0 : 0 < gram u := by linarith
  have hlogt_ge : 2 * (Real.log (2 * Real.pi) + 5) ≤ Real.log (gram u) := by
    have := Real.log_le_log (Real.exp_pos _) hlt.1
    rwa [Real.log_exp] at this
  have hpi_log_nonneg : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by linarith [Real.two_le_pi])
  have h16 : 16 / gram u ≤ 3 := by
    rw [div_le_iff₀ ht0]
    linarith
  have habs := abs_le.mp herr
  have hrat_lo : (1 / 2) * Real.log (gram u) ≤ 2 * Real.pi * u / gram u := by linarith
  have hrat_hi : 2 * Real.pi * u / gram u ≤ 2 * Real.log (gram u) := by linarith
  have hlogt_pos : 1 ≤ Real.log (gram u) := by
    have : 1 ≤ Real.log (2 * Real.pi) := (Real.le_log_iff_exp_le (by positivity)).mpr
      (by linarith [Real.two_le_pi, Real.exp_one_lt_d9])
    linarith
  have h2_lo : (1 / 2) * Real.log (gram u) * gram u ≤ 2 * Real.pi * u :=
    (le_div_iff₀ ht0).mp hrat_lo
  have h3 : gram u ≤ 4 * Real.pi * u := by nlinarith
  have hlogt_le1 : Real.log (gram u) ≤ Real.log (4 * Real.pi * u) :=
    Real.log_le_log ht0 h3
  rw [Real.log_mul (by positivity) hu_pos.ne'] at hlogt_le1
  have hlogu_ge64 : 64 ≤ Real.log u := by
    have := Real.log_le_log (Real.exp_pos 64) hlt.2
    rwa [Real.log_exp] at this
  have hlog4pi : Real.log (4 * Real.pi) ≤ 4 := by
    have h1' : 4 * Real.pi ≤ 13 := by linarith [Real.pi_lt_d2]
    have h2' : (13 : ℝ) ≤ Real.exp 4 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    exact (Real.log_le_iff_le_exp (by positivity)).mpr (le_trans h1' h2')
  have hlogt_le2 : Real.log (gram u) ≤ 2 * Real.log u := by linarith
  have h4 : 2 * Real.pi * u ≤ 2 * Real.log (gram u) * gram u := (div_le_iff₀ ht0).mp hrat_hi
  have h5 : (Real.pi / 2) * (u / Real.log u) ≤ gram u := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  have hlogt_ge_half : (1 / 2) * Real.log u ≤ Real.log (gram u) := by
    have hlog5 := Real.log_le_log (by positivity) h5
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_div hu_pos.ne' (by linarith : Real.log u ≠ 0)] at hlog5
    have hloglog : Real.log (Real.log u) ≤ (1 / 4) * Real.log u := by
      have h := Real.log_le_rpow_div (by linarith : 0 ≤ Real.log u) (by norm_num : (0 : ℝ) < 1 / 2)
      have hll_nn : 0 ≤ Real.log (Real.log u) := Real.log_nonneg (by linarith)
      have hsq : Real.log (Real.log u) ^ 2 ≤ 4 * Real.log u := by
        calc
          Real.log (Real.log u) ^ 2 ≤ ((Real.log u) ^ (1 / 2 : ℝ) / (1 / 2)) ^ 2 :=
            pow_le_pow_left₀ hll_nn h 2
          _ = 4 * ((Real.log u) ^ (1 / 2 : ℝ)) ^ 2 := by ring
          _ = 4 * Real.log u := by
            rw [← Real.rpow_natCast ((Real.log u) ^ (1 / 2 : ℝ)) 2,
              ← Real.rpow_mul (by linarith)]
            norm_num
      by_contra hlt_q
      push Not at hlt_q
      have h1 : ((1 / 4) * Real.log u) ^ 2 < Real.log (Real.log u) ^ 2 :=
        sq_lt_sq' (by linarith) hlt_q
      have h2 : (1 / 16) * Real.log u ^ 2 = ((1 / 4) * Real.log u) ^ 2 := by ring
      have h3' : 4 * Real.log u ≤ (1 / 16) * Real.log u ^ 2 := by
        have h16l : 4 ≤ (1 / 16) * Real.log u := by linarith
        nlinarith [sq_nonneg (Real.log u)]
      linarith
    have hlogpi2 : -1 ≤ Real.log (Real.pi / 2) := by
      have : 1 ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
      have := Real.log_nonneg this
      linarith
    linarith
  refine ⟨hlogt_ge_half, hlogt_le2, ?_⟩
  rw [inv_le_comm₀ ht0 (by positivity)]
  convert h5 using 1
  field_simp [Real.pi_ne_zero]

private lemma isBigO_log_gram_sub_log_u :
    (fun u : ℝ ↦ Real.log (gram u) - Real.log (2 * Real.pi) -
      (Real.log u - Real.log (Real.log u)))
      =O[atTop] (fun u : ℝ ↦ Real.log (Real.log u) / Real.log u) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [isBigO_iff]
  refine ⟨36, ?_⟩
  filter_upwards [gram_ratio_err_eventually, gram_log_bounds_eventually,
    eventually_ge_atTop (max gramThreshold (Real.exp 24))] with u herr hlb hu
  have hu0 : gramThreshold ≤ u := le_trans (le_max_left _ _) hu
  have hu24 : Real.exp 24 ≤ u := le_trans (le_max_right _ _) hu
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 24) hu24
  have ht7 : 7 ≤ gram u := gram_mem_Ici hu0
  have ht_pos : 0 < gram u := by linarith
  have hlogu_ge24 : 24 ≤ Real.log u := by
    have := Real.log_le_log (Real.exp_pos 24) hu24
    rwa [Real.log_exp] at this
  have hlogt_ge12 : 12 ≤ Real.log (gram u) := by linarith [hlb.1]
  have hlogt_pos : 0 < Real.log (gram u) := by linarith
  have hloglog_ge1 : 1 ≤ Real.log (Real.log u) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hpi_log_le2 : Real.log (2 * Real.pi) ≤ 2 := by
    have h1 : 2 * Real.pi ≤ 6.3 := by linarith [Real.pi_lt_d2]
    have h2 : (6.3 : ℝ) ≤ Real.exp 2 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    exact (Real.log_le_iff_le_exp (by positivity)).mpr (le_trans h1 h2)
  have hpi_log_nonneg : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by linarith [Real.two_le_pi])
  set t := gram u
  let q : ℝ := 1 - (2 * Real.pi * u / t) / Real.log t
  have hq_abs : |q| ≤ 6 / Real.log t := by
    have hq_eq : q = (Real.log (2 * Real.pi) + 1 -
        (2 * Real.pi * u / t - (Real.log t - Real.log (2 * Real.pi) - 1))) /
        Real.log t := by
      dsimp [q]
      field_simp [hlogt_pos.ne']
      ring
    rw [hq_eq, abs_div, abs_of_pos hlogt_pos]
    have h16 : 16 / t ≤ 3 := by
      rw [div_le_iff₀ ht_pos]
      linarith
    have habs := abs_le.mp herr
    refine div_le_div_of_nonneg_right ?_ hlogt_pos.le
    rw [abs_le]
    constructor <;> linarith
  have hq_half : q ≤ 1 / 2 := by
    have : |q| ≤ 1 / 2 := le_trans hq_abs (by
      rw [div_le_iff₀ hlogt_pos]
      linarith)
    exact (abs_le.mp this).2
  have hlog1q : |Real.log (1 - q)| ≤ 24 / Real.log u := by
    calc
      |Real.log (1 - q)| ≤ 2 * |q| := abs_log_one_sub_le_of_le_half hq_half
      _ ≤ 2 * (6 / Real.log t) := mul_le_mul_of_nonneg_left hq_abs (by norm_num)
      _ = 12 / Real.log t := by ring
      _ ≤ 24 / Real.log u := by
            rw [div_le_div_iff₀ hlogt_pos (by linarith)]
            linarith [hlb.1]
  have h1q_pos : 0 < 1 - q := by linarith
  have hprod_eq : 2 * Real.pi * u / t = Real.log t * (1 - q) := by
    dsimp [q]
    field_simp [hlogt_pos.ne']
    ring
  have hlog_prod := congrArg Real.log hprod_eq
  rw [Real.log_div (by positivity) ht_pos.ne', Real.log_mul (by positivity) hu_pos.ne',
    Real.log_mul hlogt_pos.ne' h1q_pos.ne'] at hlog_prod
  let r : ℝ := 1 - Real.log t / Real.log u
  have hr_half : r ≤ 1 / 2 := by
    dsimp [r]
    have hdiv : 1 / 2 ≤ Real.log t / Real.log u := by
      rw [le_div_iff₀ (by linarith)]
      linarith [hlb.1]
    linarith
  have hlogt_sub_logu : |Real.log t - Real.log u| ≤ 5 * Real.log (Real.log u) := by
    have hloglog_t_pos : 0 < Real.log (Real.log t) :=
      Real.log_pos (by linarith)
    have hloglog_t_le : Real.log (Real.log t) ≤ 2 * Real.log (Real.log u) := by
      have h1 : Real.log t ≤ Real.log u ^ 2 := by
        have : 2 ≤ Real.log u := by linarith
        nlinarith [hlb.2.1]
      calc
        Real.log (Real.log t) ≤ Real.log (Real.log u ^ 2) :=
          Real.log_le_log hlogt_pos h1
        _ = 2 * Real.log (Real.log u) := by
          rw [Real.log_pow]
          norm_num
    have h1q_le1 : |Real.log (1 - q)| ≤ 1 := le_trans hlog1q (by
      rw [div_le_iff₀ (by linarith)]
      linarith)
    have habs1q := abs_le.mp h1q_le1
    rw [abs_le]
    constructor <;> linarith
  have hr_abs : |r| ≤ 5 * (Real.log (Real.log u) / Real.log u) := by
    have hr_eq : r = -(Real.log t - Real.log u) / Real.log u := by
      dsimp [r]
      field_simp [(by linarith : Real.log u ≠ 0)]
      ring
    rw [hr_eq, abs_div, abs_neg, abs_of_pos (by linarith : 0 < Real.log u), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hlogt_sub_logu (by linarith)
  have h1r_eq : 1 - r = Real.log t / Real.log u := by
    dsimp [r]
    ring
  have hlog_div_r := congrArg Real.log h1r_eq
  rw [Real.log_div hlogt_pos.ne' (by linarith : Real.log u ≠ 0)] at hlog_div_r
  have hloglog_diff : |Real.log (Real.log t) - Real.log (Real.log u)| ≤
      10 * (Real.log (Real.log u) / Real.log u) := by
    rw [← hlog_div_r]
    exact le_trans (abs_log_one_sub_le_of_le_half hr_half) (by linarith)
  have hlog1q_scaled : |Real.log (1 - q)| ≤ 24 * (Real.log (Real.log u) / Real.log u) := by
    refine le_trans hlog1q ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hdiv_pos : 0 < Real.log (Real.log u) / Real.log u :=
    div_pos (by linarith [hloglog_ge1]) (by linarith [hlogu_ge24])
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hdiv_pos]
  have hident : Real.log (gram u) - Real.log (2 * Real.pi) - (Real.log u - Real.log (Real.log u)) =
      -(Real.log (Real.log (gram u)) - Real.log (Real.log u)) - Real.log (1 - q) := by
    linarith
  rw [hident]
  have htri : |-(Real.log (Real.log (gram u)) - Real.log (Real.log u)) - Real.log (1 - q)| ≤
      |Real.log (Real.log (gram u)) - Real.log (Real.log u)| + |Real.log (1 - q)| := by
    calc
      |-(Real.log (Real.log (gram u)) - Real.log (Real.log u)) - Real.log (1 - q)|
          ≤ |-(Real.log (Real.log (gram u)) - Real.log (Real.log u))| + |Real.log (1 - q)| :=
            abs_sub _ _
      _ = |Real.log (Real.log (gram u)) - Real.log (Real.log u)| + |Real.log (1 - q)| := by
            rw [abs_neg]
  linarith

private lemma tendsto_zero_isLittleO_one {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    f =o[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [hf.eventually (Metric.ball_mem_nhds (0 : ℝ) hc)] with u hu
  simpa [Real.norm_eq_abs] using hu.le

private lemma isLittleO_loglog_sq_div_log_sq :
    (fun u : ℝ ↦ (Real.log (Real.log u) / Real.log u) ^ 2)
      =o[atTop] (fun u : ℝ ↦ Real.log (Real.log u) / Real.log u) := by
  have hlim : Tendsto (fun u : ℝ ↦ Real.log (Real.log u) / Real.log u) atTop (𝓝 0) := by
    have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      Real.tendsto_log_atTop
    refine h0.congr fun u ↦ ?_
    simp [Function.comp_apply]
  have hlo : (fun u : ℝ ↦ Real.log (Real.log u) / Real.log u) =o[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    tendsto_zero_isLittleO_one hlim
  have hmul := hlo.mul_isBigO (isBigO_refl (fun u : ℝ ↦ Real.log (Real.log u) / Real.log u) atTop)
  refine hmul.congr' ?_ ?_
  · filter_upwards with u
    ring
  · filter_upwards with u
    ring

private lemma isLittleO_inv_one_sub {E : ℝ → ℝ}
    (hE_lo : E =o[atTop] (fun u : ℝ ↦ Real.log (Real.log u) / Real.log u)) :
    (fun u : ℝ ↦
        (1 - Real.log (Real.log u) / Real.log u + E u)⁻¹ -
          (1 + Real.log (Real.log u) / Real.log u))
      =o[atTop] (fun u : ℝ ↦ Real.log (Real.log u) / Real.log u) := by
  let x : ℝ → ℝ := fun u ↦ Real.log (Real.log u) / Real.log u - E u
  have hx_bigO : x =O[atTop] (fun u : ℝ ↦ Real.log (Real.log u) / Real.log u) :=
    (isBigO_refl _ atTop).sub hE_lo.isBigO
  have hx_tendsto : Tendsto x atTop (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ ↦ Real.log (Real.log u) / Real.log u) atTop (𝓝 0) := by
      have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        Real.tendsto_log_atTop
      refine h.congr fun u ↦ ?_
      simp [Function.comp_apply]
    have hE0 : Tendsto E atTop (𝓝 0) := hE_lo.tendsto_zero_of_tendsto h0
    simpa [x] using h0.sub hE0
  have hx_half : ∀ᶠ u in atTop, |x u| ≤ 1 / 2 := by
    filter_upwards [hx_tendsto.eventually
      (Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))] with u hu
    simpa [Real.dist_eq] using hu
  have hx2_lo : (fun u : ℝ ↦ x u ^ 2 / (1 - x u)) =o[atTop]
      (fun u : ℝ ↦ Real.log (Real.log u) / Real.log u) := by
    have hsq : (fun u : ℝ ↦ x u ^ 2) =O[atTop]
        (fun u : ℝ ↦ (Real.log (Real.log u) / Real.log u) ^ 2) := by
      simpa [sq] using hx_bigO.mul hx_bigO
    have hdiv : (fun u : ℝ ↦ x u ^ 2 / (1 - x u)) =O[atTop] (fun u : ℝ ↦ x u ^ 2) := by
      rw [isBigO_iff]
      refine ⟨2, ?_⟩
      filter_upwards [hx_half] with u hu
      have h1x : 1 / 2 ≤ 1 - x u := by linarith [(abs_le.mp hu).2]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < 1 - x u), Real.norm_eq_abs,
        div_le_iff₀ (by linarith : 0 < 1 - x u)]
      nlinarith [abs_nonneg (x u ^ 2)]
    exact (hdiv.trans hsq).trans_isLittleO isLittleO_loglog_sq_div_log_sq
  refine (hx2_lo.sub hE_lo).congr' ?_ EventuallyEq.rfl
  filter_upwards [hx_half] with u hu
  have h1x_ne : 1 - x u ≠ 0 := by linarith [(abs_le.mp hu).2]
  have h1x_eq : 1 - Real.log (Real.log u) / Real.log u + E u = 1 - x u := by
    dsimp [x]
    ring
  rw [h1x_eq]
  field_simp [h1x_ne]
  ring

private lemma isBigO_log_div_sq_isLittleO {f : ℝ → ℝ}
    (hf : f =O[atTop] (fun u : ℝ ↦ Real.log (Real.log u) / Real.log u ^ 2)) :
    f =o[atTop] (fun u : ℝ ↦ Real.log (Real.log u) / Real.log u) := by
  refine hf.trans_isLittleO ?_
  have hinv : (fun u : ℝ ↦ (Real.log u)⁻¹) =o[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    tendsto_zero_isLittleO_one (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  have hmul := (isBigO_refl (fun u : ℝ ↦ Real.log (Real.log u) / Real.log u) atTop).mul_isLittleO
    hinv
  refine hmul.congr' ?_ ?_
  · filter_upwards with u
    field_simp
  · filter_upwards with u
    ring

/-- **Equation (`eq:gramestimate`)**:
$t_u = \frac{2\pi u}{\log u} \left(1 + (1 + o(1)) \frac{\log\log u}{\log u}\right)$
as $u \to +\infty$. -/
theorem isLittleO_gram_sub :
    (fun u : ℝ ↦ gram u - (2 * Real.pi * u / Real.log u) *
        (1 + Real.log (Real.log u) / Real.log u))
      =o[atTop] (fun u : ℝ ↦ (2 * Real.pi * u / Real.log u) *
        (Real.log (Real.log u) / Real.log u)) := by
  let E : ℝ → ℝ := fun u ↦
    ((2 * Real.pi * u / gram u - (Real.log (gram u) - Real.log (2 * Real.pi) - 1)) +
      (Real.log (gram u) - Real.log (2 * Real.pi) - (Real.log u - Real.log (Real.log u))) - 1) /
      Real.log u
  have hE_lo : E =o[atTop] (fun u : ℝ ↦ Real.log (Real.log u) / Real.log u) := by
    have h1 : (fun u : ℝ ↦ 2 * Real.pi * u / gram u -
        (Real.log (gram u) - Real.log (2 * Real.pi) - 1)) =O[atTop]
        (fun u : ℝ ↦ Real.log (Real.log u) / Real.log u) := by
      rw [isBigO_iff]
      refine ⟨16, ?_⟩
      filter_upwards [gram_ratio_err_eventually, gram_log_bounds_eventually,
        eventually_ge_atTop (max gramThreshold (Real.exp 8))] with u herr hlb hu
      have hu0 : gramThreshold ≤ u := le_trans (le_max_left _ _) hu
      have hu8 : Real.exp 8 ≤ u := le_trans (le_max_right _ _) hu
      have ht7 : 7 ≤ gram u := gram_mem_Ici hu0
      have ht0 : 0 < gram u := by linarith
      have hlogu8 : 8 ≤ Real.log u := by
        have := Real.log_le_log (Real.exp_pos 8) hu8
        rwa [Real.log_exp] at this
      have hloglog1 : 1 ≤ Real.log (Real.log u) :=
        (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
      have hdiv_pos : 0 < Real.log (Real.log u) / Real.log u :=
        div_pos (by linarith [hloglog1]) (by linarith [hlogu8])
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hdiv_pos]
      have h_u_ge : Real.log u ≤ gram u := by
        have hexp_le : Real.log u ≤ Real.exp ((1 / 2) * Real.log u) := by
          have h := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ (1 / 2) * Real.log u) 3
          norm_num [Finset.sum_range_succ, Nat.factorial] at h
          nlinarith [sq_nonneg (Real.log u)]
        have hexp_t : Real.exp ((1 / 2) * Real.log u) ≤ gram u := by
          calc
            Real.exp ((1 / 2) * Real.log u) ≤ Real.exp (Real.log (gram u)) :=
              Real.exp_le_exp.mpr hlb.1
            _ = gram u := Real.exp_log ht0
        exact le_trans hexp_le hexp_t
      have hinv_u : 16 / gram u ≤ 16 * (Real.log (Real.log u) / Real.log u) := by
        calc
          16 / gram u ≤ 16 / Real.log u :=
            div_le_div_of_nonneg_left (by norm_num) (by linarith) h_u_ge
          _ ≤ 16 * (Real.log (Real.log u) / Real.log u) := by
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      exact le_trans herr hinv_u
    have hconst_lo : (fun u : ℝ ↦ (-1 : ℝ) / Real.log u) =o[atTop]
        (fun u : ℝ ↦ Real.log (Real.log u) / Real.log u) := by
      rw [isLittleO_iff]
      intro c hc
      have ht_ll : Tendsto (fun u : ℝ ↦ Real.log (Real.log u)) atTop atTop :=
        Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
      filter_upwards [ht_ll.eventually_ge_atTop (1 / c),
        eventually_ge_atTop (Real.exp 8)] with u hll hu
      have hlogu8 : 8 ≤ Real.log u := by
        have := Real.log_le_log (Real.exp_pos 8) hu
        rwa [Real.log_exp] at this
      have hloglog_pos : 0 < Real.log (Real.log u) := lt_of_lt_of_le (by positivity) hll
      have hdiv_pos : 0 < Real.log (Real.log u) / Real.log u :=
        div_pos hloglog_pos (by linarith)
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_of_pos (by linarith : 0 < Real.log u),
        Real.norm_eq_abs, abs_of_pos hdiv_pos, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      exact (div_le_iff₀' hc).mp hll
    have hsum12 := (h1.add isBigO_log_gram_sub_log_u).mul
      (isBigO_refl (fun u : ℝ ↦ (Real.log u)⁻¹) atTop)
    have hsum12' : (fun u : ℝ ↦
        ((2 * Real.pi * u / gram u - (Real.log (gram u) - Real.log (2 * Real.pi) - 1)) +
          (Real.log (gram u) - Real.log (2 * Real.pi) - (Real.log u - Real.log (Real.log u)))) /
          Real.log u) =O[atTop] (fun u : ℝ ↦ Real.log (Real.log u) / Real.log u ^ 2) := by
      refine hsum12.congr' ?_ ?_
      · filter_upwards with u
        simp only [div_eq_mul_inv]
      · filter_upwards with u
        field_simp
    refine ((isBigO_log_div_sq_isLittleO hsum12').add hconst_lo).congr' ?_ EventuallyEq.rfl
    filter_upwards with u
    dsimp [E]
    ring
  have hinv := isLittleO_inv_one_sub hE_lo
  have hmul := (isBigO_refl (fun u : ℝ ↦ 2 * Real.pi * u / Real.log u) atTop).mul_isLittleO hinv
  refine hmul.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (max gramThreshold (Real.exp 8))] with u hu
  have hu0 : gramThreshold ≤ u := le_trans (le_max_left _ _) hu
  have hu8 : Real.exp 8 ≤ u := le_trans (le_max_right _ _) hu
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 8) hu8
  have ht7 : 7 ≤ gram u := gram_mem_Ici hu0
  have ht0 : 0 < gram u := by linarith
  have hlogu8 : 8 ≤ Real.log u := by
    have := Real.log_le_log (Real.exp_pos 8) hu8
    rwa [Real.log_exp] at this
  have hident : 1 - Real.log (Real.log u) / Real.log u + E u =
      (2 * Real.pi * u / gram u) / Real.log u := by
    dsimp [E]
    field_simp [(by linarith : Real.log u ≠ 0)]
    ring
  rw [hident]
  field_simp [ht0.ne', (by linarith : Real.log u ≠ 0), Real.pi_ne_zero, hu_pos.ne']

/-- **Equation (`eq:gramfirstder`)**:
$\frac{dt_u}{du} = \frac{2\pi}{\log u} \left(1 + (1 + o(1)) \frac{\log\log u}{\log u}\right)$
as $u \to +\infty$. -/
theorem isLittleO_deriv_gram_sub :
    (fun u : ℝ ↦ deriv gram u - (2 * Real.pi / Real.log u) *
        (1 + Real.log (Real.log u) / Real.log u))
      =o[atTop] (fun u : ℝ ↦ (2 * Real.pi / Real.log u) *
        (Real.log (Real.log u) / Real.log u)) := by
  let E : ℝ → ℝ := fun u ↦
    ((2 * deriv RiemannSiegel.theta (gram u) -
        (Real.log (gram u) - Real.log (2 * Real.pi))) +
      (Real.log (gram u) - Real.log (2 * Real.pi) - (Real.log u - Real.log (Real.log u)))) /
      Real.log u
  have hE : E =O[atTop] (fun u : ℝ ↦ Real.log (Real.log u) / Real.log u ^ 2) := by
    have h1 : (fun u : ℝ ↦ 2 * deriv RiemannSiegel.theta (gram u) -
        (Real.log (gram u) - Real.log (2 * Real.pi))) =O[atTop]
        (fun u : ℝ ↦ Real.log (Real.log u) / Real.log u) := by
      rw [isBigO_iff]
      refine ⟨4, ?_⟩
      filter_upwards [gram_log_bounds_eventually,
        eventually_ge_atTop (max gramThreshold (Real.exp 36))] with u hlb hu
      have hu0 : gramThreshold ≤ u := le_trans (le_max_left _ _) hu
      have hu36 : Real.exp 36 ≤ u := le_trans (le_max_right _ _) hu
      have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 36) hu36
      have ht7 : 7 ≤ gram u := gram_mem_Ici hu0
      have ht0 : 0 < gram u := by linarith
      have hlogu36 : 36 ≤ Real.log u := by
        have := Real.log_le_log (Real.exp_pos 36) hu36
        rwa [Real.log_exp] at this
      have hloglog1 : 1 ≤ Real.log (Real.log u) :=
        (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
      have herr := abs_deriv_theta_sub_log_le (by linarith : 1 ≤ gram u)
      rw [Real.log_div ht0.ne' (by positivity)] at herr
      have hdiff : 2 * deriv RiemannSiegel.theta (gram u) -
          (Real.log (gram u) - Real.log (2 * Real.pi)) =
          2 * (deriv RiemannSiegel.theta (gram u) -
            (1 / 2) * (Real.log (gram u) - Real.log (2 * Real.pi))) := by ring
      have hdiv_pos : 0 < Real.log (Real.log u) / Real.log u :=
        div_pos (by linarith [hloglog1]) (by linarith [hlogu36])
      rw [Real.norm_eq_abs, hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.norm_eq_abs, abs_of_pos hdiv_pos]
      have hinv2 : (gram u)⁻¹ ^ 2 ≤ Real.log (Real.log u) / Real.log u := by
        have hinv1 := hlb.2.2
        have h_u_div : Real.log u ^ 3 ≤ u := by
          have h := Real.log_le_rpow_div hu_pos.le (by norm_num : (0 : ℝ) < 1 / 6)
          have h6 : (Real.log u) ^ 6 ≤ 46656 * u := by
            calc
              (Real.log u) ^ 6 ≤ (u ^ (1 / 6 : ℝ) / (1 / 6)) ^ 6 :=
                pow_le_pow_left₀ (by linarith) h 6
              _ = 46656 * (u ^ (1 / 6 : ℝ)) ^ 6 := by ring
              _ = 46656 * u := by
                rw [← Real.rpow_natCast (u ^ (1 / 6 : ℝ)) 6, ← Real.rpow_mul hu_pos.le]
                norm_num
          have hlog3 : 46656 ≤ Real.log u ^ 3 := by nlinarith [sq_nonneg (Real.log u)]
          nlinarith [pow_pos (by linarith : 0 < Real.log u) 3]
        have hpi2 : 2 ≤ Real.pi := Real.two_le_pi
        have h2pi : 2 / Real.pi ≤ 1 := (div_le_one (by positivity)).mpr hpi2
        have hinv_le : (gram u)⁻¹ ≤ Real.log u / u :=
          le_trans hinv1 (mul_le_of_le_one_left (by positivity) h2pi)
        have hsq_le : (gram u)⁻¹ ^ 2 ≤ (Real.log u)⁻¹ := by
          calc
            (gram u)⁻¹ ^ 2 ≤ (Real.log u / u) ^ 2 := pow_le_pow_left₀ (by positivity) hinv_le 2
            _ = Real.log u ^ 2 / u ^ 2 := by ring
            _ ≤ (Real.log u)⁻¹ := by
                  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by linarith)]
                  have hcube : Real.log u ^ 2 * Real.log u = Real.log u ^ 3 := by ring
                  have hu1 : 1 ≤ u := le_trans (Real.one_le_exp (by norm_num)) hu36
                  have husq : u ≤ u ^ 2 := by nlinarith
                  linarith
        refine le_trans hsq_le ?_
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right hloglog1 (by linarith)
      have herr2 : 2 * (17 / (16 * gram u ^ 2)) ≤ 4 * (gram u)⁻¹ ^ 2 := by
        rw [inv_pow]
        ring_nf
        nlinarith [inv_nonneg.mpr (sq_nonneg (gram u))]
      linarith
    have hsum12 := (h1.add isBigO_log_gram_sub_log_u).mul
      (isBigO_refl (fun u : ℝ ↦ (Real.log u)⁻¹) atTop)
    refine hsum12.congr' ?_ ?_
    · filter_upwards with u
      dsimp [E]
      rw [div_eq_mul_inv]
    · filter_upwards with u
      field_simp
  have hinv := isLittleO_inv_one_sub (isBigO_log_div_sq_isLittleO hE)
  have hmul := (isBigO_refl (fun u : ℝ ↦ 2 * Real.pi / Real.log u) atTop).mul_isLittleO hinv
  refine hmul.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop gramThreshold,
    eventually_ge_atTop (Real.exp 8)] with u hu hu8
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 8) hu8
  have ht7 : 7 ≤ gram u := gram_mem_Ici (le_of_lt hu)
  have ht0 : 0 < gram u := by linarith
  have hlogu8 : 8 ≤ Real.log u := by
    have := Real.log_le_log (Real.exp_pos 8) hu8
    rwa [Real.log_exp] at this
  have hd_pos : 0 < deriv RiemannSiegel.theta (gram u) := deriv_theta_pos_of_seven_le ht7
  have hident : 1 - Real.log (Real.log u) / Real.log u + E u =
      (2 * deriv RiemannSiegel.theta (gram u)) / Real.log u := by
    dsimp [E]
    field_simp [(by linarith : Real.log u ≠ 0)]
    ring
  rw [hident, deriv_gram_eq hu]
  field_simp [hd_pos.ne', (by linarith : Real.log u ≠ 0), Real.pi_ne_zero]

end

end Papers.arxiv_2610_17349
