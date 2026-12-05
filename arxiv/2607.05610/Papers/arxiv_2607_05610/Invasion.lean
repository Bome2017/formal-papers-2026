/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Edoardo Proietti Lippi,
   Caterina Sportelli, Enrico Valdinoci, "A free boundary analysis of tumor invasion driven by
   angiogenesis", arXiv:2607.05610, https://arxiv.org/abs/2607.05610, DOI:
   https://doi.org/10.1016/j.nonrwa.2026.104782. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05610.Preliminaries

/-!
# Uniform Invasion Barriers and Threshold Estimates

Analysis of the `\kappa`-independent barrier estimates and threshold inequalities for the
free-boundary tumor growth model with angiogenesis and fixed necrotic core: global persistence of
the viable shell `s(t) > \varepsilon` from the one-sided initial lower bound `u_0 \ge \Gamma u_B /
\lambda`, `\kappa`-independent positive lower bound on the shell thickness `s(t) - \varepsilon`
(Proposition 1.4), uniform upper bound on the inner radial density gradient
`\partial_r u(\varepsilon, t)` (Proposition 6.1), and explicit threshold `\kappa_\star(\eta)` with
quadratic discriminant inequalities (Lemma 6.2).

## Main declarations

* `Papers.arxiv_2607_05610.eps_lt_radius_of_lower`,
  `Papers.arxiv_2607_05610.equilDensity_le_radial_solution_of_lower`: global outer-radius
  persistence `s(t) > \varepsilon` and lower density bound `u(r, t) \ge \Gamma u_B / \lambda`
  requiring only `u_0 \ge \Gamma u_B / \lambda` on `[\varepsilon, s(0)]`.
* `Papers.arxiv_2607_05610.kappaIndepSubBarrier`,
  `Papers.arxiv_2607_05610.kappaIndepBarrierAlpha`,
  `Papers.arxiv_2607_05610.kappaIndepSubBarrier_le_solution`: exponential spatial subsolution
  `\psi_\alpha(r)`, deterministic steepness parameter `\alpha_0(P, s(0), u_0)`, and global
  comparison `\psi_{\alpha_0}(r) \le u(r, t)`.
* `Papers.arxiv_2607_05610.kappaIndepRadiusBound`,
  `Papers.arxiv_2607_05610.proposition_1_4_explicit`,
  `Papers.arxiv_2607_05610.proposition_1_4`: explicit `\kappa`-independent shell-thickness
  lower bound `\eta \in (0, s(0) - \varepsilon]` such that `s(t) - \varepsilon \ge \eta` for all
  `t \ge 0` whenever `u_0 > \Gamma u_B / \lambda` on `[\varepsilon, s(0)]`.
* `Papers.arxiv_2607_05610.largeKappaInnerGradBound`,
  `Papers.arxiv_2607_05610.proposition_6_1`: uniform upper bound
  `\partial_r u(\varepsilon, t) \le C_0 = \sqrt{\lambda}(\overline u - \underline u) /
  (1 - e^{-\sqrt{\lambda}\eta})` for all `t > 0`.
* `Papers.arxiv_2607_05610.kappaStar`, `Papers.arxiv_2607_05610.lemma_6_2`,
  `Papers.arxiv_2607_05610.lemma_6_2_ge`,
  `Papers.arxiv_2607_05610.lemma_6_2_strict_of_ge`: explicit threshold `\kappa_\star(\eta)` and
  quadratic discriminant inequalities for `\kappa > \kappa_\star(\eta)` and
  `\kappa \ge \kappa_\star(\eta)`.

## Source correspondence

* **Section 1.3 (`JULY_31.tex`, `arXiv:2607.05610v2`)**: Proposition `\label{propeta}`
  (Proposition 1.4), `\eqref{relationutilde2}`, `\eqref{oiuygtfdoiuy2}`,
  `\eqref{ctfyivgoubhjklmò,2}`, `\eqref{lpko,mijnhugyftcdrxctfvl,ò}`, and
  `\eqref{kopfweoiojiwavnjbhin}`.
* **Section 6 (`JULY_31.tex`, `arXiv:2607.05610v2`)**: `\eqref{oiuygtfdoiuy1}`, Proposition
  `\label{lemmabarriera1}` (Proposition 6.1), `\eqref{derivuniflim}`,
  `\eqref{09iu8ygvhbdjwenAFLò,RSMKNJHGUY}`, and Lemma `\label{kmcaHVIBEWòonvcàwkoplèò}`
  (Lemma 6.2).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ContDiff

namespace Papers.arxiv_2607_05610

/-! ### Persistence from one-sided initial lower density bound -/

private theorem equilDensity_le_radial_solution_on_Icc {P : AngiogenesisParams} {κ : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hlower : ∀ r ∈ Icc P.ε (s 0), P.equilDensity ≤ u₀ r)
    {T : ℝ} (hT : 0 ≤ T) (hs_gt : ∀ t ∈ Icc 0 T, P.ε < s t) :
    ∀ t ∈ Icc 0 T, ∀ r ∈ Icc P.ε (s t), P.equilDensity ≤ u r t := by
  have hs_cont : ContinuousOn s (Icc 0 T) := hsol.continuousOn_s.mono Icc_subset_Ici_self
  have hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2)
      {p | p.2 ∈ Icc 0 T ∧ p.1 ∈ Icc P.ε (s p.2)} :=
    hsol.continuousOn_u.mono fun p hp ↦ ⟨hp.1.1, hs_gt p.2 hp.1, hp.2.1, hp.2.2⟩
  exact parabolic_sub_super_comparison_radial (T₀ := 0) (T₁ := T) (r₁ := P.ε) (κ := κ) (s := s)
    (c := fun _ _ ↦ P.lam) (v := fun _ _ ↦ P.equilDensity) (u := u)
    hT hsol.κ_pos hs_cont (fun _ _ _ _ ↦ P.lam_pos.le)
    continuousOn_const hu_cont
    (fun r hr ↦ by rw [hsol.ic_eq r hr]; exact hlower r hr)
    (fun t ht ↦ by
      have hst : P.ε < s t := hs_gt t ⟨ht.1.le, ht.2⟩
      rw [hsol.bc_inner t ht.1.le hst, hsol.bc_outer t ht.1.le hst]
      exact ⟨(hsurv.1.trans hsurv.2.1).le, ((hsurv.1.trans hsurv.2.1).trans hsurv.2.2).le⟩)
    (fun _ _ _ _ ↦ differentiableAt_const _)
    (fun t ht r hr ↦ (hsol.contDiffAt_r_two t ht.1 r hr).differentiableAt (by norm_num))
    (fun _ _ _ _ ↦ by rw [deriv_const']; exact differentiableAt_const _)
    (fun t ht r hr ↦
      ((hsol.contDiffAt_r_two t ht.1 r hr).derivWithin (m := 1) (by norm_num)).differentiableAt
        (by norm_num))
    (fun _ _ _ _ ↦ differentiableAt_const _)
    (fun t ht r hr ↦ hsol.differentiableAt_t t ht.1 r hr)
    (fun t ht r hr ↦ by
      simp only [deriv_const', mul_zero, sub_self, zero_add]
      have hpde := hsol.pde_eq t ht.1 r hr
      have hlam : P.lam * P.equilDensity = P.Γ * P.uB := by
        rw [AngiogenesisParams.equilDensity_def, mul_div_cancel₀ _ P.lam_pos.ne']
      linarith)

private theorem radius_lower_exp_bound_on_Icc {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hlower : ∀ r ∈ Icc P.ε (s 0), P.equilDensity ≤ u₀ r)
    {T : ℝ} (hT : 0 ≤ T) (hs_gt : ∀ t ∈ Icc 0 T, P.ε < s t) :
    ∀ t ∈ Icc 0 T,
      (s 0 - P.ε) * Real.exp (-P.μ * (P.uTilde - P.equilDensity) * t) + P.ε ≤ s t := by
  have hbnds := equilDensity_le_radial_solution_on_Icc hsurv hsol hlower hT hs_gt
  have hderiv : ∀ t ∈ Icc 0 T,
      -P.μ * (P.uTilde - P.equilDensity) * (s t - P.ε) ≤ derivWithin s (Ici 0) t := by
    intro t ht
    have hst : P.ε < s t := hs_gt t ht
    have hs_pos : 0 < s t := P.ε_pos.trans hst
    have hs_sq_pos : 0 < s t ^ 2 := sq_pos_of_pos hs_pos
    have hfb := hsol.free_boundary t ht.1
    rw [max_eq_left hst.le] at hfb
    have hcont_u : ContinuousOn (fun r ↦ u r t) (Icc P.ε (s t)) :=
      hsol.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
        fun r hr ↦ ⟨ht.1, hst, hr.1, hr.2⟩
    have hcont_int : ContinuousOn (fun r ↦ (u r t - P.uTilde) * r ^ 2) (Icc P.ε (s t)) :=
      (hcont_u.sub continuousOn_const).mul (continuous_pow 2).continuousOn
    have hint_lo : -(P.uTilde - P.equilDensity) * ((s t ^ 3 - P.ε ^ 3) / 3) ≤
        ∫ r in P.ε..(s t), (u r t - P.uTilde) * r ^ 2 := by
      calc
        -(P.uTilde - P.equilDensity) * ((s t ^ 3 - P.ε ^ 3) / 3)
          = ∫ r in P.ε..(s t), -(P.uTilde - P.equilDensity) * r ^ 2 := by
            rw [intervalIntegral.integral_const_mul, integral_pow]; ring
        _ ≤ ∫ r in P.ε..(s t), (u r t - P.uTilde) * r ^ 2 := by
            refine intervalIntegral.integral_mono_on hst.le
              ((continuous_const.mul (continuous_pow 2)).intervalIntegrable P.ε (s t))
              (uIcc_of_le hst.le ▸ hcont_int).intervalIntegrable fun r hr ↦ ?_
            exact mul_le_mul_of_nonneg_right (by linarith [hbnds t ht r hr]) (sq_nonneg r)
    have hcube_le : (s t ^ 3 - P.ε ^ 3) / 3 ≤ (s t - P.ε) * s t ^ 2 := by
      nlinarith [P.ε_pos, hst, sq_nonneg (s t - P.ε)]
    have h1 : -(P.uTilde - P.equilDensity) * ((s t - P.ε) * s t ^ 2) ≤
        -(P.uTilde - P.equilDensity) * ((s t ^ 3 - P.ε ^ 3) / 3) := by
      nlinarith [hsurv.uTilde_sub_equilDensity_pos]
    have h2 : -P.μ * (P.uTilde - P.equilDensity) * (s t - P.ε) * s t ^ 2 ≤
        s t ^ 2 * derivWithin s (Ici 0) t := by
      rw [hfb, show -P.μ * (P.uTilde - P.equilDensity) * (s t - P.ε) * s t ^ 2 =
        P.μ * (-(P.uTilde - P.equilDensity) * ((s t - P.ε) * s t ^ 2)) by ring]
      exact mul_le_mul_of_nonneg_left (h1.trans hint_lo) P.μ_pos.le
    exact le_of_mul_le_mul_right (by linarith) hs_sq_pos
  set a := P.μ * (P.uTilde - P.equilDensity)
  have hlower_mono : MonotoneOn (fun t ↦ (s t - P.ε) * Real.exp (a * t)) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (((hsol.continuousOn_s.mono Icc_subset_Ici_self).sub continuousOn_const).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn) ?_ ?_
      (f' := fun t ↦ (derivWithin s (Ici 0) t + a * (s t - P.ε)) * Real.exp (a * t))
    · rw [interior_Icc]; intro t ht
      have hdt : HasDerivWithinAt s (derivWithin s (Ici 0) t) (Icc 0 T) t :=
        ((hsol.contDiffOn_s.differentiableOn one_ne_zero t ht.1.le).hasDerivWithinAt).mono
          Icc_subset_Ici_self
      have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (a * τ)) (Real.exp (a * t) * a) (Icc 0 T) t :=
        (((hasDerivAt_id' t).const_mul a).exp.congr_deriv (by ring)).hasDerivWithinAt
      exact (((hdt.sub_const P.ε).mul hexp).congr_deriv (by dsimp only [a]; ring)).mono
        Ioo_subset_Icc_self
    · rw [interior_Icc]; intro t ht
      have hd1 := hderiv t (Ioo_subset_Icc_self ht)
      dsimp only [a] at hd1 ⊢; nlinarith [Real.exp_pos (a * t)]
  intro t ht
  have h0 := hlower_mono ⟨le_rfl, hT⟩ ht ht.1
  simp only [mul_zero, Real.exp_zero, mul_one] at h0
  have hmul := mul_le_mul_of_nonneg_right h0 (Real.exp_pos (-(a * t))).le
  have hcancel : (s t - P.ε) * Real.exp (a * t) * Real.exp (-(a * t)) = s t - P.ε := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hcancel, show -(a * t) = -P.μ * (P.uTilde - P.equilDensity) * t by dsimp only [a]; ring]
    at hmul
  linarith

private theorem exists_first_hit_le {s : ℝ → ℝ} (hs_cont : ContinuousOn s (Ici 0)) {c : ℝ}
    (hc0 : c < s 0) {t_bad : ℝ} (ht_bad : 0 ≤ t_bad) (hs_bad : s t_bad ≤ c) :
    ∃ t₀ > 0, s t₀ = c ∧ ∀ τ ∈ Ico 0 t₀, c < s τ := by
  let Z : Set ℝ := {t | 0 ≤ t ∧ s t ≤ c}
  have hZ_closed : IsClosed Z := isClosed_Ici.isClosed_le hs_cont continuousOn_const
  have hZ_bdd : BddBelow Z := ⟨0, fun _ ht ↦ ht.1⟩
  set t₀ := sInf Z
  have ht₀_mem : t₀ ∈ Z := hZ_closed.csInf_mem ⟨t_bad, ht_bad, hs_bad⟩ hZ_bdd
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1
    (by rintro h0; have hm := ht₀_mem.2; rw [← h0] at hm; linarith)
  have hbefore : ∀ τ ∈ Ico 0 t₀, c < s τ := fun τ hτ ↦ by
    by_contra hle; push Not at hle; linarith [csInf_le hZ_bdd ⟨hτ.1, hle⟩, hτ.2]
  refine ⟨t₀, ht₀_pos, le_antisymm ht₀_mem.2 ?_, hbefore⟩
  have hlim : Tendsto s (𝓝[<] t₀) (𝓝 (s t₀)) :=
    (hs_cont t₀ ht₀_mem.1).tendsto.mono_left (nhdsWithin_le_iff.mpr (by
      filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with τ hτ using hτ.1.le))
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with τ hτ using (hbefore τ ⟨hτ.1.le, hτ.2⟩).le

/-- Global persistence `s(t) > \varepsilon` for all `t \ge 0` assuming only the initial lower
density bound `u_0 \ge \Gamma u_B / \lambda` on `[\varepsilon, s(0)]`. -/
theorem eps_lt_radius_of_lower {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hlower : ∀ r ∈ Icc P.ε (s 0), P.equilDensity ≤ u₀ r) :
    ∀ t ≥ 0, P.ε < s t := by
  by_contra hnot
  push Not at hnot
  obtain ⟨t_bad, ht_bad_nonneg, hs_bad⟩ := hnot
  obtain ⟨tStar, htStar_pos, hstStar_eq, hbefore⟩ :=
    exists_first_hit_le hsol.continuousOn_s hsol.ε_lt_s_zero ht_bad_nonneg hs_bad
  have hlim_lhs : Tendsto
      (fun τ ↦ (s 0 - P.ε) * Real.exp (-P.μ * (P.uTilde - P.equilDensity) * τ) + P.ε)
      (𝓝[<] tStar)
      (𝓝 ((s 0 - P.ε) * Real.exp (-P.μ * (P.uTilde - P.equilDensity) * tStar) + P.ε)) :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).add continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hlim_rhs : Tendsto s (𝓝[<] tStar) (𝓝 (s tStar)) :=
    (hsol.continuousOn_s tStar htStar_pos.le).tendsto.mono_left (nhdsWithin_le_iff.mpr (by
      filter_upwards [Ioo_mem_nhdsLT htStar_pos] with τ hτ using hτ.1.le))
  have hev : (fun τ ↦ (s 0 - P.ε) * Real.exp (-P.μ * (P.uTilde - P.equilDensity) * τ) + P.ε)
      ≤ᶠ[𝓝[<] tStar] s := by
    filter_upwards [Ioo_mem_nhdsLT htStar_pos] with τ hτ
    exact radius_lower_exp_bound_on_Icc hsurv hsol hlower hτ.1.le
      (fun θ hθ ↦ hbefore θ ⟨hθ.1, lt_of_le_of_lt hθ.2 hτ.2⟩) τ ⟨hτ.1.le, le_rfl⟩
  have hlim_le := tendsto_le_of_eventuallyLE hlim_lhs hlim_rhs hev
  have hpos_term : 0 < (s 0 - P.ε) * Real.exp (-P.μ * (P.uTilde - P.equilDensity) * tStar) :=
    mul_pos (sub_pos.mpr hsol.ε_lt_s_zero) (Real.exp_pos _)
  linarith [hstStar_eq]

/-- Global lower density bound `\Gamma u_B / \lambda \le u(r, t)` on `[\varepsilon, s(t)]` for
all `t \ge 0` assuming only `u_0 \ge \Gamma u_B / \lambda` on `[\varepsilon, s(0)]`. -/
theorem equilDensity_le_radial_solution_of_lower {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hlower : ∀ r ∈ Icc P.ε (s 0), P.equilDensity ≤ u₀ r) :
    ∀ t ≥ 0, ∀ r ∈ Icc P.ε (s t), P.equilDensity ≤ u r t := by
  have hs_gt := eps_lt_radius_of_lower hsurv hsol hlower
  intro t ht r hr
  exact equilDensity_le_radial_solution_on_Icc hsurv hsol hlower ht
    (fun τ hτ ↦ hs_gt τ hτ.1) t ⟨ht, le_rfl⟩ r hr

/-! ### Exponential sub-barrier and `\kappa`-independent shell thickness -/

/-- Auxiliary exponential spatial sub-barrier
`\psi_\alpha(r) = \Gamma u_B / \lambda + (\underline u - \Gamma u_B / \lambda)
e^{-\sqrt{\lambda + \alpha}(r - \varepsilon)}` independent of `\kappa`. -/
def kappaIndepSubBarrier (P : AngiogenesisParams) (α r : ℝ) : ℝ :=
  P.equilDensity + (P.uUnder - P.equilDensity) * Real.exp (-Real.sqrt (P.lam + α) * (r - P.ε))

/-- Explicit formula for `kappaIndepSubBarrier`. -/
theorem kappaIndepSubBarrier_def (P : AngiogenesisParams) (α r : ℝ) :
    kappaIndepSubBarrier P α r =
      P.equilDensity +
        (P.uUnder - P.equilDensity) * Real.exp (-Real.sqrt (P.lam + α) * (r - P.ε)) := by
  unfold kappaIndepSubBarrier; rfl

/-- Inner boundary value `\psi_\alpha(\varepsilon) = \underline u`. -/
@[simp]
theorem kappaIndepSubBarrier_eps (P : AngiogenesisParams) (α : ℝ) :
    kappaIndepSubBarrier P α P.ε = P.uUnder := by
  simp [kappaIndepSubBarrier]

/-- Upper bound `\psi_\alpha(r) \le \underline u` for `\alpha \ge 0` and `r \ge \varepsilon` under
`P.HasSurvivalRegime`. -/
theorem kappaIndepSubBarrier_le_uUnder (P : AngiogenesisParams)
    (hsurv : P.HasSurvivalRegime) {α r : ℝ} (hα : 0 ≤ α) (hr : P.ε ≤ r) :
    kappaIndepSubBarrier P α r ≤ P.uUnder := by
  have h1 : 0 ≤ Real.sqrt (P.lam + α) * (r - P.ε) :=
    mul_nonneg (Real.sqrt_pos.mpr (by linarith [P.lam_pos])).le (sub_nonneg.mpr hr)
  have hexp : Real.exp (-Real.sqrt (P.lam + α) * (r - P.ε)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  have hu := hsurv.uUnder_sub_equilDensity_pos
  rw [kappaIndepSubBarrier_def]
  nlinarith

private theorem kappaIndepSubBarrier_anti (P : AngiogenesisParams) (hsurv : P.HasSurvivalRegime)
    {α : ℝ} (hα : 0 ≤ α) : Antitone (kappaIndepSubBarrier P α) := by
  intro r₁ r₂ hr
  simp only [kappaIndepSubBarrier_def]
  have h1 : -Real.sqrt (P.lam + α) * (r₂ - P.ε) ≤ -Real.sqrt (P.lam + α) * (r₁ - P.ε) := by
    have hs : 0 ≤ Real.sqrt (P.lam + α) := (Real.sqrt_pos.mpr (by linarith [P.lam_pos])).le
    nlinarith
  have hexp : Real.exp (-Real.sqrt (P.lam + α) * (r₂ - P.ε)) ≤
      Real.exp (-Real.sqrt (P.lam + α) * (r₁ - P.ε)) := Real.exp_le_exp.mpr h1
  have hu := hsurv.uUnder_sub_equilDensity_pos
  nlinarith

private theorem kappaIndepSubBarrier_convexOn (P : AngiogenesisParams)
    (hsurv : P.HasSurvivalRegime) (α : ℝ) :
    ConvexOn ℝ univ (kappaIndepSubBarrier P α) := by
  set w := Real.sqrt (P.lam + α)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hconv := convexOn_exp.2 (mem_univ (-w * (x - P.ε))) (mem_univ (-w * (y - P.ε))) ha hb hab
  have harg : a • (-w * (x - P.ε)) + b • (-w * (y - P.ε)) =
      -w * (a • x + b • y - P.ε) := by
    simp only [smul_eq_mul]
    linear_combination (w * P.ε) * hab
  rw [harg] at hconv
  simp only [kappaIndepSubBarrier_def, smul_eq_mul] at hconv ⊢
  have hu := hsurv.uUnder_sub_equilDensity_pos.le
  have hmul := mul_le_mul_of_nonneg_left hconv hu
  linear_combination hmul - P.equilDensity * hab

/-- Smoothness (`C^n`) of `kappaIndepSubBarrier P α`. -/
theorem contDiff_kappaIndepSubBarrier (P : AngiogenesisParams) (α : ℝ)
    {n : WithTop ℕ∞} : ContDiff ℝ n (kappaIndepSubBarrier P α) := by
  unfold kappaIndepSubBarrier
  exact contDiff_const.add (contDiff_const.mul (Real.contDiff_exp.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))))

/-- First spatial derivative of `kappaIndepSubBarrier P α` at `r`. -/
theorem hasDerivAt_kappaIndepSubBarrier (P : AngiogenesisParams) (α r : ℝ) :
    HasDerivAt (kappaIndepSubBarrier P α)
      (-(P.uUnder - P.equilDensity) * Real.sqrt (P.lam + α) *
        Real.exp (-Real.sqrt (P.lam + α) * (r - P.ε))) r := by
  unfold kappaIndepSubBarrier
  have hlin : HasDerivAt (fun x ↦ -Real.sqrt (P.lam + α) * (x - P.ε))
      (-Real.sqrt (P.lam + α)) r := by
    refine (((hasDerivAt_id' r).sub_const P.ε).const_mul (-Real.sqrt (P.lam + α))).congr_deriv ?_
    ring
  refine (((Real.hasDerivAt_exp _).comp r hlin).const_mul (P.uUnder - P.equilDensity)).const_add
    P.equilDensity |>.congr_deriv ?_
  ring

/-- Second-order linear differential identity satisfied by `kappaIndepSubBarrier P α` when
`\alpha \ge 0`. -/
theorem kappaIndepSubBarrier_ode (P : AngiogenesisParams) {α : ℝ} (hα : 0 ≤ α) (r : ℝ) :
    deriv (deriv (kappaIndepSubBarrier P α)) r - P.lam * kappaIndepSubBarrier P α r + P.Γ * P.uB =
      α * (P.uUnder - P.equilDensity) * Real.exp (-Real.sqrt (P.lam + α) * (r - P.ε)) := by
  have hd1 : deriv (kappaIndepSubBarrier P α) = fun x ↦
      -(P.uUnder - P.equilDensity) * Real.sqrt (P.lam + α) *
        Real.exp (-Real.sqrt (P.lam + α) * (x - P.ε)) := by
    funext x
    exact (hasDerivAt_kappaIndepSubBarrier P α x).deriv
  have hd2 : HasDerivAt (deriv (kappaIndepSubBarrier P α))
      (-(P.uUnder - P.equilDensity) * Real.sqrt (P.lam + α) *
        (Real.exp (-Real.sqrt (P.lam + α) * (r - P.ε)) * (-Real.sqrt (P.lam + α)))) r := by
    rw [hd1]
    have hlin : HasDerivAt (fun x ↦ -Real.sqrt (P.lam + α) * (x - P.ε))
        (-Real.sqrt (P.lam + α)) r := by
      refine (((hasDerivAt_id' r).sub_const P.ε).const_mul (-Real.sqrt (P.lam + α))).congr_deriv ?_
      ring
    exact ((Real.hasDerivAt_exp _).comp r hlin).const_mul _
  rw [hd2.deriv, kappaIndepSubBarrier_def]
  have hsq : Real.sqrt (P.lam + α) * Real.sqrt (P.lam + α) = P.lam + α :=
    Real.mul_self_sqrt (by linarith [P.lam_pos])
  have hlam : P.lam * P.equilDensity = P.Γ * P.uB := by
    rw [AngiogenesisParams.equilDensity_def, mul_div_cancel₀ _ P.lam_pos.ne']
  linear_combination
    (P.uUnder - P.equilDensity) * Real.exp (-Real.sqrt (P.lam + α) * (r - P.ε)) * hsq - hlam

/-- Deterministic steepness parameter `\alpha_0(P, s_0, u_0) \ge 1` ensuring
`\psi_{\alpha_0}(r) \le u_0(r)` across `[\varepsilon, s_0]` whenever
`u_0 > \Gamma u_B / \lambda` on `[\varepsilon, s_0]`. -/
def kappaIndepBarrierAlpha (P : AngiogenesisParams) (s₀ : ℝ) (u₀ : ℝ → ℝ) : ℝ :=
  let m := sInf (u₀ '' Icc P.ε s₀)
  let m' := sInf (derivWithin u₀ (Icc P.ε s₀) '' Icc P.ε s₀)
  let rTilde := P.ε + (m - P.uUnder) / m'
  let αStar := -P.lam +
    ((1 / (rTilde - P.ε)) * Real.log ((P.uUnder - P.equilDensity) / (m - P.equilDensity))) ^ 2
  max 1 αStar

/-- Explicit formula for `kappaIndepBarrierAlpha`. -/
theorem kappaIndepBarrierAlpha_def (P : AngiogenesisParams) (s₀ : ℝ) (u₀ : ℝ → ℝ) :
    kappaIndepBarrierAlpha P s₀ u₀ =
      let m := sInf (u₀ '' Icc P.ε s₀)
      let m' := sInf (derivWithin u₀ (Icc P.ε s₀) '' Icc P.ε s₀)
      let rTilde := P.ε + (m - P.uUnder) / m'
      let αStar := -P.lam +
        ((1 / (rTilde - P.ε)) * Real.log ((P.uUnder - P.equilDensity) / (m - P.equilDensity))) ^ 2
      max 1 αStar := by
  unfold kappaIndepBarrierAlpha; rfl

/-- `kappaIndepBarrierAlpha` is always at least `1`. -/
theorem one_le_kappaIndepBarrierAlpha (P : AngiogenesisParams) (s₀ : ℝ) (u₀ : ℝ → ℝ) :
    1 ≤ kappaIndepBarrierAlpha P s₀ u₀ := by
  rw [kappaIndepBarrierAlpha_def]
  exact le_max_left _ _

/-- Initial domination `\psi_{\alpha_0}(r) \le u_0(r)` across `[\varepsilon, s_0]` for any `C^1`
initial profile satisfying `u_0(\varepsilon) = \underline u`, `u_0(s_0) = \overline u`, and
`u_0 > \Gamma u_B / \lambda` on `[\varepsilon, s_0]`. -/
theorem kappaIndepSubBarrier_le_init (P : AngiogenesisParams)
    (hsurv : P.HasSurvivalRegime) {s₀ : ℝ} (hs₀ : P.ε < s₀) {u₀ : ℝ → ℝ}
    (hcont : ContDiffOn ℝ 1 u₀ (Icc P.ε s₀))
    (hu₀_eps : u₀ P.ε = P.uUnder) (hu₀_outer : u₀ s₀ = P.uOver)
    (hu₀_gt : ∀ r ∈ Icc P.ε s₀, P.equilDensity < u₀ r) :
    ∀ r ∈ Icc P.ε s₀, kappaIndepSubBarrier P (kappaIndepBarrierAlpha P s₀ u₀) r ≤ u₀ r := by
  set α := kappaIndepBarrierAlpha P s₀ u₀
  have hα_pos : 0 < α := zero_lt_one.trans_le (one_le_kappaIndepBarrierAlpha P s₀ u₀)
  set m := sInf (u₀ '' Icc P.ε s₀)
  have hIcc_ne : (Icc P.ε s₀).Nonempty := ⟨P.ε, le_rfl, hs₀.le⟩
  have hu₀_cont : ContinuousOn u₀ (Icc P.ε s₀) := hcont.continuousOn
  obtain ⟨rStar, hrStar_mem, hrStar_min⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hu₀_cont
  have hm_eq : m = u₀ rStar := le_antisymm
    (csInf_le ((isCompact_Icc.image_of_continuousOn hu₀_cont).bddBelow) ⟨rStar, hrStar_mem, rfl⟩)
    (le_csInf (hIcc_ne.image u₀) (by rintro _ ⟨r, hr, rfl⟩; exact hrStar_min hr))
  have hm_gt_eq : P.equilDensity < m := hm_eq ▸ hu₀_gt rStar hrStar_mem
  have hm_le : ∀ r ∈ Icc P.ε s₀, m ≤ u₀ r := fun r hr ↦ hm_eq ▸ hrStar_min hr
  by_cases hm_ge_uUnder : P.uUnder ≤ m
  · exact fun r hr ↦ (kappaIndepSubBarrier_le_uUnder P hsurv hα_pos.le hr.1).trans
      (hm_ge_uUnder.trans (hm_le r hr))
  · push Not at hm_ge_uUnder
    have hrStar_gt_eps : P.ε < rStar := lt_of_le_of_ne hrStar_mem.1
      (by rintro rfl; linarith [hu₀_eps, hm_eq])
    have hrStar_lt_s₀ : rStar < s₀ := lt_of_le_of_ne hrStar_mem.2
      (by rintro rfl; linarith [hu₀_outer, hm_eq, hsurv.2.2])
    set g' : ℝ → ℝ := derivWithin u₀ (Icc P.ε s₀)
    have hg'_cont : ContinuousOn g' (Icc P.ε s₀) :=
      hcont.continuousOn_derivWithin (uniqueDiffOn_Icc hs₀) le_rfl
    set m' := sInf (g' '' Icc P.ε s₀)
    have hm'_le : ∀ r ∈ Icc P.ε s₀, m' ≤ g' r := fun r hr ↦
      csInf_le ((isCompact_Icc.image_of_continuousOn hg'_cont).bddBelow) ⟨r, hr, rfl⟩
    have hm'_deriv : ∀ r ∈ Ioo P.ε s₀, HasDerivAt u₀ (g' r) r := fun r hr ↦ by
      have hd := (hcont.differentiableOn one_ne_zero r (Ioo_subset_Icc_self hr)).differentiableAt
        (Icc_mem_nhds hr.1 hr.2)
      dsimp only [g']
      rw [hd.hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hs₀ r (Ioo_subset_Icc_self hr))]
      exact hd.hasDerivAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope u₀ g' hrStar_gt_eps
      (hu₀_cont.mono (Icc_subset_Icc_right hrStar_mem.2))
      (fun r hr ↦ hm'_deriv r ⟨hr.1, hr.2.trans hrStar_lt_s₀⟩)
    have hm'_neg : m' < 0 := by
      have h1 := hm'_le c ⟨hc_mem.1.le, hc_mem.2.le.trans hrStar_mem.2⟩
      rw [hc_eq, hm_eq.symm, hu₀_eps] at h1
      linarith [div_neg_of_neg_of_pos (sub_neg.mpr hm_ge_uUnder) (sub_pos.mpr hrStar_gt_eps)]
    let ψTilde : ℝ → ℝ := fun r ↦ P.uUnder + m' * (r - P.ε)
    have hψTilde_le : ∀ r ∈ Icc P.ε s₀, ψTilde r ≤ u₀ r := fun r hr ↦ by
      rcases eq_or_lt_of_le hr.1 with rfl | hr_gt
      · simp [ψTilde, hu₀_eps]
      · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope u₀ g' hr_gt
          (hu₀_cont.mono (Icc_subset_Icc_right hr.2))
          (fun x hx ↦ hm'_deriv x ⟨hx.1, hx.2.trans_le hr.2⟩)
        have h1 := hm'_le ξ ⟨hξ_mem.1.le, hξ_mem.2.le.trans hr.2⟩
        rw [hξ_eq, hu₀_eps] at h1
        have h2 := (le_div_iff₀ (sub_pos.mpr hr_gt)).mp h1
        dsimp only [ψTilde]; linarith
    set rTilde := P.ε + (m - P.uUnder) / m'
    have hrTilde_gt : P.ε < rTilde := by
      dsimp only [rTilde]
      linarith [div_pos_of_neg_of_neg (sub_neg.mpr hm_ge_uUnder) hm'_neg]
    set αStar := -P.lam +
      ((1 / (rTilde - P.ε)) * Real.log ((P.uUnder - P.equilDensity) / (m - P.equilDensity))) ^ 2
    have hαStar_le : αStar ≤ α := by
      dsimp only [α]; rw [kappaIndepBarrierAlpha_def]; exact le_max_right _ _
    have hlog_pos : 0 < Real.log ((P.uUnder - P.equilDensity) / (m - P.equilDensity)) :=
      Real.log_pos (by rw [one_lt_div (sub_pos.mpr hm_gt_eq)]; linarith)
    have hrate_pos : 0 < (1 / (rTilde - P.ε)) *
        Real.log ((P.uUnder - P.equilDensity) / (m - P.equilDensity)) :=
      mul_pos (one_div_pos.mpr (sub_pos.mpr hrTilde_gt)) hlog_pos
    have hsqrt_ge : (1 / (rTilde - P.ε)) *
        Real.log ((P.uUnder - P.equilDensity) / (m - P.equilDensity)) ≤ Real.sqrt (P.lam + α) := by
      rw [← Real.sqrt_sq hrate_pos.le]
      exact Real.sqrt_le_sqrt (by dsimp only [αStar] at hαStar_le; linarith)
    have hψ_rTilde : kappaIndepSubBarrier P α rTilde ≤ m := by
      rw [kappaIndepSubBarrier_def]
      have hne : rTilde - P.ε ≠ 0 := (sub_pos.mpr hrTilde_gt).ne'
      have harg : -Real.sqrt (P.lam + α) * (rTilde - P.ε) ≤
          -Real.log ((P.uUnder - P.equilDensity) / (m - P.equilDensity)) := by
        have h1 := mul_le_mul_of_nonneg_right hsqrt_ge (sub_nonneg.mpr hrTilde_gt.le)
        have hcancel : (1 / (rTilde - P.ε)) *
            Real.log ((P.uUnder - P.equilDensity) / (m - P.equilDensity)) * (rTilde - P.ε) =
            Real.log ((P.uUnder - P.equilDensity) / (m - P.equilDensity)) := by field_simp [hne]
        linarith
      have hexp : Real.exp (-Real.sqrt (P.lam + α) * (rTilde - P.ε)) ≤
          (m - P.equilDensity) / (P.uUnder - P.equilDensity) := by
        calc
          Real.exp (-Real.sqrt (P.lam + α) * (rTilde - P.ε))
            ≤ Real.exp (-Real.log ((P.uUnder - P.equilDensity) / (m - P.equilDensity))) :=
              Real.exp_le_exp.mpr harg
          _ = (m - P.equilDensity) / (P.uUnder - P.equilDensity) := by
              rw [Real.exp_neg, Real.exp_log
                (div_pos hsurv.uUnder_sub_equilDensity_pos (sub_pos.mpr hm_gt_eq)), inv_div]
      have hu := hsurv.uUnder_sub_equilDensity_pos
      have hmul := mul_le_mul_of_nonneg_left hexp hu.le
      rw [mul_div_cancel₀ _ hu.ne'] at hmul
      linarith
    intro r hr
    by_cases hr_le : r ≤ rTilde
    · set θ := (r - P.ε) / (rTilde - P.ε)
      have hL_pos : 0 < rTilde - P.ε := sub_pos.mpr hrTilde_gt
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hr.1) hL_pos.le
      have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((div_le_one hL_pos).mpr (sub_le_sub_right hr_le P.ε))
      have hcomb : (1 - θ) • P.ε + θ • rTilde = r := by
        simp only [smul_eq_mul, θ]; field_simp [hL_pos.ne']; ring
      have hconv := (kappaIndepSubBarrier_convexOn P hsurv α).2
        (mem_univ P.ε) (mem_univ rTilde) hθ1 hθ0 (by ring)
      rw [hcomb, kappaIndepSubBarrier_eps, smul_eq_mul, smul_eq_mul] at hconv
      have hm'_eq : m - P.uUnder = m' * (rTilde - P.ε) := by
        dsimp only [rTilde]
        have hsub : P.ε + (m - P.uUnder) / m' - P.ε = (m - P.uUnder) / m' := by ring
        rw [hsub, mul_div_cancel₀ _ hm'_neg.ne]
      have h2 : (1 - θ) * P.uUnder + θ * m = ψTilde r := by
        dsimp only [ψTilde, θ]
        calc
          (1 - (r - P.ε) / (rTilde - P.ε)) * P.uUnder + ((r - P.ε) / (rTilde - P.ε)) * m
            = P.uUnder + ((r - P.ε) / (rTilde - P.ε)) * (m - P.uUnder) := by ring
          _ = P.uUnder + m' * (r - P.ε) := by rw [hm'_eq]; field_simp [hL_pos.ne']
      exact hconv.trans ((by nlinarith : (1 - θ) * P.uUnder + θ * kappaIndepSubBarrier P α rTilde ≤
        ψTilde r).trans (hψTilde_le r hr))
    · push Not at hr_le
      exact (kappaIndepSubBarrier_anti P hsurv hα_pos.le hr_le.le).trans
        (hψ_rTilde.trans (hm_le r hr))

/-- Global comparison `\psi_{\alpha_0}(r) \le u(r, t)` across `[\varepsilon, s(t)]` for all
`t \ge 0` whenever `u_0 > \Gamma u_B / \lambda` on `[\varepsilon, s(0)]`. -/
theorem kappaIndepSubBarrier_le_solution {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hu₀_gt : ∀ r ∈ Icc P.ε (s 0), P.equilDensity < u₀ r) :
    ∀ t ≥ 0, ∀ r ∈ Icc P.ε (s t),
      kappaIndepSubBarrier P (kappaIndepBarrierAlpha P (s 0) u₀) r ≤ u r t := by
  have hs_gt := eps_lt_radius_of_lower hsurv hsol (fun r hr ↦ (hu₀_gt r hr).le)
  set α := kappaIndepBarrierAlpha P (s 0) u₀
  have hα_pos : 0 < α := zero_lt_one.trans_le (one_le_kappaIndepBarrierAlpha P (s 0) u₀)
  intro T hT
  have hs_cont : ContinuousOn s (Icc 0 T) := hsol.continuousOn_s.mono Icc_subset_Ici_self
  have hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2)
      {p | p.2 ∈ Icc 0 T ∧ p.1 ∈ Icc P.ε (s p.2)} :=
    hsol.continuousOn_u.mono fun p hp ↦ ⟨hp.1.1, hs_gt p.2 hp.1.1, hp.2.1, hp.2.2⟩
  have hψ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ kappaIndepSubBarrier P α p.1)
      {p | p.2 ∈ Icc 0 T ∧ p.1 ∈ Icc P.ε (s p.2)} :=
    (contDiff_kappaIndepSubBarrier P α (n := 1)).continuous.comp continuous_fst |>.continuousOn
  exact parabolic_sub_super_comparison_radial (T₀ := 0) (T₁ := T) (r₁ := P.ε) (κ := κ) (s := s)
    (c := fun _ _ ↦ P.lam) (v := fun r _ ↦ kappaIndepSubBarrier P α r) (u := u)
    hT hsol.κ_pos hs_cont (fun _ _ _ _ ↦ P.lam_pos.le) hψ_cont hu_cont
    (fun r hr ↦ by
      rw [hsol.ic_eq r hr]
      exact kappaIndepSubBarrier_le_init P hsurv hsol.ε_lt_s_zero hsol.contDiffOn_u₀
        hsol.u₀_ε_eq hsol.u₀_s_zero_eq hu₀_gt r hr)
    (fun t ht ↦ by
      have hst := hs_gt t ht.1.le
      rw [hsol.bc_inner t ht.1.le hst, hsol.bc_outer t ht.1.le hst, kappaIndepSubBarrier_eps]
      exact ⟨le_rfl, (kappaIndepSubBarrier_le_uUnder P hsurv hα_pos.le hst.le).trans
        hsurv.2.2.le⟩)
    (fun _ _ r _ ↦ (contDiff_kappaIndepSubBarrier P α (n := 1)).differentiable one_ne_zero r)
    (fun t ht r hr ↦ (hsol.contDiffAt_r_two t ht.1 r hr).differentiableAt (by norm_num))
    (fun _ _ r _ ↦ (((contDiff_kappaIndepSubBarrier P α (n := 2)).contDiffAt).derivWithin
      (m := 1) (by norm_num)).differentiableAt (by norm_num))
    (fun t ht r hr ↦ ((hsol.contDiffAt_r_two t ht.1 r hr).derivWithin
      (m := 1) (by norm_num)).differentiableAt (by norm_num))
    (fun _ _ _ _ ↦ differentiableAt_const _)
    (fun t ht r hr ↦ hsol.differentiableAt_t t ht.1 r hr)
    (fun t ht r hr ↦ by
      simp only [deriv_const', mul_zero]
      have hpde := hsol.pde_eq t ht.1 r hr
      have hode := kappaIndepSubBarrier_ode P hα_pos.le r
      have hexp_pos : 0 < α * (P.uUnder - P.equilDensity) *
          Real.exp (-Real.sqrt (P.lam + α) * (r - P.ε)) :=
        mul_pos (mul_pos hα_pos hsurv.uUnder_sub_equilDensity_pos) (Real.exp_pos _)
      linarith)
    T ⟨hT, le_rfl⟩

/-- Explicit `\kappa`-independent shell-thickness lower bound `\eta(P, s_0, u_0) > 0` constructed
from the exponential sub-barrier `\psi_{\alpha_0}`. -/
def kappaIndepRadiusBound (P : AngiogenesisParams) (s₀ : ℝ) (u₀ : ℝ → ℝ) : ℝ :=
  let α := kappaIndepBarrierAlpha P s₀ u₀
  let xStar := (1 / Real.sqrt (P.lam + α)) *
    Real.log ((P.uUnder - P.equilDensity) / (P.uTilde - P.equilDensity))
  min xStar (s₀ - P.ε) / 2

/-- Explicit formula for `kappaIndepRadiusBound`. -/
theorem kappaIndepRadiusBound_def (P : AngiogenesisParams) (s₀ : ℝ) (u₀ : ℝ → ℝ) :
    kappaIndepRadiusBound P s₀ u₀ =
      let α := kappaIndepBarrierAlpha P s₀ u₀
      let xStar := (1 / Real.sqrt (P.lam + α)) *
        Real.log ((P.uUnder - P.equilDensity) / (P.uTilde - P.equilDensity))
      min xStar (s₀ - P.ε) / 2 := by
  unfold kappaIndepRadiusBound; rfl

/-- `kappaIndepRadiusBound` is strictly positive whenever `\varepsilon < s_0` and
`P.HasSurvivalRegime`. -/
theorem kappaIndepRadiusBound_pos (P : AngiogenesisParams) (hsurv : P.HasSurvivalRegime)
    {s₀ : ℝ} (hs₀ : P.ε < s₀) (u₀ : ℝ → ℝ) :
    0 < kappaIndepRadiusBound P s₀ u₀ := by
  rw [kappaIndepRadiusBound_def]
  have hα : 0 < P.lam + kappaIndepBarrierAlpha P s₀ u₀ := by
    linarith [P.lam_pos, one_le_kappaIndepBarrierAlpha P s₀ u₀]
  have hlog : 0 < Real.log ((P.uUnder - P.equilDensity) / (P.uTilde - P.equilDensity)) := by
    refine Real.log_pos ?_
    rw [one_lt_div hsurv.uTilde_sub_equilDensity_pos]
    linarith [hsurv.2.1]
  have hxStar : 0 < (1 / Real.sqrt (P.lam + kappaIndepBarrierAlpha P s₀ u₀)) *
      Real.log ((P.uUnder - P.equilDensity) / (P.uTilde - P.equilDensity)) :=
    mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr hα)) hlog
  exact half_pos (lt_min hxStar (sub_pos.mpr hs₀))

/-- `kappaIndepRadiusBound P s₀ u₀ ≤ s₀ - P.ε` whenever `\varepsilon < s_0`. -/
theorem kappaIndepRadiusBound_le_sub (P : AngiogenesisParams) (hsurv : P.HasSurvivalRegime)
    {s₀ : ℝ} (hs₀ : P.ε < s₀) (u₀ : ℝ → ℝ) :
    kappaIndepRadiusBound P s₀ u₀ ≤ s₀ - P.ε := by
  have hpos := kappaIndepRadiusBound_pos P hsurv hs₀ u₀
  rw [kappaIndepRadiusBound_def]
  have hle : min ((1 / Real.sqrt (P.lam + kappaIndepBarrierAlpha P s₀ u₀)) *
      Real.log ((P.uUnder - P.equilDensity) / (P.uTilde - P.equilDensity))) (s₀ - P.ε) / 2 ≤
      (s₀ - P.ε) / 2 :=
    div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  rw [kappaIndepRadiusBound_def] at hpos
  linarith

/-- Any initial datum strictly above `\Gamma u_B / \lambda` on `(\varepsilon, s(0))` for a
classical radial solution satisfies `u_0(r) > \Gamma u_B / \lambda` on all of `[\varepsilon, s(0)]`.
-/
theorem equilDensity_lt_u₀_of_Ioo {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hu₀_ioo : ∀ r ∈ Ioo P.ε (s 0), P.equilDensity < u₀ r) :
    ∀ r ∈ Icc P.ε (s 0), P.equilDensity < u₀ r := by
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hgt
  · rw [hsol.u₀_ε_eq]
    exact hsurv.1.trans hsurv.2.1
  · rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · rw [hsol.u₀_s_zero_eq]
      exact (hsurv.1.trans hsurv.2.1).trans hsurv.2.2
    · exact hu₀_ioo r ⟨hgt, hlt⟩

/-- Assuming `P.HasSurvivalRegime` and `u_0(r) > \Gamma u_B / \lambda` on `[\varepsilon, s(0)]`,
the explicit `\kappa`-independent threshold `\eta := \mathrm{kappaIndepRadiusBound}(P, s(0), u_0)`
satisfies `s(t) - \varepsilon \ge \eta` for all `t \ge 0`. -/
theorem proposition_1_4_explicit {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hu₀_gt : ∀ r ∈ Icc P.ε (s 0), P.equilDensity < u₀ r) :
    ∀ t ≥ 0, kappaIndepRadiusBound P (s 0) u₀ ≤ s t - P.ε := by
  set α := kappaIndepBarrierAlpha P (s 0) u₀
  have hα_ge : 1 ≤ α := one_le_kappaIndepBarrierAlpha P (s 0) u₀
  have hsub_le := kappaIndepSubBarrier_le_solution hsurv hsol hu₀_gt
  set η := kappaIndepRadiusBound P (s 0) u₀
  have hη_pos : 0 < η := kappaIndepRadiusBound_pos P hsurv hsol.ε_lt_s_zero u₀
  set xStar := (1 / Real.sqrt (P.lam + α)) *
    Real.log ((P.uUnder - P.equilDensity) / (P.uTilde - P.equilDensity))
  have hη_def : η = min xStar (s 0 - P.ε) / 2 := kappaIndepRadiusBound_def P (s 0) u₀
  have hη_lt_xStar : η < xStar := by
    have hle : η ≤ xStar / 2 := by
      rw [hη_def]; exact div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    linarith
  have hψ_gt_uTilde : ∀ r ∈ Icc P.ε (P.ε + η), P.uTilde < kappaIndepSubBarrier P α r := by
    intro r hr
    have hsqrt_pos : 0 < Real.sqrt (P.lam + α) := Real.sqrt_pos.mpr (by linarith [P.lam_pos])
    have harg_gt : -Real.log ((P.uUnder - P.equilDensity) / (P.uTilde - P.equilDensity)) <
        -Real.sqrt (P.lam + α) * (r - P.ε) := by
      have h1 := mul_lt_mul_of_pos_left (by linarith [hr.2] : r - P.ε < xStar) hsqrt_pos
      have hcancel : Real.sqrt (P.lam + α) * xStar =
          Real.log ((P.uUnder - P.equilDensity) / (P.uTilde - P.equilDensity)) := by
        dsimp only [xStar]; field_simp [hsqrt_pos.ne']
      linarith
    have hexp_gt : (P.uTilde - P.equilDensity) / (P.uUnder - P.equilDensity) <
        Real.exp (-Real.sqrt (P.lam + α) * (r - P.ε)) := by
      calc
        (P.uTilde - P.equilDensity) / (P.uUnder - P.equilDensity)
          = Real.exp (-Real.log ((P.uUnder - P.equilDensity) / (P.uTilde - P.equilDensity))) := by
            rw [Real.exp_neg, Real.exp_log
              (div_pos hsurv.uUnder_sub_equilDensity_pos hsurv.uTilde_sub_equilDensity_pos),
              inv_div]
        _ < Real.exp (-Real.sqrt (P.lam + α) * (r - P.ε)) := Real.exp_lt_exp.mpr harg_gt
    have hmul := (div_lt_iff₀ hsurv.uUnder_sub_equilDensity_pos).mp hexp_gt
    rw [kappaIndepSubBarrier_def]
    linarith [mul_comm (Real.exp (-Real.sqrt (P.lam + α) * (r - P.ε))) (P.uUnder - P.equilDensity)]
  have hf_pos : 0 < ∫ r in P.ε..(P.ε + η), (kappaIndepSubBarrier P α r - P.uTilde) * r ^ 2 := by
    have hcont_f : Continuous (fun r ↦ (kappaIndepSubBarrier P α r - P.uTilde) * r ^ 2) :=
      (((contDiff_kappaIndepSubBarrier P α (n := 1)).continuous.sub continuous_const).mul
        (continuous_pow 2))
    refine intervalIntegral.integral_pos (by linarith) hcont_f.continuousOn
      (fun r hr ↦ mul_nonneg (by linarith [hψ_gt_uTilde r (Ioc_subset_Icc_self hr)]) (sq_nonneg r))
      ⟨P.ε + η / 2, ⟨by linarith, by linarith⟩, mul_pos
        (sub_pos.mpr (hψ_gt_uTilde (P.ε + η / 2) ⟨by linarith, by linarith⟩))
        (sq_pos_of_pos (by linarith [P.ε_pos]))⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨t_bad, ht_bad, hs_bad⟩ := hnot
  have hs₀_gt : P.ε + η < s 0 := by
    have hle : η ≤ (s 0 - P.ε) / 2 := by
      rw [hη_def]; exact div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    linarith [hsol.ε_lt_s_zero]
  obtain ⟨t₀, ht₀_pos, hst₀_eq, hbefore⟩ :=
    exists_first_hit_le hsol.continuousOn_s hs₀_gt ht_bad (by linarith)
  have hderiv_nonpos : deriv s t₀ ≤ 0 := by
    have hsl : Tendsto (slope s t₀) (𝓝[<] t₀) (𝓝 (deriv s t₀)) :=
      ((hsol.differentiableAt_s ht₀_pos).hasDerivAt.tendsto_slope).mono_left
        (nhdsWithin_mono t₀ fun τ hτ ↦ ne_of_lt hτ)
    refine le_of_tendsto hsl ?_
    filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with τ hτ
    rw [slope_def_field, hst₀_eq]
    exact div_nonpos_of_nonneg_of_nonpos
      (by linarith [hbefore τ ⟨hτ.1.le, hτ.2⟩]) (sub_nonpos.mpr hτ.2.le)
  have hfb := hsol.free_boundary t₀ ht₀_pos.le
  rw [hsol.derivWithin_s_eq_deriv ht₀_pos, hst₀_eq, max_eq_left (by linarith)] at hfb
  have hint_le : ∫ r in P.ε..(P.ε + η), (kappaIndepSubBarrier P α r - P.uTilde) * r ^ 2 ≤
      ∫ r in P.ε..(P.ε + η), (u r t₀ - P.uTilde) * r ^ 2 := by
    refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun r hr ↦
      mul_le_mul_of_nonneg_right
        (by linarith [hsub_le t₀ ht₀_pos.le r ⟨hr.1, by linarith [hst₀_eq, hr.2]⟩]) (sq_nonneg r)
    · exact (((contDiff_kappaIndepSubBarrier P α (n := 1)).continuous.sub continuous_const).mul
        (continuous_pow 2)).intervalIntegrable P.ε (P.ε + η)
    · have hu_cont_r : ContinuousOn (fun r ↦ u r t₀) (Icc P.ε (P.ε + η)) :=
        hsol.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn fun r hr ↦ by
          simp only [id_eq]; exact ⟨ht₀_pos.le, by linarith, hr.1, by linarith [hst₀_eq, hr.2]⟩
      exact (uIcc_of_le (by linarith : P.ε ≤ P.ε + η) ▸
        ((hu_cont_r.sub continuousOn_const).mul (continuous_pow 2).continuousOn)).intervalIntegrable
  have h_lhs_nonpos : (P.ε + η) ^ 2 * deriv s t₀ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hderiv_nonpos
  have h_rhs_pos : 0 < P.μ * ∫ r in P.ε..(P.ε + η), (u r t₀ - P.uTilde) * r ^ 2 :=
    mul_pos P.μ_pos (hf_pos.trans_le hint_le)
  linarith

/-- Existence of a threshold `\eta \in (0, s(0) - \varepsilon]` depending only on `(P, s(0), u_0)`
and independent of `\kappa` such that `s(t) - \varepsilon \ge \eta` for all `t \ge 0` whenever
`u_0 > \Gamma u_B / \lambda` on `[\varepsilon, s(0)]`. -/
theorem proposition_1_4 {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hu₀_gt : ∀ r ∈ Icc P.ε (s 0), P.equilDensity < u₀ r) :
    ∃ η ∈ Ioc 0 (s 0 - P.ε), ∀ t ≥ 0, η ≤ s t - P.ε :=
  ⟨kappaIndepRadiusBound P (s 0) u₀,
    ⟨kappaIndepRadiusBound_pos P hsurv hsol.ε_lt_s_zero u₀,
      kappaIndepRadiusBound_le_sub P hsurv hsol.ε_lt_s_zero u₀⟩,
    proposition_1_4_explicit hsurv hsol hu₀_gt⟩

/-! ### Uniform upper bound on `\partial_r u(\varepsilon, t)` -/

/-- Explicit upper bound `C_0(\eta) = \sqrt{\lambda}(\overline u - \underline u) /
(1 - e^{-\sqrt{\lambda}\eta})` for the inner radial density gradient at `r = \varepsilon`. -/
def largeKappaInnerGradBound (P : AngiogenesisParams) (η : ℝ) : ℝ :=
  Real.sqrt P.lam * (P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * η))

/-- Explicit formula for `largeKappaInnerGradBound`. -/
theorem largeKappaInnerGradBound_def (P : AngiogenesisParams) (η : ℝ) :
    largeKappaInnerGradBound P η =
      Real.sqrt P.lam * (P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * η)) := by
  unfold largeKappaInnerGradBound; rfl

/-- Positivity of `largeKappaInnerGradBound P η` for `\eta > 0` under `P.HasSurvivalRegime`. -/
theorem largeKappaInnerGradBound_pos (P : AngiogenesisParams) (hsurv : P.HasSurvivalRegime)
    {η : ℝ} (hη : 0 < η) :
    0 < largeKappaInnerGradBound P η := by
  rw [largeKappaInnerGradBound_def]
  have hden : 0 < 1 - Real.exp (-Real.sqrt P.lam * η) := by
    have h1 : Real.exp (-Real.sqrt P.lam * η) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.sqrt_pos.mpr P.lam_pos])
    linarith
  exact div_pos (mul_pos (Real.sqrt_pos.mpr P.lam_pos) hsurv.uOver_sub_uUnder_pos) hden

/-- Auxiliary exponential supersolution
`\phi(r) = \underline u + ((\overline u - \underline u) / (1 - e^{-\sqrt{\lambda}\eta}))
(1 - e^{-\sqrt{\lambda}(r - \varepsilon)})` bounding `u(r, t)` from above near `r = \varepsilon`. -/
private def largeKappaSuperBarrier (P : AngiogenesisParams) (η r : ℝ) : ℝ :=
  P.uUnder + ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * η))) *
    (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε)))

private theorem largeKappaSuperBarrier_eps (P : AngiogenesisParams) (η : ℝ) :
    largeKappaSuperBarrier P η P.ε = P.uUnder := by
  simp [largeKappaSuperBarrier]

private theorem contDiff_largeKappaSuperBarrier (P : AngiogenesisParams) (η : ℝ)
    {n : WithTop ℕ∞} : ContDiff ℝ n (largeKappaSuperBarrier P η) := by
  unfold largeKappaSuperBarrier
  exact contDiff_const.add (contDiff_const.mul (contDiff_const.sub
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))))

private theorem hasDerivAt_largeKappaSuperBarrier (P : AngiogenesisParams) (η r : ℝ) :
    HasDerivAt (largeKappaSuperBarrier P η)
      (largeKappaInnerGradBound P η * Real.exp (-Real.sqrt P.lam * (r - P.ε))) r := by
  unfold largeKappaSuperBarrier largeKappaInnerGradBound
  have hlin : HasDerivAt (fun x ↦ -Real.sqrt P.lam * (x - P.ε)) (-Real.sqrt P.lam) r := by
    refine (((hasDerivAt_id' r).sub_const P.ε).const_mul (-Real.sqrt P.lam)).congr_deriv ?_
    ring
  refine ((((Real.hasDerivAt_exp _).comp r hlin).const_sub 1).const_mul
    ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * η)))).const_add
      P.uUnder |>.congr_deriv ?_
  ring

private theorem largeKappaSuperBarrier_ode (P : AngiogenesisParams) (η r : ℝ) :
    deriv (deriv (largeKappaSuperBarrier P η)) r - P.lam * largeKappaSuperBarrier P η r +
      P.Γ * P.uB =
      -(P.lam * ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * η))) +
        P.lam * (P.uUnder - P.equilDensity)) := by
  have hd1 : deriv (largeKappaSuperBarrier P η) = fun x ↦
      largeKappaInnerGradBound P η * Real.exp (-Real.sqrt P.lam * (x - P.ε)) := by
    funext x
    exact (hasDerivAt_largeKappaSuperBarrier P η x).deriv
  have hd2 : HasDerivAt (deriv (largeKappaSuperBarrier P η))
      (largeKappaInnerGradBound P η *
        (Real.exp (-Real.sqrt P.lam * (r - P.ε)) * (-Real.sqrt P.lam))) r := by
    rw [hd1]
    have hlin : HasDerivAt (fun x ↦ -Real.sqrt P.lam * (x - P.ε)) (-Real.sqrt P.lam) r := by
      refine (((hasDerivAt_id' r).sub_const P.ε).const_mul (-Real.sqrt P.lam)).congr_deriv ?_
      ring
    exact ((Real.hasDerivAt_exp _).comp r hlin).const_mul _
  rw [hd2.deriv]
  dsimp only [largeKappaSuperBarrier]
  rw [largeKappaInnerGradBound_def]
  have hsq : Real.sqrt P.lam * Real.sqrt P.lam = P.lam := Real.mul_self_sqrt P.lam_pos.le
  have hlam : P.lam * P.equilDensity = P.Γ * P.uB := by
    rw [AngiogenesisParams.equilDensity_def, mul_div_cancel₀ _ P.lam_pos.ne']
  have hnum :
      Real.sqrt P.lam * (P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * η)) *
        (Real.exp (-Real.sqrt P.lam * (r - P.ε)) * -Real.sqrt P.lam) =
      -((Real.sqrt P.lam * Real.sqrt P.lam) *
        ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * η))) *
        Real.exp (-Real.sqrt P.lam * (r - P.ε))) := by ring
  rw [hnum, hsq]
  linear_combination -hlam

/-- Uniform upper bound `\partial_r u(\varepsilon^+, t) \le C_0(\eta)` for all `t > 0` whenever
`s(t) - \varepsilon \ge \eta > 0` for all `t \ge 0` and `u_0` lies below the concave exponential
profile interpolating `\underline u` at `r = \varepsilon` and `\overline u` at `r = s(0)`. -/
theorem proposition_6_1 {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {η : ℝ} (hsurv : P.HasSurvivalRegime)
    (hsol : IsClassicalRadialSolution P κ u₀ u s)
    (hη_pos : 0 < η) (hs_ge : ∀ t ≥ 0, η ≤ s t - P.ε)
    (hu₀_le : ∀ r ∈ Icc P.ε (s 0), u₀ r ≤
      P.uUnder + ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * (s 0 - P.ε)))) *
        (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε)))) :
    ∀ t > 0, derivWithin (fun r ↦ u r t) (Icc P.ε (s t)) P.ε ≤ largeKappaInnerGradBound P η := by
  have hs_gt : ∀ t ≥ 0, P.ε < s t := fun t ht ↦ by linarith [hs_ge t ht]
  have hw_pos : 0 < Real.sqrt P.lam := Real.sqrt_pos.mpr P.lam_pos
  have hdenη_pos : 0 < 1 - Real.exp (-Real.sqrt P.lam * η) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hden_le : 1 - Real.exp (-Real.sqrt P.lam * η) ≤
      1 - Real.exp (-Real.sqrt P.lam * (s 0 - P.ε)) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith [hs_ge 0 le_rfl])) 1
  intro t ht
  have hst : P.ε < s t := hs_gt t ht.le
  have hs_cont : ContinuousOn s (Icc 0 t) := hsol.continuousOn_s.mono Icc_subset_Ici_self
  have hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2)
      {p | p.2 ∈ Icc 0 t ∧ p.1 ∈ Icc P.ε (s p.2)} :=
    hsol.continuousOn_u.mono fun p hp ↦ ⟨hp.1.1, hs_gt p.2 hp.1.1, hp.2.1, hp.2.2⟩
  have hφ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ largeKappaSuperBarrier P η p.1)
      {p | p.2 ∈ Icc 0 t ∧ p.1 ∈ Icc P.ε (s p.2)} :=
    (contDiff_largeKappaSuperBarrier P η (n := 1)).continuous.comp continuous_fst |>.continuousOn
  have hcomp : ∀ r ∈ Icc P.ε (s t), u r t ≤ largeKappaSuperBarrier P η r :=
    parabolic_sub_super_comparison_radial (T₀ := 0) (T₁ := t) (r₁ := P.ε) (κ := κ) (s := s)
      (c := fun _ _ ↦ P.lam) (v := u) (u := fun r _ ↦ largeKappaSuperBarrier P η r)
      ht.le hsol.κ_pos hs_cont (fun _ _ _ _ ↦ P.lam_pos.le) hu_cont hφ_cont
      (fun r hr ↦ by
        rw [hsol.ic_eq r hr]
        refine (hu₀_le r hr).trans ?_
        dsimp only [largeKappaSuperBarrier]
        have hnum_nonneg :
            0 ≤ (P.uOver - P.uUnder) * (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε))) :=
          mul_nonneg hsurv.uOver_sub_uUnder_pos.le
            (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hr.1])))
        have hdiv_le := div_le_div_of_nonneg_left hnum_nonneg hdenη_pos hden_le
        linarith [div_mul_eq_mul_div (P.uOver - P.uUnder)
            (1 - Real.exp (-Real.sqrt P.lam * (s 0 - P.ε)))
            (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε))),
          div_mul_eq_mul_div (P.uOver - P.uUnder) (1 - Real.exp (-Real.sqrt P.lam * η))
            (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε)))])
      (fun τ hτ ↦ by
        have hsτ := hs_gt τ hτ.1.le
        rw [hsol.bc_inner τ hτ.1.le hsτ, hsol.bc_outer τ hτ.1.le hsτ, largeKappaSuperBarrier_eps]
        refine ⟨le_rfl, ?_⟩
        dsimp only [largeKappaSuperBarrier]
        have h1 : Real.exp (-Real.sqrt P.lam * (s τ - P.ε)) ≤ Real.exp (-Real.sqrt P.lam * η) :=
          Real.exp_le_exp.mpr (by nlinarith [hs_ge τ hτ.1.le])
        have hdiv_ge := (le_div_iff₀ hdenη_pos).mpr
          (by nlinarith [hsurv.uOver_sub_uUnder_pos] :
            (P.uOver - P.uUnder) * (1 - Real.exp (-Real.sqrt P.lam * η)) ≤
              (P.uOver - P.uUnder) * (1 - Real.exp (-Real.sqrt P.lam * (s τ - P.ε))))
        linarith [div_mul_eq_mul_div (P.uOver - P.uUnder) (1 - Real.exp (-Real.sqrt P.lam * η))
          (1 - Real.exp (-Real.sqrt P.lam * (s τ - P.ε)))])
      (fun τ hτ r hr ↦ (hsol.contDiffAt_r_two τ hτ.1 r hr).differentiableAt (by norm_num))
      (fun _ _ r _ ↦ (contDiff_largeKappaSuperBarrier P η (n := 1)).differentiable one_ne_zero r)
      (fun τ hτ r hr ↦ ((hsol.contDiffAt_r_two τ hτ.1 r hr).derivWithin
        (m := 1) (by norm_num)).differentiableAt (by norm_num))
      (fun _ _ r _ ↦ (((contDiff_largeKappaSuperBarrier P η (n := 2)).contDiffAt).derivWithin
        (m := 1) (by norm_num)).differentiableAt (by norm_num))
      (fun τ hτ r hr ↦ hsol.differentiableAt_t τ hτ.1 r hr)
      (fun _ _ _ _ ↦ differentiableAt_const _)
      (fun τ hτ r hr ↦ by
        simp only [deriv_const', mul_zero]
        have hpde := hsol.pde_eq τ hτ.1 r hr
        have hode := largeKappaSuperBarrier_ode P η r
        have hpos1 : 0 < P.lam * ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * η))) :=
          mul_pos P.lam_pos (div_pos hsurv.uOver_sub_uUnder_pos hdenη_pos)
        have hpos2 : 0 < P.lam * (P.uUnder - P.equilDensity) :=
          mul_pos P.lam_pos hsurv.uUnder_sub_equilDensity_pos
        linarith)
      t ⟨ht.le, le_rfl⟩
  have hdiff_u : DifferentiableWithinAt ℝ (fun r ↦ u r t) (Icc P.ε (s t)) P.ε :=
    hsol.differentiableOn_r t ht.le hst P.ε ⟨le_rfl, hst.le⟩
  have hsl_u : Tendsto (slope (fun r ↦ u r t) P.ε) (𝓝[Icc P.ε (s t) \ {P.ε}] P.ε)
      (𝓝 (derivWithin (fun r ↦ u r t) (Icc P.ε (s t)) P.ε)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hdiff_u.hasDerivWithinAt
  have hsl_φ : Tendsto (slope (largeKappaSuperBarrier P η) P.ε) (𝓝[Icc P.ε (s t) \ {P.ε}] P.ε)
      (𝓝 (largeKappaInnerGradBound P η)) := by
    simpa using hasDerivWithinAt_iff_tendsto_slope.mp
      ((hasDerivAt_largeKappaSuperBarrier P η P.ε).hasDerivWithinAt (s := Icc P.ε (s t)))
  have hnhds_ne : (𝓝[Icc P.ε (s t) \ {P.ε}] P.ε).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    exact closure_mono (s := Ioo P.ε (s t))
      (fun r hr ↦ And.intro (Ioo_subset_Icc_self hr) hr.1.ne')
      (by rw [closure_Ioo hst.ne]; exact ⟨le_rfl, hst.le⟩)
  refine tendsto_le_of_eventuallyLE hsl_u hsl_φ ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [slope_def_field, slope_def_field, hsol.bc_inner t ht.le hst, largeKappaSuperBarrier_eps]
  exact div_le_div_of_nonneg_right (by linarith [hcomp r hr.1]) (sub_nonneg.mpr hr.1.1)

/-! ### Threshold `\kappa_\star` and quadratic discriminant bounds -/

/-- Explicit diffusion-ratio threshold `\kappa_\star(\eta)` ensuring positive discriminant in the
quadratic volume-growth estimate when `\kappa \ge \kappa_\star(\eta)`. -/
def kappaStar (P : AngiogenesisParams) (η : ℝ) : ℝ :=
  max (2 * P.lam / (P.μ * (P.uOver - P.uTilde)))
    ((16 / (P.μ * (P.uOver - P.uTilde) ^ 2)) *
      (P.lam * P.uTilde + largeKappaInnerGradBound P η / η +
        (1 / P.ε ^ 2) * (2 * P.uOver + 2 * P.ε * (P.uOver - P.uUnder) / η)))

/-- Explicit formula for `kappaStar`. -/
theorem kappaStar_def (P : AngiogenesisParams) (η : ℝ) :
    kappaStar P η =
      max (2 * P.lam / (P.μ * (P.uOver - P.uTilde)))
        ((16 / (P.μ * (P.uOver - P.uTilde) ^ 2)) *
          (P.lam * P.uTilde + largeKappaInnerGradBound P η / η +
            (1 / P.ε ^ 2) * (2 * P.uOver + 2 * P.ε * (P.uOver - P.uUnder) / η))) := by
  unfold kappaStar; rfl

/-- Positivity of `kappaStar P η` under `P.HasSurvivalRegime`. -/
theorem kappaStar_pos (P : AngiogenesisParams) (hsurv : P.HasSurvivalRegime) (η : ℝ) :
    0 < kappaStar P η := by
  rw [kappaStar_def]
  exact lt_of_lt_of_le
    (div_pos (mul_pos zero_lt_two P.lam_pos) (mul_pos P.μ_pos hsurv.uOver_sub_uTilde_pos))
    (le_max_left _ _)

private theorem kappa_sub_lam_sq_ge {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {κ : ℝ} (hκ_ge1 : 2 * P.lam / (P.μ * (P.uOver - P.uTilde)) ≤ κ) :
    (κ * (P.uOver - P.uTilde)) ^ 2 / 4 ≤ (κ * (P.uOver - P.uTilde) - P.lam / P.μ) ^ 2 := by
  have hu := hsurv.uOver_sub_uTilde_pos; have hμ := P.μ_pos
  have h1 := (div_le_iff₀ (mul_pos hμ hu)).mp hκ_ge1
  have h2 : P.lam / P.μ ≤ κ * (P.uOver - P.uTilde) / 2 := by
    rw [div_le_div_iff₀ hμ zero_lt_two]
    linarith [show κ * (P.μ * (P.uOver - P.uTilde)) = P.μ * (κ * (P.uOver - P.uTilde)) by ring]
  have hlin : κ * (P.uOver - P.uTilde) / 2 ≤ κ * (P.uOver - P.uTilde) - P.lam / P.μ := by linarith
  have hsq := mul_self_le_mul_self (by linarith [div_pos P.lam_pos hμ]) hlin
  linarith [show (κ * (P.uOver - P.uTilde) / 2) * (κ * (P.uOver - P.uTilde) / 2) =
      (κ * (P.uOver - P.uTilde)) ^ 2 / 4 by ring,
    show (κ * (P.uOver - P.uTilde) - P.lam / P.μ) * (κ * (P.uOver - P.uTilde) - P.lam / P.μ) =
      (κ * (P.uOver - P.uTilde) - P.lam / P.μ) ^ 2 by ring]

/-- Non-strict quadratic discriminant inequality for all `\kappa \ge \kappa_\star(\eta)`:
`(4\kappa / \mu)(\lambda \widetilde u + C_0 / \eta + (1/\varepsilon^2)(2\overline u +
2\varepsilon(\overline u - \underline u) / \eta)) \le (\kappa(\overline u - \widetilde u) -
\lambda / \mu)^2`. -/
theorem lemma_6_2_ge {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {η κ : ℝ} (hκ : kappaStar P η ≤ κ) :
    (4 * κ / P.μ) * (P.lam * P.uTilde + largeKappaInnerGradBound P η / η +
        (1 / P.ε ^ 2) * (2 * P.uOver + 2 * P.ε * (P.uOver - P.uUnder) / η)) ≤
      (κ * (P.uOver - P.uTilde) - P.lam / P.μ) ^ 2 := by
  have hκ_pos : 0 < κ := (kappaStar_pos P hsurv η).trans_le hκ
  rw [kappaStar_def] at hκ
  have hsq_ge := kappa_sub_lam_sq_ge hsurv (le_trans (le_max_left _ _) hκ)
  set A := P.lam * P.uTilde + largeKappaInnerGradBound P η / η +
    (1 / P.ε ^ 2) * (2 * P.uOver + 2 * P.ε * (P.uOver - P.uUnder) / η)
  have hden2_pos : 0 < P.μ * (P.uOver - P.uTilde) ^ 2 :=
    mul_pos P.μ_pos (sq_pos_of_pos hsurv.uOver_sub_uTilde_pos)
  have hmul2 : 16 * A ≤ κ * (P.μ * (P.uOver - P.uTilde) ^ 2) := by
    have h1 := (div_le_iff₀ hden2_pos).mp
      (by simpa only [div_mul_eq_mul_div] using le_trans (le_max_right _ _) hκ)
    linarith
  have hmul3 : (4 * κ / P.μ) * A ≤ (κ * (P.uOver - P.uTilde)) ^ 2 / 4 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ P.μ_pos (by norm_num)]
    have hκ_mul := mul_le_mul_of_nonneg_left hmul2 hκ_pos.le
    linarith [show κ * (16 * A) = 4 * κ * A * 4 by ring,
      show κ * (κ * (P.μ * (P.uOver - P.uTilde) ^ 2)) =
        P.μ * (κ * (P.uOver - P.uTilde)) ^ 2 by ring]
  exact hmul3.trans hsq_ge

/-- Strict quadratic discriminant inequality for `\kappa > \kappa_\star(\eta)`:
`(4\kappa / \mu)(\lambda \widetilde u + C_0 / \eta + (1/\varepsilon^2)(2\overline u +
2\varepsilon(\overline u - \underline u) / \eta)) < (\kappa(\overline u - \widetilde u) -
\lambda / \mu)^2`. -/
theorem lemma_6_2 {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {η κ : ℝ} (hκ : kappaStar P η < κ) :
    (4 * κ / P.μ) * (P.lam * P.uTilde + largeKappaInnerGradBound P η / η +
        (1 / P.ε ^ 2) * (2 * P.uOver + 2 * P.ε * (P.uOver - P.uUnder) / η)) <
      (κ * (P.uOver - P.uTilde) - P.lam / P.μ) ^ 2 := by
  have hκ_pos : 0 < κ := (kappaStar_pos P hsurv η).trans hκ
  rw [kappaStar_def] at hκ
  have hsq_ge := kappa_sub_lam_sq_ge hsurv (le_trans (le_max_left _ _) hκ.le)
  set A := P.lam * P.uTilde + largeKappaInnerGradBound P η / η +
    (1 / P.ε ^ 2) * (2 * P.uOver + 2 * P.ε * (P.uOver - P.uUnder) / η)
  have hden2_pos : 0 < P.μ * (P.uOver - P.uTilde) ^ 2 :=
    mul_pos P.μ_pos (sq_pos_of_pos hsurv.uOver_sub_uTilde_pos)
  have hmul2 : 16 * A < κ * (P.μ * (P.uOver - P.uTilde) ^ 2) := by
    have h1 := (div_lt_iff₀ hden2_pos).mp
      (by simpa only [div_mul_eq_mul_div] using lt_of_le_of_lt (le_max_right _ _) hκ)
    linarith
  have hmul3 : (4 * κ / P.μ) * A < (κ * (P.uOver - P.uTilde)) ^ 2 / 4 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ P.μ_pos (by norm_num)]
    have hκ_mul := mul_lt_mul_of_pos_left hmul2 hκ_pos
    linarith [show κ * (16 * A) = 4 * κ * A * 4 by ring,
      show κ * (κ * (P.μ * (P.uOver - P.uTilde) ^ 2)) =
        P.μ * (κ * (P.uOver - P.uTilde)) ^ 2 by ring]
  exact hmul3.trans_le hsq_ge

/-- Strict quadratic discriminant inequality for all `\kappa \ge \kappa_\star(\eta)` retaining the
strictly negative bulk source term `-\Gamma u_B`:
`(4\kappa / \mu)(\lambda \widetilde u - \Gamma u_B + C_0 / \eta + (1/\varepsilon^2)(2\overline u +
2\varepsilon(\overline u - \underline u) / \eta)) < (\kappa(\overline u - \widetilde u) -
\lambda / \mu)^2`. -/
theorem lemma_6_2_strict_of_ge {P : AngiogenesisParams} (hsurv : P.HasSurvivalRegime)
    {η κ : ℝ} (hκ : kappaStar P η ≤ κ) :
    (4 * κ / P.μ) * (P.lam * P.uTilde - P.Γ * P.uB + largeKappaInnerGradBound P η / η +
        (1 / P.ε ^ 2) * (2 * P.uOver + 2 * P.ε * (P.uOver - P.uUnder) / η)) <
      (κ * (P.uOver - P.uTilde) - P.lam / P.μ) ^ 2 := by
  have hκ_pos : 0 < κ := (kappaStar_pos P hsurv η).trans_le hκ
  have hfac_pos : 0 < 4 * κ / P.μ := div_pos (by linarith) P.μ_pos
  have hΓuB_pos : 0 < P.Γ * P.uB := mul_pos P.Γ_pos P.uB_pos
  have hlt :
      (4 * κ / P.μ) * (P.lam * P.uTilde - P.Γ * P.uB + largeKappaInnerGradBound P η / η +
          (1 / P.ε ^ 2) * (2 * P.uOver + 2 * P.ε * (P.uOver - P.uUnder) / η)) <
        (4 * κ / P.μ) * (P.lam * P.uTilde + largeKappaInnerGradBound P η / η +
          (1 / P.ε ^ 2) * (2 * P.uOver + 2 * P.ε * (P.uOver - P.uUnder) / η)) :=
    mul_lt_mul_of_pos_left (by linarith) hfac_pos
  exact hlt.trans_le (lemma_6_2_ge hsurv hκ)

end Papers.arxiv_2607_05610
