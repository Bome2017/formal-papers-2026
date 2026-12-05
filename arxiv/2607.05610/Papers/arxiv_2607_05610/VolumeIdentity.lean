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
# Normalized Tumor Volume Identity

Integral-differential evolution identity for the normalized active tumor shell volume
`h(t) = (s(t)³ - ε³) / 3` of classical radial solutions to the angiogenesis-driven free-boundary
tumor growth problem.

## Main declarations

* `Papers.arxiv_2607_05610.scaledTumorVolume`: normalized active tumor shell volume
  `h(t) = (s(t)³ - ε³) / 3`, together with positivity, continuity, and time-derivative lemmas.
* `Papers.arxiv_2607_05610.initialVolumeConstant`: initial volume constant
  `\overline\gamma = (\kappa \overline u - \lambda / \mu)((s_0^3 - \varepsilon^3) / 3) -
  \kappa \int_\varepsilon^{s_0} r^2 u_0(r)\,dr`.
* `Papers.arxiv_2607_05610.spatial_laplacian_moment_eq`: second-moment integration-by-parts
  identity for `\int_\varepsilon^{s(\tau)} r^2 \partial_r^2 u(r, \tau)\,dr`.
* `Papers.arxiv_2607_05610.lemma_5_1_of_eps_lt`,
  `Papers.arxiv_2607_05610.lemma_5_1`: integral-differential identity expressing
  `(\kappa / \mu)\dot h(t)` in terms of boundary radial fluxes, shell density averages, and
  integrated normalized volume.

## Source correspondence

* **Section 5 (`JULY_31.tex`, `arXiv:2607.05610v2`)**: Lemma
  `\label{lpèkoijhugyvftcdrxsedctfvygbhjnkm}`, `\eqref{hdefn}`, `\eqref{dctfuvygibuhonijpmko,}`,
  `\eqref{overgammadefn}`, `\eqref{xcfgyucsfghujicvh}`, `\eqref{xcfgyucsfghujicvh1}`,
  `\eqref{xcfgyucsfghujicvh4}`, `\eqref{xcfgyucsfghujicvh2}`, `\eqref{vfdedfghPASKJdmedf}`, and
  `\eqref{xcfgyucsfghujicvh3}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped Topology ContDiff

namespace Papers.arxiv_2607_05610

/-! ### Normalized tumor volume and initial volume constant -/

/-- Normalized active tumor shell volume `h(t) = (s(t)³ - ε³) / 3`. -/
def scaledTumorVolume (P : AngiogenesisParams) (s : ℝ → ℝ) (t : ℝ) : ℝ :=
  (s t ^ 3 - P.ε ^ 3) / 3

/-- Explicit formula for `scaledTumorVolume`. -/
theorem scaledTumorVolume_def (P : AngiogenesisParams) (s : ℝ → ℝ) (t : ℝ) :
    scaledTumorVolume P s t = (s t ^ 3 - P.ε ^ 3) / 3 := by
  unfold scaledTumorVolume
  rfl

/-- Evaluation of `scaledTumorVolume` at time `t`. -/
@[simp]
theorem scaledTumorVolume_apply (P : AngiogenesisParams) (s : ℝ → ℝ) (t : ℝ) :
    scaledTumorVolume P s t = (s t ^ 3 - P.ε ^ 3) / 3 := by
  unfold scaledTumorVolume
  rfl

/-- Strict positivity of `scaledTumorVolume P s t` whenever `P.ε < s t`. -/
theorem scaledTumorVolume_pos (P : AngiogenesisParams) {s : ℝ → ℝ} {t : ℝ} (hst : P.ε < s t) :
    0 < scaledTumorVolume P s t := by
  rw [scaledTumorVolume_def]
  have hcube : P.ε ^ 3 < s t ^ 3 := pow_lt_pow_left₀ hst P.ε_pos.le (by norm_num : 3 ≠ 0)
  linarith

/-- Continuity of `scaledTumorVolume P s` on any set where `s` is continuous. -/
theorem continuousOn_scaledTumorVolume (P : AngiogenesisParams) {s : ℝ → ℝ} {A : Set ℝ}
    (hs : ContinuousOn s A) :
    ContinuousOn (scaledTumorVolume P s) A := by
  have hfun : scaledTumorVolume P s = fun t ↦ (s t ^ 3 - P.ε ^ 3) / 3 := by
    funext t
    exact scaledTumorVolume_def P s t
  rw [hfun]
  exact ((hs.pow 3).sub continuousOn_const).div_const 3

/-- Within-set derivative of `scaledTumorVolume P s` where `s` is differentiable within `A`. -/
theorem hasDerivWithinAt_scaledTumorVolume (P : AngiogenesisParams) {s : ℝ → ℝ} {A : Set ℝ}
    {t : ℝ} (hs : DifferentiableWithinAt ℝ s A t) :
    HasDerivWithinAt (scaledTumorVolume P s) (s t ^ 2 * derivWithin s A t) A t := by
  have hfun : scaledTumorVolume P s = fun τ ↦ (s τ ^ 3 - P.ε ^ 3) / 3 := by
    funext τ
    exact scaledTumorVolume_def P s τ
  rw [hfun]
  have hcube : HasDerivWithinAt (fun τ ↦ s τ ^ 3 - P.ε ^ 3)
      (3 * s t ^ 2 * derivWithin s A t) A t := by
    simpa [Nat.add_one_sub_one] using (hs.hasDerivWithinAt.pow 3).sub_const (P.ε ^ 3)
  refine (hcube.div_const 3).congr_deriv ?_
  ring

/-- Time derivative of `scaledTumorVolume P s` when `s` is differentiable at `t`. -/
theorem hasDerivAt_scaledTumorVolume (P : AngiogenesisParams) {s : ℝ → ℝ} {t : ℝ}
    (hs : DifferentiableAt ℝ s t) :
    HasDerivAt (scaledTumorVolume P s) (s t ^ 2 * deriv s t) t := by
  have hfun : scaledTumorVolume P s = fun τ ↦ (s τ ^ 3 - P.ε ^ 3) / 3 := by
    funext τ
    exact scaledTumorVolume_def P s τ
  rw [hfun]
  have hcube : HasDerivAt (fun τ ↦ s τ ^ 3 - P.ε ^ 3) (3 * s t ^ 2 * deriv s t) t := by
    simpa [Nat.add_one_sub_one] using (hs.hasDerivAt.pow 3).sub_const (P.ε ^ 3)
  refine (hcube.div_const 3).congr_deriv ?_
  ring

/-- Explicit formula `deriv (scaledTumorVolume P s) t = s t ^ 2 * deriv s t` when `s` is
differentiable at `t`. -/
theorem deriv_scaledTumorVolume (P : AngiogenesisParams) {s : ℝ → ℝ} {t : ℝ}
    (hs : DifferentiableAt ℝ s t) :
    deriv (scaledTumorVolume P s) t = s t ^ 2 * deriv s t :=
  (hasDerivAt_scaledTumorVolume P hs).deriv

/-- Initial volume constant
`\overline\gamma = (\kappa \overline u - \lambda / \mu)((s_0^3 - \varepsilon^3) / 3) -
\kappa \int_\varepsilon^{s_0} r^2 u_0(r)\,dr`. -/
def initialVolumeConstant (P : AngiogenesisParams) (κ : ℝ) (s₀ : ℝ) (u₀ : ℝ → ℝ) : ℝ :=
  (κ * P.uOver - P.lam / P.μ) * ((s₀ ^ 3 - P.ε ^ 3) / 3) - κ * ∫ r in P.ε..s₀, r ^ 2 * u₀ r

/-- Explicit formula for `initialVolumeConstant`. -/
theorem initialVolumeConstant_def (P : AngiogenesisParams) (κ : ℝ) (s₀ : ℝ) (u₀ : ℝ → ℝ) :
    initialVolumeConstant P κ s₀ u₀ =
      (κ * P.uOver - P.lam / P.μ) * ((s₀ ^ 3 - P.ε ^ 3) / 3) -
        κ * ∫ r in P.ε..s₀, r ^ 2 * u₀ r := by
  unfold initialVolumeConstant
  rfl

/-- Evaluation of `initialVolumeConstant`. -/
@[simp]
theorem initialVolumeConstant_apply (P : AngiogenesisParams) (κ : ℝ) (s₀ : ℝ) (u₀ : ℝ → ℝ) :
    initialVolumeConstant P κ s₀ u₀ =
      (κ * P.uOver - P.lam / P.μ) * ((s₀ ^ 3 - P.ε ^ 3) / 3) -
        κ * ∫ r in P.ε..s₀, r ^ 2 * u₀ r := by
  unfold initialVolumeConstant
  rfl

/-! ### Interval-integrability and moving-domain integral helpers -/

/-- A function that is continuous and uniformly bounded on an open interval `(a, b)` is interval
integrable on `a..b`. -/
private theorem intervalIntegrable_of_continuousOn_Ioo_bdd {f : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Ioo a b)) (hbdd : ∀ r ∈ Ioo a b, ‖f r‖ ≤ C) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mp ?_
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp⟩
  refine Integrable.of_bound (hcont.aestronglyMeasurable measurableSet_Ioo) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact hbdd r hr

/-- Norm bound on an interval integral from a pointwise bound on the open interval `(a, b)`. -/
private theorem norm_intervalIntegral_le_of_norm_le_Ioo {f : ℝ → ℝ} {a b C : ℝ}
    (hab : a ≤ b) (_hC : 0 ≤ C) (hbdd : ∀ r ∈ Ioo a b, ‖f r‖ ≤ C) :
    ‖∫ r in a..b, f r‖ ≤ C * (b - a) := by
  rw [intervalIntegral.integral_of_le hab, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  have hle := norm_setIntegral_le_of_norm_le_const (measure_Ioo_lt_top (μ := volume)) hbdd
  rw [Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hab)] at hle
  exact hle

/-- Spatial `r² ∂²_r u(r, τ)` is interval integrable across `[ε, s(τ)]` at every positive time
`τ > 0` with `s(τ) > ε`. -/
private theorem intervalIntegrable_sq_mul_deriv2_r {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsol : IsClassicalRadialSolution P κ u₀ u s)
    {τ : ℝ} (hτ : 0 < τ) (hst : P.ε < s τ) :
    IntervalIntegrable (fun r ↦ r ^ 2 * deriv (deriv (fun ρ ↦ u ρ τ)) r) volume P.ε (s τ) := by
  obtain ⟨B_t, hB_t⟩ := hsol.bddAbove_deriv_t τ τ hτ le_rfl
  have hu_cont : ContinuousOn (fun r ↦ u r τ) (Icc P.ε (s τ)) :=
    hsol.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr ↦ ⟨hτ.le, hst, hr.1, hr.2⟩
  obtain ⟨B_u, hB_u⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  have hdt_cont : ContinuousOn (fun r ↦ deriv (fun θ ↦ u r θ) τ) (Ioo P.ε (s τ)) :=
    hsol.continuousOn_deriv_t.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr ↦ ⟨hτ, hr.1, hr.2⟩
  have hd2_eq : ∀ r ∈ Ioo P.ε (s τ),
      deriv (deriv (fun ρ ↦ u ρ τ)) r =
        κ * deriv (fun θ ↦ u r θ) τ + P.lam * u r τ - P.Γ * P.uB := by
    intro r hr
    linarith [hsol.pde_eq τ hτ r hr]
  have hd2_rhs_cont : ContinuousOn
      (fun r ↦ κ * deriv (fun θ ↦ u r θ) τ + P.lam * u r τ - P.Γ * P.uB) (Ioo P.ε (s τ)) :=
    ((continuousOn_const.mul hdt_cont).add
      (continuousOn_const.mul (hu_cont.mono Ioo_subset_Icc_self))).sub continuousOn_const
  have hd2_cont : ContinuousOn (fun r ↦ deriv (deriv (fun ρ ↦ u ρ τ)) r) (Ioo P.ε (s τ)) :=
    hd2_rhs_cont.congr fun r hr ↦ hd2_eq r hr
  refine intervalIntegrable_of_continuousOn_Ioo_bdd hst.le
    (((continuous_pow 2).continuousOn).mul hd2_cont)
    (C := s τ ^ 2 * (|κ| * max B_t 0 + P.lam * max B_u 0 + P.Γ * P.uB)) fun r hr ↦ ?_
  have hr_pos : 0 < r := P.ε_pos.trans hr.1
  have hr_sq : r ^ 2 ≤ s τ ^ 2 := sq_le_sq' (by linarith [hr.2]) hr.2.le
  have hdt_le : |deriv (fun θ ↦ u r θ) τ| ≤ max B_t 0 :=
    (hB_t ⟨(r, τ), ⟨⟨le_rfl, le_rfl⟩, hr⟩, rfl⟩).trans (le_max_left _ _)
  have hu_le : |u r τ| ≤ max B_u 0 :=
    (Real.norm_eq_abs _ ▸ hB_u r (Ioo_subset_Icc_self hr)).trans (le_max_left _ _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg r), hd2_eq r hr]
  have h1 : |κ * deriv (fun θ ↦ u r θ) τ + P.lam * u r τ - P.Γ * P.uB| ≤
      |κ| * max B_t 0 + P.lam * max B_u 0 + P.Γ * P.uB := by
    have htri1 : |κ * deriv (fun θ ↦ u r θ) τ + P.lam * u r τ - P.Γ * P.uB| ≤
        |κ * deriv (fun θ ↦ u r θ) τ + P.lam * u r τ| + P.Γ * P.uB := by
      simpa [abs_of_pos (mul_pos P.Γ_pos P.uB_pos)] using
        abs_sub (κ * deriv (fun θ ↦ u r θ) τ + P.lam * u r τ) (P.Γ * P.uB)
    have htri2 : |κ * deriv (fun θ ↦ u r θ) τ + P.lam * u r τ| ≤
        |κ| * |deriv (fun θ ↦ u r θ) τ| + P.lam * |u r τ| := by
      simpa [abs_mul, abs_of_pos P.lam_pos] using
        abs_add_le (κ * deriv (fun θ ↦ u r θ) τ) (P.lam * u r τ)
    have hκdt : |κ| * |deriv (fun θ ↦ u r θ) τ| ≤ |κ| * max B_t 0 :=
      mul_le_mul_of_nonneg_left hdt_le (abs_nonneg κ)
    have hlamu : P.lam * |u r τ| ≤ P.lam * max B_u 0 :=
      mul_le_mul_of_nonneg_left hu_le P.lam_pos.le
    linarith
  exact mul_le_mul hr_sq h1 (abs_nonneg _) (sq_nonneg _)

/-! ### Spatial second-derivative moment identity -/

/-- Second-moment integration-by-parts identity expressing
`\int_\varepsilon^{s(\tau)} r^2 \partial_r^2 u(r, \tau)\,dr` in terms of the boundary radial
derivatives and boundary Dirichlet values of a classical radial solution. -/
theorem spatial_laplacian_moment_eq {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsol : IsClassicalRadialSolution P κ u₀ u s)
    {τ : ℝ} (hτ : 0 < τ) (hst : P.ε < s τ) :
    ∫ r in P.ε..(s τ), r ^ 2 * deriv (deriv (fun ρ ↦ u ρ τ)) r =
      s τ ^ 2 * derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) (s τ) -
        P.ε ^ 2 * derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) P.ε -
        2 * P.uOver * s τ + 2 * P.ε * P.uUnder + 2 * ∫ r in P.ε..(s τ), u r τ := by
  let F : ℝ → ℝ := fun r ↦
    r ^ 2 * derivWithin (fun ρ ↦ u ρ τ) (Icc P.ε (s τ)) r - 2 * r * u r τ
  have hu_cont : ContinuousOn (fun r ↦ u r τ) (Icc P.ε (s τ)) :=
    hsol.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr ↦ ⟨hτ.le, hst, hr.1, hr.2⟩
  have hdr_cont : ContinuousOn (fun r ↦ derivWithin (fun ρ ↦ u ρ τ) (Icc P.ε (s τ)) r)
      (Icc P.ε (s τ)) :=
    hsol.continuousOn_deriv_r.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr ↦ ⟨hτ.le, hst, hr.1, hr.2⟩
  have hF_cont : ContinuousOn F (Icc P.ε (s τ)) :=
    (((continuous_pow 2).continuousOn).mul hdr_cont).sub
      ((continuousOn_const.mul continuousOn_id).mul hu_cont)
  have hF_deriv : ∀ r ∈ Ioo P.ε (s τ),
      HasDerivAt F (r ^ 2 * deriv (deriv (fun ρ ↦ u ρ τ)) r - 2 * u r τ) r := by
    intro r hr
    have hcd := hsol.contDiffAt_r_two τ hτ r hr
    have hg1 : HasDerivAt (fun ρ ↦ u ρ τ) (deriv (fun ρ ↦ u ρ τ) r) r :=
      (hcd.differentiableAt (by norm_num)).hasDerivAt
    have hg2 : HasDerivAt (deriv (fun ρ ↦ u ρ τ)) (deriv (deriv (fun ρ ↦ u ρ τ)) r) r :=
      ((hcd.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
    have hev : F =ᶠ[𝓝 r] fun ρ ↦ ρ ^ 2 * deriv (fun x ↦ u x τ) ρ - 2 * ρ * u ρ τ := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with ρ hρ
      simp only [F, derivWithin_of_mem_nhds (Icc_mem_nhds hρ.1 hρ.2)]
    have hraw : HasDerivAt (fun ρ ↦ ρ ^ 2 * deriv (fun x ↦ u x τ) ρ - 2 * ρ * u ρ τ)
        (r ^ 2 * deriv (deriv (fun ρ ↦ u ρ τ)) r - 2 * u r τ) r := by
      have hp1 : HasDerivAt (fun ρ : ℝ ↦ ρ ^ 2) (2 * r) r := by
        simpa using hasDerivAt_pow 2 r
      have hp2 : HasDerivAt (fun ρ : ℝ ↦ 2 * ρ) 2 r := by
        simpa using (hasDerivAt_id' r).const_mul 2
      refine ((hp1.mul hg2).sub (hp2.mul hg1)).congr_deriv ?_
      ring
    exact hraw.congr_of_eventuallyEq hev
  have hint_d2 := intervalIntegrable_sq_mul_deriv2_r hsol hτ hst
  have hint_u : IntervalIntegrable (fun r ↦ u r τ) volume P.ε (s τ) :=
    (uIcc_of_le hst.le ▸ hu_cont).intervalIntegrable
  have hint_2u : IntervalIntegrable (fun r ↦ 2 * u r τ) volume P.ε (s τ) :=
    hint_u.const_mul 2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst.le hF_cont hF_deriv
    (hint_d2.sub hint_2u)
  rw [intervalIntegral.integral_sub hint_d2 hint_2u, intervalIntegral.integral_const_mul] at hftc
  have hFs : F (s τ) =
      s τ ^ 2 * derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) (s τ) - 2 * s τ * P.uOver := by
    simp only [F, hsol.bc_outer τ hτ.le hst]
  have hFε : F P.ε =
      P.ε ^ 2 * derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) P.ε - 2 * P.ε * P.uUnder := by
    simp only [F, hsol.bc_inner τ hτ.le hst]
  rw [hFs, hFε] at hftc
  linarith

/-! ### Continuity and Leibniz differentiation of moving-boundary radial integrals -/

/-- Continuity of a moving-upper-limit integral `τ ↦ ∫ r in a..(s τ), w r τ` on `[0, t]` when `s`
is continuous with `a ≤ s` on `[0, t]` and `(r, τ) ↦ w r τ` is continuous on the closed moving
trapezoid `{(r, τ) : τ ∈ [0, t], a ≤ r ≤ s(τ)}`. -/
private theorem continuousOn_moving_integral {a t : ℝ} {s : ℝ → ℝ}
    (hs_cont : ContinuousOn s (Icc 0 t)) (hs_ge : ∀ τ ∈ Icc 0 t, a ≤ s τ) {w : ℝ → ℝ → ℝ}
    (hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2)
      {p | p.2 ∈ Icc 0 t ∧ p.1 ∈ Icc a (s p.2)}) :
    ContinuousOn (fun τ ↦ ∫ r in a..(s τ), w r τ) (Icc 0 t) := by
  obtain ⟨B_s, hB_s⟩ := isCompact_Icc.exists_bound_of_continuousOn hs_cont
  let S : ℝ := max B_s (s 0)
  have hS_ge : ∀ τ ∈ Icc 0 t, s τ ≤ S := fun τ hτ ↦
    (le_abs_self (s τ)).trans ((Real.norm_eq_abs _ ▸ hB_s τ hτ).trans (le_max_left _ _))
  let D : Set (ℝ × ℝ) := {p | p.2 ∈ Icc 0 t ∧ p.1 ∈ Icc a (s p.2)}
  have hD_compact : IsCompact D := by
    let R : Set (ℝ × ℝ) := Icc a S ×ˢ Icc 0 t
    have hR_compact : IsCompact R := isCompact_Icc.prod isCompact_Icc
    have hR_closed : IsClosed R := isClosed_Icc.prod isClosed_Icc
    have hsub_closed : IsClosed {p : ℝ × ℝ | p ∈ R ∧ p.1 ≤ s p.2} :=
      hR_closed.isClosed_le continuous_fst.continuousOn
        (hs_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2)
    have hset_eq : {p : ℝ × ℝ | p ∈ R ∧ p.1 ≤ s p.2} = D := by
      ext p
      simp only [D, R, mem_ofPred_eq, mem_prod, mem_Icc]
      exact ⟨fun h ↦ ⟨h.1.2, h.1.1.1, h.2⟩,
        fun h ↦ ⟨⟨⟨h.2.1, h.2.2.trans (hS_ge p.2 h.1)⟩, h.1⟩, h.2.2⟩⟩
    rw [hset_eq] at hsub_closed
    exact hR_compact.of_isClosed_subset hsub_closed fun p hp ↦
      ⟨⟨hp.2.1, hp.2.2.trans (hS_ge p.2 hp.1)⟩, hp.1⟩
  obtain ⟨B_w, hB_w⟩ := hD_compact.exists_bound_of_continuousOn hw_cont
  let M : ℝ := max B_w 0 + 1
  have hM_pos : 0 < M := by positivity
  have hw_le : ∀ τ ∈ Icc 0 t, ∀ r ∈ Icc a (s τ), ‖w r τ‖ ≤ M := fun τ hτ r hr ↦ by
    have h0 := hB_w (r, τ) ⟨hτ, hr⟩
    have h1 : B_w ≤ max B_w 0 := le_max_left _ _
    dsimp only [M]
    linarith
  have huc := Metric.uniformContinuousOn_iff.mp
    (hD_compact.uniformContinuousOn_of_continuous hw_cont)
  let L_len : ℝ := max (S - a) 0 + 1
  have hL_pos : 0 < L_len := by positivity
  rw [Metric.continuousOn_iff]
  intro τ₁ hτ₁ ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := huc (ε / (2 * L_len)) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.continuousOn_iff.mp hs_cont τ₁ hτ₁ (ε / (4 * M)) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun τ₂ hτ₂ hdist ↦ ?_⟩
  let m : ℝ := min (s τ₁) (s τ₂)
  have hm_ge : a ≤ m := le_min (hs_ge τ₁ hτ₁) (hs_ge τ₂ hτ₂)
  have hm_le1 : m ≤ s τ₁ := min_le_left _ _
  have hm_le2 : m ≤ s τ₂ := min_le_right _ _
  have hw1_cont : ContinuousOn (fun r ↦ w r τ₁) (Icc a (s τ₁)) :=
    hw_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hr ↦ ⟨hτ₁, hr⟩
  have hw2_cont : ContinuousOn (fun r ↦ w r τ₂) (Icc a (s τ₂)) :=
    hw_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hr ↦ ⟨hτ₂, hr⟩
  have hsplit1 : (∫ r in a..(s τ₁), w r τ₁) =
      (∫ r in a..m, w r τ₁) + ∫ r in m..(s τ₁), w r τ₁ :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((uIcc_of_le hm_ge ▸ hw1_cont.mono (Icc_subset_Icc_right hm_le1)).intervalIntegrable)
      ((uIcc_of_le hm_le1 ▸ hw1_cont.mono (Icc_subset_Icc_left hm_ge)).intervalIntegrable)).symm
  have hsplit2 : (∫ r in a..(s τ₂), w r τ₂) =
      (∫ r in a..m, w r τ₂) + ∫ r in m..(s τ₂), w r τ₂ :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((uIcc_of_le hm_ge ▸ hw2_cont.mono (Icc_subset_Icc_right hm_le2)).intervalIntegrable)
      ((uIcc_of_le hm_le2 ▸ hw2_cont.mono (Icc_subset_Icc_left hm_ge)).intervalIntegrable)).symm
  have hsub_am : (∫ r in a..m, w r τ₂) - (∫ r in a..m, w r τ₁) =
      ∫ r in a..m, (w r τ₂ - w r τ₁) :=
    (intervalIntegral.integral_sub
      ((uIcc_of_le hm_ge ▸ hw2_cont.mono (Icc_subset_Icc_right hm_le2)).intervalIntegrable)
      ((uIcc_of_le hm_ge ▸ hw1_cont.mono (Icc_subset_Icc_right hm_le1)).intervalIntegrable)).symm
  have hdiff_eq : (∫ r in a..(s τ₂), w r τ₂) - (∫ r in a..(s τ₁), w r τ₁) =
      (∫ r in a..m, (w r τ₂ - w r τ₁)) +
        ((∫ r in m..(s τ₂), w r τ₂) - ∫ r in m..(s τ₁), w r τ₁) := by
    rw [hsplit2, hsplit1, ← hsub_am]
    ring
  have hbnd1 : ‖∫ r in a..m, (w r τ₂ - w r τ₁)‖ < ε / 2 := by
    have hle := norm_intervalIntegral_le_of_norm_le_Ioo (f := fun r ↦ w r τ₂ - w r τ₁)
      hm_ge (by positivity : 0 ≤ ε / (2 * L_len)) fun r hr ↦ by
        have hp2 : (r, τ₂) ∈ D := ⟨hτ₂, hr.1.le, hr.2.le.trans hm_le2⟩
        have hp1 : (r, τ₁) ∈ D := ⟨hτ₁, hr.1.le, hr.2.le.trans hm_le1⟩
        have hd_p : dist (r, τ₂) (r, τ₁) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
          exact hdist.trans_le (min_le_left _ _)
        simpa only [dist_eq_norm] using (hδ₁ (r, τ₂) hp2 (r, τ₁) hp1 hd_p).le
    have hlen : m - a < L_len := by
      have hmS : m - a ≤ max (S - a) 0 :=
        (sub_le_sub_right (hm_le1.trans (hS_ge τ₁ hτ₁)) a).trans (le_max_left _ _)
      dsimp only [L_len]
      linarith
    have hmul : ε / (2 * L_len) * (m - a) < ε / (2 * L_len) * L_len :=
      mul_lt_mul_of_pos_left hlen (by positivity)
    have hsimp : ε / (2 * L_len) * L_len = ε / 2 := by field_simp [hL_pos.ne']
    linarith
  have hbnd2 : ‖∫ r in m..(s τ₂), w r τ₂‖ ≤ M * (s τ₂ - m) :=
    norm_intervalIntegral_le_of_norm_le_Ioo hm_le2 hM_pos.le fun r hr ↦
      hw_le τ₂ hτ₂ r ⟨hm_ge.trans hr.1.le, hr.2.le⟩
  have hbnd3 : ‖∫ r in m..(s τ₁), w r τ₁‖ ≤ M * (s τ₁ - m) :=
    norm_intervalIntegral_le_of_norm_le_Ioo hm_le1 hM_pos.le fun r hr ↦
      hw_le τ₁ hτ₁ r ⟨hm_ge.trans hr.1.le, hr.2.le⟩
  have hs_dist : |s τ₂ - s τ₁| < ε / (4 * M) :=
    Real.dist_eq _ _ ▸ hδ₂ τ₂ hτ₂ (hdist.trans_le (min_le_right _ _))
  have hlen_sum : (s τ₂ - m) + (s τ₁ - m) = |s τ₂ - s τ₁| := by
    dsimp only [m]
    rcases le_total (s τ₁) (s τ₂) with hle | hle
    · rw [min_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
    · rw [min_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
  have htail : ‖(∫ r in m..(s τ₂), w r τ₂) - ∫ r in m..(s τ₁), w r τ₁‖ < ε / 2 := by
    have htri := norm_sub_le (∫ r in m..(s τ₂), w r τ₂) (∫ r in m..(s τ₁), w r τ₁)
    have hprod : M * |s τ₂ - s τ₁| < M * (ε / (4 * M)) :=
      mul_lt_mul_of_pos_left hs_dist hM_pos
    have hsimp : M * (ε / (4 * M)) = ε / 4 := by field_simp [hM_pos.ne']
    nlinarith
  rw [dist_eq_norm, hdiff_eq]
  have htri_tot := norm_add_le (∫ r in a..m, (w r τ₂ - w r τ₁))
    ((∫ r in m..(s τ₂), w r τ₂) - ∫ r in m..(s τ₁), w r τ₁)
  linarith

/-- Elementary strict fractional bound `A * (ε / (k * (A + 1))) < ε / k` for `A ≥ 0`, `ε > 0`,
`k > 0`. -/
private theorem mul_div_lt_of_nonneg {A ε k : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) (hk : 0 < k) :
    A * (ε / (k * (A + 1))) < ε / k := by
  have hden : 0 < A + 1 := by linarith
  calc A * (ε / (k * (A + 1)))
      < (A + 1) * (ε / (k * (A + 1))) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = ε / k := by field_simp [hk.ne', hden.ne']

/-- Leibniz rule for the moving-boundary second radial moment
`G(τ) = ∫ r in ε..(s τ), r² u(r, τ)` at any interior time `τ₀ ∈ (0, t)`. -/
private theorem hasDerivAt_second_moment {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsol : IsClassicalRadialSolution P κ u₀ u s)
    {t : ℝ} (hs_gt : ∀ τ ∈ Icc 0 t, P.ε < s τ) {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Ioo 0 t) :
    HasDerivAt (fun τ ↦ ∫ r in P.ε..(s τ), r ^ 2 * u r τ)
      (s τ₀ ^ 2 * P.uOver * deriv s τ₀ +
        ∫ r in P.ε..(s τ₀), r ^ 2 * deriv (fun τ ↦ u r τ) τ₀) τ₀ := by
  let G : ℝ → ℝ := fun τ ↦ ∫ r in P.ε..(s τ), r ^ 2 * u r τ
  let d : ℝ → ℝ := fun r ↦ deriv (fun σ ↦ u r σ) τ₀
  let w₀ : ℝ := s τ₀ ^ 2 * P.uOver
  let η : ℝ := τ₀ / 2
  have hη_pos : 0 < η := by dsimp only [η]; linarith [hτ₀.1]
  have hη_lt : η < τ₀ := by dsimp only [η]; linarith [hτ₀.1]
  have hIcc_sub : Icc η t ⊆ Icc 0 t := Icc_subset_Icc_left hη_pos.le
  have hs_cont : ContinuousOn s (Icc η t) :=
    hsol.continuousOn_s.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hη_pos.le))
  obtain ⟨B_S, hB_S⟩ := isCompact_Icc.exists_bound_of_continuousOn hs_cont
  let S : ℝ := max B_S (s τ₀) + 1
  have hs_τ₀_gt : P.ε < s τ₀ := hs_gt τ₀ (Ioo_subset_Icc_self hτ₀)
  have hS_pos : 0 < S := by
    have hs0_pos : 0 < s τ₀ := P.ε_pos.trans hs_τ₀_gt
    have hle : s τ₀ ≤ max B_S (s τ₀) := le_max_right _ _
    dsimp only [S]; linarith
  have hs_le_S : ∀ θ ∈ Icc η t, s θ ≤ S := fun θ hθ ↦ by
    have h0 : s θ ≤ B_S := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hB_S θ hθ)
    have h1 : B_S ≤ max B_S (s τ₀) := le_max_left _ _
    dsimp only [S]; linarith
  have hS0 : s τ₀ ≤ S := hs_le_S τ₀ ⟨hη_lt.le, hτ₀.2.le⟩
  have hds_cont : ContinuousOn (derivWithin s (Ici 0)) (Icc η t) :=
    (hsol.contDiffOn_s.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono
      fun _ hθ ↦ hη_pos.le.trans hθ.1
  obtain ⟨B_ds, hB_ds⟩ := isCompact_Icc.exists_bound_of_continuousOn hds_cont
  let L' : ℝ := max B_ds 0 + 1
  have hL'_pos : 0 < L' := by positivity
  have hs_lip : ∀ θ₁ ∈ Icc η t, ∀ θ₂ ∈ Icc η t, |s θ₂ - s θ₁| ≤ L' * |θ₂ - θ₁| := by
    intro θ₁ hθ₁ θ₂ hθ₂
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := s) (f' := deriv s) (s := Icc η t) (C := L')
      (fun θ hθ ↦ (hsol.differentiableAt_s (hη_pos.trans_le hθ.1)).hasDerivAt.hasDerivWithinAt)
      (fun θ hθ ↦ by
        rw [← hsol.derivWithin_s_eq_deriv (hη_pos.trans_le hθ.1)]
        dsimp only [L']; linarith [hB_ds θ hθ, le_max_left B_ds 0])
      (convex_Icc η t) hθ₁ hθ₂
  obtain ⟨M_t, hM_t⟩ := hsol.bddAbove_deriv_t η t hη_pos (hη_lt.le.trans hτ₀.2.le)
  let B : ℝ := max M_t 0
  have hB_nonneg : 0 ≤ B := le_max_right _ _
  have hdt_bdd : ∀ θ ∈ Icc η t, ∀ r ∈ Ioo P.ε (s θ), |deriv (fun σ ↦ u r σ) θ| ≤ B :=
    fun θ hθ r hr ↦ (hM_t ⟨(r, θ), ⟨hθ, hr⟩, rfl⟩).trans (le_max_left _ _)
  have hd_cont : ContinuousOn d (Ioo P.ε (s τ₀)) :=
    hsol.continuousOn_deriv_t.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr ↦ ⟨hτ₀.1, hr.1, hr.2⟩
  have hint_d : ∀ {a b : ℝ}, P.ε ≤ a → a ≤ b → b ≤ s τ₀ →
      IntervalIntegrable (fun r ↦ r ^ 2 * d r) volume a b := by
    intro a b ha hab hb
    refine intervalIntegrable_of_continuousOn_Ioo_bdd hab
      (((continuous_pow 2).continuousOn).mul (hd_cont.mono (Ioo_subset_Ioo ha hb)))
      (C := S ^ 2 * B) fun r hr ↦ ?_
    have hr_Ioo : r ∈ Ioo P.ε (s τ₀) := ⟨ha.trans_lt hr.1, hr.2.trans_le hb⟩
    have hr_pos : 0 < r := P.ε_pos.trans hr_Ioo.1
    have hr_sq : r ^ 2 ≤ S ^ 2 := sq_le_sq' (by linarith [hr_Ioo.2.le.trans hS0])
      (hr_Ioo.2.le.trans hS0)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg r)]
    exact mul_le_mul hr_sq (hdt_bdd τ₀ ⟨hη_lt.le, hτ₀.2.le⟩ r hr_Ioo) (abs_nonneg _) (sq_nonneg _)
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε_tol hε_tol
  let ρ : ℝ := min ((s τ₀ - P.ε) / 3) (ε_tol / (4 * (5 * S ^ 2 * B + 1)))
  have hρ_pos : 0 < ρ := lt_min (by linarith) (by positivity)
  have hρ_span : P.ε + 2 * ρ < s τ₀ := by
    have h1 : ρ ≤ (s τ₀ - P.ε) / 3 := min_le_left _ _
    linarith
  have hρ_err : 5 * S ^ 2 * B * ρ < ε_tol / 4 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_lt
      (mul_div_lt_of_nonneg (by positivity) hε_tol (by norm_num))
  let c₁ : ℝ := P.ε + ρ
  let c₂ : ℝ := s τ₀ - ρ
  have hc₁_gt : P.ε < c₁ := by dsimp only [c₁]; linarith
  have hc₁_lt_c₂ : c₁ < c₂ := by dsimp only [c₁, c₂]; linarith
  have hc₂_lt : c₂ < s τ₀ := by dsimp only [c₂]; linarith
  let δ₀ : ℝ := min (min (τ₀ - η) (t - τ₀)) (ρ / (2 * L')) / 2
  have hδ₀_pos : 0 < δ₀ := by
    have h1 : 0 < τ₀ - η := sub_pos.mpr hη_lt
    have h2 : 0 < t - τ₀ := sub_pos.mpr hτ₀.2
    dsimp only [δ₀]; positivity
  have hθ_props : ∀ θ : ℝ, |θ - τ₀| ≤ δ₀ → θ ∈ Icc η t ∧ c₂ < s τ₀ - L' * |θ - τ₀| := by
    intro θ hθ
    have h1 : δ₀ < τ₀ - η := by
      have hm : min (min (τ₀ - η) (t - τ₀)) (ρ / (2 * L')) ≤ τ₀ - η :=
        (min_le_left _ _).trans (min_le_left _ _)
      dsimp only [δ₀] at hδ₀_pos ⊢; linarith
    have h2 : δ₀ < t - τ₀ := by
      have hm : min (min (τ₀ - η) (t - τ₀)) (ρ / (2 * L')) ≤ t - τ₀ :=
        (min_le_left _ _).trans (min_le_right _ _)
      dsimp only [δ₀] at hδ₀_pos ⊢; linarith
    have h3 : δ₀ < ρ / (2 * L') := by
      have hm : min (min (τ₀ - η) (t - τ₀)) (ρ / (2 * L')) ≤ ρ / (2 * L') := min_le_right _ _
      dsimp only [δ₀] at hδ₀_pos ⊢; linarith
    have habs := abs_le.mp hθ
    have hLθ : L' * |θ - τ₀| < ρ := by
      have hmul := mul_lt_mul_of_pos_left (hθ.trans_lt h3) hL'_pos
      have hsimp : L' * (ρ / (2 * L')) = ρ / 2 := by field_simp [hL'_pos.ne']
      linarith
    exact ⟨⟨by linarith, by linarith⟩, by dsimp only [c₂]; linarith⟩
  let K : Set (ℝ × ℝ) := Icc c₁ c₂ ×ˢ Icc (τ₀ - δ₀) (τ₀ + δ₀)
  have hK_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun σ ↦ u p.1 σ) p.2) K := by
    refine hsol.continuousOn_deriv_t.mono fun p hp ↦ ?_
    have hθ_abs : |p.2 - τ₀| ≤ δ₀ :=
      abs_sub_le_iff.mpr ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩
    obtain ⟨hθ_Icc, hc₂_a⟩ := hθ_props p.2 hθ_abs
    have ha_le_s : s τ₀ - L' * |p.2 - τ₀| ≤ s p.2 :=
      by linarith [abs_le.mp (hs_lip τ₀ ⟨hη_lt.le, hτ₀.2.le⟩ p.2 hθ_Icc)]
    exact ⟨hη_pos.trans_le hθ_Icc.1, hc₁_gt.trans_le hp.1.1,
      hp.1.2.trans_lt (hc₂_a.trans_le ha_le_s)⟩
  let ε_mid : ℝ := ε_tol / (4 * (S ^ 2 * (c₂ - c₁) + 1))
  have hε_mid_pos : 0 < ε_mid := by
    have hsub : 0 < c₂ - c₁ := sub_pos.mpr hc₁_lt_c₂
    dsimp only [ε_mid]; positivity
  obtain ⟨δ_mid, hδ_mid_pos, hδ_mid⟩ :=
    Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hK_cont)
      ε_mid hε_mid_pos
  have hp₀_mem : (s τ₀, τ₀) ∈ activeRadialClosedDomain P.ε s :=
    ⟨hτ₀.1.le, hs_τ₀_gt, hs_τ₀_gt.le, le_rfl⟩
  have hw_cont : ContinuousWithinAt (fun p : ℝ × ℝ ↦ p.1 ^ 2 * u p.1 p.2)
      (activeRadialClosedDomain P.ε s) (s τ₀, τ₀) :=
    (((continuous_fst.pow 2).continuousOn).mul hsol.continuousOn_u) (s τ₀, τ₀) hp₀_mem
  have hw_val : (s τ₀) ^ 2 * u (s τ₀) τ₀ = w₀ := by
    simp only [w₀, hsol.bc_outer τ₀ hτ₀.1.le hs_τ₀_gt]
  obtain ⟨δ_u, hδ_u_pos, hδ_u⟩ :=
    Metric.continuousWithinAt_iff.mp hw_cont (ε_tol / (16 * L')) (by positivity)
  obtain ⟨δ_s, hδ_s_pos, hδ_s⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp
      (hasDerivAt_iff_tendsto_slope.mp (hsol.differentiableAt_s hτ₀.1).hasDerivAt)
      (ε_tol / (4 * (|w₀| + 1))) (by positivity)
  let δ : ℝ := min (min δ₀ δ_mid) (min (δ_u / (2 * L')) δ_s)
  have hδ_pos : 0 < δ :=
    lt_min (lt_min hδ₀_pos hδ_mid_pos) (lt_min (by positivity) hδ_s_pos)
  refine ⟨δ, hδ_pos, fun τ hτ_ne_set hdist ↦ ?_⟩
  have hsub_ne : τ - τ₀ ≠ 0 := sub_ne_zero.mpr hτ_ne_set
  have habs_pos : 0 < |τ - τ₀| := abs_pos.mpr hsub_ne
  have habs_lt_δ : |τ - τ₀| < δ := Real.dist_eq _ _ ▸ hdist
  have habs_le_δ₀ : |τ - τ₀| ≤ δ₀ :=
    (habs_lt_δ.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  have habs_lt_mid : |τ - τ₀| < δ_mid :=
    habs_lt_δ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have habs_lt_u : |τ - τ₀| < δ_u / (2 * L') :=
    habs_lt_δ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have habs_lt_s : |τ - τ₀| < δ_s :=
    habs_lt_δ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hτ_Icc, hc₂_lt_a⟩ := hθ_props τ habs_le_δ₀
  let a : ℝ := s τ₀ - L' * |τ - τ₀|
  have ha_le_s0 : a ≤ s τ₀ := by
    have hnn : 0 ≤ L' * |τ - τ₀| := by positivity
    dsimp only [a]; linarith
  have huIcc_abs : ∀ θ ∈ uIcc τ₀ τ, |θ - τ₀| ≤ |τ - τ₀| := by
    intro θ hθ
    rcases mem_uIcc.mp hθ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact abs_le.mpr ⟨by linarith [le_abs_self (τ - τ₀), neg_le_abs (τ - τ₀)],
        by linarith [le_abs_self (τ - τ₀), neg_le_abs (τ - τ₀)]⟩
  have ha_le_sθ : ∀ θ ∈ uIcc τ₀ τ, a ≤ s θ ∧ θ ∈ Icc η t := by
    intro θ hθ
    have hθ_Icc : θ ∈ Icc η t := uIcc_subset_Icc ⟨hη_lt.le, hτ₀.2.le⟩ hτ_Icc hθ
    have hlip := hs_lip τ₀ ⟨hη_lt.le, hτ₀.2.le⟩ θ hθ_Icc
    have hmul := mul_le_mul_of_nonneg_left (huIcc_abs θ hθ) hL'_pos.le
    exact ⟨by dsimp only [a]; linarith [abs_le.mp hlip], hθ_Icc⟩
  have ha_le_sτ : a ≤ s τ := (ha_le_sθ τ right_mem_uIcc).1
  have hs_τ_gt : P.ε < s τ := hs_gt τ (hIcc_sub hτ_Icc)
  have hu_τ_cont : ContinuousOn (fun r ↦ u r τ) (Icc P.ε (s τ)) :=
    hsol.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr ↦ ⟨(hIcc_sub hτ_Icc).1, hs_τ_gt, hr.1, hr.2⟩
  have hu_0_cont : ContinuousOn (fun r ↦ u r τ₀) (Icc P.ε (s τ₀)) :=
    hsol.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr ↦ ⟨hτ₀.1.le, hs_τ₀_gt, hr.1, hr.2⟩
  let q : ℝ → ℝ := fun r ↦ (u r τ - u r τ₀) / (τ - τ₀)
  have hq_cont : ContinuousOn q (Icc P.ε a) :=
    ((hu_τ_cont.mono (Icc_subset_Icc_right ha_le_sτ)).sub
      (hu_0_cont.mono (Icc_subset_Icc_right ha_le_s0))).div_const (τ - τ₀)
  have hq_bdd : ∀ r ∈ Ioo P.ε a, |q r| ≤ B := by
    intro r hr
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun σ ↦ u r σ) (f' := fun σ ↦ deriv (fun x ↦ u r x) σ) (s := uIcc τ₀ τ) (C := B)
      (fun θ hθ ↦ by
        obtain ⟨ha_θ, hθ_Icc⟩ := ha_le_sθ θ hθ
        exact (hsol.differentiableAt_t θ (hη_pos.trans_le hθ_Icc.1) r
          ⟨hr.1, hr.2.trans_le ha_θ⟩).hasDerivAt.hasDerivWithinAt)
      (fun θ hθ ↦ by
        obtain ⟨ha_θ, hθ_Icc⟩ := ha_le_sθ θ hθ
        simpa only [Real.norm_eq_abs] using hdt_bdd θ hθ_Icc r ⟨hr.1, hr.2.trans_le ha_θ⟩)
      (convex_uIcc τ₀ τ) left_mem_uIcc right_mem_uIcc
    simp only [Real.norm_eq_abs] at hmv
    dsimp only [q]
    rw [abs_div]
    exact (div_le_iff₀ habs_pos).mpr hmv
  have hq_mid : ∀ r ∈ Ioo c₁ c₂, |q r - d r| ≤ ε_mid := by
    intro r hr
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun σ ↦ u r σ - σ * d r) (f' := fun σ ↦ deriv (fun x ↦ u r x) σ - d r)
      (s := uIcc τ₀ τ) (C := ε_mid)
      (fun θ hθ ↦ by
        obtain ⟨ha_θ, hθ_Icc⟩ := ha_le_sθ θ hθ
        have hr_θ : r ∈ Ioo P.ε (s θ) :=
          ⟨hc₁_gt.trans hr.1, (hr.2.trans hc₂_lt_a).trans_le ha_θ⟩
        exact ((hsol.differentiableAt_t θ (hη_pos.trans_le hθ_Icc.1) r hr_θ).hasDerivAt.sub
          ((hasDerivAt_id' θ).mul_const (d r) |>.congr_deriv (by ring))).hasDerivWithinAt)
      (fun θ hθ ↦ by
        have hθ_abs := huIcc_abs θ hθ
        have hθ_δ₀ : |θ - τ₀| ≤ δ₀ := hθ_abs.trans habs_le_δ₀
        have hpθ : (r, θ) ∈ K :=
          ⟨Ioo_subset_Icc_self hr, by linarith [(abs_le.mp hθ_δ₀).1],
            by linarith [(abs_le.mp hθ_δ₀).2]⟩
        have hp0 : (r, τ₀) ∈ K := ⟨Ioo_subset_Icc_self hr, by linarith, by linarith⟩
        have hd_p : dist (r, θ) (r, τ₀) < δ_mid := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
          exact hθ_abs.trans_lt habs_lt_mid
        simpa only [dist_eq_norm] using (hδ_mid (r, θ) hpθ (r, τ₀) hp0 hd_p).le)
      (convex_uIcc τ₀ τ) left_mem_uIcc right_mem_uIcc
    simp only [Real.norm_eq_abs] at hmv
    have hrew : (u r τ - τ * d r) - (u r τ₀ - τ₀ * d r) =
        (u r τ - u r τ₀) - (τ - τ₀) * d r := by ring
    have hq_eq : q r - d r = ((u r τ - u r τ₀) - (τ - τ₀) * d r) / (τ - τ₀) := by
      dsimp only [q]; field_simp [hsub_ne]
    rw [hrew] at hmv
    rw [hq_eq, abs_div]
    exact (div_le_iff₀ habs_pos).mpr hmv
  -- Split integrals at `c₁`, `c₂`, and `a`.
  have hc₁_le_a : c₁ ≤ a := (hc₁_lt_c₂.trans hc₂_lt_a).le
  have hε_le_a : P.ε ≤ a := hc₁_gt.le.trans hc₁_le_a
  have hsplit4 : ∀ {f : ℝ → ℝ} {y : ℝ}, a ≤ y →
      (∀ {u v : ℝ}, P.ε ≤ u → u ≤ v → v ≤ y → IntervalIntegrable f volume u v) →
      (∫ r in P.ε..y, f r) =
        (∫ r in P.ε..c₁, f r) + (∫ r in c₁..c₂, f r) +
          (∫ r in c₂..a, f r) + ∫ r in a..y, f r := by
    intro f y hay hint
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hint le_rfl hc₁_gt.le (hc₁_le_a.trans hay))
      (hint hc₁_gt.le hc₁_lt_c₂.le (hc₂_lt_a.le.trans hay))).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hint le_rfl (hc₁_gt.le.trans hc₁_lt_c₂.le) (hc₂_lt_a.le.trans hay))
      (hint (hc₁_gt.le.trans hc₁_lt_c₂.le) hc₂_lt_a.le hay)).symm
    have h3 := (intervalIntegral.integral_add_adjacent_intervals
      (hint le_rfl hε_le_a hay) (hint hε_le_a hay le_rfl)).symm
    linarith
  have hint_uτ : ∀ {x y : ℝ}, P.ε ≤ x → x ≤ y → y ≤ s τ →
      IntervalIntegrable (fun r ↦ r ^ 2 * u r τ) volume x y := fun hx hxy hy ↦
    (uIcc_of_le hxy ▸ (((continuous_pow 2).continuousOn).mul hu_τ_cont).mono
      (Icc_subset_Icc hx hy)).intervalIntegrable
  have hint_u0 : ∀ {x y : ℝ}, P.ε ≤ x → x ≤ y → y ≤ s τ₀ →
      IntervalIntegrable (fun r ↦ r ^ 2 * u r τ₀) volume x y := fun hx hxy hy ↦
    (uIcc_of_le hxy ▸ (((continuous_pow 2).continuousOn).mul hu_0_cont).mono
      (Icc_subset_Icc hx hy)).intervalIntegrable
  have hq_piece : ∀ {x y : ℝ}, P.ε ≤ x → x ≤ y → y ≤ a →
      ((∫ r in x..y, r ^ 2 * u r τ) - ∫ r in x..y, r ^ 2 * u r τ₀) / (τ - τ₀) -
        (∫ r in x..y, r ^ 2 * d r) = ∫ r in x..y, r ^ 2 * (q r - d r) := by
    intro x y hx hxy hy
    have hiq : IntervalIntegrable (fun r ↦ r ^ 2 * q r) volume x y :=
      (uIcc_of_le hxy ▸ (((continuous_pow 2).continuousOn).mul hq_cont).mono
        (Icc_subset_Icc hx hy)).intervalIntegrable
    have hdiv : ((∫ r in x..y, r ^ 2 * u r τ) - ∫ r in x..y, r ^ 2 * u r τ₀) / (τ - τ₀) =
        ∫ r in x..y, r ^ 2 * q r := by
      rw [← intervalIntegral.integral_sub (hint_uτ hx hxy (hy.trans ha_le_sτ))
          (hint_u0 hx hxy (hy.trans ha_le_s0)), div_eq_inv_mul,
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [q]; ring
    rw [hdiv, ← intervalIntegral.integral_sub hiq (hint_d hx hxy (hy.trans ha_le_s0))]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have houter_τ : (∫ r in a..(s τ), r ^ 2 * u r τ) =
      w₀ * (s τ - a) + ∫ r in a..(s τ), (r ^ 2 * u r τ - w₀) := by
    rw [intervalIntegral.integral_sub (hint_uτ hε_le_a ha_le_sτ le_rfl) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]; ring
  have houter_0 : (∫ r in a..(s τ₀), r ^ 2 * u r τ₀) =
      w₀ * (s τ₀ - a) + ∫ r in a..(s τ₀), (r ^ 2 * u r τ₀ - w₀) := by
    rw [intervalIntegral.integral_sub (hint_u0 hε_le_a ha_le_s0 le_rfl) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]; ring
  have hslope_decomp :
      slope G τ₀ τ - (w₀ * deriv s τ₀ + ∫ r in P.ε..(s τ₀), r ^ 2 * d r) =
        (∫ r in P.ε..c₁, r ^ 2 * (q r - d r)) +
        (∫ r in c₁..c₂, r ^ 2 * (q r - d r)) +
        (∫ r in c₂..a, r ^ 2 * (q r - d r)) -
        (∫ r in a..(s τ₀), r ^ 2 * d r) +
        w₀ * (slope s τ₀ τ - deriv s τ₀) +
        ((∫ r in a..(s τ), (r ^ 2 * u r τ - w₀)) -
          ∫ r in a..(s τ₀), (r ^ 2 * u r τ₀ - w₀)) / (τ - τ₀) := by
    dsimp only [G]
    rw [slope_def_field, slope_def_field, hsplit4 ha_le_sτ hint_uτ, hsplit4 ha_le_s0 hint_u0,
      houter_τ, houter_0, hsplit4 ha_le_s0 hint_d,
      ← hq_piece le_rfl hc₁_gt.le hc₁_le_a,
      ← hq_piece hc₁_gt.le hc₁_lt_c₂.le hc₂_lt_a.le,
      ← hq_piece (hc₁_gt.le.trans hc₁_lt_c₂.le) hc₂_lt_a.le le_rfl]
    field_simp [hsub_ne]
    ring
  -- Bound each piece of the decomposition.
  have hq_strip : ∀ {x y : ℝ}, P.ε ≤ x → x ≤ y → y ≤ a →
      |∫ r in x..y, r ^ 2 * (q r - d r)| ≤ 2 * S ^ 2 * B * (y - x) := by
    intro x y hx hxy hy
    have h0 := norm_intervalIntegral_le_of_norm_le_Ioo (f := fun r ↦ r ^ 2 * (q r - d r))
      hxy (by positivity : 0 ≤ 2 * S ^ 2 * B) fun r hr ↦ by
        have hr_a : r ∈ Ioo P.ε a := ⟨hx.trans_lt hr.1, hr.2.trans_le hy⟩
        have hr_0 : r ∈ Ioo P.ε (s τ₀) := ⟨hr_a.1, hr_a.2.trans_le ha_le_s0⟩
        have hr_pos : 0 < r := P.ε_pos.trans hr_a.1
        have hr_sq : r ^ 2 ≤ S ^ 2 :=
          sq_le_sq' (by linarith [hr_0.2.le.trans hS0]) (hr_0.2.le.trans hS0)
        have hqd : |q r - d r| ≤ 2 * B := by
          linarith [abs_sub (q r) (d r), hq_bdd r hr_a, hdt_bdd τ₀ ⟨hη_lt.le, hτ₀.2.le⟩ r hr_0]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg r)]
        calc r ^ 2 * |q r - d r| ≤ S ^ 2 * (2 * B) :=
              mul_le_mul hr_sq hqd (abs_nonneg _) (sq_nonneg _)
          _ = 2 * S ^ 2 * B := by ring
    simpa only [Real.norm_eq_abs] using h0
  have hE1 : |∫ r in P.ε..c₁, r ^ 2 * (q r - d r)| ≤ 2 * S ^ 2 * B * ρ := by
    have hc1_sub : c₁ - P.ε = ρ := by dsimp only [c₁]; ring
    simpa only [hc1_sub] using hq_strip le_rfl hc₁_gt.le hc₁_le_a
  have hE3 : |∫ r in c₂..a, r ^ 2 * (q r - d r)| ≤ 2 * S ^ 2 * B * ρ :=
    (hq_strip (hc₁_gt.le.trans hc₁_lt_c₂.le) hc₂_lt_a.le le_rfl).trans
      (mul_le_mul_of_nonneg_left (by dsimp only [c₂]; linarith [ha_le_s0]) (by positivity))
  have hE2 : |∫ r in c₁..c₂, r ^ 2 * (q r - d r)| < ε_tol / 4 := by
    have h0 := norm_intervalIntegral_le_of_norm_le_Ioo (f := fun r ↦ r ^ 2 * (q r - d r))
      hc₁_lt_c₂.le (by positivity : 0 ≤ S ^ 2 * ε_mid) fun r hr ↦ by
        have hr_pos : 0 < r := P.ε_pos.trans (hc₁_gt.trans hr.1)
        have hr_S : r ≤ S := (hr.2.trans hc₂_lt).le.trans hS0
        have hr_sq : r ^ 2 ≤ S ^ 2 := sq_le_sq' (by linarith) hr_S
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg r)]
        exact mul_le_mul hr_sq (hq_mid r hr) (abs_nonneg _) (sq_nonneg _)
    rw [Real.norm_eq_abs] at h0
    have hrew : S ^ 2 * ε_mid * (c₂ - c₁) = (S ^ 2 * (c₂ - c₁)) * ε_mid := by ring
    have hlt := mul_div_lt_of_nonneg
      (mul_nonneg (sq_nonneg S) (sub_nonneg.mpr hc₁_lt_c₂.le)) hε_tol (by norm_num : (0 : ℝ) < 4)
    dsimp only [ε_mid] at h0 hrew
    linarith
  have hE4 : |∫ r in a..(s τ₀), r ^ 2 * d r| ≤ S ^ 2 * B * ρ := by
    have h0 := norm_intervalIntegral_le_of_norm_le_Ioo (f := fun r ↦ r ^ 2 * d r)
      ha_le_s0 (by positivity : 0 ≤ S ^ 2 * B) fun r hr ↦ by
        have hr_0 : r ∈ Ioo P.ε (s τ₀) := ⟨hε_le_a.trans_lt hr.1, hr.2⟩
        have hr_pos : 0 < r := P.ε_pos.trans hr_0.1
        have hr_sq : r ^ 2 ≤ S ^ 2 :=
          sq_le_sq' (by linarith [hr_0.2.le.trans hS0]) (hr_0.2.le.trans hS0)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg r)]
        exact mul_le_mul hr_sq (hdt_bdd τ₀ ⟨hη_lt.le, hτ₀.2.le⟩ r hr_0)
          (abs_nonneg _) (sq_nonneg _)
    rw [Real.norm_eq_abs] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left
      (by dsimp only [c₂] at hc₂_lt_a; linarith) (by positivity))
  have hE5 : |w₀ * (slope s τ₀ τ - deriv s τ₀)| < ε_tol / 4 := by
    have hs_err : |slope s τ₀ τ - deriv s τ₀| < ε_tol / (4 * (|w₀| + 1)) :=
      Real.dist_eq _ _ ▸ hδ_s hτ_ne_set (Real.dist_eq _ _ ▸ habs_lt_s)
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hs_err.le (abs_nonneg w₀)).trans_lt
      (mul_div_lt_of_nonneg (abs_nonneg w₀) hε_tol (by norm_num))
  have hE67 :
      |((∫ r in a..(s τ), (r ^ 2 * u r τ - w₀)) -
          ∫ r in a..(s τ₀), (r ^ 2 * u r τ₀ - w₀)) / (τ - τ₀)| < ε_tol / 4 := by
    have hL_dist : L' * |τ - τ₀| < δ_u := by
      have hm := mul_lt_mul_of_pos_left habs_lt_u hL'_pos
      have hs : L' * (δ_u / (2 * L')) = δ_u / 2 := by field_simp [hL'_pos.ne']
      linarith
    have hτ_dist : |τ - τ₀| < δ_u := by
      have h1 : 1 ≤ L' := by dsimp only [L']; linarith [le_max_right B_ds 0]
      linarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg (τ - τ₀))]
    have hs_lip_τ := hs_lip τ₀ ⟨hη_lt.le, hτ₀.2.le⟩ τ hτ_Icc
    have hb_outer : ∀ {θ : ℝ}, 0 ≤ θ → P.ε < s θ → a ≤ s θ →
        |s θ - s τ₀| ≤ L' * |τ - τ₀| → |θ - τ₀| < δ_u →
        |∫ r in a..(s θ), (r ^ 2 * u r θ - w₀)| ≤ (ε_tol / (16 * L')) * (s θ - a) := by
      intro θ hθ0 hsθ haθ hs_diff hθ_u
      have h0 := norm_intervalIntegral_le_of_norm_le_Ioo (f := fun r ↦ r ^ 2 * u r θ - w₀)
        haθ (by positivity : 0 ≤ ε_tol / (16 * L')) fun r hr ↦ by
          have hp : (r, θ) ∈ activeRadialClosedDomain P.ε s :=
            ⟨hθ0, hsθ, hε_le_a.trans hr.1.le, hr.2.le⟩
          have hr_dist : |r - s τ₀| < δ_u :=
            abs_lt.mpr ⟨by dsimp only [a] at hr; linarith [hr.1],
              by linarith [hr.2, (abs_le.mp hs_diff).2]⟩
          have hd_p : dist (r, θ) (s τ₀, τ₀) < δ_u := by
            rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
            exact max_lt hr_dist hθ_u
          have hval := hδ_u hp hd_p
          rw [hw_val, Real.dist_eq] at hval
          exact Real.norm_eq_abs _ ▸ hval.le
      simpa only [Real.norm_eq_abs] using h0
    have hb6 : |∫ r in a..(s τ), (r ^ 2 * u r τ - w₀)| ≤
        (ε_tol / (16 * L')) * (2 * L' * |τ - τ₀|) :=
      (hb_outer (hIcc_sub hτ_Icc).1 hs_τ_gt ha_le_sτ hs_lip_τ hτ_dist).trans
        (mul_le_mul_of_nonneg_left
          (by dsimp only [a]; linarith [(abs_le.mp hs_lip_τ).2]) (by positivity))
    have hb7 : |∫ r in a..(s τ₀), (r ^ 2 * u r τ₀ - w₀)| ≤
        (ε_tol / (16 * L')) * (L' * |τ - τ₀|) := by
      have h0 := hb_outer hτ₀.1.le hs_τ₀_gt ha_le_s0
        (by simpa using mul_nonneg hL'_pos.le (abs_nonneg (τ - τ₀))) (by simpa using hδ_u_pos)
      have hlen : s τ₀ - a = L' * |τ - τ₀| := by dsimp only [a]; ring
      simpa only [hlen] using h0
    rw [abs_div]
    have htri := abs_sub (∫ r in a..(s τ), (r ^ 2 * u r τ - w₀))
      (∫ r in a..(s τ₀), (r ^ 2 * u r τ₀ - w₀))
    have hsimp : (ε_tol / (16 * L')) * (2 * L' * |τ - τ₀|) +
        (ε_tol / (16 * L')) * (L' * |τ - τ₀|) = (3 * ε_tol / 16) * |τ - τ₀| := by
      field_simp [hL'_pos.ne']; ring
    have hdiv_le : |(∫ r in a..(s τ), (r ^ 2 * u r τ - w₀)) -
        ∫ r in a..(s τ₀), (r ^ 2 * u r τ₀ - w₀)| / |τ - τ₀| ≤ 3 * ε_tol / 16 :=
      (div_le_iff₀ habs_pos).mpr (by linarith)
    linarith
  rw [Real.dist_eq, hslope_decomp]
  set T1 := ∫ r in P.ε..c₁, r ^ 2 * (q r - d r)
  set T2 := ∫ r in c₁..c₂, r ^ 2 * (q r - d r)
  set T3 := ∫ r in c₂..a, r ^ 2 * (q r - d r)
  set T4 := ∫ r in a..(s τ₀), r ^ 2 * d r
  set T5 := w₀ * (slope s τ₀ τ - deriv s τ₀)
  set T6 := ((∫ r in a..(s τ), (r ^ 2 * u r τ - w₀)) -
    ∫ r in a..(s τ₀), (r ^ 2 * u r τ₀ - w₀)) / (τ - τ₀)
  calc |T1 + T2 + T3 - T4 + T5 + T6|
      ≤ |T1 + T2 + T3 - T4 + T5| + |T6| := abs_add_le _ _
    _ ≤ |T1 + T2 + T3 - T4| + |T5| + |T6| := by linarith [abs_add_le (T1 + T2 + T3 - T4) T5]
    _ ≤ |T1 + T2 + T3| + |T4| + |T5| + |T6| := by linarith [abs_sub (T1 + T2 + T3) T4]
    _ ≤ |T1 + T2| + |T3| + |T4| + |T5| + |T6| := by linarith [abs_add_le (T1 + T2) T3]
    _ ≤ |T1| + |T2| + |T3| + |T4| + |T5| + |T6| := by linarith [abs_add_le T1 T2]
    _ < ε_tol := by linarith

/-! ### Volume-evolution integral-differential identity -/

/-- Instantaneous PDE second-moment identity at any positive time `τ > 0` with `s(τ) > ε`. -/
private theorem pde_second_moment_eq {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsol : IsClassicalRadialSolution P κ u₀ u s)
    {τ : ℝ} (hτ : 0 < τ) (hst : P.ε < s τ) :
    κ * ∫ r in P.ε..(s τ), r ^ 2 * deriv (fun θ ↦ u r θ) τ =
      (s τ ^ 2 * derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) (s τ) -
        P.ε ^ 2 * derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) P.ε -
        2 * P.uOver * s τ + 2 * P.ε * P.uUnder + 2 * ∫ r in P.ε..(s τ), u r τ) -
      P.lam * (∫ r in P.ε..(s τ), r ^ 2 * u r τ) +
      P.Γ * P.uB * scaledTumorVolume P s τ := by
  obtain ⟨M_t, hM_t⟩ := hsol.bddAbove_deriv_t τ τ hτ le_rfl
  have hdt_cont : ContinuousOn (fun r ↦ deriv (fun θ ↦ u r θ) τ) (Ioo P.ε (s τ)) :=
    hsol.continuousOn_deriv_t.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr ↦ ⟨hτ, hr.1, hr.2⟩
  have hint_dt : IntervalIntegrable (fun r ↦ r ^ 2 * deriv (fun θ ↦ u r θ) τ)
      volume P.ε (s τ) := by
    refine intervalIntegrable_of_continuousOn_Ioo_bdd hst.le
      (((continuous_pow 2).continuousOn).mul hdt_cont) (C := s τ ^ 2 * max M_t 0) fun r hr ↦ ?_
    have hr_pos : 0 < r := P.ε_pos.trans hr.1
    have hr_sq : r ^ 2 ≤ s τ ^ 2 := sq_le_sq' (by linarith [hr.2]) hr.2.le
    have hdt_le : |deriv (fun θ ↦ u r θ) τ| ≤ max M_t 0 :=
      (hM_t ⟨(r, τ), ⟨⟨le_rfl, le_rfl⟩, hr⟩, rfl⟩).trans (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg r)]
    exact mul_le_mul hr_sq hdt_le (abs_nonneg _) (sq_nonneg _)
  have hu_cont : ContinuousOn (fun r ↦ u r τ) (Icc P.ε (s τ)) :=
    hsol.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr ↦ ⟨hτ.le, hst, hr.1, hr.2⟩
  have hint_u2 : IntervalIntegrable (fun r ↦ r ^ 2 * u r τ) volume P.ε (s τ) :=
    (uIcc_of_le hst.le ▸ (((continuous_pow 2).continuousOn).mul hu_cont)).intervalIntegrable
  have hint_d2 := intervalIntegrable_sq_mul_deriv2_r hsol hτ hst
  have hint_src : IntervalIntegrable (fun r ↦ P.Γ * P.uB * r ^ 2) volume P.ε (s τ) :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable P.ε (s τ)
  have hae : ∀ᵐ r ∂volume, r ∈ uIoc P.ε (s τ) →
      κ * (r ^ 2 * deriv (fun θ ↦ u r θ) τ) =
        r ^ 2 * deriv (deriv (fun ρ ↦ u ρ τ)) r -
          P.lam * (r ^ 2 * u r τ) + P.Γ * P.uB * r ^ 2 := by
    rw [uIoc_of_le hst.le]
    have hnot_s : ∀ᵐ r ∂volume, r ≠ s τ := by
      rw [ae_iff]
      simp
    filter_upwards [hnot_s] with r hr_ne hr_Ioc
    have hr_Ioo : r ∈ Ioo P.ε (s τ) := ⟨hr_Ioc.1, lt_of_le_of_ne hr_Ioc.2 hr_ne⟩
    have hpde := hsol.pde_eq τ hτ r hr_Ioo
    linear_combination r ^ 2 * hpde
  have hint_eq := intervalIntegral.integral_congr_ae hae
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hint_d2.sub (hint_u2.const_mul P.lam)) hint_src,
    intervalIntegral.integral_sub hint_d2 (hint_u2.const_mul P.lam),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, spatial_laplacian_moment_eq hsol hτ hst] at hint_eq
  rw [scaledTumorVolume_def]
  norm_num at hint_eq
  linarith

/-- Integral-differential evolution identity for the normalized tumor shell volume
`h(t) = (s(t)³ - ε³) / 3` along any time interval `[0, t]` (`t > 0`) on which `s > ε`,
valid without parameter-ordering or initial-density-bound assumptions. -/
theorem lemma_5_1_of_eps_lt {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsol : IsClassicalRadialSolution P κ u₀ u s)
    {t : ℝ} (ht : 0 < t) (hs_gt : ∀ τ ∈ Icc 0 t, P.ε < s τ) :
    (κ / P.μ) * deriv (scaledTumorVolume P s) t =
      (∫ τ in (0 : ℝ)..t,
        (s τ ^ 2 * derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) (s τ) -
          P.ε ^ 2 * derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) P.ε -
          2 * P.uOver * s τ + 2 * P.ε * P.uUnder +
          2 * ∫ r in P.ε..(s τ), u r τ)) +
      (κ * (P.uOver - P.uTilde) - P.lam / P.μ) * scaledTumorVolume P s t -
      (P.lam * P.uTilde - P.Γ * P.uB) * (∫ τ in (0 : ℝ)..t, scaledTumorVolume P s τ) -
      initialVolumeConstant P κ (s 0) u₀ := by
  let G : ℝ → ℝ := fun τ ↦ ∫ r in P.ε..(s τ), r ^ 2 * u r τ
  let flux : ℝ → ℝ := fun τ ↦
    s τ ^ 2 * derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) (s τ) -
      P.ε ^ 2 * derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) P.ε -
      2 * P.uOver * s τ + 2 * P.ε * P.uUnder + 2 * ∫ r in P.ε..(s τ), u r τ
  let H : ℝ → ℝ := fun τ ↦ κ * G τ - κ * P.uOver * scaledTumorVolume P s τ
  have hs_cont : ContinuousOn s (Icc 0 t) := hsol.continuousOn_s.mono Icc_subset_Ici_self
  have hds_cont : ContinuousOn (derivWithin s (Ici 0)) (Icc 0 t) :=
    (hsol.contDiffOn_s.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono
      Icc_subset_Ici_self
  have hh_cont : ContinuousOn (scaledTumorVolume P s) (Icc 0 t) :=
    continuousOn_scaledTumorVolume P hs_cont
  -- Free-boundary representation of `G` across `[0, t]`.
  have hG_fb : ∀ τ ∈ Icc 0 t,
      G τ = (1 / P.μ) * (s τ ^ 2 * derivWithin s (Ici 0) τ) +
        P.uTilde * scaledTumorVolume P s τ := by
    intro τ hτ
    have hst : P.ε < s τ := hs_gt τ hτ
    have hfb := hsol.free_boundary τ hτ.1
    rw [max_eq_left hst.le] at hfb
    have hu_cont : ContinuousOn (fun r ↦ u r τ) (Icc P.ε (s τ)) :=
      hsol.continuousOn_u.comp (continuous_id.prodMk continuous_const).continuousOn
        fun r hr ↦ ⟨hτ.1, hst, hr.1, hr.2⟩
    have hi_u2 : IntervalIntegrable (fun r ↦ r ^ 2 * u r τ) volume P.ε (s τ) :=
      (uIcc_of_le hst.le ▸ (((continuous_pow 2).continuousOn).mul hu_cont)).intervalIntegrable
    have hi_c2 : IntervalIntegrable (fun r ↦ P.uTilde * r ^ 2) volume P.ε (s τ) :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable P.ε (s τ)
    have hint_rw : (∫ r in P.ε..(s τ), (u r τ - P.uTilde) * r ^ 2) =
        G τ - P.uTilde * scaledTumorVolume P s τ := by
      have hcongr : (∫ r in P.ε..(s τ), (u r τ - P.uTilde) * r ^ 2) =
          ∫ r in P.ε..(s τ), (r ^ 2 * u r τ - P.uTilde * r ^ 2) :=
        intervalIntegral.integral_congr fun r _ ↦ by ring
      rw [hcongr, intervalIntegral.integral_sub hi_u2 hi_c2,
        intervalIntegral.integral_const_mul, integral_pow, scaledTumorVolume_def]
      dsimp only [G]
      ring
    rw [hint_rw] at hfb
    have hμ := P.μ_pos.ne'
    field_simp [hμ] at hfb ⊢
    linarith
  have hG_cont : ContinuousOn G (Icc 0 t) := by
    have hrhs : ContinuousOn
        (fun τ ↦ (1 / P.μ) * (s τ ^ 2 * derivWithin s (Ici 0) τ) +
          P.uTilde * scaledTumorVolume P s τ) (Icc 0 t) :=
      (continuousOn_const.mul ((hs_cont.pow 2).mul hds_cont)).add (continuousOn_const.mul hh_cont)
    exact hrhs.congr fun τ hτ ↦ hG_fb τ hτ
  have hH_cont : ContinuousOn H (Icc 0 t) :=
    (continuousOn_const.mul hG_cont).sub (continuousOn_const.mul hh_cont)
  -- Continuity of the boundary-flux integrand across `[0, t]`.
  have hdr_outer_cont : ContinuousOn
      (fun τ ↦ derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) (s τ)) (Icc 0 t) :=
    hsol.continuousOn_deriv_r.comp (hs_cont.prodMk continuousOn_id)
      fun τ hτ ↦ ⟨hτ.1, hs_gt τ hτ, (hs_gt τ hτ).le, le_rfl⟩
  have hdr_inner_cont : ContinuousOn
      (fun τ ↦ derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) P.ε) (Icc 0 t) :=
    hsol.continuousOn_deriv_r.comp (continuousOn_const.prodMk continuousOn_id)
      fun τ hτ ↦ ⟨hτ.1, hs_gt τ hτ, le_rfl, (hs_gt τ hτ).le⟩
  have hu_avg_cont : ContinuousOn (fun τ ↦ ∫ r in P.ε..(s τ), u r τ) (Icc 0 t) :=
    continuousOn_moving_integral hs_cont (fun τ hτ ↦ (hs_gt τ hτ).le)
      (hsol.continuousOn_u.mono fun p hp ↦ ⟨hp.1.1, hs_gt p.2 hp.1, hp.2.1, hp.2.2⟩)
  have hflux_cont : ContinuousOn flux (Icc 0 t) :=
    (((((hs_cont.pow 2).mul hdr_outer_cont).sub
      (continuousOn_const.mul hdr_inner_cont)).sub
      (continuousOn_const.mul hs_cont)).add continuousOn_const).add
      (continuousOn_const.mul hu_avg_cont)
  -- Derivative of `H` on `(0, t)`.
  have hH_deriv : ∀ τ ∈ Ioo 0 t,
      HasDerivAt H (flux τ - P.lam * G τ + P.Γ * P.uB * scaledTumorVolume P s τ) τ := by
    intro τ hτ
    have hG_d := hasDerivAt_second_moment hsol hs_gt hτ
    have hh_d := hasDerivAt_scaledTumorVolume P (hsol.differentiableAt_s hτ.1)
    have hpde := pde_second_moment_eq hsol hτ.1 (hs_gt τ (Ioo_subset_Icc_self hτ))
    refine ((hG_d.const_mul κ).sub (hh_d.const_mul (κ * P.uOver))).congr_deriv ?_
    dsimp only [flux, G] at hpde ⊢
    linarith
  have hi_flux : IntervalIntegrable flux volume 0 t :=
    (uIcc_of_le ht.le ▸ hflux_cont).intervalIntegrable
  have hi_G : IntervalIntegrable G volume 0 t :=
    (uIcc_of_le ht.le ▸ hG_cont).intervalIntegrable
  have hi_h : IntervalIntegrable (scaledTumorVolume P s) volume 0 t :=
    (uIcc_of_le ht.le ▸ hh_cont).intervalIntegrable
  have hftc_H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hH_cont hH_deriv
    ((hi_flux.sub (hi_G.const_mul P.lam)).add (hi_h.const_mul (P.Γ * P.uB)))
  rw [intervalIntegral.integral_add (hi_flux.sub (hi_G.const_mul P.lam))
      (hi_h.const_mul (P.Γ * P.uB)),
    intervalIntegral.integral_sub hi_flux (hi_G.const_mul P.lam),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc_H
  -- Evaluate `∫_0^t G`, `G t`, and `G 0`.
  have hint_s2ds : (∫ τ in (0 : ℝ)..t, s τ ^ 2 * derivWithin s (Ici 0) τ) =
      scaledTumorVolume P s t - scaledTumorVolume P s 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hh_cont
      (fun τ hτ ↦ by
        rw [hsol.derivWithin_s_eq_deriv hτ.1]
        exact hasDerivAt_scaledTumorVolume P (hsol.differentiableAt_s hτ.1))
      (uIcc_of_le ht.le ▸ ((hs_cont.pow 2).mul hds_cont)).intervalIntegrable
  have hint_G : (∫ τ in (0 : ℝ)..t, G τ) =
      (1 / P.μ) * (scaledTumorVolume P s t - scaledTumorVolume P s 0) +
        P.uTilde * ∫ τ in (0 : ℝ)..t, scaledTumorVolume P s τ := by
    have hcongr : (∫ τ in (0 : ℝ)..t, G τ) =
        ∫ τ in (0 : ℝ)..t,
          ((1 / P.μ) * (s τ ^ 2 * derivWithin s (Ici 0) τ) +
            P.uTilde * scaledTumorVolume P s τ) :=
      intervalIntegral.integral_congr fun τ hτ ↦ hG_fb τ (uIcc_of_le ht.le ▸ hτ)
    have hi1 : IntervalIntegrable (fun τ ↦ s τ ^ 2 * derivWithin s (Ici 0) τ) volume 0 t :=
      (uIcc_of_le ht.le ▸ ((hs_cont.pow 2).mul hds_cont)).intervalIntegrable
    rw [hcongr, intervalIntegral.integral_add (hi1.const_mul (1 / P.μ)) (hi_h.const_mul P.uTilde),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hint_s2ds]
  have hGt : G t = (1 / P.μ) * deriv (scaledTumorVolume P s) t +
      P.uTilde * scaledTumorVolume P s t := by
    rw [hG_fb t ⟨ht.le, le_rfl⟩, hsol.derivWithin_s_eq_deriv ht,
      deriv_scaledTumorVolume P (hsol.differentiableAt_s ht)]
  have hG0 : G 0 = ∫ r in P.ε..(s 0), r ^ 2 * u₀ r := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hsol.ε_lt_s_zero.le] at hr
    rw [hsol.ic_eq r hr]
  have hH_sub : H t - H 0 =
      (κ / P.μ) * deriv (scaledTumorVolume P s) t +
        κ * (P.uTilde - P.uOver) * scaledTumorVolume P s t -
        κ * (∫ r in P.ε..(s 0), r ^ 2 * u₀ r) +
        κ * P.uOver * scaledTumorVolume P s 0 := by
    dsimp only [H]
    rw [hGt, hG0]
    ring
  rw [hint_G, hH_sub] at hftc_H
  rw [initialVolumeConstant_def, ← scaledTumorVolume_def P s 0]
  dsimp only [flux] at hftc_H
  linear_combination -hftc_H

/-- Integral-differential evolution identity for the normalized tumor shell volume
`h(t) = (s(t)³ - ε³) / 3` at any positive time `t > 0` under the survival parameter ordering and
initial density bounds. -/
theorem lemma_5_1 {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassicalRadialSolution P κ u₀ u s)
    {t : ℝ} (ht : 0 < t) :
    (κ / P.μ) * deriv (scaledTumorVolume P s) t =
      (∫ τ in (0 : ℝ)..t,
        (s τ ^ 2 * derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) (s τ) -
          P.ε ^ 2 * derivWithin (fun r ↦ u r τ) (Icc P.ε (s τ)) P.ε -
          2 * P.uOver * s τ + 2 * P.ε * P.uUnder +
          2 * ∫ r in P.ε..(s τ), u r τ)) +
      (κ * (P.uOver - P.uTilde) - P.lam / P.μ) * scaledTumorVolume P s t -
      (P.lam * P.uTilde - P.Γ * P.uB) * (∫ τ in (0 : ℝ)..t, scaledTumorVolume P s τ) -
      initialVolumeConstant P κ (s 0) u₀ :=
  lemma_5_1_of_eps_lt hsol ht fun τ hτ ↦ eps_lt_radius hsurv hinit hsol τ hτ.1

end Papers.arxiv_2607_05610
