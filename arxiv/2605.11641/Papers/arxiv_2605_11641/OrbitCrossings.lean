module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "The Newton's problem
   assuming non-constant density of the fluid", arXiv:2605.11641,
   https://arxiv.org/abs/2605.11641. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11641.FocalLyapunov
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Orbit Crossings, Two-Point Horizontal Crossing Repair, and Vertical Asymptotes

This module formalizes the remaining phase-plane claims from the final remark of Section 2 (line
244) of Rafael López, *"The Newton's problem assuming non-constant density of the fluid"*
(`arXiv:2605.11641`), in Lean with standard axioms.

## Main declarations

* `Papers.«arxiv-2605.11641».not_two_zeros_theta_isPhasePlaneSolOn`,
  `Papers.«arxiv-2605.11641».not_two_zeros_theta_desingularized_pos`:
  disproof of the paper's remark that trajectories near `P₁ = (1 / √3, π / 6)` meet `θ = 0`
  twice. Every crossing of `θ = 0` in `phasePlaneDomain` (or `desingularizedVec` for `x > 0`) is
  strictly upward (`θ' > 0`), preventing any two crossings of `θ = 0` on a connected trajectory.
* `Papers.«arxiv-2605.11641».exists_two_crossings_pi_div_six_desingularized`,
  `Papers.«arxiv-2605.11641».exists_two_crossings_pi_div_six_phasePlane`:
  repair of the remark at `θ = π / 6`: in every neighborhood of `P₁`, trajectories of
  `desingularizedVec` and `phasePlaneVec` spiral above `θ = π / 6` in `(π / 6, π / 2)` and meet
  `θ = π / 6` at two distinct abscissae `0 < x₁ < 1 / √3 < x₂`.
* `Papers.«arxiv-2605.11641».eq_const_of_isPhasePlaneSolOn_pi_div_two`,
  `Papers.«arxiv-2605.11641».tendsto_atBot_of_isPhasePlaneSolOn_tendsto_pi_div_two`,
  `Papers.«arxiv-2605.11641».exists_isPhasePlaneSolOn_tendsto_pi_div_two_asymptote`:
  equilibrium barrier at `θ = π / 2`, proof that any trajectory approaching `(x₀, π / 2)` yields
  `y(s) → -∞` and a classical radial profile `u(r) → -∞` as `r → x₀⁺` (vertical asymptote), and
  construction of such trajectories for every `x₀ > 0`.

## Source correspondence

* Section 2 (line 244 of `arXiv:2605.11641v1`, final remark): crossings near `P₁`, barrier at
  `θ = π / 2`, and vertical asymptote behavior.

## Formalization notes

* **Two-point crossings occur at `θ = π / 6`, not `θ = 0`**: In `arXiv:2605.11641v1` (Section 2,
  line 244), trajectories around `P₁ = (1 / √3, π / 6)` are described as meeting `θ = 0` at two
  points. Across `θ = 0`, `(phasePlaneVec (x, 0)).2 = 1 / 2 > 0` (`(desingularizedVec (x, 0)).2 =
  x > 0` for `x > 0`), so no trajectory can meet `θ = 0` twice; the curves surrounding `P₁` in
  Figure 1 instead meet `θ = π / 6` at two points (`exists_two_crossings_pi_div_six_phasePlane`).
-/

public section

noncomputable section

open scoped ContDiff Topology NNReal ENNReal
open Filter MeasureTheory Set Metric

namespace Papers.arxiv_2605_11641

/-! ### Section 1: Single-Crossing Barrier at `θ = 0` -/

private lemma not_two_zeros_of_deriv_pos_at_zero {t₁ t₂ : ℝ} (ht : t₁ < t₂) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc t₁ t₂)) (hf1 : f t₁ = 0) (hf2 : f t₂ = 0)
    (hd_pos : ∀ t ∈ Icc t₁ t₂, f t = 0 → ∃ d > 0, HasDerivWithinAt f d (Icc t₁ t₂) t) :
    False := by
  obtain ⟨d₁, hd₁_pos, hd₁⟩ := hd_pos t₁ ⟨le_rfl, ht.le⟩ hf1
  have hslope₁ := (hasDerivWithinAt_iff_tendsto_slope.1 hd₁).mono_left
    (nhdsWithin_mono t₁ (show Ioc t₁ t₂ ⊆ Icc t₁ t₂ \ {t₁} from
      fun t h ↦ ⟨⟨h.1.le, h.2⟩, h.1.ne'⟩))
  have h_pos_on_right : ∃ δ > 0, t₁ + δ ≤ t₂ ∧ ∀ t ∈ Ioc t₁ (t₁ + δ), 0 < f t := by
    obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      (hslope₁.eventually (lt_mem_nhds hd₁_pos))
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.1 hU
    set δ := min (δ₀ / 2) (t₂ - t₁)
    refine ⟨δ, lt_min (half_pos hδ₀) (sub_pos.2 ht),
      by dsimp only [δ]; linarith [min_le_right (δ₀ / 2) (t₂ - t₁)], fun t ht_mem ↦ ?_⟩
    have ht_Ioc : t ∈ Ioc t₁ t₂ :=
      ⟨ht_mem.1, ht_mem.2.trans (by dsimp only [δ]; linarith [min_le_right (δ₀ / 2) (t₂ - t₁)])⟩
    have ht_ball : t ∈ ball t₁ δ₀ := by
      rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 ht_mem.1)]
      dsimp only [δ] at ht_mem
      linarith [ht_mem.2, min_le_left (δ₀ / 2) (t₂ - t₁)]
    have hsl : 0 < slope f t₁ t := hsub ⟨hball ht_ball, ht_Ioc⟩
    rw [slope_def_field, hf1, sub_zero] at hsl
    exact (div_pos_iff_of_pos_right (sub_pos.2 ht_mem.1)).1 hsl
  obtain ⟨δ, hδ_pos, hδ_le, hpos_near⟩ := h_pos_on_right
  let S : Set ℝ := {t ∈ Ioc t₁ t₂ | f t = 0}
  have hS_ne : S.Nonempty := ⟨t₂, ⟨ht, le_rfl⟩, hf2⟩
  have hS_bdd : BddBelow S := ⟨t₁, fun _ h ↦ h.1.1.le⟩
  set t_star := sInf S
  have ht_star_ge : t₁ + δ ≤ t_star := by
    refine le_csInf hS_ne fun t htS ↦ ?_
    by_contra! hlt
    exact (hpos_near t ⟨htS.1.1, hlt.le⟩).ne' htS.2
  have ht_star_le : t_star ≤ t₂ := csInf_le hS_bdd ⟨⟨ht, le_rfl⟩, hf2⟩
  have ht_star_mem : t_star ∈ Icc t₁ t₂ := ⟨by linarith, ht_star_le⟩
  have hf_star : f t_star = 0 := by
    have hS_closed : IsClosed {t ∈ Icc t₁ t₂ | f t = 0} :=
      hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have ht_cl : t_star ∈ closure S := csInf_mem_closure hS_ne hS_bdd
    have hsub_S : S ⊆ {t ∈ Icc t₁ t₂ | f t = 0} := fun _ h ↦ ⟨⟨h.1.1.le, h.1.2⟩, h.2⟩
    exact (hS_closed.closure_subset_iff.2 hsub_S ht_cl).2
  have ht_star_gt : t₁ < t_star := by linarith
  have hpos_before : ∀ t ∈ Ioo t₁ t_star, 0 < f t := fun t ht_mem ↦ by
    rcases le_or_gt t (t₁ + δ) with hle | hgt
    · exact hpos_near t ⟨ht_mem.1, hle⟩
    · have hf_t_ne : f t ≠ 0 := fun h0 ↦
        ht_mem.2.not_ge (csInf_le hS_bdd ⟨⟨ht_mem.1, ht_mem.2.le.trans ht_star_le⟩, h0⟩)
      by_contra! hle_zero
      have hlt_zero : f t < 0 := lt_of_le_of_ne hle_zero hf_t_ne
      obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hgt.le
        (hf_cont.mono (Icc_subset_Icc (by linarith) (ht_mem.2.le.trans ht_star_le)))
        ⟨hlt_zero.le, (hpos_near (t₁ + δ) ⟨by linarith, le_rfl⟩).le⟩
      have hc_lt : c < t_star := hc_mem.2.trans_lt ht_mem.2
      exact hc_lt.not_ge (csInf_le hS_bdd ⟨⟨by linarith [hc_mem.1], hc_mem.2.trans
        (ht_mem.2.le.trans ht_star_le)⟩, hc_eq⟩)
  obtain ⟨d_star, hd_star_pos, hd_star⟩ := hd_pos t_star ht_star_mem hf_star
  have hslope_star := (hasDerivWithinAt_iff_tendsto_slope.1 hd_star).mono_left
    (nhdsWithin_mono t_star (show Ioo t₁ t_star ⊆ Icc t₁ t₂ \ {t_star} from
      fun t h ↦ ⟨⟨h.1.le, h.2.le.trans ht_star_le⟩, h.2.ne⟩))
  have : (𝓝[Ioo t₁ t_star] t_star).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsLT ht_star_gt]; infer_instance
  obtain ⟨t, ht_mem, ht_slope⟩ := Filter.nonempty_of_mem
    (inter_mem self_mem_nhdsWithin (hslope_star.eventually (lt_mem_nhds hd_star_pos)))
  change 0 < slope f t_star t at ht_slope
  rw [slope_def_field, hf_star, sub_zero] at ht_slope
  have hft_neg : f t < 0 := by
    rcases div_pos_iff.1 ht_slope with ⟨_, hp⟩ | ⟨hn, _⟩
    · linarith [ht_mem.2]
    · exact hn
  linarith [hpos_before t ht_mem]

/-- No connected trajectory of `phasePlaneVec` can meet `θ = 0` at two distinct times.
In particular, this refutes the claim in Section 2 (line 244) that orbits near `P₁` meet `θ = 0`
at two points. -/
theorem not_two_zeros_theta_isPhasePlaneSolOn {I : Set ℝ} (hI : I.OrdConnected) {α : ℝ → ℝ × ℝ}
    (hα : IsPhasePlaneSolOn I α) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ I) (hs₂ : s₂ ∈ I) (hne : s₁ ≠ s₂)
    (h1 : (α s₁).2 = 0) (h2 : (α s₂).2 = 0) : False := by
  wlog hlt : s₁ < s₂
  · exact this hI hα hs₂ hs₁ hne.symm h2 h1 (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
  have hsub : Icc s₁ s₂ ⊆ I := hI.out hs₁ hs₂
  have hθ_c1 : ContDiffOn ℝ 1 (fun s ↦ (α s).2) (Icc s₁ s₂) :=
    (contDiff_snd.comp_contDiffOn hα.1).mono hsub
  refine not_two_zeros_of_deriv_pos_at_zero hlt hθ_c1.continuousOn h1 h2 fun s hs hθ0 ↦ ?_
  have hsI : s ∈ I := hsub hs
  have hmem := (hα.2 s hsI).1
  have hderiv := (hα.2 s hsI).2
  have hpair : HasDerivWithinAt α (phasePlaneVec (α s)) (Icc s₁ s₂) s :=
    (hderiv ▸ (hα.1.differentiableOn one_ne_zero s hsI).hasDerivWithinAt).mono hsub
  have hsnd : HasDerivWithinAt (fun t ↦ (α t).2) (phasePlaneVec (α s)).2 (Icc s₁ s₂) s :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s hpair
  have hpos : (phasePlaneVec (α s)).2 = 1 / 2 := by
    rw [phasePlaneVec_snd, hθ0, phaseCurvatureRate_zero_right hmem.1]
  exact ⟨1 / 2, by norm_num, hpos ▸ hsnd⟩

private lemma desingularized_fst_eq_mul_exp {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt γ (desingularizedVec (γ t)) (Icc t₁ t₂) t) :
    ∀ t ∈ Icc t₁ t₂,
      (γ t).1 = (γ t₁).1 * Real.exp
        (∫ τ in t₁..t, 2 * (2 * Real.cos (2 * (γ τ).2) - 1) * Real.cos (γ τ).2) := by
  have hγ_cont : ContinuousOn γ (Icc t₁ t₂) := fun t ht_m ↦ (hγ t ht_m).continuousWithinAt
  have hproj_cont : Continuous fun τ ↦ γ (projIcc t₁ t₂ ht τ) :=
    hγ_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun τ ↦ (projIcc t₁ t₂ ht τ).2
  let a : ℝ → ℝ := fun τ ↦
    2 * (2 * Real.cos (2 * (γ (projIcc t₁ t₂ ht τ)).2) - 1) *
      Real.cos (γ (projIcc t₁ t₂ ht τ)).2
  have ha_cont : Continuous a := by
    have hsnd : Continuous fun τ ↦ (γ (projIcc t₁ t₂ ht τ)).2 := continuous_snd.comp hproj_cont
    exact (continuous_const.mul ((continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul hsnd))).sub continuous_const)).mul
      (Real.continuous_cos.comp hsnd)
  let A : ℝ → ℝ := fun t ↦ ∫ τ in t₁..t, a τ
  have hA_deriv : ∀ t, HasDerivAt A (a t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (ha_cont.intervalIntegrable t₁ t)
      ha_cont.aestronglyMeasurable.stronglyMeasurableAtFilter ha_cont.continuousAt
  let g : ℝ → ℝ := fun t ↦ (γ t).1 * Real.exp (-A t)
  have hg_zero : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt g 0 (Icc t₁ t₂) t := fun t ht_m ↦ by
    have hx : HasDerivWithinAt (fun τ ↦ (γ τ).1) (desingularizedVec (γ t)).1 (Icc t₁ t₂) t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht_m)
    have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (-A τ))
        (Real.exp (-A t) * -a t) (Icc t₁ t₂) t :=
      (((hA_deriv t).neg).exp).hasDerivWithinAt
    have hp : (projIcc t₁ t₂ ht t : ℝ) = t := congr_arg Subtype.val (projIcc_of_mem ht ht_m)
    have hat : a t = 2 * (2 * Real.cos (2 * (γ t).2) - 1) * Real.cos (γ t).2 := by
      simp only [a, hp]
    refine (hx.mul hexp).congr_deriv ?_
    rw [desingularizedVec_fst, hat]; ring
  have hg_cont : ContinuousOn g (Icc t₁ t₂) :=
    (continuous_fst.comp_continuousOn hγ_cont).mul
      ((Real.continuous_exp.comp (continuous_neg.comp
        (continuous_iff_continuousAt.2 fun t ↦ (hA_deriv t).continuousAt))).continuousOn)
  have hmono : MonotoneOn g (Icc t₁ t₂) := monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₂) hg_cont
    (fun t ht_m ↦ (hg_zero t (interior_subset ht_m)).differentiableWithinAt.mono interior_subset)
    (fun t ht_m ↦ by
      rw [interior_Icc] at ht_m
      have hd := (hg_zero t (Ioo_subset_Icc_self ht_m)).hasDerivAt (Icc_mem_nhds ht_m.1 ht_m.2)
      rw [hd.deriv])
  have hanti : AntitoneOn g (Icc t₁ t₂) := antitoneOn_of_deriv_nonpos (convex_Icc t₁ t₂) hg_cont
    (fun t ht_m ↦ (hg_zero t (interior_subset ht_m)).differentiableWithinAt.mono interior_subset)
    (fun t ht_m ↦ by
      rw [interior_Icc] at ht_m
      have hd := (hg_zero t (Ioo_subset_Icc_self ht_m)).hasDerivAt (Icc_mem_nhds ht_m.1 ht_m.2)
      rw [hd.deriv])
  intro t ht_m
  have hgt : g t = g t₁ :=
    le_antisymm (hanti ⟨le_rfl, ht⟩ ht_m ht_m.1) (hmono ⟨le_rfl, ht⟩ ht_m ht_m.1)
  have hA_eq : A t =
      ∫ τ in t₁..t, 2 * (2 * Real.cos (2 * (γ τ).2) - 1) * Real.cos (γ τ).2 := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτ' : τ ∈ Icc t₁ t₂ :=
      ⟨(uIcc_of_le ht_m.1 ▸ hτ).1, (uIcc_of_le ht_m.1 ▸ hτ).2.trans ht_m.2⟩
    have hp : (projIcc t₁ t₂ ht τ : ℝ) = τ := congr_arg Subtype.val (projIcc_of_mem ht hτ')
    simp only [a, hp]
  have hg1 : g t₁ = (γ t₁).1 := by simp [g, A]
  rw [hg1] at hgt
  calc (γ t).1 = ((γ t).1 * Real.exp (-A t)) * Real.exp (A t) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = (γ t₁).1 * Real.exp (A t) := by rw [← hgt]
    _ = _ := by rw [hA_eq]

/-- No trajectory of `desingularizedVec` with `x > 0` at `t₁` can meet `θ = 0` at two distinct
times `t₁ < t₂`. -/
theorem not_two_zeros_theta_desingularized_pos {t₁ t₂ : ℝ} (ht : t₁ < t₂) {γ : ℝ → ℝ × ℝ}
    (hγ : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt γ (desingularizedVec (γ t)) (Icc t₁ t₂) t)
    (hx_pos : 0 < (γ t₁).1) (h1 : (γ t₁).2 = 0) (h2 : (γ t₂).2 = 0) : False := by
  have hx_all : ∀ t ∈ Icc t₁ t₂, 0 < (γ t).1 := fun t ht_m ↦ by
    rw [desingularized_fst_eq_mul_exp ht.le hγ t ht_m]
    exact mul_pos hx_pos (Real.exp_pos _)
  have hθ_cont : ContinuousOn (fun t ↦ (γ t).2) (Icc t₁ t₂) :=
    continuous_snd.comp_continuousOn fun t ht_m ↦ (hγ t ht_m).continuousWithinAt
  refine not_two_zeros_of_deriv_pos_at_zero ht hθ_cont h1 h2 fun t ht_m hθ0 ↦ ?_
  have hsnd : HasDerivWithinAt (fun τ ↦ (γ τ).2) (desingularizedVec (γ t)).2 (Icc t₁ t₂) t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht_m)
  have hd_eq : (desingularizedVec (γ t)).2 = (γ t).1 := by
    simp [desingularizedVec_snd, hθ0]; ring
  exact ⟨(γ t).1, hx_all t ht_m, hd_eq ▸ hsnd⟩

/-! ### Section 2: Two-Point Horizontal Crossing Repair at `θ = π / 6` Near `P₁` -/

private lemma norm_sub_criticalPointPos_sq_le (p : ℝ × ℝ) :
    ‖p - criticalPointPos‖ ^ 2 ≤
      (Real.sqrt 3 * p.1 - 1) ^ 2 + (2 * Real.sqrt 2 * (p.2 - Real.pi / 6)) ^ 2 := by
  set u := Real.sqrt 3 * p.1 - 1
  set v := p.2 - Real.pi / 6
  set w := 2 * Real.sqrt 2 * v
  have hu_eq : u = Real.sqrt 3 * (p - criticalPointPos).1 := by
    rw [Prod.fst_sub, criticalPointPos_fst, criticalSlope_def]
    dsimp only [u]; field_simp [show Real.sqrt 3 ≠ 0 by positivity]
  have hs3 : 1 ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hs2 : 1 ≤ 2 * Real.sqrt 2 := by
    have : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hdx : |(p - criticalPointPos).1| ≤ |u| := by
    rw [hu_eq, abs_mul, abs_of_pos (Real.sqrt_pos.2 (by norm_num))]
    exact le_mul_of_one_le_left (abs_nonneg _) hs3
  have hdv : |(p - criticalPointPos).2| ≤ |w| := by
    change |v| ≤ |2 * Real.sqrt 2 * v|
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.sqrt 2)]
    exact le_mul_of_one_le_left (abs_nonneg _) hs2
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases max_choice |(p - criticalPointPos).1| |(p - criticalPointPos).2| with hmax | hmax
  · rw [hmax]
    exact (sq_le_sq'
      (by linarith [abs_nonneg u, abs_nonneg (p - criticalPointPos).1]) hdx).trans
      (by rw [sq_abs]; linarith [sq_nonneg w])
  · rw [hmax]
    exact (sq_le_sq'
      (by linarith [abs_nonneg w, abs_nonneg (p - criticalPointPos).2]) hdv).trans
      (by rw [sq_abs]; linarith [sq_nonneg u])

private lemma focalLyapunovPos_quadratic_sandwich :
    ∃ r_Q > 0, ∀ p ∈ closedBall criticalPointPos r_Q,
      let u := Real.sqrt 3 * p.1 - 1
      let w := 2 * Real.sqrt 2 * (p.2 - Real.pi / 6)
      (1 / 2 : ℝ) * (u ^ 2 + w ^ 2) ≤ focalLyapunovPos p ∧
        focalLyapunovPos p ≤ (3 / 2 : ℝ) * (u ^ 2 + w ^ 2) := by
  refine ⟨1 / 200, by norm_num, fun p hp ↦ ?_⟩
  dsimp only
  set u := Real.sqrt 3 * p.1 - 1
  set v := p.2 - Real.pi / 6
  set w := 2 * Real.sqrt 2 * v
  set ρ := Real.sqrt (u ^ 2 + w ^ 2)
  have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hw_sq : w ^ 2 = 8 * v ^ 2 := by
    dsimp [w]; rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hs3 : Real.sqrt 3 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  rw [mem_closedBall, Prod.dist_eq] at hp
  have hx_le : |p.1 - criticalSlope| ≤ 1 / 200 := (le_max_left _ _).trans hp
  have hv_le : |v| ≤ 1 / 200 := (le_max_right _ _).trans hp
  have hu_eq : u = Real.sqrt 3 * (p.1 - criticalSlope) := by
    dsimp [u]; rw [criticalSlope_def]; field_simp [show Real.sqrt 3 ≠ 0 by positivity]
  have hu_le : |u| ≤ 1 / 100 := by
    rw [hu_eq, abs_mul, abs_of_pos (Real.sqrt_pos.2 (by norm_num))]
    nlinarith only [hx_le, hs3, abs_nonneg (p.1 - criticalSlope)]
  have hw_le : |w| ≤ 3 / 200 := by
    dsimp [w]; rw [abs_mul, abs_of_pos (by positivity)]
    nlinarith only [hv_le, hs2, abs_nonneg v]
  have hρ_le : ρ ≤ 1 / 50 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 50)]
    exact Real.sqrt_le_sqrt (by nlinarith only [abs_le.1 hu_le, abs_le.1 hw_le])
  have hρ_1 : ρ ≤ 1 := by linarith only [hρ_le]
  have hu_ρ : |u| ≤ ρ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg w])
  have hv_ρ : |v| ≤ ρ := by
    rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt
    rw [hw_sq]; linarith only [sq_nonneg u, sq_nonneg v]
  have hmon3 : ∀ i j : ℕ, i + j = 3 → |u ^ i * v ^ j| ≤ ρ ^ 3 := fun i j hij ↦ by
    rw [abs_mul, abs_pow, abs_pow, ← hij, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu_ρ i)
      (pow_le_pow_left₀ (abs_nonneg _) hv_ρ j) (by positivity) (by positivity)
  have hmon4 : ∀ i j : ℕ, i + j = 4 → |u ^ i * v ^ j| ≤ ρ ^ 3 := fun i j hij ↦ by
    have h4 : |u ^ i * v ^ j| ≤ ρ ^ 4 := by
      rw [abs_mul, abs_pow, abs_pow, ← hij, pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu_ρ i)
        (pow_le_pow_left₀ (abs_nonneg _) hv_ρ j) (by positivity) (by positivity)
    exact h4.trans (by calc ρ ^ 4 = ρ * ρ ^ 3 := by ring
      _ ≤ 1 * ρ ^ 3 := mul_le_mul_of_nonneg_right hρ_1 (pow_nonneg hρ_nn 3)
      _ = ρ ^ 3 := one_mul _)
  have b1 : |-(2 / 9 : ℝ) * u ^ 3| ≤ 1 * ρ ^ 3 := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
    calc (2 / 9 : ℝ) * |u ^ 3| ≤ (2 / 9) * ρ ^ 3 := by
          gcongr; simpa using hmon3 3 0 rfl
      _ ≤ 1 * ρ ^ 3 := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hρ_nn 3)
  have b2 : |(16 / 3 : ℝ) * (u * v ^ 2)| ≤ 6 * ρ ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    calc (16 / 3 : ℝ) * |u * v ^ 2| ≤ (16 / 3) * ρ ^ 3 := by
          gcongr; simpa using hmon3 1 2 rfl
      _ ≤ 6 * ρ ^ 3 := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hρ_nn 3)
  have b3 : |-(16 * Real.sqrt 3 / 9) * v ^ 3| ≤ 4 * ρ ^ 3 := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith only [hs3]) (by simpa using hmon3 0 3 rfl)
      (abs_nonneg _) (by positivity)
  have b4 : |(11 / 72 : ℝ) * u ^ 4| ≤ 1 * ρ ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    calc (11 / 72 : ℝ) * |u ^ 4| ≤ (11 / 72) * ρ ^ 3 := by
          gcongr; simpa using hmon4 4 0 rfl
      _ ≤ 1 * ρ ^ 3 := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hρ_nn 3)
  have b5 : |-(Real.sqrt 3 / 9) * (u ^ 3 * v)| ≤ 1 * ρ ^ 3 := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith only [hs3]) (by simpa using hmon4 3 1 rfl)
      (abs_nonneg _) (by positivity)
  have b6 : |-(2 / 9 : ℝ) * (u ^ 2 * v ^ 2)| ≤ 1 * ρ ^ 3 := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
    calc (2 / 9 : ℝ) * |u ^ 2 * v ^ 2| ≤ (2 / 9) * ρ ^ 3 := by
          gcongr; simpa using hmon4 2 2 rfl
      _ ≤ 1 * ρ ^ 3 := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hρ_nn 3)
  have b7 : |-(8 * Real.sqrt 3 / 3) * (u * v ^ 3)| ≤ 6 * ρ ^ 3 := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith only [hs3]) (by simpa using hmon4 1 3 rfl)
      (abs_nonneg _) (by positivity)
  have hrem_eq : focalLyapunovPos p - (u ^ 2 + w ^ 2) =
      -(2 / 9) * u ^ 3 + (16 / 3) * (u * v ^ 2) - (16 * Real.sqrt 3 / 9) * v ^ 3 +
        (11 / 72) * u ^ 4 - (Real.sqrt 3 / 9) * (u ^ 3 * v) -
        (2 / 9) * (u ^ 2 * v ^ 2) - (8 * Real.sqrt 3 / 3) * (u * v ^ 3) := by
    rw [focalLyapunovPos_def]; dsimp only; rw [hw_sq]; ring
  have hrem_le : |focalLyapunovPos p - (u ^ 2 + w ^ 2)| ≤ 20 * ρ ^ 3 := by
    rw [hrem_eq]
    have c1 := abs_le.1 b1; have c2 := abs_le.1 b2; have c3 := abs_le.1 b3
    have c4 := abs_le.1 b4; have c5 := abs_le.1 b5; have c6 := abs_le.1 b6
    have c7 := abs_le.1 b7
    exact abs_le.2 ⟨by linarith only [c1.1, c2.1, c3.1, c4.1, c5.1, c6.1, c7.1],
      by linarith only [c1.2, c2.2, c3.2, c4.2, c5.2, c6.2, c7.2]⟩
  have h20 : 20 * ρ ^ 3 ≤ (1 / 2 : ℝ) * (u ^ 2 + w ^ 2) := by
    have hsq : ρ ^ 2 = u ^ 2 + w ^ 2 := Real.sq_sqrt (by positivity)
    calc 20 * ρ ^ 3 = (20 * ρ) * ρ ^ 2 := by ring
      _ ≤ (20 * (1 / 50)) * ρ ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hρ_le])
          (sq_nonneg ρ)
      _ ≤ (1 / 2) * ρ ^ 2 := by nlinarith only [sq_nonneg ρ]
      _ = (1 / 2) * (u ^ 2 + w ^ 2) := by rw [hsq]
  have hr := abs_le.1 (hrem_le.trans h20)
  exact ⟨by linarith only [hr.1], by linarith only [hr.2]⟩

private lemma angular_speed_ge_one_near_P1 :
    ∃ r_A > 0, ∀ p ∈ ball criticalPointPos r_A, p ≠ criticalPointPos →
      let u := Real.sqrt 3 * p.1 - 1
      let w := 2 * Real.sqrt 2 * (p.2 - Real.pi / 6)
      let du := Real.sqrt 3 * (desingularizedVec p).1
      let dw := 2 * Real.sqrt 2 * (desingularizedVec p).2
      (1 : ℝ) ≤ (u * dw - w * du) / (u ^ 2 + w ^ 2) := by
  have hdf := ((contDiff_desingularizedVec.differentiable (by norm_num))
    criticalPointPos).hasFDerivAt
  have hl := hdf.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 6)
  obtain ⟨r_A, hr_A, hball⟩ := Metric.mem_nhds_iff.1 hl
  refine ⟨r_A, hr_A, fun p hp hne ↦ ?_⟩
  dsimp only
  set u := Real.sqrt 3 * p.1 - 1
  set v := p.2 - Real.pi / 6
  set w := 2 * Real.sqrt 2 * v
  set L := fderiv ℝ desingularizedVec criticalPointPos
  set R := desingularizedVec p - L (p - criticalPointPos)
  have hR_norm : ‖R‖ ≤ (1 / 6 : ℝ) * ‖p - criticalPointPos‖ := by
    have hb := hball hp
    simp only [mem_ofPred_eq, desingularizedVec_criticalPointPos,
      show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, sub_zero, map_sub] at hb
    simpa [R, L, Real.norm_eq_abs] using hb
  have hu_eq : u = Real.sqrt 3 * (p - criticalPointPos).1 := by
    rw [Prod.fst_sub, criticalPointPos_fst, criticalSlope_def]
    dsimp only [u]; field_simp [show Real.sqrt 3 ≠ 0 by positivity]
  have hv_eq : v = (p - criticalPointPos).2 := rfl
  have hnorm_le_rho : ‖p - criticalPointPos‖ ≤ Real.sqrt (u ^ 2 + w ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (norm_sub_criticalPointPos_sq_le p)
  have hu_rho : |u| ≤ Real.sqrt (u ^ 2 + w ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg w])
  have hw_rho : |w| ≤ Real.sqrt (u ^ 2 + w ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg u])
  have hR1 : |R.1| ≤ (1 / 6 : ℝ) * Real.sqrt (u ^ 2 + w ^ 2) :=
    ((norm_fst_le R).trans hR_norm).trans (mul_le_mul_of_nonneg_left hnorm_le_rho (by norm_num))
  have hR2 : |R.2| ≤ (1 / 6 : ℝ) * Real.sqrt (u ^ 2 + w ^ 2) :=
    ((norm_snd_le R).trans hR_norm).trans (mul_le_mul_of_nonneg_left hnorm_le_rho (by norm_num))
  have hL : L (p - criticalPointPos) =
      (-2 * Real.sqrt 3 * v, (3 * Real.sqrt 3 / 4) * (p - criticalPointPos).1) := by
    have h0 := fderiv_desingularizedVec_criticalPointPos (p - criticalPointPos)
    simp only [criticalJacobian_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, zero_add, add_zero] at h0
    simpa [L, hv_eq] using h0
  have hlin : u * (2 * Real.sqrt 2 * (L (p - criticalPointPos)).2) -
      w * (Real.sqrt 3 * (L (p - criticalPointPos)).1) =
      (3 / Real.sqrt 2) * (u ^ 2 + w ^ 2) := by
    rw [hL]
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hp1 : (p - criticalPointPos).1 = u / Real.sqrt 3 := by
      rw [hu_eq, mul_div_cancel_left₀ _ (by positivity)]
    have hv_w : v = w / (2 * Real.sqrt 2) := by
      dsimp [w]; field_simp [show Real.sqrt 2 ≠ 0 by positivity]
    rw [hp1]; dsimp only; rw [hv_w]
    field_simp [show Real.sqrt 3 ≠ 0 by positivity, show Real.sqrt 2 ≠ 0 by positivity]
    ring_nf; rw [hs3, hs2]; ring
  have hsplit : u * (2 * Real.sqrt 2 * (desingularizedVec p).2) -
      w * (Real.sqrt 3 * (desingularizedVec p).1) =
      (3 / Real.sqrt 2) * (u ^ 2 + w ^ 2) +
        (u * (2 * Real.sqrt 2 * R.2) - w * (Real.sqrt 3 * R.1)) := by
    have h1 : (desingularizedVec p).1 = (L (p - criticalPointPos)).1 + R.1 := by dsimp [R]; ring
    have h2 : (desingularizedVec p).2 = (L (p - criticalPointPos)).2 + R.2 := by dsimp [R]; ring
    rw [h1, h2, ← hlin]; ring
  have hs2_le : Real.sqrt 2 ≤ 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hs3_le : Real.sqrt 3 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hrem_bd : |u * (2 * Real.sqrt 2 * R.2) - w * (Real.sqrt 3 * R.1)| ≤
      (5 / 6 : ℝ) * (u ^ 2 + w ^ 2) := by
    have h_rho_sq : Real.sqrt (u ^ 2 + w ^ 2) * Real.sqrt (u ^ 2 + w ^ 2) = u ^ 2 + w ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    have hA : |u * (2 * Real.sqrt 2 * R.2)| ≤ (1 / 2 : ℝ) * (u ^ 2 + w ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.sqrt 2)]
      calc |u| * (2 * Real.sqrt 2 * |R.2|)
          ≤ Real.sqrt (u ^ 2 + w ^ 2) * (3 * ((1 / 6 : ℝ) * Real.sqrt (u ^ 2 + w ^ 2))) :=
            mul_le_mul hu_rho (mul_le_mul (by linarith only [hs2_le]) hR2 (abs_nonneg _)
              (by positivity)) (by positivity) (Real.sqrt_nonneg _)
        _ = (1 / 2 : ℝ) * (Real.sqrt (u ^ 2 + w ^ 2) * Real.sqrt (u ^ 2 + w ^ 2)) := by ring
        _ = (1 / 2 : ℝ) * (u ^ 2 + w ^ 2) := by rw [h_rho_sq]
    have hB : |w * (Real.sqrt 3 * R.1)| ≤ (1 / 3 : ℝ) * (u ^ 2 + w ^ 2) := by
      rw [abs_mul w, abs_mul (Real.sqrt 3),
        abs_of_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3))]
      calc |w| * (Real.sqrt 3 * |R.1|)
          ≤ Real.sqrt (u ^ 2 + w ^ 2) * (2 * ((1 / 6 : ℝ) * Real.sqrt (u ^ 2 + w ^ 2))) :=
            mul_le_mul hw_rho (mul_le_mul hs3_le hR1 (abs_nonneg _) (by positivity))
              (by positivity) (Real.sqrt_nonneg _)
        _ = (1 / 3 : ℝ) * (Real.sqrt (u ^ 2 + w ^ 2) * Real.sqrt (u ^ 2 + w ^ 2)) := by ring
        _ = (1 / 3 : ℝ) * (u ^ 2 + w ^ 2) := by rw [h_rho_sq]
    exact (abs_sub _ _).trans (by linarith only [hA, hB])
  have h2_lt : (2 : ℝ) ≤ 3 / Real.sqrt 2 := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]; nlinarith only [hs2_le]
  have hden_pos : 0 < u ^ 2 + w ^ 2 := by
    by_contra! hle
    have hu0 : u = 0 := by nlinarith only [hle, sq_nonneg u, sq_nonneg w]
    have hw0 : w = 0 := by nlinarith only [hle, sq_nonneg u, sq_nonneg w]
    apply hne; ext
    · rw [hu_eq, mul_eq_zero] at hu0
      exact sub_eq_zero.1 (hu0.resolve_left (by positivity))
    · exact sub_eq_zero.1 ((mul_eq_zero.1 hw0).resolve_left (by positivity))
  rw [le_div_iff₀ hden_pos, one_mul, hsplit]
  have hmul := mul_le_mul_of_nonneg_right h2_lt hden_pos.le
  linarith only [hmul, (abs_le.1 hrem_bd).1, hden_pos]

private lemma exists_desingularized_traj_near_P1 (δ : ℝ) (hδ : 0 < δ) :
    ∃ a₀ > 0, ∃ r_A > 0, a₀ < δ ∧ a₀ ≤ r_A ∧ a₀ ≤ min criticalSlope (Real.pi / 6) / 2 ∧
      (∀ p ∈ closedBall criticalPointPos a₀,
        let u := Real.sqrt 3 * p.1 - 1
        let w := 2 * Real.sqrt 2 * (p.2 - Real.pi / 6)
        let du := Real.sqrt 3 * (desingularizedVec p).1
        let dw := 2 * Real.sqrt 2 * (desingularizedVec p).2
        p ≠ criticalPointPos → (1 : ℝ) ≤ (u * dw - w * du) / (u ^ 2 + w ^ 2)) ∧
      ∃ x₀ > criticalSlope, x₀ < criticalSlope + δ ∧
        ∃ γ : ℝ → ℝ × ℝ, γ 0 = (x₀, Real.pi / 6) ∧
          ∀ t ∈ Icc 0 Real.pi,
            γ t ∈ closedBall criticalPointPos a₀ ∧ γ t ≠ criticalPointPos ∧
              HasDerivWithinAt γ (desingularizedVec (γ t)) (Icc 0 Real.pi) t := by
  obtain ⟨δ_lyap, hδ_lyap, hlyap_neg⟩ := exists_ball_fderiv_focalLyapunovPos_neg
  obtain ⟨r_Q, hr_Q, hquad⟩ := focalLyapunovPos_quadratic_sandwich
  obtain ⟨r_A, hr_A, hang⟩ := angular_speed_ge_one_near_P1
  have hcd1 : ContDiffAt ℝ 1 desingularizedVec criticalPointPos :=
    (contDiff_desingularizedVec.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
  obtain ⟨r_ode, hr_ode, ε₀, hε₀, hode⟩ :=
    hcd1.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
  obtain ⟨K_lip, V_lip, hV_lip, hLip⟩ := hcd1.exists_lipschitzOnWith
  obtain ⟨r_lip, hr_lip, hball_lip⟩ := Metric.mem_nhds_iff.1 hV_lip
  set a₀ := min (min (δ / 2) (min (δ_lyap / 2) r_Q))
    (min (r_A / 2) (min r_ode (min (r_lip / 2) (min criticalSlope (Real.pi / 6) / 2))))
  have ha₀ : 0 < a₀ := lt_min (lt_min (half_pos hδ) (lt_min (half_pos hδ_lyap) hr_Q))
    (lt_min (half_pos hr_A) (lt_min hr_ode (lt_min (half_pos hr_lip)
      (half_pos (lt_min criticalSlope_pos (by positivity))))))
  have ha₀_δ : a₀ < δ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have ha₀_lyap : a₀ < δ_lyap :=
    ((min_le_left _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _))).trans_lt (half_lt_self hδ_lyap)
  have ha₀_Q : a₀ ≤ r_Q :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have ha₀_A : a₀ < r_A :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr_A)
  have ha₀_ode : a₀ ≤ r_ode :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha₀_lip : a₀ < r_lip :=
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))).trans_lt (half_lt_self hr_lip)
  have ha₀_strip : a₀ ≤ min criticalSlope (Real.pi / 6) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  set L := (K_lip : ℝ) * a₀ + 1
  have hL_pos : 0 < L := by positivity
  have hLip_ball : LipschitzOnWith K_lip desingularizedVec (closedBall criticalPointPos a₀) :=
    hLip.mono ((closedBall_subset_ball ha₀_lip).trans hball_lip)
  have hvec_bound : ∀ p ∈ closedBall criticalPointPos a₀, ‖desingularizedVec p‖ ≤ L := fun p hp ↦ by
    have h1 := hLip_ball.norm_sub_le hp (mem_closedBall_self ha₀.le)
    rw [desingularizedVec_criticalPointPos, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, sub_zero] at h1
    rw [mem_closedBall_iff_norm] at hp
    exact h1.trans (by nlinarith [mul_le_mul_of_nonneg_left hp (NNReal.coe_nonneg K_lip)])
  set step := min (ε₀ / 2) (a₀ / (4 * L))
  have hstep_pos : 0 < step := lt_min (half_pos hε₀) (div_pos ha₀ (mul_pos (by norm_num) hL_pos))
  have hstep_ε₀ : step < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  have hL_step : L * step ≤ a₀ / 4 := by
    calc L * step ≤ L * (a₀ / (4 * L)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL_pos.le
      _ = a₀ / 4 := by field_simp [hL_pos.ne']
  set η := a₀ ^ 2 / 8
  have hsublevel_half : ∀ p ∈ closedBall criticalPointPos a₀, focalLyapunovPos p ≤ η →
      p ∈ closedBall criticalPointPos (a₀ / 2) := fun p hp hV ↦ by
    have hq := (hquad p (closedBall_subset_closedBall ha₀_Q hp)).1
    have hnorm2 := norm_sub_criticalPointPos_sq_le p
    have hsq : ‖p - criticalPointPos‖ ^ 2 ≤ (a₀ / 2) ^ 2 := by
      dsimp only [η] at hV; linarith only [hq, hV, hnorm2]
    rw [mem_closedBall_iff_norm]
    nlinarith only [hsq, norm_nonneg (p - criticalPointPos), ha₀]
  have hstep_lemma : ∀ p ∈ closedBall criticalPointPos (a₀ / 2), focalLyapunovPos p ≤ η →
      ∃ α : ℝ → ℝ × ℝ, α 0 = p ∧
        (∀ t ∈ Icc 0 step, α t ∈ closedBall criticalPointPos a₀ ∧
          HasDerivAt α (desingularizedVec (α t)) t) ∧
        focalLyapunovPos (α step) ≤ η := fun p hp hVp ↦ by
    obtain ⟨α, hα0, hα_deriv⟩ := hode p (closedBall_subset_closedBall (by linarith) hp)
    have hIcc_sub : Icc 0 step ⊆ Ioo (0 - ε₀) (0 + ε₀) := fun t ht ↦
      ⟨by linarith [ht.1, hε₀], by linarith [ht.2, hstep_ε₀]⟩
    have hα_stay : ∀ t ∈ Icc 0 step, α t ∈ closedBall criticalPointPos a₀ := by
      let S : Set ℝ := {t ∈ Icc 0 step | a₀ < dist (α t) criticalPointPos}
      by_contra! hnot
      obtain ⟨t_bad, ht_bad_m, ht_bad⟩ := hnot
      rw [mem_closedBall] at ht_bad; push Not at ht_bad
      have hS_ne : S.Nonempty := ⟨t_bad, ht_bad_m, ht_bad⟩
      have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
      set t_star := sInf S
      have ht_star_le : t_star ≤ step := (csInf_le hS_bdd ⟨ht_bad_m, ht_bad⟩).trans ht_bad_m.2
      have ht_star_ge0 : 0 ≤ t_star := le_csInf hS_ne fun _ h ↦ h.1.1
      have hα_cont : ContinuousOn α (Icc 0 step) := fun t ht ↦
        (hα_deriv t (hIcc_sub ht)).continuousAt.continuousWithinAt
      have hdist_star : a₀ ≤ dist (α t_star) criticalPointPos := by
        have hcl : IsClosed {t ∈ Icc 0 step | a₀ ≤ dist (α t) criticalPointPos} :=
          (continuous_dist.comp_continuousOn
            (hα_cont.prodMk continuousOn_const)).preimage_isClosed_of_isClosed
              isClosed_Icc isClosed_Ici
        have hsub : S ⊆ {t ∈ Icc 0 step | a₀ ≤ dist (α t) criticalPointPos} :=
          fun _ h ↦ ⟨h.1, h.2.le⟩
        have ht_cl := csInf_mem_closure hS_ne hS_bdd
        exact (hcl.closure_subset_iff.2 hsub ht_cl).2
      have ht_star_pos : 0 < t_star := by
        rcases eq_or_lt_of_le ht_star_ge0 with h0 | hpos
        · rw [← h0, hα0] at hdist_star
          rw [mem_closedBall] at hp; linarith
        · exact hpos
      have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment
        (hα_cont.mono (Icc_subset_Icc_right ht_star_le))
        (fun t ht ↦ (hα_deriv t (hIcc_sub ⟨ht.1, ht.2.le.trans ht_star_le⟩)).hasDerivWithinAt)
        (fun t ht ↦ by
          have ht_lt : t < t_star := ht.2
          have hmem : α t ∈ closedBall criticalPointPos a₀ := by
            rw [mem_closedBall]; by_contra! hgt
            exact ht_lt.not_ge (csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans ht_star_le⟩, hgt⟩)
          exact hvec_bound (α t) hmem)
        t_star ⟨ht_star_ge0, le_rfl⟩
      rw [hα0, sub_zero] at hmvt
      have hdist_lt : dist (α t_star) criticalPointPos ≤ 3 * a₀ / 4 := by
        calc dist (α t_star) criticalPointPos ≤ dist (α t_star) p + dist p criticalPointPos :=
              dist_triangle _ _ _
          _ = ‖α t_star - p‖ + dist p criticalPointPos := by rw [dist_eq_norm]
          _ ≤ L * t_star + a₀ / 2 := by
              have hp' := hp; rw [mem_closedBall] at hp'; linarith
          _ ≤ L * step + a₀ / 2 := by gcongr
          _ ≤ a₀ / 4 + a₀ / 2 := by linarith
          _ = 3 * a₀ / 4 := by ring
      linarith
    have hV_anti : AntitoneOn (fun t ↦ focalLyapunovPos (α t)) (Icc 0 step) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 step) ?_ ?_ ?_
      · exact contDiff_focalLyapunovPos.continuous.comp_continuousOn
          fun t ht ↦ (hα_deriv t (hIcc_sub ht)).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Icc] at ht
        have hd := ((contDiff_focalLyapunovPos.differentiable (by norm_num)
          (α t)).hasFDerivAt.comp_hasDerivAt
          t (hα_deriv t (hIcc_sub (Ioo_subset_Icc_self ht))))
        exact hd.differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        have ht_m := Ioo_subset_Icc_self ht
        have hd := ((contDiff_focalLyapunovPos.differentiable (by norm_num)
          (α t)).hasFDerivAt.comp_hasDerivAt
          t (hα_deriv t (hIcc_sub ht_m)))
        change deriv (focalLyapunovPos ∘ α) t ≤ 0
        rw [hd.deriv]
        by_cases heq : α t = criticalPointPos
        · rw [heq, desingularizedVec_criticalPointPos, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl,
            map_zero]
        · exact (hlyap_neg (α t) (closedBall_subset_ball ha₀_lyap (hα_stay t ht_m)) heq).le
    have hV_step : focalLyapunovPos (α step) ≤ η := by
      rw [← hα0] at hVp
      exact (hV_anti ⟨le_rfl, hstep_pos.le⟩ ⟨hstep_pos.le, le_rfl⟩ hstep_pos.le).trans hVp
    exact ⟨α, hα0, fun t ht ↦ ⟨hα_stay t ht, hα_deriv t (hIcc_sub ht)⟩, hV_step⟩
  set ε_x := min (δ / 2) (a₀ / 6)
  have hε_x_pos : 0 < ε_x := lt_min (half_pos hδ) (by positivity)
  set p₀ : ℝ × ℝ := (criticalSlope + ε_x, Real.pi / 6)
  have hp₀_a₀ : p₀ ∈ closedBall criticalPointPos a₀ := by
    rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [p₀, criticalPointPos_fst, criticalPointPos_snd, add_sub_cancel_left, sub_self,
      abs_zero, abs_of_pos hε_x_pos, max_eq_left hε_x_pos.le]
    exact (min_le_right _ _).trans (by linarith)
  have hp₀_half : p₀ ∈ closedBall criticalPointPos (a₀ / 2) := by
    rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [p₀, criticalPointPos_fst, criticalPointPos_snd, add_sub_cancel_left, sub_self,
      abs_zero, abs_of_pos hε_x_pos, max_eq_left hε_x_pos.le]
    exact (min_le_right _ _).trans (by linarith)
  have hp₀_V : focalLyapunovPos p₀ ≤ η := by
    have hq := (hquad p₀ (closedBall_subset_closedBall ha₀_Q hp₀_a₀)).2
    have hu : Real.sqrt 3 * p₀.1 - 1 = Real.sqrt 3 * ε_x := by
      dsimp only [p₀]; rw [criticalSlope_def]; field_simp [show Real.sqrt 3 ≠ 0 by positivity]; ring
    have hw : 2 * Real.sqrt 2 * (p₀.2 - Real.pi / 6) = 0 := by simp [p₀]
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hε_a : ε_x ≤ a₀ / 6 := min_le_right _ _
    have hbound : (3 / 2 : ℝ) * ((Real.sqrt 3 * ε_x) ^ 2 + 0 ^ 2) ≤ η := by
      rw [zero_pow two_ne_zero, add_zero, mul_pow, hs3_sq]
      dsimp only [η]; nlinarith [sq_nonneg (a₀ / 6 - ε_x)]
    rw [hu, hw] at hq
    exact hq.trans hbound
  have hchain : ∀ n : ℕ, ∃ γ : ℝ → ℝ × ℝ, γ 0 = p₀ ∧
      focalLyapunovPos (γ ((n + 1 : ℕ) * step)) ≤ η ∧
      γ ((n + 1 : ℕ) * step) ∈ closedBall criticalPointPos (a₀ / 2) ∧
      ∀ t ∈ Icc 0 ((n + 1 : ℕ) * step),
        γ t ∈ closedBall criticalPointPos a₀ ∧
          HasDerivWithinAt γ (desingularizedVec (γ t)) (Icc 0 ((n + 1 : ℕ) * step)) t := by
    intro n
    induction n with
    | zero =>
      obtain ⟨α, hα0, hα_pt, hα_V⟩ := hstep_lemma p₀ hp₀_half hp₀_V
      have hα_end := hsublevel_half (α step) (hα_pt step ⟨hstep_pos.le, le_rfl⟩).1 hα_V
      refine ⟨α, hα0, ?_, ?_, fun t ht ↦ ?_⟩
      · simpa using hα_V
      · simpa using hα_end
      · simp only [zero_add, Nat.cast_one, one_mul] at ht
        exact ⟨(hα_pt t ht).1, (hα_pt t ht).2.hasDerivWithinAt⟩
    | succ k ih =>
      obtain ⟨γ, hγ0, hγ_V, hγ_half, hγ_pt⟩ := ih
      set T := ((k + 1 : ℕ) : ℝ) * step
      have hT_pos : 0 < T := by positivity
      obtain ⟨α, hα0, hα_pt, hα_V⟩ := hstep_lemma (γ T) hγ_half hγ_V
      let γ' : ℝ → ℝ × ℝ := fun t ↦ if t ≤ T then γ t else α (t - T)
      have hT_succ : ((k + 1 + 1 : ℕ) : ℝ) * step = T + step := by push_cast [T]; ring
      refine ⟨γ', by simp [γ', hT_pos.le, hγ0], ?_, ?_, fun t ht ↦ ?_⟩
      · rw [hT_succ]
        simpa [γ', show ¬ (T + step ≤ T) by linarith] using hα_V
      · rw [hT_succ]
        have hmem := hsublevel_half (α step) (hα_pt step ⟨hstep_pos.le, le_rfl⟩).1 hα_V
        simpa [γ', show ¬ (T + step ≤ T) by linarith] using hmem
      · rw [hT_succ] at ht ⊢
        rcases lt_trichotomy t T with hlt | rfl | hgt
        · have hmem_T : t ∈ Icc 0 T := ⟨ht.1, hlt.le⟩
          refine ⟨by simpa [γ', hlt.le] using (hγ_pt t hmem_T).1, ?_⟩
          have heq : γ' =ᶠ[𝓝[Icc 0 (T + step)] t] γ := by
            filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with τ (hτ : τ < T)
            simp [γ', hτ.le]
          have hsub : Icc 0 T ∈ 𝓝[Icc 0 (T + step)] t := by
            refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2
              ⟨Iio T, Iio_mem_nhds hlt, fun τ ⟨h1, h2⟩ ↦ ⟨h2.1, h1.le⟩⟩
          simpa [γ', hlt.le] using
            ((hγ_pt t hmem_T).2.mono_of_mem_nhdsWithin hsub).congr_of_eventuallyEq heq
              (by simp [γ', hlt.le])
        · refine ⟨by simpa [γ'] using (hγ_pt T ⟨hT_pos.le, le_rfl⟩).1, ?_⟩
          have hleft : HasDerivWithinAt γ' (desingularizedVec (γ T)) (Iic T) T := by
            have hsub : Icc 0 T ∈ 𝓝[Iic T] T := by
              refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2
                ⟨Ioi 0, Ioi_mem_nhds hT_pos, fun τ ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩⟩
            have heq : γ' =ᶠ[𝓝[Iic T] T] γ := by
              filter_upwards [self_mem_nhdsWithin] with τ (hτ : τ ≤ T)
              simp [γ', hτ]
            exact ((hγ_pt T ⟨hT_pos.le, le_rfl⟩).2.mono_of_mem_nhdsWithin
              hsub).congr_of_eventuallyEq heq (by simp [γ'])
          have hright : HasDerivWithinAt γ' (desingularizedVec (γ T)) (Ici T) T := by
            have hα_0 := hα_pt 0 ⟨le_rfl, hstep_pos.le⟩
            rw [hα0] at hα_0
            have hα_right : HasDerivAt (fun τ ↦ α (τ - T)) (desingularizedVec (γ T)) T := by
              let sh : ℝ → ℝ := fun τ ↦ τ - T
              have hsh : HasDerivAt sh 1 T := (hasDerivAt_id T).sub_const T
              have hα_sub : HasDerivAt α (desingularizedVec (γ T)) (sh T) := by
                simpa [sh, sub_self] using hα_0.2
              have hc := HasDerivAt.scomp T hα_sub hsh
              rwa [one_smul] at hc
            have heq : γ' =ᶠ[𝓝[Ici T] T] fun τ ↦ α (τ - T) := by
              filter_upwards [self_mem_nhdsWithin] with τ (hτ : T ≤ τ)
              rcases eq_or_lt_of_le hτ with rfl | hgt
              · simp [γ', hα0]
              · simp [γ', hgt.not_ge]
            exact hα_right.hasDerivWithinAt.congr_of_eventuallyEq heq (by simp [γ', hα0])
          have hfull : HasDerivAt γ' (desingularizedVec (γ T)) T := by
            rw [← hasDerivWithinAt_univ, (Set.Iic_union_Ici (a := T)).symm]
            exact hleft.union hright
          simpa [γ'] using hfull.hasDerivWithinAt
        · have hsub_α : t - T ∈ Icc 0 step := ⟨by linarith, by linarith [ht.2]⟩
          have hmem := (hα_pt (t - T) hsub_α).1
          refine ⟨by simpa [γ', hgt.not_ge] using hmem, ?_⟩
          have hcomp : HasDerivAt (fun τ ↦ α (τ - T)) (desingularizedVec (α (t - T))) t := by
            have hc := (hα_pt (t - T) hsub_α).2.scomp t ((hasDerivAt_id t).sub_const T)
            rwa [one_smul] at hc
          have heq : γ' =ᶠ[𝓝[Icc 0 (T + step)] t] fun τ ↦ α (τ - T) := by
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with τ (hτ : T < τ)
            simp [γ', hτ.not_ge]
          simpa [γ', hgt.not_ge] using
            hcomp.hasDerivWithinAt.congr_of_eventuallyEq heq (by simp [γ', hgt.not_ge])
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.pi / step)
  have hpi_le : Real.pi ≤ ((N + 1 : ℕ) : ℝ) * step := by
    have := (div_lt_iff₀ hstep_pos).1 hN
    nlinarith [show ((N : ℝ)) ≤ (N + 1 : ℕ) by push_cast; linarith]
  obtain ⟨γ, hγ0, _, _, hγ_pt⟩ := hchain N
  have hsub_pi : Icc 0 Real.pi ⊆ Icc 0 ((N + 1 : ℕ) * step) := fun t ht ↦ ⟨ht.1, ht.2.trans hpi_le⟩
  have hγ_neq : ∀ t ∈ Icc 0 Real.pi, γ t ≠ criticalPointPos := fun t ht heq ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have := congr_arg Prod.fst (hγ0.symm.trans heq)
      simp only [p₀, criticalPointPos_fst] at this; linarith
    · have heq_const := ODE_solution_unique_of_mem_Icc_left (K := K_lip)
        (v := fun _ ↦ desingularizedVec) (s := fun _ ↦ closedBall criticalPointPos a₀)
        (fun _ _ ↦ hLip_ball)
        (fun τ hτ ↦ ((hγ_pt τ (hsub_pi ⟨hτ.1, hτ.2.trans ht.2⟩)).2).continuousWithinAt.mono
          (Icc_subset_Icc_right (ht.2.trans hpi_le)))
        (fun τ hτ ↦ by
          have hsub_τ : Icc 0 ((N + 1 : ℕ) * step) ∈ 𝓝[Iic τ] τ :=
            mem_nhdsWithin_iff_exists_mem_nhds_inter.2
              ⟨Ioi 0, Ioi_mem_nhds hτ.1, fun σ ⟨h1, h2⟩ ↦
                ⟨h1.le, h2.trans (hτ.2.trans (ht.2.trans hpi_le))⟩⟩
          exact (hγ_pt τ (hsub_pi ⟨hτ.1.le, hτ.2.trans ht.2⟩)).2.mono_of_mem_nhdsWithin hsub_τ)
        (fun τ hτ ↦ (hγ_pt τ (hsub_pi ⟨hτ.1.le, hτ.2.trans ht.2⟩)).1)
        continuousOn_const
        (fun τ _ ↦ by
          simpa [desingularizedVec_criticalPointPos, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl] using
            (hasDerivWithinAt_const τ (Iic τ) criticalPointPos))
        (fun _ _ ↦ mem_closedBall_self ha₀.le) heq
      have h0_eq := heq_const ⟨le_rfl, ht_pos.le⟩
      have := congr_arg Prod.fst (hγ0.symm.trans h0_eq)
      simp only [p₀, criticalPointPos_fst] at this; linarith
  refine ⟨a₀, ha₀, r_A, hr_A, ha₀_δ, ha₀_A.le, ha₀_strip,
    fun p hp hne ↦ hang p (closedBall_subset_ball ha₀_A hp) hne,
    p₀.1, by simp [p₀, hε_x_pos], by simp only [p₀]; linarith [min_le_left (δ / 2) (a₀ / 6)],
    γ, hγ0, fun t ht ↦ ⟨(hγ_pt t (hsub_pi ht)).1, hγ_neq t ht,
      (hγ_pt t (hsub_pi ht)).2.mono hsub_pi⟩⟩

private lemma polar_winding_crosses_pi {γ : ℝ → ℝ × ℝ} {a₀ : ℝ}
    (hγ_ball : ∀ t ∈ Icc 0 Real.pi, γ t ∈ closedBall criticalPointPos a₀)
    (hγ_neq : ∀ t ∈ Icc 0 Real.pi, γ t ≠ criticalPointPos)
    (hγ_deriv : ∀ t ∈ Icc 0 Real.pi,
      HasDerivWithinAt γ (desingularizedVec (γ t)) (Icc 0 Real.pi) t)
    (hang : ∀ p ∈ closedBall criticalPointPos a₀, p ≠ criticalPointPos →
      let u := Real.sqrt 3 * p.1 - 1
      let w := 2 * Real.sqrt 2 * (p.2 - Real.pi / 6)
      let du := Real.sqrt 3 * (desingularizedVec p).1
      let dw := 2 * Real.sqrt 2 * (desingularizedVec p).2
      (1 : ℝ) ≤ (u * dw - w * du) / (u ^ 2 + w ^ 2))
    (hx0 : criticalSlope < (γ 0).1) (hθ0 : (γ 0).2 = Real.pi / 6) :
    ∃ t₁ ∈ Ioc 0 Real.pi, (γ t₁).2 = Real.pi / 6 ∧ (γ t₁).1 < criticalSlope ∧
      ∀ t ∈ Ioo 0 t₁, Real.pi / 6 < (γ t).2 := by
  let U : ℝ → ℝ := fun t ↦ Real.sqrt 3 * (γ t).1 - 1
  let W : ℝ → ℝ := fun t ↦ 2 * Real.sqrt 2 * ((γ t).2 - Real.pi / 6)
  let U' : ℝ → ℝ := fun t ↦ Real.sqrt 3 * (desingularizedVec (γ t)).1
  let W' : ℝ → ℝ := fun t ↦ 2 * Real.sqrt 2 * (desingularizedVec (γ t)).2
  have hγ_cont : ContinuousOn γ (Icc 0 Real.pi) := fun t ht ↦ (hγ_deriv t ht).continuousWithinAt
  have hU_deriv : ∀ t ∈ Icc 0 Real.pi, HasDerivWithinAt U (U' t) (Icc 0 Real.pi) t := fun t ht ↦
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hγ_deriv t ht)).const_mul (Real.sqrt 3)).sub_const 1
  have hW_deriv : ∀ t ∈ Icc 0 Real.pi, HasDerivWithinAt W (W' t) (Icc 0 Real.pi) t := fun t ht ↦
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hγ_deriv t ht)).sub_const (Real.pi / 6)).const_mul (2 * Real.sqrt 2)
  have hden_pos : ∀ t ∈ Icc 0 Real.pi, 0 < U t ^ 2 + W t ^ 2 := fun t ht ↦ by
    by_contra! hle
    have hu0 : U t = 0 := by nlinarith only [hle, sq_nonneg (U t), sq_nonneg (W t)]
    have hw0 : W t = 0 := by nlinarith only [hle, sq_nonneg (U t), sq_nonneg (W t)]
    apply hγ_neq t ht; ext
    · have h1 : Real.sqrt 3 * (γ t).1 = 1 := by dsimp [U] at hu0; linarith
      rw [criticalPointPos_fst, criticalSlope_def]; field_simp [show Real.sqrt 3 ≠ 0 by positivity]
      linarith
    · have h2 : (γ t).2 - Real.pi / 6 = 0 := (mul_eq_zero.1 hw0).resolve_left (by positivity)
      exact sub_eq_zero.1 h2
  let q_raw : ℝ → ℝ := fun t ↦ (U t * W' t - W t * U' t) / (U t ^ 2 + W t ^ 2)
  let q : ℝ → ℝ := fun t ↦ q_raw (projIcc 0 Real.pi Real.pi_pos.le t)
  have hproj_mem : ∀ t : ℝ, (projIcc 0 Real.pi Real.pi_pos.le t : ℝ) ∈ Icc 0 Real.pi :=
    fun t ↦ (projIcc 0 Real.pi Real.pi_pos.le t).2
  have hq_cont : Continuous q := by
    have hγp : Continuous fun t ↦ γ (projIcc 0 Real.pi Real.pi_pos.le t) :=
      hγ_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc) hproj_mem
    have hUp : Continuous fun t ↦ U (projIcc 0 Real.pi Real.pi_pos.le t) :=
      (continuous_const.mul (continuous_fst.comp hγp)).sub continuous_const
    have hWp : Continuous fun t ↦ W (projIcc 0 Real.pi Real.pi_pos.le t) :=
      continuous_const.mul ((continuous_snd.comp hγp).sub continuous_const)
    have hU'p : Continuous fun t ↦ U' (projIcc 0 Real.pi Real.pi_pos.le t) :=
      continuous_const.mul (continuous_fst.comp (contDiff_desingularizedVec.continuous.comp hγp))
    have hW'p : Continuous fun t ↦ W' (projIcc 0 Real.pi Real.pi_pos.le t) :=
      continuous_const.mul (continuous_snd.comp (contDiff_desingularizedVec.continuous.comp hγp))
    exact Continuous.div ((hUp.mul hW'p).sub (hWp.mul hU'p)) ((hUp.pow 2).add (hWp.pow 2))
      fun t ↦ (hden_pos _ (hproj_mem t)).ne'
  let ψ : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, q τ
  have hψ_deriv_all : ∀ t, HasDerivAt ψ (q t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hq_cont.intervalIntegrable 0 t)
      hq_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hq_cont.continuousAt
  have hq_ge_one : ∀ t ∈ Icc 0 Real.pi, 1 ≤ q t := fun t ht ↦ by
    have hp : (projIcc 0 Real.pi Real.pi_pos.le t : ℝ) = t :=
      congr_arg Subtype.val (projIcc_of_mem Real.pi_pos.le ht)
    change 1 ≤ q_raw (projIcc 0 Real.pi Real.pi_pos.le t)
    rw [hp]
    exact hang (γ t) (hγ_ball t ht) (hγ_neq t ht)
  have hψ_deriv : ∀ t ∈ Icc 0 Real.pi,
      HasDerivWithinAt ψ (q_raw t) (Icc 0 Real.pi) t := fun t ht ↦ by
    have hp : (projIcc 0 Real.pi Real.pi_pos.le t : ℝ) = t :=
      congr_arg Subtype.val (projIcc_of_mem Real.pi_pos.le ht)
    simpa [q, hp] using (hψ_deriv_all t).hasDerivWithinAt
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ_pi : Real.pi ≤ ψ Real.pi := by
    have h1 : Real.pi = ∫ _ in (0 : ℝ)..Real.pi, (1 : ℝ) := by simp
    nth_rw 1 [h1]
    exact intervalIntegral.integral_mono_on Real.pi_pos.le
      (continuous_const.intervalIntegrable 0 Real.pi)
      (hq_cont.intervalIntegrable 0 Real.pi) fun t ht ↦ hq_ge_one t ht
  have hψ_strictMono : StrictMonoOn ψ (Icc 0 Real.pi) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi)
      (continuous_iff_continuousAt.2 fun t ↦ (hψ_deriv_all t).continuousAt).continuousOn
      fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [(hψ_deriv_all t).deriv]
        exact lt_of_lt_of_le zero_lt_one (hq_ge_one t (Ioo_subset_Icc_self ht))
  let A : ℝ → ℝ := fun t ↦ U t * Real.sin (ψ t) - W t * Real.cos (ψ t)
  let B : ℝ → ℝ := fun t ↦ U t * Real.cos (ψ t) + W t * Real.sin (ψ t)
  have hQ_zero : ∀ t ∈ Icc 0 Real.pi,
      HasDerivWithinAt (fun τ ↦ A τ ^ 2 / (U τ ^ 2 + W τ ^ 2)) 0 (Icc 0 Real.pi) t := fun t ht ↦ by
    have hsin : HasDerivWithinAt (fun τ ↦ Real.sin (ψ τ)) (Real.cos (ψ t) * q_raw t)
        (Icc 0 Real.pi) t := (Real.hasDerivAt_sin (ψ t)).comp_hasDerivWithinAt t (hψ_deriv t ht)
    have hcos : HasDerivWithinAt (fun τ ↦ Real.cos (ψ τ)) (-Real.sin (ψ t) * q_raw t)
        (Icc 0 Real.pi) t := (Real.hasDerivAt_cos (ψ t)).comp_hasDerivWithinAt t (hψ_deriv t ht)
    have hA : HasDerivWithinAt A
        ((U' t * Real.sin (ψ t) + U t * (Real.cos (ψ t) * q_raw t)) -
          (W' t * Real.cos (ψ t) + W t * (-Real.sin (ψ t) * q_raw t))) (Icc 0 Real.pi) t :=
      ((hU_deriv t ht).mul hsin).sub ((hW_deriv t ht).mul hcos)
    have hD : HasDerivWithinAt (fun τ ↦ U τ ^ 2 + W τ ^ 2)
        (2 * U t * U' t + 2 * W t * W' t) (Icc 0 Real.pi) t :=
      (((hU_deriv t ht).pow 2).add ((hW_deriv t ht).pow 2)).congr_deriv (by ring)
    have hdiv := ((hA.fun_pow 2).div hD (hden_pos t ht).ne')
    refine hdiv.congr_deriv ?_
    have hden_ne : U t ^ 2 + W t ^ 2 ≠ 0 := (hden_pos t ht).ne'
    dsimp only [A, q_raw]
    field_simp [hden_ne]; ring
  have hA_zero : ∀ t ∈ Icc 0 Real.pi, A t = 0 := fun t ht ↦ by
    have hU_cont : ContinuousOn U (Icc 0 Real.pi) :=
      (continuousOn_const.mul (continuous_fst.comp_continuousOn hγ_cont)).sub continuousOn_const
    have hW_cont : ContinuousOn W (Icc 0 Real.pi) :=
      continuousOn_const.mul ((continuous_snd.comp_continuousOn hγ_cont).sub continuousOn_const)
    have hψ_cont : ContinuousOn ψ (Icc 0 Real.pi) :=
      (continuous_iff_continuousAt.2 fun τ ↦ (hψ_deriv_all τ).continuousAt).continuousOn
    have hA_cont : ContinuousOn A (Icc 0 Real.pi) :=
      (hU_cont.mul (Real.continuous_sin.continuousOn.comp hψ_cont (mapsTo_univ _ _))).sub
        (hW_cont.mul (Real.continuous_cos.continuousOn.comp hψ_cont (mapsTo_univ _ _)))
    have hcont : ContinuousOn (fun τ ↦ A τ ^ 2 / (U τ ^ 2 + W τ ^ 2)) (Icc 0 Real.pi) :=
      (hA_cont.pow 2).div ((hU_cont.pow 2).add (hW_cont.pow 2)) fun τ hτ ↦ (hden_pos τ hτ).ne'
    have hmono : MonotoneOn (fun τ ↦ A τ ^ 2 / (U τ ^ 2 + W τ ^ 2)) (Icc 0 Real.pi) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi) hcont
        (fun τ hτ ↦ (hQ_zero τ (interior_subset hτ)).differentiableWithinAt.mono interior_subset)
        (fun τ hτ ↦ by
          rw [interior_Icc] at hτ
          rw [((hQ_zero τ (Ioo_subset_Icc_self hτ)).hasDerivAt
            (Icc_mem_nhds hτ.1 hτ.2)).deriv])
    have hanti : AntitoneOn (fun τ ↦ A τ ^ 2 / (U τ ^ 2 + W τ ^ 2)) (Icc 0 Real.pi) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 Real.pi) hcont
        (fun τ hτ ↦ (hQ_zero τ (interior_subset hτ)).differentiableWithinAt.mono interior_subset)
        (fun τ hτ ↦ by
          rw [interior_Icc] at hτ
          rw [((hQ_zero τ (Ioo_subset_Icc_self hτ)).hasDerivAt
            (Icc_mem_nhds hτ.1 hτ.2)).deriv])
    have h0_val : A 0 ^ 2 / (U 0 ^ 2 + W 0 ^ 2) = 0 := by simp [A, hψ0, W, hθ0]
    have h_le : A t ^ 2 / (U t ^ 2 + W t ^ 2) ≤ A 0 ^ 2 / (U 0 ^ 2 + W 0 ^ 2) :=
      hanti ⟨le_rfl, Real.pi_pos.le⟩ ht ht.1
    have h_ge : A 0 ^ 2 / (U 0 ^ 2 + W 0 ^ 2) ≤ A t ^ 2 / (U t ^ 2 + W t ^ 2) :=
      hmono ⟨le_rfl, Real.pi_pos.le⟩ ht ht.1
    rw [h0_val] at h_le h_ge
    have hsq0 := (div_eq_zero_iff.1 (le_antisymm h_le h_ge)).resolve_right (hden_pos t ht).ne'
    exact sq_eq_zero_iff.1 hsq0
  have hB_sq : ∀ t ∈ Icc 0 Real.pi, B t ^ 2 = U t ^ 2 + W t ^ 2 := fun t ht ↦ by
    have hA0 := hA_zero t ht
    have halg : A t ^ 2 + B t ^ 2 = U t ^ 2 + W t ^ 2 := by
      dsimp only [A, B]
      rw [← mul_one (U t ^ 2 + W t ^ 2), ← Real.sin_sq_add_cos_sq (ψ t)]; ring
    rw [hA0, zero_pow two_ne_zero, zero_add] at halg
    exact halg
  have hU0_pos : 0 < U 0 := by
    dsimp only [U]
    have hc : Real.sqrt 3 * criticalSlope = 1 := by
      rw [criticalSlope_def, mul_one_div_cancel (by positivity)]
    nlinarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)]
  have hB0_pos : 0 < B 0 := by simpa [B, hψ0, W, hθ0] using hU0_pos
  have hB_cont : ContinuousOn B (Icc 0 Real.pi) := by
    have hU_cont : ContinuousOn U (Icc 0 Real.pi) :=
      (continuousOn_const.mul (continuous_fst.comp_continuousOn hγ_cont)).sub continuousOn_const
    have hW_cont : ContinuousOn W (Icc 0 Real.pi) :=
      continuousOn_const.mul ((continuous_snd.comp_continuousOn hγ_cont).sub continuousOn_const)
    have hψ_cont : ContinuousOn ψ (Icc 0 Real.pi) :=
      (continuous_iff_continuousAt.2 fun τ ↦ (hψ_deriv_all τ).continuousAt).continuousOn
    exact (hU_cont.mul (Real.continuous_cos.continuousOn.comp hψ_cont (mapsTo_univ _ _))).add
      (hW_cont.mul (Real.continuous_sin.continuousOn.comp hψ_cont (mapsTo_univ _ _)))
  have hB_pos : ∀ t ∈ Icc 0 Real.pi, 0 < B t := fun t ht ↦ by
    by_contra! hle
    obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' ht.1
      (hB_cont.mono (Icc_subset_Icc_right ht.2)) ⟨hle, hB0_pos.le⟩
    have hc_Icc : c ∈ Icc 0 Real.pi := ⟨hc_mem.1, hc_mem.2.trans ht.2⟩
    have hsq := hB_sq c hc_Icc
    rw [hc_eq, zero_pow two_ne_zero] at hsq
    linarith [hden_pos c hc_Icc]
  have hUW_polar : ∀ t ∈ Icc 0 Real.pi,
      U t = B t * Real.cos (ψ t) ∧ W t = B t * Real.sin (ψ t) := fun t ht ↦ by
    have hA0 := hA_zero t ht
    have halgU : U t = B t * Real.cos (ψ t) + A t * Real.sin (ψ t) := by
      nth_rw 1 [← mul_one (U t), ← Real.sin_sq_add_cos_sq (ψ t)]
      dsimp only [A, B]; ring
    have halgW : W t = B t * Real.sin (ψ t) - A t * Real.cos (ψ t) := by
      nth_rw 1 [← mul_one (W t), ← Real.sin_sq_add_cos_sq (ψ t)]
      dsimp only [A, B]; ring
    rw [hA0, zero_mul, add_zero] at halgU
    rw [hA0, zero_mul, sub_zero] at halgW
    exact ⟨halgU, halgW⟩
  obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Icc Real.pi_pos.le
    (continuous_iff_continuousAt.2 fun t ↦ (hψ_deriv_all t).continuousAt).continuousOn
    (show Real.pi ∈ Icc (ψ 0) (ψ Real.pi) from ⟨by linarith [hψ0, Real.pi_pos], hψ_pi⟩)
  have ht₁_pos : 0 < t₁ := by
    rcases eq_or_lt_of_le ht₁_mem.1 with h0 | hpos
    · exfalso; rw [← h0, hψ0] at ht₁_eq; linarith [Real.pi_pos]
    · exact hpos
  have ht₁_Ioc : t₁ ∈ Ioc 0 Real.pi := ⟨ht₁_pos, ht₁_mem.2⟩
  obtain ⟨hU1, hW1⟩ := hUW_polar t₁ ht₁_mem
  rw [ht₁_eq, Real.sin_pi, mul_zero] at hW1
  rw [ht₁_eq, Real.cos_pi, mul_neg_one] at hU1
  have hθ1 : (γ t₁).2 = Real.pi / 6 := by
    have : (γ t₁).2 - Real.pi / 6 = 0 := (mul_eq_zero.1 hW1).resolve_left (by positivity)
    linarith
  have hx1 : (γ t₁).1 < criticalSlope := by
    have hU1_neg : U t₁ < 0 := hU1 ▸ neg_lt_zero.2 (hB_pos t₁ ht₁_mem)
    dsimp only [U] at hU1_neg
    rw [criticalSlope_def, lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    linarith [mul_comm (γ t₁).1 (Real.sqrt 3)]
  refine ⟨t₁, ht₁_Ioc, hθ1, hx1, fun t ht ↦ ?_⟩
  have ht_mem : t ∈ Icc 0 Real.pi := ⟨ht.1.le, ht.2.le.trans ht₁_mem.2⟩
  have hψ_Ioo : ψ t ∈ Ioo 0 Real.pi := by
    refine ⟨?_, ?_⟩
    · rw [← hψ0]; exact hψ_strictMono ⟨le_rfl, Real.pi_pos.le⟩ ht_mem ht.1
    · rw [← ht₁_eq]; exact hψ_strictMono ht_mem ht₁_mem ht.2
  have hW_pos : 0 < W t := by
    rw [(hUW_polar t ht_mem).2]
    exact mul_pos (hB_pos t ht_mem) (Real.sin_pos_of_pos_of_lt_pi hψ_Ioo.1 hψ_Ioo.2)
  have hv_pos : 0 < (γ t).2 - Real.pi / 6 :=
    (mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < 2 * Real.sqrt 2)).1 hW_pos
  linarith

/-- In every neighborhood of `P₁ = (1 / √3, π / 6)`, there exist trajectories of `desingularizedVec`
that cross `θ = π / 6` at two points `x₁ < 1 / √3 < x₂` while staying strictly in
`θ ∈ (π / 6, π / 2)` between crossings. -/
theorem exists_two_crossings_pi_div_six_desingularized :
    ∀ δ > 0, ∃ t₁ > 0, ∃ γ : ℝ → ℝ × ℝ,
      (∀ t ∈ Icc 0 t₁, γ t ∈ ball criticalPointPos δ ∧ 0 < (γ t).1 ∧
        HasDerivWithinAt γ (desingularizedVec (γ t)) (Icc 0 t₁) t) ∧
      (γ 0).2 = Real.pi / 6 ∧ criticalSlope < (γ 0).1 ∧
      (γ t₁).2 = Real.pi / 6 ∧ (γ t₁).1 < criticalSlope ∧
      ∀ t ∈ Ioo 0 t₁, (γ t).2 ∈ Ioo (Real.pi / 6) (Real.pi / 2) := by
  intro δ hδ
  obtain ⟨a₀, ha₀, _, _, ha₀_δ, _, ha₀_strip, hang, x₀, hx₀_gt, _, γ, hγ0, hγ_pt⟩ :=
    exists_desingularized_traj_near_P1 δ hδ
  obtain ⟨t₁, ht₁_Ioc, hθ1, hx1, habove⟩ := polar_winding_crosses_pi
    (fun t ht ↦ (hγ_pt t ht).1) (fun t ht ↦ (hγ_pt t ht).2.1) (fun t ht ↦ (hγ_pt t ht).2.2)
    hang (by simp [hγ0, hx₀_gt]) (by simp [hγ0])
  have hsub : Icc 0 t₁ ⊆ Icc 0 Real.pi := Icc_subset_Icc_right ht₁_Ioc.2
  refine ⟨t₁, ht₁_Ioc.1, γ, fun t ht ↦ ?_, by simp [hγ0], by simp [hγ0, hx₀_gt], hθ1, hx1,
    fun t ht ↦ ⟨habove t ht, ?_⟩⟩
  · have hmem_a₀ := (hγ_pt t (hsub ht)).1
    have hdist_x : |(γ t).1 - criticalSlope| ≤ a₀ := by
      rw [mem_closedBall, Prod.dist_eq, Real.dist_eq] at hmem_a₀
      exact (le_max_left _ _).trans hmem_a₀
    have ha₀_x : a₀ ≤ criticalSlope / 2 := by
      linarith only [ha₀_strip, min_le_left criticalSlope (Real.pi / 6)]
    have hx_pos : 0 < (γ t).1 := by linarith only [(abs_le.1 hdist_x).1, ha₀_x, criticalSlope_pos]
    exact ⟨closedBall_subset_ball ha₀_δ hmem_a₀, hx_pos, (hγ_pt t (hsub ht)).2.2.mono hsub⟩
  · have hmem_a₀ := (hγ_pt t (hsub (Ioo_subset_Icc_self ht))).1
    have hdist_θ : |(γ t).2 - Real.pi / 6| ≤ a₀ := by
      rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hmem_a₀
      exact (le_max_right _ _).trans hmem_a₀
    have ha₀_θ : a₀ ≤ Real.pi / 12 := by
      linarith only [ha₀_strip, min_le_right criticalSlope (Real.pi / 6)]
    linarith only [(abs_le.1 hdist_θ).2, ha₀_θ, Real.pi_pos]

/-- In every neighborhood of `P₁ = (1 / √3, π / 6)`, there exist phase-plane trajectories `α`
of `phasePlaneVec` on `(0, S)` whose continuous extensions to `[0, S]` meet `θ = π / 6` at two
distinct abscissae `0 < x₁ < 1 / √3 < x₂` and stay strictly in `θ ∈ (π / 6, π / 2)` for
`s ∈ (0, S)` (repairing the Section 2 remark that orbits near `P₁` meet `θ = 0` twice). -/
theorem exists_two_crossings_pi_div_six_phasePlane :
    ∀ δ > 0, ∃ S > 0, ∃ α : ℝ → ℝ × ℝ, ∃ x₁ x₂ : ℝ,
      0 < x₁ ∧ x₁ < criticalSlope ∧ criticalSlope < x₂ ∧
      ContinuousOn α (Icc 0 S) ∧
      IsPhasePlaneSolOn (Ioo 0 S) α ∧
      (∀ s ∈ Icc 0 S, α s ∈ ball criticalPointPos δ) ∧
      (∀ s ∈ Ioo 0 S, (α s).2 ∈ Ioo (Real.pi / 6) (Real.pi / 2)) ∧
      α 0 = (x₁, Real.pi / 6) ∧ α S = (x₂, Real.pi / 6) ∧
      Tendsto α (𝓝[>] 0) (𝓝 (x₁, Real.pi / 6)) ∧
      Tendsto α (𝓝[<] S) (𝓝 (x₂, Real.pi / 6)) := by
  intro δ hδ
  obtain ⟨t₁, ht₁, γ, hγ_pt, hθ0, hx0, hθ1, hx1, hθ_Ioo⟩ :=
    exists_two_crossings_pi_div_six_desingularized δ hδ
  have hγ_cont : ContinuousOn γ (Icc 0 t₁) := fun t ht ↦ (hγ_pt t ht).2.2.continuousWithinAt
  have hγ_cd1 : ContDiffOn ℝ 1 γ (Ioo 0 t₁) := by
    rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
    refine ⟨fun t ht ↦ ((hγ_pt t (Ioo_subset_Icc_self ht)).2.2.differentiableWithinAt).mono
      Ioo_subset_Icc_self, ?_⟩
    have hcont : ContinuousOn (fun t ↦ desingularizedVec (γ t)) (Ioo 0 t₁) :=
      contDiff_desingularizedVec.continuous.comp_continuousOn
        (hγ_cont.mono Ioo_subset_Icc_self)
    refine hcont.congr fun t ht ↦ ?_
    have hd := (hγ_pt t (Ioo_subset_Icc_self ht)).2.2.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    rw [derivWithin_of_isOpen isOpen_Ioo ht, hd.deriv]
  let μ_raw : ℝ → ℝ := fun t ↦ -2 * (γ t).1 * (2 * Real.cos (2 * (γ t).2) - 1)
  let μ : ℝ → ℝ := fun t ↦ μ_raw (projIcc 0 t₁ ht₁.le t)
  have hμ_cont : Continuous μ := by
    have hγp : Continuous fun t ↦ γ (projIcc 0 t₁ ht₁.le t) :=
      hγ_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        fun t ↦ (projIcc 0 t₁ ht₁.le t).2
    exact (continuous_const.mul (continuous_fst.comp hγp)).mul
      ((continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul (continuous_snd.comp hγp)))).sub continuous_const)
  have hμ_pos_Ioo : ∀ t ∈ Ioo 0 t₁, 0 < μ t := fun t ht ↦ by
    have hp : (projIcc 0 t₁ ht₁.le t : ℝ) = t :=
      congr_arg Subtype.val (projIcc_of_mem ht₁.le (Ioo_subset_Icc_self ht))
    change 0 < μ_raw (projIcc 0 t₁ ht₁.le t)
    rw [hp]
    have hcos_lt : Real.cos (2 * (γ t).2) < 1 / 2 := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos
        ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
        ⟨by linarith only [(hθ_Ioo t ht).1, Real.pi_pos], by linarith only [(hθ_Ioo t ht).2]⟩
        (by linarith only [(hθ_Ioo t ht).1])
    have hx_pos := (hγ_pt t (Ioo_subset_Icc_self ht)).2.1
    dsimp only [μ_raw]
    nlinarith only [hcos_lt, hx_pos]
  have hμ_nonneg : ∀ t : ℝ, 0 ≤ μ t := fun t ↦ by
    set u : ℝ := (projIcc 0 t₁ ht₁.le t : ℝ)
    have hu_mem : u ∈ Icc 0 t₁ := (projIcc 0 t₁ ht₁.le t).2
    change 0 ≤ μ_raw u
    rcases eq_or_lt_of_le hu_mem.1 with h0 | hpos
    · have h2 : 2 * (γ u).2 = Real.pi / 3 := by rw [← h0, hθ0]; ring
      simp [μ_raw, h2, Real.cos_pi_div_three]
    · rcases eq_or_lt_of_le hu_mem.2 with h1 | hlt
      · have h2 : 2 * (γ u).2 = Real.pi / 3 := by rw [h1, hθ1]; ring
        simp [μ_raw, h2, Real.cos_pi_div_three]
      · simpa [μ, u, projIcc_of_mem ht₁.le hu_mem] using (hμ_pos_Ioo u ⟨hpos, hlt⟩).le
  set S : ℝ := ∫ τ in (0 : ℝ)..t₁, μ τ
  have hS_pos : 0 < S :=
    intervalIntegral.integral_pos ht₁ hμ_cont.continuousOn (fun τ _ ↦ hμ_nonneg τ)
      ⟨t₁ / 2, ⟨(half_pos ht₁).le, (half_lt_self ht₁).le⟩, hμ_pos_Ioo (t₁ / 2)
        ⟨half_pos ht₁, half_lt_self ht₁⟩⟩
  let s_map : ℝ → ℝ := fun t ↦
    (S - ∫ τ in (0 : ℝ)..(projIcc 0 t₁ ht₁.le t : ℝ), μ τ) -
      (t - (projIcc 0 t₁ ht₁.le t : ℝ))
  have hs_le0 : ∀ t ≤ 0, s_map t = S - t := fun t ht ↦ by
    have hp : (projIcc 0 t₁ ht₁.le t : ℝ) = 0 :=
      congr_arg Subtype.val (projIcc_of_le_left ht₁.le ht)
    simp [s_map, hp]
  have hs_Icc : ∀ t ∈ Icc 0 t₁, s_map t = S - ∫ τ in (0 : ℝ)..t, μ τ := fun t ht ↦ by
    have hp : (projIcc 0 t₁ ht₁.le t : ℝ) = t :=
      congr_arg Subtype.val (projIcc_of_mem ht₁.le ht)
    simp [s_map, hp]
  have hs_ge1 : ∀ t ≥ t₁, s_map t = t₁ - t := fun t ht ↦ by
    have hp : (projIcc 0 t₁ ht₁.le t : ℝ) = t₁ :=
      congr_arg Subtype.val (projIcc_of_right_le ht₁.le ht)
    simp [s_map, hp, S]
  have hs_zero : s_map 0 = S := by simp [hs_Icc 0 ⟨le_rfl, ht₁.le⟩]
  have hs_t1 : s_map t₁ = 0 := by simp [hs_ge1 t₁ le_rfl]
  have hs_cont : Continuous s_map := by
    have hproj : Continuous fun t : ℝ ↦ (projIcc 0 t₁ ht₁.le t : ℝ) :=
      continuous_subtype_val.comp continuous_projIcc
    have hint : Continuous fun u : ℝ ↦ ∫ τ in (0 : ℝ)..u, μ τ :=
      (intervalIntegral.differentiable_integral_of_continuous hμ_cont).continuous
    exact (continuous_const.sub (hint.comp hproj)).sub (continuous_id.sub hproj)
  have hs_Icc_strict : ∀ a b, a ∈ Icc 0 t₁ → b ∈ Icc 0 t₁ → a < b → s_map b < s_map a :=
    fun a b ha hb hab ↦ by
      rw [hs_Icc a ha, hs_Icc b hb]
      have hsplit : (∫ τ in (0 : ℝ)..a, μ τ) + ∫ τ in a..b, μ τ = ∫ τ in (0 : ℝ)..b, μ τ :=
        intervalIntegral.integral_add_adjacent_intervals
          (hμ_cont.intervalIntegrable 0 a) (hμ_cont.intervalIntegrable a b)
      have hpos : 0 < ∫ τ in a..b, μ τ :=
        intervalIntegral.integral_pos hab hμ_cont.continuousOn (fun τ _ ↦ hμ_nonneg τ)
          ⟨(a + b) / 2, ⟨by linarith, by linarith⟩,
            hμ_pos_Ioo ((a + b) / 2) ⟨by linarith [ha.1], by linarith [hb.2]⟩⟩
      linarith
  have hs_strictAnti : StrictAnti s_map := fun a b hab ↦ by
    rcases le_total a 0 with ha0 | ha0
    · rcases le_total b 0 with hb0 | hb0
      · rw [hs_le0 a ha0, hs_le0 b hb0]; linarith
      · have hsa : S ≤ s_map a := by rw [hs_le0 a ha0]; linarith
        rcases le_total b t₁ with hb1 | hb1
        · rcases eq_or_lt_of_le hb0 with rfl | hb_pos
          · rw [hs_zero, hs_le0 a ha0]; linarith
          · exact (hs_Icc_strict 0 b ⟨le_rfl, ht₁.le⟩ ⟨hb0, hb1⟩ hb_pos).trans_le
              (hs_zero ▸ hsa)
        · have hsb : s_map b ≤ 0 := by rw [hs_ge1 b hb1]; linarith
          linarith [hS_pos]
    · rcases le_total a t₁ with ha1 | ha1
      · rcases le_total b t₁ with hb1 | hb1
        · exact hs_Icc_strict a b ⟨ha0, ha1⟩ ⟨ha0.trans hab.le, hb1⟩ hab
        · have hsb : s_map b ≤ 0 := by rw [hs_ge1 b hb1]; linarith
          rcases eq_or_lt_of_le ha1 with rfl | ha_lt
          · rw [hs_t1, hs_ge1 b hb1]; linarith
          · exact hsb.trans_lt (hs_t1 ▸ hs_Icc_strict a t₁ ⟨ha0, ha1⟩ ⟨ht₁.le, le_rfl⟩ ha_lt)
      · rw [hs_ge1 a ha1, hs_ge1 b (ha1.trans hab.le)]; linarith
  have hs_surj : Function.Surjective s_map := fun y ↦ by
    rcases le_total S y with hyS | hyS
    · exact ⟨S - y, by rw [hs_le0 (S - y) (by linarith)]; ring⟩
    · rcases le_total y 0 with hy0 | hy0
      · exact ⟨t₁ - y, by rw [hs_ge1 (t₁ - y) (by linarith)]; ring⟩
      · exact (intermediate_value_Icc' ht₁.le hs_cont.continuousOn
          (show y ∈ Icc (s_map t₁) (s_map 0) by rw [hs_t1, hs_zero]; exact ⟨hy0, hyS⟩)).imp
          fun t ht ↦ ht.2
  let τ : ℝ → ℝ := Function.invFun s_map
  have hs_τ : ∀ s : ℝ, s_map (τ s) = s := fun s ↦ Function.invFun_eq (hs_surj s)
  have hτ_s : ∀ t : ℝ, τ (s_map t) = t := fun t ↦ hs_strictAnti.injective (hs_τ _)
  have hτ_strictAnti : StrictAnti τ := fun s₁ s₂ hlt ↦ by
    by_contra! hle
    linarith [hs_strictAnti.antitone hle, hs_τ s₁, hs_τ s₂]
  have hτ_cont : Continuous τ := by
    rw [Metric.continuous_iff]; intro s₀ ε hε
    set s₁ := s_map (τ s₀ + ε)
    set s₂ := s_map (τ s₀ - ε)
    have hs₁ : s₁ < s₀ := by
      calc s₁ < s_map (τ s₀) := hs_strictAnti (by linarith)
        _ = s₀ := hs_τ s₀
    have hs₂ : s₀ < s₂ := by
      calc s₀ = s_map (τ s₀) := (hs_τ s₀).symm
        _ < s₂ := hs_strictAnti (by linarith)
    refine ⟨min (s₀ - s₁) (s₂ - s₀), lt_min (by linarith) (by linarith), fun s hs ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hs ⊢
    have hlt1 : s₁ < s := by linarith [min_le_left (s₀ - s₁) (s₂ - s₀)]
    have hlt2 : s < s₂ := by linarith [min_le_right (s₀ - s₁) (s₂ - s₀)]
    have h1 := hτ_strictAnti hlt1; rw [hτ_s] at h1
    have h2 := hτ_strictAnti hlt2; rw [hτ_s] at h2
    exact ⟨by linarith, by linarith⟩
  have hτ_zero : τ 0 = t₁ := by nth_rw 1 [← hs_t1]; exact hτ_s t₁
  have hτ_S : τ S = 0 := by nth_rw 1 [← hs_zero]; exact hτ_s 0
  have hτ_Ioo : MapsTo τ (Ioo 0 S) (Ioo 0 t₁) := fun s hs ↦
    ⟨hτ_S ▸ hτ_strictAnti hs.2, hτ_zero ▸ hτ_strictAnti hs.1⟩
  have hτ_Icc : MapsTo τ (Icc 0 S) (Icc 0 t₁) := fun s hs ↦
    ⟨hτ_S ▸ hτ_strictAnti.antitone hs.2, hτ_zero ▸ hτ_strictAnti.antitone hs.1⟩
  let α : ℝ → ℝ × ℝ := fun s ↦ γ (τ s)
  have hα_cont_Icc : ContinuousOn α (Icc 0 S) := hγ_cont.comp hτ_cont.continuousOn hτ_Icc
  have hτ_deriv : ∀ s ∈ Ioo 0 S, HasDerivAt τ ((-μ (τ s))⁻¹) s := fun s hs ↦ by
    have ht_Ioo := hτ_Ioo hs
    have hint_d : HasDerivAt (fun u ↦ S - ∫ σ in (0 : ℝ)..u, μ σ) (-μ (τ s)) (τ s) := by
      have hd := intervalIntegral.integral_hasDerivAt_right
        (hμ_cont.intervalIntegrable 0 (τ s))
        hμ_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hμ_cont.continuousAt
      exact ((hasDerivAt_const (τ s) S).sub hd).congr_deriv (zero_sub _)
    have hev_s : s_map =ᶠ[𝓝 (τ s)] fun u ↦ S - ∫ σ in (0 : ℝ)..u, μ σ := by
      filter_upwards [Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2] with u hu
      exact hs_Icc u (Ioo_subset_Icc_self hu)
    have hs_d : HasDerivAt s_map (-μ (τ s)) (τ s) := hint_d.congr_of_eventuallyEq hev_s
    exact hs_d.of_local_left_inverse hτ_cont.continuousAt
      (neg_ne_zero.2 (hμ_pos_Ioo (τ s) ht_Ioo).ne') (Eventually.of_forall hs_τ)
  have hα_deriv : ∀ s ∈ Ioo 0 S, HasDerivAt α (phasePlaneVec (α s)) s := fun s hs ↦ by
    have ht_Ioo := hτ_Ioo hs
    have hγ_d : HasDerivAt γ (desingularizedVec (γ (τ s))) (τ s) :=
      (hγ_pt (τ s) (Ioo_subset_Icc_self ht_Ioo)).2.2.hasDerivAt
        (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2)
    have hcomp := hγ_d.scomp s (hτ_deriv s hs)
    have hdom : γ (τ s) ∈ phasePlaneDomain := by
      refine ⟨(hγ_pt (τ s) (Ioo_subset_Icc_self ht_Ioo)).2.1.ne', fun h0 ↦ ?_⟩
      have hμ_eq : μ (τ s) = -2 * (γ (τ s)).1 * (2 * Real.cos (2 * (γ (τ s)).2) - 1) := by
        have hp : (projIcc 0 t₁ ht₁.le (τ s) : ℝ) = τ s :=
          congr_arg Subtype.val (projIcc_of_mem ht₁.le (Ioo_subset_Icc_self ht_Ioo))
        simp [μ, μ_raw, hp]
      have hμ0 : μ (τ s) = 0 := by rw [hμ_eq, h0, mul_zero]
      exact (hμ_pos_Ioo (τ s) ht_Ioo).ne' hμ0
    have hp : (projIcc 0 t₁ ht₁.le (τ s) : ℝ) = τ s :=
      congr_arg Subtype.val (projIcc_of_mem ht₁.le (Ioo_subset_Icc_self ht_Ioo))
    have hμ_val : -μ (τ s) = 2 * (γ (τ s)).1 * (2 * Real.cos (2 * (γ (τ s)).2) - 1) := by
      change -μ_raw (projIcc 0 t₁ ht₁.le (τ s)) = _
      rw [hp]; dsimp only [μ_raw]; ring
    have hvec_eq : ((-μ (τ s))⁻¹ • desingularizedVec (γ (τ s))) = phasePlaneVec (γ (τ s)) := by
      rw [hμ_val, desingularizedVec_eq_smul_phasePlaneVec hdom, smul_smul,
        inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hdom.1) hdom.2), one_smul]
    exact hvec_eq ▸ hcomp
  have hα_sol : IsPhasePlaneSolOn (Ioo 0 S) α := by
    have hα_dom : ∀ s ∈ Ioo 0 S, α s ∈ phasePlaneDomain := fun s hs ↦ by
      have ht_Ioo := hτ_Ioo hs
      refine ⟨(hγ_pt (τ s) (Ioo_subset_Icc_self ht_Ioo)).2.1.ne', fun h0 ↦ ?_⟩
      have hp : (projIcc 0 t₁ ht₁.le (τ s) : ℝ) = τ s :=
        congr_arg Subtype.val (projIcc_of_mem ht₁.le (Ioo_subset_Icc_self ht_Ioo))
      have hμ_eq : μ (τ s) = -2 * (γ (τ s)).1 * (2 * Real.cos (2 * (γ (τ s)).2) - 1) := by
        change μ_raw (projIcc 0 t₁ ht₁.le (τ s)) = _; rw [hp]
      exact (hμ_pos_Ioo (τ s) ht_Ioo).ne' (by rw [hμ_eq, h0, mul_zero])
    refine ⟨?_, fun s hs ↦ ⟨hα_dom s hs,
      by rw [derivWithin_of_isOpen isOpen_Ioo hs, (hα_deriv s hs).deriv]⟩⟩
    rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
    refine ⟨fun s hs ↦ (hα_deriv s hs).differentiableAt.differentiableWithinAt, ?_⟩
    exact (contDiffOn_phasePlaneVec.continuousOn.comp
      (hα_cont_Icc.mono Ioo_subset_Icc_self) hα_dom).congr fun s hs ↦ by
        rw [derivWithin_of_isOpen isOpen_Ioo hs, (hα_deriv s hs).deriv]; rfl
  have hx₁_pos : 0 < (γ t₁).1 := (hγ_pt t₁ ⟨ht₁.le, le_rfl⟩).2.1
  have hα0_eq : α 0 = ((γ t₁).1, Real.pi / 6) := by
    ext <;> simp [α, hτ_zero, hθ1]
  have hαS_eq : α S = ((γ 0).1, Real.pi / 6) := by
    ext <;> simp [α, hτ_S, hθ0]
  have hlim0 : Tendsto α (𝓝[>] 0) (𝓝 ((γ t₁).1, Real.pi / 6)) := by
    rw [← hα0_eq]
    exact (hα_cont_Icc 0 ⟨le_rfl, hS_pos.le⟩).tendsto.mono_left
      (le_of_eq_of_le (nhdsWithin_Ioo_eq_nhdsGT hS_pos).symm
        (nhdsWithin_mono 0 Ioo_subset_Icc_self))
  have hlimS : Tendsto α (𝓝[<] S) (𝓝 ((γ 0).1, Real.pi / 6)) := by
    rw [← hαS_eq]
    exact (hα_cont_Icc S ⟨hS_pos.le, le_rfl⟩).tendsto.mono_left
      (le_of_eq_of_le (nhdsWithin_Ioo_eq_nhdsLT hS_pos).symm
        (nhdsWithin_mono S Ioo_subset_Icc_self))
  exact ⟨S, hS_pos, α, (γ t₁).1, (γ 0).1, hx₁_pos, hx1, hx0, hα_cont_Icc, hα_sol,
    fun s hs ↦ (hγ_pt (τ s) (hτ_Icc hs)).1,
    fun s hs ↦ hθ_Ioo (τ s) (hτ_Ioo hs),
    hα0_eq, hαS_eq, hlim0, hlimS⟩

end Papers.arxiv_2605_11641
