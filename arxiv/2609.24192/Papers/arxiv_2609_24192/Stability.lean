module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwang Hak Kim, Velimir Todorovski, Miroslav
   Krstic, "Global Exponential Stabilization of a 3D Nonholonomic Vehicle in Spherical
   Coordinates", arXiv:2609.24192, https://arxiv.org/abs/2609.24192. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24192.Backstepping

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Global Exponential Stabilization, Strict Barrier CLF, and Cartesian Attractivity

This module formalizes Section III-A, Section III-B, and Section IV of `arXiv:2609.24192`:
- Strict CLF verification `thm_lyapunovV_isStrictCLF` for `lyapunovV G` on
  `domainSigma = {ρ ≥ 0} × {|ζ| < π / 2}`.
- Global existence, uniqueness, forward invariance in `domainD`, and exponential stabilization
  `thm_GES_main` (Theorem 1), proving `IsGESFeedback` and `IsStrictCLF`.
- Cartesian exponential attractivity `cor_cartesian_GES` (Corollary 1) for all initial conditions
  `X₀ ∈ ℝ⁵` with `x₀² + y₀² > 0`, together with class-`𝒦ℒ` witness `cartesianDecayBeta`.
- Non-vacuity and Section IV simulation witnesses `simInitState₁`, `simInitState₂`,
  `simInitState₃` in `domainD` with gains `simGains`.

## Main declarations

- `gesOvershootK`: explicit overshoot constant `K ≥ 1` witnessing Theorem 1.
- `thm_lyapunovV_isStrictCLF`: `lyapunovV G` satisfies `IsStrictCLF`.
- `thm_GES_main`: Theorem 1 establishing `IsGESFeedback` and `IsStrictCLF` for
  `(surgeCtrl G, pitchCtrl G, yawTildeCtrl G)` and `lyapunovV G`.
- `cartesianDecayBeta`, `cartesianDecayBeta_isClassKL`: explicit class-`𝒦ℒ` bound for Corollary 1.
- `cor_cartesian_GES`: Corollary 1 establishing Cartesian exponential convergence from every initial
  state with `x₀² + y₀² > 0`.
- `simInitState₁`, `simInitState₂`, `simInitState₃`, `sim_trajectories_GES`: Section IV Figure 2
  initial states in `domainD` and simulation GES instantiation with `simGains`.

## Source correspondence

Corresponds to Section III-A, Section III-B, and Section IV of `CDC2026_Revised_pqr.tex`
(`arXiv:2609.24192`):
- `\label{thm:GES_main}`: `thm_lyapunovV_isStrictCLF`, `thm_GES_main`, `gesOvershootK`.
- `\label{cor:cartesian_GES}`: `cartesianDecayBeta`, `cartesianDecayBeta_isClassKL`,
  `cor_cartesian_GES`.
- `\label{fig:traj}`: `simInitState₁`, `simInitState₂`, `simInitState₃`,
  `sim_trajectories_GES`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ContDiff Real

namespace Papers.arxiv_2609_24192

/-! ## Explicit GES Overshoot Constant and Strict CLF Verification -/

/-- Explicit overshoot constant `K = max 1 √(clfUpperConst G / clfLowerConst G) ≥ 1` for
spherical global exponential stabilization. -/
noncomputable def gesOvershootK (G : ControlGains) : ℝ :=
  max 1 (Real.sqrt (clfUpperConst G / clfLowerConst G))

theorem gesOvershootK_def (G : ControlGains) :
    gesOvershootK G = max 1 (Real.sqrt (clfUpperConst G / clfLowerConst G)) := rfl

theorem one_le_gesOvershootK (G : ControlGains) : 1 ≤ gesOvershootK G :=
  le_max_left _ _

theorem gesOvershootK_pos (G : ControlGains) : 0 < gesOvershootK G :=
  lt_of_lt_of_le zero_lt_one (one_le_gesOvershootK G)

/-- For arbitrary positive control gains `G`, `lyapunovV G` is a strict control Lyapunov function
on `domainSigma` with quadratic class-`𝒦` comparison functions. -/
theorem thm_lyapunovV_isStrictCLF (G : ControlGains) : IsStrictCLF (lyapunovV G) := by
  refine ⟨contDiffOn_lyapunovV G, ?_, fun Θ hΘ hne ↦ ?_⟩
  · refine ⟨fun r ↦ clfLowerConst G * r ^ 2, fun r ↦ clfUpperConst G * r ^ 2,
      (ODE.isClassK_pow two_ne_zero).const_mul (clfLowerConst_pos G),
      (ODE.isClassK_pow two_ne_zero).const_mul (clfUpperConst_pos G),
      fun Θ hΘ' ↦ lyapunovV_quadratic_bounds G hΘ'⟩
  · exact ⟨G.k₁ * normN G (delta Θ) (zeta Θ) * coeffB G (delta Θ) (zeta Θ),
      pitchCtrl G Θ, yawTildeCtrl G Θ, lyapunovV_fderiv_normalized_neg G hΘ hne⟩

/-! ## Barrier Compact Trapping and Global Spherical Solutions -/

private lemma compact_box_in_domainOpenT {rMin M_D : ℝ} :
    let K : Set SphericalState :=
      {Θ | rho Θ ∈ Icc rMin M_D ∧ delta Θ ∈ Icc (-M_D) M_D ∧ gamma Θ ∈ Icc (-M_D) M_D ∧
        zeta Θ ∈ Icc (-Real.arctan M_D) (Real.arctan M_D) ∧ theta Θ ∈ Icc (-M_D) M_D}
    IsCompact K ∧ K ⊆ domainOpenT := by
  intro K
  let box : Set (Fin 5 → ℝ) :=
    Set.pi univ (Fin.cases (Icc rMin M_D) (Fin.cases (Icc (-M_D) M_D)
      (Fin.cases (Icc (-M_D) M_D) (Fin.cases (Icc (-Real.arctan M_D) (Real.arctan M_D))
        (Fin.cases (Icc (-M_D) M_D) fun i ↦ Fin.elim0 i)))))
  have hbox_cpt : IsCompact box := isCompact_univ_pi fun i ↦ by
    fin_cases i <;> exact isCompact_Icc
  let eL : SphericalState ≃L[ℝ] (Fin 5 → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).toContinuousLinearEquiv
  have hK_eq : K = eL.symm '' box := by
    ext Θ
    constructor
    · rintro ⟨h0, h1, h2, h3, h4⟩
      refine ⟨eL Θ, fun i _ ↦ ?_, eL.symm_apply_apply Θ⟩
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
    · rintro ⟨x, hx, rfl⟩
      have h0 : x 0 ∈ Icc rMin M_D := hx 0 (mem_univ _)
      have h1 : x 1 ∈ Icc (-M_D) M_D := hx 1 (mem_univ _)
      have h2 : x 2 ∈ Icc (-M_D) M_D := hx 2 (mem_univ _)
      have h3 : x 3 ∈ Icc (-Real.arctan M_D) (Real.arctan M_D) := hx 3 (mem_univ _)
      have h4 : x 4 ∈ Icc (-M_D) M_D := hx 4 (mem_univ _)
      have hap : ∀ i : Fin 5, (eL.symm x) i = x i := fun _ ↦ rfl
      exact ⟨by simpa only [rho_def, hap] using h0, by simpa only [delta_def, hap] using h1,
        by simpa only [gamma_def, hap] using h2, by simpa only [zeta_def, hap] using h3,
        by simpa only [theta_def, hap] using h4⟩
  refine ⟨hK_eq ▸ hbox_cpt.image eL.symm.continuous, fun Θ hΘ ↦ ?_⟩
  have harc_lt : Real.arctan M_D < π / 2 := Real.arctan_lt_pi_div_two M_D
  exact abs_lt.mpr ⟨lt_of_lt_of_le (neg_lt_neg harc_lt) hΘ.2.2.2.1.1,
    lt_of_le_of_lt hΘ.2.2.2.1.2 harc_lt⟩

private lemma compact_box_in_domainD {rMin M_D : ℝ} (hr : 0 < rMin) :
    let K : Set SphericalState :=
      {Θ | rho Θ ∈ Icc rMin M_D ∧ delta Θ ∈ Icc (-M_D) M_D ∧ gamma Θ ∈ Icc (-M_D) M_D ∧
        zeta Θ ∈ Icc (-Real.arctan M_D) (Real.arctan M_D) ∧ theta Θ ∈ Icc (-M_D) M_D}
    IsCompact K ∧ K ⊆ domainD := by
  intro K
  obtain ⟨hK_cpt, hK_sub⟩ := compact_box_in_domainOpenT (rMin := rMin) (M_D := M_D)
  exact ⟨hK_cpt, fun Θ hΘ ↦ ⟨lt_of_lt_of_le hr hΘ.1.1, hK_sub hΘ⟩⟩

private lemma arctan_abs_le_of_tan_abs_le {ζ M : ℝ} (hζ : |ζ| < π / 2)
    (htan : |Real.tan ζ| ≤ M) :
    ζ ∈ Icc (-Real.arctan M) (Real.arctan M) := by
  have hζ_Ioo : ζ ∈ Ioo (-(π / 2)) (π / 2) := abs_lt.mp hζ
  have harc : Real.arctan (Real.tan ζ) = ζ := Real.arctan_tan hζ_Ioo.1 hζ_Ioo.2
  have hle : Real.tan ζ ≤ M := (abs_le.mp htan).2
  have hge : -M ≤ Real.tan ζ := (abs_le.mp htan).1
  rw [← harc]
  refine ⟨?_, Real.arctan_mono hle⟩
  rw [← Real.arctan_neg]
  exact Real.arctan_mono hge

private lemma metricD_le_sqrt_div_of_lyapunovV_le (G : ControlGains) {Θ : SphericalState}
    (hΘ : Θ ∈ domainSigma) {V₀ : ℝ} (hV : lyapunovV G Θ ≤ V₀) :
    metricD Θ ≤ Real.sqrt (V₀ / clfLowerConst G) := by
  have hlow := (lyapunovV_quadratic_bounds G hΘ).1
  have hc_pos := clfLowerConst_pos G
  have hsq : metricD Θ ^ 2 ≤ V₀ / clfLowerConst G := by
    rw [le_div_iff₀ hc_pos]
    linarith [hlow, hV]
  exact Real.le_sqrt_of_sq_le hsq

private lemma shifted_sol_of_hasDerivWithinAt {v : SphericalState → SphericalState}
    {t₀ : ℝ} {Θ : ℝ → SphericalState}
    (hΘ : ∀ t ∈ Ici t₀, Θ t ∈ domainD ∧
      HasDerivWithinAt Θ (v (Θ t)) (Ici t₀) t) :
    ∀ τ ∈ Ici (0 : ℝ), Θ (t₀ + τ) ∈ domainD ∧
      HasDerivWithinAt (fun r ↦ Θ (t₀ + r)) (v (Θ (t₀ + τ))) (Ici 0) τ := by
  intro τ hτ
  have ht_mem : t₀ + τ ∈ Ici t₀ := by change t₀ ≤ t₀ + τ; linarith [show (0 : ℝ) ≤ τ from hτ]
  refine ⟨(hΘ (t₀ + τ) ht_mem).1, ?_⟩
  have hshift : HasDerivAt (fun s : ℝ ↦ t₀ + s) 1 τ := (hasDerivAt_id' τ).const_add t₀
  have hmaps : MapsTo (fun s : ℝ ↦ t₀ + s) (Ici 0) (Ici t₀) := fun s hs ↦ by
    change t₀ ≤ t₀ + s; linarith [show (0 : ℝ) ≤ s from hs]
  have hcomp := ((hΘ (t₀ + τ) ht_mem).2).scomp τ hshift.hasDerivWithinAt hmaps
  simpa only [Function.comp_def, one_smul] using hcomp

private lemma exists_closedLoop_forward_trap (G : ControlGains) {Θ₀ : SphericalState}
    (hΘ₀ : Θ₀ ∈ domainD) :
    ∀ (T : ℝ) (γ : ℝ → SphericalState), 0 < T → γ 0 = Θ₀ →
      (∀ τ ∈ Ico 0 T, γ τ ∈ domainD ∧
        HasDerivWithinAt γ (closedLoopSphericalField G (γ τ)) (Ici 0) τ) →
      ∃ K : Set SphericalState, IsCompact K ∧ K ⊆ domainD ∧ ∀ τ ∈ Ico 0 T, γ τ ∈ K := by
  intro T γ _ hγ0 hγ
  set M_D : ℝ := Real.sqrt (lyapunovV G Θ₀ / clfLowerConst G)
  have hM_D_nn : 0 ≤ M_D := Real.sqrt_nonneg _
  have hV_deriv : ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (fun r ↦ lyapunovV G (γ r))
        (-G.k₁ * rho (γ s) ^ 2 * (1 / Real.cos (zeta (γ s)) + G.k₃ * Real.sin (zeta (γ s)) ^ 2) -
          G.k₁ * G.k₂ * delta (γ s) ^ 2 - G.k₁ * G.k₃ * Real.tan (zeta (γ s)) ^ 2 -
          G.k₄ * errE₁ G (γ s) ^ 2 - G.k₅ * errE₂ G (γ s) ^ 2) (Ico 0 T) s := by
    intro s hs
    have hmem := (hγ s hs).1
    have hd_norm : HasDerivWithinAt γ (closedLoopNormalizedField G (γ s)) (Ico 0 T) s := by
      rw [← closedLoopSphericalField_eq_closedLoopNormalizedField G
        ((mem_domainD_iff.mp hmem).1.ne')]
      exact (hγ s hs).2.mono Ico_subset_Ici_self
    exact lyapunovV_hasDerivWithinAt G (domainD_subset_domainOpenT hmem) hd_norm
  have hV_le : ∀ τ ∈ Ico 0 T, lyapunovV G (γ τ) ≤ lyapunovV G Θ₀ := by
    intro τ hτ
    have hsub : Icc 0 τ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hτ.2⟩
    have hcont : ContinuousOn (fun r ↦ lyapunovV G (γ r)) (Icc 0 τ) := fun s hs ↦
      (hV_deriv s (hsub hs)).continuousWithinAt.mono hsub
    have hdr : ∀ s ∈ Ico 0 τ,
        HasDerivWithinAt (fun r ↦ lyapunovV G (γ r))
          (-G.k₁ * rho (γ s) ^ 2 * (1 / Real.cos (zeta (γ s)) + G.k₃ * Real.sin (zeta (γ s)) ^ 2) -
            G.k₁ * G.k₂ * delta (γ s) ^ 2 - G.k₁ * G.k₃ * Real.tan (zeta (γ s)) ^ 2 -
            G.k₄ * errE₁ G (γ s) ^ 2 - G.k₅ * errE₂ G (γ s) ^ 2) (Ici s) s := by
      intro s hs
      exact (hV_deriv s ⟨hs.1, hs.2.trans hτ.2⟩).mono_of_mem_nhdsWithin <|
        mem_of_superset (inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds (hs.2.trans hτ.2)))
          (fun _ hr ↦ ⟨hs.1.trans hr.1, hr.2⟩)
    have hnp : ∀ s ∈ Ico 0 τ,
        -G.k₁ * rho (γ s) ^ 2 * (1 / Real.cos (zeta (γ s)) + G.k₃ * Real.sin (zeta (γ s)) ^ 2) -
          G.k₁ * G.k₂ * delta (γ s) ^ 2 - G.k₁ * G.k₃ * Real.tan (zeta (γ s)) ^ 2 -
          G.k₄ * errE₁ G (γ s) ^ 2 - G.k₅ * errE₂ G (γ s) ^ 2 ≤ 0 := by
      intro s hs
      have hmem := (hγ s ⟨hs.1, hs.2.trans hτ.2⟩).1
      have hle := lyapunovV_deriv_le G (domainD_subset_domainOpenT hmem)
      have hVnn : 0 ≤ lyapunovV G (γ s) :=
        (mul_nonneg (clfLowerConst_pos G).le (sq_nonneg _)).trans
          (lyapunovV_quadratic_bounds G (domainD_subset_domainSigma hmem)).1
      have hc := decayRateC_pos G
      nlinarith
    have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hcont hdr
      (fun s hs ↦ by simpa only [neg_zero, zero_mul] using hnp s hs) ⟨hτ.1, le_rfl⟩
    simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one, hγ0] using hgr
  have hmetric : ∀ τ ∈ Ico 0 T, metricD (γ τ) ≤ M_D := fun τ hτ ↦
    metricD_le_sqrt_div_of_lyapunovV_le G (domainD_subset_domainSigma (hγ τ hτ).1) (hV_le τ hτ)
  let K₀ : Set SphericalState :=
    {Θ | rho Θ ∈ Icc 0 M_D ∧ delta Θ ∈ Icc (-M_D) M_D ∧ gamma Θ ∈ Icc (-M_D) M_D ∧
      zeta Θ ∈ Icc (-Real.arctan M_D) (Real.arctan M_D) ∧ theta Θ ∈ Icc (-M_D) M_D}
  obtain ⟨hK₀_cpt, hK₀_sub⟩ := compact_box_in_domainOpenT (rMin := 0) (M_D := M_D)
  have hγ_K₀ : ∀ τ ∈ Ico 0 T, γ τ ∈ K₀ := by
    intro τ hτ
    have hm := hmetric τ hτ
    have hmem := mem_domainD_iff.mp (hγ τ hτ).1
    have hρ0 : 0 ≤ rho (γ τ) := hmem.1.le
    have h0 : 0 ≤ |delta (γ τ)| := abs_nonneg _
    have h1 : 0 ≤ |gamma (γ τ)| := abs_nonneg _
    have h2 : 0 ≤ |Real.tan (zeta (γ τ))| := abs_nonneg _
    have h3 : 0 ≤ |theta (γ τ)| := abs_nonneg _
    have hm' : rho (γ τ) + |delta (γ τ)| + |gamma (γ τ)| + |Real.tan (zeta (γ τ))| +
        |theta (γ τ)| ≤ M_D := hm
    refine ⟨⟨hρ0, by linarith⟩, abs_le.mp (by linarith), abs_le.mp (by linarith),
      arctan_abs_le_of_tan_abs_le hmem.2 (by linarith), abs_le.mp (by linarith)⟩
  let gρ : SphericalState → ℝ := fun Θ ↦
    G.k₁ * normN G (delta Θ) (zeta Θ) * coeffB G (delta Θ) (zeta Θ) *
      (Real.sin (theta Θ) * Real.sin (zeta Θ) -
        Real.cos (theta Θ) * Real.cos (zeta Θ) * Real.cos (gamma Θ))
  have hgρ_cont : ContinuousOn gρ K₀ := by
    have hc : ContDiffOn ℝ 0 gρ domainOpenT := by
      have hN := contDiffOn_normN G (n := 0)
      have hB := contDiffOn_coeffB G (n := 0)
      have hsinθ := Real.contDiff_sin.contDiffOn.comp (contDiff_theta (n := 0)).contDiffOn
        (mapsTo_univ _ domainOpenT)
      have hcosθ := Real.contDiff_cos.contDiffOn.comp (contDiff_theta (n := 0)).contDiffOn
        (mapsTo_univ _ domainOpenT)
      have hsinζ := Real.contDiff_sin.contDiffOn.comp (contDiff_zeta (n := 0)).contDiffOn
        (mapsTo_univ _ domainOpenT)
      have hcosζ := Real.contDiff_cos.contDiffOn.comp (contDiff_zeta (n := 0)).contDiffOn
        (mapsTo_univ _ domainOpenT)
      have hcosγ := Real.contDiff_cos.contDiffOn.comp (contDiff_gamma (n := 0)).contDiffOn
        (mapsTo_univ _ domainOpenT)
      exact (((contDiffOn_const.mul hN).mul hB).mul
        ((hsinθ.mul hsinζ).sub ((hcosθ.mul hcosζ).mul hcosγ)))
    exact hc.continuousOn.mono hK₀_sub
  obtain ⟨M₀, hM₀⟩ := hK₀_cpt.exists_bound_of_continuousOn hgρ_cont
  let M_rho : ℝ := max M₀ 0
  have hM_rho_nn : 0 ≤ M_rho := le_max_right _ _
  have hgρ_bd : ∀ Θ ∈ K₀, |gρ Θ| ≤ M_rho := fun Θ hΘ ↦
    (hM₀ Θ hΘ).trans (le_max_left _ _)
  let rMin : ℝ := rho Θ₀ * Real.exp (-M_rho * T)
  have hrMin_pos : 0 < rMin := mul_pos (mem_domainD_iff.mp hΘ₀).1 (Real.exp_pos _)
  have hρ_min : ∀ τ ∈ Ico 0 T, rMin ≤ rho (γ τ) := by
    intro τ hτ
    have hsub : Icc 0 τ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hτ.2⟩
    have hneg_deriv : ∀ s ∈ Ico 0 τ,
        HasDerivWithinAt (fun r ↦ -(rho (γ r) * Real.exp (M_rho * r)))
          (-(rho (γ s) * (gρ (γ s) + M_rho) * Real.exp (M_rho * s))) (Ici s) s := by
      intro s hs
      have hsT : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans hτ.2⟩
      have hmem := (hγ s hsT).1
      have hd_norm : HasDerivWithinAt γ (closedLoopNormalizedField G (γ s)) (Ici 0) s := by
        rw [← closedLoopSphericalField_eq_closedLoopNormalizedField G
          ((mem_domainD_iff.mp hmem).1.ne')]
        exact (hγ s hsT).2
      have hρd' : HasDerivWithinAt (fun r ↦ rho (γ r)) (rho (γ s) * gρ (γ s)) (Ici s) s := by
        have hcoord :=
          (closedLoop_hasDerivWithinAt_coords G (domainD_subset_domainOpenT hmem) hd_norm).1.mono
            (Ici_subset_Ici.mpr hs.1)
        refine hcoord.congr_deriv ?_
        dsimp only [gρ]
        have hcos_pos := cos_zeta_pos_of_mem_domainD hmem
        have hN := (normN_pos G (delta (γ s)) (zeta (γ s))).ne'
        have hB := (coeffB_pos G (delta (γ s)) (zeta (γ s))).ne'
        have hsc : Real.sin (zeta (γ s)) ^ 2 + Real.cos (zeta (γ s)) ^ 2 = 1 :=
          Real.sin_sq_add_cos_sq _
        rw [sin_theta_decomp G (γ s), cos_theta_decomp G (γ s), cos_gamma_decomp G (γ s),
          eta_eq_div_normN, Real.tan_eq_sin_div_cos]
        field_simp [hN, hB, hcos_pos.ne']
        linear_combination (rho (γ s) * G.k₁) * hsc
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (M_rho * r))
          (Real.exp (M_rho * s) * M_rho) s := by
        have hlin : HasDerivAt (fun r : ℝ ↦ M_rho * r) M_rho s := by
          simpa only [mul_one] using (hasDerivAt_id' s).const_mul M_rho
        exact hlin.exp
      have hmul := hρd'.mul hexp.hasDerivWithinAt
      refine hmul.neg.congr_deriv ?_
      ring
    have hneg_cont : ContinuousOn (fun r ↦ -(rho (γ r) * Real.exp (M_rho * r))) (Icc 0 τ) := by
      intro s hs
      have hsT : s ∈ Ico 0 T := hsub hs
      have hρd := hasDerivWithinAt_rho (hγ s hsT).2
      have hcont_exp : ContinuousWithinAt (fun r ↦ Real.exp (M_rho * r)) (Icc 0 τ) s :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousWithinAt
      exact ((hρd.continuousWithinAt.mono (fun _ hr ↦ (hsub hr).1)).mul hcont_exp).neg
    have hneg_nonpos : ∀ s ∈ Ico 0 τ,
        -(rho (γ s) * (gρ (γ s) + M_rho) * Real.exp (M_rho * s)) ≤ 0 := by
      intro s hs
      have hsT : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans hτ.2⟩
      have hρ_pos : 0 < rho (γ s) := (mem_domainD_iff.mp (hγ s hsT).1).1
      have hbd : -M_rho ≤ gρ (γ s) := (abs_le.mp (hgρ_bd (γ s) (hγ_K₀ s hsT))).1
      have hsum_nn : 0 ≤ gρ (γ s) + M_rho := by linarith
      have hexp_pos : 0 < Real.exp (M_rho * s) := Real.exp_pos _
      nlinarith [mul_pos hρ_pos hexp_pos]
    have hgr := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
      hneg_cont hneg_deriv
      (fun s hs ↦ by simpa only [neg_zero, zero_mul] using hneg_nonpos s hs) ⟨hτ.1, le_rfl⟩
    have hgr' : -(rho (γ τ) * Real.exp (M_rho * τ)) ≤ -rho Θ₀ := by
      simpa only [neg_zero, zero_mul, mul_zero, Real.exp_zero, mul_one, hγ0] using hgr
    have hrho_exp : rho Θ₀ ≤ rho (γ τ) * Real.exp (M_rho * τ) := by linarith
    have hexp_le : Real.exp (M_rho * τ) ≤ Real.exp (M_rho * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2.le hM_rho_nn)
    have hmul_le : rho Θ₀ ≤ rho (γ τ) * Real.exp (M_rho * T) :=
      hrho_exp.trans (mul_le_mul_of_nonneg_left hexp_le
        (mem_domainD_iff.mp (hγ τ hτ).1).1.le)
    have hexp_inv : Real.exp (-M_rho * T) = (Real.exp (M_rho * T))⁻¹ := by
      rw [← Real.exp_neg, neg_mul]
    rw [show rMin = rho Θ₀ * Real.exp (-M_rho * T) from rfl, hexp_inv, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    exact hmul_le
  obtain ⟨hK_cpt, hK_sub⟩ := compact_box_in_domainD (rMin := rMin) (M_D := M_D) hrMin_pos
  refine ⟨_, hK_cpt, hK_sub, fun τ hτ ↦ ?_⟩
  have hK₀ := hγ_K₀ τ hτ
  exact ⟨⟨hρ_min τ hτ, hK₀.1.2⟩, hK₀.2⟩

private lemma existsUnique_globalClosedLoop_from_zero (G : ControlGains) {Θ₀ : SphericalState}
    (hΘ₀ : Θ₀ ∈ domainD) :
    ∃ Θ : ℝ → SphericalState,
      Θ 0 = Θ₀ ∧
      (∀ τ ∈ Ici (0 : ℝ), Θ τ ∈ domainD ∧
        HasDerivWithinAt Θ (closedLoopSphericalField G (Θ τ)) (Ici 0) τ) ∧
      ∀ Θ' : ℝ → SphericalState, Θ' 0 = Θ₀ →
        (∀ τ ∈ Ici (0 : ℝ), Θ' τ ∈ domainD ∧
          HasDerivWithinAt Θ' (closedLoopSphericalField G (Θ' τ)) (Ici 0) τ) →
        EqOn Θ' Θ (Ici 0) := by
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, -, -, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_domainD (contDiffOn_closedLoopSphericalField G) hΘ₀
  have hIci_sub : Ici (0 : ℝ) ⊆ J := by
    have hunb : ¬ BddAbove J := fun hbdd ↦ by
      have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
      rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
      have hhalf : ε / 2 ∈ J := hball ⟨by linarith, by linarith⟩
      have hb_pos : 0 < sSup J := lt_of_lt_of_le (half_pos hε) (hlub.1 hhalf)
      have hIco_sub : Ico 0 (sSup J) ⊆ J := fun t ht ↦ by
        obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
        exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
      obtain ⟨K, hK_cpt, hK_sub, hγ_trap⟩ :=
        exists_closedLoop_forward_trap G hΘ₀ (sSup J) γ hb_pos hγ0 fun t ht ↦
          ⟨(hγ_sol t (hIco_sub ht)).1, (hγ_sol t (hIco_sub ht)).2.hasDerivWithinAt⟩
      obtain ⟨t, ht_Ioo, ht_notK⟩ :=
        (Filter.Eventually.and (Ioo_mem_nhdsLT hb_pos) (hescape hbdd K hK_cpt hK_sub)).exists
      exact ht_notK (hγ_trap t ⟨ht_Ioo.1.le, ht_Ioo.2⟩)
    intro t ht
    obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t
    exact hJ_ord.out h0J hs ⟨ht, hts.le⟩
  refine ⟨γ, hγ0, fun t ht ↦ ?_, fun Θ' hΘ'0 hΘ' ↦ ?_⟩
  · have hmem := hIci_sub ht
    exact ⟨(hγ_sol t hmem).1, (hγ_sol t hmem).2.hasDerivWithinAt⟩
  · exact ODE.eqOn_Ici_of_contDiffOn_open isOpen_domainD (contDiffOn_closedLoopSphericalField G) hΘ'
      (fun t ht ↦ ⟨(hγ_sol t (hIci_sub ht)).1, (hγ_sol t (hIci_sub ht)).2.hasDerivWithinAt⟩)
      (hΘ'0.trans hγ0.symm)

/-! ## Theorem 1: Global Exponential Stabilization on $\mathcal{D}$ -/

/-- Global existence and uniqueness from arbitrary initial time `t₀` in `domainD`. -/
theorem existsUnique_closedLoopSpherical (G : ControlGains) (t₀ : ℝ) {Θ₀ : SphericalState}
    (hΘ₀ : Θ₀ ∈ domainD) :
    ∃ Θ : ℝ → SphericalState,
      Θ t₀ = Θ₀ ∧
      (∀ t ∈ Ici t₀, Θ t ∈ domainD ∧
        HasDerivWithinAt Θ (closedLoopSphericalField G (Θ t)) (Ici t₀) t) ∧
      ∀ Θ' : ℝ → SphericalState, Θ' t₀ = Θ₀ →
        (∀ t ∈ Ici t₀, Θ' t ∈ domainD ∧
          HasDerivWithinAt Θ' (closedLoopSphericalField G (Θ' t)) (Ici t₀) t) →
        EqOn Θ' Θ (Ici t₀) := by
  obtain ⟨γ, hγ0, hγ_sol, hγ_uniq⟩ := existsUnique_globalClosedLoop_from_zero G hΘ₀
  let Θ : ℝ → SphericalState := fun t ↦ γ (t - t₀)
  have hΘ_sol : ∀ t ∈ Ici t₀, Θ t ∈ domainD ∧
      HasDerivWithinAt Θ (closedLoopSphericalField G (Θ t)) (Ici t₀) t := by
    intro t ht
    have hτ : t - t₀ ∈ Ici (0 : ℝ) := sub_nonneg.mpr ht
    refine ⟨(hγ_sol (t - t₀) hτ).1, ?_⟩
    have hshift : HasDerivAt (fun s : ℝ ↦ s - t₀) 1 t := (hasDerivAt_id' t).sub_const t₀
    have hmaps : MapsTo (fun s : ℝ ↦ s - t₀) (Ici t₀) (Ici 0) := fun s hs ↦ sub_nonneg.mpr hs
    have hcomp := ((hγ_sol (t - t₀) hτ).2).scomp t hshift.hasDerivWithinAt hmaps
    simpa only [Function.comp_def, one_smul, Θ] using hcomp
  refine ⟨Θ, by simp only [Θ, sub_self, hγ0], hΘ_sol, fun Θ' hΘ'0 hΘ'_sol t ht ↦ ?_⟩
  let γ' : ℝ → SphericalState := fun τ ↦ Θ' (t₀ + τ)
  have hγ'_0 : γ' 0 = Θ₀ := by simpa only [γ', add_zero] using hΘ'0
  have hγ'_sol := shifted_sol_of_hasDerivWithinAt hΘ'_sol
  have heq := hγ_uniq γ' hγ'_0 hγ'_sol (sub_nonneg.mpr ht)
  dsimp only [γ', Θ] at heq ⊢
  rwa [add_sub_cancel] at heq

/-- Exponential Lyapunov and `|Θ|_𝒟` decay along every closed-loop spherical trajectory in
`domainD` on `[t₀, ∞)`. -/
theorem closedLoop_metricD_exp_decay (G : ControlGains) {t₀ : ℝ} {Θ : ℝ → SphericalState}
    (hΘ : ∀ t ∈ Ici t₀, Θ t ∈ domainD ∧
      HasDerivWithinAt Θ (closedLoopSphericalField G (Θ t)) (Ici t₀) t)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    lyapunovV G (Θ t) ≤ lyapunovV G (Θ t₀) * Real.exp (-(2 * decayRateC G) * (t - t₀)) ∧
      metricD (Θ t) ≤ gesOvershootK G * metricD (Θ t₀) * Real.exp (-decayRateC G * (t - t₀)) := by
  have hV_deriv_Ici : ∀ s ∈ Ici t₀,
      HasDerivWithinAt (fun r ↦ lyapunovV G (Θ r))
        (-G.k₁ * rho (Θ s) ^ 2 * (1 / Real.cos (zeta (Θ s)) + G.k₃ * Real.sin (zeta (Θ s)) ^ 2) -
          G.k₁ * G.k₂ * delta (Θ s) ^ 2 - G.k₁ * G.k₃ * Real.tan (zeta (Θ s)) ^ 2 -
          G.k₄ * errE₁ G (Θ s) ^ 2 - G.k₅ * errE₂ G (Θ s) ^ 2) (Ici t₀) s := by
    intro s hs
    have hmem := (hΘ s hs).1
    have hd_norm : HasDerivWithinAt Θ (closedLoopNormalizedField G (Θ s)) (Ici t₀) s := by
      rw [← closedLoopSphericalField_eq_closedLoopNormalizedField G
        ((mem_domainD_iff.mp hmem).1.ne')]
      exact (hΘ s hs).2
    exact lyapunovV_hasDerivWithinAt G (domainD_subset_domainOpenT hmem) hd_norm
  have hV_cont : ContinuousOn (fun r ↦ lyapunovV G (Θ r)) (Ici t₀) := fun s hs ↦
    (hV_deriv_Ici s hs).continuousWithinAt
  have hV_deriv : ∀ s ∈ Ici t₀,
      HasDerivWithinAt (fun r ↦ lyapunovV G (Θ r))
        (-G.k₁ * rho (Θ s) ^ 2 * (1 / Real.cos (zeta (Θ s)) + G.k₃ * Real.sin (zeta (Θ s)) ^ 2) -
          G.k₁ * G.k₂ * delta (Θ s) ^ 2 - G.k₁ * G.k₃ * Real.tan (zeta (Θ s)) ^ 2 -
          G.k₄ * errE₁ G (Θ s) ^ 2 - G.k₅ * errE₂ G (Θ s) ^ 2) (Ici s) s :=
    fun s hs ↦ (hV_deriv_Ici s hs).mono (Ici_subset_Ici.mpr hs)
  have hV_le_deriv : ∀ s ∈ Ici t₀,
      -G.k₁ * rho (Θ s) ^ 2 * (1 / Real.cos (zeta (Θ s)) + G.k₃ * Real.sin (zeta (Θ s)) ^ 2) -
        G.k₁ * G.k₂ * delta (Θ s) ^ 2 - G.k₁ * G.k₃ * Real.tan (zeta (Θ s)) ^ 2 -
        G.k₄ * errE₁ G (Θ s) ^ 2 - G.k₅ * errE₂ G (Θ s) ^ 2 ≤
        -(2 * decayRateC G) * lyapunovV G (Θ s) :=
    fun s hs ↦ lyapunovV_deriv_le G (domainD_subset_domainOpenT (hΘ s hs).1)
  have hVt : lyapunovV G (Θ t) ≤ lyapunovV G (Θ t₀) * Real.exp (-(2 * decayRateC G) * (t - t₀)) :=
    ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hV_deriv hV_le_deriv ht
  refine ⟨hVt, ?_⟩
  have hlow_t := (lyapunovV_quadratic_bounds G (domainD_subset_domainSigma (hΘ t ht).1)).1
  have hup_0 := (lyapunovV_quadratic_bounds G (domainD_subset_domainSigma (hΘ t₀ le_rfl).1)).2
  have hlow_pos := clfLowerConst_pos G
  have hsq : metricD (Θ t) ^ 2 ≤
      (gesOvershootK G * metricD (Θ t₀) * Real.exp (-decayRateC G * (t - t₀))) ^ 2 := by
    have hV_exp : lyapunovV G (Θ t) ≤
        clfUpperConst G * metricD (Θ t₀) ^ 2 * Real.exp (-(2 * decayRateC G) * (t - t₀)) :=
      hVt.trans (mul_le_mul_of_nonneg_right hup_0 (Real.exp_pos _).le)
    have hdiv : metricD (Θ t) ^ 2 ≤
        (clfUpperConst G / clfLowerConst G) * metricD (Θ t₀) ^ 2 *
          Real.exp (-(2 * decayRateC G) * (t - t₀)) := by
      have h1 : clfLowerConst G * metricD (Θ t) ^ 2 ≤
          clfUpperConst G * metricD (Θ t₀) ^ 2 * Real.exp (-(2 * decayRateC G) * (t - t₀)) :=
        hlow_t.trans hV_exp
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hlow_pos]
      linarith
    have hK_sq : clfUpperConst G / clfLowerConst G ≤ gesOvershootK G ^ 2 := by
      have hratio_nn : 0 ≤ clfUpperConst G / clfLowerConst G :=
        div_nonneg (clfUpperConst_pos G).le hlow_pos.le
      calc clfUpperConst G / clfLowerConst G
          = Real.sqrt (clfUpperConst G / clfLowerConst G) ^ 2 := (Real.sq_sqrt hratio_nn).symm
        _ ≤ gesOvershootK G ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
    have hexp_sq : Real.exp (-decayRateC G * (t - t₀)) ^ 2 =
        Real.exp (-(2 * decayRateC G) * (t - t₀)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hm0_sq_nn : 0 ≤ metricD (Θ t₀) ^ 2 * Real.exp (-(2 * decayRateC G) * (t - t₀)) :=
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    calc metricD (Θ t) ^ 2
        ≤ (clfUpperConst G / clfLowerConst G) *
            (metricD (Θ t₀) ^ 2 * Real.exp (-(2 * decayRateC G) * (t - t₀))) := by
          linarith [hdiv]
      _ ≤ gesOvershootK G ^ 2 *
            (metricD (Θ t₀) ^ 2 * Real.exp (-(2 * decayRateC G) * (t - t₀))) :=
          mul_le_mul_of_nonneg_right hK_sq hm0_sq_nn
      _ = (gesOvershootK G * metricD (Θ t₀) * Real.exp (-decayRateC G * (t - t₀))) ^ 2 := by
          rw [mul_pow, mul_pow, hexp_sq]
          ring
  exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg (gesOvershootK_pos G).le
    (metricD_nonneg (domainD_subset_domainSigma (hΘ t₀ le_rfl).1))) (Real.exp_pos _).le)

/-- For any positive gains `(k₁, k₂, k₃, k₄, k₅) > 0`, the continuous time-invariant feedback
`(surgeCtrl G, pitchCtrl G, yawCtrl G)` with `r = r̃ cos θ` renders the origin `Θ = 0`
globally exponentially stable (GES) on `domainD` with decay rate `c = decayRateC G` and
overshoot constant `K = gesOvershootK G`, while `lyapunovV G` is a strict barrier CLF on
`domainSigma`. -/
theorem thm_GES_main (G : ControlGains) :
    IsGESFeedback (surgeCtrl G) (pitchCtrl G) (yawTildeCtrl G) ∧ IsStrictCLF (lyapunovV G) := by
  refine ⟨⟨?_, ?_, ?_, ?_, gesOvershootK G, one_le_gesOvershootK G, decayRateC G,
      decayRateC_pos G, fun t₀ Θ₀ hΘ₀ ↦ ?_, fun t₀ Θ hΘ t ht ↦ ?_⟩,
    thm_lyapunovV_isStrictCLF G⟩
  · exact isContinuousOnDistD_of_continuousOn
      ((contDiffOn_surgeCtrl G (n := 0)).continuousOn.mono domainD_subset_domainOpenT)
  · exact isContinuousOnDistD_of_continuousOn
      ((contDiffOn_pitchCtrl G (n := 0)).continuousOn.mono domainD_subset_domainOpenT)
  · refine isContinuousOnDistD_of_continuousOn ?_
    exact ((contDiffOn_yawCtrl G (n := 0)).continuousOn.mono domainD_subset_domainOpenT).congr
      fun Θ _ ↦ (yawCtrl_def G Θ).symm
  · exact isContinuousOnDistD_of_continuousOn
      ((contDiffOn_yawTildeCtrl G (n := 0)).continuousOn.mono domainD_subset_domainOpenT)
  · exact existsUnique_closedLoopSpherical G t₀ hΘ₀
  · exact (closedLoop_metricD_exp_decay G hΘ ht).2

/-! ## Corollary 1: Exponential Attractivity in Cartesian Coordinates -/

/-- Explicit class-`𝒦ℒ` bound `β(r, t) = 2 * √3 * K * r * e^{-c t}` for Cartesian exponential
attractivity. -/
noncomputable def cartesianDecayBeta (G : ControlGains) (r t : ℝ) : ℝ :=
  (2 * Real.sqrt 3 * gesOvershootK G) * r * Real.exp (-decayRateC G * t)

theorem cartesianDecayBeta_def (G : ControlGains) (r t : ℝ) :
    cartesianDecayBeta G r t =
      (2 * Real.sqrt 3 * gesOvershootK G) * r * Real.exp (-decayRateC G * t) := rfl

/-- `cartesianDecayBeta G` belongs to class `𝒦ℒ`. -/
theorem cartesianDecayBeta_isClassKL (G : ControlGains) : ODE.IsClassKL (cartesianDecayBeta G) :=
  ODE.isClassKL_mul_exp (by positivity [gesOvershootK_pos G]) (decayRateC_pos G)

private lemma cartesian_l1_le_sqrt_three_metricD {Θ : SphericalState} (hΘ : Θ ∈ domainSigma) :
    |xCoord (cartesianOfSpherical Θ)| + |yCoord (cartesianOfSpherical Θ)| +
        |zCoord (cartesianOfSpherical Θ)| + |psiCoord (cartesianOfSpherical Θ)| +
        |thetaCoord (cartesianOfSpherical Θ)| ≤
      Real.sqrt 3 * metricD Θ := by
  set x := xCoord (cartesianOfSpherical Θ)
  set y := yCoord (cartesianOfSpherical Θ)
  set z := zCoord (cartesianOfSpherical Θ)
  set ψ := psiCoord (cartesianOfSpherical Θ)
  set θ := thetaCoord (cartesianOfSpherical Θ)
  have hx_eq : x = -rho Θ * Real.cos (zeta Θ) * Real.cos (delta Θ) :=
    xCoord_cartesianOfSpherical Θ
  have hy_eq : y = -rho Θ * Real.cos (zeta Θ) * Real.sin (delta Θ) :=
    yCoord_cartesianOfSpherical Θ
  have hz_eq : z = rho Θ * Real.sin (zeta Θ) :=
    zCoord_cartesianOfSpherical Θ
  have hψ_eq : ψ = delta Θ - gamma Θ :=
    psiCoord_cartesianOfSpherical Θ
  have hθ_eq : θ = theta Θ :=
    thetaCoord_cartesianOfSpherical Θ
  have hxyz_sq : x ^ 2 + y ^ 2 + z ^ 2 = rho Θ ^ 2 := by
    rw [hx_eq, hy_eq, hz_eq]
    calc (-rho Θ * Real.cos (zeta Θ) * Real.cos (delta Θ)) ^ 2 +
          (-rho Θ * Real.cos (zeta Θ) * Real.sin (delta Θ)) ^ 2 +
          (rho Θ * Real.sin (zeta Θ)) ^ 2
        = rho Θ ^ 2 * Real.cos (zeta Θ) ^ 2 *
            (Real.cos (delta Θ) ^ 2 + Real.sin (delta Θ) ^ 2) +
          rho Θ ^ 2 * Real.sin (zeta Θ) ^ 2 := by ring
      _ = rho Θ ^ 2 * (Real.cos (zeta Θ) ^ 2 + Real.sin (zeta Θ) ^ 2) := by
          rw [Real.cos_sq_add_sin_sq]; ring
      _ = rho Θ ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hcs3 : (|x| + |y| + |z|) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
    have h1 : (|x| + |y| + |z|) ^ 2 ≤ 3 * (|x| ^ 2 + |y| ^ 2 + |z| ^ 2) := by
      nlinarith [sq_nonneg (|x| - |y|), sq_nonneg (|x| - |z|), sq_nonneg (|y| - |z|)]
    simpa only [sq_abs] using h1
  have hpos_le : |x| + |y| + |z| ≤ Real.sqrt 3 * rho Θ := by
    have h1 : (|x| + |y| + |z|) ^ 2 ≤ (Real.sqrt 3 * rho Θ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), ← hxyz_sq]
      exact hcs3
    exact le_of_sq_le_sq h1 (mul_nonneg (Real.sqrt_nonneg _) (mem_domainSigma_iff.mp hΘ).1)
  have hψ_le : |ψ| ≤ |delta Θ| + |gamma Θ| := by
    rw [hψ_eq]
    exact abs_sub _ _
  have h1_le_sqrt3 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.one_le_sqrt]
    norm_num
  have hδ_le : |delta Θ| ≤ Real.sqrt 3 * |delta Θ| :=
    le_mul_of_one_le_left (abs_nonneg _) h1_le_sqrt3
  have hγ_le : |gamma Θ| ≤ Real.sqrt 3 * |gamma Θ| :=
    le_mul_of_one_le_left (abs_nonneg _) h1_le_sqrt3
  have hθ_le : |theta Θ| ≤ Real.sqrt 3 * |theta Θ| :=
    le_mul_of_one_le_left (abs_nonneg _) h1_le_sqrt3
  have htan_nn : 0 ≤ Real.sqrt 3 * |Real.tan (zeta Θ)| :=
    mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  rw [metricD_def, hθ_eq]
  linarith

private lemma metricD_sphericalOfCartesian_le {X : CartesianState}
    (hxy : 0 < xCoord X ^ 2 + yCoord X ^ 2) :
    metricD (sphericalOfCartesian X) ≤
      2 * (|xCoord X| + |yCoord X| + |zCoord X| + |psiCoord X| + |thetaCoord X| +
        |Complex.arg ((-xCoord X : ℂ) + (-yCoord X : ℂ) * Complex.I)| +
        |zCoord X| / Real.sqrt (xCoord X ^ 2 + yCoord X ^ 2)) := by
  set x := xCoord X
  set y := yCoord X
  set z := zCoord X
  set ψ := psiCoord X
  set θ := thetaCoord X
  set δ := Complex.arg ((-x : ℂ) + (-y : ℂ) * Complex.I)
  have hρ_le : Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) ≤ |x| + |y| + |z| := by
    have hsq : x ^ 2 + y ^ 2 + z ^ 2 ≤ (|x| + |y| + |z|) ^ 2 := by
      have h1 : |x| ^ 2 + |y| ^ 2 + |z| ^ 2 ≤ (|x| + |y| + |z|) ^ 2 := by
        nlinarith [mul_nonneg (abs_nonneg x) (abs_nonneg y),
          mul_nonneg (abs_nonneg x) (abs_nonneg z),
          mul_nonneg (abs_nonneg y) (abs_nonneg z)]
      simpa only [sq_abs] using h1
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have htan_eq : |Real.tan (Real.arcsin (z / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)))| =
      |z| / Real.sqrt (x ^ 2 + y ^ 2) := by
    set ρ := Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)
    have hsum_pos : 0 < x ^ 2 + y ^ 2 + z ^ 2 := add_pos_of_pos_of_nonneg hxy (sq_nonneg z)
    have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hsum_pos
    have hρ_sq : ρ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt hsum_pos.le
    have hcos_pos : 0 < Real.cos (Real.arcsin (z / ρ)) := by
      have hz_lt : |z / ρ| < 1 := by
        rw [abs_div, abs_of_pos hρ_pos, div_lt_one hρ_pos, ← abs_of_pos hρ_pos, ← sq_lt_sq, hρ_sq]
        linarith [hxy]
      exact Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp hz_lt).1,
        Real.arcsin_lt_pi_div_two.mpr (abs_lt.mp hz_lt).2⟩
    have htan := Real.tan_arcsin (z / ρ)
    have h1 : 1 - (z / ρ) ^ 2 = (x ^ 2 + y ^ 2) / ρ ^ 2 := by
      field_simp [hρ_pos.ne']
      linarith [hρ_sq]
    rw [htan, h1, Real.sqrt_div hxy.le, Real.sqrt_sq hρ_pos.le, abs_div, abs_div,
      abs_div, abs_of_pos hρ_pos, abs_of_pos (Real.sqrt_pos.mpr hxy),
      div_div_div_cancel_right₀ hρ_pos.ne']
  have hγ_le : |δ - ψ| ≤ |δ| + |ψ| := abs_sub _ _
  have htan_nn : 0 ≤ |z| / Real.sqrt (x ^ 2 + y ^ 2) :=
    div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hsum : metricD (sphericalOfCartesian X) =
      Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) + |δ| + |δ - ψ| +
        |Real.tan (Real.arcsin (z / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)))| + |θ| := by
    rw [metricD_apply, rho_sphericalOfCartesian, delta_sphericalOfCartesian,
      gamma_sphericalOfCartesian, zeta_sphericalOfCartesian, theta_sphericalOfCartesian]
  rw [hsum, htan_eq]
  linarith [abs_nonneg x, abs_nonneg y, abs_nonneg z, abs_nonneg ψ, abs_nonneg θ, abs_nonneg δ,
    hρ_le, hγ_le, htan_nn]

/-- For all positive gains `G` and every initial Cartesian state `X₀ ∈ ℝ⁵` outside the singular
$z$-axis (`x₀² + y₀² > 0`), there exists a global spherical trajectory `Θ(t) ∈ domainD` starting
from `Θ(0) = sphericalOfCartesian X₀` and solving the closed-loop spherical ODE, whose mapped
Cartesian trajectory `X(t) = cartesianOfSpherical (Θ(t))` starts at `X 0 = X₀`, satisfies the
closed-loop Cartesian kinematic ODEs with feedback `(surgeCtrl G, pitchCtrl G, yawTildeCtrl G)`
evaluated at `Θ(t)` (`r = r̃ cos θ`), and satisfies the class-`𝒦ℒ` bound
`|x(t)| + |y(t)| + |z(t)| + |ψ(t)| + |θ(t)| ≤ β(..., t)` for all `t ≥ 0` with
`β = cartesianDecayBeta G`. -/
theorem cor_cartesian_GES (G : ControlGains) {X₀ : CartesianState}
    (hxy : 0 < xCoord X₀ ^ 2 + yCoord X₀ ^ 2) :
    ∃ (X : ℝ → CartesianState) (Θ : ℝ → SphericalState),
      X 0 = X₀ ∧ Θ 0 = sphericalOfCartesian X₀ ∧
      (∀ t ∈ Ici (0 : ℝ),
        Θ t ∈ domainD ∧
        HasDerivWithinAt Θ (closedLoopSphericalField G (Θ t)) (Ici 0) t ∧
        X t = cartesianOfSpherical (Θ t) ∧
        HasDerivWithinAt X
          (cartesianField (surgeCtrl G (Θ t)) (pitchCtrl G (Θ t)) (yawTildeCtrl G (Θ t)) (X t))
          (Ici 0) t ∧
        |xCoord (X t)| + |yCoord (X t)| + |zCoord (X t)| + |psiCoord (X t)| +
            |thetaCoord (X t)| ≤
          cartesianDecayBeta G
            (|xCoord X₀| + |yCoord X₀| + |zCoord X₀| + |psiCoord X₀| + |thetaCoord X₀| +
              |Complex.arg ((-xCoord X₀ : ℂ) + (-yCoord X₀ : ℂ) * Complex.I)| +
              |zCoord X₀| / Real.sqrt (xCoord X₀ ^ 2 + yCoord X₀ ^ 2))
            t) := by
  let Θ₀ : SphericalState := sphericalOfCartesian X₀
  have hΘ₀ : Θ₀ ∈ domainD := sphericalOfCartesian_mem_domainD hxy
  obtain ⟨Θ, hΘ0, hΘ_sol, -⟩ := existsUnique_closedLoopSpherical G 0 hΘ₀
  let X : ℝ → CartesianState := fun t ↦ cartesianOfSpherical (Θ t)
  refine ⟨X, Θ, ?_, hΘ0, fun t ht ↦ ?_⟩
  · dsimp only [X]
    rw [hΘ0]
    exact cartesianOfSpherical_sphericalOfCartesian hxy
  · have hmem := (hΘ_sol t ht).1
    have hΘ_ode := (hΘ_sol t ht).2
    have hderiv := hasDerivWithinAt_cartesianOfSpherical hmem hΘ_ode
    have hdecay := (closedLoop_metricD_exp_decay G hΘ_sol ht).2
    have hcart_le := cartesian_l1_le_sqrt_three_metricD (domainD_subset_domainSigma hmem)
    have hinit_le := metricD_sphericalOfCartesian_le hxy
    have hK_nn : 0 ≤ Real.sqrt 3 * (gesOvershootK G * Real.exp (-decayRateC G * (t - 0))) := by
      positivity [(gesOvershootK_pos G).le]
    have h1 : |xCoord (X t)| + |yCoord (X t)| + |zCoord (X t)| + |psiCoord (X t)| +
        |thetaCoord (X t)| ≤
        Real.sqrt 3 * (gesOvershootK G * metricD Θ₀ * Real.exp (-decayRateC G * (t - 0))) :=
      hcart_le.trans (mul_le_mul_of_nonneg_left (by simpa only [hΘ0] using hdecay)
        (Real.sqrt_nonneg _))
    have h2 : Real.sqrt 3 * (gesOvershootK G * metricD Θ₀ * Real.exp (-decayRateC G * (t - 0))) ≤
        cartesianDecayBeta G
          (|xCoord X₀| + |yCoord X₀| + |zCoord X₀| + |psiCoord X₀| + |thetaCoord X₀| +
            |Complex.arg ((-xCoord X₀ : ℂ) + (-yCoord X₀ : ℂ) * Complex.I)| +
            |zCoord X₀| / Real.sqrt (xCoord X₀ ^ 2 + yCoord X₀ ^ 2))
          t := by
      have hexp : Real.exp (-decayRateC G * (t - 0)) = Real.exp (-decayRateC G * t) := by
        rw [sub_zero]
      rw [hexp]
      calc Real.sqrt 3 * (gesOvershootK G * metricD Θ₀ * Real.exp (-decayRateC G * t))
          = (Real.sqrt 3 * gesOvershootK G * Real.exp (-decayRateC G * t)) * metricD Θ₀ := by
            ring
        _ ≤ (Real.sqrt 3 * gesOvershootK G * Real.exp (-decayRateC G * t)) *
              (2 * (|xCoord X₀| + |yCoord X₀| + |zCoord X₀| + |psiCoord X₀| + |thetaCoord X₀| +
                |Complex.arg ((-xCoord X₀ : ℂ) + (-yCoord X₀ : ℂ) * Complex.I)| +
                |zCoord X₀| / Real.sqrt (xCoord X₀ ^ 2 + yCoord X₀ ^ 2))) := by
            gcongr
            · exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (gesOvershootK_pos G).le)
                (Real.exp_pos _).le
        _ = cartesianDecayBeta G
              (|xCoord X₀| + |yCoord X₀| + |zCoord X₀| + |psiCoord X₀| + |thetaCoord X₀| +
                |Complex.arg ((-xCoord X₀ : ℂ) + (-yCoord X₀ : ℂ) * Complex.I)| +
                |zCoord X₀| / Real.sqrt (xCoord X₀ ^ 2 + yCoord X₀ ^ 2))
              t := by
            dsimp only [cartesianDecayBeta]
            ring
    exact ⟨hmem, hΘ_ode, rfl, hderiv, h1.trans h2⟩

/-! ## Section IV Simulation Initial States and Non-Vacuity Witnesses -/

/-- Simulation initial condition `Θ₁(0) = (1, -π/2, -3π/4, π/4, π/4)`. -/
noncomputable def simInitState₁ : SphericalState :=
  mkState 1 (-(π / 2)) (-(3 * π / 4)) (π / 4) (π / 4)

/-- Simulation initial condition `Θ₂(0) = (1, π/2, π/2, -π/4, -π/2)`. -/
noncomputable def simInitState₂ : SphericalState :=
  mkState 1 (π / 2) (π / 2) (-(π / 4)) (-(π / 2))

/-- Simulation initial condition `Θ₃(0) = (1, π, 0, 0, π/2)`. -/
noncomputable def simInitState₃ : SphericalState :=
  mkState 1 π 0 0 (π / 2)

theorem simInitState₁_mem_domainD : simInitState₁ ∈ domainD := by
  rw [domainD_def, mem_ofPred_eq]
  dsimp only [simInitState₁]
  rw [rho_mkState, zeta_mkState]
  refine ⟨by norm_num, abs_lt.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩

theorem simInitState₂_mem_domainD : simInitState₂ ∈ domainD := by
  rw [domainD_def, mem_ofPred_eq]
  dsimp only [simInitState₂]
  rw [rho_mkState, zeta_mkState]
  refine ⟨by norm_num, abs_lt.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩

theorem simInitState₃_mem_domainD : simInitState₃ ∈ domainD := by
  rw [domainD_def, mem_ofPred_eq]
  dsimp only [simInitState₃]
  rw [rho_mkState, zeta_mkState]
  refine ⟨by norm_num, by simp [Real.pi_pos]⟩

/-- Simulation witness instantiation: for the positive gains
`simGains = (0.6, 0.5, 0.25, 1, 0.5)` and all three initial states `Θ₁(0), Θ₂(0), Θ₃(0)`, the
closed-loop spherical feedback satisfies `IsGESFeedback` and admits `lyapunovV simGains` as a
strict barrier CLF, with `Θ₁(0), Θ₂(0), Θ₃(0) ∈ domainD`. -/
theorem sim_trajectories_GES :
    IsGESFeedback (surgeCtrl simGains) (pitchCtrl simGains) (yawTildeCtrl simGains) ∧
      IsStrictCLF (lyapunovV simGains) ∧
      simInitState₁ ∈ domainD ∧ simInitState₂ ∈ domainD ∧ simInitState₃ ∈ domainD :=
  ⟨(thm_GES_main simGains).1, (thm_GES_main simGains).2,
    simInitState₁_mem_domainD, simInitState₂_mem_domainD, simInitState₃_mem_domainD⟩

end Papers.arxiv_2609_24192

