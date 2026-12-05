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

public import Papers.arxiv_2607_05610.Invasion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Three-Dimensional Rotational Reduction, Shell Barrier, and Weak Parabolic IBP

Three-dimensional classical solution lifts on `EuclideanSpace ℝ (Fin 3)` via rotational symmetry:
extraction of the radial profile along a coordinate ray, the uniform `\kappa`-independent
shell-thickness lower bound, invariant-region and inner-gradient superbarrier bounds, and a weak
parabolic integration-by-parts identity with affine time weights obtained by uniform interior
approximation with separated smooth solutions.

## Main declarations

* `Papers.arxiv_2607_05610.extractedRadialProfile`,
  `Papers.arxiv_2607_05610.extractedRadialProfile_properties`: radial profile extraction along
  the first coordinate axis and its inherited boundary, PDE, and free-boundary properties.
* `Papers.arxiv_2607_05610.proposition_1_4_explicit_3D`,
  `Papers.arxiv_2607_05610.proposition_1_4_3D`: three-dimensional lifts of the uniform
  `\kappa`-independent shell-thickness lower bound `s(t) - \varepsilon \ge \eta > 0`.
* `Papers.arxiv_2607_05610.rect_int_continuousOn`,
  `Papers.arxiv_2607_05610.weak_parabolic_radial_ibp_3D`: continuity of parametric rectangle
  integrals and weak parabolic integration-by-parts identity on interior radial-time rectangles.
* `Papers.arxiv_2607_05610.radial_3D_bounds_and_superBarrier`: two-sided invariant-region
  bounds and inner-gradient exponential superbarrier domination for the extracted radial profile.

## Source correspondence

* **Section 1.3 (`JULY_31.tex`, `arXiv:2607.05610v2`)**: Proposition `\label{propeta}`
  (Proposition 1.4) and rotational symmetry reduction (`line 334`) for classical three-dimensional
  solutions `\label{mainfinal1}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter InnerProductSpace Laplacian
open scoped Topology RealInnerProductSpace ContDiff

namespace Papers.arxiv_2607_05610

/-! ### Radial extraction and 3D shell-thickness lower bound -/

/-- Radial profile `u(r, t) := U(r e_0, t)` extracted along the first coordinate ray in `ℝ³`. -/
def extractedRadialProfile (U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (r t : ℝ) : ℝ :=
  U (r • EuclideanSpace.single 0 1) t

/-- Definitional formula for `extractedRadialProfile`. -/
theorem extractedRadialProfile_def (U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (r t : ℝ) :
    extractedRadialProfile U r t = U (r • EuclideanSpace.single 0 1) t := by
  unfold extractedRadialProfile
  rfl

/-- Evaluation of `extractedRadialProfile`. -/
@[simp]
theorem extractedRadialProfile_apply (U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (r t : ℝ) :
    extractedRadialProfile U r t = U (r • EuclideanSpace.single 0 1) t := by
  unfold extractedRadialProfile
  rfl

private theorem norm_ray_first_basis {r : ℝ} (hr : 0 ≤ r) :
    ‖r • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))‖ = r := by
  rw [norm_smul, show ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))‖ = 1 by simp,
    mul_one, Real.norm_of_nonneg hr]

private theorem exists_first_hit_le_3D {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0)) {c : ℝ}
    (hc0 : c < f 0) {t_bad : ℝ} (ht_bad : 0 ≤ t_bad) (hf_bad : f t_bad ≤ c) :
    ∃ t₀ > 0, f t₀ = c ∧ ∀ τ ∈ Ico 0 t₀, c < f τ := by
  let Z : Set ℝ := {t | 0 ≤ t ∧ f t ≤ c}
  have hZ_closed : IsClosed Z := isClosed_Ici.isClosed_le hf_cont continuousOn_const
  have hZ_bdd : BddBelow Z := ⟨0, fun _ ht ↦ ht.1⟩
  set t₀ := sInf Z
  have ht₀_mem : t₀ ∈ Z := hZ_closed.csInf_mem ⟨t_bad, ht_bad, hf_bad⟩ hZ_bdd
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1
    (by rintro h0; have hm := ht₀_mem.2; rw [← h0] at hm; linarith)
  have hbefore : ∀ τ ∈ Ico 0 t₀, c < f τ := fun τ hτ ↦ by
    by_contra hle; push Not at hle; linarith [csInf_le hZ_bdd ⟨hτ.1, hle⟩, hτ.2]
  refine ⟨t₀, ht₀_pos, le_antisymm ht₀_mem.2 ?_, hbefore⟩
  exact ge_of_tendsto ((hf_cont t₀ ht₀_pos.le).tendsto.mono_left (nhdsWithin_le_iff.mpr (by
    filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with τ hτ using hτ.1.le))) (by
    filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with τ hτ using (hbefore τ ⟨hτ.1.le, hτ.2⟩).le)

/-- Rotational symmetry reduction of a classical three-dimensional solution onto its extracted
radial profile across any compact time interval `[0, T]` where `s(t) > \varepsilon`. -/
theorem extractedRadialProfile_properties {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsClassical3DSolution P κ u₀ U s) {T : ℝ} (hT : 0 ≤ T)
    (hs_gt : ∀ t ∈ Icc 0 T, P.ε < s t) :
    let u := extractedRadialProfile U
    (∀ t ∈ Icc 0 T, ∀ x ∈ closedSphericalShell P.ε (s t), U x t = u ‖x‖ t) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2)
        {p | p.2 ∈ Icc 0 T ∧ p.1 ∈ Icc P.ε (s p.2)} ∧
      (∀ r ∈ Icc P.ε (s 0), u r 0 = u₀ r) ∧
      (∀ t ∈ Icc 0 T, u P.ε t = P.uUnder ∧ u (s t) t = P.uOver) ∧
      (∀ t ∈ Ioc 0 T, ∀ r ∈ Ioo P.ε (s t), ContDiffAt ℝ 2 (fun ρ ↦ u ρ t) r) ∧
      (∀ t ∈ Ioc 0 T, ∀ r ∈ Ioo P.ε (s t), DifferentiableAt ℝ (fun τ ↦ u r τ) t) ∧
      (∀ t ∈ Ioc 0 T, ∀ r ∈ Ioo P.ε (s t),
        κ * deriv (fun τ ↦ u r τ) t =
          deriv (deriv (fun ρ ↦ u ρ t)) r - P.lam * u r t + P.Γ * P.uB) ∧
      (∀ t ∈ Icc 0 T,
        s t ^ 2 * derivWithin s (Ici 0) t =
          P.μ * ∫ r in P.ε..(s t), (u r t - P.uTilde) * r ^ 2) := by
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  set u := extractedRadialProfile U
  have hsymm : ∀ t ∈ Icc 0 T, ∀ x ∈ closedSphericalShell P.ε (s t), U x t = u ‖x‖ t :=
    fun t ht x hx ↦ hsol.eq_of_norm_eq hT hs_gt ht hx (norm_ray_first_basis (norm_nonneg x)).symm
  have hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2)
      {p | p.2 ∈ Icc 0 T ∧ p.1 ∈ Icc P.ε (s p.2)} :=
    hsol.continuousOn_U.comp
      ((continuous_fst.smul continuous_const).prodMk continuous_snd).continuousOn
      fun p hp ↦ ⟨hp.1.1, hs_gt p.2 hp.1, by
        change p.1 • e₀ ∈ closedSphericalShell P.ε (s p.2)
        rw [mem_closedSphericalShell, norm_ray_first_basis (P.ε_pos.le.trans hp.2.1)]; exact hp.2⟩
  have hu_r2 : ∀ t ∈ Ioc 0 T, ∀ r ∈ Ioo P.ε (s t), ContDiffAt ℝ 2 (fun ρ ↦ u ρ t) r :=
    fun t ht r hr ↦ by
      dsimp only [u, extractedRadialProfile]
      exact (hsol.contDiffAt_x_two t ht.1 (r • e₀) (by
        rw [mem_sphericalShell, norm_ray_first_basis (P.ε_pos.le.trans hr.1.le)]; exact hr)).comp
        r ((contDiff_id.smul contDiff_const : ContDiff ℝ 2 (fun ρ : ℝ ↦ ρ • e₀)).contDiffAt)
  refine ⟨hsymm, hu_cont, fun r hr ↦ ?_, fun t ht ↦ ?_, hu_r2, fun t ht r hr ↦ ?_,
    fun t ht r hr ↦ ?_, fun t ht ↦ ?_⟩
  · have hr0 : 0 ≤ r := P.ε_pos.le.trans hr.1; dsimp only [u, extractedRadialProfile]
    rw [hsol.ic_eq (r • e₀) (by rw [mem_closedSphericalShell, norm_ray_first_basis hr0]; exact hr),
      norm_ray_first_basis hr0]
  · have hst := hs_gt t ht; dsimp only [u, extractedRadialProfile]
    exact ⟨hsol.bc_inner t ht.1 hst (P.ε • e₀)
        (by rw [mem_sphere_zero_iff_norm, norm_ray_first_basis P.ε_pos.le]),
      hsol.bc_outer t ht.1 hst (s t • e₀)
        (by rw [mem_sphere_zero_iff_norm, norm_ray_first_basis (P.ε_pos.le.trans hst.le)])⟩
  · exact hsol.differentiableAt_t t ht.1 (r • e₀)
      (by rw [mem_sphericalShell, norm_ray_first_basis (P.ε_pos.le.trans hr.1.le)]; exact hr)
  · have hnorm : ‖r • e₀‖ = r := norm_ray_first_basis (P.ε_pos.trans hr.1).le
    have hmem : r • e₀ ∈ sphericalShell P.ε (s t) := by rw [mem_sphericalShell, hnorm]; exact hr
    have hx_ne : r • e₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith [P.ε_pos, hr.1]
    have hev : (fun y : EuclideanSpace ℝ (Fin 3) ↦ U y t) =ᶠ[𝓝 (r • e₀)] fun y ↦ u ‖y‖ t := by
      filter_upwards [(isOpen_sphericalShell P.ε (s t)).mem_nhds hmem] with y hy
      exact hsymm t ⟨ht.1.le, ht.2⟩ y ⟨hy.1.le, hy.2.le⟩
    have hlap := (InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds
    have hpde3 := hsol.pde_eq t ht.1 (r • e₀) hmem
    have hrad := radial_laplacian_sub_two_drift_three hx_ne (hnorm ▸ hu_r2 t ht r hr)
    rw [hlap, hev.fderiv_eq, hnorm] at hpde3; rw [hnorm] at hrad
    dsimp only [u, extractedRadialProfile, e₀] at hpde3 hrad ⊢; linarith
  · have hst := hs_gt t ht; have hfb3 := hsol.free_boundary_3D t ht.1
    rw [max_eq_left hst.le] at hfb3
    have hcongr :
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (s t) \ ball 0 P.ε, (U x t - P.uTilde)) =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) (s t) \ ball 0 P.ε, (u ‖x‖ t - P.uTilde) :=
      setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun x hx ↦ by
        simp only [Set.mem_sdiff, mem_ball_zero_iff, not_lt] at hx
        rw [hsymm t ht x ⟨hx.2, hx.1.le⟩]
    have hshell := setIntegral_sphericalShell_radial_three (g := fun r ↦ u r t - P.uTilde)
      (R := s t) P.ε_pos (by
        rw [max_eq_left hst.le]
        exact (hu_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun r hr ↦ ⟨ht, hr⟩).sub continuousOn_const)
    rw [max_eq_left hst.le] at hshell; rw [hcongr, hshell] at hfb3
    exact mul_left_cancel₀ (by positivity : 4 * Real.pi ≠ 0) (by linear_combination hfb3)

private theorem radial_3D_parabolic_sub_super {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsClassical3DSolution P κ u₀ U s) {T : ℝ} (hT : 0 ≤ T)
    (hs_gt : ∀ t ∈ Icc 0 T, P.ε < s t) {v : ℝ → ℝ} (hv_cd : ContDiff ℝ ∞ v) (is_sub : Bool)
    (h_init : ∀ r ∈ Icc P.ε (s 0), if is_sub = true then v r ≤ u₀ r else u₀ r ≤ v r)
    (h_bc : ∀ t ∈ Ioc 0 T, if is_sub = true then v P.ε ≤ P.uUnder ∧ v (s t) ≤ P.uOver
      else P.uUnder ≤ v P.ε ∧ P.uOver ≤ v (s t))
    (h_ode : ∀ r, if is_sub = true then 0 ≤ deriv (deriv v) r - P.lam * v r + P.Γ * P.uB
      else deriv (deriv v) r - P.lam * v r + P.Γ * P.uB ≤ 0) :
    ∀ t ∈ Icc 0 T, ∀ r ∈ Icc P.ε (s t),
      if is_sub = true then v r ≤ extractedRadialProfile U r t
      else extractedRadialProfile U r t ≤ v r := by
  obtain ⟨_, hu_cont, hu_ic, hu_bc, hu_r2, hu_t, hu_pde, _⟩ :=
    extractedRadialProfile_properties hsol hT hs_gt
  have hs_c : ContinuousOn s (Icc 0 T) := hsol.contDiffOn_s.continuousOn.mono Icc_subset_Ici_self
  have hv_c : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1)
      {p | p.2 ∈ Icc 0 T ∧ p.1 ∈ Icc P.ε (s p.2)} :=
    (hv_cd.continuous.comp continuous_fst).continuousOn
  have hv_r1 : ∀ r, DifferentiableAt ℝ v r := fun r ↦ hv_cd.differentiable (by simp) r
  have hv_r2 : ∀ r, DifferentiableAt ℝ (deriv v) r :=
    fun r ↦ (contDiff_infty_iff_deriv.mp hv_cd).2.differentiable (by simp) r
  cases is_sub
  · simp only [Bool.false_eq_true, ↓reduceIte] at h_init h_bc h_ode ⊢
    exact parabolic_sub_super_comparison_radial (T₀ := 0) (T₁ := T) (r₁ := P.ε) (κ := κ) (s := s)
      (c := fun _ _ ↦ P.lam) hT hsol.κ_pos hs_c (fun _ _ _ _ ↦ P.lam_pos.le) hu_cont hv_c
      (fun r hr ↦ by rw [hu_ic r hr]; exact h_init r hr)
      (fun t ht ↦ by rw [(hu_bc t ⟨ht.1.le, ht.2⟩).1, (hu_bc t ⟨ht.1.le, ht.2⟩).2]; exact h_bc t ht)
      (fun t ht r hr ↦ (hu_r2 t ht r hr).differentiableAt (by norm_num)) (fun _ _ r _ ↦ hv_r1 r)
      (fun t ht r hr ↦ ((hu_r2 t ht r hr).derivWithin (m := 1) (by norm_num)).differentiableAt
        (by norm_num)) (fun _ _ r _ ↦ hv_r2 r) hu_t (fun _ _ _ _ ↦ differentiableAt_const _)
      (fun t ht r hr ↦ by simp only [deriv_const', mul_zero]; linarith [hu_pde t ht r hr, h_ode r])
  · simp only [↓reduceIte] at h_init h_bc h_ode ⊢
    exact parabolic_sub_super_comparison_radial (T₀ := 0) (T₁ := T) (r₁ := P.ε) (κ := κ) (s := s)
      (c := fun _ _ ↦ P.lam) hT hsol.κ_pos hs_c (fun _ _ _ _ ↦ P.lam_pos.le) hv_c hu_cont
      (fun r hr ↦ by rw [hu_ic r hr]; exact h_init r hr)
      (fun t ht ↦ by rw [(hu_bc t ⟨ht.1.le, ht.2⟩).1, (hu_bc t ⟨ht.1.le, ht.2⟩).2]; exact h_bc t ht)
      (fun _ _ r _ ↦ hv_r1 r) (fun t ht r hr ↦ (hu_r2 t ht r hr).differentiableAt (by norm_num))
      (fun _ _ r _ ↦ hv_r2 r) (fun t ht r hr ↦
        ((hu_r2 t ht r hr).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num))
      (fun _ _ _ _ ↦ differentiableAt_const _) hu_t
      (fun t ht r hr ↦ by simp only [deriv_const', mul_zero]; linarith [hu_pde t ht r hr, h_ode r])

private theorem eps_lt_radius_3D {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hsol : IsClassical3DSolution P κ u₀ U s)
    (hlower : ∀ r ∈ Icc P.ε (s 0), P.equilDensity ≤ u₀ r) : ∀ t ≥ 0, P.ε < s t := by
  have hs_cont_Ici : ContinuousOn s (Ici 0) := hsol.contDiffOn_s.continuousOn
  have hexp_on_Icc : ∀ {T : ℝ}, 0 ≤ T → (∀ t ∈ Icc 0 T, P.ε < s t) → ∀ t ∈ Icc 0 T,
      (s 0 - P.ε) * Real.exp (-P.μ * (P.uTilde - P.equilDensity) * t) + P.ε ≤ s t := by
    intro T hT hs_gt
    obtain ⟨_, hu_cont, _, _, _, _, _, hu_fb⟩ := extractedRadialProfile_properties hsol hT hs_gt
    let u := extractedRadialProfile U
    have hbnds : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc P.ε (s t), P.equilDensity ≤ u r t := by
      simpa only [↓reduceIte] using radial_3D_parabolic_sub_super hsol hT hs_gt contDiff_const true
        hlower (fun _ _ ↦ ⟨(hsurv.1.trans hsurv.2.1).le,
          ((hsurv.1.trans hsurv.2.1).trans hsurv.2.2).le⟩)
        (fun _ ↦ by
          simp only [↓reduceIte, deriv_const', zero_sub, AngiogenesisParams.equilDensity_def,
            mul_div_cancel₀ _ P.lam_pos.ne']; linarith)
    have hderiv : ∀ t ∈ Icc 0 T,
        -P.μ * (P.uTilde - P.equilDensity) * (s t - P.ε) ≤ derivWithin s (Ici 0) t := fun t ht ↦ by
      have hst := hs_gt t ht
      have hcont_int : ContinuousOn (fun r ↦ (u r t - P.uTilde) * r ^ 2) (Icc P.ε (s t)) :=
        ((hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun r hr ↦ ⟨ht, hr⟩).sub continuousOn_const).mul (continuous_pow 2).continuousOn
      have hint_lo : -(P.uTilde - P.equilDensity) * ((s t ^ 3 - P.ε ^ 3) / 3) ≤
          ∫ r in P.ε..(s t), (u r t - P.uTilde) * r ^ 2 :=
        (by rw [intervalIntegral.integral_const_mul, integral_pow]; ring :
            -(P.uTilde - P.equilDensity) * ((s t ^ 3 - P.ε ^ 3) / 3) =
              ∫ r in P.ε..(s t), -(P.uTilde - P.equilDensity) * r ^ 2).trans_le
          (intervalIntegral.integral_mono_on hst.le
            ((continuous_const.mul (continuous_pow 2)).intervalIntegrable P.ε (s t))
            (uIcc_of_le hst.le ▸ hcont_int).intervalIntegrable fun r hr ↦
              mul_le_mul_of_nonneg_right (by linarith [hbnds t ht r hr]) (sq_nonneg r))
      have h1 : -(P.uTilde - P.equilDensity) * ((s t - P.ε) * s t ^ 2) ≤
          -(P.uTilde - P.equilDensity) * ((s t ^ 3 - P.ε ^ 3) / 3) :=
        mul_le_mul_of_nonpos_left (by nlinarith [P.ε_pos, hst, sq_nonneg (s t - P.ε)])
          (by linarith [hsurv.uTilde_sub_equilDensity_pos])
      have h2 : -P.μ * (P.uTilde - P.equilDensity) * (s t - P.ε) * s t ^ 2 ≤
          s t ^ 2 * derivWithin s (Ici 0) t := by
        rw [hu_fb t ht, show -P.μ * (P.uTilde - P.equilDensity) * (s t - P.ε) * s t ^ 2 =
          P.μ * (-(P.uTilde - P.equilDensity) * ((s t - P.ε) * s t ^ 2)) by ring]
        exact mul_le_mul_of_nonneg_left (h1.trans hint_lo) P.μ_pos.le
      exact le_of_mul_le_mul_right (by linarith) (sq_pos_of_pos (P.ε_pos.trans hst))
    set a := P.μ * (P.uTilde - P.equilDensity)
    have hlower_mono : MonotoneOn (fun t ↦ (s t - P.ε) * Real.exp (a * t)) (Icc 0 T) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
        (((hs_cont_Ici.mono Icc_subset_Ici_self).sub continuousOn_const).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn) ?_ ?_
        (f' := fun t ↦ (derivWithin s (Ici 0) t + a * (s t - P.ε)) * Real.exp (a * t))
      · rw [interior_Icc]; intro t ht
        have hdt : HasDerivWithinAt s (derivWithin s (Ici 0) t) (Icc 0 T) t :=
          ((hsol.contDiffOn_s.differentiableOn one_ne_zero t ht.1.le).hasDerivWithinAt).mono
            Icc_subset_Ici_self
        have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (a * τ))
            (Real.exp (a * t) * a) (Icc 0 T) t :=
          (((hasDerivAt_id' t).const_mul a).exp.congr_deriv (by ring)).hasDerivWithinAt
        exact (((hdt.sub_const P.ε).mul hexp).congr_deriv (by dsimp only [a]; ring)).mono
          Ioo_subset_Icc_self
      · rw [interior_Icc]; intro t ht
        have hd1 := hderiv t (Ioo_subset_Icc_self ht); dsimp only [a] at hd1 ⊢
        nlinarith [Real.exp_pos (a * t)]
    intro t ht
    have h0 := hlower_mono ⟨le_rfl, hT⟩ ht ht.1; simp only [mul_zero, Real.exp_zero, mul_one] at h0
    have hmul := mul_le_mul_of_nonneg_right h0 (Real.exp_pos (-(a * t))).le
    rw [mul_assoc (s t - P.ε), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
      show -(a * t) = -P.μ * (P.uTilde - P.equilDensity) * t by dsimp only [a]; ring] at hmul
    linarith
  by_contra hnot; push Not at hnot; obtain ⟨t_bad, ht_bad, hs_bad⟩ := hnot
  obtain ⟨tStar, htStar_pos, hstStar_eq, hbefore⟩ :=
    exists_first_hit_le_3D hs_cont_Ici hsol.ε_lt_s_zero ht_bad hs_bad
  have hlim_lhs : Tendsto
      (fun τ ↦ (s 0 - P.ε) * Real.exp (-P.μ * (P.uTilde - P.equilDensity) * τ) + P.ε) (𝓝[<] tStar)
      (𝓝 ((s 0 - P.ε) * Real.exp (-P.μ * (P.uTilde - P.equilDensity) * tStar) + P.ε)) :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).add continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have hlim_rhs : Tendsto s (𝓝[<] tStar) (𝓝 (s tStar)) :=
    (hs_cont_Ici tStar htStar_pos.le).tendsto.mono_left (nhdsWithin_le_iff.mpr (by
      filter_upwards [Ioo_mem_nhdsLT htStar_pos] with τ hτ using hτ.1.le))
  have hev : (fun τ ↦ (s 0 - P.ε) * Real.exp (-P.μ * (P.uTilde - P.equilDensity) * τ) + P.ε)
      ≤ᶠ[𝓝[<] tStar] s := by
    filter_upwards [Ioo_mem_nhdsLT htStar_pos] with τ hτ
    exact hexp_on_Icc hτ.1.le (fun θ hθ ↦ hbefore θ ⟨hθ.1, lt_of_le_of_lt hθ.2 hτ.2⟩) τ
      ⟨hτ.1.le, le_rfl⟩
  linarith [tendsto_le_of_eventuallyLE hlim_lhs hlim_rhs hev, hstStar_eq,
    mul_pos (sub_pos.mpr hsol.ε_lt_s_zero)
      (Real.exp_pos (-P.μ * (P.uTilde - P.equilDensity) * tStar))]

/-- Endpoint values `u_0(\varepsilon) = \underline u` and `u_0(s(0)) = \overline u` recovered from
the boundary and initial conditions of a classical three-dimensional solution. -/
theorem u₀_endpoints_3D {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ} (hsol : IsClassical3DSolution P κ u₀ U s) :
    u₀ P.ε = P.uUnder ∧ u₀ (s 0) = P.uOver := by
  obtain ⟨_, _, hu_ic, hu_bc, _, _, _, _⟩ :=
    extractedRadialProfile_properties hsol le_rfl fun t ht ↦ by
      simp only [Icc_self, mem_singleton_iff] at ht; subst ht; exact hsol.ε_lt_s_zero
  exact ⟨by rw [← hu_ic P.ε ⟨le_rfl, hsol.ε_lt_s_zero.le⟩, (hu_bc 0 ⟨le_rfl, le_rfl⟩).1],
    by rw [← hu_ic (s 0) ⟨hsol.ε_lt_s_zero.le, le_rfl⟩, (hu_bc 0 ⟨le_rfl, le_rfl⟩).2]⟩

private theorem kappaIndepSubBarrier_le_3D {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hsol : IsClassical3DSolution P κ u₀ U s)
    (hu₀_gt : ∀ r ∈ Icc P.ε (s 0), P.equilDensity < u₀ r) :
    ∀ T ≥ 0, ∀ r ∈ Icc P.ε (s T),
      kappaIndepSubBarrier P (kappaIndepBarrierAlpha P (s 0) u₀) r ≤
        extractedRadialProfile U r T := by
  have hs_gt := eps_lt_radius_3D hsurv hsol fun r hr ↦ (hu₀_gt r hr).le
  have hu₀_end := u₀_endpoints_3D hsol; set α := kappaIndepBarrierAlpha P (s 0) u₀
  have hα_pos : 0 < α := zero_lt_one.trans_le (one_le_kappaIndepBarrierAlpha P (s 0) u₀)
  intro T hT
  simpa only [↓reduceIte] using radial_3D_parabolic_sub_super hsol hT (fun t ht ↦ hs_gt t ht.1)
    (contDiff_kappaIndepSubBarrier P α) true
    (kappaIndepSubBarrier_le_init P hsurv hsol.ε_lt_s_zero hsol.contDiffOn_u₀
      hu₀_end.1 hu₀_end.2 hu₀_gt)
    (fun t ht ↦ ⟨by rw [kappaIndepSubBarrier_eps], (kappaIndepSubBarrier_le_uUnder P hsurv hα_pos.le
      (hs_gt t ht.1.le).le).trans hsurv.2.2.le⟩)
    (fun r ↦ by rw [kappaIndepSubBarrier_ode P hα_pos.le r]; exact mul_nonneg (mul_nonneg hα_pos.le
      hsurv.uUnder_sub_equilDensity_pos.le) (Real.exp_pos _).le) T ⟨hT, le_rfl⟩

/-- Explicit `\kappa`-independent shell-thickness lower bound
`kappaIndepRadiusBound P (s 0) u₀ ≤ s t - P.ε` for all `t \ge 0` for any classical
three-dimensional solution on `EuclideanSpace ℝ (Fin 3)` whose initial profile exceeds
`\Gamma u_B / \lambda` on `[\varepsilon, s(0)]`. -/
theorem proposition_1_4_explicit_3D {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hsol : IsClassical3DSolution P κ u₀ U s)
    (hu₀_gt : ∀ r ∈ Icc P.ε (s 0), P.equilDensity < u₀ r) :
    ∀ t ≥ 0, kappaIndepRadiusBound P (s 0) u₀ ≤ s t - P.ε := by
  have hs_gt := eps_lt_radius_3D hsurv hsol fun r hr ↦ (hu₀_gt r hr).le
  have hsub_le := kappaIndepSubBarrier_le_3D hsurv hsol hu₀_gt
  set α := kappaIndepBarrierAlpha P (s 0) u₀
  have hα_pos : 0 < α := zero_lt_one.trans_le (one_le_kappaIndepBarrierAlpha P (s 0) u₀)
  set η := kappaIndepRadiusBound P (s 0) u₀
  have hη_pos := kappaIndepRadiusBound_pos P hsurv hsol.ε_lt_s_zero u₀
  set xStar := (1 / Real.sqrt (P.lam + α)) *
    Real.log ((P.uUnder - P.equilDensity) / (P.uTilde - P.equilDensity))
  have hη_def := kappaIndepRadiusBound_def P (s 0) u₀
  have hη_lt_xStar : η < xStar := by
    have hlog_pos : 0 < Real.log ((P.uUnder - P.equilDensity) / (P.uTilde - P.equilDensity)) :=
      Real.log_pos (by rw [one_lt_div hsurv.uTilde_sub_equilDensity_pos]; linarith [hsurv.2.1])
    have hxStar_pos : 0 < xStar := mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr
      (by linarith [P.lam_pos, hα_pos]))) hlog_pos
    have hle : η ≤ xStar / 2 := by
      dsimp only [η]; rw [hη_def]; exact div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    linarith
  have hψ_gt_uTilde : ∀ r ∈ Icc P.ε (P.ε + η), P.uTilde < kappaIndepSubBarrier P α r :=
    fun r hr ↦ by
    have hsqrt_pos := Real.sqrt_pos.mpr (by linarith [P.lam_pos, hα_pos] : 0 < P.lam + α)
    have hcancel : Real.sqrt (P.lam + α) * xStar =
        Real.log ((P.uUnder - P.equilDensity) / (P.uTilde - P.equilDensity)) := by
      dsimp only [xStar]; field_simp [hsqrt_pos.ne']
    have harg_gt : -Real.log ((P.uUnder - P.equilDensity) / (P.uTilde - P.equilDensity)) <
        -Real.sqrt (P.lam + α) * (r - P.ε) := by
      nlinarith [mul_lt_mul_of_pos_left (by linarith [hr.2] : r - P.ε < xStar) hsqrt_pos]
    have hexp_gt : (P.uTilde - P.equilDensity) / (P.uUnder - P.equilDensity) <
        Real.exp (-Real.sqrt (P.lam + α) * (r - P.ε)) := by
      calc (P.uTilde - P.equilDensity) / (P.uUnder - P.equilDensity)
          = Real.exp (-Real.log ((P.uUnder - P.equilDensity) / (P.uTilde - P.equilDensity))) := by
            rw [Real.exp_neg, Real.exp_log (div_pos hsurv.uUnder_sub_equilDensity_pos
              hsurv.uTilde_sub_equilDensity_pos), inv_div]
        _ < Real.exp (-Real.sqrt (P.lam + α) * (r - P.ε)) := Real.exp_lt_exp.mpr harg_gt
    rw [kappaIndepSubBarrier_def]
    linarith [(div_lt_iff₀ hsurv.uUnder_sub_equilDensity_pos).mp hexp_gt,
      mul_comm (Real.exp (-Real.sqrt (P.lam + α) * (r - P.ε))) (P.uUnder - P.equilDensity)]
  have hf_pos : 0 < ∫ r in P.ε..(P.ε + η), (kappaIndepSubBarrier P α r - P.uTilde) * r ^ 2 :=
    intervalIntegral.integral_pos (by linarith)
      ((((contDiff_kappaIndepSubBarrier P α (n := 1)).continuous.sub continuous_const).mul
        (continuous_pow 2)).continuousOn)
      (fun r hr ↦ mul_nonneg (by linarith [hψ_gt_uTilde r (Ioc_subset_Icc_self hr)]) (sq_nonneg r))
      ⟨P.ε + η / 2, ⟨by linarith, by linarith⟩, mul_pos
        (sub_pos.mpr (hψ_gt_uTilde (P.ε + η / 2) ⟨by linarith, by linarith⟩))
        (sq_pos_of_pos (by linarith [P.ε_pos]))⟩
  by_contra hnot; push Not at hnot; obtain ⟨t_bad, ht_bad, hs_bad⟩ := hnot
  have hs₀_gt : P.ε + η < s 0 := by
    have hle : η ≤ (s 0 - P.ε) / 2 := by
      dsimp only [η]; rw [hη_def]; exact div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    linarith [hsol.ε_lt_s_zero]
  obtain ⟨t₀, ht₀_pos, hst₀_eq, hbefore⟩ :=
    exists_first_hit_le_3D hsol.contDiffOn_s.continuousOn hs₀_gt ht_bad (by linarith)
  have hs_diff_t₀ : DifferentiableAt ℝ s t₀ :=
    (hsol.contDiffOn_s.differentiableOn one_ne_zero t₀ ht₀_pos.le).differentiableAt
      (Ici_mem_nhds ht₀_pos)
  have hderiv_nonpos : deriv s t₀ ≤ 0 := by
    refine le_of_tendsto (hs_diff_t₀.hasDerivAt.tendsto_slope.mono_left
      (nhdsWithin_mono t₀ (s := Iio t₀) fun τ hτ ↦ ne_of_lt hτ)) ?_
    filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with τ hτ
    rw [slope_def_field, hst₀_eq]
    exact div_nonpos_of_nonneg_of_nonpos
      (by linarith [hbefore τ ⟨hτ.1.le, hτ.2⟩]) (sub_nonpos.mpr hτ.2.le)
  obtain ⟨_, hu_cont, _, _, _, _, _, hu_fb⟩ :=
    extractedRadialProfile_properties hsol ht₀_pos.le fun t ht ↦ hs_gt t ht.1
  have hfb := hu_fb t₀ ⟨ht₀_pos.le, le_rfl⟩
  rw [hs_diff_t₀.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t₀ ht₀_pos.le),
    hst₀_eq] at hfb
  have hint_le : ∫ r in P.ε..(P.ε + η), (kappaIndepSubBarrier P α r - P.uTilde) * r ^ 2 ≤
      ∫ r in P.ε..(P.ε + η), (extractedRadialProfile U r t₀ - P.uTilde) * r ^ 2 := by
    refine intervalIntegral.integral_mono_on (by linarith)
      ((((contDiff_kappaIndepSubBarrier P α (n := 1)).continuous.sub continuous_const).mul
        (continuous_pow 2)).intervalIntegrable P.ε (P.ε + η)) ?_ fun r hr ↦
      mul_le_mul_of_nonneg_right
        (by linarith [hsub_le t₀ ht₀_pos.le r ⟨hr.1, by linarith [hst₀_eq, hr.2]⟩]) (sq_nonneg r)
    have hu_cont_r : ContinuousOn (fun r ↦ extractedRadialProfile U r t₀) (Icc P.ε (P.ε + η)) :=
      hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun r hr ↦
        ⟨⟨ht₀_pos.le, le_rfl⟩, hr.1, by change r ≤ s t₀; linarith [hst₀_eq, hr.2]⟩
    exact (uIcc_of_le (by linarith : P.ε ≤ P.ε + η) ▸
      ((hu_cont_r.sub continuousOn_const).mul (continuous_pow 2).continuousOn)).intervalIntegrable
  linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (P.ε + η)) hderiv_nonpos,
    mul_pos P.μ_pos (hf_pos.trans_le hint_le)]

/-- Three-dimensional lift of the `\kappa`-independent shell-thickness lower bound: for any
classical three-dimensional solution on `EuclideanSpace ℝ (Fin 3)` whose initial radial profile
exceeds `\Gamma u_B / \lambda` on `[\varepsilon, s(0)]`, there exists `\eta \in (0, s(0) -
\varepsilon]` depending only on `(P, s(0), u_0)` such that `s(t) - \varepsilon \ge \eta` for all
`t \ge 0`. -/
theorem proposition_1_4_3D {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hsol : IsClassical3DSolution P κ u₀ U s)
    (hu₀_gt : ∀ r ∈ Icc P.ε (s 0), P.equilDensity < u₀ r) :
    ∃ η ∈ Ioc 0 (s 0 - P.ε), ∀ t ≥ 0, η ≤ s t - P.ε :=
  ⟨kappaIndepRadiusBound P (s 0) u₀,
    ⟨kappaIndepRadiusBound_pos P hsurv hsol.ε_lt_s_zero u₀,
      kappaIndepRadiusBound_le_sub P hsurv hsol.ε_lt_s_zero u₀⟩,
    proposition_1_4_explicit_3D hsurv hsol hu₀_gt⟩

/-! ### Uniform approximation by separated smooth solutions and weak IBP -/

private theorem approx_by_poly_of_injOn {α β : ℝ} {φ g : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Icc α β)) (hφ_inj : InjOn φ (Icc α β))
    (hg_cont : ContinuousOn g (Icc α β)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (c : ℕ → ℝ), ∀ x ∈ Icc α β,
      |g x - ∑ m ∈ Finset.range N, c m * φ x ^ m| < ε := by
  let X := Icc α β; let φMap : C(X, ℝ) := ⟨fun x ↦ φ x.1, hφ_cont.domRestrict⟩
  let gMap : C(X, ℝ) := ⟨fun x ↦ g x.1, hg_cont.domRestrict⟩
  let A : Subalgebra ℝ C(X, ℝ) := Algebra.adjoin ℝ {φMap}
  have hsep : A.SeparatesPoints := fun x y hxy ↦
    ⟨φMap, ⟨φMap, SetLike.mem_coe.mpr (Algebra.self_mem_adjoin_singleton ℝ φMap), rfl⟩,
      fun heq ↦ hxy (Subtype.ext (hφ_inj x.2 y.2 heq))⟩
  have hmem : gMap ∈ closure (A : Set C(X, ℝ)) := by
    rw [← Subalgebra.topologicalClosure_coe,
      ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep]; trivial
  obtain ⟨fMap, hfA, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  obtain ⟨p, rfl⟩ : fMap ∈ (Polynomial.aeval φMap : Polynomial ℝ →ₐ[ℝ] C(X, ℝ)).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact hfA
  refine ⟨p.natDegree + 1, p.coeff, fun x hx ↦ ?_⟩; let x' : X := ⟨x, hx⟩
  have hval : ((Polynomial.aeval φMap) p) x' =
      ∑ m ∈ Finset.range (p.natDegree + 1), p.coeff m * φ x ^ m := by
    rw [Polynomial.aeval_eq_sum_range, ContinuousMap.coe_sum, Finset.sum_apply]; rfl
  exact ((Real.dist_eq _ _ ▸ ContinuousMap.dist_apply_le_dist (f := gMap)
    (g := (Polynomial.aeval φMap) p) x').trans_lt hdist).trans_eq' (by rw [← hval]; rfl)

private theorem sin_mul_cos_pow_eq_list_sin (m : ℕ) :
    ∃ L : List (ℝ × ℕ), ∀ θ : ℝ,
      Real.sin θ * Real.cos θ ^ m = (L.map fun p ↦ p.1 * Real.sin ((p.2 + 1 : ℕ) * θ)).sum := by
  induction m with
  | zero => exact ⟨[(1, 0)], fun θ ↦ by simp⟩
  | succ m ih =>
    obtain ⟨L, hL⟩ := ih
    let step : ℝ × ℕ → List (ℝ × ℕ)
      | (c, 0) => [(c / 2, 1)]
      | (c, k + 1) => [(c / 2, k + 2), (c / 2, k)]
    refine ⟨L.flatMap step, fun θ ↦ ?_⟩; rw [pow_succ, ← mul_assoc, hL]; clear hL
    induction L with
    | nil => simp
    | cons hd tl ihtl =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, add_mul, ihtl]; congr 1
      rcases hd with ⟨c, _ | k⟩
      · simp only [step, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          zero_add, Nat.cast_one]
        rw [one_mul, show (↑(1 + 1 : ℕ) : ℝ) * θ = 2 * θ by push_cast; ring, Real.sin_two_mul]; ring
      · simp only [step, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have h1 := Real.sin_add (((k + 1 + 1 : ℕ) : ℝ) * θ) θ
        have h2 := Real.sin_sub (((k + 1 + 1 : ℕ) : ℝ) * θ) θ
        rw [show ((k + 1 + 1 : ℕ) : ℝ) * θ + θ = ((k + 2 + 1 : ℕ) : ℝ) * θ by push_cast; ring] at h1
        rw [show ((k + 1 + 1 : ℕ) : ℝ) * θ - θ = ((k + 1 : ℕ) : ℝ) * θ by push_cast; ring] at h2
        rw [show c / 2 * Real.sin (↑(k + 2 + 1) * θ) + c / 2 * Real.sin (↑(k + 1) * θ) =
          (c / 2) * (Real.sin (↑(k + 2 + 1) * θ) + Real.sin (↑(k + 1) * θ)) by ring, h1, h2]; ring

private theorem approx_dirichlet_sin_list {a b : ℝ} (hab : a < b) {h₀ : ℝ → ℝ}
    (hh₀ : ContinuousOn h₀ (Icc a b)) {ε : ℝ} (hε : 0 < ε)
    (ha : |h₀ a| ≤ ε / 4) (hb : |h₀ b| ≤ ε / 4) :
    ∃ L : List (ℝ × ℕ), ∀ r ∈ Icc a b,
      |h₀ r - (L.map fun p ↦ p.1 * Real.sin ((p.2 + 1 : ℕ) * Real.pi * (r - a) / (b - a))).sum| ≤
        3 * ε / 4 := by
  have hlen : 0 < b - a := sub_pos.mpr hab
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp
    (hh₀ a ⟨le_rfl, hab.le⟩) (ε / 8) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp
    (hh₀ b ⟨hab.le, le_rfl⟩) (ε / 8) (by positivity)
  set δ := min ((b - a) / 3) (min δ₁ δ₂)
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min hδ₁_pos hδ₂_pos)
  let χ : ℝ → ℝ := fun r ↦
    max 0 (min 1 (min ((r - (a + δ / 2)) / (δ / 2)) (((b - δ / 2) - r) / (δ / 2))))
  have hχ_cont : Continuous χ := continuous_const.max (continuous_const.min
    (((continuous_id.sub continuous_const).div_const _).min
      ((continuous_const.sub continuous_id).div_const _)))
  have hχ_err : ∀ r ∈ Icc a b, |h₀ r - χ r * h₀ r| ≤ 3 * ε / 8 := fun r hr ↦ by
    have hχb : 0 ≤ χ r ∧ χ r ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    rw [show h₀ r - χ r * h₀ r = (1 - χ r) * h₀ r by ring, abs_mul, abs_of_nonneg (by linarith)]
    by_cases hmid : a + δ ≤ r ∧ r ≤ b - δ
    · have h1 : 1 ≤ (r - (a + δ / 2)) / (δ / 2) := (one_le_div (half_pos hδ_pos)).mpr (by linarith)
      have h2 : 1 ≤ ((b - δ / 2) - r) / (δ / 2) := (one_le_div (half_pos hδ_pos)).mpr (by linarith)
      simp only [χ, min_eq_left (le_min h1 h2), max_eq_right zero_le_one, sub_self, zero_mul]
      positivity
    · have hsmall : |h₀ r| < 3 * ε / 8 := by
        rcases not_and_or.mp hmid with hlt | hgt <;> [push Not at hlt; push Not at hgt]
        · have hc := Real.dist_eq _ _ ▸ hδ₁ hr (by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
            exact (by linarith : r - a < δ).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
          linarith [abs_sub_abs_le_abs_sub (h₀ r) (h₀ a)]
        · have hc := Real.dist_eq _ _ ▸ hδ₂ hr (by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.2)]
            exact (by linarith : -(r - b) < δ).trans_le
              ((min_le_right _ _).trans (min_le_right _ _)))
          linarith [abs_sub_abs_le_abs_sub (h₀ r) (h₀ b)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hsmall.le
  let θ : ℝ → ℝ := fun r ↦ Real.pi * (r - a) / (b - a)
  set θ₀ := Real.pi * (δ / 2) / (b - a)
  have hθ₀_pos : 0 < θ₀ := div_pos (mul_pos Real.pi_pos (half_pos hδ_pos)) hlen
  have hθ₀_lt_half : θ₀ < Real.pi / 2 := by
    dsimp only [θ₀]; rw [div_lt_div_iff₀ hlen zero_lt_two]
    nlinarith [Real.pi_pos, (min_le_left _ _ : δ ≤ (b - a) / 3)]
  set sMin := Real.sin θ₀
  have hsMin_pos : 0 < sMin := Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (by linarith [Real.pi_pos])
  let q : ℝ → ℝ := fun r ↦ χ r * h₀ r / max sMin (Real.sin (θ r))
  have hq_cont : ContinuousOn q (Icc a b) :=
    (hχ_cont.continuousOn.mul hh₀).div ((continuous_const.max (Real.continuous_sin.comp
      ((continuous_const.mul (continuous_id.sub continuous_const)).div_const _))).continuousOn)
      fun _ _ ↦ (hsMin_pos.trans_le (le_max_left _ _)).ne'
  have hsin_q : ∀ r ∈ Icc a b, Real.sin (θ r) * q r = χ r * h₀ r := fun r _ ↦ by
    by_cases hsupp : a + δ / 2 ≤ r ∧ r ≤ b - δ / 2
    · have hθ_lo : θ₀ ≤ θ r := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le) hlen.le
      have hθ_hi : θ r ≤ Real.pi - θ₀ := by
        dsimp only [θ₀, θ]
        rw [show Real.pi - Real.pi * (δ / 2) / (b - a) =
          Real.pi * (b - δ / 2 - a) / (b - a) by field_simp [hlen.ne']; ring]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le) hlen.le
      have hsin_ge : sMin ≤ Real.sin (θ r) := by
        rcases le_total (θ r) (Real.pi / 2) with hle | hge
        · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hle hθ_lo
        · rw [← Real.sin_pi_sub (θ r)]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
            (by linarith)
      dsimp only [q]; rw [max_eq_right hsin_ge, mul_div_cancel₀ _ (hsMin_pos.trans_le hsin_ge).ne']
    · have hχ0 : χ r = 0 := by
        rcases not_and_or.mp hsupp with hlt | hgt <;> [push Not at hlt; push Not at hgt]
        · exact le_antisymm (max_le le_rfl ((min_le_right _ _).trans ((min_le_left _ _).trans
            (div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hδ_pos).le)))) (le_max_left _ _)
        · exact le_antisymm (max_le le_rfl ((min_le_right _ _).trans ((min_le_right _ _).trans
            (div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hδ_pos).le)))) (le_max_left _ _)
      simp [q, hχ0]
  have hcos_inj : InjOn (fun r ↦ Real.cos (θ r)) (Icc a b) := fun x hx y hy hxy ↦ by
    have hθ_mem : ∀ z ∈ Icc a b, θ z ∈ Icc 0 Real.pi := fun _ hz ↦
      ⟨div_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hz.1)) hlen.le,
        (div_le_iff₀ hlen).mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hz.2 a) Real.pi_pos.le)⟩
    have hθ_eq := Real.strictAntiOn_cos.injOn (hθ_mem x hx) (hθ_mem y hy) hxy
    dsimp only [θ] at hθ_eq
    linarith [mul_left_cancel₀ Real.pi_pos.ne' ((div_left_inj₀ hlen.ne').mp hθ_eq)]
  obtain ⟨N, bCoeff, hbApprox⟩ := approx_by_poly_of_injOn (Real.continuous_cos.comp
    ((continuous_const.mul (continuous_id.sub continuous_const)).div_const _)).continuousOn
    hcos_inj hq_cont (show 0 < 3 * ε / 8 by positivity)
  have hlist_ex : ∀ K : ℕ, ∃ L : List (ℝ × ℕ), ∀ ang : ℝ,
      ∑ m ∈ Finset.range K, bCoeff m * (Real.sin ang * Real.cos ang ^ m) =
        (L.map fun p ↦ p.1 * Real.sin ((p.2 + 1 : ℕ) * ang)).sum := by
    intro K; induction K with
    | zero => exact ⟨[], fun _ ↦ by simp⟩
    | succ n ih =>
      obtain ⟨L₁, hL₁⟩ := ih; obtain ⟨L₂, hL₂⟩ := sin_mul_cos_pow_eq_list_sin n
      refine ⟨L₁ ++ L₂.map (fun p ↦ (bCoeff n * p.1, p.2)), fun ang ↦ ?_⟩
      rw [Finset.sum_range_succ, hL₁, hL₂ ang, List.map_append, List.sum_append, List.map_map]
      congr 1; clear hL₁ hL₂
      induction L₂ with
      | nil => simp
      | cons hd tl ihtl =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, mul_add]
        dsimp only [Function.comp_apply]; rw [← ihtl]; ring
  obtain ⟨L, hL⟩ := hlist_ex N
  refine ⟨L, fun r hr ↦ ?_⟩
  have hsum_eq : (L.map fun p ↦ p.1 * Real.sin ((p.2 + 1 : ℕ) * Real.pi * (r - a) / (b - a))).sum =
      Real.sin (θ r) * ∑ m ∈ Finset.range N, bCoeff m * Real.cos (θ r) ^ m := by
    simp_rw [show ∀ k : ℕ, (k + 1 : ℕ) * Real.pi * (r - a) / (b - a) = (k + 1 : ℕ) * θ r from
      fun _ ↦ by dsimp only [θ]; ring, ← hL (θ r), Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsum_eq]
  have hprod_err : |χ r * h₀ r -
      Real.sin (θ r) * ∑ m ∈ Finset.range N, bCoeff m * Real.cos (θ r) ^ m| ≤ 3 * ε / 8 := by
    rw [← hsin_q r hr, ← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans (hbApprox r hr).le
  linarith [abs_sub_le (h₀ r) (χ r * h₀ r)
    (Real.sin (θ r) * ∑ m ∈ Finset.range N, bCoeff m * Real.cos (θ r) ^ m), hχ_err r hr]

private def IsHomogSepMode (κ lam : ℝ) (R T : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ R ∧ ContDiff ℝ ∞ T ∧
    ∀ r τ, κ * (R r * deriv T τ) = deriv (deriv R) r * T τ - lam * (R r * T τ)

private def evalModes (E : ℝ) (L : List ((ℝ → ℝ) × (ℝ → ℝ))) (r τ : ℝ) : ℝ :=
  E + (L.map fun m ↦ m.1 r * m.2 τ).sum

private def evalModesDerivT (L : List ((ℝ → ℝ) × (ℝ → ℝ))) (r τ : ℝ) : ℝ :=
  (L.map fun m ↦ m.1 r * deriv m.2 τ).sum

private theorem evalModes_properties {P : AngiogenesisParams} {κ : ℝ}
    {L : List ((ℝ → ℝ) × (ℝ → ℝ))} (hL : ∀ m ∈ L, IsHomogSepMode κ P.lam m.1 m.2) :
    let W := evalModes P.equilDensity L
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ W p.1 p.2) ∧
      (∀ r τ, HasDerivAt (fun θ ↦ W r θ) (evalModesDerivT L r τ) τ) ∧
      (∀ r τ, κ * evalModesDerivT L r τ =
        deriv (deriv (fun ρ ↦ W ρ τ)) r - P.lam * W r τ + P.Γ * P.uB) := by
  let S : List ((ℝ → ℝ) × (ℝ → ℝ)) → ℝ → ℝ → ℝ := fun M r τ ↦ (M.map fun m ↦ m.1 r * m.2 τ).sum
  have hS : ∀ M : List ((ℝ → ℝ) × (ℝ → ℝ)), (∀ m ∈ M, IsHomogSepMode κ P.lam m.1 m.2) →
      ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ S M p.1 p.2) ∧
        (∀ r τ, HasDerivAt (fun θ ↦ S M r θ) (evalModesDerivT M r τ) τ) ∧
        (∀ r τ, deriv (fun ρ ↦ S M ρ τ) r = (M.map fun m ↦ deriv m.1 r * m.2 τ).sum) ∧
        (∀ r τ, κ * evalModesDerivT M r τ = deriv (deriv (fun ρ ↦ S M ρ τ)) r - P.lam * S M r τ) :=
    fun M hM ↦ by
    induction M with
    | nil =>
      exact ⟨contDiff_const, fun _ _ ↦ by simpa [S, evalModesDerivT] using hasDerivAt_const _ _,
        fun _ _ ↦ by simp [S], fun _ _ ↦ by simp [S, evalModesDerivT]⟩
    | cons hd tl ih =>
      obtain ⟨hR_cd, hT_cd, hpde_hd⟩ := hM hd List.mem_cons_self
      obtain ⟨htl_cd, htl_dt, htl_dr1, htl_pde⟩ := ih fun m hm ↦ hM m (List.mem_cons_of_mem _ hm)
      have hdr1 : ∀ r τ, deriv (fun ρ ↦ S (hd :: tl) ρ τ) r =
          ((hd :: tl).map fun m ↦ deriv m.1 r * m.2 τ).sum := fun r τ ↦ by
        have htl_r : ContDiff ℝ ∞ (fun ρ ↦ S tl ρ τ) :=
          htl_cd.comp (contDiff_id.prodMk contDiff_const)
        simpa [S, htl_dr1] using (((hR_cd.differentiable (by simp) r).hasDerivAt.mul_const
          (hd.2 τ)).fun_add (htl_r.differentiable (by simp) r).hasDerivAt).deriv
      have hdr2 : ∀ r τ, deriv (deriv (fun ρ ↦ S (hd :: tl) ρ τ)) r =
          deriv (deriv hd.1) r * hd.2 τ + deriv (deriv (fun ρ ↦ S tl ρ τ)) r := fun r τ ↦ by
        rw [show deriv (fun ρ ↦ S (hd :: tl) ρ τ) = fun x ↦
            deriv hd.1 x * hd.2 τ + deriv (fun ρ ↦ S tl ρ τ) x from funext fun x ↦ by
          rw [hdr1, List.map_cons, List.sum_cons, ← htl_dr1]]
        have htl_r : ContDiff ℝ ∞ (fun ρ ↦ S tl ρ τ) :=
          htl_cd.comp (contDiff_id.prodMk contDiff_const)
        exact (((contDiff_infty_iff_deriv.mp hR_cd).2.differentiable
          (by simp) r).hasDerivAt.mul_const (hd.2 τ) |>.add
          ((contDiff_infty_iff_deriv.mp htl_r).2.differentiable (by simp) r).hasDerivAt).deriv
      refine ⟨((hR_cd.comp contDiff_fst).mul (hT_cd.comp contDiff_snd)).add htl_cd,
        fun r τ ↦ (((hT_cd.differentiable (by simp) τ).hasDerivAt.const_mul (hd.1 r)).add
          (htl_dt r τ) : HasDerivAt (fun θ ↦ hd.1 r * hd.2 θ + S tl r θ) _ τ),
        hdr1, fun r τ ↦ ?_⟩
      rw [hdr2]; have h1 := hpde_hd r τ; have h2 := htl_pde r τ
      simp only [S, evalModesDerivT, List.map_cons, List.sum_cons] at h2 ⊢; linarith
  obtain ⟨hS_cd, hS_dt, _, hS_pde⟩ := hS L hL
  have hlamE : P.lam * P.equilDensity = P.Γ * P.uB := by
    rw [AngiogenesisParams.equilDensity_def, mul_div_cancel₀ _ P.lam_pos.ne']
  refine ⟨contDiff_const.add hS_cd, fun r τ ↦ by
      simpa [evalModes, S] using (hS_dt r τ).const_add P.equilDensity,
    fun r τ ↦ ?_⟩
  rw [show deriv (fun ρ ↦ evalModes P.equilDensity L ρ τ) = deriv (fun ρ ↦ S L ρ τ) from
    funext fun ρ ↦ deriv_const_add P.equilDensity (f := fun x ↦ S L x τ), evalModes]
  linarith [hS_pde r τ]

private theorem evalModes_int_eq {P : AngiogenesisParams} {κ : ℝ}
    {L : List ((ℝ → ℝ) × (ℝ → ℝ))} (hL : ∀ m ∈ L, IsHomogSepMode κ P.lam m.1 m.2)
    {a b τ₁ τ₂ : ℝ} (hab : a ≤ b) (hτ : τ₁ ≤ τ₂) {ζ : ℝ → ℝ} (hζ : ContinuousOn ζ (Icc a b)) :
    let W := evalModes P.equilDensity L
    κ * ((∫ r in a..b, ζ r * W r τ₂) - (∫ r in a..b, ζ r * W r τ₁)) =
      ∫ τ in τ₁..τ₂, ∫ r in a..b,
        ζ r * (deriv (deriv (fun ρ ↦ W ρ τ)) r - P.lam * W r τ + P.Γ * P.uB) := by
  intro W; obtain ⟨hW_cd, hW_dt, hW_pde⟩ := evalModes_properties hL
  have hW_dt_cont : Continuous fun p : ℝ × ℝ ↦ evalModesDerivT L p.1 p.2 := by
    have hlist : ∀ M : List ((ℝ → ℝ) × (ℝ → ℝ)), (∀ m ∈ M, IsHomogSepMode κ P.lam m.1 m.2) →
        Continuous fun p : ℝ × ℝ ↦ evalModesDerivT M p.1 p.2 := fun M hM ↦ by
      induction M with
      | nil => simpa [evalModesDerivT] using continuous_const
      | cons hd tl ih =>
        obtain ⟨hR, hT, _⟩ := hM hd List.mem_cons_self
        simp only [evalModesDerivT, List.map_cons, List.sum_cons]
        exact ((hR.continuous.comp continuous_fst).mul
          ((contDiff_infty_iff_deriv.mp hT).2.continuous.comp continuous_snd)).add
          (ih fun m hm ↦ hM m (List.mem_cons_of_mem _ hm))
    exact hlist L hL
  let F : ℝ × ℝ → ℝ := fun p ↦ ζ p.1 * (κ * evalModesDerivT L p.1 p.2)
  have hF_cont : ContinuousOn F (Icc a b ×ˢ Icc τ₁ τ₂) :=
    (hζ.comp continuousOn_fst (fun _ hp ↦ hp.1 :
      MapsTo Prod.fst (Icc a b ×ˢ Icc τ₁ τ₂) (Icc a b))).mul
      (continuousOn_const.mul hW_dt_cont.continuousOn)
  have hF_int : Integrable F ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc τ₁ τ₂))) := by
    rw [Measure.prod_restrict]
    exact ((hF_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)).integrable
  have hswap := MeasureTheory.integral_integral_swap (f := fun r τ ↦ F (r, τ)) hF_int
  have hinner : ∀ r ∈ Icc a b,
      κ * (ζ r * W r τ₂ - ζ r * W r τ₁) = ∫ τ in τ₁..τ₂, F (r, τ) := fun r hr ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := τ₁) (b := τ₂)
      (f := fun τ ↦ κ * (ζ r * W r τ)) (f' := fun τ ↦ F (r, τ))
      (fun τ _ ↦ ((((hW_dt r τ).const_mul (ζ r)).const_mul κ).congr_deriv
        (by dsimp only [F]; ring)))
      ((hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ' ↦
        ⟨hr, uIcc_of_le hτ ▸ hτ'⟩).intervalIntegrable)
    linarith [hftc]
  have hi_slice : ∀ τ, IntervalIntegrable (fun r ↦ ζ r * W r τ) volume a b := fun τ ↦
    (uIcc_of_le hab ▸ (hζ.mul (hW_cd.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn)).intervalIntegrable
  have h1 : κ * ((∫ r in a..b, ζ r * W r τ₂) - ∫ r in a..b, ζ r * W r τ₁) =
      ∫ r in a..b, κ * (ζ r * W r τ₂ - ζ r * W r τ₁) := by
    rw [← intervalIntegral.integral_sub (hi_slice τ₂) (hi_slice τ₁),
      ← intervalIntegral.integral_const_mul]
  rw [h1, intervalIntegral.integral_congr fun r hr ↦ hinner r (uIcc_of_le hab ▸ hr)]
  have hlhs : (∫ r in a..b, ∫ τ in τ₁..τ₂, F (r, τ)) =
      ∫ x in Ioc a b, ∫ y in Ioc τ₁ τ₂, F (x, y) := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ intervalIntegral.integral_of_le hτ
  have hrhs : (∫ τ in τ₁..τ₂, ∫ r in a..b,
        ζ r * (deriv (deriv (fun ρ ↦ W ρ τ)) r - P.lam * W r τ + P.Γ * P.uB)) =
      ∫ y in Ioc τ₁ τ₂, ∫ x in Ioc a b, F (x, y) := by
    rw [intervalIntegral.integral_of_le hτ]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by
      dsimp only [F]; rw [← hW_pde r τ]
  rw [hlhs, hrhs, hswap]

private theorem isHomogSepMode_sinh {P : AngiogenesisParams} {κ : ℝ} (_hκ : 0 ≤ κ)
    {a b : ℝ} (m : ℕ) (c σ r₀ : ℝ) (hσ : σ ^ 2 = 1) :
    IsHomogSepMode κ P.lam
      (fun r ↦ c * Real.sinh (Real.sqrt (P.lam + κ * (m : ℝ)) * (σ * (r - r₀))) /
        Real.sinh (Real.sqrt (P.lam + κ * (m : ℝ)) * (b - a)))
      (fun τ ↦ Real.exp ((m : ℝ) * τ)) := by
  let freq := Real.sqrt (P.lam + κ * (m : ℝ))
  have hfreq_sq : freq * freq = P.lam + κ * (m : ℝ) :=
    Real.mul_self_sqrt (by positivity [P.lam_pos, _hκ])
  refine ⟨(contDiff_const.mul (Real.contDiff_sinh.comp
      (contDiff_const.mul (contDiff_const.mul (contDiff_id.sub contDiff_const))))).div_const _,
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id), fun r τ ↦ ?_⟩
  have hdT : HasDerivAt (fun θ ↦ Real.exp ((m : ℝ) * θ)) ((m : ℝ) * Real.exp ((m : ℝ) * τ)) τ :=
    (((hasDerivAt_id' τ).const_mul (m : ℝ)).exp).congr_deriv (by ring)
  have hlin : ∀ x, HasDerivAt (fun ρ ↦ freq * (σ * (ρ - r₀))) (freq * σ) x := fun x ↦
    ((((hasDerivAt_id' x).sub_const r₀).const_mul σ).const_mul freq).congr_deriv (by ring)
  have hdR1 : ∀ x, HasDerivAt
      (fun ρ ↦ c * Real.sinh (freq * (σ * (ρ - r₀))) / Real.sinh (freq * (b - a)))
      (c * freq * σ * Real.cosh (freq * (σ * (x - r₀))) / Real.sinh (freq * (b - a))) x :=
    fun x ↦ ((((hlin x).sinh).const_mul c).div_const _).congr_deriv (by ring)
  have hdR2 : HasDerivAt
      (deriv (fun ρ ↦ c * Real.sinh (freq * (σ * (ρ - r₀))) / Real.sinh (freq * (b - a))))
      (c * (freq * freq) * σ ^ 2 * Real.sinh (freq * (σ * (r - r₀))) /
        Real.sinh (freq * (b - a))) r := by
    rw [show deriv (fun ρ ↦ c * Real.sinh (freq * (σ * (ρ - r₀))) / Real.sinh (freq * (b - a))) =
        fun x ↦ c * freq * σ * Real.cosh (freq * (σ * (x - r₀))) /
          Real.sinh (freq * (b - a)) from funext fun x ↦ (hdR1 x).deriv]
    exact ((((hlin r).cosh).const_mul (c * freq * σ)).div_const _).congr_deriv (by ring)
  rw [hdT.deriv, hdR2.deriv, hfreq_sq, hσ]; ring

private theorem isHomogSepMode_dirichlet {P : AngiogenesisParams} {κ : ℝ} (hκ : 0 < κ)
    {a b τ₁ : ℝ} (c : ℝ) (k : ℕ) :
    IsHomogSepMode κ P.lam
      (fun r ↦ c * Real.sin ((((k + 1 : ℕ) : ℝ) * Real.pi / (b - a)) * (r - a)))
      (fun τ ↦ Real.exp (-((((((k + 1 : ℕ) : ℝ) * Real.pi / (b - a)) ^ 2 + P.lam) / κ)) *
        (τ - τ₁))) := by
  let α := ((k + 1 : ℕ) : ℝ) * Real.pi / (b - a)
  refine ⟨contDiff_const.mul (Real.contDiff_sin.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))),
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)), fun r τ ↦ ?_⟩
  have hlinT : HasDerivAt (fun θ ↦ -((α ^ 2 + P.lam) / κ) * (θ - τ₁))
      (-((α ^ 2 + P.lam) / κ)) τ :=
    (((hasDerivAt_id' τ).sub_const τ₁).const_mul (-((α ^ 2 + P.lam) / κ))).congr_deriv (by ring)
  have hdT : HasDerivAt (fun θ ↦ Real.exp (-((α ^ 2 + P.lam) / κ) * (θ - τ₁)))
      (-((α ^ 2 + P.lam) / κ) * Real.exp (-((α ^ 2 + P.lam) / κ) * (τ - τ₁))) τ :=
    (hlinT.exp).congr_deriv (by ring)
  have hlin : ∀ x, HasDerivAt (fun ρ ↦ α * (ρ - a)) α x := fun x ↦
    (((hasDerivAt_id' x).sub_const a).const_mul α).congr_deriv (by ring)
  have hdR1 : ∀ x, HasDerivAt (fun ρ ↦ c * Real.sin (α * (ρ - a)))
      (c * α * Real.cos (α * (x - a))) x := fun x ↦
    (((hlin x).sin).const_mul c).congr_deriv (by ring)
  have hdR2 : HasDerivAt (deriv (fun ρ ↦ c * Real.sin (α * (ρ - a))))
      (-c * α ^ 2 * Real.sin (α * (r - a))) r := by
    rw [show deriv (fun ρ ↦ c * Real.sin (α * (ρ - a))) =
        fun x ↦ c * α * Real.cos (α * (x - a)) from funext fun x ↦ (hdR1 x).deriv]
    exact (((hlin r).cos).const_mul (c * α)).congr_deriv (by ring)
  rw [hdT.deriv, hdR2.deriv]
  change κ * (c * Real.sin (α * (r - a)) *
      (-((α ^ 2 + P.lam) / κ) * Real.exp (-((α ^ 2 + P.lam) / κ) * (τ - τ₁)))) =
    (-c * α ^ 2 * Real.sin (α * (r - a))) * Real.exp (-((α ^ 2 + P.lam) / κ) * (τ - τ₁)) -
      P.lam * (c * Real.sin (α * (r - a)) * Real.exp (-((α ^ 2 + P.lam) / κ) * (τ - τ₁)))
  field_simp [hκ.ne']; ring

private theorem radial_3D_rect_comp {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsClassical3DSolution P κ u₀ U s) {a b τ₁ τ₂ : ℝ} (hτ₁₂ : τ₁ < τ₂)
    {v w : ℝ → ℝ → ℝ} (hv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 p.2) (Icc a b ×ˢ Icc τ₁ τ₂))
    (hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) (Icc a b ×ˢ Icc τ₁ τ₂))
    (h_init : ∀ r ∈ Icc a b, v r τ₁ ≤ w r τ₁)
    (h_bc : ∀ τ ∈ Ioc τ₁ τ₂, v a τ ≤ w a τ ∧ v b τ ≤ w b τ)
    (hv_r1 : ∀ τ ∈ Ioc τ₁ τ₂, ∀ r ∈ Ioo a b, DifferentiableAt ℝ (fun ρ ↦ v ρ τ) r)
    (hw_r1 : ∀ τ ∈ Ioc τ₁ τ₂, ∀ r ∈ Ioo a b, DifferentiableAt ℝ (fun ρ ↦ w ρ τ) r)
    (hv_r2 : ∀ τ ∈ Ioc τ₁ τ₂, ∀ r ∈ Ioo a b, DifferentiableAt ℝ (deriv (fun ρ ↦ v ρ τ)) r)
    (hw_r2 : ∀ τ ∈ Ioc τ₁ τ₂, ∀ r ∈ Ioo a b, DifferentiableAt ℝ (deriv (fun ρ ↦ w ρ τ)) r)
    (hv_dt : ∀ τ ∈ Ioc τ₁ τ₂, ∀ r ∈ Ioo a b, DifferentiableAt ℝ (fun θ ↦ v r θ) τ)
    (hw_dt : ∀ τ ∈ Ioc τ₁ τ₂, ∀ r ∈ Ioo a b, DifferentiableAt ℝ (fun θ ↦ w r θ) τ)
    (h_pde : ∀ τ ∈ Ioc τ₁ τ₂, ∀ r ∈ Ioo a b,
      κ * deriv (fun θ ↦ v r θ) τ - deriv (deriv (fun ρ ↦ v ρ τ)) r + P.lam * v r τ ≤
        κ * deriv (fun θ ↦ w r θ) τ - deriv (deriv (fun ρ ↦ w ρ τ)) r + P.lam * w r τ) :
    ∀ τ ∈ Icc τ₁ τ₂, ∀ r ∈ Icc a b, v r τ ≤ w r τ := by
  have hs_set : {p : ℝ × ℝ | p.2 ∈ Icc τ₁ τ₂ ∧ p.1 ∈ Icc a ((fun _ ↦ b) p.2)} =
      Icc a b ×ˢ Icc τ₁ τ₂ := by ext p; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
  exact parabolic_sub_super_comparison_radial (T₀ := τ₁) (T₁ := τ₂) (r₁ := a) (κ := κ)
    (s := fun _ ↦ b) (c := fun _ _ ↦ P.lam) hτ₁₂.le hsol.κ_pos continuousOn_const
    (fun _ _ _ _ ↦ P.lam_pos.le) (hs_set ▸ hv_cont) (hs_set ▸ hw_cont) h_init h_bc
    hv_r1 hw_r1 hv_r2 hw_r2 hv_dt hw_dt h_pde

private theorem sum_range_map_eq {N : ℕ} (f : ℕ → ℝ) :
    ((List.range N).map f).sum = ∑ m ∈ Finset.range N, f m := by
  induction N with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Finset.sum_range_succ, ih]

private theorem approx_radial_rect_by_modes {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsClassical3DSolution P κ u₀ U s) {T : ℝ} (hT : 0 ≤ T)
    (hs_gt : ∀ t ∈ Icc 0 T, P.ε < s t) {a b τ₁ τ₂ : ℝ} (ha : P.ε ≤ a) (hab : a < b)
    (hτ₁ : 0 < τ₁) (hτ₁₂ : τ₁ < τ₂) (hτ₂ : τ₂ ≤ T) (hb_le : ∀ τ ∈ Icc τ₁ τ₂, b ≤ s τ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : List ((ℝ → ℝ) × (ℝ → ℝ)),
      (∀ m ∈ L, IsHomogSepMode κ P.lam m.1 m.2) ∧
      (∀ τ ∈ Icc τ₁ τ₂, ∀ r ∈ Icc a b,
        |extractedRadialProfile U r τ - evalModes P.equilDensity L r τ| ≤ δ) := by
  let u := extractedRadialProfile U
  obtain ⟨_, hu_cont, _, _, hu_r2, hu_t, hu_pde, _⟩ :=
    extractedRadialProfile_properties hsol hT hs_gt
  have hu_rect_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc a b ×ˢ Icc τ₁ τ₂) :=
    hu_cont.mono fun _ hp ↦ ⟨⟨hτ₁.le.trans hp.2.1, hp.2.2.trans hτ₂⟩,
      ha.trans hp.1.1, hp.1.2.trans (hb_le _ hp.2)⟩
  have hlen_pos : 0 < b - a := sub_pos.mpr hab
  have hbdry_list : ∀ {g : ℝ → ℝ} (hg : ContinuousOn g (Icc τ₁ τ₂)) (σ r₀ r₁ r₂ : ℝ),
      σ ^ 2 = 1 → σ * (r₁ - r₀) = b - a → σ * (r₂ - r₀) = 0 →
      ∃ L : List ((ℝ → ℝ) × (ℝ → ℝ)), (∀ m ∈ L, IsHomogSepMode κ P.lam m.1 m.2) ∧
        (∀ τ ∈ Icc τ₁ τ₂, |(g τ - P.equilDensity) -
          (L.map fun m ↦ m.1 r₁ * m.2 τ).sum| < δ / 8) ∧
        (∀ τ, (L.map fun m ↦ m.1 r₂ * m.2 τ).sum = 0) := by
    intro g hg σ r₀ r₁ r₂ hσ hr₁ hr₂
    obtain ⟨N, c, hc⟩ := approx_by_poly_of_injOn (Real.continuous_exp.continuousOn)
      (fun _ _ _ _ h ↦ Real.exp_injective h)
      (hg.sub continuousOn_const : ContinuousOn (fun τ ↦ g τ - P.equilDensity) (Icc τ₁ τ₂))
      (show 0 < δ / 8 by linarith)
    let mk : ℕ → (ℝ → ℝ) × (ℝ → ℝ) := fun m ↦
      ((fun r ↦ c m * Real.sinh (Real.sqrt (P.lam + κ * (m : ℝ)) * (σ * (r - r₀))) /
          Real.sinh (Real.sqrt (P.lam + κ * (m : ℝ)) * (b - a))),
       (fun τ ↦ Real.exp ((m : ℝ) * τ)))
    refine ⟨(List.range N).map mk, fun m hm ↦ ?_, fun τ hτ ↦ ?_, fun τ ↦ ?_⟩
    · simp only [List.mem_map, List.mem_range] at hm; rcases hm with ⟨k, _, rfl⟩
      exact isHomogSepMode_sinh (P := P) (a := a) (b := b) hsol.κ_pos.le k (c k) σ r₀ hσ
    · have hsh_ne : ∀ k : ℕ, Real.sinh (Real.sqrt (P.lam + κ * (k : ℝ)) * (b - a)) ≠ 0 :=
        fun k ↦ (Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr
          (add_pos_of_pos_of_nonneg P.lam_pos (mul_nonneg hsol.κ_pos.le k.cast_nonneg)))
          hlen_pos)).ne'
      have hsum : ((List.map mk (List.range N)).map fun m ↦ m.1 r₁ * m.2 τ).sum =
          ∑ m ∈ Finset.range N, c m * Real.exp τ ^ m := by
        rw [List.map_map, sum_range_map_eq]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp only [Function.comp_apply, mk]
        rw [hr₁, mul_div_cancel_right₀ _ (hsh_ne m), ← Real.exp_nat_mul, mul_comm (m : ℝ) τ]
      rw [hsum]; exact hc τ hτ
    · rw [List.map_map]; refine List.sum_eq_zero fun y hy ↦ ?_
      simp only [List.mem_map, List.mem_range, Function.comp_apply, mk] at hy
      rcases hy with ⟨k, _, rfl⟩; rw [hr₂, mul_zero, Real.sinh_zero, mul_zero, zero_div, zero_mul]
  obtain ⟨La, hLa_hom, hLa_1, hLa_0⟩ :=
    hbdry_list (hu_rect_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hτ ↦
      ⟨⟨le_rfl, hab.le⟩, hτ⟩) (-1) b a b (by norm_num) (by ring) (by ring)
  obtain ⟨Lb, hLb_hom, hLb_1, hLb_0⟩ :=
    hbdry_list (hu_rect_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hτ ↦
      ⟨⟨hab.le, le_rfl⟩, hτ⟩) 1 a b a (by norm_num) (by ring) (by ring)
  let Lbdry := La ++ Lb
  have hLbdry_hom : ∀ m ∈ Lbdry, IsHomogSepMode κ P.lam m.1 m.2 := fun m hm ↦
    (List.mem_append.mp hm).elim (hLa_hom m) (hLb_hom m)
  let Wb := evalModes P.equilDensity Lbdry
  have hWb_a : ∀ τ ∈ Icc τ₁ τ₂, |u a τ - Wb a τ| < δ / 8 := fun τ hτ ↦ by
    rw [show u a τ - Wb a τ = (u a τ - P.equilDensity) - (La.map fun m ↦ m.1 a * m.2 τ).sum by
      simp only [Wb, evalModes, Lbdry, List.map_append, List.sum_append, hLb_0 τ]; ring]
    exact hLa_1 τ hτ
  have hWb_b : ∀ τ ∈ Icc τ₁ τ₂, |u b τ - Wb b τ| < δ / 8 := fun τ hτ ↦ by
    rw [show u b τ - Wb b τ = (u b τ - P.equilDensity) - (Lb.map fun m ↦ m.1 b * m.2 τ).sum by
      simp only [Wb, evalModes, Lbdry, List.map_append, List.sum_append, hLa_0 τ]; ring]
    exact hLb_1 τ hτ
  obtain ⟨hWb_cd, _, _⟩ := evalModes_properties hLbdry_hom
  let h₀ : ℝ → ℝ := fun r ↦ u r τ₁ - Wb r τ₁
  obtain ⟨Lsin, hLsin⟩ := approx_dirichlet_sin_list hab
    ((hu_rect_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hr ↦
      ⟨hr, left_mem_Icc.mpr hτ₁₂.le⟩).sub
      ((hWb_cd.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn))
    (show 0 < δ / 2 by linarith)
    (by simpa [h₀, show δ / 2 / 4 = δ / 8 by ring] using (hWb_a τ₁ (left_mem_Icc.mpr hτ₁₂.le)).le)
    (by simpa [h₀, show δ / 2 / 4 = δ / 8 by ring] using (hWb_b τ₁ (left_mem_Icc.mpr hτ₁₂.le)).le)
  let mki : ℝ × ℕ → (ℝ → ℝ) × (ℝ → ℝ) := fun p ↦
    ((fun r ↦ p.1 * Real.sin ((((p.2 + 1 : ℕ) : ℝ) * Real.pi / (b - a)) * (r - a))),
     (fun τ ↦ Real.exp (-(((((p.2 + 1 : ℕ) : ℝ) * Real.pi / (b - a)) ^ 2 + P.lam) / κ) *
       (τ - τ₁))))
  let Li : List ((ℝ → ℝ) × (ℝ → ℝ)) := Lsin.map mki
  have hW_hom : ∀ m ∈ Lbdry ++ Li, IsHomogSepMode κ P.lam m.1 m.2 := fun m hm ↦ by
    rcases List.mem_append.mp hm with h1 | h2
    · exact hLbdry_hom m h1
    · simp only [Li, List.mem_map] at h2; rcases h2 with ⟨p, _, rfl⟩
      exact isHomogSepMode_dirichlet hsol.κ_pos p.1 p.2
  refine ⟨Lbdry ++ Li, hW_hom, fun τ hτ r hr ↦ ?_⟩
  set W := evalModes P.equilDensity (Lbdry ++ Li)
  have hLi_a : ∀ θ, (Li.map fun m ↦ m.1 a * m.2 θ).sum = 0 := fun _ ↦ by
    rw [List.map_map]; refine List.sum_eq_zero fun y hy ↦ ?_
    simp only [List.mem_map, Function.comp_apply, mki] at hy; rcases hy with ⟨p, _, rfl⟩; simp
  have hLi_b : ∀ θ, (Li.map fun m ↦ m.1 b * m.2 θ).sum = 0 := fun _ ↦ by
    rw [List.map_map]; refine List.sum_eq_zero fun y hy ↦ ?_
    simp only [List.mem_map, Function.comp_apply, mki] at hy; rcases hy with ⟨p, _, rfl⟩
    rw [div_mul_cancel₀ _ hlen_pos.ne', Real.sin_nat_mul_pi, mul_zero, zero_mul]
  have hLi_init : ∀ x, (Li.map fun m ↦ m.1 x * m.2 τ₁).sum =
      (Lsin.map fun p ↦ p.1 * Real.sin ((p.2 + 1 : ℕ) * Real.pi * (x - a) / (b - a))).sum :=
    fun x ↦ by
    simp only [Li, List.map_map, Function.comp_def, mki]; congr 1
    apply List.map_congr_left; intro p _; rw [sub_self, mul_zero, Real.exp_zero, mul_one]; ring_nf
  have hW_a : ∀ θ ∈ Icc τ₁ τ₂, |u a θ - W a θ| ≤ δ := fun θ hθ ↦ by
    rw [show W a θ = Wb a θ by simp [W, Wb, evalModes, List.map_append, List.sum_append, hLi_a θ]]
    exact (hWb_a θ hθ).le.trans (by linarith)
  have hW_b : ∀ θ ∈ Icc τ₁ τ₂, |u b θ - W b θ| ≤ δ := fun θ hθ ↦ by
    rw [show W b θ = Wb b θ by simp [W, Wb, evalModes, List.map_append, List.sum_append, hLi_b θ]]
    exact (hWb_b θ hθ).le.trans (by linarith)
  have hW_init : ∀ x ∈ Icc a b, |u x τ₁ - W x τ₁| ≤ δ := fun x hx ↦ by
    rw [show u x τ₁ - W x τ₁ = h₀ x - (Lsin.map fun p ↦
        p.1 * Real.sin ((p.2 + 1 : ℕ) * Real.pi * (x - a) / (b - a))).sum by
      simp only [h₀, W, Wb, evalModes, List.map_append, List.sum_append, hLi_init x]; ring]
    exact (hLsin x hx).trans (by linarith)
  obtain ⟨hW_cd, hW_dt, hW_pde⟩ := evalModes_properties hW_hom
  have h_mem_dom : ∀ θ ∈ Ioc τ₁ τ₂, ∀ x ∈ Ioo a b, θ ∈ Ioc 0 T ∧ x ∈ Ioo P.ε (s θ) :=
    fun θ hθ x hx ↦ ⟨⟨hτ₁.trans hθ.1, hθ.2.trans hτ₂⟩, ha.trans_lt hx.1,
      hx.2.trans_le (hb_le θ ⟨hθ.1.le, hθ.2⟩)⟩
  have hW_r1 : ∀ θ (x : ℝ), DifferentiableAt ℝ (fun ρ ↦ W ρ θ) x := fun θ x ↦
    (hW_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) x
  have hW_r2 : ∀ θ (x : ℝ), DifferentiableAt ℝ (deriv (fun ρ ↦ W ρ θ)) x := fun θ x ↦
    (contDiff_infty_iff_deriv.mp (hW_cd.comp (contDiff_id.prodMk contDiff_const))).2.differentiable
      (by simp) x
  have hshift : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ∀ θ ∈ Icc τ₁ τ₂, ∀ x ∈ Icc a b, sgn * (u x θ - W x θ) ≤ δ := fun sgn hsgn ↦ by
    have hcomp := radial_3D_rect_comp hsol hτ₁₂
      (v := fun x θ ↦ sgn * u x θ) (w := fun x θ ↦ sgn * W x θ + δ)
      (continuousOn_const.mul hu_rect_cont)
      ((continuousOn_const.mul hW_cd.continuous.continuousOn).add continuousOn_const)
      (fun x hx ↦ by
        rcases abs_le.mp (hW_init x hx) with ⟨hl, hr⟩; rcases hsgn with rfl | rfl <;> linarith)
      (fun θ hθ ↦ by
        rcases abs_le.mp (hW_a θ ⟨hθ.1.le, hθ.2⟩) with ⟨hal, har⟩
        rcases abs_le.mp (hW_b θ ⟨hθ.1.le, hθ.2⟩) with ⟨hbl, hbr⟩
        rcases hsgn with rfl | rfl <;> exact ⟨by linarith, by linarith⟩)
      (fun θ hθ x hx ↦ ((hu_r2 θ (h_mem_dom θ hθ x hx).1 x
        (h_mem_dom θ hθ x hx).2).differentiableAt (by norm_num)).const_mul sgn)
      (fun θ _ x _ ↦ ((hW_r1 θ x).const_mul sgn).add_const δ)
      (fun θ hθ x hx ↦ by
        have hd := h_mem_dom θ hθ x hx
        have hev : deriv (fun ρ ↦ sgn * u ρ θ) =ᶠ[𝓝 x] fun ρ ↦ sgn * deriv (fun y ↦ u y θ) ρ := by
          filter_upwards [(isOpen_Ioo.mem_nhds hd.2)] with ρ hρ
          exact deriv_const_mul _ ((hu_r2 θ hd.1 ρ hρ).differentiableAt (by norm_num))
        exact (((((hu_r2 θ hd.1 x hd.2).derivWithin (m := 1) (by norm_num)).differentiableAt
          (by norm_num)).const_mul sgn)).congr_of_eventuallyEq hev)
      (fun θ _ x _ ↦ by
        rw [show deriv (fun ρ ↦ sgn * W ρ θ + δ) = fun ρ ↦ sgn * deriv (fun y ↦ W y θ) ρ from
          funext fun ρ ↦ by rw [deriv_add_const, deriv_const_mul _ (hW_r1 θ ρ)]]
        exact (hW_r2 θ x).const_mul sgn)
      (fun θ hθ x hx ↦ (hu_t θ (h_mem_dom θ hθ x hx).1 x (h_mem_dom θ hθ x hx).2).const_mul sgn)
      (fun θ _ x _ ↦ ((hW_dt x θ).differentiableAt.const_mul sgn).add_const δ)
      (fun θ hθ x hx ↦ by
        have hd := h_mem_dom θ hθ x hx
        have hpde_u := hu_pde θ hd.1 x hd.2; have hpde_W := hW_pde x θ
        have hu_t1 : deriv (fun σ ↦ sgn * u x σ) θ = sgn * deriv (fun σ ↦ u x σ) θ :=
          deriv_const_mul _ (hu_t θ hd.1 x hd.2)
        have hW_t1 :
            deriv (fun σ ↦ sgn * W x σ + δ) θ = sgn * evalModesDerivT (Lbdry ++ Li) x θ := by
          rw [deriv_add_const, deriv_const_mul _ (hW_dt x θ).differentiableAt, (hW_dt x θ).deriv]
        have hu_r2_eq : deriv (deriv (fun ρ ↦ sgn * u ρ θ)) x =
            sgn * deriv (deriv (fun ρ ↦ u ρ θ)) x := by
          have hev : deriv (fun ρ ↦ sgn * u ρ θ) =ᶠ[𝓝 x] fun ρ ↦ sgn * deriv (fun y ↦ u y θ) ρ := by
            filter_upwards [(isOpen_Ioo.mem_nhds hd.2)] with ρ hρ
            exact deriv_const_mul _ ((hu_r2 θ hd.1 ρ hρ).differentiableAt (by norm_num))
          rw [hev.deriv_eq]
          exact deriv_const_mul _ (((hu_r2 θ hd.1 x hd.2).derivWithin (m := 1)
            (by norm_num)).differentiableAt (by norm_num))
        have hW_r2_eq : deriv (deriv (fun ρ ↦ sgn * W ρ θ + δ)) x =
            sgn * deriv (deriv (fun ρ ↦ W ρ θ)) x := by
          rw [show deriv (fun ρ ↦ sgn * W ρ θ + δ) = fun ρ ↦ sgn * deriv (fun y ↦ W y θ) ρ from
            funext fun ρ ↦ by rw [deriv_add_const, deriv_const_mul _ (hW_r1 θ ρ)]]
          exact deriv_const_mul _ (hW_r2 θ x)
        rw [hu_t1, hW_t1, hu_r2_eq, hW_r2_eq]
        rcases hsgn with rfl | rfl <;> nlinarith [P.lam_pos, hδ])
    exact fun θ hθ x hx ↦ by linarith [hcomp θ hθ x hx]
  exact abs_sub_le_iff.mpr ⟨by linarith [hshift 1 (Or.inl rfl) τ hτ r hr],
    by linarith [hshift (-1) (Or.inr rfl) τ hτ r hr]⟩

/-- Continuity of a parametric interval integral `\tau \mapsto \int_a^b F(r, \tau)\,dr` when `F`
is jointly continuous on the compact rectangle `[a, b] \times [\tau_1, \tau_2]`. -/
theorem rect_int_continuousOn {a b τ₁ τ₂ : ℝ} (hab : a ≤ b) (hτ : τ₁ ≤ τ₂)
    {F : ℝ → ℝ → ℝ} (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Icc a b ×ˢ Icc τ₁ τ₂)) :
    ContinuousOn (fun τ ↦ ∫ r in a..b, F r τ) (Icc τ₁ τ₂) := by
  let FExt : ℝ → ℝ → ℝ := fun τ r ↦ F (max a (min b r)) (max τ₁ (min τ₂ τ))
  have hFExt : Continuous FExt.uncurry := hF.comp_continuous
    ((continuous_const.max (continuous_const.min continuous_snd)).prodMk
      (continuous_const.max (continuous_const.min continuous_fst)))
    fun _ ↦ ⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le hτ (min_le_left _ _)⟩⟩
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hFExt
    continuous_const).continuousOn.congr fun τ hτm ↦ intervalIntegral.integral_congr fun r hr ↦ by
    rw [uIcc_of_le hab] at hr
    simp [FExt, min_eq_right hr.2, max_eq_right hr.1, min_eq_right hτm.2, max_eq_right hτm.1]

/-- Weak parabolic integration-by-parts right-hand-side spatial-boundary and integral operator for
a `C^2` test profile `\zeta` on `[a, b]`. -/
def weakRhs (P : AngiogenesisParams) (a b : ℝ) (ζ ζ' ζ'' : ℝ → ℝ) (v : ℝ → ℝ → ℝ) (τ : ℝ) : ℝ :=
  -(ζ' b * v b τ - ζ' a * v a τ) +
    ∫ r in a..b, (ζ'' r * v r τ - P.lam * ζ r * v r τ + P.Γ * P.uB * ζ r)

/-- Definitional formula for `weakRhs`. -/
theorem weakRhs_def (P : AngiogenesisParams) (a b : ℝ) (ζ ζ' ζ'' : ℝ → ℝ) (v : ℝ → ℝ → ℝ)
    (τ : ℝ) :
    weakRhs P a b ζ ζ' ζ'' v τ =
      -(ζ' b * v b τ - ζ' a * v a τ) +
        ∫ r in a..b, (ζ'' r * v r τ - P.lam * ζ r * v r τ + P.Γ * P.uB * ζ r) := by
  unfold weakRhs; rfl

/-- Evaluation of `weakRhs`. -/
@[simp]
theorem weakRhs_apply (P : AngiogenesisParams) (a b : ℝ) (ζ ζ' ζ'' : ℝ → ℝ) (v : ℝ → ℝ → ℝ)
    (τ : ℝ) :
    weakRhs P a b ζ ζ' ζ'' v τ =
      -(ζ' b * v b τ - ζ' a * v a τ) +
        ∫ r in a..b, (ζ'' r * v r τ - P.lam * ζ r * v r τ + P.Γ * P.uB * ζ r) := by
  unfold weakRhs; rfl

private theorem continuousOn_weakRhs {P : AngiogenesisParams} {a b τ₁ τ₂ : ℝ} (hab : a ≤ b)
    (hτ₁₂ : τ₁ ≤ τ₂) {ζ ζ' ζ'' v : _} (hζ : ContinuousOn ζ (Icc a b))
    (hζ'' : ContinuousOn ζ'' (Icc a b))
    (hv : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 p.2) (Icc a b ×ˢ Icc τ₁ τ₂)) :
    ContinuousOn (weakRhs P a b ζ ζ' ζ'' v) (Icc τ₁ τ₂) := by
  have hv_pt : ∀ c ∈ Icc a b, ContinuousOn (fun τ ↦ v c τ) (Icc τ₁ τ₂) := fun c hc ↦
    hv.comp (continuousOn_const.prodMk continuousOn_id) fun _ hτ ↦ ⟨hc, hτ⟩
  have hζ1 : ContinuousOn (fun p : ℝ × ℝ ↦ ζ p.1) (Icc a b ×ˢ Icc τ₁ τ₂) :=
    hζ.comp continuousOn_fst fun _ hp ↦ hp.1
  have hζ''1 : ContinuousOn (fun p : ℝ × ℝ ↦ ζ'' p.1) (Icc a b ×ˢ Icc τ₁ τ₂) :=
    hζ''.comp continuousOn_fst fun _ hp ↦ hp.1
  have hint : ContinuousOn (fun τ ↦
      ∫ r in a..b, (ζ'' r * v r τ - P.lam * ζ r * v r τ + P.Γ * P.uB * ζ r)) (Icc τ₁ τ₂) :=
    rect_int_continuousOn hab hτ₁₂
      (((hζ''1.mul hv).sub ((continuousOn_const.mul hζ1).mul hv)).add (continuousOn_const.mul hζ1))
  have hc : ContinuousOn (fun τ ↦ -(ζ' b * v b τ - ζ' a * v a τ) +
      ∫ r in a..b, (ζ'' r * v r τ - P.lam * ζ r * v r τ + P.Γ * P.uB * ζ r)) (Icc τ₁ τ₂) :=
    (((continuousOn_const.mul (hv_pt b (right_mem_Icc.mpr hab))).sub
      (continuousOn_const.mul (hv_pt a (left_mem_Icc.mpr hab)))).neg).add hint
  exact hc.congr fun τ _ ↦ (weakRhs_apply P a b ζ ζ' ζ'' v τ).symm

private theorem weakRhs_slice_sub_le {P : AngiogenesisParams} {a b τ₁ τ₂ M_ζ M_ζ'' δ : ℝ}
    (hab : a ≤ b) {ζ ζ' ζ'' u W : _} (hζ : ContinuousOn ζ (Icc a b))
    (hζ'' : ContinuousOn ζ'' (Icc a b))
    (hu : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc a b ×ˢ Icc τ₁ τ₂))
    (hW : ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2) (Icc a b ×ˢ Icc τ₁ τ₂))
    (hM_ζ : ∀ r ∈ Icc a b, ‖ζ r‖ ≤ M_ζ) (hM_ζ'' : ∀ r ∈ Icc a b, ‖ζ'' r‖ ≤ M_ζ'')
    (hclose : ∀ τ ∈ Icc τ₁ τ₂, ∀ r ∈ Icc a b, |u r τ - W r τ| ≤ δ)
    (τ : ℝ) (hτ : τ ∈ Icc τ₁ τ₂) :
    |weakRhs P a b ζ ζ' ζ'' u τ - weakRhs P a b ζ ζ' ζ'' W τ| ≤
      (|ζ' b| + |ζ' a| + (b - a) * (max M_ζ'' 0 + P.lam * max M_ζ 0)) * δ := by
  have hu_r : ContinuousOn (fun r ↦ u r τ) (Icc a b) :=
    hu.comp (continuousOn_id.prodMk continuousOn_const) fun _ hr ↦ ⟨hr, hτ⟩
  have hW_r : ContinuousOn (fun r ↦ W r τ) (Icc a b) :=
    hW.comp (continuousOn_id.prodMk continuousOn_const) fun _ hr ↦ ⟨hr, hτ⟩
  have h_eq : ∀ v : ℝ → ℝ → ℝ, ContinuousOn (fun r ↦ v r τ) (Icc a b) →
      (∫ r in a..b, ζ'' r * v r τ - P.lam * ζ r * v r τ + P.Γ * P.uB * ζ r) =
      (∫ r in a..b, (ζ'' r - P.lam * ζ r) * v r τ) + ∫ r in a..b, P.Γ * P.uB * ζ r := by
    intro v hv_r
    rw [← intervalIntegral.integral_add
      (uIcc_of_le hab ▸ ((hζ''.sub (continuousOn_const.mul hζ)).mul hv_r)).intervalIntegrable
      ((uIcc_of_le hab ▸ hζ).intervalIntegrable.const_mul (P.Γ * P.uB))]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hnorm : |(∫ r in a..b, ζ'' r * u r τ - P.lam * ζ r * u r τ + P.Γ * P.uB * ζ r) -
      ∫ r in a..b, ζ'' r * W r τ - P.lam * ζ r * W r τ + P.Γ * P.uB * ζ r| ≤
      (b - a) * (max M_ζ'' 0 + P.lam * max M_ζ 0) * δ := by
    rw [h_eq u hu_r, h_eq W hW_r, add_sub_add_right_eq_sub, ← intervalIntegral.integral_sub
      (uIcc_of_le hab ▸ ((hζ''.sub (continuousOn_const.mul hζ)).mul hu_r)).intervalIntegrable
      (uIcc_of_le hab ▸ ((hζ''.sub (continuousOn_const.mul hζ)).mul hW_r)).intervalIntegrable,
      show (∫ r in a..b, (ζ'' r - P.lam * ζ r) * u r τ - (ζ'' r - P.lam * ζ r) * W r τ) =
        ∫ r in a..b, (ζ'' r - P.lam * ζ r) * (u r τ - W r τ) from
        intervalIntegral.integral_congr fun _ _ ↦ by ring]
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := fun r ↦ (ζ'' r - P.lam * ζ r) * (u r τ - W r τ))
      (C := (max M_ζ'' 0 + P.lam * max M_ζ 0) * δ) fun r hr ↦ by
      have hrm : r ∈ Icc a b := Ioc_subset_Icc_self (uIoc_of_le hab ▸ hr)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul ((abs_sub _ _).trans ?_) (hclose τ hτ r hrm) (abs_nonneg _)
        (add_nonneg (le_max_right _ _) (mul_nonneg P.lam_pos.le (le_max_right _ _)))
      rw [abs_mul, abs_of_pos P.lam_pos]
      exact add_le_add ((Real.norm_eq_abs _ ▸ hM_ζ'' r hrm).trans (le_max_left _ _))
        (mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _ ▸ hM_ζ r hrm).trans (le_max_left _ _))
          P.lam_pos.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at hn; linarith
  rw [weakRhs_apply, weakRhs_apply]
  have heq : -(ζ' b * u b τ - ζ' a * u a τ) +
      (∫ r in a..b, ζ'' r * u r τ - P.lam * ζ r * u r τ + P.Γ * P.uB * ζ r) -
      (-(ζ' b * W b τ - ζ' a * W a τ) +
      ∫ r in a..b, ζ'' r * W r τ - P.lam * ζ r * W r τ + P.Γ * P.uB * ζ r) =
      -(ζ' b * (u b τ - W b τ)) + ζ' a * (u a τ - W a τ) +
      ((∫ r in a..b, ζ'' r * u r τ - P.lam * ζ r * u r τ + P.Γ * P.uB * ζ r) -
      ∫ r in a..b, ζ'' r * W r τ - P.lam * ζ r * W r τ + P.Γ * P.uB * ζ r) := by ring
  rw [heq]
  have h2 := abs_add_le (-(ζ' b * (u b τ - W b τ)) + ζ' a * (u a τ - W a τ))
    ((∫ r in a..b, ζ'' r * u r τ - P.lam * ζ r * u r τ + P.Γ * P.uB * ζ r) -
      ∫ r in a..b, ζ'' r * W r τ - P.lam * ζ r * W r τ + P.Γ * P.uB * ζ r)
  have h3 := abs_add_le (-(ζ' b * (u b τ - W b τ))) (ζ' a * (u a τ - W a τ))
  rw [abs_neg, abs_mul, abs_mul] at h3
  have hba := mul_le_mul_of_nonneg_left (hclose τ hτ b (right_mem_Icc.mpr hab)) (abs_nonneg (ζ' b))
  have haa := mul_le_mul_of_nonneg_left (hclose τ hτ a (left_mem_Icc.mpr hab)) (abs_nonneg (ζ' a))
  nlinarith

/-- Weak parabolic integration-by-parts identity for a `C^2` Dirichlet spatial test profile `\zeta`
on any interior rectangle `[a, b] \times [\tau_1, \tau_2]` inside the active 3D tumor shell. -/
theorem weak_parabolic_radial_ibp_3D {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsClassical3DSolution P κ u₀ U s) {T : ℝ} (hT : 0 ≤ T)
    (hs_gt : ∀ t ∈ Icc 0 T, P.ε < s t) {a b τ₁ τ₂ : ℝ} (ha : P.ε ≤ a) (hab : a < b)
    (hτ₁ : 0 < τ₁) (hτ₁₂ : τ₁ < τ₂) (hτ₂ : τ₂ ≤ T) (hb_le : ∀ τ ∈ Icc τ₁ τ₂, b ≤ s τ)
    {ζ ζ' ζ'' : ℝ → ℝ} (hζ_cont : ContinuousOn ζ (Icc a b))
    (hζ'_cont : ContinuousOn ζ' (Icc a b)) (hζ''_cont : ContinuousOn ζ'' (Icc a b))
    (hζ_d1 : ∀ r ∈ Ioo a b, HasDerivAt ζ (ζ' r) r)
    (hζ_d2 : ∀ r ∈ Ioo a b, HasDerivAt ζ' (ζ'' r) r) (hζ_a : ζ a = 0) (hζ_b : ζ b = 0) :
    let u := extractedRadialProfile U
    κ * ((∫ r in a..b, ζ r * u r τ₂) - (∫ r in a..b, ζ r * u r τ₁)) =
      ∫ τ in τ₁..τ₂, weakRhs P a b ζ ζ' ζ'' u τ := by
  intro u
  obtain ⟨_, hu_cont, _, _, _, _, _, _⟩ := extractedRadialProfile_properties hsol hT hs_gt
  have hu_rect_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc a b ×ˢ Icc τ₁ τ₂) :=
    hu_cont.mono fun _ hp ↦ ⟨⟨hτ₁.le.trans hp.2.1, hp.2.2.trans hτ₂⟩,
      ha.trans hp.1.1, hp.1.2.trans (hb_le _ hp.2)⟩
  have hRHS_cont := continuousOn_weakRhs (P := P) (ζ' := ζ') hab.le hτ₁₂.le
    hζ_cont hζ''_cont hu_rect_cont
  obtain ⟨M_ζ, hM_ζ⟩ := isCompact_Icc.exists_bound_of_continuousOn hζ_cont
  obtain ⟨M_ζ'', hM_ζ''⟩ := isCompact_Icc.exists_bound_of_continuousOn hζ''_cont
  let K_err : ℝ := 2 * κ * (b - a) * max M_ζ 0 +
    (τ₂ - τ₁) * (|ζ' b| + |ζ' a| + (b - a) * (max M_ζ'' 0 + P.lam * max M_ζ 0))
  have hK_err_nn : 0 ≤ K_err := by
    have : 0 ≤ max M_ζ 0 := le_max_right _ _; have : 0 ≤ max M_ζ'' 0 := le_max_right _ _
    have : 0 ≤ b - a := sub_nonneg.mpr hab.le; have : 0 ≤ τ₂ - τ₁ := sub_nonneg.mpr hτ₁₂.le
    dsimp only [K_err]; positivity [hsol.κ_pos, P.lam_pos]
  refine eq_of_forall_dist_le fun ε_tol hε_tol ↦ ?_; rw [Real.dist_eq]
  set δ := ε_tol / (K_err + 1); have hδ_pos : 0 < δ := div_pos hε_tol (by linarith)
  obtain ⟨L, hL_hom, hL_close⟩ :=
    approx_radial_rect_by_modes hsol hT hs_gt ha hab hτ₁ hτ₁₂ hτ₂ hb_le hδ_pos
  set W := evalModes P.equilDensity L; obtain ⟨hW_cd, _, _⟩ := evalModes_properties hL_hom
  have hW_int_eq :
      κ * ((∫ r in a..b, ζ r * W r τ₂) - (∫ r in a..b, ζ r * W r τ₁)) =
        ∫ τ in τ₁..τ₂, weakRhs P a b ζ ζ' ζ'' W τ := by
    rw [evalModes_int_eq hL_hom hab.le hτ₁₂.le hζ_cont]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have hWr : ContDiff ℝ ∞ (fun ρ ↦ W ρ τ) := hW_cd.comp (contDiff_id.prodMk contDiff_const)
    have hWr1 := (contDiff_infty_iff_deriv.mp hWr).2
    have hW_d1_c : ContinuousOn (deriv (fun ρ ↦ W ρ τ)) (Icc a b) := hWr1.continuous.continuousOn
    have hW_d2_c : ContinuousOn (deriv (deriv (fun ρ ↦ W ρ τ))) (Icc a b) :=
      (contDiff_infty_iff_deriv.mp hWr1).2.continuous.continuousOn
    have hi1 : IntervalIntegrable (fun r ↦ ζ r * deriv (deriv (fun ρ ↦ W ρ τ)) r) volume a b :=
      (uIcc_of_le hab.le ▸ (hζ_cont.mul hW_d2_c)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun r ↦ ζ' r * deriv (fun ρ ↦ W ρ τ) r) volume a b :=
      (uIcc_of_le hab.le ▸ (hζ'_cont.mul hW_d1_c)).intervalIntegrable
    have hi3 : IntervalIntegrable (fun r ↦ ζ'' r * W r τ) volume a b :=
      (uIcc_of_le hab.le ▸ (hζ''_cont.mul hWr.continuous.continuousOn)).intervalIntegrable
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le (hζ_cont.mul hW_d1_c)
      (fun r hr ↦ ((hζ_d1 r hr).mul (hWr1.differentiable (by simp) r).hasDerivAt).congr_deriv
        (by ring)) (hi1.add hi2)
    rw [intervalIntegral.integral_add hi1 hi2, Pi.mul_apply, Pi.mul_apply,
      hζ_b, hζ_a, zero_mul, zero_mul, sub_zero] at h1
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
      (hζ'_cont.mul hWr.continuous.continuousOn)
      (fun r hr ↦ ((hζ_d2 r hr).mul (hWr.differentiable (by simp) r).hasDerivAt).congr_deriv
        (by ring)) (hi2.add hi3)
    rw [intervalIntegral.integral_add hi2 hi3, Pi.mul_apply, Pi.mul_apply] at h2
    have hi_lam : IntervalIntegrable (fun r ↦ P.lam * (ζ r * W r τ)) volume a b :=
      ((uIcc_of_le hab.le ▸
        (hζ_cont.mul hWr.continuous.continuousOn)).intervalIntegrable).const_mul P.lam
    have hi_src : IntervalIntegrable (fun r ↦ P.Γ * P.uB * ζ r) volume a b :=
      ((uIcc_of_le hab.le ▸ hζ_cont).intervalIntegrable).const_mul (P.Γ * P.uB)
    have h_split : ∀ (k f : ℝ → ℝ), IntervalIntegrable k volume a b →
        (∀ r, f r = k r - P.lam * (ζ r * W r τ) + P.Γ * P.uB * ζ r) →
        (∫ r in a..b, f r) = (∫ r in a..b, k r) -
          (∫ r in a..b, P.lam * (ζ r * W r τ)) + ∫ r in a..b, P.Γ * P.uB * ζ r := by
      intro k f hk hf
      rw [← intervalIntegral.integral_sub hk hi_lam,
        ← intervalIntegral.integral_add (hk.sub hi_lam) hi_src]
      exact intervalIntegral.integral_congr fun r _ ↦ hf r
    have hc1 := h_split (fun r ↦ ζ r * deriv (deriv (fun ρ ↦ W ρ τ)) r)
      (fun r ↦ ζ r * (deriv (deriv (fun ρ ↦ W ρ τ)) r - P.lam * W r τ + P.Γ * P.uB)) hi1
      fun _ ↦ by ring
    have hc2 := h_split (fun r ↦ ζ'' r * W r τ)
      (fun r ↦ ζ'' r * W r τ - P.lam * ζ r * W r τ + P.Γ * P.uB * ζ r) hi3 fun _ ↦ by ring
    have h_ibp : (∫ r in a..b, ζ r * deriv (deriv (fun ρ ↦ W ρ τ)) r) =
        -(ζ' b * W b τ - ζ' a * W a τ) + ∫ r in a..b, ζ'' r * W r τ := by linarith
    rw [weakRhs_apply, hc1, hc2, h_ibp]; ring
  have hW_rect_cont : ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2) (Icc a b ×ˢ Icc τ₁ τ₂) :=
    hW_cd.continuous.continuousOn
  have hW_rhs_cont := continuousOn_weakRhs (P := P) (ζ' := ζ') hab.le hτ₁₂.le
    hζ_cont hζ''_cont hW_rect_cont
  have hL_slice : ∀ τ ∈ Icc τ₁ τ₂,
      |(∫ r in a..b, ζ r * u r τ) - ∫ r in a..b, ζ r * W r τ| ≤ (b - a) * max M_ζ 0 * δ :=
    fun τ hτ ↦ by
    have hsub : (∫ r in a..b, ζ r * u r τ) - ∫ r in a..b, ζ r * W r τ =
        ∫ r in a..b, ζ r * (u r τ - W r τ) := by
      rw [← intervalIntegral.integral_sub
        (uIcc_of_le hab.le ▸ (hζ_cont.mul (hu_rect_cont.comp (continuousOn_id.prodMk
          continuousOn_const) fun _ hr ↦ ⟨hr, hτ⟩))).intervalIntegrable
        (uIcc_of_le hab.le ▸ (hζ_cont.mul (hW_cd.continuous.comp
          (continuous_id.prodMk continuous_const)).continuousOn)).intervalIntegrable]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hsub]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := fun r ↦ ζ r * (u r τ - W r τ)) (C := max M_ζ 0 * δ) fun r hr ↦ by
      have hrm : r ∈ Icc a b := Ioc_subset_Icc_self (uIoc_of_le hab.le ▸ hr)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((Real.norm_eq_abs _ ▸ hM_ζ r hrm).trans (le_max_left _ _))
        (hL_close τ hτ r hrm) (abs_nonneg _) (le_max_right _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab.le)] at hnorm; linarith
  have hLHS_err : |κ * ((∫ r in a..b, ζ r * u r τ₂) - ∫ r in a..b, ζ r * u r τ₁) -
      κ * ((∫ r in a..b, ζ r * W r τ₂) - ∫ r in a..b, ζ r * W r τ₁)| ≤
      2 * κ * (b - a) * max M_ζ 0 * δ := by
    rw [show κ * ((∫ r in a..b, ζ r * u r τ₂) - ∫ r in a..b, ζ r * u r τ₁) -
        κ * ((∫ r in a..b, ζ r * W r τ₂) - ∫ r in a..b, ζ r * W r τ₁) =
        κ * (((∫ r in a..b, ζ r * u r τ₂) - ∫ r in a..b, ζ r * W r τ₂) -
          ((∫ r in a..b, ζ r * u r τ₁) - ∫ r in a..b, ζ r * W r τ₁)) by ring,
      abs_mul, abs_of_pos hsol.κ_pos]
    have htri := abs_sub ((∫ r in a..b, ζ r * u r τ₂) - ∫ r in a..b, ζ r * W r τ₂)
      ((∫ r in a..b, ζ r * u r τ₁) - ∫ r in a..b, ζ r * W r τ₁)
    have h2 := hL_slice τ₂ (right_mem_Icc.mpr hτ₁₂.le)
    have h1 := hL_slice τ₁ (left_mem_Icc.mpr hτ₁₂.le)
    nlinarith [hsol.κ_pos]
  have hRHS_err : |(∫ τ in τ₁..τ₂, weakRhs P a b ζ ζ' ζ'' u τ) -
        ∫ τ in τ₁..τ₂, weakRhs P a b ζ ζ' ζ'' W τ| ≤
      (τ₂ - τ₁) * (|ζ' b| + |ζ' a| + (b - a) * (max M_ζ'' 0 + P.lam * max M_ζ 0)) * δ := by
    rw [← intervalIntegral.integral_sub (uIcc_of_le hτ₁₂.le ▸ hRHS_cont).intervalIntegrable
      (uIcc_of_le hτ₁₂.le ▸ hW_rhs_cont).intervalIntegrable]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := τ₁) (b := τ₂)
      (f := fun τ ↦ weakRhs P a b ζ ζ' ζ'' u τ - weakRhs P a b ζ ζ' ζ'' W τ)
      (C := (|ζ' b| + |ζ' a| + (b - a) * (max M_ζ'' 0 + P.lam * max M_ζ 0)) * δ)
      fun τ hτ ↦ Real.norm_eq_abs _ ▸ weakRhs_slice_sub_le hab.le hζ_cont hζ''_cont
        hu_rect_cont hW_rect_cont hM_ζ hM_ζ'' hL_close τ
        (Ioc_subset_Icc_self (uIoc_of_le hτ₁₂.le ▸ hτ))
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hτ₁₂.le)] at hnorm; linarith
  have htri : |κ * ((∫ r in a..b, ζ r * u r τ₂) - ∫ r in a..b, ζ r * u r τ₁) -
      ∫ τ in τ₁..τ₂, weakRhs P a b ζ ζ' ζ'' u τ| ≤
      |κ * ((∫ r in a..b, ζ r * u r τ₂) - ∫ r in a..b, ζ r * u r τ₁) -
        κ * ((∫ r in a..b, ζ r * W r τ₂) - ∫ r in a..b, ζ r * W r τ₁)| +
      |(∫ τ in τ₁..τ₂, weakRhs P a b ζ ζ' ζ'' u τ) -
        ∫ τ in τ₁..τ₂, weakRhs P a b ζ ζ' ζ'' W τ| := by
    refine (abs_sub_le _
      (κ * ((∫ r in a..b, ζ r * W r τ₂) - ∫ r in a..b, ζ r * W r τ₁)) _).trans
      (add_le_add le_rfl ?_)
    rw [hW_int_eq, abs_sub_comm]
  have hK_lt : K_err * δ < ε_tol := by
    dsimp only [δ]; rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  dsimp only [K_err] at hK_lt; linarith

/-! ### Invariant-region and exponential superbarrier bounds -/

/-- Two-sided invariant-region bounds `\Gamma u_B / \lambda \le u(r, t) \le \overline u` together
with domination by the stationary exponential superbarrier `\varphi(r)` for the extracted radial
profile of a classical three-dimensional solution. -/
theorem radial_3D_bounds_and_superBarrier {P : AngiogenesisParams} {κ : ℝ} {u₀ : ℝ → ℝ}
    {U : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {s : ℝ → ℝ} (hsurv : P.HasSurvivalRegime)
    (hinit : P.HasInitialBounds (s 0) u₀) (hsol : IsClassical3DSolution P κ u₀ U s)
    {η : ℝ} (hη : 0 < η) (hs_ge : ∀ t ≥ 0, η ≤ s t - P.ε)
    (hu₀_le : ∀ r ∈ Icc P.ε (s 0), u₀ r ≤
      P.uUnder + ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * (s 0 - P.ε)))) *
        (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε)))) :
    let u := extractedRadialProfile U
    let φ : ℝ → ℝ := fun r ↦ P.uUnder +
      ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * η))) *
        (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε)))
    ∀ T ≥ 0, ∀ r ∈ Icc P.ε (s T), P.equilDensity ≤ u r T ∧ u r T ≤ P.uOver ∧ u r T ≤ φ r := by
  intro u φ T hT
  have hs_gt : ∀ t ∈ Icc 0 T, P.ε < s t := fun t ht ↦ by linarith [hs_ge t ht.1]
  have hlo : ∀ r ∈ Icc P.ε (s T), P.equilDensity ≤ u r T := by
    simpa only [↓reduceIte] using radial_3D_parabolic_sub_super hsol hT hs_gt contDiff_const true
      (fun r hr ↦ (hinit r hr).1)
      (fun _ _ ↦ ⟨(hsurv.1.trans hsurv.2.1).le, ((hsurv.1.trans hsurv.2.1).trans hsurv.2.2).le⟩)
      (fun _ ↦ by
        simp only [↓reduceIte, deriv_const', zero_sub, AngiogenesisParams.equilDensity_def,
          mul_div_cancel₀ _ P.lam_pos.ne']; linarith) T ⟨hT, le_rfl⟩
  have hhi : ∀ r ∈ Icc P.ε (s T), u r T ≤ P.uOver := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using radial_3D_parabolic_sub_super hsol hT hs_gt
      contDiff_const false (fun r hr ↦ (hinit r hr).2) (fun _ _ ↦ ⟨hsurv.2.2.le, le_rfl⟩)
      (fun _ ↦ by
        simp only [Bool.false_eq_true, ↓reduceIte, deriv_const', zero_sub]
        have h1 := hsurv.uOver_sub_equilDensity_pos; rw [AngiogenesisParams.equilDensity_def] at h1
        linarith [(div_lt_iff₀ P.lam_pos).mp (sub_pos.mp h1)]) T ⟨hT, le_rfl⟩
  have hw := Real.sqrt_pos.mpr P.lam_pos
  have hdenη : 0 < 1 - Real.exp (-Real.sqrt P.lam * η) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hden_le : 1 - Real.exp (-Real.sqrt P.lam * η) ≤
      1 - Real.exp (-Real.sqrt P.lam * (s 0 - P.ε)) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith [hs_ge 0 le_rfl])) 1
  have hφ_cd : ContDiff ℝ ∞ φ := contDiff_const.add (contDiff_const.mul (contDiff_const.sub
    ((Real.contDiff_exp (n := ∞)).comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))))
  have hφ_d1 : ∀ r, HasDerivAt φ
      (largeKappaInnerGradBound P η * Real.exp (-Real.sqrt P.lam * (r - P.ε))) r := fun r ↦ by
    dsimp only [φ]; rw [largeKappaInnerGradBound_def]
    have hlin : HasDerivAt (fun x ↦ -Real.sqrt P.lam * (x - P.ε)) (-Real.sqrt P.lam) r :=
      (((hasDerivAt_id' r).sub_const P.ε).const_mul (-Real.sqrt P.lam)).congr_deriv (by ring)
    refine ((((Real.hasDerivAt_exp _).comp r hlin).const_sub 1).const_mul
      ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * η)))).const_add
        P.uUnder |>.congr_deriv (by ring)
  have hφ_ode : ∀ r, deriv (deriv φ) r - P.lam * φ r + P.Γ * P.uB ≤ 0 := fun r ↦ by
    rw [show deriv φ = fun x ↦
        largeKappaInnerGradBound P η * Real.exp (-Real.sqrt P.lam * (x - P.ε)) from
      funext fun x ↦ (hφ_d1 x).deriv]
    have hd2 : HasDerivAt (fun x ↦ largeKappaInnerGradBound P η *
        Real.exp (-Real.sqrt P.lam * (x - P.ε))) (largeKappaInnerGradBound P η *
        (Real.exp (-Real.sqrt P.lam * (r - P.ε)) * (-Real.sqrt P.lam))) r :=
      ((Real.hasDerivAt_exp _).comp r ((((hasDerivAt_id' r).sub_const P.ε).const_mul
        (-Real.sqrt P.lam)).congr_deriv (by ring))).const_mul _
    rw [hd2.deriv]; dsimp only [φ]; rw [largeKappaInnerGradBound_def]
    have hlam : P.lam * P.equilDensity = P.Γ * P.uB := by
      rw [AngiogenesisParams.equilDensity_def, mul_div_cancel₀ _ P.lam_pos.ne']
    rw [show Real.sqrt P.lam * (P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * η)) *
        (Real.exp (-Real.sqrt P.lam * (r - P.ε)) * -Real.sqrt P.lam) =
      -((Real.sqrt P.lam * Real.sqrt P.lam) *
        ((P.uOver - P.uUnder) / (1 - Real.exp (-Real.sqrt P.lam * η))) *
        Real.exp (-Real.sqrt P.lam * (r - P.ε))) by ring, Real.mul_self_sqrt P.lam_pos.le]
    nlinarith [mul_pos P.lam_pos (div_pos hsurv.uOver_sub_uUnder_pos hdenη),
      mul_pos P.lam_pos hsurv.uUnder_sub_equilDensity_pos]
  have hφ : ∀ r ∈ Icc P.ε (s T), u r T ≤ φ r := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      radial_3D_parabolic_sub_super hsol hT hs_gt hφ_cd false
        (fun r hr ↦ (hu₀_le r hr).trans (by
          dsimp only [φ]
          have hnum : 0 ≤ (P.uOver - P.uUnder) * (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε))) :=
            mul_nonneg hsurv.uOver_sub_uUnder_pos.le
              (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hr.1])))
          have hdiv := div_le_div_of_nonneg_left hnum hdenη hden_le
          linarith [div_mul_eq_mul_div (P.uOver - P.uUnder)
              (1 - Real.exp (-Real.sqrt P.lam * (s 0 - P.ε)))
              (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε))),
            div_mul_eq_mul_div (P.uOver - P.uUnder) (1 - Real.exp (-Real.sqrt P.lam * η))
              (1 - Real.exp (-Real.sqrt P.lam * (r - P.ε)))]))
        (fun t ht ↦ ⟨by dsimp only [φ]; simp, by
          dsimp only [φ]
          have h1 : Real.exp (-Real.sqrt P.lam * (s t - P.ε)) ≤ Real.exp (-Real.sqrt P.lam * η) :=
            Real.exp_le_exp.mpr (by nlinarith [hs_ge t ht.1.le])
          have hdiv := (le_div_iff₀ hdenη).mpr (by nlinarith [hsurv.uOver_sub_uUnder_pos] :
            (P.uOver - P.uUnder) * (1 - Real.exp (-Real.sqrt P.lam * η)) ≤
              (P.uOver - P.uUnder) * (1 - Real.exp (-Real.sqrt P.lam * (s t - P.ε))))
          linarith [div_mul_eq_mul_div (P.uOver - P.uUnder) (1 - Real.exp (-Real.sqrt P.lam * η))
            (1 - Real.exp (-Real.sqrt P.lam * (s t - P.ε)))]⟩)
        hφ_ode T ⟨hT, le_rfl⟩
  exact fun r hr ↦ ⟨hlo r hr, hhi r hr, hφ r hr⟩

end Papers.arxiv_2607_05610
