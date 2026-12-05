module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Krantz, Pritpal Matharu, and
Anna-Karin Tornberg, "Tolerance-driven close evaluation of the Stokes double layer potential on
axisymmetric surfaces", arXiv:2609.11778 (v1), https://arxiv.org/abs/2609.11778v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.StokesOseenExterior.Basic
public import Papers.arxiv_2609_11778.SurfaceGeometries

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Axisymmetric Piola–Gauss–Green Divergence Theorem

This module proves the three-dimensional Piola–Gauss–Green surface divergence theorem for smooth
axisymmetric solids and surfaces in `EuclideanSpace ℝ (Fin 3)`, establishing that any $C^1$
divergence-free vector field on an open neighborhood of `axisymmetricSolidSet a c` has vanishing
total outward flux across `axisymmetricSurfaceSet a c` under standard Lean axioms. This provides
the geometric foundation for the exterior Stokes double-layer Gauss identity in Section 4.1 of
Krantz, Matharu, and Tornberg (`arXiv:2609.11778v1`).

## Main declarations

* `integral_axisymmetricNormalVec_eq_zero_of_pointwiseDiv_eq_zero`: vanishing surface flux for any
  $C^1$ divergence-free vector field on an open neighborhood of `axisymmetricSolidSet a c`.
* `IsSmoothAxisymmetricProfile.integral_surface_flux_eq_zero`: specialization to any smooth
  axisymmetric profile pair satisfying `IsSmoothAxisymmetricProfile a c`.

## Source correspondence

* `\label{ss:overview_close_eval}` (Section 4.1, exterior stresslet Gauss identity foundation).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open InnerProductSpace MeasureTheory Set
open scoped ContDiff Matrix

namespace Papers.arxiv_2609_11778

private lemma vec3_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption

private lemma real_inner_vec3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_sq_vec3 (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private lemma continuous_vec3 {X : Type*} [TopologicalSpace X]
    {f₀ f₁ f₂ : X → ℝ} (h₀ : Continuous f₀) (h₁ : Continuous f₁) (h₂ : Continuous f₂) :
    Continuous (fun x ↦ (!₂[f₀ x, f₁ x, f₂ x] : EuclideanSpace ℝ (Fin 3))) := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> assumption


private lemma hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {f₀' f₁' f₂' x : ℝ}
    (h₀ : HasDerivAt f₀ f₀' x) (h₁ : HasDerivAt f₁ f₁' x) (h₂ : HasDerivAt f₂ f₂' x) :
    HasDerivAt (fun t ↦ (!₂[f₀ t, f₁ t, f₂ t] : EuclideanSpace ℝ (Fin 3))) !₂[f₀', f₁', f₂'] x := by
  have hpi : HasDerivAt (fun t : ℝ ↦ ![f₀ t, f₁ t, f₂ t]) ![f₀', f₁', f₂'] x := by
    rw [hasDerivAt_pi]; intro i; fin_cases i <;> assumption
  exact (PiLp.hasFDerivAt_toLp (p := 2) (𝕜 := ℝ) (E := fun _ : Fin 3 ↦ ℝ)
    ![f₀ x, f₁ x, f₂ x]).comp_hasDerivAt x hpi


private def solidMap (a c : ℝ → ℝ) (s ϑ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[s * radialProfile a ϑ * Real.cos φ, s * radialProfile a ϑ * Real.sin φ, axialProfile c ϑ]

private abbrev cubeSet : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi))


/-! ### Section 5: Axisymmetric Piola–Gauss–Green Divergence Theorem -/

private def solidPartialS (a : ℝ → ℝ) (ϑ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[radialProfile a ϑ * Real.cos φ, radialProfile a ϑ * Real.sin φ, 0]
private def solidPartialTheta (a c : ℝ → ℝ) (s ϑ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[s * deriv (radialProfile a) ϑ * Real.cos φ, s * deriv (radialProfile a) ϑ * Real.sin φ,
    deriv (axialProfile c) ϑ]
private def solidPartialPhi (a : ℝ → ℝ) (s ϑ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-s * radialProfile a ϑ * Real.sin φ, s * radialProfile a ϑ * Real.cos φ, 0]
private def cofactorS (a c : ℝ → ℝ) (s ϑ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-s * radialProfile a ϑ * deriv (axialProfile c) ϑ * Real.cos φ,
    -s * radialProfile a ϑ * deriv (axialProfile c) ϑ * Real.sin φ,
    s ^ 2 * radialProfile a ϑ * deriv (radialProfile a) ϑ]
private def cofactorTheta (a : ℝ → ℝ) (s ϑ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, 0, -s * radialProfile a ϑ ^ 2]
private def cofactorPhi (a c : ℝ → ℝ) (ϑ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[radialProfile a ϑ * deriv (axialProfile c) ϑ * Real.sin φ,
    -radialProfile a ϑ * deriv (axialProfile c) ϑ * Real.cos φ, 0]
private def derivCofactorS (a c : ℝ → ℝ) (s ϑ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-radialProfile a ϑ * deriv (axialProfile c) ϑ * Real.cos φ,
    -radialProfile a ϑ * deriv (axialProfile c) ϑ * Real.sin φ,
    2 * s * radialProfile a ϑ * deriv (radialProfile a) ϑ]
private def derivCofactorTheta (a : ℝ → ℝ) (s ϑ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, 0, -2 * s * radialProfile a ϑ * deriv (radialProfile a) ϑ]
private def derivCofactorPhi (a c : ℝ → ℝ) (ϑ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[radialProfile a ϑ * deriv (axialProfile c) ϑ * Real.cos φ,
    radialProfile a ϑ * deriv (axialProfile c) ϑ * Real.sin φ, 0]

private lemma piola_cofactor_sum_eq_zero (a c : ℝ → ℝ) (s ϑ φ : ℝ) :
    derivCofactorS a c s ϑ φ + derivCofactorTheta a s ϑ + derivCofactorPhi a c ϑ φ = 0 := by
  refine vec3_ext ?_ ?_ ?_ <;>
    (dsimp [derivCofactorS, derivCofactorTheta, derivCofactorPhi]; ring)

private lemma clm_apply_vec3 (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    T u i = u 0 * T (EuclideanSpace.basisFun (Fin 3) ℝ 0) i +
      u 1 * T (EuclideanSpace.basisFun (Fin 3) ℝ 1) i +
      u 2 * T (EuclideanSpace.basisFun (Fin 3) ℝ 2) i := by
  have hu : u = u 0 • EuclideanSpace.basisFun (Fin 3) ℝ 0 +
      u 1 • EuclideanSpace.basisFun (Fin 3) ℝ 1 +
      u 2 • EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
    refine vec3_ext ?_ ?_ ?_ <;> simp [EuclideanSpace.basisFun_apply]
  conv_lhs => rw [hu]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma adjugate_trace_identity
    (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (a c : ℝ → ℝ) (s ϑ φ : ℝ) :
    ⟪T (solidPartialS a ϑ φ), cofactorS a c s ϑ φ⟫_ℝ +
      ⟪T (solidPartialTheta a c s ϑ φ), cofactorTheta a s ϑ⟫_ℝ +
      ⟪T (solidPartialPhi a s ϑ φ), cofactorPhi a c ϑ φ⟫_ℝ =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) *
        (-s * radialProfile a ϑ ^ 2 * deriv (axialProfile c) ϑ) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have htr : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) =
      T (b 0) 0 + T (b 1) 1 + T (b 2) 2 := by
    rw [LinearMap.trace_eq_sum_inner _ b, Fin.sum_univ_three]
    simp [real_inner_vec3, b, EuclideanSpace.basisFun_apply]
  rw [htr, real_inner_vec3, real_inner_vec3, real_inner_vec3,
    clm_apply_vec3 T (solidPartialS a ϑ φ) 0, clm_apply_vec3 T (solidPartialS a ϑ φ) 1,
    clm_apply_vec3 T (solidPartialS a ϑ φ) 2, clm_apply_vec3 T (solidPartialTheta a c s ϑ φ) 0,
    clm_apply_vec3 T (solidPartialTheta a c s ϑ φ) 1,
    clm_apply_vec3 T (solidPartialTheta a c s ϑ φ) 2,
    clm_apply_vec3 T (solidPartialPhi a s ϑ φ) 0, clm_apply_vec3 T (solidPartialPhi a s ϑ φ) 1,
    clm_apply_vec3 T (solidPartialPhi a s ϑ φ) 2]
  dsimp [b, solidPartialS, solidPartialTheta, solidPartialPhi, cofactorS, cofactorTheta,
    cofactorPhi]
  linear_combination
    -s * (a ϑ * Real.sin ϑ) ^ 2 * deriv (axialProfile c) ϑ *
      (T (EuclideanSpace.basisFun (Fin 3) ℝ 0) 0 + T (EuclideanSpace.basisFun (Fin 3) ℝ 1) 1) *
      Real.cos_sq_add_sin_sq φ

private lemma intervalIntegral_swap_of_continuousOn {G : ℝ → ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (hG : ContinuousOn G.uncurry (Icc a₁ b₁ ×ˢ Icc a₂ b₂)) :
    (∫ x in a₁..b₁, ∫ y in a₂..b₂, G x y) = ∫ y in a₂..b₂, ∫ x in a₁..b₁, G x y := by
  refine intervalIntegral_intervalIntegral_swap ?_; rw [uIoc_of_le h1, uIoc_of_le h2]
  exact (hG.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private lemma intervalIntegrable_phi {g : ℝ → ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ g p.1 p.2.1 p.2.2) cubeSet)
    {s ϑ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hϑ : ϑ ∈ Icc 0 Real.pi) :
    IntervalIntegrable (g s ϑ) volume 0 (2 * Real.pi) := by
  refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le Real.two_pi_pos.le]
  exact hg.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
    fun φ hφ ↦ ⟨hs, hϑ, hφ⟩

private lemma intervalIntegrable_s {g : ℝ → ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ g p.1 p.2.1 p.2.2) cubeSet)
    {ϑ φ : ℝ} (hϑ : ϑ ∈ Icc 0 Real.pi) (hφ : φ ∈ Icc 0 (2 * Real.pi)) :
    IntervalIntegrable (fun s ↦ g s ϑ φ) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le zero_le_one]
  exact hg.comp (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
    fun s hs ↦ ⟨hs, hϑ, hφ⟩

private lemma intervalIntegrable_theta {g : ℝ → ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ g p.1 p.2.1 p.2.2) cubeSet)
    {s φ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hφ : φ ∈ Icc 0 (2 * Real.pi)) :
    IntervalIntegrable (fun ϑ ↦ g s ϑ φ) volume 0 Real.pi := by
  refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le Real.pi_pos.le]
  exact hg.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
    fun ϑ hϑ ↦ ⟨hs, hϑ, hφ⟩

private lemma triple_integral_cancel {g₁ g₂ g₃ : ℝ → ℝ → ℝ → ℝ}
    (hg₁ : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ g₁ p.1 p.2.1 p.2.2) cubeSet)
    (hg₂ : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ g₂ p.1 p.2.1 p.2.2) cubeSet)
    (hg₃ : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ g₃ p.1 p.2.1 p.2.2) cubeSet)
    (hsum : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ϑ ∈ Icc 0 Real.pi, ∀ φ ∈ Icc 0 (2 * Real.pi),
      g₁ s ϑ φ + g₂ s ϑ φ + g₃ s ϑ φ = 0)
    (hi₃ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ϑ ∈ Icc 0 Real.pi,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), g₃ s ϑ φ) = 0)
    (hi₂ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ φ ∈ Icc 0 (2 * Real.pi),
      (∫ ϑ in (0 : ℝ)..Real.pi, g₂ s ϑ φ) = 0) :
    (∫ ϑ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1, g₁ s ϑ φ) = 0 := by
  have hs_slice : ∀ s ∈ Icc (0 : ℝ) 1,
      (∫ ϑ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), g₁ s ϑ φ) = 0 := by
    intro s hs
    have hinner : EqOn (fun ϑ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), g₁ s ϑ φ)
        (fun ϑ ↦ -(∫ φ in (0 : ℝ)..(2 * Real.pi), g₂ s ϑ φ)) (uIcc 0 Real.pi) := by
      rw [uIcc_of_le Real.pi_pos.le]; intro ϑ hϑ
      have h1 := intervalIntegrable_phi hg₁ hs hϑ
      have h2 := intervalIntegrable_phi hg₂ hs hϑ
      have h3 := intervalIntegrable_phi hg₃ hs hϑ
      have h0 : (∫ φ in (0 : ℝ)..(2 * Real.pi), (g₁ s ϑ φ + g₂ s ϑ φ + g₃ s ϑ φ)) = 0 := by
        rw [intervalIntegral.integral_congr (g := 0)]
        · simp
        · rw [uIcc_of_le Real.two_pi_pos.le]; exact fun φ hφ ↦ hsum s hs ϑ hϑ φ hφ
      rw [intervalIntegral.integral_add (h1.add h2) h3,
        intervalIntegral.integral_add h1 h2, hi₃ s hs ϑ hϑ, add_zero] at h0; linarith
    rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_neg,
      intervalIntegral_swap_of_continuousOn Real.pi_pos.le Real.two_pi_pos.le]
    · rw [intervalIntegral.integral_congr (g := 0)]
      · simp
      · rw [uIcc_of_le Real.two_pi_pos.le]; exact fun φ hφ ↦ hi₂ s hs φ hφ
    · exact hg₂.comp (continuousOn_const.prodMk continuousOn_id) fun p hp ↦ ⟨hs, hp.1, hp.2⟩
  have hstep1 :
      (∫ ϑ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1, g₁ s ϑ φ) =
      ∫ ϑ in (0 : ℝ)..Real.pi, ∫ s in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), g₁ s ϑ φ := by
    refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le Real.pi_pos.le]; intro ϑ hϑ
    exact intervalIntegral_swap_of_continuousOn Real.two_pi_pos.le zero_le_one
      (hg₁.comp (continuousOn_snd.prodMk (continuousOn_const.prodMk continuousOn_fst))
        fun p hp ↦ ⟨hp.2, hϑ, hp.1⟩)
  have hswap_ts :
      (∫ ϑ in (0 : ℝ)..Real.pi, ∫ s in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), g₁ s ϑ φ) =
      ∫ s in (0 : ℝ)..1, ∫ ϑ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), g₁ s ϑ φ := by
    refine intervalIntegral_intervalIntegral_swap ?_
    rw [uIoc_of_le Real.pi_pos.le, uIoc_of_le zero_le_one]
    have hK : IsCompact ((Icc 0 Real.pi ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc 0 (2 * Real.pi)) :=
      (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
    have hreord : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.2, q.1.1, q.2)) := by fun_prop
    have hg₁_reord : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ g₁ q.1.2 q.1.1 q.2)
        ((Icc 0 Real.pi ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc 0 (2 * Real.pi)) :=
      hg₁.comp hreord.continuousOn fun q hq ↦ ⟨hq.1.2, hq.1.1, hq.2⟩
    have hint3 : IntegrableOn (fun q : (ℝ × ℝ) × ℝ ↦ g₁ q.1.2 q.1.1 q.2)
        ((Ioc 0 Real.pi ×ˢ Ioc (0 : ℝ) 1) ×ˢ Ioc 0 (2 * Real.pi)) :=
      (hg₁_reord.integrableOn_compact hK).mono_set
        (prod_mono (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self) Ioc_subset_Icc_self)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint3
    simpa [IntegrableOn, Function.uncurry_def,
      intervalIntegral.integral_of_le Real.two_pi_pos.le] using hint3.integral_prod_left
  rw [hstep1, hswap_ts, intervalIntegral.integral_congr (g := 0)]
  · simp
  · rw [uIcc_of_le zero_le_one]; exact hs_slice

private def fluxDerivS (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (a c : ℝ → ℝ) (s ϑ φ : ℝ) : ℝ :=
  ⟪F (solidMap a c s ϑ φ), derivCofactorS a c s ϑ φ⟫_ℝ +
    ⟪fderiv ℝ F (solidMap a c s ϑ φ) (solidPartialS a ϑ φ), cofactorS a c s ϑ φ⟫_ℝ
private def fluxDerivTheta (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (a c : ℝ → ℝ) (s ϑ φ : ℝ) : ℝ :=
  ⟪F (solidMap a c s ϑ φ), derivCofactorTheta a s ϑ⟫_ℝ +
    ⟪fderiv ℝ F (solidMap a c s ϑ φ) (solidPartialTheta a c s ϑ φ), cofactorTheta a s ϑ⟫_ℝ
private def fluxDerivPhi (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (a c : ℝ → ℝ) (s ϑ φ : ℝ) : ℝ :=
  ⟪F (solidMap a c s ϑ φ), derivCofactorPhi a c ϑ φ⟫_ℝ +
    ⟪fderiv ℝ F (solidMap a c s ϑ φ) (solidPartialPhi a s ϑ φ), cofactorPhi a c ϑ φ⟫_ℝ

private lemma hasDerivAt_solidMap_s (a c : ℝ → ℝ) (s ϑ φ : ℝ) :
    HasDerivAt (fun t ↦ solidMap a c t ϑ φ) (solidPartialS a ϑ φ) s := by
  have h0 : HasDerivAt (fun t ↦ t * radialProfile a ϑ * Real.cos φ)
      (radialProfile a ϑ * Real.cos φ) s := by
    simpa [one_mul] using ((hasDerivAt_id s).mul_const (radialProfile a ϑ)).mul_const (Real.cos φ)
  have h1 : HasDerivAt (fun t ↦ t * radialProfile a ϑ * Real.sin φ)
      (radialProfile a ϑ * Real.sin φ) s := by
    simpa [one_mul] using ((hasDerivAt_id s).mul_const (radialProfile a ϑ)).mul_const (Real.sin φ)
  exact hasDerivAt_vec3 h0 h1 (hasDerivAt_const s (axialProfile c ϑ))

private lemma hasDerivAt_cofactorS (a c : ℝ → ℝ) (s ϑ φ : ℝ) :
    HasDerivAt (fun t ↦ cofactorS a c t ϑ φ) (derivCofactorS a c s ϑ φ) s := by
  have h0 : HasDerivAt
      (fun t ↦ -t * radialProfile a ϑ * deriv (axialProfile c) ϑ * Real.cos φ)
      (-radialProfile a ϑ * deriv (axialProfile c) ϑ * Real.cos φ) s := by
    simpa [neg_one_mul] using (((hasDerivAt_id s).neg.mul_const (radialProfile a ϑ)).mul_const
      (deriv (axialProfile c) ϑ)).mul_const (Real.cos φ)
  have h1 : HasDerivAt
      (fun t ↦ -t * radialProfile a ϑ * deriv (axialProfile c) ϑ * Real.sin φ)
      (-radialProfile a ϑ * deriv (axialProfile c) ϑ * Real.sin φ) s := by
    simpa [neg_one_mul] using (((hasDerivAt_id s).neg.mul_const (radialProfile a ϑ)).mul_const
      (deriv (axialProfile c) ϑ)).mul_const (Real.sin φ)
  have h2 : HasDerivAt (fun t ↦ t ^ 2 * radialProfile a ϑ * deriv (radialProfile a) ϑ)
      (2 * s * radialProfile a ϑ * deriv (radialProfile a) ϑ) s :=
    ((((hasDerivAt_id s).pow 2).mul_const (radialProfile a ϑ)).mul_const
      (deriv (radialProfile a) ϑ)).congr_deriv (by dsimp only [id_eq]; ring)
  exact hasDerivAt_vec3 h0 h1 h2

private lemma hasDerivAt_solidMap_phi (a c : ℝ → ℝ) (s ϑ φ : ℝ) :
    HasDerivAt (fun p ↦ solidMap a c s ϑ p) (solidPartialPhi a s ϑ φ) φ :=
  hasDerivAt_vec3
    (by simpa [neg_mul] using (Real.hasDerivAt_cos φ).const_mul (s * radialProfile a ϑ))
    ((Real.hasDerivAt_sin φ).const_mul (s * radialProfile a ϑ))
    (hasDerivAt_const φ (axialProfile c ϑ))

private lemma hasDerivAt_cofactorPhi (a c : ℝ → ℝ) (ϑ φ : ℝ) :
    HasDerivAt (fun p ↦ cofactorPhi a c ϑ p) (derivCofactorPhi a c ϑ φ) φ :=
  hasDerivAt_vec3
    ((Real.hasDerivAt_sin φ).const_mul (radialProfile a ϑ * deriv (axialProfile c) ϑ))
    (((Real.hasDerivAt_cos φ).const_mul
      (-radialProfile a ϑ * deriv (axialProfile c) ϑ)).congr_deriv (by ring))
    (hasDerivAt_const φ 0)

/-- **Axisymmetric Piola–Gauss–Green Divergence Theorem.** If $a, c \in C^2(\mathbb{R})$, $U$ is an
open neighborhood of `axisymmetricSolidSet a c`, and $F : \mathbb{R}^3 \to \mathbb{R}^3$ is $C^1$
on $U$ with vanishing pointwise divergence on $U$, then
$\int_0^\pi \int_0^{2\pi} \langle F(\boldsymbol{\gamma}(\vartheta, \varphi)),
\boldsymbol{N}(\vartheta, \varphi) \rangle\,d\varphi\,d\vartheta = 0$. -/
theorem integral_axisymmetricNormalVec_eq_zero_of_pointwiseDiv_eq_zero
    {a c : ℝ → ℝ} (ha : ContDiff ℝ 2 a) (hc : ContDiff ℝ 2 c)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hsub : axisymmetricSolidSet a c ⊆ U)
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : ContDiffOn ℝ 1 F U) (hdiv : ∀ y ∈ U, TauCeti.PDE.pointwiseDiv F y = 0) :
    (∫ ϑ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ⟪F (axisymmetricParam a c ϑ φ), axisymmetricNormalVec a c ϑ φ⟫_ℝ) = 0 := by
  have hra_cd : ContDiff ℝ 2 (radialProfile a) := ha.mul Real.contDiff_sin
  have hax_cd : ContDiff ℝ 2 (axialProfile c) := hc.mul Real.contDiff_cos
  have hra_cont : Continuous (radialProfile a) := hra_cd.continuous
  have hax_cont : Continuous (axialProfile c) := hax_cd.continuous
  have hdra_cont : Continuous (deriv (radialProfile a)) := hra_cd.continuous_deriv (by decide)
  have hdax_cont : Continuous (deriv (axialProfile c)) := hax_cd.continuous_deriv (by decide)
  have hPhi_mem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ϑ ∈ Icc 0 Real.pi, ∀ φ ∈ Icc 0 (2 * Real.pi),
      solidMap a c s ϑ φ ∈ U := fun s hs ϑ hϑ φ hφ ↦ hsub ⟨s, hs, ϑ, hϑ, φ, hφ, rfl⟩
  have hPhi_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦ solidMap a c p.1 p.2.1 p.2.2) := by
    dsimp [solidMap]; exact continuous_vec3 (by fun_prop) (by fun_prop) (by fun_prop)
  have hmapsB : MapsTo (fun p : ℝ × ℝ × ℝ ↦ solidMap a c p.1 p.2.1 p.2.2) cubeSet U :=
    fun p hp ↦ hPhi_mem p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2
  have hFB_cont := hF.continuousOn.comp hPhi_cont.continuousOn hmapsB
  have hdFB_cont := (hF.continuousOn_fderiv_of_isOpen hU le_rfl).comp hPhi_cont.continuousOn hmapsB
  have hg₁_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ fluxDerivS F a c p.1 p.2.1 p.2.2) cubeSet := by
    dsimp [fluxDerivS]; refine (hFB_cont.inner ?_).add ((hdFB_cont.clm_apply ?_).inner ?_)
    · dsimp [derivCofactorS]
      exact (continuous_vec3 (by fun_prop) (by fun_prop) (by fun_prop)).continuousOn
    · dsimp [solidPartialS]
      exact (continuous_vec3 (by fun_prop) (by fun_prop) (by fun_prop)).continuousOn
    · dsimp [cofactorS]
      exact (continuous_vec3 (by fun_prop) (by fun_prop) (by fun_prop)).continuousOn
  have hg₂_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ fluxDerivTheta F a c p.1 p.2.1 p.2.2)
      cubeSet := by
    dsimp [fluxDerivTheta]; refine (hFB_cont.inner ?_).add ((hdFB_cont.clm_apply ?_).inner ?_)
    · dsimp [derivCofactorTheta]
      exact (continuous_vec3 (by fun_prop) (by fun_prop) (by fun_prop)).continuousOn
    · dsimp [solidPartialTheta]
      exact (continuous_vec3 (by fun_prop) (by fun_prop) (by fun_prop)).continuousOn
    · dsimp [cofactorTheta]
      exact (continuous_vec3 (by fun_prop) (by fun_prop) (by fun_prop)).continuousOn
  have hg₃_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ fluxDerivPhi F a c p.1 p.2.1 p.2.2)
      cubeSet := by
    dsimp [fluxDerivPhi]; refine (hFB_cont.inner ?_).add ((hdFB_cont.clm_apply ?_).inner ?_)
    · dsimp [derivCofactorPhi]
      exact (continuous_vec3 (by fun_prop) (by fun_prop) (by fun_prop)).continuousOn
    · dsimp [solidPartialPhi]
      exact (continuous_vec3 (by fun_prop) (by fun_prop) (by fun_prop)).continuousOn
    · dsimp [cofactorPhi]
      exact (continuous_vec3 (by fun_prop) (by fun_prop) (by fun_prop)).continuousOn
  have hF_diff : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ϑ ∈ Icc 0 Real.pi, ∀ φ ∈ Icc 0 (2 * Real.pi),
      HasFDerivAt F (fderiv ℝ F (solidMap a c s ϑ φ)) (solidMap a c s ϑ φ) := fun s hs ϑ hϑ φ hφ ↦
    ((hF.contDiffAt (hU.mem_nhds (hPhi_mem s hs ϑ hϑ φ hφ))).differentiableAt
      one_ne_zero).hasFDerivAt
  have hcongr_outer :
      (∫ ϑ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ⟪F (axisymmetricParam a c ϑ φ), axisymmetricNormalVec a c ϑ φ⟫_ℝ) =
      ∫ ϑ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ s in (0 : ℝ)..1, fluxDerivS F a c s ϑ φ := by
    refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le Real.pi_pos.le]; intro ϑ hϑ
    refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le Real.two_pi_pos.le]; intro φ hφ
    dsimp only
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ ⟪F (solidMap a c t ϑ φ), cofactorS a c t ϑ φ⟫_ℝ)
          (fluxDerivS F a c s ϑ φ) s := fun s hs ↦ by
      have hs' : s ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hs
      exact HasDerivAt.inner ℝ
        ((hF_diff s hs' ϑ hϑ φ hφ).comp_hasDerivAt s (hasDerivAt_solidMap_s a c s ϑ φ))
        (hasDerivAt_cofactorS a c s ϑ φ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (intervalIntegrable_s hg₁_cont hϑ hφ)]
    have h1_Phi : solidMap a c 1 ϑ φ = axisymmetricParam a c ϑ φ := by
      refine vec3_ext ?_ ?_ rfl <;> dsimp [solidMap] <;> simp
    have h1_N : cofactorS a c 1 ϑ φ = axisymmetricNormalVec a c ϑ φ := by
      refine vec3_ext ?_ ?_ ?_ <;> dsimp [cofactorS] <;> simp
    have h0_N : cofactorS a c 0 ϑ φ = 0 := by
      refine vec3_ext ?_ ?_ ?_ <;> dsimp [cofactorS] <;> ring
    rw [h1_Phi, h1_N, h0_N, inner_zero_right, sub_zero]
  rw [hcongr_outer]
  refine triple_integral_cancel hg₁_cont hg₂_cont hg₃_cont ?_ ?_ ?_
  · intro s hs ϑ hϑ φ hφ
    have htrace : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
        (fderiv ℝ F (solidMap a c s ϑ φ) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) = 0 := by
      simpa using hdiv (solidMap a c s ϑ φ) (hPhi_mem s hs ϑ hϑ φ hφ)
    calc
      fluxDerivS F a c s ϑ φ + fluxDerivTheta F a c s ϑ φ + fluxDerivPhi F a c s ϑ φ
        = (⟪fderiv ℝ F (solidMap a c s ϑ φ) (solidPartialS a ϑ φ), cofactorS a c s ϑ φ⟫_ℝ +
            ⟪fderiv ℝ F (solidMap a c s ϑ φ) (solidPartialTheta a c s ϑ φ),
              cofactorTheta a s ϑ⟫_ℝ +
            ⟪fderiv ℝ F (solidMap a c s ϑ φ) (solidPartialPhi a s ϑ φ),
              cofactorPhi a c ϑ φ⟫_ℝ) +
          ⟪F (solidMap a c s ϑ φ),
            derivCofactorS a c s ϑ φ + derivCofactorTheta a s ϑ +
              derivCofactorPhi a c ϑ φ⟫_ℝ := by
          simp only [fluxDerivS, fluxDerivTheta, fluxDerivPhi, inner_add_right]; ring
      _ = 0 := by
        rw [adjugate_trace_identity, htrace, zero_mul, piola_cofactor_sum_eq_zero,
          inner_zero_right, add_zero]
  · intro s hs ϑ hϑ
    have hderiv : ∀ φ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun p ↦ ⟪F (solidMap a c s ϑ p), cofactorPhi a c ϑ p⟫_ℝ)
          (fluxDerivPhi F a c s ϑ φ) φ := fun φ hφ ↦ by
      have hφ' : φ ∈ Icc 0 (2 * Real.pi) := by simpa [uIcc_of_le Real.two_pi_pos.le] using hφ
      exact HasDerivAt.inner ℝ
        ((hF_diff s hs ϑ hϑ φ hφ').comp_hasDerivAt φ (hasDerivAt_solidMap_phi a c s ϑ φ))
        (hasDerivAt_cofactorPhi a c ϑ φ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (intervalIntegrable_phi hg₃_cont hs hϑ)]
    have hperPhi : solidMap a c s ϑ (2 * Real.pi) = solidMap a c s ϑ 0 := by
      refine vec3_ext ?_ ?_ rfl <;> dsimp [solidMap] <;> simp
    have hperN : cofactorPhi a c ϑ (2 * Real.pi) = cofactorPhi a c ϑ 0 := by
      refine vec3_ext ?_ ?_ rfl <;> dsimp [cofactorPhi] <;> simp
    rw [hperPhi, hperN, sub_self]
  · intro s hs φ hφ
    have hderiv : ∀ ϑ ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t ↦ ⟪F (solidMap a c s t φ), cofactorTheta a s t⟫_ℝ)
          (fluxDerivTheta F a c s ϑ φ) ϑ := fun ϑ hϑ ↦ by
      have hϑ' : ϑ ∈ Icc 0 Real.pi := by simpa [uIcc_of_le Real.pi_pos.le] using hϑ
      have hdra := (hra_cd.differentiable (by decide) ϑ).hasDerivAt
      have hdax := (hax_cd.differentiable (by decide) ϑ).hasDerivAt
      have hdPhi : HasDerivAt (fun t ↦ solidMap a c s t φ) (solidPartialTheta a c s ϑ φ) ϑ :=
        hasDerivAt_vec3 ((hdra.const_mul s).mul_const (Real.cos φ))
          ((hdra.const_mul s).mul_const (Real.sin φ)) hdax
      have hdN : HasDerivAt (fun t ↦ cofactorTheta a s t) (derivCofactorTheta a s ϑ) ϑ :=
        hasDerivAt_vec3 (hasDerivAt_const ϑ 0) (hasDerivAt_const ϑ 0)
          (((hdra.pow 2).const_mul (-s)).congr_deriv (by ring))
      exact HasDerivAt.inner ℝ ((hF_diff s hs ϑ hϑ' φ hφ).comp_hasDerivAt ϑ hdPhi) hdN
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (intervalIntegrable_theta hg₂_cont hs hφ)]
    have hNpi : cofactorTheta a s Real.pi = 0 := vec3_ext rfl rfl (by dsimp [cofactorTheta]; simp)
    have hN0 : cofactorTheta a s 0 = 0 := vec3_ext rfl rfl (by dsimp [cofactorTheta]; simp)
    rw [hNpi, hN0, inner_zero_right, inner_zero_right, sub_self]

/-- Specialization of the axisymmetric Piola–Gauss–Green divergence theorem to any smooth
axisymmetric profile pair satisfying `IsSmoothAxisymmetricProfile a c`. -/
theorem IsSmoothAxisymmetricProfile.integral_surface_flux_eq_zero
    {a c : ℝ → ℝ} (hprof : IsSmoothAxisymmetricProfile a c)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hsub : axisymmetricSolidSet a c ⊆ U)
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : ContDiffOn ℝ 1 F U) (hdiv : ∀ y ∈ U, TauCeti.PDE.pointwiseDiv F y = 0) :
    (∫ ϑ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
      ⟪F (axisymmetricParam a c ϑ φ), axisymmetricNormalVec a c ϑ φ⟫_ℝ) = 0 :=
  integral_axisymmetricNormalVec_eq_zero_of_pointwiseDiv_eq_zero hprof.1 hprof.2.1 hU hsub hF hdiv


end Papers.arxiv_2609_11778

end
