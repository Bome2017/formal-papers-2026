module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoria Bencheva, Velichka Milousheva,
   "Timelike meridian surfaces of hyperbolic type in the Minkowski 4-space", arXiv:2605.29037,
   https://arxiv.org/abs/2605.29037v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29037.Helpers

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Invariants and Derivative Formulas: Second Kind Timelike Meridian Surfaces (`M^{II}_m`)

Proves smoothness, Frenet equations on `H^2(-1)`, adapted frame orthonormality, corrected
derivative formulas `\eqref{E:Eq-mer-derivative-2}`, second fundamental form `σ`, Gauss curvature
`K = f'' / f`, mean curvature `H`, normal connection curvature `K^⊥ = 0` (Proposition 4.4),
Remark 4.5 (invariant dependence on `κ_m, κ`), Remark 4.6 (hyperplane and flatness properties), and
normal-connection linear-combination calculus.
-/

public section

open Real Set

namespace Papers.arxiv_2605_29037

namespace SecondKindMeridianSurface

section Smoothness

variable (S : SecondKindMeridianSurface)

theorem differentiableAt_f {u : ℝ} (hu : u ∈ S.I) : DifferentiableAt ℝ S.f u :=
  differentiableAt_of_contDiffOn S.isOpen_I S.smooth_f hu

theorem differentiableAt_deriv_f {u : ℝ} (hu : u ∈ S.I) : DifferentiableAt ℝ (deriv S.f) u :=
  differentiableAt_of_contDiffOn S.isOpen_I (contDiffOn_deriv_of_isOpen S.isOpen_I S.smooth_f) hu

theorem differentiableAt_deriv_deriv_f {u : ℝ} (hu : u ∈ S.I) :
    DifferentiableAt ℝ (deriv (deriv S.f)) u :=
  differentiableAt_of_contDiffOn S.isOpen_I
    (contDiffOn_deriv_of_isOpen S.isOpen_I (contDiffOn_deriv_of_isOpen S.isOpen_I S.smooth_f)) hu

theorem differentiableAt_g {u : ℝ} (hu : u ∈ S.I) : DifferentiableAt ℝ S.g u :=
  differentiableAt_of_contDiffOn S.isOpen_I S.smooth_g hu

theorem differentiableAt_deriv_g {u : ℝ} (hu : u ∈ S.I) : DifferentiableAt ℝ (deriv S.g) u :=
  differentiableAt_of_contDiffOn S.isOpen_I (contDiffOn_deriv_of_isOpen S.isOpen_I S.smooth_g) hu

theorem differentiableAt_deriv_deriv_g {u : ℝ} (hu : u ∈ S.I) :
    DifferentiableAt ℝ (deriv (deriv S.g)) u :=
  differentiableAt_of_contDiffOn S.isOpen_I
    (contDiffOn_deriv_of_isOpen S.isOpen_I (contDiffOn_deriv_of_isOpen S.isOpen_I S.smooth_g)) hu

theorem differentiableAt_l {v : ℝ} (hv : v ∈ S.J) : DifferentiableAt ℝ S.l v :=
  differentiableAt_of_contDiffOn S.isOpen_J S.smooth_l hv

theorem differentiableAt_sphereTangent {v : ℝ} (hv : v ∈ S.J) :
    DifferentiableAt ℝ S.sphereTangent v := by
  have h : S.sphereTangent = deriv S.l := by ext s; rw [sphereTangent_def]
  rw [h]
  exact differentiableAt_of_contDiffOn S.isOpen_J
    (contDiffOn_deriv_of_isOpen S.isOpen_J S.smooth_l) hv

theorem differentiableAt_deriv_sphereTangent {v : ℝ} (hv : v ∈ S.J) :
    DifferentiableAt ℝ (deriv S.sphereTangent) v := by
  have h : deriv S.sphereTangent = deriv (deriv S.l) := by
    congr 1; ext s; rw [sphereTangent_def]
  rw [h]
  exact differentiableAt_of_contDiffOn S.isOpen_J
    (contDiffOn_deriv_of_isOpen S.isOpen_J (contDiffOn_deriv_of_isOpen S.isOpen_J S.smooth_l)) hv

theorem differentiableAt_sphereNormal {v : ℝ} (hv : v ∈ S.J) :
    DifferentiableAt ℝ S.sphereNormal v := by
  have h : S.sphereNormal = fun s ↦ e31Cross (S.l s) (S.sphereTangent s) := by
    ext s; rw [sphereNormal_def]
  rw [h]
  exact (hasDerivAt_e31Cross (S.differentiableAt_l hv).hasDerivAt
    (S.differentiableAt_sphereTangent hv).hasDerivAt).differentiableAt

theorem differentiableAt_kappa {v : ℝ} (hv : v ∈ S.J) : DifferentiableAt ℝ S.kappa v := by
  have h : S.kappa = fun s ↦ e31Inner (deriv S.sphereTangent s) (S.sphereNormal s) := by
    ext s; rw [kappa_def]
  rw [h]
  exact (hasDerivAt_e31Inner (S.differentiableAt_deriv_sphereTangent hv).hasDerivAt
    (S.differentiableAt_sphereNormal hv).hasDerivAt).differentiableAt

theorem differentiableAt_kappaM {u : ℝ} (hu : u ∈ S.I) : DifferentiableAt ℝ S.kappaM u := by
  have h : S.kappaM = fun s ↦ deriv S.f s * deriv (deriv S.g) s -
      deriv S.g s * deriv (deriv S.f) s := by
    ext s; rw [kappaM_def]
  rw [h]
  exact ((S.differentiableAt_deriv_f hu).mul (S.differentiableAt_deriv_deriv_g hu)).sub
    ((S.differentiableAt_deriv_g hu).mul (S.differentiableAt_deriv_deriv_f hu))

theorem continuousOn_f : ContinuousOn S.f S.I := S.smooth_f.continuousOn
theorem continuousOn_deriv_f : ContinuousOn (deriv S.f) S.I :=
  (contDiffOn_deriv_of_isOpen S.isOpen_I S.smooth_f).continuousOn
theorem continuousOn_deriv_deriv_f : ContinuousOn (deriv (deriv S.f)) S.I :=
  (contDiffOn_deriv_of_isOpen S.isOpen_I
    (contDiffOn_deriv_of_isOpen S.isOpen_I S.smooth_f)).continuousOn
theorem continuousOn_g : ContinuousOn S.g S.I := S.smooth_g.continuousOn
theorem continuousOn_deriv_g : ContinuousOn (deriv S.g) S.I :=
  (contDiffOn_deriv_of_isOpen S.isOpen_I S.smooth_g).continuousOn
theorem continuousOn_deriv_deriv_g : ContinuousOn (deriv (deriv S.g)) S.I :=
  (contDiffOn_deriv_of_isOpen S.isOpen_I
    (contDiffOn_deriv_of_isOpen S.isOpen_I S.smooth_g)).continuousOn
theorem continuousOn_kappa : ContinuousOn S.kappa S.J :=
  fun _ hv ↦ (S.differentiableAt_kappa hv).continuousAt.continuousWithinAt
theorem continuousOn_kappaM : ContinuousOn S.kappaM S.I :=
  fun _ hu ↦ (S.differentiableAt_kappaM hu).continuousAt.continuousWithinAt

theorem f_ne_zero {u : ℝ} (hu : u ∈ S.I) : S.f u ≠ 0 := (S.pos_f u hu).ne'

theorem one_le_deriv_f_sq {u : ℝ} (hu : u ∈ S.I) : 1 ≤ deriv S.f u ^ 2 := by
  have hm := S.unitSpeed_meridian u hu
  linarith [sq_nonneg (deriv S.g u)]

theorem deriv_f_ne_zero {u : ℝ} (hu : u ∈ S.I) : deriv S.f u ≠ 0 := by
  intro h0
  have h1 := S.one_le_deriv_f_sq hu
  rw [h0] at h1
  norm_num at h1

end Smoothness

section FrenetAndMeridian

variable (S : SecondKindMeridianSurface)

theorem e31Inner_l_self {v : ℝ} (hv : v ∈ S.J) : e31Inner (S.l v) (S.l v) = -1 :=
  (mem_hyperbolic2_iff.mp (S.on_hyperbolic2 v hv)).1

theorem e31Inner_l_tangent {v : ℝ} (hv : v ∈ S.J) :
    e31Inner (S.l v) (S.sphereTangent v) = 0 := by
  have hc : (fun s ↦ e31Inner (S.l s) (S.l s)) =ᶠ[nhds v] fun _ ↦ (-1 : ℝ) :=
    Filter.eventuallyEq_of_mem (S.isOpen_J.mem_nhds hv) fun s hs ↦ S.e31Inner_l_self hs
  have hd := (hasDerivAt_e31Inner (S.differentiableAt_l hv).hasDerivAt
    (S.differentiableAt_l hv).hasDerivAt).deriv
  rw [hc.deriv_eq, deriv_const, ← sphereTangent_def, e31Inner_comm (S.sphereTangent v) (S.l v)]
    at hd
  linarith

theorem e31Inner_tangent_self {v : ℝ} (hv : v ∈ S.J) :
    e31Inner (S.sphereTangent v) (S.sphereTangent v) = 1 := by
  rw [sphereTangent_def]; exact S.unitSpacelike_l v hv

theorem e31Inner_normal_l (v : ℝ) : e31Inner (S.sphereNormal v) (S.l v) = 0 := by
  rw [sphereNormal_def]; exact e31Inner_e31Cross_left (S.l v) (S.sphereTangent v)

theorem e31Inner_normal_tangent (v : ℝ) :
    e31Inner (S.sphereNormal v) (S.sphereTangent v) = 0 := by
  rw [sphereNormal_def]; exact e31Inner_e31Cross_right (S.l v) (S.sphereTangent v)

theorem e31Inner_normal_self {v : ℝ} (hv : v ∈ S.J) :
    e31Inner (S.sphereNormal v) (S.sphereNormal v) = 1 := by
  rw [sphereNormal_def, e31Inner_e31Cross_self, S.e31Inner_l_self hv, S.e31Inner_tangent_self hv,
    S.e31Inner_l_tangent hv]
  norm_num

theorem isPseudoOrthonormalFrame_frenet {v : ℝ} (hv : v ∈ S.J) :
    PseudoEuclidean.IsPseudoOrthonormalFrame e31Sign ![-1, 1, 1]
      ![S.l v, S.sphereTangent v, S.sphereNormal v] := by
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun a b ↦ ?_⟩
  simp only [← e31Inner_def]
  fin_cases a <;> fin_cases b <;> dsimp
  · exact S.e31Inner_l_self hv
  · exact S.e31Inner_l_tangent hv
  · rw [e31Inner_comm]; exact S.e31Inner_normal_l v
  · rw [e31Inner_comm]; exact S.e31Inner_l_tangent hv
  · exact S.e31Inner_tangent_self hv
  · rw [e31Inner_comm]; exact S.e31Inner_normal_tangent v
  · exact S.e31Inner_normal_l v
  · exact S.e31Inner_normal_tangent v
  · exact S.e31Inner_normal_self hv

private theorem frenet_expand {v : ℝ} (hv : v ∈ S.J) (w : Fin 3 → ℝ) :
    w = -e31Inner w (S.l v) • S.l v + e31Inner w (S.sphereTangent v) • S.sphereTangent v +
      e31Inner w (S.sphereNormal v) • S.sphereNormal v := by
  have hexp := PseudoEuclidean.eq_sum_dualOneForm_smul isCausalSignVec_e31Sign
    (S.isPseudoOrthonormalFrame_frenet hv) w
  rw [Fin.sum_univ_three] at hexp
  simp only [PseudoEuclidean.dualOneForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, one_mul, neg_mul, ← e31Inner_def] at hexp
  simpa [neg_smul, add_assoc] using hexp

theorem deriv_l_eq (v : ℝ) : deriv S.l v = S.sphereTangent v := by rw [sphereTangent_def]

theorem deriv_sphereTangent_eq {v : ℝ} (hv : v ∈ S.J) :
    deriv S.sphereTangent v = S.kappa v • S.sphereNormal v + S.l v := by
  have hlt : (fun s ↦ e31Inner (S.l s) (S.sphereTangent s)) =ᶠ[nhds v] fun _ ↦ (0 : ℝ) :=
    Filter.eventuallyEq_of_mem (S.isOpen_J.mem_nhds hv) fun s hs ↦ S.e31Inner_l_tangent hs
  have hd_lt := (hasDerivAt_e31Inner (S.differentiableAt_l hv).hasDerivAt
    (S.differentiableAt_sphereTangent hv).hasDerivAt).deriv
  rw [hlt.deriv_eq, deriv_const, S.deriv_l_eq, S.e31Inner_tangent_self hv] at hd_lt
  have h1 : e31Inner (deriv S.sphereTangent v) (S.l v) = -1 := by
    rw [e31Inner_comm]; linarith
  have htt : (fun s ↦ e31Inner (S.sphereTangent s) (S.sphereTangent s)) =ᶠ[nhds v]
      fun _ ↦ (1 : ℝ) :=
    Filter.eventuallyEq_of_mem (S.isOpen_J.mem_nhds hv) fun s hs ↦ S.e31Inner_tangent_self hs
  have hd_tt := (hasDerivAt_e31Inner (S.differentiableAt_sphereTangent hv).hasDerivAt
    (S.differentiableAt_sphereTangent hv).hasDerivAt).deriv
  rw [htt.deriv_eq, deriv_const, e31Inner_comm (S.sphereTangent v) (deriv S.sphereTangent v)]
    at hd_tt
  have h2 : e31Inner (deriv S.sphereTangent v) (S.sphereTangent v) = 0 := by linarith
  rw [S.frenet_expand hv (deriv S.sphereTangent v), h1, h2, ← kappa_def]
  simp only [neg_neg, one_smul, zero_smul, add_zero, add_comm]

theorem deriv_sphereNormal_eq {v : ℝ} (hv : v ∈ S.J) :
    deriv S.sphereNormal v = (-S.kappa v) • S.sphereTangent v := by
  have hnl : (fun s ↦ e31Inner (S.sphereNormal s) (S.l s)) = fun _ ↦ (0 : ℝ) := by
    ext s; exact S.e31Inner_normal_l s
  have hd_nl := (hasDerivAt_e31Inner (S.differentiableAt_sphereNormal hv).hasDerivAt
    (S.differentiableAt_l hv).hasDerivAt).deriv
  rw [hnl, deriv_const, S.deriv_l_eq, S.e31Inner_normal_tangent v, add_zero] at hd_nl
  have hnt : (fun s ↦ e31Inner (S.sphereNormal s) (S.sphereTangent s)) = fun _ ↦ (0 : ℝ) := by
    ext s; exact S.e31Inner_normal_tangent s
  have hd_nt := (hasDerivAt_e31Inner (S.differentiableAt_sphereNormal hv).hasDerivAt
    (S.differentiableAt_sphereTangent hv).hasDerivAt).deriv
  rw [hnt, deriv_const, e31Inner_comm (S.sphereNormal v), ← kappa_def] at hd_nt
  have hnn : (fun s ↦ e31Inner (S.sphereNormal s) (S.sphereNormal s)) =ᶠ[nhds v]
      fun _ ↦ (1 : ℝ) :=
    Filter.eventuallyEq_of_mem (S.isOpen_J.mem_nhds hv) fun s hs ↦ S.e31Inner_normal_self hs
  have hd_nn := (hasDerivAt_e31Inner (S.differentiableAt_sphereNormal hv).hasDerivAt
    (S.differentiableAt_sphereNormal hv).hasDerivAt).deriv
  rw [hnn.deriv_eq, deriv_const, e31Inner_comm (S.sphereNormal v) (deriv S.sphereNormal v)]
    at hd_nn
  have h1 : e31Inner (deriv S.sphereNormal v) (S.l v) = 0 := hd_nl.symm
  have h2 : e31Inner (deriv S.sphereNormal v) (S.sphereTangent v) = -S.kappa v := by linarith
  have h3 : e31Inner (deriv S.sphereNormal v) (S.sphereNormal v) = 0 := by linarith
  rw [S.frenet_expand hv (deriv S.sphereNormal v), h1, h2, h3]
  simp

theorem deriv_f_mul_second_sub {u : ℝ} (hu : u ∈ S.I) :
    deriv S.f u * deriv (deriv S.f) u - deriv S.g u * deriv (deriv S.g) u = 0 := by
  have hm : (fun s ↦ deriv S.f s ^ 2 - deriv S.g s ^ 2) =ᶠ[nhds u] fun _ ↦ (1 : ℝ) :=
    Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds hu) fun s hs ↦ S.unitSpeed_meridian s hs
  have hd := (((S.differentiableAt_deriv_f hu).hasDerivAt.fun_pow 2).fun_sub
    ((S.differentiableAt_deriv_g hu).hasDerivAt.fun_pow 2)).deriv
  rw [hm.deriv_eq, deriv_const] at hd
  norm_num at hd
  linarith

theorem deriv_deriv_f_eq {u : ℝ} (hu : u ∈ S.I) :
    deriv (deriv S.f) u = S.kappaM u * deriv S.g u := by
  have hs := S.unitSpeed_meridian u hu
  have ho := S.deriv_f_mul_second_sub hu
  rw [kappaM_def]
  linear_combination -deriv (deriv S.f) u * hs + deriv S.f u * ho

theorem deriv_deriv_g_eq {u : ℝ} (hu : u ∈ S.I) :
    deriv (deriv S.g) u = S.kappaM u * deriv S.f u := by
  have hs := S.unitSpeed_meridian u hu
  have ho := S.deriv_f_mul_second_sub hu
  rw [kappaM_def]
  linear_combination -deriv (deriv S.g) u * hs + deriv S.g u * ho

theorem hasDerivAt_f_mul_deriv_g {u : ℝ} (hu : u ∈ S.I) :
    HasDerivAt (fun s ↦ S.f s * deriv S.g s)
      (deriv S.f u * (S.f u * S.kappaM u + deriv S.g u)) u := by
  have h := (S.differentiableAt_f hu).hasDerivAt.fun_mul
    (S.differentiableAt_deriv_g hu).hasDerivAt
  rw [S.deriv_deriv_g_eq hu] at h
  exact h.congr_deriv (by ring)

theorem deriv_g_mul_curvature_term {u : ℝ} (hu : u ∈ S.I) :
    deriv S.g u * (S.f u * S.kappaM u + deriv S.g u) =
      S.f u * deriv (deriv S.f) u + deriv S.f u ^ 2 - 1 := by
  have hs := S.unitSpeed_meridian u hu
  have hk := S.deriv_deriv_f_eq hu
  linear_combination -S.f u * hk - hs

end FrenetAndMeridian

section FrameAndDerivatives

variable (S : SecondKindMeridianSurface)

theorem partialU_immersion {u v : ℝ} (hu : u ∈ S.I) :
    partialU S.immersion u v = deriv S.f u • embedE31 (S.l v) + deriv S.g u • stdE1 := by
  rw [partialU_def]
  have hfun : (fun s ↦ S.immersion s v) = fun s ↦ S.f s • embedE31 (S.l v) + S.g s • stdE1 := by
    ext s; rw [immersion_def]
  rw [hfun]
  exact (hasDerivAt_const_smul_add (S.differentiableAt_f hu) (S.differentiableAt_g hu)).deriv

theorem partialV_immersion {u v : ℝ} (hv : v ∈ S.J) :
    partialV S.immersion u v = S.f u • embedE31 (S.sphereTangent v) := by
  rw [partialV_def]
  have hfun : (fun s ↦ S.immersion u s) = fun s ↦ S.f u • embedE31 (S.l s) + S.g u • stdE1 := by
    ext s; rw [immersion_def]
  have hd := ((hasDerivAt_const v (S.f u)).fun_smul
    (hasDerivAt_embedE31 (S.differentiableAt_l hv).hasDerivAt)).fun_add
    (hasDerivAt_const v (S.g u • stdE1))
  rw [hfun, hd.deriv, sphereTangent_def]
  simp

theorem frameX_eq {u v : ℝ} (hu : u ∈ S.I) :
    S.frameX u v = deriv S.f u • embedE31 (S.l v) + deriv S.g u • stdE1 := by
  rw [frameX_def]; exact S.partialU_immersion hu

theorem frameY_eq {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.frameY u v = embedE31 (S.sphereTangent v) := by
  rw [frameY_def, S.partialV_immersion hv, smul_smul, inv_mul_cancel₀ (S.f_ne_zero hu), one_smul]

theorem metricE_eq {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) : S.metricE u v = -1 := by
  rw [metricE_def, S.partialU_immersion hu, r41Inner_add_left, r41Inner_add_right,
    r41Inner_add_right, r41Inner_smul_left, r41Inner_smul_right, r41Inner_smul_left,
    r41Inner_smul_right, r41Inner_smul_left, r41Inner_smul_right, r41Inner_smul_left,
    r41Inner_smul_right, r41Inner_embedE31, r41Inner_embedE31_stdE1, r41Inner_stdE1_embedE31,
    r41Inner_stdE1_self, S.e31Inner_l_self hv]
  linear_combination -S.unitSpeed_meridian u hu

theorem metricF_eq {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) : S.metricF u v = 0 := by
  rw [metricF_def, S.partialU_immersion hu, S.partialV_immersion hv, r41Inner_add_left,
    r41Inner_smul_left, r41Inner_smul_right, r41Inner_smul_left, r41Inner_smul_right,
    r41Inner_embedE31, r41Inner_stdE1_embedE31, S.e31Inner_l_tangent hv]
  ring

theorem metricG_eq {u v : ℝ} (hv : v ∈ S.J) : S.metricG u v = S.f u ^ 2 := by
  rw [metricG_def, S.partialV_immersion hv, r41Inner_smul_left, r41Inner_smul_right,
    r41Inner_embedE31, S.e31Inner_tangent_self hv]
  ring

theorem isPseudoOrthonormalFrame_adapted {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    PseudoEuclidean.IsPseudoOrthonormalFrame r41Sign causalSigns (S.adaptedFrame u v) := by
  refine ⟨fun i ↦ by fin_cases i <;> simp, fun a b ↦ ?_⟩
  simp only [← r41Inner_def, adaptedFrame_def]
  rw [S.frameX_eq hu, S.frameY_eq hu hv, frameN1_def, frameN2_def]
  have hl1 := S.e31Inner_l_self hv
  have hlt := S.e31Inner_l_tangent hv
  have htt := S.e31Inner_tangent_self hv
  have hnl := S.e31Inner_normal_l v
  have hnt := S.e31Inner_normal_tangent v
  have hnn := S.e31Inner_normal_self hv
  have hln : e31Inner (S.l v) (S.sphereNormal v) = 0 := by rw [e31Inner_comm]; exact hnl
  have htn : e31Inner (S.sphereTangent v) (S.sphereNormal v) = 0 := by
    rw [e31Inner_comm]; exact hnt
  have htl : e31Inner (S.sphereTangent v) (S.l v) = 0 := by rw [e31Inner_comm]; exact hlt
  have hmer := S.unitSpeed_meridian u hu
  fin_cases a <;> fin_cases b <;> dsimp <;>
    simp only [r41Inner_add_left, r41Inner_add_right, r41Inner_smul_left, r41Inner_smul_right,
      r41Inner_embedE31, r41Inner_embedE31_stdE1, r41Inner_stdE1_embedE31, r41Inner_stdE1_self,
      hl1, hlt, htl, htt, hnl, hnt, hln, htn, hnn,
      causalSigns_zero, causalSigns_one, causalSigns_two, causalSigns_three] <;>
    first | linear_combination -hmer | linear_combination hmer | ring

theorem embedE31_l_eq {u v : ℝ} (hu : u ∈ S.I) :
    embedE31 (S.l v) = deriv S.f u • S.frameX u v - deriv S.g u • S.frameN2 u v := by
  rw [S.frameX_eq hu, frameN2_def]
  have hs := S.unitSpeed_meridian u hu
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination embedE31 (S.l v) i * (-hs)

theorem covDerivX_X_eq {u v : ℝ} (hu : u ∈ S.I) :
    S.covDerivX S.frameX u v = S.kappaM u • S.frameN2 u v := by
  rw [covDerivX_def, partialU_def]
  have hfun : (fun s ↦ S.frameX s v) =ᶠ[nhds u]
      fun s ↦ deriv S.f s • embedE31 (S.l v) + deriv S.g s • stdE1 :=
    Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds hu) fun s hs ↦ S.frameX_eq hs
  rw [hfun.deriv_eq, (hasDerivAt_const_smul_add (S.differentiableAt_deriv_f hu)
    (S.differentiableAt_deriv_g hu)).deriv, S.deriv_deriv_f_eq hu, S.deriv_deriv_g_eq hu,
    frameN2_def]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem covDerivX_Y_eq {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.covDerivX S.frameY u v = 0 := by
  rw [covDerivX_def, partialU_def]
  have hfun : (fun s ↦ S.frameY s v) =ᶠ[nhds u] fun _ ↦ embedE31 (S.sphereTangent v) :=
    Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds hu) fun s hs ↦ S.frameY_eq hs hv
  rw [hfun.deriv_eq, deriv_const]

theorem covDerivY_X_eq {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.covDerivY S.frameX u v = (deriv S.f u / S.f u) • S.frameY u v := by
  rw [covDerivY_def, partialV_def]
  have hfun : (fun t ↦ S.frameX u t) =
      fun t ↦ deriv S.f u • embedE31 (S.l t) + deriv S.g u • stdE1 := by
    ext t; rw [S.frameX_eq hu]
  have hd := ((hasDerivAt_const v (deriv S.f u)).fun_smul
    (hasDerivAt_embedE31 (S.differentiableAt_l hv).hasDerivAt)).fun_add
    (hasDerivAt_const v (deriv S.g u • stdE1))
  rw [hfun, hd.deriv]
  simp only [zero_smul, add_zero, ← sphereTangent_def, ← S.frameY_eq hu hv, smul_smul,
    div_eq_inv_mul]

/-- Corrected `\eqref{E:Eq-mer-derivative-2}` (left bottom): the paper prints `-(f'/f) X`,
whereas metric compatibility `⟨∇̃_Y X, Y⟩ + ⟨X, ∇̃_Y Y⟩ = 0` with `⟨X, X⟩ = -1, ⟨Y, Y⟩ = 1`
requires `+(f'/f) X`. -/
theorem covDerivY_Y_eq {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.covDerivY S.frameY u v = (deriv S.f u / S.f u) • S.frameX u v +
      (S.kappa v / S.f u) • S.frameN1 u v - (deriv S.g u / S.f u) • S.frameN2 u v := by
  rw [covDerivY_def, partialV_def]
  have hfun : (fun t ↦ S.frameY u t) =ᶠ[nhds v] fun t ↦ embedE31 (S.sphereTangent t) :=
    Filter.eventuallyEq_of_mem (S.isOpen_J.mem_nhds hv) fun t ht ↦ S.frameY_eq hu ht
  rw [hfun.deriv_eq, (hasDerivAt_embedE31 (S.differentiableAt_sphereTangent hv).hasDerivAt).deriv,
    S.deriv_sphereTangent_eq hv, map_add, map_smul, S.embedE31_l_eq hu, ← S.frameN1_def u v]
  simp only [smul_add, smul_sub, smul_smul, div_eq_inv_mul, mul_comm (S.f u)⁻¹]
  module

theorem covDerivX_N1_eq (u v : ℝ) : S.covDerivX S.frameN1 u v = 0 := by
  rw [covDerivX_def, partialU_def]
  have hfun : (fun s ↦ S.frameN1 s v) = fun _ ↦ embedE31 (S.sphereNormal v) := by
    ext s; rw [frameN1_def]
  rw [hfun, deriv_const]

theorem covDerivY_N1_eq {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.covDerivY S.frameN1 u v = (-S.kappa v / S.f u) • S.frameY u v := by
  rw [covDerivY_def, partialV_def]
  have hfun : (fun t ↦ S.frameN1 u t) = fun t ↦ embedE31 (S.sphereNormal t) := by
    ext t; rw [frameN1_def]
  rw [hfun, (hasDerivAt_embedE31 (S.differentiableAt_sphereNormal hv).hasDerivAt).deriv,
    S.deriv_sphereNormal_eq hv, map_smul, ← S.frameY_eq hu hv, smul_smul, div_eq_inv_mul]

/-- Corrected `\eqref{E:Eq-mer-derivative-2}` (right row 3): the paper prints `-κ_m X`,
whereas `⟨∇̃_X X, N₂⟩ + ⟨X, ∇̃_X N₂⟩ = 0` with `⟨X, X⟩ = -1` requires `+κ_m X`. -/
theorem covDerivX_N2_eq {u v : ℝ} (hu : u ∈ S.I) :
    S.covDerivX S.frameN2 u v = S.kappaM u • S.frameX u v := by
  rw [covDerivX_def, partialU_def]
  have hfun : (fun s ↦ S.frameN2 s v) =
      fun s ↦ deriv S.g s • embedE31 (S.l v) + deriv S.f s • stdE1 := by
    ext s; rw [frameN2_def]
  have hd := ((S.differentiableAt_deriv_g hu).hasDerivAt.smul_const
    (embedE31 (S.l v))).fun_add ((S.differentiableAt_deriv_f hu).hasDerivAt.smul_const stdE1)
  rw [hfun, hd.deriv, S.deriv_deriv_g_eq hu, S.deriv_deriv_f_eq hu, S.frameX_eq hu]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem covDerivY_N2_eq {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.covDerivY S.frameN2 u v = (deriv S.g u / S.f u) • S.frameY u v := by
  rw [covDerivY_def, partialV_def]
  have hfun : (fun t ↦ S.frameN2 u t) =
      fun t ↦ deriv S.g u • embedE31 (S.l t) + deriv S.f u • stdE1 := by
    ext t; rw [frameN2_def]
  have hd := ((hasDerivAt_const v (deriv S.g u)).fun_smul
    (hasDerivAt_embedE31 (S.differentiableAt_l hv).hasDerivAt)).fun_add
    (hasDerivAt_const v (deriv S.f u • stdE1))
  rw [hfun, hd.deriv]
  simp only [zero_smul, add_zero, ← sphereTangent_def, ← S.frameY_eq hu hv, smul_smul,
    div_eq_inv_mul]

end FrameAndDerivatives

section Invariants

variable (S : SecondKindMeridianSurface)

theorem r41Inner_frame {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    r41Inner (S.frameX u v) (S.frameX u v) = -1 ∧
      r41Inner (S.frameX u v) (S.frameY u v) = 0 ∧
      r41Inner (S.frameX u v) (S.frameN1 u v) = 0 ∧
      r41Inner (S.frameX u v) (S.frameN2 u v) = 0 ∧
      r41Inner (S.frameY u v) (S.frameY u v) = 1 ∧
      r41Inner (S.frameY u v) (S.frameN1 u v) = 0 ∧
      r41Inner (S.frameY u v) (S.frameN2 u v) = 0 ∧
      r41Inner (S.frameN1 u v) (S.frameN1 u v) = 1 ∧
      r41Inner (S.frameN1 u v) (S.frameN2 u v) = 0 ∧
      r41Inner (S.frameN2 u v) (S.frameN2 u v) = 1 := by
  have hf := S.isPseudoOrthonormalFrame_adapted hu hv
  have hs (a b : Fin 4) : r41Inner (S.adaptedFrame u v a) (S.adaptedFrame u v b) =
      if a = b then causalSigns a else 0 := by
    rw [r41Inner_def]; exact hf.signedInner_eq a b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hs 0 0
  · simpa using hs 0 1
  · simpa using hs 0 2
  · simpa using hs 0 3
  · simpa using hs 1 1
  · simpa using hs 1 2
  · simpa using hs 1 3
  · simpa using hs 2 2
  · simpa using hs 2 3
  · simpa using hs 3 3

theorem secondFFCoeff_000 {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.secondFFCoeff 0 0 0 u v = 0 := by
  rw [secondFFCoeff_def]; simp only [↓reduceIte, S.covDerivX_X_eq hu, r41Inner_smul_left]
  rw [r41Inner_comm, (S.r41Inner_frame hu hv).2.2.2.2.2.2.2.2.1, mul_zero]

theorem secondFFCoeff_001 {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.secondFFCoeff 0 0 1 u v = S.kappaM u := by
  rw [secondFFCoeff_def]
  simp only [↓reduceIte, one_ne_zero, S.covDerivX_X_eq hu, r41Inner_smul_left,
    (S.r41Inner_frame hu hv).2.2.2.2.2.2.2.2.2, mul_one]

theorem secondFFCoeff_01 {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) (r : Fin 2) :
    S.secondFFCoeff 0 1 r u v = 0 := by
  rw [secondFFCoeff_def]
  simp only [↓reduceIte, one_ne_zero, S.covDerivY_X_eq hu hv, r41Inner_smul_left]
  fin_cases r
  · simp [(S.r41Inner_frame hu hv).2.2.2.2.2.1]
  · simp [(S.r41Inner_frame hu hv).2.2.2.2.2.2.1]

theorem secondFFCoeff_10 {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) (r : Fin 2) :
    S.secondFFCoeff 1 0 r u v = 0 := by
  rw [secondFFCoeff_def]
  simp only [↓reduceIte, one_ne_zero, S.covDerivX_Y_eq hu hv, r41Inner_zero_left]

theorem secondFFCoeff_110 {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.secondFFCoeff 1 1 0 u v = S.kappa v / S.f u := by
  rw [secondFFCoeff_def]
  simp only [↓reduceIte, one_ne_zero, S.covDerivY_Y_eq hu hv, r41Inner_sub_left,
    r41Inner_add_left, r41Inner_smul_left]
  have hfr := S.r41Inner_frame hu hv
  rw [hfr.2.2.1, r41Inner_comm (S.frameN2 u v), hfr.2.2.2.2.2.2.2.1, hfr.2.2.2.2.2.2.2.2.1]
  ring

theorem secondFFCoeff_111 {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.secondFFCoeff 1 1 1 u v = -deriv S.g u / S.f u := by
  rw [secondFFCoeff_def]
  simp only [↓reduceIte, one_ne_zero, S.covDerivY_Y_eq hu hv, r41Inner_sub_left,
    r41Inner_add_left, r41Inner_smul_left]
  have hfr := S.r41Inner_frame hu hv
  rw [hfr.2.2.2.1, hfr.2.2.2.2.2.2.2.2.1, hfr.2.2.2.2.2.2.2.2.2]
  ring

theorem isSymmetricSecondFF {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    PseudoEuclidean.IsSymmetricSecondFF (fun p q r ↦ S.secondFFCoeff p q r u v) := by
  intro i j r
  fin_cases i <;> fin_cases j <;> simp [S.secondFFCoeff_01 hu hv, S.secondFFCoeff_10 hu hv]

theorem secondFF_00 {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.secondFF 0 0 u v = S.kappaM u • S.frameN2 u v := by
  rw [secondFF_def, PseudoEuclidean.secondFFVec_def, Fin.sum_univ_two]
  rw [show Fin.natAdd 2 (0 : Fin 2) = 2 from rfl, show Fin.natAdd 2 (1 : Fin 2) = 3 from rfl]
  simp [S.secondFFCoeff_000 hu hv, S.secondFFCoeff_001 hu hv]

theorem secondFF_01 {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) : S.secondFF 0 1 u v = 0 := by
  rw [secondFF_def, PseudoEuclidean.secondFFVec_def, Fin.sum_univ_two]
  simp [S.secondFFCoeff_01 hu hv]

theorem secondFF_10 {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) : S.secondFF 1 0 u v = 0 := by
  rw [secondFF_def, PseudoEuclidean.secondFFVec_def, Fin.sum_univ_two]
  simp [S.secondFFCoeff_10 hu hv]

theorem secondFF_11 {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.secondFF 1 1 u v = (S.kappa v / S.f u) • S.frameN1 u v -
      (deriv S.g u / S.f u) • S.frameN2 u v := by
  rw [secondFF_def, PseudoEuclidean.secondFFVec_def, Fin.sum_univ_two]
  rw [show Fin.natAdd 2 (0 : Fin 2) = 2 from rfl, show Fin.natAdd 2 (1 : Fin 2) = 3 from rfl]
  simp [S.secondFFCoeff_110 hu hv, S.secondFFCoeff_111 hu hv, sub_eq_add_neg, neg_div]

theorem gaussCurv_eq {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.gaussCurv u v = deriv (deriv S.f) u / S.f u := by
  rw [gaussCurv_def, S.secondFF_00 hu hv, S.secondFF_11 hu hv, S.secondFF_01 hu hv]
  have hfr := S.r41Inner_frame hu hv
  simp only [r41Inner_zero_left, r41Inner_sub_right, r41Inner_smul_left, r41Inner_smul_right,
    hfr.1, hfr.2.2.2.2.1, hfr.2.1, r41Inner_comm (S.frameN2 u v) (S.frameN1 u v),
    hfr.2.2.2.2.2.2.2.2.1, hfr.2.2.2.2.2.2.2.2.2, S.deriv_deriv_f_eq hu]
  ring

theorem surfaceGaussianCurvature_eq {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J)
    {curv : (Fin 4 → ℝ) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ}
    {h : (Fin 4 → ℝ) → (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hgauss : PseudoEuclidean.SatisfiesGaussEq r41Inner r41Inner curv h)
    (hh : ∀ i j : Fin 2, h (S.adaptedFrame u v (Fin.castAdd 2 i))
      (S.adaptedFrame u v (Fin.castAdd 2 j)) = S.secondFF i j u v) :
    PseudoEuclidean.surfaceGaussianCurvature r41Inner curv (causalSigns 0) (causalSigns 1)
      (S.frameX u v) (S.frameY u v) = S.gaussCurv u v := by
  have hsg := PseudoEuclidean.surfaceGaussianCurvature_secondFFVec_fin2
    (S.isPseudoOrthonormalFrame_adapted hu hv) (by simpa [r41Inner_def] using hgauss)
    (S.isSymmetricSecondFF hu hv) fun i j ↦ by simpa [secondFF_def] using hh i j
  rw [Fin.sum_univ_two, show Fin.castAdd 2 (0 : Fin 2) = 0 from rfl,
    show Fin.castAdd 2 (1 : Fin 2) = 1 from rfl, show Fin.natAdd 2 (0 : Fin 2) = 2 from rfl,
    show Fin.natAdd 2 (1 : Fin 2) = 3 from rfl] at hsg
  simp only [adaptedFrame_zero, adaptedFrame_one, causalSigns_zero, causalSigns_one,
    causalSigns_two, causalSigns_three, S.secondFFCoeff_000 hu hv, S.secondFFCoeff_110 hu hv,
    S.secondFFCoeff_01 hu hv, S.secondFFCoeff_001 hu hv, S.secondFFCoeff_111 hu hv] at hsg
  simp only [causalSigns_zero, causalSigns_one]
  rw [show r41Inner = PseudoEuclidean.signedInner r41Sign from funext₂ r41Inner_def]
  rw [hsg, S.gaussCurv_eq hu hv, S.deriv_deriv_f_eq hu]
  field_simp [S.f_ne_zero hu]; ring

theorem meanCurvVec_eq {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.meanCurvVec u v = (S.kappa v / (2 * S.f u)) • S.frameN1 u v -
      ((S.f u * S.kappaM u + deriv S.g u) / (2 * S.f u)) • S.frameN2 u v := by
  rw [meanCurvVec_def, S.secondFF_00 hu hv, S.secondFF_11 hu hv]
  have hf0 := S.f_ne_zero hu
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem meanCurvVec_eq_paper {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J)
    (hg : deriv S.g u ≠ 0) :
    S.meanCurvVec u v = (S.kappa v / (2 * S.f u)) • S.frameN1 u v -
      ((S.f u * deriv (deriv S.f) u + deriv S.f u ^ 2 - 1) / (2 * S.f u * deriv S.g u)) •
        S.frameN2 u v := by
  rw [S.meanCurvVec_eq hu hv]
  have hterm : (S.f u * S.kappaM u + deriv S.g u) / (2 * S.f u) =
      (S.f u * deriv (deriv S.f) u + deriv S.f u ^ 2 - 1) / (2 * S.f u * deriv S.g u) := by
    have hmul := S.deriv_g_mul_curvature_term hu
    have hf0 := S.f_ne_zero hu
    field_simp
    linear_combination hmul
  rw [hterm]

theorem meanCurvSq_eq {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.meanCurvSq u v =
      (S.kappa v ^ 2 + (S.f u * S.kappaM u + deriv S.g u) ^ 2) / (4 * S.f u ^ 2) := by
  rw [meanCurvSq_def, S.meanCurvVec_eq hu hv]
  have hfr := S.r41Inner_frame hu hv
  simp only [r41Inner_sub_left, r41Inner_sub_right, r41Inner_smul_left, r41Inner_smul_right,
    hfr.2.2.2.2.2.2.2.1, hfr.2.2.2.2.2.2.2.2.1, r41Inner_comm (S.frameN2 u v),
    hfr.2.2.2.2.2.2.2.2.2]
  have hf0 := S.f_ne_zero hu
  field_simp; ring

theorem meanCurvSq_nonneg {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    0 ≤ S.meanCurvSq u v := by
  rw [S.meanCurvSq_eq hu hv]; positivity

theorem meanCurvNorm_sq {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.meanCurvNorm u v ^ 2 = S.meanCurvSq u v := by
  rw [meanCurvNorm_def, PseudoEuclidean.sq_signedNorm, ← r41Inner_def, ← meanCurvSq_def,
    abs_of_nonneg (S.meanCurvSq_nonneg hu hv)]

theorem meanCurvNorm_eq {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.meanCurvNorm u v =
      Real.sqrt (S.kappa v ^ 2 + (S.f u * S.kappaM u + deriv S.g u) ^ 2) / (2 * S.f u) := by
  rw [meanCurvNorm_def, PseudoEuclidean.signedNorm_def, ← r41Inner_def, ← meanCurvSq_def,
    abs_of_nonneg (S.meanCurvSq_nonneg hu hv), S.meanCurvSq_eq hu hv,
    Real.sqrt_div (by positivity),
    show 4 * S.f u ^ 2 = (2 * S.f u) ^ 2 by ring,
    Real.sqrt_sq (by linarith [S.pos_f u hu])]

theorem meanCurvVec_eq_zero_iff {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.meanCurvVec u v = 0 ↔ S.kappa v = 0 ∧ S.f u * S.kappaM u + deriv S.g u = 0 := by
  constructor
  · intro h0
    have hsq : S.meanCurvSq u v = 0 := by rw [meanCurvSq_def, h0, r41Inner_zero_left]
    rw [S.meanCurvSq_eq hu hv, div_eq_zero_iff] at hsq
    have hden : 4 * S.f u ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 (S.f_ne_zero hu))
    have hnum : S.kappa v ^ 2 + (S.f u * S.kappaM u + deriv S.g u) ^ 2 = 0 :=
      hsq.resolve_right hden
    exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (S.f u * S.kappaM u + deriv S.g u)]),
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (S.kappa v)])⟩
  · rintro ⟨hk, hp⟩
    rw [S.meanCurvVec_eq hu hv, hk, hp]
    simp

theorem frameN_linear_eq_zero_iff {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) {c₁ c₂ : ℝ} :
    c₁ • S.frameN1 u v + c₂ • S.frameN2 u v = 0 ↔ c₁ = 0 ∧ c₂ = 0 := by
  constructor
  · intro h
    have hfr := S.r41Inner_frame hu hv
    have h1 := congrArg (fun w ↦ r41Inner w (S.frameN1 u v)) h
    have h2 := congrArg (fun w ↦ r41Inner w (S.frameN2 u v)) h
    rw [r41Inner_zero_left, r41Inner_add_left, r41Inner_smul_left, r41Inner_smul_left,
      hfr.2.2.2.2.2.2.2.1, r41Inner_comm (S.frameN2 u v), hfr.2.2.2.2.2.2.2.2.1] at h1
    rw [r41Inner_zero_left, r41Inner_add_left, r41Inner_smul_left, r41Inner_smul_left,
      hfr.2.2.2.2.2.2.2.2.1, hfr.2.2.2.2.2.2.2.2.2] at h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩; simp

theorem normConnX_frameN1 (u v : ℝ) : S.normConnX S.frameN1 u v = 0 := by
  rw [normConnX_def, S.covDerivX_N1_eq, normProj_def]
  simp [r41Inner_zero_left]

theorem normConnY_frameN1 {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.normConnY S.frameN1 u v = 0 := by
  have hfr := S.r41Inner_frame hu hv
  rw [normConnY_def, S.covDerivY_N1_eq hu hv, normProj_def, r41Inner_smul_left,
    r41Inner_smul_left, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2.1]
  simp

theorem normConnX_frameN2 {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.normConnX S.frameN2 u v = 0 := by
  have hfr := S.r41Inner_frame hu hv
  rw [normConnX_def, S.covDerivX_N2_eq hu, normProj_def, r41Inner_smul_left,
    r41Inner_smul_left, hfr.2.2.1, hfr.2.2.2.1]
  simp

theorem normConnY_frameN2 {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J) :
    S.normConnY S.frameN2 u v = 0 := by
  have hfr := S.r41Inner_frame hu hv
  rw [normConnY_def, S.covDerivY_N2_eq hu hv, normProj_def, r41Inner_smul_left,
    r41Inner_smul_left, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2.1]
  simp

theorem normConnX_linear {α β : ℝ → ℝ → ℝ} {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J)
    (hα : DifferentiableAt ℝ (fun s ↦ α s v) u)
    (hβ : DifferentiableAt ℝ (fun s ↦ β s v) u) :
    S.normConnX (fun s t ↦ α s t • S.frameN1 s t + β s t • S.frameN2 s t) u v =
      deriv (fun s ↦ α s v) u • S.frameN1 u v + deriv (fun s ↦ β s v) u • S.frameN2 u v := by
  have hN1 : HasDerivAt (fun s ↦ S.frameN1 s v) 0 u := by
    have hfun : (fun s ↦ S.frameN1 s v) = fun _ ↦ embedE31 (S.sphereNormal v) := by
      ext s; rw [frameN1_def]
    rw [hfun]; exact hasDerivAt_const u _
  have hN2 : HasDerivAt (fun s ↦ S.frameN2 s v) (S.kappaM u • S.frameX u v) u := by
    have hd : DifferentiableAt ℝ (fun s ↦ S.frameN2 s v) u := by
      have hfun : (fun s ↦ S.frameN2 s v) =
          fun s ↦ deriv S.g s • embedE31 (S.l v) + deriv S.f s • stdE1 := by
        ext s; rw [frameN2_def]
      rw [hfun]
      exact ((S.differentiableAt_deriv_g hu).smul_const _).add
        ((S.differentiableAt_deriv_f hu).smul_const _)
    have heq := hd.hasDerivAt
    rw [← partialU_def, ← covDerivX_def, S.covDerivX_N2_eq hu] at heq
    exact heq
  have h1 : HasDerivAt (fun s ↦ α s v • S.frameN1 s v) (deriv (fun s ↦ α s v) u • S.frameN1 u v)
      u := by
    simpa only [smul_zero, zero_add] using hα.hasDerivAt.fun_smul hN1
  have h2 : HasDerivAt (fun s ↦ β s v • S.frameN2 s v)
      (deriv (fun s ↦ β s v) u • S.frameN2 u v + β u v • (S.kappaM u • S.frameX u v)) u := by
    simpa only [add_comm] using hβ.hasDerivAt.fun_smul hN2
  rw [normConnX_def, covDerivX_def, partialU_def, (h1.fun_add h2).deriv]
  simp only [smul_smul, normProj_def]
  have hfr := S.r41Inner_frame hu hv
  simp only [r41Inner_add_left, r41Inner_smul_left, hfr.2.2.1, hfr.2.2.2.1,
    hfr.2.2.2.2.2.2.2.1, hfr.2.2.2.2.2.2.2.2.1, hfr.2.2.2.2.2.2.2.2.2,
    r41Inner_comm (S.frameN2 u v)]
  simp

theorem normConnY_linear {α β : ℝ → ℝ → ℝ} {u v : ℝ} (hu : u ∈ S.I) (hv : v ∈ S.J)
    (hα : DifferentiableAt ℝ (fun t ↦ α u t) v)
    (hβ : DifferentiableAt ℝ (fun t ↦ β u t) v) :
    S.normConnY (fun s t ↦ α s t • S.frameN1 s t + β s t • S.frameN2 s t) u v =
      ((S.f u)⁻¹ * deriv (fun t ↦ α u t) v) • S.frameN1 u v +
        ((S.f u)⁻¹ * deriv (fun t ↦ β u t) v) • S.frameN2 u v := by
  have hN1 : HasDerivAt (fun t ↦ S.frameN1 u t) ((-S.kappa v) • S.frameY u v) v := by
    have hfun : (fun t ↦ S.frameN1 u t) = fun t ↦ embedE31 (S.sphereNormal t) := by
      ext t; rw [frameN1_def]
    rw [hfun, S.frameY_eq hu hv]
    have hd := hasDerivAt_embedE31 (S.differentiableAt_sphereNormal hv).hasDerivAt
    rw [S.deriv_sphereNormal_eq hv, map_smul] at hd
    exact hd
  have hN2 : HasDerivAt (fun t ↦ S.frameN2 u t) (deriv S.g u • S.frameY u v) v := by
    have hfun : (fun t ↦ S.frameN2 u t) =
        fun t ↦ deriv S.g u • embedE31 (S.l t) + deriv S.f u • stdE1 := by
      ext t; rw [frameN2_def]
    have hd := ((hasDerivAt_const v (deriv S.g u)).fun_smul
      (hasDerivAt_embedE31 (S.differentiableAt_l hv).hasDerivAt)).fun_add
      (hasDerivAt_const v (deriv S.f u • stdE1))
    rw [hfun, S.frameY_eq hu hv]
    exact hd.congr_deriv (by simp [sphereTangent_def])
  have h1 := hα.hasDerivAt.fun_smul hN1
  have h2 := hβ.hasDerivAt.fun_smul hN2
  rw [normConnY_def, covDerivY_def, partialV_def, (h1.fun_add h2).deriv]
  simp only [smul_add, smul_smul, normProj_def]
  have hfr := S.r41Inner_frame hu hv
  simp only [r41Inner_add_left, r41Inner_smul_left, hfr.2.2.2.2.2.1, hfr.2.2.2.2.2.2.1,
    hfr.2.2.2.2.2.2.2.1, hfr.2.2.2.2.2.2.2.2.1, hfr.2.2.2.2.2.2.2.2.2,
    r41Inner_comm (S.frameN2 u v)]
  simp

/-- **Proposition 4.4**: Every timelike second kind meridian surface `M^{II}_m` has flat normal
connection (`K^⊥ = 0` on `I × J`). -/
theorem hasFlatNormalConnection : S.HasFlatNormalConnection := by
  rw [hasFlatNormalConnection_iff]
  intro u hu v hv
  rw [normCurv_def, normCurvTensor_def]
  have h1 : S.normConnX (S.normConnY S.frameN1) u v = 0 := by
    rw [normConnX_def, covDerivX_def, partialU_def]
    have heq : (fun s ↦ S.normConnY S.frameN1 s v) =ᶠ[nhds u] fun _ ↦ 0 :=
      Filter.eventuallyEq_of_mem (S.isOpen_I.mem_nhds hu) fun s hs ↦ S.normConnY_frameN1 hs hv
    rw [heq.deriv_eq, deriv_const, normProj_def]
    simp [r41Inner_zero_left]
  have h2 : S.normConnY (S.normConnX S.frameN1) u v = 0 := by
    rw [normConnY_def, covDerivY_def, partialV_def]
    have hfun : (fun t ↦ S.normConnX S.frameN1 u t) = fun _ ↦ 0 :=
      funext fun t ↦ S.normConnX_frameN1 u t
    rw [hfun, deriv_const, smul_zero, normProj_def]
    simp [r41Inner_zero_left]
  rw [h1, h2, S.normConnY_frameN1 hu hv]
  simp [r41Inner_zero_left]

/-- **Remark 4.6(i)** (`κ = 0`): when `κ = 0` on `J`, `N₁` is constant across `I × J`, so
`M^{II}_m` lies in an affine hyperplane of `R^4_1` (note `covDerivX N₂ = κ_m X` need not
vanish). -/
theorem liesInHyperplane_of_kappa_eq_zero (hk : ∀ v ∈ S.J, S.kappa v = 0) :
    S.LiesInHyperplane := by
  rw [liesInHyperplane_iff, liesInHyperplaneOn_iff]
  obtain ⟨u₀, hu₀⟩ := S.nonempty_I
  obtain ⟨v₀, hv₀⟩ := S.nonempty_J
  have hN1_const : ∀ v ∈ S.J, S.sphereNormal v = S.sphereNormal v₀ := fun v hv ↦ by
    have hderiv : ∀ w ∈ S.J, deriv S.sphereNormal w = 0 := fun w hw ↦ by
      rw [S.deriv_sphereNormal_eq hw, hk w hw, neg_zero, zero_smul]
    have hdiff : DifferentiableOn ℝ S.sphereNormal S.J :=
      fun _ hw ↦ (S.differentiableAt_sphereNormal hw).differentiableWithinAt
    exact S.isOpen_J.is_const_of_deriv_eq_zero S.convex_J.isPreconnected hdiff hderiv hv hv₀
  have hN1_ne : S.frameN1 u₀ v₀ ≠ 0 := by
    intro h0
    have h1 := (S.r41Inner_frame hu₀ hv₀).2.2.2.2.2.2.2.1
    rw [h0, r41Inner_zero_left] at h1
    norm_num at h1
  refine ⟨S.immersion u₀ v₀, S.frameN1 u₀ v₀, hN1_ne, fun u _ v hv ↦ ?_⟩
  have horth : ∀ s t, t ∈ S.J → r41Inner (S.immersion s t) (S.frameN1 u₀ v₀) = 0 := by
    intro s t ht
    rw [immersion_def, frameN1_def, r41Inner_add_left, r41Inner_smul_left, r41Inner_smul_left,
      r41Inner_embedE31, r41Inner_stdE1_embedE31, ← hN1_const t ht,
      e31Inner_comm (S.l t), S.e31Inner_normal_l t]
    ring
  rw [r41Inner_sub_left, horth u v hv, horth u₀ v₀ hv₀, sub_self]

/-- **Remark 4.6(ii)** (`κ_m = 0`): if the meridian curvature vanishes on `I`, `M^{II}_m` is flat
with flat normal connection. -/
theorem isFlat_of_kappaM_eq_zero (hkm : ∀ u ∈ S.I, S.kappaM u = 0) :
    S.IsFlat ∧ S.HasFlatNormalConnection := by
  rw [isFlat_iff]
  refine ⟨fun u hu v hv ↦ ?_, S.hasFlatNormalConnection⟩
  rw [S.gaussCurv_eq hu hv, S.deriv_deriv_f_eq hu, hkm u hu]
  ring

end Invariants

end SecondKindMeridianSurface

end Papers.arxiv_2605_29037
