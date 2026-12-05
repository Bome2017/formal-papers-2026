module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López,
   "Circles-foliated stationary surfaces of the Dirichlet energy", arXiv:2605.11646,
   https://arxiv.org/abs/2605.11646. Original paper copyright © 2026 Rafael López, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2605_11646.AnisotropicCharts
public import Papers.arxiv_2605_11646.TrigPoly

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Parallel Foliation Planes for Dirichlet CAMC Cyclic Surfaces

This module formalizes Section 4.1 of `arXiv:2605.11646`: every smooth regular circle-foliated
surface `F : CyclicFoliation` with constant anisotropic mean curvature `Λ : ℝ` (for either
`Λ = 0` or `Λ ≠ 0`) for the Dirichlet surface energy has mutually parallel foliation planes
(`F.HasParallelPlanes`).

## Proof outline

1. On the nonempty open connected parameter interval `F.domain ⊆ ℝ`, `F.HasParallelPlanes` holds
   if and only if `deriv F.planeNormal = 0` on `F.domain`.
2. Assuming for contradiction that `deriv F.planeNormal s₀ ≠ 0` at some `s₀ ∈ F.domain`, on the
   open neighborhood `U = {s ∈ F.domain | deriv F.planeNormal s ≠ 0}` the unit plane normal
   `t = F.planeNormal` admits a smooth right-handed moving Frenet frame `(t, n, b)` with
   `κ = ‖t'‖ > 0` and Frenet equations `t' = κ n`, `n' = -κ t + τ b`, `b' = -τ n`.
3. Locally around any `s₀ ∈ U`, the Frenet circle parametrization
   `X(s, θ) = c(s) + r(s) (cos θ n(s) + sin θ b(s))` is an orientation-preserving `C²`
   reparametrization of `F.param`, hence inherits the Dirichlet CAMC polynomial identity
   `dirichletAnisotropicMeanCurvatureDir_h2_poly` on the nonempty open non-vertical locus.
4. Lifting the trigonometric identity to `Polynomial ℂ` via `cosPoly` and `sinPoly` yields a
   polynomial `P` of degree at most `20` vanishing identically on the unit circle. Degree bounds
   kill the `E₁`-quadratic contribution (`natDegree ≤ 17`), isolating the leading coefficients at
   degree `20` (for `Λ ≠ 0`) and degree `19` (for `Λ = 0`), forcing `⟨e₂, n(s₀)⟩ = ⟨e₂, b(s₀)⟩ = 0`
   and hence `t(s) = ±e₂` on all of `U`.
5. Continuity on a connected open ball around `s₀` inside `U` forces `t` to be constant near `s₀`,
   contradicting `deriv t s₀ ≠ 0`.

## Main declarations

- `CyclicFoliation.hasParallelPlanes_iff_deriv_planeNormal_eq_zero`
- `CyclicFoliation.hasParallelPlanes_of_isDirichletCAMC`

## Source correspondence

Corresponds to `arXiv:2605.11646`, Section 4.1 (Claim: the planes of the foliation are parallel,
first half of Theorems 1.3 and 1.5).
-/

public section

namespace Papers.arxiv_2605_11646

open Function Matrix ParametricSurface Polynomial Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Derivative Characterization of Parallel Foliation Planes -/

/-- A `CyclicFoliation` has mutually parallel foliation planes if and only if the derivative of
`F.planeNormal` vanishes identically on `F.domain`. -/
theorem CyclicFoliation.hasParallelPlanes_iff_deriv_planeNormal_eq_zero (F : CyclicFoliation) :
    F.HasParallelPlanes ↔ ∀ s ∈ F.domain, deriv F.planeNormal s = 0 := by
  rw [F.hasParallelPlanes_iff_planeNormal_eq]
  refine ⟨fun hconst s hs ↦ ?_, fun hderiv s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  · have hev : F.planeNormal =ᶠ[𝓝 s] fun _ ↦ F.planeNormal s := by
      filter_upwards [F.isOpen_domain.mem_nhds hs] with y hy
      exact (hconst s hs y hy).symm
    rw [hev.deriv_eq, deriv_const]
  · have hconv : Convex ℝ F.domain :=
      (isPreconnected_iff_ordConnected.mp F.isPreconnected_domain).convex
    have hdiff : DifferentiableOn ℝ F.planeNormal F.domain :=
      F.smooth_planeNormal.differentiableOn (by simp)
    refine hconv.is_const_of_fderivWithin_eq_zero hdiff (fun s hs ↦ ?_) hs₂ hs₁ |>.symm
    rw [fderivWithin_of_isOpen F.isOpen_domain hs]
    apply ContinuousLinearMap.ext
    intro v
    rw [zero_apply]
    calc
      fderiv ℝ F.planeNormal s v = fderiv ℝ F.planeNormal s (v • (1 : ℝ)) := by simp
      _ = v • deriv F.planeNormal s := by rw [map_smul]; rfl
      _ = 0 := by rw [hderiv s hs, smul_zero]

/-! ### 2. Orthonormal Frame Algebra, Local Smooth Angle Shift, and `circleParam` Derivatives -/

private lemma inner_onb {t₀ n₀ b₀ : ℝ³} (ht : ‖t₀‖ = 1) (hn : ‖n₀‖ = 1)
    (htn : inner ℝ t₀ n₀ = 0) (hb : b₀ = toLp 2 (ofLp t₀ ⨯₃ ofLp n₀))
    (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    inner ℝ (a₁ • t₀ + b₁ • n₀ + c₁ • b₀) (a₂ • t₀ + b₂ • n₀ + c₂ • b₀) =
      a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  have hcr := TauCeti.cross_orthonormal ht hn htn
  rw [← hb] at hcr
  have htt : inner ℝ t₀ t₀ = 1 := by rw [real_inner_self_eq_norm_sq, ht, one_pow]
  have hnn : inner ℝ n₀ n₀ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hbb : inner ℝ b₀ b₀ = 1 := by rw [real_inner_self_eq_norm_sq, hcr.1, one_pow]
  have hnt : inner ℝ n₀ t₀ = 0 := by rw [real_inner_comm, htn]
  have htb : inner ℝ t₀ b₀ = 0 := hcr.2.1
  have hbt : inner ℝ b₀ t₀ = 0 := by rw [real_inner_comm, htb]
  have hnb : inner ℝ n₀ b₀ = 0 := hcr.2.2.1
  have hbn : inner ℝ b₀ n₀ = 0 := by rw [real_inner_comm, hnb]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    htt, hnn, hbb, htn, hnt, htb, hbt, hnb, hbn]
  ring

private lemma cross_onb {t₀ n₀ b₀ : ℝ³} (ht : ‖t₀‖ = 1) (hn : ‖n₀‖ = 1)
    (htn : inner ℝ t₀ n₀ = 0) (hb : b₀ = toLp 2 (ofLp t₀ ⨯₃ ofLp n₀))
    (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    toLp 2 (ofLp (a₁ • t₀ + b₁ • n₀ + c₁ • b₀) ⨯₃ ofLp (a₂ • t₀ + b₂ • n₀ + c₂ • b₀)) =
      (b₁ * c₂ - c₁ * b₂) • t₀ + (c₁ * a₂ - a₁ * c₂) • n₀ + (a₁ * b₂ - b₁ * a₂) • b₀ := by
  have hco := cross_orthonormal_ofLp ht hn htn
  have htn_cr : ofLp t₀ ⨯₃ ofLp n₀ = ofLp b₀ := by rw [hb, ofLp_toLp]
  have hnt_cr : ofLp n₀ ⨯₃ ofLp t₀ = -ofLp b₀ := by rw [← cross_anticomm, htn_cr]
  have hbt_cr : ofLp b₀ ⨯₃ ofLp t₀ = ofLp n₀ := by rw [hb, ofLp_toLp, hco.1]
  have htb_cr : ofLp t₀ ⨯₃ ofLp b₀ = -ofLp n₀ := by rw [← cross_anticomm, hbt_cr]
  have hbn_cr : ofLp b₀ ⨯₃ ofLp n₀ = -ofLp t₀ := by rw [hb, ofLp_toLp, hco.2]
  have hnb_cr : ofLp n₀ ⨯₃ ofLp b₀ = ofLp t₀ := by rw [← cross_anticomm, hbn_cr, neg_neg]
  ext k
  simp only [ofLp_add, ofLp_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    cross_self, htn_cr, hnt_cr, hbt_cr, htb_cr, hbn_cr, hnb_cr, Pi.add_apply, Pi.smul_apply,
    Pi.neg_apply, Pi.zero_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma eq_sum_onb {t₀ n₀ b₀ : ℝ³} (ht : ‖t₀‖ = 1) (hn : ‖n₀‖ = 1)
    (htn : inner ℝ t₀ n₀ = 0) (hb : b₀ = toLp 2 (ofLp t₀ ⨯₃ ofLp n₀)) (v : ℝ³) :
    v = inner ℝ v t₀ • t₀ + inner ℝ v n₀ • n₀ + inner ℝ v b₀ • b₀ := by
  have hcr := TauCeti.cross_orthonormal ht hn htn
  have htt : inner ℝ t₀ t₀ = 1 := by rw [real_inner_self_eq_norm_sq, ht, one_pow]
  have htb : inner ℝ t₀ b₀ = 0 := by rw [hb]; exact hcr.2.1
  let w := v - inner ℝ v t₀ • t₀
  have hwt : inner ℝ t₀ w = 0 := by
    dsimp [w]; rw [inner_sub_right, real_inner_smul_right, htt, mul_one, real_inner_comm, sub_self]
  have hw := (hcr.2.2.2 w).mp hwt
  rw [← hb] at hw
  have hwn : inner ℝ n₀ w = inner ℝ v n₀ := by
    dsimp [w]; rw [inner_sub_right, real_inner_smul_right, real_inner_comm t₀ n₀, htn, mul_zero,
      sub_zero, real_inner_comm]
  have hwb : inner ℝ b₀ w = inner ℝ v b₀ := by
    dsimp [w]; rw [inner_sub_right, real_inner_smul_right, real_inner_comm t₀ b₀, htb, mul_zero,
      sub_zero, real_inner_comm]
  rw [hwn, hwb] at hw
  have hv : v = inner ℝ v t₀ • t₀ + w := (add_sub_cancel (inner ℝ v t₀ • t₀) v).symm
  conv_lhs => rw [hv, hw, ← add_assoc]

private lemma exists_contDiffAt_angle_pos {u v : ℝ → ℝ} {s₀ : ℝ}
    (hu : ContDiffAt ℝ 2 u s₀) (hv : ContDiffAt ℝ 2 v s₀)
    (huv : ∀ᶠ s in 𝓝 s₀, u s ^ 2 + v s ^ 2 = 1) (hu_pos : 0 < u s₀) :
    ∃ ψ : ℝ → ℝ, ContDiffAt ℝ 2 ψ s₀ ∧
      ∀ᶠ s in 𝓝 s₀, Real.cos (ψ s) = u s ∧ Real.sin (ψ s) = v s := by
  refine ⟨fun s ↦ Real.arctan (v s / u s), ?_, ?_⟩
  · exact (Real.contDiff_arctan.contDiffAt.of_le le_top).comp s₀ (hv.div hu hu_pos.ne')
  · have hu_ev : ∀ᶠ s in 𝓝 s₀, 0 < u s :=
      hu.continuousAt.eventually (isOpen_Ioi.mem_nhds hu_pos)
    filter_upwards [huv, hu_ev] with s hsq hpos
    have hrad : Real.sqrt (1 + (v s / u s) ^ 2) = (u s)⁻¹ := by
      have h1 : 1 + (v s / u s) ^ 2 = (u s)⁻¹ ^ 2 := by
        field_simp [hpos.ne']
        linarith
      rw [h1, Real.sqrt_sq (inv_nonneg.mpr hpos.le)]
    constructor
    · rw [Real.cos_arctan, hrad, one_div, inv_inv]
    · rw [Real.sin_arctan, hrad, div_inv_eq_mul, div_mul_cancel₀ _ hpos.ne']

private lemma exists_contDiffAt_angle_of_sq_add_sq_eq_one {u v : ℝ → ℝ} {s₀ : ℝ}
    (hu : ContDiffAt ℝ 2 u s₀) (hv : ContDiffAt ℝ 2 v s₀)
    (huv : ∀ᶠ s in 𝓝 s₀, u s ^ 2 + v s ^ 2 = 1) :
    ∃ ψ : ℝ → ℝ, ContDiffAt ℝ 2 ψ s₀ ∧
      ∀ᶠ s in 𝓝 s₀, Real.cos (ψ s) = u s ∧ Real.sin (ψ s) = v s := by
  have hsq₀ : u s₀ ^ 2 + v s₀ ^ 2 = 1 := huv.self_of_nhds
  rcases lt_trichotomy (u s₀) 0 with hu_neg | hu_zero | hu_pos
  · obtain ⟨ψ₀, hψ₀, hev⟩ := exists_contDiffAt_angle_pos hu.neg hv.neg
      (huv.mono fun s hs ↦ by linear_combination hs) (neg_pos.mpr hu_neg)
    refine ⟨fun s ↦ ψ₀ s + Real.pi, hψ₀.add contDiffAt_const, hev.mono fun s ⟨hc, hs⟩ ↦ ?_⟩
    rw [Real.cos_add_pi, Real.sin_add_pi, hc, hs, neg_neg, neg_neg]
    exact ⟨rfl, rfl⟩
  · have hv_ne : v s₀ ≠ 0 := by intro hv0; rw [hu_zero, hv0] at hsq₀; norm_num at hsq₀
    rcases lt_or_gt_of_ne hv_ne with hv_neg | hv_pos
    · obtain ⟨ψ₀, hψ₀, hev⟩ := exists_contDiffAt_angle_pos hv.neg hu
        (huv.mono fun s hs ↦ by linear_combination hs) (neg_pos.mpr hv_neg)
      refine ⟨fun s ↦ ψ₀ s - Real.pi / 2, hψ₀.sub contDiffAt_const, hev.mono fun s ⟨hc, hs⟩ ↦ ?_⟩
      rw [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, hc, hs, neg_neg]
      exact ⟨rfl, rfl⟩
    · obtain ⟨ψ₀, hψ₀, hev⟩ := exists_contDiffAt_angle_pos hv hu.neg
        (huv.mono fun s hs ↦ by linear_combination hs) hv_pos
      refine ⟨fun s ↦ ψ₀ s + Real.pi / 2, hψ₀.add contDiffAt_const, hev.mono fun s ⟨hc, hs⟩ ↦ ?_⟩
      rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, hc, hs, neg_neg]
      exact ⟨rfl, rfl⟩
  · exact exists_contDiffAt_angle_pos hu hv huv hu_pos

private lemma normalCross_congr_of_eventuallyEq {σ₁ σ₂ : ℝ² → ℝ³} {p : ℝ²}
    (h : σ₁ =ᶠ[𝓝 p] σ₂) : normalCross σ₁ p = normalCross σ₂ p := by
  have hfd : fderiv ℝ σ₁ p = fderiv ℝ σ₂ p := h.fderiv_eq
  simp only [normalCross_def, paramTangent_def, hfd]

private lemma unitNormal_congr_of_eventuallyEq {σ₁ σ₂ : ℝ² → ℝ³} {p : ℝ²}
    (h : σ₁ =ᶠ[𝓝 p] σ₂) : unitNormal σ₁ p = unitNormal σ₂ p := by
  simp only [unitNormal_def, normalCross_congr_of_eventuallyEq h]

private lemma dirichletAnisotropicMeanCurvatureDir_congr_of_eventuallyEq (e : ℝ³)
    {σ₁ σ₂ : ℝ² → ℝ³} {p : ℝ²} (h : σ₁ =ᶠ[𝓝 p] σ₂) :
    dirichletAnisotropicMeanCurvatureDir e σ₁ p =
      dirichletAnisotropicMeanCurvatureDir e σ₂ p := by
  have hfd : fderiv ℝ σ₁ =ᶠ[𝓝 p] fderiv ℝ σ₂ := h.fderiv
  have hpt : ∀ j : Fin 2, (fun q ↦ paramTangent σ₁ q j) =ᶠ[𝓝 p]
      fun q ↦ paramTangent σ₂ q j := fun j ↦ by
    filter_upwards [hfd] with q hq
    simp only [paramTangent_def, hq]
  have hpt0 : ∀ j : Fin 2, paramTangent σ₁ p j = paramTangent σ₂ p j :=
    fun j ↦ (hpt j).self_of_nhds
  have hsd : ∀ i j : Fin 2, paramSecondDeriv σ₁ p i j = paramSecondDeriv σ₂ p i j :=
    fun i j ↦ by simp only [paramSecondDeriv_def, (hpt j).fderiv_eq]
  have hG : firstFundForm σ₁ p = firstFundForm σ₂ p := by
    ext i j; simp only [firstFundForm_apply, hpt0]
  have hν : unitNormal σ₁ p = unitNormal σ₂ p := unitNormal_congr_of_eventuallyEq h
  have hII : secondFundFormMat σ₁ p = secondFundFormMat σ₂ p := by
    ext i j; simp only [secondFundFormMat_apply, hsd, hν]
  have hH : meanCurvature σ₁ p = meanCurvature σ₂ p := by
    simp only [meanCurvature_def, weingartenMatrix_def, hG, hII]
  simp only [dirichletAnisotropicMeanCurvatureDir_def, hν, hG, hII, hpt0, hH]

private lemma contDiffAt_circleParam {c u₁ u₂ : ℝ → ℝ³} {r : ℝ → ℝ} {s : ℝ}
    (hc : ContDiffAt ℝ 2 c s) (hu₁ : ContDiffAt ℝ 2 u₁ s)
    (hu₂ : ContDiffAt ℝ 2 u₂ s) (hr : ContDiffAt ℝ 2 r s) (θ : ℝ) :
    ContDiffAt ℝ 2 (circleParam c u₁ u₂ r) (toLp 2 ![s, θ]) := by
  let P₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
  let P₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hp0 : P₀ (toLp 2 ![s, θ]) = s := by rfl
  have hc' : ContDiffAt ℝ 2 (fun q ↦ c (P₀ q)) (toLp 2 ![s, θ]) :=
    (hp0 ▸ hc).comp _ P₀.contDiff.contDiffAt
  have hu₁' : ContDiffAt ℝ 2 (fun q ↦ u₁ (P₀ q)) (toLp 2 ![s, θ]) :=
    (hp0 ▸ hu₁).comp _ P₀.contDiff.contDiffAt
  have hu₂' : ContDiffAt ℝ 2 (fun q ↦ u₂ (P₀ q)) (toLp 2 ![s, θ]) :=
    (hp0 ▸ hu₂).comp _ P₀.contDiff.contDiffAt
  have hr' : ContDiffAt ℝ 2 (fun q ↦ r (P₀ q)) (toLp 2 ![s, θ]) :=
    (hp0 ▸ hr).comp _ P₀.contDiff.contDiffAt
  have hcos : ContDiffAt ℝ 2 (fun q ↦ Real.cos (P₁ q)) (toLp 2 ![s, θ]) :=
    (Real.contDiff_cos.comp P₁.contDiff).contDiffAt
  have hsin : ContDiffAt ℝ 2 (fun q ↦ Real.sin (P₁ q)) (toLp 2 ![s, θ]) :=
    (Real.contDiff_sin.comp P₁.contDiff).contDiffAt
  rw [circleParam_def]
  exact hc'.add (hr'.smul ((hcos.smul hu₁').add (hsin.smul hu₂')))

private lemma paramSecondDeriv_circleParam_00 {c u₁ u₂ : ℝ → ℝ³} {r : ℝ → ℝ} {s : ℝ}
    (hc : ContDiffAt ℝ 2 c s) (hu₁ : ContDiffAt ℝ 2 u₁ s)
    (hu₂ : ContDiffAt ℝ 2 u₂ s) (hr : ContDiffAt ℝ 2 r s) (θ : ℝ) :
    paramSecondDeriv (circleParam c u₁ u₂ r) (toLp 2 ![s, θ]) 0 0 =
      deriv (deriv c) s + deriv (deriv r) s • (Real.cos θ • u₁ s + Real.sin θ • u₂ s) +
        (2 * deriv r s) • (Real.cos θ • deriv u₁ s + Real.sin θ • deriv u₂ s) +
        r s • (Real.cos θ • deriv (deriv u₁) s + Real.sin θ • deriv (deriv u₂) s) := by
  let P₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
  let P₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
  let p : ℝ² := toLp 2 ![s, θ]
  have hp₀ : P₀ p = s := by rfl
  have hp₁ : P₁ p = θ := by rfl
  have hc_ev : ∀ᶠ y in 𝓝 s, DifferentiableAt ℝ c y :=
    (hc.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hu₁_ev : ∀ᶠ y in 𝓝 s, DifferentiableAt ℝ u₁ y :=
    (hu₁.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hu₂_ev : ∀ᶠ y in 𝓝 s, DifferentiableAt ℝ u₂ y :=
    (hu₂.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hr_ev : ∀ᶠ y in 𝓝 s, DifferentiableAt ℝ r y :=
    (hr.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hev : (fun q ↦ paramTangent (circleParam c u₁ u₂ r) q 0) =ᶠ[𝓝 p] fun q ↦
      deriv c (P₀ q) +
        deriv r (P₀ q) • (Real.cos (P₁ q) • u₁ (P₀ q) + Real.sin (P₁ q) • u₂ (P₀ q)) +
        r (P₀ q) • (Real.cos (P₁ q) • deriv u₁ (P₀ q) + Real.sin (P₁ q) • deriv u₂ (P₀ q)) := by
    filter_upwards [P₀.continuous.continuousAt.eventually (hp₀ ▸ hc_ev),
      P₀.continuous.continuousAt.eventually (hp₀ ▸ hu₁_ev),
      P₀.continuous.continuousAt.eventually (hp₀ ▸ hu₂_ev),
      P₀.continuous.continuousAt.eventually (hp₀ ▸ hr_ev)] with q hqc hqu₁ hqu₂ hqr
    have hq : q = toLp 2 ![P₀ q, P₁ q] := by ext i; fin_cases i <;> rfl
    conv_lhs => rw [hq]
    exact paramTangent_circleParam_zero hqc hqu₁ hqu₂ hqr (P₁ q)
  have hcd : DifferentiableAt ℝ (deriv c) s :=
    (hc.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hu₁d : DifferentiableAt ℝ (deriv u₁) s :=
    (hu₁.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hu₂d : DifferentiableAt ℝ (deriv u₂) s :=
    (hu₂.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hrd : DifferentiableAt ℝ (deriv r) s :=
    (hr.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hd_c' : HasFDerivAt (fun q ↦ deriv c (P₀ q)) (P₀.smulRight (deriv (deriv c) s)) p :=
    ((hp₀ ▸ hcd.hasDerivAt).hasFDerivAt.comp p P₀.hasFDerivAt).congr_fderiv
      (by ext v; simp [hp₀])
  have hd_r : HasFDerivAt (fun q ↦ r (P₀ q)) (deriv r s • P₀) p :=
    ((hp₀ ▸ (hr.differentiableAt (by norm_num)).hasDerivAt).hasFDerivAt.comp p
      P₀.hasFDerivAt).congr_fderiv (by ext v; simp [hp₀, mul_comm])
  have hd_r' : HasFDerivAt (fun q ↦ deriv r (P₀ q)) (deriv (deriv r) s • P₀) p :=
    ((hp₀ ▸ hrd.hasDerivAt).hasFDerivAt.comp p P₀.hasFDerivAt).congr_fderiv
      (by ext v; simp [hp₀, mul_comm])
  have hd_u₁ : HasFDerivAt (fun q ↦ u₁ (P₀ q)) (P₀.smulRight (deriv u₁ s)) p :=
    ((hp₀ ▸ (hu₁.differentiableAt (by norm_num)).hasDerivAt).hasFDerivAt.comp p
      P₀.hasFDerivAt).congr_fderiv (by ext v; simp [hp₀])
  have hd_u₂ : HasFDerivAt (fun q ↦ u₂ (P₀ q)) (P₀.smulRight (deriv u₂ s)) p :=
    ((hp₀ ▸ (hu₂.differentiableAt (by norm_num)).hasDerivAt).hasFDerivAt.comp p
      P₀.hasFDerivAt).congr_fderiv (by ext v; simp [hp₀])
  have hd_u₁' : HasFDerivAt (fun q ↦ deriv u₁ (P₀ q)) (P₀.smulRight (deriv (deriv u₁) s)) p :=
    ((hp₀ ▸ hu₁d.hasDerivAt).hasFDerivAt.comp p P₀.hasFDerivAt).congr_fderiv
      (by ext v; simp [hp₀])
  have hd_u₂' : HasFDerivAt (fun q ↦ deriv u₂ (P₀ q)) (P₀.smulRight (deriv (deriv u₂) s)) p :=
    ((hp₀ ▸ hu₂d.hasDerivAt).hasFDerivAt.comp p P₀.hasFDerivAt).congr_fderiv
      (by ext v; simp [hp₀])
  have hd_cos : HasFDerivAt (fun q ↦ Real.cos (P₁ q)) ((-Real.sin θ) • P₁) p :=
    ((hp₁ ▸ Real.hasDerivAt_cos θ).hasFDerivAt.comp p P₁.hasFDerivAt).congr_fderiv
      (by ext v; simp [hp₁, mul_comm])
  have hd_sin : HasFDerivAt (fun q ↦ Real.sin (P₁ q)) (Real.cos θ • P₁) p :=
    ((hp₁ ▸ Real.hasDerivAt_sin θ).hasFDerivAt.comp p P₁.hasFDerivAt).congr_fderiv
      (by ext v; simp [hp₁, mul_comm])
  have htot := ((hd_c'.fun_add (hd_r'.fun_smul ((hd_cos.fun_smul hd_u₁).fun_add
      (hd_sin.fun_smul hd_u₂)))).fun_add
    (hd_r.fun_smul ((hd_cos.fun_smul hd_u₁').fun_add (hd_sin.fun_smul hd_u₂')))
      ).congr_of_eventuallyEq hev
  rw [paramSecondDeriv_def, htot.fderiv]
  have hP00 : P₀ (EuclideanSpace.single 0 1) = 1 := by simp [P₀]
  have hP10 : P₁ (EuclideanSpace.single 0 1) = 0 := by simp [P₁]
  ext k
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, hp₀, hp₁, hP00, hP10]
  ring

private lemma hasFDerivAt_paramTangent_circleParam_one {c u₁ u₂ : ℝ → ℝ³} {r : ℝ → ℝ} {s : ℝ}
    (hc : ContDiffAt ℝ 2 c s) (hu₁ : ContDiffAt ℝ 2 u₁ s)
    (hu₂ : ContDiffAt ℝ 2 u₂ s) (hr : ContDiffAt ℝ 2 r s) (θ : ℝ) :
    let P₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
    let P₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
    HasFDerivAt (fun q ↦ paramTangent (circleParam c u₁ u₂ r) q 1)
      (P₀.smulRight (deriv r s • (-Real.sin θ • u₁ s + Real.cos θ • u₂ s) +
          r s • (-Real.sin θ • deriv u₁ s + Real.cos θ • deriv u₂ s)) +
        P₁.smulRight (r s • (-Real.cos θ • u₁ s - Real.sin θ • u₂ s)))
      (toLp 2 ![s, θ]) := by
  intro P₀ P₁
  let p : ℝ² := toLp 2 ![s, θ]
  have hp₀ : P₀ p = s := by rfl
  have hp₁ : P₁ p = θ := by rfl
  have hc_ev : ∀ᶠ y in 𝓝 s, DifferentiableAt ℝ c y :=
    (hc.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hu₁_ev : ∀ᶠ y in 𝓝 s, DifferentiableAt ℝ u₁ y :=
    (hu₁.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hu₂_ev : ∀ᶠ y in 𝓝 s, DifferentiableAt ℝ u₂ y :=
    (hu₂.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hr_ev : ∀ᶠ y in 𝓝 s, DifferentiableAt ℝ r y :=
    (hr.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hev : (fun q ↦ paramTangent (circleParam c u₁ u₂ r) q 1) =ᶠ[𝓝 p] fun q ↦
      r (P₀ q) • (-Real.sin (P₁ q) • u₁ (P₀ q) + Real.cos (P₁ q) • u₂ (P₀ q)) := by
    filter_upwards [P₀.continuous.continuousAt.eventually (hp₀ ▸ hc_ev),
      P₀.continuous.continuousAt.eventually (hp₀ ▸ hu₁_ev),
      P₀.continuous.continuousAt.eventually (hp₀ ▸ hu₂_ev),
      P₀.continuous.continuousAt.eventually (hp₀ ▸ hr_ev)] with q hqc hqu₁ hqu₂ hqr
    have hq : q = toLp 2 ![P₀ q, P₁ q] := by ext i; fin_cases i <;> rfl
    conv_lhs => rw [hq]
    exact paramTangent_circleParam_one hqc hqu₁ hqu₂ hqr (P₁ q)
  have hd_r : HasFDerivAt (fun q ↦ r (P₀ q)) (deriv r s • P₀) p :=
    ((hp₀ ▸ (hr.differentiableAt (by norm_num)).hasDerivAt).hasFDerivAt.comp p
      P₀.hasFDerivAt).congr_fderiv (by ext v; simp [hp₀, mul_comm])
  have hd_u₁ : HasFDerivAt (fun q ↦ u₁ (P₀ q)) (P₀.smulRight (deriv u₁ s)) p :=
    ((hp₀ ▸ (hu₁.differentiableAt (by norm_num)).hasDerivAt).hasFDerivAt.comp p
      P₀.hasFDerivAt).congr_fderiv (by ext v; simp [hp₀])
  have hd_u₂ : HasFDerivAt (fun q ↦ u₂ (P₀ q)) (P₀.smulRight (deriv u₂ s)) p :=
    ((hp₀ ▸ (hu₂.differentiableAt (by norm_num)).hasDerivAt).hasFDerivAt.comp p
      P₀.hasFDerivAt).congr_fderiv (by ext v; simp [hp₀])
  have hd_cos : HasFDerivAt (fun q ↦ Real.cos (P₁ q)) ((-Real.sin θ) • P₁) p :=
    ((hp₁ ▸ Real.hasDerivAt_cos θ).hasFDerivAt.comp p P₁.hasFDerivAt).congr_fderiv
      (by ext v; simp [hp₁, mul_comm])
  have hd_sin : HasFDerivAt (fun q ↦ Real.sin (P₁ q)) (Real.cos θ • P₁) p :=
    ((hp₁ ▸ Real.hasDerivAt_sin θ).hasFDerivAt.comp p P₁.hasFDerivAt).congr_fderiv
      (by ext v; simp [hp₁, mul_comm])
  refine ((hd_r.fun_smul ((hd_sin.fun_neg.fun_smul hd_u₁).fun_add
      (hd_cos.fun_smul hd_u₂))).congr_of_eventuallyEq hev).congr_fderiv ?_
  ext v k
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, neg_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hp₀, hp₁]
  ring

private lemma paramSecondDeriv_circleParam_01 {c u₁ u₂ : ℝ → ℝ³} {r : ℝ → ℝ} {s : ℝ}
    (hc : ContDiffAt ℝ 2 c s) (hu₁ : ContDiffAt ℝ 2 u₁ s)
    (hu₂ : ContDiffAt ℝ 2 u₂ s) (hr : ContDiffAt ℝ 2 r s) (θ : ℝ) :
    paramSecondDeriv (circleParam c u₁ u₂ r) (toLp 2 ![s, θ]) 0 1 =
      deriv r s • (-Real.sin θ • u₁ s + Real.cos θ • u₂ s) +
        r s • (-Real.sin θ • deriv u₁ s + Real.cos θ • deriv u₂ s) := by
  rw [paramSecondDeriv_def, (hasFDerivAt_paramTangent_circleParam_one hc hu₁ hu₂ hr θ).fderiv]
  simp

private lemma paramSecondDeriv_circleParam_11 {c u₁ u₂ : ℝ → ℝ³} {r : ℝ → ℝ} {s : ℝ}
    (hc : ContDiffAt ℝ 2 c s) (hu₁ : ContDiffAt ℝ 2 u₁ s)
    (hu₂ : ContDiffAt ℝ 2 u₂ s) (hr : ContDiffAt ℝ 2 r s) (θ : ℝ) :
    paramSecondDeriv (circleParam c u₁ u₂ r) (toLp 2 ![s, θ]) 1 1 =
      r s • (-Real.cos θ • u₁ s - Real.sin θ • u₂ s) := by
  rw [paramSecondDeriv_def, (hasFDerivAt_paramTangent_circleParam_one hc hu₁ hu₂ hr θ).fderiv]
  simp

/-! ### 3. Polynomial Degree and Leading-Coefficient Extraction Helpers -/

private lemma natDegree_add_le_of_le {p q : Polynomial ℂ} {n : ℕ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) : (p + q).natDegree ≤ n :=
  le_trans (natDegree_add_le p q) (max_le hp hq)

private lemma natDegree_sub_le_of_le {p q : Polynomial ℂ} {n : ℕ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) : (p - q).natDegree ≤ n :=
  le_trans (natDegree_sub_le p q) (max_le hp hq)

private lemma natDegree_mul_le_of_le {p q : Polynomial ℂ} {m n : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) : (p * q).natDegree ≤ m + n :=
  le_trans natDegree_mul_le (Nat.add_le_add hp hq)

private lemma natDegree_pow_le_of_le {p : Polynomial ℂ} {m : ℕ}
    (hp : p.natDegree ≤ m) (k : ℕ) : (p ^ k).natDegree ≤ k * m :=
  le_trans natDegree_pow_le (Nat.mul_le_mul_left k hp)

private lemma coeff_mul_of_natDegree_le {p q : Polynomial ℂ} {m n : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
  · rintro ⟨i, j⟩ hij hne
    have hsum : i + j = m + n := Finset.mem_antidiagonal.mp hij
    by_cases him : m < i
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp him), zero_mul]
    · have hjn : n < j := by
        have : i ≠ m := fun hi ↦ hne (Prod.ext hi (by omega))
        omega
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hjn), mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))

private lemma coeff_pow_of_natDegree_le {p : Polynomial ℂ} {m : ℕ}
    (hp : p.natDegree ≤ m) : ∀ k : ℕ, (p ^ k).coeff (k * m) = p.coeff m ^ k
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ, pow_succ, Nat.succ_mul,
        coeff_mul_of_natDegree_le (natDegree_pow_le_of_le hp k) hp,
        coeff_pow_of_natDegree_le hp k]

private lemma coeff_cosPoly_two : cosPoly.coeff 2 = (1 / 2 : ℂ) := by
  rw [cosPoly_def, coeff_C_mul, coeff_add, coeff_X_pow, coeff_one]
  norm_num

private lemma coeff_sinPoly_two : sinPoly.coeff 2 = -Complex.I / 2 := by
  rw [sinPoly_def, coeff_C_mul, coeff_sub, coeff_X_pow, coeff_one]
  norm_num

/-! ### 4. Frenet Frame Analysis and Leading-Coefficient Vanishing on `{s | t'(s) ≠ 0}` -/

private lemma inner_deriv_eq_zero_of_inner_const {f g : ℝ → ℝ³} {s₀ : ℝ} {c : ℝ}
    (hf : DifferentiableAt ℝ f s₀) (hg : DifferentiableAt ℝ g s₀)
    (hev : ∀ᶠ s in 𝓝 s₀, inner ℝ (f s) (g s) = c) :
    inner ℝ (deriv f s₀) (g s₀) + inner ℝ (f s₀) (deriv g s₀) = 0 := by
  have hd : HasDerivAt (fun s ↦ inner ℝ (f s) (g s))
      (inner ℝ (f s₀) (deriv g s₀) + inner ℝ (deriv f s₀) (g s₀)) s₀ :=
    hf.hasDerivAt.inner ℝ hg.hasDerivAt
  have h0 : deriv (fun s ↦ inner ℝ (f s) (g s)) s₀ = 0 := by
    rw [Filter.EventuallyEq.deriv_eq hev, deriv_const]
  linarith [hd.deriv.symm.trans h0]

private lemma inner_deriv_self_eq_zero_of_norm_one {f : ℝ → ℝ³} {s₀ : ℝ}
    (hf : DifferentiableAt ℝ f s₀) (hev : ∀ᶠ s in 𝓝 s₀, ‖f s‖ = 1) :
    inner ℝ (deriv f s₀) (f s₀) = 0 := by
  have h := inner_deriv_eq_zero_of_inner_const hf hf
    (hev.mono fun s hs ↦ by rw [real_inner_self_eq_norm_sq, hs, one_pow])
  rw [real_inner_comm (deriv f s₀) (f s₀)] at h
  linarith

private lemma frenet_poly_vanish_e2_e3
    {Λ r₀ r₁ r₂ κ₀ κ₁ τ₀ α β γ α₂ β₂ γ₂ e1 e2 e3' : ℝ}
    (hr₀_pos : 0 < r₀) (hκ₀_pos : 0 < κ₀)
    (hnonvert : ∃ θ : ℝ,
      e1 * r₀ * (r₁ + β * Real.cos θ + γ * Real.sin θ) +
        r₀ * (r₀ * κ₀ * Real.cos θ - α) * (e2 * Real.cos θ + e3' * Real.sin θ) ≠ 0)
    (hzero : ∀ θ : ℝ,
      let c := Real.cos θ
      let sn := Real.sin θ
      let Ne := e1 * r₀ * (r₁ + β * c + γ * sn) +
        r₀ * (r₀ * κ₀ * c - α) * (e2 * c + e3' * sn)
      let d := r₀ ^ 2 * ((r₁ + β * c + γ * sn) ^ 2 + (r₀ * κ₀ * c - α) ^ 2)
      let G00 := (α - r₀ * κ₀ * c) ^ 2 + (β + r₁ * c - r₀ * τ₀ * sn) ^ 2 +
        (γ + r₁ * sn + r₀ * τ₀ * c) ^ 2
      let G01 := r₀ * (r₀ * τ₀ - β * sn + γ * c)
      let G11 := r₀ ^ 2
      let z0 := e1 * (α - r₀ * κ₀ * c) + e2 * (β + r₁ * c - r₀ * τ₀ * sn) +
        e3' * (γ + r₁ * sn + r₀ * τ₀ * c)
      let z1 := r₀ * (-e2 * sn + e3' * c)
      let h00 := r₀ * (r₁ + β * c + γ * sn) *
          (α₂ - (2 * r₁ * κ₀ + r₀ * κ₁) * c + r₀ * τ₀ * κ₀ * sn) +
        r₀ * (r₀ * κ₀ * c - α) *
          (β₂ * c + γ₂ * sn + r₂ - r₀ * τ₀ ^ 2 - r₀ * κ₀ ^ 2 * c ^ 2)
      let h01 := r₀ ^ 2 * κ₀ * sn * (r₁ + β * c + γ * sn) -
        r₀ ^ 2 * τ₀ * (r₀ * κ₀ * c - α)
      let h11 := -r₀ ^ 2 * (r₀ * κ₀ * c - α)
      Ne ≠ 0 →
        Λ * Ne ^ 3 * (d - Ne ^ 2) =
          2 * ((G11 * z0 - G01 * z1) ^ 2 * h00 +
              2 * (G11 * z0 - G01 * z1) * (-G01 * z0 + G00 * z1) * h01 +
              (-G01 * z0 + G00 * z1) ^ 2 * h11) +
            2 * Ne ^ 2 * (z1 ^ 2 * h00 - 2 * z0 * z1 * h01 + z0 ^ 2 * h11)) :
    e2 = 0 ∧ e3' = 0 := by
  let cP : Polynomial ℂ := cosPoly
  let sP : Polynomial ℂ := sinPoly
  let linP (a b c : ℝ) : Polynomial ℂ := C (a : ℂ) * X + C (b : ℂ) * cP + C (c : ℂ) * sP
  have hlinP_deg : ∀ a b c : ℝ, (linP a b c).natDegree ≤ 2 := fun a b c ↦
    natDegree_add_le_of_le
      (natDegree_add_le_of_le
        (le_trans (natDegree_C_mul_le _ _) (le_trans natDegree_X_le (by omega)))
        (le_trans (natDegree_C_mul_le _ _) natDegree_cosPoly.le))
      (le_trans (natDegree_C_mul_le _ _) natDegree_sinPoly.le)
  have hlinP_eval : ∀ (a b c θ : ℝ),
      (linP a b c).eval (Complex.exp (θ * Complex.I)) =
        Complex.exp (θ * Complex.I) * ((a + b * Real.cos θ + c * Real.sin θ : ℝ) : ℂ) :=
    fun a b c θ ↦ by
      simp only [linP, cP, sP, eval_add, eval_mul, eval_C, eval_X, eval_exp_cosPoly,
        eval_exp_sinPoly, Complex.ofReal_add, Complex.ofReal_mul]
      ring
  let NeP : Polynomial ℂ :=
    C ((e1 * r₀ : ℝ) : ℂ) * X * linP r₁ β γ +
      C (r₀ : ℂ) * linP (-α) (r₀ * κ₀) 0 * linP 0 e2 e3'
  let detP : Polynomial ℂ :=
    C ((r₀ ^ 2 : ℝ) : ℂ) * (linP r₁ β γ ^ 2 + linP (-α) (r₀ * κ₀) 0 ^ 2)
  let G00P : Polynomial ℂ :=
    linP α (-r₀ * κ₀) 0 ^ 2 + linP β r₁ (-r₀ * τ₀) ^ 2 + linP γ (r₀ * τ₀) r₁ ^ 2
  let G01P : Polynomial ℂ := C (r₀ : ℂ) * linP (r₀ * τ₀) γ (-β)
  let z0P : Polynomial ℂ :=
    C (e1 : ℂ) * linP α (-r₀ * κ₀) 0 + C (e2 : ℂ) * linP β r₁ (-r₀ * τ₀) +
      C (e3' : ℂ) * linP γ (r₀ * τ₀) r₁
  let z1P : Polynomial ℂ := C (r₀ : ℂ) * linP 0 e3' (-e2)
  let h11P : Polynomial ℂ := C ((-r₀ ^ 2 : ℝ) : ℂ) * linP (-α) (r₀ * κ₀) 0
  let h01P : Polynomial ℂ :=
    C ((r₀ ^ 2 * κ₀ : ℝ) : ℂ) * sP * linP r₁ β γ -
      C ((r₀ ^ 2 * τ₀ : ℝ) : ℂ) * X * linP (-α) (r₀ * κ₀) 0
  let h00P : Polynomial ℂ :=
    C (r₀ : ℂ) * X * linP r₁ β γ * linP α₂ (-(2 * r₁ * κ₀ + r₀ * κ₁)) (r₀ * τ₀ * κ₀) +
      C (r₀ : ℂ) * linP (-α) (r₀ * κ₀) 0 *
        (X * linP (r₂ - r₀ * τ₀ ^ 2) β₂ γ₂ - C ((r₀ * κ₀ ^ 2 : ℝ) : ℂ) * cP ^ 2)
  let w0P : Polynomial ℂ := C ((r₀ ^ 2 : ℝ) : ℂ) * X * z0P - G01P * z1P
  let w1P : Polynomial ℂ := -(X * G01P * z0P) + G00P * z1P
  let term1P : Polynomial ℂ := C (Λ : ℂ) * NeP ^ 3 * X ^ 2 * detP - C (Λ : ℂ) * NeP ^ 5
  let term2P : Polynomial ℂ :=
    C (2 : ℂ) * X ^ 3 * (w0P ^ 2 * h00P + C (2 : ℂ) * w0P * w1P * h01P + w1P ^ 2 * h11P)
  let term3P_p1 : Polynomial ℂ := X * (C (2 : ℂ) * ((NeP ^ 2 * z1P ^ 2) * h00P))
  let term3P_p2 : Polynomial ℂ := C (2 : ℂ) * NeP ^ 2 * (C (2 : ℂ) * X ^ 2 * z0P * z1P * h01P)
  let term3P_p3 : Polynomial ℂ := C (2 : ℂ) * NeP ^ 2 * (X ^ 3 * z0P ^ 2 * h11P)
  let term3P : Polynomial ℂ := term3P_p1 - term3P_p2 + term3P_p3
  let PP : Polynomial ℂ := term1P - term2P - term3P
  -- Degree bounds on all lifted polynomials.
  have hNeP_deg : NeP.natDegree ≤ 4 :=
    natDegree_add_le_of_le
      (le_trans
        (natDegree_mul_le_of_le (le_trans (natDegree_C_mul_le _ _) natDegree_X_le)
          (hlinP_deg _ _ _)) (by omega))
      (natDegree_mul_le_of_le
        (le_trans (natDegree_C_mul_le _ _) (hlinP_deg _ _ _)) (hlinP_deg _ _ _))
  have hdetP_deg : detP.natDegree ≤ 4 :=
    le_trans (natDegree_C_mul_le _ _) (natDegree_add_le_of_le
      (natDegree_pow_le_of_le (hlinP_deg _ _ _) 2) (natDegree_pow_le_of_le (hlinP_deg _ _ _) 2))
  have hG00P_deg : G00P.natDegree ≤ 4 :=
    natDegree_add_le_of_le
      (natDegree_add_le_of_le (natDegree_pow_le_of_le (hlinP_deg _ _ _) 2)
        (natDegree_pow_le_of_le (hlinP_deg _ _ _) 2))
      (natDegree_pow_le_of_le (hlinP_deg _ _ _) 2)
  have hG01P_deg : G01P.natDegree ≤ 2 := le_trans (natDegree_C_mul_le _ _) (hlinP_deg _ _ _)
  have hz0P_deg : z0P.natDegree ≤ 2 :=
    natDegree_add_le_of_le
      (natDegree_add_le_of_le (le_trans (natDegree_C_mul_le _ _) (hlinP_deg _ _ _))
        (le_trans (natDegree_C_mul_le _ _) (hlinP_deg _ _ _)))
      (le_trans (natDegree_C_mul_le _ _) (hlinP_deg _ _ _))
  have hz1P_deg : z1P.natDegree ≤ 2 := le_trans (natDegree_C_mul_le _ _) (hlinP_deg _ _ _)
  have hh11P_deg : h11P.natDegree ≤ 2 := le_trans (natDegree_C_mul_le _ _) (hlinP_deg _ _ _)
  have hh01P_deg : h01P.natDegree ≤ 4 :=
    natDegree_sub_le_of_le
      (natDegree_mul_le_of_le (le_trans (natDegree_C_mul_le _ _) (by simp [sP])) (hlinP_deg _ _ _))
      (le_trans (natDegree_mul_le_of_le (le_trans (natDegree_C_mul_le _ _) natDegree_X_le)
        (hlinP_deg _ _ _)) (by omega))
  have hh00P_part1_deg :
      (C (r₀ : ℂ) * X * linP r₁ β γ *
        linP α₂ (-(2 * r₁ * κ₀ + r₀ * κ₁)) (r₀ * τ₀ * κ₀)).natDegree ≤ 5 :=
    natDegree_mul_le_of_le
      (natDegree_mul_le_of_le (le_trans (natDegree_C_mul_le _ _) natDegree_X_le) (hlinP_deg _ _ _))
      (hlinP_deg _ _ _)
  have hh00P_inner_deg :
      (X * linP (r₂ - r₀ * τ₀ ^ 2) β₂ γ₂ - C ((r₀ * κ₀ ^ 2 : ℝ) : ℂ) * cP ^ 2).natDegree ≤ 4 :=
    natDegree_sub_le_of_le
      (le_trans (natDegree_mul_le_of_le natDegree_X_le (hlinP_deg _ _ _)) (by omega))
      (le_trans (natDegree_C_mul_le _ _)
        (natDegree_pow_le_of_le (show cP.natDegree ≤ 2 by simp [cP]) 2))
  have hh00P_deg : h00P.natDegree ≤ 6 :=
    natDegree_add_le_of_le (le_trans hh00P_part1_deg (by omega))
      (natDegree_mul_le_of_le (le_trans (natDegree_C_mul_le _ _) (hlinP_deg _ _ _))
        hh00P_inner_deg)
  have hw0P_deg : w0P.natDegree ≤ 4 :=
    natDegree_sub_le_of_le
      (le_trans (natDegree_mul_le_of_le (le_trans (natDegree_C_mul_le _ _) natDegree_X_le) hz0P_deg)
        (by omega))
      (natDegree_mul_le_of_le hG01P_deg hz1P_deg)
  have hw1P_deg : w1P.natDegree ≤ 6 :=
    natDegree_add_le_of_le
      (by
        rw [natDegree_neg]
        exact le_trans (natDegree_mul_le_of_le
          (natDegree_mul_le_of_le natDegree_X_le hG01P_deg) hz0P_deg) (by omega))
      (natDegree_mul_le_of_le hG00P_deg hz1P_deg)
  have hterm2P_deg : term2P.natDegree ≤ 17 := by
    have ha : (w0P ^ 2 * h00P).natDegree ≤ 14 :=
      natDegree_mul_le_of_le (natDegree_pow_le_of_le hw0P_deg 2) hh00P_deg
    have hb : (C (2 : ℂ) * w0P * w1P * h01P).natDegree ≤ 14 :=
      natDegree_mul_le_of_le
        (natDegree_mul_le_of_le (le_trans (natDegree_C_mul_le _ _) hw0P_deg) hw1P_deg) hh01P_deg
    have hc : (w1P ^ 2 * h11P).natDegree ≤ 14 :=
      natDegree_mul_le_of_le (natDegree_pow_le_of_le hw1P_deg 2) hh11P_deg
    exact natDegree_mul_le_of_le (le_trans (natDegree_C_mul_le _ _) (natDegree_X_pow_le 3))
      (natDegree_add_le_of_le (natDegree_add_le_of_le ha hb) hc)
  have hterm3P_p1_deg : term3P_p1.natDegree ≤ 19 :=
    natDegree_mul_le_of_le natDegree_X_le
      (le_trans (natDegree_C_mul_le _ _)
        (natDegree_mul_le_of_le
          (natDegree_mul_le_of_le (natDegree_pow_le_of_le hNeP_deg 2)
            (natDegree_pow_le_of_le hz1P_deg 2)) hh00P_deg))
  have hterm3P_p2_deg : term3P_p2.natDegree ≤ 18 :=
    natDegree_mul_le_of_le
      (le_trans (natDegree_C_mul_le _ _) (natDegree_pow_le_of_le hNeP_deg 2))
      (natDegree_mul_le_of_le
        (natDegree_mul_le_of_le
          (natDegree_mul_le_of_le
            (le_trans (natDegree_C_mul_le _ _) (natDegree_X_pow_le 2)) hz0P_deg) hz1P_deg)
        hh01P_deg)
  have hterm3P_p3_deg : term3P_p3.natDegree ≤ 17 :=
    natDegree_mul_le_of_le
      (le_trans (natDegree_C_mul_le _ _) (natDegree_pow_le_of_le hNeP_deg 2))
      (natDegree_mul_le_of_le
        (natDegree_mul_le_of_le (natDegree_X_pow_le 3) (natDegree_pow_le_of_le hz0P_deg 2))
        hh11P_deg)
  have hterm3P_deg : term3P.natDegree ≤ 19 :=
    natDegree_add_le_of_le
      (natDegree_sub_le_of_le hterm3P_p1_deg (le_trans hterm3P_p2_deg (by omega)))
      (le_trans hterm3P_p3_deg (by omega))
  -- Prove `PP = 0` from vanishing on the nonempty open non-vertical locus.
  have hPP_zero : PP = 0 := by
    refine eq_zero_of_eval_exp_eq_zero_of_continuous_ne_zero
      (g := fun θ ↦ e1 * r₀ * (r₁ + β * Real.cos θ + γ * Real.sin θ) +
        r₀ * (r₀ * κ₀ * Real.cos θ - α) * (e2 * Real.cos θ + e3' * Real.sin θ))
      (by fun_prop) hnonvert fun θ hne ↦ ?_
    let c := Real.cos θ
    let sn := Real.sin θ
    let Ne_v := e1 * r₀ * (r₁ + β * c + γ * sn) + r₀ * (r₀ * κ₀ * c - α) * (e2 * c + e3' * sn)
    let d_v := r₀ ^ 2 * ((r₁ + β * c + γ * sn) ^ 2 + (r₀ * κ₀ * c - α) ^ 2)
    let G00_v := (α - r₀ * κ₀ * c) ^ 2 + (β + r₁ * c - r₀ * τ₀ * sn) ^ 2 +
      (γ + r₁ * sn + r₀ * τ₀ * c) ^ 2
    let G01_v := r₀ * (r₀ * τ₀ - β * sn + γ * c)
    let G11_v := r₀ ^ 2
    let z0_v := e1 * (α - r₀ * κ₀ * c) + e2 * (β + r₁ * c - r₀ * τ₀ * sn) +
      e3' * (γ + r₁ * sn + r₀ * τ₀ * c)
    let z1_v := r₀ * (-e2 * sn + e3' * c)
    let h00_v := r₀ * (r₁ + β * c + γ * sn) *
        (α₂ - (2 * r₁ * κ₀ + r₀ * κ₁) * c + r₀ * τ₀ * κ₀ * sn) +
      r₀ * (r₀ * κ₀ * c - α) * (β₂ * c + γ₂ * sn + r₂ - r₀ * τ₀ ^ 2 - r₀ * κ₀ ^ 2 * c ^ 2)
    let h01_v := r₀ ^ 2 * κ₀ * sn * (r₁ + β * c + γ * sn) - r₀ ^ 2 * τ₀ * (r₀ * κ₀ * c - α)
    let h11_v := -r₀ ^ 2 * (r₀ * κ₀ * c - α)
    have hpolyR :
        Λ * Ne_v ^ 3 * (d_v - Ne_v ^ 2) -
          2 * ((G11_v * z0_v - G01_v * z1_v) ^ 2 * h00_v +
            2 * (G11_v * z0_v - G01_v * z1_v) * (-G01_v * z0_v + G00_v * z1_v) * h01_v +
            (-G01_v * z0_v + G00_v * z1_v) ^ 2 * h11_v) -
          2 * Ne_v ^ 2 * (z1_v ^ 2 * h00_v - 2 * z0_v * z1_v * h01_v + z0_v ^ 2 * h11_v) = 0 := by
      rw [sub_sub, sub_eq_zero]
      exact hzero θ hne
    have hpolyC :
        (Λ : ℂ) * (Ne_v : ℂ) ^ 3 * ((d_v : ℂ) - (Ne_v : ℂ) ^ 2) -
          2 * (((G11_v : ℂ) * (z0_v : ℂ) - (G01_v : ℂ) * (z1_v : ℂ)) ^ 2 * (h00_v : ℂ) +
            2 * ((G11_v : ℂ) * (z0_v : ℂ) - (G01_v : ℂ) * (z1_v : ℂ)) *
              (-(G01_v : ℂ) * (z0_v : ℂ) + (G00_v : ℂ) * (z1_v : ℂ)) * (h01_v : ℂ) +
            (-(G01_v : ℂ) * (z0_v : ℂ) + (G00_v : ℂ) * (z1_v : ℂ)) ^ 2 * (h11_v : ℂ)) -
          2 * (Ne_v : ℂ) ^ 2 * ((z1_v : ℂ) ^ 2 * (h00_v : ℂ) -
            2 * (z0_v : ℂ) * (z1_v : ℂ) * (h01_v : ℂ) + (z0_v : ℂ) ^ 2 * (h11_v : ℂ)) =
        0 := by
      have hc := congrArg (Complex.ofReal : ℝ → ℂ) hpolyR
      simpa only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_zero] using hc
    let z := Complex.exp (θ * Complex.I)
    have hlinP_z : ∀ a b c : ℝ,
        (linP a b c).eval z = z * ((a + b * Real.cos θ + c * Real.sin θ : ℝ) : ℂ) :=
      fun a b c ↦ hlinP_eval a b c θ
    have hcos_z : cosPoly.eval z = z * (Real.cos θ : ℂ) := eval_exp_cosPoly θ
    have hsin_z : sinPoly.eval z = z * (Real.sin θ : ℂ) := eval_exp_sinPoly θ
    have hev_Ne : NeP.eval z = z ^ 2 * (Ne_v : ℂ) := by
      simp only [NeP, Ne_v, c, sn, eval_add, eval_mul, eval_C, eval_X, hlinP_z]
      push_cast; ring
    have hev_det : detP.eval z = z ^ 2 * (d_v : ℂ) := by
      simp only [detP, d_v, c, sn, eval_add, eval_mul, eval_pow, eval_C, hlinP_z]
      push_cast; ring
    have hev_G00 : G00P.eval z = z ^ 2 * (G00_v : ℂ) := by
      simp only [G00P, G00_v, c, sn, eval_add, eval_pow, hlinP_z]
      push_cast; ring
    have hev_G01 : G01P.eval z = z * (G01_v : ℂ) := by
      simp only [G01P, G01_v, c, sn, eval_mul, eval_C, hlinP_z]
      push_cast; ring
    have hev_z0 : z0P.eval z = z * (z0_v : ℂ) := by
      simp only [z0P, z0_v, c, sn, eval_add, eval_mul, eval_C, hlinP_z]
      push_cast; ring
    have hev_z1 : z1P.eval z = z * (z1_v : ℂ) := by
      simp only [z1P, z1_v, c, sn, eval_mul, eval_C, hlinP_z]
      push_cast; ring
    have hev_h11 : h11P.eval z = z * (h11_v : ℂ) := by
      simp only [h11P, h11_v, c, eval_mul, eval_C, hlinP_z]
      push_cast; ring
    have hev_h01 : h01P.eval z = z ^ 2 * (h01_v : ℂ) := by
      simp only [h01P, sP, h01_v, c, sn, eval_sub, eval_mul, eval_C, eval_X, hsin_z, hlinP_z]
      push_cast; ring
    have hev_h00 : h00P.eval z = z ^ 3 * (h00_v : ℂ) := by
      simp only [h00P, cP, h00_v, c, sn, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X,
        hcos_z, hlinP_z]
      push_cast; ring
    have hev_w0 : w0P.eval z = z ^ 2 * ((G11_v : ℂ) * (z0_v : ℂ) - (G01_v : ℂ) * (z1_v : ℂ)) := by
      simp only [w0P, G11_v, eval_sub, eval_mul, eval_C, eval_X, hev_z0, hev_G01, hev_z1]
      push_cast; ring
    have hev_w1 : w1P.eval z =
        z ^ 3 * (-(G01_v : ℂ) * (z0_v : ℂ) + (G00_v : ℂ) * (z1_v : ℂ)) := by
      simp only [w1P, eval_add, eval_neg, eval_mul, eval_X, hev_G01, hev_z0, hev_G00, hev_z1]
      ring
    have hPP_eval : PP.eval z = z ^ 10 *
        ((Λ : ℂ) * (Ne_v : ℂ) ^ 3 * ((d_v : ℂ) - (Ne_v : ℂ) ^ 2) -
          2 * (((G11_v : ℂ) * (z0_v : ℂ) - (G01_v : ℂ) * (z1_v : ℂ)) ^ 2 * (h00_v : ℂ) +
            2 * ((G11_v : ℂ) * (z0_v : ℂ) - (G01_v : ℂ) * (z1_v : ℂ)) *
              (-(G01_v : ℂ) * (z0_v : ℂ) + (G00_v : ℂ) * (z1_v : ℂ)) * (h01_v : ℂ) +
            (-(G01_v : ℂ) * (z0_v : ℂ) + (G00_v : ℂ) * (z1_v : ℂ)) ^ 2 * (h11_v : ℂ)) -
          2 * (Ne_v : ℂ) ^ 2 * ((z1_v : ℂ) ^ 2 * (h00_v : ℂ) -
            2 * (z0_v : ℂ) * (z1_v : ℂ) * (h01_v : ℂ) + (z0_v : ℂ) ^ 2 * (h11_v : ℂ))) := by
      simp only [PP, term1P, term2P, term3P, term3P_p1, term3P_p2, term3P_p3, eval_sub, eval_add,
        eval_mul, eval_pow, eval_C, eval_X, hev_Ne, hev_det, hev_w0, hev_w1, hev_h00, hev_h01,
        hev_h11, hev_z0, hev_z1]
      generalize (Ne_v : ℂ) = aNe; generalize (d_v : ℂ) = ad; generalize (G00_v : ℂ) = aG00
      generalize (G01_v : ℂ) = aG01; generalize (G11_v : ℂ) = aG11; generalize (z0_v : ℂ) = az0
      generalize (z1_v : ℂ) = az1; generalize (h00_v : ℂ) = ah00; generalize (h01_v : ℂ) = ah01
      generalize (h11_v : ℂ) = ah11
      ring
    rw [hPP_eval, hpolyC, mul_zero]
  -- Compute exact leading coefficients of `NeP`, `z1P`, `h00P`.
  let wC : ℂ := (e2 : ℂ) - Complex.I * (e3' : ℂ)
  have hlinP_c2 : ∀ a b c : ℝ,
      (linP a b c).coeff 2 = ((b : ℂ) - Complex.I * (c : ℂ)) / 2 := fun a b c ↦ by
    simp only [linP, cP, sP, coeff_add, coeff_C_mul, coeff_X, coeff_cosPoly_two, coeff_sinPoly_two]
    norm_num; ring
  have hNeP_c4 : NeP.coeff 4 = (r₀ : ℂ) ^ 2 * (κ₀ : ℂ) * wC / 4 := by
    have hp1 : (C ((e1 * r₀ : ℝ) : ℂ) * X * linP r₁ β γ).natDegree ≤ 3 :=
      natDegree_mul_le_of_le (le_trans (natDegree_C_mul_le _ _) natDegree_X_le) (hlinP_deg _ _ _)
    rw [show NeP = _ from rfl, coeff_add,
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp1 (by omega)), zero_add,
      show (4 : ℕ) = 2 + 2 from rfl,
      coeff_mul_of_natDegree_le (le_trans (natDegree_C_mul_le _ _) (hlinP_deg _ _ _))
        (hlinP_deg _ _ _),
      coeff_C_mul, hlinP_c2, hlinP_c2]
    dsimp only [wC]; push_cast; ring
  have hz1P_c2 : z1P.coeff 2 = (r₀ : ℂ) * Complex.I * wC / 2 := by
    rw [show z1P = _ from rfl, coeff_C_mul, hlinP_c2]
    dsimp only [wC]; push_cast
    linear_combination ((r₀ : ℂ) * (e3' : ℂ) / 2) * Complex.I_sq
  have hh00P_c6 : h00P.coeff 6 = -((r₀ : ℂ) ^ 3 * (κ₀ : ℂ) ^ 3 / 8) := by
    rw [show h00P = _ from rfl, coeff_add,
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hh00P_part1_deg (by omega)), zero_add]
    change (C (r₀ : ℂ) * linP (-α) (r₀ * κ₀) 0 *
      (X * linP (r₂ - r₀ * τ₀ ^ 2) β₂ γ₂ - C ((r₀ * κ₀ ^ 2 : ℝ) : ℂ) * cP ^ 2)).coeff (2 + 4) = _
    rw [coeff_mul_of_natDegree_le (le_trans (natDegree_C_mul_le _ _) (hlinP_deg _ _ _))
        hh00P_inner_deg,
      coeff_C_mul, hlinP_c2, coeff_sub,
      coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_mul_le_of_le natDegree_X_le (hlinP_deg _ _ _)) (by omega)),
      zero_sub, coeff_C_mul]
    have hc2_4 : (cP ^ 2).coeff 4 = (1 / 2 : ℂ) ^ 2 := by
      change (cP ^ 2).coeff (2 * 2) = _
      rw [coeff_pow_of_natDegree_le (by simp [cP] : cP.natDegree ≤ 2) 2, coeff_cosPoly_two]
    rw [hc2_4]; push_cast; ring
  have hwC_pow : ∀ {k : ℕ}, k ≠ 0 → wC ^ k = 0 → e2 = 0 ∧ e3' = 0 := fun {k} hk hpow ↦ by
    have h' : ((e2 : ℂ) + Complex.I * ((-e3' : ℝ) : ℂ)) ^ k = 0 := by
      simpa [wC, sub_eq_add_neg, mul_neg] using hpow
    rcases eq_zero_of_pow_eq_zero_re_im hk h' with ⟨h2, h3⟩
    exact ⟨h2, neg_eq_zero.mp h3⟩
  by_cases hΛ : Λ = 0
  · have hterm1_zero : term1P = 0 := by simp [term1P, hΛ]
    have hP19 : PP.coeff 19 = 0 := by rw [hPP_zero, coeff_zero]
    have hterm2_19 : term2P.coeff 19 = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hterm2P_deg (by omega))
    have hterm3_19 : term3P.coeff 19 = (r₀ : ℂ) ^ 9 * (κ₀ : ℂ) ^ 5 * wC ^ 4 / 256 := by
      rw [show term3P = term3P_p1 - term3P_p2 + term3P_p3 from rfl, coeff_add, coeff_sub,
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hterm3P_p2_deg (by omega)),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hterm3P_p3_deg (by omega)),
        sub_zero, add_zero, show term3P_p1 = _ from rfl, coeff_X_mul, coeff_C_mul]
      change 2 * (NeP ^ 2 * z1P ^ 2 * h00P).coeff ((8 + 4) + 6) = _
      rw [coeff_mul_of_natDegree_le
          (natDegree_mul_le_of_le (natDegree_pow_le_of_le hNeP_deg 2)
            (natDegree_pow_le_of_le hz1P_deg 2)) hh00P_deg,
        coeff_mul_of_natDegree_le (natDegree_pow_le_of_le hNeP_deg 2)
          (natDegree_pow_le_of_le hz1P_deg 2)]
      have hNe2 : (NeP ^ 2).coeff 8 = (NeP.coeff 4) ^ 2 :=
        coeff_pow_of_natDegree_le hNeP_deg 2
      have hz12 : (z1P ^ 2).coeff 4 = (z1P.coeff 2) ^ 2 :=
        coeff_pow_of_natDegree_le hz1P_deg 2
      rw [hNe2, hz12, hNeP_c4, hz1P_c2, hh00P_c6]
      linear_combination -((r₀ : ℂ) ^ 9 * (κ₀ : ℂ) ^ 5 * wC ^ 4 / 256) * Complex.I_sq
    have h0 : (r₀ : ℂ) ^ 9 * (κ₀ : ℂ) ^ 5 * wC ^ 4 / 256 = 0 := by
      have h1 : PP.coeff 19 = term1P.coeff 19 - term2P.coeff 19 - term3P.coeff 19 := by
        simp [PP]
      rw [hP19, hterm1_zero, coeff_zero, hterm2_19, hterm3_19] at h1
      linear_combination h1
    have hcoeff_ne : ((r₀ : ℂ) ^ 9 * (κ₀ : ℂ) ^ 5) / 256 ≠ 0 := by
      refine div_ne_zero (mul_ne_zero (pow_ne_zero 9 ?_) (pow_ne_zero 5 ?_)) (by norm_num)
      · exact Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
      · exact Complex.ofReal_ne_zero.mpr hκ₀_pos.ne'
    have hwC4 : wC ^ 4 = 0 :=
      (mul_eq_zero.mp (by linear_combination h0 :
        ((r₀ : ℂ) ^ 9 * (κ₀ : ℂ) ^ 5 / 256) * wC ^ 4 = 0)).resolve_left hcoeff_ne
    exact hwC_pow (by decide) hwC4
  · have hP20 : PP.coeff 20 = 0 := by rw [hPP_zero, coeff_zero]
    have hterm2_20 : term2P.coeff 20 = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hterm2P_deg (by omega))
    have hterm3_20 : term3P.coeff 20 = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hterm3P_deg (by omega))
    have hterm1_p1_deg : (C (Λ : ℂ) * NeP ^ 3 * X ^ 2 * detP).natDegree ≤ 18 :=
      natDegree_mul_le_of_le
        (natDegree_mul_le_of_le
          (le_trans (natDegree_C_mul_le _ _) (natDegree_pow_le_of_le hNeP_deg 3))
          (natDegree_X_pow_le 2)) hdetP_deg
    have hterm1_20 : term1P.coeff 20 =
        -((Λ : ℂ) * (r₀ : ℂ) ^ 10 * (κ₀ : ℂ) ^ 5 * wC ^ 5 / 1024) := by
      rw [show term1P = _ from rfl, coeff_sub,
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hterm1_p1_deg (by omega)),
        zero_sub, coeff_C_mul, show (20 : ℕ) = 5 * 4 from rfl,
        coeff_pow_of_natDegree_le hNeP_deg 5, hNeP_c4]
      ring
    have h0 : (Λ : ℂ) * (r₀ : ℂ) ^ 10 * (κ₀ : ℂ) ^ 5 * wC ^ 5 / 1024 = 0 := by
      have h1 : PP.coeff 20 = term1P.coeff 20 - term2P.coeff 20 - term3P.coeff 20 := by
        simp [PP]
      rw [hP20, hterm1_20, hterm2_20, hterm3_20] at h1
      linear_combination h1
    have hcoeff_ne : ((Λ : ℂ) * (r₀ : ℂ) ^ 10 * (κ₀ : ℂ) ^ 5) / 1024 ≠ 0 := by
      refine div_ne_zero (mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero 10 ?_)) (pow_ne_zero 5 ?_))
        (by norm_num)
      · exact Complex.ofReal_ne_zero.mpr hΛ
      · exact Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
      · exact Complex.ofReal_ne_zero.mpr hκ₀_pos.ne'
    have hwC5 : wC ^ 5 = 0 :=
      (mul_eq_zero.mp (by linear_combination h0 :
        ((Λ : ℂ) * (r₀ : ℂ) ^ 10 * (κ₀ : ℂ) ^ 5 / 1024) * wC ^ 5 = 0)).resolve_left hcoeff_ne
    exact hwC_pow (by decide) hwC5

/-- Core algebraic step of Section 4.1: if `F : CyclicFoliation` satisfies `F.IsDirichletCAMC Λ`
and `s₀ ∈ F.domain` has `deriv F.planeNormal s₀ ≠ 0`, then `F.planeNormal s₀` is parallel to the
vertical axis `e₂ = (0, 0, 1)`. -/
private lemma planeNormal_parallel_z_of_deriv_ne_zero {F : CyclicFoliation} {Λ : ℝ}
    (hcamc : F.IsDirichletCAMC Λ) {s₀ : ℝ} (hs₀ : s₀ ∈ F.domain)
    (ht'_ne : deriv F.planeNormal s₀ ≠ 0) :
    F.planeNormal s₀ = EuclideanSpace.single 2 1 ∨
      F.planeNormal s₀ = -EuclideanSpace.single 2 1 := by
  let t : ℝ → ℝ³ := F.planeNormal
  let U : Set ℝ := {s ∈ F.domain | deriv t s ≠ 0}
  have ht_smooth : ContDiffOn ℝ ⊤ t F.domain := F.smooth_planeNormal
  have ht'_cont : ContinuousOn (deriv t) F.domain :=
    (ht_smooth.deriv_of_isOpen (m := ⊤) F.isOpen_domain (by simp)).continuousOn
  have hU_open : IsOpen U :=
    ht'_cont.isOpen_inter_preimage F.isOpen_domain isOpen_ne
  have hs₀U : s₀ ∈ U := ⟨hs₀, ht'_ne⟩
  have hU_nhds : ∀ s ∈ U, U ∈ 𝓝 s := fun s hs ↦ hU_open.mem_nhds hs
  -- Moving Frenet frame `(t, n, b)` and invariants `(κ, τ)` on `U`.
  let κ : ℝ → ℝ := fun s ↦ ‖deriv t s‖
  let n : ℝ → ℝ³ := fun s ↦ (κ s)⁻¹ • deriv t s
  let b : ℝ → ℝ³ := fun s ↦ toLp 2 (ofLp (t s) ⨯₃ ofLp (n s))
  let τ : ℝ → ℝ := fun s ↦ inner ℝ (deriv n s) (b s)
  have hκ_pos : ∀ s ∈ U, 0 < κ s := fun s hs ↦ norm_pos_iff.mpr hs.2
  have ht_at : ∀ s ∈ U, ContDiffAt ℝ ⊤ t s := fun s hs ↦
    ht_smooth.contDiffAt (F.isOpen_domain.mem_nhds hs.1)
  have ht'_at : ∀ s ∈ U, ContDiffAt ℝ ⊤ (deriv t) s := fun s hs ↦
    (ht_smooth.deriv_of_isOpen (m := ⊤) F.isOpen_domain (by simp)).contDiffAt
      (F.isOpen_domain.mem_nhds hs.1)
  have hκ_at : ∀ s ∈ U, ContDiffAt ℝ ⊤ κ s := fun s hs ↦
    (ht'_at s hs).norm ℝ hs.2
  have hn_at : ∀ s ∈ U, ContDiffAt ℝ ⊤ n s := fun s hs ↦
    ((hκ_at s hs).inv (hκ_pos s hs).ne').smul (ht'_at s hs)
  have hb_at : ∀ s ∈ U, ContDiffAt ℝ ⊤ b s := fun s hs ↦ by
    have ht_i (i : Fin 3) := (EuclideanSpace.proj i).contDiff.contDiffAt.comp s (ht_at s hs)
    have hn_i (i : Fin 3) := (EuclideanSpace.proj i).contDiff.contDiffAt.comp s (hn_at s hs)
    have heq : b = fun y ↦
        (t y 1 * n y 2 - t y 2 * n y 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (t y 2 * n y 0 - t y 0 * n y 2) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          (t y 0 * n y 1 - t y 1 * n y 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      funext y; ext k; fin_cases k <;> simp [b, cross_apply]
    rw [heq]
    exact ((((ht_i 1).mul (hn_i 2)).sub ((ht_i 2).mul (hn_i 1))).smul contDiffAt_const).add
      ((((ht_i 2).mul (hn_i 0)).sub ((ht_i 0).mul (hn_i 2))).smul contDiffAt_const) |>.add
      ((((ht_i 0).mul (hn_i 1)).sub ((ht_i 1).mul (hn_i 0))).smul contDiffAt_const)
  have hτ_at : ∀ s ∈ U, ContDiffAt ℝ 2 τ s := fun s hs ↦ by
    have hn'_at : ContDiffAt ℝ 2 (deriv n) s :=
      ((hn_at s hs).of_le (by simp : (3 : WithTop ℕ∞) ≤ ⊤)).derivWithin (m := 2) (by norm_num)
    exact hn'_at.inner ℝ ((hb_at s hs).of_le (by simp))
  -- Pointwise orthonormality on `U`.
  have ht_norm : ∀ s ∈ U, ‖t s‖ = 1 := fun s hs ↦ F.norm_planeNormal hs.1
  have hn_norm : ∀ s ∈ U, ‖n s‖ = 1 := fun s hs ↦ by
    dsimp [n]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hκ_pos s hs).le),
      inv_mul_cancel₀ (hκ_pos s hs).ne']
  have htn_orth : ∀ s ∈ U, inner ℝ (t s) (n s) = 0 := fun s hs ↦ by
    have h0 := inner_deriv_self_eq_zero_of_norm_one
      ((ht_at s hs).differentiableAt (by simp))
      (Filter.eventually_of_mem (F.isOpen_domain.mem_nhds hs.1) fun y hy ↦ F.norm_planeNormal hy)
    dsimp [n]; rw [real_inner_smul_right, real_inner_comm, h0, mul_zero]
  have hb_norm : ∀ s ∈ U, ‖b s‖ = 1 := fun s hs ↦
    (TauCeti.cross_orthonormal (ht_norm s hs) (hn_norm s hs) (htn_orth s hs)).1
  have htb_orth : ∀ s ∈ U, inner ℝ (t s) (b s) = 0 := fun s hs ↦
    (TauCeti.cross_orthonormal (ht_norm s hs) (hn_norm s hs) (htn_orth s hs)).2.1
  have hnb_orth : ∀ s ∈ U, inner ℝ (n s) (b s) = 0 := fun s hs ↦
    (TauCeti.cross_orthonormal (ht_norm s hs) (hn_norm s hs) (htn_orth s hs)).2.2.1
  -- Exact Frenet first-derivative equations on `U`.
  have hdt : ∀ s ∈ U, deriv t s = κ s • n s := fun s hs ↦ by
    dsimp [n]; rw [smul_smul, mul_inv_cancel₀ (hκ_pos s hs).ne', one_smul]
  have hdn : ∀ s ∈ U, deriv n s = -(κ s) • t s + τ s • b s := fun s hs ↦ by
    have hnd := (hn_at s hs).differentiableAt (by simp)
    have htd := (ht_at s hs).differentiableAt (by simp)
    have hnn : inner ℝ (deriv n s) (n s) = 0 :=
      inner_deriv_self_eq_zero_of_norm_one hnd (Filter.eventually_of_mem (hU_nhds s hs) hn_norm)
    have hnt : inner ℝ (deriv n s) (t s) = -(κ s) := by
      have h0 := inner_deriv_eq_zero_of_inner_const hnd htd
        (Filter.eventually_of_mem (hU_nhds s hs) fun y hy ↦ by rw [real_inner_comm, htn_orth y hy])
      rw [hdt s hs, real_inner_smul_right, real_inner_self_eq_norm_sq, hn_norm s hs, one_pow,
        mul_one] at h0
      linarith
    have hdec := eq_sum_onb (ht_norm s hs) (hn_norm s hs) (htn_orth s hs) rfl (deriv n s)
    rw [hnt, hnn, zero_smul, add_zero] at hdec
    simpa [τ] using hdec
  have hdb : ∀ s ∈ U, deriv b s = -(τ s) • n s := fun s hs ↦ by
    have hbd := (hb_at s hs).differentiableAt (by simp)
    have htd := (ht_at s hs).differentiableAt (by simp)
    have hnd := (hn_at s hs).differentiableAt (by simp)
    have hbb : inner ℝ (deriv b s) (b s) = 0 :=
      inner_deriv_self_eq_zero_of_norm_one hbd (Filter.eventually_of_mem (hU_nhds s hs) hb_norm)
    have hbt : inner ℝ (deriv b s) (t s) = 0 := by
      have h0 := inner_deriv_eq_zero_of_inner_const hbd htd
        (Filter.eventually_of_mem (hU_nhds s hs) fun y hy ↦ by rw [real_inner_comm, htb_orth y hy])
      rw [hdt s hs, real_inner_smul_right, real_inner_comm (n s) (b s), hnb_orth s hs,
        mul_zero, add_zero] at h0
      exact h0
    have hbn : inner ℝ (deriv b s) (n s) = -(τ s) := by
      have h0 := inner_deriv_eq_zero_of_inner_const hbd hnd
        (Filter.eventually_of_mem (hU_nhds s hs) fun y hy ↦ by rw [real_inner_comm, hnb_orth y hy])
      rw [real_inner_comm (deriv n s) (b s)] at h0
      linarith
    have hdec := eq_sum_onb (ht_norm s hs) (hn_norm s hs) (htn_orth s hs) rfl (deriv b s)
    rw [hbt, hbn, hbb, zero_smul, zero_add, zero_smul, add_zero] at hdec
    exact hdec
  -- Second derivatives `n''(s₀)` and `b''(s₀)` in the basis `(t s₀, n s₀, b s₀)`.
  have hddn : deriv (deriv n) s₀ =
      (-deriv κ s₀) • t s₀ + (-(κ s₀ ^ 2 + τ s₀ ^ 2)) • n s₀ + deriv τ s₀ • b s₀ := by
    have hev : deriv n =ᶠ[𝓝 s₀] fun s ↦ -(κ s) • t s + τ s • b s :=
      Filter.eventually_of_mem (hU_nhds s₀ hs₀U) hdn
    have hd1 : HasDerivAt (fun s ↦ -(κ s) • t s + τ s • b s)
        (((-(κ s₀)) • deriv t s₀ + (-deriv κ s₀) • t s₀) +
          (τ s₀ • deriv b s₀ + deriv τ s₀ • b s₀)) s₀ :=
      (((hκ_at s₀ hs₀U).differentiableAt (by simp)).hasDerivAt.fun_neg.fun_smul
        ((ht_at s₀ hs₀U).differentiableAt (by simp)).hasDerivAt).fun_add
        (((hτ_at s₀ hs₀U).differentiableAt (by norm_num)).hasDerivAt.fun_smul
          ((hb_at s₀ hs₀U).differentiableAt (by simp)).hasDerivAt)
    rw [hev.deriv_eq, hd1.deriv, hdt s₀ hs₀U, hdb s₀ hs₀U]
    ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hddb : deriv (deriv b) s₀ =
      (τ s₀ * κ s₀) • t s₀ + (-deriv τ s₀) • n s₀ + (-(τ s₀ ^ 2)) • b s₀ := by
    have hev : deriv b =ᶠ[𝓝 s₀] fun s ↦ -(τ s) • n s :=
      Filter.eventually_of_mem (hU_nhds s₀ hs₀U) hdb
    have hd1 : HasDerivAt (fun s ↦ -(τ s) • n s)
        ((-(τ s₀)) • deriv n s₀ + (-deriv τ s₀) • n s₀) s₀ :=
      ((hτ_at s₀ hs₀U).differentiableAt (by norm_num)).hasDerivAt.fun_neg.fun_smul
        ((hn_at s₀ hs₀U).differentiableAt (by simp)).hasDerivAt
    rw [hev.deriv_eq, hd1.deriv, hdn s₀ hs₀U]
    ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  -- Local orientation-preserving reparametrization `σ =ᶠ F.param ∘ φ` around `(s₀, θ)`.
  let u_ang : ℝ → ℝ := fun s ↦ inner ℝ (n s) (F.frame1 s)
  let v_ang : ℝ → ℝ := fun s ↦ inner ℝ (n s) (F.frame2 s)
  have hu_ang_cd : ContDiffAt ℝ 2 u_ang s₀ :=
    ((hn_at s₀ hs₀U).of_le (by simp)).inner ℝ
      ((F.smooth_frame1.contDiffAt (F.isOpen_domain.mem_nhds hs₀)).of_le (by simp))
  have hv_ang_cd : ContDiffAt ℝ 2 v_ang s₀ :=
    ((hn_at s₀ hs₀U).of_le (by simp)).inner ℝ
      ((F.smooth_frame2.contDiffAt (F.isOpen_domain.mem_nhds hs₀)).of_le (by simp))
  have hn_decomp : ∀ s ∈ U, n s = u_ang s • F.frame1 s + v_ang s • F.frame2 s := fun s hs ↦ by
    have hdec := eq_sum_onb (F.norm_frame1 s hs.1) (F.norm_frame2 s hs.1)
      (F.inner_frame1_frame2 s hs.1) (F.planeNormal_def s) (n s)
    rw [real_inner_comm (F.planeNormal s) (n s), htn_orth s hs, zero_smul, add_zero] at hdec
    exact hdec
  have hb_decomp : ∀ s ∈ U, b s = (-v_ang s) • F.frame1 s + u_ang s • F.frame2 s := fun s hs ↦ by
    have hcr := cross_onb (F.norm_frame1 s hs.1) (F.norm_frame2 s hs.1)
      (F.inner_frame1_frame2 s hs.1) (F.planeNormal_def s) 0 0 1 (u_ang s) (v_ang s) 0
    have ht_eq : t s = (0 : ℝ) • F.frame1 s + (0 : ℝ) • F.frame2 s + (1 : ℝ) • t s := by simp
    have hn_eq : n s = u_ang s • F.frame1 s + v_ang s • F.frame2 s + (0 : ℝ) • t s := by
      rw [zero_smul, add_zero]; exact hn_decomp s hs
    change toLp 2 (ofLp (t s) ⨯₃ ofLp (n s)) = _
    rw [ht_eq, hn_eq, hcr]
    simp
  have huv_sq : ∀ᶠ s in 𝓝 s₀, u_ang s ^ 2 + v_ang s ^ 2 = 1 :=
    Filter.eventually_of_mem (hU_nhds s₀ hs₀U) fun s hs ↦ by
      have h1 : ‖u_ang s • F.frame1 s + v_ang s • F.frame2 s‖ ^ 2 = 1 := by
        rw [← hn_decomp s hs, hn_norm s hs, one_pow]
      rwa [norm_sq_smul_add_smul_orthonormal (F.norm_frame1 s hs.1) (F.norm_frame2 s hs.1)
        (F.inner_frame1_frame2 s hs.1)] at h1
  obtain ⟨ψ, hψ_cd, hψ_ev⟩ := exists_contDiffAt_angle_of_sq_add_sq_eq_one hu_ang_cd hv_ang_cd huv_sq
  let σ : ℝ² → ℝ³ := circleParam F.center n b F.radius
  let φ : ℝ² → ℝ² := fun q ↦ toLp 2 ![q 0, q 1 + ψ (q 0)]
  have hσ_eq_comp : ∀ θ : ℝ, σ =ᶠ[𝓝 (toLp 2 ![s₀, θ])] F.param ∘ φ := fun θ ↦ by
    let P₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
    have hp₀ : P₀ (toLp 2 ![s₀, θ]) = s₀ := by rfl
    filter_upwards [P₀.continuous.continuousAt.eventually (hp₀ ▸ (hU_nhds s₀ hs₀U)),
      P₀.continuous.continuousAt.eventually (hp₀ ▸ hψ_ev)] with q hqU ⟨hcos, hsin⟩
    change Real.cos (ψ (q 0)) = u_ang (q 0) at hcos
    change Real.sin (ψ (q 0)) = v_ang (q 0) at hsin
    simp only [σ, φ, Function.comp_apply, circleParam_apply, CyclicFoliation.param_apply]
    change F.center (q 0) + F.radius (q 0) • (Real.cos (q 1) • n (q 0) +
        Real.sin (q 1) • b (q 0)) =
      F.center (q 0) + F.radius (q 0) • (Real.cos (q 1 + ψ (q 0)) • F.frame1 (q 0) +
        Real.sin (q 1 + ψ (q 0)) • F.frame2 (q 0))
    rw [hn_decomp (q 0) hqU, hb_decomp (q 0) hqU, Real.cos_add, Real.sin_add, hcos, hsin]
    ext k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hφ_cd : ∀ θ : ℝ, ContDiffAt ℝ 2 φ (toLp 2 ![s₀, θ]) := fun θ ↦ by
    let P₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
    let P₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
    have hp₀ : P₀ (toLp 2 ![s₀, θ]) = s₀ := by rfl
    have heq : φ = fun q ↦
        P₀ q • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (P₁ q + ψ (P₀ q)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      funext q; ext i; fin_cases i <;> simp [φ, P₀, P₁]
    rw [heq]
    have hψ' : ContDiffAt ℝ 2 (fun q ↦ ψ (P₀ q)) (toLp 2 ![s₀, θ]) :=
      (hp₀ ▸ hψ_cd).comp _ P₀.contDiff.contDiffAt
    exact (P₀.contDiff.contDiffAt.smul contDiffAt_const).add
      ((P₁.contDiff.contDiffAt.add hψ').smul contDiffAt_const)
  have hφ_det : ∀ θ : ℝ,
      (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ φ (toLp 2 ![s₀, θ]))).det = 1 :=
    fun θ ↦ by
      let P₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
      let P₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
      let p : ℝ² := toLp 2 ![s₀, θ]
      have hp₀ : P₀ p = s₀ := by rfl
      have hψd : HasFDerivAt (fun q ↦ ψ (P₀ q)) (deriv ψ s₀ • P₀) p :=
        ((hp₀ ▸ (hψ_cd.differentiableAt (by norm_num)).hasDerivAt).hasFDerivAt.comp p
          P₀.hasFDerivAt).congr_fderiv (by ext v; simp [hp₀, mul_comm])
      have hfd : HasFDerivAt φ
          (P₀.smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
            (P₁ + deriv ψ s₀ • P₀).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) p := by
        have heq : φ = fun q ↦
            P₀ q • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
              (P₁ q + ψ (P₀ q)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
          funext q; ext i; fin_cases i <;> simp [φ, P₀, P₁]
        rw [heq]
        exact (P₀.hasFDerivAt.smul_const _).fun_add
          ((P₁.hasFDerivAt.fun_add hψd).smul_const _)
      rw [hfd.fderiv, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, P₀, P₁]
  -- Transfer regularity, non-vertical existence, and CAMC equation to `σ` at `(s₀, θ)`.
  have hcamc' := (CyclicFoliation.isDirichletCAMC_iff F Λ).mp hcamc
  have hσ_nc : ∀ θ : ℝ, normalCross σ (toLp 2 ![s₀, θ]) ≠ 0 := fun θ ↦ by
    have hσd := (F.contDiffAt_param hs₀ (θ + ψ s₀)).differentiableAt (by simp)
    have hφd := (hφ_cd θ).differentiableAt (by norm_num)
    rw [normalCross_congr_of_eventuallyEq (hσ_eq_comp θ), normalCross_comp hσd hφd, hφ_det θ,
      one_smul]
    change normalCross F.param (toLp 2 ![s₀, θ + ψ s₀]) ≠ 0
    rw [CyclicFoliation.param_def]
    exact F.regular s₀ hs₀ (θ + ψ s₀)
  have hσ_ν : ∀ θ : ℝ, unitNormal σ (toLp 2 ![s₀, θ]) =
      unitNormal F.param (toLp 2 ![s₀, θ + ψ s₀]) := fun θ ↦ by
    have hσd := (F.contDiffAt_param hs₀ (θ + ψ s₀)).differentiableAt (by simp)
    have hφd := (hφ_cd θ).differentiableAt (by norm_num)
    rw [unitNormal_congr_of_eventuallyEq (hσ_eq_comp θ),
      unitNormal_comp_of_det_pos hσd hφd (by rw [hφ_det θ]; exact zero_lt_one)]
    rfl
  have hσ_camc : ∀ θ : ℝ, unitNormal σ (toLp 2 ![s₀, θ]) 2 ≠ 0 →
      dirichletAnisotropicMeanCurvature σ (toLp 2 ![s₀, θ]) = Λ := fun θ hν ↦ by
    rw [dirichletAnisotropicMeanCurvature_def,
      dirichletAnisotropicMeanCurvatureDir_congr_of_eventuallyEq _ (hσ_eq_comp θ),
      dirichletAnisotropicMeanCurvatureDir_comp_reparam
        ((F.contDiffAt_param hs₀ (θ + ψ s₀)).of_le (by simp))
        (hφ_cd θ) (by rw [hφ_det θ]; exact one_ne_zero),
      ← dirichletAnisotropicMeanCurvature_def]
    exact hcamc'.2 s₀ hs₀ (θ + ψ s₀) (by rwa [← hσ_ν θ])
  have hσ_nonvert : ∃ θ : ℝ, inner ℝ (normalCross σ (toLp 2 ![s₀, θ]))
      (EuclideanSpace.single 2 1) ≠ 0 := by
    obtain ⟨θ₁, hθ₁⟩ := hcamc'.1 s₀ hs₀
    refine ⟨θ₁ - ψ s₀, ?_⟩
    have hν : unitNormal σ (toLp 2 ![s₀, θ₁ - ψ s₀]) 2 ≠ 0 := by
      rw [hσ_ν (θ₁ - ψ s₀), sub_add_cancel]; exact hθ₁
    intro h0
    apply hν
    have h0' : normalCross σ (toLp 2 ![s₀, θ₁ - ψ s₀]) 2 = 0 := by
      simpa [EuclideanSpace.inner_single_right] using h0
    simp [unitNormal_def, h0']
  -- Fix scalar invariants at `s₀`.
  let t₀ := t s₀
  let n₀ := n s₀
  let b₀ := b s₀
  let r₀ := F.radius s₀
  let r₁ := deriv F.radius s₀
  let r₂ := deriv (deriv F.radius) s₀
  let κ₀ := κ s₀
  let κ₁ := deriv κ s₀
  let τ₀ := τ s₀
  let τ₁ := deriv τ s₀
  let α := inner ℝ (deriv F.center s₀) t₀
  let β := inner ℝ (deriv F.center s₀) n₀
  let γ := inner ℝ (deriv F.center s₀) b₀
  let α₂ := inner ℝ (deriv (deriv F.center) s₀) t₀
  let β₂ := inner ℝ (deriv (deriv F.center) s₀) n₀
  let γ₂ := inner ℝ (deriv (deriv F.center) s₀) b₀
  let e3 : ℝ³ := EuclideanSpace.single 2 1
  let e1 := inner ℝ e3 t₀
  let e2 := inner ℝ e3 n₀
  let e3' := inner ℝ e3 b₀
  have hr₀_pos : 0 < r₀ := F.radius_pos s₀ hs₀
  have hκ₀_pos : 0 < κ₀ := hκ_pos s₀ hs₀U
  have hc_cd : ContDiffAt ℝ 2 F.center s₀ :=
    (F.smooth_center.contDiffAt (F.isOpen_domain.mem_nhds hs₀)).of_le (by simp)
  have hr_cd : ContDiffAt ℝ 2 F.radius s₀ :=
    (F.smooth_radius.contDiffAt (F.isOpen_domain.mem_nhds hs₀)).of_le (by simp)
  have hn_cd : ContDiffAt ℝ 2 n s₀ := (hn_at s₀ hs₀U).of_le (by simp)
  have hb_cd : ContDiffAt ℝ 2 b s₀ := (hb_at s₀ hs₀U).of_le (by simp)
  have ht₀_n : ‖t₀‖ = 1 := ht_norm s₀ hs₀U
  have hn₀_n : ‖n₀‖ = 1 := hn_norm s₀ hs₀U
  have htn₀ : inner ℝ t₀ n₀ = 0 := htn_orth s₀ hs₀U
  have he3_eq : e3 = e1 • t₀ + e2 • n₀ + e3' • b₀ := eq_sum_onb ht₀_n hn₀_n htn₀ rfl e3
  have hc'_eq : deriv F.center s₀ = α • t₀ + β • n₀ + γ • b₀ :=
    eq_sum_onb ht₀_n hn₀_n htn₀ rfl (deriv F.center s₀)
  have hc''_eq : deriv (deriv F.center) s₀ = α₂ • t₀ + β₂ • n₀ + γ₂ • b₀ :=
    eq_sum_onb ht₀_n hn₀_n htn₀ rfl (deriv (deriv F.center) s₀)
  -- Explicit Frenet-frame expressions for `σ_s`, `σ_θ`, `N`, `σ_ss`, `σ_sθ`, `σ_θθ` at `(s₀, θ)`.
  have hX0 : ∀ θ : ℝ, paramTangent σ (toLp 2 ![s₀, θ]) 0 =
      (α - r₀ * κ₀ * Real.cos θ) • t₀ +
        (β + r₁ * Real.cos θ - r₀ * τ₀ * Real.sin θ) • n₀ +
        (γ + r₁ * Real.sin θ + r₀ * τ₀ * Real.cos θ) • b₀ := fun θ ↦ by
    rw [paramTangent_circleParam_zero (hc_cd.differentiableAt (by norm_num))
      (hn_cd.differentiableAt (by norm_num)) (hb_cd.differentiableAt (by norm_num))
      (hr_cd.differentiableAt (by norm_num)) θ, hc'_eq, hdn s₀ hs₀U, hdb s₀ hs₀U]
    ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hX1 : ∀ θ : ℝ, paramTangent σ (toLp 2 ![s₀, θ]) 1 =
      (0 : ℝ) • t₀ + (-r₀ * Real.sin θ) • n₀ + (r₀ * Real.cos θ) • b₀ := fun θ ↦ by
    rw [paramTangent_circleParam_one (hc_cd.differentiableAt (by norm_num))
      (hn_cd.differentiableAt (by norm_num)) (hb_cd.differentiableAt (by norm_num))
      (hr_cd.differentiableAt (by norm_num)) θ]
    ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hN : ∀ θ : ℝ, normalCross σ (toLp 2 ![s₀, θ]) =
      (r₀ * (r₁ + β * Real.cos θ + γ * Real.sin θ)) • t₀ +
        (r₀ * Real.cos θ * (r₀ * κ₀ * Real.cos θ - α)) • n₀ +
        (r₀ * Real.sin θ * (r₀ * κ₀ * Real.cos θ - α)) • b₀ := fun θ ↦ by
    rw [normalCross_def, hX0 θ, hX1 θ, cross_onb ht₀_n hn₀_n htn₀ rfl]
    congr 1
    · congr 1
      · congr 1; linear_combination r₀ * r₁ * Real.cos_sq_add_sin_sq θ
      · congr 1; ring
    · congr 1; ring
  have hX00 : ∀ θ : ℝ, paramSecondDeriv σ (toLp 2 ![s₀, θ]) 0 0 =
      (α₂ - (2 * r₁ * κ₀ + r₀ * κ₁) * Real.cos θ + r₀ * τ₀ * κ₀ * Real.sin θ) • t₀ +
        (β₂ + (r₂ - r₀ * (κ₀ ^ 2 + τ₀ ^ 2)) * Real.cos θ -
          (2 * r₁ * τ₀ + r₀ * τ₁) * Real.sin θ) • n₀ +
        (γ₂ + (2 * r₁ * τ₀ + r₀ * τ₁) * Real.cos θ +
          (r₂ - r₀ * τ₀ ^ 2) * Real.sin θ) • b₀ := fun θ ↦ by
    rw [paramSecondDeriv_circleParam_00 hc_cd hn_cd hb_cd hr_cd θ,
      hc''_eq, hdn s₀ hs₀U, hdb s₀ hs₀U, hddn, hddb]
    ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hX01 : ∀ θ : ℝ, paramSecondDeriv σ (toLp 2 ![s₀, θ]) 0 1 =
      (r₀ * κ₀ * Real.sin θ) • t₀ +
        (-r₁ * Real.sin θ - r₀ * τ₀ * Real.cos θ) • n₀ +
        (r₁ * Real.cos θ - r₀ * τ₀ * Real.sin θ) • b₀ := fun θ ↦ by
    rw [paramSecondDeriv_circleParam_01 hc_cd hn_cd hb_cd hr_cd θ, hdn s₀ hs₀U, hdb s₀ hs₀U]
    ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hX11 : ∀ θ : ℝ, paramSecondDeriv σ (toLp 2 ![s₀, θ]) 1 1 =
      (0 : ℝ) • t₀ + (-r₀ * Real.cos θ) • n₀ + (-r₀ * Real.sin θ) • b₀ := fun θ ↦ by
    rw [paramSecondDeriv_circleParam_11 hc_cd hn_cd hb_cd hr_cd θ]
    ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  -- Scalar invariants in `(cos θ, sin θ)`.
  have hNe_eq : ∀ θ : ℝ, inner ℝ (normalCross σ (toLp 2 ![s₀, θ])) e3 =
      e1 * r₀ * (r₁ + β * Real.cos θ + γ * Real.sin θ) +
        r₀ * (r₀ * κ₀ * Real.cos θ - α) * (e2 * Real.cos θ + e3' * Real.sin θ) := fun θ ↦ by
    rw [hN θ, he3_eq, inner_onb ht₀_n hn₀_n htn₀ rfl]; ring
  have hG11_eq : ∀ θ : ℝ, firstFundForm σ (toLp 2 ![s₀, θ]) 1 1 = r₀ ^ 2 := fun θ ↦ by
    rw [firstFundForm_apply, hX1 θ, inner_onb ht₀_n hn₀_n htn₀ rfl]
    linear_combination r₀ ^ 2 * Real.cos_sq_add_sin_sq θ
  have hG01_eq : ∀ θ : ℝ, firstFundForm σ (toLp 2 ![s₀, θ]) 0 1 =
      r₀ * (r₀ * τ₀ - β * Real.sin θ + γ * Real.cos θ) := fun θ ↦ by
    rw [firstFundForm_apply, hX0 θ, hX1 θ, inner_onb ht₀_n hn₀_n htn₀ rfl]
    linear_combination r₀ ^ 2 * τ₀ * Real.cos_sq_add_sin_sq θ
  have hG00_eq : ∀ θ : ℝ, firstFundForm σ (toLp 2 ![s₀, θ]) 0 0 =
      (α - r₀ * κ₀ * Real.cos θ) ^ 2 + (β + r₁ * Real.cos θ - r₀ * τ₀ * Real.sin θ) ^ 2 +
        (γ + r₁ * Real.sin θ + r₀ * τ₀ * Real.cos θ) ^ 2 := fun θ ↦ by
    rw [firstFundForm_apply, hX0 θ, inner_onb ht₀_n hn₀_n htn₀ rfl]; ring
  have hdet_eq : ∀ θ : ℝ, (firstFundForm σ (toLp 2 ![s₀, θ])).det =
      r₀ ^ 2 * ((r₁ + β * Real.cos θ + γ * Real.sin θ) ^ 2 +
        (r₀ * κ₀ * Real.cos θ - α) ^ 2) := fun θ ↦ by
    rw [firstFundForm_det_eq_norm_sq_normalCross, ← real_inner_self_eq_norm_sq, hN θ,
      inner_onb ht₀_n hn₀_n htn₀ rfl]
    linear_combination r₀ ^ 2 * (r₀ * κ₀ * Real.cos θ - α) ^ 2 * Real.cos_sq_add_sin_sq θ
  have hz0_eq : ∀ θ : ℝ, inner ℝ (paramTangent σ (toLp 2 ![s₀, θ]) 0) e3 =
      e1 * (α - r₀ * κ₀ * Real.cos θ) + e2 * (β + r₁ * Real.cos θ - r₀ * τ₀ * Real.sin θ) +
        e3' * (γ + r₁ * Real.sin θ + r₀ * τ₀ * Real.cos θ) := fun θ ↦ by
    rw [hX0 θ, he3_eq, inner_onb ht₀_n hn₀_n htn₀ rfl]; ring
  have hz1_eq : ∀ θ : ℝ, inner ℝ (paramTangent σ (toLp 2 ![s₀, θ]) 1) e3 =
      r₀ * (-e2 * Real.sin θ + e3' * Real.cos θ) := fun θ ↦ by
    rw [hX1 θ, he3_eq, inner_onb ht₀_n hn₀_n htn₀ rfl]; ring
  have hh11_eq : ∀ θ : ℝ,
      inner ℝ (paramSecondDeriv σ (toLp 2 ![s₀, θ]) 1 1) (normalCross σ (toLp 2 ![s₀, θ])) =
        -r₀ ^ 2 * (r₀ * κ₀ * Real.cos θ - α) := fun θ ↦ by
    rw [hX11 θ, hN θ, inner_onb ht₀_n hn₀_n htn₀ rfl]
    linear_combination -r₀ ^ 2 * (r₀ * κ₀ * Real.cos θ - α) * Real.cos_sq_add_sin_sq θ
  have hh01_eq : ∀ θ : ℝ,
      inner ℝ (paramSecondDeriv σ (toLp 2 ![s₀, θ]) 0 1) (normalCross σ (toLp 2 ![s₀, θ])) =
        r₀ ^ 2 * κ₀ * Real.sin θ * (r₁ + β * Real.cos θ + γ * Real.sin θ) -
          r₀ ^ 2 * τ₀ * (r₀ * κ₀ * Real.cos θ - α) := fun θ ↦ by
    rw [hX01 θ, hN θ, inner_onb ht₀_n hn₀_n htn₀ rfl]
    linear_combination -r₀ ^ 2 * τ₀ * (r₀ * κ₀ * Real.cos θ - α) * Real.cos_sq_add_sin_sq θ
  have hh00_eq : ∀ θ : ℝ,
      inner ℝ (paramSecondDeriv σ (toLp 2 ![s₀, θ]) 0 0) (normalCross σ (toLp 2 ![s₀, θ])) =
        r₀ * (r₁ + β * Real.cos θ + γ * Real.sin θ) *
            (α₂ - (2 * r₁ * κ₀ + r₀ * κ₁) * Real.cos θ + r₀ * τ₀ * κ₀ * Real.sin θ) +
          r₀ * (r₀ * κ₀ * Real.cos θ - α) *
            (β₂ * Real.cos θ + γ₂ * Real.sin θ + r₂ - r₀ * τ₀ ^ 2 -
              r₀ * κ₀ ^ 2 * Real.cos θ ^ 2) := fun θ ↦ by
    rw [hX00 θ, hN θ, inner_onb ht₀_n hn₀_n htn₀ rfl]
    linear_combination r₀ * (r₀ * κ₀ * Real.cos θ - α) * (r₂ - r₀ * τ₀ ^ 2) *
      Real.cos_sq_add_sin_sq θ
  have he23 : e2 = 0 ∧ e3' = 0 := by
    refine frenet_poly_vanish_e2_e3 (Λ := Λ) (r₁ := r₁) (r₂ := r₂) (κ₁ := κ₁) (τ₀ := τ₀)
      (α := α) (β := β) (γ := γ) (α₂ := α₂) (β₂ := β₂) (γ₂ := γ₂) (e1 := e1)
      hr₀_pos hκ₀_pos ?_ fun θ hne ↦ ?_
    · rcases hσ_nonvert with ⟨θ, hθ⟩
      exact ⟨θ, by rwa [← hNe_eq θ]⟩
    · have hne' : inner ℝ (normalCross σ (toLp 2 ![s₀, θ])) e3 ≠ 0 := by rwa [hNe_eq θ]
      have hν : unitNormal σ (toLp 2 ![s₀, θ]) 2 ≠ 0 := by
        intro h0
        apply hne'
        have hN_ne : ‖normalCross σ (toLp 2 ![s₀, θ])‖ ≠ 0 := norm_ne_zero_iff.mpr (hσ_nc θ)
        have h2 : normalCross σ (toLp 2 ![s₀, θ]) 2 = 0 := by
          have h1 : ‖normalCross σ (toLp 2 ![s₀, θ])‖⁻¹ * normalCross σ (toLp 2 ![s₀, θ]) 2 = 0 :=
            by simpa [unitNormal_def] using h0
          exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hN_ne)
        simpa [e3, EuclideanSpace.inner_single_right] using h2
      have hpoly := dirichletAnisotropicMeanCurvatureDir_h2_poly
        (e := e3) (Λ := Λ) (by simp [e3, PiLp.norm_single])
        (contDiffAt_circleParam hc_cd hn_cd hb_cd hr_cd θ)
        (hσ_nc θ) hne' (by rw [← dirichletAnisotropicMeanCurvature_def]; exact hσ_camc θ hν)
      rw [hNe_eq θ, hdet_eq θ, hG11_eq θ, hG01_eq θ, hG00_eq θ, hz0_eq θ, hz1_eq θ,
        hh00_eq θ, hh01_eq θ, hh11_eq θ] at hpoly
      exact hpoly
  -- Conclude `t₀ = ± e₃`.
  have he3_t : e3 = e1 • t₀ := by
    rw [he3_eq, he23.1, he23.2, zero_smul, zero_smul, add_zero, add_zero]
  have he1_sq : e1 ^ 2 = 1 := by
    have hnorm : ‖e3‖ ^ 2 = 1 := by simp [e3, PiLp.norm_single]
    rw [he3_t, norm_smul, ht₀_n, mul_one, Real.norm_eq_abs, sq_abs] at hnorm
    exact hnorm
  rcases sq_eq_one_iff.mp he1_sq with h1 | h1
  · left; change t₀ = e3; rw [he3_t, h1, one_smul]
  · right; change t₀ = -e3; rw [he3_t, h1, neg_one_smul, neg_neg]

/-! ### 5. Main Theorem of Section 4.1 -/

/-- **Parallel planes theorem (`arXiv:2605.11646`, Section 4.1).** Every smooth regular cyclic
foliation `F : CyclicFoliation` with constant anisotropic mean curvature `Λ : ℝ` (whether `Λ = 0`
or `Λ ≠ 0`) for the Dirichlet surface energy has mutually parallel foliation planes. -/
theorem CyclicFoliation.hasParallelPlanes_of_isDirichletCAMC (F : CyclicFoliation) (Λ : ℝ)
    (hcamc : F.IsDirichletCAMC Λ) : F.HasParallelPlanes := by
  rw [F.hasParallelPlanes_iff_deriv_planeNormal_eq_zero]
  by_contra hnot
  push Not at hnot
  obtain ⟨s₀, hs₀, ht'_ne⟩ := hnot
  let U : Set ℝ := {s ∈ F.domain | deriv F.planeNormal s ≠ 0}
  have ht'_cont : ContinuousOn (deriv F.planeNormal) F.domain :=
    (F.smooth_planeNormal.deriv_of_isOpen (m := ⊤) F.isOpen_domain (by simp)).continuousOn
  have hU_open : IsOpen U := ht'_cont.isOpen_inter_preimage F.isOpen_domain isOpen_ne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open s₀ ⟨hs₀, ht'_ne⟩
  have hconst_ball : ∀ s ∈ Metric.ball s₀ ε, F.planeNormal s = F.planeNormal s₀ := by
    let g : ℝ → ℝ := fun s ↦ inner ℝ (F.planeNormal s₀) (F.planeNormal s)
    have hg_cont : ContinuousOn g (Metric.ball s₀ ε) :=
      (innerSL ℝ (F.planeNormal s₀)).continuous.comp_continuousOn
        (F.smooth_planeNormal.continuousOn.mono fun s hs ↦ (hball hs).1)
    have hg_pm : ∀ s ∈ Metric.ball s₀ ε,
        F.planeNormal s = F.planeNormal s₀ ∨ F.planeNormal s = -F.planeNormal s₀ := fun s hs ↦ by
      have h0 := planeNormal_parallel_z_of_deriv_ne_zero hcamc hs₀ ht'_ne
      have hs' := planeNormal_parallel_z_of_deriv_ne_zero hcamc (hball hs).1 (hball hs).2
      rcases h0 with h0 | h0 <;> rcases hs' with hs' | hs'
      · exact Or.inl (hs'.trans h0.symm)
      · exact Or.inr (by rw [hs', h0])
      · exact Or.inr (by rw [hs', h0, neg_neg])
      · exact Or.inl (hs'.trans h0.symm)
    have hnorm₀ : ‖F.planeNormal s₀‖ = 1 := F.norm_planeNormal hs₀
    have hg_val : ∀ s ∈ Metric.ball s₀ ε, g s = 1 ∨ g s = -1 := fun s hs ↦ by
      rcases hg_pm s hs with h | h
      · left; simp [g, h, hnorm₀]
      · right; simp [g, h, hnorm₀]
    have hball_conn : IsPreconnected (Metric.ball s₀ ε) := (convex_ball s₀ ε).isPreconnected
    have hg_conn : IsPreconnected (g '' Metric.ball s₀ ε) := hball_conn.image g hg_cont
    have h1_mem : (1 : ℝ) ∈ g '' Metric.ball s₀ ε :=
      ⟨s₀, Metric.mem_ball_self hε, by simp [g, hnorm₀]⟩
    intro s hs
    rcases hg_pm s hs with h | h
    · exact h
    · exfalso
      have hm1_mem : (-1 : ℝ) ∈ g '' Metric.ball s₀ ε :=
        ⟨s, hs, by simp [g, h, hnorm₀]⟩
      have hzero_mem : (0 : ℝ) ∈ g '' Metric.ball s₀ ε :=
        (isPreconnected_iff_ordConnected.mp hg_conn).out hm1_mem h1_mem
          ⟨by norm_num, by norm_num⟩
      rcases hzero_mem with ⟨y, hy, hy0⟩
      rcases hg_val y hy with h1 | h1 <;> linarith
  have hev : F.planeNormal =ᶠ[𝓝 s₀] fun _ ↦ F.planeNormal s₀ := by
    filter_upwards [Metric.ball_mem_nhds s₀ hε] with s hs
    exact hconst_ball s hs
  exact ht'_ne (by rw [hev.deriv_eq, deriv_const])

end

end Papers.arxiv_2605_11646

end
