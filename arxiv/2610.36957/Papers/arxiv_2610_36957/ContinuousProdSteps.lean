module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyajyoti Achar, Md Hasan Ali Biswas,
   Ramesh Manna, "Characterization of Fourier transform of Hilbert space Valued functions",
   arXiv:2610.36957 (v1), https://arxiv.org/abs/2610.36957v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36957.ContinuousProdHelpers

import PaperLib.Analysis.Complex.MultiplicativeCharacter
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Continuous Characterization Steps 7–9 and Dilated Gaussian

This module formalizes Section 3 Steps 7–9 (linearity of `u`, continuity and power form of `β`,
normalization `α = 1`, and the conditional characterization `th_main_th_r_1_of_delta_action`)
together with the scaled vector-valued Gaussian `dilatedGaussianVec` from
`Fourier_Char.tex` (`arXiv:2610.36957v1`), valid for every
dimension `n : ℕ` (including `n = 0`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_36957.th_main_th_r_1_of_delta_action`: Steps 7–9 conditional
  characterization theorem for all `n : ℕ`.
* `Papers.arxiv_2610_36957.dilatedGaussianVec`,
  `Papers.arxiv_2610_36957.dilatedGaussianVec_def`,
  `Papers.arxiv_2610_36957.dilatedGaussianVec_apply`: scaled vector-valued Gaussian `g_v^ε`.
* `Papers.arxiv_2610_36957.fourier_dilatedGaussianVec`,
  `Papers.arxiv_2610_36957.fourier_dilatedGaussianVec_one`,
  `Papers.arxiv_2610_36957.integral_dilatedGaussianVec`: Fourier transform and total integral
  of `dilatedGaussianVec`.

## Source correspondence

* `Fourier_Char.tex` (arXiv:2610.36957v1):
  Section 3 Steps 7–9 (`L883-1325`) and `g_k^ε` (`L1345`).

## Formalization Notes

None in the statements formalized here; in Step 9 (`L1315-1323`), `α = 1` is proved rigorously
via two disjoint smooth bumps `φ₁ + φ₂` using the same `(e_0 ⧆ ·) ⊛ ·` identity (`L1303`).
-/

public section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators Convolution FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2610_36957

/-! ### Steps 7–9 and Conditional Main Characterization -/

section Steps7To9

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Steps 7–9 (`L883-1325`): conditional characterization of `T` from the Dirac action
`T' (δ_x^0) = γ • δ_{u x}^0`, valid for BOTH `n = 0` and `1 ≤ n`. -/
theorem th_main_th_r_1_of_delta_action (e : HilbertBasis ℕ ℂ H)
    (T : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H))
    (T' : SchwartzDual n H → SchwartzDual n H)
    (hT_bij : Function.Bijective T) (hT'_bij : Function.Bijective T')
    (hext : ∀ f, T' (embedSchwartz f) = embedSchwartz (T f))
    (hconv : ∀ Λ g h, T' (distTripleConv Λ g h) = distTripleConv (T' Λ) (T g) (T h))
    (hprod : ∀ Λ g h, T' (distTripleProd Λ g h) = distTripleProd (T' Λ) (T g) (T h))
    (h_ortho : ∀ Λ k, IsOrthoTo Λ (e k) → IsOrthoTo (T' Λ) (e k))
    (h_refl : ∀ f, T (reflectCLM _ H f) = reflectCLM _ H (T f))
    (h_ek : ∀ k, T' (constDist (e k)) = constDist (e k))
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (γ : ℂ) (hγ : γ ≠ 0)
    (hu_add : ∀ x y, u (x + y) = u x + u y)
    (hdelta_action : ∀ x : EuclideanSpace ℝ (Fin n),
      T' (deltaCoord e x 0) = γ • deltaCoord e (u x) 0) :
    ∃ B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ (f g : 𝓢(EuclideanSpace ℝ (Fin n), H)) (ξ : EuclideanSpace ℝ (Fin n)),
        inner ℂ (T g ξ) (T f ξ) = inner ℂ (g (B ξ)) (f (B ξ))) ∨
      (∀ (f g : 𝓢(EuclideanSpace ℝ (Fin n), H)) (ξ : EuclideanSpace ℝ (Fin n)),
        inner ℂ (T g ξ) (T f ξ) = inner ℂ (f (B ξ)) (g (B ξ))) := by
  have hclosed := step2_constDist_closed e hext hconv h_ortho (fun k ↦ ⟨e k, h_ek k⟩)
  let tConst : H → H := fun v ↦ Classical.choose (hclosed v)
  have htConst (v : H) : T' (constDist v) = constDist (tConst v) :=
    Classical.choose_spec (hclosed v)
  have htConst_inj : Function.Injective tConst := fun v₁ v₂ h ↦
    constDist_injective (hT'_bij.injective (by rw [htConst, htConst, h]))
  have ht_ek (k : ℕ) : tConst (e k) = e k :=
    constDist_injective ((htConst (e k)).symm.trans (h_ek k))
  let β : ℂ → ℂ := fun c ↦ inner ℂ (e 0) (tConst (c • e 0))
  have ht_ce0 (c : ℂ) : tConst (c • e 0) = β c • e 0 :=
    eq_inner_smul_of_ortho e 0 fun l hl ↦ by
      rw [← isOrthoTo_constDist_iff (n := n), ← htConst]
      exact h_ortho _ l ((isOrthoTo_constDist_iff _ _).mpr (by
        rw [inner_smul_right, e.orthonormal.2 hl, mul_zero]))
  have hβ_1 : β 1 = 1 := by simp [β, ht_ek 0, e.orthonormal.1]
  have hβ_inner (d c : H) : β (inner ℂ d c) = inner ℂ (tConst d) (tConst c) := by
    have h := tConst_inner_smul tConst hT_bij hext hprod htConst c d (e 0)
    rw [ht_ek 0] at h
    simpa only [β, inner_smul_right, inner_basis_self, mul_one] using congrArg (inner ℂ (e 0)) h
  have hβ_mul (a b : ℂ) : β (a * b) = β a * β b := by
    have h : tConst ((a * b) • e 0) = tConst (inner ℂ (e 0) (a • e 0) • (b • e 0)) := by
      simp [inner_smul_right, e.orthonormal.1, smul_smul]
    have hi := congrArg (inner ℂ (e 0)) h
    rw [tConst_inner_smul tConst hT_bij hext hprod htConst, ht_ek 0, inner_smul_right] at hi
    exact hi
  have hβ_inj : Function.Injective β := fun a b h ↦ by
    have hi := congrArg (inner ℂ (e 0))
      (htConst_inj (by rw [ht_ce0, ht_ce0, h] : tConst (a • e 0) = tConst (b • e 0)))
    rwa [inner_smul_right, inner_smul_right, inner_basis_self, mul_one, mul_one] at hi
  have hinner_u := inner_T_apply_eq_tConst e tConst hT_bij hext hprod h_ortho h_refl htConst h_ek
    u γ hγ hdelta_action
  by_cases hn : n = 0
  · subst hn
    have h01 : inner ℂ (e 0) (e 1) = 0 := e.orthonormal.2 zero_ne_one
    have h10 : inner ℂ (e 1) (e 0) = 0 := e.orthonormal.2 one_ne_zero
    have htw (c₀ c₁ : ℂ) : tConst (c₀ • e 0 + c₁ • e 1) = β c₀ • e 0 + β c₁ • e 1 := by
      refine hilbertBasis_ext e fun l ↦ ?_
      have hc01 (m : ℕ) : inner ℂ (e m) (tConst (c₀ • e 0 + c₁ • e 1)) =
          β (inner ℂ (e m) (c₀ • e 0 + c₁ • e 1)) := by rw [hβ_inner, ht_ek m]
      by_cases hl0 : l = 0
      · subst l; rw [hc01 0]; simp [inner_add_right, inner_smul_right, e.orthonormal.1, h01]
      · by_cases hl1 : l = 1
        · subst l; rw [hc01 1]; simp [inner_add_right, inner_smul_right, e.orthonormal.1, h10]
        · have htl : inner ℂ (e l) (tConst (c₀ • e 0 + c₁ • e 1)) = 0 := by
            rw [← isOrthoTo_constDist_iff (n := 0), ← htConst]
            exact h_ortho _ l ((isOrthoTo_constDist_iff _ _).mpr (by
              simp [inner_add_right, inner_smul_right, e.orthonormal.2 hl0, e.orthonormal.2 hl1]))
          simp [htl, inner_add_right, inner_smul_right, e.orthonormal.2 hl0, e.orthonormal.2 hl1]
    have hβ_add (a b : ℂ) : β (a + b) = β a + β b := by
      let w₁ : H := a • e 0 + b • e 1; let w₂ : H := e 0 + e 1
      have htw₂ : tConst w₂ = e 0 + e 1 := by simpa [w₂, one_smul, hβ_1] using htw 1 1
      have hsum : inner ℂ w₂ w₁ = a + b := by
        simp [w₁, w₂, inner_add_left, inner_add_right, inner_smul_right,
          e.orthonormal.1, h01, h10]
      calc β (a + b) = β (inner ℂ w₂ w₁) := by rw [hsum]
        _ = inner ℂ (tConst w₂) (tConst w₁) := hβ_inner w₂ w₁
        _ = inner ℂ (e 0 + e 1) (β a • e 0 + β b • e 1) := by rw [htw₂, htw a b]
        _ = β a + β b := by
          simp [inner_add_left, inner_add_right, inner_smul_right, e.orthonormal.1, h01, h10]
    have hβ_conj (a : ℂ) : β (starRingEnd ℂ a) = starRingEnd ℂ (β a) := by
      have h := hβ_inner (a • e 0) (e 0)
      rwa [ht_ce0, ht_ek 0, inner_smul_left, inner_smul_left, inner_basis_self, mul_one,
        mul_one] at h
    refine ⟨ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 0)), ?_⟩
    rcases beta_eq_id_or_conj_of_add_mul_conj hβ_1 hβ_add hβ_mul hβ_conj with hβ | hβ
    · left; intro f g ξ; rw [Subsingleton.elim ξ (u 0), hinner_u, ← hβ_inner, hβ, id_eq]
      congr 2 <;> exact Subsingleton.elim _ _
    · right; intro f g ξ
      rw [Subsingleton.elim ξ (u 0), hinner_u, ← hβ_inner, hβ, inner_conj_symm]
      congr 2 <;> exact Subsingleton.elim _ _
  · have : NeZero n := ⟨hn⟩
    have hu_inj : Function.Injective u := fun x₁ x₂ h ↦ deltaCoord_point_inj e 0
      (hT'_bij.injective (by rw [hdelta_action x₁, hdelta_action x₂, h]))
    let uHom : EuclideanSpace ℝ (Fin n) →+ EuclideanSpace ℝ (Fin n) :=
      { toFun := u, map_zero' := add_left_cancel (by rw [← hu_add 0 0, add_zero, add_zero]),
        map_add' := hu_add }
    let b1 : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let f₀ := tensorVec (bumpSchwartz b1) (e 0)
    have hu_bdd : ∃ r > 0, ∃ C : ℝ, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
        ‖uHom x‖ ≤ C := by
      refine ⟨1, zero_lt_one, SchwartzMap.seminorm ℝ 1 0 (T f₀), fun x hx ↦ ?_⟩
      have hbx : b1 x = 1 := b1.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
      have hf0x : f₀ x = e 0 := by simp [f₀, tensorVec_apply, bumpSchwartz_apply, hbx]
      have hnorm_sq : ‖T f₀ (u x)‖ ^ 2 = 1 := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hinner_u, hf0x, ht_ek 0, inner_basis_self]; rfl
      have hnorm1 : ‖T f₀ (u x)‖ = 1 :=
        (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rwa [one_pow])
      calc ‖uHom x‖ = ‖u x‖ ^ 1 * ‖T f₀ (u x)‖ := by rw [pow_one, hnorm1, mul_one]; rfl
        _ = ‖u x‖ ^ 1 * ‖iteratedFDeriv ℝ 0 (⇑(T f₀)) (u x)‖ := by rw [norm_iteratedFDeriv_zero]
        _ ≤ SchwartzMap.seminorm ℝ 1 0 (T f₀) := SchwartzMap.le_seminorm ℝ 1 0 (T f₀) (u x)
    let B₀ := uHom.toContinuousLinearMapOfBddOnBall hu_bdd
    have hB₀_eq (x : EuclideanSpace ℝ (Fin n)) : B₀ x = u x :=
      AddMonoidHom.toContinuousLinearMapOfBddOnBall_apply uHom hu_bdd x
    have hB₀_inj : Function.Injective B₀ := fun x₁ x₂ h ↦ hu_inj (by simpa [hB₀_eq] using h)
    have hB₀_bij : Function.Bijective (B₀ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n)) := ⟨hB₀_inj, (LinearMap.injective_iff_surjective).mp hB₀_inj⟩
    let B_lin := (LinearEquiv.ofBijective (B₀ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n)) hB₀_bij).toContinuousLinearEquiv
    let B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := B_lin.symm
    have hB_spec (ξ : EuclideanSpace ℝ (Fin n)) : u (B ξ) = ξ := by
      rw [← hB₀_eq (B ξ)]; exact B_lin.apply_symm_apply ξ
    have hinner_B (f g : 𝓢(EuclideanSpace ℝ (Fin n), H)) (ξ : EuclideanSpace ℝ (Fin n)) :
        inner ℂ (T g ξ) (T f ξ) = β (inner ℂ (g (B ξ)) (f (B ξ))) := by
      have h := hinner_u f g (B ξ); rwa [hB_spec ξ, ← hβ_inner] at h
    let v₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
    have hv₀_norm : ‖v₀‖ = 1 := by simp [v₀, PiLp.norm_single]
    have hproj_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ (x 0 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).contDiff
    have innerAlong (g_sc f_sc : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : Continuous (fun t : ℝ ↦
        inner ℂ (T (tensorVec g_sc (e 0)) (B.symm (t • v₀)))
          (T (tensorVec f_sc (e 0)) (B.symm (t • v₀)))) :=
      ((T (tensorVec g_sc (e 0))).continuous.comp (B.symm.continuous.comp
        (continuous_id.smul continuous_const))).inner
        ((T (tensorVec f_sc (e 0))).continuous.comp (B.symm.continuous.comp
          (continuous_id.smul continuous_const)))
    have hβ_real_cont : Continuous (fun t : ℝ ↦ β (t : ℂ)) := by
      rw [continuous_iff_continuousAt]; intro t₀
      let R : ℝ := |t₀| + 2
      let bR : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
        ⟨R, R + 1, by positivity, by linarith⟩
      refine (innerAlong (bumpSchwartz bR) (bumpMulSchwartz bR hproj_cd)).continuousAt.congr
        (Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ zero_lt_one) fun t ht ↦ ?_)
      have hmem : t • v₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, hv₀_norm,
          mul_one]
        rw [Metric.mem_ball, Real.dist_eq] at ht
        linarith [abs_sub_abs_le_abs_sub t t₀, abs_nonneg t₀]
      have hb1 : bR (t • v₀) = 1 := bR.one_of_mem_closedBall hmem
      have hv0 : (t • v₀) 0 = t := by simp [v₀]
      dsimp only
      rw [hinner_B, B.apply_symm_apply]
      simp only [bumpSchwartz_apply, bumpMulSchwartz_apply, tensorVec_apply, hb1, hv0,
        Complex.ofReal_one, one_mul, one_smul, inner_smul_right, inner_basis_self, mul_one]
    have hβ_circle_cont : Continuous (fun θ : ℝ ↦ β (Complex.exp (Complex.I * (θ : ℂ)))) := by
      let bP : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
        ⟨2 * Real.pi + 1, 2 * Real.pi + 2, by positivity, by linarith⟩
      rw [continuous_iff_continuousAt]; intro θ₀
      let k_int : ℤ := ⌊θ₀ / (2 * Real.pi)⌋
      let shift : ℝ := (k_int : ℝ) * (2 * Real.pi)
      have hk_mem : θ₀ - shift ∈ Set.Ioo (-(2 * Real.pi)) (2 * Real.pi) := by
        have h2pi : 0 < 2 * Real.pi := by positivity
        have hfl := (le_div_iff₀ h2pi).mp (Int.floor_le (θ₀ / (2 * Real.pi)))
        have hlt := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (θ₀ / (2 * Real.pi)))
        exact ⟨by linarith, by linarith⟩
      have hper (θ : ℝ) : β (Complex.exp (Complex.I * (θ : ℂ))) =
          β (Complex.exp (Complex.I * ((θ - shift : ℝ) : ℂ))) := by
        congr 1; rw [Complex.ofReal_sub, mul_sub, sub_eq_add_neg, Complex.exp_add,
          show -(Complex.I * (shift : ℂ)) =
            ((-k_int : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by dsimp [shift]; push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I, mul_one]
      refine ((innerAlong (bumpSchwartz bP)
        (bumpMulSchwartz bP ((contDiff_const (c := Complex.I)).mul hproj_cd).cexp)).comp
        (continuous_id.sub (continuous_const (y := shift)))).continuousAt.congr ?_
      filter_upwards [(isOpen_Ioo.preimage
        (continuous_id.sub (continuous_const (y := shift)))).mem_nhds hk_mem] with θ hθ
      have hθ' : θ - shift ∈ Set.Ioo (-(2 * Real.pi)) (2 * Real.pi) := hθ
      have hmem : (θ - shift) • v₀ ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * Real.pi + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, hv₀_norm,
          mul_one]
        linarith [abs_lt.mpr hθ']
      have hb1 : bP ((θ - shift) • v₀) = 1 := bP.one_of_mem_closedBall hmem
      have hv0 : ((θ - shift) • v₀) 0 = θ - shift := by simp [v₀]
      dsimp only [Function.comp_apply, Pi.sub_apply, id_eq]
      rw [hper θ, hinner_B, B.apply_symm_apply]
      simp [bumpSchwartz_apply, bumpMulSchwartz_apply, tensorVec_apply, hb1, hv0,
        inner_smul_right, e.orthonormal.1]
    have hβ0 : β 0 = 0 := by
      have hcz : constDist (n := n) (0 : H) = 0 := by ext φ; simp
      have ht0 : tConst 0 = 0 := constDist_injective
        (by rw [← htConst, hcz, t_zero_dist e h_ortho])
      simp [β, zero_smul ℂ (e 0), ht0]
    have hβ_cont : Continuous β :=
      beta_continuous_of_real_circle hβ0 hβ_mul hβ_real_cont hβ_circle_cont
    obtain ⟨α, k_exp, hα_re, hk_exp, hβ_form⟩ :=
      Complex.eq_unit_pow_mul_norm_cpow_of_continuous_mul_injective hβ_cont hβ_inj hβ_mul
    have hβ_pos_real (r : ℝ) (hr : 0 < r) : β (r : ℂ) = (r : ℂ) ^ α := by
      have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      rw [hβ_form (r : ℂ), ite_eq_right_iff.mpr fun h ↦ absurd h hne, Complex.norm_real,
        Real.norm_of_nonneg hr.le, div_self hne, one_zpow, one_mul]
    have hα_im : α.im = 0 := by
      by_contra him
      let s : ℝ := Real.pi / (2 * |α.im|)
      let r : ℝ := Real.exp (s / 2)
      have hrr : ((r : ℂ) * (r : ℂ)) = ((Real.exp s : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, add_halves]
      have his := hβ_inner (r • e 0) (r • e 0)
      have hlhs_im : (inner ℂ (tConst (r • e 0)) (tConst (r • e 0))).im = 0 :=
        Complex.conj_eq_iff_im.mp (inner_conj_symm _ _)
      have h_inner_r : inner ℂ (r • e 0) (r • e 0) = ((Real.exp s : ℝ) : ℂ) := by
        rw [← Complex.coe_smul, inner_smul_left, inner_smul_right, inner_basis_self, mul_one,
          Complex.conj_ofReal, hrr]
      rw [h_inner_r, hβ_pos_real (Real.exp s) (Real.exp_pos s),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos s).ne'),
        ← Complex.ofReal_log (Real.exp_nonneg s), Real.log_exp] at his
      have hrhs_im := congrArg Complex.im his
      rw [hlhs_im, Complex.exp_im, show ((s : ℂ) * α).im = s * α.im by simp] at hrhs_im
      have hsin_ne : Real.sin (s * α.im) ≠ 0 := by
        rcases lt_or_gt_of_ne him with hneg | hpos
        · rw [show s * α.im = -(Real.pi / 2) by dsimp [s]; rw [abs_of_neg hneg]; field_simp,
            Real.sin_neg, Real.sin_pi_div_two]; norm_num
        · rw [show s * α.im = Real.pi / 2 by dsimp [s]; rw [abs_of_pos hpos]; field_simp,
            Real.sin_pi_div_two]; norm_num
      exact mul_ne_zero (Real.exp_pos _).ne' hsin_ne hrhs_im
    have hα_real : α = (α.re : ℂ) := Complex.ext rfl hα_im
    have hα_eq_one : α = 1 := by
      let b₀ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
        ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
      have hb₀_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ b₀ x) :=
        b₀.continuous.integrable_of_hasCompactSupport b₀.hasCompactSupport
      have hb₀_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), b₀ x :=
        MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero b₀.continuous hb₀_int
          (fun _ ↦ b₀.nonneg) (x := 0) (by
            rw [b₀.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]; norm_num)
      let I₀ : ℝ := ∫ x : EuclideanSpace ℝ (Fin n), b₀ x
      let φ₁_re : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ I₀⁻¹ * b₀ x
      let φ₁' : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := (I₀⁻¹ : ℂ) • bumpSchwartz b₀
      have hφ₁'_eq (x : EuclideanSpace ℝ (Fin n)) : φ₁' x = (φ₁_re x : ℂ) := by
        simp [φ₁', φ₁_re, bumpSchwartz_apply, smul_eq_mul]
      have hφ₁'_int : ∫ x, φ₁' x = 1 := by
        have hEq : (φ₁' : EuclideanSpace ℝ (Fin n) → ℂ) = fun x ↦ (I₀⁻¹ : ℂ) * (b₀ x : ℂ) := by
          ext x; simp [φ₁', bumpSchwartz_apply, smul_eq_mul]
        have hint : ∫ x : EuclideanSpace ℝ (Fin n), (b₀ x : ℂ) = (I₀ : ℂ) :=
          Complex.ofRealCLM.integral_comp_comm hb₀_int
        rw [hEq, integral_const_mul, hint,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hb₀_pos.ne')]
      let x₀ : EuclideanSpace ℝ (Fin n) := (2 : ℝ) • v₀
      let φ₂' : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := φ₁'.compSubConstCLM ℂ x₀
      have hφ₂'_eq (x : EuclideanSpace ℝ (Fin n)) : φ₂' x = (φ₁_re (x - x₀) : ℂ) := hφ₁'_eq _
      have hφ₂'_int : ∫ x, φ₂' x = 1 := by
        change ∫ x, φ₁' (x - x₀) = 1; rw [integral_sub_right_eq_self, hφ₁'_int]
      have hdisj (x : EuclideanSpace ℝ (Fin n)) : φ₁_re x * φ₁_re (x - x₀) = 0 := by
        by_cases h1 : ‖x‖ < 1 / 2
        · have htri : ‖x₀‖ ≤ ‖x‖ + ‖x - x₀‖ := by
            simpa [sub_sub_cancel] using norm_sub_le x (x - x₀)
          have hnorm_x0 : ‖x₀‖ = 2 := by simp [x₀, norm_smul, hv₀_norm]
          have hb0 : b₀ (x - x₀) = 0 := Function.notMem_support.mp fun hmem ↦ by
            rw [b₀.support_eq, Metric.mem_ball, dist_zero_right] at hmem
            dsimp [b₀] at hmem; linarith
          simp [φ₁_re, hb0]
        · have hb0 : b₀ x = 0 := Function.notMem_support.mp fun hmem ↦ by
            rw [b₀.support_eq, Metric.mem_ball, dist_zero_right] at hmem; exact h1 hmem
          simp [φ₁_re, hb0]
      have hTF_eq (Φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
          T (tensorVec Φ (e 0)) = tensorVec (innerProj (e 0) (T (tensorVec Φ (e 0)))) (e 0) :=
        schwartz_eq_tensorVec_innerProj_of_isOrthoTo e fun l hl ↦ by
          rw [← hext]; exact h_ortho _ l (embedSchwartz_tensorVec_isOrthoTo e Φ hl)
      let g₁ := innerProj (e 0) (T (tensorVec φ₁' (e 0)))
      let g₂ := innerProj (e 0) (T (tensorVec φ₂' (e 0)))
      let g := innerProj (e 0) (T (tensorVec (φ₁' + φ₂') (e 0)))
      have hTF₁ : T (tensorVec φ₁' (e 0)) = tensorVec g₁ (e 0) := hTF_eq φ₁'
      have hTF₂ : T (tensorVec φ₂' (e 0)) = tensorVec g₂ (e 0) := hTF_eq φ₂'
      have hTF : T (tensorVec (φ₁' + φ₂') (e 0)) = tensorVec g (e 0) := hTF_eq (φ₁' + φ₂')
      have hβ_nonneg (r : ℝ) (hr : 0 ≤ r) : β (r : ℂ) = ((r ^ α.re : ℝ) : ℂ) := by
        rcases eq_or_lt_of_le hr with rfl | hrpos
        · simp [hβ_form 0, Real.zero_rpow hα_re.ne']
        · rw [hβ_pos_real r hrpos, hα_real, ← Complex.ofReal_cpow hrpos.le]
          simp
      have hnorm_g (Φ : EuclideanSpace ℝ (Fin n) → ℝ) (hΦ_nonneg : ∀ y, 0 ≤ Φ y)
          (Φ_sc : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (hΦ_eq : ∀ y, Φ_sc y = (Φ y : ℂ))
          (ξ : EuclideanSpace ℝ (Fin n)) :
          ‖innerProj (e 0) (T (tensorVec Φ_sc (e 0))) ξ‖ = (Φ (B ξ)) ^ α.re := by
        have hsq : ‖innerProj (e 0) (T (tensorVec Φ_sc (e 0))) ξ‖ ^ 2 =
            ((Φ (B ξ)) ^ α.re) ^ 2 := by
          have h1 : ((‖innerProj (e 0) (T (tensorVec Φ_sc (e 0))) ξ‖ ^ 2 : ℝ) : ℂ) =
              inner ℂ (T (tensorVec Φ_sc (e 0)) ξ) (T (tensorVec Φ_sc (e 0)) ξ) := by
            conv_rhs => rw [hTF_eq Φ_sc]
            rw [tensorVec_apply, inner_smul_left, inner_smul_right, inner_basis_self,
              mul_one, Complex.conj_mul', Complex.ofReal_pow]
          rw [hinner_B, tensorVec_apply, inner_smul_left, inner_smul_right, inner_basis_self,
            mul_one, hΦ_eq, Complex.conj_ofReal, ← Complex.ofReal_mul,
            hβ_nonneg _ (mul_self_nonneg _), ← sq, ← Real.rpow_natCast (Φ (B ξ)) 2,
            ← Real.rpow_mul (hΦ_nonneg (B ξ)),
            show ((2 : ℕ) : ℝ) * α.re = α.re * ((2 : ℕ) : ℝ) by ring,
            Real.rpow_mul (hΦ_nonneg (B ξ)), Real.rpow_natCast] at h1
          exact Complex.ofReal_injective h1
        exact (sq_eq_sq₀ (norm_nonneg _) (Real.rpow_nonneg (hΦ_nonneg (B ξ)) _)).mp hsq
      have hg_add (ξ : EuclideanSpace ℝ (Fin n)) : g ξ = g₁ ξ + g₂ ξ := by
        have hnonneg1 (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ φ₁_re y :=
          mul_nonneg (inv_nonneg.mpr hb₀_pos.le) b₀.nonneg
        have hn1 := hnorm_g φ₁_re hnonneg1 φ₁' hφ₁'_eq ξ
        have hn2 := hnorm_g (fun y ↦ φ₁_re (y - x₀)) (fun y ↦ hnonneg1 _) φ₂' hφ₂'_eq ξ
        have hn12 := hnorm_g (fun y ↦ φ₁_re y + φ₁_re (y - x₀))
          (fun y ↦ add_nonneg (hnonneg1 y) (hnonneg1 _)) (φ₁' + φ₂')
          (fun y ↦ by simp [hφ₁'_eq, hφ₂'_eq]) ξ
        have hin_k (Φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (g_sc : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
            (hTFk : T (tensorVec Φ (e 0)) = tensorVec g_sc (e 0))
            (hzero : Φ (B ξ) * ((φ₁' + φ₂') (B ξ) - Φ (B ξ)) = 0)
            (hnn : 0 ≤ (Φ (B ξ)).re) (hreal : (Φ (B ξ) : ℂ) = ((Φ (B ξ)).re : ℂ))
            (hn_eq : ‖g_sc ξ‖ = ((Φ (B ξ)).re) ^ α.re) :
            inner ℂ (g_sc ξ) (g ξ) = (‖g_sc ξ‖ ^ 2 : ℂ) := by
          have h1 : inner ℂ (g_sc ξ) (g ξ) =
              inner ℂ (T (tensorVec Φ (e 0)) ξ) (T (tensorVec (φ₁' + φ₂') (e 0)) ξ) := by
            rw [hTFk, hTF]
            simp [tensorVec_apply, inner_smul_left, inner_smul_right, e.orthonormal.1]
          have hmul_eq : starRingEnd ℂ (Φ (B ξ)) * (φ₁' + φ₂') (B ξ) =
              ((Φ (B ξ)).re * (Φ (B ξ)).re : ℂ) := by
            have h0 : Φ (B ξ) * (φ₁' + φ₂') (B ξ) = Φ (B ξ) * Φ (B ξ) := by
              linear_combination hzero
            rw [hreal] at h0 ⊢; simpa [Complex.conj_ofReal] using h0
          rw [h1, hinner_B, tensorVec_apply, tensorVec_apply, inner_smul_left, inner_smul_right,
            inner_basis_self, mul_one, hmul_eq, ← Complex.ofReal_mul,
            hβ_nonneg _ (mul_self_nonneg _), ← sq ((Φ (B ξ)).re),
            ← Real.rpow_natCast ((Φ (B ξ)).re) 2, ← Real.rpow_mul hnn,
            show ((2 : ℕ) : ℝ) * α.re = α.re * ((2 : ℕ) : ℝ) by ring,
            Real.rpow_mul hnn, Real.rpow_natCast, ← hn_eq, Complex.ofReal_pow]
        change g ξ = g₁ ξ + g₂ ξ
        rcases eq_or_lt_of_le (hnonneg1 (B ξ)) with h01 | hp1
        · have hg1_0 : g₁ ξ = 0 := norm_eq_zero.mp (by rw [hn1, ← h01, Real.zero_rpow hα_re.ne'])
          have hzero2 : φ₂' (B ξ) * ((φ₁' + φ₂') (B ξ) - φ₂' (B ξ)) = 0 := by
            simp only [add_apply, add_sub_cancel_right, hφ₁'_eq, hφ₂'_eq,
              ← Complex.ofReal_mul, mul_comm (φ₁_re (B ξ - x₀)), hdisj (B ξ), Complex.ofReal_zero]
          have hin2 := hin_k φ₂' g₂ hTF₂ hzero2
            (by rw [hφ₂'_eq, Complex.ofReal_re]; exact hnonneg1 _)
            (by simp [hφ₂'_eq]) (by rwa [hφ₂'_eq, Complex.ofReal_re])
          rw [hg1_0, zero_add]
          exact eq_of_norm_eq_inner_eq (by rw [hn12, hn2, ← h01, zero_add]) hin2
        · have h02 : φ₁_re (B ξ - x₀) = 0 := (mul_eq_zero.mp (hdisj (B ξ))).resolve_left hp1.ne'
          have hg2_0 : g₂ ξ = 0 := norm_eq_zero.mp (by rw [hn2, h02, Real.zero_rpow hα_re.ne'])
          have hzero1 : φ₁' (B ξ) * ((φ₁' + φ₂') (B ξ) - φ₁' (B ξ)) = 0 := by
            simp only [add_apply, add_sub_cancel_left, hφ₁'_eq, hφ₂'_eq,
              ← Complex.ofReal_mul, hdisj (B ξ), Complex.ofReal_zero]
          have hin1 := hin_k φ₁' g₁ hTF₁ hzero1
            (by rw [hφ₁'_eq, Complex.ofReal_re]; exact hnonneg1 _)
            (by simp [hφ₁'_eq]) (by rwa [hφ₁'_eq, Complex.ofReal_re])
          rw [hg2_0, add_zero]
          exact eq_of_norm_eq_inner_eq (by rw [hn12, hn1, h02, add_zero]) hin1
      have hconv_prod (Φ₁ Φ₂ G₁ G₂ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
          (hT1 : T (tensorVec Φ₁ (e 0)) = tensorVec G₁ (e 0))
          (hT2 : T (tensorVec Φ₂ (e 0)) = tensorVec G₂ (e 0)) :
          tConst ((starRingEnd ℂ (∫ x, Φ₁ x) * ∫ y, Φ₂ y) • e 0) =
            (starRingEnd ℂ (∫ x, G₁ x) * ∫ y, G₂ y) • e 0 := by
        apply constDist_injective (n := n)
        have hL := congrArg T' (distTripleConv_constDist_tensorVec (e 0) (e 0) (e 0) Φ₁ Φ₂)
        rw [inner_basis_self, one_mul] at hL
        rw [hconv, h_ek 0, hT1, hT2, htConst,
          distTripleConv_constDist_tensorVec (e 0) (e 0) (e 0) G₁ G₂,
          inner_basis_self, one_mul] at hL
        exact hL.symm
      have hc11 := hconv_prod φ₁' φ₁' g₁ g₁ hTF₁ hTF₁
      rw [hφ₁'_int, map_one, one_mul, one_smul, ht_ek 0] at hc11
      have hc1_sq : starRingEnd ℂ (∫ x, g₁ x) * ∫ x, g₁ x = 1 := by
        simpa [inner_smul_right, e.orthonormal.1] using congrArg (inner ℂ (e 0)) hc11.symm
      have hc12 := hconv_prod φ₁' φ₂' g₁ g₂ hTF₁ hTF₂
      rw [hφ₁'_int, hφ₂'_int, map_one, one_mul, one_smul, ht_ek 0] at hc12
      have hc12_eq : starRingEnd ℂ (∫ x, g₁ x) * ∫ x, g₂ x = 1 := by
        simpa [inner_smul_right, e.orthonormal.1] using congrArg (inner ℂ (e 0)) hc12.symm
      have hg_int_eq : ∫ x, g₂ x = ∫ x, g₁ x := by
        have hmul_c := congrArg (fun z : ℂ ↦ (∫ x, g₁ x) * z) hc12_eq
        rwa [← mul_assoc, mul_comm (∫ x, g₁ x) (starRingEnd ℂ (∫ x, g₁ x)), hc1_sq, one_mul,
          mul_one] at hmul_c
      have hc_add := hconv_prod (φ₁' + φ₂') (φ₁' + φ₂') g g hTF hTF
      have hsum_int : ∫ x, (φ₁' + φ₂') x = 2 := by
        rw [show (∫ x, (φ₁' + φ₂') x) = ∫ x, (φ₁' x + φ₂' x) from rfl,
          integral_add φ₁'.integrable φ₂'.integrable, hφ₁'_int, hφ₂'_int]; norm_num
      have hg_sum_int : ∫ x, g x = 2 * ∫ x, g₁ x := by
        have hEq : (g : EuclideanSpace ℝ (Fin n) → ℂ) = fun x ↦ g₁ x + g₂ x := funext hg_add
        rw [hEq, integral_add g₁.integrable g₂.integrable, hg_int_eq]; ring
      rw [hsum_int, show starRingEnd ℂ (2 : ℂ) * (2 : ℂ) = 4 by rw [map_ofNat]; norm_num,
        hg_sum_int] at hc_add
      have h4_eq := congrArg (inner ℂ (e 0)) hc_add
      simp only [inner_smul_right, inner_basis_self, mul_one] at h4_eq
      change β 4 = starRingEnd ℂ (2 * ∫ x, g₁ x) * (2 * ∫ x, g₁ x) at h4_eq
      have hrhs4 : starRingEnd ℂ (2 * ∫ x, g₁ x) * (2 * ∫ x, g₁ x) = 4 := by
        rw [map_mul, map_ofNat, mul_mul_mul_comm, show (2 : ℂ) * 2 = 4 by norm_num, hc1_sq,
          mul_one]
      rw [hrhs4, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, hβ_nonneg 4 (by norm_num)] at h4_eq
      have hre1 : α.re = 1 := (Real.rpow_right_inj (x := 4) (by norm_num) (by norm_num)).mp
        (by rw [Real.rpow_one]; exact Complex.ofReal_injective h4_eq)
      rw [hα_real, hre1, Complex.ofReal_one]
    refine ⟨B, ?_⟩
    rcases hk_exp with hk1 | hkm1
    · left; intro f g ξ; rw [hinner_B f g ξ, hβ_form, hk1, hα_eq_one]
      by_cases hc : inner ℂ (g (B ξ)) (f (B ξ)) = 0
      · simp [hc]
      · simp [hc, Complex.cpow_one, div_mul_cancel₀ _
          (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc))]
    · right; intro f g ξ; rw [hinner_B f g ξ, hβ_form, hkm1, hα_eq_one]
      by_cases hc : inner ℂ (g (B ξ)) (f (B ξ)) = 0
      · simp [hc, ← inner_conj_symm]
      · simp only [hc, ↓reduceIte, zpow_neg, zpow_one, inv_div, Complex.cpow_one]
        calc ((‖inner ℂ (g (B ξ)) (f (B ξ))‖ : ℂ) / inner ℂ (g (B ξ)) (f (B ξ))) *
              (‖inner ℂ (g (B ξ)) (f (B ξ))‖ : ℂ)
            = ((‖inner ℂ (g (B ξ)) (f (B ξ))‖ ^ 2 : ℝ) : ℂ) / inner ℂ (g (B ξ)) (f (B ξ)) := by
              push_cast; ring
          _ = (starRingEnd ℂ (inner ℂ (g (B ξ)) (f (B ξ))) * inner ℂ (g (B ξ)) (f (B ξ))) /
              inner ℂ (g (B ξ)) (f (B ξ)) := by rw [Complex.conj_mul', Complex.ofReal_pow]
          _ = starRingEnd ℂ (inner ℂ (g (B ξ)) (f (B ξ))) := mul_div_cancel_right₀ _ hc
          _ = inner ℂ (f (B ξ)) (g (B ξ)) := inner_conj_symm _ _

end Steps7To9

/-! ### Dilated Vector-Valued Gaussian (`L1345`) -/

section DilatedGaussian

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Scaled vector-valued Gaussian `g_v^ε(x) = ε^{-n} e^{-π |x/ε|^2} v` (`L1345`). -/
noncomputable def dilatedGaussianVec (ε : ℝ) (hε : 0 < ε) (v : H) :
    𝓢(EuclideanSpace ℝ (Fin n), H) :=
  ((ε⁻¹ ^ n : ℝ) : ℂ) • tensorVec
    (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) (b := ((Real.pi / ε ^ 2 : ℝ) : ℂ))
      (by rw [Complex.ofReal_re]; exact div_pos Real.pi_pos (sq_pos_of_pos hε))) v

/-- Definitional unfolding of `dilatedGaussianVec`. -/
theorem dilatedGaussianVec_def (ε : ℝ) (hε : 0 < ε) (v : H) :
    dilatedGaussianVec (n := n) ε hε v = ((ε⁻¹ ^ n : ℝ) : ℂ) • tensorVec
      (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) (b := ((Real.pi / ε ^ 2 : ℝ) : ℂ))
        (by rw [Complex.ofReal_re]; exact div_pos Real.pi_pos (sq_pos_of_pos hε))) v := by rfl

/-- Pointwise evaluation of `dilatedGaussianVec`. -/
@[simp]
theorem dilatedGaussianVec_apply (ε : ℝ) (hε : 0 < ε) (v : H) (x : EuclideanSpace ℝ (Fin n)) :
    dilatedGaussianVec (n := n) ε hε v x =
      (((ε⁻¹ ^ n : ℝ) : ℂ) * Complex.exp (-((Real.pi : ℂ) * (‖ε⁻¹ • x‖ ^ 2 : ℂ)))) • v := by
  rw [dilatedGaussianVec_def, smul_apply, tensorVec_apply, SchwartzMap.gaussian_apply, smul_smul,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
  have hε0 : ε ≠ 0 := hε.ne'
  refine congrArg (fun z ↦ (((ε⁻¹ ^ n : ℝ) : ℂ) * Complex.exp z) • v) ?_
  push_cast; field_simp

/-- Fourier transform of `dilatedGaussianVec ε hε v` equals `x ↦ exp (-π ‖ε • x‖^2) • v`. -/
theorem fourier_dilatedGaussianVec [CompleteSpace H] (ε : ℝ) (hε : 0 < ε) (v : H)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (dilatedGaussianVec (n := n) ε hε v) ξ =
      Complex.exp (-((Real.pi : ℂ) * (‖ε • ξ‖ ^ 2 : ℂ))) • v := by
  let g := SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n))
    (b := ((Real.pi / ε ^ 2 : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; exact div_pos Real.pi_pos (sq_pos_of_pos hε))
  have hg_fourier : 𝓕 g ξ = ((ε ^ n : ℝ) : ℂ) *
      Complex.exp (-((Real.pi : ℂ) * (‖ε • ξ‖ ^ 2 : ℂ))) := by
    conv_lhs => rw [← neg_neg ξ, ← SchwartzMap.fourierInv_apply_eq_fourier_neg]
    rw [SchwartzMap.fourierInv_gaussian, norm_neg]
    have hpi := Real.pi_ne_zero; have hε0 := hε.ne'
    have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) / 2 : ℂ) = (n : ℂ) / 2 := by simp
    have hbase : (Real.pi : ℂ) / ((Real.pi / ε ^ 2 : ℝ) : ℂ) = ((ε ^ 2 : ℝ) : ℂ) := by
      push_cast; field_simp
    have hpow : (((ε ^ 2 : ℝ) : ℂ)) ^ ((n : ℂ) / 2) = ((ε ^ n : ℝ) : ℂ) := by
      rw [show (n : ℂ) / 2 = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (sq_nonneg ε), Real.rpow_div_two_eq_sqrt n (sq_nonneg ε),
        Real.sqrt_sq hε.le, Real.rpow_natCast]
    have hexp : -(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / ((Real.pi / ε ^ 2 : ℝ) : ℂ) =
        -((Real.pi : ℂ) * (‖ε • ξ‖ ^ 2 : ℂ)) := by
      rw [norm_smul, Real.norm_of_nonneg hε.le]; push_cast; field_simp
    rw [hfin, hbase, hpow, hexp]
  have hten : 𝓕 (tensorVec g v) ξ = 𝓕 g ξ • v := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.fourierChar (-inner ℝ x ξ) •
        tensorVec g v x) = fun x ↦ (Real.fourierChar (-inner ℝ x ξ) • g x) • v := by
      ext x; simp [tensorVec_apply, Circle.smul_def, smul_smul]
    rw [heq, integral_smul_const, SchwartzMap.fourier_coe, Real.fourier_eq]
  rw [dilatedGaussianVec_def, FourierTransform.fourier_smul, smul_apply, hten, hg_fourier,
    smul_smul, ← mul_assoc, ← Complex.ofReal_mul, ← mul_pow, inv_mul_cancel₀ hε.ne', one_pow,
    Complex.ofReal_one, one_mul]

/-- The unscaled unit Gaussian `dilatedGaussianVec 1 zero_lt_one v` is Fourier-invariant. -/
theorem fourier_dilatedGaussianVec_one [CompleteSpace H] (v : H) :
    𝓕 (dilatedGaussianVec (n := n) 1 zero_lt_one v) =
      dilatedGaussianVec (n := n) 1 zero_lt_one v := by
  ext ξ; rw [fourier_dilatedGaussianVec, dilatedGaussianVec_apply]; simp

/-- Total integral of `dilatedGaussianVec ε hε v` equals `v`. -/
theorem integral_dilatedGaussianVec [CompleteSpace H] (ε : ℝ) (hε : 0 < ε) (v : H) :
    ∫ x : EuclideanSpace ℝ (Fin n), dilatedGaussianVec (n := n) ε hε v x = v := by
  have h0 := fourier_dilatedGaussianVec (n := n) ε hε v 0
  simp only [smul_zero, norm_zero, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, neg_zero, Complex.exp_zero, one_smul] at h0
  simpa [SchwartzMap.fourier_coe, Real.fourier_eq] using h0

end DilatedGaussian

end Papers.arxiv_2610_36957
