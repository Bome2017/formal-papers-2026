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

public import Mathlib.Topology.Algebra.Module.Determinant
public import Papers.arxiv_2610_36957.TemperedScalarConv

import PaperLib.Analysis.Complex.MultiplicativeCharacter
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Papers.arxiv_2610_36957.CitedAleskerCore
import Papers.arxiv_2610_36957.CitedAleskerLemmas
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Classical Alesker–Artstein-Avidan–Milman Scalar Fourier Characterizations

This module proves the two Alesker–Artstein-Avidan–Milman scalar characterization theorems cited
in the introduction of `Fourier_Char.tex` (`arXiv:2610.36957v1`)
completely from first principles under standard Lean axioms, building on `TemperedScalarConv.lean`,
`CitedAleskerLemmas.lean`, and `CitedAleskerCore.lean` (while Jaming's `L¹(ℝⁿ) → C₀(ℝⁿ)` theorem
lives in `CitedJaming.lean`):

1. **Alesker–Artstein-Avidan–Milman convolution-and-product automorphism theorem** (`th_1_2`): for
   `n ≥ 1`, every bijection `U : 𝓢(ℝⁿ, ℂ) → 𝓢(ℝⁿ, ℂ)` admitting a bijective extension
   `U' : 𝓢'(ℝⁿ, ℂ) → 𝓢'(ℝⁿ, ℂ)` that preserves both convolution and pointwise multiplication with
   Schwartz functions has the form `U f = f ∘ B` or `U f = conj ∘ f ∘ B` for a continuous linear
   equivalence `B` with `|det B| = 1`.
2. **Alesker–Artstein-Avidan–Milman Fourier characterization theorem** (`th_alesker`): for `n ≥ 1`,
   every bijection `T : 𝓢(ℝⁿ, ℂ) → 𝓢(ℝⁿ, ℂ)` admitting a bijective extension
   `T' : 𝓢'(ℝⁿ, ℂ) → 𝓢'(ℝⁿ, ℂ)` that exchanges convolution and pointwise multiplication has the
   form `T f = 𝓕(f ∘ B)` or `T f = conj(𝓕(f ∘ B))` for some `B` with `|det B| = 1`.

## Main declarations

* `Papers.arxiv_2610_36957.th_1_2`: convolution-and-product preserving bijection characterization.
* `Papers.arxiv_2610_36957.th_alesker`: Fourier transform characterization on `𝓢(ℝⁿ, ℂ)`.

## Source correspondence

* `Fourier_Char.tex` (arXiv:2610.36957v1):
  Section 1, `th: alesker` (`L53-60`) and `th: 1.2` (`L62-68`); `th: jaming` (`L75-85`) is proved
  in `CitedJaming.lean`.

## Formalization Notes

* `th: alesker` and `th: 1.2` require `[NeZero n]` (`n ≥ 1`); at `n = 0` they fail via
  `Complex.conjNormMulChar` (witnessed in `ErrataWitnessesExtra.lean`).
-/

public section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2610_36957

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

section AleskerCharacterization

/-- **Characterization of convolution-and-product preserving automorphisms**: for `n ≥ 1`, every
bijection `U : 𝓢(ℝⁿ, ℂ) → 𝓢(ℝⁿ, ℂ)` admitting a bijective extension
`U' : 𝓢'(ℝⁿ, ℂ) → 𝓢'(ℝⁿ, ℂ)` intertwining `temperedConv` and `TemperedDistribution.smulLeftCLM`
has the form `U f = f ∘ B` or `U f = conj ∘ f ∘ B` for a continuous linear equivalence `B` with
`|det B| = 1`. -/
theorem th_1_2 {n : ℕ} [NeZero n]
    (U : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (U' : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) → 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
    (hU : Function.Bijective U) (hU' : Function.Bijective U')
    (hext : ∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      U' (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) = (U f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)))
    (hconv : ∀ (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
      U' (temperedConv f g) = temperedConv (U' f) (U g))
    (hmul : ∀ (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
      U' (TemperedDistribution.smulLeftCLM ℂ g f) =
        TemperedDistribution.smulLeftCLM ℂ (U g) (U' f)) :
    ∃ B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      |(B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det| = 1 ∧
      ((∀ (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)),
          U f x = f (B x)) ∨
        (∀ (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)),
          U f x = starRingEnd ℂ (f (B x)))) := by
  let eU : 𝓢(Euc n, ℂ) ≃ 𝓢(Euc n, ℂ) := Equiv.ofBijective U hU
  let eU' : 𝓢'(Euc n, ℂ) ≃ 𝓢'(Euc n, ℂ) := Equiv.ofBijective U' hU'
  let V : 𝓢(Euc n, ℂ) → 𝓢(Euc n, ℂ) := eU.symm
  let V' : 𝓢'(Euc n, ℂ) → 𝓢'(Euc n, ℂ) := eU'.symm
  have hUV : ∀ f, U (V f) = f := eU.apply_symm_apply
  have hVU : ∀ f, V (U f) = f := eU.symm_apply_apply
  have hU'V' : ∀ u, U' (V' u) = u := eU'.apply_symm_apply
  have hV'U' : ∀ u, V' (U' u) = u := eU'.symm_apply_apply
  obtain ⟨hU'_one, vU, βU, hvU_delta, hU_eval, hβU_mul, hβU_diff⟩ :=
    th12_core_step U U' hU hU' hext hconv hmul
  obtain ⟨_, vV, βV, hvV_delta, hV_eval, _, hβV_diff⟩ :=
    th12_core_step V V' eU.symm.bijective eU'.symm.bijective
      (fun f ↦ hU'.injective (by rw [hU'V', hext, hUV]))
      (fun f g ↦ hU'.injective (by rw [hU'V', hconv, hU'V', hUV]))
      (fun f g ↦ hU'.injective (by rw [hU'V', hmul, hU'V', hUV]))
  have hvVU : ∀ x : Euc n, vV (vU x) = x := fun x ↦
    delta_injective (by rw [← hvV_delta, ← hvU_delta, hV'U'])
  have hvUV : ∀ y : Euc n, vU (vV y) = y := fun y ↦
    delta_injective (by rw [← hvU_delta, ← hvV_delta, hU'V'])
  let A : Euc n ≃L[ℝ] Euc n := ContinuousLinearEquiv.equivOfInverse vU vV hvVU hvUV
  let B : Euc n ≃L[ℝ] Euc n := A.symm
  have hU_comp : ∀ (f : 𝓢(Euc n, ℂ)) (y : Euc n), U f y = βU (f (B y)) := fun f y ↦ by
    conv_lhs => rw [(hvUV y).symm]
    exact hU_eval f (B y)
  have hV_comp : ∀ (f : 𝓢(Euc n, ℂ)) (x : Euc n), V f x = βV (f (A x)) := fun f x ↦ by
    conv_lhs => rw [(hvVU x).symm]
    exact hV_eval f (A x)
  have hpi : (0 : ℝ) < (Real.pi : ℂ).re := by simp [Real.pi_pos]
  let χ₀ : 𝓢(Euc n, ℂ) := SchwartzMap.gaussian hpi
  have hχ₀0 : χ₀ 0 = 1 := by simp [χ₀, SchwartzMap.gaussian_apply]
  have hβVU : ∀ z : ℂ, βV (βU z) = z := fun z ↦ by
    have h := congrArg (fun f : 𝓢(Euc n, ℂ) ↦ f 0) (hVU (z • χ₀))
    rw [hV_comp, map_zero, hU_comp, map_zero, smul_apply, hχ₀0, smul_eq_mul, mul_one] at h
    exact h
  have hβUV : ∀ w : ℂ, βU (βV w) = w := fun w ↦ by
    have h := congrArg (fun f : 𝓢(Euc n, ℂ) ↦ f 0) (hUV (w • χ₀))
    rw [hU_comp, map_zero, hV_comp, map_zero, smul_apply, hχ₀0, smul_eq_mul, mul_one] at h
    exact h
  have hβU_bij : Function.Bijective βU :=
    ⟨Function.LeftInverse.injective hβVU, Function.RightInverse.surjective hβUV⟩
  have hsymm_eq : ⇑(Equiv.ofBijective βU hβU_bij).symm = βV := by
    ext w; apply hβU_bij.injective
    rw [Equiv.ofBijective_apply_symm_apply βU hβU_bij w, hβUV]
  have hβU_cont : Continuous βU := by
    let e₀ : Euc n := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
    let b3 : ContDiffBump (0 : Euc n) := ⟨3, 4, by norm_num, by norm_num⟩
    have hcoord : ContDiff ℝ (⊤ : ℕ∞) (fun x : Euc n ↦ (x 0 : ℂ)) :=
      (Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞))).comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).contDiff (n := (⊤ : ℕ∞)))
    let g_lin3 : 𝓢(Euc n, ℂ) :=
      (HasCompactSupport.mul_right
        (b3.hasCompactSupport.comp_left Complex.ofReal_zero)).toSchwartzMap
        (((Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞))).comp b3.contDiff).mul hcoord)
    have hβ_real : ∀ t : ℝ, |t| ≤ 3 → βU (t : ℂ) = U g_lin3 (t • A e₀) := by
      intro t ht
      have hnorm : ‖t • e₀‖ ≤ 3 := by
        rw [norm_smul, show ‖e₀‖ = 1 by
          simp [e₀],
          mul_one, Real.norm_eq_abs]
        exact ht
      have hb : b3 (t • e₀) = 1 :=
        b3.one_of_mem_closedBall (by simpa [Metric.mem_closedBall] using hnorm)
      have hg : g_lin3 (t • e₀) = (t : ℂ) := by
        change (b3 (t • e₀) : ℂ) * ((t • e₀) 0 : ℂ) = (t : ℂ); simp [e₀, hb]
      have hA : B (t • A e₀) = t • e₀ := by
        rw [B.map_smul]; change t • A.symm (A e₀) = t • e₀; simp
      rw [← hg, ← hA, ← hU_comp]
    let b4 : ContDiffBump (0 : Euc n) := ⟨4, 5, by norm_num, by norm_num⟩
    let g_exp : 𝓢(Euc n, ℂ) :=
      (HasCompactSupport.mul_right
        (b4.hasCompactSupport.comp_left Complex.ofReal_zero)).toSchwartzMap
        (((Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞))).comp b4.contDiff).mul
          (Complex.contDiff_exp.comp (hcoord.mul (contDiff_const (c := Complex.I)))))
    have hβ_exp : ∀ θ : ℝ, |θ| ≤ 4 →
        βU (Complex.exp ((θ : ℂ) * Complex.I)) = U g_exp (θ • A e₀) := by
      intro θ hθ
      have hnorm : ‖θ • e₀‖ ≤ 4 := by
        rw [norm_smul, show ‖e₀‖ = 1 by
          simp [e₀],
          mul_one, Real.norm_eq_abs]
        exact hθ
      have hb : b4 (θ • e₀) = 1 :=
        b4.one_of_mem_closedBall (by simpa [Metric.mem_closedBall] using hnorm)
      have hg : g_exp (θ • e₀) = Complex.exp ((θ : ℂ) * Complex.I) := by
        change (b4 (θ • e₀) : ℂ) * Complex.exp (((θ • e₀) 0 : ℂ) * Complex.I) = _
        simp [e₀, hb]
      have hA : B (θ • A e₀) = θ • e₀ := by
        rw [B.map_smul]; change θ • A.symm (A e₀) = θ • e₀; simp
      rw [← hg, ← hA, ← hU_comp]
    have hβ0 : βU 0 = 0 := by
      have hU0 : U 0 = 0 := schwartz_coe_injective (by
        have h0 := hmul 0 (V 0); rw [map_zero, hUV 0] at h0
        have hU'0 : U' 0 = 0 := h0.trans (by
          ext φ
          rw [TemperedDistribution.smulLeftCLM_apply_apply,
            show SchwartzMap.smulLeftCLM ℂ (⇑(0 : 𝓢(Euc n, ℂ))) φ = 0 by
              ext x
              rw [SchwartzMap.smulLeftCLM_apply_apply
                (0 : 𝓢(Euc n, ℂ)).hasTemperateGrowth]
              simp,
            map_zero, zero_apply])
        change ((U 0 : 𝓢(Euc n, ℂ)) : 𝓢'(Euc n, ℂ)) = ((0 : 𝓢(Euc n, ℂ)) : 𝓢'(Euc n, ℂ))
        rw [← hext 0, map_zero, hU'0])
      have h := hU_comp 0 0; rw [B.map_zero, zero_apply, hU0, zero_apply] at h; exact h.symm
    have hcont0 : ContinuousAt βU 0 := by
      let M : ℝ := max 1 (SchwartzMap.seminorm ℝ 0 0 (U g_exp))
      have hbound : ∀ w : ℂ, ‖βU w‖ ≤ M * ‖βU (‖w‖ : ℂ)‖ := by
        intro w
        by_cases hw : w = 0
        · subst hw; simp [hβ0]
        · have hpol : w = (‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I) :=
            (Complex.norm_mul_exp_arg_mul_I w).symm
          have harg : |w.arg| ≤ 4 := (Complex.abs_arg_le_pi w).trans (le_of_lt Real.pi_lt_four)
          conv_lhs => rw [hpol, hβU_mul, hβ_exp w.arg harg]
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((SchwartzMap.norm_le_seminorm ℝ (U g_exp) _).trans (le_max_right _ _))
            (norm_nonneg _)
      rw [ContinuousAt, hβ0, tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
      have hcr : ContinuousAt (fun t : ℝ ↦ βU (t : ℂ)) 0 :=
        (((U g_lin3).continuous.comp (continuous_id.smul continuous_const)).continuousAt).congr
          (by filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 3)] with t ht
              exact (hβ_real t (le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq] using ht))).symm)
      have htend : Tendsto (fun w : ℂ ↦ ‖βU (‖w‖ : ℂ)‖) (𝓝 0) (𝓝 0) := by
        have hc1 : ContinuousAt (fun t : ℝ ↦ ‖βU (t : ℂ)‖) 0 :=
          continuous_norm.continuousAt.comp hcr
        have hc : ContinuousAt (fun w : ℂ ↦ ‖βU (‖w‖ : ℂ)‖) 0 :=
          hc1.comp_of_eq continuous_norm.continuousAt norm_zero
        have h0 : ‖βU ((‖(0 : ℂ)‖ : ℝ) : ℂ)‖ = 0 := by simp [hβ0]
        have ht := hc.tendsto
        rw [h0] at ht
        exact ht
      simpa using htend.const_mul M
    have hcont1 : ContinuousAt βU 1 := by
      have hslit : (1 : ℂ) ∈ Complex.slitPlane := Complex.one_mem_slitPlane
      have hev : βU =ᶠ[𝓝 (1 : ℂ)]
          fun w : ℂ ↦ U g_lin3 (‖w‖ • A e₀) * U g_exp (w.arg • A e₀) := by
        filter_upwards [Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1)] with w hw
        have hnorm : |‖w‖| ≤ 3 := by
          rw [abs_of_nonneg (norm_nonneg w)]
          have : ‖w - 1‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
          linarith [norm_sub_norm_le w 1, norm_one (α := ℂ)]
        have harg : |w.arg| ≤ 4 := (Complex.abs_arg_le_pi w).trans (le_of_lt Real.pi_lt_four)
        have hpol : w = (‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I) :=
          (Complex.norm_mul_exp_arg_mul_I w).symm
        conv_lhs => rw [hpol, hβU_mul, hβ_real ‖w‖ hnorm, hβ_exp w.arg harg]
      have hc1 : ContinuousAt (fun w : ℂ ↦ U g_lin3 (‖w‖ • A e₀)) 1 :=
        (((U g_lin3).continuous.comp (continuous_id.smul continuous_const)).comp
          continuous_norm).continuousAt
      have hc2 : ContinuousAt (fun w : ℂ ↦ U g_exp (w.arg • A e₀)) 1 :=
        ((U g_exp).continuous.comp (continuous_id.smul continuous_const)).continuousAt.comp
          (Complex.continuousAt_arg hslit)
      exact (hc1.mul hc2).congr hev.symm
    rw [continuous_iff_continuousAt]; intro z
    by_cases hz : z = 0
    · exact hz ▸ hcont0
    · have heq : βU = fun w : ℂ ↦ βU z * βU (z⁻¹ * w) := by
        ext w; rw [← hβU_mul, mul_inv_cancel_left₀ hz]
      rw [heq]; refine continuousAt_const.mul ?_
      have hz1 : z⁻¹ * z = 1 := inv_mul_cancel₀ hz
      exact ContinuousAt.comp (hz1 ▸ hcont1) (continuous_const.mul continuous_id).continuousAt
  have hβ_cases : βU = id ∨ βU = starRingEnd ℂ :=
    Complex.eq_id_or_conj_of_continuous_mul_bijective_differentiableAt_zero
      hβU_cont hβU_bij hβU_mul hβU_diff (by rwa [hsymm_eq])
  have hdet_B : |(B : Euc n →L[ℝ] Euc n).det| = 1 := by
    let oneDist : 𝓢'(Euc n, ℂ) := (volume : Measure (Euc n)).toTemperedDistribution
    have hint_χ₀ : ∫ u : Euc n, χ₀ u = 1 := by
      simpa [χ₀, SchwartzMap.gaussian_apply] using
        (GaussianFourier.integral_cexp_neg_mul_sq_norm (V := Euc n) hpi).trans (by
          rw [div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), Complex.one_cpow])
    have hUχ₀ : ∀ y : Euc n, U χ₀ y = χ₀ (B y) := by
      intro y; rw [hU_comp]
      rcases hβ_cases with h | h <;> rw [h]
      · rfl
      · have hreal : χ₀ (B y) = ((Real.exp (-Real.pi * ‖B y‖ ^ 2) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp]; simp [χ₀, SchwartzMap.gaussian_apply]
        rw [hreal, Complex.conj_ofReal]
    have hconv_eq := hconv oneDist χ₀
    rw [temperedConv_oneDist, hint_χ₀, one_smul, hU'_one, temperedConv_oneDist] at hconv_eq
    have hev := congrArg (fun u : 𝓢'(Euc n, ℂ) ↦ u χ₀) hconv_eq
    simp only [MeasureTheory.Measure.toTemperedDistribution_apply, smul_apply, hint_χ₀] at hev
    rw [smul_eq_mul, mul_one] at hev
    have hFour0 : (∫ y : Euc n, U χ₀ y) = 𝓕 ((χ₀ : Euc n → ℂ) ∘ B) 0 := by
      rw [Real.fourier_eq]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp [hUχ₀ y])
    rw [hFour0, ContinuousLinearEquiv.fourier_comp B (χ₀ : Euc n → ℂ) 0, map_zero] at hev
    have h𝓕χ₀0 : 𝓕 (χ₀ : Euc n → ℂ) 0 = 1 := by
      rw [Real.fourier_eq]
      exact (show (∫ y : Euc n, 𝐞 (-⟪y, (0 : Euc n)⟫) • χ₀ y) = ∫ y : Euc n, χ₀ y by simp).trans
        hint_χ₀
    rw [h𝓕χ₀0, Complex.real_smul, mul_one] at hev
    change |LinearMap.det (B : Euc n →ₗ[ℝ] Euc n)| = 1
    exact inv_eq_one.mp (Complex.ofReal_injective (by simpa using hev.symm))
  refine ⟨B, hdet_B, ?_⟩
  rcases hβ_cases with h | h
  · exact Or.inl fun f x ↦ by rw [hU_comp, h]; rfl
  · exact Or.inr fun f x ↦ by rw [hU_comp, h]

/-- **Characterization of the Fourier transform on `𝓢(ℝⁿ, ℂ)`**: for `n ≥ 1`, every bijection
`T : 𝓢(ℝⁿ, ℂ) → 𝓢(ℝⁿ, ℂ)` admitting a bijective extension `T' : 𝓢'(ℝⁿ, ℂ) → 𝓢'(ℝⁿ, ℂ)` that
exchanges `temperedConv` and `TemperedDistribution.smulLeftCLM` has the form
`T f ξ = 𝓕 (f ∘ B) ξ` or `T f ξ = conj (𝓕 (f ∘ B) ξ)` for a continuous linear equivalence `B` with
`|det B| = 1`. -/
theorem th_alesker {n : ℕ} [NeZero n]
    (T : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (T' : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) → 𝓢'(EuclideanSpace ℝ (Fin n), ℂ))
    (hT : Function.Bijective T) (hT' : Function.Bijective T')
    (hext : ∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      T' (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) = (T f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)))
    (hconv_mul : ∀ (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
      T' (temperedConv f g) = TemperedDistribution.smulLeftCLM ℂ (T g) (T' f))
    (hmul_conv : ∀ (f : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
      T' (TemperedDistribution.smulLeftCLM ℂ g f) = temperedConv (T' f) (T g)) :
    ∃ B : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      |(B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det| = 1 ∧
      ((∀ (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (ξ : EuclideanSpace ℝ (Fin n)),
          T f ξ = 𝓕 (fun x ↦ f (B x)) ξ) ∨
        (∀ (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (ξ : EuclideanSpace ℝ (Fin n)),
          T f ξ = starRingEnd ℂ (𝓕 (fun x ↦ f (B x)) ξ))) := by
  let eFInv : 𝓢(Euc n, ℂ) ≃ 𝓢(Euc n, ℂ) :=
    ⟨fun f ↦ 𝓕⁻ f, fun f ↦ 𝓕 f, FourierTransform.fourier_fourierInv_eq,
      FourierTransform.fourierInv_fourier_eq⟩
  let eFInv' : 𝓢'(Euc n, ℂ) ≃ 𝓢'(Euc n, ℂ) :=
    ⟨fun u ↦ 𝓕⁻ u, fun u ↦ 𝓕 u, FourierTransform.fourier_fourierInv_eq,
      FourierTransform.fourierInv_fourier_eq⟩
  let U : 𝓢(Euc n, ℂ) → 𝓢(Euc n, ℂ) := fun f ↦ T (eFInv f)
  let U' : 𝓢'(Euc n, ℂ) → 𝓢'(Euc n, ℂ) := fun u ↦ T' (eFInv' u)
  obtain ⟨A, hdet_A, hU_cases⟩ := th_1_2 U U' (hT.comp eFInv.bijective) (hT'.comp eFInv'.bijective)
    (fun f ↦ by
      dsimp [U, U', eFInv, eFInv']
      rw [TemperedDistribution.fourierInv_toTemperedDistributionCLM_eq, hext])
    (fun f g ↦ by dsimp [U, U', eFInv, eFInv']; rw [fourierInv_temperedConv, hmul_conv])
    (fun f g ↦ by dsimp [U, U', eFInv, eFInv']; rw [fourierInv_smulLeftCLM_tempered, hconv_mul])
  let adjA : Euc n →L[ℝ] Euc n := ContinuousLinearMap.adjoint (A : Euc n →L[ℝ] Euc n)
  let adjAsymm : Euc n →L[ℝ] Euc n := ContinuousLinearMap.adjoint (A.symm : Euc n →L[ℝ] Euc n)
  have hadj_left : Function.LeftInverse adjAsymm adjA := fun x ↦ by
    change (adjAsymm.comp adjA) x = x
    rw [← ContinuousLinearMap.adjoint_comp, A.coe_comp_coe_symm, ContinuousLinearMap.adjoint_id]
    rfl
  have hadj_right : Function.RightInverse adjAsymm adjA := fun x ↦ by
    change (adjA.comp adjAsymm) x = x
    rw [← ContinuousLinearMap.adjoint_comp, A.coe_symm_comp_coe, ContinuousLinearMap.adjoint_id]
    rfl
  let B : Euc n ≃L[ℝ] Euc n :=
    ContinuousLinearEquiv.equivOfInverse adjAsymm adjA hadj_right hadj_left
  have hdet_B : |(B : Euc n →L[ℝ] Euc n).det| = 1 := by
    have hadj_eq : ((B : Euc n →L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n) =
        LinearMap.adjoint ((A.symm : Euc n →L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n) :=
      (LinearMap.eq_adjoint_iff _ _).mpr fun x y ↦
        ContinuousLinearMap.adjoint_inner_left (A.symm : Euc n →L[ℝ] Euc n) y x
    have hadj_det : (B : Euc n →L[ℝ] Euc n).det = (A.symm : Euc n →L[ℝ] Euc n).det := by
      change ((B : Euc n →L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n).det =
        ((A.symm : Euc n →L[ℝ] Euc n) : Euc n →ₗ[ℝ] Euc n).det
      rw [hadj_eq, LinearMap.det_adjoint, star_trivial]
    rw [hadj_det, ContinuousLinearEquiv.det_coe_symm, abs_inv, hdet_A, inv_one]
  have hFour_comp : ∀ (f : 𝓢(Euc n, ℂ)) (ξ : Euc n), 𝓕 (fun x ↦ f (B x)) ξ = 𝓕 f (A ξ) := by
    intro f ξ
    have hc := ContinuousLinearEquiv.fourier_comp B (f : Euc n → ℂ) ξ
    have hdet' : |B.toLinearEquiv.toLinearMap.det| = 1 := hdet_B
    have hadj_adj : ContinuousLinearMap.adjoint (B.symm : Euc n →L[ℝ] Euc n) ξ = A ξ := by
      change ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint (A : Euc n →L[ℝ] Euc n)) ξ =
        A ξ
      rw [ContinuousLinearMap.adjoint_adjoint]; rfl
    rw [SchwartzMap.fourier_coe]
    exact hc.trans (by rw [hdet', inv_one, one_smul, hadj_adj])
  refine ⟨B, hdet_B, ?_⟩
  rcases hU_cases with h | h
  · refine Or.inl fun f ξ ↦ ?_
    have hf := h (𝓕 f) ξ
    dsimp [U, eFInv] at hf; rw [FourierTransform.fourierInv_fourier_eq] at hf
    exact hf.trans (hFour_comp f ξ).symm
  · refine Or.inr fun f ξ ↦ ?_
    have hf := h (𝓕 f) ξ
    dsimp [U, eFInv] at hf; rw [FourierTransform.fourierInv_fourier_eq] at hf
    exact hf.trans (congrArg (starRingEnd ℂ) (hFour_comp f ξ).symm)

end AleskerCharacterization

end Papers.arxiv_2610_36957
