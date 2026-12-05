module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djordje Bogdanović, Marija Dimitrijević
   Ćirić, Stefan Djordjević, Richard J. Szabo, "BV quantization of $ϕ^3$-theory on $λ$-Minkowski
   space: Tree-level correlation functions", arXiv:2604.28114 (v1),
   https://arxiv.org/abs/2604.28114. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Papers.arxiv_2604_28114.Harmonics

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Minkowski Fourier Transform and Twisted Momentum Convolution on Schwartz Space

Formalization of the Minkowski-signature Fourier transform `minkFourierCLM`, inverse Fourier
transform `minkFourierInvCLM`, inverse star-addition `starAddInv`, measure preservation of
`starAdd` and `starAddInv`, and the continuous bilinear twisted momentum convolution
`starFourierCLM` on `𝓢(Minkowski4, ℂ)` (`arXiv:2604.28114v1`), using standard Lean axioms.

## Main declarations

* `minkScale`, `integral_comp_minkScale`: linear isomorphism scaling `k ↦ (2π)⁻¹ • η(k)`.
* `minkFourierCLM`, `minkFourierInvCLM`: Fourier transform pair with Minkowski inner product
  and `(2π)⁻⁴` normalization.
* `starAddInv`, `measurePreserving_starAdd`, `starAddEquiv`, `starProdEquiv`: inverse of
  `starAdd` and Haar measure preservation on `Minkowski4` and `Minkowski4 × Minkowski4`.
* `starFourierCLM`: twisted momentum convolution `(f̂ ⋆_λ ĝ)(q) = (2π)⁻⁴ ∫ k, f̂(k) ĝ(starAddInv
  lam k q)` mapping `𝓢(Minkowski4, ℂ)` continuously into `𝓢(Minkowski4, ℂ)`.
-/

public section

noncomputable section

open MeasureTheory Complex Real Filter Set
open scoped Real InnerProductSpace SchwartzMap ContDiff Nat

namespace Papers.arxiv_2604_28114

theorem two_pi_four_ne : ((2 * Real.pi : ℝ) ^ 4 : ℂ) ≠ 0 :=
  pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero))

/-- Linear homeomorphism `k ↦ (2π)⁻¹ • η(k)` bridging Mathlib's Euclidean Fourier transform to the
Minkowski-signature `(2π)⁻⁴` convention. -/
def minkScale : Minkowski4 ≃L[ℝ] Minkowski4 where
  toFun k := (2 * Real.pi)⁻¹ • minkMetricOp k
  invFun ξ := (2 * Real.pi) • minkMetricOp ξ
  map_add' _ _ := by rw [map_add, smul_add]
  map_smul' _ _ := by rw [map_smul, smul_comm]; rfl
  left_inv _ := by
    dsimp only; rw [map_smul, smul_smul, minkMetricOp_self,
      mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]
  right_inv _ := by
    dsimp only; rw [map_smul, smul_smul, minkMetricOp_self,
      inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]
  continuous_toFun := (continuous_const_smul _).comp minkMetricOp.continuous
  continuous_invFun := (continuous_const_smul _).comp minkMetricOp.continuous

theorem minkScale_apply (k : Minkowski4) :
    minkScale k = (2 * Real.pi)⁻¹ • minkMetricOp k := by rfl

theorem minkScale_symm_apply (ξ : Minkowski4) :
    minkScale.symm ξ = (2 * Real.pi) • minkMetricOp ξ := by rfl

theorem integral_comp_minkScale (F : Minkowski4 → ℂ) :
    ∫ k : Minkowski4, F (minkScale k) = ((2 * Real.pi : ℝ) ^ 4 : ℂ) * ∫ ξ : Minkowski4, F ξ := by
  let em : Minkowski4 ≃ᵐ Minkowski4 := minkMetricOp.toHomeomorph.toMeasurableEquiv
  rw [show (fun k ↦ F (minkScale k)) = fun k ↦ F ((2 * Real.pi)⁻¹ • em k) from rfl,
    minkMetricOp.measurePreserving.integral_comp' (fun u ↦ F ((2 * Real.pi)⁻¹ • u)),
    Measure.integral_comp_inv_smul_of_nonneg volume F (by positivity : 0 ≤ 2 * Real.pi),
    finrank_euclideanSpace_fin, Complex.real_smul, Complex.ofReal_pow]

/-- Minkowski Fourier transform `f̂(k) = ∫ x, e^{i k · x} f(x)` on `𝓢(Minkowski4, ℂ)`. -/
def minkFourierCLM : 𝓢(Minkowski4, ℂ) →L[ℂ] 𝓢(Minkowski4, ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ minkScale).comp
    (FourierTransform.fourierInvCLM ℂ 𝓢(Minkowski4, ℂ))

theorem minkFourierCLM_eq_comp (f : 𝓢(Minkowski4, ℂ)) :
    minkFourierCLM f =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ minkScale (FourierTransformInv.fourierInv f) :=
  by rfl

theorem minkFourierCLM_def (f : 𝓢(Minkowski4, ℂ)) (k : Minkowski4) :
    minkFourierCLM f k =
      FourierTransformInv.fourierInv f ((2 * Real.pi)⁻¹ • minkMetricOp k) := by rfl

/-- Explicit integral formula `minkFourierCLM f k = ∫ x, planeWaveDual k x * f x`. -/
theorem minkFourierCLM_apply (f : 𝓢(Minkowski4, ℂ)) (k : Minkowski4) :
    minkFourierCLM f k = ∫ x, planeWaveDual k x * f x := by
  change (FourierTransformInv.fourierInv f) (minkScale k) = _
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
    minkScale_apply, inner_smul_right,
    ← minkInner_eq_inner_minkMetricOp, minkInner_symm x k, planeWaveDual_def]
  congr 1; push_cast; field_simp [Real.pi_ne_zero]

/-- Inverse Minkowski Fourier transform `f(x) = (2π)⁻⁴ ∫ k, e^{-i k · x} f̂(k)`. -/
def minkFourierInvCLM : 𝓢(Minkowski4, ℂ) →L[ℂ] 𝓢(Minkowski4, ℂ) :=
  (FourierTransform.fourierCLM ℂ 𝓢(Minkowski4, ℂ)).comp
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ minkScale.symm)

theorem minkFourierInvCLM_eq_comp (fhat : 𝓢(Minkowski4, ℂ)) :
    minkFourierInvCLM fhat =
      FourierTransform.fourier (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ minkScale.symm fhat) :=
  by rfl

theorem minkFourierInvCLM_def (fhat : 𝓢(Minkowski4, ℂ)) (x : Minkowski4) :
    minkFourierInvCLM fhat x = FourierTransform.fourier
      (fun ξ : Minkowski4 ↦ fhat ((2 * Real.pi) • minkMetricOp ξ)) x := by
  change FourierTransform.fourier
    (⇑((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ minkScale.symm) fhat)) x = _
  rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]; rfl

/-- Explicit integral formula for `minkFourierInvCLM`. -/
theorem minkFourierInvCLM_apply (fhat : 𝓢(Minkowski4, ℂ)) (x : Minkowski4) :
    minkFourierInvCLM fhat x = ((2 * Real.pi : ℝ) ^ 4 : ℂ)⁻¹ * ∫ k, planeWave k x * fhat k := by
  change FourierTransform.fourier
    (⇑((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ minkScale.symm) fhat)) x = _
  rw [Real.fourier_eq]
  let F : Minkowski4 → ℂ := fun ξ ↦
    Complex.exp (-(2 * Real.pi * ⟪ξ, x⟫_ℝ : ℂ) * Complex.I) * fhat (minkScale.symm ξ)
  have hF : (∫ ξ, fourierChar (-⟪ξ, x⟫_ℝ) •
      ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ minkScale.symm) fhat) ξ) = ∫ ξ, F ξ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by
      simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
        SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, F]
      congr 2; push_cast; ring)
  have heq : (fun k ↦ planeWave k x * fhat k) = fun k ↦ F (minkScale k) := by
    ext k; simp only [F, minkScale.symm_apply_apply k, planeWave_def]; congr 2
    change _ = -(2 * Real.pi * ⟪(2 * Real.pi)⁻¹ • minkMetricOp k, x⟫_ℝ : ℂ) * Complex.I
    rw [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm,
      ← minkInner_eq_inner_minkMetricOp, minkInner_symm x k]
    push_cast; field_simp [Real.pi_ne_zero]
  rw [hF, heq, integral_comp_minkScale, ← mul_assoc, inv_mul_cancel₀ two_pi_four_ne, one_mul]

@[simp] theorem minkFourierInvCLM_minkFourierCLM (f : 𝓢(Minkowski4, ℂ)) :
    minkFourierInvCLM (minkFourierCLM f) = f := by
  ext x; change (FourierTransform.fourier
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ minkScale.symm)
      ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ minkScale)
        (FourierTransformInv.fourierInv f)))) x = f x
  rw [show (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ minkScale.symm)
      ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ minkScale)
        (FourierTransformInv.fourierInv f)) = FourierTransformInv.fourierInv f by
      ext ξ; simp [SchwartzMap.compCLMOfContinuousLinearEquiv_apply],
    FourierTransform.fourier_fourierInv_eq]

@[simp] theorem minkFourierCLM_minkFourierInvCLM (fhat : 𝓢(Minkowski4, ℂ)) :
    minkFourierCLM (minkFourierInvCLM fhat) = fhat := by
  ext k; change (FourierTransformInv.fourierInv (FourierTransform.fourier
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ minkScale.symm) fhat))) (minkScale k) = fhat k
  rw [FourierTransform.fourierInv_fourier_eq]
  simp [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]

@[simp] theorem minkFourierCLM_apply_zero (f : 𝓢(Minkowski4, ℂ)) :
    minkFourierCLM f 0 = ∫ x, f x := by rw [minkFourierCLM_apply]; simp

/-- Inverse momentum subtraction `starAddInv lam k q` solving `starAdd lam k p = q`. -/
def starAddInv (lam : ℝ) (k q : Minkowski4) : Minkowski4 :=
  lambdaRot lam (k 3) q - lambdaRot lam (q 3) k

theorem starAddInv_def (lam : ℝ) (k q : Minkowski4) :
    starAddInv lam k q = lambdaRot lam (k 3) q - lambdaRot lam (q 3) k := by rfl

@[simp] theorem starAddInv_apply_three (lam : ℝ) (k q : Minkowski4) :
    starAddInv lam k q 3 = q 3 - k 3 := by
  rw [starAddInv_def, PiLp.sub_apply, lambdaRot_apply_three, lambdaRot_apply_three]

@[simp] theorem starAdd_starAddInv (lam : ℝ) (k q : Minkowski4) :
    starAdd lam k (starAddInv lam k q) = q := by
  rw [starAdd_def, starAddInv_apply_three, starAddInv_def, map_sub, lambdaRot_apply_lambdaRot,
    lambdaRot_apply_lambdaRot, show -k 3 + k 3 = 0 by ring, lambdaRot_zero]
  simp [show -k 3 + q 3 = q 3 - k 3 by ring]

@[simp] theorem starAddInv_starAdd (lam : ℝ) (k p : Minkowski4) :
    starAddInv lam k (starAdd lam k p) = p := by
  rw [starAddInv_def, starAdd_apply_three, starAdd_def, map_add, lambdaRot_apply_lambdaRot,
    lambdaRot_apply_lambdaRot, show k 3 + -k 3 = 0 by ring, lambdaRot_zero]
  simp [add_comm (k 3) (p 3)]

theorem starAddInv_starAdd_assoc (lam : ℝ) (k p q : Minkowski4) :
    starAddInv lam (starAdd lam k p) q = starAddInv lam p (starAddInv lam k q) := by
  rw [starAddInv_def, starAdd_apply_three, starAdd_def, map_add, lambdaRot_apply_lambdaRot,
    lambdaRot_apply_lambdaRot, starAddInv_def, starAddInv_apply_three, starAddInv_def, map_sub,
    lambdaRot_apply_lambdaRot, lambdaRot_apply_lambdaRot, show p 3 + k 3 = k 3 + p 3 by ring,
    show q 3 + p 3 = p 3 + q 3 by ring, show q 3 - k 3 = q 3 + -k 3 by ring, sub_sub]

@[simp] theorem starAddInv_zero_right (lam : ℝ) (k : Minkowski4) :
    starAddInv lam k 0 = -k := by simp [starAddInv_def]

@[simp] theorem starAddInv_zero_param (k q : Minkowski4) :
    starAddInv 0 k q = q - k := by simp [starAddInv_def]

theorem starAdd_neg_param (lam : ℝ) (k p : Minkowski4) :
    starAdd (-lam) p k = starAdd lam k p := by
  ext i; fin_cases i <;> simp [starAdd_def, neg_div] <;> ring

private lemma norm_starAddInv_add_le (lam : ℝ) (k q : Minkowski4) :
    1 + ‖q‖ ≤ (1 + ‖k‖) * (1 + ‖starAddInv lam k q‖) := by
  have h := norm_starAdd_le lam k (starAddInv lam k q); rw [starAdd_starAddInv] at h
  nlinarith [norm_nonneg k, norm_nonneg (starAddInv lam k q)]

private lemma contDiff_lambdaRot_pair (lam : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × Minkowski4 ↦ lambdaRot lam p.1 p.2) := by
  have hp : ∀ i : Fin 4, ContDiff ℝ ∞ (fun p : ℝ × Minkowski4 ↦ p.2 i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have hc := Real.contDiff_cos.comp ((contDiff_const.mul contDiff_fst) :
    ContDiff ℝ ∞ fun p : ℝ × Minkowski4 ↦ lam / 2 * p.1)
  have hs := Real.contDiff_sin.comp ((contDiff_const.mul contDiff_fst) :
    ContDiff ℝ ∞ fun p : ℝ × Minkowski4 ↦ lam / 2 * p.1)
  rw [show (fun p : ℝ × Minkowski4 ↦ lambdaRot lam p.1 p.2) = fun p ↦
      p.2 0 • EuclideanSpace.single 0 1 + p.2 3 • EuclideanSpace.single 3 1 +
        (Real.cos (lam / 2 * p.1) * p.2 1 + Real.sin (lam / 2 * p.1) * p.2 2) •
          EuclideanSpace.single 1 1 +
        (-Real.sin (lam / 2 * p.1) * p.2 1 + Real.cos (lam / 2 * p.1) * p.2 2) •
          EuclideanSpace.single 2 1 by ext ⟨t, v⟩ i; fin_cases i <;> simp [lambdaRot_def]]
  exact ((((hp 0).smul contDiff_const).add ((hp 3).smul contDiff_const)).add
    (((hc.mul (hp 1)).add (hs.mul (hp 2))).smul contDiff_const)).add
    ((((hs.neg.mul (hp 1)).add (hc.mul (hp 2)))).smul contDiff_const)

private lemma measurePreserving_shear_aux (g : ℝ → (Fin 3 → ℝ)) (hg : Measurable g) :
    MeasurePreserving (fun p : ℝ × (Fin 3 → ℝ) ↦ (p.1, p.2 + g p.1)) volume volume := by
  have hm : Measurable (fun p : ℝ × (Fin 3 → ℝ) ↦ (p.1, p.2 + g p.1)) :=
    measurable_fst.prodMk (measurable_snd.add (hg.comp measurable_fst))
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm hs, Measure.volume_eq_prod, Measure.prod_apply (hm hs),
    Measure.prod_apply hs]
  refine lintegral_congr fun t ↦ ?_
  rw [show Prod.mk t ⁻¹' ((fun p : ℝ × (Fin 3 → ℝ) ↦ (p.1, p.2 + g p.1)) ⁻¹' s) =
      (fun w : Fin 3 → ℝ ↦ w + g t) ⁻¹' (Prod.mk t ⁻¹' s) by ext w; simp,
    (measurePreserving_add_right volume (g t)).measure_preimage
      ((hs.preimage measurable_prodMk_left).nullMeasurableSet)]

/-- Right translation by `starAdd lam k` preserves Lebesgue measure on `Minkowski4`. -/
theorem measurePreserving_starAdd (lam : ℝ) (k : Minkowski4) :
    MeasurePreserving (starAdd lam k) volume volume := by
  let e : Minkowski4 ≃ᵐ ℝ × (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 ↦ ℝ) 3)
  have he : MeasurePreserving e volume volume := (volume_preserving_piFinSuccAbove _ 3).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4))
  let g : ℝ → (Fin 3 → ℝ) := fun t j ↦ lambdaRot lam t k ((3 : Fin 4).succAbove j)
  have hg : Continuous g := continuous_pi fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) ((3 : Fin 4).succAbove j)).continuous.comp
      ((contDiff_lambdaRot_pair lam).continuous.comp (continuous_id.prodMk continuous_const))
  have hshift : MeasurePreserving (Prod.map (· + k 3) (id : (Fin 3 → ℝ) → (Fin 3 → ℝ)))
      volume volume := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_add_right volume (k 3)).prod (MeasurePreserving.id volume)
  rw [show starAdd lam k = e.symm ∘ Prod.map (· + k 3) id ∘
      (fun p ↦ (p.1, p.2 + g p.1)) ∘ e ∘ lambdaRot lam (-k 3) by
    funext p; ext i
    have hs0 : (3 : Fin 4).succAbove 0 = 0 := rfl
    have hs1 : (3 : Fin 4).succAbove 1 = 1 := rfl
    have hs2 : (3 : Fin 4).succAbove (Fin.castPred 2 (by decide)) = 2 := rfl
    fin_cases i <;>
      simp [e, g, starAdd_def, Fin.insertNth, Fin.succAboveCases, hs0, hs1, hs2, add_comm]]
  exact he.symm.comp (hshift.comp ((measurePreserving_shear_aux g hg.measurable).comp
    (he.comp (lambdaRot lam (-k 3)).measurePreserving)))

theorem contDiff_starAddInv_pair (lam : ℝ) :
    ContDiff ℝ ∞ (fun p : Minkowski4 × Minkowski4 ↦ starAddInv lam p.1 p.2) :=
  ((contDiff_lambdaRot_pair lam).comp
    (((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.comp contDiff_fst).prodMk
      contDiff_snd)).sub ((contDiff_lambdaRot_pair lam).comp
    (((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.comp contDiff_snd).prodMk contDiff_fst))

theorem continuous_starAdd_pair (lam : ℝ) :
    Continuous (fun p : Minkowski4 × Minkowski4 ↦ starAdd lam p.1 p.2) := by
  let p3 : Minkowski4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4); simp_rw [starAdd_def]
  exact ((contDiff_lambdaRot_pair lam).continuous.comp
    ((p3.continuous.comp continuous_snd).prodMk continuous_fst)).add
    ((contDiff_lambdaRot_pair lam).continuous.comp
      (((p3.continuous.comp continuous_fst).neg).prodMk continuous_snd))

/-- Measurable equivalence `p ↦ starAdd lam k p` on `Minkowski4`. -/
def starAddEquiv (lam : ℝ) (k : Minkowski4) : Minkowski4 ≃ᵐ Minkowski4 where
  toFun := starAdd lam k; invFun := starAddInv lam k
  left_inv := starAddInv_starAdd lam k; right_inv := starAdd_starAddInv lam k
  measurable_toFun := (measurePreserving_starAdd lam k).measurable
  measurable_invFun := (contDiff_starAddInv_pair lam).continuous.measurable.comp
    (measurable_const.prodMk measurable_id)

@[simp] theorem starAddEquiv_apply (lam : ℝ) (k p : Minkowski4) :
    starAddEquiv lam k p = starAdd lam k p := by rfl

theorem measurePreserving_starAddEquiv (lam : ℝ) (k : Minkowski4) :
    MeasurePreserving (starAddEquiv lam k) volume volume := measurePreserving_starAdd lam k

/-- Measurable equivalence `(k, p) ↦ (k, starAdd lam k p)` on `Minkowski4 × Minkowski4`. -/
def starProdEquiv (lam : ℝ) : Minkowski4 × Minkowski4 ≃ᵐ Minkowski4 × Minkowski4 where
  toFun z := (z.1, starAdd lam z.1 z.2); invFun z := (z.1, starAddInv lam z.1 z.2)
  left_inv z := by simp [starAddInv_starAdd]
  right_inv z := by simp [starAdd_starAddInv]
  measurable_toFun := measurable_fst.prodMk (continuous_starAdd_pair lam).measurable
  measurable_invFun := measurable_fst.prodMk (contDiff_starAddInv_pair lam).continuous.measurable

@[simp] theorem starProdEquiv_apply (lam : ℝ) (z : Minkowski4 × Minkowski4) :
    starProdEquiv lam z = (z.1, starAdd lam z.1 z.2) := by rfl

theorem measurePreserving_starProdEquiv (lam : ℝ) :
    MeasurePreserving (starProdEquiv lam) (volume.prod volume) (volume.prod volume) := by
  refine ⟨(starProdEquiv lam).measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply (starProdEquiv lam).measurable hs,
    Measure.prod_apply ((starProdEquiv lam).measurable hs), Measure.prod_apply hs]
  refine lintegral_congr fun k ↦ ?_
  rw [show Prod.mk k ⁻¹' (starProdEquiv lam ⁻¹' s) = starAdd lam k ⁻¹' (Prod.mk k ⁻¹' s) from rfl,
    (measurePreserving_starAdd lam k).measure_preimage
      ((hs.preimage measurable_prodMk_left).nullMeasurableSet)]

private lemma clm_iteratedFDeriv_ge_two {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (m : ℕ) :
    iteratedFDeriv ℝ (m + 2) (⇑L) = 0 := by
  induction m with
  | zero =>
    rw [iteratedFDeriv_succ_eq_comp_left, show iteratedFDeriv ℝ 1 (⇑L) =
        fun _ ↦ (continuousMultilinearCurryFin1 ℝ E F).symm L by
      ext x v; simp [iteratedFDeriv_one_apply, L.fderiv]]
    change (⇑(continuousMultilinearCurryLeftEquiv ℝ (fun _ ↦ E) F).symm ∘
      fderiv ℝ fun _ ↦ (continuousMultilinearCurryFin1 ℝ E F).symm L) = 0
    rw [fderiv_fun_const]; rfl
  | succ m ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, ih]
    change (⇑(continuousMultilinearCurryLeftEquiv ℝ (fun _ ↦ E) F).symm ∘
      fderiv ℝ fun _ ↦ (0 : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 2) ↦ E) F)) = 0
    rw [fderiv_fun_const]; rfl

private lemma norm_starAddInv_iteratedFDeriv_le (lam : ℝ) (k q : Minkowski4) {j : ℕ}
    (hj : 1 ≤ j) :
    ‖iteratedFDeriv ℝ j (starAddInv lam k) q‖ ≤ ((1 + 2 * ‖k‖) * (1 + |lam / 2|)) ^ j := by
  let L₁ : Minkowski4 →L[ℝ] Minkowski4 := (lambdaRot lam (k 3)).toContinuousLinearMap
  let L₃ : Minkowski4 →L[ℝ] ℝ := (lam / 2) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)
  let v₀ : Minkowski4 := WithLp.toLp 2 ![k 0, 0, 0, k 3]
  let v₁ : Minkowski4 := WithLp.toLp 2 ![0, k 1, k 2, 0]
  let v₂ : Minkowski4 := WithLp.toLp 2 ![0, k 2, -k 1, 0]
  let g₀ : Minkowski4 → Minkowski4 := ⇑L₁ - fun _ : Minkowski4 ↦ v₀
  let g₁ : Minkowski4 → Minkowski4 := fun y ↦ Real.cos (L₃ y) • v₁
  let g₂ : Minkowski4 → Minkowski4 := fun y ↦ Real.sin (L₃ y) • v₂
  have heq : starAddInv lam k = g₀ - (g₁ + g₂) := by
    ext y i; match i with
    | 0 => simp [starAddInv_def, g₀, g₁, g₂, L₁, v₀, v₁, v₂]
    | 1 => simp [starAddInv_def, g₀, g₁, g₂, L₁, L₃, v₀, v₁, v₂, lambdaRot_def]
    | 2 => simp [starAddInv_def, g₀, g₁, g₂, L₁, L₃, v₀, v₁, v₂, lambdaRot_def]; ring
    | 3 => simp [starAddInv_def, g₀, g₁, g₂, L₁, v₀, v₁, v₂]
  have hL3 : ‖L₃‖ ≤ |lam / 2| := (ContinuousLinearMap.opNorm_smul_le _ _).trans (by
    have hp : ‖EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 3
    rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (lam / 2)])
  have hv_le : ∀ a b : ℝ, a ^ 2 + b ^ 2 = k 1 ^ 2 + k 2 ^ 2 →
      ‖(WithLp.toLp 2 ![0, a, b, 0] : Minkowski4)‖ ≤ ‖k‖ := fun a b hab ↦
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four,
        Fin.sum_univ_four]
      change 0 ^ 2 + a ^ 2 + b ^ 2 + 0 ^ 2 ≤ k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2
      nlinarith [sq_nonneg (k 0), sq_nonneg (k 3)])
  have htrig : ∀ (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hb : ∀ t, |iteratedDeriv j f t| ≤ 1)
      (v : Minkowski4), ‖iteratedFDeriv ℝ j (fun y ↦ f (L₃ y) • v) q‖ ≤ ‖v‖ * |lam / 2| ^ j :=
    fun f hf hb v ↦ by
      rw [show (fun y ↦ f (L₃ y) • v) = (ContinuousLinearMap.toSpanSingleton ℝ v) ∘ f ∘ L₃
        from rfl]
      refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _
        ((hf.comp L₃.contDiff).contDiffAt) (by simp)).trans ?_
      rw [ContinuousLinearMap.norm_toSpanSingleton, L₃.iteratedFDeriv_comp_right hf q (by simp)]
      refine mul_le_mul_of_nonneg_left ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        _ _).trans ?_) (norm_nonneg v)
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, Finset.prod_const,
        Finset.card_fin]
      exact (mul_le_mul (hb (L₃ q)) (pow_le_pow_left₀ (norm_nonneg _) hL3 j)
        (by positivity) zero_le_one).trans_eq (one_mul _)
  have hL1 : ‖iteratedFDeriv ℝ j (⇑L₁) q‖ ≤ 1 := by
    rcases j with _ | _ | m
    · omega
    · rw [norm_iteratedFDeriv_one, L₁.fderiv]
      exact le_of_eq (lambdaRot lam (k 3)).toLinearIsometry.norm_toContinuousLinearMap
    · rw [clm_iteratedFDeriv_ge_two, Pi.zero_apply, norm_zero]; exact zero_le_one
  have hg₀ : ContDiffAt ℝ j g₀ q := ((L₁.contDiff.sub contDiff_const : ContDiff ℝ j g₀)).contDiffAt
  have hg₁ : ContDiffAt ℝ j g₁ q :=
    ((Real.contDiff_cos.comp L₃.contDiff).smul contDiff_const : ContDiff ℝ j g₁).contDiffAt
  have hg₂ : ContDiffAt ℝ j g₂ q :=
    ((Real.contDiff_sin.comp L₃.contDiff).smul contDiff_const : ContDiff ℝ j g₂).contDiffAt
  have hg₁₂ : ContDiffAt ℝ j (g₁ + g₂) q := hg₁.add hg₂
  rw [heq, iteratedFDeriv_sub_apply hg₀ hg₁₂,
    iteratedFDeriv_sub_apply L₁.contDiff.contDiffAt contDiffAt_const,
    iteratedFDeriv_add_apply hg₁ hg₂, iteratedFDeriv_const_of_ne (by omega) v₀,
    Pi.zero_apply, sub_zero]
  have h1 := (htrig Real.cos Real.contDiff_cos (Real.abs_iteratedDeriv_cos_le_one j) v₁).trans
    (mul_le_mul_of_nonneg_right (hv_le (k 1) (k 2) rfl) (by positivity))
  have h2 := (htrig Real.sin Real.contDiff_sin (Real.abs_iteratedDeriv_sin_le_one j) v₂).trans
    (mul_le_mul_of_nonneg_right (hv_le (k 2) (-k 1) (by ring)) (by positivity))
  refine (norm_sub_le _ _).trans
    ((add_le_add hL1 ((norm_add_le _ _).trans (add_le_add h1 h2))).trans ?_)
  have hlam : |lam / 2| ^ j ≤ (1 + |lam / 2|) ^ j :=
    pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) j
  have h1pow : (1 : ℝ) ≤ (1 + |lam / 2|) ^ j :=
    one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  have hkpow : 1 + 2 * ‖k‖ ≤ (1 + 2 * ‖k‖) ^ j :=
    le_self_pow₀ (by linarith [norm_nonneg k]) (by omega)
  calc 1 + (‖k‖ * |lam / 2| ^ j + ‖k‖ * |lam / 2| ^ j)
      ≤ (1 + |lam / 2|) ^ j + (‖k‖ * (1 + |lam / 2|) ^ j + ‖k‖ * (1 + |lam / 2|) ^ j) := by gcongr
    _ = (1 + 2 * ‖k‖) * (1 + |lam / 2|) ^ j := by ring
    _ ≤ (1 + 2 * ‖k‖) ^ j * (1 + |lam / 2|) ^ j := by gcongr
    _ = ((1 + 2 * ‖k‖) * (1 + |lam / 2|)) ^ j := (mul_pow _ _ _).symm

private lemma integrable_pow_weight_schwartz (f : 𝓢(Minkowski4, ℂ)) (m n : ℕ) :
    Integrable (fun k : Minkowski4 ↦ (1 + ‖k‖) ^ m * (1 + 2 * ‖k‖) ^ n * ‖f k‖) := by
  have hle : ∀ k : Minkowski4, (1 + ‖k‖) ^ m * (1 + 2 * ‖k‖) ^ n * ‖f k‖ ≤
      2 ^ (m + 2 * n) * (‖f k‖ + ‖k‖ ^ (m + n) * ‖f k‖) := fun k ↦ by
    have h2 : 1 + 2 * ‖k‖ ≤ 2 * (1 + ‖k‖) := by linarith [norm_nonneg k]
    have hp : (1 + ‖k‖) ^ (m + n) ≤ 2 ^ (m + n) * (1 + ‖k‖ ^ (m + n)) := by
      rcases le_total 1 ‖k‖ with hk | hk
      · exact ((pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖k‖ ≤ 2 * ‖k‖)
          (m + n)).trans_eq (mul_pow 2 ‖k‖ _)).trans (by gcongr; linarith)
      · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖k‖ ≤ 2) (m + n)).trans
          (le_mul_of_one_le_right (by positivity)
            (by linarith [pow_nonneg (norm_nonneg k) (m + n)]))
    calc (1 + ‖k‖) ^ m * (1 + 2 * ‖k‖) ^ n * ‖f k‖
        ≤ (1 + ‖k‖) ^ m * (2 * (1 + ‖k‖)) ^ n * ‖f k‖ := by gcongr
      _ = 2 ^ n * ((1 + ‖k‖) ^ (m + n) * ‖f k‖) := by rw [mul_pow, pow_add]; ring
      _ ≤ 2 ^ n * (2 ^ (m + n) * (1 + ‖k‖ ^ (m + n)) * ‖f k‖) := by gcongr
      _ = 2 ^ (m + 2 * n) * (‖f k‖ + ‖k‖ ^ (m + n) * ‖f k‖) := by rw [pow_add]; ring
  refine (((f.integrable (μ := volume)).norm.add (f.integrable_pow_mul volume (m + n))).const_mul
      (2 ^ (m + 2 * n))).mono'
    (AEStronglyMeasurable.mul (by fun_prop) f.continuous.norm.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun k ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hle k)

theorem integrable_starFourier_integrand (lam : ℝ) (fhat ghat : 𝓢(Minkowski4, ℂ))
    (q : Minkowski4) : Integrable (fun k ↦ fhat k * ghat (starAddInv lam k q)) :=
  ((fhat.integrable (μ := volume)).norm.const_mul (SchwartzMap.seminorm ℂ 0 0 ghat)).mono'
    (fhat.continuous.mul (ghat.continuous.comp ((contDiff_starAddInv_pair lam).continuous.comp
      (continuous_id.prodMk continuous_const)))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun k ↦ by
      rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (ghat.norm_le_seminorm ℂ _)
        (norm_nonneg _))

private lemma aestronglyMeasurable_iteratedFDeriv_starFourier (lam : ℝ)
    (fhat ghat : 𝓢(Minkowski4, ℂ)) (q : Minkowski4) (i : ℕ) :
    AEStronglyMeasurable
      (fun k ↦ iteratedFDeriv ℝ i (fun y ↦ fhat k * ghat (starAddInv lam k y)) q) volume := by
  let G : Minkowski4 × Minkowski4 → ℂ := fun z ↦ fhat z.1 * ghat (starAddInv lam z.1 z.2)
  have hG : ContDiff ℝ ∞ G :=
    ((fhat.smooth ⊤).comp contDiff_fst).mul ((ghat.smooth ⊤).comp (contDiff_starAddInv_pair lam))
  let inr : Minkowski4 →L[ℝ] Minkowski4 × Minkowski4 :=
    ContinuousLinearMap.inr ℝ Minkowski4 Minkowski4
  rw [show (fun k ↦ iteratedFDeriv ℝ i (fun y ↦ fhat k * ghat (starAddInv lam k y)) q) =
      fun k ↦ (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin i ↦ inr))
        (iteratedFDeriv ℝ i G (k, q)) by
    ext k v
    have hfn : (fun y ↦ fhat k * ghat (starAddInv lam k y)) =
        (fun z ↦ G ((k, 0) + z)) ∘ ⇑inr := by ext y; simp [G, inr]
    have hGf : ContDiff ℝ ∞ (fun z ↦ G ((k, 0) + z)) := hG.comp (contDiff_const.add contDiff_id)
    rw [hfn, inr.iteratedFDeriv_comp_right hGf q (by simp)]
    change ((iteratedFDeriv ℝ i (fun z ↦ G ((k, 0) + z)) (0, q)).compContinuousLinearMap
      fun _ ↦ inr) v = _
    rw [iteratedFDeriv_comp_add_left' i (k, 0)]
    dsimp only; simp only [Prod.mk_add_mk, add_zero, zero_add]; rfl]
  exact ((ContinuousMultilinearMap.compContinuousLinearMapL _).continuous.comp
    ((hG.continuous_iteratedFDeriv (by simp)).comp
      (continuous_id.prodMk continuous_const))).aestronglyMeasurable

private def starFourierFun (lam : ℝ) (fhat ghat : 𝓢(Minkowski4, ℂ)) (q : Minkowski4) : ℂ :=
  ((2 * Real.pi : ℝ) ^ 4 : ℂ)⁻¹ * ∫ k, fhat k * ghat (starAddInv lam k q)

private lemma starFourier_bound_pt (lam : ℝ) (fhat ghat : 𝓢(Minkowski4, ℂ))
    (m i : ℕ) (k q : Minkowski4) :
    (1 + ‖q‖) ^ m * ‖iteratedFDeriv ℝ i (fun y ↦ fhat k * ghat (starAddInv lam k y)) q‖ ≤
      (i ! * (1 + |lam / 2|) ^ i *
        (2 ^ m * (Finset.Iic (m, i)).sup (schwartzSeminormFamily ℂ Minkowski4 ℂ) ghat)) *
        ((1 + ‖k‖) ^ m * (1 + 2 * ‖k‖) ^ i * ‖fhat k‖) := by
  let S : ℝ := 2 ^ m * (Finset.Iic (m, i)).sup (schwartzSeminormFamily ℂ Minkowski4 ℂ) ghat
  have hcd_inv : ContDiff ℝ ∞ (starAddInv lam k) :=
    (contDiff_starAddInv_pair lam).comp (contDiff_const.prodMk contDiff_id)
  have hC : ∀ j ≤ i, ‖iteratedFDeriv ℝ j (⇑ghat) (starAddInv lam k q)‖ ≤
      S / (1 + ‖starAddInv lam k q‖) ^ m := fun j hj ↦ by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact ghat.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (m, i)) le_rfl hj (starAddInv lam k q)
  have hcomp := norm_iteratedFDeriv_comp_le (ghat.smooth ⊤) hcd_inv (by simp) q hC
    fun j hj _ ↦ norm_starAddInv_iteratedFDeriv_le lam k q hj
  have hsm : iteratedFDeriv ℝ i (fun y ↦ fhat k * ghat (starAddInv lam k y)) q =
      fhat k • iteratedFDeriv ℝ i (⇑ghat ∘ starAddInv lam k) q := by
    change iteratedFDeriv ℝ i (fhat k • (⇑ghat ∘ starAddInv lam k)) q = _
    rw [iteratedFDeriv_const_smul_apply
      ((((ghat.smooth ⊤).comp hcd_inv).of_le (by simp)).contDiffAt)]
  have hq_le : (1 + ‖q‖) ^ m ≤ (1 + ‖k‖) ^ m * (1 + ‖starAddInv lam k q‖) ^ m := by
    simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) (norm_starAddInv_add_le lam k q) m
  rw [hsm, norm_smul]
  have h1 : (1 + ‖q‖) ^ m * (‖fhat k‖ * ‖iteratedFDeriv ℝ i (⇑ghat ∘ starAddInv lam k) q‖) ≤
      ((1 + ‖k‖) ^ m * (1 + ‖starAddInv lam k q‖) ^ m) * (‖fhat k‖ *
        (i ! * (S / (1 + ‖starAddInv lam k q‖) ^ m) * ((1 + 2 * ‖k‖) * (1 + |lam / 2|)) ^ i)) :=
    by gcongr
  refine h1.trans_eq ?_
  have hne : (1 + ‖starAddInv lam k q‖) ^ m ≠ 0 := by positivity
  rw [mul_pow]; field_simp [hne]; ring

private lemma starFourier_hasFTaylorSeries (lam : ℝ) (fhat ghat : 𝓢(Minkowski4, ℂ)) :
    HasFTaylorSeriesUpToOn (∞ : ℕ∞ω) (fun q ↦ ∫ k, fhat k * ghat (starAddInv lam k q))
      (fun q i ↦ ∫ k, iteratedFDeriv ℝ i (fun y ↦ fhat k * ghat (starAddInv lam k y)) q)
      univ := by
  let p : Minkowski4 → Minkowski4 → FormalMultilinearSeries ℝ Minkowski4 ℂ := fun q k ↦
    ftaylorSeries ℝ (fun y ↦ fhat k * ghat (starAddInv lam k y)) q
  have hcd_k : ∀ k : Minkowski4, ContDiff ℝ ∞ (fun y ↦ fhat k * ghat (starAddInv lam k y)) :=
    fun k ↦ contDiff_const.mul ((ghat.smooth ⊤).comp
      ((contDiff_starAddInv_pair lam).comp (contDiff_const.prodMk contDiff_id)))
  have hp_eq : ∀ (q k : Minkowski4) (i : ℕ),
      p q k i = iteratedFDeriv ℝ i (fun y ↦ fhat k * ghat (starAddInv lam k y)) q :=
    fun q k i ↦ (hcd_k k).ftaylorSeries.eq_iteratedFDeriv (by simp) q
  let S₀ : ℕ → ℝ := fun i ↦ i ! * (1 + |lam / 2|) ^ i *
    (2 ^ 0 * (Finset.Iic (0, i)).sup (schwartzSeminormFamily ℂ Minkowski4 ℂ) ghat)
  let bnd : ℕ → Minkowski4 → ℝ := fun i k ↦ S₀ i * ((1 + 2 * ‖k‖) ^ i * ‖fhat k‖)
  have hmeas : ∀ q ∈ (univ : Set Minkowski4), ∀ (i : ℕ), (i : ℕ∞ω) ≤ ∞ →
      AEStronglyMeasurable (fun k ↦ p q k i) volume := fun q _ i _ ↦ by
    rw [show (fun k ↦ p q k i) = fun k ↦
        iteratedFDeriv ℝ i (fun y ↦ fhat k * ghat (starAddInv lam k y)) q from
      funext fun k ↦ hp_eq q k i]
    exact aestronglyMeasurable_iteratedFDeriv_starFourier lam fhat ghat q i
  have hb_le : ∀ᵐ k ∂volume, ∀ q ∈ (univ : Set Minkowski4), ∀ (i : ℕ), (i : ℕ∞ω) ≤ ∞ →
      ‖p q k i‖ ≤ bnd i k := Filter.Eventually.of_forall fun k q _ i _ ↦ by
    rw [hp_eq q k i]
    simpa only [S₀, bnd, pow_zero, one_mul] using starFourier_bound_pt lam fhat ghat 0 i k q
  have hb_int : ∀ (i : ℕ), (i : ℕ∞ω) ≤ ∞ → Integrable (bnd i) volume := fun i _ ↦ by
    simpa only [bnd, pow_zero, one_mul] using (integrable_pow_weight_schwartz fhat 0 i).const_mul _
  have hdiff : ∀ᵐ k ∂volume, HasFTaylorSeriesUpToOn (∞ : ℕ∞ω)
      (fun q ↦ fhat k * ghat (starAddInv lam k q)) (fun q ↦ p q k) univ :=
    Filter.Eventually.of_forall fun k ↦ hasFTaylorSeriesUpToOn_univ_iff.mpr (hcd_k k).ftaylorSeries
  exact (hasFTaylorSeriesUpToOn_integral_of_le_bound isOpen_univ hmeas hb_le hb_int
    hdiff).congr_series fun i _ q _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun k ↦
      hp_eq q k i)

/-- Twisted momentum convolution `(fhat ⋆_λ ghat)(q) = (2π)⁻⁴ ∫ k, fhat k * ghat (starAddInv lam
k q)` on `𝓢(Minkowski4, ℂ)`. -/
def starFourierCLM (lam : ℝ) (fhat : 𝓢(Minkowski4, ℂ)) :
    𝓢(Minkowski4, ℂ) →L[ℂ] 𝓢(Minkowski4, ℂ) := by
  refine SchwartzMap.mkCLM (starFourierFun lam fhat)
    (fun g₁ g₂ q ↦ by
      simp only [starFourierFun, add_apply]; simp_rw [mul_add]
      rw [integral_add (integrable_starFourier_integrand lam fhat g₁ q)
        (integrable_starFourier_integrand lam fhat g₂ q), mul_add])
    (fun a g q ↦ by
      simp only [starFourierFun, smul_apply, smul_eq_mul, RingHom.id_apply,
        show ∀ k : Minkowski4, fhat k * (a * g (starAddInv lam k q)) =
          a * (fhat k * g (starAddInv lam k q)) from fun _ ↦ by ring, integral_const_mul]; ring)
    (fun ghat ↦ contDiff_const.mul
      ((hasFTaylorSeriesUpToOn_univ_iff.mp (starFourier_hasFTaylorSeries lam fhat ghat)).contDiff))
    fun ⟨m, n⟩ ↦ ?_
  let Cw : ℝ := ((2 * Real.pi : ℝ) ^ 4)⁻¹ *
    (n ! * (1 + |lam / 2|) ^ n * 2 ^ m * ∫ k, (1 + ‖k‖) ^ m * (1 + 2 * ‖k‖) ^ n * ‖fhat k‖)
  refine ⟨Finset.Iic (m, n), Cw, by positivity, fun ghat q ↦ ?_⟩
  have ht := hasFTaylorSeriesUpToOn_univ_iff.mp (starFourier_hasFTaylorSeries lam fhat ghat)
  have hderiv : iteratedFDeriv ℝ n (starFourierFun lam fhat ghat) q =
      ((2 * Real.pi : ℝ) ^ 4 : ℂ)⁻¹ •
        ∫ k, iteratedFDeriv ℝ n (fun y ↦ fhat k * ghat (starAddInv lam k y)) q := by
    change iteratedFDeriv ℝ n (((2 * Real.pi : ℝ) ^ 4 : ℂ)⁻¹ •
      fun y ↦ ∫ k, fhat k * ghat (starAddInv lam k y)) q = _
    rw [iteratedFDeriv_const_smul_apply ((ht.contDiff.of_le (by simp)).contDiffAt),
      ← ht.eq_iteratedFDeriv (by simp) q (m := n)]
  have hnorm_le : ‖iteratedFDeriv ℝ n (starFourierFun lam fhat ghat) q‖ ≤
      ((2 * Real.pi : ℝ) ^ 4)⁻¹ *
        ∫ k, ‖iteratedFDeriv ℝ n (fun y ↦ fhat k * ghat (starAddInv lam k y)) q‖ := by
    rw [hderiv, norm_smul, norm_inv, Complex.norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
  have hint_pt : Integrable
      (fun k ↦ ‖iteratedFDeriv ℝ n (fun y ↦ fhat k * ghat (starAddInv lam k y)) q‖) := by
    let S₀ : ℝ := n ! * (1 + |lam / 2|) ^ n *
      (2 ^ 0 * (Finset.Iic (0, n)).sup (schwartzSeminormFamily ℂ Minkowski4 ℂ) ghat)
    refine ((integrable_pow_weight_schwartz fhat 0 n).const_mul S₀).mono'
      (aestronglyMeasurable_iteratedFDeriv_starFourier lam fhat ghat q n).norm
      (Filter.Eventually.of_forall fun k ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    simpa only [S₀, pow_zero, one_mul] using starFourier_bound_pt lam fhat ghat 0 n k q
  let S : ℝ := (Finset.Iic (m, n)).sup (schwartzSeminormFamily ℂ Minkowski4 ℂ) ghat
  let C₁ : ℝ := n ! * (1 + |lam / 2|) ^ n * 2 ^ m * S
  calc ‖q‖ ^ m * ‖iteratedFDeriv ℝ n (starFourierFun lam fhat ghat) q‖
      ≤ (1 + ‖q‖) ^ m * (((2 * Real.pi : ℝ) ^ 4)⁻¹ *
          ∫ k, ‖iteratedFDeriv ℝ n (fun y ↦ fhat k * ghat (starAddInv lam k y)) q‖) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) m)
          hnorm_le (norm_nonneg _) (by positivity)
    _ = ((2 * Real.pi : ℝ) ^ 4)⁻¹ * ∫ k, (1 + ‖q‖) ^ m *
          ‖iteratedFDeriv ℝ n (fun y ↦ fhat k * ghat (starAddInv lam k y)) q‖ := by
        rw [mul_left_comm, integral_const_mul]
    _ ≤ ((2 * Real.pi : ℝ) ^ 4)⁻¹ *
          ∫ k, C₁ * ((1 + ‖k‖) ^ m * (1 + 2 * ‖k‖) ^ n * ‖fhat k‖) :=
        mul_le_mul_of_nonneg_left (integral_mono (hint_pt.const_mul _)
          ((integrable_pow_weight_schwartz fhat m n).const_mul C₁) fun k ↦
            (starFourier_bound_pt lam fhat ghat m n k q).trans_eq (by dsimp [C₁, S]; ring))
          (by positivity)
    _ = Cw * S := by rw [integral_const_mul]; simp only [Cw, C₁]; ring

@[simp] theorem starFourierCLM_apply (lam : ℝ) (fhat ghat : 𝓢(Minkowski4, ℂ)) (q : Minkowski4) :
    starFourierCLM lam fhat ghat q =
      ((2 * Real.pi : ℝ) ^ 4 : ℂ)⁻¹ * ∫ k, fhat k * ghat (starAddInv lam k q) := by rfl

end Papers.arxiv_2604_28114

end
