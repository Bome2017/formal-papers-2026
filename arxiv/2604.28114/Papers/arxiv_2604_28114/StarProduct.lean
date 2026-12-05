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

public import Papers.arxiv_2604_28114.SchwartzFourier

import Mathlib.Analysis.Fourier.Convolution

/-!
# Nonperturbative $\lambda$-Minkowski Star Product and Twisted Poincar\'e Coproduct

Formalization of the nonperturbative star product `starProd` on `𝓢(Minkowski4, ℂ)`, associativity,
trace and cyclicity (`integral_starProd_eq_integral_mul`, `integral_starProd_cyclic`), Fourier
plane-wave representation (`\label{PlWavesProduct}`), braided commutativity (`\label{star}`),
and the twisted Poincaré coproduct (`\label{TwistedPoincareCoproduct}`) for $\phi^3$-theory on
$\lambda$-Minkowski space (`arXiv:2604.28114v1`), using standard Lean axioms.

## Main declarations

* `starProd`, `starProd_zero`, `starProd_assoc`: associative nonperturbative star product on
  `𝓢(Minkowski4, ℂ)` reducing to pointwise multiplication at `λ = 0`.
* `integral_starProd_eq_integral_mul`, `integral_starProd_cyclic`: cyclic pairing identity and
  cubic integral cyclicity (`\label{Pairing}`, `\label{eq:delta-cyclic}`).
* `starProd_eq_integral_planeWave`, `starProd_braided_comm`: plane-wave Fourier representation and
  R-matrix braided commutativity (`\label{PlWavesProduct}`, `\label{star}`).
* `momOpCLM`, `cosPzOpCLM`, `sinPzOpCLM`, `twistedPoincareCoproduct_{zero,one,two,three}`:
  twisted Poincaré coproduct of the translation generators (`\label{TwistedPoincareCoproduct}`).
-/

public section

noncomputable section

open MeasureTheory Complex Real Filter Set
open scoped Real InnerProductSpace SchwartzMap LineDeriv ContDiff Nat

namespace Papers.arxiv_2604_28114

/-- Nonperturbative `λ`-Minkowski star product on Schwartz functions `𝓢(Minkowski4, ℂ)`. -/
def starProd (lam : ℝ) (f g : 𝓢(Minkowski4, ℂ)) : 𝓢(Minkowski4, ℂ) :=
  minkFourierInvCLM (starFourierCLM lam (minkFourierCLM f) (minkFourierCLM g))

theorem starProd_def (lam : ℝ) (f g : 𝓢(Minkowski4, ℂ)) : starProd lam f g =
    minkFourierInvCLM (starFourierCLM lam (minkFourierCLM f) (minkFourierCLM g)) := by rfl

@[simp] theorem minkFourierCLM_starProd (lam : ℝ) (f g : 𝓢(Minkowski4, ℂ)) :
    minkFourierCLM (starProd lam f g) =
      starFourierCLM lam (minkFourierCLM f) (minkFourierCLM g) := by
  rw [starProd_def, minkFourierCLM_minkFourierInvCLM]

theorem starProd_add_left (lam : ℝ) (f₁ f₂ g : 𝓢(Minkowski4, ℂ)) :
    starProd lam (f₁ + f₂) g = starProd lam f₁ g + starProd lam f₂ g := by
  rw [starProd_def, starProd_def, starProd_def, ← map_add minkFourierInvCLM]; congr 1; ext q
  simp only [starFourierCLM_apply, ContinuousLinearMap.map_add, add_apply]; simp_rw [add_mul]
  rw [integral_add (integrable_starFourier_integrand lam (minkFourierCLM f₁) _ q)
    (integrable_starFourier_integrand lam (minkFourierCLM f₂) _ q), mul_add]

theorem starProd_add_right (lam : ℝ) (f g₁ g₂ : 𝓢(Minkowski4, ℂ)) :
    starProd lam f (g₁ + g₂) = starProd lam f g₁ + starProd lam f g₂ := by
  simp only [starProd_def, map_add]

theorem starProd_smul_left (lam : ℝ) (c : ℂ) (f g : 𝓢(Minkowski4, ℂ)) :
    starProd lam (c • f) g = c • starProd lam f g := by
  rw [starProd_def, starProd_def, ← map_smul minkFourierInvCLM]; congr 1; ext q
  simp only [starFourierCLM_apply, ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul,
    mul_assoc, integral_const_mul]; rw [mul_left_comm]

theorem starProd_smul_right (lam : ℝ) (c : ℂ) (f g : 𝓢(Minkowski4, ℂ)) :
    starProd lam f (c • g) = c • starProd lam f g := by simp only [starProd_def, map_smul]

/-- Undeformed limit (`λ = 0`): `starProd 0 f g` reduces pointwise to `f * g`. -/
@[simp] theorem starProd_zero_apply (f g : 𝓢(Minkowski4, ℂ)) (x : Minkowski4) :
    starProd 0 f g x = f x * g x := by
  let f₀ : 𝓢(Minkowski4, ℂ) := FourierTransformInv.fourierInv f
  let g₀ : 𝓢(Minkowski4, ℂ) := FourierTransformInv.fourierInv g
  have hconv : (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ minkScale.symm)
      (starFourierCLM 0 (minkFourierCLM f) (minkFourierCLM g)) =
      SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f₀ g₀ := by
    ext ξ; rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      starFourierCLM_apply, SchwartzMap.convolution_apply, MeasureTheory.convolution_def]
    have hf_eq : ∀ u : Minkowski4, minkFourierCLM f u = f₀ (minkScale u) := fun u ↦ by
      rw [minkFourierCLM_eq_comp, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]; rfl
    have heq : (fun k ↦ minkFourierCLM f k * minkFourierCLM g (starAddInv 0 k (minkScale.symm ξ)))
        = fun k ↦ f₀ (minkScale k) * g₀ (ξ - minkScale k) := by
      ext k; have hg_eq : minkFourierCLM g (starAddInv 0 k (minkScale.symm ξ)) =
          g₀ (ξ - minkScale k) := by
        rw [starAddInv_zero_param, minkFourierCLM_eq_comp,
          SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
        simp [map_sub, g₀]
      rw [hg_eq, hf_eq]
    rw [heq, integral_comp_minkScale (fun u ↦ f₀ u * g₀ (ξ - u)), ← mul_assoc, inv_mul_cancel₀
      (pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero))),
      one_mul]; rfl
  rw [starProd_def, minkFourierInvCLM_eq_comp, hconv, SchwartzMap.fourier_convolution_apply,
    Real.fourier_mul_convolution_eq f₀.integrable g₀.integrable x]
  have hinv : ∀ u : 𝓢(Minkowski4, ℂ),
      FourierTransform.fourier (⇑(FourierTransformInv.fourierInv u)) x = u x := fun u ↦ by
    rw [← SchwartzMap.fourier_coe]
    exact congrArg (fun w : 𝓢(Minkowski4, ℂ) ↦ w x) (FourierTransform.fourier_fourierInv_eq u)
  rw [hinv f, hinv g]

/-- Undeformed limit (`λ = 0`): `starProd 0 f g = SchwartzMap.smulLeftCLM ℂ (⇑f) g`. -/
theorem starProd_zero (f g : 𝓢(Minkowski4, ℂ)) :
    starProd 0 f g = SchwartzMap.smulLeftCLM ℂ (⇑f) g := by
  ext x; rw [starProd_zero_apply, SchwartzMap.smulLeftCLM_apply_apply f.hasTemperateGrowth,
    smul_eq_mul]

/-- Associativity of the nonperturbative star product on `𝓢(Minkowski4, ℂ)`. -/
theorem starProd_assoc (lam : ℝ) (f g h : 𝓢(Minkowski4, ℂ)) :
    starProd lam (starProd lam f g) h = starProd lam f (starProd lam g h) := by
  rw [starProd_def (f := starProd lam f g) (g := h),
    starProd_def (f := f) (g := starProd lam g h)]
  congr 1; ext q; simp only [minkFourierCLM_starProd, starFourierCLM_apply]
  set fhat := minkFourierCLM f; set ghat := minkFourierCLM g; set hhat := minkFourierCLM h
  let F : Minkowski4 → Minkowski4 → ℂ :=
    fun k r ↦ fhat k * (ghat (starAddInv lam k r) * hhat (starAddInv lam r q))
  have hF_int : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hprod_int : Integrable (fun z : Minkowski4 × Minkowski4 ↦ fhat z.1 *
        (ghat z.2 * hhat (starAddInv lam (starAdd lam z.1 z.2) q))) (volume.prod volume) :=
      (((fhat.integrable (μ := volume)).norm.mul_prod
        (ghat.integrable (μ := volume)).norm).mul_const (SchwartzMap.seminorm ℂ 0 0 hhat)).mono'
        (((fhat.continuous.comp continuous_fst).mul ((ghat.continuous.comp continuous_snd).mul
          (hhat.continuous.comp ((contDiff_starAddInv_pair lam).continuous.comp
            ((continuous_starAdd_pair lam).prodMk continuous_const))))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ⟨k, p⟩ ↦ by
          dsimp only; rw [norm_mul, norm_mul, ← mul_assoc]; gcongr; exact hhat.norm_le_seminorm ℂ _)
    have heq : (Function.uncurry F ∘ ⇑(starProdEquiv lam)) = fun z : Minkowski4 × Minkowski4 ↦
        fhat z.1 * (ghat z.2 * hhat (starAddInv lam (starAdd lam z.1 z.2) q)) := by
      ext ⟨k, p⟩; simp [Function.uncurry, F]
    exact ((measurePreserving_starProdEquiv lam).integrable_comp_emb
      (starProdEquiv lam).measurableEmbedding).mp (heq ▸ hprod_int)
  set c : ℂ := ((2 * Real.pi : ℝ) ^ 4 : ℂ)⁻¹
  have hLHS : c * ∫ r, (c * ∫ k, fhat k * ghat (starAddInv lam k r)) * hhat (starAddInv lam r q) =
      c ^ 2 * ∫ r, ∫ k, F k r := by
    have hpull : ∀ r, (c * ∫ k, fhat k * ghat (starAddInv lam k r)) * hhat (starAddInv lam r q) =
        c * ∫ k, F k r := fun r ↦ by rw [mul_assoc, ← integral_mul_const]; simp only [F, mul_assoc]
    simp_rw [hpull, integral_const_mul]; ring
  have hRHS : c * ∫ k, fhat k * (c * ∫ p, ghat p * hhat (starAddInv lam p (starAddInv lam k q)))
      = c ^ 2 * ∫ k, ∫ r, F k r := by
    have hinner : ∀ k, ∫ p, ghat p * hhat (starAddInv lam p (starAddInv lam k q)) =
        ∫ r, ghat (starAddInv lam k r) * hhat (starAddInv lam r q) := fun k ↦ by
      rw [← (measurePreserving_starAddEquiv lam k).integral_comp'
        (fun r ↦ ghat (starAddInv lam k r) * hhat (starAddInv lam r q))]
      exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
        simp [starAddInv_starAdd_assoc])
    simp_rw [hinner]
    have hswap : ∫ k, fhat k * (c * ∫ r, ghat (starAddInv lam k r) * hhat (starAddInv lam r q)) =
        c * ∫ k, ∫ r, F k r := by
      rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
      dsimp only; rw [mul_left_comm, ← integral_const_mul]
    rw [hswap]; ring
  rw [hLHS, hRHS, integral_integral_swap hF_int]

/-- Trace / cyclic pairing identity (`\label{Pairing}` L217): `∫ f ⋆ g = ∫ f * g`. -/
theorem integral_starProd_eq_integral_mul (lam : ℝ) (f g : 𝓢(Minkowski4, ℂ)) :
    ∫ x, starProd lam f g x = ∫ x, f x * g x := by
  have h0 : ∫ x, starProd lam f g x = minkFourierCLM (starProd lam f g) 0 :=
    (minkFourierCLM_apply_zero _).symm
  have h1 : ∫ x, f x * g x = minkFourierCLM (starProd 0 f g) 0 := by
    rw [minkFourierCLM_apply_zero]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (starProd_zero_apply f g x).symm)
  rw [h0, h1, minkFourierCLM_starProd, minkFourierCLM_starProd,
    starFourierCLM_apply, starFourierCLM_apply]; simp only [starAddInv_zero_right]

/-- Cyclicity of the deformed cubic integral (`\label{eq:delta-cyclic}` L269). -/
theorem integral_starProd_cyclic (lam : ℝ) (f g h : 𝓢(Minkowski4, ℂ)) :
    ∫ x, starProd lam (starProd lam f g) h x = ∫ x, starProd lam (starProd lam g h) f x := by
  rw [starProd_assoc, integral_starProd_eq_integral_mul]
  calc ∫ x, f x * starProd lam g h x = ∫ x, starProd lam g h x * f x :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
    _ = ∫ x, starProd lam (starProd lam g h) f x :=
        (integral_starProd_eq_integral_mul lam (starProd lam g h) f).symm

private lemma integrable_planeWave_starAdd (lam : ℝ) (f g : 𝓢(Minkowski4, ℂ)) (x : Minkowski4) :
    Integrable (Function.uncurry fun k p : Minkowski4 ↦
      minkFourierCLM f k * minkFourierCLM g p * planeWave (starAdd lam k p) x)
      (volume.prod volume) := by
  simp only [planeWave_def]
  exact (((minkFourierCLM f).integrable (μ := volume)).norm.mul_prod
    ((minkFourierCLM g).integrable (μ := volume)).norm).mono'
    ((((minkFourierCLM f).continuous.comp continuous_fst).mul
      ((minkFourierCLM g).continuous.comp continuous_snd)).mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_minkInner.comp
          ((continuous_starAdd_pair lam).prodMk continuous_const)))))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ⟨k, p⟩ ↦ by
      dsimp only [Function.uncurry]; rw [norm_mul, norm_mul,
        show -Complex.I * (minkInner (starAdd lam k p) x : ℂ) =
          ((-minkInner (starAdd lam k p) x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one])

/-- Fourier-plane-wave representation (`\label{PlWavesProduct}` L295):
`(f ⋆ g)(x) = (2π)⁻⁸ ∫_{k,p} f̂(k) ĝ(p) e_{k +_⋆ p}(x)`. -/
theorem starProd_eq_integral_planeWave (lam : ℝ) (f g : 𝓢(Minkowski4, ℂ)) (x : Minkowski4) :
    starProd lam f g x = ((2 * Real.pi : ℝ) ^ 8 : ℂ)⁻¹ *
      ∫ k, ∫ p, minkFourierCLM f k * minkFourierCLM g p * planeWave (starAdd lam k p) x := by
  rw [starProd_def, minkFourierInvCLM_apply]; simp only [starFourierCLM_apply]
  set fhat := minkFourierCLM f; set ghat := minkFourierCLM g
  set c : ℂ := ((2 * Real.pi : ℝ) ^ 4 : ℂ)⁻¹
  have hpull : ∫ q, planeWave q x * (c * ∫ k, fhat k * ghat (starAddInv lam k q)) =
      c * ∫ q, ∫ k, planeWave q x * (fhat k * ghat (starAddInv lam k q)) := by
    rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only; rw [mul_left_comm, ← integral_const_mul]
  have hF_int : Integrable (fun z : Minkowski4 × Minkowski4 ↦
      planeWave z.1 x * (fhat z.2 * ghat (starAddInv lam z.2 z.1))) (volume.prod volume) := by
    have h1 : (fun z : Minkowski4 × Minkowski4 ↦
        planeWave z.2 x * (fhat z.1 * ghat (starAddInv lam z.1 z.2))) ∘ starProdEquiv lam =
        Function.uncurry fun k p : Minkowski4 ↦
          fhat k * ghat p * planeWave (starAdd lam k p) x := by
      ext ⟨k, p⟩; simp [mul_comm]
    exact (Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mp
      (((measurePreserving_starProdEquiv lam).integrable_comp_emb
        (starProdEquiv lam).measurableEmbedding).mp (h1 ▸ integrable_planeWave_starAdd lam f g x))
  have hinner : ∀ k, ∫ q, planeWave q x * (fhat k * ghat (starAddInv lam k q)) =
      ∫ p, fhat k * ghat p * planeWave (starAdd lam k p) x := fun k ↦ by
    rw [← (measurePreserving_starAddEquiv lam k).integral_comp'
      (fun q ↦ planeWave q x * (fhat k * ghat (starAddInv lam k q)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [starAddEquiv_apply, starAddInv_starAdd]; ring
  rw [hpull, integral_integral_swap hF_int]; simp_rw [hinner]
  have hpow : c * c = ((2 * Real.pi : ℝ) ^ 8 : ℂ)⁻¹ := by
    dsimp [c]; rw [← mul_inv]; congr 1; push_cast; ring
  rw [← mul_assoc, hpow]

/-- Opposite-parameter commutativity `f ⋆_λ g = g ⋆_{-λ} f`. -/
theorem starProd_comm_neg_param (lam : ℝ) (f g : 𝓢(Minkowski4, ℂ)) :
    starProd lam f g = starProd (-lam) g f := by
  ext x; rw [starProd_eq_integral_planeWave, starProd_eq_integral_planeWave,
    integral_integral_swap (integrable_planeWave_starAdd lam f g x)]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦
    integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_))
  dsimp only; rw [starAdd_neg_param, mul_comm (minkFourierCLM f k)]

/-- Braided R-matrix momentum identity `R⁻¹(p, k) = (Λ(-2 k_z) p, Λ(2 p_z) k)` leaves `starAdd`
invariant (`\label{star}` L170–175). -/
@[simp] theorem starAdd_braided_swap (lam : ℝ) (k p : Minkowski4) :
    starAdd lam (lambdaRot lam (-(2 * k 3)) p) (lambdaRot lam (2 * p 3) k) = starAdd lam k p := by
  rw [starAdd_def, lambdaRot_apply_three, lambdaRot_apply_three, lambdaRot_apply_lambdaRot,
    lambdaRot_apply_lambdaRot, show k 3 + -(2 * k 3) = -k 3 by ring,
    show -p 3 + 2 * p 3 = p 3 by ring, add_comm, ← starAdd_def]

/-- Braided commutativity `f ⋆ g = μ ∘ F⁻¹ ∘ R⁻¹ (g ⊗ f)` in Fourier plane-wave form
(`\label{star}` L170–175). -/
theorem starProd_braided_comm (lam : ℝ) (f g : 𝓢(Minkowski4, ℂ)) (x : Minkowski4) :
    starProd lam f g x = ((2 * Real.pi : ℝ) ^ 8 : ℂ)⁻¹ *
      ∫ p, ∫ k, minkFourierCLM g p * minkFourierCLM f k *
        planeWave (starAdd lam (lambdaRot lam (-(2 * k 3)) p) (lambdaRot lam (2 * p 3) k)) x := by
  rw [starProd_eq_integral_planeWave,
    integral_integral_swap (integrable_planeWave_starAdd lam f g x)]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦
    integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_))
  dsimp only; rw [starAdd_braided_swap, mul_comm (minkFourierCLM f k)]

/-- Translation momentum operator `P₀ = i ∂_t` and `P_j = -i ∂_j` (`j = 1, 2, 3`) on
`𝓢(Minkowski4, ℂ)`. -/
def momOpCLM (μ : Fin 4) : 𝓢(Minkowski4, ℂ) →L[ℂ] 𝓢(Minkowski4, ℂ) := match μ with
  | 0 => Complex.I • derivMinkCLM 0 | 1 => (-Complex.I) • derivMinkCLM 1
  | 2 => (-Complex.I) • derivMinkCLM 2 | 3 => (-Complex.I) • derivMinkCLM 3

theorem momOpCLM_def (μ : Fin 4) : momOpCLM μ = match μ with
    | 0 => Complex.I • derivMinkCLM 0 | 1 => (-Complex.I) • derivMinkCLM 1
    | 2 => (-Complex.I) • derivMinkCLM 2 | 3 => (-Complex.I) • derivMinkCLM 3 := by rfl

@[simp] theorem minkFourierCLM_momOpCLM (μ : Fin 4) (f : 𝓢(Minkowski4, ℂ)) (k : Minkowski4) :
    minkFourierCLM (momOpCLM μ f) k = (k μ : ℂ) * minkFourierCLM f k := by
  have hderiv : ∀ ν : Fin 4, minkFourierCLM (derivMinkCLM ν f) k =
      -Complex.I * (minkMetricOp k ν : ℂ) * minkFourierCLM f k := fun ν ↦ by
    rw [minkFourierCLM_def, derivMinkCLM_def, LineDeriv.lineDerivOpCLM_apply,
      SchwartzMap.fourierInv_lineDerivOp_eq]
    have hi : Function.HasTemperateGrowth (inner ℝ · (EuclideanSpace.single ν (1 : ℝ))) :=
      ((innerSL ℝ).flip (EuclideanSpace.single ν (1 : ℝ))).hasTemperateGrowth
    rw [smul_apply, smul_eq_mul, SchwartzMap.smulLeftCLM_apply_apply hi, Complex.real_smul,
      EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial, ← mul_assoc]
    simp only [PiLp.smul_apply, smul_eq_mul, minkFourierCLM_def]
    push_cast; field_simp [Real.pi_ne_zero]
  match μ with
  | 0 =>
    simp only [momOpCLM_def, ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul, hderiv,
      minkMetricOp_apply_zero]
    linear_combination -(k 0 : ℂ) * minkFourierCLM f k * Complex.I_sq
  | 1 =>
    simp only [momOpCLM_def, ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul, hderiv,
      minkMetricOp_apply_one, Complex.ofReal_neg]
    linear_combination -(k 1 : ℂ) * minkFourierCLM f k * Complex.I_sq
  | 2 =>
    simp only [momOpCLM_def, ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul, hderiv,
      minkMetricOp_apply_two, Complex.ofReal_neg]
    linear_combination -(k 2 : ℂ) * minkFourierCLM f k * Complex.I_sq
  | 3 =>
    simp only [momOpCLM_def, ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul, hderiv,
      minkMetricOp_apply_three, Complex.ofReal_neg]
    linear_combination -(k 3 : ℂ) * minkFourierCLM f k * Complex.I_sq

private lemma hasTemperateGrowth_cos_pz (lam : ℝ) :
    Function.HasTemperateGrowth (fun k : Minkowski4 ↦ (Real.cos (lam / 2 * k 3) : ℂ)) :=
  Complex.ofRealCLM.hasTemperateGrowth.comp (Real.hasTemperateGrowth_cos.comp
    ((lam / 2) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasTemperateGrowth)

private lemma hasTemperateGrowth_sin_pz (lam : ℝ) :
    Function.HasTemperateGrowth (fun k : Minkowski4 ↦ (Real.sin (lam / 2 * k 3) : ℂ)) :=
  Complex.ofRealCLM.hasTemperateGrowth.comp (Real.hasTemperateGrowth_sin.comp
    ((lam / 2) • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasTemperateGrowth)

/-- Twist operator `cos ((λ / 2) P_z)` on `𝓢(Minkowski4, ℂ)`. -/
def cosPzOpCLM (lam : ℝ) : 𝓢(Minkowski4, ℂ) →L[ℂ] 𝓢(Minkowski4, ℂ) := minkFourierInvCLM ∘L
  (SchwartzMap.smulLeftCLM ℂ (fun k : Minkowski4 ↦ (Real.cos (lam / 2 * k 3) : ℂ))) ∘L
  minkFourierCLM

theorem cosPzOpCLM_def (lam : ℝ) : cosPzOpCLM lam = minkFourierInvCLM ∘L
    (SchwartzMap.smulLeftCLM ℂ (fun k : Minkowski4 ↦ (Real.cos (lam / 2 * k 3) : ℂ))) ∘L
    minkFourierCLM := by rfl

/-- Twist operator `sin ((λ / 2) P_z)` on `𝓢(Minkowski4, ℂ)`. -/
def sinPzOpCLM (lam : ℝ) : 𝓢(Minkowski4, ℂ) →L[ℂ] 𝓢(Minkowski4, ℂ) := minkFourierInvCLM ∘L
  (SchwartzMap.smulLeftCLM ℂ (fun k : Minkowski4 ↦ (Real.sin (lam / 2 * k 3) : ℂ))) ∘L
  minkFourierCLM

theorem sinPzOpCLM_def (lam : ℝ) : sinPzOpCLM lam = minkFourierInvCLM ∘L
    (SchwartzMap.smulLeftCLM ℂ (fun k : Minkowski4 ↦ (Real.sin (lam / 2 * k 3) : ℂ))) ∘L
    minkFourierCLM := by rfl

@[simp] theorem minkFourierCLM_cosPzOpCLM (lam : ℝ) (f : 𝓢(Minkowski4, ℂ)) (k : Minkowski4) :
    minkFourierCLM (cosPzOpCLM lam f) k = (Real.cos (lam / 2 * k 3) : ℂ) * minkFourierCLM f k := by
  rw [cosPzOpCLM_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    minkFourierCLM_minkFourierInvCLM,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cos_pz lam), smul_eq_mul]

@[simp] theorem minkFourierCLM_sinPzOpCLM (lam : ℝ) (f : 𝓢(Minkowski4, ℂ)) (k : Minkowski4) :
    minkFourierCLM (sinPzOpCLM lam f) k = (Real.sin (lam / 2 * k 3) : ℂ) * minkFourierCLM f k := by
  rw [sinPzOpCLM_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    minkFourierCLM_minkFourierInvCLM,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_sin_pz lam), smul_eq_mul]

private lemma eq_of_minkFourierCLM_eq {f g : 𝓢(Minkowski4, ℂ)}
    (h : ∀ q, minkFourierCLM f q = minkFourierCLM g q) : f = g := by
  rw [← minkFourierInvCLM_minkFourierCLM f, ← minkFourierInvCLM_minkFourierCLM g]
  congr 1; ext q; exact h q

private lemma twistedPoincareCoproduct_linear (lam : ℝ) (μ : Fin 4)
    (hcoord : ∀ k q : Minkowski4, q μ = k μ + starAddInv lam k q μ)
    (f g : 𝓢(Minkowski4, ℂ)) : momOpCLM μ (starProd lam f g) =
      starProd lam (momOpCLM μ f) g + starProd lam f (momOpCLM μ g) := by
  refine eq_of_minkFourierCLM_eq fun q ↦ ?_
  have h1 := integrable_starFourier_integrand lam (minkFourierCLM (momOpCLM μ f))
    (minkFourierCLM g) q
  have h2 := integrable_starFourier_integrand lam (minkFourierCLM f)
    (minkFourierCLM (momOpCLM μ g)) q
  simp only [ContinuousLinearMap.map_add, add_apply, minkFourierCLM_momOpCLM,
    minkFourierCLM_starProd, starFourierCLM_apply] at h1 h2 ⊢
  rw [mul_left_comm (q μ : ℂ), ← integral_const_mul, ← mul_add, ← integral_add h1 h2]
  congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun k ↦ by
    rw [hcoord k q, Complex.ofReal_add]; ring)

private lemma twistedPoincareCoproduct_combo4 (lam : ℝ) (μ : Fin 4) (s₃ s₄ : ℂ)
    (f₁ g₁ f₂ g₂ f₃ g₃ f₄ g₄ f g : 𝓢(Minkowski4, ℂ))
    (hinteg : ∀ k q : Minkowski4,
      (q μ : ℂ) * (minkFourierCLM f k * minkFourierCLM g (starAddInv lam k q)) =
        minkFourierCLM f₁ k * minkFourierCLM g₁ (starAddInv lam k q) +
        minkFourierCLM f₂ k * minkFourierCLM g₂ (starAddInv lam k q) +
        s₃ * (minkFourierCLM f₃ k * minkFourierCLM g₃ (starAddInv lam k q)) +
        s₄ * (minkFourierCLM f₄ k * minkFourierCLM g₄ (starAddInv lam k q))) :
    momOpCLM μ (starProd lam f g) = starProd lam f₁ g₁ + starProd lam f₂ g₂ +
      s₃ • starProd lam f₃ g₃ + s₄ • starProd lam f₄ g₄ := by
  refine eq_of_minkFourierCLM_eq fun q ↦ ?_
  simp only [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, add_apply, smul_apply,
    smul_eq_mul, minkFourierCLM_momOpCLM, minkFourierCLM_starProd, starFourierCLM_apply]
  let F₁ : Minkowski4 → ℂ := fun k ↦ minkFourierCLM f₁ k * minkFourierCLM g₁ (starAddInv lam k q)
  let F₂ : Minkowski4 → ℂ := fun k ↦ minkFourierCLM f₂ k * minkFourierCLM g₂ (starAddInv lam k q)
  let F₃ : Minkowski4 → ℂ :=
    fun k ↦ s₃ * (minkFourierCLM f₃ k * minkFourierCLM g₃ (starAddInv lam k q))
  let F₄ : Minkowski4 → ℂ :=
    fun k ↦ s₄ * (minkFourierCLM f₄ k * minkFourierCLM g₄ (starAddInv lam k q))
  have hi1 : Integrable F₁ := integrable_starFourier_integrand lam _ _ q
  have hi2 : Integrable F₂ := integrable_starFourier_integrand lam _ _ q
  have hi3 : Integrable F₃ := (integrable_starFourier_integrand lam _ _ q).const_mul s₃
  have hi4 : Integrable F₄ := (integrable_starFourier_integrand lam _ _ q).const_mul s₄
  have hi12 : Integrable (fun k ↦ F₁ k + F₂ k) := hi1.add hi2
  have hi123 : Integrable (fun k ↦ F₁ k + F₂ k + F₃ k) := hi12.add hi3
  have hsum : (((∫ k, F₁ k) + ∫ k, F₂ k) + ∫ k, F₃ k) + ∫ k, F₄ k =
      ∫ k, F₁ k + F₂ k + F₃ k + F₄ k := by
    rw [← integral_add hi1 hi2, ← integral_add hi12 hi3, ← integral_add hi123 hi4]
  rw [mul_left_comm (q μ : ℂ), ← integral_const_mul (q μ : ℂ), mul_left_comm s₃,
    mul_left_comm s₄, ← integral_const_mul s₃, ← integral_const_mul s₄,
    ← mul_add, ← mul_add, ← mul_add]
  change _ = ((2 * Real.pi : ℝ) ^ 4 : ℂ)⁻¹ *
    ((((∫ k, F₁ k) + ∫ k, F₂ k) + ∫ k, F₃ k) + ∫ k, F₄ k)
  rw [hsum]; congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun k ↦ hinteg k q)

/-- Twisted Poincaré coproduct for `P_t` (`\label{TwistedPoincareCoproduct}` L180). -/
theorem twistedPoincareCoproduct_zero (lam : ℝ) (f g : 𝓢(Minkowski4, ℂ)) :
    momOpCLM 0 (starProd lam f g) =
      starProd lam (momOpCLM 0 f) g + starProd lam f (momOpCLM 0 g) :=
  twistedPoincareCoproduct_linear lam 0 (fun k q ↦ by
    have h := congrArg (fun v : Minkowski4 ↦ v 0) (starAdd_starAddInv lam k q)
    rw [starAdd_apply_zero] at h; exact h.symm) f g

/-- Twisted Poincaré coproduct for `P_z` (`\label{TwistedPoincareCoproduct}` L181). -/
theorem twistedPoincareCoproduct_three (lam : ℝ) (f g : 𝓢(Minkowski4, ℂ)) :
    momOpCLM 3 (starProd lam f g) =
      starProd lam (momOpCLM 3 f) g + starProd lam f (momOpCLM 3 g) :=
  twistedPoincareCoproduct_linear lam 3 (fun k q ↦ by
    have h := congrArg (fun v : Minkowski4 ↦ v 3) (starAdd_starAddInv lam k q)
    rw [starAdd_apply_three] at h; exact h.symm) f g

/-- Twisted Poincaré coproduct for `P_x` (`\label{TwistedPoincareCoproduct}` L182–185). -/
theorem twistedPoincareCoproduct_one (lam : ℝ) (f g : 𝓢(Minkowski4, ℂ)) :
    momOpCLM 1 (starProd lam f g) =
      starProd lam (momOpCLM 1 f) (cosPzOpCLM lam g) +
        starProd lam (cosPzOpCLM lam f) (momOpCLM 1 g) +
        starProd lam (momOpCLM 2 f) (sinPzOpCLM lam g) -
        starProd lam (sinPzOpCLM lam f) (momOpCLM 2 g) := by
  have hc := twistedPoincareCoproduct_combo4 lam 1 1 (-1)
    (momOpCLM 1 f) (cosPzOpCLM lam g) (cosPzOpCLM lam f) (momOpCLM 1 g)
    (momOpCLM 2 f) (sinPzOpCLM lam g) (sinPzOpCLM lam f) (momOpCLM 2 g) f g fun k q ↦ by
    have hq' := congrArg (fun v : Minkowski4 ↦ v 1) (starAdd_starAddInv lam k q)
    simp only [starAdd_def, PiLp.add_apply, lambdaRot_apply_one] at hq'
    simp only [minkFourierCLM_momOpCLM, minkFourierCLM_cosPzOpCLM, minkFourierCLM_sinPzOpCLM]
    rw [← hq', show lam / 2 * (-k 3) = -(lam / 2 * k 3) by ring, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  simpa only [one_smul, neg_one_smul, ← sub_eq_add_neg] using hc

/-- Twisted Poincaré coproduct for `P_y` (`\label{TwistedPoincareCoproduct}` L186–189). -/
theorem twistedPoincareCoproduct_two (lam : ℝ) (f g : 𝓢(Minkowski4, ℂ)) :
    momOpCLM 2 (starProd lam f g) =
      starProd lam (momOpCLM 2 f) (cosPzOpCLM lam g) +
        starProd lam (cosPzOpCLM lam f) (momOpCLM 2 g) -
        starProd lam (momOpCLM 1 f) (sinPzOpCLM lam g) +
        starProd lam (sinPzOpCLM lam f) (momOpCLM 1 g) := by
  have hc := twistedPoincareCoproduct_combo4 lam 2 (-1) 1
    (momOpCLM 2 f) (cosPzOpCLM lam g) (cosPzOpCLM lam f) (momOpCLM 2 g)
    (momOpCLM 1 f) (sinPzOpCLM lam g) (sinPzOpCLM lam f) (momOpCLM 1 g) f g fun k q ↦ by
    have hq' := congrArg (fun v : Minkowski4 ↦ v 2) (starAdd_starAddInv lam k q)
    simp only [starAdd_def, PiLp.add_apply, lambdaRot_apply_two] at hq'
    simp only [minkFourierCLM_momOpCLM, minkFourierCLM_cosPzOpCLM, minkFourierCLM_sinPzOpCLM]
    rw [← hq', show lam / 2 * (-k 3) = -(lam / 2 * k 3) by ring, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  simpa only [one_smul, neg_one_smul, ← sub_eq_add_neg] using hc

end Papers.arxiv_2604_28114

end
