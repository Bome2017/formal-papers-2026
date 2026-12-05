module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, Marta Reboiro, "Bounded
   Dyson maps and cavity-driven transitions in a time-dependent non-Hermitian spin-boson model",
   arXiv:2605.20019 (v2), https://arxiv.org/abs/2605.20019v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20019.Defs
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Bosonic Squeezing and Spatial Dilation Operators

This module formalizes the unitary squeezing operator $S_\kappa = \exp[\kappa(b^{\dagger 2} -
b^2)/2]$ and spatial dilation operator $(U_\ell f)(x) = \sqrt{\ell}\, f(\ell x)$ on
`BosonSpace` and `BosonSchwartz`, establishing Bogoliubov conjugation identities, formal
skew-adjointness of the generator, and $L^2$ differentiability on Schwartz states under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2605_20019

open MeasureTheory
open scoped InnerProductSpace SchwartzMap Topology

/-! ## 1. Spatial Dilation and Squeezing on `BosonSpace` -/

section LpSqueeze

private lemma quasiMeasurePreserving_mul_left {ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    QuasiMeasurePreserving (fun x : ℝ ↦ ℓ * x) volume volume := by
  refine ⟨(measurable_const_mul ℓ).aemeasurable, ?_⟩
  have hmap := Measure.map_addHaar_smul (μ := (volume : Measure ℝ)) hℓ
  simp only [smul_eq_mul] at hmap; rw [hmap]
  exact (Measure.AbsolutelyContinuous.refl _).smul_left _

private lemma sqrt_mul_sqrt_eq_one {ℓ₁ ℓ₂ : ℝ} (hℓ₂ : 0 ≤ ℓ₂) (h12 : ℓ₁ * ℓ₂ = 1) :
    (Real.sqrt ℓ₂ : ℂ) * (Real.sqrt ℓ₁ : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul hℓ₂, mul_comm, h12, Real.sqrt_one, Complex.ofReal_one]

private lemma memLp_bosonDilation {ℓ : ℝ} (hℓ : 0 < ℓ) (f : BosonSpace) :
    MemLp (fun x : ℝ ↦ (Real.sqrt ℓ : ℂ) * f (ℓ * x)) 2 volume := by
  have hae := (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
    (quasiMeasurePreserving_mul_left hℓ.ne')
  have hsq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  exact ((memLp_two_iff_integrable_sq_norm hae).mpr (hsq.comp_mul_left' hℓ.ne')).const_mul _

private noncomputable def bosonDilationFun {ℓ : ℝ} (hℓ : 0 < ℓ) (f : BosonSpace) : BosonSpace :=
  (memLp_bosonDilation hℓ f).toLp (fun x : ℝ ↦ (Real.sqrt ℓ : ℂ) * f (ℓ * x))

private lemma coeFn_bosonDilationFun {ℓ : ℝ} (hℓ : 0 < ℓ) (f : BosonSpace) :
    ⇑(bosonDilationFun hℓ f) =ᵐ[volume] fun x : ℝ ↦ (Real.sqrt ℓ : ℂ) * f (ℓ * x) :=
  (memLp_bosonDilation hℓ f).coeFn_toLp

private lemma bosonDilationFun_comp_inv {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂)
    (h12 : ℓ₁ * ℓ₂ = 1) (f : BosonSpace) :
    bosonDilationFun hℓ₂ (bosonDilationFun hℓ₁ f) = f := by
  apply Lp.ext
  filter_upwards [coeFn_bosonDilationFun hℓ₂ (bosonDilationFun hℓ₁ f),
    (quasiMeasurePreserving_mul_left hℓ₂.ne').ae_eq_comp
      (coeFn_bosonDilationFun hℓ₁ f)] with x h1 h2
  simp only [Function.comp_apply] at h2
  rw [h1, h2, show ℓ₁ * (ℓ₂ * x) = x by rw [← mul_assoc, h12, one_mul], ← mul_assoc,
    sqrt_mul_sqrt_eq_one hℓ₂.le h12, one_mul]

private noncomputable def bosonDilationLinearEquiv (ℓ : ℝ) (hℓ : 0 < ℓ) :
    BosonSpace ≃ₗ[ℂ] BosonSpace where
  toFun := bosonDilationFun hℓ
  invFun := bosonDilationFun (inv_pos.mpr hℓ)
  map_add' f g := by
    apply Lp.ext; filter_upwards [coeFn_bosonDilationFun hℓ (f + g),
      Lp.coeFn_add (bosonDilationFun hℓ f) (bosonDilationFun hℓ g),
      coeFn_bosonDilationFun hℓ f, coeFn_bosonDilationFun hℓ g,
      (quasiMeasurePreserving_mul_left hℓ.ne').ae_eq_comp (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
    simp only [Pi.add_apply, Function.comp_apply] at h2 h5 ⊢; rw [h1, h2, h3, h4, h5]; ring
  map_smul' c f := by
    apply Lp.ext; filter_upwards [coeFn_bosonDilationFun hℓ (c • f),
      Lp.coeFn_smul c (bosonDilationFun hℓ f), coeFn_bosonDilationFun hℓ f,
      (quasiMeasurePreserving_mul_left hℓ.ne').ae_eq_comp (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at h2 h4 ⊢
    rw [h1, h2, h3, h4]; ring
  left_inv f := bosonDilationFun_comp_inv hℓ (inv_pos.mpr hℓ) (mul_inv_cancel₀ hℓ.ne') f
  right_inv f := bosonDilationFun_comp_inv (inv_pos.mpr hℓ) hℓ (inv_mul_cancel₀ hℓ.ne') f

private lemma inner_bosonDilationFun {ℓ : ℝ} (hℓ : 0 < ℓ) (f g : BosonSpace) :
    ⟪bosonDilationFun hℓ f, bosonDilationFun hℓ g⟫_ℂ = ⟪f, g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  have h1 : (∫ x : ℝ, ⟪bosonDilationFun hℓ f x, bosonDilationFun hℓ g x⟫_ℂ) =
      ∫ x : ℝ, (ℓ : ℂ) * ⟪f (ℓ * x), g (ℓ * x)⟫_ℂ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_bosonDilationFun hℓ f, coeFn_bosonDilationFun hℓ g] with x hx1 hx2
    rw [hx1, hx2]; simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    have hsq : (Real.sqrt ℓ : ℂ) * (Real.sqrt ℓ : ℂ) = (ℓ : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hℓ.le]
    rw [← hsq]; ring
  rw [h1, integral_const_mul, Measure.integral_comp_mul_left (fun y : ℝ ↦ ⟪f y, g y⟫_ℂ) ℓ,
    abs_of_pos (inv_pos.mpr hℓ), ← Complex.coe_smul, smul_eq_mul, ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ hℓ.ne', Complex.ofReal_one, one_mul]

/-- Unitary spatial dilation $(U_\ell f)(x) = \sqrt{\ell}\, f(\ell x)$ on `BosonSpace`. -/
noncomputable def bosonDilationLp (ℓ : ℝ) (hℓ : 0 < ℓ) : BosonSpace ≃ₗᵢ[ℂ] BosonSpace :=
  (bosonDilationLinearEquiv ℓ hℓ).isometryOfInner (inner_bosonDilationFun hℓ)

/-- Almost-everywhere evaluation formula for `bosonDilationLp`. -/
theorem coeFn_bosonDilationLp_ae (ℓ : ℝ) (hℓ : 0 < ℓ) (f : BosonSpace) :
    ⇑(bosonDilationLp ℓ hℓ f) =ᵐ[volume] fun x : ℝ ↦ (Real.sqrt ℓ : ℂ) * f (ℓ * x) := by
  exact coeFn_bosonDilationFun hℓ f

/-- Unit dilation `ℓ = 1` is the identity operator on `BosonSpace`. -/
theorem bosonDilationLp_one :
    bosonDilationLp 1 one_pos = LinearIsometryEquiv.refl ℂ BosonSpace := by
  ext f; filter_upwards [coeFn_bosonDilationLp_ae 1 one_pos f] with x hx; simpa using hx

/-- Group law `(U_{ℓ₁}).trans (U_{ℓ₂}) = U_{ℓ₁ * ℓ₂}` for `bosonDilationLp`. -/
theorem bosonDilationLp_trans {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) :
    (bosonDilationLp ℓ₁ hℓ₁).trans (bosonDilationLp ℓ₂ hℓ₂) =
      bosonDilationLp (ℓ₁ * ℓ₂) (mul_pos hℓ₁ hℓ₂) := by
  ext f; filter_upwards [coeFn_bosonDilationLp_ae ℓ₂ hℓ₂ (bosonDilationLp ℓ₁ hℓ₁ f),
    (quasiMeasurePreserving_mul_left hℓ₂.ne').ae_eq_comp (coeFn_bosonDilationLp_ae ℓ₁ hℓ₁ f),
    coeFn_bosonDilationLp_ae (ℓ₁ * ℓ₂) (mul_pos hℓ₁ hℓ₂) f] with x h1 h2 h3
  dsimp only [Function.comp_apply] at h2
  rw [LinearIsometryEquiv.trans_apply, h1, h2, h3, Real.sqrt_mul hℓ₁.le, Complex.ofReal_mul]
  ring_nf

/-- Inverse of `bosonDilationLp ℓ` is `bosonDilationLp ℓ⁻¹`. -/
theorem bosonDilationLp_symm {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (bosonDilationLp ℓ hℓ).symm = bosonDilationLp ℓ⁻¹ (inv_pos.mpr hℓ) := by ext f; rfl

/-- Unitary bosonic squeezing operator $S_\kappa = U_{\exp(-\kappa)}$ on `BosonSpace`. -/
noncomputable def bosonSqueezeLp (κ : ℝ) : BosonSpace ≃ₗᵢ[ℂ] BosonSpace :=
  bosonDilationLp (Real.exp (-κ)) (Real.exp_pos (-κ))

theorem bosonSqueezeLp_def (κ : ℝ) :
    bosonSqueezeLp κ = bosonDilationLp (Real.exp (-κ)) (Real.exp_pos (-κ)) := by rfl

private lemma sqrt_exp_neg (κ : ℝ) : Real.sqrt (Real.exp (-κ)) = Real.exp (-κ / 2) := by
  rw [show Real.exp (-κ) = Real.exp (-κ / 2) ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring,
    Real.sqrt_sq (Real.exp_pos _).le]

/-- Almost-everywhere evaluation formula for `bosonSqueezeLp`. -/
theorem coeFn_bosonSqueezeLp_ae (κ : ℝ) (f : BosonSpace) :
    ⇑(bosonSqueezeLp κ f) =ᵐ[volume]
      fun x : ℝ ↦ (Real.exp (-κ / 2) : ℂ) * f (Real.exp (-κ) * x) := by
  filter_upwards [coeFn_bosonDilationLp_ae (Real.exp (-κ)) (Real.exp_pos (-κ)) f] with x hx
  simpa [bosonSqueezeLp_def, sqrt_exp_neg κ] using hx

/-- `bosonSqueezeLp 0` is the identity on `BosonSpace`. -/
theorem bosonSqueezeLp_zero : bosonSqueezeLp 0 = LinearIsometryEquiv.refl ℂ BosonSpace := by
  rw [bosonSqueezeLp_def]; simpa using bosonDilationLp_one

@[simp] theorem bosonSqueezeLp_zero_apply (f : BosonSpace) : bosonSqueezeLp 0 f = f := by
  rw [bosonSqueezeLp_zero]; rfl

/-- One-parameter unitary group law `(S_{κ₁}).trans (S_{κ₂}) = S_{κ₁ + κ₂}`. -/
theorem bosonSqueezeLp_add (κ₁ κ₂ : ℝ) :
    (bosonSqueezeLp κ₁).trans (bosonSqueezeLp κ₂) = bosonSqueezeLp (κ₁ + κ₂) := by
  rw [bosonSqueezeLp_def, bosonSqueezeLp_def, bosonSqueezeLp_def, bosonDilationLp_trans]
  congr 1; rw [← Real.exp_add]; congr 1; ring

@[simp] theorem bosonSqueezeLp_add_apply (κ₁ κ₂ : ℝ) (f : BosonSpace) :
    bosonSqueezeLp κ₂ (bosonSqueezeLp κ₁ f) = bosonSqueezeLp (κ₁ + κ₂) f := by
  rw [← LinearIsometryEquiv.trans_apply, bosonSqueezeLp_add]

/-- Inverse of `bosonSqueezeLp κ` is `bosonSqueezeLp (-κ)`. -/
theorem bosonSqueezeLp_symm (κ : ℝ) : (bosonSqueezeLp κ).symm = bosonSqueezeLp (-κ) := by
  rw [bosonSqueezeLp_def, bosonSqueezeLp_def, bosonDilationLp_symm]; congr 1
  rw [← Real.exp_neg, neg_neg]

/-- Unitarity / adjoint relation `S_κ† = S_{-κ}` on `BosonSpace`. -/
theorem bosonSqueezeLp_adjoint (κ : ℝ) :
    (bosonSqueezeLp κ).toContinuousLinearEquiv.toContinuousLinearMap.adjoint =
      (bosonSqueezeLp (-κ)).toContinuousLinearEquiv.toContinuousLinearMap := by
  rw [LinearIsometryEquiv.adjoint_eq_symm, bosonSqueezeLp_symm]

end LpSqueeze

/-! ## 2. Spatial Dilation and Squeezing on `BosonSchwartz` -/

section SchwartzSqueeze

private noncomputable def bosonDilationSchwartzCLM (ℓ : ℝ) (hℓ : 0 < ℓ) :
    BosonSchwartz →L[ℂ] BosonSchwartz :=
  (Real.sqrt ℓ : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 ℓ hℓ.ne'))

private lemma bosonDilationSchwartzCLM_comp_inv {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂)
    (h12 : ℓ₁ * ℓ₂ = 1) (f : BosonSchwartz) :
    bosonDilationSchwartzCLM ℓ₂ hℓ₂ (bosonDilationSchwartzCLM ℓ₁ hℓ₁ f) = f := by
  ext x; simp only [bosonDilationSchwartzCLM, smul_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, smul_eq_mul]
  change (Real.sqrt ℓ₂ : ℂ) * ((Real.sqrt ℓ₁ : ℂ) * f (ℓ₁ * (ℓ₂ * x))) = f x
  rw [show ℓ₁ * (ℓ₂ * x) = x by rw [← mul_assoc, h12, one_mul], ← mul_assoc,
    sqrt_mul_sqrt_eq_one hℓ₂.le h12, one_mul]

/-- Spatial dilation $(U_\ell f)(x) = \sqrt{\ell}\, f(\ell x)$ on `BosonSchwartz`. -/
noncomputable def bosonDilationSchwartz (ℓ : ℝ) (hℓ : 0 < ℓ) :
    BosonSchwartz ≃L[ℂ] BosonSchwartz where
  toLinearEquiv :=
    { toFun := bosonDilationSchwartzCLM ℓ hℓ
      invFun := bosonDilationSchwartzCLM ℓ⁻¹ (inv_pos.mpr hℓ)
      map_add' := map_add (bosonDilationSchwartzCLM ℓ hℓ)
      map_smul' := map_smul (bosonDilationSchwartzCLM ℓ hℓ)
      left_inv := bosonDilationSchwartzCLM_comp_inv hℓ (inv_pos.mpr hℓ) (mul_inv_cancel₀ hℓ.ne')
      right_inv := bosonDilationSchwartzCLM_comp_inv (inv_pos.mpr hℓ) hℓ (inv_mul_cancel₀ hℓ.ne') }
  continuous_toFun := (bosonDilationSchwartzCLM ℓ hℓ).continuous
  continuous_invFun := (bosonDilationSchwartzCLM ℓ⁻¹ (inv_pos.mpr hℓ)).continuous

/-- Underlying continuous linear map form of `bosonDilationSchwartz`. -/
theorem bosonDilationSchwartz_toContinuousLinearMap (ℓ : ℝ) (hℓ : 0 < ℓ) :
    (bosonDilationSchwartz ℓ hℓ : BosonSchwartz →L[ℂ] BosonSchwartz) =
      (Real.sqrt ℓ : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft (Units.mk0 ℓ hℓ.ne')) := by rfl

/-- Pointwise evaluation of `bosonDilationSchwartz`. -/
@[simp] theorem bosonDilationSchwartz_apply (ℓ : ℝ) (hℓ : 0 < ℓ) (f : BosonSchwartz) (x : ℝ) :
    bosonDilationSchwartz ℓ hℓ f x = (Real.sqrt ℓ : ℂ) * f (ℓ * x) := by
  change (bosonDilationSchwartzCLM ℓ hℓ f) x = _
  simp only [bosonDilationSchwartzCLM, smul_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, smul_eq_mul]; rfl

/-- Unit dilation `ℓ = 1` is the identity on `BosonSchwartz`. -/
theorem bosonDilationSchwartz_one :
    bosonDilationSchwartz 1 one_pos = ContinuousLinearEquiv.refl ℂ BosonSchwartz := by ext f x; simp

/-- Group law `(U_{ℓ₁}).trans (U_{ℓ₂}) = U_{ℓ₁ * ℓ₂}` on `BosonSchwartz`. -/
theorem bosonDilationSchwartz_trans {ℓ₁ ℓ₂ : ℝ} (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) :
    (bosonDilationSchwartz ℓ₁ hℓ₁).trans (bosonDilationSchwartz ℓ₂ hℓ₂) =
      bosonDilationSchwartz (ℓ₁ * ℓ₂) (mul_pos hℓ₁ hℓ₂) := by
  ext f x; simp only [ContinuousLinearEquiv.trans_apply, bosonDilationSchwartz_apply,
    Real.sqrt_mul hℓ₁.le, Complex.ofReal_mul]; ring_nf

/-- Inverse of `bosonDilationSchwartz ℓ` is `bosonDilationSchwartz ℓ⁻¹`. -/
theorem bosonDilationSchwartz_symm {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (bosonDilationSchwartz ℓ hℓ).symm = bosonDilationSchwartz ℓ⁻¹ (inv_pos.mpr hℓ) := by
  ext f x; rfl

/-- Compatibility of `bosonDilationSchwartz` with `SchwartzMap.toLp`. -/
@[simp] theorem bosonDilationSchwartz_toLp (ℓ : ℝ) (hℓ : 0 < ℓ) (f : BosonSchwartz) :
    (bosonDilationSchwartz ℓ hℓ f).toLp 2 volume = bosonDilationLp ℓ hℓ (f.toLp 2 volume) := by
  apply Lp.ext; filter_upwards [(bosonDilationSchwartz ℓ hℓ f).coeFn_toLp 2 volume,
    coeFn_bosonDilationLp_ae ℓ hℓ (f.toLp 2 volume),
    (quasiMeasurePreserving_mul_left hℓ.ne').ae_eq_comp (f.coeFn_toLp 2 volume)] with x h1 h2 h3
  dsimp only [Function.comp_apply] at h3; rw [h1, h2, bosonDilationSchwartz_apply, h3]

/-- Bosonic squeezing operator $S_\kappa = U_{\exp(-\kappa)}$ on `BosonSchwartz`. -/
noncomputable def bosonSqueezeSchwartz (κ : ℝ) : BosonSchwartz ≃L[ℂ] BosonSchwartz :=
  bosonDilationSchwartz (Real.exp (-κ)) (Real.exp_pos (-κ))

theorem bosonSqueezeSchwartz_def (κ : ℝ) :
    bosonSqueezeSchwartz κ = bosonDilationSchwartz (Real.exp (-κ)) (Real.exp_pos (-κ)) := by rfl

/-- Pointwise evaluation of `bosonSqueezeSchwartz`. -/
@[simp] theorem bosonSqueezeSchwartz_apply (κ : ℝ) (f : BosonSchwartz) (x : ℝ) :
    bosonSqueezeSchwartz κ f x = (Real.exp (-κ / 2) : ℂ) * f (Real.exp (-κ) * x) := by
  rw [bosonSqueezeSchwartz_def, bosonDilationSchwartz_apply, sqrt_exp_neg]

/-- `bosonSqueezeSchwartz 0` is the identity on `BosonSchwartz`. -/
theorem bosonSqueezeSchwartz_zero :
    bosonSqueezeSchwartz 0 = ContinuousLinearEquiv.refl ℂ BosonSchwartz := by
  rw [bosonSqueezeSchwartz_def]; simpa using bosonDilationSchwartz_one

@[simp] theorem bosonSqueezeSchwartz_zero_apply (f : BosonSchwartz) :
    bosonSqueezeSchwartz 0 f = f := by rw [bosonSqueezeSchwartz_zero]; rfl

/-- Group law `(S_{κ₁}).trans (S_{κ₂}) = S_{κ₁ + κ₂}` on `BosonSchwartz`. -/
theorem bosonSqueezeSchwartz_add (κ₁ κ₂ : ℝ) :
    (bosonSqueezeSchwartz κ₁).trans (bosonSqueezeSchwartz κ₂) = bosonSqueezeSchwartz (κ₁ + κ₂) := by
  rw [bosonSqueezeSchwartz_def, bosonSqueezeSchwartz_def, bosonSqueezeSchwartz_def,
    bosonDilationSchwartz_trans]; congr 1; rw [← Real.exp_add]; congr 1; ring

@[simp] theorem bosonSqueezeSchwartz_add_apply (κ₁ κ₂ : ℝ) (f : BosonSchwartz) :
    bosonSqueezeSchwartz κ₂ (bosonSqueezeSchwartz κ₁ f) = bosonSqueezeSchwartz (κ₁ + κ₂) f := by
  rw [← ContinuousLinearEquiv.trans_apply, bosonSqueezeSchwartz_add]

/-- Inverse of `bosonSqueezeSchwartz κ` is `bosonSqueezeSchwartz (-κ)`. -/
theorem bosonSqueezeSchwartz_symm (κ : ℝ) :
    (bosonSqueezeSchwartz κ).symm = bosonSqueezeSchwartz (-κ) := by
  rw [bosonSqueezeSchwartz_def, bosonSqueezeSchwartz_def, bosonDilationSchwartz_symm]
  congr 1; rw [← Real.exp_neg, neg_neg]

/-- Compatibility of `bosonSqueezeSchwartz` with `SchwartzMap.toLp`. -/
@[simp] theorem bosonSqueezeSchwartz_toLp (κ : ℝ) (f : BosonSchwartz) :
    (bosonSqueezeSchwartz κ f).toLp 2 volume = bosonSqueezeLp κ (f.toLp 2 volume) := by
  rw [bosonSqueezeSchwartz_def, bosonSqueezeLp_def, bosonDilationSchwartz_toLp]

end SchwartzSqueeze

/-! ## 3. Squeezing Generator and Bogoliubov Conjugation Identities -/

section GeneratorConjugation

/-- Generator of the bosonic squeezing group: $K = \frac{1}{2}(b^{\dagger 2} - b^2)$. -/
noncomputable def bosonSqueezeGen : BosonSchwartz →L[ℂ] BosonSchwartz :=
  (1 / 2 : ℂ) • (bosonCreateOp.comp bosonCreateOp - bosonAnnihilOp.comp bosonAnnihilOp)

theorem bosonSqueezeGen_def : bosonSqueezeGen =
    (1 / 2 : ℂ) • (bosonCreateOp.comp bosonCreateOp - bosonAnnihilOp.comp bosonAnnihilOp) := by rfl

/-- Moving-boundary / anticommutator relation $i K = \frac{1}{2}(x p + p x)$. -/
theorem I_smul_bosonSqueezeGen :
    Complex.I • bosonSqueezeGen =
      (1 / 2 : ℂ) • (bosonPosOp.comp bosonMomOp + bosonMomOp.comp bosonPosOp) := by
  rw [bosonSqueezeGen_def, smul_comm, I_mul_createSq_sub_annihilSq]

/-- Dilatation form of the squeezing generator: $K = -(x \partial_x + \frac{1}{2})$. -/
theorem bosonSqueezeGen_eq_dilation :
    bosonSqueezeGen =
      -(bosonPosOp.comp (SchwartzMap.derivCLM ℂ ℂ) +
        (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ BosonSchwartz) := by
  let X := bosonPosOp; let D := SchwartzMap.derivCLM ℂ ℂ
  have hDX : D.comp X = X.comp D + ContinuousLinearMap.id ℂ BosonSchwartz := by
    ext f x; simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply,
      SchwartzMap.derivCLM_apply, X, D, bosonPosOp_apply_apply]
    have hder : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * f y) ((1 : ℂ) * f x + (x : ℂ) * deriv f x) x :=
      (Complex.ofRealCLM.hasFDerivAt.hasDerivAt).mul (f.hasDerivAt x)
    rw [show ⇑(bosonPosOp f) = fun y : ℝ ↦ (y : ℂ) * f y from funext (bosonPosOp_apply_apply f),
      hder.deriv]; ring
  have hI := congrArg ((-Complex.I) • ·) I_smul_bosonSqueezeGen
  rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, bosonMomOp_def] at hI
  simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, ← smul_add,
    smul_smul] at hI
  rw [hI, show -Complex.I * ((1 / 2 : ℂ) * -Complex.I) = -(1 / 2 : ℂ) by
    linear_combination (1 / 2 : ℂ) * Complex.I_mul_I, hDX]; module

/-- Pointwise evaluation of `bosonSqueezeGen`. -/
@[simp] theorem bosonSqueezeGen_apply_apply (f : BosonSchwartz) (x : ℝ) :
    bosonSqueezeGen f x = -((x : ℂ) * deriv f x + (1 / 2 : ℂ) * f x) := by
  rw [bosonSqueezeGen_eq_dilation]; simp [smul_eq_mul]

/-- Formal skew-adjointness of `bosonSqueezeGen` with respect to the $L^2$ inner product. -/
theorem inner_toLp_bosonSqueezeGen (f g : BosonSchwartz) :
    ⟪f.toLp 2 volume, (bosonSqueezeGen g).toLp 2 volume⟫_ℂ =
      -⟪(bosonSqueezeGen f).toLp 2 volume, g.toLp 2 volume⟫_ℂ := by
  have hsmul (a : ℂ) (u : BosonSchwartz) : (a • u).toLp 2 volume = a • u.toLp 2 volume := by
    simp only [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_smul]
  have hsub (u v : BosonSchwartz) : (u - v).toLp 2 volume = u.toLp 2 volume - v.toLp 2 volume := by
    simp only [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_sub]
  have hconj : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by simpa using Complex.conj_ofReal (1 / 2 : ℝ)
  rw [bosonSqueezeGen_def]
  simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply, hsmul, hsub, inner_smul_right,
    inner_smul_left, hconj, inner_sub_right, inner_sub_left,
    inner_toLp_bosonCreateOp_eq_annihilOp, inner_toLp_bosonAnnihilOp_eq_createOp]; ring

private lemma deriv_bosonSqueezeSchwartz (κ : ℝ) (f : BosonSchwartz) (x : ℝ) :
    deriv (bosonSqueezeSchwartz κ f) x =
      (Real.exp (-κ / 2) : ℂ) * (Real.exp (-κ) : ℂ) * deriv f (Real.exp (-κ) * x) := by
  have hin : HasDerivAt (fun y : ℝ ↦ Real.exp (-κ) * y) (Real.exp (-κ)) x := by
    simpa using (hasDerivAt_id x).const_mul (Real.exp (-κ))
  have hder : HasDerivAt (fun y : ℝ ↦ (Real.exp (-κ / 2) : ℂ) * f (Real.exp (-κ) * y))
      ((Real.exp (-κ / 2) : ℂ) * (Real.exp (-κ) • deriv f (Real.exp (-κ) * x))) x :=
    ((f.hasDerivAt _).scomp x hin).const_mul _
  rw [show ⇑(bosonSqueezeSchwartz κ f) = _ from funext (bosonSqueezeSchwartz_apply κ f),
    hder.deriv, Complex.real_smul, mul_assoc]

/-- Commutation of `bosonSqueezeSchwartz κ` with its generator `bosonSqueezeGen`. -/
theorem bosonSqueezeSchwartz_comp_gen (κ : ℝ) :
    (bosonSqueezeSchwartz κ).toContinuousLinearMap ∘L bosonSqueezeGen =
      bosonSqueezeGen ∘L (bosonSqueezeSchwartz κ).toContinuousLinearMap := by
  ext f x; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    bosonSqueezeGen_apply_apply, bosonSqueezeSchwartz_apply, deriv_bosonSqueezeSchwartz,
    Complex.ofReal_mul]; ring

private lemma exp_half_mul_pos_c (κ : ℝ) :
    (Real.exp (-κ / 2) : ℂ) * (Real.exp (κ / 2) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.exp_add, show -κ / 2 + κ / 2 = 0 by ring,
    Real.exp_zero, Complex.ofReal_one]

private lemma exp_mul_exp_neg (κ x : ℝ) : Real.exp κ * (Real.exp (-κ) * x) = x := by
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Exact conjugation of position operator: $S_\kappa x S_{-\kappa} = e^{-\kappa} x$. -/
theorem bosonSqueezeSchwartz_conj_posOp (κ : ℝ) :
    (bosonSqueezeSchwartz κ).toContinuousLinearMap ∘L bosonPosOp ∘L
        (bosonSqueezeSchwartz (-κ)).toContinuousLinearMap =
      (Real.exp (-κ) : ℂ) • bosonPosOp := by
  ext f x; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, smul_apply,
    bosonSqueezeSchwartz_apply, bosonPosOp_apply_apply, smul_eq_mul, neg_neg, exp_mul_exp_neg,
    Complex.ofReal_mul]
  rw [show (Real.exp (-κ / 2) : ℂ) * ((Real.exp (-κ) : ℂ) * (x : ℂ) *
      ((Real.exp (κ / 2) : ℂ) * f x)) = ((Real.exp (-κ / 2) : ℂ) * (Real.exp (κ / 2) : ℂ)) *
      ((Real.exp (-κ) : ℂ) * ((x : ℂ) * f x)) by ring, exp_half_mul_pos_c, one_mul]

/-- Exact conjugation of derivative operator:
$S_\kappa \partial_x S_{-\kappa} = e^{\kappa} \partial_x$. -/
theorem bosonSqueezeSchwartz_conj_deriv (κ : ℝ) :
    (bosonSqueezeSchwartz κ).toContinuousLinearMap ∘L SchwartzMap.derivCLM ℂ ℂ ∘L
        (bosonSqueezeSchwartz (-κ)).toContinuousLinearMap =
      (Real.exp κ : ℂ) • SchwartzMap.derivCLM ℂ ℂ := by
  ext f x; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, smul_apply,
    bosonSqueezeSchwartz_apply, SchwartzMap.derivCLM_apply, deriv_bosonSqueezeSchwartz, smul_eq_mul,
    neg_neg, exp_mul_exp_neg]
  rw [show (Real.exp (-κ / 2) : ℂ) * ((Real.exp (κ / 2) : ℂ) * (Real.exp κ : ℂ) * deriv f x) =
      ((Real.exp (-κ / 2) : ℂ) * (Real.exp (κ / 2) : ℂ)) * ((Real.exp κ : ℂ) * deriv f x) by
        ring, exp_half_mul_pos_c, one_mul]

/-- Exact conjugation of momentum operator: $S_\kappa p S_{-\kappa} = e^{\kappa} p$. -/
theorem bosonSqueezeSchwartz_conj_momOp (κ : ℝ) :
    (bosonSqueezeSchwartz κ).toContinuousLinearMap ∘L bosonMomOp ∘L
        (bosonSqueezeSchwartz (-κ)).toContinuousLinearMap =
      (Real.exp κ : ℂ) • bosonMomOp := by
  rw [bosonMomOp_def]; simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]
  rw [bosonSqueezeSchwartz_conj_deriv, smul_comm]

private lemma bosonSqueezeSchwartz_conj_comb (κ : ℝ) (ε : ℂ) :
    (bosonSqueezeSchwartz κ).toContinuousLinearMap ∘L
        (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (bosonPosOp + ε • SchwartzMap.derivCLM ℂ ℂ)) ∘L
        (bosonSqueezeSchwartz (-κ)).toContinuousLinearMap =
      (Real.cosh κ : ℂ) • (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
          (bosonPosOp + ε • SchwartzMap.derivCLM ℂ ℂ)) -
        (Real.sinh κ : ℂ) • (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
          (bosonPosOp - ε • SchwartzMap.derivCLM ℂ ℂ)) := by
  have hn : (Real.exp (-κ) : ℂ) = (Real.cosh κ : ℂ) - (Real.sinh κ : ℂ) := by
    rw [← Complex.ofReal_sub, sub_eq_add_neg, ← Real.cosh_neg κ, ← Real.sinh_neg κ,
      Real.cosh_add_sinh]
  have hp : (Real.exp κ : ℂ) = (Real.cosh κ : ℂ) + (Real.sinh κ : ℂ) := by
    rw [← Complex.ofReal_add, Real.cosh_add_sinh]
  simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    bosonSqueezeSchwartz_conj_posOp, bosonSqueezeSchwartz_conj_deriv, hn, hp]; module

/-- Exact conjugation of creation operator:
$S_\kappa b^\dagger S_{-\kappa} = \cosh(\kappa) b^\dagger - \sinh(\kappa) b$. -/
theorem bosonSqueezeSchwartz_conj_createOp (κ : ℝ) :
    (bosonSqueezeSchwartz κ).toContinuousLinearMap ∘L bosonCreateOp ∘L
        (bosonSqueezeSchwartz (-κ)).toContinuousLinearMap =
      (Real.cosh κ : ℂ) • bosonCreateOp - (Real.sinh κ : ℂ) • bosonAnnihilOp := by
  rw [bosonCreateOp_def, bosonAnnihilOp_def]
  have h := bosonSqueezeSchwartz_conj_comb κ (-1)
  simp only [neg_smul, one_smul, sub_neg_eq_add, ← sub_eq_add_neg] at h; exact h

/-- Exact conjugation of annihilation operator:
$S_\kappa b S_{-\kappa} = \cosh(\kappa) b - \sinh(\kappa) b^\dagger$. -/
theorem bosonSqueezeSchwartz_conj_annihilOp (κ : ℝ) :
    (bosonSqueezeSchwartz κ).toContinuousLinearMap ∘L bosonAnnihilOp ∘L
        (bosonSqueezeSchwartz (-κ)).toContinuousLinearMap =
      (Real.cosh κ : ℂ) • bosonAnnihilOp - (Real.sinh κ : ℂ) • bosonCreateOp := by
  rw [bosonAnnihilOp_def, bosonCreateOp_def]
  simpa only [one_smul] using bosonSqueezeSchwartz_conj_comb κ 1

/-- Exact conjugation of the number operator:
$S_\kappa N S_{-\kappa} = \cosh(2\kappa) N - \frac{1}{2}\sinh(2\kappa)(b^{\dagger 2} + b^2)
+ \sinh^2(\kappa)$. -/
theorem bosonSqueezeSchwartz_conj_numberSchwartz (κ : ℝ) :
    (bosonSqueezeSchwartz κ).toContinuousLinearMap ∘L bosonNumberSchwartz ∘L
        (bosonSqueezeSchwartz (-κ)).toContinuousLinearMap =
      (Real.cosh (2 * κ) : ℂ) • bosonNumberSchwartz -
        (((Real.sinh (2 * κ) / 2 : ℝ) : ℂ)) •
          (bosonCreateOp.comp bosonCreateOp + bosonAnnihilOp.comp bosonAnnihilOp) +
        ((Real.sinh κ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ BosonSchwartz := by
  let S := (bosonSqueezeSchwartz κ).toContinuousLinearMap
  let Si := (bosonSqueezeSchwartz (-κ)).toContinuousLinearMap
  have hSiS : Si ∘L S = ContinuousLinearMap.id ℂ BosonSchwartz := by ext f x; simp [S, Si]
  have hba : bosonAnnihilOp ∘L bosonCreateOp =
      bosonNumberSchwartz + ContinuousLinearMap.id ℂ BosonSchwartz := by
    rw [bosonNumberSchwartz_def]; exact sub_eq_iff_eq_add'.mp bosonAnnihilOp_comm_bosonCreateOp
  have hcosh2 : (Real.cosh (2 * κ) : ℂ) = (Real.cosh κ : ℂ) ^ 2 + (Real.sinh κ : ℂ) ^ 2 := by
    rw [Real.cosh_two_mul, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow]
  have hsinh2 : ((Real.sinh (2 * κ) / 2 : ℝ) : ℂ) = (Real.cosh κ : ℂ) * (Real.sinh κ : ℂ) := by
    rw [Real.sinh_two_mul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_ofNat]; ring
  rw [show S ∘L bosonNumberSchwartz ∘L Si =
      (S ∘L bosonCreateOp ∘L Si) ∘L (S ∘L bosonAnnihilOp ∘L Si) by
      conv_lhs => rw [bosonNumberSchwartz_def, ← ContinuousLinearMap.comp_id bosonCreateOp, ← hSiS]
      simp only [ContinuousLinearMap.comp_assoc],
    bosonSqueezeSchwartz_conj_createOp, bosonSqueezeSchwartz_conj_annihilOp]
  simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    ← bosonNumberSchwartz_def, hba, hcosh2, hsinh2]; module

end GeneratorConjugation

/-! ## 4. $L^2$ Differentiability of $t \mapsto S_{\kappa(t)} f$ -/

section L2Differentiability

private lemma hasDerivAt_squeezePointwise (f : BosonSchwartz) (x κ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Real.exp (-s / 2) : ℂ) * f (Real.exp (-s) * x))
      ((Real.exp (-κ / 2) : ℂ) * (bosonSqueezeGen f) (Real.exp (-κ) * x)) κ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (Real.exp (-s / 2) : ℂ))
      ((Real.exp (-κ / 2) * (-1 / 2 : ℝ) : ℝ) : ℂ) κ :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt κ
      (by simpa using ((hasDerivAt_id κ).neg).div_const 2 :
        HasDerivAt (fun s : ℝ ↦ -s / 2) (-1 / 2 : ℝ) κ).exp
  have hin : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) * x) ((-Real.exp (-κ)) * x) κ := by
    simpa using ((hasDerivAt_id κ).neg).exp.mul_const x
  have h2 : HasDerivAt (fun s : ℝ ↦ f (Real.exp (-s) * x))
      ((-Real.exp (-κ) * x : ℝ) • deriv f (Real.exp (-κ) * x)) κ := by
    simpa [Function.comp_def, neg_mul] using (f.hasDerivAt _).scomp κ hin
  refine (h1.mul h2).congr_deriv ?_
  simp only [bosonSqueezeGen_apply_apply, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]; ring

private lemma schwartz_norm_le_inv_one_add_sq (h : BosonSchwartz) (y : ℝ) :
    ‖h y‖ ≤ (SchwartzMap.seminorm ℂ 0 0 h + SchwartzMap.seminorm ℂ 2 0 h) * (1 + y ^ 2)⁻¹ := by
  have hy2 : y ^ 2 * ‖h y‖ ≤ SchwartzMap.seminorm ℂ 2 0 h := by
    simpa [sq_abs] using h.le_seminorm' ℂ 2 0 y
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm, add_mul, one_mul]
  exact add_le_add (h.norm_le_seminorm ℂ y) hy2

private lemma memLp_inv_one_add_sq : MemLp (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) 2 volume := by
  have hcont : Continuous (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) :=
    (continuous_const.add (continuous_pow 2)).inv₀ fun x ↦ (by positivity : (0 : ℝ) < 1 + x ^ 2).ne'
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  refine integrable_inv_one_add_sq.mono' (hcont.norm.pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  have hpos : 0 ≤ (1 + x ^ 2)⁻¹ := by positivity
  have hle : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
  simp only [norm_pow, Real.norm_eq_abs, abs_of_nonneg hpos]; nlinarith

private noncomputable def squeezeEnv (g : BosonSchwartz) : ℝ :=
  Real.exp (1 / 2) * (SchwartzMap.seminorm ℂ 0 0 g + SchwartzMap.seminorm ℂ 2 0 g) * Real.exp 2

private lemma squeeze_second_order_pointwise (f : BosonSchwartz) {κ : ℝ} (hκ : |κ| ≤ 1) (x : ℝ) :
    ‖(bosonSqueezeSchwartz κ f - f - (κ : ℂ) • bosonSqueezeGen f) x‖ ≤
      (squeezeEnv (bosonSqueezeGen (bosonSqueezeGen f)) * κ ^ 2) * (1 + x ^ 2)⁻¹ := by
  let g₁ := bosonSqueezeGen f; let g₂ := bosonSqueezeGen g₁; let B := squeezeEnv g₂
  have hM : 0 ≤ SchwartzMap.seminorm ℂ 0 0 g₂ + SchwartzMap.seminorm ℂ 2 0 g₂ := by positivity
  have hB : 0 ≤ B := by dsimp only [B, squeezeEnv]; positivity
  let φ : ℝ → ℂ := fun s ↦ (Real.exp (-s / 2) : ℂ) * f (Real.exp (-s) * x)
  let θ : ℝ → ℂ := fun s ↦ (Real.exp (-s / 2) : ℂ) * g₁ (Real.exp (-s) * x)
  let ψ : ℝ → ℂ := fun s ↦ φ s - (s : ℂ) * g₁ x
  have hφ : ∀ s : ℝ, HasDerivAt φ (θ s) s := hasDerivAt_squeezePointwise f x
  have hθ : ∀ s : ℝ, HasDerivAt θ ((Real.exp (-s / 2) : ℂ) * g₂ (Real.exp (-s) * x)) s :=
    hasDerivAt_squeezePointwise g₁ x
  have hθ_bound : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ‖deriv θ s‖ ≤ B * (1 + x ^ 2)⁻¹ := by
    intro s hs
    rw [(hθ s).deriv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hden : Real.exp (-2) * (1 + x ^ 2) ≤ 1 + (Real.exp (-s) * x) ^ 2 := by
      have hexp : Real.exp (-2) ≤ Real.exp (-s) ^ 2 := by
        rw [sq, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hs.2])
      nlinarith [sq_nonneg x, Real.exp_le_one_iff.mpr (show (-2 : ℝ) ≤ 0 by norm_num)]
    have hinv : (1 + (Real.exp (-s) * x) ^ 2)⁻¹ ≤ Real.exp 2 * (1 + x ^ 2)⁻¹ := by
      have hle := inv_anti₀ (by positivity : 0 < Real.exp (-2) * (1 + x ^ 2)) hden
      rwa [mul_inv, ← Real.exp_neg, neg_neg] at hle
    exact (mul_le_mul (Real.exp_le_exp.mpr (by linarith [hs.1]) : Real.exp (-s / 2) ≤
      Real.exp (1 / 2)) ((schwartz_norm_le_inv_one_add_sq g₂ _).trans
        (mul_le_mul_of_nonneg_left hinv hM)) (norm_nonneg _) (Real.exp_pos _).le).trans_eq
      (by simp only [B, squeezeEnv]; ring)
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (θ s - θ 0) s := fun s ↦ by
    rw [show θ 0 = g₁ x by simp [θ]]
    exact (hφ s).sub (by simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt).mul_const (g₁ x))
  have hψ_bound : ∀ s ∈ Set.Icc (min 0 κ) (max 0 κ), ‖deriv ψ s‖ ≤ B * (1 + x ^ 2)⁻¹ * |κ| := by
    intro s hs; rw [(hψ_deriv s).deriv]
    have hs_abs : |s| ≤ |κ| := abs_le.mpr
      ⟨by linarith [hs.1, le_min (neg_nonpos.mpr (abs_nonneg κ)) (neg_abs_le κ)],
       by linarith [hs.2, max_le (abs_nonneg κ) (le_abs_self κ)]⟩
    have hm := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (fun u _ ↦ (hθ u).differentiableAt) hθ_bound (convex_Icc (-1) 1)
      (by norm_num : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) (abs_le.mp (hs_abs.trans hκ))
    simp only [Real.norm_eq_abs, sub_zero] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hs_abs (mul_nonneg hB (by positivity)))
  have hψ_mvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
    (fun u _ ↦ (hψ_deriv u).differentiableAt) hψ_bound (convex_Icc _ _)
    ⟨min_le_left 0 κ, le_max_left 0 κ⟩ ⟨min_le_right 0 κ, le_max_right 0 κ⟩
  have hψ_eq : ψ κ - ψ 0 = (bosonSqueezeSchwartz κ f - f - (κ : ℂ) • g₁) x := by
    simp only [ψ, φ, sub_apply, smul_apply, bosonSqueezeSchwartz_apply, smul_eq_mul]
    rw [neg_zero, zero_div, Real.exp_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero,
      zero_mul, sub_zero]; ring
  rw [hψ_eq, Real.norm_eq_abs, sub_zero] at hψ_mvt
  refine hψ_mvt.trans_eq ?_; rw [mul_assoc (B * (1 + x ^ 2)⁻¹) |κ| |κ|, ← sq, sq_abs]; ring

private lemma squeeze_second_order_bound (f : BosonSchwartz) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ κ : ℝ, |κ| ≤ 1 →
      ‖bosonSqueezeLp κ (f.toLp 2 volume) - f.toLp 2 volume -
        (κ : ℂ) • (bosonSqueezeGen f).toLp 2 volume‖ ≤ C * κ ^ 2 := by
  let g₁ := bosonSqueezeGen f; let B := squeezeEnv (bosonSqueezeGen g₁)
  have hB : 0 ≤ B := by dsimp only [B, squeezeEnv]; positivity
  refine ⟨B * (eLpNorm (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) 2 volume).toReal,
    mul_nonneg hB ENNReal.toReal_nonneg, fun κ hκ ↦ ?_⟩
  let err : BosonSchwartz := bosonSqueezeSchwartz κ f - f - (κ : ℂ) • g₁
  rw [show bosonSqueezeLp κ (f.toLp 2 volume) - f.toLp 2 volume - (κ : ℂ) • g₁.toLp 2 volume =
      err.toLp 2 volume by
      rw [← bosonSqueezeSchwartz_toLp κ f]
      simp only [err, ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_sub, map_smul],
    Lp.norm_def, eLpNorm_congr_ae (err.coeFn_toLp 2 volume)]
  have h1 := eLpNorm_mono_real (μ := volume) (p := 2) err.continuous.aestronglyMeasurable
    (fun x ↦ squeeze_second_order_pointwise f hκ x)
  have h2 := eLpNorm_const_smul (B * κ ^ 2) (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) 2 volume
  simp only [Pi.smul_def, smul_eq_mul] at h2
  have hle := ENNReal.toReal_mono
    (ENNReal.mul_ne_top eNorm_ne_top memLp_inv_one_add_sq.eLpNorm_lt_top.ne) (h1.trans_eq h2)
  rw [ENNReal.toReal_mul, eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm,
    Real.norm_of_nonneg (mul_nonneg hB (sq_nonneg κ))] at hle
  simpa [mul_assoc, mul_left_comm, mul_comm] using hle

/-- Strong $L^2$ derivative of $\kappa \mapsto S_\kappa f$ at $\kappa = 0$ for Schwartz states. -/
theorem hasDerivAt_bosonSqueezeLp_zero (f : BosonSchwartz) :
    HasDerivAt (fun κ : ℝ ↦ bosonSqueezeLp κ (f.toLp 2 volume))
      ((bosonSqueezeGen f).toLp 2 volume) 0 := by
  rw [hasDerivAt_iff_tendsto]
  obtain ⟨C, hC, hbound⟩ := squeeze_second_order_bound f
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_const_nhds (x := C)).mul (continuous_abs.tendsto (0 : ℝ)))
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with κ hκ
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hκ
  have hsmul : κ • (bosonSqueezeGen f).toLp 2 volume =
      (κ : ℂ) • (bosonSqueezeGen f).toLp 2 volume := (Complex.coe_smul κ _).symm
  rw [sub_zero, bosonSqueezeLp_zero_apply, Real.norm_eq_abs, hsmul]
  by_cases hk0 : κ = 0
  · simp [hk0]
  · calc |κ|⁻¹ * ‖bosonSqueezeLp κ (f.toLp 2 volume) - f.toLp 2 volume -
          (κ : ℂ) • (bosonSqueezeGen f).toLp 2 volume‖
        ≤ |κ|⁻¹ * (C * κ ^ 2) := mul_le_mul_of_nonneg_left (hbound κ hκ.le) (by positivity)
      _ = C * |κ| := by rw [← sq_abs κ]; field_simp [(abs_pos.mpr hk0).ne']

/-- Strong $L^2$ derivative of $s \mapsto S_{\kappa(s)} f$ at $t$ for differentiable $\kappa$. -/
theorem hasDerivAt_bosonSqueezeLp {κ : ℝ → ℝ} {t κ' : ℝ} (hκ : HasDerivAt κ κ' t)
    (f : BosonSchwartz) :
    HasDerivAt (fun s : ℝ ↦ bosonSqueezeLp (κ s) (f.toLp 2 volume))
      ((κ' : ℂ) • (bosonSqueezeGen (bosonSqueezeSchwartz (κ t) f)).toLp 2 volume) t := by
  let g := bosonSqueezeSchwartz (κ t) f
  rw [show (fun s : ℝ ↦ bosonSqueezeLp (κ s) (f.toLp 2 volume)) =
      (fun u : ℝ ↦ bosonSqueezeLp u (g.toLp 2 volume)) ∘ (fun s : ℝ ↦ κ s - κ t) from
      funext fun s ↦ by
        simp only [Function.comp_apply, g, bosonSqueezeSchwartz_toLp, bosonSqueezeLp_add_apply]
        congr 1; ring]
  have hd := (hasDerivAt_bosonSqueezeLp_zero g).scomp_of_eq t (hκ.sub_const (κ t)) (by simp)
  have hsmul : κ' • (bosonSqueezeGen g).toLp 2 volume =
      (κ' : ℂ) • (bosonSqueezeGen g).toLp 2 volume := (Complex.coe_smul κ' _).symm
  rwa [hsmul] at hd

/-- Generator form with $i K = \frac{1}{2}\{x, p\}$ for the $L^2$ derivative of $S_{\kappa(s)}$. -/
theorem I_smul_deriv_bosonSqueezeLp (κ' : ℝ) (g : BosonSchwartz) :
    Complex.I • ((κ' : ℂ) • (bosonSqueezeGen g).toLp 2 volume) =
      (((κ' / 2 : ℝ) : ℂ) •
        (bosonPosOp (bosonMomOp g) + bosonMomOp (bosonPosOp g))).toLp 2 volume := by
  have hI := DFunLike.congr_fun I_smul_bosonSqueezeGen g
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply] at hI
  rw [smul_smul, mul_comm Complex.I (κ' : ℂ), ← smul_smul, ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ),
    ← (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_smul, hI,
    ← (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_smul, smul_smul, SchwartzMap.toLpCLM_apply]
  congr 2; rw [Complex.ofReal_div, Complex.ofReal_ofNat]; ring

/-- Strong $L^2$ derivative of $s \mapsto U_{\ell(s)} f$ for an everywhere-positive differentiable
dilation path $\ell$. -/
theorem hasDerivAt_bosonDilationLp {ℓ : ℝ → ℝ} {t ℓ' : ℝ} (hℓ_pos : ∀ s, 0 < ℓ s)
    (hℓ : HasDerivAt ℓ ℓ' t) (f : BosonSchwartz) :
    HasDerivAt (fun s : ℝ ↦ bosonDilationLp (ℓ s) (hℓ_pos s) (f.toLp 2 volume))
      (((-(ℓ' / ℓ t) : ℝ) : ℂ) •
        (bosonSqueezeGen (bosonDilationSchwartz (ℓ t) (hℓ_pos t) f)).toLp 2 volume) t := by
  let κ : ℝ → ℝ := fun s ↦ -Real.log (ℓ s)
  have hκ : HasDerivAt κ (-(ℓ' / ℓ t)) t := by
    simpa [κ, div_eq_mul_inv] using (show HasDerivAt (fun s : ℝ ↦ -Real.log (ℓ s))
      (-(ℓ' * (ℓ t)⁻¹)) t from (hℓ.log (hℓ_pos t).ne').neg)
  rw [show (fun s : ℝ ↦ bosonDilationLp (ℓ s) (hℓ_pos s) (f.toLp 2 volume)) =
      (fun s : ℝ ↦ bosonSqueezeLp (κ s) (f.toLp 2 volume)) from
      funext fun s ↦ by rw [bosonSqueezeLp_def]; congr 1; simp [κ, Real.exp_log (hℓ_pos s)]]
  convert hasDerivAt_bosonSqueezeLp hκ f using 2
  rw [bosonSqueezeSchwartz_def]; congr 1; simp [κ, Real.exp_log (hℓ_pos t)]

end L2Differentiability

end Papers.arxiv_2605_20019
