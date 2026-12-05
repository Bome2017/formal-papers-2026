module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, James Halverson, Aaron
   Mutchler, "Universality of Neural Network Field Theory", arXiv:2601.14453 (v1),
   https://arxiv.org/abs/2601.14453. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_14453.Defs
public import PaperLib.Probability.SpinGlassConformalKPZ.GaussianMultiplicativeChaos
public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.Analysis.SpecialFunctions.DoubleGamma.Basic
public import TauCeti.Analysis.MvPolynomial.Sphere
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Spherical Harmonics and Normal-Ordered Exponentials on the Two-Sphere

This module formalizes the unit two-sphere geometry $S^2 \subset \mathbb{R}^3$, normal-ordered
exponentials and smeared Gaussian fields, and the real orthonormal spherical harmonics
$Y_{\ell,m} \in C(S^2, \mathbb{R})$ for `arXiv:2601.14453v1` (*Universality of Neural Network Field
Theory* by Christian Ferko, James Halverson, and Aaron Mutchler), using canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Main declarations

- Sphere geometry and normal ordering: `Sphere2`, `sphereAreaMeasure`,
  `sphereAreaMeasure_real_univ`, `uniformSphereMeasure_fin_three_eq_smul`, `normalOrderExp`,
  `normalOrderExp_def`, `normalOrderExp_apply`, `normalOrderExp_pos`, `normalOrderExp_nonneg`,
  `normalOrderExp_eq_wickGaussianWeight`, `integrable_normalOrderExp_of_hasLaw_gaussianReal`,
  `integral_normalOrderExp_eq_one`, `normalOrderExp_const_add`,
  `normalOrderExp_two_mul_add_const`, `integral_sq_of_hasLaw_centeredGaussian`, `smearedField`,
  `smearedField_def`, `smearedField_apply`, and `normalOrderExp_smearedField`.
- Real spherical harmonics on $S^2$: exact dimensions `finrank_sphericalHarmonicSubmodule_three`
  and `finrank_sphericalHarmonicToSphereLpSubmodule_three`, index bijection `harmonicIndexEquiv`,
  orthonormal basis `sphereHarmonic`, `sphereHarmonic_mem_submodule`, $L^2(S^2)$ orthonormality
  `integral_sphereHarmonic_mul` and `integral_sphereHarmonic_mul_same`, Ricci curvature
  orthogonality `integral_sphereHarmonic_ricci_eq_zero`, mean-zero property
  `integral_sphereHarmonic_eq_zero`, zero-mode curvature integral `zeroMode_curvature_integral`,
  and the diagonal addition theorem `sum_sq_sphereHarmonic`.

## Source correspondence

Source file: `letter.tex` (`arXiv:2601.14453v1`).

- Section :
  `Sphere2`, `sphereAreaMeasure`, `zeroMode_curvature_integral`.
- Appendix :
  `normalOrderExp`, `integral_normalOrderExp_eq_one`, `smearedField`, `normalOrderExp_smearedField`.
- Appendix : `sphereHarmonic`,
  `integral_sphereHarmonic_mul`, `integral_sphereHarmonic_eq_zero`, `sum_sq_sphereHarmonic`.
-/

public section

namespace Papers.arxiv_2601_14453

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal MvPolynomial InnerProductSpace RealInnerProductSpace

section SphereAndNormalOrdering

/-- The unit two-sphere $S^2 \subset \mathbb{R}^3$. -/
abbrev Sphere2 : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The surface area measure $\sqrt{g}\,d^2x$ on $S^2 \subset \mathbb{R}^3$. -/
noncomputable abbrev sphereAreaMeasure : Measure Sphere2 :=
  (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

/-- Total spherical surface measure of $S^2 \subset \mathbb{R}^3$ is `4 * π`. -/
private theorem toSphere_univ_fin_three :
    sphereAreaMeasure Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [Measure.toSphere_apply_univ,
    InnerProductSpace.volume_ball_of_dim_odd (k := 1) (by simp) (0 : EuclideanSpace ℝ (Fin 3)) 1,
    finrank_euclideanSpace_fin]
  norm_num [Nat.doubleFactorial]
  rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_ofNat 4,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

/-- The total surface area of the unit sphere $S^2 \subset \mathbb{R}^3$ is $4\pi$. -/
theorem sphereAreaMeasure_real_univ : sphereAreaMeasure.real Set.univ = 4 * Real.pi := by
  rw [measureReal_def, toSphere_univ_fin_three, ENNReal.toReal_ofReal (by positivity)]

/-- The uniform probability measure on $S^2$ equals $(4\pi)^{-1}$ times `sphereAreaMeasure`. -/
theorem uniformSphereMeasure_fin_three_eq_smul :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
      ENNReal.ofReal (4 * Real.pi)⁻¹ • sphereAreaMeasure := by
  rw [TauCeti.Probability.uniformSphereMeasure_def, toSphere_univ_fin_three,
    ENNReal.ofReal_inv_of_pos (by positivity)]

/-- Normal-ordered exponential `:exp(k * G): = exp(k * G - (k ^ 2 / 2) * v)` with respect to a
variance parameter `v`. -/
noncomputable def normalOrderExp {Ω : Type*} (k v : ℝ) (G : Ω → ℝ) (ω : Ω) : ℝ :=
  Real.exp (k * G ω - k ^ 2 / 2 * v)

/-- Definitional expansion of `normalOrderExp`. -/
theorem normalOrderExp_def {Ω : Type*} (k v : ℝ) (G : Ω → ℝ) :
    normalOrderExp k v G = fun ω ↦ Real.exp (k * G ω - k ^ 2 / 2 * v) := by
  ext ω
  rw [normalOrderExp]

@[simp, grind =]
theorem normalOrderExp_apply {Ω : Type*} (k v : ℝ) (G : Ω → ℝ) (ω : Ω) :
    normalOrderExp k v G ω = Real.exp (k * G ω - k ^ 2 / 2 * v) := by
  rw [normalOrderExp]

/-- Strict pointwise positivity of `normalOrderExp`. -/
theorem normalOrderExp_pos {Ω : Type*} (k v : ℝ) (G : Ω → ℝ) (ω : Ω) :
    0 < normalOrderExp k v G ω := by
  rw [normalOrderExp_apply]
  exact Real.exp_pos _

/-- Pointwise nonnegativity of `normalOrderExp`. -/
theorem normalOrderExp_nonneg {Ω : Type*} (k v : ℝ) (G : Ω → ℝ) (ω : Ω) :
    0 ≤ normalOrderExp k v G ω :=
  (normalOrderExp_pos k v G ω).le

/-- Identification of `normalOrderExp` with `ProbabilityTheory.wickGaussianWeight`. -/
theorem normalOrderExp_eq_wickGaussianWeight {Ω : Type*} (k v : ℝ) (G : Ω → ℝ) (ω : Ω) :
    normalOrderExp k v G ω = wickGaussianWeight k v G ω := by
  rw [normalOrderExp_apply, wickGaussianWeight_apply]

/-- Integrability of the normal-ordered exponential for any centered Gaussian random variable. -/
theorem integrable_normalOrderExp_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : Ω → ℝ} {v : ℝ≥0} (hG : HasLaw G (gaussianReal 0 v) P) (k : ℝ) :
    Integrable (normalOrderExp k v G) P := by
  have heq : normalOrderExp k v G = wickGaussianWeight k v G :=
    funext fun ω ↦ normalOrderExp_eq_wickGaussianWeight k v G ω
  rw [heq]
  exact integrable_wickGaussianWeight_of_hasLaw_gaussianReal hG k

/-- A normal-ordered exponential of a centered Gaussian with variance `v` has expectation `1`. -/
theorem integral_normalOrderExp_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ℝ} {v : ℝ≥0} (hG : HasLaw G (gaussianReal 0 v) P) (k : ℝ) :
    ∫ ω, normalOrderExp k v G ω ∂P = 1 := by
  simp_rw [normalOrderExp_eq_wickGaussianWeight]
  exact integral_wickGaussianWeight_of_hasLaw_gaussianReal hG k

/-- Additive constant shift factorization for `normalOrderExp`. -/
theorem normalOrderExp_const_add {Ω : Type*} (k v c : ℝ) (X : Ω → ℝ) (ω : Ω) :
    normalOrderExp k v (fun ω' ↦ c + X ω') ω = Real.exp (k * c) * normalOrderExp k v X ω := by
  rw [normalOrderExp_apply, normalOrderExp_apply, ← Real.exp_add]
  congr 1
  ring

/-- Zero-mode factorization `:exp(2α(c + X)): = exp(2αc) :exp(2αX):`. -/
theorem normalOrderExp_two_mul_add_const {Ω : Type*} (α v c : ℝ) (X : Ω → ℝ) (ω : Ω) :
    normalOrderExp (2 * α) v (fun ω' ↦ c + X ω') ω =
      Real.exp (2 * α * c) * normalOrderExp (2 * α) v X ω :=
  normalOrderExp_const_add (2 * α) v c X ω

/-- Second moment identity `∫ G² dP = v` for a centered Gaussian random variable. -/
theorem integral_sq_of_hasLaw_centeredGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ℝ} {v : ℝ≥0} (hG : HasLaw G (gaussianReal 0 v) P) :
    ∫ ω, G ω ^ 2 ∂P = v := by
  have hmean : ∫ ω, G ω ∂P = 0 := by
    rw [← Function.id_comp G, hG.integral_comp aestronglyMeasurable_id]
    simp [integral_id_gaussianReal]
  have hvar := hG.variance_eq
  rw [variance_eq_integral hG.aemeasurable, hmean, variance_id_gaussianReal] at hvar
  simpa using hvar

/-- Smeared field pairing `X(f) = ∫_{S^2} X(y) f(y) dA(y)` against the sphere area measure. -/
noncomputable def smearedField {Ω : Type*} (X : Ω → Sphere2 → ℝ) (f : Sphere2 → ℝ) (ω : Ω) : ℝ :=
  ∫ y : Sphere2, X ω y * f y ∂sphereAreaMeasure

/-- Definitional expansion of `smearedField`. -/
theorem smearedField_def {Ω : Type*} (X : Ω → Sphere2 → ℝ) (f : Sphere2 → ℝ) :
    smearedField X f = fun ω ↦ ∫ y : Sphere2, X ω y * f y ∂sphereAreaMeasure := by
  ext ω
  rw [smearedField]

@[simp, grind =]
theorem smearedField_apply {Ω : Type*} (X : Ω → Sphere2 → ℝ) (f : Sphere2 → ℝ) (ω : Ω) :
    smearedField X f ω = ∫ y : Sphere2, X ω y * f y ∂sphereAreaMeasure := by
  rw [smearedField]

/-- Normal-ordered exponential of a smeared centered Gaussian field equals the Wick exponential
with variance `𝔼[X(f)²]` and has unit expectation. -/
theorem normalOrderExp_smearedField {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Sphere2 → ℝ} {f : Sphere2 → ℝ} {v : ℝ≥0}
    (hX : HasLaw (smearedField X f) (gaussianReal 0 v) P) (k : ℝ) :
    (∀ ω, normalOrderExp k (∫ ω', smearedField X f ω' ^ 2 ∂P) (smearedField X f) ω =
      Real.exp (k * smearedField X f ω - k ^ 2 / 2 * (v : ℝ))) ∧
    ∫ ω, normalOrderExp k (∫ ω', smearedField X f ω' ^ 2 ∂P) (smearedField X f) ω ∂P = 1 := by
  have hsq : ∫ ω', smearedField X f ω' ^ 2 ∂P = v :=
    integral_sq_of_hasLaw_centeredGaussian hX
  refine ⟨fun ω ↦ ?_, ?_⟩
  · rw [hsq, normalOrderExp_apply]
  · simp_rw [hsq]
    exact integral_normalOrderExp_eq_one hX k

end SphereAndNormalOrdering

section SphericalHarmonics

private lemma two_mul_multichoose_three (k : ℕ) :
    2 * Nat.multichoose 3 k = (k + 2) * (k + 1) := by
  rw [Nat.multichoose_eq, show 3 + k - 1 = k + 2 by omega,
    ← Nat.choose_symm (by omega : k ≤ k + 2), show k + 2 - k = 2 by omega, Nat.choose_two_right,
    show k + 2 - 1 = k + 1 by omega]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hev : (m + m + 2) * (m + m + 1) = 2 * ((m + 1) * (2 * m + 1)) := by ring
    rw [hev, Nat.mul_div_cancel_left _ two_pos]
  · have hev : (2 * m + 1 + 2) * (2 * m + 1 + 1) = 2 * ((2 * m + 3) * (m + 1)) := by ring
    rw [hev, Nat.mul_div_cancel_left _ two_pos]

private lemma finrank_harmonicSubmodule_three (ℓ : ℕ) :
    Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 3) ℝ ℓ) = 2 * ℓ + 1 := by
  rw [← MvPolynomial.finrank_range_harmonicSphereRestriction]
  rcases ℓ with _ | _ | e
  · rw [MvPolynomial.finrank_range_harmonicSphereRestriction_of_le_one (Nat.zero_le 1),
      Fintype.card_fin, Nat.multichoose_zero_right]
  · rw [MvPolynomial.finrank_range_harmonicSphereRestriction_of_le_one le_rfl,
      Fintype.card_fin]
    simp [Nat.multichoose_eq]
  · rw [MvPolynomial.finrank_range_harmonicSphereRestriction_add_two, Fintype.card_fin]
    have h1 := two_mul_multichoose_three (e + 2)
    have h0 := two_mul_multichoose_three e
    have hle : Nat.multichoose 3 e ≤ Nat.multichoose 3 (e + 2) := by nlinarith
    zify [hle] at h1 h0 ⊢
    ring_nf at h1 h0 ⊢
    linarith

/-- The space of degree-`ℓ` spherical harmonics on $S^2 \subset \mathbb{R}^3$ has dimension
`2 * ℓ + 1`. -/
theorem finrank_sphericalHarmonicSubmodule_three (ℓ : ℕ) :
    Module.finrank ℝ (MvPolynomial.sphericalHarmonicSubmodule (Fin 3) ℓ) = 2 * ℓ + 1 := by
  rw [MvPolynomial.finrank_sphericalHarmonicSubmodule]
  exact finrank_harmonicSubmodule_three ℓ

private noncomputable def harmonicToSphereLpEquiv (ℓ : ℕ) :
    MvPolynomial.sphericalHarmonicSubmodule (Fin 3) ℓ ≃ₗ[ℝ]
      MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) ℓ :=
  Submodule.equivMapOfInjective _
    (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) sphereAreaMeasure) _

/-- The `L²(sphereAreaMeasure)` image of degree-`ℓ` spherical harmonics on $S^2$ has dimension
`2 * ℓ + 1`. -/
theorem finrank_sphericalHarmonicToSphereLpSubmodule_three (ℓ : ℕ) :
    Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) ℓ) =
      2 * ℓ + 1 := by
  rw [← (harmonicToSphereLpEquiv ℓ).finrank_eq, finrank_sphericalHarmonicSubmodule_three]

/-- Explicit bijection between `Fin (2 * ℓ + 1)` and `{m : ℤ | -ℓ ≤ m ≤ ℓ}`. -/
def harmonicIndexEquiv (ℓ : ℕ) : Fin (2 * ℓ + 1) ≃ Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ) where
  toFun i := ⟨(i : ℤ) - ℓ, by constructor <;> omega⟩
  invFun m := ⟨(m.1 + ℓ).toNat, by
    have hm1 : -(ℓ : ℤ) ≤ m.1 := m.2.1
    have hm2 : m.1 ≤ (ℓ : ℤ) := m.2.2
    omega⟩
  left_inv i := by
    ext
    simp
  right_inv m := by
    ext
    simp only []
    have hm1 : -(ℓ : ℤ) ≤ m.1 := m.2.1
    omega

private noncomputable def sphereHarmonicToSphereBasis (ℓ : ℕ) :
    OrthonormalBasis (Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) ℝ
      (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) ℓ) :=
  (stdOrthonormalBasis ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin 3) ℓ)).reindex
    ((finCongr (finrank_sphericalHarmonicToSphereLpSubmodule_three ℓ)).trans
      (harmonicIndexEquiv ℓ))

/-- Real continuous orthonormal spherical harmonics $Y_{\ell,m} \in C(S^2, \mathbb{R})$ with
respect to the area measure `sphereAreaMeasure`. -/
noncomputable def sphereHarmonic (ℓ : ℕ) (m : Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) : C(Sphere2, ℝ) :=
  ((harmonicToSphereLpEquiv ℓ).symm (sphereHarmonicToSphereBasis ℓ m) : C(Sphere2, ℝ))

/-- Every `sphereHarmonic ℓ m` belongs to the degree-`ℓ` spherical harmonic subspace. -/
theorem sphereHarmonic_mem_submodule (ℓ : ℕ) (m : Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) :
    sphereHarmonic ℓ m ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin 3) ℓ := by
  rw [sphereHarmonic]
  exact Subtype.coe_prop _

private lemma inner_toLp_sphereAreaMeasure (f g : C(Sphere2, ℝ)) :
    ⟪ContinuousMap.toLp 2 sphereAreaMeasure ℝ f,
      ContinuousMap.toLp 2 sphereAreaMeasure ℝ g⟫_ℝ =
      ∫ x, f x * g x ∂sphereAreaMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toAEEqFun sphereAreaMeasure,
    g.coeFn_toAEEqFun sphereAreaMeasure] with x h₁ h₂
  simp [h₁, h₂, mul_comm]

private lemma toLp_sphereHarmonic (ℓ : ℕ) (m : Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) :
    ContinuousMap.toLp 2 sphereAreaMeasure ℝ (sphereHarmonic ℓ m) =
      (sphereHarmonicToSphereBasis ℓ m : Lp ℝ 2 sphereAreaMeasure) := by
  rw [sphereHarmonic]
  exact congrArg Subtype.val
    ((harmonicToSphereLpEquiv ℓ).apply_symm_apply (sphereHarmonicToSphereBasis ℓ m))

/-- `L²(sphereAreaMeasure)` orthonormality of the real spherical harmonics `sphereHarmonic`. -/
theorem integral_sphereHarmonic_mul (ℓ₁ ℓ₂ : ℕ)
    (m₁ : Set.Icc (-(ℓ₁ : ℤ)) (ℓ₁ : ℤ)) (m₂ : Set.Icc (-(ℓ₂ : ℤ)) (ℓ₂ : ℤ)) :
    ∫ x, sphereHarmonic ℓ₁ m₁ x * sphereHarmonic ℓ₂ m₂ x ∂sphereAreaMeasure =
      if ℓ₁ = ℓ₂ ∧ (m₁ : ℤ) = (m₂ : ℤ) then 1 else 0 := by
  rw [← inner_toLp_sphereAreaMeasure, toLp_sphereHarmonic, toLp_sphereHarmonic]
  by_cases hℓ : ℓ₁ = ℓ₂
  · subst hℓ
    rw [← Submodule.coe_inner]
    have hsub : m₁ = m₂ ↔ (m₁ : ℤ) = (m₂ : ℤ) := Subtype.ext_iff
    by_cases hm : m₁ = m₂
    · subst hm
      simp
    · have hm' : ¬(m₁ : ℤ) = (m₂ : ℤ) := hsub.not.mp hm
      simp [hm', hm]
  · have hzero := MvPolynomial.orthogonalFamily_sphericalHarmonicToSphereLpSubmodule hℓ
      (sphereHarmonicToSphereBasis ℓ₁ m₁) (sphereHarmonicToSphereBasis ℓ₂ m₂)
    change ⟪(sphereHarmonicToSphereBasis ℓ₁ m₁ : Lp ℝ 2 sphereAreaMeasure),
      (sphereHarmonicToSphereBasis ℓ₂ m₂ : Lp ℝ 2 sphereAreaMeasure)⟫_ℝ = 0 at hzero
    simpa [hℓ] using hzero

/-- Same-degree `L²(sphereAreaMeasure)` orthonormality for `sphereHarmonic`. -/
theorem integral_sphereHarmonic_mul_same (ℓ : ℕ)
    (m₁ m₂ : Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) :
    ∫ x, sphereHarmonic ℓ m₁ x * sphereHarmonic ℓ m₂ x ∂sphereAreaMeasure =
      if m₁ = m₂ then 1 else 0 := by
  rw [integral_sphereHarmonic_mul]
  simp [Subtype.ext_iff]

/-- Non-zero modes (`1 ≤ ℓ`) integrate to zero against the constant Ricci scalar `R = 2` of
the unit two-sphere. -/
theorem integral_sphereHarmonic_ricci_eq_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (m : Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) :
    ∫ x, sphereHarmonic ℓ m x * 2 ∂sphereAreaMeasure = 0 := by
  rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
      (sphereHarmonic_mem_submodule ℓ m) with ⟨p, hp, hpeq⟩
  have h2 : MvPolynomial.C (2 : ℝ) ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ 0 :=
    MvPolynomial.mem_harmonicSubmodule_iff.mpr
      ⟨MvPolynomial.isHomogeneous_C (Fin 3) 2, by simp⟩
  have horth := MvPolynomial.integral_sphereEval_mul_toSphere_eq_zero_of_ne hp h2 (by omega)
  refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans horth
  simp [hpeq]

/-- Every non-zero-mode spherical harmonic (`1 ≤ ℓ`) has mean zero on $S^2$. -/
theorem integral_sphereHarmonic_eq_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (m : Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) :
    ∫ x, sphereHarmonic ℓ m x ∂sphereAreaMeasure = 0 := by
  have h := integral_sphereHarmonic_ricci_eq_zero hℓ m
  rw [integral_mul_const] at h
  exact (mul_eq_zero.mp h).resolve_right two_ne_zero

/-- The zero mode curvature coupling integrates to `2 * Q * c` on the unit two-sphere. -/
theorem zeroMode_curvature_integral (b c : ℝ) :
    ∫ _ : Sphere2, (Real.doubleGammaQ b / (4 * Real.pi)) * c * 2 ∂sphereAreaMeasure =
      2 * Real.doubleGammaQ b * c := by
  rw [integral_const, smul_eq_mul, sphereAreaMeasure_real_univ]
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  field_simp [hpi]

/-- Diagonal addition formula for real spherical harmonics on $S^2 \subset \mathbb{R}^3$:
`∑ m, Y_{ℓ,m}(x)^2 = (2ℓ + 1) / (4π)` pointwise for every `x ∈ S^2`. -/
theorem sum_sq_sphereHarmonic (ℓ : ℕ) (x : Sphere2) :
    ∑ m : Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ), sphereHarmonic ℓ m x ^ 2 =
      (2 * (ℓ : ℝ) + 1) / (4 * Real.pi) := by
  set c : ℝ := Real.sqrt (4 * Real.pi)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = 4 * Real.pi := Real.sq_sqrt (by positivity)
  let uVec : Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ) →
      MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) ℓ :=
    fun m ↦ MvPolynomial.sphericalHarmonicEquivLp ℓ
      (c • ⟨sphereHarmonic ℓ m, sphereHarmonic_mem_submodule ℓ m⟩)
  have hon : Orthonormal ℝ uVec := by
    rw [orthonormal_iff_ite]
    intro m₁ m₂
    dsimp only [uVec]
    rw [MvPolynomial.inner_sphericalHarmonicEquivLp_eq_integral]
    have hcongr : ∫ u : Sphere2,
        ((c • ⟨sphereHarmonic ℓ m₁, sphereHarmonic_mem_submodule ℓ m₁⟩ :
          MvPolynomial.sphericalHarmonicSubmodule (Fin 3) ℓ) : C(Sphere2, ℝ)) u *
        ((c • ⟨sphereHarmonic ℓ m₂, sphereHarmonic_mem_submodule ℓ m₂⟩ :
          MvPolynomial.sphericalHarmonicSubmodule (Fin 3) ℓ) : C(Sphere2, ℝ)) u
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
        (4 * Real.pi)⁻¹ * (c ^ 2 * ∫ u, sphereHarmonic ℓ m₁ u * sphereHarmonic ℓ m₂ u
          ∂sphereAreaMeasure) := by
      rw [uniformSphereMeasure_fin_three_eq_smul, integral_smul_measure,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      congr 1
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      change (c • sphereHarmonic ℓ m₁) u * (c • sphereHarmonic ℓ m₂) u = _
      simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hcongr, hc_sq, inv_mul_cancel_left₀ (by positivity), integral_sphereHarmonic_mul_same]
  have hcard : Fintype.card (Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) =
      Module.finrank ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) ℓ) := by
    rw [MvPolynomial.finrank_sphericalHarmonicLpSubmodule, finrank_harmonicSubmodule_three,
      ← Fintype.card_fin (2 * ℓ + 1)]
    exact Fintype.card_eq.mpr ⟨(harmonicIndexEquiv ℓ).symm⟩
  let b : OrthonormalBasis (Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ)) ℝ
      (MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) ℓ) :=
    (basisOfLinearIndependentOfCardEqFinrank' uVec hon.linearIndependent hcard).toOrthonormalBasis
      (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank'] using hon)
  have hzonal := MvPolynomial.zonalHarmonic_apply_eq_sum_orthonormalBasis ℓ b x x
  rw [MvPolynomial.zonalHarmonic_apply_self, finrank_harmonicSubmodule_three] at hzonal
  have hrhs : (∑ m : Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ),
      ((MvPolynomial.sphericalHarmonicEquivLp ℓ).symm (b m) : C(Sphere2, ℝ)) x *
      ((MvPolynomial.sphericalHarmonicEquivLp ℓ).symm (b m) : C(Sphere2, ℝ)) x) =
      (4 * Real.pi) * ∑ m : Set.Icc (-(ℓ : ℤ)) (ℓ : ℤ), sphereHarmonic ℓ m x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hbm : b m = uVec m := by
      simp [b, coe_basisOfLinearIndependentOfCardEqFinrank']
    rw [hbm]
    dsimp only [uVec]
    rw [LinearEquiv.symm_apply_apply]
    change (c • sphereHarmonic ℓ m) x * (c • sphereHarmonic ℓ m) x = _
    simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    calc c * sphereHarmonic ℓ m x * (c * sphereHarmonic ℓ m x)
        = c ^ 2 * sphereHarmonic ℓ m x ^ 2 := by ring
      _ = 4 * Real.pi * sphereHarmonic ℓ m x ^ 2 := by rw [hc_sq]
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  rw [hrhs] at hzonal
  push_cast at hzonal
  rw [eq_div_iff hpi]
  linarith

end SphericalHarmonics

end Papers.arxiv_2601_14453
