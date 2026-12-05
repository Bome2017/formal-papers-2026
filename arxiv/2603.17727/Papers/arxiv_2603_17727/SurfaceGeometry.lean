module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shintaro Akamine, Wonjoo Lee, Seong-Deog
   Yang, "Bernstein-type Theorems for constant mean curvature surfaces in the three-dimensional
   light cone", arXiv:2603.17727, https://arxiv.org/abs/2603.17727. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17727.ComplexSchwarzian
public import Papers.arxiv_2603_17727.Models

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Matrix.Normed

/-!
# Surface Geometry, Gauss–Weingarten–Codazzi Equations, and Horosphere Graphs in $\mathbb{Q}^3_+$

Formalization of Section 2.4 of `arXiv:2603.17727v1` for spacelike conformal immersions into the
three-dimensional positive light cone $\mathbb{Q}^3_+ \subset \mathrm{Herm}(2, \mathbb{C})$:

1. **Real partial derivatives and Wirtinger bridges**: coordinate partials `partialU`, `partialV`,
   `partialUU`, `partialUV`, `partialVV` on `ℂ → E` and their exact complex linear combinations
   recovering `derivZ`, `derivZbar`, `derivZZ`, and `derivZZbar`.
2. **Lightlike Gauss map and fundamental forms**: the lightlike Gauss map
   `G : ℂ → ℚ³₋` (`IsLightlikeGaussMapOn`), its pointwise uniqueness (`unique_lightlikeGaussMapAt`),
   the first and second fundamental forms (`firstFundForm`, `secondFundForm`), conformal immersions
   (`IsConformalLightConeImmersionOn`), mean curvature `meanCurvature`, Hopf differential
   `hopfDiff`, and Gaussian curvature `gaussianCurvature`.
3. **Gauss–Weingarten equations**: the complex frame expansion identity
   (`hermInnerC_frame_expansion`) and the first two Gauss–Weingarten equations
   (`gaussWeingarten_ZZ`, `gaussWeingarten_ZZbar`); the third Gauss–Weingarten equation
   (`gaussWeingarten_G_Z`), the Gauss–Codazzi equations, and horosphere graph formulas follow in
   downstream modules.

## Main declarations

* `partialU`, `partialV`, `partialUU`, `partialUV`, `partialVV`: real coordinate partials on `ℂ`.
* `IsLightlikeGaussMapOn`, `unique_lightlikeGaussMapAt`: lightlike Gauss map `G : ℂ → ℚ³₋`.
* `firstFundForm`, `secondFundForm`, `IsConformalLightConeImmersionOn`, `meanCurvature`,
  `hopfDiff`, `gaussianCurvature`, `IsCMCSurfaceOn`, `IsZMCSurfaceOn`: conformal surface
  invariants in `ℚ³_+`.
* `hermInnerC_frame_expansion`, `gaussWeingarten_ZZ`, `gaussWeingarten_ZZbar`: complex frame
  expansion and first two Gauss–Weingarten equations.

## Source correspondence

* `BernsteinTypeTheoremsInLightCone.tex` (`arXiv:2603.17727v1`),
  Section 2.4 (`\label{Sec.2}`):
  - `\eqref{Eq:202507142137}`: `IsLightlikeGaussMapOn`, `unique_lightlikeGaussMapAt`.
  - `\eqref{eq:fff}`: `firstFundForm`, `secondFundForm`, `IsConformalLightConeImmersionOn`,
    `meanCurvature`, `hopfDiff`, `gaussianCurvature`.
  - `\eqref{Eq:202601281208PM}`: `gaussWeingarten_ZZ`, `gaussWeingarten_ZZbar`.

-/

public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped ComplexConjugate Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2603_17727

/-! ### 1. Real Partial Derivatives and Wirtinger Bridges -/

section RealPartials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- First partial derivative `∂_u f = fderiv ℝ f z 1` with respect to `u = Re z`. -/
@[expose] def partialU (f : ℂ → E) (z : ℂ) : E := fderiv ℝ f z 1
lemma partialU_def (f : ℂ → E) (z : ℂ) : partialU f z = fderiv ℝ f z 1 := rfl

/-- First partial derivative `∂_v f = fderiv ℝ f z I` with respect to `v = Im z`. -/
@[expose] def partialV (f : ℂ → E) (z : ℂ) : E := fderiv ℝ f z Complex.I
lemma partialV_def (f : ℂ → E) (z : ℂ) : partialV f z = fderiv ℝ f z Complex.I := rfl

/-- Second partial derivative `∂_u^2 f`. -/
@[expose] def partialUU (f : ℂ → E) (z : ℂ) : E := partialU (partialU f) z
lemma partialUU_def (f : ℂ → E) (z : ℂ) : partialUU f z = partialU (partialU f) z := rfl

/-- Mixed second partial derivative `∂_u ∂_v f`. -/
@[expose] def partialUV (f : ℂ → E) (z : ℂ) : E := partialU (partialV f) z
lemma partialUV_def (f : ℂ → E) (z : ℂ) : partialUV f z = partialU (partialV f) z := rfl

/-- Second partial derivative `∂_v^2 f`. -/
@[expose] def partialVV (f : ℂ → E) (z : ℂ) : E := partialV (partialV f) z
lemma partialVV_def (f : ℂ → E) (z : ℂ) : partialVV f z = partialV (partialV f) z := rfl

/-- Express `derivZ f z` in terms of `partialU f z` and `partialV f z`. -/
theorem derivZ_eq_partialU_sub_partialV (f : ℂ → E) (z : ℂ) :
    derivZ f z = (2 : ℂ)⁻¹ • (partialU f z - Complex.I • partialV f z) :=
  derivZ_eq_fderiv f z

/-- Express `derivZbar f z` in terms of `partialU f z` and `partialV f z`. -/
theorem derivZbar_eq_partialU_add_partialV (f : ℂ → E) (z : ℂ) :
    derivZbar f z = (2 : ℂ)⁻¹ • (partialU f z + Complex.I • partialV f z) :=
  derivZbar_eq_fderiv f z

/-- Recover `partialU f z = derivZ f z + derivZbar f z`. -/
theorem partialU_eq_derivZ_add_derivZbar (f : ℂ → E) (z : ℂ) :
    partialU f z = derivZ f z + derivZbar f z :=
  (derivZ_add_derivZbar f z).symm

/-- Recover `partialV f z = I • (derivZ f z - derivZbar f z)`. -/
theorem partialV_eq_I_smul_derivZ_sub_derivZbar (f : ℂ → E) (z : ℂ) :
    partialV f z = Complex.I • (derivZ f z - derivZbar f z) := by
  rw [derivZ_eq_partialU_sub_partialV, derivZbar_eq_partialU_add_partialV]
  have h1 : (2 : ℂ)⁻¹ • (partialU f z - Complex.I • partialV f z) -
      (2 : ℂ)⁻¹ • (partialU f z + Complex.I • partialV f z) =
      (-Complex.I) • partialV f z := by module
  rw [h1, smul_smul, show Complex.I * -Complex.I = (1 : ℂ) by
    rw [mul_neg, Complex.I_mul_I, neg_neg], one_smul]

/-- Second partial derivative `partialUU` in terms of `fderiv ℝ (fderiv ℝ f) z`. -/
theorem partialUU_eq_sndFDeriv {f : ℂ → E} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    partialUU f z = fderiv ℝ (fderiv ℝ f) z 1 1 := by
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : HasFDerivAt (partialU f) ((fderiv ℝ (fderiv ℝ f) z).flip 1) z :=
    (hD.hasFDerivAt.clm_apply (hasFDerivAt_const (1 : ℂ) z)).congr_fderiv (by ext v; simp)
  rw [partialUU_def, partialU_def, h1.fderiv]; rfl

/-- Second partial derivative `partialUV` in terms of `fderiv ℝ (fderiv ℝ f) z`. -/
theorem partialUV_eq_sndFDeriv {f : ℂ → E} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    partialUV f z = fderiv ℝ (fderiv ℝ f) z 1 Complex.I := by
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : HasFDerivAt (partialV f) ((fderiv ℝ (fderiv ℝ f) z).flip Complex.I) z :=
    (hD.hasFDerivAt.clm_apply (hasFDerivAt_const Complex.I z)).congr_fderiv (by ext v; simp)
  rw [partialUV_def, partialU_def, h1.fderiv, ContinuousLinearMap.flip_apply]

/-- Second partial derivative `partialVV` in terms of `fderiv ℝ (fderiv ℝ f) z`. -/
theorem partialVV_eq_sndFDeriv {f : ℂ → E} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    partialVV f z = fderiv ℝ (fderiv ℝ f) z Complex.I Complex.I := by
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : HasFDerivAt (partialV f) ((fderiv ℝ (fderiv ℝ f) z).flip Complex.I) z :=
    (hD.hasFDerivAt.clm_apply (hasFDerivAt_const Complex.I z)).congr_fderiv (by ext v; simp)
  rw [partialVV_def, partialV_def, h1.fderiv]; rfl

/-- `derivZZbar f z = (4 : ℂ)⁻¹ • (partialUU f z + partialVV f z)` on `C²` maps. -/
theorem derivZZbar_eq_partialUU_add_partialVV {f : ℂ → E} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    derivZZbar f z = (4 : ℂ)⁻¹ • (partialUU f z + partialVV f z) := by
  rw [derivZZbar_eq_sndFDeriv hf, partialUU_eq_sndFDeriv hf, partialVV_eq_sndFDeriv hf]

/-- `derivZZ f z = (4 : ℂ)⁻¹ • (partialUU f z - partialVV f z - (2 * I) • partialUV f z)` on
`C²` maps. -/
theorem derivZZ_eq_partialUU_sub_partialVV_sub_partialUV {f : ℂ → E} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) :
    derivZZ f z =
      (4 : ℂ)⁻¹ • (partialUU f z - partialVV f z - (2 * Complex.I) • partialUV f z) := by
  rw [derivZZ_eq_sndFDeriv hf, partialUU_eq_sndFDeriv hf, partialVV_eq_sndFDeriv hf,
    partialUV_eq_sndFDeriv hf]

end RealPartials

/-! ### 2. Differentiating `hermInnerC` and `hermInner` -/

section InnerDifferentiation

private lemma hermInnerC_bilinear (X₁ X₂ Y₁ Y₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    hermInnerC (X₁ + X₂) (Y₁ + Y₂) =
      hermInnerC X₁ Y₁ + hermInnerC X₁ Y₂ + hermInnerC X₂ Y₁ + hermInnerC X₂ Y₂ := by
  rw [hermInnerC_add_left, hermInnerC_add_right, hermInnerC_add_right]; ring

private lemma norm_hermInnerC_le (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖hermInnerC X Y‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  have hent (M : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) : ‖M i j‖ ≤ ‖M‖ :=
    (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)
  rw [hermInnerC_eq_entries, norm_mul]
  have hhalf : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hhalf]
  have htri : ‖X 0 0 * Y 1 1 + X 1 1 * Y 0 0 - X 0 1 * Y 1 0 - X 1 0 * Y 0 1‖ ≤
      ‖X 0 0‖ * ‖Y 1 1‖ + ‖X 1 1‖ * ‖Y 0 0‖ + ‖X 0 1‖ * ‖Y 1 0‖ + ‖X 1 0‖ * ‖Y 0 1‖ := by
    have hA := norm_sub_le (X 0 0 * Y 1 1 + X 1 1 * Y 0 0 - X 0 1 * Y 1 0) (X 1 0 * Y 0 1)
    have hB := norm_sub_le (X 0 0 * Y 1 1 + X 1 1 * Y 0 0) (X 0 1 * Y 1 0)
    have hC := norm_add_le (X 0 0 * Y 1 1) (X 1 1 * Y 0 0)
    simp only [norm_mul] at hA hB hC
    linarith
  have h1 := mul_le_mul (hent X 0 0) (hent Y 1 1) (norm_nonneg _) (norm_nonneg _)
  have h2 := mul_le_mul (hent X 1 1) (hent Y 0 0) (norm_nonneg _) (norm_nonneg _)
  have h3 := mul_le_mul (hent X 0 1) (hent Y 1 0) (norm_nonneg _) (norm_nonneg _)
  have h4 := mul_le_mul (hent X 1 0) (hent Y 0 1) (norm_nonneg _) (norm_nonneg _)
  linarith

private lemma hasFDerivAt_hermInnerC_pair (X₀ Y₀ : Matrix (Fin 2) (Fin 2) ℂ) :
    HasFDerivAt (fun p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ ↦
      hermInnerC p.1 p.2)
      ((LinearMap.mk₂ ℝ hermInnerC hermInnerC_add_left
        (fun c X Y ↦ by
          have hc : c • X = (c : ℂ) • X := by ext i j; simp [Complex.real_smul]
          rw [hc, hermInnerC_smul_left, Complex.real_smul])
        hermInnerC_add_right
        (fun c X Y ↦ by
          have hc : c • Y = (c : ℂ) • Y := by ext i j; simp [Complex.real_smul]
          rw [hc, hermInnerC_smul_right, Complex.real_smul])).mkContinuous₂ 2
        norm_hermInnerC_le |>.isBoundedBilinearMap.deriv (X₀, Y₀))
      (X₀, Y₀) :=
  ((LinearMap.mk₂ ℝ hermInnerC hermInnerC_add_left
    (fun c X Y ↦ by
      have hc : c • X = (c : ℂ) • X := by ext i j; simp [Complex.real_smul]
      rw [hc, hermInnerC_smul_left, Complex.real_smul])
    hermInnerC_add_right
    (fun c X Y ↦ by
      have hc : c • Y = (c : ℂ) • Y := by ext i j; simp [Complex.real_smul]
      rw [hc, hermInnerC_smul_right, Complex.real_smul])).mkContinuous₂ 2
    norm_hermInnerC_le).isBoundedBilinearMap.hasFDerivAt (X₀, Y₀)

/-- Product rule for `derivZ` applied to `w ↦ hermInnerC (X w) (Y w)`. -/
theorem derivZ_hermInnerC {X Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ}
    (hX : DifferentiableAt ℝ X z) (hY : DifferentiableAt ℝ Y z) :
    derivZ (fun w ↦ hermInnerC (X w) (Y w)) z =
      hermInnerC (derivZ X z) (Y z) + hermInnerC (X z) (derivZ Y z) := by
  have hcomp :=
    (hasFDerivAt_hermInnerC_pair (X z) (Y z)).comp z (hX.hasFDerivAt.prodMk hY.hasFDerivAt)
  have hdir (v : ℂ) : fderiv ℝ (fun w ↦ hermInnerC (X w) (Y w)) z v =
      hermInnerC (fderiv ℝ X z v) (Y z) + hermInnerC (X z) (fderiv ℝ Y z v) := by
    change fderiv ℝ ((fun p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ ↦
      hermInnerC p.1 p.2) ∘ fun x ↦ (X x, Y x)) z v = _
    rw [congrFun (congrArg DFunLike.coe hcomp.fderiv) v]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, IsBoundedBilinearMap.deriv_apply]
    exact add_comm _ _
  rw [derivZ_eq_fderiv, derivZ_eq_fderiv, derivZ_eq_fderiv, hdir 1, hdir Complex.I]
  have hmul (a : ℂ) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
      hermInnerC (a • M) N = a * hermInnerC M N := hermInnerC_smul_left a M N
  have hmul' (a : ℂ) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
      hermInnerC M (a • N) = a * hermInnerC M N := hermInnerC_smul_right a M N
  rw [smul_eq_mul, smul_eq_mul, hmul, hmul', hermInnerC_sub_left, hermInnerC_sub_right, hmul, hmul']
  ring_nf; ac_rfl

/-- Product rule for `derivZbar` applied to `w ↦ hermInnerC (X w) (Y w)`. -/
theorem derivZbar_hermInnerC {X Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ}
    (hX : DifferentiableAt ℝ X z) (hY : DifferentiableAt ℝ Y z) :
    derivZbar (fun w ↦ hermInnerC (X w) (Y w)) z =
      hermInnerC (derivZbar X z) (Y z) + hermInnerC (X z) (derivZbar Y z) := by
  have hcomp :=
    (hasFDerivAt_hermInnerC_pair (X z) (Y z)).comp z (hX.hasFDerivAt.prodMk hY.hasFDerivAt)
  have hdir (v : ℂ) : fderiv ℝ (fun w ↦ hermInnerC (X w) (Y w)) z v =
      hermInnerC (fderiv ℝ X z v) (Y z) + hermInnerC (X z) (fderiv ℝ Y z v) := by
    change fderiv ℝ ((fun p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ ↦
      hermInnerC p.1 p.2) ∘ fun x ↦ (X x, Y x)) z v = _
    rw [congrFun (congrArg DFunLike.coe hcomp.fderiv) v]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, IsBoundedBilinearMap.deriv_apply]
    exact add_comm _ _
  rw [derivZbar_eq_fderiv, derivZbar_eq_fderiv, derivZbar_eq_fderiv, hdir 1, hdir Complex.I]
  have hmul (a : ℂ) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
      hermInnerC (a • M) N = a * hermInnerC M N := hermInnerC_smul_left a M N
  have hmul' (a : ℂ) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
      hermInnerC M (a • N) = a * hermInnerC M N := hermInnerC_smul_right a M N
  rw [smul_eq_mul, smul_eq_mul, hmul, hmul', hermInnerC_add_left, hermInnerC_add_right, hmul, hmul']
  ring_nf; ac_rfl

/-- `realDerivZ` of `w ↦ hermInner (X w) (Y w)` equals
`hermInnerC (derivZ X z) (Y z) + hermInnerC (X z) (derivZ Y z)` when `X, Y` are Hermitian-valued. -/
theorem realDerivZ_hermInner_of_isHermitian {X Y : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ}
    (hX : DifferentiableAt ℝ X z) (hY : DifferentiableAt ℝ Y z)
    (hXH : ∀ w, (X w).IsHermitian) (hYH : ∀ w, (Y w).IsHermitian) :
    realDerivZ (fun w ↦ hermInner (X w) (Y w)) z =
      hermInnerC (derivZ X z) (Y z) + hermInnerC (X z) (derivZ Y z) := by
  have heq : (fun w ↦ ((hermInner (X w) (Y w) : ℝ) : ℂ)) = fun w ↦ hermInnerC (X w) (Y w) :=
    funext fun w ↦ (hermInnerC_of_isHermitian (hXH w) (hYH w)).symm
  rw [realDerivZ_def, heq, derivZ_hermInnerC hX hY]

end InnerDifferentiation

/-! ### 3. Lightlike Gauss Map, Fundamental Forms, and Curvatures -/

section SurfaceInvariants

/-- `G : ℂ → Mat(2, ℂ)` is a lightlike Gauss map for `X` on `U` if `G z ∈ ℚ³₋`,
`⟨G z, X_u z⟩ = 0`, `⟨G z, X_v z⟩ = 0`, and `⟨G z, X z⟩ = 1` for all `z ∈ U`. -/
@[expose] def IsLightlikeGaussMapOn (X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (U : Set ℂ) : Prop :=
  ∀ z ∈ U, G z ∈ lightConeNeg ∧ hermInner (G z) (partialU X z) = 0 ∧
    hermInner (G z) (partialV X z) = 0 ∧ hermInner (G z) (X z) = 1

lemma isLightlikeGaussMapOn_def (X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (U : Set ℂ) :
    IsLightlikeGaussMapOn X G U ↔
      ∀ z ∈ U, G z ∈ lightConeNeg ∧ hermInner (G z) (partialU X z) = 0 ∧
        hermInner (G z) (partialV X z) = 0 ∧ hermInner (G z) (X z) = 1 := Iff.rfl

/-- First fundamental form `(g_{ij})_{1 ≤ i,j ≤ 2}` of `X` at `z`. -/
@[expose] def firstFundForm (X : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![hermInner (partialU X z) (partialU X z), hermInner (partialU X z) (partialV X z)],
    ![hermInner (partialV X z) (partialU X z), hermInner (partialV X z) (partialV X z)]]

lemma firstFundForm_def (X : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    firstFundForm X z =
      Matrix.of
        ![![hermInner (partialU X z) (partialU X z), hermInner (partialU X z) (partialV X z)],
          ![hermInner (partialV X z) (partialU X z),
            hermInner (partialV X z) (partialV X z)]] := rfl

/-- Second fundamental form `(A_{ij})_{1 ≤ i,j ≤ 2}` of `X` with lightlike Gauss map `G` at `z`. -/
@[expose] def secondFundForm (X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![hermInner (G z) (partialUU X z), hermInner (G z) (partialUV X z)],
    ![hermInner (G z) (partialUV X z), hermInner (G z) (partialVV X z)]]

lemma secondFundForm_def (X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    secondFundForm X G z =
      Matrix.of ![![hermInner (G z) (partialUU X z), hermInner (G z) (partialUV X z)],
        ![hermInner (G z) (partialUV X z), hermInner (G z) (partialVV X z)]] := rfl

/-- A `C³` map `X : ℂ → Mat(2, ℂ)` is a conformal spacelike immersion into `ℚ³₊` on an open set `U`
with `C²` conformal factor `ω` if `X z ∈ ℚ³₊` and `firstFundForm X z = e^{2ω(z)} I₂` on `U`. -/
@[expose] def IsConformalLightConeImmersionOn (X : ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (ω : ℂ → ℝ) (U : Set ℂ) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 3 X U ∧ ContDiffOn ℝ 2 ω U ∧ (∀ z ∈ U, X z ∈ lightConePos) ∧
    ∀ z ∈ U, firstFundForm X z = Real.exp (2 * ω z) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Mean curvature `H = 2 e^{-2ω} ⟨G, X_{z\bar{z}}⟩` of a conformal spacelike immersion in `ℚ³₊`. -/
@[expose] def meanCurvature (X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ω : ℂ → ℝ) (z : ℂ) : ℝ :=
  2 * Real.exp (-2 * ω z) * (hermInnerC (G z) (derivZZbar X z)).re

lemma meanCurvature_def (X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ω : ℂ → ℝ) (z : ℂ) :
    meanCurvature X G ω z = 2 * Real.exp (-2 * ω z) * (hermInnerC (G z) (derivZZbar X z)).re := rfl

/-- Hopf differential coefficient `Q = ⟨G, X_{zz}⟩` of `X` with lightlike Gauss map `G`. -/
@[expose] def hopfDiff (X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) : ℂ :=
  hermInnerC (G z) (derivZZ X z)

lemma hopfDiff_def (X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    hopfDiff X G z = hermInnerC (G z) (derivZZ X z) := rfl

/-- Gaussian curvature `K = H² - 4 |Q|² e^{-4ω}` of a conformal spacelike immersion in `ℚ³₊`. -/
@[expose] def gaussianCurvature (X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ω : ℂ → ℝ) (z : ℂ) : ℝ :=
  (meanCurvature X G ω z) ^ 2 - 4 * ‖hopfDiff X G z‖ ^ 2 * Real.exp (-4 * ω z)

lemma gaussianCurvature_def (X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ω : ℂ → ℝ) (z : ℂ) :
    gaussianCurvature X G ω z =
      (meanCurvature X G ω z) ^ 2 - 4 * ‖hopfDiff X G z‖ ^ 2 * Real.exp (-4 * ω z) := rfl

/-- Constant mean curvature `H₀` on `U`. -/
@[expose] def IsCMCSurfaceOn (X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ω : ℂ → ℝ) (H₀ : ℝ)
    (U : Set ℂ) : Prop :=
  ∀ z ∈ U, meanCurvature X G ω z = H₀

/-- Zero mean curvature (`H ≡ 0`) on `U`. -/
@[expose] def IsZMCSurfaceOn (X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (ω : ℂ → ℝ) (U : Set ℂ) : Prop :=
  IsCMCSurfaceOn X G ω 0 U

private lemma isHermitian_fderiv_of_isHermitian {X : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    (hH : ∀ w, (X w).IsHermitian) {z : ℂ} (hXd : DifferentiableAt ℝ X z) (v : ℂ) :
    (fderiv ℝ X z v).IsHermitian := by
  have hstar_eq : (fun w ↦ star (X w)) = X := funext fun w ↦ (hH w).eq
  have hcomp : HasFDerivAt (fun w ↦ star (X w))
      ((starL ℝ).toContinuousLinearMap.comp (fderiv ℝ X z)) z :=
    (starL ℝ).hasFDerivAt.comp z hXd.hasFDerivAt
  have hfd : fderiv ℝ (fun w ↦ star (X w)) z =
      (starL ℝ).toContinuousLinearMap.comp (fderiv ℝ X z) := hcomp.fderiv
  rw [hstar_eq] at hfd
  have hv := congrArg (fun L : ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ ↦ L v) hfd
  exact Matrix.isHermitian_iff_isSelfAdjoint.mpr hv.symm

private lemma isHermitian_partialU_of_immersion {X : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {ω : ℂ → ℝ} {U : Set ℂ} (hX : IsConformalLightConeImmersionOn X ω U)
    {z : ℂ} (hz : z ∈ U) : (partialU X z).IsHermitian := by
  classical
  rcases hX with ⟨hUo, hXcd, _, hXcone, _⟩
  let X' : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w ↦ if w ∈ U then X w else X z
  have hev : X' =ᶠ[𝓝 z] X :=
    Filter.Eventually.mono (hUo.mem_nhds hz) fun w hw ↦ ite_eq_left_iff.mpr fun h ↦ absurd hw h
  have hX'H : ∀ w, (X' w).IsHermitian := fun w ↦ by
    dsimp only [X']; split_ifs with hw
    · exact (mem_lightConePos_iff.mp (hXcone w hw)).1
    · exact (mem_lightConePos_iff.mp (hXcone z hz)).1
  have hX'd : DifferentiableAt ℝ X' z :=
    ((hXcd.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hz)).congr_of_eventuallyEq
      hev
  rw [partialU_def]
  exact (hev.fderiv_eq (𝕜 := ℝ)) ▸ isHermitian_fderiv_of_isHermitian hX'H hX'd 1

private lemma isHermitian_partialV_of_immersion {X : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {ω : ℂ → ℝ} {U : Set ℂ} (hX : IsConformalLightConeImmersionOn X ω U)
    {z : ℂ} (hz : z ∈ U) : (partialV X z).IsHermitian := by
  classical
  rcases hX with ⟨hUo, hXcd, _, hXcone, _⟩
  let X' : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun w ↦ if w ∈ U then X w else X z
  have hev : X' =ᶠ[𝓝 z] X :=
    Filter.Eventually.mono (hUo.mem_nhds hz) fun w hw ↦ ite_eq_left_iff.mpr fun h ↦ absurd hw h
  have hX'H : ∀ w, (X' w).IsHermitian := fun w ↦ by
    dsimp only [X']; split_ifs with hw
    · exact (mem_lightConePos_iff.mp (hXcone w hw)).1
    · exact (mem_lightConePos_iff.mp (hXcone z hz)).1
  have hX'd : DifferentiableAt ℝ X' z :=
    ((hXcd.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hz)).congr_of_eventuallyEq
      hev
  rw [partialV_def]
  exact (hev.fderiv_eq (𝕜 := ℝ)) ▸ isHermitian_fderiv_of_isHermitian hX'H hX'd Complex.I

private lemma firstFundForm_entries_of_immersion {X : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {ω : ℂ → ℝ} {U : Set ℂ} (hX : IsConformalLightConeImmersionOn X ω U)
    {z : ℂ} (hz : z ∈ U) :
    hermInner (partialU X z) (partialU X z) = Real.exp (2 * ω z) ∧
      hermInner (partialU X z) (partialV X z) = 0 ∧
      hermInner (partialV X z) (partialV X z) = Real.exp (2 * ω z) := by
  have hffz := hX.2.2.2.2 z hz
  exact ⟨by simpa [firstFundForm_def] using congrFun (congrFun hffz 0) 0,
    by simpa [firstFundForm_def] using congrFun (congrFun hffz 0) 1,
    by simpa [firstFundForm_def] using congrFun (congrFun hffz 1) 1⟩

/-- Along a conformal spacelike immersion, `⟨X_z, X_z⟩_ℂ = 0` and
`⟨X_z, X_{\bar{z}}⟩_ℂ = e^{2ω} / 2`. -/
theorem hermInnerC_derivZ_laws {X : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {ω : ℂ → ℝ} {U : Set ℂ}
    (hX : IsConformalLightConeImmersionOn X ω U) {z : ℂ} (hz : z ∈ U) :
    hermInnerC (derivZ X z) (derivZ X z) = 0 ∧
      hermInnerC (derivZ X z) (derivZbar X z) = ((Real.exp (2 * ω z) : ℝ) : ℂ) / 2 := by
  have huH := isHermitian_partialU_of_immersion hX hz
  have hvH := isHermitian_partialV_of_immersion hX hz
  obtain ⟨huu, huv, hvv⟩ := firstFundForm_entries_of_immersion hX hz
  have huuC : hermInnerC (partialU X z) (partialU X z) = ((Real.exp (2 * ω z) : ℝ) : ℂ) := by
    rw [hermInnerC_of_isHermitian huH huH, huu]
  have huvC : hermInnerC (partialU X z) (partialV X z) = 0 := by
    rw [hermInnerC_of_isHermitian huH hvH, huv, Complex.ofReal_zero]
  have hvvC : hermInnerC (partialV X z) (partialV X z) = ((Real.exp (2 * ω z) : ℝ) : ℂ) := by
    rw [hermInnerC_of_isHermitian hvH hvH, hvv]
  rw [derivZ_eq_partialU_sub_partialV, derivZbar_eq_partialU_add_partialV]
  have hsub : (2 : ℂ)⁻¹ • (partialU X z - Complex.I • partialV X z) =
      (2 : ℂ)⁻¹ • partialU X z + (-(2 : ℂ)⁻¹ * Complex.I) • partialV X z := by module
  have hadd : (2 : ℂ)⁻¹ • (partialU X z + Complex.I • partialV X z) =
      (2 : ℂ)⁻¹ • partialU X z + ((2 : ℂ)⁻¹ * Complex.I) • partialV X z := by module
  rw [hsub, hadd]
  refine ⟨?_, ?_⟩
  · rw [hermInnerC_bilinear, hermInnerC_smul_left, hermInnerC_smul_right, hermInnerC_smul_left,
      hermInnerC_smul_right, hermInnerC_smul_left, hermInnerC_smul_right, hermInnerC_smul_left,
      hermInnerC_smul_right, hermInnerC_comm (partialV X z) (partialU X z), huuC, huvC, hvvC]
    ring_nf; rw [Complex.I_sq]; ring
  · rw [hermInnerC_bilinear, hermInnerC_smul_left, hermInnerC_smul_right, hermInnerC_smul_left,
      hermInnerC_smul_right, hermInnerC_smul_left, hermInnerC_smul_right, hermInnerC_smul_left,
      hermInnerC_smul_right, hermInnerC_comm (partialV X z) (partialU X z), huuC, huvC, hvvC]
    ring_nf; rw [Complex.I_sq]; ring

private lemma hermInnerC_derivZ_self_eq_zero {X : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {ω : ℂ → ℝ} {U : Set ℂ} (hX : IsConformalLightConeImmersionOn X ω U)
    {z : ℂ} (hz : z ∈ U) : hermInnerC (derivZ X z) (X z) = 0 := by
  have hXd : DifferentiableAt ℝ X z :=
    (hX.2.1.differentiableOn (by norm_num)).differentiableAt (hX.1.mem_nhds hz)
  have hev0 : (fun w ↦ hermInnerC (X w) (X w)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) :=
    Filter.Eventually.mono (hX.1.mem_nhds hz) fun w hw ↦ by
      dsimp only
      rw [hermInnerC_of_isHermitian (mem_lightConePos_iff.mp (hX.2.2.2.1 w hw)).1
        (mem_lightConePos_iff.mp (hX.2.2.2.1 w hw)).1,
        (mem_lightConePos_iff.mp (hX.2.2.2.1 w hw)).2.1, Complex.ofReal_zero]
  have h1 := derivZ_hermInnerC hXd hXd
  rw [Filter.EventuallyEq.derivZ_eq hev0, derivZ_const, hermInnerC_comm (X z) (derivZ X z)] at h1
  linear_combination -h1 / 2

private lemma hermInnerC_derivZbar_self_eq_zero {X : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {ω : ℂ → ℝ} {U : Set ℂ} (hX : IsConformalLightConeImmersionOn X ω U)
    {z : ℂ} (hz : z ∈ U) : hermInnerC (derivZbar X z) (X z) = 0 := by
  have hXd : DifferentiableAt ℝ X z :=
    (hX.2.1.differentiableOn (by norm_num)).differentiableAt (hX.1.mem_nhds hz)
  have hev0 : (fun w ↦ hermInnerC (X w) (X w)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) :=
    Filter.Eventually.mono (hX.1.mem_nhds hz) fun w hw ↦ by
      dsimp only
      rw [hermInnerC_of_isHermitian (mem_lightConePos_iff.mp (hX.2.2.2.1 w hw)).1
        (mem_lightConePos_iff.mp (hX.2.2.2.1 w hw)).1,
        (mem_lightConePos_iff.mp (hX.2.2.2.1 w hw)).2.1, Complex.ofReal_zero]
  have h1 := derivZbar_hermInnerC hXd hXd
  rw [Filter.EventuallyEq.derivZbar_eq hev0, derivZbar_const,
    hermInnerC_comm (X z) (derivZbar X z)] at h1
  linear_combination -h1 / 2

/-- Nondegeneracy of the complex frame `{X z, G z, derivZ X z, derivZbar X z}` with respect to
`hermInnerC`. -/
theorem eq_zero_of_hermInnerC_frame_eq_zero {X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {ω : ℂ → ℝ} {U : Set ℂ} (hX : IsConformalLightConeImmersionOn X ω U)
    (hG : IsLightlikeGaussMapOn X G U) {z : ℂ} (hz : z ∈ U) {W : Matrix (Fin 2) (Fin 2) ℂ}
    (hWX : hermInnerC W (X z) = 0) (hWG : hermInnerC W (G z) = 0)
    (hWz : hermInnerC W (derivZ X z) = 0) (hWzb : hermInnerC W (derivZbar X z) = 0) :
    W = 0 := by
  classical
  have hWu : hermInnerC W (partialU X z) = 0 := by
    rw [partialU_eq_derivZ_add_derivZbar, hermInnerC_add_right, hWz, hWzb, add_zero]
  have hWv : hermInnerC W (partialV X z) = 0 := by
    rw [partialV_eq_I_smul_derivZ_sub_derivZbar, hermInnerC_smul_right, hermInnerC_sub_right,
      hWz, hWzb, sub_zero, mul_zero]
  have huH := isHermitian_partialU_of_immersion hX hz
  have hvH := isHermitian_partialV_of_immersion hX hz
  have hXz := hermInnerC_derivZ_self_eq_zero hX hz
  have hXzb := hermInnerC_derivZbar_self_eq_zero hX hz
  obtain ⟨huu, huv, hvv⟩ := firstFundForm_entries_of_immersion hX hz
  obtain ⟨_, _, _, hXcone, _⟩ := hX
  obtain ⟨hGzG, hGzu, hGzv, hGzX⟩ := hG z hz
  have hXH : (X z).IsHermitian := (mem_lightConePos_iff.mp (hXcone z hz)).1
  have hGH : (G z).IsHermitian := (mem_lightConeNeg_iff.mp hGzG).1
  have hXu_orth : hermInner (X z) (partialU X z) = 0 := by
    rw [hermInner_comm, hermInner_def, partialU_eq_derivZ_add_derivZbar, hermInnerC_add_left,
      hXz, hXzb, add_zero, Complex.zero_re]
  have hXv_orth : hermInner (X z) (partialV X z) = 0 := by
    rw [hermInner_comm, hermInner_def, partialV_eq_I_smul_derivZ_sub_derivZbar,
      hermInnerC_smul_left, hermInnerC_sub_left, hXz, hXzb, sub_zero, mul_zero, Complex.zero_re]
  -- Decompose `W = H₁ + I • H₂` into Hermitian and skew-Hermitian parts.
  let H₁ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (W + Wᴴ)
  let H₂ : Matrix (Fin 2) (Fin 2) ℂ := (-(1 / 2 : ℂ) * Complex.I) • (W - Wᴴ)
  have hH₁_herm : H₁.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    simp only [H₁, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, star_smul,
      star_add, star_star]
    have hconj : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [hconj, add_comm (star (W j i)) (W i j)]
  have hH₂_herm : H₂.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    simp only [H₂, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, star_smul,
      star_sub, star_star]
    have hconj : star (-(1 / 2 : ℂ) * Complex.I) = (1 / 2 : ℂ) * Complex.I := by simp
    rw [hconj]; ring
  have hW_decomp : W = H₁ + Complex.I • H₂ := by
    ext i j; simp only [H₁, H₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.conjTranspose_apply, smul_eq_mul]
    calc W i j = ((1 / 2 : ℂ) * (W i j + star (W j i))) +
          ((1 / 2 : ℂ) * (-Complex.I ^ 2)) * (W i j - star (W j i)) := by
            rw [Complex.I_sq]; ring
      _ = _ := by ring
  have hconj_herm {Y : Matrix (Fin 2) (Fin 2) ℂ} (hYH : Y.IsHermitian) :
      hermInnerC Wᴴ Y = star (hermInnerC W Y) := by
    rw [hermInnerC_eq_entries, hermInnerC_eq_entries, star_mul, star_sub, star_sub, star_add,
      star_mul, star_mul, star_mul, star_mul]
    have hc : star (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by simp
    rw [hc, hYH.apply 0 0, hYH.apply 1 1, hYH.apply 0 1, hYH.apply 1 0]
    simp only [Matrix.conjTranspose_apply]; ring
  have horth_H (H : Matrix (Fin 2) (Fin 2) ℂ) (hHH : H.IsHermitian)
      (hH : ∀ Y : Matrix (Fin 2) (Fin 2) ℂ, Y.IsHermitian → hermInnerC W Y = 0 →
        hermInnerC H Y = 0) : H = 0 := by
    have h1 := hH (X z) hXH hWX
    have h2 := hH (G z) hGH hWG
    have h3 := hH (partialU X z) huH hWu
    have h4 := hH (partialV X z) hvH hWv
    -- Any Hermitian matrix `H` is a linear combination of `X, G, X_u, X_v`.
    let e₀ := hermCoords (X z); let e₁ := hermCoords (G z)
    let e₂ := hermCoords (partialU X z); let e₃ := hermCoords (partialV X z)
    let v := hermCoords H
    have hv0 : PseudoEuclidean.minkowskiInner v e₀ = 0 := by
      rw [← hermInner_eq_minkowskiInner_hermCoords hHH hXH, hermInner_def, h1, Complex.zero_re]
    have hv1 : PseudoEuclidean.minkowskiInner v e₁ = 0 := by
      rw [← hermInner_eq_minkowskiInner_hermCoords hHH hGH, hermInner_def, h2, Complex.zero_re]
    have hv2 : PseudoEuclidean.minkowskiInner v e₂ = 0 := by
      rw [← hermInner_eq_minkowskiInner_hermCoords hHH huH, hermInner_def, h3, Complex.zero_re]
    have hv3 : PseudoEuclidean.minkowskiInner v e₃ = 0 := by
      rw [← hermInner_eq_minkowskiInner_hermCoords hHH hvH, hermInner_def, h4, Complex.zero_re]
    -- Show `e₀, e₁, e₂, e₃` span `Fin 4 → ℝ` via the nondegenerate Minkowski pairing.
    have he01 : PseudoEuclidean.minkowskiInner e₀ e₁ = 1 := by
      rw [← hermInner_eq_minkowskiInner_hermCoords hXH hGH, hermInner_comm, hGzX]
    have he22 : PseudoEuclidean.minkowskiInner e₂ e₂ = Real.exp (2 * ω z) := by
      rw [← hermInner_eq_minkowskiInner_hermCoords huH huH, huu]
    have he23 : PseudoEuclidean.minkowskiInner e₂ e₃ = 0 := by
      rw [← hermInner_eq_minkowskiInner_hermCoords huH hvH, huv]
    have he33 : PseudoEuclidean.minkowskiInner e₃ e₃ = Real.exp (2 * ω z) := by
      rw [← hermInner_eq_minkowskiInner_hermCoords hvH hvH, hvv]
    have he00 : PseudoEuclidean.minkowskiInner e₀ e₀ = 0 := by
      rw [← hermInner_eq_minkowskiInner_hermCoords hXH hXH,
        (mem_lightConePos_iff.mp (hXcone z hz)).2.1]
    have he11 : PseudoEuclidean.minkowskiInner e₁ e₁ = 0 := by
      rw [← hermInner_eq_minkowskiInner_hermCoords hGH hGH, (mem_lightConeNeg_iff.mp hGzG).2.1]
    have he02 : PseudoEuclidean.minkowskiInner e₀ e₂ = 0 := by
      rw [← hermInner_eq_minkowskiInner_hermCoords hXH huH, hXu_orth]
    have he03 : PseudoEuclidean.minkowskiInner e₀ e₃ = 0 := by
      rw [← hermInner_eq_minkowskiInner_hermCoords hXH hvH, hXv_orth]
    have he12 : PseudoEuclidean.minkowskiInner e₁ e₂ = 0 := by
      rw [← hermInner_eq_minkowskiInner_hermCoords hGH huH, hGzu]
    have he13 : PseudoEuclidean.minkowskiInner e₁ e₃ = 0 := by
      rw [← hermInner_eq_minkowskiInner_hermCoords hGH hvH, hGzv]
    have hlin_indep : LinearIndependent ℝ ![e₀, e₁, e₂, e₃] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h0 : PseudoEuclidean.signedInner PseudoEuclidean.minkowski13Sign
          (∑ i, c i • ![e₀, e₁, e₂, e₃] i) e₁ = 0 := by
        rw [hc, PseudoEuclidean.signedInner_zero_left]
      have h1' : PseudoEuclidean.signedInner PseudoEuclidean.minkowski13Sign
          (∑ i, c i • ![e₀, e₁, e₂, e₃] i) e₀ = 0 := by
        rw [hc, PseudoEuclidean.signedInner_zero_left]
      have h2' : PseudoEuclidean.signedInner PseudoEuclidean.minkowski13Sign
          (∑ i, c i • ![e₀, e₁, e₂, e₃] i) e₂ = 0 := by
        rw [hc, PseudoEuclidean.signedInner_zero_left]
      have h3' : PseudoEuclidean.signedInner PseudoEuclidean.minkowski13Sign
          (∑ i, c i • ![e₀, e₁, e₂, e₃] i) e₃ = 0 := by
        rw [hc, PseudoEuclidean.signedInner_zero_left]
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        PseudoEuclidean.signedInner_add_left, PseudoEuclidean.signedInner_smul_left,
        PseudoEuclidean.signedInner_comm PseudoEuclidean.minkowski13Sign e₁ e₀,
        PseudoEuclidean.signedInner_comm PseudoEuclidean.minkowski13Sign e₂ e₀,
        PseudoEuclidean.signedInner_comm PseudoEuclidean.minkowski13Sign e₃ e₀,
        PseudoEuclidean.signedInner_comm PseudoEuclidean.minkowski13Sign e₂ e₁,
        PseudoEuclidean.signedInner_comm PseudoEuclidean.minkowski13Sign e₃ e₁,
        PseudoEuclidean.signedInner_comm PseudoEuclidean.minkowski13Sign e₃ e₂] at h0 h1' h2' h3'
      simp only [← PseudoEuclidean.minkowskiInner_def, he00, he01, he11, he02, he12, he22,
        he03, he13, he23, he33] at h0 h1' h2' h3'
      have hexp_ne : Real.exp (2 * ω z) ≠ 0 := (Real.exp_pos _).ne'
      intro i; fin_cases i
      · dsimp; linarith
      · dsimp; linarith
      · dsimp; exact (mul_eq_zero.mp (by linarith)).resolve_right hexp_ne
      · dsimp; exact (mul_eq_zero.mp (by linarith)).resolve_right hexp_ne
    have hspan : Submodule.span ℝ (Set.range ![e₀, e₁, e₂, e₃]) = ⊤ :=
      hlin_indep.span_eq_top_of_card_eq_finrank (by simp)
    have hv_orth_all : ∀ u : Fin 4 → ℝ, PseudoEuclidean.minkowskiBilin v u = 0 := by
      intro u
      have hu_mem : u ∈ Submodule.span ℝ (Set.range ![e₀, e₁, e₂, e₃]) := by rw [hspan]; trivial
      induction hu_mem using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨i, rfl⟩
        fin_cases i
        · exact hv0
        · exact hv1
        · exact hv2
        · exact hv3
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul a x _ hx => rw [map_smul, hx, smul_zero]
    have hv_zero : v = 0 := by
      ext i; fin_cases i
      · simpa [PseudoEuclidean.minkowskiBilin_def, Fin.sum_univ_four] using
          hv_orth_all (Pi.single 0 1)
      · simpa [PseudoEuclidean.minkowskiBilin_def, Fin.sum_univ_four] using
          hv_orth_all (Pi.single 1 1)
      · simpa [PseudoEuclidean.minkowskiBilin_def, Fin.sum_univ_four] using
          hv_orth_all (Pi.single 2 1)
      · simpa [PseudoEuclidean.minkowskiBilin_def, Fin.sum_univ_four] using
          hv_orth_all (Pi.single 3 1)
    rw [← hermMatrix_hermCoords hHH, show hermCoords H = 0 from hv_zero, hermMatrix_zero]
  have hH₁0 : H₁ = 0 := horth_H H₁ hH₁_herm fun Y hYH hWY ↦ by
    dsimp only [H₁]; rw [hermInnerC_smul_left, hermInnerC_add_left, hWY, hconj_herm hYH, hWY]; simp
  have hH₂0 : H₂ = 0 := horth_H H₂ hH₂_herm fun Y hYH hWY ↦ by
    dsimp only [H₂]; rw [hermInnerC_smul_left, hermInnerC_sub_left, hWY, hconj_herm hYH, hWY]; simp
  rw [hW_decomp, hH₁0, hH₂0, smul_zero, add_zero]

/-- Exact complex frame expansion of any `W : Mat(2, ℂ)` along `{X, G, X_z, X_{\bar{z}}}`. -/
theorem hermInnerC_frame_expansion {X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {ω : ℂ → ℝ} {U : Set ℂ} (hX : IsConformalLightConeImmersionOn X ω U)
    (hG : IsLightlikeGaussMapOn X G U) {z : ℂ} (hz : z ∈ U) (W : Matrix (Fin 2) (Fin 2) ℂ) :
    W = hermInnerC W (G z) • X z + hermInnerC W (X z) • G z +
      (2 * ((Real.exp (-2 * ω z) : ℝ) : ℂ) * hermInnerC W (derivZbar X z)) • derivZ X z +
      (2 * ((Real.exp (-2 * ω z) : ℝ) : ℂ) * hermInnerC W (derivZ X z)) • derivZbar X z := by
  classical
  obtain ⟨hXzz, hXzzb⟩ := hermInnerC_derivZ_laws hX hz
  obtain ⟨hGzG, hGzu, hGzv, hGzX⟩ := hG z hz
  have hXX : hermInnerC (X z) (X z) = 0 := by
    rw [hermInnerC_of_isHermitian (mem_lightConePos_iff.mp (hX.2.2.2.1 z hz)).1
      (mem_lightConePos_iff.mp (hX.2.2.2.1 z hz)).1,
      (mem_lightConePos_iff.mp (hX.2.2.2.1 z hz)).2.1, Complex.ofReal_zero]
  have hGG : hermInnerC (G z) (G z) = 0 := by
    rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp hGzG).1
      (mem_lightConeNeg_iff.mp hGzG).1, (mem_lightConeNeg_iff.mp hGzG).2.1, Complex.ofReal_zero]
  have hXG : hermInnerC (X z) (G z) = 1 := by
    rw [hermInnerC_of_isHermitian (mem_lightConePos_iff.mp (hX.2.2.2.1 z hz)).1
      (mem_lightConeNeg_iff.mp hGzG).1, hermInner_comm, hGzX, Complex.ofReal_one]
  have hGX : hermInnerC (G z) (X z) = 1 := by rw [hermInnerC_comm, hXG]
  have hXz_X : hermInnerC (derivZ X z) (X z) = 0 := hermInnerC_derivZ_self_eq_zero hX hz
  have hXzb_X : hermInnerC (derivZbar X z) (X z) = 0 := hermInnerC_derivZbar_self_eq_zero hX hz
  have huH := isHermitian_partialU_of_immersion hX hz
  have hvH := isHermitian_partialV_of_immersion hX hz
  have hGuC : hermInnerC (G z) (partialU X z) = 0 := by
    rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp hGzG).1 huH, hGzu, Complex.ofReal_zero]
  have hGvC : hermInnerC (G z) (partialV X z) = 0 := by
    rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp hGzG).1 hvH, hGzv, Complex.ofReal_zero]
  have hGz_Xz : hermInnerC (G z) (derivZ X z) = 0 := by
    rw [derivZ_eq_partialU_sub_partialV, hermInnerC_smul_right, hermInnerC_sub_right,
      hermInnerC_smul_right, hGuC, hGvC]; ring
  have hGz_Xzb : hermInnerC (G z) (derivZbar X z) = 0 := by
    rw [derivZbar_eq_partialU_add_partialV, hermInnerC_smul_right, hermInnerC_add_right,
      hermInnerC_smul_right, hGuC, hGvC]; ring
  have hXzb_Xzb : hermInnerC (derivZbar X z) (derivZbar X z) = 0 := by
    obtain ⟨huu, huv, hvv⟩ := firstFundForm_entries_of_immersion hX hz
    have huuC : hermInnerC (partialU X z) (partialU X z) = ((Real.exp (2 * ω z) : ℝ) : ℂ) := by
      rw [hermInnerC_of_isHermitian huH huH, huu]
    have huvC : hermInnerC (partialU X z) (partialV X z) = 0 := by
      rw [hermInnerC_of_isHermitian huH hvH, huv, Complex.ofReal_zero]
    have hvvC : hermInnerC (partialV X z) (partialV X z) = ((Real.exp (2 * ω z) : ℝ) : ℂ) := by
      rw [hermInnerC_of_isHermitian hvH hvH, hvv]
    rw [derivZbar_eq_partialU_add_partialV]
    have hadd : (2 : ℂ)⁻¹ • (partialU X z + Complex.I • partialV X z) =
        (2 : ℂ)⁻¹ • partialU X z + ((2 : ℂ)⁻¹ * Complex.I) • partialV X z := by module
    rw [hadd, hermInnerC_bilinear, hermInnerC_smul_left, hermInnerC_smul_right,
      hermInnerC_smul_left, hermInnerC_smul_right, hermInnerC_smul_left, hermInnerC_smul_right,
      hermInnerC_smul_left, hermInnerC_smul_right, hermInnerC_comm (partialV X z) (partialU X z),
      huuC, huvC, hvvC]
    ring_nf; rw [Complex.I_sq]; ring
  have hexp_cancel : ((Real.exp (-2 * ω z) : ℝ) : ℂ) * ((Real.exp (2 * ω z) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, show -2 * ω z + 2 * ω z = 0 by ring,
      Real.exp_zero, Complex.ofReal_one]
  refine sub_eq_zero.mp (eq_zero_of_hermInnerC_frame_eq_zero hX hG hz ?_ ?_ ?_ ?_)
  · simp only [hermInnerC_sub_left, hermInnerC_add_left, hermInnerC_smul_left,
      hXX, hGX, hXz_X, hXzb_X]; ring
  · simp only [hermInnerC_sub_left, hermInnerC_add_left, hermInnerC_smul_left,
      hermInnerC_comm (derivZ X z) (G z), hermInnerC_comm (derivZbar X z) (G z),
      hXG, hGG, hGz_Xz, hGz_Xzb]; ring
  · simp only [hermInnerC_sub_left, hermInnerC_add_left, hermInnerC_smul_left,
      hermInnerC_comm (X z) (derivZ X z), hermInnerC_comm (derivZbar X z) (derivZ X z),
      hXzz]
    rw [hXz_X, hGz_Xz, hXzzb]
    calc hermInnerC W (derivZ X z) -
          (hermInnerC W (G z) * 0 + hermInnerC W (X z) * 0 +
            2 * ((Real.exp (-2 * ω z) : ℝ) : ℂ) * hermInnerC W (derivZbar X z) * 0 +
            2 * ((Real.exp (-2 * ω z) : ℝ) : ℂ) * hermInnerC W (derivZ X z) *
              (((Real.exp (2 * ω z) : ℝ) : ℂ) / 2))
        = hermInnerC W (derivZ X z) *
            (1 - ((Real.exp (-2 * ω z) : ℝ) : ℂ) * ((Real.exp (2 * ω z) : ℝ) : ℂ)) := by ring
      _ = 0 := by rw [hexp_cancel, sub_self, mul_zero]
  · simp only [hermInnerC_sub_left, hermInnerC_add_left, hermInnerC_smul_left,
      hermInnerC_comm (X z) (derivZbar X z), hXzzb, hXzb_Xzb]
    rw [hXzb_X, hGz_Xzb]
    calc hermInnerC W (derivZbar X z) -
          (hermInnerC W (G z) * 0 + hermInnerC W (X z) * 0 +
            2 * ((Real.exp (-2 * ω z) : ℝ) : ℂ) * hermInnerC W (derivZbar X z) *
              (((Real.exp (2 * ω z) : ℝ) : ℂ) / 2) +
            2 * ((Real.exp (-2 * ω z) : ℝ) : ℂ) * hermInnerC W (derivZ X z) * 0)
        = hermInnerC W (derivZbar X z) *
            (1 - ((Real.exp (-2 * ω z) : ℝ) : ℂ) * ((Real.exp (2 * ω z) : ℝ) : ℂ)) := by ring
      _ = 0 := by rw [hexp_cancel, sub_self, mul_zero]

/-- Pointwise uniqueness of the lightlike Gauss map along a conformal spacelike immersion. -/
theorem unique_lightlikeGaussMapAt {X G₁ G₂ : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {ω : ℂ → ℝ} {U : Set ℂ} (hX : IsConformalLightConeImmersionOn X ω U)
    (hG₁ : IsLightlikeGaussMapOn X G₁ U) (hG₂ : IsLightlikeGaussMapOn X G₂ U)
    {z : ℂ} (hz : z ∈ U) : G₁ z = G₂ z := by
  classical
  obtain ⟨hG₂z, hG₂u, hG₂v, hG₂X⟩ := hG₂ z hz
  have hexp := hermInnerC_frame_expansion hX hG₁ hz (G₂ z)
  have hG₂_X : hermInnerC (G₂ z) (X z) = 1 := by
    rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp hG₂z).1
      (mem_lightConePos_iff.mp (hX.2.2.2.1 z hz)).1, hG₂X, Complex.ofReal_one]
  have hG₂_u : hermInnerC (G₂ z) (partialU X z) = 0 := by
    have hev : (fun w ↦ if w ∈ U then X w else X z) =ᶠ[𝓝 z] X :=
      Filter.Eventually.mono (hX.1.mem_nhds hz) fun w hw ↦ ite_eq_left_iff.mpr fun h ↦ absurd hw h
    have h1 : partialU X z = fderiv ℝ (fun w ↦ if w ∈ U then X w else X z) z 1 :=
      congrArg (fun L ↦ L 1) (hev.fderiv_eq (𝕜 := ℝ)).symm
    rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp hG₂z).1
      (by
        rw [h1]
        exact isHermitian_fderiv_of_isHermitian
          (fun w ↦ by
            split_ifs with hw
            · exact (mem_lightConePos_iff.mp (hX.2.2.2.1 w hw)).1
            · exact (mem_lightConePos_iff.mp (hX.2.2.2.1 z hz)).1)
          (((hX.2.1.differentiableOn (by norm_num)).differentiableAt
            (hX.1.mem_nhds hz)).congr_of_eventuallyEq hev) 1), hG₂u, Complex.ofReal_zero]
  have hG₂_v : hermInnerC (G₂ z) (partialV X z) = 0 := by
    have hev : (fun w ↦ if w ∈ U then X w else X z) =ᶠ[𝓝 z] X :=
      Filter.Eventually.mono (hX.1.mem_nhds hz) fun w hw ↦ ite_eq_left_iff.mpr fun h ↦ absurd hw h
    have h1 : partialV X z = fderiv ℝ (fun w ↦ if w ∈ U then X w else X z) z Complex.I :=
      congrArg (fun L ↦ L Complex.I) (hev.fderiv_eq (𝕜 := ℝ)).symm
    rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp hG₂z).1
      (by
        rw [h1]
        exact isHermitian_fderiv_of_isHermitian
          (fun w ↦ by
            split_ifs with hw
            · exact (mem_lightConePos_iff.mp (hX.2.2.2.1 w hw)).1
            · exact (mem_lightConePos_iff.mp (hX.2.2.2.1 z hz)).1)
          (((hX.2.1.differentiableOn (by norm_num)).differentiableAt
            (hX.1.mem_nhds hz)).congr_of_eventuallyEq hev) Complex.I), hG₂v, Complex.ofReal_zero]
  have hG₂_Xz : hermInnerC (G₂ z) (derivZ X z) = 0 := by
    rw [derivZ_eq_partialU_sub_partialV, hermInnerC_smul_right, hermInnerC_sub_right,
      hermInnerC_smul_right, hG₂_u, hG₂_v]; ring
  have hG₂_Xzb : hermInnerC (G₂ z) (derivZbar X z) = 0 := by
    rw [derivZbar_eq_partialU_add_partialV, hermInnerC_smul_right, hermInnerC_add_right,
      hermInnerC_smul_right, hG₂_u, hG₂_v]; ring
  rw [hG₂_X, hG₂_Xz, hG₂_Xzb] at hexp
  simp only [mul_zero, zero_smul, add_zero, one_smul] at hexp
  have hnull : hermInnerC (G₂ z) (G₂ z) = 0 := by
    rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp hG₂z).1
      (mem_lightConeNeg_iff.mp hG₂z).1, (mem_lightConeNeg_iff.mp hG₂z).2.1, Complex.ofReal_zero]
  have hXG₁ : hermInnerC (X z) (G₁ z) = 1 := by
    rw [hermInnerC_of_isHermitian (mem_lightConePos_iff.mp (hX.2.2.2.1 z hz)).1
      (mem_lightConeNeg_iff.mp (hG₁ z hz).1).1, hermInner_comm,
      (hG₁ z hz).2.2.2, Complex.ofReal_one]
  have hG₁G₁ : hermInnerC (G₁ z) (G₁ z) = 0 := by
    rw [hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp (hG₁ z hz).1).1
      (mem_lightConeNeg_iff.mp (hG₁ z hz).1).1,
      (mem_lightConeNeg_iff.mp (hG₁ z hz).1).2.1, Complex.ofReal_zero]
  have hXX : hermInnerC (X z) (X z) = 0 := by
    rw [hermInnerC_of_isHermitian (mem_lightConePos_iff.mp (hX.2.2.2.1 z hz)).1
      (mem_lightConePos_iff.mp (hX.2.2.2.1 z hz)).1,
      (mem_lightConePos_iff.mp (hX.2.2.2.1 z hz)).2.1, Complex.ofReal_zero]
  have hcoeff : hermInnerC (G₂ z) (G₁ z) = 0 := by
    have hcalc : hermInnerC (hermInnerC (G₂ z) (G₁ z) • X z + G₁ z)
        (hermInnerC (G₂ z) (G₁ z) • X z + G₁ z) = 0 := by
      rw [← hexp, hnull]
    rw [hermInnerC_bilinear, hermInnerC_smul_left, hermInnerC_smul_right, hermInnerC_smul_left,
      hermInnerC_smul_right, hXX, hXG₁, hermInnerC_comm (G₁ z) (X z), hXG₁, hG₁G₁] at hcalc
    linear_combination hcalc / 2
  rw [hcoeff, zero_smul, zero_add] at hexp
  exact hexp.symm

end SurfaceInvariants

/-! ### 4. Gauss–Weingarten and Gauss–Codazzi Equations -/

section GaussWeingartenCodazzi

/-- First Gauss–Weingarten equation: `X_{zz} = Q X + 2 ω_z X_z` (`\eqref{Eq:202601281208PM}`). -/
theorem gaussWeingarten_ZZ {X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {ω : ℂ → ℝ} {U : Set ℂ} (hX : IsConformalLightConeImmersionOn X ω U)
    (hG : IsLightlikeGaussMapOn X G U) {z : ℂ} (hz : z ∈ U) :
    derivZZ X z = hopfDiff X G z • X z + (2 * realDerivZ ω z) • derivZ X z := by
  have hXcd2 : ContDiffAt ℝ 2 X z :=
    (hX.2.1.contDiffAt (hX.1.mem_nhds hz)).of_le (by norm_num)
  have hXd_nhds : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ X w :=
    Filter.Eventually.mono (hX.1.mem_nhds hz) fun w hw ↦
      (hX.2.1.differentiableOn (by norm_num)).differentiableAt (hX.1.mem_nhds hw)
  have hDz_diff : DifferentiableAt ℝ (derivZ X) z := by
    have h1 : DifferentiableAt ℝ (fun w ↦ (2 : ℂ)⁻¹ • (fderiv ℝ X w 1 -
        Complex.I • fderiv ℝ X w Complex.I)) z := by
      have hf := (hXcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      exact ((hf.clm_apply (differentiableAt_const 1)).sub
        ((hf.clm_apply (differentiableAt_const Complex.I)).const_smul Complex.I)).const_smul
        (2 : ℂ)⁻¹
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ derivZ_eq_fderiv X w)
  have hDzb_diff : DifferentiableAt ℝ (derivZbar X) z := by
    have h1 : DifferentiableAt ℝ (fun w ↦ (2 : ℂ)⁻¹ • (fderiv ℝ X w 1 +
        Complex.I • fderiv ℝ X w Complex.I)) z := by
      have hf := (hXcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      exact ((hf.clm_apply (differentiableAt_const 1)).add
        ((hf.clm_apply (differentiableAt_const Complex.I)).const_smul Complex.I)).const_smul
        (2 : ℂ)⁻¹
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ derivZbar_eq_fderiv X w)
  -- `⟨X_{zz}, X⟩ = 0` from differentiating `⟨X_z, X⟩ = 0` with `∂_z`.
  have hXzz_X : hermInnerC (derivZZ X z) (X z) = 0 := by
    have hev : (fun w ↦ hermInnerC (derivZ X w) (X w)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hX.1.mem_nhds hz, hXd_nhds] with w hw hwd
      have hev0 : (fun y ↦ hermInnerC (X y) (X y)) =ᶠ[𝓝 w] fun _ ↦ (0 : ℂ) :=
        Filter.Eventually.mono (hX.1.mem_nhds hw) fun y hy ↦
          (hermInnerC_of_isHermitian (mem_lightConePos_iff.mp (hX.2.2.2.1 y hy)).1
            (mem_lightConePos_iff.mp (hX.2.2.2.1 y hy)).1).trans
            (congrArg Complex.ofReal (mem_lightConePos_iff.mp (hX.2.2.2.1 y hy)).2.1)
      have h0 := derivZ_hermInnerC hwd hwd
      rw [Filter.EventuallyEq.derivZ_eq hev0, derivZ_const,
        hermInnerC_comm (X w) (derivZ X w)] at h0
      linear_combination -h0 / 2
    have h1 := derivZ_hermInnerC hDz_diff (hXd_nhds.self_of_nhds)
    rw [Filter.EventuallyEq.derivZ_eq hev, derivZ_const, ← derivZZ_def,
      (hermInnerC_derivZ_laws hX hz).1, add_zero] at h1
    exact h1.symm
  -- `⟨X_{zz}, X_z⟩ = 0` from differentiating `⟨X_z, X_z⟩ = 0` with `∂_z`.
  have hXzz_Xz : hermInnerC (derivZZ X z) (derivZ X z) = 0 := by
    have hev : (fun w ↦ hermInnerC (derivZ X w) (derivZ X w)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) :=
      Filter.Eventually.mono (hX.1.mem_nhds hz) fun w hw ↦ (hermInnerC_derivZ_laws hX hw).1
    have h1 := derivZ_hermInnerC hDz_diff hDz_diff
    rw [Filter.EventuallyEq.derivZ_eq hev, derivZ_const, ← derivZZ_def,
      hermInnerC_comm (derivZ X z) (derivZZ X z)] at h1
    linear_combination -h1 / 2
  -- `⟨X_{zz}, X_{\bar{z}}⟩ = ω_z e^{2ω}` from differentiating `⟨X_z, X_{\bar{z}}⟩ = e^{2ω}/2`
  -- with `∂_z`.
  have hXzz_Xzb : hermInnerC (derivZZ X z) (derivZbar X z) =
      realDerivZ ω z * ((Real.exp (2 * ω z) : ℝ) : ℂ) := by
    have hev : (fun w ↦ hermInnerC (derivZ X w) (derivZbar X w)) =ᶠ[𝓝 z]
        fun w ↦ ((Real.exp (2 * ω w) : ℝ) : ℂ) / 2 :=
      Filter.Eventually.mono (hX.1.mem_nhds hz) fun w hw ↦ (hermInnerC_derivZ_laws hX hw).2
    have hωd : DifferentiableAt ℝ ω z :=
      (hX.2.2.1.differentiableOn (by norm_num)).differentiableAt (hX.1.mem_nhds hz)
    have h1 := derivZ_hermInnerC hDz_diff hDzb_diff
    have hrhs : derivZ (fun w ↦ ((Real.exp (2 * ω w) : ℝ) : ℂ) / 2) z =
        realDerivZ ω z * ((Real.exp (2 * ω z) : ℝ) : ℂ) := by
      have hdiv : (fun w ↦ ((Real.exp (2 * ω w) : ℝ) : ℂ) / 2) =
          fun w ↦ (1 / 2 : ℂ) • ((Real.exp (2 * ω w) : ℝ) : ℂ) :=
        funext fun _ ↦ by simp only [smul_eq_mul]; ring
      rw [hdiv, derivZ_const_smul, ← realDerivZ_def,
        realDerivZ_exp (hωd.const_mul 2), realDerivZ_const_mul]
      simp only [smul_eq_mul]; push_cast; ring
    have hcomm : derivZ (derivZbar X) z = derivZZbar X z := derivZ_derivZbar_comm hXcd2
    have hXzzb_Xz : hermInnerC (derivZZbar X z) (derivZ X z) = 0 := by
      have hev0 : (fun w ↦ hermInnerC (derivZ X w) (derivZ X w)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) :=
        Filter.Eventually.mono (hX.1.mem_nhds hz) fun w hw ↦ (hermInnerC_derivZ_laws hX hw).1
      have h0 := derivZbar_hermInnerC hDz_diff hDz_diff
      rw [Filter.EventuallyEq.derivZbar_eq hev0, derivZbar_const, ← derivZZbar_def,
        hermInnerC_comm (derivZ X z) (derivZZbar X z)] at h0
      linear_combination -h0 / 2
    rw [Filter.EventuallyEq.derivZ_eq hev, hrhs, hcomm, ← derivZZ_def,
      hermInnerC_comm (derivZ X z) (derivZZbar X z), hXzzb_Xz, add_zero] at h1
    exact h1.symm
  have hexp_cancel : ((Real.exp (-2 * ω z) : ℝ) : ℂ) * ((Real.exp (2 * ω z) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, show -2 * ω z + 2 * ω z = 0 by ring,
      Real.exp_zero, Complex.ofReal_one]
  have hexp := hermInnerC_frame_expansion hX hG hz (derivZZ X z)
  rw [hXzz_X, hXzz_Xz, hXzz_Xzb, hermInnerC_comm (derivZZ X z) (G z), ← hopfDiff_def] at hexp
  simp only [hexp, mul_zero, zero_smul, add_zero]
  congr 1
  congr 1
  calc (2 * ((Real.exp (-2 * ω z) : ℝ) : ℂ) *
        (realDerivZ ω z * ((Real.exp (2 * ω z) : ℝ) : ℂ)))
      = 2 * realDerivZ ω z *
          (((Real.exp (-2 * ω z) : ℝ) : ℂ) * ((Real.exp (2 * ω z) : ℝ) : ℂ)) := by ring
    _ = 2 * realDerivZ ω z := by rw [hexp_cancel, mul_one]

/-- Second Gauss–Weingarten equation: `X_{z\bar{z}} = (1/2) H e^{2ω} X - (1/2) e^{2ω} G`
(`\eqref{Eq:202601281208PM}`). -/
theorem gaussWeingarten_ZZbar {X G : ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {ω : ℂ → ℝ} {U : Set ℂ} (hX : IsConformalLightConeImmersionOn X ω U)
    (hG : IsLightlikeGaussMapOn X G U) {z : ℂ} (hz : z ∈ U) :
    derivZZbar X z =
      ((meanCurvature X G ω z / 2 * Real.exp (2 * ω z) : ℝ) : ℂ) • X z -
        ((Real.exp (2 * ω z) / 2 : ℝ) : ℂ) • G z := by
  classical
  have hXcd2 : ContDiffAt ℝ 2 X z :=
    (hX.2.1.contDiffAt (hX.1.mem_nhds hz)).of_le (by norm_num)
  have hXd_nhds : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ X w :=
    Filter.Eventually.mono (hX.1.mem_nhds hz) fun w hw ↦
      (hX.2.1.differentiableOn (by norm_num)).differentiableAt (hX.1.mem_nhds hw)
  have hDz_diff : DifferentiableAt ℝ (derivZ X) z := by
    have h1 : DifferentiableAt ℝ (fun w ↦ (2 : ℂ)⁻¹ • (fderiv ℝ X w 1 -
        Complex.I • fderiv ℝ X w Complex.I)) z := by
      have hf := (hXcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      exact ((hf.clm_apply (differentiableAt_const 1)).sub
        ((hf.clm_apply (differentiableAt_const Complex.I)).const_smul Complex.I)).const_smul
        (2 : ℂ)⁻¹
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ derivZ_eq_fderiv X w)
  have hXzzb_X : hermInnerC (derivZZbar X z) (X z) = -((Real.exp (2 * ω z) : ℝ) : ℂ) / 2 := by
    have hev : (fun w ↦ hermInnerC (derivZ X w) (X w)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hX.1.mem_nhds hz, hXd_nhds] with w hw hwd
      have hev0 : (fun y ↦ hermInnerC (X y) (X y)) =ᶠ[𝓝 w] fun _ ↦ (0 : ℂ) :=
        Filter.Eventually.mono (hX.1.mem_nhds hw) fun y hy ↦
          (hermInnerC_of_isHermitian (mem_lightConePos_iff.mp (hX.2.2.2.1 y hy)).1
            (mem_lightConePos_iff.mp (hX.2.2.2.1 y hy)).1).trans
            (congrArg Complex.ofReal (mem_lightConePos_iff.mp (hX.2.2.2.1 y hy)).2.1)
      have h0 := derivZ_hermInnerC hwd hwd
      rw [Filter.EventuallyEq.derivZ_eq hev0, derivZ_const,
        hermInnerC_comm (X w) (derivZ X w)] at h0
      linear_combination -h0 / 2
    have h1 := derivZbar_hermInnerC hDz_diff (hXd_nhds.self_of_nhds)
    rw [Filter.EventuallyEq.derivZbar_eq hev, derivZbar_const, ← derivZZbar_def,
      (hermInnerC_derivZ_laws hX hz).2] at h1
    linear_combination -h1
  have hXzzb_Xz : hermInnerC (derivZZbar X z) (derivZ X z) = 0 := by
    have hev : (fun w ↦ hermInnerC (derivZ X w) (derivZ X w)) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) :=
      Filter.Eventually.mono (hX.1.mem_nhds hz) fun w hw ↦ (hermInnerC_derivZ_laws hX hw).1
    have h1 := derivZbar_hermInnerC hDz_diff hDz_diff
    rw [Filter.EventuallyEq.derivZbar_eq hev, derivZbar_const, ← derivZZbar_def,
      hermInnerC_comm (derivZ X z) (derivZZbar X z)] at h1
    linear_combination -h1 / 2
  have hU_local : ∀ᶠ w in 𝓝 z, (partialU X w).IsHermitian := by
    filter_upwards [hX.1.mem_nhds hz, hXd_nhds] with w hw hwd
    have hev : (fun y ↦ if y ∈ U then X y else X w) =ᶠ[𝓝 w] X :=
      Filter.Eventually.mono (hX.1.mem_nhds hw) fun y hy ↦ ite_eq_left_iff.mpr fun h ↦ absurd hy h
    have h1 : partialU X w = fderiv ℝ (fun y ↦ if y ∈ U then X y else X w) w 1 :=
      congrArg (fun L ↦ L 1) (hev.fderiv_eq (𝕜 := ℝ)).symm
    rw [h1]
    exact isHermitian_fderiv_of_isHermitian
      (fun y ↦ by
        split_ifs with hy
        · exact (mem_lightConePos_iff.mp (hX.2.2.2.1 y hy)).1
        · exact (mem_lightConePos_iff.mp (hX.2.2.2.1 w hw)).1)
      (hwd.congr_of_eventuallyEq hev) 1
  have hV_local : ∀ᶠ w in 𝓝 z, (partialV X w).IsHermitian := by
    filter_upwards [hX.1.mem_nhds hz, hXd_nhds] with w hw hwd
    have hev : (fun y ↦ if y ∈ U then X y else X w) =ᶠ[𝓝 w] X :=
      Filter.Eventually.mono (hX.1.mem_nhds hw) fun y hy ↦ ite_eq_left_iff.mpr fun h ↦ absurd hy h
    have h1 : partialV X w = fderiv ℝ (fun y ↦ if y ∈ U then X y else X w) w Complex.I :=
      congrArg (fun L ↦ L Complex.I) (hev.fderiv_eq (𝕜 := ℝ)).symm
    rw [h1]
    exact isHermitian_fderiv_of_isHermitian
      (fun y ↦ by
        split_ifs with hy
        · exact (mem_lightConePos_iff.mp (hX.2.2.2.1 y hy)).1
        · exact (mem_lightConePos_iff.mp (hX.2.2.2.1 w hw)).1)
      (hwd.congr_of_eventuallyEq hev) Complex.I
  have hXzzb_herm : (derivZZbar X z).IsHermitian := by
    have hD := (hXcd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hUd : DifferentiableAt ℝ (partialU X) z := by
      have h1 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ X w 1) z :=
        hD.clm_apply (differentiableAt_const 1)
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hVd : DifferentiableAt ℝ (partialV X) z := by
      have h1 : DifferentiableAt ℝ (fun w ↦ fderiv ℝ X w Complex.I) z :=
        hD.clm_apply (differentiableAt_const Complex.I)
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have huuH : (partialUU X z).IsHermitian := by
      have hev : (fun w ↦ if (partialU X w).IsHermitian then partialU X w else partialU X z) =ᶠ[𝓝 z]
          partialU X :=
        Filter.Eventually.mono hU_local fun w hw ↦ ite_eq_left_iff.mpr fun h ↦ absurd hw h
      have h1 : partialUU X z =
          fderiv ℝ (fun w ↦ if (partialU X w).IsHermitian then partialU X w else partialU X z) z
            1 :=
        congrArg (fun L ↦ L 1) (hev.fderiv_eq (𝕜 := ℝ)).symm
      rw [h1]
      exact isHermitian_fderiv_of_isHermitian
        (fun w ↦ by
          split_ifs with hw
          · exact hw
          · exact hU_local.self_of_nhds)
        (hUd.congr_of_eventuallyEq hev) 1
    have hvvH : (partialVV X z).IsHermitian := by
      have hev : (fun w ↦ if (partialV X w).IsHermitian then partialV X w else partialV X z) =ᶠ[𝓝 z]
          partialV X :=
        Filter.Eventually.mono hV_local fun w hw ↦ ite_eq_left_iff.mpr fun h ↦ absurd hw h
      have h1 : partialVV X z =
          fderiv ℝ (fun w ↦ if (partialV X w).IsHermitian then partialV X w else partialV X z) z
            Complex.I :=
        congrArg (fun L ↦ L Complex.I) (hev.fderiv_eq (𝕜 := ℝ)).symm
      rw [h1]
      exact isHermitian_fderiv_of_isHermitian
        (fun w ↦ by
          split_ifs with hw
          · exact hw
          · exact hV_local.self_of_nhds)
        (hVd.congr_of_eventuallyEq hev) Complex.I
    rw [derivZZbar_eq_partialUU_add_partialVV hXcd2]
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    simp only [Matrix.smul_apply, Matrix.add_apply, star_smul, star_add, huuH.apply i j,
      hvvH.apply i j]
    have hc : star (4 : ℂ)⁻¹ = (4 : ℂ)⁻¹ := by simp
    rw [hc]
  have hXzzb_Xzb : hermInnerC (derivZZbar X z) (derivZbar X z) = 0 := by
    have hreal_Xzb : hermInnerC (derivZZbar X z) (derivZbar X z) =
        star (hermInnerC (derivZZbar X z) (derivZ X z)) := by
      rw [derivZ_eq_partialU_sub_partialV, derivZbar_eq_partialU_add_partialV,
        hermInnerC_smul_right, hermInnerC_add_right, hermInnerC_smul_right,
        hermInnerC_smul_right, hermInnerC_sub_right, hermInnerC_smul_right,
        hermInnerC_of_isHermitian hXzzb_herm hU_local.self_of_nhds,
        hermInnerC_of_isHermitian hXzzb_herm hV_local.self_of_nhds]
      simp
    rw [hreal_Xzb, hXzzb_Xz, star_zero]
  have hXzzb_G_real : hermInnerC (derivZZbar X z) (G z) =
      ((meanCurvature X G ω z / 2 * Real.exp (2 * ω z) : ℝ) : ℂ) := by
    have hreal := hermInnerC_of_isHermitian (mem_lightConeNeg_iff.mp (hG z hz).1).1 hXzzb_herm
    rw [hermInnerC_comm, hreal, meanCurvature_def, hermInner_def]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    have hexp_cancel : Real.exp (-2 * ω z) * Real.exp (2 * ω z) = 1 := by
      rw [← Real.exp_add, show -2 * ω z + 2 * ω z = 0 by ring, Real.exp_zero]
    have hexp_cancelC : ((Real.exp (-2 * ω z) : ℝ) : ℂ) * ((Real.exp (2 * ω z) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, hexp_cancel, Complex.ofReal_one]
    calc ((hermInnerC (G z) (derivZZbar X z)).re : ℂ)
        = ((hermInnerC (G z) (derivZZbar X z)).re : ℂ) *
            (((Real.exp (-2 * ω z) : ℝ) : ℂ) * ((Real.exp (2 * ω z) : ℝ) : ℂ)) := by
          rw [hexp_cancelC, mul_one]
      _ = (2 * ((Real.exp (-2 * ω z) : ℝ) : ℂ) *
            ((hermInnerC (G z) (derivZZbar X z)).re : ℂ) / 2) *
            ((Real.exp (2 * ω z) : ℝ) : ℂ) := by ring
  have hexp := hermInnerC_frame_expansion hX hG hz (derivZZbar X z)
  rw [hXzzb_G_real, hXzzb_X, hXzzb_Xz, hXzzb_Xzb] at hexp
  simp only [hexp, mul_zero, zero_smul, add_zero, sub_eq_add_neg, ← neg_smul]
  congr 1
  congr 1
  push_cast
  ring

end GaussWeingartenCodazzi

end Papers.arxiv_2603_17727
