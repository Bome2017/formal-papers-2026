module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Yin Peng, Bing-Zhao Li, "The
   uncertainty principles of random signals related to the linear canonical transform",
   arXiv:2606.06549 (v1), https://arxiv.org/abs/2606.06549. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LinearCanonicalTransform.OneDim
public import PaperLib.Analysis.LinearCanonicalTransform.SL2Factorization
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fourier, Fractional Fourier, and Linear Canonical Transforms of Random Signals

This module formalizes Section 2 of Jia-Yin Peng and Bing-Zhao Li,
*The uncertainty principles of random signals related to the linear canonical transform*
(`arXiv:2606.06549v1`), establishing the Fourier transform (FT), fractional Fourier transform
(FrFT), and linear canonical transform (LCT) of random signals `f : ℝ → Ω → ℂ` over a
probability space `(Ω, P)`, their specialization relations, and the unitary fiberwise LCT
operator `randomLCTLIE` on `Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)`.

## Main declarations

* `Papers.arxiv_2606_06549.randomFourierTransform`: Fourier transform of a random signal
  (Definition 2).
* `Papers.arxiv_2606_06549.randomFrFT`: fractional Fourier transform of a random signal
  (Definition 3).
* `Papers.arxiv_2606_06549.randomLCT`: linear canonical transform of a random signal
  parameterized by `A : SL(2, ℝ)` (Definition 4).
* `Papers.arxiv_2606_06549.randomLCT_rotation_eq_randomFrFT`,
  `Papers.arxiv_2606_06549.randomLCT_fourierMatrix_eq`,
  `Papers.arxiv_2606_06549.norm_randomLCT_fourierMatrix`: specializations of the random-signal
  LCT to the FrFT (`A = rotation α`) and FT (`A = fourierMatrix`).
* `Papers.arxiv_2606_06549.prodLp`, `Papers.arxiv_2606_06549.randomLCTLIE`: separable product
  embedding and unitary fiberwise LCT linear isometry equivalence on
  `Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)`.

## Source correspondence

* `elsarticle-template-num-names.tex`:
  * Definition 2: `randomFourierTransform`, `randomFourierTransform_schwartz_eq`.
  * Definition 3: `randomFrFT`.
  * Definition 4: `randomLCT`, `randomLCT_apply_of_ne_zero`,
    `randomLCT_apply_of_eq_zero`, `randomLCT_schwartz_eq`,
    `randomLCT_rotation_eq_randomFrFT`, `randomLCT_fourierMatrix_eq`,
    `norm_randomLCT_fourierMatrix`.

## Formalization Notes

None in Section 2 (we record both the exact unimodular phase factor `exp(-i π / 4)` relating
`randomLCT fourierMatrix` to `randomFourierTransform` and their pointwise modulus equality).
-/

public section

noncomputable section

open MeasureTheory Matrix SchwartzMap
open scoped ENNReal FourierTransform InnerProductSpace MatrixGroups NNReal Real

namespace Papers.arxiv_2606_06549

/-! ### Pointwise integral transforms of random signals -/

section PointwiseTransforms

variable {Ω : Type*}

/-- Fourier transform of a random signal `f : ℝ → Ω → ℂ` (Definition 2):
`\hat{f}(\xi, \eta) = (2\pi)^{-1/2} \int_{-\infty}^{+\infty} f(t, \eta) e^{-i t \xi}\,dt`. -/
@[expose]
def randomFourierTransform (f : ℝ → Ω → ℂ) (ξ : ℝ) (η : Ω) : ℂ :=
  ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
    ∫ t : ℝ, f t η * Complex.exp (-(((t * ξ : ℝ) : ℂ) * Complex.I))

/-- Definitional unfolding of `randomFourierTransform`. -/
theorem randomFourierTransform_def (f : ℝ → Ω → ℂ) (ξ : ℝ) (η : Ω) :
    randomFourierTransform f ξ η =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, f t η * Complex.exp (-(((t * ξ : ℝ) : ℂ) * Complex.I)) :=
  rfl

/-- On separable Schwartz signals `t ↦ φ t * g η`, `randomFourierTransform` agrees with
`MeasureTheory.angularFourierCLM φ ξ * g η`. -/
theorem randomFourierTransform_schwartz_eq (φ : 𝓢(ℝ, ℂ)) (g : Ω → ℂ) (ξ : ℝ) (η : Ω) :
    randomFourierTransform (fun t ω ↦ φ t * g ω) ξ η =
      MeasureTheory.angularFourierCLM φ ξ * g η := by
  rw [randomFourierTransform_def, MeasureTheory.angularFourierCLM_apply]
  simp only [Module.finrank_self, pow_one, RCLike.inner_apply, conj_trivial]
  have hint :
      (∫ t : ℝ, φ t * g η * Complex.exp (-(((t * ξ : ℝ) : ℂ) * Complex.I))) =
        (∫ t : ℝ, φ t * Complex.exp (-(((t * ξ : ℝ) : ℂ) * Complex.I))) * g η := by
    rw [← integral_mul_const]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    ring
  rw [hint, mul_assoc]
  congr 2
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [mul_comm t ξ]

/-- Fractional Fourier transform (FrFT) of a random signal `f : ℝ → Ω → ℂ` with rotation
parameter `α : ℝ` (Definition 3). -/
@[expose]
def randomFrFT (α : ℝ) (f : ℝ → Ω → ℂ) (ρ : ℝ) (η : Ω) : ℂ :=
  MeasureTheory.lctNormConst (Real.sin α) *
    ∫ t : ℝ, f t η *
      Complex.exp (((((t ^ 2 + ρ ^ 2) * Real.cos α - 2 * t * ρ) / (2 * Real.sin α) : ℝ) : ℂ) *
        Complex.I)

/-- Definitional unfolding of `randomFrFT`. -/
theorem randomFrFT_def (α : ℝ) (f : ℝ → Ω → ℂ) (ρ : ℝ) (η : Ω) :
    randomFrFT α f ρ η =
      MeasureTheory.lctNormConst (Real.sin α) *
        ∫ t : ℝ, f t η *
          Complex.exp (((((t ^ 2 + ρ ^ 2) * Real.cos α - 2 * t * ρ) /
            (2 * Real.sin α) : ℝ) : ℂ) * Complex.I) :=
  rfl

/-- Linear canonical transform (LCT) of a random signal `f : ℝ → Ω → ℂ` parameterized by a
unimodular matrix `A : SL(2, ℝ)` (Definition 4). -/
@[expose]
def randomLCT (A : SL(2, ℝ)) (f : ℝ → Ω → ℂ) (u : ℝ) (η : Ω) : ℂ :=
  if A 0 1 = 0 then
    (((A 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
      Complex.exp (((A 1 0 * A 1 1 * u ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
      f (A 1 1 * u) η
  else
    ∫ t : ℝ, f t η * MeasureTheory.lctKernel1D A t u

/-- Definitional unfolding of `randomLCT`. -/
theorem randomLCT_def (A : SL(2, ℝ)) (f : ℝ → Ω → ℂ) (u : ℝ) (η : Ω) :
    randomLCT A f u η =
      if A 0 1 = 0 then
        (((A 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
          Complex.exp (((A 1 0 * A 1 1 * u ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
          f (A 1 1 * u) η
      else
        ∫ t : ℝ, f t η * MeasureTheory.lctKernel1D A t u :=
  rfl

/-- Integral representation of `randomLCT` in the nondegenerate case `A 0 1 ≠ 0`. -/
theorem randomLCT_apply_of_ne_zero {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    (f : ℝ → Ω → ℂ) (u : ℝ) (η : Ω) :
    randomLCT A f u η = ∫ t : ℝ, f t η * MeasureTheory.lctKernel1D A t u :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hb

/-- Pointwise dilation-chirp representation of `randomLCT` in the degenerate case `A 0 1 = 0`. -/
theorem randomLCT_apply_of_eq_zero {A : SL(2, ℝ)} (hb : A 0 1 = 0)
    (f : ℝ → Ω → ℂ) (u : ℝ) (η : Ω) :
    randomLCT A f u η =
      (((A 1 1 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
        Complex.exp (((A 1 0 * A 1 1 * u ^ 2 / 2 : ℝ) : ℂ) * Complex.I) *
        f (A 1 1 * u) η :=
  ite_eq_left_iff.mpr fun h ↦ absurd hb h

/-- On separable Schwartz signals `t ↦ φ t * g η`, `randomLCT` agrees with
`MeasureTheory.lct1DSchwartz A φ u * g η`. -/
theorem randomLCT_schwartz_eq (A : SL(2, ℝ)) (φ : 𝓢(ℝ, ℂ)) (g : Ω → ℂ) (u : ℝ) (η : Ω) :
    randomLCT A (fun t ω ↦ φ t * g ω) u η = MeasureTheory.lct1DSchwartz A φ u * g η := by
  by_cases hb : A 0 1 = 0
  · rw [randomLCT_apply_of_eq_zero hb, MeasureTheory.lct1DSchwartz_apply_of_eq_zero hb]
    ring
  · rw [randomLCT_apply_of_ne_zero hb, MeasureTheory.lct1DSchwartz_apply_of_ne_zero hb,
      ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    ring

/-- Specializing `randomLCT` to the rotation matrix `rotation α` (`sin α ≠ 0`) recovers the
random-signal fractional Fourier transform `randomFrFT α`. -/
theorem randomLCT_rotation_eq_randomFrFT {α : ℝ} (hα : Real.sin α ≠ 0)
    (f : ℝ → Ω → ℂ) (ρ : ℝ) (η : Ω) :
    randomLCT (Matrix.SpecialLinearGroup.rotation α) f ρ η = randomFrFT α f ρ η := by
  have hb : (Matrix.SpecialLinearGroup.rotation α) 0 1 ≠ 0 := by
    simpa [Matrix.SpecialLinearGroup.coe_rotation] using hα
  rw [randomLCT_apply_of_ne_zero hb, randomFrFT_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [MeasureTheory.lctKernel1D_def]
  simp only [Matrix.SpecialLinearGroup.coe_rotation, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hexp :
      Complex.exp (((Real.cos α * t ^ 2 / (2 * Real.sin α) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((ρ * t / Real.sin α : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((Real.cos α * ρ ^ 2 / (2 * Real.sin α) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((((t ^ 2 + ρ ^ 2) * Real.cos α - 2 * t * ρ) /
        (2 * Real.sin α) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    have hsin : (Real.sin α : ℂ) ≠ 0 := by exact_mod_cast hα
    field_simp [hsin]
    ring
  calc f t η * (MeasureTheory.lctNormConst (Real.sin α) *
        Complex.exp (((Real.cos α * t ^ 2 / (2 * Real.sin α) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((ρ * t / Real.sin α : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((Real.cos α * ρ ^ 2 / (2 * Real.sin α) : ℝ) : ℂ) * Complex.I))
      = MeasureTheory.lctNormConst (Real.sin α) * (f t η *
          (Complex.exp (((Real.cos α * t ^ 2 / (2 * Real.sin α) : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-(((ρ * t / Real.sin α : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((Real.cos α * ρ ^ 2 / (2 * Real.sin α) : ℝ) : ℂ) * Complex.I))) := by
        ring
    _ = _ := by rw [hexp]

/-- Specializing `randomLCT` to `fourierMatrix = !![0, 1; -1, 0]` yields the random-signal
Fourier transform up to the constant unimodular phase factor `exp(-i π / 4)`. -/
theorem randomLCT_fourierMatrix_eq (f : ℝ → Ω → ℂ) (u : ℝ) (η : Ω) :
    randomLCT Matrix.SpecialLinearGroup.fourierMatrix f u η =
      Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) *
        randomFourierTransform f u η := by
  have hb : Matrix.SpecialLinearGroup.fourierMatrix 0 1 ≠ 0 := by
    rw [Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one]
    exact one_ne_zero
  rw [randomLCT_apply_of_ne_zero hb, randomFourierTransform_def, ← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [MeasureTheory.lctKernel1D_def,
    Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_zero,
    Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one,
    Matrix.SpecialLinearGroup.fourierMatrix_apply_one_one,
    MeasureTheory.lctNormConst_eq one_ne_zero,
    MeasureTheory.lctPhaseFactor_of_pos zero_lt_one]
  simp only [abs_one, Real.one_rpow, Complex.ofReal_one, mul_one, zero_mul, zero_div,
    Complex.ofReal_zero, Complex.exp_zero, div_one]
  rw [mul_comm u t]
  ring

/-- The Fourier specialization `randomLCT fourierMatrix` has the exact same pointwise modulus
as `randomFourierTransform`. -/
theorem norm_randomLCT_fourierMatrix (f : ℝ → Ω → ℂ) (u : ℝ) (η : Ω) :
    ‖randomLCT Matrix.SpecialLinearGroup.fourierMatrix f u η‖ =
      ‖randomFourierTransform f u η‖ := by
  rw [randomLCT_fourierMatrix_eq, norm_mul]
  have hnorm : ‖Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I))‖ = 1 := by
    have h : -(((Real.pi / 4 : ℝ) : ℂ) * Complex.I) =
        (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ofReal_neg, neg_mul]
    rw [h, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm, one_mul]

end PointwiseTransforms

/-! ### Unitary fiberwise LCT on `Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)` -/

section ProductSpaceLCT

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Product-space `L²` membership of a separable tensor `p ↦ u p.1 * v p.2` for
`u : Lp (α := ℝ) ℂ 2 volume` and `v : Lp (α := Ω) ℂ 2 P`. -/
theorem memLp_prod_mul (P : Measure Ω)
    (u : Lp (α := ℝ) ℂ 2 volume) (v : Lp (α := Ω) ℂ 2 P) :
    MemLp (fun p : ℝ × Ω ↦ u p.1 * v p.2) 2 (volume.prod P) := by
  have hu : AEStronglyMeasurable (fun p : ℝ × Ω ↦ u p.1) (volume.prod P) :=
    (Lp.aestronglyMeasurable u).comp_fst
  have hv : AEStronglyMeasurable (fun p : ℝ × Ω ↦ v p.2) (volume.prod P) :=
    (Lp.aestronglyMeasurable v).comp_snd
  have huv : AEStronglyMeasurable (fun p : ℝ × Ω ↦ u p.1 * v p.2) (volume.prod P) := hu.mul hv
  rw [memLp_two_iff_integrable_sq_norm huv]
  have hint_u : Integrable (fun t : ℝ ↦ ‖u t‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hint_v : Integrable (fun η : Ω ↦ ‖v η‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  refine (hint_u.mul_prod hint_v).congr (.of_forall fun p ↦ ?_)
  dsimp only
  rw [norm_mul, mul_pow]

/-- Separable tensor product embedding `(u, v) ↦ ((t, η) ↦ u t * v η)` in
`Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)`. -/
@[expose]
def prodLp (P : Measure Ω) (u : Lp (α := ℝ) ℂ 2 volume) (v : Lp (α := Ω) ℂ 2 P) :
    Lp (α := ℝ × Ω) ℂ 2 (volume.prod P) :=
  (memLp_prod_mul P u v).toLp (fun p : ℝ × Ω ↦ u p.1 * v p.2)

/-- Almost-everywhere evaluation of `prodLp P u v`. -/
theorem coeFn_prodLp (P : Measure Ω) (u : Lp (α := ℝ) ℂ 2 volume) (v : Lp (α := Ω) ℂ 2 P) :
    ⇑(prodLp P u v) =ᵐ[volume.prod P] fun p : ℝ × Ω ↦ u p.1 * v p.2 :=
  (memLp_prod_mul P u v).coeFn_toLp

/-- Inner product of two separable tensor products in `Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)`
factors as the product of the factor inner products. -/
theorem inner_prodLp (P : Measure Ω) [SFinite P]
    (u₁ u₂ : Lp (α := ℝ) ℂ 2 volume) (v₁ v₂ : Lp (α := Ω) ℂ 2 P) :
    ⟪prodLp P u₁ v₁, prodLp P u₂ v₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def]
  have hae : (fun p : ℝ × Ω ↦ ⟪prodLp P u₁ v₁ p, prodLp P u₂ v₂ p⟫_ℂ) =ᵐ[volume.prod P]
      fun p : ℝ × Ω ↦ ⟪u₁ p.1, u₂ p.1⟫_ℂ * ⟪v₁ p.2, v₂ p.2⟫_ℂ := by
    filter_upwards [coeFn_prodLp P u₁ v₁, coeFn_prodLp P u₂ v₂] with p hp₁ hp₂
    rw [hp₁, hp₂, RCLike.inner_apply, RCLike.inner_apply, RCLike.inner_apply, map_mul]
    ring
  rw [integral_congr_ae hae]
  exact integral_prod_mul (fun t : ℝ ↦ ⟪u₁ t, u₂ t⟫_ℂ) (fun η : Ω ↦ ⟪v₁ η, v₂ η⟫_ℂ)

/-- Squared `L²` norm of `prodLp P u v` equals `‖u‖ ^ 2 * ‖v‖ ^ 2`. -/
theorem norm_prodLp_sq (P : Measure Ω) [SFinite P]
    (u : Lp (α := ℝ) ℂ 2 volume) (v : Lp (α := Ω) ℂ 2 P) :
    ‖prodLp P u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have h1 : (‖prodLp P u v‖ ^ 2 : ℂ) = ⟪prodLp P u v, prodLp P u v⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; rfl
  have h2 : (‖u‖ ^ 2 : ℂ) = ⟪u, u⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; rfl
  have h3 : (‖v‖ ^ 2 : ℂ) = ⟪v, v⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; rfl
  exact_mod_cast (by rw [h1, h2, h3, inner_prodLp] :
    (‖prodLp P u v‖ ^ 2 : ℂ) = (‖u‖ ^ 2 : ℂ) * (‖v‖ ^ 2 : ℂ))

/-- Rectangle indicator in `Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)` factors as `prodLp` of 1D
indicators. -/
theorem indicatorConstLp_prod_eq_prodLp (P : Measure Ω) [SFinite P]
    {S : Set ℝ} (hS : MeasurableSet S) (hS_fin : volume S < ⊤)
    {B : Set Ω} (hB : MeasurableSet B) (hB_fin : P B < ⊤) :
    indicatorConstLp (α := ℝ × Ω) 2 (hS.prod hB)
        (by rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top hS_fin hB_fin).ne) (1 : ℂ) =
      prodLp P (indicatorConstLp (α := ℝ) 2 hS hS_fin.ne (1 : ℂ))
        (indicatorConstLp (α := Ω) 2 hB hB_fin.ne (1 : ℂ)) := by
  apply Lp.ext
  filter_upwards [indicatorConstLp_coeFn (α := ℝ × Ω) (E := ℂ) (p := 2) (hs := hS.prod hB)
      (hμs := by rw [Measure.prod_prod]; exact (ENNReal.mul_lt_top hS_fin hB_fin).ne)
      (c := (1 : ℂ)),
    coeFn_prodLp P
      (indicatorConstLp (α := ℝ) 2 hS hS_fin.ne (1 : ℂ))
      (indicatorConstLp (α := Ω) 2 hB hB_fin.ne (1 : ℂ)),
    (Measure.quasiMeasurePreserving_fst.ae_eq_comp
      (indicatorConstLp_coeFn (α := ℝ) (p := 2) (hs := hS) (hμs := hS_fin.ne)
        (c := (1 : ℂ)))),
    (Measure.quasiMeasurePreserving_snd.ae_eq_comp
      (indicatorConstLp_coeFn (α := Ω) (p := 2) (hs := hB) (hμs := hB_fin.ne)
        (c := (1 : ℂ))))] with p hp hp_prod hS_ae hB_ae
  dsimp only [Function.comp_apply] at hS_ae hB_ae
  rw [hp, hp_prod, hS_ae, hB_ae]
  by_cases hpS : p.1 ∈ S <;> by_cases hpB : p.2 ∈ B <;>
    simp [Set.mem_prod, hpS, hpB]

private def prodFinsuppMap (P : Measure Ω) :
    ((Lp (α := ℝ) ℂ 2 volume × Lp (α := Ω) ℂ 2 P) →₀ ℂ) →ₗ[ℂ]
      Lp (α := ℝ × Ω) ℂ 2 (volume.prod P) :=
  Finsupp.linearCombination ℂ fun p ↦ prodLp P p.1 p.2

private lemma denseRange_prodFinsuppMap (P : Measure Ω) [SigmaFinite P] :
    DenseRange (prodFinsuppMap P) := by
  rw [DenseRange, ← LinearMap.coe_range, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro g hg
  rw [Submodule.mem_orthogonal] at hg
  apply Lp.ext
  let μ : Measure (ℝ × Ω) := volume.prod P
  have hint_of_fin : ∀ E : Set (ℝ × Ω), μ E < ⊤ → IntegrableOn g E μ := fun E hE_fin ↦ by
    have : IsFiniteMeasure (μ.restrict E) := ⟨by simpa [Measure.restrict_apply_univ] using hE_fin⟩
    exact ((Lp.memLp g).restrict E).integrable one_le_two
  refine (Lp.ae_eq_zero_of_forall_setIntegral_eq_zero g (by norm_num) ENNReal.ofNat_ne_top
    (fun E _ hE_fin ↦ hint_of_fin E hE_fin) ?_).trans
    (Lp.coeFn_zero (α := ℝ × Ω) ℂ 2 (volume.prod P)).symm
  have hgen : (inferInstance : MeasurableSpace (ℝ × Ω)) =
      MeasurableSpace.generateFrom
        (Set.image2 (· ×ˢ ·) {S : Set ℝ | MeasurableSet S} {B : Set Ω | MeasurableSet B}) :=
    generateFrom_prod.symm
  have hpi : IsPiSystem
      (Set.image2 (· ×ˢ ·) {S : Set ℝ | MeasurableSet S} {B : Set Ω | MeasurableSet B}) := by
    rintro _ ⟨S₁, hS₁, B₁, hB₁, rfl⟩ _ ⟨S₂, hS₂, B₂, hB₂, rfl⟩ _
    exact ⟨S₁ ∩ S₂, show MeasurableSet (S₁ ∩ S₂) from hS₁.inter hS₂,
      B₁ ∩ B₂, show MeasurableSet (B₁ ∩ B₂) from hB₁.inter hB₂, Set.prod_inter_prod.symm⟩
  have hbox : ∀ (I : Set ℝ) (J : Set Ω), MeasurableSet I → volume I < ⊤ →
      MeasurableSet J → P J < ⊤ → ∀ E : Set (ℝ × Ω), MeasurableSet E →
      ∫ p in E ∩ (I ×ˢ J), g p ∂μ = 0 := by
    intro I J hI hI_fin hJ hJ_fin E hE
    refine MeasurableSpace.induction_on_inter hgen hpi
      (by simp)
      (?_)
      (fun A hA hA_eq ↦ ?_)
      (fun f hf_disj hf_meas hf_eq ↦ ?_) E hE
    · rintro _ ⟨S, hS, B, hB, rfl⟩
      rw [Set.prod_inter_prod]
      have hSI_fin : volume (S ∩ I) < ⊤ :=
        lt_of_le_of_lt (measure_mono Set.inter_subset_right) hI_fin
      have hBJ_fin : P (B ∩ J) < ⊤ :=
        lt_of_le_of_lt (measure_mono Set.inter_subset_right) hJ_fin
      let u := indicatorConstLp (α := ℝ) 2 (hS.inter hI) hSI_fin.ne (1 : ℂ)
      let v := indicatorConstLp (α := Ω) 2 (hB.inter hJ) hBJ_fin.ne (1 : ℂ)
      have hmem : prodLp P u v ∈ LinearMap.range (prodFinsuppMap P) :=
        ⟨Finsupp.single (u, v) 1, by simp [prodFinsuppMap]⟩
      have horth : ⟪prodLp P u v, g⟫_ℂ = 0 := hg (prodLp P u v) hmem
      rw [L2.inner_def] at horth
      have hae : (fun p : ℝ × Ω ↦ ⟪prodLp P u v p, g p⟫_ℂ) =ᵐ[μ]
          ((S ∩ I) ×ˢ (B ∩ J)).indicator (fun p ↦ g p) := by
        have hind := indicatorConstLp_prod_eq_prodLp P (hS.inter hI) hSI_fin (hB.inter hJ) hBJ_fin
        have hfin : μ ((S ∩ I) ×ˢ (B ∩ J)) ≠ ⊤ := by
          rw [Measure.prod_prod]
          exact (ENNReal.mul_lt_top hSI_fin hBJ_fin).ne
        filter_upwards [Lp.ext_iff.mp hind,
          indicatorConstLp_coeFn (α := ℝ × Ω) (p := 2) (hs := (hS.inter hI).prod (hB.inter hJ))
            (hμs := hfin) (c := (1 : ℂ))] with p hp1 hp2
        dsimp only [u, v]
        rw [← hp1, hp2]
        by_cases hp : p ∈ (S ∩ I) ×ˢ (B ∩ J) <;> simp [hp, RCLike.inner_apply]
      rw [integral_congr_ae hae, integral_indicator ((hS.inter hI).prod (hB.inter hJ))] at horth
      exact horth
    · have hsplit : Aᶜ ∩ (I ×ˢ J) = (I ×ˢ J) \ (A ∩ (I ×ˢ J)) := by ext p; simp; tauto
      have hIJ_lt : μ (I ×ˢ J) < ⊤ := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_lt_top hI_fin hJ_fin
      have hint_IJ : IntegrableOn g (I ×ˢ J) μ := hint_of_fin (I ×ˢ J) hIJ_lt
      have hbase : ∫ p in I ×ˢ J, g p ∂μ = 0 := by
        let u := indicatorConstLp (α := ℝ) 2 hI hI_fin.ne (1 : ℂ)
        let v := indicatorConstLp (α := Ω) 2 hJ hJ_fin.ne (1 : ℂ)
        have hmem : prodLp P u v ∈ LinearMap.range (prodFinsuppMap P) :=
          ⟨Finsupp.single (u, v) 1, by simp [prodFinsuppMap]⟩
        have horth := hg (prodLp P u v) hmem
        rw [L2.inner_def] at horth
        have hae : (fun p : ℝ × Ω ↦ ⟪prodLp P u v p, g p⟫_ℂ) =ᵐ[μ]
            (I ×ˢ J).indicator (fun p ↦ g p) := by
          have hind := indicatorConstLp_prod_eq_prodLp P hI hI_fin hJ hJ_fin
          filter_upwards [Lp.ext_iff.mp hind,
            indicatorConstLp_coeFn (α := ℝ × Ω) (p := 2) (hs := hI.prod hJ) (hμs := hIJ_lt.ne)
              (c := (1 : ℂ))] with p hp1 hp2
          dsimp only [u, v]
          rw [← hp1, hp2]
          by_cases hp : p ∈ I ×ˢ J <;> simp [hp, RCLike.inner_apply]
        rw [integral_congr_ae hae, integral_indicator (hI.prod hJ)] at horth
        exact horth
      rw [hsplit, setIntegral_sdiff (hA.inter (hI.prod hJ)) hint_IJ Set.inter_subset_right,
        hbase, hA_eq, sub_zero]
    · have hunion : (⋃ n, f n) ∩ (I ×ˢ J) = ⋃ n, (f n ∩ (I ×ˢ J)) := Set.iUnion_inter _ _
      have hdisj' : Pairwise (Function.onFun Disjoint fun n ↦ f n ∩ (I ×ˢ J)) :=
        fun i j hij ↦ (hf_disj hij).mono Set.inter_subset_left Set.inter_subset_left
      have hmeas' : ∀ n, MeasurableSet (f n ∩ (I ×ˢ J)) :=
        fun n ↦ (hf_meas n).inter (hI.prod hJ)
      have hIJ_lt : μ (I ×ˢ J) < ⊤ := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_lt_top hI_fin hJ_fin
      have hint_union : IntegrableOn g (⋃ n, f n ∩ (I ×ˢ J)) μ :=
        (hint_of_fin (I ×ˢ J) hIJ_lt).mono_set (Set.iUnion_subset fun _ ↦ Set.inter_subset_right)
      rw [hunion, integral_iUnion hmeas' hdisj' hint_union]
      simp [hf_eq]
  intro E hE hE_fin
  have hint_E : IntegrableOn g E μ := hint_of_fin E hE_fin
  let I : ℕ → Set ℝ := spanningSets (volume : Measure ℝ)
  let J : ℕ → Set Ω := spanningSets P
  have hmono_I : Monotone I := monotone_spanningSets (volume : Measure ℝ)
  have hmono_J : Monotone J := monotone_spanningSets P
  have hmono_box : Monotone (fun n : ℕ ↦ E ∩ (I n ×ˢ J n)) :=
    fun m n hmn ↦ Set.inter_subset_inter_right E (Set.prod_mono (hmono_I hmn) (hmono_J hmn))
  have hunion_box : (⋃ n : ℕ, E ∩ (I n ×ˢ J n)) = E := by
    rw [← Set.inter_iUnion]
    have hcov : (⋃ n : ℕ, I n ×ˢ J n) = Set.univ := by
      ext ⟨t, η⟩
      simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_univ, iff_true]
      obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp
        (by rw [iUnion_spanningSets (volume : Measure ℝ)]; exact Set.mem_univ t)
      obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp
        (by rw [iUnion_spanningSets P]; exact Set.mem_univ η)
      exact ⟨max n₁ n₂, hmono_I (le_max_left _ _) hn₁, hmono_J (le_max_right _ _) hn₂⟩
    rw [hcov, Set.inter_univ]
  have htend := tendsto_setIntegral_of_monotone (fun n ↦ hE.inter ((measurableSet_spanningSets
    (volume : Measure ℝ) n).prod (measurableSet_spanningSets P n))) hmono_box (hunion_box ▸ hint_E)
  have hzero_seq : (fun n ↦ ∫ p in E ∩ (I n ×ˢ J n), g p ∂μ) = fun _ ↦ 0 :=
    funext fun n ↦ hbox (I n) (J n) (measurableSet_spanningSets (volume : Measure ℝ) n)
      (measure_spanningSets_lt_top (volume : Measure ℝ) n) (measurableSet_spanningSets P n)
      (measure_spanningSets_lt_top P n) E hE
  rw [hzero_seq, hunion_box] at htend
  exact tendsto_nhds_unique htend tendsto_const_nhds

private def tensorLinearIsometry (P : Measure Ω) [SigmaFinite P]
    (U : Lp (α := ℝ) ℂ 2 volume →ₗᵢ[ℂ] Lp (α := ℝ) ℂ 2 volume) :
    Lp (α := ℝ × Ω) ℂ 2 (volume.prod P) →ₗᵢ[ℂ] Lp (α := ℝ × Ω) ℂ 2 (volume.prod P) :=
  (Finsupp.linearCombination ℂ fun p : Lp (α := ℝ) ℂ 2 volume × Lp (α := Ω) ℂ 2 P ↦
      prodLp P (U p.1) p.2).extendOfIsometry
    (e := prodFinsuppMap P)
    (denseRange_prodFinsuppMap P)
    (fun c ↦ by
      have hinner :
          ⟪Finsupp.linearCombination ℂ
              (fun p : Lp (α := ℝ) ℂ 2 volume × Lp (α := Ω) ℂ 2 P ↦ prodLp P (U p.1) p.2) c,
            Finsupp.linearCombination ℂ
              (fun p : Lp (α := ℝ) ℂ 2 volume × Lp (α := Ω) ℂ 2 P ↦ prodLp P (U p.1) p.2) c⟫_ℂ =
          ⟪prodFinsuppMap P c, prodFinsuppMap P c⟫_ℂ := by
        simp only [prodFinsuppMap, Finsupp.linearCombination_apply, Finsupp.sum,
          inner_sum, sum_inner, inner_smul_left, inner_smul_right, inner_prodLp, U.inner_map_map]
      have h1 :
          (‖Finsupp.linearCombination ℂ
              (fun p : Lp (α := ℝ) ℂ 2 volume × Lp (α := Ω) ℂ 2 P ↦
                prodLp P (U p.1) p.2) c‖ ^ 2 : ℂ) =
          ⟪Finsupp.linearCombination ℂ
              (fun p : Lp (α := ℝ) ℂ 2 volume × Lp (α := Ω) ℂ 2 P ↦ prodLp P (U p.1) p.2) c,
            Finsupp.linearCombination ℂ
              (fun p : Lp (α := ℝ) ℂ 2 volume × Lp (α := Ω) ℂ 2 P ↦
                prodLp P (U p.1) p.2) c⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]; rfl
      have h2 : (‖prodFinsuppMap P c‖ ^ 2 : ℂ) =
          ⟪prodFinsuppMap P c, prodFinsuppMap P c⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]; rfl
      have hsq_real :
          ‖Finsupp.linearCombination ℂ
              (fun p : Lp (α := ℝ) ℂ 2 volume × Lp (α := Ω) ℂ 2 P ↦
                prodLp P (U p.1) p.2) c‖ ^ 2 =
          ‖prodFinsuppMap P c‖ ^ 2 := by
        exact_mod_cast (by rw [h1, h2, hinner] :
          (‖Finsupp.linearCombination ℂ
              (fun p : Lp (α := ℝ) ℂ 2 volume × Lp (α := Ω) ℂ 2 P ↦
                prodLp P (U p.1) p.2) c‖ ^ 2 : ℂ) = (‖prodFinsuppMap P c‖ ^ 2 : ℂ))
      nlinarith [norm_nonneg (Finsupp.linearCombination ℂ
          (fun p : Lp (α := ℝ) ℂ 2 volume × Lp (α := Ω) ℂ 2 P ↦ prodLp P (U p.1) p.2) c),
        norm_nonneg (prodFinsuppMap P c)])

private lemma tensorLinearIsometry_prodLp (P : Measure Ω) [SigmaFinite P]
    (U : Lp (α := ℝ) ℂ 2 volume →ₗᵢ[ℂ] Lp (α := ℝ) ℂ 2 volume)
    (u : Lp (α := ℝ) ℂ 2 volume) (v : Lp (α := Ω) ℂ 2 P) :
    tensorLinearIsometry P U (prodLp P u v) = prodLp P (U u) v := by
  have hsingle : prodLp P u v = prodFinsuppMap P (Finsupp.single (u, v) 1) := by
    simp [prodFinsuppMap]
  rw [hsingle, tensorLinearIsometry, LinearMap.extendOfIsometry_eq]
  simp

private lemma tensorLinearIsometry_comp (P : Measure Ω) [SigmaFinite P]
    (U₁ U₂ : Lp (α := ℝ) ℂ 2 volume →ₗᵢ[ℂ] Lp (α := ℝ) ℂ 2 volume)
    (f : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)) :
    tensorLinearIsometry P U₁ (tensorLinearIsometry P U₂ f) =
      tensorLinearIsometry P (U₁.comp U₂) f := by
  refine (denseRange_prodFinsuppMap P).induction_on f
    (isClosed_eq ((tensorLinearIsometry P U₁).continuous.comp
        (tensorLinearIsometry P U₂).continuous)
      (tensorLinearIsometry P (U₁.comp U₂)).continuous) ?_
  intro c
  simp only [prodFinsuppMap, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
    tensorLinearIsometry_prodLp, LinearIsometry.coe_comp, Function.comp_apply]

private lemma tensorLinearIsometry_id (P : Measure Ω) [SigmaFinite P]
    (f : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)) :
    tensorLinearIsometry P LinearIsometry.id f = f := by
  refine (denseRange_prodFinsuppMap P).induction_on f
    (isClosed_eq (tensorLinearIsometry P LinearIsometry.id).continuous continuous_id) ?_
  intro c
  simp only [prodFinsuppMap, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
    tensorLinearIsometry_prodLp, LinearIsometry.id_apply]

/-- Unitary fiberwise LCT linear isometry equivalence on `Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)`
extending `MeasureTheory.lct1DLIE A` in the time variable `t ∈ ℝ` across `(Ω, P)`. -/
def randomLCTLIE (P : Measure Ω) [SigmaFinite P] (A : SL(2, ℝ)) :
    Lp (α := ℝ × Ω) ℂ 2 (volume.prod P) ≃ₗᵢ[ℂ] Lp (α := ℝ × Ω) ℂ 2 (volume.prod P) where
  toLinearEquiv :=
    { toFun := tensorLinearIsometry P (MeasureTheory.lct1DLIE A).toLinearIsometry
      invFun := tensorLinearIsometry P (MeasureTheory.lct1DLIE A).symm.toLinearIsometry
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun f ↦ by
        rw [tensorLinearIsometry_comp]
        have hcomp :
            (MeasureTheory.lct1DLIE A).symm.toLinearIsometry.comp
              (MeasureTheory.lct1DLIE A).toLinearIsometry = LinearIsometry.id := by
          ext u; simp
        rw [hcomp, tensorLinearIsometry_id]
      right_inv := fun f ↦ by
        rw [tensorLinearIsometry_comp]
        have hcomp :
            (MeasureTheory.lct1DLIE A).toLinearIsometry.comp
              (MeasureTheory.lct1DLIE A).symm.toLinearIsometry = LinearIsometry.id := by
          ext u; simp
        rw [hcomp, tensorLinearIsometry_id] }
  norm_map' := (tensorLinearIsometry P (MeasureTheory.lct1DLIE A).toLinearIsometry).norm_map

/-- Action of `randomLCTLIE P A` on separable tensor products `prodLp P u v`. -/
@[simp]
theorem randomLCTLIE_prodLp (P : Measure Ω) [SigmaFinite P] (A : SL(2, ℝ))
    (u : Lp (α := ℝ) ℂ 2 volume) (v : Lp (α := Ω) ℂ 2 P) :
    randomLCTLIE P A (prodLp P u v) = prodLp P (MeasureTheory.lct1DLIE A u) v :=
  tensorLinearIsometry_prodLp P (MeasureTheory.lct1DLIE A).toLinearIsometry u v

/-- Action of `(randomLCTLIE P A).symm` on separable tensor products `prodLp P u v`. -/
@[simp]
theorem randomLCTLIE_symm_prodLp (P : Measure Ω) [SigmaFinite P] (A : SL(2, ℝ))
    (u : Lp (α := ℝ) ℂ 2 volume) (v : Lp (α := Ω) ℂ 2 P) :
    (randomLCTLIE P A).symm (prodLp P u v) = prodLp P ((MeasureTheory.lct1DLIE A).symm u) v :=
  tensorLinearIsometry_prodLp P (MeasureTheory.lct1DLIE A).symm.toLinearIsometry u v

/-- `randomLCTLIE P A` preserves the `L²(volume.prod P)` norm. -/
theorem norm_randomLCTLIE (P : Measure Ω) [SigmaFinite P] (A : SL(2, ℝ))
    (f : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)) :
    ‖randomLCTLIE P A f‖ = ‖f‖ :=
  (randomLCTLIE P A).norm_map f

/-- `randomLCTLIE P A` preserves the `L²(volume.prod P)` inner product (Parseval identity). -/
theorem inner_randomLCTLIE (P : Measure Ω) [SigmaFinite P] (A : SL(2, ℝ))
    (f g : Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)) :
    ⟪randomLCTLIE P A f, randomLCTLIE P A g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (randomLCTLIE P A).inner_map_map f g

/-- On `Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)`, `(randomLCTLIE P A).symm = randomLCTLIE P A⁻¹` when
`A 0 1 ≠ 0`. -/
theorem randomLCTLIE_symm_eq_inv_of_ne_zero (P : Measure Ω) [SigmaFinite P]
    {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) :
    (randomLCTLIE P A).symm = randomLCTLIE P A⁻¹ := by
  apply LinearIsometryEquiv.ext
  intro f
  refine (denseRange_prodFinsuppMap P).induction_on f
    (isClosed_eq (randomLCTLIE P A).symm.continuous (randomLCTLIE P A⁻¹).continuous) ?_
  intro c
  simp only [prodFinsuppMap, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
    randomLCTLIE_symm_prodLp, randomLCTLIE_prodLp, MeasureTheory.lct1DLIE_symm_eq_inv_of_ne_zero hb]

/-- Almost-everywhere integral formula for `MeasureTheory.lct1DLIE A` on `L¹(ℝ) ∩ L²(ℝ)` when
`A 0 1 ≠ 0`. -/
theorem coeFn_lct1DLIE_toLp_of_integrable {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0)
    {g : ℝ → ℂ} (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    ⇑(MeasureTheory.lct1DLIE A (hg2.toLp g)) =ᵐ[volume]
      fun u : ℝ ↦ ∫ t : ℝ, g t * MeasureTheory.lctKernel1D A t u := by
  let c₁ : ℝ := A 0 0 / A 0 1
  let c₂ : ℝ := A 1 1 / A 0 1
  let ch₁ : ℝ → ℂ := fun t ↦ Complex.exp (((c₁ * t ^ 2 / 2 : ℝ) : ℂ) * Complex.I)
  let ch₂ : ℝ → ℂ := fun u ↦ Complex.exp (((c₂ * u ^ 2 / 2 : ℝ) : ℂ) * Complex.I)
  have hch₁_cont : Continuous ch₁ := by fun_prop
  have hch₂_cont : Continuous ch₂ := by fun_prop
  have hch₁_norm : ∀ t : ℝ, ‖ch₁ t‖ = 1 := fun t ↦ Complex.norm_exp_ofReal_mul_I _
  have hch₂_norm : ∀ u : ℝ, ‖ch₂ u‖ = 1 := fun u ↦ Complex.norm_exp_ofReal_mul_I _
  have hmul1 : Integrable (fun t : ℝ ↦ ch₁ t * g t) volume := by
    refine hg1.norm.mono' (hch₁_cont.aestronglyMeasurable.mul hg1.aestronglyMeasurable)
      (.of_forall fun t ↦ ?_)
    rw [norm_mul, hch₁_norm, one_mul]
  have hmul2 : MemLp (fun t : ℝ ↦ ch₁ t * g t) 2 volume := by
    refine hg2.mono (hch₁_cont.aestronglyMeasurable.mul hg2.aestronglyMeasurable)
      (.of_forall fun t ↦ ?_)
    rw [norm_mul, hch₁_norm, one_mul]
  have hchirp1_eq :
      MeasureTheory.chirpMulLIE c₁ (hg2.toLp g) = hmul2.toLp (fun t ↦ ch₁ t * g t) := by
    apply Lp.ext
    filter_upwards [MeasureTheory.coeFn_chirpMulLIE c₁ (hg2.toLp g), hmul2.coeFn_toLp,
      hg2.coeFn_toLp] with t h1 h2 h3
    rw [h1, h2, h3]
  have hfour_ae :
      ⇑(MeasureTheory.angularFourierLIE (hmul2.toLp (fun t ↦ ch₁ t * g t))) =ᵐ[volume]
        MeasureTheory.bochnerFourier (fun t : ℝ ↦ ch₁ t * g t) := by
    rw [MeasureTheory.angularFourierLIE_eq_bochnerPlancherelEquiv]
    exact hmul1.coeFn_bochnerPlancherelEquiv_toLp hmul2
  have hqmp : QuasiMeasurePreserving (fun u : ℝ ↦ (A 0 1)⁻¹ • u) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hb)
  filter_upwards [MeasureTheory.coeFn_chirpMulLIE c₂
      (MeasureTheory.scaleLIE (A 0 1) hb
        (MeasureTheory.angularFourierLIE (MeasureTheory.chirpMulLIE c₁ (hg2.toLp g)))),
    Lp.coeFn_smul (MeasureTheory.lctPhaseFactor (A 0 1))
      (MeasureTheory.chirpMulLIE c₂
        (MeasureTheory.scaleLIE (A 0 1) hb
          (MeasureTheory.angularFourierLIE (MeasureTheory.chirpMulLIE c₁ (hg2.toLp g))))),
    Lp.coeFn_dilateLinearIsometryEquiv (A 0 1)⁻¹ (inv_ne_zero hb)
      (MeasureTheory.angularFourierLIE (hmul2.toLp (fun t ↦ ch₁ t * g t))),
    hqmp.ae_eq_comp hfour_ae] with u hch2_ae hsmul_ae hdil_ae hfour_u
  rw [MeasureTheory.lct1DLIE_eq_comp_of_ne_zero hb, hsmul_ae, Pi.smul_apply, hch2_ae,
    MeasureTheory.scaleLIE_eq_dilateLinearIsometryEquiv, hchirp1_eq, hdil_ae]
  dsimp only [Function.comp_apply] at hfour_u
  rw [hfour_u, MeasureTheory.bochnerFourier_def, Complex.real_smul, Complex.real_smul, smul_eq_mul,
    Module.finrank_self, Nat.cast_one, abs_inv, Real.inv_rpow (abs_nonneg _),
    ← Real.rpow_neg (abs_nonneg _)]
  have htwo_pi : (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg Real.two_pi_pos.le]
    congr 1
    norm_num
  simp only [htwo_pi]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only [ch₁, ch₂, c₁, c₂]
  rw [MeasureTheory.lctKernel1D_def, MeasureTheory.lctNormConst_eq hb,
    RCLike.inner_apply, conj_trivial, smul_eq_mul, smul_eq_mul]
  have h1 : (((A 0 0 / A 0 1 * t ^ 2 / 2 : ℝ) : ℂ) * Complex.I) =
      (((A 0 0 * t ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  have h2 : -(((A 0 1)⁻¹ * u * t : ℝ) : ℂ) * Complex.I =
      -(↑(u * t / A 0 1) * Complex.I) := by
    rw [← neg_mul]; congr 1; push_cast; ring
  have h3 : (((A 1 1 / A 0 1 * u ^ 2 / 2 : ℝ) : ℂ) * Complex.I) =
      (((A 1 1 * u ^ 2 / (2 * A 0 1) : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  rw [h1, h2, h3]
  ring

/-- Almost-everywhere agreement of the unitary product-space operator `randomLCTLIE P A` with
the pointwise integral `randomLCT A f` for `f : ℝ → Ω → ℂ` when `A 0 1 ≠ 0` and fibers belong to
`L¹(ℝ) ∩ L²(ℝ)`. -/
theorem coeFn_randomLCTLIE_toLp_of_ne_zero (P : Measure Ω) [SigmaFinite P]
    {A : SL(2, ℝ)} (hb : A 0 1 ≠ 0) {f : ℝ → Ω → ℂ}
    (hf_prod : MemLp (Function.uncurry f) 2 (volume.prod P))
    (hf_fib : ∀ᵐ η ∂P, Integrable (fun t : ℝ ↦ f t η) volume ∧ MemLp (fun t : ℝ ↦ f t η) 2 volume)
    (hL_prod : MemLp (fun p : ℝ × Ω ↦ randomLCT A f p.1 p.2) 2 (volume.prod P)) :
    ⇑(randomLCTLIE P A (hf_prod.toLp (Function.uncurry f))) =ᵐ[volume.prod P]
      fun p : ℝ × Ω ↦ randomLCT A f p.1 p.2 := by
  suffices hlp : randomLCTLIE P A (hf_prod.toLp (Function.uncurry f)) =
      hL_prod.toLp (fun p : ℝ × Ω ↦ randomLCT A f p.1 p.2) by
    rw [hlp]
    exact hL_prod.coeFn_toLp
  apply Lp.ext
  let μ : Measure (ℝ × Ω) := volume.prod P
  let F := hf_prod.toLp (Function.uncurry f)
  let G := hL_prod.toLp (fun p : ℝ × Ω ↦ randomLCT A f p.1 p.2)
  have hint_of_fin : ∀ (h : Lp (α := ℝ × Ω) ℂ 2 μ) (E : Set (ℝ × Ω)),
      μ E < ⊤ → IntegrableOn h E μ := fun h E hE_fin ↦ by
    have : IsFiniteMeasure (μ.restrict E) := ⟨by simpa [Measure.restrict_apply_univ] using hE_fin⟩
    exact ((Lp.memLp h).restrict E).integrable one_le_two
  refine Lp.ae_eq_of_forall_setIntegral_eq (randomLCTLIE P A F) G (by norm_num) ENNReal.ofNat_ne_top
    (fun E _ hE_fin ↦ hint_of_fin (randomLCTLIE P A F) E hE_fin)
    (fun E _ hE_fin ↦ hint_of_fin G E hE_fin) ?_
  have hgen : (inferInstance : MeasurableSpace (ℝ × Ω)) =
      MeasurableSpace.generateFrom
        (Set.image2 (· ×ˢ ·) {S : Set ℝ | MeasurableSet S} {B : Set Ω | MeasurableSet B}) :=
    generateFrom_prod.symm
  have hpi : IsPiSystem
      (Set.image2 (· ×ˢ ·) {S : Set ℝ | MeasurableSet S} {B : Set Ω | MeasurableSet B}) := by
    rintro _ ⟨S₁, hS₁, B₁, hB₁, rfl⟩ _ ⟨S₂, hS₂, B₂, hB₂, rfl⟩ _
    exact ⟨S₁ ∩ S₂, show MeasurableSet (S₁ ∩ S₂) from hS₁.inter hS₂,
      B₁ ∩ B₂, show MeasurableSet (B₁ ∩ B₂) from hB₁.inter hB₂, Set.prod_inter_prod.symm⟩
  have hrect : ∀ (S : Set ℝ) (B : Set Ω), MeasurableSet S → volume S < ⊤ →
      MeasurableSet B → P B < ⊤ →
      ∫ p in S ×ˢ B, randomLCTLIE P A F p ∂μ = ∫ p in S ×ˢ B, G p ∂μ := by
    intro S B hS hS_fin hB hB_fin
    let u := indicatorConstLp (α := ℝ) 2 hS hS_fin.ne (1 : ℂ)
    let v := indicatorConstLp (α := Ω) 2 hB hB_fin.ne (1 : ℂ)
    have hSB_lt : μ (S ×ˢ B) < ⊤ := by
      rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hS_fin hB_fin
    have h_inner_eq : ∀ (H : Lp (α := ℝ × Ω) ℂ 2 μ),
        ⟪prodLp P u v, H⟫_ℂ = ∫ p in S ×ˢ B, H p ∂μ := fun H ↦ by
      rw [L2.inner_def]
      have hae : (fun p : ℝ × Ω ↦ ⟪prodLp P u v p, H p⟫_ℂ) =ᵐ[μ]
          (S ×ˢ B).indicator (fun p ↦ H p) := by
        have hind := indicatorConstLp_prod_eq_prodLp P hS hS_fin hB hB_fin
        filter_upwards [Lp.ext_iff.mp hind,
          indicatorConstLp_coeFn (α := ℝ × Ω) (p := 2) (hs := hS.prod hB) (hμs := hSB_lt.ne)
            (c := (1 : ℂ))] with p hp1 hp2
        dsimp only [u, v]
        rw [← hp1, hp2]
        by_cases hp : p ∈ S ×ˢ B <;> simp [hp, RCLike.inner_apply]
      rw [integral_congr_ae hae, integral_indicator (hS.prod hB)]
    rw [← h_inner_eq (randomLCTLIE P A F), ← h_inner_eq G]
    have hadj : ⟪prodLp P u v, randomLCTLIE P A F⟫_ℂ =
        ⟪(randomLCTLIE P A).symm (prodLp P u v), F⟫_ℂ := by
      simpa using inner_randomLCTLIE P A ((randomLCTLIE P A).symm (prodLp P u v)) F
    rw [hadj, randomLCTLIE_symm_prodLp, L2.inner_def, L2.inner_def]
    let u' := (MeasureTheory.lct1DLIE A).symm u
    have hae_lhs : (fun p : ℝ × Ω ↦ ⟪prodLp P u' v p, F p⟫_ℂ) =ᵐ[μ]
        fun p : ℝ × Ω ↦ starRingEnd ℂ (v p.2) * (starRingEnd ℂ (u' p.1) * f p.1 p.2) := by
      filter_upwards [coeFn_prodLp P u' v, hf_prod.coeFn_toLp] with p hp1 hp2
      rw [hp1, hp2, RCLike.inner_apply, map_mul, Function.uncurry_apply_pair]
      ring
    have hint_lhs : Integrable
        (fun p : ℝ × Ω ↦ starRingEnd ℂ (v p.2) * (starRingEnd ℂ (u' p.1) * f p.1 p.2)) μ :=
      (L2.integrable_inner (prodLp P u' v) F).congr hae_lhs
    have hae_rhs : (fun p : ℝ × Ω ↦ ⟪prodLp P u v p, G p⟫_ℂ) =ᵐ[μ]
        fun p : ℝ × Ω ↦
          starRingEnd ℂ (v p.2) * (starRingEnd ℂ (u p.1) * randomLCT A f p.1 p.2) := by
      filter_upwards [coeFn_prodLp P u v, hL_prod.coeFn_toLp] with p hp1 hp2
      rw [hp1, hp2, RCLike.inner_apply, map_mul]
      ring
    have hint_rhs : Integrable
        (fun p : ℝ × Ω ↦ starRingEnd ℂ (v p.2) * (starRingEnd ℂ (u p.1) * randomLCT A f p.1 p.2))
        μ :=
      (L2.integrable_inner (prodLp P u v) G).congr hae_rhs
    rw [integral_congr_ae hae_lhs, integral_prod_symm _ hint_lhs,
      integral_congr_ae hae_rhs, integral_prod_symm _ hint_rhs]
    refine integral_congr_ae ?_
    filter_upwards [hf_fib] with η ⟨hf1, hf2⟩
    rw [integral_const_mul, integral_const_mul]
    congr 1
    have h1d : ⟪u', hf2.toLp (fun t ↦ f t η)⟫_ℂ =
        ⟪u, MeasureTheory.lct1DLIE A (hf2.toLp (fun t ↦ f t η))⟫_ℂ := by
      simpa [u'] using
        (MeasureTheory.inner_lct1DLIE A u' (hf2.toLp (fun t ↦ f t η))).symm
    rw [L2.inner_def, L2.inner_def] at h1d
    have hl_1d : (fun t : ℝ ↦ ⟪u' t, (hf2.toLp (fun s ↦ f s η)) t⟫_ℂ) =ᵐ[volume]
        fun t : ℝ ↦ starRingEnd ℂ (u' t) * f t η := by
      filter_upwards [hf2.coeFn_toLp] with t ht
      rw [ht, RCLike.inner_apply, mul_comm]
    have hr_1d :
        (fun t : ℝ ↦ ⟪u t, (MeasureTheory.lct1DLIE A (hf2.toLp (fun s ↦ f s η))) t⟫_ℂ) =ᵐ[volume]
          fun t : ℝ ↦ starRingEnd ℂ (u t) * randomLCT A f t η := by
      filter_upwards [coeFn_lct1DLIE_toLp_of_integrable hb hf1 hf2] with t ht
      rw [ht, RCLike.inner_apply, randomLCT_apply_of_ne_zero hb, mul_comm]
    rw [integral_congr_ae hl_1d, integral_congr_ae hr_1d] at h1d
    exact h1d
  have hbox : ∀ (I : Set ℝ) (J : Set Ω), MeasurableSet I → volume I < ⊤ →
      MeasurableSet J → P J < ⊤ → ∀ E : Set (ℝ × Ω), MeasurableSet E →
      ∫ p in E ∩ (I ×ˢ J), randomLCTLIE P A F p ∂μ = ∫ p in E ∩ (I ×ˢ J), G p ∂μ := by
    intro I J hI hI_fin hJ hJ_fin E hE
    refine MeasurableSpace.induction_on_inter hgen hpi
      (by simp)
      (?_)
      (fun A₀ hA₀ hA₀_eq ↦ ?_)
      (fun g hg_disj hg_meas hg_eq ↦ ?_) E hE
    · rintro _ ⟨S, hS, B, hB, rfl⟩
      rw [Set.prod_inter_prod]
      exact hrect (S ∩ I) (B ∩ J) (hS.inter hI)
        (lt_of_le_of_lt (measure_mono Set.inter_subset_right) hI_fin)
        (hB.inter hJ) (lt_of_le_of_lt (measure_mono Set.inter_subset_right) hJ_fin)
    · have hsplit : A₀ᶜ ∩ (I ×ˢ J) = (I ×ˢ J) \ (A₀ ∩ (I ×ˢ J)) := by ext p; simp; tauto
      have hIJ_lt : μ (I ×ˢ J) < ⊤ := by
        rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hI_fin hJ_fin
      have hint1 := hint_of_fin (randomLCTLIE P A F) (I ×ˢ J) hIJ_lt
      have hint2 := hint_of_fin G (I ×ˢ J) hIJ_lt
      rw [hsplit, setIntegral_sdiff (hA₀.inter (hI.prod hJ)) hint1 Set.inter_subset_right,
        setIntegral_sdiff (hA₀.inter (hI.prod hJ)) hint2 Set.inter_subset_right,
        hrect I J hI hI_fin hJ hJ_fin, hA₀_eq]
    · have hunion : (⋃ n, g n) ∩ (I ×ˢ J) = ⋃ n, (g n ∩ (I ×ˢ J)) := Set.iUnion_inter _ _
      have hdisj' : Pairwise (Function.onFun Disjoint fun n ↦ g n ∩ (I ×ˢ J)) :=
        fun i j hij ↦ (hg_disj hij).mono Set.inter_subset_left Set.inter_subset_left
      have hmeas' : ∀ n, MeasurableSet (g n ∩ (I ×ˢ J)) := fun n ↦ (hg_meas n).inter (hI.prod hJ)
      have hIJ_lt : μ (I ×ˢ J) < ⊤ := by
        rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hI_fin hJ_fin
      have hint1 : IntegrableOn (randomLCTLIE P A F) (⋃ n, g n ∩ (I ×ˢ J)) μ :=
        (hint_of_fin (randomLCTLIE P A F) (I ×ˢ J) hIJ_lt).mono_set
          (Set.iUnion_subset fun _ ↦ Set.inter_subset_right)
      have hint2 : IntegrableOn G (⋃ n, g n ∩ (I ×ˢ J)) μ :=
        (hint_of_fin G (I ×ˢ J) hIJ_lt).mono_set
          (Set.iUnion_subset fun _ ↦ Set.inter_subset_right)
      rw [hunion, integral_iUnion hmeas' hdisj' hint1, integral_iUnion hmeas' hdisj' hint2]
      simp [hg_eq]
  intro E hE hE_fin
  have hint1 := hint_of_fin (randomLCTLIE P A F) E hE_fin
  have hint2 := hint_of_fin G E hE_fin
  let I : ℕ → Set ℝ := spanningSets (volume : Measure ℝ)
  let J : ℕ → Set Ω := spanningSets P
  have hmono_I : Monotone I := monotone_spanningSets (volume : Measure ℝ)
  have hmono_J : Monotone J := monotone_spanningSets P
  have hmono_box : Monotone (fun n : ℕ ↦ E ∩ (I n ×ˢ J n)) :=
    fun m n hmn ↦ Set.inter_subset_inter_right E (Set.prod_mono (hmono_I hmn) (hmono_J hmn))
  have hunion_box : (⋃ n : ℕ, E ∩ (I n ×ˢ J n)) = E := by
    rw [← Set.inter_iUnion]
    have hcov : (⋃ n : ℕ, I n ×ˢ J n) = Set.univ := by
      ext ⟨t, η⟩
      simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_univ, iff_true]
      obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp
        (by rw [iUnion_spanningSets (volume : Measure ℝ)]; exact Set.mem_univ t)
      obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp
        (by rw [iUnion_spanningSets P]; exact Set.mem_univ η)
      exact ⟨max n₁ n₂, hmono_I (le_max_left _ _) hn₁, hmono_J (le_max_right _ _) hn₂⟩
    rw [hcov, Set.inter_univ]
  have htend1 := tendsto_setIntegral_of_monotone (fun n ↦ hE.inter ((measurableSet_spanningSets
    (volume : Measure ℝ) n).prod (measurableSet_spanningSets P n))) hmono_box (hunion_box ▸ hint1)
  have htend2 := tendsto_setIntegral_of_monotone (fun n ↦ hE.inter ((measurableSet_spanningSets
    (volume : Measure ℝ) n).prod (measurableSet_spanningSets P n))) hmono_box (hunion_box ▸ hint2)
  have hseq_eq : (fun n ↦ ∫ p in E ∩ (I n ×ˢ J n), randomLCTLIE P A F p ∂μ) =
      (fun n ↦ ∫ p in E ∩ (I n ×ˢ J n), G p ∂μ) :=
    funext fun n ↦ hbox (I n) (J n) (measurableSet_spanningSets (volume : Measure ℝ) n)
      (measure_spanningSets_lt_top (volume : Measure ℝ) n) (measurableSet_spanningSets P n)
      (measure_spanningSets_lt_top P n) E hE
  rw [hseq_eq, hunion_box] at htend1
  rw [hunion_box] at htend2
  exact tendsto_nhds_unique htend1 htend2

end ProductSpaceLCT

end Papers.arxiv_2606_06549

end
