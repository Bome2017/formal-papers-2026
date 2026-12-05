module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew P. Grace, David Richter,
   "Development and application of a multiphase Lagrangian structure function model in
   anisotropic turbulence", arXiv:2607.03455 (v1), https://arxiv.org/abs/2607.03455. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03455.MaxeyRiley
public import Papers.arxiv_2607_03455.FlowPhaseScaling
public import Papers.arxiv_2607_03455.Defs

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Errata Counterexamples for `arXiv:2607.03455v1`

Formalizes compiling counterexamples on genuine carriers under standing assumptions for every
mathematical discrepancy in the compiled source of `arXiv:2607.03455v1`, under standard Lean
axioms:
1. `Fig1.pdf(b)`: radial vector normalization uses `x₀² + x₁²` instead of `√(x₀² + x₁²)`.
2. `main.tex:153`: two-term cylindrical decomposition omits the azimuthal component `ω_θ θ̂`.
3. `main.tex:204`: printed `ℳ_i` omits `ϱ` and substitutes `⟨w'ω'_z⟩⁺ ∂_z ⟨ω'_i⟩⁺ = 0`.
4. `main.tex:254`: uncorrelated outer-scale limit places the factor `2` on the wrong side.
5. `main.tex:318`: buffer-layer bound asserts `η^{(f)} > 1`, impossible for nonnegative SoSFs.
6. `main.tex:466, 468`: printed `η_F` omits the `1/2` factor needed for `η^{(p)} = η_C + η_F`.
7. `appendix1.tex:81`: fluctuating-coordinate chain rule omits `-(∂⟨w⟩/∂z) ∂_{w'}`.
8. `appendix2.tex:24, 26`: `A₀` vs `√A₀` in `⟨w' ω'_i^n⟩`, and missing `u_τ` in `⟨w⟩ ~ -β Sv⁺`.

## Source correspondence
- `Fig1.pdf`: panel (b) radial vector formula.
- `main.tex` (`arXiv:2607.03455v1`): lines 153, 204, 254, 318,
  466, 468.
- `appendix1.tex`: line 81.
- `appendix2.tex`: lines 24, 26.
-/

public section
noncomputable section

namespace Papers.arxiv_2607_03455

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace Topology

/-! ### 1. `Fig1.pdf(b)`: Radial Vector Normalization -/

/-- Literal radial vector formula printed in `Fig1.pdf(b)` dividing by `x₀² + x₁²` rather than
`√(x₀² + x₁²)`. -/
def fig1bRadialVec (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (x 0 ^ 2 + x 1 ^ 2)⁻¹ • (x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1)

theorem fig1bRadialVec_def :
    fig1bRadialVec = fun x : EuclideanSpace ℝ (Fin 3) ↦
      (x 0 ^ 2 + x 1 ^ 2)⁻¹ •
        (x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1) := by
  rfl

@[simp]
theorem fig1bRadialVec_apply (x : EuclideanSpace ℝ (Fin 3)) :
    fig1bRadialVec x = (x 0 ^ 2 + x 1 ^ 2)⁻¹ •
      (x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1) := by
  rfl

/-- Outside the `z`-axis, `fig1bRadialVec x` equals `(horizNorm x)⁻¹ • radialUnit x` and thus has
Euclidean norm `(horizNorm x)⁻¹`. -/
theorem fig1bRadialVec_norm {x : EuclideanSpace ℝ (Fin 3)} (hx : horizNorm x ≠ 0) :
    ‖fig1bRadialVec x‖ = (horizNorm x)⁻¹ := by
  have hsq : horizNorm x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := horizNorm_sq x
  have hvec : fig1bRadialVec x = (horizNorm x)⁻¹ • radialUnit x := by
    rw [fig1bRadialVec_apply, radialUnit_eq, smul_smul, ← mul_inv, ← sq, hsq]
  rw [hvec, norm_smul, radialUnit_norm hx, mul_one, Real.norm_eq_abs,
    abs_inv, abs_of_nonneg (horizNorm_nonneg x)]

/-- Counterexample for `Fig1.pdf(b)`: at `x = 2 e₀`, `horizNorm x = 2 ≠ 0` and
`‖radialUnit x‖ = 1`, whereas `‖fig1bRadialVec x‖ = 1 / 2 ≠ 1`. -/
theorem erratum_fig1b_radial_norm_ne_one :
    let x : EuclideanSpace ℝ (Fin 3) := (2 : ℝ) • EuclideanSpace.single 0 1
    horizNorm x ≠ 0 ∧ ‖fig1bRadialVec x‖ = 1 / 2 ∧
      ‖fig1bRadialVec x‖ ≠ 1 ∧ ‖radialUnit x‖ = 1 := by
  intro x
  have hx0 : x 0 = 2 := by simp [x]
  have hx1 : x 1 = 0 := by simp [x]
  have hnorm : horizNorm x = 2 := by
    rw [horizNorm_apply, hx0, hx1]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hne : horizNorm x ≠ 0 := by rw [hnorm]; norm_num
  have hfig : ‖fig1bRadialVec x‖ = 1 / 2 := by
    rw [fig1bRadialVec_norm hne, hnorm]
    norm_num
  refine ⟨hne, hfig, ?_, radialUnit_norm hne⟩
  rw [hfig]
  norm_num

/-! ### 2. `main.tex:153`: Two-Term Cylindrical Decomposition -/

/-- Counterexample for `main.tex:153`: for `x = e₀` (`horizNorm x ≠ 0`) and `ω = e₁`, the
azimuthal component `⟪ω, θ̂(x)⟫ = 1 ≠ 0`, so `ω ≠ ω_∥ r̂(x) + ω_z ẑ`. -/
theorem erratum_main153_planar_decomposition :
    let x : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let ω : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    horizNorm x ≠ 0 ∧ ⟪ω, azimuthalUnit x⟫_ℝ = 1 ∧
      ω ≠ ⟪ω, radialUnit x⟫_ℝ • radialUnit x + ⟪ω, verticalUnit⟫_ℝ • verticalUnit := by
  intro x ω
  have hx : horizNorm x ≠ 0 := by
    rw [horizNorm_ne_zero_iff]
    simp [x]
  have hθ : ⟪ω, azimuthalUnit x⟫_ℝ = 1 := by
    rw [inner_azimuthalUnit_eq, horizNorm_apply]
    simp [x, ω]
  refine ⟨hx, hθ, ?_⟩
  rw [ne_eq, cylindrical_planar_decomposition_iff hx ω, hθ]
  norm_num

/-! ### 3. `main.tex:204`: Mean-Gradient Coupling Operator `ℳ_i` -/

/-- Smooth positive integrable JPDF witness on `ℝ × ℝ × ℝ` with `⟨w⟩ = 0`, `⟨ω_∥⟩ = z`, and
`⟨w' ω'_∥⟩ = 1`. -/
def erratumJpdf (_ z : ℝ) (ξ : ℝ × ℝ × ℝ) : ℝ :=
  Real.exp (-ξ.1 ^ 2 / 2) * Real.exp (-(ξ.2.1 - (z + ξ.1)) ^ 2 / 2) *
    Real.exp (-ξ.2.2 ^ 2 / 2)

theorem erratumJpdf_def :
    erratumJpdf = fun (_ z : ℝ) (ξ : ℝ × ℝ × ℝ) ↦
      Real.exp (-ξ.1 ^ 2 / 2) * Real.exp (-(ξ.2.1 - (z + ξ.1)) ^ 2 / 2) *
        Real.exp (-ξ.2.2 ^ 2 / 2) := by
  rfl

@[simp]
theorem erratumJpdf_apply (r z : ℝ) (ξ : ℝ × ℝ × ℝ) :
    erratumJpdf r z ξ = Real.exp (-ξ.1 ^ 2 / 2) *
      Real.exp (-(ξ.2.1 - (z + ξ.1)) ^ 2 / 2) * Real.exp (-ξ.2.2 ^ 2 / 2) := by
  rfl

/-- `erratumJpdf` is strictly positive everywhere. -/
theorem erratumJpdf_pos (r z : ℝ) (ξ : ℝ × ℝ × ℝ) : 0 < erratumJpdf r z ξ := by
  rw [erratumJpdf_apply]
  positivity

private def gauss1D (x : ℝ) : ℝ := Real.exp (-x ^ 2 / 2)

private theorem gauss1D_eq (x : ℝ) : gauss1D x = Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
  unfold gauss1D
  ring_nf

private theorem gauss1D_continuous : Continuous gauss1D := by
  unfold gauss1D
  fun_prop

private theorem gauss1D_integrable : Integrable gauss1D := by
  change Integrable (fun x ↦ gauss1D x)
  simp_rw [gauss1D_eq]
  exact integrable_exp_neg_mul_sq (by norm_num)

private theorem mul_gauss1D_integrable : Integrable (fun x : ℝ ↦ x * gauss1D x) := by
  simp_rw [gauss1D_eq]
  exact integrable_mul_exp_neg_mul_sq (by norm_num)

private theorem sq_mul_gauss1D_integrable : Integrable (fun x : ℝ ↦ x ^ 2 * gauss1D x) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
    (s := (2 : ℝ)) (by norm_num)
  refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.rpow_two, gauss1D_eq]

private theorem integral_gauss1D : ∫ x : ℝ, gauss1D x = Real.sqrt (2 * Real.pi) := by
  simp_rw [gauss1D_eq]
  rw [integral_gaussian (1 / 2 : ℝ)]
  ring_nf

private theorem integral_mul_gauss1D : ∫ x : ℝ, x * gauss1D x = 0 := by
  have hneg : ∫ x : ℝ, (-x) * gauss1D (-x) = ∫ x : ℝ, x * gauss1D x :=
    integral_neg_eq_self (fun x ↦ x * gauss1D x) volume
  have hflip : (fun x : ℝ ↦ (-x) * gauss1D (-x)) = fun x ↦ -(x * gauss1D x) := by
    ext x
    simp [gauss1D]
  rw [hflip, integral_neg] at hneg
  linarith

private theorem integral_sq_mul_gauss1D :
    ∫ x : ℝ, x ^ 2 * gauss1D x = Real.sqrt (2 * Real.pi) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ -t * gauss1D t)
      ((x ^ 2 - 1) * gauss1D x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
      convert ((hasDerivAt_pow 2 x).neg).div_const 2 using 1; ring
    have h3 : HasDerivAt (fun t : ℝ ↦ gauss1D t) (-x * gauss1D x) x := by
      simpa [gauss1D, mul_comm] using h2.exp
    convert h1.mul h3 using 1; ring
  have htop_pos : Tendsto (fun t : ℝ ↦ t * gauss1D t) atTop (𝓝 0) := by
    have ho := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (by norm_num : (0 : ℝ) < 1 / 2) 1
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    refine (ho.tendsto_zero_of_tendsto hexp).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t _
    rw [Real.rpow_one, gauss1D_eq]
  have htop : Tendsto (fun t : ℝ ↦ -t * gauss1D t) atTop (𝓝 0) := by simpa using htop_pos.neg
  have hbot : Tendsto (fun t : ℝ ↦ -t * gauss1D t) atBot (𝓝 0) := by
    rw [show (fun t : ℝ ↦ -t * gauss1D t) = fun t ↦ (-t) * gauss1D (-t) from by
      ext t; simp [gauss1D]]
    exact htop_pos.comp tendsto_neg_atBot_atTop
  have hsplit : (fun x : ℝ ↦ (x ^ 2 - 1) * gauss1D x) =
      fun x ↦ x ^ 2 * gauss1D x - gauss1D x := by ext x; ring
  have hint : Integrable (fun x : ℝ ↦ (x ^ 2 - 1) * gauss1D x) := by
    rw [hsplit]; exact sq_mul_gauss1D_integrable.sub gauss1D_integrable
  have hzero : ∫ x : ℝ, (x ^ 2 - 1) * gauss1D x = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  rw [hsplit, integral_sub sq_mul_gauss1D_integrable gauss1D_integrable] at hzero
  linarith [integral_gauss1D]

private def shiftedProd (a b : ℝ → ℝ) (z : ℝ) (ξ : ℝ × ℝ × ℝ) : ℝ :=
  a ξ.1 * b (ξ.2.1 - (z + ξ.1)) * gauss1D ξ.2.2

private theorem integrable_shiftedProd {a b : ℝ → ℝ} (z : ℝ)
    (ha_int : Integrable a) (hb_int : Integrable b)
    (ha_cont : Continuous a := by fun_prop) (hb_cont : Continuous b := by fun_prop) :
    Integrable (shiftedProd a b z) := by
  have hmeas : AEStronglyMeasurable (shiftedProd a b z) volume := by
    have hcont : Continuous (shiftedProd a b z) := by
      unfold shiftedProd
      exact ((ha_cont.comp continuous_fst).mul (hb_cont.comp
        ((continuous_fst.comp continuous_snd).sub
          (continuous_const.add continuous_fst)))).mul
        (gauss1D_continuous.comp (continuous_snd.comp continuous_snd))
    exact hcont.aestronglyMeasurable
  rw [Measure.volume_eq_prod, integrable_prod_iff hmeas]
  refine ⟨Filter.Eventually.of_forall fun w ↦ ?_, ?_⟩
  · have hslice : Integrable (fun p : ℝ × ℝ ↦ b (p.1 - (z + w)) * gauss1D p.2) :=
      (hb_int.comp_sub_right (z + w)).smul_prod gauss1D_integrable
    simpa [shiftedProd, mul_assoc] using hslice.const_mul (a w)
  · have hnorm : (fun w : ℝ ↦ ∫ p : ℝ × ℝ, ‖shiftedProd a b z (w, p)‖) =
        fun w : ℝ ↦ ‖a w‖ * ((∫ u : ℝ, ‖b u‖) * (∫ ωz : ℝ, ‖gauss1D ωz‖)) := by
      ext w
      simp only [shiftedProd, norm_mul, mul_assoc]
      rw [integral_const_mul, Measure.volume_eq_prod,
        integral_prod_mul (fun u : ℝ ↦ ‖b (u - (z + w))‖) (fun v : ℝ ↦ ‖gauss1D v‖),
        integral_sub_right_eq_self (fun u ↦ ‖b u‖)]
    rw [hnorm]
    exact ha_int.norm.mul_const _

private theorem integral_shiftedProd {a b : ℝ → ℝ} (z : ℝ)
    (ha_int : Integrable a) (hb_int : Integrable b)
    (ha_cont : Continuous a := by fun_prop) (hb_cont : Continuous b := by fun_prop) :
    ∫ ξ : ℝ × ℝ × ℝ, shiftedProd a b z ξ =
      (∫ w : ℝ, a w) * (∫ u : ℝ, b u) * (∫ ωz : ℝ, gauss1D ωz) := by
  have hint := integrable_shiftedProd z ha_int hb_int ha_cont hb_cont
  have hinner (w : ℝ) :
      (∫ p : ℝ × ℝ, b (p.1 - (z + w)) * gauss1D p.2) =
        (∫ u : ℝ, b u) * ∫ ωz : ℝ, gauss1D ωz := by
    rw [Measure.volume_eq_prod,
      integral_prod_mul (fun u : ℝ ↦ b (u - (z + w))) gauss1D,
      integral_sub_right_eq_self]
  rw [Measure.volume_eq_prod, integral_prod _ hint]
  simp_rw [shiftedProd, mul_assoc, integral_const_mul, hinner]
  rw [integral_mul_const, ← mul_assoc]

private theorem erratumJpdf_eq_shiftedProd (r z : ℝ) :
    erratumJpdf r z = shiftedProd gauss1D gauss1D z := by
  ext ξ; simp [erratumJpdf_apply, shiftedProd, gauss1D]

theorem erratumJpdf_integrable (r z : ℝ) : Integrable (erratumJpdf r z) := by
  rw [erratumJpdf_eq_shiftedProd r z]
  exact integrable_shiftedProd z gauss1D_integrable gauss1D_integrable
    gauss1D_continuous gauss1D_continuous

/-- The marginal density of `erratumJpdf` is `(√(2π))³ ≠ 0`, independent of `(r, z)`. -/
theorem marginalDensity_erratumJpdf (r z : ℝ) :
    marginalDensity erratumJpdf r z = Real.sqrt (2 * Real.pi) ^ 3 := by
  rw [marginalDensity_apply, erratumJpdf_eq_shiftedProd r z,
    integral_shiftedProd z gauss1D_integrable gauss1D_integrable
      gauss1D_continuous gauss1D_continuous, integral_gauss1D]
  ring

private theorem velW_mul_erratumJpdf_eq (r z : ℝ) :
    (fun ξ : ℝ × ℝ × ℝ ↦ velW ξ * erratumJpdf r z ξ) =
      shiftedProd (fun w ↦ w * gauss1D w) gauss1D z := by
  ext ξ; simp [velW_apply, erratumJpdf_apply, shiftedProd, gauss1D, mul_assoc]

theorem integrable_velW_mul_erratumJpdf (r z : ℝ) :
    Integrable (fun ξ : ℝ × ℝ × ℝ ↦ velW ξ * erratumJpdf r z ξ) := by
  rw [velW_mul_erratumJpdf_eq r z]
  exact integrable_shiftedProd z mul_gauss1D_integrable gauss1D_integrable
    (continuous_id.mul gauss1D_continuous) gauss1D_continuous

/-- The conditional mean vertical velocity `⟨w⟩` of `erratumJpdf` vanishes identically. -/
theorem meanW_erratumJpdf (r z : ℝ) : meanW erratumJpdf r z = 0 := by
  rw [meanW_apply, condMean_apply, velW_mul_erratumJpdf_eq r z,
    integral_shiftedProd (a := fun w ↦ w * gauss1D w) (b := gauss1D) z
      mul_gauss1D_integrable gauss1D_integrable
      (continuous_id.mul gauss1D_continuous) gauss1D_continuous,
    integral_mul_gauss1D]
  simp

private theorem velPar_mul_erratumJpdf_eq (r z : ℝ) :
    (fun ξ : ℝ × ℝ × ℝ ↦ velComp .par ξ * erratumJpdf r z ξ) =
      fun ξ ↦ shiftedProd gauss1D (fun u ↦ u * gauss1D u) z ξ +
        shiftedProd (fun w ↦ (z + w) * gauss1D w) gauss1D z ξ := by
  ext ξ; simp only [velComp_par, erratumJpdf_apply, shiftedProd, gauss1D]; ring

private theorem linear_gauss1D_integrable (z : ℝ) :
    Integrable (fun w : ℝ ↦ (z + w) * gauss1D w) := by
  have hfun : (fun w : ℝ ↦ (z + w) * gauss1D w) =
      fun w ↦ z * gauss1D w + w * gauss1D w := by ext w; ring
  rw [hfun]
  exact (gauss1D_integrable.const_mul z).add mul_gauss1D_integrable

theorem integrable_velPar_mul_erratumJpdf (r z : ℝ) :
    Integrable (fun ξ : ℝ × ℝ × ℝ ↦ velComp .par ξ * erratumJpdf r z ξ) := by
  rw [velPar_mul_erratumJpdf_eq r z]
  have h1 := integrable_shiftedProd z gauss1D_integrable mul_gauss1D_integrable
    gauss1D_continuous (continuous_id.mul gauss1D_continuous)
  have h2 := integrable_shiftedProd z (linear_gauss1D_integrable z) gauss1D_integrable
    ((continuous_const.add continuous_id).mul gauss1D_continuous) gauss1D_continuous
  exact h1.add h2

/-- The conditional mean longitudinal relative velocity `⟨ω_∥⟩` of `erratumJpdf` equals `z`. -/
theorem meanComp_erratumJpdf_par (r z : ℝ) : meanComp erratumJpdf .par r z = z := by
  have hmc : Continuous (fun w : ℝ ↦ w * gauss1D w) := continuous_id.mul gauss1D_continuous
  have hlc : Continuous (fun w : ℝ ↦ (z + w) * gauss1D w) :=
    (continuous_const.add continuous_id).mul gauss1D_continuous
  have h1 := integrable_shiftedProd (a := gauss1D) (b := fun u ↦ u * gauss1D u) z
    gauss1D_integrable mul_gauss1D_integrable gauss1D_continuous hmc
  have h2 := integrable_shiftedProd (a := fun w ↦ (z + w) * gauss1D w) (b := gauss1D) z
    (linear_gauss1D_integrable z) gauss1D_integrable hlc gauss1D_continuous
  have hlin : ∫ w : ℝ, (z + w) * gauss1D w = z * Real.sqrt (2 * Real.pi) := by
    have hfun : (fun w : ℝ ↦ (z + w) * gauss1D w) =
        fun w ↦ z * gauss1D w + w * gauss1D w := by ext w; ring
    rw [hfun, integral_add (gauss1D_integrable.const_mul z) mul_gauss1D_integrable,
      integral_const_mul, integral_gauss1D, integral_mul_gauss1D, add_zero]
  have hint :
      (∫ ξ : ℝ × ℝ × ℝ, velComp .par ξ * erratumJpdf r z ξ) =
        z * Real.sqrt (2 * Real.pi) ^ 3 := by
    rw [velPar_mul_erratumJpdf_eq r z, integral_add h1 h2,
      integral_shiftedProd (a := gauss1D) (b := fun u ↦ u * gauss1D u) z
        gauss1D_integrable mul_gauss1D_integrable gauss1D_continuous hmc,
      integral_shiftedProd (a := fun w ↦ (z + w) * gauss1D w) (b := gauss1D) z
        (linear_gauss1D_integrable z) gauss1D_integrable hlc gauss1D_continuous,
      integral_mul_gauss1D, hlin, integral_gauss1D]
    ring
  have hne : Real.sqrt (2 * Real.pi) ^ 3 ≠ 0 := by positivity
  rw [meanComp_apply, condMean_apply, marginalDensity_erratumJpdf, hint]
  field_simp [hne]

/-- The velocity covariance `⟨w' ω'_∥⟩` of `erratumJpdf` equals `1`. -/
theorem covWComp_erratumJpdf_par (r z : ℝ) : covWComp erratumJpdf .par r z = 1 := by
  have hfun :
      (fun ξ : ℝ × ℝ × ℝ ↦
        flucW erratumJpdf r z ξ * flucComp erratumJpdf .par r z ξ * erratumJpdf r z ξ) =
        fun ξ ↦ shiftedProd (fun w ↦ w * gauss1D w) (fun u ↦ u * gauss1D u) z ξ +
          shiftedProd (fun w ↦ w ^ 2 * gauss1D w) gauss1D z ξ := by
    ext ξ
    simp only [flucW_apply, meanW_erratumJpdf, sub_zero, flucComp_apply,
      meanComp_erratumJpdf_par, velW_apply, velComp_par, erratumJpdf_apply, shiftedProd, gauss1D]
    ring
  have hmc : Continuous (fun w : ℝ ↦ w * gauss1D w) := continuous_id.mul gauss1D_continuous
  have hsqc : Continuous (fun w : ℝ ↦ w ^ 2 * gauss1D w) :=
    (continuous_id.pow 2).mul gauss1D_continuous
  have h1 := integrable_shiftedProd (a := fun w ↦ w * gauss1D w) (b := fun u ↦ u * gauss1D u) z
    mul_gauss1D_integrable mul_gauss1D_integrable hmc hmc
  have h2 := integrable_shiftedProd (a := fun w ↦ w ^ 2 * gauss1D w) (b := gauss1D) z
    sq_mul_gauss1D_integrable gauss1D_integrable hsqc gauss1D_continuous
  have hint :
      (∫ ξ : ℝ × ℝ × ℝ,
        flucW erratumJpdf r z ξ * flucComp erratumJpdf .par r z ξ * erratumJpdf r z ξ) =
        Real.sqrt (2 * Real.pi) ^ 3 := by
    rw [hfun, integral_add h1 h2,
      integral_shiftedProd (a := fun w ↦ w * gauss1D w) (b := fun u ↦ u * gauss1D u) z
        mul_gauss1D_integrable mul_gauss1D_integrable hmc hmc,
      integral_shiftedProd (a := fun w ↦ w ^ 2 * gauss1D w) (b := gauss1D) z
        sq_mul_gauss1D_integrable gauss1D_integrable hsqc gauss1D_continuous,
      integral_mul_gauss1D, integral_sq_mul_gauss1D, integral_gauss1D]
    ring
  have hne : Real.sqrt (2 * Real.pi) ^ 3 ≠ 0 := by positivity
  rw [covWComp_apply, condMean_apply, marginalDensity_erratumJpdf, hint, inv_mul_cancel₀ hne]

private theorem partialR_meanComp_erratumJpdf_one :
    partialR (meanComp erratumJpdf .par) 1 1 = 0 := by
  rw [partialR_apply, show (fun s : ℝ ↦ meanComp erratumJpdf .par s 1) = fun _ ↦ (1 : ℝ) from
    funext fun s ↦ meanComp_erratumJpdf_par s 1, deriv_const]

/-- The literal `main.tex:204` operator evaluates to `0` on `erratumJpdf`. -/
theorem paperMainMeanCouplingOp_erratumJpdf :
    paperMainMeanCouplingOp erratumJpdf .par 1 1 = 0 := by
  have hρ : ∀ᶠ z in 𝓝 (1 : ℝ), marginalDensity erratumJpdf 1 z ≠ 0 :=
    Filter.Eventually.of_forall fun z ↦ by rw [marginalDensity_erratumJpdf]; positivity
  have hP : ∀ᶠ z in 𝓝 (1 : ℝ), Integrable (fun ξ ↦ erratumJpdf 1 z ξ) :=
    Filter.Eventually.of_forall fun z ↦ erratumJpdf_integrable 1 z
  have hω : ∀ᶠ z in 𝓝 (1 : ℝ), Integrable (fun ξ ↦ velComp .par ξ * erratumJpdf 1 z ξ) :=
    Filter.Eventually.of_forall fun z ↦ integrable_velPar_mul_erratumJpdf 1 z
  rw [paperMainMeanCouplingOp_eq hρ hP hω, partialR_meanComp_erratumJpdf_one, mul_zero]

/-- The true mean-gradient coupling operator `meanCouplingOp` (`appendix1.tex:122,141`) is
strictly positive on `erratumJpdf` at `(1, 1)`. -/
theorem meanCouplingOp_erratumJpdf :
    meanCouplingOp erratumJpdf .par 1 1 = 2 * Real.sqrt (2 * Real.pi) ^ 3 ∧
      0 < meanCouplingOp erratumJpdf .par 1 1 := by
  have hz : partialZ (meanComp erratumJpdf .par) 1 1 = 1 := by
    rw [partialZ_apply, show (fun s : ℝ ↦ meanComp erratumJpdf .par 1 s) = fun s ↦ s from
      funext fun s ↦ meanComp_erratumJpdf_par 1 s, deriv_id'']
  have hval : meanCouplingOp erratumJpdf .par 1 1 = 2 * Real.sqrt (2 * Real.pi) ^ 3 := by
    rw [meanCouplingOp_apply, marginalDensity_erratumJpdf, covWComp_erratumJpdf_par, hz,
      partialR_meanComp_erratumJpdf_one]
    ring
  exact ⟨hval, by rw [hval]; positivity⟩

/-- Counterexample for `main.tex:204`: `paperMainMeanCouplingOp erratumJpdf .par 1 1 = 0`,
whereas `meanCouplingOp erratumJpdf .par 1 1 = 2 (√(2π))³ > 0`. -/
theorem erratum_main204_meanCouplingOp :
    paperMainMeanCouplingOp erratumJpdf .par 1 1 ≠ meanCouplingOp erratumJpdf .par 1 1 := by
  rw [paperMainMeanCouplingOp_erratumJpdf]
  exact meanCouplingOp_erratumJpdf.2.ne

/-! ### 4. `main.tex:254`: Factor of 2 in the Uncorrelated Outer-Scale Limit -/

/-- Counterexample for `main.tex:254`: on the uniform probability space `Bool × Bool`, independent
zero-mean unit-variance Rademacher variables `X, Y` satisfy `fieldSecondOrderSF X Y = 2` while
`2 * fieldSecondOrderSF X Y = 4 ≠ 1 = ∫ p, X p ^ 2`. -/
theorem erratum_main254_factor :
    let _ : MeasureSpace (Bool × Bool) := ⟨(1 / 4 : ENNReal) • Measure.count⟩
    let X : Bool × Bool → ℝ := fun p ↦ if p.1 then 1 else -1
    let Y : Bool × Bool → ℝ := fun p ↦ if p.2 then 1 else -1
    IsProbabilityMeasure (volume : Measure (Bool × Bool)) ∧
      IndepFun X Y (volume : Measure (Bool × Bool)) ∧
      (∫ p, X p = 0) ∧ (∫ p, Y p = 0) ∧
      (∫ p, X p ^ 2 = 1) ∧ (∫ p, Y p ^ 2 = 1) ∧
      fieldSecondOrderSF X Y = 2 ∧
      2 * fieldSecondOrderSF X Y ≠ ∫ p, X p ^ 2 := by
  classical
  intro ms X Y
  have huniv : ms.volume Set.univ = 1 := by
    rw [show ms.volume = (1 / 4 : ENNReal) • Measure.count from rfl, smul_apply, smul_eq_mul,
      Measure.count_univ, one_div, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
    simp only [Fintype.card_prod, Fintype.card_bool, Nat.reduceMul, Nat.cast_ofNat]
    exact ENNReal.inv_mul_cancel (a := (4 : ENNReal)) (by norm_num) (by norm_num)
  have hprob : IsProbabilityMeasure ms.volume := ⟨huniv⟩
  have hmeas (A : Set (Bool × Bool)) :
      ms.volume A = (1 / 4 : ENNReal) * ((Finset.univ.filter (· ∈ A)).card : ENNReal) := by
    rw [show ms.volume = (1 / 4 : ENNReal) • Measure.count from rfl, smul_apply, smul_eq_mul,
      Measure.count_apply (MeasurableSet.of_discrete)]
    have hfin : (Finset.univ.filter (· ∈ A) : Set (Bool × Bool)) = A := by ext p; simp
    conv_lhs => rw [← hfin, Set.encard_coe_eq_coe_finsetCard]
    simp only [ENat.toENNReal_coe]
  have hindep : IndepFun X Y ms.volume := by
    rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    rw [hmeas, hmeas, hmeas]
    simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool,
      Set.mem_inter_iff, Set.mem_preimage, X, Y]
    have h4 : (4 : ENNReal)⁻¹ * 4 = 1 :=
      ENNReal.inv_mul_cancel (a := (4 : ENNReal)) (by norm_num) (by norm_num)
    have h22 : (4 : ENNReal)⁻¹ * 2 * ((4 : ENNReal)⁻¹ * 2) = 4⁻¹ := by
      calc
        (4 : ENNReal)⁻¹ * 2 * ((4 : ENNReal)⁻¹ * 2) =
            (4 : ENNReal)⁻¹ * ((4 : ENNReal)⁻¹ * (2 * 2)) := by ring
        _ = (4 : ENNReal)⁻¹ * ((4 : ENNReal)⁻¹ * 4) := by norm_num
        _ = (4 : ENNReal)⁻¹ := by rw [h4, mul_one]
    by_cases h1s : (1 : ℝ) ∈ s <;> by_cases hm1s : (-1 : ℝ) ∈ s <;>
      by_cases h1t : (1 : ℝ) ∈ t <;> by_cases hm1t : (-1 : ℝ) ∈ t <;>
      simp [h1s, hm1s, h1t, hm1t, h4, h22]
  have hint_eval (f : Bool × Bool → ℝ) :
      ∫ p, f p ∂ms.volume = (1 / 4 : ℝ) *
        (f (true, true) + f (true, false) + f (false, true) + f (false, false)) := by
    rw [integral_fintype (Integrable.of_finite)]
    have hsing (p : Bool × Bool) : ms.volume.real {p} = (1 / 4 : ℝ) := by
      simp [Measure.real, hmeas, Finset.filter_eq']
    simp_rw [hsing, smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_bool]
    ring
  have hvarX : ∫ p, X p ^ 2 ∂ms.volume = 1 := by rw [hint_eval]; simp [X]; norm_num
  have hsf : @fieldSecondOrderSF (Bool × Bool) ms X Y = 2 := by
    rw [fieldSecondOrderSF_apply, hint_eval]; simp [X, Y]; norm_num
  refine ⟨hprob, hindep, by rw [hint_eval]; simp [X], by rw [hint_eval]; simp [Y],
    hvarX, by rw [hint_eval]; simp [Y]; norm_num, hsf, ?_⟩
  rw [hsf, hvarX]; norm_num

/-! ### 5. `main.tex:318`: Fluid-Phase Anisotropy Upper Bound -/

/-- Counterexample for `main.tex:318`: for any measure space and any velocity fields, the fluid
phase anisotropy `η^{(f)}` satisfies `|η^{(f)}| ≤ 1`, so `η^{(f)} > 1` is impossible. -/
theorem erratum_main318_flowAniso_not_gt_one {Ω : Type*} [MeasureSpace Ω]
    (uShift uBase wShift wBase : Ω → ℝ) :
    ¬ (1 < flowAniso (fieldSecondOrderSF uShift uBase) (fieldSecondOrderSF wShift wBase)) :=
  not_lt.mpr (abs_le.mp (flowAniso_fieldSecondOrderSF_abs_le_one uShift uBase wShift wBase)).2

/-- Explicit bound showing `¬ (1 < flowAniso duSq dwSq)` for all `0 ≤ duSq, 0 ≤ dwSq` and
`flowAniso 1 1 = 0`. -/
theorem erratum_main318_flowAniso_not_gt_one_nonneg {duSq dwSq : ℝ}
    (hu : 0 ≤ duSq) (hw : 0 ≤ dwSq) :
    ¬ (1 < flowAniso duSq dwSq) ∧ flowAniso 1 1 = 0 :=
  ⟨not_lt.mpr (abs_le.mp (flowAniso_abs_le_one hu hw)).2, flowAniso_self 1⟩

/-! ### 6. `main.tex:466, 468`: Missing Factor `1/2` in `η_F` -/

/-- Counterexample for `main.tex:466, 468`: on balanced inputs satisfying `\eqref{SoSF}`,
`η^{(p)} = η_C + η_F` holds with `anisoFlux` (`1/2 = 0 + 1/2`), whereas the printed
`anisoFluxPrinted` omits the `1/2` factor and gives `1/2 ≠ 0 + 1`. -/
theorem erratum_main461_anisoFluxPrinted :
    let stPlus : ℝ := 1
    let ρ : ℝ := 1
    let parSoSF : ℝ := 3
    let vertSoSF : ℝ := 1
    let covPar : ℝ := 1
    let covVert : ℝ := 1
    let opPar : ℝ := -4
    let opVert : ℝ := 0
    ρ * parSoSF = ρ * covPar - (1 / 2 : ℝ) * stPlus * opPar ∧
      ρ * vertSoSF = ρ * covVert - (1 / 2 : ℝ) * stPlus * opVert ∧
      particleAniso parSoSF vertSoSF =
        anisoCorr covPar covVert parSoSF vertSoSF +
          anisoFlux stPlus ρ opPar opVert parSoSF vertSoSF ∧
      particleAniso parSoSF vertSoSF ≠
        anisoCorr covPar covVert parSoSF vertSoSF +
          anisoFluxPrinted stPlus ρ opPar opVert parSoSF vertSoSF := by
  simp only [particleAniso_apply, anisoCorr_apply, anisoFlux_apply, anisoFluxPrinted_apply]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### 7. `appendix1.tex:81`: Fluctuating-Coordinate Chain Rule Missing `∂_{w'}` -/

/-- Smooth fluctuating-coordinate density `P̃(r, z, w', ω'_∥, ω'_z)` for the `appendix1.tex:81`
chain-rule counterexample. -/
def erratumFlucJpdf (_ _ : ℝ) (η : ℝ × ℝ × ℝ) : ℝ :=
  Real.exp (-((η.1 - 1) ^ 2 + η.2.1 ^ 2 + η.2.2 ^ 2) / 2)

theorem erratumFlucJpdf_def :
    erratumFlucJpdf = fun (_ _ : ℝ) (η : ℝ × ℝ × ℝ) ↦
      Real.exp (-((η.1 - 1) ^ 2 + η.2.1 ^ 2 + η.2.2 ^ 2) / 2) := by rfl

@[simp]
theorem erratumFlucJpdf_apply (r z : ℝ) (η : ℝ × ℝ × ℝ) :
    erratumFlucJpdf r z η = Real.exp (-((η.1 - 1) ^ 2 + η.2.1 ^ 2 + η.2.2 ^ 2) / 2) := by rfl

/-- Counterexample for `appendix1.tex:81`: when `⟨w⟩(r, z) = z`, `⟨ω_∥⟩ = 0`, `⟨ω_z⟩ = 0`,
evaluating `∂_z P` at `(r₀, z₀) = (1, 1)` and `ξ = (1, 0, 0)` gives `-exp(-1/2) ≠ 0`, whereas the
printed transformation omitting `-(∂⟨w⟩/∂z) ∂_{w'}` evaluates to `0`. -/
theorem erratum_app1_81_chain_rule :
    let Pfluc := erratumFlucJpdf
    let μw : ℝ → ℝ → ℝ := fun _ z ↦ z
    let μp : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let μv : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let ξ : ℝ × ℝ × ℝ := (1, 0, 0)
    let η₀ : ℝ × ℝ × ℝ := (ξ.1 - μw 1 1, ξ.2.1 - μp 1 1, ξ.2.2 - μv 1 1)
    partialZ (fun r' z' ↦
        Pfluc r' z' (ξ.1 - μw r' z', ξ.2.1 - μp r' z', ξ.2.2 - μv r' z')) 1 1 =
        -Real.exp (-1 / 2) ∧
      partialZ (fun r' z' ↦ Pfluc r' z' η₀) 1 1 -
        partialZ μp 1 1 * partialVel .par (Pfluc 1 1) η₀ -
        partialZ μv 1 1 * partialVel .vert (Pfluc 1 1) η₀ = 0 ∧
      partialZ (fun r' z' ↦
        Pfluc r' z' (ξ.1 - μw r' z', ξ.2.1 - μp r' z', ξ.2.2 - μv r' z')) 1 1 ≠
        partialZ (fun r' z' ↦ Pfluc r' z' η₀) 1 1 -
          partialZ μp 1 1 * partialVel .par (Pfluc 1 1) η₀ -
          partialZ μv 1 1 * partialVel .vert (Pfluc 1 1) η₀ := by
  intro Pfluc μw μp μv ξ η₀
  have hd_arg : HasDerivAt (fun z' : ℝ ↦ -z' ^ 2 / 2) (-1) 1 := by
    convert ((hasDerivAt_pow 2 (1 : ℝ)).neg).div_const 2 using 1; norm_num
  have hL :
      partialZ (fun r' z' ↦
        Pfluc r' z' (ξ.1 - μw r' z', ξ.2.1 - μp r' z', ξ.2.2 - μv r' z')) 1 1 =
        -Real.exp (-1 / 2) := by
    rw [partialZ_apply, show
      (fun z' : ℝ ↦ Pfluc 1 z' (ξ.1 - μw 1 z', ξ.2.1 - μp 1 z', ξ.2.2 - μv 1 z')) =
        fun z' ↦ Real.exp (-z' ^ 2 / 2) from by ext z'; simp [Pfluc, μw, μp, μv, ξ]]
    simpa [one_pow] using hd_arg.exp.deriv
  have hR :
      partialZ (fun r' z' ↦ Pfluc r' z' η₀) 1 1 -
        partialZ μp 1 1 * partialVel .par (Pfluc 1 1) η₀ -
        partialZ μv 1 1 * partialVel .vert (Pfluc 1 1) η₀ = 0 := by
    simp [partialZ_apply, Pfluc, μp, μv, deriv_const]
  exact ⟨hL, hR, by rw [hL, hR]; exact neg_ne_zero.mpr (Real.exp_pos _).ne'⟩

/-! ### 8. `appendix2.tex:24, 26`: `A₀` vs `√A₀` and Missing `u_τ` -/

/-- Counterexample for `appendix2.tex:24`: when `A₀ > 0` and `A₀ ≠ 1`, replacing `√A₀` by `A₀`
in `⟨w' ω'_i^n⟩ ~ u_τ^{n+1} λ_i √A₀ 𝓛_i^{n/3} (r/z)^{n/3}` gives a distinct quantity. -/
theorem erratum_app2_24_sqrt_A0 {A₀ lam L r z uτ : ℝ} {n : ℕ}
    (hA₀ : 0 < A₀) (hA₁ : A₀ ≠ 1) (hlam : lam ≠ 0)
    (hL : 0 < L) (hr : 0 < r) (hz : 0 < z) (hu : 0 < uτ) :
    uτ ^ (n + 1) * (lam * A₀ * L ^ ((n : ℝ) / 3) * (r / z) ^ ((n : ℝ) / 3)) ≠
      uτ ^ (n + 1) * (lam * Real.sqrt A₀ * L ^ ((n : ℝ) / 3) * (r / z) ^ ((n : ℝ) / 3)) := by
  intro heq
  have h1 := mul_left_cancel₀ (pow_pos hu (n + 1)).ne' heq
  have h2 := mul_right_cancel₀ (Real.rpow_pos_of_pos (div_pos hr hz) ((n : ℝ) / 3)).ne' h1
  have h3 := mul_right_cancel₀ (Real.rpow_pos_of_pos hL ((n : ℝ) / 3)).ne' h2
  have h4 : A₀ = Real.sqrt A₀ := mul_left_cancel₀ hlam h3
  have hsq : A₀ ^ 2 = A₀ := by
    calc A₀ ^ 2 = (Real.sqrt A₀) ^ 2 := by rw [← h4]
      _ = A₀ := Real.sq_sqrt hA₀.le
  rcases mul_eq_zero.mp (by linarith : A₀ * (A₀ - 1) = 0) with hz0 | hz1
  · exact hA₀.ne' hz0
  · exact hA₁ (sub_eq_zero.mp hz1)

/-- Counterexample for `appendix2.tex:26`: `-β Sv⁺` (printed at line 26) differs from
`-β u_τ Sv⁺ = -β v_g` (used at line 79) whenever `β ≠ 0`, `v_g ≠ 0`, `u_τ > 0`, `u_τ ≠ 1`. -/
theorem erratum_app2_26_meanW_utau {β vg uτ : ℝ}
    (hβ : β ≠ 0) (hvg : vg ≠ 0) (hu : 0 < uτ) (hu1 : uτ ≠ 1) :
    -β * settlingPlus vg uτ ≠ -β * uτ * settlingPlus vg uτ := by
  intro heq
  have hsv : settlingPlus vg uτ ≠ 0 := by rw [settlingPlus_apply]; exact div_ne_zero hvg hu.ne'
  have h1 : (-β) * 1 = (-β) * uτ := by linarith [mul_right_cancel₀ hsv heq]
  exact hu1 (mul_left_cancel₀ (neg_ne_zero.mpr hβ) h1).symm

end Papers.arxiv_2607_03455

end
end
