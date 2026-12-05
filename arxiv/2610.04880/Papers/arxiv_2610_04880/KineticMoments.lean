module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianan Zeng and Wei Su, "A general synthetic
   iterative scheme with high-order spatial discretization for rarefied gas mixture flows",
   arXiv:2610.04880, https://arxiv.org/abs/2610.04880. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical definitions, analyses, and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2610_04880/README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.OddMoments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# 3D Maxwellian and Li Reference Distribution Velocity Moments

Formalization of the unit-density 3D Maxwellian, the Li reference distribution `g_{sr}`
(`\eqref{reference distribution function}` of Jianan Zeng and Wei Su, `arXiv:2610.04880`), and
their exact Gaussian velocity-moment identities on `EuclideanSpace ℝ (Fin 3)` with Lebesgue
measure `MeasureTheory.volume`.

## Main declarations

* `unitMaxwellian`, `liReferenceDistribution`:
  unit Maxwellian and Li reference mass distribution function.
* `integrable_unitMaxwellian`, `integral_unitMaxwellian`,
  `integrable_vec_unitMaxwellian`, `integral_vec_unitMaxwellian`,
  `integrable_norm_sq_sub_unitMaxwellian`,
  `integral_norm_sq_sub_unitMaxwellian`,
  `integrable_smul_norm_sq_sub_unitMaxwellian`,
  `integral_smul_norm_sq_sub_unitMaxwellian`:
  integrability and exact moments of `unitMaxwellian` through order 3.
* `integral_liReferenceDistribution_mass`,
  `integral_liReferenceDistribution_momentum`,
  `integral_liReferenceDistribution_energy`,
  `integral_liReferenceDistribution_totalEnergy`,
  `integral_liReferenceDistribution_heatFlux`:
  exact mass, momentum, centered energy, total energy, and centered heat-flux moments of
  `liReferenceDistribution`.

## Source correspondence

* `2_kinetic.tex`: Eq. `\eqref{reference distribution function}`
  and Section 2.1 moment conservation properties.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_04880

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped MatrixOrder Nat

/-- Unit-density 3D Maxwellian distribution
`(m / (2 * π * T)) ^ (3 / 2) * exp (-m * ‖ξ - u‖^2 / (2 * T))`. -/
def unitMaxwellian (m T : ℝ) (u ξ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (m / (2 * Real.pi * T)) ^ (3 / 2 : ℝ) * Real.exp (-(m * ‖ξ - u‖ ^ 2) / (2 * T))

theorem unitMaxwellian_def (m T : ℝ) (u ξ : EuclideanSpace ℝ (Fin 3)) :
    unitMaxwellian m T u ξ =
      (m / (2 * Real.pi * T)) ^ (3 / 2 : ℝ) * Real.exp (-(m * ‖ξ - u‖ ^ 2) / (2 * T)) := rfl

/-- `unitMaxwellian` is strictly positive for positive `m` and `T`. -/
theorem unitMaxwellian_pos {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (u ξ : EuclideanSpace ℝ (Fin 3)) : 0 < unitMaxwellian m T u ξ := by
  rw [unitMaxwellian_def]; have hpi : 0 < Real.pi := Real.pi_pos
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- `unitMaxwellian` is nonnegative everywhere when `0 ≤ m` and `0 ≤ T`. -/
theorem unitMaxwellian_nonneg {m T : ℝ} (hm : 0 ≤ m) (hT : 0 ≤ T)
    (u ξ : EuclideanSpace ℝ (Fin 3)) : 0 ≤ unitMaxwellian m T u ξ := by
  rw [unitMaxwellian_def]
  exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_nonneg _)

/-- Li reference mass distribution function `g_{sr}(ξ)` (`\eqref{reference distribution function}`).
-/
def liReferenceDistribution (m nHat THat T : ℝ)
    (uHat qHat ξ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  m * nHat * unitMaxwellian m T uHat ξ *
    (1 + (THat - T) / T * (m * ‖ξ - uHat‖ ^ 2 / (2 * T) - 3 / 2) +
      2 * m * inner ℝ qHat (ξ - uHat) / (5 * nHat * T ^ 2) *
        (m * ‖ξ - uHat‖ ^ 2 / (2 * T) - 5 / 2))

theorem liReferenceDistribution_def (m nHat THat T : ℝ)
    (uHat qHat ξ : EuclideanSpace ℝ (Fin 3)) :
    liReferenceDistribution m nHat THat T uHat qHat ξ =
      m * nHat * unitMaxwellian m T uHat ξ *
        (1 + (THat - T) / T * (m * ‖ξ - uHat‖ ^ 2 / (2 * T) - 3 / 2) +
          2 * m * inner ℝ qHat (ξ - uHat) / (5 * nHat * T ^ 2) *
            (m * ‖ξ - uHat‖ ^ 2 / (2 * T) - 5 / 2)) := rfl

/-- When `THat = T` and `qHat = 0`, `liReferenceDistribution` reduces to the equilibrium
Maxwellian `m * nHat * unitMaxwellian m T uHat ξ`. -/
theorem liReferenceDistribution_maxwellian (m nHat T : ℝ) (uHat ξ : EuclideanSpace ℝ (Fin 3)) :
    liReferenceDistribution m nHat T T uHat 0 ξ = m * nHat * unitMaxwellian m T uHat ξ := by
  simp [liReferenceDistribution_def]

private lemma integral_add_three {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f₁ f₂ f₃ : Ω → E}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    ∫ x, (f₁ x + f₂ x + f₃ x) ∂μ = ∫ x, f₁ x ∂μ + ∫ x, f₂ x ∂μ + ∫ x, f₃ x ∂μ := by
  have h12 : ∫ x, (f₁ x + f₂ x) ∂μ = ∫ x, f₁ x ∂μ + ∫ x, f₂ x ∂μ := integral_add h₁ h₂
  rw [show (fun x ↦ f₁ x + f₂ x + f₃ x) = fun x ↦ (f₁ + f₂) x + f₃ x from rfl,
    integral_add (h₁.add h₂) h₃,
    show (fun a ↦ (f₁ + f₂) a) = fun a ↦ f₁ a + f₂ a from rfl, h12]

private lemma integrable_const_smul {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) {f : Ω → E} (hf : Integrable f μ) :
    Integrable (fun x ↦ c • f x) μ := hf.smul c

private lemma posDef_smul_one {v : ℝ} (hv : 0 < v) :
    (v • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
  have hdiag : v • (1 : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal (fun _ ↦ v) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.posDef_diagonal_iff]; exact fun _ ↦ hv

private lemma unitMaxwellian_eq_multivariateGaussianPDFReal {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (u ξ : EuclideanSpace ℝ (Fin 3)) :
    unitMaxwellian m T u ξ =
      TauCeti.Probability.multivariateGaussianPDFReal u
        ((T / m) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ξ := by
  set v : ℝ := T / m
  have hv : 0 < v := div_pos hT hm
  have hdiag : v • (1 : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal (fun _ ↦ v) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hdet : (v • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = v ^ 3 := by
    rw [hdiag, Matrix.det_diagonal]; simp
  have hinv : (v • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ = v⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_inv_cancel₀ hv.ne', one_smul]
  have hlin : (v⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).toEuclideanLin (ξ - u) = v⁻¹ • (ξ - u) := by
    ext i; simp
  have hquad : inner ℝ (ξ - u) ((v • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹.toEuclideanLin (ξ - u)) =
      m / T * ‖ξ - u‖ ^ 2 := by
    rw [hinv, hlin, real_inner_smul_right, real_inner_self_eq_norm_sq, show v⁻¹ = m / T by simp [v]]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpref : (2 * Real.pi) ^ (-(Fintype.card (Fin 3) : ℝ) / 2) *
        (v ^ 3) ^ (-(1 : ℝ) / 2) = (m / (2 * Real.pi * T)) ^ (3 / 2 : ℝ) := by
    have h1 : (v ^ 3) ^ (-(1 : ℝ) / 2) = v ^ (-(3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast v 3, ← Real.rpow_mul hv.le]; norm_num
    rw [h1, show -(Fintype.card (Fin 3) : ℝ) / 2 = -(3 : ℝ) / 2 by norm_num,
      ← Real.mul_rpow hpi.le hv.le, show -(3 : ℝ) / 2 = -(3 / 2 : ℝ) by ring,
      Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
    congr 1; simp [v, inv_div]; ring
  rw [unitMaxwellian_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [hdet, hpref, hquad]
  congr 2; ring

private lemma multivariateGaussian_unitMaxwellian_eq_withDensity {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (u : EuclideanSpace ℝ (Fin 3)) :
    multivariateGaussian u ((T / m) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      volume.withDensity fun ξ ↦ ENNReal.ofReal (unitMaxwellian m T u ξ) := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity
    (posDef_smul_one (div_pos hT hm)) u]
  exact withDensity_congr_ae (ae_of_all _ fun ξ ↦ by
    rw [TauCeti.Probability.multivariateGaussianPDF_def]
    exact congrArg ENNReal.ofReal (unitMaxwellian_eq_multivariateGaussianPDFReal hm hT u ξ).symm)

private lemma measurable_unitMaxwellian (m T : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    Measurable (unitMaxwellian m T u) := by unfold unitMaxwellian; fun_prop

private lemma integrable_unitMaxwellian_smul_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (u : EuclideanSpace ℝ (Fin 3)) (h : EuclideanSpace ℝ (Fin 3) → E) :
    Integrable (fun ξ ↦ unitMaxwellian m T u ξ • h ξ) ↔
      Integrable h (multivariateGaussian u ((T / m) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) := by
  rw [multivariateGaussian_unitMaxwellian_eq_withDensity hm hT u,
    integrable_withDensity_iff_integrable_smul'
      (measurable_unitMaxwellian m T u).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (ae_of_all _ fun ξ ↦ by
    dsimp only [Pi.smul_apply]
    rw [ENNReal.toReal_ofReal (unitMaxwellian_nonneg hm.le hT.le u ξ)])

private lemma integral_unitMaxwellian_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (u : EuclideanSpace ℝ (Fin 3)) (h : EuclideanSpace ℝ (Fin 3) → E) :
    ∫ ξ, unitMaxwellian m T u ξ • h ξ =
      ∫ ξ, h ξ ∂(multivariateGaussian u ((T / m) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) := by
  rw [multivariateGaussian_unitMaxwellian_eq_withDensity hm hT u,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_unitMaxwellian m T u).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun ξ ↦ by
    dsimp only
    rw [ENNReal.toReal_ofReal (unitMaxwellian_nonneg hm.le hT.le u ξ)])

private lemma multivariateGaussian_smul_one_eq_map_pi {v : ℝ} (hv : 0 ≤ v)
    (u : EuclideanSpace ℝ (Fin 3)) :
    multivariateGaussian u (v • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1).map
        (fun z ↦ u + √v • WithLp.toLp 2 z) := by
  set S : Matrix (Fin 3) (Fin 3) ℝ := v • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  set R : Matrix (Fin 3) (Fin 3) ℝ := √v • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hR_nn : 0 ≤ R := by
    refine Matrix.nonneg_iff_posSemidef.mpr ?_
    have hdiag : R = Matrix.diagonal (fun _ ↦ √v) := by
      ext i j; by_cases hij : i = j <;> simp [R, hij]
    rw [hdiag, Matrix.posSemidef_diagonal_iff]; exact fun _ ↦ Real.sqrt_nonneg v
  have hR_sq : R * R = S := by
    simp only [R, S, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, Real.mul_self_sqrt hv]
  have hsqrt : CFC.sqrt S = R := CFC.sqrt_unique hR_sq hR_nn
  have hmap : (fun x : EuclideanSpace ℝ (Fin 3) ↦
        u + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x) ∘ (WithLp.toLp 2) =
      fun z ↦ u + √v • WithLp.toLp 2 z := by
    funext z; simp only [Function.comp_def, hsqrt]; congr 1; ext i; simp [R]
  rw [multivariateGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop),
    hmap]

private lemma integrable_euclideanSpace_of_coord {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → EuclideanSpace ℝ (Fin 3)} (hF : ∀ i : Fin 3, Integrable (fun ω ↦ F ω i) μ) :
    Integrable F μ := by
  have heq : F = fun ω ↦ ∑ i : Fin 3, F ω i • EuclideanSpace.basisFun (Fin 3) ℝ i := by
    funext ω; ext j
    simp only [EuclideanSpace.basisFun_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.ofLp_single,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_three]
    fin_cases j <;> simp
  rw [heq]; exact integrable_finsetSum _ fun i _ ↦ (hF i).smul_const _

private lemma norm_sq_sub_scale_eq {v : ℝ} (hv : 0 ≤ v) (u : EuclideanSpace ℝ (Fin 3))
    (z : Fin 3 → ℝ) :
    ‖(u + √v • WithLp.toLp 2 z) - u‖ ^ 2 = v * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) := by
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg v), mul_pow,
    Real.sq_sqrt hv, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private lemma pow_le_one_add_pow_of_le {x : ℝ} (hx : 0 ≤ x) {a b : ℕ} (hab : a ≤ b) :
    x ^ a ≤ 1 + x ^ b := by
  rcases le_total x 1 with hx1 | hx1
  · exact (pow_le_one₀ hx hx1).trans (le_add_of_nonneg_right (pow_nonneg hx b))
  · exact (pow_le_pow_right₀ hx1 hab).trans (le_add_of_nonneg_left zero_le_one)

private lemma integrable_pow_three_gaussianPi (a b c : ℕ) :
    Integrable (fun z : Fin 3 → ℝ ↦ z 0 ^ a * z 1 ^ b * z 2 ^ c)
      (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) := by
  have heq : (fun z : Fin 3 → ℝ ↦ z 0 ^ a * z 1 ^ b * z 2 ^ c) =
      fun z ↦ ∏ i : Fin 3, z i ^ (![a, b, c] i) := by
    funext z; rw [Fin.prod_univ_three]; simp [mul_assoc]
  rw [heq]
  exact Integrable.fintype_prod (fun i ↦ TauCeti.integrable_pow_gaussianReal 0 1 (![a, b, c] i))

private lemma integral_pow_three_even (a b c : ℕ) :
    ∫ z : Fin 3 → ℝ, z 0 ^ (2 * a) * z 1 ^ (2 * b) * z 2 ^ (2 * c)
        ∂(Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) =
      ((2 * a - 1 : ℕ)‼ : ℝ) * ((2 * b - 1 : ℕ)‼ : ℝ) * ((2 * c - 1 : ℕ)‼ : ℝ) := by
  have heq : (fun z : Fin 3 → ℝ ↦ z 0 ^ (2 * a) * z 1 ^ (2 * b) * z 2 ^ (2 * c)) =
      fun z ↦ ∏ i : Fin 3, z i ^ (![2 * a, 2 * b, 2 * c] i) := by
    funext z; rw [Fin.prod_univ_three]; simp [mul_assoc]
  have h1 : ∀ k : ℕ, ∫ x : ℝ, x ^ (2 * k) ∂gaussianReal 0 1 = ((2 * k - 1 : ℕ)‼ : ℝ) :=
    fun k ↦ by simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 k
  rw [heq, integral_fintype_prod_eq_prod (E := fun _ : Fin 3 ↦ ℝ)
    (fun i x ↦ x ^ (![2 * a, 2 * b, 2 * c] i)), Fin.prod_univ_three]
  simp [h1, mul_assoc]

private lemma integrable_sum_sq_pow_gaussianPi (r : ℕ) :
    Integrable (fun z : Fin 3 → ℝ ↦ (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ^ r)
      (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) := by
  induction r with
  | zero => simp
  | succ r _ =>
    have hbound : ∀ z : Fin 3 → ℝ,
        ‖(z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ^ (r + 1)‖ ≤
          (3 : ℝ) ^ (r + 1) * (z 0 ^ (2 * (r + 1)) + z 1 ^ (2 * (r + 1)) +
            z 2 ^ (2 * (r + 1))) := fun z ↦ by
      set M : ℝ := max (max (z 0 ^ 2) (z 1 ^ 2)) (z 2 ^ 2)
      have hm : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 ≤ 3 * M := by
        have h0 : z 0 ^ 2 ≤ M := le_max_of_le_left (le_max_left _ _)
        have h1 : z 1 ^ 2 ≤ M := le_max_of_le_left (le_max_right _ _)
        have h2 : z 2 ^ 2 ≤ M := le_max_right _ _
        linarith
      have hp : ‖(z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ^ (r + 1)‖ ≤ (3 : ℝ) ^ (r + 1) * M ^ (r + 1) := by
        rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hm _
      have hmax : M ^ (r + 1) ≤ z 0 ^ (2 * (r + 1)) + z 1 ^ (2 * (r + 1)) +
          z 2 ^ (2 * (r + 1)) := by
        have hM_le : M ^ (r + 1) ≤ (z 0 ^ 2) ^ (r + 1) + (z 1 ^ 2) ^ (r + 1) +
            (z 2 ^ 2) ^ (r + 1) := by
          rcases le_total (max (z 0 ^ 2) (z 1 ^ 2)) (z 2 ^ 2) with h2 | h2
          · simp only [M, max_eq_right h2]
            linarith [pow_nonneg (sq_nonneg (z 0)) (r + 1), pow_nonneg (sq_nonneg (z 1)) (r + 1)]
          · simp only [M, max_eq_left h2]
            rcases le_total (z 0 ^ 2) (z 1 ^ 2) with h01 | h01
            · rw [max_eq_right h01]
              linarith [pow_nonneg (sq_nonneg (z 0)) (r + 1), pow_nonneg (sq_nonneg (z 2)) (r + 1)]
            · rw [max_eq_left h01]
              linarith [pow_nonneg (sq_nonneg (z 1)) (r + 1), pow_nonneg (sq_nonneg (z 2)) (r + 1)]
        simpa [pow_mul] using hM_le
      exact hp.trans (mul_le_mul_of_nonneg_left hmax (by positivity))
    have h0 : Integrable (fun z : Fin 3 → ℝ ↦ z 0 ^ (2 * (r + 1)))
        (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) := by
      simpa using integrable_pow_three_gaussianPi (2 * (r + 1)) 0 0
    have h1 : Integrable (fun z : Fin 3 → ℝ ↦ z 1 ^ (2 * (r + 1)))
        (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) := by
      simpa using integrable_pow_three_gaussianPi 0 (2 * (r + 1)) 0
    have h2 : Integrable (fun z : Fin 3 → ℝ ↦ z 2 ^ (2 * (r + 1)))
        (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) := by
      simpa using integrable_pow_three_gaussianPi 0 0 (2 * (r + 1))
    exact (((h0.add h1).add h2).const_mul _).mono' (by fun_prop) (ae_of_all _ hbound)

private lemma integrable_sum_sq_pow_mul_coord_gaussianPi (r : ℕ) (l k : Fin 3) :
    Integrable (fun z : Fin 3 → ℝ ↦ (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ^ r * z l * z k)
      (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) := by
  refine (integrable_sum_sq_pow_gaussianPi (r + 1)).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  have hle : ∀ i : Fin 3, z i ^ 2 ≤ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := fun i ↦ by
    simpa [Fin.sum_univ_three, add_assoc] using
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j)) (Finset.mem_univ i)
  have hprod : |z l * z k| ≤ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2)]
    exact sq_le_sq.mp (by nlinarith [hle l, hle k, sq_nonneg (z l), sq_nonneg (z k)])
  rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg (by positivity)]
  calc
    (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ^ r * |z l * z k|
        ≤ (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ^ r * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ^ (r + 1) := by ring

private lemma integrable_unitMaxwellian_smul_of_norm_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m T : ℝ} (hm : 0 < m) (hT : 0 < T) (u : EuclideanSpace ℝ (Fin 3))
    (h : EuclideanSpace ℝ (Fin 3) → E) (C : ℝ) (r : ℕ)
    (hbound : ∀ c, ‖h c‖ ≤ C * (1 + ‖c‖ ^ (2 * r))) (hcont : Continuous h) :
    Integrable (fun ξ ↦ unitMaxwellian m T u ξ • h (ξ - u)) := by
  rw [integrable_unitMaxwellian_smul_iff hm hT u,
    multivariateGaussian_smul_one_eq_map_pi (div_pos hT hm).le u,
    integrable_map_measure (by fun_prop) (by fun_prop)]
  set v : ℝ := T / m
  have hdom : Integrable (fun z : Fin 3 → ℝ ↦
        |C| * (1 + v ^ r * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ^ r))
      (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) :=
    ((integrable_const _).add ((integrable_sum_sq_pow_gaussianPi r).const_mul _)).const_mul _
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  have hnorm : ‖(u + √v • WithLp.toLp 2 z) - u‖ ^ (2 * r) =
      v ^ r * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ^ r := by
    rw [pow_mul, norm_sq_sub_scale_eq (div_pos hT hm).le u z, mul_pow]
  have hb := hbound ((u + √v • WithLp.toLp 2 z) - u)
  rw [hnorm] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))

private lemma integral_unitMaxwellian_odd_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m T : ℝ} (hm : 0 < m) (hT : 0 < T) (u : EuclideanSpace ℝ (Fin 3))
    (h : EuclideanSpace ℝ (Fin 3) → E) (hodd : Function.Odd h) :
    ∫ ξ, unitMaxwellian m T u ξ • h (ξ - u) = 0 := by
  rw [integral_unitMaxwellian_smul hm hT u]
  simpa [integral_id_multivariateGaussian'] using
    IsGaussian.integral_comp_sub_eq_zero_of_odd
      (multivariateGaussian u ((T / m) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) hodd

private lemma integral_sum_sq_pow_mul_coord_eq_zero_of_ne (r : ℕ) {l k : Fin 3} (hlk : l ≠ k) :
    ∫ z : Fin 3 → ℝ, (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ^ r * z l * z k
      ∂(Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) = 0 := by
  let σ : Fin 3 → ℝ → ℝ := fun i x ↦ if i = l then -x else x
  have hmp_i : ∀ i : Fin 3, MeasurePreserving (σ i) (gaussianReal 0 1) (gaussianReal 0 1) := by
    intro i; by_cases hi : i = l
    · subst hi
      have hneg : σ i = Neg.neg := funext fun x ↦ by simp [σ]
      rw [hneg]; exact ⟨measurable_neg, by simp⟩
    · have hid : σ i = id := funext fun x ↦ by simp [σ, hi]
      rw [hid]; exact MeasurePreserving.id (gaussianReal 0 1)
  have hmp := measurePreserving_pi (fun _ : Fin 3 ↦ gaussianReal 0 1)
    (fun _ : Fin 3 ↦ gaussianReal 0 1) hmp_i
  let σeq : (Fin 3 → ℝ) ≃ (Fin 3 → ℝ) :=
    { toFun := fun z i ↦ σ i (z i)
      invFun := fun z i ↦ σ i (z i)
      left_inv := fun z ↦ by ext i; dsimp [σ]; split_ifs <;> ring
      right_inv := fun z ↦ by ext i; dsimp [σ]; split_ifs <;> ring }
  let σe : (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    { toEquiv := σeq
      measurable_toFun := hmp.measurable
      measurable_invFun := hmp.measurable }
  have hmp_e : MeasurePreserving σe (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) := hmp
  have hpt : ∀ z : Fin 3 → ℝ,
      ((σe z) 0 ^ 2 + (σe z) 1 ^ 2 + (σe z) 2 ^ 2) ^ r * (σe z) l * (σe z) k =
      -((z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ^ r * z l * z k) := by
    intro z
    have hsq : ∀ i : Fin 3, (σ i (z i)) ^ 2 = z i ^ 2 := fun i ↦ by
      dsimp [σ]; split_ifs <;> ring
    have hσl : σ l (z l) = -z l := by simp [σ]
    have hσk : σ k (z k) = z k := by simp [σ, hlk.symm]
    simp only [σe, σeq, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, hsq 0, hsq 1, hsq 2, hσl, hσk]
    ring
  have hneg : ∫ z : Fin 3 → ℝ, (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ^ r * z l * z k
        ∂(Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) =
      -(∫ z : Fin 3 → ℝ, (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ^ r * z l * z k
        ∂(Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1)) := by
    conv_lhs => rw [← hmp_e.integral_comp']
    simp_rw [hpt, integral_neg]
  linarith

private lemma integral_sum_sq_pow_mul_coord_diag (r : ℕ) (k : Fin 3) :
    ∫ z : Fin 3 → ℝ, (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ^ r * z k * z k
      ∂(Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) =
      ∫ z : Fin 3 → ℝ, (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ^ r * z 0 ^ 2
        ∂(Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) := by
  let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 k
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin 3 ↦ gaussianReal 0 1) e.symm
  conv_rhs => rw [← hmp.integral_comp']
  congr 1; funext z
  have he : ∀ i : Fin 3, (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) e.symm z) i = z (e i) :=
    fun i ↦ by
      simpa [MeasurableEquiv.coe_piCongrLeft, e] using
        Equiv.piCongrLeft_apply_apply (fun _ : Fin 3 ↦ ℝ) e.symm z (e i)
  rw [he 0, he 1, he 2]
  have hsum : z (e 0) ^ 2 + z (e 1) ^ 2 + z (e 2) ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
    fin_cases k <;> simp [e, Equiv.swap_apply_of_ne_of_ne] <;> ring
  rw [hsum, show z (e 0) = z k by simp [e]]; ring

private lemma integral_sum_sq_pow_mul_coord_gaussianPi (r : Fin 3) (l k : Fin 3) :
    ∫ z : Fin 3 → ℝ, (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ^ (r : ℕ) * z l * z k
      ∂(Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) = if l = k then ![1, 5, 35] r else 0 := by
  by_cases hlk : l = k
  · subst hlk
    simp only [↓reduceIte]
    rw [integral_sum_sq_pow_mul_coord_diag r l]
    fin_cases r
    · simpa [Nat.doubleFactorial] using integral_pow_three_even 1 0 0
    · let g : Fin 3 → (Fin 3 → ℝ) → ℝ :=
        ![fun z ↦ z 0 ^ 4, fun z ↦ z 0 ^ 2 * z 1 ^ 2, fun z ↦ z 0 ^ 2 * z 2 ^ 2]
      have hsp : (fun z : Fin 3 → ℝ ↦ (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ^ 1 * z 0 ^ 2) =
          fun z ↦ ∑ i : Fin 3, g i z := by funext z; simp [Fin.sum_univ_three, g]; ring
      have hint : ∀ i : Fin 3, Integrable (g i) (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) := by
        intro i; fin_cases i
        · simpa [g] using integrable_pow_three_gaussianPi 4 0 0
        · simpa [g] using integrable_pow_three_gaussianPi 2 2 0
        · simpa [g] using integrable_pow_three_gaussianPi 2 0 2
      rw [hsp, integral_finsetSum _ (fun i _ ↦ hint i), Fin.sum_univ_three]
      have h0 : ∫ z : Fin 3 → ℝ, g 0 z ∂(Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) = 3 := by
        simpa [g, Nat.doubleFactorial] using integral_pow_three_even 2 0 0
      have h1 : ∫ z : Fin 3 → ℝ, g 1 z ∂(Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) = 1 := by
        simpa [g, Nat.doubleFactorial] using integral_pow_three_even 1 1 0
      have h2 : ∫ z : Fin 3 → ℝ, g 2 z ∂(Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) = 1 := by
        simpa [g, Nat.doubleFactorial] using integral_pow_three_even 1 0 1
      rw [h0, h1, h2]; norm_num
    · let g : Fin 6 → (Fin 3 → ℝ) → ℝ :=
        ![fun z ↦ z 0 ^ 6, fun z ↦ z 0 ^ 2 * z 1 ^ 4, fun z ↦ z 0 ^ 2 * z 2 ^ 4,
          fun z ↦ 2 * (z 0 ^ 4 * z 1 ^ 2), fun z ↦ 2 * (z 0 ^ 4 * z 2 ^ 2),
          fun z ↦ 2 * (z 0 ^ 2 * z 1 ^ 2 * z 2 ^ 2)]
      have hsp : (fun z : Fin 3 → ℝ ↦ (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ^ 2 * z 0 ^ 2) =
          fun z ↦ ∑ i : Fin 6, g i z := by funext z; simp [Fin.sum_univ_six, g]; ring
      have hint : ∀ i : Fin 6, Integrable (g i) (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) := by
        intro i; fin_cases i
        · simpa [g] using integrable_pow_three_gaussianPi 6 0 0
        · simpa [g] using integrable_pow_three_gaussianPi 2 4 0
        · simpa [g] using integrable_pow_three_gaussianPi 2 0 4
        · simpa [g] using (integrable_pow_three_gaussianPi 4 2 0).const_mul 2
        · simpa [g] using (integrable_pow_three_gaussianPi 4 0 2).const_mul 2
        · simpa [g] using (integrable_pow_three_gaussianPi 2 2 2).const_mul 2
      rw [hsp, integral_finsetSum _ (fun i _ ↦ hint i), Fin.sum_univ_six]
      have h0 : ∫ z : Fin 3 → ℝ, g 0 z ∂(Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) = 15 := by
        simpa [g, Nat.doubleFactorial] using integral_pow_three_even 3 0 0
      have h1 : ∫ z : Fin 3 → ℝ, g 1 z ∂(Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) = 3 := by
        simpa [g, Nat.doubleFactorial] using integral_pow_three_even 1 2 0
      have h2 : ∫ z : Fin 3 → ℝ, g 2 z ∂(Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) = 3 := by
        simpa [g, Nat.doubleFactorial] using integral_pow_three_even 1 0 2
      have h3 : ∫ z : Fin 3 → ℝ, g 3 z ∂(Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) = 6 := by
        dsimp [g]; rw [integral_const_mul]
        have h3' := integral_pow_three_even 2 1 0
        norm_num [Nat.doubleFactorial] at h3'
        rw [show (∫ z : Fin 3 → ℝ, z 0 ^ 4 * z 1 ^ 2
            ∂(Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1)) = 3 from h3']
        norm_num
      have h4 : ∫ z : Fin 3 → ℝ, g 4 z ∂(Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) = 6 := by
        dsimp [g]; rw [integral_const_mul]
        have h4' := integral_pow_three_even 2 0 1
        norm_num [Nat.doubleFactorial] at h4'
        rw [show (∫ z : Fin 3 → ℝ, z 0 ^ 4 * z 2 ^ 2
            ∂(Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1)) = 3 from h4']
        norm_num
      have h5 : ∫ z : Fin 3 → ℝ, g 5 z ∂(Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) = 2 := by
        dsimp [g]; rw [integral_const_mul]
        have h5' := integral_pow_three_even 1 1 1
        norm_num [Nat.doubleFactorial] at h5'
        rw [show (∫ z : Fin 3 → ℝ, z 0 ^ 2 * z 1 ^ 2 * z 2 ^ 2
            ∂(Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1)) = 1 from h5']
        norm_num
      rw [h0, h1, h2, h3, h4, h5]; norm_num
  · simp only [hlk, ↓reduceIte]
    exact integral_sum_sq_pow_mul_coord_eq_zero_of_ne r hlk

/-- The unit Maxwellian `unitMaxwellian m T u` is Lebesgue integrable for `0 < m` and `0 < T`. -/
theorem integrable_unitMaxwellian {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (u : EuclideanSpace ℝ (Fin 3)) : Integrable (unitMaxwellian m T u) := by
  have heq : unitMaxwellian m T u = fun ξ ↦ unitMaxwellian m T u ξ • (1 : ℝ) := by
    funext ξ; simp
  rw [heq, integrable_unitMaxwellian_smul_iff hm hT u]; exact integrable_const _

/-- Total mass of the unit Maxwellian is `1`: `∫ ξ, unitMaxwellian m T u ξ = 1`. -/
theorem integral_unitMaxwellian {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (u : EuclideanSpace ℝ (Fin 3)) : ∫ ξ, unitMaxwellian m T u ξ = 1 := by
  have heq : unitMaxwellian m T u = fun ξ ↦ unitMaxwellian m T u ξ • (1 : ℝ) := by
    funext ξ; simp
  rw [heq, integral_unitMaxwellian_smul hm hT u, integral_const, probReal_univ, smul_eq_mul,
    mul_one]

/-- `ξ ↦ unitMaxwellian m T u ξ • ξ` is Lebesgue integrable for `0 < m` and `0 < T`. -/
theorem integrable_vec_unitMaxwellian {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (u : EuclideanSpace ℝ (Fin 3)) : Integrable (fun ξ ↦ unitMaxwellian m T u ξ • ξ) := by
  rw [integrable_unitMaxwellian_smul_iff hm hT u]; exact IsGaussian.integrable_id

/-- First moment of the unit Maxwellian equals `u`: `∫ ξ, unitMaxwellian m T u ξ • ξ = u`. -/
theorem integral_vec_unitMaxwellian {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (u : EuclideanSpace ℝ (Fin 3)) : ∫ ξ, unitMaxwellian m T u ξ • ξ = u := by
  rw [integral_unitMaxwellian_smul hm hT u, integral_id_multivariateGaussian]

/-- `ξ ↦ ‖ξ - u‖^2 * unitMaxwellian m T u ξ` is Lebesgue integrable for `0 < m` and `0 < T`. -/
theorem integrable_norm_sq_sub_unitMaxwellian {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (u : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun ξ ↦ ‖ξ - u‖ ^ 2 * unitMaxwellian m T u ξ) := by
  have heq : (fun ξ ↦ ‖ξ - u‖ ^ 2 * unitMaxwellian m T u ξ) =
      fun ξ ↦ unitMaxwellian m T u ξ • ‖ξ - u‖ ^ 2 := by funext ξ; simp [mul_comm]
  rw [heq]
  exact integrable_unitMaxwellian_smul_of_norm_bound hm hT u (fun c ↦ ‖c‖ ^ 2) 1 1
    (fun c ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), one_mul]
      exact le_add_of_nonneg_left zero_le_one)
    (by fun_prop)

/-- Centered second moment of the unit Maxwellian:
`∫ ξ, ‖ξ - u‖^2 * unitMaxwellian m T u ξ = 3 * (T / m)`. -/
theorem integral_norm_sq_sub_unitMaxwellian {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (u : EuclideanSpace ℝ (Fin 3)) :
    ∫ ξ, ‖ξ - u‖ ^ 2 * unitMaxwellian m T u ξ = 3 * (T / m) := by
  have heq : (fun ξ ↦ ‖ξ - u‖ ^ 2 * unitMaxwellian m T u ξ) =
      fun ξ ↦ unitMaxwellian m T u ξ • ‖ξ - u‖ ^ 2 := by funext ξ; simp [mul_comm]
  rw [heq, integral_unitMaxwellian_smul hm hT u,
    TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix _
      IsGaussian.memLp_two_id u,
    integral_id_multivariateGaussian, sub_self, norm_zero, sq, zero_mul, zero_add,
    TauCeti.Probability.covMatrix_multivariateGaussian u
      (posDef_smul_one (div_pos hT hm)).posSemidef]
  simp [Matrix.trace, Matrix.diag_apply]

/-- `ξ ↦ (‖ξ - u‖^2 * unitMaxwellian m T u ξ) • (ξ - u)` is Lebesgue integrable for `0 < m` and
`0 < T`. -/
theorem integrable_smul_norm_sq_sub_unitMaxwellian {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (u : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun ξ ↦ (‖ξ - u‖ ^ 2 * unitMaxwellian m T u ξ) • (ξ - u)) := by
  have heq : (fun ξ ↦ (‖ξ - u‖ ^ 2 * unitMaxwellian m T u ξ) • (ξ - u)) =
      fun ξ ↦ unitMaxwellian m T u ξ • (‖ξ - u‖ ^ 2 • (ξ - u)) := by
    funext ξ; rw [smul_smul, mul_comm]
  rw [heq]
  exact integrable_unitMaxwellian_smul_of_norm_bound hm hT u (fun c ↦ ‖c‖ ^ 2 • c) 1 2
    (fun c ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), one_mul,
        show ‖c‖ ^ 2 * ‖c‖ = ‖c‖ ^ 3 by ring]
      exact pow_le_one_add_pow_of_le (norm_nonneg _) (by omega))
    (by fun_prop)

/-- Centered third moment of the unit Maxwellian vanishes:
`∫ ξ, (‖ξ - u‖^2 * unitMaxwellian m T u ξ) • (ξ - u) = 0`. -/
theorem integral_smul_norm_sq_sub_unitMaxwellian {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (u : EuclideanSpace ℝ (Fin 3)) :
    ∫ ξ, (‖ξ - u‖ ^ 2 * unitMaxwellian m T u ξ) • (ξ - u) = 0 := by
  have heq : (fun ξ ↦ (‖ξ - u‖ ^ 2 * unitMaxwellian m T u ξ) • (ξ - u)) =
      fun ξ ↦ unitMaxwellian m T u ξ • (‖ξ - u‖ ^ 2 • (ξ - u)) := by
    funext ξ; rw [smul_smul, mul_comm]
  rw [heq]
  exact integral_unitMaxwellian_odd_sub hm hT u (fun c ↦ ‖c‖ ^ 2 • c)
    (fun c ↦ by simp [norm_neg, smul_neg])

private lemma integral_unitMaxwellian_norm_pow_four {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (u : EuclideanSpace ℝ (Fin 3)) :
    ∫ ξ, ‖ξ - u‖ ^ 4 * unitMaxwellian m T u ξ = 15 * (T / m) ^ 2 := by
  have heq : (fun ξ ↦ ‖ξ - u‖ ^ 4 * unitMaxwellian m T u ξ) =
      fun ξ ↦ unitMaxwellian m T u ξ • ‖ξ - u‖ ^ 4 := by funext ξ; simp [mul_comm]
  rw [heq, integral_unitMaxwellian_smul hm hT u,
    multivariateGaussian_smul_one_eq_map_pi (div_pos hT hm).le u,
    integral_map (by fun_prop) (by fun_prop)]
  set v : ℝ := T / m
  have hcomp : (fun z : Fin 3 → ℝ ↦ ‖(u + √v • WithLp.toLp 2 z) - u‖ ^ 4) =
      fun z ↦ v ^ 2 * (∑ i : Fin 3, (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ^ (1 : ℕ) * z i * z i) := by
    funext z
    rw [show ‖(u + √v • WithLp.toLp 2 z) - u‖ ^ 4 =
        (‖(u + √v • WithLp.toLp 2 z) - u‖ ^ 2) ^ 2 by ring,
      norm_sq_sub_scale_eq (div_pos hT hm).le u z, Fin.sum_univ_three]
    ring
  rw [hcomp, integral_const_mul, integral_finsetSum _
      (fun i _ ↦ integrable_sum_sq_pow_mul_coord_gaussianPi 1 i i)]
  have hterm : ∀ i : Fin 3,
      ∫ z : Fin 3 → ℝ, (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ^ (1 : ℕ) * z i * z i
        ∂(Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) = 5 := fun i ↦ by
    simpa using integral_sum_sq_pow_mul_coord_gaussianPi 1 i i
  simp_rw [hterm]
  ring

private lemma integrable_unitMaxwellian_inner_norm_pow_smul_sub {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (u q : EuclideanSpace ℝ (Fin 3)) (r : Fin 3) :
    Integrable (fun ξ ↦ (unitMaxwellian m T u ξ *
        (inner ℝ q (ξ - u) * ‖ξ - u‖ ^ (2 * (r : ℕ)))) • (ξ - u)) := by
  have hL : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
        (unitMaxwellian m T u ξ * (inner ℝ q (ξ - u) * ‖ξ - u‖ ^ (2 * (r : ℕ)))) • (ξ - u)) =
      fun ξ ↦ unitMaxwellian m T u ξ •
        ((inner ℝ q (ξ - u) * ‖ξ - u‖ ^ (2 * (r : ℕ))) • (ξ - u)) := by
    funext ξ; rw [smul_smul]
  rw [hL]
  refine integrable_unitMaxwellian_smul_of_norm_bound hm hT u
    (fun c ↦ (inner ℝ q c * ‖c‖ ^ (2 * (r : ℕ))) • c) ‖q‖ ((r : ℕ) + 1) (fun c ↦ ?_)
    (by fun_prop)
  have hcs : |inner ℝ q c| ≤ ‖q‖ * ‖c‖ := abs_real_inner_le_norm q c
  have hpow := pow_le_one_add_pow_of_le (norm_nonneg c) (show 2 * (r : ℕ) + 2 ≤ 2 * ((r : ℕ) + 1)
    by omega)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg c) _)]
  calc
    |inner ℝ q c| * ‖c‖ ^ (2 * (r : ℕ)) * ‖c‖
        ≤ (‖q‖ * ‖c‖) * ‖c‖ ^ (2 * (r : ℕ)) * ‖c‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcs (pow_nonneg (norm_nonneg c) _))
        (norm_nonneg _)
    _ = ‖q‖ * ‖c‖ ^ (2 * (r : ℕ) + 2) := by ring
    _ ≤ ‖q‖ * (1 + ‖c‖ ^ (2 * ((r : ℕ) + 1))) := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)

private lemma integral_unitMaxwellian_inner_norm_pow_smul_sub {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (u q : EuclideanSpace ℝ (Fin 3)) (r : Fin 3) :
    ∫ ξ, (unitMaxwellian m T u ξ * (inner ℝ q (ξ - u) * ‖ξ - u‖ ^ (2 * (r : ℕ)))) • (ξ - u) =
      (![1, 5, 35] r * (T / m) ^ ((r : ℕ) + 1)) • q := by
  set v : ℝ := T / m
  have hv : 0 < v := div_pos hT hm
  have hL : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
        (unitMaxwellian m T u ξ * (inner ℝ q (ξ - u) * ‖ξ - u‖ ^ (2 * (r : ℕ)))) • (ξ - u)) =
      fun ξ ↦ unitMaxwellian m T u ξ •
        ((inner ℝ q (ξ - u) * ‖ξ - u‖ ^ (2 * (r : ℕ))) • (ξ - u)) := by
    funext ξ; rw [smul_smul]
  have hmem : Integrable (fun z : Fin 3 → ℝ ↦
        (inner ℝ q ((u + √v • WithLp.toLp 2 z) - u) *
          ‖(u + √v • WithLp.toLp 2 z) - u‖ ^ (2 * (r : ℕ))) • ((u + √v • WithLp.toLp 2 z) - u))
      (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) := by
    have h0 := integrable_unitMaxwellian_inner_norm_pow_smul_sub hm hT u q r
    rw [hL, integrable_unitMaxwellian_smul_iff hm hT u,
      multivariateGaussian_smul_one_eq_map_pi hv.le u,
      integrable_map_measure (by fun_prop) (by fun_prop)] at h0
    exact h0
  rw [hL, integral_unitMaxwellian_smul hm hT u,
    multivariateGaussian_smul_one_eq_map_pi hv.le u, integral_map (by fun_prop) (by fun_prop)]
  ext k
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hmem
  change (EuclideanSpace.proj (𝕜 := ℝ) k) _ = _
  rw [← hproj]
  have hcoord : (fun z : Fin 3 → ℝ ↦
        (EuclideanSpace.proj (𝕜 := ℝ) k)
          ((inner ℝ q ((u + √v • WithLp.toLp 2 z) - u) *
            ‖(u + √v • WithLp.toLp 2 z) - u‖ ^ (2 * (r : ℕ))) •
            ((u + √v • WithLp.toLp 2 z) - u))) =
      fun z ↦ ∑ l : Fin 3, (q l * v ^ ((r : ℕ) + 1)) *
        ((z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ^ (r : ℕ) * z l * z k) := by
    funext z
    have hr : ‖(u + √v • WithLp.toLp 2 z) - u‖ ^ (2 * (r : ℕ)) =
        v ^ (r : ℕ) * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ^ (r : ℕ) := by
      rw [pow_mul, norm_sq_sub_scale_eq hv.le u z, mul_pow]
    have hinner : inner ℝ q ((u + √v • WithLp.toLp 2 z) - u) = √v * ∑ l : Fin 3, q l * z l := by
      rw [add_sub_cancel_left, real_inner_smul_right, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by
        change √v * (z l * q l) = √v * (q l * z l); ring
    rw [hr, hinner, add_sub_cancel_left]
    simp only [EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hvsqrt : √v * √v = v := Real.mul_self_sqrt hv.le
    change (√v * (q l * z l)) * (v ^ (r : ℕ) * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ^ (r : ℕ)) *
        (√v * z k) = _
    calc
      √v * (q l * z l) * (v ^ (r : ℕ) * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ^ (r : ℕ)) * (√v * z k)
          = q l * v ^ (r : ℕ) * (√v * √v) *
              ((z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ^ (r : ℕ) * z l * z k) := by ring
      _ = _ := by rw [hvsqrt]; ring
  rw [hcoord, integral_finsetSum _ (fun l _ ↦
    (integrable_sum_sq_pow_mul_coord_gaussianPi (r : ℕ) l k).const_mul _)]
  simp_rw [integral_const_mul, integral_sum_sq_pow_mul_coord_gaussianPi r _ k]
  rw [Fin.sum_univ_three]
  fin_cases k
  · simp [PiLp.smul_apply, smul_eq_mul]; ring
  · simp [PiLp.smul_apply, smul_eq_mul]; ring
  · simp [PiLp.smul_apply, smul_eq_mul]; ring

private lemma integrable_unitMaxwellian_inner_poly_smul_sub {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (u q : EuclideanSpace ℝ (Fin 3)) (A B C : ℝ) :
    Integrable (fun ξ ↦ (unitMaxwellian m T u ξ *
        (inner ℝ q (ξ - u) * (A * ‖ξ - u‖ ^ 4 + B * ‖ξ - u‖ ^ 2 + C))) • (ξ - u)) := by
  have heq : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
        (unitMaxwellian m T u ξ *
          (inner ℝ q (ξ - u) * (A * ‖ξ - u‖ ^ 4 + B * ‖ξ - u‖ ^ 2 + C))) • (ξ - u)) =
      fun ξ ↦ A • ((unitMaxwellian m T u ξ *
          (inner ℝ q (ξ - u) * ‖ξ - u‖ ^ (2 * ((2 : Fin 3) : ℕ)))) • (ξ - u)) +
        B • ((unitMaxwellian m T u ξ *
          (inner ℝ q (ξ - u) * ‖ξ - u‖ ^ (2 * ((1 : Fin 3) : ℕ)))) • (ξ - u)) +
        C • ((unitMaxwellian m T u ξ *
          (inner ℝ q (ξ - u) * ‖ξ - u‖ ^ (2 * ((0 : Fin 3) : ℕ)))) • (ξ - u)) := by
    funext ξ
    simp only [Fin.val_two, Fin.val_one, Fin.val_zero, mul_zero, pow_zero, mul_one, smul_smul]
    rw [← add_smul, ← add_smul]; congr 1; ring
  rw [heq]
  exact (((integrable_unitMaxwellian_inner_norm_pow_smul_sub hm hT u q 2).smul A).add
    ((integrable_unitMaxwellian_inner_norm_pow_smul_sub hm hT u q 1).smul B)).add
    ((integrable_unitMaxwellian_inner_norm_pow_smul_sub hm hT u q 0).smul C)

private lemma integral_unitMaxwellian_inner_poly_smul_sub {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (u q : EuclideanSpace ℝ (Fin 3)) (A B C : ℝ) :
    ∫ ξ, (unitMaxwellian m T u ξ *
        (inner ℝ q (ξ - u) * (A * ‖ξ - u‖ ^ 4 + B * ‖ξ - u‖ ^ 2 + C))) • (ξ - u) =
      (35 * A * (T / m) ^ 3 + 5 * B * (T / m) ^ 2 + C * (T / m)) • q := by
  have h2 : Integrable (fun ξ ↦ A • ((unitMaxwellian m T u ξ *
      (inner ℝ q (ξ - u) * ‖ξ - u‖ ^ (2 * ((2 : Fin 3) : ℕ)))) • (ξ - u))) :=
    (integrable_unitMaxwellian_inner_norm_pow_smul_sub hm hT u q 2).smul A
  have h1 : Integrable (fun ξ ↦ B • ((unitMaxwellian m T u ξ *
      (inner ℝ q (ξ - u) * ‖ξ - u‖ ^ (2 * ((1 : Fin 3) : ℕ)))) • (ξ - u))) :=
    (integrable_unitMaxwellian_inner_norm_pow_smul_sub hm hT u q 1).smul B
  have h0 : Integrable (fun ξ ↦ C • ((unitMaxwellian m T u ξ *
      (inner ℝ q (ξ - u) * ‖ξ - u‖ ^ (2 * ((0 : Fin 3) : ℕ)))) • (ξ - u))) :=
    (integrable_unitMaxwellian_inner_norm_pow_smul_sub hm hT u q 0).smul C
  have heq : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
        (unitMaxwellian m T u ξ *
          (inner ℝ q (ξ - u) * (A * ‖ξ - u‖ ^ 4 + B * ‖ξ - u‖ ^ 2 + C))) • (ξ - u)) =
      fun ξ ↦ A • ((unitMaxwellian m T u ξ *
          (inner ℝ q (ξ - u) * ‖ξ - u‖ ^ (2 * ((2 : Fin 3) : ℕ)))) • (ξ - u)) +
        B • ((unitMaxwellian m T u ξ *
          (inner ℝ q (ξ - u) * ‖ξ - u‖ ^ (2 * ((1 : Fin 3) : ℕ)))) • (ξ - u)) +
        C • ((unitMaxwellian m T u ξ *
          (inner ℝ q (ξ - u) * ‖ξ - u‖ ^ (2 * ((0 : Fin 3) : ℕ)))) • (ξ - u)) := by
    funext ξ
    simp only [Fin.val_two, Fin.val_one, Fin.val_zero, mul_zero, pow_zero, mul_one, smul_smul]
    rw [← add_smul, ← add_smul]; congr 1; ring
  rw [heq, integral_add_three h2 h1 h0, integral_smul, integral_smul, integral_smul,
    integral_unitMaxwellian_inner_norm_pow_smul_sub hm hT u q 2,
    integral_unitMaxwellian_inner_norm_pow_smul_sub hm hT u q 1,
    integral_unitMaxwellian_inner_norm_pow_smul_sub hm hT u q 0]
  simp only [Fin.val_two, Fin.val_one, Fin.val_zero, zero_add, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, smul_smul,
    ← add_smul]
  congr 1; ring

private lemma liReferenceDistribution_split (m nHat THat T : ℝ)
    (uHat qHat ξ : EuclideanSpace ℝ (Fin 3)) :
    liReferenceDistribution m nHat THat T uHat qHat ξ =
      (m * nHat * (1 - 3 / 2 * ((THat - T) / T)) * unitMaxwellian m T uHat ξ +
        (m * nHat * ((THat - T) / T) * (m / (2 * T))) *
          (‖ξ - uHat‖ ^ 2 * unitMaxwellian m T uHat ξ)) +
      (m * nHat * (2 * m / (5 * nHat * T ^ 2))) *
        (unitMaxwellian m T uHat ξ *
          (inner ℝ qHat (ξ - uHat) * (m / (2 * T) * ‖ξ - uHat‖ ^ 2 - 5 / 2))) := by
  rw [liReferenceDistribution_def]; ring

private lemma integrable_unitMaxwellian_inner_poly_scalar {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (u q : EuclideanSpace ℝ (Fin 3)) (A B C : ℝ) :
    Integrable (fun ξ ↦ unitMaxwellian m T u ξ *
      (inner ℝ q (ξ - u) * (A * ‖ξ - u‖ ^ 4 + B * ‖ξ - u‖ ^ 2 + C))) := by
  change Integrable (fun ξ ↦ unitMaxwellian m T u ξ •
    (inner ℝ q (ξ - u) * (A * ‖ξ - u‖ ^ 4 + B * ‖ξ - u‖ ^ 2 + C)))
  refine integrable_unitMaxwellian_smul_of_norm_bound hm hT u
    (fun c ↦ inner ℝ q c * (A * ‖c‖ ^ 4 + B * ‖c‖ ^ 2 + C)) (‖q‖ * (|A| + |B| + |C|)) 3
    (fun c ↦ ?_) (by fun_prop)
  have h5 := pow_le_one_add_pow_of_le (norm_nonneg c) (show 5 ≤ 6 by omega)
  have h3 := pow_le_one_add_pow_of_le (norm_nonneg c) (show 3 ≤ 6 by omega)
  have h1 : ‖c‖ ≤ 1 + ‖c‖ ^ 6 := by
    simpa only [pow_one] using pow_le_one_add_pow_of_le (norm_nonneg c) (show 1 ≤ 6 by omega)
  have hab : |A * ‖c‖ ^ 4 + B * ‖c‖ ^ 2 + C| ≤ |A| * ‖c‖ ^ 4 + |B| * ‖c‖ ^ 2 + |C| := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)
    simp [abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg c) _)]
  rw [Real.norm_eq_abs, abs_mul]
  calc
    |inner ℝ q c| * |A * ‖c‖ ^ 4 + B * ‖c‖ ^ 2 + C|
        ≤ (‖q‖ * ‖c‖) * (|A| * ‖c‖ ^ 4 + |B| * ‖c‖ ^ 2 + |C|) :=
      mul_le_mul (abs_real_inner_le_norm q c) hab (abs_nonneg _) (by positivity)
    _ = ‖q‖ * (|A| * ‖c‖ ^ 5 + |B| * ‖c‖ ^ 3 + |C| * ‖c‖) := by ring
    _ ≤ ‖q‖ * (|A| * (1 + ‖c‖ ^ 6) + |B| * (1 + ‖c‖ ^ 6) + |C| * (1 + ‖c‖ ^ 6)) := by gcongr
    _ = ‖q‖ * (|A| + |B| + |C|) * (1 + ‖c‖ ^ (2 * 3)) := by ring

private lemma integrable_liReferenceDistribution {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (nHat THat : ℝ) (uHat qHat : EuclideanSpace ℝ (Fin 3)) :
    Integrable (liReferenceDistribution m nHat THat T uHat qHat) := by
  have hsp : liReferenceDistribution m nHat THat T uHat qHat =
      fun ξ ↦ (m * nHat * (1 - 3 / 2 * ((THat - T) / T)) * unitMaxwellian m T uHat ξ +
          (m * nHat * ((THat - T) / T) * (m / (2 * T))) *
            (‖ξ - uHat‖ ^ 2 * unitMaxwellian m T uHat ξ)) +
        (m * nHat * (2 * m / (5 * nHat * T ^ 2))) *
          (unitMaxwellian m T uHat ξ *
            (inner ℝ qHat (ξ - uHat) * (m / (2 * T) * ‖ξ - uHat‖ ^ 2 - 5 / 2))) := by
    funext ξ; exact liReferenceDistribution_split m nHat THat T uHat qHat ξ
  have h1 := (integrable_unitMaxwellian hm hT uHat).const_mul
    (m * nHat * (1 - 3 / 2 * ((THat - T) / T)))
  have h2 := (integrable_norm_sq_sub_unitMaxwellian hm hT uHat).const_mul
    (m * nHat * ((THat - T) / T) * (m / (2 * T)))
  have h3 : Integrable (fun ξ ↦ unitMaxwellian m T uHat ξ *
      (inner ℝ qHat (ξ - uHat) * (m / (2 * T) * ‖ξ - uHat‖ ^ 2 - 5 / 2))) := by
    simpa [sub_eq_add_neg] using
      integrable_unitMaxwellian_inner_poly_scalar hm hT uHat qHat 0 (m / (2 * T)) (-(5 / 2))
  rw [hsp]
  exact (h1.add h2).add (h3.const_mul _)

/-- Mass moment of the Li reference distribution equals `m * nHat`:
`∫ ξ, liReferenceDistribution m nHat THat T uHat qHat ξ = m * nHat`. -/
theorem integral_liReferenceDistribution_mass {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (nHat THat : ℝ) (uHat qHat : EuclideanSpace ℝ (Fin 3)) :
    ∫ ξ, liReferenceDistribution m nHat THat T uHat qHat ξ = m * nHat := by
  simp_rw [liReferenceDistribution_split]
  have h1 := (integrable_unitMaxwellian hm hT uHat).const_mul
    (m * nHat * (1 - 3 / 2 * ((THat - T) / T)))
  have h2 := (integrable_norm_sq_sub_unitMaxwellian hm hT uHat).const_mul
    (m * nHat * ((THat - T) / T) * (m / (2 * T)))
  have h3 : Integrable (fun ξ ↦ unitMaxwellian m T uHat ξ *
      (inner ℝ qHat (ξ - uHat) * (m / (2 * T) * ‖ξ - uHat‖ ^ 2 - 5 / 2))) := by
    simpa [sub_eq_add_neg] using
      integrable_unitMaxwellian_inner_poly_scalar hm hT uHat qHat 0 (m / (2 * T)) (-(5 / 2))
  have h3_zero : ∫ ξ, unitMaxwellian m T uHat ξ *
      (inner ℝ qHat (ξ - uHat) * (m / (2 * T) * ‖ξ - uHat‖ ^ 2 - 5 / 2)) = 0 := by
    change ∫ ξ, unitMaxwellian m T uHat ξ •
        (inner ℝ qHat (ξ - uHat) * (m / (2 * T) * ‖ξ - uHat‖ ^ 2 - 5 / 2)) = 0
    exact integral_unitMaxwellian_odd_sub hm hT uHat
      (fun c ↦ inner ℝ qHat c * (m / (2 * T) * ‖c‖ ^ 2 - 5 / 2))
      (fun c ↦ by simp [inner_neg_right, norm_neg])
  rw [integral_add_three h1 h2 (h3.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_unitMaxwellian hm hT uHat, integral_norm_sq_sub_unitMaxwellian hm hT uHat,
    h3_zero, mul_zero, add_zero]
  have hmne : m ≠ 0 := hm.ne'
  have hTne : T ≠ 0 := hT.ne'
  field_simp; ring

private lemma liReferenceDistribution_smul_sub_split (m nHat THat T : ℝ)
    (uHat qHat ξ : EuclideanSpace ℝ (Fin 3)) :
    liReferenceDistribution m nHat THat T uHat qHat ξ • (ξ - uHat) =
      (m * nHat * (1 - 3 / 2 * ((THat - T) / T))) •
          (unitMaxwellian m T uHat ξ • (ξ - uHat)) +
        (m * nHat * ((THat - T) / T) * (m / (2 * T))) •
          ((‖ξ - uHat‖ ^ 2 * unitMaxwellian m T uHat ξ) • (ξ - uHat)) +
        (unitMaxwellian m T uHat ξ * (inner ℝ qHat (ξ - uHat) *
          (0 * ‖ξ - uHat‖ ^ 4 + (m * nHat * (2 * m / (5 * nHat * T ^ 2)) * (m / (2 * T))) *
            ‖ξ - uHat‖ ^ 2 +
            (m * nHat * (2 * m / (5 * nHat * T ^ 2)) * (-(5 / 2)))))) • (ξ - uHat) := by
  rw [liReferenceDistribution_split]
  simp only [smul_smul]
  simp only [← add_smul]
  congr 1; ring

private lemma integrable_liReferenceDistribution_smul_sub {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (nHat THat : ℝ) (uHat qHat : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun ξ ↦ liReferenceDistribution m nHat THat T uHat qHat ξ • (ξ - uHat)) := by
  have h_lin : Integrable (fun ξ ↦ unitMaxwellian m T uHat ξ • (ξ - uHat)) := by
    have heq : (fun ξ ↦ unitMaxwellian m T uHat ξ • (ξ - uHat)) =
        fun ξ ↦ unitMaxwellian m T uHat ξ • ξ - unitMaxwellian m T uHat ξ • uHat := by
      funext ξ; simp [smul_sub]
    rw [heq]; exact (integrable_vec_unitMaxwellian hm hT uHat).sub
      ((integrable_unitMaxwellian hm hT uHat).smul_const uHat)
  have h1 := integrable_const_smul (m * nHat * (1 - 3 / 2 * ((THat - T) / T))) h_lin
  have h2 := integrable_const_smul (m * nHat * ((THat - T) / T) * (m / (2 * T)))
    (integrable_smul_norm_sq_sub_unitMaxwellian hm hT uHat)
  have h3 := integrable_unitMaxwellian_inner_poly_smul_sub hm hT uHat qHat
    0 (m * nHat * (2 * m / (5 * nHat * T ^ 2)) * (m / (2 * T)))
    (m * nHat * (2 * m / (5 * nHat * T ^ 2)) * (-(5 / 2)))
  have hsp : (fun ξ ↦ liReferenceDistribution m nHat THat T uHat qHat ξ • (ξ - uHat)) =
      fun ξ ↦ ((m * nHat * (1 - 3 / 2 * ((THat - T) / T))) •
          (unitMaxwellian m T uHat ξ • (ξ - uHat)) +
        (m * nHat * ((THat - T) / T) * (m / (2 * T))) •
          ((‖ξ - uHat‖ ^ 2 * unitMaxwellian m T uHat ξ) • (ξ - uHat))) +
        (unitMaxwellian m T uHat ξ * (inner ℝ qHat (ξ - uHat) *
          (0 * ‖ξ - uHat‖ ^ 4 + (m * nHat * (2 * m / (5 * nHat * T ^ 2)) * (m / (2 * T))) *
            ‖ξ - uHat‖ ^ 2 +
            (m * nHat * (2 * m / (5 * nHat * T ^ 2)) * (-(5 / 2)))))) • (ξ - uHat) :=
    funext fun ξ ↦ liReferenceDistribution_smul_sub_split m nHat THat T uHat qHat ξ
  rw [hsp]
  exact (h1.add h2).add h3

/-- Momentum moment of the Li reference distribution equals `(m * nHat) • uHat`:
`∫ ξ, liReferenceDistribution m nHat THat T uHat qHat ξ • ξ = (m * nHat) • uHat`. -/
theorem integral_liReferenceDistribution_momentum {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    (nHat THat : ℝ) (uHat qHat : EuclideanSpace ℝ (Fin 3)) :
    ∫ ξ, liReferenceDistribution m nHat THat T uHat qHat ξ • ξ = (m * nHat) • uHat := by
  set g := liReferenceDistribution m nHat THat T uHat qHat
  have hmne : m ≠ 0 := hm.ne'
  have hTne : T ≠ 0 := hT.ne'
  have h_lin : Integrable (fun ξ ↦ unitMaxwellian m T uHat ξ • (ξ - uHat)) := by
    have heq : (fun ξ ↦ unitMaxwellian m T uHat ξ • (ξ - uHat)) =
        fun ξ ↦ unitMaxwellian m T uHat ξ • ξ - unitMaxwellian m T uHat ξ • uHat := by
      funext ξ; simp [smul_sub]
    rw [heq]; exact (integrable_vec_unitMaxwellian hm hT uHat).sub
      ((integrable_unitMaxwellian hm hT uHat).smul_const uHat)
  have h_lin_int : ∫ ξ, unitMaxwellian m T uHat ξ • (ξ - uHat) = 0 := by
    have heq : (fun ξ ↦ unitMaxwellian m T uHat ξ • (ξ - uHat)) =
        fun ξ ↦ unitMaxwellian m T uHat ξ • ξ - unitMaxwellian m T uHat ξ • uHat := by
      funext ξ; simp [smul_sub]
    rw [heq, integral_sub (integrable_vec_unitMaxwellian hm hT uHat)
        ((integrable_unitMaxwellian hm hT uHat).smul_const uHat),
      integral_vec_unitMaxwellian hm hT uHat, integral_smul_const,
      integral_unitMaxwellian hm hT uHat, one_smul, sub_self]
  have h_c_zero : ∫ ξ, g ξ • (ξ - uHat) = 0 := by
    simp_rw [show g = liReferenceDistribution m nHat THat T uHat qHat from rfl,
      liReferenceDistribution_smul_sub_split]
    have h1 := integrable_const_smul (m * nHat * (1 - 3 / 2 * ((THat - T) / T))) h_lin
    have h2 := integrable_const_smul (m * nHat * ((THat - T) / T) * (m / (2 * T)))
      (integrable_smul_norm_sq_sub_unitMaxwellian hm hT uHat)
    have h3 := integrable_unitMaxwellian_inner_poly_smul_sub hm hT uHat qHat
      0 (m * nHat * (2 * m / (5 * nHat * T ^ 2)) * (m / (2 * T)))
      (m * nHat * (2 * m / (5 * nHat * T ^ 2)) * (-(5 / 2)))
    rw [integral_add_three h1 h2 h3, integral_smul, h_lin_int, smul_zero,
      integral_smul, integral_smul_norm_sq_sub_unitMaxwellian hm hT uHat, smul_zero, zero_add,
      integral_unitMaxwellian_inner_poly_smul_sub hm hT uHat qHat]
    have hcoeff : 35 * 0 * (T / m) ^ 3 +
        5 * (m * nHat * (2 * m / (5 * nHat * T ^ 2)) * (m / (2 * T))) * (T / m) ^ 2 +
        m * nHat * (2 * m / (5 * nHat * T ^ 2)) * -(5 / 2) * (T / m) = 0 := by
      by_cases hn : nHat = 0
      · simp [hn]
      · field_simp; ring
    rw [hcoeff, zero_smul, add_zero]
  have hg_int : Integrable g := integrable_liReferenceDistribution hm hT nHat THat uHat qHat
  have hadd_u : (fun ξ ↦ g ξ • ξ) = fun ξ ↦ g ξ • (ξ - uHat) + g ξ • uHat := by
    funext ξ; simp [smul_sub]
  rw [hadd_u, integral_add (integrable_liReferenceDistribution_smul_sub hm hT nHat THat uHat qHat)
      (hg_int.smul_const uHat),
    h_c_zero, zero_add, integral_smul_const,
    integral_liReferenceDistribution_mass hm hT nHat THat uHat qHat]

/-- Centered energy moment of the Li reference distribution equals `(3 / 2) * nHat * THat`:
`∫ ξ, (1 / 2) * ‖ξ - uHat‖^2 * g ξ = (3 / 2) * nHat * THat`. -/
theorem integral_liReferenceDistribution_energy {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    {nHat : ℝ} (hnHat : nHat ≠ 0) (THat : ℝ) (uHat qHat : EuclideanSpace ℝ (Fin 3)) :
    ∫ ξ, (1 / 2) * ‖ξ - uHat‖ ^ 2 *
        liReferenceDistribution m nHat THat T uHat qHat ξ = (3 / 2) * nHat * THat := by
  have hmne : m ≠ 0 := hm.ne'
  have hTne : T ≠ 0 := hT.ne'
  set A : ℝ := 1 / 2 * (m * nHat * (2 * m / (5 * nHat * T ^ 2))) * (m / (2 * T))
  set B : ℝ := 1 / 2 * (m * nHat * (2 * m / (5 * nHat * T ^ 2))) * (-(5 / 2))
  have hsplit : (fun ξ ↦ (1 / 2 : ℝ) * ‖ξ - uHat‖ ^ 2 *
        liReferenceDistribution m nHat THat T uHat qHat ξ) =
      fun ξ ↦ (1 / 2 * (m * nHat * (1 - 3 / 2 * ((THat - T) / T)))) *
          (‖ξ - uHat‖ ^ 2 * unitMaxwellian m T uHat ξ) +
        (1 / 2 * (m * nHat * ((THat - T) / T) * (m / (2 * T)))) *
          (‖ξ - uHat‖ ^ 4 * unitMaxwellian m T uHat ξ) +
        unitMaxwellian m T uHat ξ *
          (inner ℝ qHat (ξ - uHat) * (A * ‖ξ - uHat‖ ^ 4 + B * ‖ξ - uHat‖ ^ 2 + 0)) := by
    funext ξ; rw [liReferenceDistribution_split]; dsimp [A, B]; ring
  have h2 := (integrable_norm_sq_sub_unitMaxwellian hm hT uHat).const_mul
    (1 / 2 * (m * nHat * (1 - 3 / 2 * ((THat - T) / T))))
  have h4 : Integrable (fun ξ ↦ (1 / 2 * (m * nHat * ((THat - T) / T) * (m / (2 * T)))) *
      (‖ξ - uHat‖ ^ 4 * unitMaxwellian m T uHat ξ)) := by
    have heq : (fun ξ ↦ ‖ξ - uHat‖ ^ 4 * unitMaxwellian m T uHat ξ) =
        fun ξ ↦ unitMaxwellian m T uHat ξ • ‖ξ - uHat‖ ^ 4 := by funext ξ; simp [mul_comm]
    refine Integrable.const_mul ?_ _
    rw [heq]
    exact integrable_unitMaxwellian_smul_of_norm_bound hm hT uHat (fun c ↦ ‖c‖ ^ 4) 1 2
      (fun c ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg c) 4), one_mul]
        exact le_add_of_nonneg_left zero_le_one)
      (by fun_prop)
  have hodd_int := integrable_unitMaxwellian_inner_poly_scalar hm hT uHat qHat A B 0
  have hodd_zero : ∫ ξ, unitMaxwellian m T uHat ξ *
      (inner ℝ qHat (ξ - uHat) * (A * ‖ξ - uHat‖ ^ 4 + B * ‖ξ - uHat‖ ^ 2 + 0)) = 0 := by
    change ∫ ξ, unitMaxwellian m T uHat ξ •
        (inner ℝ qHat (ξ - uHat) * (A * ‖ξ - uHat‖ ^ 4 + B * ‖ξ - uHat‖ ^ 2 + 0)) = 0
    exact integral_unitMaxwellian_odd_sub hm hT uHat
      (fun c ↦ inner ℝ qHat c * (A * ‖c‖ ^ 4 + B * ‖c‖ ^ 2 + 0))
      (fun c ↦ by simp [inner_neg_right, norm_neg])
  rw [hsplit, integral_add_three h2 h4 hodd_int,
    integral_const_mul, integral_const_mul,
    integral_norm_sq_sub_unitMaxwellian hm hT uHat,
    integral_unitMaxwellian_norm_pow_four hm hT uHat, hodd_zero, add_zero]
  field_simp; ring

/-- Total energy moment of the Li reference distribution equals
`(3 / 2) * nHat * THat + (1 / 2) * (m * nHat) * ‖uHat‖^2`:
`∫ ξ, (1 / 2) * ‖ξ‖^2 * g ξ = (3 / 2) * nHat * THat + (1 / 2) * (m * nHat) * ‖uHat‖^2`. -/
theorem integral_liReferenceDistribution_totalEnergy {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    {nHat : ℝ} (hnHat : nHat ≠ 0) (THat : ℝ) (uHat qHat : EuclideanSpace ℝ (Fin 3)) :
    ∫ ξ, (1 / 2) * ‖ξ‖ ^ 2 *
        liReferenceDistribution m nHat THat T uHat qHat ξ =
      (3 / 2) * nHat * THat + (1 / 2) * (m * nHat) * ‖uHat‖ ^ 2 := by
  set g := liReferenceDistribution m nHat THat T uHat qHat
  have hsplit : (fun ξ ↦ (1 / 2 : ℝ) * ‖ξ‖ ^ 2 * g ξ) =
      fun ξ ↦ (1 / 2 : ℝ) * ‖ξ - uHat‖ ^ 2 * g ξ + inner ℝ uHat (g ξ • (ξ - uHat)) +
        (1 / 2 : ℝ) * ‖uHat‖ ^ 2 * g ξ := by
    funext ξ
    have hnorm : ‖ξ‖ ^ 2 = ‖ξ - uHat‖ ^ 2 + 2 * inner ℝ uHat (ξ - uHat) + ‖uHat‖ ^ 2 := by
      have hadd : ξ = (ξ - uHat) + uHat := by abel
      conv_lhs => rw [hadd, norm_add_sq_real, real_inner_comm]
    rw [hnorm, real_inner_smul_right]; ring
  have hg_int : Integrable g := integrable_liReferenceDistribution hm hT nHat THat uHat qHat
  have hpc := integrable_liReferenceDistribution_smul_sub hm hT nHat THat uHat qHat
  have hgu_int : Integrable (fun ξ ↦ g ξ • ξ) := by
    have heq : (fun ξ ↦ g ξ • ξ) = fun ξ ↦ g ξ • (ξ - uHat) + g ξ • uHat := by
      funext ξ; simp [smul_sub]
    rw [heq]; exact hpc.add (hg_int.smul_const uHat)
  have hpc_zero : ∫ ξ, g ξ • (ξ - uHat) = 0 := by
    have heq : (fun ξ ↦ g ξ • (ξ - uHat)) = fun ξ ↦ g ξ • ξ - g ξ • uHat := by
      funext ξ; simp [smul_sub]
    rw [heq, integral_sub hgu_int (hg_int.smul_const uHat),
      integral_liReferenceDistribution_momentum hm hT nHat THat uHat qHat,
      integral_smul_const, integral_liReferenceDistribution_mass hm hT nHat THat uHat qHat,
      sub_self]
  have hint_E : Integrable (fun ξ ↦ (1 / 2 : ℝ) * ‖ξ - uHat‖ ^ 2 * g ξ) := by
    set A : ℝ := 1 / 2 * (m * nHat * (2 * m / (5 * nHat * T ^ 2))) * (m / (2 * T))
    set B : ℝ := 1 / 2 * (m * nHat * (2 * m / (5 * nHat * T ^ 2))) * (-(5 / 2))
    have hsp : (fun ξ ↦ (1 / 2 : ℝ) * ‖ξ - uHat‖ ^ 2 * g ξ) =
        fun ξ ↦ ((1 / 2 * (m * nHat * (1 - 3 / 2 * ((THat - T) / T)))) *
            (‖ξ - uHat‖ ^ 2 * unitMaxwellian m T uHat ξ) +
          (1 / 2 * (m * nHat * ((THat - T) / T) * (m / (2 * T)))) *
            (‖ξ - uHat‖ ^ 4 * unitMaxwellian m T uHat ξ)) +
          unitMaxwellian m T uHat ξ *
            (inner ℝ qHat (ξ - uHat) * (A * ‖ξ - uHat‖ ^ 4 + B * ‖ξ - uHat‖ ^ 2 + 0)) := by
      funext ξ; simp only [g, liReferenceDistribution_split]; dsimp [A, B]; ring
    have h4 : Integrable (fun ξ ↦ ‖ξ - uHat‖ ^ 4 * unitMaxwellian m T uHat ξ) := by
      have heq : (fun ξ ↦ ‖ξ - uHat‖ ^ 4 * unitMaxwellian m T uHat ξ) =
          fun ξ ↦ unitMaxwellian m T uHat ξ • ‖ξ - uHat‖ ^ 4 := by funext ξ; simp [mul_comm]
      rw [heq]
      exact integrable_unitMaxwellian_smul_of_norm_bound hm hT uHat (fun c ↦ ‖c‖ ^ 4) 1 2
        (fun c ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg c) 4), one_mul]
          exact le_add_of_nonneg_left zero_le_one)
        (by fun_prop)
    rw [hsp]
    exact (((integrable_norm_sq_sub_unitMaxwellian hm hT uHat).const_mul _).add
      (h4.const_mul _)).add (integrable_unitMaxwellian_inner_poly_scalar hm hT uHat qHat A B 0)
  rw [hsplit, integral_add_three hint_E (hpc.const_inner uHat) (hg_int.const_mul _),
    integral_inner hpc, hpc_zero, inner_zero_right, add_zero, integral_const_mul,
    integral_liReferenceDistribution_energy hm hT hnHat THat uHat qHat,
    integral_liReferenceDistribution_mass hm hT nHat THat uHat qHat]
  ring

/-- Centered heat-flux moment of the Li reference distribution equals `qHat`:
`∫ ξ, ((1 / 2) * ‖ξ - uHat‖^2 * g ξ) • (ξ - uHat) = qHat`. -/
theorem integral_liReferenceDistribution_heatFlux {m T : ℝ} (hm : 0 < m) (hT : 0 < T)
    {nHat : ℝ} (hnHat : nHat ≠ 0) (THat : ℝ) (uHat qHat : EuclideanSpace ℝ (Fin 3)) :
    ∫ ξ, ((1 / 2) * ‖ξ - uHat‖ ^ 2 *
        liReferenceDistribution m nHat THat T uHat qHat ξ) • (ξ - uHat) = qHat := by
  have hmne : m ≠ 0 := hm.ne'
  have hTne : T ≠ 0 := hT.ne'
  set K : ℝ := 1 / 2 * (m * nHat * (2 * m / (5 * nHat * T ^ 2)))
  set c₂ : ℝ := 1 / 2 * (m * nHat * ((THat - T) / T) * (m / (2 * T)))
  have hsplit : (fun ξ ↦ ((1 / 2 : ℝ) * ‖ξ - uHat‖ ^ 2 *
        liReferenceDistribution m nHat THat T uHat qHat ξ) • (ξ - uHat)) =
      fun ξ ↦
        (1 / 2 * (m * nHat * (1 - 3 / 2 * ((THat - T) / T)))) •
            ((‖ξ - uHat‖ ^ 2 * unitMaxwellian m T uHat ξ) • (ξ - uHat)) +
        unitMaxwellian m T uHat ξ • (c₂ • (‖ξ - uHat‖ ^ 4 • (ξ - uHat))) +
        (unitMaxwellian m T uHat ξ * (inner ℝ qHat (ξ - uHat) *
          ((K * (m / (2 * T))) * ‖ξ - uHat‖ ^ 4 + (K * (-(5 / 2))) * ‖ξ - uHat‖ ^ 2 + 0))) •
          (ξ - uHat) := by
    funext ξ; rw [liReferenceDistribution_split]
    simp only [smul_smul, add_zero]
    rw [← add_smul, ← add_smul]; congr 1; dsimp [K, c₂]; field_simp; ring
  have h_even1 := integrable_const_smul (1 / 2 * (m * nHat * (1 - 3 / 2 * ((THat - T) / T))))
    (integrable_smul_norm_sq_sub_unitMaxwellian hm hT uHat)
  have h_even2_int : Integrable (fun ξ ↦ unitMaxwellian m T uHat ξ •
      (c₂ • (‖ξ - uHat‖ ^ 4 • (ξ - uHat)))) := by
    refine integrable_unitMaxwellian_smul_of_norm_bound hm hT uHat
      (fun c ↦ c₂ • (‖c‖ ^ 4 • c)) |c₂| 3 (fun c ↦ ?_) (by fun_prop)
    have h5 := pow_le_one_add_pow_of_le (norm_nonneg c) (show 5 ≤ 6 by omega)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (norm_nonneg c) 4)]
    calc
      |c₂| * (‖c‖ ^ 4 * ‖c‖) = |c₂| * ‖c‖ ^ 5 := by ring
      _ ≤ |c₂| * (1 + ‖c‖ ^ (2 * 3)) := mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
  have h_even2_zero : ∫ ξ, unitMaxwellian m T uHat ξ •
      (c₂ • (‖ξ - uHat‖ ^ 4 • (ξ - uHat))) = 0 :=
    integral_unitMaxwellian_odd_sub hm hT uHat (fun c ↦ c₂ • (‖c‖ ^ 4 • c))
      (fun c ↦ by simp [norm_neg, smul_neg])
  have h_poly := integrable_unitMaxwellian_inner_poly_smul_sub hm hT uHat qHat
    (K * (m / (2 * T))) (K * (-(5 / 2))) 0
  rw [hsplit, integral_add_three h_even1 h_even2_int h_poly,
    integral_smul, integral_smul_norm_sq_sub_unitMaxwellian hm hT uHat, smul_zero, h_even2_zero,
    zero_add, zero_add, integral_unitMaxwellian_inner_poly_smul_sub hm hT uHat qHat]
  have hcoeff : 35 * (K * (m / (2 * T))) * (T / m) ^ 3 +
      5 * (K * (-(5 / 2))) * (T / m) ^ 2 + 0 * (T / m) = 1 := by
    dsimp [K]; field_simp; ring
  rw [hcoeff, one_smul]

end

end

end Papers.arxiv_2610_04880
