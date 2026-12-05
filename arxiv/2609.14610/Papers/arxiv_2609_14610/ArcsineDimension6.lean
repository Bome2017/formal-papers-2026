module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cedric Phillips, "Two short proofs of
   incompatibility for correlation matrices", arXiv:2609.14610,
   https://arxiv.org/abs/2609.14610. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Elliptope.ExtremePoints
public import Papers.arxiv_2609_14610.Reduction
public import TauCeti.Probability.Distributions.Arcsine.Geometry

import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Exact Dimensional Threshold `d ≤ 5` for Standardized Arcsine Correlation Matrices

This module formalizes Section 4 of Cedric Phillips,
*Two short proofs of incompatibility for correlation matrices* (`arXiv:2609.14610`):

1. **Standardized arcsine law (`stdArcsineMeasure`)**: Rescaling
   `TauCeti.Probability.arcsineMeasure` (`Beta(1/2, 1/2)` on `[0, 1]`) via `t ↦ √2 * (2 * t - 1)`
   produces the standardized arcsine law on `[-√2, √2]`, coinciding with the distribution of
   `√2 * cos Θ` for `Θ` Haar-uniform on `AddCircle (2 * π)` and with `√2 * ⟪v, U⟫` for `U`
   uniform on the planar unit sphere `S^1 ⊂ ℝ^2`, with mean `0`, variance `1`, and fourth moment
   `3 / 2`.
2. **Icosahedral six-vector quartic cubature (`\eqref{eq:icos}`)**: Choosing one vertex from each
   antipodal pair of a regular icosahedron (`u_0, ..., u_5` in `ℝ^3` with golden ratio
   `φ = (1 + √5) / 2`) and normalizing to unit length `a_j = u_j / |u_j|` yields
   `∑ j : Fin 6, ⟪a_j, x⟫ ^ 4 = (6 / 5) * |x| ^ 4`.
3. **Six-dimensional counterexample and necessity of `d ≤ 5` (`\label{thm:arcsine}`, `⇒`)**: The
   `6 × 6` Gram matrix `icosahedronCounterexampleMatrix = A * Aᵀ` belongs to
   `Matrix.elliptope 6 \ corrMatricesOfMarginal 6 stdArcsineMeasure` because any latent factor `V`
   in `ℝ^3` would satisfy `𝔼[|V|^4] = 15 / 2` alongside `𝔼[|V|^4] ≥ (𝔼[|V|^2])^2 = 9`. By
   block-identity padding, `S_d^F ≠ P_d` for all `d ≥ 6`, hence
   `S_d^F = P_d → d ≤ 5`.
4. **Planar sphere realization and sufficiency of `d ≤ 5` (`\label{thm:arcsine}`, `⇐`)**: Every
   extreme point `R ∈ Matrix.elliptopeExtremePoints d` for `d ≤ 5` has rank `k ≤ 2`
   (`k * (k + 1) / 2 ≤ d ≤ 5`), hence `R = A * Aᵀ` for a unit-row matrix
   `A ∈ Matrix.unitRowMatrices d 2`. Taking `V = √2 • U` for `U` uniform on `S^1 ⊂ ℝ^2` gives
   `R ∈ corrMatricesOfMarginal d stdArcsineMeasure`; convexity of `S_d^F` and Krein–Milman
   (`Matrix.eq_elliptope_iff_elliptopeExtremePoints_subset`) yield `S_d^F = P_d ↔ d ≤ 5`.

## Main declarations

* `Papers.arxiv_2609_14610.stdArcsineMeasure`,
  `Papers.arxiv_2609_14610.map_sqrt_two_cos_haarAddCircle_eq_stdArcsineMeasure`,
  `Papers.arxiv_2609_14610.isStandardizedLaw_stdArcsineMeasure`,
  `Papers.arxiv_2609_14610.integral_pow_four_stdArcsineMeasure`: standardized arcsine law,
  circular cosine representation, standardization, and fourth moment `3 / 2`.
* `Papers.arxiv_2609_14610.goldenRatio`,
  `Papers.arxiv_2609_14610.icosahedronVecs`,
  `Papers.arxiv_2609_14610.icosahedronUnitVecs`,
  `Papers.arxiv_2609_14610.icosahedron_cubature_identity`: icosahedral unit vectors and
  quartic cubature identity (`\eqref{eq:icos}`).
* `Papers.arxiv_2609_14610.icosahedronFactorMatrix`,
  `Papers.arxiv_2609_14610.icosahedronCounterexampleMatrix`,
  `Papers.arxiv_2609_14610.icosahedronCounterexampleMatrix_mem_elliptope`,
  `Papers.arxiv_2609_14610.icosahedronCounterexampleMatrix_notMem_corrMatricesOfMarginal`:
  explicit `6 × 6` correlation matrix outside `S_6^F`.
* `Papers.arxiv_2609_14610.corrMatricesOfMarginal_stdArcsineMeasure_ne_elliptope_of_six_le`,
  `Papers.arxiv_2609_14610.le_five_of_corrMatricesOfMarginal_stdArcsineMeasure_eq_elliptope`,
  `Papers.arxiv_2609_14610.corrMatricesOfMarginal_stdArcsineMeasure_eq_elliptope_of_le_five`,
  `Papers.arxiv_2609_14610.corrMatricesOfMarginal_stdArcsineMeasure_eq_elliptope_iff`:
  complete characterization `S_d^F = P_d ↔ d ≤ 5` (Theorem 4.1).

## Source correspondence

* Section 4, standardized arcsine law:
  `stdArcsineMeasure`, `map_sqrt_two_cos_haarAddCircle_eq_stdArcsineMeasure`,
  `isStandardizedLaw_stdArcsineMeasure`, `integral_pow_four_stdArcsineMeasure`.
* Section 4, `\eqref{eq:icos}`:
  `goldenRatio`, `icosahedronVecs`, `icosahedronUnitVecs`, `icosahedron_cubature_identity`.
* Section 4, `\label{thm:arcsine}`:
  `icosahedronCounterexampleMatrix_mem_elliptope`,
  `icosahedronCounterexampleMatrix_notMem_corrMatricesOfMarginal`,
  `corrMatricesOfMarginal_stdArcsineMeasure_ne_elliptope_of_six_le`,
  `le_five_of_corrMatricesOfMarginal_stdArcsineMeasure_eq_elliptope`,
  `corrMatricesOfMarginal_stdArcsineMeasure_eq_elliptope_of_le_five`,
  `corrMatricesOfMarginal_stdArcsineMeasure_eq_elliptope_iff`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real AddCircle
open scoped BigOperators ENNReal NNReal InnerProductSpace Matrix MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2609_14610

/-! ### 1. Standardized arcsine distribution and moments -/

section StandardizedArcsine

/-- The standardized arcsine law `F`, obtained by pushing `TauCeti.Probability.arcsineMeasure`
(`Beta(1/2, 1/2)`) forward along `t ↦ √2 * (2 * t - 1)`. -/
def stdArcsineMeasure : Measure ℝ :=
  TauCeti.Probability.arcsineMeasure.map (fun t : ℝ ↦ Real.sqrt 2 * (2 * t - 1))

/-- Definitional equation for `stdArcsineMeasure`. -/
theorem stdArcsineMeasure_def :
    stdArcsineMeasure =
      TauCeti.Probability.arcsineMeasure.map (fun t : ℝ ↦ Real.sqrt 2 * (2 * t - 1)) :=
  rfl

private lemma measurable_arcsineStdMap : Measurable (fun t : ℝ ↦ Real.sqrt 2 * (2 * t - 1)) := by
  fun_prop

private lemma continuous_arcsineStdMap : Continuous (fun t : ℝ ↦ Real.sqrt 2 * (2 * t - 1)) := by
  fun_prop

instance instIsProbabilityMeasureStdArcsineMeasure : IsProbabilityMeasure stdArcsineMeasure :=
  (Measure.isProbabilityMeasure_map_iff measurable_arcsineStdMap.aemeasurable).mpr inferInstance

/-- The law of `√2 * cos Θ` for `Θ` Haar-uniform on `AddCircle (2 * π)` coincides with
`stdArcsineMeasure`. -/
theorem map_sqrt_two_cos_haarAddCircle_eq_stdArcsineMeasure :
    (@haarAddCircle (2 * π) ⟨two_pi_pos⟩).map
      (fun θ ↦ Real.sqrt 2 * cos_periodic.lift θ) = stdArcsineMeasure := by
  have hcos_cont : Continuous (cos_periodic.lift : AddCircle (2 * π) → ℝ) :=
    Real.Angle.continuous_cos
  have h1 : Measurable (fun θ : AddCircle (2 * π) ↦ (cos_periodic.lift θ + 1) / 2) := by
    have := hcos_cont.measurable
    fun_prop
  rw [stdArcsineMeasure_def, ← TauCeti.Probability.map_add_one_div_two_cos_haarAddCircle,
    Measure.map_map measurable_arcsineStdMap h1]
  congr 1
  ext θ
  simp only [Function.comp_apply]
  ring

private lemma integral_pow_arcsineMeasure_one :
    ∫ x, x ^ 1 ∂TauCeti.Probability.arcsineMeasure = 1 / 2 := by
  simp [TauCeti.Probability.integral_id_arcsineMeasure]

private lemma gamma_half_add_two :
    Real.Gamma (5 / 2) = (3 / 4) * Real.Gamma (1 / 2) := by
  have hg32 : Real.Gamma (3 / 2) = (1 / 2) * Real.Gamma (1 / 2) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num]
    exact Real.Gamma_add_one (by norm_num)
  have h1 : (5 / 2 : ℝ) = 3 / 2 + 1 := by norm_num
  rw [h1, Real.Gamma_add_one (by norm_num), hg32]
  ring

private lemma gamma_half_add_three :
    Real.Gamma (7 / 2) = (15 / 8) * Real.Gamma (1 / 2) := by
  have h1 : (7 / 2 : ℝ) = 5 / 2 + 1 := by norm_num
  rw [h1, Real.Gamma_add_one (by norm_num), gamma_half_add_two]
  ring

private lemma gamma_half_add_four :
    Real.Gamma (9 / 2) = (105 / 16) * Real.Gamma (1 / 2) := by
  have h1 : (9 / 2 : ℝ) = 7 / 2 + 1 := by norm_num
  rw [h1, Real.Gamma_add_one (by norm_num), gamma_half_add_three]
  ring

private lemma integral_pow_arcsineMeasure_two :
    ∫ x, x ^ 2 ∂TauCeti.Probability.arcsineMeasure = 3 / 8 := by
  rw [TauCeti.Probability.integral_pow_arcsineMeasure 2]
  norm_num only [Nat.cast_ofNat]
  rw [Real.Gamma_one, gamma_half_add_two,
    show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  field_simp [(Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne']
  norm_num

private lemma integral_pow_arcsineMeasure_three :
    ∫ x, x ^ 3 ∂TauCeti.Probability.arcsineMeasure = 5 / 16 := by
  rw [TauCeti.Probability.integral_pow_arcsineMeasure 3]
  norm_num only [Nat.cast_ofNat]
  rw [Real.Gamma_one, gamma_half_add_three,
    show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  field_simp [(Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne']
  norm_num

private lemma integral_pow_arcsineMeasure_four :
    ∫ x, x ^ 4 ∂TauCeti.Probability.arcsineMeasure = 35 / 128 := by
  rw [TauCeti.Probability.integral_pow_arcsineMeasure 4]
  norm_num only [Nat.cast_ofNat]
  rw [Real.Gamma_one, gamma_half_add_four,
    show (5 : ℝ) = (4 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  field_simp [(Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne']
  norm_num

/-- `MemLp` of arbitrary finite order `p : ℝ≥0` for `stdArcsineMeasure`
(supported on `[-√2, √2]`). -/
theorem memLp_id_stdArcsineMeasure (p : ℝ≥0) :
    MemLp (id : ℝ → ℝ) p stdArcsineMeasure := by
  rw [stdArcsineMeasure_def, memLp_map_measure_iff aestronglyMeasurable_id
    measurable_arcsineStdMap.aemeasurable]
  refine MemLp.of_bound continuous_arcsineStdMap.aestronglyMeasurable (Real.sqrt 2) ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioo_arcsineMeasure] with t ht
  simp only [Function.comp_apply, id_eq, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg 2)]
  have habs : |2 * t - 1| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  nlinarith [Real.sqrt_nonneg 2]

/-- The standardized arcsine law has mean `0` and variance `1`. -/
theorem isStandardizedLaw_stdArcsineMeasure : IsStandardizedLaw stdArcsineMeasure := by
  have hint0 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) TauCeti.Probability.arcsineMeasure :=
    integrable_const 1
  have hint1 : Integrable (fun t : ℝ ↦ t ^ 1) TauCeti.Probability.arcsineMeasure :=
    TauCeti.Probability.integrable_pow_arcsineMeasure 1
  have hint2 : Integrable (fun t : ℝ ↦ t ^ 2) TauCeti.Probability.arcsineMeasure :=
    TauCeti.Probability.integrable_pow_arcsineMeasure 2
  refine ⟨inferInstance, memLp_id_stdArcsineMeasure 2, ?_, ?_⟩
  · rw [stdArcsineMeasure_def, integral_map measurable_arcsineStdMap.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x) _)]
    have hfun : (fun t : ℝ ↦ Real.sqrt 2 * (2 * t - 1)) =
        fun t ↦ (2 * Real.sqrt 2) * t ^ 1 - Real.sqrt 2 * (1 : ℝ) := by
      ext t
      simp only [pow_one]
      ring
    rw [hfun, integral_sub (hint1.const_mul _) (hint0.const_mul _),
      integral_const_mul, integral_const_mul, integral_pow_arcsineMeasure_one]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  · rw [stdArcsineMeasure_def, integral_map measurable_arcsineStdMap.aemeasurable
      (continuous_pow 2).aestronglyMeasurable]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hfun : (fun t : ℝ ↦ (Real.sqrt 2 * (2 * t - 1)) ^ 2) =
        fun t ↦ 8 * t ^ 2 - 8 * t ^ 1 + 2 * (1 : ℝ) := by
      ext t
      calc (Real.sqrt 2 * (2 * t - 1)) ^ 2
          = (Real.sqrt 2) ^ 2 * (4 * t ^ 2 - 4 * t + 1) := by ring
        _ = 8 * t ^ 2 - 8 * t ^ 1 + 2 * (1 : ℝ) := by
            rw [hsq2]; simp only [pow_one, mul_one]; ring
    have h12 : Integrable (fun t : ℝ ↦ 8 * t ^ 2 - 8 * t ^ 1)
        TauCeti.Probability.arcsineMeasure :=
      (hint2.const_mul 8).sub (hint1.const_mul 8)
    rw [hfun, integral_add h12 (hint0.const_mul 2),
      integral_sub (hint2.const_mul 8) (hint1.const_mul 8),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_pow_arcsineMeasure_two, integral_pow_arcsineMeasure_one]
    simp only [integral_const, probReal_univ, one_smul]
    norm_num

/-- The fourth moment of the standardized arcsine law equals `3 / 2`. -/
theorem integral_pow_four_stdArcsineMeasure :
    ∫ x, x ^ 4 ∂stdArcsineMeasure = 3 / 2 := by
  have hint0 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) TauCeti.Probability.arcsineMeasure :=
    integrable_const 1
  have hint1 : Integrable (fun t : ℝ ↦ t ^ 1) TauCeti.Probability.arcsineMeasure :=
    TauCeti.Probability.integrable_pow_arcsineMeasure 1
  have hint2 : Integrable (fun t : ℝ ↦ t ^ 2) TauCeti.Probability.arcsineMeasure :=
    TauCeti.Probability.integrable_pow_arcsineMeasure 2
  have hint3 : Integrable (fun t : ℝ ↦ t ^ 3) TauCeti.Probability.arcsineMeasure :=
    TauCeti.Probability.integrable_pow_arcsineMeasure 3
  have hint4 : Integrable (fun t : ℝ ↦ t ^ 4) TauCeti.Probability.arcsineMeasure :=
    TauCeti.Probability.integrable_pow_arcsineMeasure 4
  rw [stdArcsineMeasure_def, integral_map measurable_arcsineStdMap.aemeasurable
    (continuous_pow 4).aestronglyMeasurable]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpow4 : (Real.sqrt 2) ^ 4 = 4 := by
    calc (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hsq2]; norm_num
  have hfun : (fun t : ℝ ↦ (Real.sqrt 2 * (2 * t - 1)) ^ 4) =
      fun t ↦ 64 * t ^ 4 - 128 * t ^ 3 + 96 * t ^ 2 - 32 * t ^ 1 + 4 * (1 : ℝ) := by
    ext t
    calc (Real.sqrt 2 * (2 * t - 1)) ^ 4
        = (Real.sqrt 2) ^ 4 * (2 * t - 1) ^ 4 := by ring
      _ = 64 * t ^ 4 - 128 * t ^ 3 + 96 * t ^ 2 - 32 * t ^ 1 + 4 * (1 : ℝ) := by
          rw [hpow4]; simp only [pow_one, mul_one]; ring
  rw [hfun]
  have h12 : Integrable (fun t : ℝ ↦ 64 * t ^ 4 - 128 * t ^ 3)
      TauCeti.Probability.arcsineMeasure :=
    (hint4.const_mul 64).sub (hint3.const_mul 128)
  have h123 : Integrable (fun t : ℝ ↦ 64 * t ^ 4 - 128 * t ^ 3 + 96 * t ^ 2)
      TauCeti.Probability.arcsineMeasure :=
    h12.add (hint2.const_mul 96)
  have h1234 : Integrable (fun t : ℝ ↦ 64 * t ^ 4 - 128 * t ^ 3 + 96 * t ^ 2 - 32 * t ^ 1)
      TauCeti.Probability.arcsineMeasure :=
    h123.sub (hint1.const_mul 32)
  rw [integral_add h1234 (hint0.const_mul 4),
    integral_sub h123 (hint1.const_mul 32),
    integral_add h12 (hint2.const_mul 96),
    integral_sub (hint4.const_mul 64) (hint3.const_mul 128),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul,
    integral_pow_arcsineMeasure_four, integral_pow_arcsineMeasure_three,
    integral_pow_arcsineMeasure_two, integral_pow_arcsineMeasure_one]
  simp only [integral_const, probReal_univ, one_smul]
  norm_num

end StandardizedArcsine

/-! ### 2. Six diagonals of a regular icosahedron and quartic cubature (`\eqref{eq:icos}`) -/

section IcosahedronCubature

/-- The golden ratio `φ = (1 + √5) / 2`. -/
def goldenRatio : ℝ :=
  (1 + Real.sqrt 5) / 2

/-- Definitional equation for `goldenRatio`. -/
theorem goldenRatio_def : goldenRatio = (1 + Real.sqrt 5) / 2 :=
  rfl

theorem goldenRatio_pos : 0 < goldenRatio := by
  have h5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  unfold goldenRatio
  linarith

theorem goldenRatio_sq : goldenRatio ^ 2 = goldenRatio + 1 := by
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold goldenRatio
  linear_combination (1 / 4 : ℝ) * hsq5

/-- Six vectors `u_0, ..., u_5` in `ℝ^3`, choosing one vertex from each pair of opposite vertices
of a regular icosahedron. -/
def icosahedronVecs (j : Fin 6) : Fin 3 → ℝ :=
  match j with
  | 0 => ![0, 1, goldenRatio]
  | 1 => ![0, -1, goldenRatio]
  | 2 => ![goldenRatio, 0, 1]
  | 3 => ![goldenRatio, 0, -1]
  | 4 => ![1, goldenRatio, 0]
  | 5 => ![-1, goldenRatio, 0]

/-- Normalized unit vectors `a_j = u_j / |u_j|` along the six diagonals of a regular
icosahedron. -/
def icosahedronUnitVecs (j : Fin 6) : Fin 3 → ℝ :=
  (1 / Real.sqrt (goldenRatio + 2)) • icosahedronVecs j

/-- Definitional equation for `icosahedronUnitVecs`. -/
theorem icosahedronUnitVecs_def (j : Fin 6) :
    icosahedronUnitVecs j = (1 / Real.sqrt (goldenRatio + 2)) • icosahedronVecs j :=
  rfl

/-- Each unnormalized icosahedral vertex `u_j` has squared norm `φ + 2`. -/
theorem sum_sq_icosahedronVecs (j : Fin 6) :
    ∑ s : Fin 3, (icosahedronVecs j s) ^ 2 = goldenRatio + 2 := by
  fin_cases j <;>
    simp [icosahedronVecs, Fin.sum_univ_three] <;>
    linear_combination goldenRatio_sq

/-- Each normalized icosahedral vector `icosahedronUnitVecs j` is a unit vector in `ℝ^3`. -/
theorem sum_sq_icosahedronUnitVecs (j : Fin 6) :
    ∑ s : Fin 3, (icosahedronUnitVecs j s) ^ 2 = 1 := by
  have hpos : 0 < goldenRatio + 2 := by linarith [goldenRatio_pos]
  have hsq : (Real.sqrt (goldenRatio + 2)) ^ 2 = goldenRatio + 2 := Real.sq_sqrt hpos.le
  simp only [icosahedronUnitVecs, Pi.smul_apply, smul_eq_mul, mul_pow,
    ← Finset.mul_sum, sum_sq_icosahedronVecs]
  rw [div_pow, one_pow, hsq]
  field_simp [hpos.ne']

/-- **Icosahedral quartic cubature identity (`\eqref{eq:icos}`)**:
`∑ j : Fin 6, ⟪a_j, x⟫ ^ 4 = (6 / 5) * |x| ^ 4` for all `x ∈ ℝ^3`. -/
theorem icosahedron_cubature_identity (x : Fin 3 → ℝ) :
    ∑ j : Fin 6, (icosahedronUnitVecs j ⬝ᵥ x) ^ 4 =
      (6 / 5) * (∑ s : Fin 3, x s ^ 2) ^ 2 := by
  have hpos : 0 < goldenRatio + 2 := by linarith [goldenRatio_pos]
  have hsq : (Real.sqrt (goldenRatio + 2)) ^ 2 = goldenRatio + 2 := Real.sq_sqrt hpos.le
  have hphi2 : goldenRatio ^ 2 = goldenRatio + 1 := goldenRatio_sq
  have hphi4 : goldenRatio ^ 4 = 3 * goldenRatio + 2 := by
    linear_combination (goldenRatio ^ 2 + goldenRatio + 2) * hphi2
  have hdenom : (goldenRatio + 2) ^ 2 = 5 * goldenRatio ^ 2 := by
    linear_combination (-4 : ℝ) * hphi2
  have hraw_sum : ∑ j : Fin 6, (icosahedronVecs j ⬝ᵥ x) ^ 4 =
      (6 * goldenRatio ^ 2) * (∑ s : Fin 3, x s ^ 2) ^ 2 := by
    simp [Fin.sum_univ_six, icosahedronVecs, dotProduct, Fin.sum_univ_three]
    ring_nf
    simp only [hphi4, hphi2]
    ring
  have hunit : ∀ j : Fin 6, (icosahedronUnitVecs j ⬝ᵥ x) ^ 4 =
      (1 / (goldenRatio + 2) ^ 2) * (icosahedronVecs j ⬝ᵥ x) ^ 4 := by
    intro j
    have hdot : icosahedronUnitVecs j ⬝ᵥ x =
        (1 / Real.sqrt (goldenRatio + 2)) * (icosahedronVecs j ⬝ᵥ x) := by
      simp [icosahedronUnitVecs, dotProduct, Finset.mul_sum, mul_assoc]
    rw [hdot]
    calc ((1 / Real.sqrt (goldenRatio + 2)) * (icosahedronVecs j ⬝ᵥ x)) ^ 4
        = (1 / ((Real.sqrt (goldenRatio + 2)) ^ 2) ^ 2) * (icosahedronVecs j ⬝ᵥ x) ^ 4 := by
          ring
      _ = (1 / (goldenRatio + 2) ^ 2) * (icosahedronVecs j ⬝ᵥ x) ^ 4 := by rw [hsq]
  simp_rw [hunit, ← Finset.mul_sum, hraw_sum, hdenom]
  have hphi_ne : goldenRatio ≠ 0 := goldenRatio_pos.ne'
  field_simp [hphi_ne]

end IcosahedronCubature

/-! ### 3. Six-dimensional counterexample and necessity of `d ≤ 5` (`\label{thm:arcsine}`, `⇒`) -/

section ArcsineIncompatibility

/-- The `6 × 3` matrix `A` whose rows are the six normalized icosahedral unit vectors. -/
def icosahedronFactorMatrix : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of icosahedronUnitVecs

/-- The `6 × 6` Gram matrix `M = A * Aᵀ` of the six icosahedral unit vectors. -/
def icosahedronCounterexampleMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  icosahedronFactorMatrix * icosahedronFactorMatrixᵀ

/-- Definitional equation for `icosahedronFactorMatrix`. -/
theorem icosahedronFactorMatrix_def :
    icosahedronFactorMatrix = Matrix.of icosahedronUnitVecs :=
  rfl

/-- Definitional equation for `icosahedronCounterexampleMatrix`. -/
theorem icosahedronCounterexampleMatrix_def :
    icosahedronCounterexampleMatrix = icosahedronFactorMatrix * icosahedronFactorMatrixᵀ :=
  rfl

@[simp]
theorem icosahedronFactorMatrix_apply (j : Fin 6) (s : Fin 3) :
    icosahedronFactorMatrix j s = icosahedronUnitVecs j s :=
  rfl

theorem icosahedronFactorMatrix_mem_unitRowMatrices :
    icosahedronFactorMatrix ∈ Matrix.unitRowMatrices 6 3 := by
  rw [Matrix.mem_unitRowMatrices_iff]
  intro j
  exact sum_sq_icosahedronUnitVecs j

/-- `icosahedronCounterexampleMatrix` belongs to the `6`-dimensional elliptope `P_6`. -/
theorem icosahedronCounterexampleMatrix_mem_elliptope :
    icosahedronCounterexampleMatrix ∈ Matrix.elliptope 6 :=
  Matrix.mul_transpose_self_mem_elliptope icosahedronFactorMatrix_mem_unitRowMatrices

/-- The `6 × 3` icosahedral factor matrix has full column rank `3`, so it is a rank decomposition
of `icosahedronCounterexampleMatrix`. -/
theorem icosahedronCounterexampleMatrix_isRankDecomposition :
    icosahedronCounterexampleMatrix.IsRankDecomposition icosahedronFactorMatrix := by
  refine ⟨rfl, ?_⟩
  have hker : LinearMap.ker icosahedronFactorMatrix.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have hdot : ∀ j : Fin 6, icosahedronUnitVecs j ⬝ᵥ v = 0 := fun j ↦ congrFun hv j
    have hcub := icosahedron_cubature_identity v
    simp only [hdot, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at hcub
    have hsum0 : ∑ s : Fin 3, v s ^ 2 = 0 := by
      have hsq0 : (∑ s : Fin 3, v s ^ 2) ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq0
    ext s
    have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (v i)).mp
      hsum0 s (Finset.mem_univ s)
    exact sq_eq_zero_iff.mp hs0
  have hdim := LinearMap.finrank_range_add_finrank_ker icosahedronFactorMatrix.mulVecLin
  rw [hker, finrank_bot, add_zero, Module.finrank_pi] at hdim
  simpa only [Matrix.rank, Fintype.card_fin] using hdim

/-- `icosahedronCounterexampleMatrix` is not achievable with standardized arcsine marginals
(`M ∉ S_6^F`). -/
theorem icosahedronCounterexampleMatrix_notMem_corrMatricesOfMarginal :
    icosahedronCounterexampleMatrix ∉ corrMatricesOfMarginal 6 stdArcsineMeasure := by
  rw [mem_corrMatricesOfMarginal_iff_exists_latentStandardizedFactor
    isStandardizedLaw_stdArcsineMeasure icosahedronCounterexampleMatrix_isRankDecomposition]
  rintro ⟨Ω, _, P, hP, V, hVLp, _, hVCov, hAV⟩
  let S : Ω → ℝ := fun ω ↦ ∑ s : Fin 3, (V ω s) ^ 2
  have hrow_int : ∀ j : Fin 6,
      Integrable (fun ω ↦ ((icosahedronFactorMatrix *ᵥ V ω) j) ^ 4) P := fun j ↦ by
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 4)
        (P.map fun ω ↦ (icosahedronFactorMatrix *ᵥ V ω) j) :=
      (continuous_pow 4).aestronglyMeasurable
    change Integrable ((fun x : ℝ ↦ x ^ 4) ∘ fun ω ↦ (icosahedronFactorMatrix *ᵥ V ω) j) P
    rw [← integrable_map_measure hmeas (hAV j).aemeasurable, (hAV j).map_eq]
    have h4 := memLp_id_stdArcsineMeasure 4
    refine (h4.integrable_norm_rpow (by norm_num) (by norm_num)).congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs]
    calc |x| ^ ((4 : ℝ≥0).toReal) = |x| ^ (4 : ℕ) := Real.rpow_natCast |x| 4
      _ = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [sq_abs]
      _ = x ^ 4 := by ring
  have hSLp : MemLp S 2 P := by
    have h1 : ∀ s : Fin 3, MemLp (fun ω ↦ (V ω s) ^ 2) 2 P := by
      intro s
      have hpow4 : Integrable (fun ω ↦ ((V ω s) ^ 2) ^ 2) P := by
        have hcub_int : Integrable
            (fun ω ↦ ∑ j : Fin 6, ((icosahedronFactorMatrix *ᵥ V ω) j) ^ 4) P :=
          integrable_finsetSum Finset.univ fun j _ ↦ hrow_int j
        have h_eq : (fun ω ↦ ∑ j : Fin 6, ((icosahedronFactorMatrix *ᵥ V ω) j) ^ 4) =
            fun ω ↦ (6 / 5 : ℝ) * (S ω) ^ 2 := by
          ext ω
          simpa only [S, Matrix.mulVec, icosahedronFactorMatrix_apply] using
            icosahedron_cubature_identity (V ω)
        rw [h_eq, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num))] at hcub_int
        refine hcub_int.mono' (((hVLp s).aestronglyMeasurable.pow 2).pow 2) (.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sq_nonneg _) 2)]
        have hle : (V ω s) ^ 2 ≤ S ω :=
          Finset.single_le_sum (fun i _ ↦ sq_nonneg (V ω i)) (Finset.mem_univ s)
        have hsq_le : ((V ω s) ^ 2) ^ 2 ≤ (S ω) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hle 2
        linarith [show ((V ω s) ^ 2) ^ 2 = (V ω s) ^ 4 by ring]
      exact (memLp_two_iff_integrable_sq ((hVLp s).aestronglyMeasurable.pow 2)).mpr hpow4
    exact memLp_finsetSum Finset.univ fun s _ ↦ h1 s
  have hS_mean : ∫ ω, S ω ∂P = 3 := by
    have hInt : ∀ s : Fin 3, Integrable (fun ω ↦ (V ω s) ^ 2) P :=
      fun s ↦ (hSLp.integrable one_le_two).mono' ((hVLp s).aestronglyMeasurable.pow 2)
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (V ω i)) (Finset.mem_univ s))
    simp only [S]
    rw [integral_finsetSum Finset.univ fun s _ ↦ hInt s]
    have hterm : ∀ s : Fin 3, ∫ ω, (V ω s) ^ 2 ∂P = 1 := fun s ↦ by
      have hsq : (∫ ω, (V ω s) ^ 2 ∂P) = ∫ ω, V ω s * V ω s ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ sq _)
      rw [hsq, hVCov s s, Matrix.one_apply_eq]
    simp_rw [hterm]
    norm_num
  have hS_fourth : ∫ ω, (S ω) ^ 2 ∂P = 15 / 2 := by
    have hrow : ∀ j : Fin 6,
        ∫ ω, ((icosahedronFactorMatrix *ᵥ V ω) j) ^ 4 ∂P = 3 / 2 := fun j ↦ by
      have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 4)
          (P.map fun ω ↦ (icosahedronFactorMatrix *ᵥ V ω) j) :=
        (continuous_pow 4).aestronglyMeasurable
      rw [← integral_map (hAV j).aemeasurable hmeas, (hAV j).map_eq,
        integral_pow_four_stdArcsineMeasure]
    have hsum : ∫ ω, ∑ j : Fin 6, ((icosahedronFactorMatrix *ᵥ V ω) j) ^ 4 ∂P = 9 := by
      rw [integral_finsetSum Finset.univ fun j _ ↦ hrow_int j]
      simp_rw [hrow]
      norm_num
    have h_eq : (fun ω ↦ ∑ j : Fin 6, ((icosahedronFactorMatrix *ᵥ V ω) j) ^ 4) =
        fun ω ↦ (6 / 5 : ℝ) * (S ω) ^ 2 := by
      ext ω
      simpa only [S, Matrix.mulVec, icosahedronFactorMatrix_apply] using
        icosahedron_cubature_identity (V ω)
    rw [h_eq, integral_const_mul] at hsum
    linarith
  have hjensen : (∫ ω, S ω ∂P) ^ 2 ≤ ∫ ω, (S ω) ^ 2 ∂P := by
    have hvar : 0 ≤ Var[S; P] := variance_nonneg S P
    rw [variance_eq_sub hSLp] at hvar
    have hsq : (∫ ω, (S ^ 2) ω ∂P) = ∫ ω, (S ω) ^ 2 ∂P := rfl
    rw [hsq] at hvar
    linarith
  rw [hS_mean, hS_fourth] at hjensen
  norm_num at hjensen

/-- Forward direction of **Theorem 4.1**: for every `d ≥ 6`, the set of
`d × d` correlation matrices achievable with standardized arcsine marginals is strictly smaller
than `Matrix.elliptope d`. -/
theorem corrMatricesOfMarginal_stdArcsineMeasure_ne_elliptope_of_six_le {d : ℕ} (hd : 6 ≤ d) :
    corrMatricesOfMarginal d stdArcsineMeasure ≠ Matrix.elliptope d := by
  obtain ⟨R, hR_ell, hR_notMem⟩ := exists_mem_elliptope_diff_corrMatricesOfMarginal_of_le hd
    ⟨icosahedronCounterexampleMatrix_mem_elliptope,
      icosahedronCounterexampleMatrix_notMem_corrMatricesOfMarginal⟩
  intro heq
  exact hR_notMem (heq ▸ hR_ell)

/-- Forward implication of **Theorem 4.1**: if
`corrMatricesOfMarginal d stdArcsineMeasure = Matrix.elliptope d`, then `d ≤ 5`. -/
theorem le_five_of_corrMatricesOfMarginal_stdArcsineMeasure_eq_elliptope {d : ℕ}
    (h : corrMatricesOfMarginal d stdArcsineMeasure = Matrix.elliptope d) :
    d ≤ 5 := by
  by_contra hgt
  exact corrMatricesOfMarginal_stdArcsineMeasure_ne_elliptope_of_six_le (by omega) h

end ArcsineIncompatibility

/-! ### 4. Planar sphere realization and sufficiency of `d ≤ 5` (`\label{thm:arcsine}`, `⇐`) -/

section ArcsineSufficiency

private lemma hasLaw_sqrt_two_inner_uniformSphereMeasure2
    (v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ = 1) :
    HasLaw
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        Real.sqrt 2 * ⟪v, (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ)
      stdArcsineMeasure
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) := by
  have hm : Measurable
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        Real.sqrt 2 * ⟪v, (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ) := by
    fun_prop
  refine ⟨hm.aemeasurable, ?_⟩
  have hcomp :
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        Real.sqrt 2 * ⟪v, (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ) =
      (fun y : ℝ ↦ Real.sqrt 2 * y) ∘
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          ⟪v, (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ) := rfl
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.map_inner_uniformSphereMeasure hd v,
    finrank_euclideanSpace_fin, hv]
  norm_num only [Nat.cast_ofNat]
  rw [← TauCeti.Probability.arcsineMeasure_eq_betaMeasure,
    Measure.map_map (by fun_prop) (by fun_prop), stdArcsineMeasure_def]
  congr 1
  ext x
  simp only [Function.comp_apply]
  ring

private lemma isLatentStandardizedFactor_sqrt_two_unitSphere2 {d : ℕ}
    {A : Matrix (Fin d) (Fin 2) ℝ} (hA : A ∈ Matrix.unitRowMatrices d 2) :
    IsLatentStandardizedFactor stdArcsineMeasure A
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        fun s : Fin 2 ↦ Real.sqrt 2 * (u : EuclideanSpace ℝ (Fin 2)) s)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  have hcoord (s : Fin 2) (u : Metric.sphere (0 : E2) 1) :
      (u : E2) s = ⟪EuclideanSpace.single s (1 : ℝ), (u : E2)⟫_ℝ := by
    simp [EuclideanSpace.inner_single_left]
  refine ⟨fun s ↦ ?_, fun s ↦ ?_, fun s t ↦ ?_, fun j ↦ ?_⟩
  · simp_rw [hcoord s]
    exact ((TauCeti.Probability.memLp_coe_uniformSphereMeasure 2).const_inner
      (EuclideanSpace.single s (1 : ℝ))).const_mul (Real.sqrt 2)
  · simp_rw [hcoord s]
    rw [integral_const_mul,
      integral_inner
        ((TauCeti.Probability.memLp_coe_uniformSphereMeasure 1).integrable le_rfl),
      TauCeti.Probability.integral_coe_uniformSphereMeasure, inner_zero_right, mul_zero]
  · have hfun :
        (fun u : Metric.sphere (0 : E2) 1 ↦
          (Real.sqrt 2 * (u : E2) s) * (Real.sqrt 2 * (u : E2) t)) =
        fun u : Metric.sphere (0 : E2) 1 ↦
          2 * (⟪EuclideanSpace.single s (1 : ℝ), (u : E2)⟫_ℝ *
            ⟪EuclideanSpace.single t (1 : ℝ), (u : E2)⟫_ℝ) := by
      ext u
      rw [hcoord s u, hcoord t u]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc (Real.sqrt 2 * ⟪EuclideanSpace.single s (1 : ℝ), (u : E2)⟫_ℝ) *
            (Real.sqrt 2 * ⟪EuclideanSpace.single t (1 : ℝ), (u : E2)⟫_ℝ)
          = (Real.sqrt 2 * Real.sqrt 2) *
              (⟪EuclideanSpace.single s (1 : ℝ), (u : E2)⟫_ℝ *
                ⟪EuclideanSpace.single t (1 : ℝ), (u : E2)⟫_ℝ) := by ring
        _ = 2 * (⟪EuclideanSpace.single s (1 : ℝ), (u : E2)⟫_ℝ *
              ⟪EuclideanSpace.single t (1 : ℝ), (u : E2)⟫_ℝ) := by rw [hsq]
    rw [hfun, integral_const_mul,
      TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure]
    simp only [EuclideanSpace.inner_single_left, finrank_euclideanSpace_fin, Nat.cast_ofNat,
      conj_trivial, one_mul, EuclideanSpace.single, PiLp.single_apply, Matrix.one_apply]
    by_cases hst : s = t
    · subst hst; simp
    · simp [hst]
  · let v : E2 := WithLp.toLp 2 (fun s : Fin 2 ↦ A j s)
    have hv : ‖v‖ = 1 := by
      have hsum : ∑ s : Fin 2, ‖v.ofLp s‖ ^ 2 = 1 := by
        simpa [v, Real.norm_eq_abs, sq_abs] using Matrix.mem_unitRowMatrices_iff.mp hA j
      rw [EuclideanSpace.norm_eq, hsum, Real.sqrt_one]
    have hrow :
        (fun u : Metric.sphere (0 : E2) 1 ↦
          (A *ᵥ fun s : Fin 2 ↦ Real.sqrt 2 * (u : E2) s) j) =
        fun u : Metric.sphere (0 : E2) 1 ↦ Real.sqrt 2 * ⟪v, (u : E2)⟫_ℝ := by
      ext u
      rw [PiLp.inner_apply]
      simp only [v, Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    rw [hrow]
    exact hasLaw_sqrt_two_inner_uniformSphereMeasure2 v hv

private lemma mul_transpose_self_mem_corrMatricesOfMarginal_stdArcsineMeasure {d : ℕ}
    {A : Matrix (Fin d) (Fin 2) ℝ} (hA : A ∈ Matrix.unitRowMatrices d 2) :
    A * Aᵀ ∈ corrMatricesOfMarginal d stdArcsineMeasure := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let V : Metric.sphere (0 : E2) 1 → Fin 2 → ℝ :=
    fun u s ↦ Real.sqrt 2 * (u : E2) s
  have hlat := isLatentStandardizedFactor_sqrt_two_unitSphere2 hA
  have hmem := mem_corrMatricesOfMarginal_of_hasLaw (X := fun u ↦ A *ᵥ V u) hlat.2.2.2
  have heq : (Matrix.of fun i j ↦
      ∫ u, (A *ᵥ V u) i * (A *ᵥ V u) j ∂TauCeti.Probability.uniformSphereMeasure E2) = A * Aᵀ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
    have hInt : ∀ s t : Fin 2, Integrable (fun u ↦ V u s * V u t)
        (TauCeti.Probability.uniformSphereMeasure E2) :=
      fun s t ↦ (hlat.1 s).integrable_mul (hlat.1 t)
    have hexp : (fun u : Metric.sphere (0 : E2) 1 ↦
          (∑ s : Fin 2, A i s * V u s) * (∑ t : Fin 2, A j t * V u t)) =
        fun u ↦ ∑ s : Fin 2, ∑ t : Fin 2, (A i s * A j t) * (V u s * V u t) := by
      ext u
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hexp, integral_finsetSum Finset.univ fun s _ ↦
      integrable_finsetSum Finset.univ fun t _ ↦ (hInt s t).const_mul (A i s * A j t)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun t _ ↦ (hInt s t).const_mul (A i s * A j t)]
    have hinner : ∀ t : Fin 2,
        (∫ u, (A i s * A j t) * (V u s * V u t) ∂TauCeti.Probability.uniformSphereMeasure E2) =
          (A i s * A j t) * (1 : Matrix (Fin 2) (Fin 2) ℝ) s t := fun t ↦ by
      rw [integral_const_mul, hlat.2.2.1 s t]
    simp_rw [hinner]
    rw [Finset.sum_eq_single s]
    · simp
    · intro t _ hts
      rw [Matrix.one_apply_ne (Ne.symm hts), mul_zero]
    · intro hs
      exact False.elim (hs (Finset.mem_univ s))
  rwa [heq] at hmem

/-- Reverse direction of **Theorem 4.1**: for every `d ≤ 5`, every
`d × d` correlation matrix in `Matrix.elliptope d` is achievable with standardized arcsine
marginals (`S_d^F = P_d`). -/
theorem corrMatricesOfMarginal_stdArcsineMeasure_eq_elliptope_of_le_five {d : ℕ} (hd : d ≤ 5) :
    corrMatricesOfMarginal d stdArcsineMeasure = Matrix.elliptope d := by
  refine (Matrix.eq_elliptope_iff_elliptopeExtremePoints_subset
    (convex_corrMatricesOfMarginal isStandardizedLaw_stdArcsineMeasure)
    (corrMatricesOfMarginal_subset_elliptope isStandardizedLaw_stdArcsineMeasure)).mpr ?_
  intro R hR
  have hrk_bound : R.rank * (R.rank + 1) / 2 ≤ d :=
    Matrix.rank_mul_rank_add_one_div_two_le_of_mem_elliptopeExtremePoints hR
  have hrk_le : R.rank ≤ 2 := by
    by_contra hge
    have h3 : 3 ≤ R.rank := by omega
    have h6 : 6 ≤ R.rank * (R.rank + 1) / 2 :=
      (Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith)
    omega
  obtain ⟨A₀, hA₀_unit, hA₀_dec⟩ :=
    Matrix.exists_isRankDecomposition_of_mem_elliptope
      (Matrix.elliptopeExtremePoints_subset d hR) rfl
  have hA_unit : Matrix.padCols 2 A₀ ∈ Matrix.unitRowMatrices d 2 :=
    Matrix.padCols_mem_unitRowMatrices hA₀_unit hrk_le
  have hR_eq : R = Matrix.padCols 2 A₀ * (Matrix.padCols 2 A₀)ᵀ :=
    hA₀_dec.eq_mul_transpose.trans (Matrix.padCols_mul_transpose_self A₀ hrk_le).symm
  rw [hR_eq]
  exact mul_transpose_self_mem_corrMatricesOfMarginal_stdArcsineMeasure hA_unit

/-- **Theorem 4.1**: For the standardized arcsine law `F`,
`S_d^F = P_d ↔ d ≤ 5`. -/
theorem corrMatricesOfMarginal_stdArcsineMeasure_eq_elliptope_iff (d : ℕ) :
    corrMatricesOfMarginal d stdArcsineMeasure = Matrix.elliptope d ↔ d ≤ 5 :=
  ⟨le_five_of_corrMatricesOfMarginal_stdArcsineMeasure_eq_elliptope,
    corrMatricesOfMarginal_stdArcsineMeasure_eq_elliptope_of_le_five⟩

end ArcsineSufficiency

end Papers.arxiv_2609_14610

end
