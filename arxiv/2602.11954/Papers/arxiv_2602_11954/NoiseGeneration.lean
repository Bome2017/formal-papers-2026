module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilhem Repetto, Nojan Sheybani, Gabrielle
   De Micheli, Farinaz Koushanfar, "PAC to the Future: Zero-Knowledge Proofs of PAC Private
   Systems", arXiv:2602.11954, https://arxiv.org/abs/2602.11954. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2602_11954.Cholesky
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Multivariate Gaussian Noise Generation (Appendix A)

Formalization of the Gaussian noise generation lemma from Appendix A (`main.tex:1403-1418`) of
*PAC to the Future: Zero-Knowledge Proofs of PAC Private Systems* (`arXiv:2602.11954`), together
with the coordinate-independence characterization of `ProbabilityTheory.stdGaussian` and a
sharpness counterexample showing that marginal `N(0, 1)` coordinates without independence do not
suffice in dimension `n ≥ 2`.

## Main results

- `Papers.arxiv_2602_11954.map_affine_stdGaussian`,
  `map_affine_stdGaussian_of_mul_transpose_eq`, `map_linear_stdGaussian_of_mul_transpose_eq`:
  pushforward of `stdGaussian` under `z ↦ A z + μ` (and `z ↦ A z`) equals
  `multivariateGaussian μ S` whenever `A * Aᵀ = S`.
- `Papers.arxiv_2602_11954.noise_generation_iff`: Appendix A Lemma (Noise generation)
  (`main.tex:1403-1413`) characterizing `B ~ N(μ, Σ)` via affine Cholesky transforms of
  `Z ~ N(0_n, I_n)`.
- `Papers.arxiv_2602_11954.noise_generation_zero_iff`: Appendix A Lemma (Noise generation,
  zero-mean specialization `main.tex:1415-1418`) for `B ~ N(0, Σ)` using the unique Cholesky
  factor `choleskyFactor hS`.
- `Papers.arxiv_2602_11954.hasLaw_stdGaussian_iff_iIndepFun_gaussianReal`: equivalence between
  `Z ~ N(0_n, I_n)` and independent `N(0, 1)` coordinates.
- `Papers.arxiv_2602_11954.not_hasLaw_multivariateGaussian_of_dependent_marginals`: sharpness
  counterexample confirming coordinate independence is necessary in `main.tex:1410`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2602_11954

private theorem toEuclideanLin_mul_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    A.toEuclideanLin (B.toEuclideanLin v) = (A * B).toEuclideanLin v := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← LinearMap.comp_apply, ← Matrix.toLin_mul]

private theorem toEuclideanLin_one_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one, LinearMap.id_apply]

/-- Pushing forward the standard Gaussian `N(0, I_n)` by the affine map `z ↦ A z + μ` produces
the multivariate Gaussian `N(μ, A Aᵀ)`. -/
theorem map_affine_stdGaussian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun z ↦ A.toEuclideanLin z + μ) =
      multivariateGaussian μ (A * Aᵀ) := by
  have h := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin n)) Matrix.PosSemidef.one A μ
  simpa only [multivariateGaussian_zero_one, map_zero, zero_add, Matrix.mul_one] using h

/-- Pushing forward `N(0, I_n)` by `z ↦ A z + μ` yields `N(μ, S)` whenever `A * Aᵀ = S`. -/
theorem map_affine_stdGaussian_of_mul_transpose_eq {n : ℕ}
    {S A : Matrix (Fin n) (Fin n) ℝ} (hA : A * Aᵀ = S) (μ : EuclideanSpace ℝ (Fin n)) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun z ↦ A.toEuclideanLin z + μ) =
      multivariateGaussian μ S := by
  rw [map_affine_stdGaussian, hA]

/-- Pushing forward `N(0, I_n)` by the linear map `z ↦ A z` yields `N(0, S)` whenever
`A * Aᵀ = S`. -/
theorem map_linear_stdGaussian_of_mul_transpose_eq {n : ℕ}
    {S A : Matrix (Fin n) (Fin n) ℝ} (hA : A * Aᵀ = S) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map A.toEuclideanLin =
      multivariateGaussian 0 S := by
  simpa using map_affine_stdGaussian_of_mul_transpose_eq hA 0

/-- Forward noise generation: if `Z ~ N(0_n, I_n)` and `A * Aᵀ = S`, then `A Z + μ ~ N(μ, S)`. -/
theorem hasLaw_affine_of_hasLaw_stdGaussian
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S A : Matrix (Fin n) (Fin n) ℝ} (hA : A * Aᵀ = S)
    (μ : EuclideanSpace ℝ (Fin n)) {Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ (Fin n))) P) :
    HasLaw (fun ω ↦ A.toEuclideanLin (Z ω) + μ) (multivariateGaussian μ S) P := by
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ A.toEuclideanLin z + μ) :=
    (A.toEuclideanLin.continuous_of_finiteDimensional.measurable).add measurable_const
  have hmp : MeasurePreserving (fun z ↦ A.toEuclideanLin z + μ)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) (multivariateGaussian μ S) :=
    ⟨hmeas, map_affine_stdGaussian_of_mul_transpose_eq hA μ⟩
  exact hmp.fun_comp_hasLaw hZ

/-- Fixed-coupling equivalence: when `S` is positive definite and `A * Aᵀ = S`, the affine
transform `A Z + μ` has law `N(μ, S)` if and only if `Z` has law `N(0_n, I_n)`. -/
theorem hasLaw_affine_iff_hasLaw_stdGaussian
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S A : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (hA : A * Aᵀ = S)
    (μ : EuclideanSpace ℝ (Fin n)) {Z : Ω → EuclideanSpace ℝ (Fin n)} :
    HasLaw (fun ω ↦ A.toEuclideanLin (Z ω) + μ) (multivariateGaussian μ S) P ↔
      HasLaw Z (stdGaussian (EuclideanSpace ℝ (Fin n))) P := by
  refine ⟨fun hB ↦ ?_, hasLaw_affine_of_hasLaw_stdGaussian hA μ⟩
  have hdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_of_mul_transpose_eq_posDef hS hA)
  have hinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hcov : A⁻¹ * S * (A⁻¹)ᵀ = 1 := by
    calc A⁻¹ * S * (A⁻¹)ᵀ
        = A⁻¹ * (A * Aᵀ) * (A⁻¹)ᵀ := by rw [hA]
      _ = (A⁻¹ * A) * (A⁻¹ * A)ᵀ := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc A⁻¹ A]
      _ = 1 := by rw [hinvA, Matrix.transpose_one, Matrix.mul_one]
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun b ↦ A⁻¹.toEuclideanLin b + (-A⁻¹.toEuclideanLin μ)
  have hg_meas : Measurable g :=
    (A⁻¹.toEuclideanLin.continuous_of_finiteDimensional.measurable).add measurable_const
  have hg_map : (multivariateGaussian μ S).map g = stdGaussian (EuclideanSpace ℝ (Fin n)) := by
    have hmap := TauCeti.Probability.map_affine_multivariateGaussian μ hS.posSemidef A⁻¹
      (-A⁻¹.toEuclideanLin μ)
    simpa only [g, add_neg_cancel, hcov, multivariateGaussian_zero_one] using hmap
  have hg_comp : (fun ω ↦ g (A.toEuclideanLin (Z ω) + μ)) = Z := by
    funext ω
    simp only [g, map_add, add_neg_cancel_right, toEuclideanLin_mul_apply, hinvA,
      toEuclideanLin_one_apply]
  have hmp : MeasurePreserving g (multivariateGaussian μ S)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := ⟨hg_meas, hg_map⟩
  simpa only [hg_comp] using hmp.fun_comp_hasLaw hB

/-- **Appendix A, Lemma (Noise generation)** (`main.tex:1403-1413`):
For a real positive-definite covariance matrix `S` and mean `μ`, a random vector `B` follows
`N(μ, S)` if and only if there exist a real matrix `A` with `A * Aᵀ = S` and a standard Gaussian
vector `Z ~ N(0_n, I_n)` such that `B = A Z + μ`. -/
theorem noise_generation_iff
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (μ : EuclideanSpace ℝ (Fin n)) (B : Ω → EuclideanSpace ℝ (Fin n)) :
    HasLaw B (multivariateGaussian μ S) P ↔
      ∃ (A : Matrix (Fin n) (Fin n) ℝ) (Z : Ω → EuclideanSpace ℝ (Fin n)),
        A * Aᵀ = S ∧
        HasLaw Z (stdGaussian (EuclideanSpace ℝ (Fin n))) P ∧
        B = fun ω ↦ A.toEuclideanLin (Z ω) + μ := by
  constructor
  · intro hB
    let A := choleskyFactor hS
    let Z : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ A⁻¹.toEuclideanLin (B ω - μ)
    have hA : A * Aᵀ = S := choleskyFactor_mul_transpose hS
    have hB_eq : B = fun ω ↦ A.toEuclideanLin (Z ω) + μ := by
      funext ω
      simp only [Z, toEuclideanLin_mul_apply, A, choleskyFactor_mul_inv hS,
        toEuclideanLin_one_apply, sub_add_cancel]
    have hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ (Fin n))) P := by
      rw [← hasLaw_affine_iff_hasLaw_stdGaussian hS hA μ, ← hB_eq]
      exact hB
    exact ⟨A, Z, hA, hZ, hB_eq⟩
  · rintro ⟨A, Z, hA, hZ, rfl⟩
    exact hasLaw_affine_of_hasLaw_stdGaussian hA μ hZ

/-- Cholesky-fixed version of **Appendix A, Lemma (Noise generation)** (`main.tex:1403-1413`):
using the unique Cholesky factor `A = choleskyFactor hS`, `B ~ N(μ, S)` iff there exists
`Z ~ N(0_n, I_n)` with `B = A Z + μ`. -/
theorem noise_generation_cholesky_iff
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (μ : EuclideanSpace ℝ (Fin n)) (B : Ω → EuclideanSpace ℝ (Fin n)) :
    HasLaw B (multivariateGaussian μ S) P ↔
      ∃ Z : Ω → EuclideanSpace ℝ (Fin n),
        HasLaw Z (stdGaussian (EuclideanSpace ℝ (Fin n))) P ∧
        B = fun ω ↦ (choleskyFactor hS).toEuclideanLin (Z ω) + μ := by
  constructor
  · intro hB
    let A := choleskyFactor hS
    let Z : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ A⁻¹.toEuclideanLin (B ω - μ)
    have hB_eq : B = fun ω ↦ A.toEuclideanLin (Z ω) + μ := by
      funext ω
      simp only [Z, toEuclideanLin_mul_apply, A, choleskyFactor_mul_inv hS,
        toEuclideanLin_one_apply, sub_add_cancel]
    have hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ (Fin n))) P := by
      rw [← hasLaw_affine_iff_hasLaw_stdGaussian hS (choleskyFactor_mul_transpose hS) μ]
      change HasLaw (fun ω ↦ A.toEuclideanLin (Z ω) + μ) (multivariateGaussian μ S) P
      rwa [← hB_eq]
    exact ⟨Z, hZ, hB_eq⟩
  · rintro ⟨Z, hZ, rfl⟩
    exact hasLaw_affine_of_hasLaw_stdGaussian (choleskyFactor_mul_transpose hS) μ hZ

/-- **Appendix A, Lemma (Noise generation, zero-mean specialization)** (`main.tex:1415-1418`):
For a real positive-definite covariance matrix `S` and its Cholesky factor `A = choleskyFactor hS`,
`B ~ N(0, S)` if and only if there exists `Z ~ N(0_n, I_n)` with `B = A Z`. -/
theorem noise_generation_zero_iff
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (B : Ω → EuclideanSpace ℝ (Fin n)) :
    HasLaw B (multivariateGaussian 0 S) P ↔
      ∃ Z : Ω → EuclideanSpace ℝ (Fin n),
        HasLaw Z (stdGaussian (EuclideanSpace ℝ (Fin n))) P ∧
        B = fun ω ↦ (choleskyFactor hS).toEuclideanLin (Z ω) := by
  simpa only [add_zero] using noise_generation_cholesky_iff hS 0 B

/-- A random vector `Z : Ω → EuclideanSpace ℝ (Fin n)` follows `N(0_n, I_n)` if and only if its
coordinates are independent standard normal `N(0, 1)` random variables. -/
theorem hasLaw_stdGaussian_iff_iIndepFun_gaussianReal
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → EuclideanSpace ℝ (Fin n)} :
    HasLaw Z (stdGaussian (EuclideanSpace ℝ (Fin n))) P ↔
      (∀ j : Fin n, HasLaw (fun ω ↦ Z ω j) (gaussianReal 0 1) P) ∧
      iIndepFun (fun j ω ↦ Z ω j) P := by
  constructor
  · intro hZ
    have hcoord : ∀ j : Fin n, HasLaw (fun ω ↦ Z ω j) (gaussianReal 0 1) P := by
      intro j
      have hmp := measurePreserving_eval_multivariateGaussian
        (μ := (0 : EuclideanSpace ℝ (Fin n))) (S := (1 : Matrix (Fin n) (Fin n) ℝ))
        Matrix.PosSemidef.one (i := j)
      simp only [multivariateGaussian_zero_one, PiLp.zero_apply, Matrix.one_apply_eq,
        Real.toNNReal_one] at hmp
      exact hmp.fun_comp_hasLaw hZ
    refine ⟨hcoord, ?_⟩
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hcoord j).aemeasurable)]
    have hpi : (Measure.pi fun j : Fin n ↦ P.map (fun ω ↦ Z ω j)) =
        Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := by
      congr 1
      funext j
      exact (hcoord j).map_eq
    rw [hpi]
    have hof : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) :=
      (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable
    have hto : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable
    have hcomp : (fun ω j ↦ Z ω j) = WithLp.ofLp ∘ Z := rfl
    have hid : (WithLp.ofLp ∘ WithLp.toLp 2 : (Fin n → ℝ) → Fin n → ℝ) = id := funext fun _ ↦ rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hof.aemeasurable hZ.aemeasurable,
      hZ.map_eq, ← map_pi_eq_stdGaussian, Measure.map_map hof hto, hid, Measure.map_id]
  · rintro ⟨hcoord, hindep⟩
    have hmeas_pi : AEMeasurable (fun ω j ↦ Z ω j) P :=
      aemeasurable_pi_iff.mpr (fun j ↦ (hcoord j).aemeasurable)
    have hmap_pi : P.map (fun ω j ↦ Z ω j) = Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1) := by
      rw [(iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hcoord j).aemeasurable)).mp hindep]
      congr 1
      funext j
      exact (hcoord j).map_eq
    have hto : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable
    have hZeq : Z = (WithLp.toLp 2) ∘ (fun ω j ↦ Z ω j) := by
      funext ω
      exact (WithLp.toLp_ofLp 2 (Z ω)).symm
    refine ⟨?_, ?_⟩
    · rw [hZeq]
      exact hto.comp_aemeasurable hmeas_pi
    · rw [hZeq, ← AEMeasurable.map_map_of_aemeasurable hto.aemeasurable hmeas_pi, hmap_pi,
        map_pi_eq_stdGaussian]

/-- Sharpness counterexample for `main.tex:1410`: having every coordinate marginally distributed
as `N(0, 1)` without independence is insufficient for `A Z + μ ~ N(μ, A Aᵀ)` when `n = 2`. -/
theorem not_hasLaw_multivariateGaussian_of_dependent_marginals :
    let P : Measure ℝ := gaussianReal 0 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Z : ℝ → EuclideanSpace ℝ (Fin 2) := fun ω ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ ω)
    A * Aᵀ = 1 ∧
    (∀ j : Fin 2, HasLaw (fun ω ↦ Z ω j) (gaussianReal 0 1) P) ∧
    ¬ HasLaw (fun ω ↦ A.toEuclideanLin (Z ω) + 0)
        (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) P := by
  refine ⟨by simp, ?_, ?_⟩
  · intro j
    have hfun : (fun ω : ℝ ↦ (WithLp.toLp 2 (fun _ : Fin 2 ↦ ω)) j) = id := by
      funext ω
      rfl
    rw [hfun]
    exact HasLaw.id
  · intro hlaw
    have hZ : HasLaw (fun ω : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ ω))
        (multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)) (gaussianReal 0 1) := by
      have heq : (fun ω : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
          (WithLp.toLp 2 (fun _ : Fin 2 ↦ ω)) + 0) =
          fun ω : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ ω) := by
        funext ω
        rw [toEuclideanLin_one_apply, add_zero]
      rwa [heq] at hlaw
    have hcov_zero : cov[fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0,
        fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1;
        multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)] = 0 := by
      rw [covariance_eval_multivariateGaussian Matrix.PosSemidef.one 0 1]
      simp
    have hmeasZ : Measurable (fun ω : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ ω)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun _ ↦ measurable_id)
    have hcov_one : cov[fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0,
        fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1;
        multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)] = 1 := by
      have hm0 : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
          ((gaussianReal 0 1).map fun ω : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ ω)) :=
        (EuclideanSpace.proj (0 : Fin 2)).continuous.aestronglyMeasurable
      have hm1 : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1)
          ((gaussianReal 0 1).map fun ω : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ ω)) :=
        (EuclideanSpace.proj (1 : Fin 2)).continuous.aestronglyMeasurable
      rw [← hZ.map_eq, covariance_map hm0 hm1 hmeasZ.aemeasurable]
      have h0 : ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ∘
          fun ω : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ ω)) = id := rfl
      have h1 : ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ∘
          fun ω : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ ω)) = id := rfl
      rw [h0, h1, covariance_self aemeasurable_id, variance_id_gaussianReal]
      simp
    linarith

end Papers.arxiv_2602_11954
