module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiamian Li, Bing-Zhao Li, "Manifold
   Fractional Harmonic Transform for 3D Point Clouds", arXiv:2605.00042 (v1),
   https://arxiv.org/abs/2605.00042v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Papers.arxiv_2605_00042.Transform

import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Optimal 3D Point Cloud Filtering in the PMFHT Domain

This module formalizes Section 4.2 (`Optimal-Design-layout.tex:1873-2010`) and the synthetic
Doppler target steering vector (`Optimal-Design-layout.tex:2184-2186`) of `arXiv:2605.00042v1`
under standard Lean axioms. Random point-cloud signals are modeled on a probability space `(Ω, μ)`
as `L²(μ)` vector-valued random variables `Ω → Fin N → ℂ` with Bochner expectations `∫ ω, ... ∂μ`.

## Main declarations

- Manifold Wiener filtering (`L1876-1904`, eqs. 81–84): `IsSqIntegrableVec`, `observedSignal`,
  `linearFilterEst`, `corrMatrix`, `corrMatrix_conjTranspose`, `posSemidef_corrMatrix_self`,
  `wienerBMSE`, `wienerBMSE_eq_trace`, `wienerOptEstimator`, `wienerOptEstimator_mul_corrMatrix`,
  `wiener_normal_eq_iff`, `wienerOptEstimator_optimal`, `wienerBMSE_eq_opt_iff`.
- Fractional-domain diagonal filtering (`L1906-1948`, eqs. 85–88): `pmfhtFilterOp`, `pmfhtFilter`,
  `pmfhtFilter_eq_inverse_mulVec_forward`, `pmfhtFilterOp_order_one`, `diagonalFilterSet`,
  `pmfhtFilterMSE`, `pmfhtBasisMatrix`, `pmfhtBasisMatrix_eq_vecMulVec`,
  `pmfhtMatrix_diag_eq_sum_basisMatrix`, `isHermitian_pmfhtBasisMatrix`, `pmfhtBasisMatrix_mul`,
  `sum_pmfhtBasisMatrix`.
- Normal equations, Algorithm 3 & counterexample (`L1949-2010`, eqs. 89–94):
  `unweightedFilterMSE`, `unweightedDesignMatrix`, `unweightedMatrixT`, `unweightedVecQ`,
  `algOptimalFilterCoeffs`, `algOptimalFilterMatrix`, `algOptimalFilteredSignal`,
  `algOptimalFilterCoeffs_normal_eq`, `algOptimalFilterCoeffs_optimal`,
  `pmfhtFilterMSE_eq_unweightedFilterMSE_of_const`, `algOptimalFilterMatrix_optimal_of_const`,
  `weightedBasisMatrix`, `pmfhtFilter_diagonal_eq_sum`, `weightedDesignMatrix`, `weightedMatrixT`,
  `weightedVecQ`, `exactOptimalFilterCoeffs`, `exactOptimalFilterMatrix`,
  `exactOptimalFilteredSignal`, `exactOptimalFilterMatrix_optimal`,
  `optimalFiltering_unweighted_suboptimal_counterexample`.
- Synthetic Doppler target model (`L2184-2186`): `dopplerFreq`, `dopplerSteeringVector`,
  `dopplerTargetEcho`, `norm_dopplerSteeringVector`, `norm_dopplerTargetEcho`.

## Formalization Notes

In `Optimal-Design-layout.tex:1949-2009` (eqs. 89–94 and Algorithm 3), passing from
`J(Γ; α) = 𝔼{‖B^{-1/2} F_M^{(-α)} Γ F_M^{(α)} B^{1/2} y - x‖₂²}` (eq. 86) to
`𝔼{‖∑_i h_i W_i y - x‖₂²}` (eq. 89) omits the `B^{-1/2}` and `B^{1/2}` factors around
`F_M^{(-α)} Γ F_M^{(α)} = ∑_i h_i W_i`. For uniform Voronoi weights `B = c I` (`c > 0`), both
objectives agree (`pmfhtFilterMSE_eq_unweightedFilterMSE_of_const`); for general positive `B`,
the exact basis matrices are `\tilde{W}_i = B^{-1/2} W_i B^{1/2}`
(`exactOptimalFilterMatrix_optimal`), and `optimalFiltering_unweighted_suboptimal_counterexample`
proves strict suboptimality of `algOptimalFilterMatrix` on a two-point 3D point cloud with
`b = (1, 4)`. See `README.md#formalization-notes`.
-/

public section
noncomputable section

open Matrix MeasureTheory
open scoped ComplexConjugate ComplexOrder MatrixOrder ENNReal

namespace Papers.arxiv_2605_00042

/-! ### 1. Square-Integrable Random Signals and Manifold Wiener Filtering -/

section WienerFiltering

private lemma memLp_sum_finset {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_sum_finset {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {Ω ι E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure Ω} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hs := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s)) (integrable_sum_finset s hs), ih hs]

private lemma mul_inv_of_isUnit {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (hM : IsUnit M) :
    M * M⁻¹ = 1 ∧ M⁻¹ * M = 1 :=
  let hd := (Matrix.isUnit_iff_isUnit_det M).mp hM
  ⟨Matrix.mul_nonsing_inv M hd, Matrix.nonsing_inv_mul M hd⟩

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- Coordinatewise `L²(μ)` integrability of a random complex vector signal on a point cloud. -/
def IsSqIntegrableVec (μ : Measure Ω) (u : Ω → Fin N → ℂ) : Prop :=
  ∀ i : Fin N, MemLp (fun ω ↦ u ω i) 2 μ
@[simp] theorem isSqIntegrableVec_iff (μ : Measure Ω) (u : Ω → Fin N → ℂ) :
    IsSqIntegrableVec μ u ↔ ∀ i : Fin N, MemLp (fun ω ↦ u ω i) 2 μ := by rfl
theorem IsSqIntegrableVec.zero (μ : Measure Ω) : IsSqIntegrableVec μ (0 : Ω → Fin N → ℂ) :=
  fun _ ↦ MemLp.zero
theorem IsSqIntegrableVec.const (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Fin N → ℂ) :
    IsSqIntegrableVec μ (fun _ ↦ v) := fun i ↦ memLp_const (v i)
theorem IsSqIntegrableVec.add {μ : Measure Ω} {u v : Ω → Fin N → ℂ}
    (hu : IsSqIntegrableVec μ u) (hv : IsSqIntegrableVec μ v) :
    IsSqIntegrableVec μ (fun ω ↦ u ω + v ω) := fun i ↦ (hu i).add (hv i)
theorem IsSqIntegrableVec.sub {μ : Measure Ω} {u v : Ω → Fin N → ℂ}
    (hu : IsSqIntegrableVec μ u) (hv : IsSqIntegrableVec μ v) :
    IsSqIntegrableVec μ (fun ω ↦ u ω - v ω) := fun i ↦ (hu i).sub (hv i)
theorem IsSqIntegrableVec.smul {μ : Measure Ω} {u : Ω → Fin N → ℂ} (c : ℂ)
    (hu : IsSqIntegrableVec μ u) : IsSqIntegrableVec μ (fun ω ↦ c • u ω) :=
  fun i ↦ (hu i).const_mul c
theorem IsSqIntegrableVec.mulVec {μ : Measure Ω} {u : Ω → Fin N → ℂ}
    (M : Matrix (Fin N) (Fin N) ℂ) (hu : IsSqIntegrableVec μ u) :
    IsSqIntegrableVec μ (fun ω ↦ M *ᵥ u ω) :=
  fun i ↦ memLp_sum_finset Finset.univ fun j _ ↦ (hu j).const_mul (M i j)

private lemma integrable_coord_mul_star {μ : Measure Ω} {u v : Ω → Fin N → ℂ}
    (hu : IsSqIntegrableVec μ u) (hv : IsSqIntegrableVec μ v) (i j : Fin N) :
    Integrable (fun ω ↦ u ω i * star (v ω j)) μ := (hu i).integrable_mul (hv j).star
private lemma integrable_star_mul_coord {μ : Measure Ω} {u v : Ω → Fin N → ℂ}
    (hu : IsSqIntegrableVec μ u) (hv : IsSqIntegrableVec μ v) (i j : Fin N) :
    Integrable (fun ω ↦ star (u ω i) * v ω j) μ := (hu i).star.integrable_mul (hv j)
private lemma integrable_norm_sq_coord {μ : Measure Ω} {u : Ω → Fin N → ℂ}
    (hu : IsSqIntegrableVec μ u) (i : Fin N) : Integrable (fun ω ↦ ‖u ω i‖ ^ 2) μ := by
  simpa using (hu i).integrable_norm_rpow (by norm_num) (by norm_num)

/-- Observed point-cloud signal `y(ω) = c(ω) + x(ω) + n(ω)` combining clutter `c`, target `x`,
and additive noise `n`. -/
def observedSignal {Ω₀ : Type*} (c x n : Ω₀ → Fin N → ℂ) (ω : Ω₀) : Fin N → ℂ := c ω + x ω + n ω
theorem observedSignal_def {Ω₀ : Type*} (c x n : Ω₀ → Fin N → ℂ) (ω : Ω₀) :
    observedSignal c x n ω = c ω + x ω + n ω := by rfl
@[simp] theorem observedSignal_apply {Ω₀ : Type*} (c x n : Ω₀ → Fin N → ℂ) (ω : Ω₀) (i : Fin N) :
    observedSignal c x n ω i = c ω i + x ω i + n ω i := by rfl
theorem IsSqIntegrableVec.observedSignal {μ : Measure Ω} {c x n : Ω → Fin N → ℂ}
    (hc : IsSqIntegrableVec μ c) (hx : IsSqIntegrableVec μ x) (hn : IsSqIntegrableVec μ n) :
    IsSqIntegrableVec μ (observedSignal c x n) := (hc.add hx).add hn

/-- Linear spatial estimation operator `\hat{x}(ω) = G y(ω)` on random point-cloud signals. -/
def linearFilterEst {Ω₀ : Type*} (G : Matrix (Fin N) (Fin N) ℂ)
    (y : Ω₀ → Fin N → ℂ) (ω : Ω₀) : Fin N → ℂ := G *ᵥ y ω
@[simp] theorem linearFilterEst_apply {Ω₀ : Type*} (G : Matrix (Fin N) (Fin N) ℂ)
    (y : Ω₀ → Fin N → ℂ) (ω : Ω₀) : linearFilterEst G y ω = G *ᵥ y ω := by rfl

/-- Second-moment cross-correlation matrix `R_{uv} = 𝔼{u vᴴ}` with `(i, j)` entry
`∫ ω, u ω i * conj (v ω j) ∂μ`. -/
def corrMatrix (μ : Measure Ω) (u v : Ω → Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ ∫ ω, u ω i * star (v ω j) ∂μ
@[simp] theorem corrMatrix_apply (μ : Measure Ω) (u v : Ω → Fin N → ℂ) (i j : Fin N) :
    corrMatrix μ u v i j = ∫ ω, u ω i * star (v ω j) ∂μ := by rfl

/-- Conjugate-transpose symmetry `(𝔼{u vᴴ})ᴴ = 𝔼{v uᴴ}` of cross-correlation matrices. -/
@[simp] theorem corrMatrix_conjTranspose (μ : Measure Ω) (u v : Ω → Fin N → ℂ) :
    (corrMatrix μ u v)ᴴ = corrMatrix μ v u := by
  ext i j; rw [Matrix.conjTranspose_apply, corrMatrix_apply, corrMatrix_apply, Complex.star_def,
    ← integral_conj]
  exact congrArg (fun f : Ω → ℂ ↦ ∫ ω, f ω ∂μ) (funext fun ω ↦ by
    rw [← Complex.star_def, star_mul, star_star])

/-- Self-correlation matrices `R_{uu} = 𝔼{u uᴴ}` are Hermitian. -/
theorem isHermitian_corrMatrix_self (μ : Measure Ω) (u : Ω → Fin N → ℂ) :
    (corrMatrix μ u u).IsHermitian := corrMatrix_conjTranspose μ u u

theorem corrMatrix_mulVec {μ : Measure Ω} {u v : Ω → Fin N → ℂ}
    (A C : Matrix (Fin N) (Fin N) ℂ) (hu : IsSqIntegrableVec μ u) (hv : IsSqIntegrableVec μ v) :
    corrMatrix μ (fun ω ↦ A *ᵥ u ω) (fun ω ↦ C *ᵥ v ω) = A * corrMatrix μ u v * Cᴴ := by
  ext i j; simp only [corrMatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hterm : ∀ k l, Integrable (fun ω ↦ A i k * (u ω k * star (v ω l)) * star (C j l)) μ :=
    fun k l ↦ ((integrable_coord_mul_star hu hv k l).const_mul (A i k)).mul_const (star (C j l))
  have hrew : (fun ω ↦ (A *ᵥ u ω) i * star ((C *ᵥ v ω) j)) =
      fun ω ↦ ∑ l : Fin N, ∑ k : Fin N, A i k * (u ω k * star (v ω l)) * star (C j l) := by
    ext ω; simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrew, integral_sum_finset Finset.univ (fun l _ ↦
    integrable_sum_finset Finset.univ (fun k _ ↦ hterm k l))]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_sum_finset Finset.univ (fun k _ ↦ hterm k l), Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_mul_const, integral_const_mul]

/-- Self-correlation matrices `R_{uu} = 𝔼{u uᴴ}` of square-integrable signals are positive
semidefinite. -/
theorem posSemidef_corrMatrix_self {μ : Measure Ω} {u : Ω → Fin N → ℂ}
    (hu : IsSqIntegrableVec μ u) : (corrMatrix μ u u).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_corrMatrix_self μ u, fun z ↦ ?_⟩
  have hterm : ∀ i j, Integrable (fun ω ↦ star (z i) * (u ω i * star (u ω j)) * z j) μ :=
    fun i j ↦ ((integrable_coord_mul_star hu hu i j).const_mul (star (z i))).mul_const (z j)
  have hdot : star z ⬝ᵥ (corrMatrix μ u u *ᵥ z) =
      ∫ ω, (∑ i : Fin N, ∑ j : Fin N, star (z i) * (u ω i * star (u ω j)) * z j) ∂μ := by
    rw [integral_sum_finset Finset.univ (fun i _ ↦
      integrable_sum_finset Finset.univ (fun j _ ↦ hterm i j))]
    simp only [dotProduct, Matrix.mulVec, corrMatrix_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_sum_finset Finset.univ (fun j _ ↦ hterm i j), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_mul_const, integral_const_mul, mul_assoc]
  have hpt : (fun ω ↦ ∑ i : Fin N, ∑ j : Fin N, star (z i) * (u ω i * star (u ω j)) * z j) =
      fun ω ↦ ((‖∑ i : Fin N, star (z i) * u ω i‖ ^ 2 : ℝ) : ℂ) := by
    ext ω; rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, star_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [star_mul, star_star]; ring
  rw [hdot, hpt, integral_complex_ofReal, Complex.zero_le_real]
  exact integral_nonneg fun _ ↦ sq_nonneg _

private lemma manifoldInner_self_re (b : Fin N → ℝ) (v : Fin N → ℂ) :
    (manifoldInner b v v).re = ∑ i : Fin N, b i * ‖v i‖ ^ 2 := by
  rw [manifoldInner_def]
  have hsum : star v ⬝ᵥ (massMatrixC b *ᵥ v) = ∑ i : Fin N, ((b i * ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, massMatrixC_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp only [↓reduceIte]
    rw [show star (v i) * ((b i : ℂ) * v i) = (b i : ℂ) * (v i * star (v i)) by ring,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  rw [hsum, Complex.re_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Complex.ofReal_re _

private lemma integrable_manifoldInner {μ : Measure Ω} {u v : Ω → Fin N → ℂ} (b : Fin N → ℝ)
    (hu : IsSqIntegrableVec μ u) (hv : IsSqIntegrableVec μ v) :
    Integrable (fun ω ↦ manifoldInner b (u ω) (v ω)) μ := by
  have hrew : (fun ω ↦ manifoldInner b (u ω) (v ω)) =
      fun ω ↦ ∑ i : Fin N, (b i : ℂ) * (star (u ω i) * v ω i) := by
    ext ω; rw [manifoldInner_def]; simp only [dotProduct, Matrix.mulVec, massMatrixC_apply,
      Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [mul_left_comm]
  rw [hrew]; exact integrable_sum_finset Finset.univ fun i _ ↦
    (integrable_star_mul_coord hu hv i i).const_mul (b i : ℂ)

private lemma integral_manifoldInner_eq_trace {μ : Measure Ω} {u v : Ω → Fin N → ℂ}
    (b : Fin N → ℝ) (hu : IsSqIntegrableVec μ u) (hv : IsSqIntegrableVec μ v) :
    (∫ ω, manifoldInner b (u ω) (v ω) ∂μ) = Matrix.trace (massMatrixC b * corrMatrix μ v u) := by
  have hrew : (fun ω ↦ manifoldInner b (u ω) (v ω)) =
      fun ω ↦ ∑ i : Fin N, (b i : ℂ) * (v ω i * star (u ω i)) := by
    ext ω; rw [manifoldInner_def]; simp only [dotProduct, Matrix.mulVec, massMatrixC_apply,
      Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp; ring
  rw [hrew, integral_sum_finset Finset.univ
    (fun i _ ↦ (integrable_coord_mul_star hv hu i i).const_mul (b i : ℂ)), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single i
    (fun j _ hji ↦ by simp [Ne.symm hji]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  simp [integral_const_mul]

/-- Manifold `B`-weighted mean-square estimation error `𝔼{‖G y - x‖_B²}` of a linear estimator. -/
def wienerBMSE (μ : Measure Ω) (b : Fin N → ℝ) (x y : Ω → Fin N → ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∫ ω, (manifoldInner b (G *ᵥ y ω - x ω) (G *ᵥ y ω - x ω)).re ∂μ
theorem wienerBMSE_def (μ : Measure Ω) (b : Fin N → ℝ) (x y : Ω → Fin N → ℂ)
    (G : Matrix (Fin N) (Fin N) ℂ) :
    wienerBMSE μ b x y G =
      ∫ ω, (manifoldInner b (G *ᵥ y ω - x ω) (G *ᵥ y ω - x ω)).re ∂μ := by rfl
theorem wienerBMSE_nonneg (μ : Measure Ω) {b : Fin N → ℝ} (hb : ∀ i, 0 ≤ b i)
    (x y : Ω → Fin N → ℂ) (G : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ wienerBMSE μ b x y G :=
  integral_nonneg fun ω ↦ by
    rw [manifoldInner_self_re]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hb i) (sq_nonneg _)

/-- Trace expansion of the manifold `B`-weighted mean-square error in terms of `R_{yy} = 𝔼{y yᴴ}`
and `R_{xy} = 𝔼{x yᴴ}`. -/
theorem wienerBMSE_eq_trace (μ : Measure Ω) (b : Fin N → ℝ)
    {x y : Ω → Fin N → ℂ} (hx : IsSqIntegrableVec μ x) (hy : IsSqIntegrableVec μ y)
    (G : Matrix (Fin N) (Fin N) ℂ) :
    wienerBMSE μ b x y G =
      (Matrix.trace (Gᴴ * massMatrixC b * G * corrMatrix μ y y) -
        Matrix.trace (Gᴴ * massMatrixC b * corrMatrix μ x y) -
        Matrix.trace ((corrMatrix μ x y)ᴴ * massMatrixC b * G)).re +
      ∫ ω, (manifoldInner b (x ω) (x ω)).re ∂μ := by
  have hGy := hy.mulVec G
  have h1 := integrable_manifoldInner b hGy hGy; have h2 := integrable_manifoldInner b hGy hx
  have h3 := integrable_manifoldInner b hx hGy; have h4 := integrable_manifoldInner b hx hx
  have h123 : Integrable (fun ω ↦ (manifoldInner b (G *ᵥ y ω) (G *ᵥ y ω) -
      manifoldInner b (G *ᵥ y ω) (x ω) - manifoldInner b (x ω) (G *ᵥ y ω)).re) μ :=
    Complex.reCLM.integrable_comp ((h1.sub h2).sub h3)
  have h4r : Integrable (fun ω ↦ (manifoldInner b (x ω) (x ω)).re) μ :=
    Complex.reCLM.integrable_comp h4
  have hexp : (fun ω ↦ (manifoldInner b (G *ᵥ y ω - x ω) (G *ᵥ y ω - x ω)).re) =
      fun ω ↦ (manifoldInner b (G *ᵥ y ω) (G *ᵥ y ω) - manifoldInner b (G *ᵥ y ω) (x ω) -
        manifoldInner b (x ω) (G *ᵥ y ω)).re + (manifoldInner b (x ω) (x ω)).re := by
    ext ω; simp only [manifoldInner_def, Matrix.mulVec_sub, star_sub, sub_dotProduct,
      dotProduct_sub, ← Complex.add_re]; congr 1; ring
  rw [wienerBMSE_def, hexp, integral_add h123 h4r]; congr 1
  have hre : (∫ ω, (manifoldInner b (G *ᵥ y ω) (G *ᵥ y ω) - manifoldInner b (G *ᵥ y ω) (x ω) -
      manifoldInner b (x ω) (G *ᵥ y ω)).re ∂μ) =
      (∫ ω, ((manifoldInner b (G *ᵥ y ω) (G *ᵥ y ω) - manifoldInner b (G *ᵥ y ω) (x ω)) -
        manifoldInner b (x ω) (G *ᵥ y ω)) ∂μ).re :=
    Complex.reCLM.integral_comp_comm ((h1.sub h2).sub h3)
  have hs1 := integral_sub (h1.sub h2) h3; have hs2 := integral_sub h1 h2
  dsimp only [Pi.sub_apply] at hs1 hs2
  rw [hre, hs1, hs2, integral_manifoldInner_eq_trace b hGy hGy,
    integral_manifoldInner_eq_trace b hGy hx, integral_manifoldInner_eq_trace b hx hGy]
  have hIx : (fun ω ↦ (1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ x ω) = x := by ext ω i; simp
  have ht1 : Matrix.trace (massMatrixC b * corrMatrix μ (fun ω ↦ G *ᵥ y ω) (fun ω ↦ G *ᵥ y ω)) =
      Matrix.trace (Gᴴ * massMatrixC b * G * corrMatrix μ y y) := by
    rw [corrMatrix_mulVec G G hy hy, ← Matrix.mul_assoc, Matrix.trace_mul_comm _ Gᴴ]
    simp only [Matrix.mul_assoc]
  have ht2 : Matrix.trace (massMatrixC b * corrMatrix μ x (fun ω ↦ G *ᵥ y ω)) =
      Matrix.trace (Gᴴ * massMatrixC b * corrMatrix μ x y) := by
    conv_lhs => rw [← hIx]
    rw [corrMatrix_mulVec 1 G hx hy, Matrix.one_mul, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm _ Gᴴ, Matrix.mul_assoc]
  have ht3 : Matrix.trace (massMatrixC b * corrMatrix μ (fun ω ↦ G *ᵥ y ω) x) =
      Matrix.trace ((corrMatrix μ x y)ᴴ * massMatrixC b * G) := by
    conv_lhs => arg 1; arg 2; rw [← hIx]
    rw [corrMatrix_mulVec G 1 hy hx, Matrix.conjTranspose_one, Matrix.mul_one,
      ← corrMatrix_conjTranspose μ x y, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm _ (corrMatrix μ x y)ᴴ, Matrix.mul_assoc]
  rw [ht1, ht2, ht3]

/-- Optimal manifold Wiener linear estimator `G_opt = R_{xy} R_{yy}⁻¹`. -/
def wienerOptEstimator (μ : Measure Ω) (x y : Ω → Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  corrMatrix μ x y * (corrMatrix μ y y)⁻¹
theorem wienerOptEstimator_def (μ : Measure Ω) (x y : Ω → Fin N → ℂ) :
    wienerOptEstimator μ x y = corrMatrix μ x y * (corrMatrix μ y y)⁻¹ := by rfl

/-- Normal equations `G_opt R_{yy} = R_{xy}` and `B G_opt R_{yy} = B R_{xy}` when `R_{yy}` is
invertible. -/
theorem wienerOptEstimator_mul_corrMatrix (μ : Measure Ω) (b : Fin N → ℝ)
    (x y : Ω → Fin N → ℂ) (hRyy : IsUnit (corrMatrix μ y y)) :
    wienerOptEstimator μ x y * corrMatrix μ y y = corrMatrix μ x y ∧
      massMatrixC b * wienerOptEstimator μ x y * corrMatrix μ y y =
        massMatrixC b * corrMatrix μ x y := by
  have h1 : wienerOptEstimator μ x y * corrMatrix μ y y = corrMatrix μ x y := by
    rw [wienerOptEstimator_def, Matrix.mul_assoc, (mul_inv_of_isUnit hRyy).2, Matrix.mul_one]
  exact ⟨h1, by rw [Matrix.mul_assoc, h1]⟩

/-- Equivalence of `B G R_{yy} = B R_{xy}` with `G = G_opt` under positive Voronoi weights `b`
and invertible `R_{yy}`. -/
theorem wiener_normal_eq_iff (μ : Measure Ω) {b : Fin N → ℝ} (hb : ∀ i, 0 < b i)
    (x y : Ω → Fin N → ℂ) (hRyy : IsUnit (corrMatrix μ y y)) (G : Matrix (Fin N) (Fin N) ℂ) :
    massMatrixC b * G * corrMatrix μ y y = massMatrixC b * corrMatrix μ x y ↔
      G = wienerOptEstimator μ x y := by
  refine ⟨fun hEq ↦ ?_, fun hG ↦ hG ▸ (wienerOptEstimator_mul_corrMatrix μ b x y hRyy).2⟩
  have hBinv : (massMatrixInvSqrtC b * massMatrixInvSqrtC b) * massMatrixC b = 1 := by
    rw [← massMatrixSqrtC_mul_self (fun i ↦ (hb i).le)]
    calc (massMatrixInvSqrtC b * massMatrixInvSqrtC b) * (massMatrixSqrtC b * massMatrixSqrtC b)
        = massMatrixInvSqrtC b * (massMatrixInvSqrtC b * massMatrixSqrtC b) *
            massMatrixSqrtC b := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [massMatrixInvSqrtC_mul_massMatrixSqrtC hb, Matrix.mul_one,
                    massMatrixInvSqrtC_mul_massMatrixSqrtC hb]
  have hGR : G * corrMatrix μ y y = corrMatrix μ x y := by
    calc G * corrMatrix μ y y
        = (massMatrixInvSqrtC b * massMatrixInvSqrtC b) *
            (massMatrixC b * G * corrMatrix μ y y) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hBinv, Matrix.one_mul]
      _ = corrMatrix μ x y := by rw [hEq, ← Matrix.mul_assoc, hBinv, Matrix.one_mul]
  rw [wienerOptEstimator_def, ← hGR, Matrix.mul_assoc, (mul_inv_of_isUnit hRyy).1, Matrix.mul_one]

private lemma wienerBMSE_pythagorean (μ : Measure Ω) (b : Fin N → ℝ) {x y : Ω → Fin N → ℂ}
    (hx : IsSqIntegrableVec μ x) (hy : IsSqIntegrableVec μ y)
    (hRyy : IsUnit (corrMatrix μ y y)) (G : Matrix (Fin N) (Fin N) ℂ) :
    wienerBMSE μ b x y G = wienerBMSE μ b x y (wienerOptEstimator μ x y) +
      ∫ ω, (manifoldInner b ((G - wienerOptEstimator μ x y) *ᵥ y ω)
        ((G - wienerOptEstimator μ x y) *ᵥ y ω)).re ∂μ := by
  let G₀ := wienerOptEstimator μ x y; let Δ := G - G₀
  let e₀ : Ω → Fin N → ℂ := fun ω ↦ G₀ *ᵥ y ω - x ω; let d : Ω → Fin N → ℂ := fun ω ↦ Δ *ᵥ y ω
  have he₀ : IsSqIntegrableVec μ e₀ := (hy.mulVec G₀).sub hx
  have hd : IsSqIntegrableVec μ d := hy.mulVec Δ
  have hcorr : corrMatrix μ e₀ d = 0 := by
    ext i j
    have hIx : (fun ω ↦ (1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ x ω) = x := by ext ω k; simp
    have hc2 : corrMatrix μ x d i j = (corrMatrix μ x y * Δᴴ) i j := by
      have h := congrFun (congrFun (corrMatrix_mulVec 1 Δ hx hy) i) j
      rwa [hIx, Matrix.one_mul] at h
    have hsub : (fun ω ↦ e₀ ω i * star (d ω j)) =
        fun ω ↦ (G₀ *ᵥ y ω) i * star (d ω j) - x ω i * star (d ω j) := by
      ext ω; simp [e₀, sub_mul]
    rw [corrMatrix_apply, hsub, integral_sub (integrable_coord_mul_star (hy.mulVec G₀) hd i j)
      (integrable_coord_mul_star hx hd i j), ← corrMatrix_apply, ← corrMatrix_apply,
      congrFun (congrFun (corrMatrix_mulVec G₀ Δ hy hy) i) j, hc2,
      (wienerOptEstimator_mul_corrMatrix μ b x y hRyy).1, sub_self, Matrix.zero_apply]
  have h1 := integrable_manifoldInner b he₀ he₀; have h2 := integrable_manifoldInner b he₀ hd
  have h3 := integrable_manifoldInner b hd he₀; have h4 := integrable_manifoldInner b hd hd
  have h1r : Integrable (fun ω ↦ (manifoldInner b (e₀ ω) (e₀ ω)).re) μ :=
    Complex.reCLM.integrable_comp h1
  have h23r : Integrable (fun ω ↦ (manifoldInner b (e₀ ω) (d ω) +
      manifoldInner b (d ω) (e₀ ω)).re) μ := Complex.reCLM.integrable_comp (h2.add h3)
  have h4r : Integrable (fun ω ↦ (manifoldInner b (d ω) (d ω)).re) μ :=
    Complex.reCLM.integrable_comp h4
  have hexp : (fun ω ↦ (manifoldInner b (G *ᵥ y ω - x ω) (G *ᵥ y ω - x ω)).re) =
      fun ω ↦ (manifoldInner b (e₀ ω) (e₀ ω)).re +
        ((manifoldInner b (e₀ ω) (d ω) + manifoldInner b (d ω) (e₀ ω)).re +
          (manifoldInner b (d ω) (d ω)).re) := by
    ext ω; have hsp : G *ᵥ y ω - x ω = e₀ ω + d ω := by simp [e₀, d, Δ, Matrix.sub_mulVec]
    rw [hsp]; simp only [manifoldInner_def, Matrix.mulVec_add, star_add, add_dotProduct,
      dotProduct_add, ← Complex.add_re]; congr 1; ring
  have ha1 := integral_add h1r (h23r.add h4r); have ha2 := integral_add h23r h4r
  have ha3 := integral_add h2 h3; dsimp only [Pi.add_apply] at ha1 ha2 ha3
  have hre : (∫ ω, (manifoldInner b (e₀ ω) (d ω) + manifoldInner b (d ω) (e₀ ω)).re ∂μ) =
      (∫ ω, (manifoldInner b (e₀ ω) (d ω) + manifoldInner b (d ω) (e₀ ω)) ∂μ).re :=
    Complex.reCLM.integral_comp_comm (h2.add h3)
  have hcorr' : corrMatrix μ d e₀ = 0 := by
    rw [← corrMatrix_conjTranspose, hcorr, Matrix.conjTranspose_zero]
  rw [wienerBMSE_def, wienerBMSE_def, hexp, ha1, ha2, hre, ha3,
    integral_manifoldInner_eq_trace b he₀ hd, integral_manifoldInner_eq_trace b hd he₀,
    hcorr', hcorr]; simp [e₀, G₀, d, Δ]

/-- Global optimality of the manifold Wiener estimator `G_opt = R_{xy} R_{yy}⁻¹`. -/
theorem wienerOptEstimator_optimal (μ : Measure Ω) {b : Fin N → ℝ}
    (hb : ∀ i, 0 < b i) {x y : Ω → Fin N → ℂ} (hx : IsSqIntegrableVec μ x)
    (hy : IsSqIntegrableVec μ y) (hRyy : IsUnit (corrMatrix μ y y))
    (G : Matrix (Fin N) (Fin N) ℂ) :
    wienerBMSE μ b x y (wienerOptEstimator μ x y) ≤ wienerBMSE μ b x y G := by
  rw [wienerBMSE_pythagorean μ b hx hy hRyy G]
  have hnn : 0 ≤ ∫ ω, (manifoldInner b ((G - wienerOptEstimator μ x y) *ᵥ y ω)
      ((G - wienerOptEstimator μ x y) *ᵥ y ω)).re ∂μ := integral_nonneg fun ω ↦ by
    rw [manifoldInner_self_re]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hb i).le (sq_nonneg _)
  linarith

/-- Strict uniqueness of the optimal manifold Wiener estimator: `G` achieves the minimum
`B`-weighted MSE if and only if `G = wienerOptEstimator μ x y`. -/
theorem wienerBMSE_eq_opt_iff (μ : Measure Ω) {b : Fin N → ℝ}
    (hb : ∀ i, 0 < b i) {x y : Ω → Fin N → ℂ} (hx : IsSqIntegrableVec μ x)
    (hy : IsSqIntegrableVec μ y) (hRyy : IsUnit (corrMatrix μ y y))
    (G : Matrix (Fin N) (Fin N) ℂ) :
    wienerBMSE μ b x y G = wienerBMSE μ b x y (wienerOptEstimator μ x y) ↔
      G = wienerOptEstimator μ x y := by
  refine ⟨fun hEq ↦ ?_, fun hG ↦ hG ▸ rfl⟩
  let Δ := G - wienerOptEstimator μ x y
  have hd : IsSqIntegrableVec μ (fun ω ↦ Δ *ᵥ y ω) := hy.mulVec Δ
  have hint0 : ∑ i : Fin N, b i * ∫ ω, ‖(Δ *ᵥ y ω) i‖ ^ 2 ∂μ = 0 := by
    have hpyth := wienerBMSE_pythagorean μ b hx hy hRyy G
    have h0 : ∫ ω, (manifoldInner b (Δ *ᵥ y ω) (Δ *ᵥ y ω)).re ∂μ = 0 := by linarith
    rwa [show (fun ω ↦ (manifoldInner b (Δ *ᵥ y ω) (Δ *ᵥ y ω)).re) =
        fun ω ↦ ∑ i : Fin N, b i * ‖(Δ *ᵥ y ω) i‖ ^ 2 from
        funext fun ω ↦ manifoldInner_self_re b (Δ *ᵥ y ω),
      integral_sum_finset Finset.univ (fun i _ ↦ (integrable_norm_sq_coord hd i).const_mul (b i)),
      Finset.sum_congr rfl fun i _ ↦ integral_const_mul (b i) _] at h0
  have hcoord_ae : ∀ i : Fin N, ∀ᵐ ω ∂μ, (Δ *ᵥ y ω) i = 0 := fun i ↦ by
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin N)), 0 ≤ b j * ∫ ω, ‖(Δ *ᵥ y ω) j‖ ^ 2 ∂μ :=
      fun j _ ↦ mul_nonneg (hb j).le (integral_nonneg fun _ ↦ sq_nonneg _)
    have hi0 : ∫ ω, ‖(Δ *ᵥ y ω) i‖ ^ 2 ∂μ = 0 :=
      (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hint0 i
        (Finset.mem_univ i))).resolve_left (hb i).ne'
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (integrable_norm_sq_coord hd i)).mp hi0] with ω hω
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hω)
  have hΔR : Δ * corrMatrix μ y y = 0 := by
    have hc := corrMatrix_mulVec Δ 1 hy hy; rw [Matrix.conjTranspose_one, Matrix.mul_one] at hc
    rw [← hc]; ext i j; rw [corrMatrix_apply, Matrix.zero_apply]
    refine integral_eq_zero_of_ae ?_; filter_upwards [hcoord_ae i] with ω hω; simp [hω]
  have hΔ0 : Δ = 0 := by
    rw [← Matrix.mul_one Δ, ← (mul_inv_of_isUnit hRyy).1, ← Matrix.mul_assoc, hΔR,
      Matrix.zero_mul]
  exact sub_eq_zero.mp hΔ0

end WienerFiltering

/-! ### 2. Multiplicative Fractional-Domain Filtering and Spectral Basis Expansion -/

section FractionalDomainFiltering

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- Spatial linear operator `B^{-1/2} F_M^{(-α)} Γ F_M^{(α)} B^{1/2}` associated with a
fractional-domain spectral multiplier `Γ`. -/
def pmfhtFilterOp (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (hb : ∀ i, 0 < b i)
    (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (Γ : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  massMatrixInvSqrtC b * pmfhtMatrix H b hb hH (-α) * Γ *
    pmfhtMatrix H b hb hH α * massMatrixSqrtC b
theorem pmfhtFilterOp_def (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (hb : ∀ i, 0 < b i)
    (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (Γ : Matrix (Fin N) (Fin N) ℂ) :
    pmfhtFilterOp H b hb hH α Γ = massMatrixInvSqrtC b * pmfhtMatrix H b hb hH (-α) * Γ *
      pmfhtMatrix H b hb hH α * massMatrixSqrtC b := by rfl

/-- Fractional-domain multiplicative filter applying `pmfhtFilterOp` to a point-cloud signal. -/
def pmfhtFilter (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (hb : ∀ i, 0 < b i)
    (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (Γ : Matrix (Fin N) (Fin N) ℂ)
    (v : Fin N → ℂ) : Fin N → ℂ := pmfhtFilterOp H b hb hH α Γ *ᵥ v
theorem pmfhtFilter_def (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (hb : ∀ i, 0 < b i)
    (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (Γ : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) :
    pmfhtFilter H b hb hH α Γ v = pmfhtFilterOp H b hb hH α Γ *ᵥ v := by rfl

/-- Equivalence between `pmfhtFilter` and the transform-multiply-reconstruct pipeline. -/
theorem pmfhtFilter_eq_inverse_mulVec_forward (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (Γ : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) :
    pmfhtFilter H b hb hH α Γ v =
      pmfhtInverse H b hb hH α (Γ *ᵥ pmfhtForward H b hb hH α v) := by
  rw [pmfhtFilter_def, pmfhtFilterOp_def, pmfhtInverse_def, pmfhtForward_def]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

@[simp] theorem pmfhtFilterOp_one_filter (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) :
    pmfhtFilterOp H b hb hH α 1 = 1 := by
  rw [pmfhtFilterOp_def, Matrix.mul_one, Matrix.mul_assoc (massMatrixInvSqrtC b),
    pmfhtMatrix_add hb hH (-α) α, neg_add_cancel, pmfhtMatrix_zero hb hH, Matrix.mul_one,
    massMatrixInvSqrtC_mul_massMatrixSqrtC hb]

/-- At fractional order `α = 1`, fractional-domain multiplicative filtering reduces to ordinary
manifold harmonic-domain filtering `H Γ Hᵀ B`. -/
theorem pmfhtFilterOp_order_one (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (Γ : Matrix (Fin N) (Fin N) ℂ) :
    pmfhtFilterOp H b hb hH 1 Γ =
      H.map Complex.ofReal * Γ * Hᵀ.map Complex.ofReal * massMatrixC b := by
  have hF : pmhtMatrixC H b = Hᵀ.map Complex.ofReal * massMatrixSqrtC b := by
    rw [pmhtMatrixC_def, pmhtMatrix_def]; ext i j; simp [Matrix.mul_apply, massMatrixSqrtC_apply]
  have hF_adj : (pmhtMatrixC H b)ᴴ = massMatrixSqrtC b * H.map Complex.ofReal := by
    rw [hF, Matrix.conjTranspose_mul, (isHermitian_massMatrixSqrtC b).eq]; congr 1; ext i j; simp
  rw [pmfhtFilterOp_def, pmfhtMatrix_neg_eq_conjTranspose hb hH 1, pmfhtMatrix_one hb hH,
    hF_adj, hF]
  calc massMatrixInvSqrtC b * (massMatrixSqrtC b * H.map Complex.ofReal) * Γ *
        (Hᵀ.map Complex.ofReal * massMatrixSqrtC b) * massMatrixSqrtC b
      = (massMatrixInvSqrtC b * massMatrixSqrtC b) * H.map Complex.ofReal * Γ *
          Hᵀ.map Complex.ofReal * (massMatrixSqrtC b * massMatrixSqrtC b) := by
          simp only [Matrix.mul_assoc]
    _ = H.map Complex.ofReal * Γ * Hᵀ.map Complex.ofReal * massMatrixC b := by
          rw [massMatrixInvSqrtC_mul_massMatrixSqrtC hb, Matrix.one_mul,
            massMatrixSqrtC_mul_self (fun i ↦ (hb i).le)]

/-- Class `D` of complex `N × N` diagonal spectral multiplier matrices. -/
def diagonalFilterSet (N : ℕ) : Set (Matrix (Fin N) (Fin N) ℂ) := Set.range Matrix.diagonal
@[simp] theorem mem_diagonalFilterSet_iff (Γ : Matrix (Fin N) (Fin N) ℂ) :
    Γ ∈ diagonalFilterSet N ↔ ∃ h : Fin N → ℂ, Matrix.diagonal h = Γ := by rfl

/-- Euclidean mean-square error `J(Γ; α) = 𝔼{‖B^{-1/2} F_M^{(-α)} Γ F_M^{(α)} B^{1/2} y - x‖₂²}`
of a fractional-domain multiplicative filter `Γ`. -/
def pmfhtFilterMSE (μ : Measure Ω) (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (x y : Ω → Fin N → ℂ)
    (Γ : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∫ ω, ‖WithLp.toLp 2 (pmfhtFilter H b hb hH α Γ (y ω) - x ω)‖ ^ 2 ∂μ
theorem pmfhtFilterMSE_def (μ : Measure Ω) (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (x y : Ω → Fin N → ℂ)
    (Γ : Matrix (Fin N) (Fin N) ℂ) :
    pmfhtFilterMSE μ H b hb hH α x y Γ =
      ∫ ω, ‖WithLp.toLp 2 (pmfhtFilter H b hb hH α Γ (y ω) - x ω)‖ ^ 2 ∂μ := by rfl
theorem pmfhtFilterMSE_nonneg (μ : Measure Ω) (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (x y : Ω → Fin N → ℂ)
    (Γ : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ pmfhtFilterMSE μ H b hb hH α x y Γ :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Rank-one fractional harmonic basis matrix `W_i = w_i \hat{w}_iᵀ` formed from column `i` of
`F_M^{(-α)}` and row `i` of `F_M^{(α)}`. -/
def pmfhtBasisMatrix (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (hb : ∀ i, 0 < b i)
    (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (i : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun r c ↦ pmfhtMatrix H b hb hH (-α) r i * pmfhtMatrix H b hb hH α i c
@[simp] theorem pmfhtBasisMatrix_apply (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (i r c : Fin N) :
    pmfhtBasisMatrix H b hb hH α i r c =
      pmfhtMatrix H b hb hH (-α) r i * pmfhtMatrix H b hb hH α i c := by rfl

/-- Outer-product representation `W_i = w_i \hat{w}_iᵀ`. -/
theorem pmfhtBasisMatrix_eq_vecMulVec (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (i : Fin N) :
    pmfhtBasisMatrix H b hb hH α i = Matrix.vecMulVec (fun r ↦ pmfhtMatrix H b hb hH (-α) r i)
      (fun c ↦ (pmfhtMatrix H b hb hH α)ᵀ c i) := by ext r c; simp [Matrix.vecMulVec_apply]

/-- Rank-one basis decomposition `F_M^{(-α)} diag(h) F_M^{(α)} = ∑_i h_i W_i`. -/
theorem pmfhtMatrix_diag_eq_sum_basisMatrix (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (h : Fin N → ℂ) :
    pmfhtMatrix H b hb hH (-α) * Matrix.diagonal h * pmfhtMatrix H b hb hH α =
      ∑ i : Fin N, h i • pmfhtBasisMatrix H b hb hH α i := by
  ext r c; rw [Matrix.mul_apply, Matrix.sum_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.smul_apply, pmfhtBasisMatrix_apply, smul_eq_mul]; ring

@[simp] theorem pmfhtBasisMatrix_conjTranspose (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (i : Fin N) :
    (pmfhtBasisMatrix H b hb hH α i)ᴴ = pmfhtBasisMatrix H b hb hH α i := by
  ext r c; rw [Matrix.conjTranspose_apply, pmfhtBasisMatrix_apply, pmfhtBasisMatrix_apply,
    pmfhtMatrix_neg_eq_conjTranspose hb hH α]; simp [Matrix.conjTranspose_apply, mul_comm]

/-- Each fractional harmonic basis matrix `W_i` is Hermitian. -/
theorem isHermitian_pmfhtBasisMatrix (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (i : Fin N) :
    (pmfhtBasisMatrix H b hb hH α i).IsHermitian := pmfhtBasisMatrix_conjTranspose H b hb hH α i

/-- Mutual orthogonality and idempotence `W_i W_j = δ_{ij} W_i` of the basis matrices. -/
theorem pmfhtBasisMatrix_mul (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (i j : Fin N) :
    pmfhtBasisMatrix H b hb hH α i * pmfhtBasisMatrix H b hb hH α j =
      if i = j then pmfhtBasisMatrix H b hb hH α i else 0 := by
  ext r c; rw [Matrix.mul_apply]
  have hsum : ∑ k : Fin N, pmfhtBasisMatrix H b hb hH α i r k *
        pmfhtBasisMatrix H b hb hH α j k c = pmfhtMatrix H b hb hH (-α) r i *
        (pmfhtMatrix H b hb hH α * pmfhtMatrix H b hb hH (-α)) i j *
        pmfhtMatrix H b hb hH α j c := by
    simp only [pmfhtBasisMatrix_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, pmfhtMatrix_add hb hH α (-α), add_neg_cancel, pmfhtMatrix_zero hb hH]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

@[simp] theorem pmfhtBasisMatrix_mul_self (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (i : Fin N) :
    pmfhtBasisMatrix H b hb hH α i * pmfhtBasisMatrix H b hb hH α i =
      pmfhtBasisMatrix H b hb hH α i := by simp [pmfhtBasisMatrix_mul]

/-- Resolution of the identity `∑_i W_i = I` by the fractional harmonic basis matrices. -/
theorem sum_pmfhtBasisMatrix (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) :
    ∑ i : Fin N, pmfhtBasisMatrix H b hb hH α i = 1 := by
  have h := pmfhtMatrix_diag_eq_sum_basisMatrix H b hb hH α (fun _ ↦ 1)
  simp only [Matrix.diagonal_one, Matrix.mul_one, one_smul] at h
  rw [← h, pmfhtMatrix_add hb hH (-α) α, neg_add_cancel, pmfhtMatrix_zero hb hH]

end FractionalDomainFiltering

/-! ### 3. Unweighted and Mass-Weighted Normal Equations and Optimal Filtering -/

section NormalEquations

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

private def lsDesign (A : Fin N → Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ := Matrix.of fun r i ↦ (A i *ᵥ v) r
private lemma lsDesign_mulVec (A : Fin N → Matrix (Fin N) (Fin N) ℂ) (v h : Fin N → ℂ) :
    lsDesign A v *ᵥ h = ∑ i : Fin N, h i • (A i *ᵥ v) := by
  ext r; simp [lsDesign, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
private lemma isSqIntegrableVec_lsDesign {μ : Measure Ω} {y : Ω → Fin N → ℂ}
    (A : Fin N → Matrix (Fin N) (Fin N) ℂ) (hy : IsSqIntegrableVec μ y) (h : Fin N → ℂ) :
    IsSqIntegrableVec μ (fun ω ↦ lsDesign A (y ω) *ᵥ h) :=
  fun r ↦ memLp_sum_finset Finset.univ fun i _ ↦ ((hy.mulVec (A i)) r).mul_const (h i)
private def lsMatrixT (μ : Measure Ω) (A : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (y : Ω → Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ ∫ ω, ((lsDesign A (y ω))ᴴ * lsDesign A (y ω)) i j ∂μ
private def lsVecQ (μ : Measure Ω) (A : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (x y : Ω → Fin N → ℂ) : Fin N → ℂ := fun i ↦ ∫ ω, ((lsDesign A (y ω))ᴴ *ᵥ x ω) i ∂μ
private def lsMSE (μ : Measure Ω) (A : Fin N → Matrix (Fin N) (Fin N) ℂ)
    (x y : Ω → Fin N → ℂ) (h : Fin N → ℂ) : ℝ :=
  ∫ ω, ‖WithLp.toLp 2 ((∑ i : Fin N, h i • (A i *ᵥ y ω)) - x ω)‖ ^ 2 ∂μ
private lemma integrable_lsT {μ : Measure Ω} {y : Ω → Fin N → ℂ}
    (A : Fin N → Matrix (Fin N) (Fin N) ℂ) (hy : IsSqIntegrableVec μ y) (i j : Fin N) :
    Integrable (fun ω ↦ ((lsDesign A (y ω))ᴴ * lsDesign A (y ω)) i j) μ :=
  integrable_sum_finset Finset.univ fun r _ ↦
    integrable_star_mul_coord (hy.mulVec (A i)) (hy.mulVec (A j)) r r
private lemma integrable_lsQ {μ : Measure Ω} {x y : Ω → Fin N → ℂ}
    (A : Fin N → Matrix (Fin N) (Fin N) ℂ) (hx : IsSqIntegrableVec μ x)
    (hy : IsSqIntegrableVec μ y) (i : Fin N) :
    Integrable (fun ω ↦ ((lsDesign A (y ω))ᴴ *ᵥ x ω) i) μ :=
  integrable_sum_finset Finset.univ fun r _ ↦ integrable_star_mul_coord (hy.mulVec (A i)) hx r r

private lemma norm_sq_toLp_re (w : Fin N → ℂ) : ‖WithLp.toLp 2 w‖ ^ 2 = (star w ⬝ᵥ w).re := by
  rw [EuclideanSpace.norm_sq_eq]
  have h : star w ⬝ᵥ w = ∑ r : Fin N, ((‖w r‖ ^ 2 : ℝ) : ℂ) := Finset.sum_congr rfl fun r _ ↦ by
    simp only [Pi.star_apply]; rw [mul_comm, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  rw [h, Complex.re_sum]; exact Finset.sum_congr rfl fun _ _ ↦ Complex.ofReal_re _

private lemma lsMSE_pythagorean {μ : Measure Ω} {x y : Ω → Fin N → ℂ}
    (A : Fin N → Matrix (Fin N) (Fin N) ℂ) (hx : IsSqIntegrableVec μ x)
    (hy : IsSqIntegrableVec μ y) {h₀ : Fin N → ℂ}
    (hnorm : lsMatrixT μ A y *ᵥ h₀ = lsVecQ μ A x y) (h : Fin N → ℂ) :
    lsMSE μ A x y h = lsMSE μ A x y h₀ +
      ∫ ω, ‖WithLp.toLp 2 (lsDesign A (y ω) *ᵥ (h - h₀))‖ ^ 2 ∂μ := by
  let d := h - h₀
  let e₀ : Ω → Fin N → ℂ := fun ω ↦ lsDesign A (y ω) *ᵥ h₀ - x ω
  let v : Ω → Fin N → ℂ := fun ω ↦ lsDesign A (y ω) *ᵥ d
  have he₀ : IsSqIntegrableVec μ e₀ := (isSqIntegrableVec_lsDesign A hy h₀).sub hx
  have hv : IsSqIntegrableVec μ v := isSqIntegrableVec_lsDesign A hy d
  have hint_e₀ : Integrable (fun ω ↦ ‖WithLp.toLp 2 (e₀ ω)‖ ^ 2) μ := by
    simpa [EuclideanSpace.norm_sq_eq] using
      integrable_sum_finset Finset.univ fun r _ ↦ integrable_norm_sq_coord he₀ r
  have hint_v : Integrable (fun ω ↦ ‖WithLp.toLp 2 (v ω)‖ ^ 2) μ := by
    simpa [EuclideanSpace.norm_sq_eq] using
      integrable_sum_finset Finset.univ fun r _ ↦ integrable_norm_sq_coord hv r
  have hint_c1 : Integrable (fun ω ↦ star (e₀ ω) ⬝ᵥ v ω) μ :=
    integrable_sum_finset Finset.univ fun r _ ↦ integrable_star_mul_coord he₀ hv r r
  have hint_c2 : Integrable (fun ω ↦ star (v ω) ⬝ᵥ e₀ ω) μ :=
    integrable_sum_finset Finset.univ fun r _ ↦ integrable_star_mul_coord hv he₀ r r
  have hint_cr : Integrable (fun ω ↦ (star (e₀ ω) ⬝ᵥ v ω + star (v ω) ⬝ᵥ e₀ ω).re) μ :=
    Complex.reCLM.integrable_comp (hint_c1.add hint_c2)
  have hc0 : ∫ ω, star (v ω) ⬝ᵥ e₀ ω ∂μ = 0 := by
    have hpt : (fun ω ↦ star (v ω) ⬝ᵥ e₀ ω) = fun ω ↦ ∑ i : Fin N, star (d i) *
        ((∑ j : Fin N, ((lsDesign A (y ω))ᴴ * lsDesign A (y ω)) i j * h₀ j) -
          ((lsDesign A (y ω))ᴴ *ᵥ x ω) i) := by
      ext ω; change star (lsDesign A (y ω) *ᵥ d) ⬝ᵥ e₀ ω = _
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
      simp only [e₀, Matrix.mulVec_sub, Matrix.mulVec_mulVec]; rfl
    have hterm : ∀ i : Fin N, Integrable (fun ω ↦
        (∑ j : Fin N, ((lsDesign A (y ω))ᴴ * lsDesign A (y ω)) i j * h₀ j) -
          ((lsDesign A (y ω))ᴴ *ᵥ x ω) i) μ := fun i ↦
      (integrable_sum_finset Finset.univ fun j _ ↦
        (integrable_lsT A hy i j).mul_const (h₀ j)).sub (integrable_lsQ A hx hy i)
    rw [hpt, integral_sum_finset Finset.univ (fun i _ ↦ (hterm i).const_mul (star (d i)))]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hsub : (∫ ω, ((∑ j : Fin N, ((lsDesign A (y ω))ᴴ * lsDesign A (y ω)) i j * h₀ j) -
        ((lsDesign A (y ω))ᴴ *ᵥ x ω) i) ∂μ) =
        (∫ ω, (∑ j : Fin N, ((lsDesign A (y ω))ᴴ * lsDesign A (y ω)) i j * h₀ j) ∂μ) -
          ∫ ω, ((lsDesign A (y ω))ᴴ *ᵥ x ω) i ∂μ :=
      integral_sub (integrable_sum_finset Finset.univ fun j _ ↦
        (integrable_lsT A hy i j).mul_const (h₀ j)) (integrable_lsQ A hx hy i)
    rw [integral_const_mul, hsub,
      integral_sum_finset Finset.univ fun j _ ↦ (integrable_lsT A hy i j).mul_const (h₀ j)]
    have hTi : ∑ j : Fin N, (∫ ω, ((lsDesign A (y ω))ᴴ * lsDesign A (y ω)) i j * h₀ j ∂μ) =
        (lsMatrixT μ A y *ᵥ h₀) i := by
      simp only [lsMatrixT, Matrix.mulVec, dotProduct, Matrix.of_apply, integral_mul_const]
    rw [hTi, congrFun hnorm i, lsVecQ, sub_self, mul_zero]
  have hc0' : ∫ ω, star (e₀ ω) ⬝ᵥ v ω ∂μ = 0 := by
    have hpt : (fun ω ↦ star (e₀ ω) ⬝ᵥ v ω) = fun ω ↦ conj (star (v ω) ⬝ᵥ e₀ ω) := by
      ext ω; simp [dotProduct, mul_comm]
    rw [hpt, integral_conj, hc0, map_zero]
  have hexp : (fun ω ↦ ‖WithLp.toLp 2 ((∑ i : Fin N, h i • (A i *ᵥ y ω)) - x ω)‖ ^ 2) =
      fun ω ↦ ‖WithLp.toLp 2 (e₀ ω)‖ ^ 2 +
        ((star (e₀ ω) ⬝ᵥ v ω + star (v ω) ⬝ᵥ e₀ ω).re + ‖WithLp.toLp 2 (v ω)‖ ^ 2) := by
    ext ω; rw [← lsDesign_mulVec A (y ω) h]
    have hsp : lsDesign A (y ω) *ᵥ h - x ω = e₀ ω + v ω := by simp [e₀, v, d, Matrix.mulVec_sub]
    rw [hsp, norm_sq_toLp_re, norm_sq_toLp_re (e₀ ω), norm_sq_toLp_re (v ω), star_add,
      add_dotProduct, dotProduct_add, dotProduct_add]; simp only [← Complex.add_re]; congr 1; ring
  have he₀_eq : (fun ω ↦ ‖WithLp.toLp 2 ((∑ i : Fin N, h₀ i • (A i *ᵥ y ω)) - x ω)‖ ^ 2) =
      fun ω ↦ ‖WithLp.toLp 2 (e₀ ω)‖ ^ 2 := funext fun ω ↦ by rw [← lsDesign_mulVec A (y ω) h₀]
  have ha1 := integral_add hint_e₀ (hint_cr.add hint_v); have ha2 := integral_add hint_cr hint_v
  have ha3 := integral_add hint_c1 hint_c2; dsimp only [Pi.add_apply] at ha1 ha2 ha3
  have hre : (∫ ω, (star (e₀ ω) ⬝ᵥ v ω + star (v ω) ⬝ᵥ e₀ ω).re ∂μ) =
      (∫ ω, (star (e₀ ω) ⬝ᵥ v ω + star (v ω) ⬝ᵥ e₀ ω) ∂μ).re :=
    Complex.reCLM.integral_comp_comm (hint_c1.add hint_c2)
  rw [lsMSE, lsMSE, hexp, he₀_eq, ha1, ha2, hre, ha3, hc0', hc0]; simp [v, d]

private lemma lsMSE_eq_min_iff {μ : Measure Ω} {x y : Ω → Fin N → ℂ}
    (A : Fin N → Matrix (Fin N) (Fin N) ℂ) (hx : IsSqIntegrableVec μ x)
    (hy : IsSqIntegrableVec μ y) (hT : IsUnit (lsMatrixT μ A y)) {h₀ : Fin N → ℂ}
    (hnorm : lsMatrixT μ A y *ᵥ h₀ = lsVecQ μ A x y) (h : Fin N → ℂ) :
    lsMSE μ A x y h = lsMSE μ A x y h₀ ↔ h = h₀ := by
  refine ⟨fun hEq ↦ ?_, fun hh ↦ hh ▸ rfl⟩
  let d := h - h₀; have hv := isSqIntegrableVec_lsDesign A hy d
  have hint0 : ∑ r : Fin N, ∫ ω, ‖(lsDesign A (y ω) *ᵥ d) r‖ ^ 2 ∂μ = 0 := by
    have hpyth := lsMSE_pythagorean A hx hy hnorm h
    have h0 : ∫ ω, ‖WithLp.toLp 2 (lsDesign A (y ω) *ᵥ d)‖ ^ 2 ∂μ = 0 := by linarith
    rwa [show (fun ω ↦ ‖WithLp.toLp 2 (lsDesign A (y ω) *ᵥ d)‖ ^ 2) =
        fun ω ↦ ∑ r : Fin N, ‖(lsDesign A (y ω) *ᵥ d) r‖ ^ 2 from
        funext fun _ ↦ EuclideanSpace.norm_sq_eq _,
      integral_sum_finset Finset.univ (fun r _ ↦ integrable_norm_sq_coord hv r)] at h0
  have hcoord_ae : ∀ r : Fin N, ∀ᵐ ω ∂μ, (lsDesign A (y ω) *ᵥ d) r = 0 := fun r ↦ by
    have hnn : ∀ k ∈ (Finset.univ : Finset (Fin N)),
        0 ≤ ∫ ω, ‖(lsDesign A (y ω) *ᵥ d) k‖ ^ 2 ∂μ :=
      fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hr0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hint0 r (Finset.mem_univ r)
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (integrable_norm_sq_coord hv r)).mp hr0] with ω hω
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hω)
  have hvec_ae : ∀ᵐ ω ∂μ, lsDesign A (y ω) *ᵥ d = 0 :=
    (Filter.eventually_all.mpr hcoord_ae).mono fun _ hω ↦ funext hω
  have hTd : lsMatrixT μ A y *ᵥ d = 0 := by
    ext i; rw [Pi.zero_apply]
    have hTi : (lsMatrixT μ A y *ᵥ d) i =
        ∫ ω, ((lsDesign A (y ω))ᴴ *ᵥ (lsDesign A (y ω) *ᵥ d)) i ∂μ := by
      have hrew : (fun ω ↦ ((lsDesign A (y ω))ᴴ *ᵥ (lsDesign A (y ω) *ᵥ d)) i) =
          fun ω ↦ ∑ j : Fin N, ((lsDesign A (y ω))ᴴ * lsDesign A (y ω)) i j * d j := by
        ext ω; rw [Matrix.mulVec_mulVec]; rfl
      rw [hrew, integral_sum_finset Finset.univ
        (fun j _ ↦ (integrable_lsT A hy i j).mul_const (d j))]
      simp only [lsMatrixT, Matrix.mulVec, dotProduct, Matrix.of_apply, integral_mul_const]
    rw [hTi]; refine integral_eq_zero_of_ae ?_; filter_upwards [hvec_ae] with ω hω; simp [hω]
  have hd0 : d = 0 := by
    rw [← Matrix.one_mulVec d, ← (mul_inv_of_isUnit hT).2, ← Matrix.mulVec_mulVec, hTd,
      Matrix.mulVec_zero]
  exact sub_eq_zero.mp hd0

/-- Unweighted fractional-domain MSE objective `𝔼{‖∑_i h_i W_i y - x‖₂²}`. -/
def unweightedFilterMSE (μ : Measure Ω) (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (x y : Ω → Fin N → ℂ) (h : Fin N → ℂ) : ℝ :=
  ∫ ω, ‖WithLp.toLp 2 ((∑ i : Fin N, h i • (pmfhtBasisMatrix H b hb hH α i *ᵥ y ω)) - x ω)‖ ^ 2 ∂μ
theorem unweightedFilterMSE_def (μ : Measure Ω) (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (x y : Ω → Fin N → ℂ) (h : Fin N → ℂ) :
    unweightedFilterMSE μ H b hb hH α x y h = ∫ ω, ‖WithLp.toLp 2
      ((∑ i : Fin N, h i • (pmfhtBasisMatrix H b hb hH α i *ᵥ y ω)) - x ω)‖ ^ 2 ∂μ := by rfl

/-- Unweighted cross-statistics design matrix `S(y) = [W_1 y, ..., W_N y]`. -/
def unweightedDesignMatrix (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (hb : ∀ i, 0 < b i)
    (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (yVec : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun r i ↦ (pmfhtBasisMatrix H b hb hH α i *ᵥ yVec) r
@[simp] theorem unweightedDesignMatrix_apply (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (yVec : Fin N → ℂ) (r i : Fin N) :
    unweightedDesignMatrix H b hb hH α yVec r i =
      (pmfhtBasisMatrix H b hb hH α i *ᵥ yVec) r := by rfl

/-- Unweighted normal-equation Gram matrix `T = 𝔼{Sᴴ S}` with `S_i = W_i y`. -/
def unweightedMatrixT (μ : Measure Ω) (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (y : Ω → Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ ∫ ω, ((unweightedDesignMatrix H b hb hH α (y ω))ᴴ *
    unweightedDesignMatrix H b hb hH α (y ω)) i j ∂μ
@[simp] theorem unweightedMatrixT_apply (μ : Measure Ω) (H : Matrix (Fin N) (Fin N) ℝ)
    (b : Fin N → ℝ) (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (y : Ω → Fin N → ℂ) (i j : Fin N) :
    unweightedMatrixT μ H b hb hH α y i j = ∫ ω, ((unweightedDesignMatrix H b hb hH α (y ω))ᴴ *
      unweightedDesignMatrix H b hb hH α (y ω)) i j ∂μ := by rfl

/-- Unweighted normal-equation cross-correlation vector `q = 𝔼{Sᴴ x}` with `S_i = W_i y`. -/
def unweightedVecQ (μ : Measure Ω) (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (x y : Ω → Fin N → ℂ) : Fin N → ℂ :=
  fun i ↦ ∫ ω, ((unweightedDesignMatrix H b hb hH α (y ω))ᴴ *ᵥ x ω) i ∂μ
@[simp] theorem unweightedVecQ_apply (μ : Measure Ω) (H : Matrix (Fin N) (Fin N) ℝ)
    (b : Fin N → ℝ) (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (x y : Ω → Fin N → ℂ) (i : Fin N) :
    unweightedVecQ μ H b hb hH α x y i =
      ∫ ω, ((unweightedDesignMatrix H b hb hH α (y ω))ᴴ *ᵥ x ω) i ∂μ := by rfl

/-- Unweighted optimal filter coefficient vector `h^{(opt)} = T⁻¹ q`. -/
def algOptimalFilterCoeffs (μ : Measure Ω) (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (x y : Ω → Fin N → ℂ) : Fin N → ℂ :=
  (unweightedMatrixT μ H b hb hH α y)⁻¹ *ᵥ unweightedVecQ μ H b hb hH α x y
theorem algOptimalFilterCoeffs_def (μ : Measure Ω) (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (x y : Ω → Fin N → ℂ) :
    algOptimalFilterCoeffs μ H b hb hH α x y =
      (unweightedMatrixT μ H b hb hH α y)⁻¹ *ᵥ unweightedVecQ μ H b hb hH α x y := by rfl

/-- Unweighted diagonal spectral filter matrix `Γ^{(opt)} = diag(h^{(opt)})`. -/
def algOptimalFilterMatrix (μ : Measure Ω) (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (x y : Ω → Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (algOptimalFilterCoeffs μ H b hb hH α x y)
theorem algOptimalFilterMatrix_def (μ : Measure Ω) (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (x y : Ω → Fin N → ℂ) :
    algOptimalFilterMatrix μ H b hb hH α x y =
      Matrix.diagonal (algOptimalFilterCoeffs μ H b hb hH α x y) := by rfl

/-- Reconstructed spatial output `\tilde{x} = B^{-1/2} F_M^{(-α)} Γ^{(opt)} F_M^{(α)} B^{1/2} y`
produced from `algOptimalFilterMatrix`. -/
def algOptimalFilteredSignal (μ : Measure Ω) (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (x y : Ω → Fin N → ℂ) (yVec : Fin N → ℂ) : Fin N → ℂ :=
  pmfhtFilter H b hb hH α (algOptimalFilterMatrix μ H b hb hH α x y) yVec

/-- Normal equation `T h^{(opt)} = q` for `algOptimalFilterCoeffs` when `T` is invertible. -/
theorem algOptimalFilterCoeffs_normal_eq (μ : Measure Ω) (H : Matrix (Fin N) (Fin N) ℝ)
    (b : Fin N → ℝ) (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (x y : Ω → Fin N → ℂ) (hT : IsUnit (unweightedMatrixT μ H b hb hH α y)) :
    unweightedMatrixT μ H b hb hH α y *ᵥ algOptimalFilterCoeffs μ H b hb hH α x y =
      unweightedVecQ μ H b hb hH α x y := by
  rw [algOptimalFilterCoeffs_def, Matrix.mulVec_mulVec, (mul_inv_of_isUnit hT).1,
    Matrix.one_mulVec]

/-- Global optimality and uniqueness of `algOptimalFilterCoeffs` for `unweightedFilterMSE`. -/
theorem algOptimalFilterCoeffs_optimal (μ : Measure Ω)
    (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (hb : ∀ i, 0 < b i)
    (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) {x y : Ω → Fin N → ℂ}
    (hx : IsSqIntegrableVec μ x) (hy : IsSqIntegrableVec μ y)
    (hT : IsUnit (unweightedMatrixT μ H b hb hH α y)) :
    (∀ h : Fin N → ℂ,
      unweightedFilterMSE μ H b hb hH α x y (algOptimalFilterCoeffs μ H b hb hH α x y) ≤
        unweightedFilterMSE μ H b hb hH α x y h) ∧
    (∀ h : Fin N → ℂ,
      unweightedFilterMSE μ H b hb hH α x y h =
        unweightedFilterMSE μ H b hb hH α x y (algOptimalFilterCoeffs μ H b hb hH α x y) ↔
      h = algOptimalFilterCoeffs μ H b hb hH α x y) := by
  let A := pmfhtBasisMatrix H b hb hH α
  have hnorm : lsMatrixT μ A y *ᵥ algOptimalFilterCoeffs μ H b hb hH α x y = lsVecQ μ A x y :=
    algOptimalFilterCoeffs_normal_eq μ H b hb hH α x y hT
  refine ⟨fun h ↦ ?_, fun h ↦ lsMSE_eq_min_iff A hx hy hT hnorm h⟩
  change lsMSE μ A x y (algOptimalFilterCoeffs μ H b hb hH α x y) ≤ lsMSE μ A x y h
  rw [lsMSE_pythagorean A hx hy hnorm h]
  linarith [integral_nonneg (μ := μ) fun ω ↦ sq_nonneg
    ‖WithLp.toLp 2 (lsDesign A (y ω) *ᵥ (h - algOptimalFilterCoeffs μ H b hb hH α x y))‖]

/-- Under uniform Voronoi mass weights `b_i = c > 0`, `pmfhtFilterMSE` at `diag(h)` coincides
with `unweightedFilterMSE` at `h`. -/
theorem pmfhtFilterMSE_eq_unweightedFilterMSE_of_const (μ : Measure Ω)
    (H : Matrix (Fin N) (Fin N) ℝ) {c : ℝ} (hc : 0 < c)
    (hH : Hᵀ * massMatrix (fun _ ↦ c) * H = 1) (α : ℝ) (x y : Ω → Fin N → ℂ) (h : Fin N → ℂ) :
    pmfhtFilterMSE μ H (fun _ ↦ c) (fun _ ↦ hc) hH α x y (Matrix.diagonal h) =
      unweightedFilterMSE μ H (fun _ ↦ c) (fun _ ↦ hc) hH α x y h := by
  rw [pmfhtFilterMSE_def, unweightedFilterMSE_def]
  refine congrArg (fun f : Ω → ℝ ↦ ∫ ω, f ω ∂μ) (funext fun ω ↦ ?_)
  have hB1 : massMatrixSqrtC (N := N) (fun _ ↦ c) = (Real.sqrt c : ℂ) • 1 := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hB2 : massMatrixInvSqrtC (N := N) (fun _ ↦ c) = ((Real.sqrt c)⁻¹ : ℂ) • 1 := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hsc : (Real.sqrt c : ℂ) * ((Real.sqrt c)⁻¹ : ℂ) = 1 :=
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne')
  have hfil : pmfhtFilter H (fun _ ↦ c) (fun _ ↦ hc) hH α (Matrix.diagonal h) (y ω) =
      ∑ i : Fin N, h i • (pmfhtBasisMatrix H (fun _ ↦ c) (fun _ ↦ hc) hH α i *ᵥ y ω) := by
    rw [pmfhtFilter_def, pmfhtFilterOp_def, hB1, hB2]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
      hsc, one_smul]
    rw [pmfhtMatrix_diag_eq_sum_basisMatrix, Matrix.sum_mulVec]
    exact Finset.sum_congr rfl fun _ _ ↦ Matrix.smul_mulVec _ _ _
  rw [hfil]

/-- Under uniform Voronoi mass weights `b_i = c > 0`, `algOptimalFilterMatrix` globally minimizes
`pmfhtFilterMSE` over `diagonalFilterSet N`. -/
theorem algOptimalFilterMatrix_optimal_of_const (μ : Measure Ω)
    (H : Matrix (Fin N) (Fin N) ℝ) {c : ℝ} (hc : 0 < c)
    (hH : Hᵀ * massMatrix (fun _ ↦ c) * H = 1) (α : ℝ) {x y : Ω → Fin N → ℂ}
    (hx : IsSqIntegrableVec μ x) (hy : IsSqIntegrableVec μ y)
    (hT : IsUnit (unweightedMatrixT μ H (fun _ ↦ c) (fun _ ↦ hc) hH α y))
    {Γ : Matrix (Fin N) (Fin N) ℂ} (hΓ : Γ ∈ diagonalFilterSet N) :
    pmfhtFilterMSE μ H (fun _ ↦ c) (fun _ ↦ hc) hH α x y
        (algOptimalFilterMatrix μ H (fun _ ↦ c) (fun _ ↦ hc) hH α x y) ≤
      pmfhtFilterMSE μ H (fun _ ↦ c) (fun _ ↦ hc) hH α x y Γ := by
  obtain ⟨h, rfl⟩ := (mem_diagonalFilterSet_iff Γ).mp hΓ
  rw [algOptimalFilterMatrix_def, pmfhtFilterMSE_eq_unweightedFilterMSE_of_const μ H hc hH α x y,
    pmfhtFilterMSE_eq_unweightedFilterMSE_of_const μ H hc hH α x y]
  exact (algOptimalFilterCoeffs_optimal μ H (fun _ ↦ c) (fun _ ↦ hc) hH α hx hy hT).1 h

/-- Mass-weighted fractional harmonic basis matrix `\tilde{W}_i = B^{-1/2} W_i B^{1/2}`
governing the spatial action of a diagonal spectral multiplier under general Voronoi weights. -/
def weightedBasisMatrix (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (hb : ∀ i, 0 < b i)
    (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (i : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  massMatrixInvSqrtC b * pmfhtBasisMatrix H b hb hH α i * massMatrixSqrtC b
theorem weightedBasisMatrix_def (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (hb : ∀ i, 0 < b i)
    (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (i : Fin N) :
    weightedBasisMatrix H b hb hH α i =
      massMatrixInvSqrtC b * pmfhtBasisMatrix H b hb hH α i * massMatrixSqrtC b := by rfl

/-- Exact spatial basis expansion of `pmfhtFilter` at `diag(h)` in terms of
`weightedBasisMatrix`. -/
theorem pmfhtFilter_diagonal_eq_sum (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (h v : Fin N → ℂ) :
    pmfhtFilter H b hb hH α (Matrix.diagonal h) v =
      ∑ i : Fin N, h i • (weightedBasisMatrix H b hb hH α i *ᵥ v) := by
  have hop : pmfhtFilterOp H b hb hH α (Matrix.diagonal h) =
      ∑ i : Fin N, h i • weightedBasisMatrix H b hb hH α i := by
    have ha : pmfhtFilterOp H b hb hH α (Matrix.diagonal h) = massMatrixInvSqrtC b *
        (pmfhtMatrix H b hb hH (-α) * Matrix.diagonal h * pmfhtMatrix H b hb hH α) *
        massMatrixSqrtC b := by rw [pmfhtFilterOp_def]; simp only [Matrix.mul_assoc]
    rw [ha, pmfhtMatrix_diag_eq_sum_basisMatrix, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
  rw [pmfhtFilter_def, hop, Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun _ _ ↦ Matrix.smul_mulVec _ _ _

/-- Mass-weighted design matrix `\tilde{S}(y) = [\tilde{W}_1 y, ..., \tilde{W}_N y]`. -/
def weightedDesignMatrix (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (hb : ∀ i, 0 < b i)
    (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (yVec : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun r i ↦ (weightedBasisMatrix H b hb hH α i *ᵥ yVec) r
@[simp] theorem weightedDesignMatrix_apply (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (yVec : Fin N → ℂ) (r i : Fin N) :
    weightedDesignMatrix H b hb hH α yVec r i =
      (weightedBasisMatrix H b hb hH α i *ᵥ yVec) r := by rfl

/-- Mass-weighted normal-equation Gram matrix `\tilde{T} = 𝔼{\tilde{S}ᴴ \tilde{S}}`. -/
def weightedMatrixT (μ : Measure Ω) (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) (y : Ω → Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ ∫ ω, ((weightedDesignMatrix H b hb hH α (y ω))ᴴ *
    weightedDesignMatrix H b hb hH α (y ω)) i j ∂μ
@[simp] theorem weightedMatrixT_apply (μ : Measure Ω) (H : Matrix (Fin N) (Fin N) ℝ)
    (b : Fin N → ℝ) (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (y : Ω → Fin N → ℂ) (i j : Fin N) :
    weightedMatrixT μ H b hb hH α y i j = ∫ ω, ((weightedDesignMatrix H b hb hH α (y ω))ᴴ *
      weightedDesignMatrix H b hb hH α (y ω)) i j ∂μ := by rfl

/-- Mass-weighted normal-equation cross-correlation vector `\tilde{q} = 𝔼{\tilde{S}ᴴ x}`. -/
def weightedVecQ (μ : Measure Ω) (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (x y : Ω → Fin N → ℂ) : Fin N → ℂ :=
  fun i ↦ ∫ ω, ((weightedDesignMatrix H b hb hH α (y ω))ᴴ *ᵥ x ω) i ∂μ
@[simp] theorem weightedVecQ_apply (μ : Measure Ω) (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (x y : Ω → Fin N → ℂ) (i : Fin N) :
    weightedVecQ μ H b hb hH α x y i =
      ∫ ω, ((weightedDesignMatrix H b hb hH α (y ω))ᴴ *ᵥ x ω) i ∂μ := by rfl

/-- Exact optimal filter coefficient vector `\tilde{h}^{(opt)} = \tilde{T}⁻¹ \tilde{q}`
minimizing `pmfhtFilterMSE` over all diagonal spectral filters. -/
def exactOptimalFilterCoeffs (μ : Measure Ω) (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (x y : Ω → Fin N → ℂ) : Fin N → ℂ :=
  (weightedMatrixT μ H b hb hH α y)⁻¹ *ᵥ weightedVecQ μ H b hb hH α x y
theorem exactOptimalFilterCoeffs_def (μ : Measure Ω) (H : Matrix (Fin N) (Fin N) ℝ)
    (b : Fin N → ℝ) (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (x y : Ω → Fin N → ℂ) :
    exactOptimalFilterCoeffs μ H b hb hH α x y =
      (weightedMatrixT μ H b hb hH α y)⁻¹ *ᵥ weightedVecQ μ H b hb hH α x y := by rfl

/-- Exact optimal diagonal spectral filter matrix `diag(\tilde{h}^{(opt)})`. -/
def exactOptimalFilterMatrix (μ : Measure Ω) (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (x y : Ω → Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (exactOptimalFilterCoeffs μ H b hb hH α x y)
theorem exactOptimalFilterMatrix_def (μ : Measure Ω) (H : Matrix (Fin N) (Fin N) ℝ)
    (b : Fin N → ℝ) (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (x y : Ω → Fin N → ℂ) :
    exactOptimalFilterMatrix μ H b hb hH α x y =
      Matrix.diagonal (exactOptimalFilterCoeffs μ H b hb hH α x y) := by rfl

/-- Reconstructed spatial output produced by `exactOptimalFilterMatrix`. -/
def exactOptimalFilteredSignal (μ : Measure Ω) (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ)
    (x y : Ω → Fin N → ℂ) (yVec : Fin N → ℂ) : Fin N → ℂ :=
  pmfhtFilter H b hb hH α (exactOptimalFilterMatrix μ H b hb hH α x y) yVec

/-- Exact normal equation, global optimality over `diagonalFilterSet N`, and uniqueness of
`exactOptimalFilterCoeffs` for `pmfhtFilterMSE` under arbitrary positive Voronoi weights `b`. -/
theorem exactOptimalFilterMatrix_optimal (μ : Measure Ω)
    (H : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (hb : ∀ i, 0 < b i)
    (hH : Hᵀ * massMatrix b * H = 1) (α : ℝ) {x y : Ω → Fin N → ℂ}
    (hx : IsSqIntegrableVec μ x) (hy : IsSqIntegrableVec μ y)
    (hT : IsUnit (weightedMatrixT μ H b hb hH α y)) :
    weightedMatrixT μ H b hb hH α y *ᵥ exactOptimalFilterCoeffs μ H b hb hH α x y =
        weightedVecQ μ H b hb hH α x y ∧
      (∀ Γ ∈ diagonalFilterSet N,
        pmfhtFilterMSE μ H b hb hH α x y (exactOptimalFilterMatrix μ H b hb hH α x y) ≤
          pmfhtFilterMSE μ H b hb hH α x y Γ) ∧
      (∀ h : Fin N → ℂ,
        pmfhtFilterMSE μ H b hb hH α x y (Matrix.diagonal h) =
          pmfhtFilterMSE μ H b hb hH α x y (exactOptimalFilterMatrix μ H b hb hH α x y) ↔
        h = exactOptimalFilterCoeffs μ H b hb hH α x y) := by
  let A := weightedBasisMatrix H b hb hH α
  have hnorm : weightedMatrixT μ H b hb hH α y *ᵥ exactOptimalFilterCoeffs μ H b hb hH α x y =
      weightedVecQ μ H b hb hH α x y := by
    rw [exactOptimalFilterCoeffs_def, Matrix.mulVec_mulVec, (mul_inv_of_isUnit hT).1,
      Matrix.one_mulVec]
  have hmse_eq : ∀ h : Fin N → ℂ,
      pmfhtFilterMSE μ H b hb hH α x y (Matrix.diagonal h) = lsMSE μ A x y h := fun h ↦ by
    rw [pmfhtFilterMSE_def, lsMSE]
    exact congrArg (fun f : Ω → ℝ ↦ ∫ ω, f ω ∂μ)
      (funext fun _ ↦ by rw [pmfhtFilter_diagonal_eq_sum])
  refine ⟨hnorm, fun Γ hΓ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h, rfl⟩ := (mem_diagonalFilterSet_iff Γ).mp hΓ
    rw [exactOptimalFilterMatrix_def, hmse_eq, hmse_eq, lsMSE_pythagorean A hx hy hnorm h]
    linarith [integral_nonneg (μ := μ) fun ω ↦ sq_nonneg
      ‖WithLp.toLp 2 (lsDesign A (y ω) *ᵥ (h - exactOptimalFilterCoeffs μ H b hb hH α x y))‖]
  · rw [exactOptimalFilterMatrix_def, hmse_eq, hmse_eq]; exact lsMSE_eq_min_iff A hx hy hT hnorm h

end NormalEquations

/-! ### 4. Genuine 3D Point-Cloud Counterexample for Non-Uniform Voronoi Weights -/

section Counterexample

private abbrev twoPtP : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![0, EuclideanSpace.single 0 1]
private abbrev twoPtB : Fin 2 → ℝ := ![1, 4]
private abbrev cMatB1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 2]]
private abbrev cMatB2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 2⁻¹]]
private def cMatA : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1 / 5, 2 / 5], ![2 / 5, 4 / 5]]
private def cMatC : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![4 / 5, -2 / 5], ![-2 / 5, 1 / 5]]

private lemma one_sub_cMatA : 1 - cMatA = cMatC := by
  ext r c; fin_cases r <;> fin_cases c <;> norm_num [cMatA, cMatC]
private lemma one_sub_cMatC : 1 - cMatC = cMatA := by
  ext r c; fin_cases r <;> fin_cases c <;> norm_num [cMatA, cMatC]

private lemma two_point_stiffnessOffDiag_pos : 0 < stiffnessOffDiag twoPtP twoPtB 1 0 1 := by
  have hb_ne : ∀ i : Fin 2, twoPtB i ≠ 0 := fun i ↦ by fin_cases i <;> simp [twoPtB]
  have h1 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by
    have hsq : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; norm_num
    nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))]
  have hcov : ∀ i j : Fin 2, dist (twoPtP j) (twoPtP i) ≤ 2 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      norm_num [twoPtP, dist_eq_norm, sub_self, zero_sub, sub_zero, norm_neg, norm_zero, h1]
  have hnb : pointNeighborhood twoPtP 2 0 = Finset.univ := by
    ext j; simp only [mem_pointNeighborhood_iff, Finset.mem_univ, iff_true]; exact hcov 0 j
  have hlhs : 0 < discreteLBOOp twoPtP twoPtB 1 2 (![0, 1]) 0 := by
    rw [discreteLBOOp_def, hnb, Fin.sum_univ_two]
    simp only [twoPtB, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, mul_zero,
      zero_add, sub_zero, mul_one]; positivity
  have hBinv : (massMatrix twoPtB)⁻¹ = Matrix.diagonal ![1, 1 / 4] := Matrix.inv_eq_right_inv
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [massMatrix_apply, twoPtB])
  have hrhs : discreteLBOOp twoPtP twoPtB 1 2 (![0, 1]) 0 =
      stiffnessOffDiag twoPtP twoPtB 1 0 1 := by
    rw [discreteLBOOp_eq_mulVec twoPtP hb_ne 1 2 hcov (![0, 1]), discreteLBOMatrix_def, hBinv]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
  linarith

private lemma outer_eq_cMatA {u : Fin 2 → ℝ} (hnorm : u 0 ^ 2 + u 1 ^ 2 = 1)
    (hu1 : u 1 = 2 * u 0) : Matrix.of (fun r c ↦ ((u r * u c : ℝ) : ℂ)) = cMatA := by
  have hu0 : u 0 ^ 2 = 1 / 5 := by rw [hu1] at hnorm; linear_combination hnorm / 5
  have h00 : u 0 * u 0 = 1 / 5 := by linear_combination hu0
  have h01 : u 0 * u 1 = 2 / 5 := by rw [hu1]; linear_combination 2 * hu0
  have h10 : u 1 * u 0 = 2 / 5 := by rw [hu1]; linear_combination 2 * hu0
  have h11 : u 1 * u 1 = 4 / 5 := by rw [hu1]; linear_combination 4 * hu0
  ext r c; fin_cases r <;> fin_cases c <;>
    norm_num [-Complex.ofReal_mul, cMatA, h00, h01, h10, h11]

private lemma outer_eq_cMatC {u : Fin 2 → ℝ} (hnorm : u 0 ^ 2 + u 1 ^ 2 = 1)
    (hu0 : u 0 = -2 * u 1) : Matrix.of (fun r c ↦ ((u r * u c : ℝ) : ℂ)) = cMatC := by
  have hu1 : u 1 ^ 2 = 1 / 5 := by rw [hu0] at hnorm; linear_combination hnorm / 5
  have h00 : u 0 * u 0 = 4 / 5 := by rw [hu0]; linear_combination 4 * hu1
  have h01 : u 0 * u 1 = -2 / 5 := by rw [hu0]; linear_combination -2 * hu1
  have h10 : u 1 * u 0 = -2 / 5 := by rw [hu0]; linear_combination -2 * hu1
  have h11 : u 1 * u 1 = 1 / 5 := by linear_combination hu1
  ext r c; fin_cases r <;> fin_cases c <;>
    norm_num [-Complex.ofReal_mul, cMatC, h00, h01, h10, h11]

private lemma pmfhtBasisMatrix_two_point_cases {P : Fin 2 → EuclideanSpace ℝ (Fin 3)}
    {b : Fin 2 → ℝ} (hP : P = twoPtP) (hb_eq : b = twoPtB) (hb : ∀ i, 0 < b i) :
    (pmfhtBasisMatrix (pmhbMatrix P b 1) b hb (pmhbMatrix_orthogonality P hb 1) 1 0 = cMatA ∧
      pmfhtBasisMatrix (pmhbMatrix P b 1) b hb (pmhbMatrix_orthogonality P hb 1) 1 1 = cMatC) ∨
    (pmfhtBasisMatrix (pmhbMatrix P b 1) b hb (pmhbMatrix_orthogonality P hb 1) 1 0 = cMatC ∧
      pmfhtBasisMatrix (pmhbMatrix P b 1) b hb
        (pmhbMatrix_orthogonality P hb 1) 1 1 = cMatA) := by
  subst hP; subst hb_eq
  let H := pmhbMatrix twoPtP twoPtB 1; let hH := pmhbMatrix_orthogonality twoPtP hb 1
  let U : Matrix (Fin 2) (Fin 2) ℝ := (pmhtMatrix H twoPtB)ᵀ
  have horth := pmhtMatrix_mem_orthogonalGroup (fun i ↦ (hb i).le) hH
  rw [Matrix.mem_orthogonalGroup_iff] at horth
  have hUtU : Uᵀ * U = 1 := by simpa [U] using horth
  have hHU : pmhbMatrix twoPtP twoPtB 1 = massMatrixInvSqrt twoPtB * U := by
    change H = _; rw [show U = massMatrixSqrt twoPtB * H from pmhtMatrix_transpose_eq H twoPtB,
      ← Matrix.mul_assoc, massMatrixInvSqrt_mul_massMatrixSqrt hb, Matrix.one_mul]
  have hBHU : massMatrix twoPtB * pmhbMatrix twoPtP twoPtB 1 = massMatrixSqrt twoPtB * U := by
    rw [hHU, ← massMatrixSqrt_mul_self (fun i ↦ (hb i).le), Matrix.mul_assoc,
      ← Matrix.mul_assoc (massMatrixSqrt twoPtB) (massMatrixInvSqrt twoPtB),
      massMatrixSqrt_mul_massMatrixInvSqrt hb, Matrix.one_mul]
  have heig : (massMatrixInvSqrt twoPtB * stiffnessMatrix twoPtP twoPtB 1 *
      massMatrixInvSqrt twoPtB) * U =
      -(U * Matrix.diagonal (pmhbEigenvalues twoPtP twoPtB 1)) := by
    have hg := congrArg (massMatrixInvSqrt twoPtB * ·)
      (pmhbMatrix_generalized_eigenproblem twoPtP hb 1)
    rw [hBHU, hHU] at hg
    simpa only [Matrix.mul_neg, ← Matrix.mul_assoc,
      massMatrixInvSqrt_mul_massMatrixSqrt hb, Matrix.one_mul] using hg
  let κ := stiffnessOffDiag twoPtP twoPtB 1 0 1
  have hκ_pos : 0 < κ := two_point_stiffnessOffDiag_pos
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hQ00 : stiffnessMatrix twoPtP twoPtB 1 0 0 = -κ := by
    rw [stiffnessMatrix_apply_diag]
    have her : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    simp [her, κ]
  have hQ11 : stiffnessMatrix twoPtP twoPtB 1 1 1 = -κ := by
    rw [stiffnessMatrix_apply_diag]
    have her : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    simp [her, stiffnessOffDiag_symm _ twoPtB 1 1 0, κ]
  have hQ01 : stiffnessMatrix twoPtP twoPtB 1 0 1 = κ :=
    stiffnessMatrix_apply_ne _ twoPtB 1 (by decide)
  have hQ10 : stiffnessMatrix twoPtP twoPtB 1 1 0 = κ := by
    rw [stiffnessMatrix_apply_ne _ twoPtB 1 (by decide), stiffnessOffDiag_symm]
  have h01_ne : (0 : Fin 2) ≠ 1 := by decide
  have h10_ne : (1 : Fin 2) ≠ 0 := by decide
  have hb0 : twoPtB 0 = 1 := rfl; have hb1 : twoPtB 1 = 4 := rfl
  have h0 := congrFun (congrFun heig 0) 0; have h1 := congrFun (congrFun heig 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, massMatrixInvSqrt_apply, Matrix.diagonal_apply,
    h01_ne, h10_ne, ↓reduceIte, hb0, hb1, Real.sqrt_one, hsqrt4, hQ00, hQ01, hQ10, hQ11,
    Matrix.neg_apply] at h0 h1
  have hnorm0 : U 0 0 ^ 2 + U 1 0 ^ 2 = 1 := by
    have h := congrFun (congrFun hUtU 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.one_apply_eq] at h; linarith
  have hW0_eq : pmfhtBasisMatrix H twoPtB hb hH 1 0 =
      Matrix.of fun r c ↦ ((U r 0 * U c 0 : ℝ) : ℂ) := by
    ext r c; rw [pmfhtBasisMatrix_apply, pmfhtMatrix_neg_eq_conjTranspose hb hH 1,
      pmfhtMatrix_one hb hH, pmhtMatrixC_def]; simp [U, H, Matrix.conjTranspose_apply]
  have hsumW := sum_pmfhtBasisMatrix H twoPtB hb hH 1; rw [Fin.sum_univ_two] at hsumW
  have hW1_sub : pmfhtBasisMatrix H twoPtB hb hH 1 1 =
      1 - pmfhtBasisMatrix H twoPtB hb hH 1 0 := eq_sub_of_add_eq' hsumW
  have hlin : pmhbEigenvalues twoPtP twoPtB 1 0 * (U 0 0 + 2 * U 1 0) = 0 := by linarith
  rcases mul_eq_zero.mp hlin with hlam0 | hrel
  · left
    have hu1 : U 1 0 = 2 * U 0 0 := by
      rw [hlam0] at h0
      linarith [(mul_eq_zero.mp (show κ * (U 1 0 - 2 * U 0 0) = 0 by linarith)).resolve_left
        hκ_pos.ne']
    have hW0 := hW0_eq.trans (outer_eq_cMatA (u := fun r ↦ U r 0) hnorm0 hu1)
    exact ⟨hW0, by rw [hW1_sub, hW0, one_sub_cMatA]⟩
  · right
    have hu0 : U 0 0 = -2 * U 1 0 := by linarith
    have hW0 := hW0_eq.trans (outer_eq_cMatC (u := fun r ↦ U r 0) hnorm0 hu0)
    exact ⟨hW0, by rw [hW1_sub, hW0, one_sub_cMatC]⟩

private def cDesignU (W0 W1 : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun r i ↦ ((if i = 0 then W0 else W1) *ᵥ v) r
private def cDesignW (B1 B2 W0 W1 : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r i ↦ ((B2 * (if i = 0 then W0 else W1) * B1) *ᵥ v) r

private lemma cDesignU_gram {W0 W1 : Matrix (Fin 2) (Fin 2) ℂ}
    (h : (W0 = cMatA ∧ W1 = cMatC) ∨ (W0 = cMatC ∧ W1 = cMatA)) (i j : Fin 2) :
    (2⁻¹ : ℂ) * (((cDesignU W0 W1 ![1, 0])ᴴ * cDesignU W0 W1 ![1, 0]) i j +
      ((cDesignU W0 W1 ![0, 1])ᴴ * cDesignU W0 W1 ![0, 1]) i j) =
    ((2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · rw [show cMatA = Matrix.of ![![1 / 5, 2 / 5], ![2 / 5, 4 / 5]] from rfl,
      show cMatC = Matrix.of ![![4 / 5, -2 / 5], ![-2 / 5, 1 / 5]] from rfl, Complex.ext_iff]
    fin_cases i <;> fin_cases j <;> norm_num [cDesignU, Matrix.mul_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, map_ofNat]

private lemma cDesignW_gram {W0 W1 : Matrix (Fin 2) (Fin 2) ℂ}
    (h : (W0 = cMatA ∧ W1 = cMatC) ∨ (W0 = cMatC ∧ W1 = cMatA)) (i j : Fin 2) :
    (2⁻¹ : ℂ) * (((cDesignW cMatB1 cMatB2 W0 W1 ![1, 0])ᴴ *
        cDesignW cMatB1 cMatB2 W0 W1 ![1, 0]) i j +
      ((cDesignW cMatB1 cMatB2 W0 W1 ![0, 1])ᴴ *
        cDesignW cMatB1 cMatB2 W0 W1 ![0, 1]) i j) =
    (Matrix.of ![![(34 / 50 : ℂ), -9 / 50], ![-9 / 50, 34 / 50]]) i j := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · rw [show cMatA = Matrix.of ![![1 / 5, 2 / 5], ![2 / 5, 4 / 5]] from rfl,
      show cMatC = Matrix.of ![![4 / 5, -2 / 5], ![-2 / 5, 1 / 5]] from rfl, Complex.ext_iff]
    fin_cases i <;> fin_cases j <;> norm_num [cDesignW, Matrix.mul_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, map_ofNat]

private lemma cDesign_vecQ_ne {W0 W1 : Matrix (Fin 2) (Fin 2) ℂ}
    (h : (W0 = cMatA ∧ W1 = cMatC) ∨ (W0 = cMatC ∧ W1 = cMatA)) :
    (34 / 50 : ℂ) * (2 * ((2⁻¹ : ℂ) * (((cDesignU W0 W1 ![1, 0])ᴴ *ᵥ ![1, 0]) 0 +
        ((cDesignU W0 W1 ![0, 1])ᴴ *ᵥ ![0, 0]) 0))) +
      (-9 / 50 : ℂ) * (2 * ((2⁻¹ : ℂ) * (((cDesignU W0 W1 ![1, 0])ᴴ *ᵥ ![1, 0]) 1 +
        ((cDesignU W0 W1 ![0, 1])ᴴ *ᵥ ![0, 0]) 1))) ≠
    (2⁻¹ : ℂ) * (((cDesignW cMatB1 cMatB2 W0 W1 ![1, 0])ᴴ *ᵥ ![1, 0]) 0 +
      ((cDesignW cMatB1 cMatB2 W0 W1 ![0, 1])ᴴ *ᵥ ![0, 0]) 0) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · rw [show cMatA = Matrix.of ![![1 / 5, 2 / 5], ![2 / 5, 4 / 5]] from rfl,
      show cMatC = Matrix.of ![![4 / 5, -2 / 5], ![-2 / 5, 1 / 5]] from rfl]
    intro hEq; have hre := congrArg Complex.re hEq; revert hre
    norm_num [cDesignU, cDesignW, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      map_ofNat]

/-- Concrete two-point 3D point-cloud counterexample (`b = (1, 4)`) demonstrating that under
non-uniform Voronoi mass weights, `algOptimalFilterMatrix` is strictly suboptimal for
`pmfhtFilterMSE` compared with `exactOptimalFilterMatrix`. -/
theorem optimalFiltering_unweighted_suboptimal_counterexample :
    let P : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![0, EuclideanSpace.single 0 1]
    let b : Fin 2 → ℝ := ![1, 4]
    let H : Matrix (Fin 2) (Fin 2) ℝ := pmhbMatrix P b 1
    let μ : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)
    let c : Bool → Fin 2 → ℂ := 0
    let x : Bool → Fin 2 → ℂ := fun ω ↦ if ω then ![0, 0] else ![1, 0]
    let n : Bool → Fin 2 → ℂ := fun ω ↦ if ω then ![0, 1] else ![0, 0]
    let y : Bool → Fin 2 → ℂ := observedSignal c x n
    P 0 ≠ P 1 ∧ IsProbabilityMeasure μ ∧
      IsSqIntegrableVec μ c ∧ IsSqIntegrableVec μ x ∧
      IsSqIntegrableVec μ n ∧ IsSqIntegrableVec μ y ∧
      ∃ (hb : ∀ i, 0 < b i),
        let hH := pmhbMatrix_orthogonality P hb 1
        IsUnit (unweightedMatrixT μ H b hb hH 1 y) ∧
          IsUnit (weightedMatrixT μ H b hb hH 1 y) ∧
          pmfhtFilterMSE μ H b hb hH 1 x y (exactOptimalFilterMatrix μ H b hb hH 1 x y) <
            pmfhtFilterMSE μ H b hb hH 1 x y (algOptimalFilterMatrix μ H b hb hH 1 x y) := by
  intro P b H μ c x n y
  have hPne : P 0 ≠ P 1 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h; simp [P] at h0
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)⟩
  have hmem : ∀ u : Bool → Fin 2 → ℂ, IsSqIntegrableVec μ u := fun u i ↦
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable
      (max ‖u false i‖ ‖u true i‖) (Filter.Eventually.of_forall fun ω ↦ by cases ω <;> simp)
  have hb : ∀ i : Fin 2, 0 < b i := fun i ↦ by fin_cases i <;> simp [b]
  refine ⟨hPne, hprob, hmem c, hmem x, hmem n, hmem y, hb, ?_⟩
  let hH := pmhbMatrix_orthogonality P hb 1
  have hintC : ∀ f : Bool → ℂ, ∫ ω, f ω ∂μ = (2⁻¹ : ℂ) * (f false + f true) := fun f ↦ by
    rw [show μ = (2⁻¹ : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true) from rfl,
      integral_smul_measure, integral_add_measure (integrable_dirac (a := false) (by simp))
        (integrable_dirac (a := true) (by simp)),
      integral_dirac, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hisUnit2 : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 → IsUnit M := fun M hd ↦
    (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_fin_two]))
  have hyF : y false = ![1, 0] := by ext i; fin_cases i <;> simp [y, c, x, n]
  have hyT : y true = ![0, 1] := by ext i; fin_cases i <;> simp [y, c, x, n]
  have hxF : x false = ![1, 0] := rfl; have hxT : x true = ![0, 0] := rfl
  have hB1 : massMatrixSqrtC b = cMatB1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [massMatrixSqrtC_apply, b, hsqrt4, cMatB1]
  have hB2 : massMatrixInvSqrtC b = cMatB2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [massMatrixInvSqrtC_apply, b, hsqrt4, cMatB2]
  have hcases : (pmfhtBasisMatrix H b hb hH 1 0 = cMatA ∧
      pmfhtBasisMatrix H b hb hH 1 1 = cMatC) ∨
      (pmfhtBasisMatrix H b hb hH 1 0 = cMatC ∧
        pmfhtBasisMatrix H b hb hH 1 1 = cMatA) := pmfhtBasisMatrix_two_point_cases rfl rfl hb
  have hSu : ∀ v, unweightedDesignMatrix H b hb hH 1 v =
      cDesignU (pmfhtBasisMatrix H b hb hH 1 0) (pmfhtBasisMatrix H b hb hH 1 1) v := fun v ↦ by
    ext r i; fin_cases i <;> rfl
  have hSw : ∀ v, weightedDesignMatrix H b hb hH 1 v =
      cDesignW cMatB1 cMatB2 (pmfhtBasisMatrix H b hb hH 1 0)
        (pmfhtBasisMatrix H b hb hH 1 1) v := fun v ↦ by
    ext r i; rw [weightedDesignMatrix_apply, weightedBasisMatrix_def, hB1, hB2]
    fin_cases i <;> rfl
  have hTu : unweightedMatrixT μ H b hb hH 1 y = (2⁻¹ : ℂ) • 1 := by
    ext i j; rw [unweightedMatrixT_apply, hintC, hSu, hSu, hyF, hyT]
    exact cDesignU_gram hcases i j
  have hTw : weightedMatrixT μ H b hb hH 1 y =
      Matrix.of ![![34 / 50, -9 / 50], ![-9 / 50, 34 / 50]] := by
    ext i j; rw [weightedMatrixT_apply, hintC, hSw, hSw, hyF, hyT]
    exact cDesignW_gram hcases i j
  have huTu : IsUnit (unweightedMatrixT μ H b hb hH 1 y) := hisUnit2 _ (by rw [hTu]; simp)
  have huTw : IsUnit (weightedMatrixT μ H b hb hH 1 y) := hisUnit2 _ (by rw [hTw]; norm_num)
  have hhalg_eq : algOptimalFilterCoeffs μ H b hb hH 1 x y =
      (2 : ℂ) • unweightedVecQ μ H b hb hH 1 x y := by
    have hn := algOptimalFilterCoeffs_normal_eq μ H b hb hH 1 x y huTu
    rw [hTu, Matrix.smul_mulVec, Matrix.one_mulVec] at hn; rw [← hn, smul_smul]; norm_num
  have hopt := exactOptimalFilterMatrix_optimal μ H b hb hH 1 (hmem x) (hmem y) huTw
  have hne : algOptimalFilterCoeffs μ H b hb hH 1 x y ≠
      exactOptimalFilterCoeffs μ H b hb hH 1 x y := fun hEq ↦ by
    have hw0 := congrFun hopt.1 0
    rw [← hEq, hTw, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hhalg_eq, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, unweightedVecQ_apply, unweightedVecQ_apply,
      weightedVecQ_apply, hintC, hintC, hintC, hSu, hSu, hSw, hSw, hyF, hyT, hxF, hxT] at hw0
    dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hw0
    exact cDesign_vecQ_ne hcases hw0
  exact ⟨huTu, huTw, lt_of_le_of_ne (hopt.2.1 _ ⟨_, rfl⟩)
    fun hEq ↦ hne ((hopt.2.2 _).mp hEq.symm)⟩

end Counterexample

/-! ### 5. Synthetic Doppler Target Steering Vector -/

section DopplerSteeringVector

/-- Radar Doppler frequency `f_d = 2 v / λ` associated with radial velocity `v` and carrier
wavelength `λ`. -/
def dopplerFreq (v wavelength : ℝ) : ℝ := 2 * v / wavelength
theorem dopplerFreq_def (v wavelength : ℝ) :
    dopplerFreq v wavelength = 2 * v / wavelength := by rfl

/-- Unit-norm `M`-pulse Doppler steering vector
`p_m = (1 / √M) exp(-i 2π m f_d / f_r)` for `m ∈ Fin M`. -/
def dopplerSteeringVector (M : ℕ) (fd fr : ℝ) : Fin M → ℂ := fun m ↦ ((Real.sqrt M : ℝ)⁻¹ : ℂ) *
  Complex.exp (-Complex.I * 2 * Real.pi * ((m : ℕ) : ℂ) * (fd : ℂ) / (fr : ℂ))
@[simp] theorem dopplerSteeringVector_apply (M : ℕ) (fd fr : ℝ) (m : Fin M) :
    dopplerSteeringVector M fd fr m = ((Real.sqrt M : ℝ)⁻¹ : ℂ) *
      Complex.exp (-Complex.I * 2 * Real.pi * ((m : ℕ) : ℂ) * (fd : ℂ) / (fr : ℂ)) := by rfl

/-- Synthetic radar target echo `s_t = A • p` with complex amplitude `A` and Doppler steering
vector `p`. -/
def dopplerTargetEcho (M : ℕ) (A : ℂ) (fd fr : ℝ) : Fin M → ℂ := A • dopplerSteeringVector M fd fr
theorem dopplerTargetEcho_def (M : ℕ) (A : ℂ) (fd fr : ℝ) :
    dopplerTargetEcho M A fd fr = A • dopplerSteeringVector M fd fr := by rfl
@[simp] theorem dopplerTargetEcho_apply (M : ℕ) (A : ℂ) (fd fr : ℝ) (m : Fin M) :
    dopplerTargetEcho M A fd fr m = A * dopplerSteeringVector M fd fr m := by rfl

/-- The `M`-pulse Doppler steering vector has unit Euclidean norm for `M > 0`. -/
@[simp] theorem norm_dopplerSteeringVector {M : ℕ} (hM : 0 < M) (fd fr : ℝ) :
    ‖WithLp.toLp 2 (dopplerSteeringVector M fd fr)‖ = 1 := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hsq : ‖WithLp.toLp 2 (dopplerSteeringVector M fd fr)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ m : Fin M, ‖dopplerSteeringVector M fd fr m‖ ^ 2 = (M : ℝ)⁻¹ := fun m ↦ by
      rw [dopplerSteeringVector_apply, norm_mul]
      have hexp : -Complex.I * 2 * Real.pi * ((m : ℕ) : ℂ) * (fd : ℂ) / (fr : ℂ) =
          ((-2 * Real.pi * (m : ℝ) * fd / fr : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hMpos.le]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hMpos.ne']
  nlinarith [norm_nonneg (WithLp.toLp 2 (dopplerSteeringVector M fd fr))]

/-- Euclidean norm of the synthetic Doppler target echo `s_t = A • p` equals `‖A‖`. -/
theorem norm_dopplerTargetEcho {M : ℕ} (hM : 0 < M) (A : ℂ) (fd fr : ℝ) :
    ‖WithLp.toLp 2 (dopplerTargetEcho M A fd fr)‖ = ‖A‖ := by
  rw [dopplerTargetEcho_def, WithLp.toLp_smul, norm_smul, norm_dopplerSteeringVector hM, mul_one]

end DopplerSteeringVector

end Papers.arxiv_2605_00042
