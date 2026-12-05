module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Jiao, Sijie Luo, and Lian Wu,
   "The Sharp Scale Inequality for the Schatten Trace Class", arXiv:2610.21445,
   https://arxiv.org/abs/2610.21445. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2610_21445.MixingOperator

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Expectation Estimates for the Three-Matrix Mixing Operator

Formalization of Section 4 of Yong Jiao, Sijie Luo, and Lian Wu,
*The Sharp Scale Inequality for the Schatten Trace Class* (`arXiv:2610.21445`): the
Frobenius–Hilbert–Schmidt bridge and Bochner integral inequalities for the trace norm and Euclidean
families of trace norms, Bessel's inequality for the mixing factorization factor, the mean-root
Cauchy–Schwarz bound, both single-space (`IndepFun`) and product-space formulations of the
mixing-operator approximation and score-weighted gradient bounds, and a strict non-commuting
`Fin 2` witness on a uniform two-point probability space.

## Main declarations

- **Frobenius–Hilbert–Schmidt bridge and Bochner trace-norm bounds**:
  `Matrix.frobeniusESeminormedAddMonoid`, `Matrix.frobeniusCompleteSpace`,
  `Matrix.schattenNorm_two_eq_frobenius_norm`, `Matrix.frobenius_norm_le_schattenNorm_one`,
  `Matrix.schattenNorm_one_le_sqrt_card_mul_frobenius`, `Matrix.continuous_schattenNorm_one`,
  `Matrix.integrable_schattenNorm_one`, `Matrix.schattenNorm_one_integral_le`,
  `Matrix.euclidean_schattenNorm_one_integral_le`.
- **Bessel's inequality**: `Matrix.sum_schattenNorm_two_integral_smul_mixingFactor_le`,
  `Matrix.sum_schattenNorm_two_integral_smul_mixingFactor_le_one_fourth`.
- **Mean-root bound and mixing-operator expectation bounds**:
  `Matrix.integral_sqrt_schattenNorm_one_mul_le`,
  `Matrix.schattenNorm_one_integral_mixingOp_sub_le`,
  `Matrix.schattenNorm_one_integral_mixingOp_sub_le_prod`,
  `Matrix.schattenNorm_one_integral_mixingOp_sub_le_prod_self`,
  `Matrix.sqrt_sum_schattenNorm_one_integral_smul_mixingOp_le`,
  `Matrix.sqrt_sum_schattenNorm_one_integral_smul_mixingOp_le_prod`,
  `Matrix.sqrt_sum_schattenNorm_one_integral_smul_mixingOp_le_prod_self`.
- **`Fin 2` non-vacuity witness**: `Matrix.exists_strict_probability_mixingOp_fin_two`.

## Source correspondence

Corresponds to `Schatten-class-geometry-JLW.tex`, Section 4:
- `\label{eq:familytriangle}`: `Matrix.schattenNorm_one_integral_le`,
  `Matrix.euclidean_schattenNorm_one_integral_le`.
- `\label{eq:bessel}`: `Matrix.sum_schattenNorm_two_integral_smul_mixingFactor_le`,
  `Matrix.sum_schattenNorm_two_integral_smul_mixingFactor_le_one_fourth`.
- `\label{eq:meanroot}`: `Matrix.integral_sqrt_schattenNorm_one_mul_le`.
- `\label{prop:probability}`:
  `Matrix.schattenNorm_one_integral_mixingOp_sub_le`,
  `Matrix.schattenNorm_one_integral_mixingOp_sub_le_prod`,
  `Matrix.schattenNorm_one_integral_mixingOp_sub_le_prod_self` (strictly generalized from
  Hermitian `A₀` to arbitrary `A₀ : Matrix d d ℂ`, since the proof only uses the trace-norm
  triangle inequality).
- `\label{prop:probability}`:
  `Matrix.sqrt_sum_schattenNorm_one_integral_smul_mixingOp_le`,
  `Matrix.sqrt_sum_schattenNorm_one_integral_smul_mixingOp_le_prod`,
  `Matrix.sqrt_sum_schattenNorm_one_integral_smul_mixingOp_le_prod_self`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_21445

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Matrix.Norms.Frobenius MatrixOrder

/-- `ESeminormedAddMonoid` instance for matrices under the Frobenius norm, compatible with the
canonical entrywise topology. -/
@[instance_reducible]
def frobeniusESeminormedAddMonoid {m n α : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] : ESeminormedAddMonoid (Matrix m n α) :=
  @SeminormedAddGroup.toESeminormedAddMonoid (Matrix m n α)
    Matrix.frobeniusSeminormedAddCommGroup.toSeminormedAddGroup

/-- `CompleteSpace` instance for matrices under the Frobenius uniformity over a complete normed
group. -/
theorem frobeniusCompleteSpace {m n α : Type*} [Fintype m] [Fintype n]
    [NormedAddCommGroup α] [CompleteSpace α] :
    @CompleteSpace (Matrix m n α)
      (Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := α)).toUniformSpace :=
  inferInstanceAs (CompleteSpace (m → n → α))

attribute [local instance] frobeniusESeminormedAddMonoid frobeniusCompleteSpace

/-! ### 1. Frobenius–Hilbert–Schmidt Bridge and Bochner Trace-Norm Inequalities -/

section FrobeniusBridge

private lemma re_trace_mul_le_schattenNorm_one_of_isometry {𝕜 d : Type*} [RCLike 𝕜]
    [Fintype d] [DecidableEq d] {Q : Matrix d d 𝕜}
    (hQ : ∀ x : EuclideanSpace 𝕜 d, ‖Q.toEuclideanLin x‖ = ‖x‖) (A : Matrix d d 𝕜) :
    RCLike.re (Q * A).trace ≤ schattenNorm 1 A := by
  open scoped Matrix.Norms.L2Operator in
  have hQ_norm : ‖Q‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    simpa [one_mul] using (hQ x).le
  calc RCLike.re (Q * A).trace
      ≤ ‖(Q * A).trace‖ := RCLike.re_le_norm _
    _ ≤ schattenNorm 1 (Q * A) := norm_trace_le_schattenNorm_one (Q * A)
    _ ≤ ‖Q‖ * schattenNorm 1 A := schattenNorm_mul_le_l2_opNorm_mul zero_lt_one Q A
    _ ≤ 1 * schattenNorm 1 A := mul_le_mul_of_nonneg_right hQ_norm (schattenNorm_nonneg 1 A)
    _ = schattenNorm 1 A := one_mul _

/-- Under the Frobenius norm, the Schatten `2`-norm equals the Frobenius norm:
`schattenNorm 2 A = ‖A‖`. -/
theorem schattenNorm_two_eq_frobenius_norm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) :
    schattenNorm 2 A = ‖A‖ := by
  refine (sq_eq_sq₀ (schattenNorm_nonneg 2 A) (norm_nonneg A)).mp ?_
  rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul,
    ← frobenius_inner_eq_trace_conjTranspose_mul (𝕜 := 𝕜) A A, norm_sq_eq_re_inner (𝕜 := 𝕜) A]

/-- The Frobenius norm is bounded above by the Schatten `1`-norm: `‖A‖ ≤ schattenNorm 1 A`. -/
theorem frobenius_norm_le_schattenNorm_one {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) :
    ‖A‖ ≤ schattenNorm 1 A := by
  rw [← schattenNorm_two_eq_frobenius_norm A]
  exact schattenNorm_anti_left zero_lt_one one_le_two A

/-- Cauchy–Schwarz comparison between the Schatten `1`-norm and the Frobenius norm:
`schattenNorm 1 A ≤ √(Fintype.card n) * ‖A‖`. -/
theorem schattenNorm_one_le_sqrt_card_mul_frobenius {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) :
    schattenNorm 1 A ≤ √(Fintype.card n : ℝ) * ‖A‖ := by
  refine (sq_le_sq₀ (schattenNorm_nonneg 1 A)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg A))).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← schattenNorm_two_eq_frobenius_norm A,
    schattenNorm_one, schattenNorm_two_sq]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (Fintype.card n))))
      (f := fun i ↦ A.toEuclideanLin.singularValues i))

private lemma abs_schattenNorm_one_sub_le {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A B : Matrix m n 𝕜) :
    |schattenNorm 1 A - schattenNorm 1 B| ≤ schattenNorm 1 (A - B) := by
  have h1 : schattenNorm 1 A ≤ schattenNorm 1 (A - B) + schattenNorm 1 B := by
    simpa only [sub_add_cancel] using schattenNorm_add_le (le_refl (1 : ℝ)) (A - B) B
  have h2 : schattenNorm 1 B ≤ schattenNorm 1 (A - B) + schattenNorm 1 A := by
    have h := schattenNorm_add_le (le_refl (1 : ℝ)) (B - A) A
    rw [sub_add_cancel, ← neg_sub A B, show -(A - B) = (-1 : 𝕜) • (A - B) by simp,
      schattenNorm_smul zero_lt_one] at h
    simpa using h
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Continuity of the Schatten `1`-norm on matrices. -/
@[fun_prop]
theorem continuous_schattenNorm_one {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] :
    Continuous (schattenNorm 1 : Matrix m n 𝕜 → ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨√(Fintype.card n : ℝ), Real.sqrt_nonneg _⟩)
    fun A B ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  exact (abs_schattenNorm_one_sub_le A B).trans
    (schattenNorm_one_le_sqrt_card_mul_frobenius (A - B))

/-- If a matrix-valued random variable `T` is Bochner integrable under the Frobenius norm, then
`ω ↦ schattenNorm 1 (T ω)` is integrable. -/
theorem integrable_schattenNorm_one {Ω 𝕜 m n : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n] {T : Ω → Matrix m n 𝕜}
    (hT : Integrable T μ) :
    Integrable (fun ω ↦ schattenNorm 1 (T ω)) μ := by
  refine (hT.norm.const_mul √(Fintype.card n : ℝ)).mono'
    (continuous_schattenNorm_one.comp_aestronglyMeasurable hT.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (schattenNorm_nonneg 1 (T ω))]
  exact schattenNorm_one_le_sqrt_card_mul_frobenius (T ω)

/-- Bochner triangle inequality for the Schatten `1`-norm on square matrices:
`schattenNorm 1 (∫ ω, T ω ∂μ) ≤ ∫ ω, schattenNorm 1 (T ω) ∂μ`. -/
theorem schattenNorm_one_integral_le {Ω 𝕜 d : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [RCLike 𝕜] [Fintype d] [DecidableEq d] {T : Ω → Matrix d d 𝕜}
    (hT : Integrable T μ) :
    schattenNorm 1 (∫ ω, T ω ∂μ) ≤ ∫ ω, schattenNorm 1 (T ω) ∂μ := by
  let M : Matrix d d 𝕜 := ∫ ω, T ω ∂μ
  let e0 : OrthonormalBasis d 𝕜 (EuclideanSpace 𝕜 d) := EuclideanSpace.basisFun d 𝕜
  let e : OrthonormalBasis (Fin (Fintype.card d)) 𝕜 (EuclideanSpace 𝕜 d) :=
    e0.reindex (Fintype.equivFin d)
  obtain ⟨U, V, hSVD⟩ :=
    M.toEuclideanLin.exists_linearIsometryEquiv_eq_comp_toLin_diagonal_comp e
  let Dmat : Matrix (Fin (Fintype.card d)) (Fin (Fintype.card d)) 𝕜 :=
    Matrix.diagonal fun i ↦ (M.toEuclideanLin.singularValues i : 𝕜)
  let L : EuclideanSpace 𝕜 d →ₗ[𝕜] EuclideanSpace 𝕜 d :=
    (V.symm : EuclideanSpace 𝕜 d →ₗ[𝕜] EuclideanSpace 𝕜 d) ∘ₗ
      (U.symm : EuclideanSpace 𝕜 d →ₗ[𝕜] EuclideanSpace 𝕜 d)
  let Q : Matrix d d 𝕜 := LinearMap.toMatrix e0.toBasis e0.toBasis L
  have hQ_lin : Q.toEuclideanLin = L := by
    rw [toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_toMatrix e0.toBasis e0.toBasis L
  have hQ_iso : ∀ x : EuclideanSpace 𝕜 d, ‖Q.toEuclideanLin x‖ = ‖x‖ := fun x ↦ by
    rw [hQ_lin]; simp [L]
  have hL_comp : L ∘ₗ M.toEuclideanLin =
      (V.symm : EuclideanSpace 𝕜 d →ₗ[𝕜] EuclideanSpace 𝕜 d) ∘ₗ
        (Matrix.toLin e.toBasis e.toBasis Dmat ∘ₗ
          (V : EuclideanSpace 𝕜 d →ₗ[𝕜] EuclideanSpace 𝕜 d)) := by
    rw [hSVD]; ext x; simp [L, Dmat]
  have hQM_trace : (Q * M).trace = ((schattenNorm 1 M : ℝ) : 𝕜) := by
    have h1 : (Q * M).trace = LinearMap.trace 𝕜 (EuclideanSpace 𝕜 d) (L ∘ₗ M.toEuclideanLin) := by
      rw [← hQ_lin, ← toLpLin_mul_same (p := 2) Q M]
      change (Q * M).trace = LinearMap.trace 𝕜 (EuclideanSpace 𝕜 d) (Q * M).toEuclideanLin
      rw [toEuclideanLin_eq_toLin_orthonormal]
      exact (Matrix.trace_toLin_eq (Q * M) e0.toBasis).symm
    have h2 : LinearMap.trace 𝕜 (EuclideanSpace 𝕜 d) (L ∘ₗ M.toEuclideanLin) =
        LinearMap.trace 𝕜 (EuclideanSpace 𝕜 d) (Matrix.toLin e.toBasis e.toBasis Dmat) := by
      rw [hL_comp, LinearMap.trace_comp_comm']
      congr 1; ext x; simp
    rw [h1, h2, Matrix.trace_toLin_eq Dmat e.toBasis]
    dsimp only [Dmat]; rw [Matrix.trace_diagonal, schattenNorm_one]; simp
  let φLm : Matrix d d 𝕜 →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ RCLike.re (Q * A).trace
      map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.trace_add, map_add]
      map_smul' := fun r A ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, Matrix.mul_smul, Matrix.trace_smul,
          RCLike.smul_re] }
  let φ : Matrix d d 𝕜 →L[ℝ] ℝ := φLm.toContinuousLinearMap
  have hφ_apply (A : Matrix d d 𝕜) : φ A = RCLike.re (Q * A).trace := rfl
  calc schattenNorm 1 M
      = RCLike.re (((schattenNorm 1 M : ℝ) : 𝕜)) := by simp
    _ = φ M := by rw [hφ_apply, hQM_trace]
    _ = ∫ ω, φ (T ω) ∂μ := (φ.integral_comp_comm hT).symm
    _ ≤ ∫ ω, schattenNorm 1 (T ω) ∂μ := by
        refine integral_mono (φ.integrable_comp hT) (integrable_schattenNorm_one hT) fun ω ↦ ?_
        rw [hφ_apply]; exact re_trace_mul_le_schattenNorm_one_of_isometry hQ_iso (T ω)

/-- Euclidean family Bochner triangle inequality for a finite family
of integrable random matrices:
`√(∑ j, schattenNorm 1 (∫ ω, T j ω ∂μ) ^ 2) ≤ ∫ ω, √(∑ j, schattenNorm 1 (T j ω) ^ 2) ∂μ`. -/
theorem euclidean_schattenNorm_one_integral_le {Ω ι 𝕜 d : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype ι] [RCLike 𝕜] [Fintype d] [DecidableEq d]
    {T : ι → Ω → Matrix d d 𝕜} (hT : ∀ j, Integrable (T j) μ) :
    √(∑ j : ι, schattenNorm 1 (∫ ω, T j ω ∂μ) ^ 2) ≤
      ∫ ω, √(∑ j : ι, schattenNorm 1 (T j ω) ^ 2) ∂μ := by
  let v : Ω → PiLp 2 (fun _ : ι ↦ ℝ) := fun ω ↦ WithLp.toLp 2 (fun j ↦ schattenNorm 1 (T j ω))
  have hv_int : Integrable v μ := by
    let e : (ι → ℝ) →L[ℝ] PiLp 2 (fun _ : ι ↦ ℝ) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap
    exact e.integrable_comp (integrable_pi_iff.mpr fun j ↦ integrable_schattenNorm_one (hT j))
  have hv_coord (j : ι) : (∫ ω, v ω ∂μ) j = ∫ ω, schattenNorm 1 (T j ω) ∂μ := by
    simpa [v] using ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : ι ↦ ℝ) j).integral_comp_comm hv_int).symm
  have hv_norm (ω : Ω) : ‖v ω‖ = √(∑ j : ι, schattenNorm 1 (T j ω) ^ 2) := by
    rw [PiLp.norm_eq_of_L2]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ ?_); simp [v]
  have hv_int_norm : ‖∫ ω, v ω ∂μ‖ = √(∑ j : ι, (∫ ω, schattenNorm 1 (T j ω) ∂μ) ^ 2) := by
    rw [PiLp.norm_eq_of_L2]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [hv_coord j, Real.norm_eq_abs, sq_abs]
  have hle_sum : ∑ j : ι, schattenNorm 1 (∫ ω, T j ω ∂μ) ^ 2 ≤
      ∑ j : ι, (∫ ω, schattenNorm 1 (T j ω) ∂μ) ^ 2 :=
    Finset.sum_le_sum fun j _ ↦
      pow_le_pow_left₀ (schattenNorm_nonneg 1 _) (schattenNorm_one_integral_le (hT j)) 2
  calc √(∑ j : ι, schattenNorm 1 (∫ ω, T j ω ∂μ) ^ 2)
      ≤ √(∑ j : ι, (∫ ω, schattenNorm 1 (T j ω) ∂μ) ^ 2) := Real.sqrt_le_sqrt hle_sum
    _ = ‖∫ ω, v ω ∂μ‖ := hv_int_norm.symm
    _ ≤ ∫ ω, ‖v ω‖ ∂μ := norm_integral_le_integral_norm v
    _ = ∫ ω, √(∑ j : ι, schattenNorm 1 (T j ω) ^ 2) ∂μ := by simp_rw [hv_norm]

end FrobeniusBridge

/-! ### 2. Finite-Range Random Matrix Helpers and Bessel's Inequality -/

section FiniteRangeHelpers

private lemma finite_range_comp_stronglyMeasurable {Ω d E : Type*} [MeasurableSpace Ω]
    [Countable d] [NormedAddCommGroup E] {X : Ω → Matrix d d ℂ}
    (hX_meas : Measurable X) (hX_fin : (Set.range X).Finite) (f : Matrix d d ℂ → E) :
    StronglyMeasurable (fun ω ↦ f (X ω)) := by
  let S : Finset (Matrix d d ℂ) := hX_fin.toFinset
  have heq : (fun ω ↦ f (X ω)) =
      fun ω ↦ ∑ A ∈ S, Set.indicator (X ⁻¹' ({A} : Set (Matrix d d ℂ))) (fun _ ↦ f A) ω := by
    ext ω
    have hmem : X ω ∈ S := hX_fin.mem_toFinset.mpr ⟨ω, rfl⟩
    rw [Finset.sum_eq_single (X ω)]
    · simp
    · intro A _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd hmem hnot
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum S fun A _ ↦
    stronglyMeasurable_const.indicator (hX_meas (MeasurableSet.singleton A))

private lemma finite_range_comp_memLp {Ω d E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [Countable d] [NormedAddCommGroup E] {X : Ω → Matrix d d ℂ}
    (hX_meas : Measurable X) (hX_fin : (Set.range X).Finite) (f : Matrix d d ℂ → E)
    (p : ℝ≥0∞) :
    MemLp (fun ω ↦ f (X ω)) p μ := by
  let S : Finset (Matrix d d ℂ) := hX_fin.toFinset
  refine MemLp.of_bound (finite_range_comp_stronglyMeasurable hX_meas hX_fin f).aestronglyMeasurable
    (∑ A ∈ S, ‖f A‖) (Eventually.of_forall fun ω ↦ ?_)
  exact Finset.single_le_sum (fun A _ ↦ norm_nonneg (f A)) (hX_fin.mem_toFinset.mpr ⟨ω, rfl⟩)

private lemma finite_range_comp_integrable {Ω d E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [Countable d] [NormedAddCommGroup E] {X : Ω → Matrix d d ℂ}
    (hX_meas : Measurable X) (hX_fin : (Set.range X).Finite) (f : Matrix d d ℂ → E) :
    Integrable (fun ω ↦ f (X ω)) μ :=
  (finite_range_comp_memLp hX_meas hX_fin f 1).integrable le_rfl

private lemma identDistrib_ae_isHermitian {Ω₁ Ω₂ d : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [Countable d]
    {X : Ω₁ → Matrix d d ℂ} {B : Ω₂ → Matrix d d ℂ}
    (hX_sa : ∀ ω, (X ω).IsHermitian) (hX_fin : (Set.range X).Finite)
    (hBX : IdentDistrib B X μ₂ μ₁) :
    ∀ᵐ ω ∂μ₂, (B ω).IsHermitian := by
  filter_upwards [hBX.symm.ae_mem_snd hX_fin.measurableSet
    (Eventually.of_forall fun ω ↦ ⟨ω, rfl⟩)] with ω ⟨ω₀, hω₀⟩
  exact hω₀ ▸ hX_sa ω₀

private lemma aestronglyMeasurable_of_ae_finite {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [MeasurableSingletonClass α] [NormedAddCommGroup E]
    (S : Finset α) (hS : ∀ᵐ a ∂μ, a ∈ S) (f : α → E) :
    AEStronglyMeasurable f μ := by
  refine ⟨fun a ↦ ∑ a₀ ∈ S, Set.indicator ({a₀} : Set α) (fun _ ↦ f a₀) a, ?_, ?_⟩
  · exact Finset.stronglyMeasurable_fun_sum S fun a₀ _ ↦
      stronglyMeasurable_const.indicator (MeasurableSet.singleton a₀)
  · filter_upwards [hS] with a ha
    rw [Finset.sum_eq_single a]
    · simp
    · intro a₀ _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd ha hnot

private lemma memLp_of_ae_finite {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [MeasurableSingletonClass α] [NormedAddCommGroup E]
    (S : Finset α) (hS : ∀ᵐ a ∂μ, a ∈ S) (f : α → E) (p : ℝ≥0∞) :
    MemLp f p μ := by
  refine MemLp.of_bound (aestronglyMeasurable_of_ae_finite S hS f) (∑ a₀ ∈ S, ‖f a₀‖) ?_
  filter_upwards [hS] with a ha
  exact Finset.single_le_sum (fun a₀ _ ↦ norm_nonneg (f a₀)) ha

private lemma integrable_of_ae_finite {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [MeasurableSingletonClass α] [NormedAddCommGroup E]
    (S : Finset α) (hS : ∀ᵐ a ∂μ, a ∈ S) (f : α → E) :
    Integrable f μ :=
  (memLp_of_ae_finite S hS f 1).integrable le_rfl

private lemma ae_mem_prod_finset {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    (S : Finset α) (T : Finset β) (hS : ∀ᵐ a ∂μ, a ∈ S) (hT : ∀ᵐ b ∂ν, b ∈ T) :
    ∀ᵐ p ∂μ.prod ν, p ∈ S ×ˢ T := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hS,
    Measure.quasiMeasurePreserving_snd.ae hT] with p hp1 hp2
  exact Finset.mem_product.mpr ⟨hp1, hp2⟩

end FiniteRangeHelpers

section Bessel

private lemma re_frobenius_inner_real_smul_left {d : Type*} [Fintype d]
    (r : ℝ) (A B : Matrix d d ℂ) :
    (⟪r • A, B⟫_ℂ).re = r * (⟪A, B⟫_ℂ).re := by
  simp only [frobenius_inner_def, RCLike.inner_apply, Matrix.smul_apply, Complex.real_smul,
    Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul]
  ring

private lemma re_frobenius_inner_real_smul_right {d : Type*} [Fintype d]
    (r : ℝ) (A B : Matrix d d ℂ) :
    (⟪A, r • B⟫_ℂ).re = r * (⟪A, B⟫_ℂ).re := by
  simp only [frobenius_inner_def, RCLike.inner_apply, Matrix.smul_apply, Complex.real_smul,
    Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul, add_zero]
  ring

private lemma real_inner_re_symm_clm {d : Type*} [Fintype d] (Y : Matrix d d ℂ) :
    ∃ L : Matrix d d ℂ →L[ℝ] ℝ, ∀ A : Matrix d d ℂ, L A = (⟪A, Y⟫_ℂ).re := by
  let Llm : Matrix d d ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ (⟪A, Y⟫_ℂ).re
      map_add' := fun A B ↦ by simp [inner_add_left]
      map_smul' := fun r A ↦ by
        simpa only [RingHom.id_apply, smul_eq_mul] using re_frobenius_inner_real_smul_left r A Y }
  exact ⟨Llm.toContinuousLinearMap, fun _ ↦ rfl⟩

private lemma sum_norm_integral_smul_sq_le_of_bounded {Ω d : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype d] {n : ℕ}
    {V : Ω → Matrix d d ℂ} (hV_meas : AEStronglyMeasurable V μ)
    {C : ℝ} (hV_bound : ∀ ω, ‖V ω‖ ≤ C)
    {ξ : Fin n → Ω → ℝ} (hξ_memLp : ∀ j, MemLp (ξ j) 2 μ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hξ_cov : ∀ i j, ∫ ω, ξ i ω * ξ j ω ∂μ = if i = j then κ ^ 2 else 0) :
    ∑ j : Fin n, ‖∫ ω, ξ j ω • V ω ∂μ‖ ^ 2 ≤ κ ^ 2 * ∫ ω, ‖V ω‖ ^ 2 ∂μ := by
  let Y : Fin n → Matrix d d ℂ := fun j ↦ ∫ ω, ξ j ω • V ω ∂μ
  have hξV_int (j : Fin n) : Integrable (fun ω ↦ ξ j ω • V ω) μ := by
    refine ((hξ_memLp j).integrable one_le_two).norm.const_mul C |>.mono'
      ((hξ_memLp j).aestronglyMeasurable.smul hV_meas) (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hV_bound ω) (abs_nonneg _)
  rcases eq_or_lt_of_le hκ with rfl | hκ_pos
  · have hzero (j : Fin n) : ∫ ω, ξ j ω • V ω ∂μ = 0 := by
      have hae_sq : (fun ω ↦ ξ j ω ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (hξ_memLp j).integrable_sq).mp (by simpa [sq] using hξ_cov j j)
      have hsmul_ae : (fun ω ↦ ξ j ω • V ω) =ᵐ[μ] 0 := by
        filter_upwards [hae_sq] with ω hω; simp [sq_eq_zero_iff.mp hω]
      simpa using integral_congr_ae hsmul_ae
    simp [hzero]
  have hκ2_pos : 0 < κ ^ 2 := sq_pos_of_pos hκ_pos
  let c : ℝ := (κ ^ 2)⁻¹
  let S : Ω → Matrix d d ℂ := fun ω ↦ ∑ j : Fin n, (c * ξ j ω) • Y j
  have hS_aem : AEStronglyMeasurable S μ :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      ((hξ_memLp j).aestronglyMeasurable.const_mul c).smul_const (Y j)
  have hV_int_sq : Integrable (fun ω ↦ ‖V ω‖ ^ 2) μ := by
    refine (integrable_const (C ^ 2)).mono' (hV_meas.norm.pow 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hV_bound ω) 2
  have hS_int_sq : Integrable (fun ω ↦ ‖S ω‖ ^ 2) μ := by
    have hsum_int : Integrable (fun ω ↦ (n : ℝ) * ∑ j : Fin n, (c ^ 2 * ‖Y j‖ ^ 2) * ξ j ω ^ 2) μ :=
      (integrable_finsetSum Finset.univ fun j _ ↦
        (hξ_memLp j).integrable_sq.const_mul (c ^ 2 * ‖Y j‖ ^ 2)).const_mul (n : ℝ)
    refine hsum_int.mono' (hS_aem.norm.pow 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hnorm_sum : ‖S ω‖ ≤ ∑ j : Fin n, |c * ξ j ω| * ‖Y j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs])
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
    have hsq2 : (∑ j : Fin n, |c * ξ j ω| * ‖Y j‖) ^ 2 ≤
        (n : ℝ) * ∑ j : Fin n, (|c * ξ j ω| * ‖Y j‖) ^ 2 := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
          (f := fun j ↦ |c * ξ j ω| * ‖Y j‖))
    refine hsq1.trans (hsq2.trans_eq ?_)
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [mul_pow, sq_abs]; ring
  have hW_int : Integrable (fun ω ↦ ‖V ω - S ω‖ ^ 2) μ := by
    refine ((hV_int_sq.add hS_int_sq).const_mul 2).mono' ((hV_meas.sub hS_aem).norm.pow 2)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    have htri : ‖V ω - S ω‖ ≤ ‖V ω‖ + ‖S ω‖ := norm_sub_le _ _
    nlinarith [norm_nonneg (V ω - S ω), sq_nonneg (‖V ω‖ - ‖S ω‖)]
  have hcross_int_j (j : Fin n) : Integrable (fun ω ↦ (⟪ξ j ω • V ω, Y j⟫_ℂ).re) μ := by
    obtain ⟨L, hL⟩ := real_inner_re_symm_clm (Y j)
    exact (L.integrable_comp (hξV_int j)).congr (Eventually.of_forall fun ω ↦ hL _)
  have hcross_eq : (fun ω ↦ 2 * (⟪V ω, S ω⟫_ℂ).re) =
      fun ω ↦ ∑ j : Fin n, (2 * c) * (⟪ξ j ω • V ω, Y j⟫_ℂ).re := by
    ext ω
    simp only [S, inner_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [re_frobenius_inner_real_smul_right, re_frobenius_inner_real_smul_left]; ring
  have hcross_int : Integrable (fun ω ↦ 2 * (⟪V ω, S ω⟫_ℂ).re) μ := by
    rw [hcross_eq]
    exact integrable_finsetSum Finset.univ fun j _ ↦ (hcross_int_j j).const_mul (2 * c)
  have hcross_val (j : Fin n) : ∫ ω, (⟪ξ j ω • V ω, Y j⟫_ℂ).re ∂μ = ‖Y j‖ ^ 2 := by
    obtain ⟨L, hL⟩ := real_inner_re_symm_clm (Y j)
    calc ∫ ω, (⟪ξ j ω • V ω, Y j⟫_ℂ).re ∂μ
        = ∫ ω, L (ξ j ω • V ω) ∂μ := by simp_rw [← hL]
      _ = L (Y j) := L.integral_comp_comm (hξV_int j)
      _ = ‖Y j‖ ^ 2 := by rw [hL, ← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ) (Y j)]
  have hcross_sum : ∫ ω, 2 * (⟪V ω, S ω⟫_ℂ).re ∂μ = 2 * c * ∑ j : Fin n, ‖Y j‖ ^ 2 := by
    rw [hcross_eq, integral_finsetSum Finset.univ fun j _ ↦ (hcross_int_j j).const_mul (2 * c)]
    simp_rw [integral_const_mul, hcross_val, ← Finset.mul_sum]
  have hS_sq_expand : (fun ω ↦ ‖S ω‖ ^ 2) = fun ω ↦
      ∑ i : Fin n, ∑ j : Fin n, (c * c * (⟪Y i, Y j⟫_ℂ).re) * (ξ i ω * ξ j ω) := by
    ext ω
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) (S ω)]
    simp only [S, sum_inner, inner_sum, map_sum, RCLike.re_to_complex]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsym : (⟪Y j, Y i⟫_ℂ).re = (⟪Y i, Y j⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) (Y j) (Y i)
    rw [re_frobenius_inner_real_smul_left, re_frobenius_inner_real_smul_right, hsym]; ring
  have hS_sq_val : ∫ ω, ‖S ω‖ ^ 2 ∂μ = c * ∑ j : Fin n, ‖Y j‖ ^ 2 := by
    have h_term_int (i j : Fin n) :
        Integrable (fun ω ↦ (c * c * (⟪Y i, Y j⟫_ℂ).re) * (ξ i ω * ξ j ω)) μ :=
      ((hξ_memLp i).integrable_mul (hξ_memLp j)).const_mul _
    rw [hS_sq_expand, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ h_term_int i j]
    calc ∑ i : Fin n, ∫ ω, ∑ j : Fin n, (c * c * (⟪Y i, Y j⟫_ℂ).re) * (ξ i ω * ξ j ω) ∂μ
        = ∑ i : Fin n, ∑ j : Fin n,
            (c * c * (⟪Y i, Y j⟫_ℂ).re) * ∫ ω, ξ i ω * ξ j ω ∂μ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_finsetSum Finset.univ fun j _ ↦ h_term_int i j]
          refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
      _ = ∑ i : Fin n, (c * c * κ ^ 2) * ‖Y i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hrow : ∑ j : Fin n, (c * c * (⟪Y i, Y j⟫_ℂ).re) * ∫ ω, ξ i ω * ξ j ω ∂μ =
              ∑ j : Fin n, if i = j then (c * c * (⟪Y i, Y j⟫_ℂ).re) * κ ^ 2 else 0 :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hξ_cov i j]; split_ifs <;> ring
          rw [hrow, Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h,
            ← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ) (Y i)]
          ring
      _ = c * ∑ i : Fin n, ‖Y i‖ ^ 2 := by
          have hcc : c * c * κ ^ 2 = c := by dsimp [c]; field_simp
          rw [← Finset.mul_sum, hcc]
  have hnonneg : 0 ≤ ∫ ω, ‖V ω - S ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hW_expand : ∫ ω, ‖V ω - S ω‖ ^ 2 ∂μ =
      ∫ ω, (‖V ω‖ ^ 2 - 2 * (⟪V ω, S ω⟫_ℂ).re) + ‖S ω‖ ^ 2 ∂μ := by
    congr 1; ext ω; rw [norm_sub_sq (𝕜 := ℂ)]; simp only [RCLike.re_to_complex]
  have hint_sub : Integrable (fun ω ↦ ‖V ω‖ ^ 2 - 2 * (⟪V ω, S ω⟫_ℂ).re) μ :=
    hV_int_sq.sub hcross_int
  rw [hW_expand, integral_add hint_sub hS_int_sq,
    integral_sub hV_int_sq hcross_int, hcross_sum, hS_sq_val] at hnonneg
  have hle_c : c * ∑ j : Fin n, ‖Y j‖ ^ 2 ≤ ∫ ω, ‖V ω‖ ^ 2 ∂μ := by linarith
  have hmul := mul_le_mul_of_nonneg_left hle_c hκ2_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hκ2_pos.ne', one_mul] at hmul

/-- **Bessel's inequality** for `mixingFactor` of a measurable finite-range
random matrix `X`:
`∑ j, schattenNorm 2 (∫ ω, ξ j ω • mixingFactor B C (X ω) ∂μ) ^ 2 ≤`
`κ ^ 2 * ∫ ω, schattenNorm 2 (mixingFactor B C (X ω)) ^ 2 ∂μ`. -/
theorem sum_schattenNorm_two_integral_smul_mixingFactor_le
    {Ω d : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype d] [DecidableEq d] {n : ℕ}
    {X : Ω → Matrix d d ℂ} (hX_meas : Measurable X) (hX_fin : (Set.range X).Finite)
    (B C : Matrix d d ℂ)
    {ξ : Fin n → Ω → ℝ} (hξ_memLp : ∀ j, MemLp (ξ j) 2 μ)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hξ_cov : ∀ i j, ∫ ω, ξ i ω * ξ j ω ∂μ = if i = j then κ ^ 2 else 0) :
    ∑ j : Fin n, schattenNorm 2 (∫ ω, ξ j ω • mixingFactor B C (X ω) ∂μ) ^ 2 ≤
      κ ^ 2 * ∫ ω, schattenNorm 2 (mixingFactor B C (X ω)) ^ 2 ∂μ := by
  simp_rw [schattenNorm_two_eq_frobenius_norm]
  let S : Finset (Matrix d d ℂ) := hX_fin.toFinset
  refine sum_norm_integral_smul_sq_le_of_bounded
    (finite_range_comp_stronglyMeasurable hX_meas hX_fin (mixingFactor B C)).aestronglyMeasurable
    (C := ∑ A ∈ S, ‖mixingFactor B C A‖) (fun ω ↦ ?_) hξ_memLp hκ hξ_cov
  exact Finset.single_le_sum (fun A _ ↦ norm_nonneg _) (hX_fin.mem_toFinset.mpr ⟨ω, rfl⟩)

/-- **Bessel's inequality trace-norm bound**: for Hermitian finite-range `X`
and Hermitian `B`,
`∑ j, schattenNorm 2 (∫ ω, ξ j ω • mixingFactor B C (X ω) ∂μ) ^ 2 ≤`
`(κ ^ 2 / 4) * ∫ ω, schattenNorm 1 (X ω - B) ∂μ`. -/
theorem sum_schattenNorm_two_integral_smul_mixingFactor_le_one_fourth
    {Ω d : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype d] [DecidableEq d] {n : ℕ}
    {X : Ω → Matrix d d ℂ} (hX_meas : Measurable X) (hX_sa : ∀ ω, (X ω).IsHermitian)
    (hX_fin : (Set.range X).Finite)
    {B : Matrix d d ℂ} (hB : B.IsHermitian) (C : Matrix d d ℂ)
    {ξ : Fin n → Ω → ℝ} (hξ_memLp : ∀ j, MemLp (ξ j) 2 μ)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hξ_cov : ∀ i j, ∫ ω, ξ i ω * ξ j ω ∂μ = if i = j then κ ^ 2 else 0) :
    ∑ j : Fin n, schattenNorm 2 (∫ ω, ξ j ω • mixingFactor B C (X ω) ∂μ) ^ 2 ≤
      (κ ^ 2 / 4) * ∫ ω, schattenNorm 1 (X ω - B) ∂μ := by
  have h1 := sum_schattenNorm_two_integral_smul_mixingFactor_le
    hX_meas hX_fin B C hξ_memLp hκ hξ_cov
  have h_int_V : Integrable (fun ω ↦ schattenNorm 2 (mixingFactor B C (X ω)) ^ 2) μ :=
    finite_range_comp_integrable hX_meas hX_fin (fun M ↦ schattenNorm 2 (mixingFactor B C M) ^ 2)
  have h_int_XB : Integrable (fun ω ↦ (1 / 4 : ℝ) * schattenNorm 1 (X ω - B)) μ :=
    finite_range_comp_integrable hX_meas hX_fin (fun M ↦ (1 / 4 : ℝ) * schattenNorm 1 (M - B))
  have hint_mono : ∫ ω, schattenNorm 2 (mixingFactor B C (X ω)) ^ 2 ∂μ ≤
      (1 / 4 : ℝ) * ∫ ω, schattenNorm 1 (X ω - B) ∂μ := by
    calc ∫ ω, schattenNorm 2 (mixingFactor B C (X ω)) ^ 2 ∂μ
        ≤ ∫ ω, (1 / 4 : ℝ) * schattenNorm 1 (X ω - B) ∂μ := by
          refine integral_mono h_int_V h_int_XB fun ω ↦ ?_
          have hsq := pow_le_pow_left₀ (schattenNorm_nonneg 2 _)
            (schattenNorm_two_mixingFactor_le (hX_sa ω) hB C) 2
          rw [mul_pow, Real.sq_sqrt (schattenNorm_nonneg 1 _)] at hsq
          simpa only [one_div, inv_pow] using by linarith
      _ = (1 / 4 : ℝ) * ∫ ω, schattenNorm 1 (X ω - B) ∂μ := integral_const_mul _ _
  calc ∑ j : Fin n, schattenNorm 2 (∫ ω, ξ j ω • mixingFactor B C (X ω) ∂μ) ^ 2
      ≤ κ ^ 2 * ∫ ω, schattenNorm 2 (mixingFactor B C (X ω)) ^ 2 ∂μ := h1
    _ ≤ κ ^ 2 * ((1 / 4 : ℝ) * ∫ ω, schattenNorm 1 (X ω - B) ∂μ) :=
        mul_le_mul_of_nonneg_left hint_mono (sq_nonneg κ)
    _ = (κ ^ 2 / 4) * ∫ ω, schattenNorm 1 (X ω - B) ∂μ := by ring

end Bessel

/-! ### 3. Mean-Root Bound and Mixing-Operator Expectation Estimates -/

section ExpectationProp

private lemma sq_integral_le_integral_sq_of_prob {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  let m : ℝ := ∫ x, f x ∂μ
  have hf2_int : Integrable (fun x ↦ f x ^ 2) μ := hf.integrable_sq
  have h2mf_int : Integrable (fun x ↦ 2 * m * f x) μ := (hf.integrable one_le_two).const_mul (2 * m)
  have hint_sub : Integrable (fun x ↦ f x ^ 2 - 2 * m * f x) μ := hf2_int.sub h2mf_int
  have hnonneg : 0 ≤ ∫ x, (f x - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexpand : ∫ x, (f x - m) ^ 2 ∂μ = ∫ x, (f x ^ 2 - 2 * m * f x) + m ^ 2 ∂μ := by
    congr 1; ext x; ring
  rw [hexpand, integral_add hint_sub (integrable_const (m ^ 2)),
    integral_sub hf2_int h2mf_int, integral_const_mul, integral_const, probReal_univ,
    smul_eq_mul, one_mul] at hnonneg
  change 0 ≤ (∫ x, f x ^ 2 ∂μ) - 2 * m * m + m ^ 2 at hnonneg
  linarith

private lemma identDistrib_comp_measurePreserving {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {p : α → β}
    (hp : MeasurePreserving p μ ν) {f : β → γ} (hf : AEMeasurable f ν) :
    IdentDistrib (f ∘ p) f μ ν :=
  { aemeasurable_fst := hf.comp_quasiMeasurePreserving hp.quasiMeasurePreserving
    aemeasurable_snd := hf
    map_eq := by
      rw [← AEMeasurable.map_map_of_aemeasurable (hp.map_eq ▸ hf) hp.measurable.aemeasurable,
        hp.map_eq] }

private lemma indepFun_comp_measurePreserving {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {p : α → β} (hp : MeasurePreserving p μ ν) {f : β → γ} {g : β → δ}
    (hf : AEMeasurable f ν) (hg : AEMeasurable g ν) (hfg : f ⟂ᵢ[ν] g) :
    (f ∘ p) ⟂ᵢ[μ] (g ∘ p) := by
  have hf' : AEMeasurable (f ∘ p) μ := hf.comp_quasiMeasurePreserving hp.quasiMeasurePreserving
  have hg' : AEMeasurable (g ∘ p) μ := hg.comp_quasiMeasurePreserving hp.quasiMeasurePreserving
  rw [indepFun_iff_map_prod_eq_prod_map_map hf' hg']
  have hpair : (fun ω ↦ ((f ∘ p) ω, (g ∘ p) ω)) = (fun z ↦ (f z, g z)) ∘ p := rfl
  rw [hpair, ← AEMeasurable.map_map_of_aemeasurable (hp.map_eq ▸ hf.prodMk hg)
      hp.measurable.aemeasurable, hp.map_eq, hfg.map_prod_eq_prod_map_map hf hg,
    ← AEMeasurable.map_map_of_aemeasurable (hp.map_eq ▸ hf) hp.measurable.aemeasurable,
    ← AEMeasurable.map_map_of_aemeasurable (hp.map_eq ▸ hg) hp.measurable.aemeasurable, hp.map_eq]

private lemma map_triple_eq_prod {Ω d : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X B C : Ω → Matrix d d ℂ} (hX_meas : Measurable X)
    (hBX : IdentDistrib B X μ μ) (hCX : IdentDistrib C X μ μ)
    (h_indep_X_BC : X ⟂ᵢ[μ] (fun ω ↦ (B ω, C ω))) (h_indep_BC : B ⟂ᵢ[μ] C) :
    Measure.map (fun ω ↦ (X ω, (B ω, C ω))) μ =
      (Measure.map X μ).prod ((Measure.map X μ).prod (Measure.map X μ)) := by
  have hBC_aem : AEMeasurable (fun ω ↦ (B ω, C ω)) μ :=
    hBX.aemeasurable_fst.prodMk hCX.aemeasurable_fst
  rw [h_indep_X_BC.map_prod_eq_prod_map_map hX_meas.aemeasurable hBC_aem,
    h_indep_BC.map_prod_eq_prod_map_map hBX.aemeasurable_fst hCX.aemeasurable_fst,
    hBX.map_eq, hCX.map_eq]

private lemma ae_mem_map_finset {Ω d : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Countable d]
    {X : Ω → Matrix d d ℂ} (hX_meas : Measurable X) (hX_fin : (Set.range X).Finite) :
    ∀ᵐ x ∂Measure.map X μ, x ∈ hX_fin.toFinset :=
  (ae_map_iff hX_meas.aemeasurable hX_fin.toFinset.measurableSet).mpr
    (Eventually.of_forall fun ω ↦ hX_fin.mem_toFinset.mpr ⟨ω, rfl⟩)

/-- **Mean-root Cauchy–Schwarz bound**: for independent identically
distributed finite-range random matrices `X, B, C`,
`∫ ω, √(schattenNorm 1 (X ω - B ω) * schattenNorm 1 (C ω - B ω)) ∂μ ≤`
`∫ ω, schattenNorm 1 (X ω - B ω) ∂μ`. -/
theorem integral_sqrt_schattenNorm_one_mul_le
    {Ω d : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype d] [DecidableEq d] {X B C : Ω → Matrix d d ℂ}
    (hX_meas : Measurable X) (hX_fin : (Set.range X).Finite)
    (hBX : IdentDistrib B X μ μ) (hCX : IdentDistrib C X μ μ)
    (h_indep_X_BC : X ⟂ᵢ[μ] (fun ω ↦ (B ω, C ω))) (h_indep_BC : B ⟂ᵢ[μ] C) :
    ∫ ω, √(schattenNorm 1 (X ω - B ω) * schattenNorm 1 (C ω - B ω)) ∂μ ≤
      ∫ ω, schattenNorm 1 (X ω - B ω) ∂μ := by
  let ν : Measure (Matrix d d ℂ) := Measure.map X μ
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr inferInstance
  let S : Finset (Matrix d d ℂ) := hX_fin.toFinset
  have hS_ae : ∀ᵐ x ∂ν, x ∈ S := ae_mem_map_finset hX_meas hX_fin
  let Φ : Ω → Matrix d d ℂ × (Matrix d d ℂ × Matrix d d ℂ) := fun ω ↦ (X ω, (B ω, C ω))
  have hΦ_aem : AEMeasurable Φ μ :=
    hX_meas.aemeasurable.prodMk (hBX.aemeasurable_fst.prodMk hCX.aemeasurable_fst)
  have hmap : Measure.map Φ μ = ν.prod (ν.prod ν) :=
    map_triple_eq_prod hX_meas hBX hCX h_indep_X_BC h_indep_BC
  let g : Matrix d d ℂ × (Matrix d d ℂ × Matrix d d ℂ) → ℝ :=
    fun p ↦ √(schattenNorm 1 (p.1 - p.2.1) * schattenNorm 1 (p.2.2 - p.2.1))
  have hg_int : Integrable g (ν.prod (ν.prod ν)) :=
    integrable_of_ae_finite (S ×ˢ (S ×ˢ S))
      (ae_mem_prod_finset S (S ×ˢ S) hS_ae (ae_mem_prod_finset S S hS_ae hS_ae)) g
  have hLHS : ∫ ω, g (Φ ω) ∂μ = ∫ p, g p ∂(ν.prod (ν.prod ν)) := by
    rw [← hmap]; exact (integral_map hΦ_aem (hmap ▸ hg_int.aestronglyMeasurable)).symm
  let h₂ : Matrix d d ℂ × Matrix d d ℂ → ℝ := fun xb ↦ ∫ c, g (xb.1, (xb.2, c)) ∂ν
  have hh₂_int : Integrable h₂ (ν.prod ν) :=
    integrable_of_ae_finite (S ×ˢ S) (ae_mem_prod_finset S S hS_ae hS_ae) h₂
  have h_iter1 : ∫ p, g p ∂(ν.prod (ν.prod ν)) = ∫ b, ∫ x, h₂ (x, b) ∂ν ∂ν := by
    rw [integral_prod g hg_int]
    have h_inner (x : Matrix d d ℂ) :
        ∫ bc, g (x, bc) ∂(ν.prod ν) = ∫ b, h₂ (x, b) ∂ν :=
      integral_prod _ (integrable_of_ae_finite (S ×ˢ S) (ae_mem_prod_finset S S hS_ae hS_ae) _)
    simp_rw [h_inner, ← integral_prod h₂ hh₂_int, integral_prod_symm h₂ hh₂_int]
  have h_b_bound (b : Matrix d d ℂ) :
      ∫ x, h₂ (x, b) ∂ν ≤ ∫ x, schattenNorm 1 (x - b) ∂ν := by
    have h_split (x : Matrix d d ℂ) :
        h₂ (x, b) = √(schattenNorm 1 (x - b)) * ∫ c, √(schattenNorm 1 (c - b)) ∂ν := by
      have hmul : (fun c ↦ g (x, (b, c))) =
          fun c ↦ √(schattenNorm 1 (x - b)) * √(schattenNorm 1 (c - b)) := by
        ext c; exact Real.sqrt_mul (schattenNorm_nonneg 1 _) _
      simp only [h₂, hmul, integral_const_mul]
    simp_rw [h_split, integral_mul_const, ← sq]
    calc (∫ x, √(schattenNorm 1 (x - b)) ∂ν) ^ 2
        ≤ ∫ x, (√(schattenNorm 1 (x - b))) ^ 2 ∂ν :=
          sq_integral_le_integral_sq_of_prob (memLp_of_ae_finite S hS_ae _ 2)
      _ = ∫ x, schattenNorm 1 (x - b) ∂ν :=
          integral_congr_ae (Eventually.of_forall fun x ↦ Real.sq_sqrt (schattenNorm_nonneg 1 _))
  have h_indep_XB : X ⟂ᵢ[μ] B := h_indep_X_BC.comp measurable_id measurable_fst
  have hΦ_XB : Measure.map (fun ω ↦ (X ω, B ω)) μ = ν.prod ν := by
    rw [h_indep_XB.map_prod_eq_prod_map_map hX_meas.aemeasurable hBX.aemeasurable_fst, hBX.map_eq]
  have h_XB_int : Integrable (fun p : Matrix d d ℂ × Matrix d d ℂ ↦ schattenNorm 1 (p.1 - p.2))
      (ν.prod ν) :=
    integrable_of_ae_finite (S ×ˢ S) (ae_mem_prod_finset S S hS_ae hS_ae) _
  calc ∫ ω, √(schattenNorm 1 (X ω - B ω) * schattenNorm 1 (C ω - B ω)) ∂μ
      = ∫ p, g p ∂(ν.prod (ν.prod ν)) := hLHS
    _ = ∫ b, ∫ x, h₂ (x, b) ∂ν ∂ν := h_iter1
    _ ≤ ∫ b, ∫ x, schattenNorm 1 (x - b) ∂ν ∂ν :=
        integral_mono (integrable_of_ae_finite S hS_ae _) (integrable_of_ae_finite S hS_ae _)
          h_b_bound
    _ = ∫ p : Matrix d d ℂ × Matrix d d ℂ, schattenNorm 1 (p.1 - p.2) ∂(ν.prod ν) :=
        (integral_prod_symm _ h_XB_int).symm
    _ = ∫ ω, schattenNorm 1 (X ω - B ω) ∂μ := by
        rw [← hΦ_XB]
        exact integral_map (hX_meas.aemeasurable.prodMk hBX.aemeasurable_fst)
          (hΦ_XB ▸ h_XB_int.aestronglyMeasurable)

private lemma integrable_comp_triple_of_indep {Ω d E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Countable d] [NormedAddCommGroup E]
    {X B C : Ω → Matrix d d ℂ} (hX_meas : Measurable X) (hX_fin : (Set.range X).Finite)
    (hBX : IdentDistrib B X μ μ) (hCX : IdentDistrib C X μ μ)
    (h_indep_X_BC : X ⟂ᵢ[μ] (fun ω ↦ (B ω, C ω))) (h_indep_BC : B ⟂ᵢ[μ] C)
    (f : Matrix d d ℂ × (Matrix d d ℂ × Matrix d d ℂ) → E) :
    Integrable (fun ω ↦ f (X ω, (B ω, C ω))) μ := by
  let ν : Measure (Matrix d d ℂ) := Measure.map X μ
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr inferInstance
  let S : Finset (Matrix d d ℂ) := hX_fin.toFinset
  have hS_ae : ∀ᵐ x ∂ν, x ∈ S := ae_mem_map_finset hX_meas hX_fin
  have hΦ_aem : AEMeasurable (fun ω ↦ (X ω, (B ω, C ω))) μ :=
    hX_meas.aemeasurable.prodMk (hBX.aemeasurable_fst.prodMk hCX.aemeasurable_fst)
  have hmap : Measure.map (fun ω ↦ (X ω, (B ω, C ω))) μ = ν.prod (ν.prod ν) :=
    map_triple_eq_prod hX_meas hBX hCX h_indep_X_BC h_indep_BC
  have hint : Integrable f (ν.prod (ν.prod ν)) :=
    integrable_of_ae_finite (S ×ˢ (S ×ˢ S))
      (ae_mem_prod_finset S (S ×ˢ S) hS_ae (ae_mem_prod_finset S S hS_ae hS_ae)) f
  rw [← hmap] at hint
  exact (integrable_map_measure hint.aestronglyMeasurable hΦ_aem).mp hint

/-- **Expectation approximation bound** (`\label{eq:approx}`, single-space `IndepFun` formulation):
if `X` is a measurable finite-range Hermitian random matrix, `B, C` are copies of `X` with `X`
independent of `(B, C)` and `B` independent of `C`, then for every `A₀ : Matrix d d ℂ`
(strictly generalizing the paper's `A₀ ∈ M_d^{sa}` statement),
`schattenNorm 1 (∫ ω, mixingOp (X ω) (B ω) (C ω) ∂μ - A₀) ≤`
`3 * ∫ ω, schattenNorm 1 (X ω - A₀) ∂μ`. -/
theorem schattenNorm_one_integral_mixingOp_sub_le
    {Ω d : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype d] [DecidableEq d] {X B C : Ω → Matrix d d ℂ}
    (hX_meas : Measurable X) (hX_sa : ∀ ω, (X ω).IsHermitian)
    (hX_fin : (Set.range X).Finite)
    (hBX : IdentDistrib B X μ μ) (hCX : IdentDistrib C X μ μ)
    (h_indep_X_BC : X ⟂ᵢ[μ] (fun ω ↦ (B ω, C ω))) (h_indep_BC : B ⟂ᵢ[μ] C)
    (A₀ : Matrix d d ℂ) :
    schattenNorm 1 (∫ ω, mixingOp (X ω) (B ω) (C ω) ∂μ - A₀) ≤
      3 * ∫ ω, schattenNorm 1 (X ω - A₀) ∂μ := by
  let intM := integrable_comp_triple_of_indep (E := Matrix d d ℂ) hX_meas hX_fin hBX hCX
    h_indep_X_BC h_indep_BC
  let intR := integrable_comp_triple_of_indep (E := ℝ) hX_meas hX_fin hBX hCX
    h_indep_X_BC h_indep_BC
  have hint_mix := intM (fun p ↦ mixingOp p.1 p.2.1 p.2.2 - A₀)
  have hint_mix0 := intM (fun p ↦ mixingOp p.1 p.2.1 p.2.2)
  have hint_lhs_norm := intR (fun p ↦ schattenNorm 1 (mixingOp p.1 p.2.1 p.2.2 - A₀))
  have hint_root := intR (fun p ↦ √(schattenNorm 1 (p.1 - p.2.1) * schattenNorm 1 (p.2.2 - p.2.1)))
  have hint_BA₀ := intR (fun p ↦ schattenNorm 1 (p.2.1 - A₀))
  have hint_XB := intR (fun p ↦ schattenNorm 1 (p.1 - p.2.1))
  have hint_XA₀ : Integrable (fun ω ↦ schattenNorm 1 (X ω - A₀)) μ :=
    finite_range_comp_integrable hX_meas hX_fin (fun M ↦ schattenNorm 1 (M - A₀))
  have hB_ae_sa : ∀ᵐ ω ∂μ, (B ω).IsHermitian := identDistrib_ae_isHermitian hX_sa hX_fin hBX
  have hC_ae_sa : ∀ᵐ ω ∂μ, (C ω).IsHermitian := identDistrib_ae_isHermitian hX_sa hX_fin hCX
  have h_sub_int :
      (∫ ω, mixingOp (X ω) (B ω) (C ω) ∂μ) - A₀ =
        ∫ ω, (mixingOp (X ω) (B ω) (C ω) - A₀) ∂μ := by
    rw [integral_sub hint_mix0 (integrable_const A₀), integral_const, probReal_univ, one_smul]
  have h_pt_ae : ∀ᵐ ω ∂μ,
      schattenNorm 1 (mixingOp (X ω) (B ω) (C ω) - A₀) ≤
        √(schattenNorm 1 (X ω - B ω) * schattenNorm 1 (C ω - B ω)) +
          schattenNorm 1 (B ω - A₀) := by
    filter_upwards [hB_ae_sa, hC_ae_sa] with ω hBω hCω
    have htri : schattenNorm 1 (mixingOp (X ω) (B ω) (C ω) - A₀) ≤
        schattenNorm 1 (mixingOp (X ω) (B ω) (C ω) - B ω) + schattenNorm 1 (B ω - A₀) := by
      have hsplit : mixingOp (X ω) (B ω) (C ω) - A₀ =
          (mixingOp (X ω) (B ω) (C ω) - B ω) + (B ω - A₀) := by abel
      rw [hsplit]
      exact schattenNorm_add_le le_rfl _ _
    exact htri.trans (add_le_add_left (schattenNorm_one_mixingOp_sub_le (hX_sa ω) hBω hCω) _)
  have h_XB_tri : ∀ ω,
      schattenNorm 1 (X ω - B ω) ≤ schattenNorm 1 (X ω - A₀) + schattenNorm 1 (B ω - A₀) := by
    intro ω
    calc schattenNorm 1 (X ω - B ω)
        = schattenNorm 1 ((X ω - A₀) + (A₀ - B ω)) := by congr 1; abel
      _ ≤ schattenNorm 1 (X ω - A₀) + schattenNorm 1 (A₀ - B ω) := schattenNorm_add_le le_rfl _ _
      _ = schattenNorm 1 (X ω - A₀) + schattenNorm 1 (B ω - A₀) := by
          rw [schattenNorm_one_sub_comm A₀ (B ω)]
  have h_BA₀_eq : ∫ ω, schattenNorm 1 (B ω - A₀) ∂μ = ∫ ω, schattenNorm 1 (X ω - A₀) ∂μ := by
    have hcont : Continuous (fun M : Matrix d d ℂ ↦ schattenNorm 1 (M - A₀)) :=
      continuous_schattenNorm_one.comp (continuous_id.sub continuous_const)
    exact (hBX.comp hcont.measurable).integral_eq
  calc schattenNorm 1 (∫ ω, mixingOp (X ω) (B ω) (C ω) ∂μ - A₀)
      = schattenNorm 1 (∫ ω, (mixingOp (X ω) (B ω) (C ω) - A₀) ∂μ) := by rw [h_sub_int]
    _ ≤ ∫ ω, schattenNorm 1 (mixingOp (X ω) (B ω) (C ω) - A₀) ∂μ :=
        schattenNorm_one_integral_le hint_mix
    _ ≤ ∫ ω, (√(schattenNorm 1 (X ω - B ω) * schattenNorm 1 (C ω - B ω)) +
          schattenNorm 1 (B ω - A₀)) ∂μ :=
        integral_mono_ae hint_lhs_norm (hint_root.add hint_BA₀) h_pt_ae
    _ = ∫ ω, √(schattenNorm 1 (X ω - B ω) * schattenNorm 1 (C ω - B ω)) ∂μ +
          ∫ ω, schattenNorm 1 (B ω - A₀) ∂μ :=
        integral_add hint_root hint_BA₀
    _ ≤ ∫ ω, schattenNorm 1 (X ω - B ω) ∂μ + ∫ ω, schattenNorm 1 (B ω - A₀) ∂μ :=
        add_le_add_left (integral_sqrt_schattenNorm_one_mul_le hX_meas hX_fin hBX hCX
          h_indep_X_BC h_indep_BC) _
    _ ≤ (∫ ω, schattenNorm 1 (X ω - A₀) ∂μ + ∫ ω, schattenNorm 1 (B ω - A₀) ∂μ) +
          ∫ ω, schattenNorm 1 (B ω - A₀) ∂μ := by
        refine add_le_add_left ?_ _
        calc ∫ ω, schattenNorm 1 (X ω - B ω) ∂μ
            ≤ ∫ ω, (schattenNorm 1 (X ω - A₀) + schattenNorm 1 (B ω - A₀)) ∂μ :=
              integral_mono hint_XB (hint_XA₀.add hint_BA₀) h_XB_tri
          _ = ∫ ω, schattenNorm 1 (X ω - A₀) ∂μ + ∫ ω, schattenNorm 1 (B ω - A₀) ∂μ :=
              integral_add hint_XA₀ hint_BA₀
    _ = 3 * ∫ ω, schattenNorm 1 (X ω - A₀) ∂μ := by rw [h_BA₀_eq]; ring

/-- **Expectation approximation bound** (`\label{eq:approx}`, product-space formulation on
`Ω₁ × Ω₂ × Ω₃` with `μ₁.prod (μ₂.prod μ₃)`): if `X` is a measurable finite-range Hermitian random
matrix on `Ω₁` and `B, C` are identically distributed to `X` on `Ω₂, Ω₃`, then for every
`A₀ : Matrix d d ℂ` (generalizing the paper's `A₀ ∈ M_d^{sa}` statement),
`schattenNorm 1 (∫ ω, mixingOp (X ω.1) (B ω.2.1) (C ω.2.2) ∂(μ₁.prod (μ₂.prod μ₃)) - A₀) ≤`
`3 * ∫ ω, schattenNorm 1 (X ω - A₀) ∂μ₁`. -/
theorem schattenNorm_one_integral_mixingOp_sub_le_prod
    {Ω₁ Ω₂ Ω₃ d : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {μ₃ : Measure Ω₃}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃]
    [Fintype d] [DecidableEq d]
    {X : Ω₁ → Matrix d d ℂ} {B : Ω₂ → Matrix d d ℂ} {C : Ω₃ → Matrix d d ℂ}
    (hX_meas : Measurable X) (hX_sa : ∀ ω, (X ω).IsHermitian)
    (hX_fin : (Set.range X).Finite)
    (hBX : IdentDistrib B X μ₂ μ₁) (hCX : IdentDistrib C X μ₃ μ₁)
    (A₀ : Matrix d d ℂ) :
    schattenNorm 1 (∫ ω : Ω₁ × Ω₂ × Ω₃,
        mixingOp (X ω.1) (B ω.2.1) (C ω.2.2) ∂(μ₁.prod (μ₂.prod μ₃)) - A₀) ≤
      3 * ∫ ω : Ω₁, schattenNorm 1 (X ω - A₀) ∂μ₁ := by
  let μ : Measure (Ω₁ × Ω₂ × Ω₃) := μ₁.prod (μ₂.prod μ₃)
  let X' : Ω₁ × Ω₂ × Ω₃ → Matrix d d ℂ := fun ω ↦ X ω.1
  let B' : Ω₁ × Ω₂ × Ω₃ → Matrix d d ℂ := fun ω ↦ B ω.2.1
  let C' : Ω₁ × Ω₂ × Ω₃ → Matrix d d ℂ := fun ω ↦ C ω.2.2
  have hX'_id : IdentDistrib X' X μ μ₁ :=
    identDistrib_comp_measurePreserving measurePreserving_fst hX_meas.aemeasurable
  have hB'_id : IdentDistrib B' B μ μ₂ :=
    identDistrib_comp_measurePreserving (measurePreserving_fst.comp measurePreserving_snd)
      hBX.aemeasurable_fst
  have hC'_id : IdentDistrib C' C μ μ₃ :=
    identDistrib_comp_measurePreserving (measurePreserving_snd.comp measurePreserving_snd)
      hCX.aemeasurable_fst
  have hBC_aem : AEMeasurable (fun p : Ω₂ × Ω₃ ↦ (B p.1, C p.2)) (μ₂.prod μ₃) :=
    (hBX.aemeasurable_fst.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      (hCX.aemeasurable_fst.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have h_indep_BC : B' ⟂ᵢ[μ] C' :=
    indepFun_comp_measurePreserving measurePreserving_snd
      (hBX.aemeasurable_fst.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
      (hCX.aemeasurable_fst.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
      (indepFun_prod₀ hBX.aemeasurable_fst hCX.aemeasurable_fst)
  have hmain := schattenNorm_one_integral_mixingOp_sub_le (hX_meas.comp measurable_fst)
    (fun ω ↦ hX_sa ω.1) (hX_fin.subset (by rintro _ ⟨ω, rfl⟩; exact ⟨ω.1, rfl⟩))
    ((hB'_id.trans hBX).trans hX'_id.symm) ((hC'_id.trans hCX).trans hX'_id.symm)
    (indepFun_prod₀ hX_meas.aemeasurable hBC_aem) h_indep_BC A₀
  have hrhs : ∫ ω : Ω₁ × Ω₂ × Ω₃, schattenNorm 1 (X' ω - A₀) ∂μ =
      ∫ ω : Ω₁, schattenNorm 1 (X ω - A₀) ∂μ₁ :=
    (hX'_id.comp (continuous_schattenNorm_one.comp
      (continuous_id.sub continuous_const)).measurable).integral_eq
  change schattenNorm 1 (∫ ω : Ω₁ × Ω₂ × Ω₃,
      mixingOp (X ω.1) (B ω.2.1) (C ω.2.2) ∂μ - A₀) ≤
    3 * ∫ ω : Ω₁ × Ω₂ × Ω₃, schattenNorm 1 (X' ω - A₀) ∂μ at hmain
  rwa [hrhs] at hmain

/-- Specialized three-copy product corollary of
`Matrix.schattenNorm_one_integral_mixingOp_sub_le_prod` on `(Ω × Ω × Ω, μ.prod (μ.prod μ))`. -/
theorem schattenNorm_one_integral_mixingOp_sub_le_prod_self
    {Ω d : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype d] [DecidableEq d] {X : Ω → Matrix d d ℂ}
    (hX_meas : Measurable X) (hX_sa : ∀ ω, (X ω).IsHermitian)
    (hX_fin : (Set.range X).Finite) (A₀ : Matrix d d ℂ) :
    schattenNorm 1 (∫ ω : Ω × Ω × Ω,
        mixingOp (X ω.1) (X ω.2.1) (X ω.2.2) ∂(μ.prod (μ.prod μ)) - A₀) ≤
      3 * ∫ ω : Ω, schattenNorm 1 (X ω - A₀) ∂μ :=
  schattenNorm_one_integral_mixingOp_sub_le_prod hX_meas hX_sa hX_fin
    (IdentDistrib.refl hX_meas.aemeasurable) (IdentDistrib.refl hX_meas.aemeasurable) A₀

private lemma schattenNorm_one_add_mul_cfc_sqrt_le {d : Type*} [Fintype d] [DecidableEq d]
    (Y B C : Matrix d d ℂ) :
    schattenNorm 1 (Y * CFC.sqrt (CFC.abs (C - B)) + CFC.sqrt (CFC.abs (C - B)) * Yᴴ) ≤
      2 * schattenNorm 2 Y * √(schattenNorm 1 (C - B)) := by
  let R : Matrix d d ℂ := CFC.sqrt (CFC.abs (C - B))
  have hR_herm : R.IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (CFC.abs (C - B)))).isHermitian
  have hconj : R * Yᴴ = (Y * R)ᴴ := by rw [conjTranspose_mul, hR_herm.eq]
  calc schattenNorm 1 (Y * R + R * Yᴴ)
      ≤ schattenNorm 1 (Y * R) + schattenNorm 1 (R * Yᴴ) := schattenNorm_add_le le_rfl _ _
    _ = 2 * schattenNorm 1 (Y * R) := by
        rw [hconj, schattenNorm_conjTranspose zero_lt_one, two_mul]
    _ ≤ 2 * (schattenNorm 2 Y * schattenNorm 2 R) :=
        mul_le_mul_of_nonneg_left (schattenNorm_one_mul_le_two Y R) (by norm_num)
    _ = 2 * schattenNorm 2 Y * √(schattenNorm 1 (C - B)) := by
        dsimp only [R]; rw [schattenNorm_two_cfc_sqrt_abs (C - B)]; ring

private lemma inner_score_mixingOp_bound
    {α d : Type*} [MeasurableSpace α] {ρ : Measure α} [IsProbabilityMeasure ρ]
    [Fintype d] [DecidableEq d] {n : ℕ}
    {X_clean : α → Matrix d d ℂ} (hX_meas : Measurable X_clean)
    (hX_sa : ∀ x, (X_clean x).IsHermitian) (hX_fin : (Set.range X_clean).Finite)
    {ξ : Fin n → α → ℝ} (hξ_memLp : ∀ j, MemLp (ξ j) 2 ρ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hξ_mean : ∀ j, ∫ x, ξ j x ∂ρ = 0)
    (hξ_cov : ∀ i j, ∫ x, ξ i x * ξ j x ∂ρ = if i = j then κ ^ 2 else 0)
    {b c : Matrix d d ℂ} (hb_sa : b.IsHermitian) (hc_sa : c.IsHermitian) :
    √(∑ j : Fin n, schattenNorm 1 (∫ x, ξ j x • mixingOp (X_clean x) b c ∂ρ) ^ 2) ≤
      κ * √(schattenNorm 1 (c - b) * ∫ x, schattenNorm 1 (X_clean x - b) ∂ρ) := by
  let R : Matrix d d ℂ := CFC.sqrt (CFC.abs (c - b))
  let Y : Fin n → Matrix d d ℂ := fun j ↦ ∫ x, ξ j x • mixingFactor b c (X_clean x) ∂ρ
  have hT_factor (j : Fin n) :
      ∫ x, ξ j x • mixingOp (X_clean x) b c ∂ρ = Y j * R + R * (Y j)ᴴ := by
    have h_expand : (fun x ↦ ξ j x • mixingOp (X_clean x) b c) =
        fun x ↦ ξ j x • b +
          (ξ j x • mixingFactor b c (X_clean x) * R +
            R * (ξ j x • mixingFactor b c (X_clean x))ᴴ) := by
      funext x
      rw [mixingOp_eq_add_factor (hX_sa x) hb_sa hc_sa]
      simp only [smul_add, add_assoc, R]; congr 1; congr 1
      · ext i k; simp [Matrix.mul_apply, Complex.real_smul, Finset.mul_sum, mul_assoc]
      · have hconj_smul : (ξ j x • mixingFactor b c (X_clean x))ᴴ =
            (ξ j x : ℂ) • (mixingFactor b c (X_clean x))ᴴ := by
          ext i k; simp [Complex.real_smul]
        rw [hconj_smul]; ext i k
        simp [Matrix.mul_apply, Complex.real_smul, Finset.mul_sum, mul_left_comm]
    have hV_memLp : MemLp (fun x ↦ mixingFactor b c (X_clean x)) 2 ρ :=
      finite_range_comp_memLp hX_meas hX_fin (mixingFactor b c) 2
    have hξV_int : Integrable (fun x ↦ ξ j x • mixingFactor b c (X_clean x)) ρ :=
      ((hξ_memLp j).smul hV_memLp).integrable le_rfl
    let L_right : Matrix d d ℂ →L[ℝ] Matrix d d ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M * R
          map_add' := fun M₁ M₂ ↦ Matrix.add_mul M₁ M₂ R
          map_smul' := fun r M ↦ by
            ext i k; simp [Matrix.mul_apply, Complex.real_smul, Finset.mul_sum, mul_assoc] }
    let L_left : Matrix d d ℂ →L[ℝ] Matrix d d ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ R * Mᴴ
          map_add' := fun M₁ M₂ ↦ by simp [conjTranspose_add, Matrix.mul_add]
          map_smul' := fun r M ↦ by
            simp only [RingHom.id_apply]; ext i k
            simp [Matrix.mul_apply, Complex.real_smul, Finset.mul_sum, mul_left_comm] }
    have hint1 : Integrable (fun x ↦ ξ j x • b) ρ :=
      ((hξ_memLp j).integrable one_le_two).smul_const b
    have hint2 : Integrable (fun x ↦ L_right (ξ j x • mixingFactor b c (X_clean x))) ρ :=
      L_right.integrable_comp hξV_int
    have hint3 : Integrable (fun x ↦ L_left (ξ j x • mixingFactor b c (X_clean x))) ρ :=
      L_left.integrable_comp hξV_int
    have hint23 : Integrable (fun x ↦ ξ j x • mixingFactor b c (X_clean x) * R +
        R * (ξ j x • mixingFactor b c (X_clean x))ᴴ) ρ := hint2.add hint3
    have hb0 : ∫ x, ξ j x • b ∂ρ = 0 := by rw [integral_smul_const, hξ_mean j, zero_smul]
    rw [h_expand, integral_add hint1 hint23, hb0, zero_add]
    exact (integral_add hint2 hint3).trans
      (congrArg₂ (· + ·) (L_right.integral_comp_comm hξV_int) (L_left.integral_comp_comm hξV_int))
  have h_sum_le : ∑ j : Fin n, schattenNorm 1 (∫ x, ξ j x • mixingOp (X_clean x) b c ∂ρ) ^ 2 ≤
      (4 * schattenNorm 1 (c - b)) * ∑ j : Fin n, schattenNorm 2 (Y j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hT_factor j]
    have hsq := pow_le_pow_left₀ (schattenNorm_nonneg 1 _)
      (schattenNorm_one_add_mul_cfc_sqrt_le (Y j) b c) 2
    calc schattenNorm 1 (Y j * R + R * (Y j)ᴴ) ^ 2
        ≤ (2 * schattenNorm 2 (Y j) * √(schattenNorm 1 (c - b))) ^ 2 := hsq
      _ = 4 * (√(schattenNorm 1 (c - b))) ^ 2 * schattenNorm 2 (Y j) ^ 2 := by ring
      _ = (4 * schattenNorm 1 (c - b)) * schattenNorm 2 (Y j) ^ 2 := by
          rw [Real.sq_sqrt (schattenNorm_nonneg 1 _)]
  have hbessel := sum_schattenNorm_two_integral_smul_mixingFactor_le_one_fourth
    hX_meas hX_sa hX_fin hb_sa c hξ_memLp hκ hξ_cov
  have h_comb : ∑ j : Fin n, schattenNorm 1 (∫ x, ξ j x • mixingOp (X_clean x) b c ∂ρ) ^ 2 ≤
      κ ^ 2 * (schattenNorm 1 (c - b) * ∫ x, schattenNorm 1 (X_clean x - b) ∂ρ) := by
    calc ∑ j : Fin n, schattenNorm 1 (∫ x, ξ j x • mixingOp (X_clean x) b c ∂ρ) ^ 2
        ≤ (4 * schattenNorm 1 (c - b)) * ∑ j : Fin n, schattenNorm 2 (Y j) ^ 2 := h_sum_le
      _ ≤ (4 * schattenNorm 1 (c - b)) *
            ((κ ^ 2 / 4) * ∫ x, schattenNorm 1 (X_clean x - b) ∂ρ) :=
          mul_le_mul_of_nonneg_left hbessel
            (mul_nonneg (by norm_num) (schattenNorm_nonneg 1 _))
      _ = κ ^ 2 * (schattenNorm 1 (c - b) * ∫ x, schattenNorm 1 (X_clean x - b) ∂ρ) := by ring
  calc √(∑ j : Fin n, schattenNorm 1 (∫ x, ξ j x • mixingOp (X_clean x) b c ∂ρ) ^ 2)
      ≤ √(κ ^ 2 * (schattenNorm 1 (c - b) * ∫ x, schattenNorm 1 (X_clean x - b) ∂ρ)) :=
        Real.sqrt_le_sqrt h_comb
    _ = √(κ ^ 2) * √(schattenNorm 1 (c - b) * ∫ x, schattenNorm 1 (X_clean x - b) ∂ρ) :=
        Real.sqrt_mul (sq_nonneg κ) _
    _ = κ * √(schattenNorm 1 (c - b) * ∫ x, schattenNorm 1 (X_clean x - b) ∂ρ) := by
        rw [Real.sqrt_sq hκ]

/-- **Score-weighted gradient bound** (`\label{eq:scorebound}`, single-space `IndepFun`
formulation): if `X` is a measurable finite-range Hermitian random matrix on `(Ω, μ)`,
`ξ_1, ..., ξ_n ∈ L²(μ)` satisfy `\label{eq:scores}` (`𝔼 ξ_j = 0`, `𝔼(ξ_i ξ_j) = κ^2 δ_{ij}`),
and `(B, C)` are independent copies of `X` with `(X, ξ)` independent of `(B, C)` and `B`
independent of `C`, then
`√(∑ j, schattenNorm 1 (∫ ω, ξ j ω • mixingOp (X ω) (B ω) (C ω) ∂μ) ^ 2) ≤`
`κ * ∫ ω, schattenNorm 1 (X ω - B ω) ∂μ`. -/
theorem sqrt_sum_schattenNorm_one_integral_smul_mixingOp_le
    {Ω d : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype d] [DecidableEq d] {n : ℕ}
    {X B C : Ω → Matrix d d ℂ}
    (hX_meas : Measurable X) (hX_sa : ∀ ω, (X ω).IsHermitian)
    (hX_fin : (Set.range X).Finite)
    {ξ : Fin n → Ω → ℝ} (hξ_memLp : ∀ j, MemLp (ξ j) 2 μ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hξ_mean : ∀ j, ∫ ω, ξ j ω ∂μ = 0)
    (hξ_cov : ∀ i j, ∫ ω, ξ i ω * ξ j ω ∂μ = if i = j then κ ^ 2 else 0)
    (hBX : IdentDistrib B X μ μ) (hCX : IdentDistrib C X μ μ)
    (h_indep_Xξ_BC : (fun ω ↦ (X ω, fun j ↦ ξ j ω)) ⟂ᵢ[μ] (fun ω ↦ (B ω, C ω)))
    (h_indep_BC : B ⟂ᵢ[μ] C) :
    √(∑ j : Fin n, schattenNorm 1 (∫ ω, ξ j ω • mixingOp (X ω) (B ω) (C ω) ∂μ) ^ 2) ≤
      κ * ∫ ω, schattenNorm 1 (X ω - B ω) ∂μ := by
  let S : Finset (Matrix d d ℂ) := hX_fin.toFinset
  let ν : Measure (Matrix d d ℂ) := Measure.map X μ
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr inferInstance
  have hS_ae : ∀ᵐ x ∂ν, x ∈ S := ae_mem_map_finset hX_meas hX_fin
  let Xξ : Ω → Matrix d d ℂ × (Fin n → ℝ) := fun ω ↦ (X ω, fun j ↦ ξ j ω)
  have hξ_aem : AEMeasurable (fun ω j ↦ ξ j ω) μ :=
    AEMeasurable.of_eval fun j ↦ (hξ_memLp j).aestronglyMeasurable.aemeasurable
  have hXξ_aem : AEMeasurable Xξ μ := hX_meas.aemeasurable.prodMk hξ_aem
  let ρ : Measure (Matrix d d ℂ × (Fin n → ℝ)) := Measure.map Xξ μ
  have _ : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hXξ_aem).mpr inferInstance
  have hBC_aem : AEMeasurable (fun ω ↦ (B ω, C ω)) μ :=
    hBX.aemeasurable_fst.prodMk hCX.aemeasurable_fst
  let Φ : Ω → (Matrix d d ℂ × (Fin n → ℝ)) × (Matrix d d ℂ × Matrix d d ℂ) :=
    fun ω ↦ (Xξ ω, (B ω, C ω))
  have hΦ_aem : AEMeasurable Φ μ := hXξ_aem.prodMk hBC_aem
  have hmap : Measure.map Φ μ = ρ.prod (ν.prod ν) := by
    rw [h_indep_Xξ_BC.map_prod_eq_prod_map_map hXξ_aem hBC_aem,
      h_indep_BC.map_prod_eq_prod_map_map hBX.aemeasurable_fst hCX.aemeasurable_fst,
      hBX.map_eq, hCX.map_eq]
  have hXξ_fst_map : Measure.map Prod.fst ρ = ν :=
    (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hXξ_aem).trans rfl
  have hS_ae_ρ : ∀ᵐ xz ∂ρ, xz.1 ∈ S := by
    simp_rw [← Finset.mem_coe]
    exact (ae_map_iff hXξ_aem (measurable_fst S.measurableSet)).mpr
      (Eventually.of_forall fun ω ↦ hX_fin.mem_toFinset.mpr ⟨ω, rfl⟩)
  let X_clean : Matrix d d ℂ × (Fin n → ℝ) → Matrix d d ℂ :=
    fun xz ↦ if xz.1 ∈ S then xz.1 else 0
  have hX_clean_meas : Measurable X_clean :=
    Measurable.ite (measurable_fst S.measurableSet) measurable_fst measurable_const
  have hX_clean_sa : ∀ xz, (X_clean xz).IsHermitian := fun xz ↦ by
    dsimp only [X_clean]; split_ifs with hmem
    · obtain ⟨ω, hω⟩ := hX_fin.mem_toFinset.mp hmem; exact hω ▸ hX_sa ω
    · exact isHermitian_zero
  have hX_clean_fin : (Set.range X_clean).Finite := by
    refine (hX_fin.insert 0).subset ?_
    rintro _ ⟨xz, rfl⟩; dsimp only [X_clean]; split_ifs with hmem
    · exact Or.inr (hX_fin.mem_toFinset.mp hmem)
    · exact Or.inl rfl
  have hX_clean_ae : X_clean =ᵐ[ρ] Prod.fst := by
    filter_upwards [hS_ae_ρ] with xz hxz; simp [X_clean, hxz]
  let ξ_ρ : Fin n → (Matrix d d ℂ × (Fin n → ℝ)) → ℝ := fun j xz ↦ xz.2 j
  have hξ_id (j : Fin n) : IdentDistrib (ξ_ρ j) (ξ j) ρ μ :=
    { aemeasurable_fst := (measurable_pi_apply j |>.comp measurable_snd).aemeasurable
      aemeasurable_snd := (hξ_memLp j).aestronglyMeasurable.aemeasurable
      map_eq :=
        (AEMeasurable.map_map_of_aemeasurable
          (measurable_pi_apply j |>.comp measurable_snd).aemeasurable hXξ_aem).trans rfl }
  have hξρ_memLp (j : Fin n) : MemLp (ξ_ρ j) 2 ρ := (hξ_id j).symm.memLp_snd (hξ_memLp j)
  have hξρ_mean (j : Fin n) : ∫ xz, ξ_ρ j xz ∂ρ = 0 := by
    rw [(hξ_id j).integral_eq, hξ_mean j]
  have hξρ_cov (i j : Fin n) :
      ∫ xz, ξ_ρ i xz * ξ_ρ j xz ∂ρ = if i = j then κ ^ 2 else 0 := by
    let prod_id : IdentDistrib (fun xz : Matrix d d ℂ × (Fin n → ℝ) ↦ ξ_ρ i xz * ξ_ρ j xz)
        (fun ω ↦ ξ i ω * ξ j ω) ρ μ :=
      { aemeasurable_fst :=
          ((measurable_pi_apply i |>.comp measurable_snd).mul
            (measurable_pi_apply j |>.comp measurable_snd)).aemeasurable
        aemeasurable_snd :=
          ((hξ_memLp i).aestronglyMeasurable.aemeasurable.mul
            (hξ_memLp j).aestronglyMeasurable.aemeasurable)
        map_eq :=
          (AEMeasurable.map_map_of_aemeasurable
            ((measurable_pi_apply i |>.comp measurable_snd).mul
              (measurable_pi_apply j |>.comp measurable_snd)).aemeasurable hXξ_aem).trans rfl }
    rw [prod_id.integral_eq, hξ_cov i j]
  have hF_int (j : Fin n) :
      Integrable (fun p : (Matrix d d ℂ × (Fin n → ℝ)) × (Matrix d d ℂ × Matrix d d ℂ) ↦
        p.1.2 j • mixingOp p.1.1 p.2.1 p.2.2) (ρ.prod (ν.prod ν)) := by
    have hS3 : ∀ᵐ p ∂(ν.prod (ν.prod ν)), p ∈ S ×ˢ (S ×ˢ S) :=
      ae_mem_prod_finset S (S ×ˢ S) hS_ae (ae_mem_prod_finset S S hS_ae hS_ae)
    have h_mix_memLp : MemLp (fun ω ↦ mixingOp (X ω) (B ω) (C ω)) 2 μ := by
      have hm : MemLp (fun p : Matrix d d ℂ × (Matrix d d ℂ × Matrix d d ℂ) ↦
          mixingOp p.1 p.2.1 p.2.2) 2 (ν.prod (ν.prod ν)) :=
        memLp_of_ae_finite (S ×ˢ (S ×ˢ S)) hS3 _ 2
      have hΦ_3 : Measure.map (fun ω ↦ (X ω, (B ω, C ω))) μ = ν.prod (ν.prod ν) :=
        map_triple_eq_prod hX_meas hBX hCX
          (h_indep_Xξ_BC.comp measurable_fst measurable_id) h_indep_BC
      rw [← hΦ_3] at hm
      exact (memLp_map_measure_iff hm.aestronglyMeasurable
        (hX_meas.aemeasurable.prodMk hBC_aem)).mp hm
    have hcomp_int : Integrable (fun ω ↦ ξ j ω • mixingOp (X ω) (B ω) (C ω)) μ :=
      ((hξ_memLp j).smul h_mix_memLp).integrable le_rfl
    have hmix_aem : AEStronglyMeasurable
        (fun p : (Matrix d d ℂ × (Fin n → ℝ)) × (Matrix d d ℂ × Matrix d d ℂ) ↦
          mixingOp p.1.1 p.2.1 p.2.2) (ρ.prod (ν.prod ν)) := by
      have h_ae_mem : ∀ᵐ p ∂(ρ.prod (ν.prod ν)), (p.1.1, p.2) ∈ S ×ˢ (S ×ˢ S) := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hS_ae_ρ,
          Measure.quasiMeasurePreserving_snd.ae
            (ae_mem_prod_finset S S hS_ae hS_ae)] with p h1 h2
        exact Finset.mem_product.mpr ⟨h1, h2⟩
      refine ⟨fun p ↦ ∑ q ∈ S ×ˢ (S ×ˢ S),
          Set.indicator (((fun p' : (Matrix d d ℂ × (Fin n → ℝ)) × (Matrix d d ℂ × Matrix d d ℂ) ↦
            (p'.1.1, p'.2)) ⁻¹' ({q} : Set (Matrix d d ℂ × (Matrix d d ℂ × Matrix d d ℂ)))))
            (fun _ ↦ mixingOp q.1 q.2.1 q.2.2) p, ?_, ?_⟩
      · refine Finset.stronglyMeasurable_fun_sum (S ×ˢ (S ×ˢ S)) fun q _ ↦
          stronglyMeasurable_const.indicator ?_
        exact ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
          (MeasurableSet.singleton q)
      · filter_upwards [h_ae_mem] with p hp
        rw [Finset.sum_eq_single (p.1.1, p.2)]
        · simp
        · intro q _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd hp hnot
    have hcoord_aem : AEStronglyMeasurable
        (fun p : (Matrix d d ℂ × (Fin n → ℝ)) × (Matrix d d ℂ × Matrix d d ℂ) ↦ p.1.2 j)
        (ρ.prod (ν.prod ν)) :=
      ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)).aestronglyMeasurable
    have hF_aem : AEStronglyMeasurable
        (fun p : (Matrix d d ℂ × (Fin n → ℝ)) × (Matrix d d ℂ × Matrix d d ℂ) ↦
          p.1.2 j • mixingOp p.1.1 p.2.1 p.2.2) (ρ.prod (ν.prod ν)) :=
      hcoord_aem.smul hmix_aem
    rw [← hmap] at hF_aem ⊢
    exact (integrable_map_measure hF_aem hΦ_aem).mpr hcomp_int
  let T : Fin n → (Matrix d d ℂ × Matrix d d ℂ) → Matrix d d ℂ :=
    fun j bc ↦ ∫ xz, xz.2 j • mixingOp xz.1 bc.1 bc.2 ∂ρ
  have hT_int (j : Fin n) : Integrable (T j) (ν.prod ν) := (hF_int j).integral_prod_right
  have h_eq_LHS (j : Fin n) :
      ∫ ω, ξ j ω • mixingOp (X ω) (B ω) (C ω) ∂μ = ∫ bc, T j bc ∂(ν.prod ν) := by
    have h_m := integral_map hΦ_aem (hmap ▸ (hF_int j).aestronglyMeasurable)
    rw [hmap, integral_prod_symm _ (hF_int j)] at h_m
    exact h_m.symm
  have h_inner_bound : ∀ᵐ bc ∂(ν.prod ν),
      √(∑ j : Fin n, schattenNorm 1 (T j bc) ^ 2) ≤
        κ * √(schattenNorm 1 (bc.2 - bc.1) * ∫ x, schattenNorm 1 (x - bc.1) ∂ν) := by
    filter_upwards [ae_mem_prod_finset S S hS_ae hS_ae] with bc hbc
    rcases Finset.mem_product.mp hbc with ⟨hb_mem, hc_mem⟩
    obtain ⟨ωb, hωb⟩ := hX_fin.mem_toFinset.mp hb_mem
    obtain ⟨ωc, hωc⟩ := hX_fin.mem_toFinset.mp hc_mem
    have h_ae_clean (j : Fin n) : T j bc = ∫ xz, ξ_ρ j xz • mixingOp (X_clean xz) bc.1 bc.2 ∂ρ := by
      refine integral_congr_ae ?_
      filter_upwards [hX_clean_ae] with xz hxz; simp [ξ_ρ, hxz]
    simp_rw [h_ae_clean]
    have h_clean_int :
        ∫ xz, schattenNorm 1 (X_clean xz - bc.1) ∂ρ = ∫ x, schattenNorm 1 (x - bc.1) ∂ν := by
      have hae : (fun xz ↦ schattenNorm 1 (X_clean xz - bc.1)) =ᵐ[ρ]
          fun xz ↦ schattenNorm 1 (xz.1 - bc.1) := by
        filter_upwards [hX_clean_ae] with xz hxz; rw [hxz]
      rw [integral_congr_ae hae, ← hXξ_fst_map]
      exact (integral_map measurable_fst.aemeasurable
        (continuous_schattenNorm_one.comp
          (continuous_id.sub continuous_const)).aestronglyMeasurable).symm
    rw [← h_clean_int]
    exact inner_score_mixingOp_bound hX_clean_meas hX_clean_sa hX_clean_fin
      hξρ_memLp hκ hξρ_mean hξρ_cov (hωb ▸ hX_sa ωb) (hωc ▸ hX_sa ωc)
  have h_outer_b (b : Matrix d d ℂ) :
      ∫ c, √(schattenNorm 1 (c - b) * ∫ x, schattenNorm 1 (x - b) ∂ν) ∂ν ≤
        ∫ x, schattenNorm 1 (x - b) ∂ν := by
    have hsplit : (fun c ↦ √(schattenNorm 1 (c - b) * ∫ x, schattenNorm 1 (x - b) ∂ν)) =
        fun c ↦ √(schattenNorm 1 (c - b)) * √(∫ x, schattenNorm 1 (x - b) ∂ν) := by
      ext c; exact Real.sqrt_mul (schattenNorm_nonneg 1 _) _
    rw [hsplit, integral_mul_const]
    have hcs : ∫ c, √(schattenNorm 1 (c - b)) ∂ν ≤ √(∫ c, schattenNorm 1 (c - b) ∂ν) := by
      have hsq := sq_integral_le_integral_sq_of_prob (memLp_of_ae_finite S hS_ae
        (fun c ↦ √(schattenNorm 1 (c - b))) 2)
      have hsq_eq : ∫ c, (√(schattenNorm 1 (c - b))) ^ 2 ∂ν = ∫ c, schattenNorm 1 (c - b) ∂ν :=
        integral_congr_ae (Eventually.of_forall fun c ↦ Real.sq_sqrt (schattenNorm_nonneg 1 _))
      exact Real.le_sqrt_of_sq_le (hsq_eq ▸ hsq)
    calc (∫ c, √(schattenNorm 1 (c - b)) ∂ν) * √(∫ x, schattenNorm 1 (x - b) ∂ν)
        ≤ √(∫ c, schattenNorm 1 (c - b) ∂ν) * √(∫ x, schattenNorm 1 (x - b) ∂ν) :=
          mul_le_mul_of_nonneg_right hcs (Real.sqrt_nonneg _)
      _ = ∫ x, schattenNorm 1 (x - b) ∂ν :=
          Real.mul_self_sqrt (integral_nonneg fun _ ↦ schattenNorm_nonneg 1 _)
  have hint_sqrt_prod : Integrable
      (fun bc : Matrix d d ℂ × Matrix d d ℂ ↦
        √(schattenNorm 1 (bc.2 - bc.1) * ∫ x, schattenNorm 1 (x - bc.1) ∂ν)) (ν.prod ν) :=
    integrable_of_ae_finite (S ×ˢ S) (ae_mem_prod_finset S S hS_ae hS_ae) _
  have hmap_XB : Measure.map (fun ω ↦ (X ω, B ω)) μ = ν.prod ν := by
    rw [(h_indep_Xξ_BC.comp measurable_fst measurable_fst).map_prod_eq_prod_map_map
      hX_meas.aemeasurable hBX.aemeasurable_fst, hBX.map_eq]
  have hint_xb_prod : Integrable
      (fun p : Matrix d d ℂ × Matrix d d ℂ ↦ schattenNorm 1 (p.1 - p.2)) (ν.prod ν) :=
    integrable_of_ae_finite (S ×ˢ S) (ae_mem_prod_finset S S hS_ae hS_ae) _
  simp_rw [h_eq_LHS]
  calc √(∑ j : Fin n, schattenNorm 1 (∫ bc, T j bc ∂(ν.prod ν)) ^ 2)
      ≤ ∫ bc, √(∑ j : Fin n, schattenNorm 1 (T j bc) ^ 2) ∂(ν.prod ν) :=
        euclidean_schattenNorm_one_integral_le hT_int
    _ ≤ ∫ bc, κ * √(schattenNorm 1 (bc.2 - bc.1) * ∫ x, schattenNorm 1 (x - bc.1) ∂ν)
          ∂(ν.prod ν) :=
        integral_mono_ae
          (integrable_of_ae_finite (S ×ˢ S) (ae_mem_prod_finset S S hS_ae hS_ae) _)
          (integrable_of_ae_finite (S ×ˢ S) (ae_mem_prod_finset S S hS_ae hS_ae) _)
          h_inner_bound
    _ = κ * ∫ bc : Matrix d d ℂ × Matrix d d ℂ,
          √(schattenNorm 1 (bc.2 - bc.1) * ∫ x, schattenNorm 1 (x - bc.1) ∂ν) ∂(ν.prod ν) :=
        integral_const_mul _ _
    _ = κ * ∫ b, ∫ c,
          √(schattenNorm 1 (c - b) * ∫ x, schattenNorm 1 (x - b) ∂ν) ∂ν ∂ν := by
        rw [integral_prod _ hint_sqrt_prod]
    _ ≤ κ * ∫ b, ∫ x, schattenNorm 1 (x - b) ∂ν ∂ν :=
        mul_le_mul_of_nonneg_left
          (integral_mono (integrable_of_ae_finite S hS_ae _) (integrable_of_ae_finite S hS_ae _)
            h_outer_b) hκ
    _ = κ * ∫ p : Matrix d d ℂ × Matrix d d ℂ, schattenNorm 1 (p.1 - p.2) ∂(ν.prod ν) := by
        rw [← integral_prod_symm _ hint_xb_prod]
    _ = κ * ∫ ω, schattenNorm 1 (X ω - B ω) ∂μ := by
        rw [← hmap_XB]; congr 1
        exact integral_map (hX_meas.aemeasurable.prodMk hBX.aemeasurable_fst)
          (hmap_XB ▸ hint_xb_prod.aestronglyMeasurable)

/-- **Score-weighted gradient bound** (`\label{eq:scorebound}`, product-space formulation on
`Ω₁ × Ω₂ × Ω₃` with `μ₁.prod (μ₂.prod μ₃)`): if `X` is a measurable finite-range Hermitian random
matrix on `Ω₁`, `ξ_1, ..., ξ_n ∈ L²(μ₁)` satisfy `\label{eq:scores}`, and `B, C` are identically
distributed to `X` on `Ω₂, Ω₃`, then
`√(∑ j, schattenNorm 1 (∫ ω, ξ j ω.1 • mixingOp (X ω.1) (B ω.2.1) (C ω.2.2) ∂μ) ^ 2) ≤`
`κ * ∫ p, schattenNorm 1 (X p.1 - B p.2) ∂(μ₁.prod μ₂)` for `μ = μ₁.prod (μ₂.prod μ₃)`. -/
theorem sqrt_sum_schattenNorm_one_integral_smul_mixingOp_le_prod
    {Ω₁ Ω₂ Ω₃ d : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {μ₃ : Measure Ω₃}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃]
    [Fintype d] [DecidableEq d] {n : ℕ}
    {X : Ω₁ → Matrix d d ℂ} {B : Ω₂ → Matrix d d ℂ} {C : Ω₃ → Matrix d d ℂ}
    (hX_meas : Measurable X) (hX_sa : ∀ ω, (X ω).IsHermitian)
    (hX_fin : (Set.range X).Finite)
    {ξ : Fin n → Ω₁ → ℝ} (hξ_memLp : ∀ j, MemLp (ξ j) 2 μ₁) {κ : ℝ} (hκ : 0 ≤ κ)
    (hξ_mean : ∀ j, ∫ ω, ξ j ω ∂μ₁ = 0)
    (hξ_cov : ∀ i j, ∫ ω, ξ i ω * ξ j ω ∂μ₁ = if i = j then κ ^ 2 else 0)
    (hBX : IdentDistrib B X μ₂ μ₁) (hCX : IdentDistrib C X μ₃ μ₁) :
    √(∑ j : Fin n, schattenNorm 1 (∫ ω : Ω₁ × Ω₂ × Ω₃, ξ j ω.1 •
        mixingOp (X ω.1) (B ω.2.1) (C ω.2.2) ∂(μ₁.prod (μ₂.prod μ₃))) ^ 2) ≤
      κ * ∫ p : Ω₁ × Ω₂, schattenNorm 1 (X p.1 - B p.2) ∂(μ₁.prod μ₂) := by
  let μ : Measure (Ω₁ × Ω₂ × Ω₃) := μ₁.prod (μ₂.prod μ₃)
  let X' : Ω₁ × Ω₂ × Ω₃ → Matrix d d ℂ := fun ω ↦ X ω.1
  let B' : Ω₁ × Ω₂ × Ω₃ → Matrix d d ℂ := fun ω ↦ B ω.2.1
  let C' : Ω₁ × Ω₂ × Ω₃ → Matrix d d ℂ := fun ω ↦ C ω.2.2
  let ξ' : Fin n → Ω₁ × Ω₂ × Ω₃ → ℝ := fun j ω ↦ ξ j ω.1
  have hmp : MeasurePreserving Prod.fst μ μ₁ := measurePreserving_fst
  have hξ'_mean (j : Fin n) : ∫ ω, ξ' j ω ∂μ = 0 :=
    (identDistrib_comp_measurePreserving hmp
      (hξ_memLp j).aestronglyMeasurable.aemeasurable).integral_eq.trans (hξ_mean j)
  have hξ'_cov (i j : Fin n) : ∫ ω, ξ' i ω * ξ' j ω ∂μ = if i = j then κ ^ 2 else 0 :=
    (identDistrib_comp_measurePreserving hmp
      ((hξ_memLp i).aestronglyMeasurable.aemeasurable.mul
        (hξ_memLp j).aestronglyMeasurable.aemeasurable)).integral_eq.trans (hξ_cov i j)
  have hX'_id : IdentDistrib X' X μ μ₁ :=
    identDistrib_comp_measurePreserving measurePreserving_fst hX_meas.aemeasurable
  have hB'_id : IdentDistrib B' B μ μ₂ :=
    identDistrib_comp_measurePreserving (measurePreserving_fst.comp measurePreserving_snd)
      hBX.aemeasurable_fst
  have hC'_id : IdentDistrib C' C μ μ₃ :=
    identDistrib_comp_measurePreserving (measurePreserving_snd.comp measurePreserving_snd)
      hCX.aemeasurable_fst
  have hXξ_aem : AEMeasurable (fun ω₁ ↦ (X ω₁, fun j ↦ ξ j ω₁)) μ₁ :=
    hX_meas.aemeasurable.prodMk
      (AEMeasurable.of_eval fun j ↦ (hξ_memLp j).aestronglyMeasurable.aemeasurable)
  have hBC_aem : AEMeasurable (fun p : Ω₂ × Ω₃ ↦ (B p.1, C p.2)) (μ₂.prod μ₃) :=
    (hBX.aemeasurable_fst.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      (hCX.aemeasurable_fst.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have h_indep_BC : B' ⟂ᵢ[μ] C' :=
    indepFun_comp_measurePreserving measurePreserving_snd
      (hBX.aemeasurable_fst.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
      (hCX.aemeasurable_fst.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
      (indepFun_prod₀ hBX.aemeasurable_fst hCX.aemeasurable_fst)
  have hX'_meas : Measurable X' := hX_meas.comp measurable_fst
  have hX'_sa : ∀ ω, (X' ω).IsHermitian := fun ω ↦ hX_sa ω.1
  have hX'_fin : (Set.range X').Finite :=
    hX_fin.subset (by rintro _ ⟨ω, rfl⟩; exact ⟨ω.1, rfl⟩)
  have hξ'_memLp (j : Fin n) : MemLp (ξ' j) 2 μ :=
    (hξ_memLp j).comp_measurePreserving measurePreserving_fst
  have hmain := sqrt_sum_schattenNorm_one_integral_smul_mixingOp_le
    hX'_meas hX'_sa hX'_fin hξ'_memLp hκ hξ'_mean hξ'_cov
    ((hB'_id.trans hBX).trans hX'_id.symm) ((hC'_id.trans hCX).trans hX'_id.symm)
    (indepFun_prod₀ hXξ_aem hBC_aem) h_indep_BC
  have hrhs : ∫ ω : Ω₁ × Ω₂ × Ω₃, schattenNorm 1 (X' ω - B' ω) ∂μ =
      ∫ p : Ω₁ × Ω₂, schattenNorm 1 (X p.1 - B p.2) ∂(μ₁.prod μ₂) := by
    have hπ : MeasurePreserving (Prod.map (id : Ω₁ → Ω₁) (Prod.fst : Ω₂ × Ω₃ → Ω₂))
        μ (μ₁.prod μ₂) :=
      (MeasurePreserving.id μ₁).prod (measurePreserving_fst (μ := μ₂) (ν := μ₃))
    have hXB_aem : AEMeasurable (fun p : Ω₁ × Ω₂ ↦ X p.1 - B p.2) (μ₁.prod μ₂) :=
      AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
          (hX_meas.comp measurable_fst))).aemeasurable.sub
          (((measurable_pi_apply j).comp (measurable_pi_apply i)).comp_aemeasurable
            (hBX.aemeasurable_fst.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
    have hg_aem :
        AEMeasurable (fun p : Ω₁ × Ω₂ ↦ schattenNorm 1 (X p.1 - B p.2)) (μ₁.prod μ₂) :=
      continuous_schattenNorm_one.measurable.comp_aemeasurable hXB_aem
    exact (identDistrib_comp_measurePreserving hπ hg_aem).integral_eq
  rw [hrhs] at hmain
  exact hmain

/-- Specialized three-copy product corollary of
`Matrix.sqrt_sum_schattenNorm_one_integral_smul_mixingOp_le_prod` on
`(Ω × Ω × Ω, μ.prod (μ.prod μ))` for `Smoothing.lean`. -/
theorem sqrt_sum_schattenNorm_one_integral_smul_mixingOp_le_prod_self
    {Ω d : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype d] [DecidableEq d] {n : ℕ} {X : Ω → Matrix d d ℂ}
    (hX_meas : Measurable X) (hX_sa : ∀ ω, (X ω).IsHermitian)
    (hX_fin : (Set.range X).Finite)
    {ξ : Fin n → Ω → ℝ} (hξ_memLp : ∀ j, MemLp (ξ j) 2 μ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hξ_mean : ∀ j, ∫ ω, ξ j ω ∂μ = 0)
    (hξ_cov : ∀ i j, ∫ ω, ξ i ω * ξ j ω ∂μ = if i = j then κ ^ 2 else 0) :
    √(∑ j : Fin n, schattenNorm 1 (∫ ω : Ω × Ω × Ω,
        ξ j ω.1 • mixingOp (X ω.1) (X ω.2.1) (X ω.2.2) ∂(μ.prod (μ.prod μ))) ^ 2) ≤
      κ * ∫ p : Ω × Ω, schattenNorm 1 (X p.1 - X p.2) ∂(μ.prod μ) :=
  sqrt_sum_schattenNorm_one_integral_smul_mixingOp_le_prod hX_meas hX_sa hX_fin
    hξ_memLp hκ hξ_mean hξ_cov (IdentDistrib.refl hX_meas.aemeasurable)
    (IdentDistrib.refl hX_meas.aemeasurable)

end ExpectationProp

/-! ### 4. Non-Vacuity `Fin 2` Witness -/

section Witness

private lemma schattenNorm_one_fin_two_of_conjTranspose_mul_self
    {M : Matrix (Fin 2) (Fin 2) ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hMM : Mᴴ * M = ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    schattenNorm 1 M = 2 * r := by
  let R : Matrix (Fin 2) (Fin 2) ℂ := (r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hR_psd : R.PosSemidef := by
    have h := (PosSemidef.one (n := Fin 2) (R := ℂ)).smul hr
    have heq : r • (1 : Matrix (Fin 2) (Fin 2) ℂ) = R := by
      ext i j; by_cases hij : i = j <;> simp [R, hij, Complex.real_smul]
    rwa [heq] at h
  have hRR : R * R = Mᴴ * M := by
    rw [hMM]; simp only [R, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]
    congr 1; push_cast; ring
  have habs : CFC.abs M = R := by
    rw [CFC.abs, star_eq_conjTranspose, ← hRR, CFC.sqrt_mul_self R hR_psd.nonneg]
  rw [schattenNorm_eq_re_trace_rpow, habs, CFC.rpow_one _ hR_psd.nonneg, div_one, Real.rpow_one]
  simp [R, Matrix.trace]

private lemma integral_bool_uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure Bool)
    (hμ : μ = ((2 : ℝ≥0∞)⁻¹) • (Measure.dirac false + Measure.dirac true)) (f : Bool → E) :
    ∫ b, f b ∂μ = (1 / 2 : ℝ) • (f false + f true) := by
  have hint (a : Bool) : Integrable f (Measure.dirac a) :=
    integrable_of_ae_finite Finset.univ (Eventually.of_forall fun _ ↦ Finset.mem_univ _) f
  rw [hμ, integral_smul_measure, integral_add_measure (hint false) (hint true),
    integral_dirac, integral_dirac]
  have hhalf : ((2 : ℝ≥0∞)⁻¹).toReal = (1 / 2 : ℝ) := by norm_num
  rw [hhalf]

private lemma integral_bool_prod3_uniform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure Bool) [IsProbabilityMeasure μ]
    (hμ : μ = ((2 : ℝ≥0∞)⁻¹) • (Measure.dirac false + Measure.dirac true))
    (F : Bool → Bool → Bool → E) :
    ∫ ω : Bool × Bool × Bool, F ω.1 ω.2.1 ω.2.2 ∂(μ.prod (μ.prod μ)) =
      (1 / 8 : ℝ) • ((F false false false + F false false true) +
        (F false true false + F false true true) +
        ((F true false false + F true false true) +
        (F true true false + F true true true))) := by
  have hint3 : Integrable (fun ω : Bool × Bool × Bool ↦ F ω.1 ω.2.1 ω.2.2)
      (μ.prod (μ.prod μ)) :=
    integrable_of_ae_finite Finset.univ (Eventually.of_forall fun _ ↦ Finset.mem_univ _) _
  have hint2 (a : Bool) : Integrable (fun p : Bool × Bool ↦ F a p.1 p.2) (μ.prod μ) :=
    integrable_of_ae_finite Finset.univ (Eventually.of_forall fun _ ↦ Finset.mem_univ _) _
  rw [integral_prod _ hint3]
  simp_rw [fun a ↦ integral_prod _ (hint2 a), integral_bool_uniform μ hμ]
  simp only [smul_add, smul_smul]; norm_num

/-- Non-vacuity `Fin 2` witness on the uniform two-point `Bool` probability space with
pairwise non-commuting Hermitian matrices `A₀, X₁, X₂`, confirming that both `\label{eq:approx}`
and `\label{eq:scorebound}` hold strictly with strictly positive left-hand sides. -/
theorem exists_strict_probability_mixingOp_fin_two :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (X : Bool → Matrix (Fin 2) (Fin 2) ℂ) (ξ : Fin 1 → Bool → ℝ)
      (A₀ : Matrix (Fin 2) (Fin 2) ℂ),
      A₀.IsHermitian ∧ (∀ b, (X b).IsHermitian) ∧
        A₀ * X false ≠ X false * A₀ ∧ A₀ * X true ≠ X true * A₀ ∧
        X false * X true ≠ X true * X false ∧
        Measurable X ∧ (Set.range X).Finite ∧
        MemLp (ξ 0) 2 μ ∧ ∫ b, ξ 0 b ∂μ = 0 ∧ ∫ b, ξ 0 b * ξ 0 b ∂μ = 1 ^ 2 ∧
        0 < schattenNorm 1 (∫ ω : Bool × Bool × Bool,
          mixingOp (X ω.1) (X ω.2.1) (X ω.2.2) ∂(μ.prod (μ.prod μ)) - A₀) ∧
        schattenNorm 1 (∫ ω : Bool × Bool × Bool,
          mixingOp (X ω.1) (X ω.2.1) (X ω.2.2) ∂(μ.prod (μ.prod μ)) - A₀) <
          3 * ∫ b, schattenNorm 1 (X b - A₀) ∂μ ∧
        0 < √(∑ j : Fin 1, schattenNorm 1 (∫ ω : Bool × Bool × Bool,
          ξ j ω.1 • mixingOp (X ω.1) (X ω.2.1) (X ω.2.2) ∂(μ.prod (μ.prod μ))) ^ 2) ∧
        √(∑ j : Fin 1, schattenNorm 1 (∫ ω : Bool × Bool × Bool,
          ξ j ω.1 • mixingOp (X ω.1) (X ω.2.1) (X ω.2.2) ∂(μ.prod (μ.prod μ))) ^ 2) <
          1 * ∫ p : Bool × Bool, schattenNorm 1 (X p.1 - X p.2) ∂(μ.prod μ) := by
  let μ : Measure Bool := ((2 : ℝ≥0∞)⁻¹) • (Measure.dirac false + Measure.dirac true)
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, add_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  let A₀ : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
  let X₁ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  let X₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  let X : Bool → Matrix (Fin 2) (Fin 2) ℂ := fun b ↦ if b then X₂ else X₁
  let ξ : Fin 1 → Bool → ℝ := fun _ b ↦ if b then 1 else -1
  have hA₀_sa : A₀.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A₀]
  have hX₁_sa : X₁.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [X₁]
  have hX₂_sa : X₂.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [X₂]
  have hX_sa : ∀ b, (X b).IsHermitian := fun b ↦ by cases b <;> simpa [X] using ‹_›
  have hnc_A0_false : A₀ * X false ≠ X false * A₀ := fun h ↦ by
    have h01 := congrArg Complex.im (congrFun (congrFun h 0) 1)
    simp [A₀, X, X₁, Matrix.mul_apply, Fin.sum_univ_two] at h01; norm_num at h01
  have hnc_A0_true : A₀ * X true ≠ X true * A₀ := fun h ↦ by
    have h00 := congrArg Complex.im (congrFun (congrFun h 0) 0)
    simp [A₀, X, X₂, Matrix.mul_apply, Fin.sum_univ_two] at h00; norm_num at h00
  have hnc_false_true : X false * X true ≠ X true * X false := fun h ↦ by
    have h01 := congrArg Complex.re (congrFun (congrFun h 0) 1)
    simp [X, X₁, X₂, Matrix.mul_apply, Fin.sum_univ_two] at h01; norm_num at h01
  have hX_meas : Measurable X :=
    Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const measurable_const
  have hX_fin : (Set.range X).Finite := Set.toFinite _
  have hξ_memLp : MemLp (ξ 0) 2 μ := by
    refine MemLp.of_bound
      (Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
        measurable_const measurable_const).stronglyMeasurable.aestronglyMeasurable
      1 (Eventually.of_forall fun b ↦ ?_)
    cases b <;> simp [ξ]
  have hξ_mean : ∫ b, ξ 0 b ∂μ = 0 := by rw [integral_bool_uniform μ rfl]; simp [ξ]
  have hξ_sq : ∫ b, ξ 0 b * ξ 0 b ∂μ = 1 ^ 2 := by
    rw [integral_bool_uniform μ rfl]; simp [ξ]; norm_num
  have h_mix_vals :
      mixingOp X₁ X₁ X₁ = X₁ ∧ mixingOp X₁ X₁ X₂ = X₁ ∧ mixingOp X₁ X₂ X₁ = X₁ ∧
      mixingOp X₂ X₁ X₁ = X₁ ∧ mixingOp X₂ X₂ X₂ = X₂ ∧ mixingOp X₂ X₂ X₁ = X₂ ∧
      mixingOp X₂ X₁ X₂ = X₂ ∧ mixingOp X₁ X₂ X₂ = X₂ := by
    have h211 := mixingOp_eq_right_of_eq hX₂_sa hX₁_sa
    have h122 := mixingOp_eq_right_of_eq hX₁_sa hX₂_sa
    have h121 : mixingOp X₁ X₂ X₁ = X₁ := by rw [mixingOp_perm_left_mid hX₁_sa hX₂_sa X₁, h211]
    have h212 : mixingOp X₂ X₁ X₂ = X₂ := by rw [mixingOp_perm_left_mid hX₂_sa hX₁_sa X₂, h122]
    exact ⟨mixingOp_self X₁, by rw [mixingOp_perm_mid_right X₁ X₁ X₂, h121], h121, h211,
      mixingOp_self X₂, by rw [mixingOp_perm_mid_right X₂ X₂ X₁, h212], h212, h122⟩
  have hE_mix :
      ∫ ω : Bool × Bool × Bool, mixingOp (X ω.1) (X ω.2.1) (X ω.2.2) ∂(μ.prod (μ.prod μ)) =
        (1 / 2 : ℝ) • (X₁ + X₂) := by
    rw [integral_bool_prod3_uniform μ rfl (fun a b c ↦ mixingOp (X a) (X b) (X c))]
    simp only [X, Bool.false_eq_true, ↓reduceIte, h_mix_vals]
    ext i j; simp [Complex.real_smul]; ring
  have hE_score :
      ∫ ω : Bool × Bool × Bool, ξ 0 ω.1 • mixingOp (X ω.1) (X ω.2.1) (X ω.2.2)
          ∂(μ.prod (μ.prod μ)) = (1 / 4 : ℝ) • (X₂ - X₁) := by
    rw [integral_bool_prod3_uniform μ rfl (fun a b c ↦ ξ 0 a • mixingOp (X a) (X b) (X c))]
    simp only [X, ξ, Bool.false_eq_true, ↓reduceIte, h_mix_vals]
    ext i j; simp [Complex.real_smul]; ring
  have hn_sqrt2 (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : Mᴴ * M = (2 : ℂ) • 1) :
      schattenNorm 1 M = 2 * √2 :=
    schattenNorm_one_fin_two_of_conjTranspose_mul_self (Real.sqrt_nonneg 2)
      (by rw [Real.sq_sqrt (by norm_num)]; simpa using hM)
  have hn_1A₀ : schattenNorm 1 (X₁ - A₀) = 2 * √2 := hn_sqrt2 _ (by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [X₁, A₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
  have hn_2A₀ : schattenNorm 1 (X₂ - A₀) = 2 * √2 := hn_sqrt2 _ (by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [X₂, A₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
  have hn_12 : schattenNorm 1 (X₁ - X₂) = 2 * √2 := hn_sqrt2 _ (by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [X₁, X₂, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)
  have hn_21 : schattenNorm 1 (X₂ - X₁) = 2 * √2 := by rw [schattenNorm_one_sub_comm X₂ X₁, hn_12]
  have hn_avg : schattenNorm 1 ((1 / 2 : ℝ) • (X₁ + X₂) - A₀) = 2 * √(3 / 2) := by
    refine schattenNorm_one_fin_two_of_conjTranspose_mul_self (Real.sqrt_nonneg (3 / 2)) ?_
    rw [Real.sq_sqrt (by norm_num)]; ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [X₁, X₂, A₀, Complex.real_smul, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hRHS1 : 3 * ∫ b, schattenNorm 1 (X b - A₀) ∂μ = 6 * √2 := by
    rw [integral_bool_uniform μ rfl]; simp [X, hn_1A₀, hn_2A₀]; ring
  have hLHS2 : √(∑ j : Fin 1, schattenNorm 1 (∫ ω : Bool × Bool × Bool,
      ξ j ω.1 • mixingOp (X ω.1) (X ω.2.1) (X ω.2.2) ∂(μ.prod (μ.prod μ))) ^ 2) = √2 / 2 := by
    simp only [Fin.sum_univ_one, hE_score]
    have hsm : schattenNorm 1 ((1 / 4 : ℝ) • (X₂ - X₁)) =
        (1 / 4 : ℝ) * schattenNorm 1 (X₂ - X₁) := by
      have hsub : (1 / 4 : ℝ) • (X₂ - X₁) = ((1 / 4 : ℝ) : ℂ) • (X₂ - X₁) := by
        ext i j; simp [Complex.real_smul]
      rw [hsub, schattenNorm_smul zero_lt_one]; norm_num
    rw [hsm, hn_21, Real.sqrt_sq (by positivity)]; ring
  have hRHS2 : 1 * ∫ p : Bool × Bool, schattenNorm 1 (X p.1 - X p.2) ∂(μ.prod μ) = √2 := by
    have hint2 : Integrable (fun p : Bool × Bool ↦ schattenNorm 1 (X p.1 - X p.2)) (μ.prod μ) :=
      integrable_of_ae_finite Finset.univ (Eventually.of_forall fun _ ↦ Finset.mem_univ _) _
    rw [one_mul, integral_prod _ hint2]; simp_rw [integral_bool_uniform μ rfl]
    simp [X, schattenNorm_zero zero_lt_one, hn_12, hn_21]; ring
  have hstrict1 : 2 * √(3 / 2 : ℝ) < 6 * √2 := lt_of_pow_lt_pow_left₀ 2 (by positivity)
    (by rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num)
  refine ⟨μ, hμ_prob, X, ξ, A₀, hA₀_sa, hX_sa, hnc_A0_false, hnc_A0_true, hnc_false_true,
    hX_meas, hX_fin, hξ_memLp, hξ_mean, hξ_sq, ?_, ?_, ?_, ?_⟩
  · rw [hE_mix, hn_avg]; positivity
  · rwa [hE_mix, hn_avg, hRHS1]
  · rw [hLHS2]; positivity
  · rw [hLHS2, hRHS2]; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

end Witness

end Papers.arxiv_2610_21445
