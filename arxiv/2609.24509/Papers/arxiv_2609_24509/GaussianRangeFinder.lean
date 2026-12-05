module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Thanasis, Erin Carson, "Error
   Analysis and Precision Selection for Mixed-Precision DEIM-CUR Decompositions",
   arXiv:2609.24509, https://arxiv.org/abs/2609.24509. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianHutchinson
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv

/-!
# Gaussian Randomized Rangefinder Frobenius Error Bounds

Under standard Lean axioms, this module formalizes the probabilistic Frobenius approximation
bounds for the oversampled Gaussian randomized rangefinder invoked in the mixed-precision
randomized SVD analysis of Thanasis and Carson (`arXiv:2609.24509`):

1. **Fixed-factor Gaussian Frobenius Lipschitz concentration**: for deterministic matrices `T` and
   `S`, `x ↦ ‖T * G(x) * S‖_F` is `(‖T‖₂ * ‖S‖₂)`-Lipschitz, satisfies `𝔼[‖T * G * S‖_F ^ 2] =
   ‖T‖_F ^ 2 * ‖S‖_F ^ 2` and `𝔼[‖T * G * S‖_F] ≤ ‖T‖_F * ‖S‖_F`, and enjoys one-sided
   sub-Gaussian tail concentration `exp (-α ^ 2 / 2)` for all `0 ≤ α`.
2. **Product and row-split Gaussian pseudoinverse Frobenius deviation**: for `4 ≤ s`, `1 ≤ τ`, and
   `0 ≤ α`, conditioning on the nonsingular Wishart inverse-trace and smallest-eigenvalue good
   event bounds `‖T * Ω₂ * Ω₁.pinv‖_F` with failure probability at most
   `2 * τ ^ (-(s : ℝ)) + exp (-α ^ 2 / 2)`.
3. **Rangefinder projector and canonical `k`-column orthonormal factor bounds**: we define
   `hmtFrobeniusBound`, identify `‖A - A.truncatedSVD k‖_F = √(∑_{j ≥ k} σ_j(A) ^ 2)`, construct
   the canonical `m × k` orthonormal left factor `rsvdExactLeftFactor A Ω k hk` of
   `(A * Ω).rangeProjector * A`, and construct a Borel measurable good event
   `hmtGoodEvent A k s τ α` on which both `‖(A * Ω).complRangeProjector * A‖_F` and
   `‖A - Q * Qᵀ * A‖_F` are bounded by `hmtFrobeniusBound A k s τ α` with probability at least
   `1 - (2 * τ ^ (-(s : ℝ)) + exp (-α ^ 2 / 2))`.
4. **Concrete non-vacuity witness**: explicit `m = 6, n = 6, k = 1, s = 4` witness at `τ = 2 > 1`
   and `α = 2 > 1` establishing `0 < 1 - (2 * 2 ^ (-4) + exp (-2))` and nonemptiness of
   `hmtGoodEvent`.

## Main declarations

* `lipschitzWith_frobenius_mul_mul`, `integral_frobenius_mul_mul_stdGaussianMatrix_sq`,
  `integral_frobenius_mul_mul_stdGaussianMatrix_le`,
  `measureReal_frobenius_mul_mul_stdGaussianMatrix_gt_le`.
* `measureReal_frobenius_mul_mul_pinv_prod_gt_le`,
  `measureReal_frobenius_mul_mul_pinv_splitRows_gt_le`.
* `hmtFrobeniusBound`, `frobenius_norm_sub_truncatedSVD_eq_sqrt_sum_sq`,
  `hmtFrobeniusBound_eq_sum_singularValues`, `rsvdExactLeftFactor`,
  `rsvdExactLeftFactor_isUnitaryCols`, `hmtGoodEvent`, `measurableSet_hmtGoodEvent`,
  `measureReal_compl_hmtGoodEvent_le`, `one_sub_le_measureReal_hmtGoodEvent`,
  `measureReal_frobenius_complRangeProjector_gt_hmtFrobeniusBound_le`,
  `one_sub_le_measureReal_frobenius_complRangeProjector_le_hmtFrobeniusBound`,
  `one_sub_le_measureReal_rsvdExactLeftFactor_frobenius_le`, `exists_hmtGoodEvent_pos_prob_witness`
  (all in `namespace Papers.«arxiv-2609.24509»`).

## Source correspondence

* `specSVD.tex`, Section 5.2 (`\label{sec:specSVD}`, lines 53–80),
  equation `\label{eq:AQQTA}` (citing Halko–Martinsson–Tropp 2011, Theorem 10.7, as invoked by
  Connolly–Higham–Pranesh 2022): `hmtFrobeniusBound`, `rsvdExactLeftFactor`,
  `rsvdExactLeftFactor_isUnitaryCols`, `hmtGoodEvent`,
  `one_sub_le_measureReal_frobenius_complRangeProjector_le_hmtFrobeniusBound`,
  `one_sub_le_measureReal_rsvdExactLeftFactor_frobenius_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2609_24509

private abbrev SymMat (k : ℕ) := selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)

/-! ### 1. Fixed-Factor Frobenius Submultiplicativity, Moments, and Lipschitz Concentration -/

section FixedFactorFrobenius

private lemma l2_opNorm_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖Mᵀ.toEuclideanLin.toContinuousLinearMap‖ = ‖M.toEuclideanLin.toContinuousLinearMap‖ := by
  open scoped Matrix.Norms.L2Operator in
  change ‖Mᵀ‖ = ‖M‖
  rw [← conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_sum_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, M i j ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact Finset.sum_comm

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_eq_sqrt_sum_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M‖ = Real.sqrt (∑ i : Fin m, ∑ j : Fin n, M i j ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg M), frobenius_norm_sq_eq_sum_sq]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_transpose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖Mᵀ‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self, frobenius_norm_sq_eq_trace_transpose_mul_self,
    transpose_transpose, Matrix.trace_mul_comm]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_mul_le_opNorm_mul {r d q : ℕ}
    (T : Matrix (Fin r) (Fin d) ℝ) (X : Matrix (Fin d) (Fin q) ℝ) :
    ‖T * X‖ ≤ ‖T.toEuclideanLin.toContinuousLinearMap‖ * ‖X‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq, mul_pow, frobenius_norm_sq_eq_sum_sq,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun a j ↦ X a j ^ 2),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let vj : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun a ↦ X a j)
  have hcol : ∑ i : Fin r, (T * X) i j ^ 2 = ‖T.toEuclideanLin.toContinuousLinearMap vj‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((T * X) i j) ^ 2 = ((T *ᵥ vj.ofLp) i) ^ 2
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, vj]
  have hvj : ‖vj‖ ^ 2 = ∑ a : Fin d, X a j ^ 2 := EuclideanSpace.real_norm_sq_eq vj
  rw [hcol, ← hvj, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (ContinuousLinearMap.le_opNorm T.toEuclideanLin.toContinuousLinearMap vj) 2

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_mul_mul_le {r d k q : ℕ}
    (T : Matrix (Fin r) (Fin d) ℝ) (X : Matrix (Fin d) (Fin k) ℝ)
    (S : Matrix (Fin k) (Fin q) ℝ) :
    ‖T * X * S‖ ≤
      ‖T.toEuclideanLin.toContinuousLinearMap‖ * ‖X‖ *
        ‖S.toEuclideanLin.toContinuousLinearMap‖ := by
  have hright : ‖(T * X) * S‖ ≤ ‖S.toEuclideanLin.toContinuousLinearMap‖ * ‖T * X‖ := by
    rw [← frobenius_norm_transpose ((T * X) * S), transpose_mul, ← l2_opNorm_transpose S,
      ← frobenius_norm_transpose (T * X)]
    exact frobenius_norm_mul_le_opNorm_mul Sᵀ (T * X)ᵀ
  calc ‖T * X * S‖
      ≤ ‖S.toEuclideanLin.toContinuousLinearMap‖ * ‖T * X‖ := hright
    _ ≤ ‖S.toEuclideanLin.toContinuousLinearMap‖ *
          (‖T.toEuclideanLin.toContinuousLinearMap‖ * ‖X‖) :=
        mul_le_mul_of_nonneg_left (frobenius_norm_mul_le_opNorm_mul T X) (norm_nonneg _)
    _ = ‖T.toEuclideanLin.toContinuousLinearMap‖ * ‖X‖ *
          ‖S.toEuclideanLin.toContinuousLinearMap‖ := by ring

open scoped Matrix.Norms.Frobenius in
/-- For fixed `T : Matrix (Fin r) (Fin d) ℝ` and `S : Matrix (Fin k) (Fin q) ℝ`, the map sending
`x : EuclideanSpace ℝ (Fin d × Fin k)` to `‖T * G(x) * S‖_F` is Lipschitz with constant
`‖T‖₂ * ‖S‖₂`. -/
theorem lipschitzWith_frobenius_mul_mul {r d k q : ℕ}
    (T : Matrix (Fin r) (Fin d) ℝ) (S : Matrix (Fin k) (Fin q) ℝ) :
    LipschitzWith
      (⟨‖T.toEuclideanLin.toContinuousLinearMap‖ * ‖S.toEuclideanLin.toContinuousLinearMap‖,
        by positivity⟩ : ℝ≥0)
      (fun x : EuclideanSpace ℝ (Fin d × Fin k) ↦
        ‖T * (Matrix.of fun i j ↦ x.ofLp (i, j)) * S‖) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  let X : Matrix (Fin d) (Fin k) ℝ := Matrix.of fun i j ↦ x.ofLp (i, j)
  let Y : Matrix (Fin d) (Fin k) ℝ := Matrix.of fun i j ↦ y.ofLp (i, j)
  have hsub : T * X * S - T * Y * S = T * (X - Y) * S := by rw [Matrix.mul_sub, Matrix.sub_mul]
  have hfrob : ‖X - Y‖ = dist x y := by
    rw [frobenius_norm_eq_sqrt_sum_sq, dist_eq_norm, EuclideanSpace.norm_eq]; congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [X, Y, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [Real.dist_eq]
  calc |‖T * X * S‖ - ‖T * Y * S‖|
      ≤ ‖T * X * S - T * Y * S‖ := abs_norm_sub_norm_le _ _
    _ = ‖T * (X - Y) * S‖ := by rw [hsub]
    _ ≤ ‖T.toEuclideanLin.toContinuousLinearMap‖ * ‖X - Y‖ *
          ‖S.toEuclideanLin.toContinuousLinearMap‖ := frobenius_norm_mul_mul_le T (X - Y) S
    _ = (‖T.toEuclideanLin.toContinuousLinearMap‖ *
          ‖S.toEuclideanLin.toContinuousLinearMap‖) * dist x y := by rw [hfrob]; ring

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_sq_mul_mul_eq {r d k q : ℕ}
    (T : Matrix (Fin r) (Fin d) ℝ) (S : Matrix (Fin k) (Fin q) ℝ)
    (G : Matrix (Fin d) (Fin k) ℝ) :
    ‖T * G * S‖ ^ 2 =
      ∑ i : Fin r, ∑ j : Fin q, (∑ a : Fin d, ∑ b : Fin k, (T i a * S b j) * G a b) ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

open scoped Matrix.Norms.Frobenius in
private lemma integrable_frobenius_mul_mul_stdGaussianMatrix_sq {r d k q : ℕ}
    (T : Matrix (Fin r) (Fin d) ℝ) (S : Matrix (Fin k) (Fin q) ℝ) :
    Integrable (fun G : Matrix (Fin d) (Fin k) ℝ ↦ ‖T * G * S‖ ^ 2) (stdGaussianMatrix d k) := by
  simp_rw [frobenius_sq_mul_mul_eq T S]
  refine integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ ?_
  refine (memLp_finsetSum Finset.univ fun a _ ↦ memLp_finsetSum Finset.univ fun b _ ↦ ?_
    ).integrable_sq
  simpa [stdGaussianMatrix_def] using
    (memLp_apply_matrixNormalMeasure (0 : Matrix (Fin d) (Fin k) ℝ) 1 1 a b 2).const_mul
      (T i a * S b j)

open scoped Matrix.Norms.Frobenius in
/-- Exact Frobenius second moment of a two-sided deterministic sketch of a standard Gaussian
matrix: `𝔼[‖T * G * S‖_F ^ 2] = ‖T‖_F ^ 2 * ‖S‖_F ^ 2`. -/
theorem integral_frobenius_mul_mul_stdGaussianMatrix_sq {r d k q : ℕ}
    (T : Matrix (Fin r) (Fin d) ℝ) (S : Matrix (Fin k) (Fin q) ℝ) :
    ∫ G, ‖T * G * S‖ ^ 2 ∂(stdGaussianMatrix d k) = ‖T‖ ^ 2 * ‖S‖ ^ 2 := by
  have hmem_ent (i : Fin r) (j : Fin q) :
      MemLp (fun G : Matrix (Fin d) (Fin k) ℝ ↦
        ∑ a : Fin d, ∑ b : Fin k, (T i a * S b j) * G a b) 2 (stdGaussianMatrix d k) :=
    memLp_finsetSum Finset.univ fun a _ ↦ memLp_finsetSum Finset.univ fun b _ ↦ by
      simpa [stdGaussianMatrix_def] using
        (memLp_apply_matrixNormalMeasure (0 : Matrix (Fin d) (Fin k) ℝ) 1 1 a b 2).const_mul
          (T i a * S b j)
  have hent_int (i : Fin r) (j : Fin q) :
      ∫ G, (∑ a : Fin d, ∑ b : Fin k, (T i a * S b j) * G a b) ^ 2 ∂(stdGaussianMatrix d k) =
        (∑ a : Fin d, T i a ^ 2) * ∑ b : Fin k, S b j ^ 2 := by
    let c : Fin d × Fin k → ℝ := fun p ↦ T i p.1 * S p.2 j
    have hmp := measurePreserving_entry_stdGaussianMatrix d k
    have hcont : Continuous (fun x : Fin d × Fin k → ℝ ↦ (∑ p : Fin d × Fin k, c p * x p) ^ 2) := by
      fun_prop
    have him := integral_map (μ := stdGaussianMatrix d k) hmp.measurable.aemeasurable
      hcont.aestronglyMeasurable
    rw [hmp.map_eq] at him
    have hfn_eq : ∫ G, (∑ a : Fin d, ∑ b : Fin k, (T i a * S b j) * G a b) ^ 2
          ∂(stdGaussianMatrix d k) =
        ∫ x : Fin d × Fin k → ℝ, (∑ p : Fin d × Fin k, c p * x p) ^ 2
          ∂(Measure.pi fun _ : Fin d × Fin k ↦ gaussianReal 0 1) := by
      rw [him]
      exact integral_congr_ae (ae_of_all _ fun G ↦ by simp only [Fintype.sum_prod_type, c])
    rw [hfn_eq]
    have hcoord_mem (p : Fin d × Fin k) :
        MemLp (fun x : Fin d × Fin k → ℝ ↦ c p * x p) 2
          (Measure.pi fun _ : Fin d × Fin k ↦ gaussianReal 0 1) :=
      ((memLp_id_gaussianReal 2).const_mul (c p)).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin d × Fin k ↦ gaussianReal 0 1) p)
    have hmem_lin : MemLp (fun x : Fin d × Fin k → ℝ ↦ ∑ p : Fin d × Fin k, c p * x p) 2
        (Measure.pi fun _ : Fin d × Fin k ↦ gaussianReal 0 1) :=
      memLp_finsetSum Finset.univ fun p _ ↦ hcoord_mem p
    have hmean0 : ∫ x, ∑ p : Fin d × Fin k, c p * x p
        ∂(Measure.pi fun _ : Fin d × Fin k ↦ gaussianReal 0 1) = 0 := by
      rw [integral_finsetSum Finset.univ fun p _ ↦ (hcoord_mem p).integrable one_le_two]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hmp_p := measurePreserving_eval (fun _ : Fin d × Fin k ↦ gaussianReal 0 1) p
      rw [integral_const_mul,
        show (∫ a : Fin d × Fin k → ℝ, a p ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) =
            ∫ t : ℝ, t ∂gaussianReal 0 1 by
          have himp := integral_map (μ := Measure.pi fun _ : Fin d × Fin k ↦ gaussianReal 0 1)
            hmp_p.measurable.aemeasurable (continuous_id (X := ℝ)).aestronglyMeasurable
          rw [hmp_p.map_eq] at himp; exact himp.symm,
        integral_id_gaussianReal, mul_zero]
    have hvar := variance_eq_sub hmem_lin
    simp only [Pi.pow_apply] at hvar
    rw [hmean0, zero_pow two_ne_zero, sub_zero] at hvar
    rw [← hvar, show (fun x : Fin d × Fin k → ℝ ↦ ∑ p : Fin d × Fin k, c p * x p) =
        ∑ p : Fin d × Fin k, fun x : Fin d × Fin k → ℝ ↦ c p * x p by funext x; simp,
      variance_sum_pi (X := fun p (t : ℝ) ↦ c p * t)
        (fun p ↦ (memLp_id_gaussianReal 2).const_mul (c p))]
    have hterm : ∀ p : Fin d × Fin k, Var[fun t : ℝ ↦ c p * t; gaussianReal 0 1] = c p ^ 2 := by
      intro p; change Var[fun t : ℝ ↦ c p * (id t); gaussianReal 0 1] = c p ^ 2
      rw [variance_const_mul, variance_id_gaussianReal, NNReal.coe_one, mul_one]
    simp_rw [hterm, c, mul_pow, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [frobenius_sq_mul_mul_eq T S]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hmem_ent i j).integrable_sq]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦ (hmem_ent _ j).integrable_sq, hent_int,
    ← Finset.mul_sum, ← Finset.sum_mul]
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun b j ↦ S b j ^ 2)]

open scoped Matrix.Norms.Frobenius in
/-- First-moment Frobenius bound for a two-sided deterministic sketch of a standard Gaussian
matrix: `𝔼[‖T * G * S‖_F] ≤ ‖T‖_F * ‖S‖_F`. -/
theorem integral_frobenius_mul_mul_stdGaussianMatrix_le {r d k q : ℕ}
    (T : Matrix (Fin r) (Fin d) ℝ) (S : Matrix (Fin k) (Fin q) ℝ) :
    ∫ G, ‖T * G * S‖ ∂(stdGaussianMatrix d k) ≤ ‖T‖ * ‖S‖ := by
  have hcont : Continuous (fun G : Matrix (Fin d) (Fin k) ℝ ↦ ‖T * G * S‖) :=
    continuous_norm.comp ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
  have hmem : MemLp (fun G : Matrix (Fin d) (Fin k) ℝ ↦ ‖T * G * S‖) 2 (stdGaussianMatrix d k) := by
    refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
    refine (integrable_frobenius_mul_mul_stdGaussianMatrix_sq T S).congr (ae_of_all _ fun G ↦ ?_)
    change ‖T * G * S‖ ^ 2 = ‖‖T * G * S‖‖ ^ 2
    rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hvar := variance_eq_sub hmem
  simp only [Pi.pow_apply] at hvar
  have hvar_nn : 0 ≤ Var[fun G : Matrix (Fin d) (Fin k) ℝ ↦ ‖T * G * S‖; stdGaussianMatrix d k] :=
    variance_nonneg _ _
  have hsq : (∫ G, ‖T * G * S‖ ∂(stdGaussianMatrix d k)) ^ 2 ≤ (‖T‖ * ‖S‖) ^ 2 := by
    nlinarith [integral_frobenius_mul_mul_stdGaussianMatrix_sq T S]
  exact (sq_le_sq₀ (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)).mp hsq

open scoped Matrix.Norms.Frobenius in
/-- One-sided Gaussian Lipschitz tail bound for `‖T * G * S‖_F`: for all `0 ≤ α`,
`P(‖T * G * S‖_F > ‖T‖_F * ‖S‖_F + α * ‖T‖₂ * ‖S‖₂) ≤ exp (-α ^ 2 / 2)`. -/
theorem measureReal_frobenius_mul_mul_stdGaussianMatrix_gt_le {r d k q : ℕ}
    (T : Matrix (Fin r) (Fin d) ℝ) (S : Matrix (Fin k) (Fin q) ℝ) {α : ℝ} (hα : 0 ≤ α) :
    (stdGaussianMatrix d k).real
        {G | ‖T‖ * ‖S‖ + α * ‖T.toEuclideanLin.toContinuousLinearMap‖ *
            ‖S.toEuclideanLin.toContinuousLinearMap‖ < ‖T * G * S‖} ≤
      Real.exp (-α ^ 2 / 2) := by
  let K : ℝ≥0 := ⟨‖T.toEuclideanLin.toContinuousLinearMap‖ *
    ‖S.toEuclideanLin.toContinuousLinearMap‖, by positivity⟩
  let g : EuclideanSpace ℝ (Fin d × Fin k) → ℝ := fun x ↦
    ‖T * (Matrix.of fun i j ↦ x.ofLp (i, j)) * S‖
  have hlip : LipschitzWith K g := lipschitzWith_frobenius_mul_mul T S
  by_cases hK : (K : ℝ) = 0
  · have hzero : ∀ G : Matrix (Fin d) (Fin k) ℝ, ‖T * G * S‖ = 0 := fun G ↦ by
      have hle := frobenius_norm_mul_mul_le T G S
      have hKeq : ‖T.toEuclideanLin.toContinuousLinearMap‖ *
          ‖S.toEuclideanLin.toContinuousLinearMap‖ = 0 := hK
      have hprod : ‖T.toEuclideanLin.toContinuousLinearMap‖ * ‖G‖ *
          ‖S.toEuclideanLin.toContinuousLinearMap‖ = 0 := by linear_combination ‖G‖ * hKeq
      rw [hprod] at hle; exact le_antisymm hle (norm_nonneg _)
    have hempty : {G : Matrix (Fin d) (Fin k) ℝ |
        ‖T‖ * ‖S‖ + α * ‖T.toEuclideanLin.toContinuousLinearMap‖ *
            ‖S.toEuclideanLin.toContinuousLinearMap‖ < ‖T * G * S‖} = ∅ := by
      ext G; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hzero G]
      positivity
    rw [hempty, measureReal_empty]; exact (Real.exp_pos _).le
  · have hKpos : 0 < (K : ℝ) := lt_of_le_of_ne K.coe_nonneg (Ne.symm hK)
    have hmp := measurePreserving_toEuclidean_stdGaussianMatrix d k
    have hmean_eq : ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ (Fin d × Fin k)) =
        ∫ G, ‖T * G * S‖ ∂(stdGaussianMatrix d k) := by
      rw [← hmp.map_eq,
        integral_map hmp.measurable.aemeasurable hlip.continuous.aestronglyMeasurable]; rfl
    have hmean_le : ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ (Fin d × Fin k)) ≤ ‖T‖ * ‖S‖ := by
      rw [hmean_eq]; exact integral_frobenius_mul_mul_stdGaussianMatrix_le T S
    have hsub : {G : Matrix (Fin d) (Fin k) ℝ |
          ‖T‖ * ‖S‖ + α * ‖T.toEuclideanLin.toContinuousLinearMap‖ *
              ‖S.toEuclideanLin.toContinuousLinearMap‖ < ‖T * G * S‖} ⊆
        (fun G : Matrix (Fin d) (Fin k) ℝ ↦
            WithLp.toLp 2 fun p : Fin d × Fin k ↦ G p.1 p.2) ⁻¹'
          {x | α * (K : ℝ) ≤ g x - ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ (Fin d × Fin k))} := by
      intro G hG; simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hG ⊢
      have hK_eq : α * (K : ℝ) = α * ‖T.toEuclideanLin.toContinuousLinearMap‖ *
          ‖S.toEuclideanLin.toContinuousLinearMap‖ := by
        change α * (‖T.toEuclideanLin.toContinuousLinearMap‖ *
          ‖S.toEuclideanLin.toContinuousLinearMap‖) = _; ring
      have hgG : g (WithLp.toLp 2 fun p : Fin d × Fin k ↦ G p.1 p.2) = ‖T * G * S‖ := rfl
      linarith
    have hms : MeasurableSet {x : EuclideanSpace ℝ (Fin d × Fin k) |
        α * (K : ℝ) ≤ g x - ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ (Fin d × Fin k))} :=
      measurableSet_le measurable_const (hlip.continuous.measurable.sub measurable_const)
    calc (stdGaussianMatrix d k).real _
        ≤ (stdGaussianMatrix d k).real ((fun G : Matrix (Fin d) (Fin k) ℝ ↦
              WithLp.toLp 2 fun p : Fin d × Fin k ↦ G p.1 p.2) ⁻¹'
            {x | α * (K : ℝ) ≤
              g x - ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ (Fin d × Fin k))}) :=
          measureReal_mono hsub
      _ = (stdGaussian (EuclideanSpace ℝ (Fin d × Fin k))).real
            {x | α * (K : ℝ) ≤ g x - ∫ y, g y ∂stdGaussian (EuclideanSpace ℝ (Fin d × Fin k))} := by
          rw [Measure.real, Measure.real, ← Measure.map_apply hmp.measurable hms, hmp.map_eq]
      _ ≤ Real.exp (-(α * (K : ℝ)) ^ 2 / (2 * (K : ℝ) ^ 2)) :=
          measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith hlip
            (mul_nonneg hα hKpos.le)
      _ = Real.exp (-α ^ 2 / 2) := by congr 1; field_simp [hKpos.ne']

end FixedFactorFrobenius

/-! ### 2. Product and Row-Split Frobenius Pseudoinverse Sketch Deviation Bounds -/

section ProductAndSplitRowsFrobenius

open scoped Matrix.Norms.Frobenius in
private lemma measurable_frobeniusNorm (m n : ℕ) :
    Measurable fun M : Matrix (Fin m) (Fin n) ℝ ↦ ‖M‖ := by
  rw [funext frobenius_norm_eq_sqrt_sum_sq]
  exact (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
    (Matrix.measurable_apply (i := i) (j := j)).pow_const 2).sqrt

open scoped Matrix.Norms.Frobenius in
private lemma measurable_frobenius_mul_mul_pinv_prod {r' d k l : ℕ}
    (T : Matrix (Fin r') (Fin d) ℝ) :
    Measurable fun q : Matrix (Fin k) (Fin l) ℝ × Matrix (Fin d) (Fin l) ℝ ↦
      ‖T * q.2 * q.1.pinv‖ := by
  have hm1 : Measurable fun q : Matrix (Fin k) (Fin l) ℝ × Matrix (Fin d) (Fin l) ℝ ↦ T * q.2 :=
    (continuous_const.matrix_mul continuous_id).measurable.comp measurable_snd
  have hm2 : Measurable fun q : Matrix (Fin k) (Fin l) ℝ × Matrix (Fin d) (Fin l) ℝ ↦
      (T * q.2) * q.1.pinv :=
    TauCeti.measurable_matrix_mul.comp (hm1.prodMk (Matrix.measurable_pinv.comp measurable_fst))
  exact (measurable_frobeniusNorm r' k).comp hm2

private lemma measurable_trace_inv_sym (k : ℕ) :
    Measurable fun W : SymMat k ↦ (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace := by
  have h1 : Measurable fun B : SymMat k ↦ (B : Matrix (Fin k) (Fin k) ℝ).trace :=
    Finset.measurable_sum _ fun i _ ↦ selfAdjoint.measurable_coe_apply i i
  simpa [Function.comp_def, coe_symmetricInv] using h1.comp measurable_symmetricInv

private lemma wishartMinEigenvalue_pos_of_pos {k : ℕ} (hk : 1 ≤ k)
    {W : SymMat k} (hW : (W : Matrix (Fin k) (Fin k) ℝ).PosDef) :
    0 < wishartMinEigenvalue W := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact wishartMinEigenvalue_pos hW

private lemma cfcSqrt_transpose_eq {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) :
    (CFC.sqrt M)ᵀ = CFC.sqrt M := by
  simpa [conjTranspose_eq_transpose_of_trivial] using
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq

open scoped Matrix.Norms.Frobenius in
/-- Product-measure Frobenius deviation bound for the Gaussian sketch `T * Ω₂ * Ω₁.pinv`:
for all `4 ≤ s`, `1 ≤ τ`, and `0 ≤ α`, the upper tail above
`τ * √(3 k / (s + 1)) * ‖T‖_F + α * τ * (e * √(k + s) / (s + 1)) * ‖T‖₂` has probability at most
`2 * τ ^ (-(s : ℝ)) + exp (-α ^ 2 / 2)`. -/
theorem measureReal_frobenius_mul_mul_pinv_prod_gt_le {r' d k s : ℕ} (hs : 4 ≤ s)
    (T : Matrix (Fin r') (Fin d) ℝ) {τ α : ℝ} (hτ : 1 ≤ τ) (hα : 0 ≤ α) :
    ((stdGaussianMatrix k (k + s)).prod (stdGaussianMatrix d (k + s))).real
        {q : Matrix (Fin k) (Fin (k + s)) ℝ × Matrix (Fin d) (Fin (k + s)) ℝ |
          τ * Real.sqrt (3 * (k : ℝ) / ((s : ℝ) + 1)) * ‖T‖ +
            α * τ * (Real.exp 1 * Real.sqrt ((k : ℝ) + s) / ((s : ℝ) + 1)) *
              ‖T.toEuclideanLin.toContinuousLinearMap‖ <
          ‖T * q.2 * q.1.pinv‖} ≤
      2 * τ ^ (-(s : ℝ)) + Real.exp (-α ^ 2 / 2) := by
  have hτ0 : 0 < τ := lt_of_lt_of_le zero_lt_one hτ
  by_cases hk0 : k = 0
  · subst hk0
    have hempty : {q : Matrix (Fin 0) (Fin (0 + s)) ℝ × Matrix (Fin d) (Fin (0 + s)) ℝ |
        τ * Real.sqrt (3 * ((0 : ℕ) : ℝ) / ((s : ℝ) + 1)) * ‖T‖ +
          α * τ * (Real.exp 1 * Real.sqrt (((0 : ℕ) : ℝ) + s) / ((s : ℝ) + 1)) *
            ‖T.toEuclideanLin.toContinuousLinearMap‖ <
        ‖T * q.2 * q.1.pinv‖} = ∅ := by
      ext q
      have hz : ‖T * q.2 * q.1.pinv‖ = 0 := by rw [frobenius_norm_eq_sqrt_sum_sq]; simp
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hz]; positivity
    rw [hempty, measureReal_empty]; positivity
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  let μ₁ := stdGaussianMatrix k (k + s)
  let μ₂ := stdGaussianMatrix d (k + s)
  set cF : ℝ := τ * Real.sqrt (3 * (k : ℝ) / ((s : ℝ) + 1))
  set cOp : ℝ := τ * (Real.exp 1 * Real.sqrt ((k : ℝ) + s) / ((s : ℝ) + 1))
  set bnd : ℝ := cF * ‖T‖ + α * cOp * ‖T.toEuclideanLin.toContinuousLinearMap‖
  have hcOp_pos : 0 < cOp := by positivity
  let A_ev : Set (Matrix (Fin k) (Fin (k + s)) ℝ × Matrix (Fin d) (Fin (k + s)) ℝ) :=
    {q | bnd < ‖T * q.2 * q.1.pinv‖}
  let E : Set (Matrix (Fin k) (Fin (k + s)) ℝ) :=
    {Ω₁ | (Ω₁ * Ω₁ᵀ).PosDef ∧
      Real.sqrt ((Ω₁ * Ω₁ᵀ)⁻¹).trace ≤ cF ∧
      (Real.sqrt (wishartMinEigenvalue (gramSym Ω₁)))⁻¹ ≤ cOp}
  let B_pd : Set (Matrix (Fin k) (Fin (k + s)) ℝ) := {Ω₁ | ¬ (Ω₁ * Ω₁ᵀ).PosDef}
  let B_F : Set (Matrix (Fin k) (Fin (k + s)) ℝ) :=
    {Ω₁ | cF < Real.sqrt ((Ω₁ * Ω₁ᵀ)⁻¹).trace}
  let B_op : Set (Matrix (Fin k) (Fin (k + s)) ℝ) :=
    {Ω₁ | (Ω₁ * Ω₁ᵀ).PosDef ∧
      wishartMinEigenvalue (gramSym Ω₁) <
        (((s : ℝ) + 1) / (τ * Real.exp 1 * Real.sqrt ((k : ℝ) + s))) ^ 2}
  have hA_meas : MeasurableSet A_ev :=
    measurableSet_lt measurable_const (measurable_frobenius_mul_mul_pinv_prod T)
  have hE_compl : Eᶜ ⊆ B_pd ∪ B_F ∪ B_op := by
    intro Ω₁ hΩ₁
    by_cases hpd : (Ω₁ * Ω₁ᵀ).PosDef
    · by_cases hF : cF < Real.sqrt ((Ω₁ * Ω₁ᵀ)⁻¹).trace
      · exact Or.inl (Or.inr hF)
      · right
        have hpd_sym : (gramSym Ω₁ : Matrix (Fin k) (Fin k) ℝ).PosDef := by
          simpa only [coe_gramSym] using hpd
        refine ⟨hpd, ?_⟩
        have hnot : ¬ (Real.sqrt (wishartMinEigenvalue (gramSym Ω₁)))⁻¹ ≤ cOp := fun h ↦
          hΩ₁ ⟨hpd, le_of_not_gt hF, h⟩
        have hmin_pos : 0 < wishartMinEigenvalue (gramSym Ω₁) :=
          wishartMinEigenvalue_pos_of_pos hk hpd_sym
        have hpos : 0 < Real.sqrt (wishartMinEigenvalue (gramSym Ω₁)) := Real.sqrt_pos.mpr hmin_pos
        have hinv : Real.sqrt (wishartMinEigenvalue (gramSym Ω₁)) < cOp⁻¹ :=
          (lt_inv_comm₀ hcOp_pos hpos).mp (lt_of_not_ge hnot)
        have hsq : wishartMinEigenvalue (gramSym Ω₁) < (cOp⁻¹) ^ 2 := by
          have := pow_lt_pow_left₀ hinv hpos.le two_ne_zero
          rwa [Real.sq_sqrt hmin_pos.le] at this
        have hcOp_inv : cOp⁻¹ = ((s : ℝ) + 1) / (τ * Real.exp 1 * Real.sqrt ((k : ℝ) + s)) := by
          simp only [cOp]
          field_simp [hτ0.ne', (Real.exp_pos 1).ne',
            (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + s)).ne',
            show (s : ℝ) + 1 ≠ 0 by positivity]
        rwa [hcOp_inv] at hsq
    · exact Or.inl (Or.inl hpd)
  have hA_split : A_ev ⊆ (Eᶜ ×ˢ Set.univ) ∪ (A_ev ∩ (E ×ˢ Set.univ)) := fun q hq ↦ by
    by_cases hE : q.1 ∈ E; exacts [Or.inr ⟨hq, hE, trivial⟩, Or.inl ⟨hE, trivial⟩]
  have hmap := map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure (k := k) (n := k + s)
    (Nat.le_add_right k s)
  rw [show ((k + s : ℕ) : ℝ) = (k : ℝ) + s by push_cast; ring] at hmap
  have hB_pd_zero : μ₁.real B_pd = 0 := by
    have h0 : μ₁ B_pd = 0 := ae_iff.mp (ae_posDef_mul_transpose_stdGaussianMatrix (k := k)
      (n := k + s) (Nat.le_add_right k s))
    rw [Measure.real, h0, ENNReal.toReal_zero]
  have hB_F_le : μ₁.real B_F ≤ τ ^ (-(s : ℝ)) := by
    have hms : MeasurableSet {W : SymMat k |
        cF < Real.sqrt (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace} :=
      measurableSet_lt measurable_const (measurable_trace_inv_sym k).sqrt
    rw [show B_F = gramSym ⁻¹' {W : SymMat k |
        cF < Real.sqrt (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace} by ext Ω₁; simp [B_F],
      Measure.real, ← Measure.map_apply (measurable_gramSym k (k + s)) hms, hmap]
    exact measureReal_sqrt_trace_inv_gt_nonsingularWishartMeasure hk hs hτ0
  have hB_op_le : μ₁.real B_op ≤ τ ^ (-(s : ℝ)) := by
    have hms : MeasurableSet {W : SymMat k | (W : Matrix (Fin k) (Fin k) ℝ).PosDef ∧
        wishartMinEigenvalue W <
          (((s : ℝ) + 1) / (τ * Real.exp 1 * Real.sqrt ((k : ℝ) + s))) ^ 2} :=
      (isOpen_posDefMatrix k).measurableSet.inter
        (measurableSet_lt (measurable_wishartMinEigenvalue k) measurable_const)
    rw [show B_op = gramSym ⁻¹' {W : SymMat k | (W : Matrix (Fin k) (Fin k) ℝ).PosDef ∧
        wishartMinEigenvalue W <
          (((s : ℝ) + 1) / (τ * Real.exp 1 * Real.sqrt ((k : ℝ) + s))) ^ 2} by ext Ω₁; simp [B_op],
      Measure.real, ← Measure.map_apply (measurable_gramSym k (k + s)) hms, hmap]
    exact (measureReal_minEigenvalue_lt_nonsingularWishartMeasure (p := s) hk hτ0).trans
      (Real.rpow_le_rpow_of_exponent_le hτ (by linarith))
  have hEc_le : (μ₁.prod μ₂).real (Eᶜ ×ˢ Set.univ) ≤ 2 * τ ^ (-(s : ℝ)) := by
    rw [Measure.real, Measure.prod_prod, measure_univ, mul_one]
    change μ₁.real Eᶜ ≤ _
    calc μ₁.real Eᶜ ≤ μ₁.real (B_pd ∪ B_F ∪ B_op) := measureReal_mono hE_compl
      _ ≤ μ₁.real (B_pd ∪ B_F) + μ₁.real B_op := measureReal_union_le _ _
      _ ≤ μ₁.real B_pd + μ₁.real B_F + μ₁.real B_op := by
          linarith [measureReal_union_le (μ := μ₁) B_pd B_F]
      _ ≤ 2 * τ ^ (-(s : ℝ)) := by linarith
  have hgood_le : (μ₁.prod μ₂).real (A_ev ∩ (E ×ˢ Set.univ)) ≤ Real.exp (-α ^ 2 / 2) := by
    have hE_meas : MeasurableSet E := by
      rw [show E = gramSym ⁻¹' {W : SymMat k | (W : Matrix (Fin k) (Fin k) ℝ).PosDef ∧
          Real.sqrt (W : Matrix (Fin k) (Fin k) ℝ)⁻¹.trace ≤ cF ∧
          (Real.sqrt (wishartMinEigenvalue W))⁻¹ ≤ cOp} by ext Ω₁; simp [E]]
      exact (((isOpen_posDefMatrix k).measurableSet.inter
        ((measurableSet_le (measurable_trace_inv_sym k).sqrt measurable_const).inter
          (measurableSet_le (measurable_wishartMinEigenvalue k).sqrt.inv
            measurable_const))).preimage (measurable_gramSym k (k + s)))
    have hAE_meas : MeasurableSet (A_ev ∩ (E ×ˢ Set.univ)) :=
      hA_meas.inter (hE_meas.prod MeasurableSet.univ)
    have hslice_le : ∀ Ω₁ ∈ E,
        μ₂ (Prod.mk Ω₁ ⁻¹' A_ev) ≤ ENNReal.ofReal (Real.exp (-α ^ 2 / 2)) := by
      intro Ω₁ ⟨hpd, hF_le, hop_le⟩
      have hpd_sym : (gramSym Ω₁ : Matrix (Fin k) (Fin k) ℝ).PosDef := by
        simpa only [coe_gramSym] using hpd
      let S : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt (Ω₁ * Ω₁ᵀ)⁻¹
      have hS_frob : ‖S‖ ≤ cF := by
        rw [← Real.sqrt_sq (norm_nonneg S), frobenius_norm_sq_eq_trace_transpose_mul_self,
          cfcSqrt_transpose_eq (Ω₁ * Ω₁ᵀ)⁻¹, CFC.sqrt_mul_sqrt_self _ hpd.inv.posSemidef.nonneg]
        exact hF_le
      have hS_op : ‖S.toEuclideanLin.toContinuousLinearMap‖ ≤ cOp := by
        simpa only [coe_gramSym, S] using (l2_opNorm_cfcSqrt_inv_eq hk hpd_sym).trans_le hop_le
      let U : Set (Matrix (Fin r') (Fin k) ℝ) := {M | bnd < ‖M‖}
      have hU_meas : MeasurableSet U :=
        measurableSet_lt measurable_const (measurable_frobeniusNorm r' k)
      have hm1 : Measurable (fun Ω₂ : Matrix (Fin d) (Fin (k + s)) ℝ ↦ T * Ω₂ * Ω₁.pinv) :=
        ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
      have hm2 : Measurable (fun G : Matrix (Fin d) (Fin k) ℝ ↦ T * G * S) :=
        ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
      have hmap_eq : μ₂ (Prod.mk Ω₁ ⁻¹' A_ev) =
          (stdGaussianMatrix d k) {G | bnd < ‖T * G * S‖} := by
        change μ₂ ((fun Ω₂ ↦ T * Ω₂ * Ω₁.pinv) ⁻¹' U) = _
        rw [← Measure.map_apply hm1 hU_meas,
          map_mul_mul_pinv_stdGaussianMatrix_eq_map_mul_mul_cfcSqrt T hpd,
          Measure.map_apply hm2 hU_meas]; rfl
      have hbnd_ge : ‖T‖ * ‖S‖ + α * ‖T.toEuclideanLin.toContinuousLinearMap‖ *
          ‖S.toEuclideanLin.toContinuousLinearMap‖ ≤ bnd := by
        have h1 := mul_le_mul_of_nonneg_left hS_frob (norm_nonneg T)
        have h2 := mul_le_mul_of_nonneg_left hS_op
          (mul_nonneg hα (norm_nonneg T.toEuclideanLin.toContinuousLinearMap))
        have hbnd_eq : bnd = ‖T‖ * cF + α * ‖T.toEuclideanLin.toContinuousLinearMap‖ * cOp := by
          simp only [bnd]; ring
        linarith
      rw [hmap_eq]
      calc (stdGaussianMatrix d k) {G | bnd < ‖T * G * S‖}
          ≤ (stdGaussianMatrix d k) {G |
              ‖T‖ * ‖S‖ + α * ‖T.toEuclideanLin.toContinuousLinearMap‖ *
                ‖S.toEuclideanLin.toContinuousLinearMap‖ < ‖T * G * S‖} :=
            measure_mono fun _ hG ↦ lt_of_le_of_lt hbnd_ge hG
        _ = ENNReal.ofReal ((stdGaussianMatrix d k).real _) :=
            (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal (Real.exp (-α ^ 2 / 2)) :=
            ENNReal.ofReal_le_ofReal (measureReal_frobenius_mul_mul_stdGaussianMatrix_gt_le T S hα)
    have hprod_le :
        (μ₁.prod μ₂) (A_ev ∩ (E ×ˢ Set.univ)) ≤ ENNReal.ofReal (Real.exp (-α ^ 2 / 2)) := by
      rw [Measure.prod_apply hAE_meas]
      calc ∫⁻ Ω₁, μ₂ (Prod.mk Ω₁ ⁻¹' (A_ev ∩ (E ×ˢ Set.univ))) ∂μ₁
          ≤ ∫⁻ _Ω₁, ENNReal.ofReal (Real.exp (-α ^ 2 / 2)) ∂μ₁ := by
            refine lintegral_mono fun Ω₁ ↦ ?_
            by_cases hΩ₁ : Ω₁ ∈ E
            · rw [show Prod.mk Ω₁ ⁻¹' (A_ev ∩ (E ×ˢ Set.univ)) = Prod.mk Ω₁ ⁻¹' A_ev by
                ext Ω₂; simp [hΩ₁]]
              exact hslice_le Ω₁ hΩ₁
            · rw [show Prod.mk Ω₁ ⁻¹' (A_ev ∩ (E ×ˢ Set.univ)) = ∅ by ext Ω₂; simp [hΩ₁],
                measure_empty]
              exact zero_le
        _ = ENNReal.ofReal (Real.exp (-α ^ 2 / 2)) := by rw [lintegral_const, measure_univ, mul_one]
    exact ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr
      hprod_le).trans_eq (ENNReal.toReal_ofReal (Real.exp_nonneg _))
  rw [show {q : Matrix (Fin k) (Fin (k + s)) ℝ × Matrix (Fin d) (Fin (k + s)) ℝ |
      τ * Real.sqrt (3 * (k : ℝ) / ((s : ℝ) + 1)) * ‖T‖ +
        α * τ * (Real.exp 1 * Real.sqrt ((k : ℝ) + s) / ((s : ℝ) + 1)) *
          ‖T.toEuclideanLin.toContinuousLinearMap‖ < ‖T * q.2 * q.1.pinv‖} = A_ev by
    ext q; simp only [A_ev, bnd, cF, cOp, Set.mem_ofPred_eq]; ring_nf]
  calc (μ₁.prod μ₂).real A_ev
      ≤ (μ₁.prod μ₂).real ((Eᶜ ×ˢ Set.univ) ∪ (A_ev ∩ (E ×ˢ Set.univ))) :=
        measureReal_mono hA_split
    _ ≤ (μ₁.prod μ₂).real (Eᶜ ×ˢ Set.univ) + (μ₁.prod μ₂).real (A_ev ∩ (E ×ˢ Set.univ)) :=
        measureReal_union_le _ _
    _ ≤ 2 * τ ^ (-(s : ℝ)) + Real.exp (-α ^ 2 / 2) := add_le_add hEc_le hgood_le

open scoped Matrix.Norms.Frobenius in
/-- Row-split Frobenius deviation bound for `T * Ω₂ * Ω₁.pinv` where `Ω₁, Ω₂` are the top `k` and
bottom `d` row blocks of `Ω ~ stdGaussianMatrix (k + d) (k + s)` (`4 ≤ s`, `1 ≤ τ`, `0 ≤ α`). -/
theorem measureReal_frobenius_mul_mul_pinv_splitRows_gt_le {r' d k s : ℕ} (hs : 4 ≤ s)
    (T : Matrix (Fin r') (Fin d) ℝ) {τ α : ℝ} (hτ : 1 ≤ τ) (hα : 0 ≤ α) :
    (stdGaussianMatrix (k + d) (k + s)).real
        {Ω : Matrix (Fin (k + d)) (Fin (k + s)) ℝ |
          τ * Real.sqrt (3 * (k : ℝ) / ((s : ℝ) + 1)) * ‖T‖ +
            α * τ * (Real.exp 1 * Real.sqrt ((k : ℝ) + s) / ((s : ℝ) + 1)) *
              ‖T.toEuclideanLin.toContinuousLinearMap‖ <
          ‖T * Ω.submatrix (Fin.natAdd k) id * (Ω.submatrix (Fin.castAdd d) id).pinv‖} ≤
      2 * τ ^ (-(s : ℝ)) + Real.exp (-α ^ 2 / 2) := by
  have hmp := measurePreserving_splitRows_stdGaussianMatrix k d (k + s)
  let c : ℝ := τ * Real.sqrt (3 * (k : ℝ) / ((s : ℝ) + 1)) * ‖T‖ +
    α * τ * (Real.exp 1 * Real.sqrt ((k : ℝ) + s) / ((s : ℝ) + 1)) *
      ‖T.toEuclideanLin.toContinuousLinearMap‖
  let B : Set (Matrix (Fin k) (Fin (k + s)) ℝ × Matrix (Fin d) (Fin (k + s)) ℝ) :=
    {q | c < ‖T * q.2 * q.1.pinv‖}
  have hB_meas : MeasurableSet B :=
    measurableSet_lt measurable_const (measurable_frobenius_mul_mul_pinv_prod T)
  change (stdGaussianMatrix (k + d) (k + s)).real
      ((fun Ω : Matrix (Fin (k + d)) (Fin (k + s)) ℝ ↦
        (Ω.submatrix (Fin.castAdd d) id, Ω.submatrix (Fin.natAdd k) id)) ⁻¹' B) ≤ _
  rw [Measure.real, ← Measure.map_apply hmp.measurable hB_meas, hmp.map_eq]
  exact measureReal_frobenius_mul_mul_pinv_prod_gt_le hs T hτ hα

end ProductAndSplitRowsFrobenius

/-! ### 3. Deterministic Rangefinder SVD Reduction and Canonical `k`-Column Left Factor -/

section DeterministicRangeFinderAndExactLeftFactor

open scoped Matrix.Norms.Frobenius in
/-- The Halko–Martinsson–Tropp Frobenius approximation error upper bound for a target rank `k` and
oversampling parameter `s` with deviation parameters `τ` and `α`:
`(1 + τ * √(3 k / (s + 1))) * ‖A - A.truncatedSVD k‖_F + α * τ * (e * √(k + s) / (s + 1)) * σ_k`,
where `σ_k = (toEuclideanLin A).singularValues k` is the `(k + 1)`-st singular value in 1-based
indexing. -/
def hmtFrobeniusBound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k s : ℕ) (τ α : ℝ) : ℝ :=
  (1 + τ * Real.sqrt (3 * (k : ℝ) / ((s : ℝ) + 1))) * ‖A - A.truncatedSVD k‖ +
    α * τ * (Real.exp 1 * Real.sqrt ((k : ℝ) + s) / ((s : ℝ) + 1)) *
      (Matrix.toEuclideanLin A).singularValues k

open scoped Matrix.Norms.Frobenius in
/-- Definitional unfolding of `hmtFrobeniusBound`. -/
theorem hmtFrobeniusBound_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k s : ℕ) (τ α : ℝ) :
    hmtFrobeniusBound A k s τ α =
      (1 + τ * Real.sqrt (3 * (k : ℝ) / ((s : ℝ) + 1))) * ‖A - A.truncatedSVD k‖ +
        α * τ * (Real.exp 1 * Real.sqrt ((k : ℝ) + s) / ((s : ℝ) + 1)) *
          (Matrix.toEuclideanLin A).singularValues k := by rfl

/-- Nonnegativity of `hmtFrobeniusBound` for `0 ≤ τ` and `0 ≤ α`. -/
theorem hmtFrobeniusBound_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k s : ℕ)
    {τ α : ℝ} (hτ : 0 ≤ τ) (hα : 0 ≤ α) :
    0 ≤ hmtFrobeniusBound A k s τ α := by
  open scoped Matrix.Norms.Frobenius in
  rw [hmtFrobeniusBound_def]
  have hsv : 0 ≤ (Matrix.toEuclideanLin A).singularValues k :=
    (Matrix.toEuclideanLin A).singularValues_nonneg k
  positivity

open scoped Matrix.Norms.Frobenius in
/-- Explicit tail singular-value representation of the best rank-`k` Frobenius error:
`‖A - A.truncatedSVD k‖_F = √(∑_{j ≥ k} σ_j(A) ^ 2)`. -/
theorem frobenius_norm_sub_truncatedSVD_eq_sqrt_sum_sq {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    ‖A - A.truncatedSVD k‖ =
      Real.sqrt (∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ k ≤ (j : ℕ)),
        (Matrix.toEuclideanLin A).singularValues j ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (A - A.truncatedSVD k)), A.frobenius_norm_sub_truncatedSVD_sq k]
  congr 1
  have hcard : min (Fintype.card (Fin n)) (Fintype.card (Fin m)) = min m n := by
    rw [Fintype.card_fin, Fintype.card_fin, min_comm]
  simpa only [Finset.sum_filter] using Fintype.sum_equiv (finCongr hcard)
    (fun j ↦ if k ≤ (j : ℕ) then (Matrix.toEuclideanLin A).singularValues j ^ 2 else 0)
    (fun j ↦ if k ≤ (j : ℕ) then (Matrix.toEuclideanLin A).singularValues j ^ 2 else 0)
    (fun j ↦ by simp)

/-- Explicit singular-value expansion of `hmtFrobeniusBound`, matching the `(∑_{j > k} σ_j^2)^{1/2}`
and `σ_{k+1}` presentation under 0-based `LinearMap.singularValues` indexing. -/
theorem hmtFrobeniusBound_eq_sum_singularValues {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (k s : ℕ) (τ α : ℝ) :
    hmtFrobeniusBound A k s τ α =
      (1 + τ * Real.sqrt (3 * (k : ℝ) / ((s : ℝ) + 1))) *
          Real.sqrt (∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ k ≤ (j : ℕ)),
            (Matrix.toEuclideanLin A).singularValues j ^ 2) +
        α * τ * (Real.exp 1 * Real.sqrt ((k : ℝ) + s) / ((s : ℝ) + 1)) *
          (Matrix.toEuclideanLin A).singularValues k := by
  rw [hmtFrobeniusBound_def, frobenius_norm_sub_truncatedSVD_eq_sqrt_sum_sq]

/-- Canonical `k`-column orthonormal left rangefinder factor `Q ∈ ℝ^{m × k}` (`k ≤ m`), extracted
as the leading `k` columns of `(canonicalFullSVD ((A * Ω).rangeProjector * A)).U`. -/
def rsvdExactLeftFactor {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin l) ℝ) (k : ℕ) (hk : k ≤ m) : Matrix (Fin m) (Fin k) ℝ :=
  (canonicalFullSVD ((A * Ω).rangeProjector * A)).U.submatrix id (Fin.castLE hk)

/-- Definitional unfolding of `rsvdExactLeftFactor`. -/
theorem rsvdExactLeftFactor_def {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin l) ℝ) (k : ℕ) (hk : k ≤ m) :
    rsvdExactLeftFactor A Ω k hk =
      (canonicalFullSVD ((A * Ω).rangeProjector * A)).U.submatrix id (Fin.castLE hk) := by rfl

/-- The columns of `rsvdExactLeftFactor A Ω k hk` satisfy `Qᵀ * Q = 1`. -/
@[simp, grind =]
theorem rsvdExactLeftFactor_transpose_mul_self {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin l) ℝ) (k : ℕ) (hk : k ≤ m) :
    (rsvdExactLeftFactor A Ω k hk)ᵀ * rsvdExactLeftFactor A Ω k hk = 1 := by
  let D := canonicalFullSVD ((A * Ω).rangeProjector * A)
  have hU : D.Uᵀ * D.U = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp
      (isFullSVD_canonicalFullSVD ((A * Ω).rangeProjector * A)).1
  ext a b
  have hab := congrFun (congrFun hU (Fin.castLE hk a)) (Fin.castLE hk b)
  simp only [rsvdExactLeftFactor, D, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hab ⊢
  simpa only [(Fin.castLE_injective hk).eq_iff] using hab

/-- `rsvdExactLeftFactor A Ω k hk` has orthonormal columns (`Matrix.IsOrthonormalCols`). -/
theorem rsvdExactLeftFactor_isOrthonormalCols {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin l) ℝ) (k : ℕ) (hk : k ≤ m) :
    (rsvdExactLeftFactor A Ω k hk).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  exact rsvdExactLeftFactor_transpose_mul_self A Ω k hk

/-- `rsvdExactLeftFactor A Ω k hk` has unitary (orthonormal) columns (`Matrix.IsUnitaryCols`). -/
theorem rsvdExactLeftFactor_isUnitaryCols {m n l : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin l) ℝ) (k : ℕ) (hk : k ≤ m) :
    (rsvdExactLeftFactor A Ω k hk).IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial]
  exact rsvdExactLeftFactor_transpose_mul_self A Ω k hk

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_orth_add {m n : ℕ}
    (X Y : Matrix (Fin m) (Fin n) ℝ) (horth : Xᵀ * Y = 0) :
    ‖X + Y‖ ^ 2 = ‖X‖ ^ 2 + ‖Y‖ ^ 2 := by
  have hyx : Yᵀ * X = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using congrArg transpose horth
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self, transpose_add, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, horth, hyx, add_zero, zero_add, Matrix.trace_add,
    ← frobenius_norm_sq_eq_trace_transpose_mul_self,
    ← frobenius_norm_sq_eq_trace_transpose_mul_self]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_orthogonal_mul_left_right {m n : ℕ}
    {U : Matrix (Fin m) (Fin m) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    ‖U * B * Vᵀ‖ = ‖B‖ := by
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self, frobenius_norm_sq_eq_trace_transpose_mul_self,
    transpose_mul, transpose_mul, transpose_transpose]
  calc (V * (Bᵀ * Uᵀ) * (U * B * Vᵀ)).trace
      = (V * (Bᵀ * (Uᵀ * U) * B) * Vᵀ).trace := by simp only [Matrix.mul_assoc]
    _ = ((Vᵀ * V) * (Bᵀ * B)).trace := by
        rw [hUtU, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    _ = (Bᵀ * B).trace := by rw [hVtV, Matrix.one_mul]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sub_proj_le {m n k : ℕ}
    {Q : Matrix (Fin m) (Fin k) ℝ} (hQ : Qᵀ * Q = 1)
    (A : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin k) (Fin n) ℝ) :
    ‖A - Q * Qᵀ * A‖ ^ 2 ≤ ‖A - Q * X‖ ^ 2 := by
  let R₁ : Matrix (Fin m) (Fin n) ℝ := A - Q * Qᵀ * A
  let R₂ : Matrix (Fin m) (Fin n) ℝ := Q * (Qᵀ * A - X)
  have hsplit : A - Q * X = R₁ + R₂ := by simp only [R₁, R₂, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have horth : R₂ᵀ * R₁ = 0 := by
    calc R₂ᵀ * R₁ = (Qᵀ * A - X)ᵀ * (Qᵀ * (A - Q * Qᵀ * A)) := by
          simp only [R₁, R₂, transpose_mul, Matrix.mul_assoc]
      _ = (Qᵀ * A - X)ᵀ * (Qᵀ * A - (Qᵀ * Q) * (Qᵀ * A)) := by
          congr 1; simp only [Matrix.mul_sub, Matrix.mul_assoc]
      _ = 0 := by rw [hQ, Matrix.one_mul, sub_self, Matrix.mul_zero]
  have horth' : R₁ᵀ * R₂ = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using congrArg transpose horth
  rw [hsplit, frobenius_norm_sq_orth_add R₁ R₂ horth']
  exact le_add_of_nonneg_right (sq_nonneg _)

open scoped Matrix.Norms.Frobenius in
private lemma rsvdExactLeftFactor_frobenius_sq_le_residual {m n l k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin l) ℝ) (hk : k ≤ m) :
    let Q := rsvdExactLeftFactor A Ω k hk
    ‖A - Q * Qᵀ * A‖ ^ 2 ≤
      ‖(A * Ω).complRangeProjector * A‖ ^ 2 +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ k ≤ (j : ℕ)),
          ((Matrix.toEuclideanLin ((A * Ω).rangeProjector * A)).singularValues j) ^ 2 := by
  intro Q
  let P := (A * Ω).rangeProjector
  let M := P * A
  let D := canonicalFullSVD M
  have hD : D.IsFullSVD M := isFullSVD_canonicalFullSVD M
  rcases hD with ⟨hU, hV, hs_nn, hs_anti, hM_eq⟩
  have hD_full : D.IsFullSVD M := ⟨hU, hV, hs_nn, hs_anti, hM_eq⟩
  have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  let IkL : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.diagonal fun b : Fin m ↦ if (b : ℕ) < k then (1 : ℝ) else 0
  let IkR : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal fun j : Fin n ↦ if (j : ℕ) < k then (1 : ℝ) else 0
  have hQQt : Q * Qᵀ = D.U * IkL * D.Uᵀ := by
    ext i r
    have hmul : (D.U * IkL) i = fun b ↦ D.U i b * (if (b : ℕ) < k then (1 : ℝ) else 0) := by
      ext b; simp [IkL, Matrix.mul_diagonal]
    rw [Matrix.mul_apply, Matrix.mul_apply, hmul]
    simp only [Q, rsvdExactLeftFactor, D, M, P, Matrix.transpose_apply, Matrix.submatrix_apply,
      id_eq]
    symm
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun b : Fin m ↦ (b : ℕ) < k)
      (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun b hb ↦ (⟨b.1, (Finset.mem_filter.mp hb).2⟩ : Fin k))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun b₁ _ b₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
        (fun a _ ↦ ⟨Fin.castLE hk a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, Fin.ext rfl⟩)
        (fun b hb ↦ ?_)
      rw [ite_eq_left (Finset.mem_filter.mp hb).2, mul_one]; rfl
    · intro b _ hb; rw [ite_eq_right (by simpa using hb), mul_zero, zero_mul]
  have hIk_comm : IkL * D.sigmaMatrix = D.sigmaMatrix * IkR := by
    ext b j
    simp only [IkL, IkR, Matrix.diagonal_mul, Matrix.mul_diagonal, FullSVD.sigmaMatrix_apply]
    by_cases hbj : b.1 = j.1
    · rw [dite_eq_left hbj]
      have hiff : ((b : ℕ) < k) ↔ ((j : ℕ) < k) := by rw [hbj]
      by_cases hbk : (b : ℕ) < k
      · rw [ite_eq_left hbk, ite_eq_left (hiff.mp hbk)]; ring
      · rw [ite_eq_right hbk, ite_eq_right (mt hiff.mpr hbk)]; ring
    · rw [dite_eq_right hbj]; ring
  have hQQtM_eq_right : Q * Qᵀ * M = M * (D.V * IkR * D.Vᵀ) := by
    calc Q * Qᵀ * M
        = (D.U * IkL * D.Uᵀ) * (D.U * D.sigmaMatrix * D.Vᵀ) := by rw [hQQt, hM_eq, FullSVD.eval_def]
      _ = D.U * (D.sigmaMatrix * IkR) * D.Vᵀ := by
          have : (D.U * IkL * D.Uᵀ) * (D.U * D.sigmaMatrix * D.Vᵀ) =
              D.U * IkL * (D.Uᵀ * D.U) * D.sigmaMatrix * D.Vᵀ := by simp only [Matrix.mul_assoc]
          rw [this, hUtU, Matrix.mul_one, ← hIk_comm]; simp only [Matrix.mul_assoc]
      _ = (D.U * D.sigmaMatrix * D.Vᵀ) * (D.V * IkR * D.Vᵀ) := by
          have : (D.U * D.sigmaMatrix * D.Vᵀ) * (D.V * IkR * D.Vᵀ) =
              D.U * D.sigmaMatrix * (D.Vᵀ * D.V) * IkR * D.Vᵀ := by simp only [Matrix.mul_assoc]
          rw [this, hVtV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = M * (D.V * IkR * D.Vᵀ) := by rw [← FullSVD.eval_def, ← hM_eq]
  have hPQQtM : P * (Q * Qᵀ * M) = Q * Qᵀ * M := by
    rw [hQQtM_eq_right, show P * (M * (D.V * IkR * D.Vᵀ)) = (P * P) * A * (D.V * IkR * D.Vᵀ) by
      simp only [M, Matrix.mul_assoc], rangeProjector_mul_self]
  have hsplit_A : A - Q * Qᵀ * M = (A * Ω).complRangeProjector * A + (M - Q * Qᵀ * M) := by
    rw [complRangeProjector_eq_one_sub, Matrix.sub_mul, Matrix.one_mul]; dsimp only [M]; abel
  have horth_PM : ((A * Ω).complRangeProjector * A)ᵀ * (M - Q * Qᵀ * M) = 0 := by
    have hM_sub : M - Q * Qᵀ * M = P * (A - Q * Qᵀ * M) := by rw [Matrix.mul_sub, hPQQtM]
    rw [hM_sub, transpose_mul, transpose_complRangeProjector]
    calc Aᵀ * (A * Ω).complRangeProjector * (P * (A - Q * Qᵀ * M))
        = Aᵀ * ((A * Ω).complRangeProjector * P) * (A - Q * Qᵀ * M) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [complRangeProjector_mul_rangeProjector, Matrix.mul_zero, Matrix.zero_mul]
  have htail_eq : ‖M - Q * Qᵀ * M‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ k ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin M).singularValues j) ^ 2 := by
    have hdiff_M : M - Q * Qᵀ * M = D.U * (D.sigmaMatrix - IkL * D.sigmaMatrix) * D.Vᵀ := by
      calc M - Q * Qᵀ * M
          = D.U * D.sigmaMatrix * D.Vᵀ - (D.U * IkL * D.Uᵀ) * (D.U * D.sigmaMatrix * D.Vᵀ) := by
            rw [hQQt]; conv_lhs => rw [hM_eq, FullSVD.eval_def]
        _ = D.U * (D.sigmaMatrix - IkL * D.sigmaMatrix) * D.Vᵀ := by
            have : (D.U * IkL * D.Uᵀ) * (D.U * D.sigmaMatrix * D.Vᵀ) =
                D.U * IkL * (D.Uᵀ * D.U) * D.sigmaMatrix * D.Vᵀ := by simp only [Matrix.mul_assoc]
            rw [this, hUtU, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul]
            simp only [Matrix.mul_assoc]
    rw [hdiff_M, frobenius_norm_orthogonal_mul_left_right hU hV, frobenius_norm_sq_eq_sum_sq]
    have hrow (b : Fin m) :
        ∑ c : Fin n, (D.sigmaMatrix - IkL * D.sigmaMatrix) b c ^ 2 =
          if (b : ℕ) < n ∧ k ≤ (b : ℕ) then ((Matrix.toEuclideanLin M).singularValues b) ^ 2
          else 0 := by
      by_cases hbn : (b : ℕ) < n
      · rw [Finset.sum_eq_single ⟨b.1, hbn⟩]
        · simp only [IkL, Matrix.sub_apply, Matrix.diagonal_mul, FullSVD.sigmaMatrix_apply,
            ↓reduceDIte, hbn, true_and]
          by_cases hkb : k ≤ (b : ℕ)
          · rw [ite_eq_right (not_lt.mpr hkb), ite_eq_left hkb, zero_mul, sub_zero,
              hD_full.singularValues_eq ⟨b.1, Nat.lt_min.mpr ⟨b.2, hbn⟩⟩]
          · rw [ite_eq_left (not_le.mp hkb), ite_eq_right hkb, one_mul, sub_self,
              zero_pow two_ne_zero]
        · intro c _ hc_ne
          simp [IkL, Matrix.diagonal_mul, FullSVD.sigmaMatrix_apply,
            show b.1 ≠ c.1 from fun h ↦ hc_ne (Fin.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right (fun h ↦ hbn h.1)]
        exact Finset.sum_eq_zero fun c _ ↦ by
          simp [IkL, Matrix.diagonal_mul, FullSVD.sigmaMatrix_apply, show b.1 ≠ c.1 by omega]
    simp_rw [hrow, ← Finset.sum_filter]
    refine Finset.sum_bij
      (fun b hb ↦ (⟨b.1, Nat.lt_min.mpr ⟨b.2, (Finset.mem_filter.mp hb).2.1⟩⟩ : Fin (min m n)))
      (fun b hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.2⟩)
      (fun b₁ _ b₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (min m n) → ℕ) h))
      (fun j hj ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 (min_le_left m n)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le j.2 (min_le_right m n),
          (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have hproj_le :=
    frobenius_norm_sub_proj_le (rsvdExactLeftFactor_transpose_mul_self A Ω k hk) A (Qᵀ * M)
  rwa [← Matrix.mul_assoc Q Qᵀ M, hsplit_A,
    frobenius_norm_sq_orth_add _ _ horth_PM, htail_eq] at hproj_le

open scoped Matrix.Norms.Frobenius in
private lemma residual_le_complRangeProjector_postmul_sq {m n l k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin l) ℝ)
    (C : Matrix (Fin l) (Fin k) ℝ) :
    ‖(A * Ω).complRangeProjector * A‖ ^ 2 +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ k ≤ (j : ℕ)),
          ((Matrix.toEuclideanLin ((A * Ω).rangeProjector * A)).singularValues j) ^ 2 ≤
      ‖((A * Ω) * C).complRangeProjector * A‖ ^ 2 := by
  let P := (A * Ω).rangeProjector
  let Z := (A * Ω) * C
  let B := Z.rangeProjector * A
  have hP_proj : P * Z.rangeProjector = Z.rangeProjector := by
    rw [rangeProjector_def Z, ← Matrix.mul_assoc]
    dsimp only [P, Z]; rw [← Matrix.mul_assoc, rangeProjector_mul_eq_self]
  have hBrank : B.rank ≤ k := by
    calc B.rank = (Z * (Z.pinv * A)).rank := by simp only [B, rangeProjector_def, Matrix.mul_assoc]
      _ ≤ Z.rank := Matrix.rank_mul_le_left Z (Z.pinv * A)
      _ ≤ Fintype.card (Fin k) := Z.rank_le_card_width
      _ = k := Fintype.card_fin k
  have hcard : min (Fintype.card (Fin n)) (Fintype.card (Fin m)) = min m n := by
    rw [Fintype.card_fin, Fintype.card_fin, min_comm]
  have hreidx : ∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ k ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin (P * A)).singularValues j) ^ 2 =
      ∑ j ∈ Finset.univ.filter
        (fun j : Fin (min (Fintype.card (Fin n)) (Fintype.card (Fin m))) ↦ k ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin (P * A)).singularValues j) ^ 2 := by
    simpa only [Finset.sum_filter] using Fintype.sum_equiv (finCongr hcard.symm)
      (fun j ↦ if k ≤ (j : ℕ) then ((Matrix.toEuclideanLin (P * A)).singularValues j) ^ 2 else 0)
      (fun j ↦ if k ≤ (j : ℕ) then ((Matrix.toEuclideanLin (P * A)).singularValues j) ^ 2 else 0)
      (fun j ↦ by simp)
  have hmey : ∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ k ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin (P * A)).singularValues j) ^ 2 ≤ ‖P * A - B‖ ^ 2 := by
    rw [hreidx]; exact sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le (P * A) hBrank
  have horth : ((A * Ω).complRangeProjector * A)ᵀ * (P * A - B) = 0 := by
    have hPB : P * A - B = P * (A - B) := by
      dsimp only [B]; rw [Matrix.mul_sub, ← Matrix.mul_assoc P, hP_proj]
    rw [hPB, transpose_mul, transpose_complRangeProjector]
    calc Aᵀ * (A * Ω).complRangeProjector * (P * (A - B))
        = Aᵀ * ((A * Ω).complRangeProjector * P) * (A - B) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [complRangeProjector_mul_rangeProjector, Matrix.mul_zero, Matrix.zero_mul]
  have hsum_Z : (A * Ω).complRangeProjector * A + (P * A - B) = Z.complRangeProjector * A := by
    dsimp only [P, B]
    rw [complRangeProjector_eq_one_sub, complRangeProjector_eq_one_sub,
      Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul]; abel
  calc ‖(A * Ω).complRangeProjector * A‖ ^ 2 +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ k ≤ (j : ℕ)),
            ((Matrix.toEuclideanLin (P * A)).singularValues j) ^ 2
      ≤ ‖(A * Ω).complRangeProjector * A‖ ^ 2 + ‖P * A - B‖ ^ 2 := add_le_add_right hmey _
    _ = ‖(A * Ω).complRangeProjector * A + (P * A - B)‖ ^ 2 :=
        (frobenius_norm_sq_orth_add _ _ horth).symm
    _ = ‖Z.complRangeProjector * A‖ ^ 2 := by rw [hsum_Z]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_complRangeProjector_mul_sq_le {m n k : ℕ}
    (Z : Matrix (Fin m) (Fin k) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin k) (Fin n) ℝ) :
    ‖Z.complRangeProjector * A‖ ^ 2 ≤ ‖A - Z * X‖ ^ 2 := by
  let R₁ : Matrix (Fin m) (Fin n) ℝ := Z.complRangeProjector * A
  let R₂ : Matrix (Fin m) (Fin n) ℝ := Z.rangeProjector * A - Z * X
  have hsplit : A - Z * X = R₁ + R₂ := by
    simp only [R₁, R₂, complRangeProjector_eq_one_sub, Matrix.sub_mul, Matrix.one_mul]; abel
  have hR₂ : R₂ = Z.rangeProjector * (A - Z * X) := by
    dsimp only [R₂]; rw [Matrix.mul_sub, ← Matrix.mul_assoc, rangeProjector_mul_eq_self]
  have horth : R₁ᵀ * R₂ = 0 := by
    rw [hR₂, show R₁ᵀ = Aᵀ * Z.complRangeProjector by
      simp only [R₁, transpose_mul, transpose_complRangeProjector]]
    calc Aᵀ * Z.complRangeProjector * (Z.rangeProjector * (A - Z * X))
        = Aᵀ * (Z.complRangeProjector * Z.rangeProjector) * (A - Z * X) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [complRangeProjector_mul_rangeProjector, Matrix.mul_zero, Matrix.zero_mul]
  rw [hsplit, frobenius_norm_sq_orth_add R₁ R₂ horth]
  exact le_add_of_nonneg_right (sq_nonneg _)

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_mul_transpose_of_orthonormal {m n r : ℕ}
    (M : Matrix (Fin m) (Fin r) ℝ) {V : Matrix (Fin n) (Fin r) ℝ} (hV : Vᵀ * V = 1) :
    ‖M * Vᵀ‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self, frobenius_norm_sq_eq_trace_transpose_mul_self,
    transpose_mul, transpose_transpose]
  calc (V * Mᵀ * (M * Vᵀ)).trace
      = (V * (Mᵀ * M * Vᵀ)).trace := by simp only [Matrix.mul_assoc]
    _ = (Mᵀ * M * (Vᵀ * V)).trace := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = (Mᵀ * M).trace := by rw [hV, Matrix.mul_one]

open scoped Matrix.Norms.Frobenius in
private lemma svd_right_tail_factor_props {m k d l : ℕ}
    (A : Matrix (Fin m) (Fin (k + d)) ℝ) {D : FullSVD m (k + d)} (hD : D.IsFullSVD A) :
    let V₂ : Matrix (Fin (k + d)) (Fin d) ℝ := D.V.submatrix id (Fin.natAdd k)
    let T : Matrix (Fin m) (Fin d) ℝ := A * V₂
    ‖T‖ = ‖A - A.truncatedSVD k‖ ∧
      ‖T.toEuclideanLin.toContinuousLinearMap‖ ≤ (Matrix.toEuclideanLin A).singularValues k ∧
      ∀ (Ω : Matrix (Fin (k + d)) (Fin l) ℝ),
        let Ω₁ := (D.Vᵀ * Ω).submatrix (Fin.castAdd d) id
        let Ω₂ := (D.Vᵀ * Ω).submatrix (Fin.natAdd k) id
        (Ω₁ * Ω₁ᵀ).PosDef →
          ‖((A * Ω) * Ω₁.pinv).complRangeProjector * A‖ ^ 2 ≤
            ‖T‖ ^ 2 + ‖T * Ω₂ * Ω₁.pinv‖ ^ 2 := by
  intro V₂ T
  rcases hD with ⟨hU, hV, hs_nn, hs_anti, hA_eq⟩
  have hD_full : D.IsFullSVD A := ⟨hU, hV, hs_nn, hs_anti, hA_eq⟩
  let V₁ : Matrix (Fin (k + d)) (Fin k) ℝ := D.V.submatrix id (Fin.castAdd d)
  have hUtU : D.Uᵀ * D.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (k + d)) ℝ).mp hV
  have hVVt : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin (k + d)) ℝ).mp hV
  have hV₁tV₁ : V₁ᵀ * V₁ = 1 := by
    ext a₁ a₂
    have h := congrFun (congrFun hVtV (Fin.castAdd d a₁)) (Fin.castAdd d a₂)
    have hinj : (Fin.castAdd d a₁ = Fin.castAdd d a₂) ↔ (a₁ = a₂) := by simp [Fin.ext_iff]
    simpa only [V₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, hinj] using h
  have hV₂tV₂ : V₂ᵀ * V₂ = 1 := by
    ext b₁ b₂
    have h := congrFun (congrFun hVtV (Fin.natAdd k b₁)) (Fin.natAdd k b₂)
    have hinj : (Fin.natAdd k b₁ = Fin.natAdd k b₂) ↔ (b₁ = b₂) := by simp [Fin.ext_iff]
    simpa only [V₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, hinj] using h
  have hV₂tV₁ : V₂ᵀ * V₁ = 0 := by
    ext b a
    have h := congrFun (congrFun hVtV (Fin.natAdd k b)) (Fin.castAdd d a)
    have hne : Fin.natAdd k b ≠ Fin.castAdd d a := by
      intro heq; have := congrArg Fin.val heq; simp at this; omega
    simpa only [V₂, V₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, hne, ↓reduceIte, Matrix.zero_apply] using h
  have hV_part : V₁ * V₁ᵀ + V₂ * V₂ᵀ = 1 := by
    ext i j
    have h := congrFun (congrFun hVVt i) j
    rw [Matrix.mul_apply, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type] at h
    simpa only [V₁, V₂, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] using h
  let d_vec : Fin d → ℝ := fun b ↦
    if k + (b : ℕ) < m then ((Matrix.toEuclideanLin A).singularValues (k + b.1)) ^ 2 else 0
  have hT_gram : Tᵀ * T = Matrix.diagonal d_vec := by
    let S₂ : Matrix (Fin m) (Fin d) ℝ := D.sigmaMatrix.submatrix id (Fin.natAdd k)
    have hVtV₂ : D.Vᵀ * V₂ = (1 : Matrix (Fin (k + d)) (Fin (k + d)) ℝ).submatrix id
        (Fin.natAdd k) := by rw [← hVtV]; ext i b; simp [V₂, Matrix.mul_apply]
    have hT_eq : T = D.U * S₂ := by
      calc T = D.U * (D.sigmaMatrix * (D.Vᵀ * V₂)) := by
            dsimp only [T]; rw [hA_eq, FullSVD.eval_def]; simp only [Matrix.mul_assoc]
        _ = D.U * S₂ := by
            congr 1; rw [hVtV₂]; ext r b
            rw [Matrix.mul_apply, Fintype.sum_eq_single (Fin.natAdd k b)]
            · change D.sigmaMatrix r (Fin.natAdd k b) *
                (1 : Matrix (Fin (k + d)) (Fin (k + d)) ℝ) (Fin.natAdd k b) (Fin.natAdd k b) =
                S₂ r b
              rw [Matrix.one_apply_eq, mul_one]; rfl
            · intro i hi; simp [hi]
    rw [hT_eq, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc D.Uᵀ, hUtU, Matrix.one_mul]
    ext b₁ b₂
    simp only [S₂, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.diagonal_apply, d_vec]
    by_cases hb : b₁ = b₂
    · subst hb; simp only [↓reduceIte]
      by_cases hbm : k + (b₁ : ℕ) < m
      · rw [ite_eq_left hbm, Finset.sum_eq_single ⟨k + b₁.1, hbm⟩]
        · have hlt : k + (b₁ : ℕ) < min m (k + d) := Nat.lt_min.mpr ⟨hbm, by omega⟩
          simp [FullSVD.sigmaMatrix_apply, hD_full.singularValues_eq ⟨k + b₁.1, hlt⟩, sq]
        · intro r _ hr
          simp [FullSVD.sigmaMatrix_apply, show r.1 ≠ k + b₁.1 from fun h ↦ hr (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [ite_eq_right hbm]
        exact Finset.sum_eq_zero fun r _ ↦ by
          simp [FullSVD.sigmaMatrix_apply, show r.1 ≠ k + b₁.1 by omega]
    · rw [ite_eq_right hb]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hr₁ : r.1 = k + b₁.1
      · simp [FullSVD.sigmaMatrix_apply, show r.1 ≠ k + b₂.1 from fun h ↦ hb (Fin.ext (by omega))]
      · simp [FullSVD.sigmaMatrix_apply, hr₁]
  have hT_frob : ‖T‖ = ‖A - A.truncatedSVD k‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self, hT_gram, Matrix.trace_diagonal,
      frobenius_norm_sub_truncatedSVD_eq_sqrt_sum_sq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [d_vec, ← Finset.sum_filter]
    refine Finset.sum_bij
      (fun b hb ↦ (⟨k + b.1, Nat.lt_min.mpr ⟨(Finset.mem_filter.mp hb).2, by omega⟩⟩ :
        Fin (min m (k + d))))
      (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun b₁ _ b₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun j hj ↦ ⟨⟨j.1 - k, by
          have := lt_of_lt_of_le j.2 (min_le_right m (k + d))
          have := (Finset.mem_filter.mp hj).2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := lt_of_lt_of_le j.2 (min_le_left m (k + d))
          have := (Finset.mem_filter.mp hj).2; dsimp; omega⟩,
        Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
      (fun _ _ ↦ rfl)
  have hT_op :
      ‖T.toEuclideanLin.toContinuousLinearMap‖ ≤ (Matrix.toEuclideanLin A).singularValues k := by
    refine ContinuousLinearMap.opNorm_le_bound _
      ((Matrix.toEuclideanLin A).singularValues_nonneg k) fun v ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg
      ((Matrix.toEuclideanLin A).singularValues_nonneg k) (norm_nonneg v))).mp ?_
    have hquad : ‖T.toEuclideanLin.toContinuousLinearMap v‖ ^ 2 =
        ∑ b : Fin d, d_vec b * (v.ofLp b) ^ 2 := by
      change ‖T.toEuclideanLin v‖ ^ 2 = _
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
        ← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial,
        toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hT_gram]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hquad, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    dsimp only [d_vec]; split_ifs with hbm
    · exact pow_le_pow_left₀ ((Matrix.toEuclideanLin A).singularValues_nonneg _)
        ((Matrix.toEuclideanLin A).singularValues_antitone (Nat.le_add_right k b.1)) 2
    · exact sq_nonneg _
  refine ⟨hT_frob, hT_op, fun Ω hΩ₁ ↦ ?_⟩
  let Ω₁ := (D.Vᵀ * Ω).submatrix (Fin.castAdd d) id
  let Ω₂ := (D.Vᵀ * Ω).submatrix (Fin.natAdd k) id
  let Z : Matrix (Fin m) (Fin k) ℝ := (A * Ω) * Ω₁.pinv
  have hV₁Ω : V₁ᵀ * Ω = Ω₁ := by ext a c; simp [V₁, Ω₁, Matrix.mul_apply]
  have hV₂Ω : V₂ᵀ * Ω = Ω₂ := by ext b c; simp [V₂, Ω₂, Matrix.mul_apply]
  have hAΩ : A * Ω = (A * V₁) * Ω₁ + T * Ω₂ := by
    calc A * Ω = A * ((V₁ * V₁ᵀ + V₂ * V₂ᵀ) * Ω) := by rw [hV_part, Matrix.one_mul]
      _ = (A * V₁) * (V₁ᵀ * Ω) + (A * V₂) * (V₂ᵀ * Ω) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      _ = (A * V₁) * Ω₁ + T * Ω₂ := by rw [hV₁Ω, hV₂Ω]
  have hZ : Z = A * V₁ + T * Ω₂ * Ω₁.pinv := by
    have hΩ₁_pinv : Ω₁ * Ω₁.pinv = 1 := (pinv_eq_of_posDef_mul_transpose hΩ₁).2.2.1
    calc Z = ((A * V₁) * Ω₁ + T * Ω₂) * Ω₁.pinv := by dsimp only [Z]; rw [hAΩ]
      _ = (A * V₁) * (Ω₁ * Ω₁.pinv) + T * Ω₂ * Ω₁.pinv := by
          simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = A * V₁ + T * Ω₂ * Ω₁.pinv := by rw [hΩ₁_pinv, Matrix.mul_one]
  have hAZ : (A - Z * V₁ᵀ)ᵀ = V₂ * Tᵀ + (-(V₁ * (T * Ω₂ * Ω₁.pinv)ᵀ)) := by
    have hA_part : A = (A * V₁) * V₁ᵀ + T * V₂ᵀ := by
      calc A = A * (V₁ * V₁ᵀ + V₂ * V₂ᵀ) := by rw [hV_part, Matrix.mul_one]
        _ = (A * V₁) * V₁ᵀ + T * V₂ᵀ := by simp only [T, Matrix.mul_add, Matrix.mul_assoc]
    have hdiff : A - Z * V₁ᵀ = T * V₂ᵀ - (T * Ω₂ * Ω₁.pinv) * V₁ᵀ := by
      calc A - Z * V₁ᵀ = ((A * V₁) * V₁ᵀ + T * V₂ᵀ) - (A * V₁ + T * Ω₂ * Ω₁.pinv) * V₁ᵀ := by
            rw [← hA_part, hZ]
        _ = T * V₂ᵀ - (T * Ω₂ * Ω₁.pinv) * V₁ᵀ := by rw [Matrix.add_mul]; abel
    rw [hdiff, transpose_sub, transpose_mul (M := T) (N := V₂ᵀ),
      transpose_mul (M := T * Ω₂ * Ω₁.pinv) (N := V₁ᵀ), transpose_transpose,
      transpose_transpose, sub_eq_add_neg]
  have horth : (V₂ * Tᵀ)ᵀ * (-(V₁ * (T * Ω₂ * Ω₁.pinv)ᵀ)) = 0 := by
    calc (V₂ * Tᵀ)ᵀ * (-(V₁ * (T * Ω₂ * Ω₁.pinv)ᵀ))
        = -(T * (V₂ᵀ * V₁) * (T * Ω₂ * Ω₁.pinv)ᵀ) := by
          rw [transpose_mul (M := V₂) (N := Tᵀ), transpose_transpose, Matrix.mul_neg]
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hV₂tV₁, Matrix.mul_zero, Matrix.zero_mul, neg_zero]
  have hnorm_AZ : ‖A - Z * V₁ᵀ‖ ^ 2 = ‖T‖ ^ 2 + ‖T * Ω₂ * Ω₁.pinv‖ ^ 2 := by
    rw [← frobenius_norm_transpose (A - Z * V₁ᵀ), hAZ, frobenius_norm_sq_orth_add _ _ horth,
      norm_neg, ← frobenius_norm_transpose (V₂ * Tᵀ),
      ← frobenius_norm_transpose (V₁ * (T * Ω₂ * Ω₁.pinv)ᵀ),
      transpose_mul (M := V₂) (N := Tᵀ), transpose_transpose,
      transpose_mul (M := V₁) (N := (T * Ω₂ * Ω₁.pinv)ᵀ), transpose_transpose,
      frobenius_norm_mul_transpose_of_orthonormal T hV₂tV₂,
      frobenius_norm_mul_transpose_of_orthonormal (T * Ω₂ * Ω₁.pinv) hV₁tV₁]
  exact (frobenius_norm_complRangeProjector_mul_sq_le Z A V₁ᵀ).trans_eq hnorm_AZ

end DeterministicRangeFinderAndExactLeftFactor

/-! ### 4. Measurable Good Event and Randomized Rangefinder Frobenius Bounds -/

section HMTFrobeniusBounds

open scoped Matrix.Norms.Frobenius in
/-- Borel measurable good event in `Matrix (Fin n) (Fin (k + s)) ℝ` on which the combined
complementary-projector and rank-`k` post-projection tail residual is bounded by
`hmtFrobeniusBound A k s τ α`. -/
def hmtGoodEvent {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k s : ℕ) (τ α : ℝ) :
    Set (Matrix (Fin n) (Fin (k + s)) ℝ) :=
  {Ω | Real.sqrt (‖(A * Ω).complRangeProjector * A‖ ^ 2 +
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ k ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin ((A * Ω).rangeProjector * A)).singularValues j) ^ 2) ≤
    hmtFrobeniusBound A k s τ α}

open scoped Matrix.Norms.Frobenius in
/-- Definitional unfolding of `hmtGoodEvent`. -/
theorem hmtGoodEvent_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k s : ℕ) (τ α : ℝ) :
    hmtGoodEvent A k s τ α =
      {Ω | Real.sqrt (‖(A * Ω).complRangeProjector * A‖ ^ 2 +
          ∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ k ≤ (j : ℕ)),
            ((Matrix.toEuclideanLin ((A * Ω).rangeProjector * A)).singularValues j) ^ 2) ≤
        hmtFrobeniusBound A k s τ α} := by rfl

open scoped Matrix.Norms.Frobenius in
private lemma continuous_singularValues {m n : ℕ} (j : Fin (min m n)) :
    Continuous fun M : Matrix (Fin m) (Fin n) ℝ ↦ (Matrix.toEuclideanLin M).singularValues j := by
  have hlip : LipschitzWith 1
      (fun M : Matrix (Fin m) (Fin n) ℝ ↦ (Matrix.toEuclideanLin M).singularValues j) := by
    refine LipschitzWith.of_dist_le_mul fun M₁ M₂ ↦ ?_
    have h1 := isOrderedThinSVD_canonicalThinSVD M₁
    have h2 := isOrderedThinSVD_canonicalThinSVD M₂
    have hj := h1.abs_sub_le_frobenius h2 j
    rw [h1.singularValues_eq j, h2.singularValues_eq j] at hj
    have hfrob : Real.sqrt (∑ r, ∑ c, (M₁ r c - M₂ r c) ^ 2) = dist M₁ M₂ := by
      rw [dist_eq_norm, frobenius_norm_eq_sqrt_sum_sq]; rfl
    rw [Real.dist_eq, NNReal.coe_one, one_mul, ← hfrob]; exact hj
  exact hlip.continuous

/-- `hmtGoodEvent A k s τ α` is Borel measurable for all dimensions and parameters. -/
theorem measurableSet_hmtGoodEvent {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k s : ℕ) (τ α : ℝ) :
    MeasurableSet (hmtGoodEvent A k s τ α) := by
  open scoped Matrix.Norms.Frobenius in
  rw [hmtGoodEvent_def]
  have hm_AΩ : Measurable fun Ω : Matrix (Fin n) (Fin (k + s)) ℝ ↦ A * Ω :=
    (continuous_const.matrix_mul continuous_id).measurable
  have hm_compl : Measurable fun Ω : Matrix (Fin n) (Fin (k + s)) ℝ ↦
      ‖(A * Ω).complRangeProjector * A‖ ^ 2 := by
    have hm1 := Matrix.measurable_complRangeProjector.comp hm_AΩ
    have hm2 : Measurable fun Ω : Matrix (Fin n) (Fin (k + s)) ℝ ↦
        (A * Ω).complRangeProjector * A :=
      TauCeti.measurable_matrix_mul.comp (hm1.prodMk (measurable_const (a := A)))
    exact ((measurable_frobeniusNorm m n).comp hm2).pow_const 2
  have hm_projA : Measurable fun Ω : Matrix (Fin n) (Fin (k + s)) ℝ ↦
      (A * Ω).rangeProjector * A :=
    TauCeti.measurable_matrix_mul.comp
      ((Matrix.measurable_rangeProjector.comp hm_AΩ).prodMk (measurable_const (a := A)))
  have hm_sum : Measurable fun Ω : Matrix (Fin n) (Fin (k + s)) ℝ ↦
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min m n) ↦ k ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin ((A * Ω).rangeProjector * A)).singularValues j) ^ 2 :=
    Finset.measurable_sum _ fun j _ ↦
      (((continuous_singularValues j).measurable.comp hm_projA).pow_const 2)
  exact measurableSet_le (hm_compl.add hm_sum).sqrt measurable_const

open scoped Matrix.Norms.Frobenius in
/-- On `hmtGoodEvent A k s τ α`, the oversampled residual satisfies
`‖(A * Ω).complRangeProjector * A‖_F ≤ hmtFrobeniusBound A k s τ α`. -/
theorem frobenius_complRangeProjector_le_of_mem_hmtGoodEvent {m n k s : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {τ α : ℝ} {Ω : Matrix (Fin n) (Fin (k + s)) ℝ}
    (hΩ : Ω ∈ hmtGoodEvent A k s τ α) :
    ‖(A * Ω).complRangeProjector * A‖ ≤ hmtFrobeniusBound A k s τ α := by
  refine le_trans ?_ hΩ
  conv_lhs => rw [← Real.sqrt_sq (norm_nonneg ((A * Ω).complRangeProjector * A))]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

open scoped Matrix.Norms.Frobenius in
/-- On `hmtGoodEvent A k s τ α`, `Q = rsvdExactLeftFactor A Ω k hk` satisfies
`‖A - Q * Qᵀ * A‖_F ≤ hmtFrobeniusBound A k s τ α`. -/
theorem frobenius_rsvdExactLeftFactor_le_of_mem_hmtGoodEvent {m n k s : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hk : k ≤ m) {τ α : ℝ}
    {Ω : Matrix (Fin n) (Fin (k + s)) ℝ} (hΩ : Ω ∈ hmtGoodEvent A k s τ α) :
    ‖A - rsvdExactLeftFactor A Ω k hk * (rsvdExactLeftFactor A Ω k hk)ᵀ * A‖ ≤
      hmtFrobeniusBound A k s τ α := by
  refine le_trans ?_ hΩ
  conv_lhs => rw [← Real.sqrt_sq
    (norm_nonneg (A - rsvdExactLeftFactor A Ω k hk * (rsvdExactLeftFactor A Ω k hk)ᵀ * A))]
  exact Real.sqrt_le_sqrt (rsvdExactLeftFactor_frobenius_sq_le_residual A Ω hk)

private lemma complRangeProjector_mul_eq_zero_of_ae_posDef {m n l : ℕ} (hnl : n ≤ l)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∀ᵐ Ω ∂stdGaussianMatrix n l, (A * Ω).complRangeProjector * A = 0 := by
  filter_upwards [ae_posDef_mul_transpose_stdGaussianMatrix hnl] with Ω hΩ
  rw [complRangeProjector_eq_one_sub,
    rangeProjector_mul_eq_of_vecMul_injective A (pinv_eq_of_posDef_mul_transpose hΩ).1,
    ← complRangeProjector_eq_one_sub, complRangeProjector_mul_eq_zero]

private lemma measurePreserving_svd_splitRows {k d l : ℕ}
    {V : Matrix (Fin (k + d)) (Fin (k + d)) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin (k + d)) ℝ) :
    MeasurePreserving
      (fun Ω : Matrix (Fin (k + d)) (Fin l) ℝ ↦
        ((Vᵀ * Ω).submatrix (Fin.castAdd d) id, (Vᵀ * Ω).submatrix (Fin.natAdd k) id))
      (stdGaussianMatrix (k + d) l) ((stdGaussianMatrix k l).prod (stdGaussianMatrix d l)) :=
  (measurePreserving_splitRows_stdGaussianMatrix k d l).comp
    (measurePreserving_transpose_mul_stdGaussianMatrix
      ((Matrix.mem_orthogonalGroup_iff' (Fin (k + d)) ℝ).mp hV))

/-- Failure probability bound on `(hmtGoodEvent A k s τ α)ᶜ` (`1 ≤ k`, `4 ≤ s`, `1 ≤ τ`, `0 ≤ α`).
-/
theorem measureReal_compl_hmtGoodEvent_le {m n k s : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hk : 1 ≤ k) (hs : 4 ≤ s)
    {τ α : ℝ} (hτ : 1 ≤ τ) (hα : 0 ≤ α) :
    (stdGaussianMatrix n (k + s)).real (hmtGoodEvent A k s τ α)ᶜ ≤
      2 * τ ^ (-(s : ℝ)) + Real.exp (-α ^ 2 / 2) := by
  open scoped Matrix.Norms.Frobenius in
  have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one hk
  have hbnd_nn := hmtFrobeniusBound_nonneg A k s (zero_le_one.trans hτ) hα
  by_cases hnk : n ≤ k
  · have hae := complRangeProjector_mul_eq_zero_of_ae_posDef (l := k + s) (by omega) A
    have hfilt_empty : Finset.univ.filter (fun j : Fin (min m n) ↦ k ≤ (j : ℕ)) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have hj : (j : ℕ) < n := lt_of_lt_of_le j.2 (min_le_right m n); omega
    have hsub : (hmtGoodEvent A k s τ α)ᶜ ⊆
        {Ω : Matrix (Fin n) (Fin (k + s)) ℝ | (A * Ω).complRangeProjector * A ≠ 0} := by
      intro Ω hΩ h0
      simp only [hmtGoodEvent_def, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hΩ
      rw [h0, norm_zero, zero_pow two_ne_zero, hfilt_empty, Finset.sum_empty, add_zero,
        Real.sqrt_zero] at hΩ; linarith
    exact (measureReal_mono hsub).trans
      (by rw [Measure.real, ae_iff.mp hae, ENNReal.toReal_zero]; positivity)
  · push Not at hnk
    obtain ⟨d, rfl⟩ : ∃ d, n = k + d := ⟨n - k, (Nat.add_sub_of_le hnk.le).symm⟩
    let D := canonicalFullSVD A
    have hD_svd : D.IsFullSVD A := isFullSVD_canonicalFullSVD A
    let T : Matrix (Fin m) (Fin d) ℝ := A * D.V.submatrix id (Fin.natAdd k)
    obtain ⟨hT_frob, hT_op, hT_postmul⟩ := svd_right_tail_factor_props (l := k + s) A hD_svd
    let μn := stdGaussianMatrix (k + d) (k + s)
    let splitFn := fun Ω : Matrix (Fin (k + d)) (Fin (k + s)) ℝ ↦
      ((D.Vᵀ * Ω).submatrix (Fin.castAdd d) id, (D.Vᵀ * Ω).submatrix (Fin.natAdd k) id)
    have hmp := measurePreserving_svd_splitRows (l := k + s) hD_svd.2.1
    have hmp1 : MeasurePreserving (Prod.fst ∘ splitFn) μn (stdGaussianMatrix k (k + s)) := by
      refine ⟨measurable_fst.comp hmp.measurable, ?_⟩
      rw [← Measure.map_map measurable_fst hmp.measurable, hmp.map_eq, Measure.map_fst_prod]; simp
    have hae_pd : ∀ᵐ Ω ∂μn, ((splitFn Ω).1 * (splitFn Ω).1ᵀ).PosDef :=
      hmp1.quasiMeasurePreserving.ae
        (ae_posDef_mul_transpose_stdGaussianMatrix (Nat.le_add_right k s))
    let B_prod : Set (Matrix (Fin k) (Fin (k + s)) ℝ × Matrix (Fin d) (Fin (k + s)) ℝ) :=
      {q | τ * Real.sqrt (3 * (k : ℝ) / ((s : ℝ) + 1)) * ‖T‖ +
          α * τ * (Real.exp 1 * Real.sqrt ((k : ℝ) + s) / ((s : ℝ) + 1)) *
            ‖T.toEuclideanLin.toContinuousLinearMap‖ < ‖T * q.2 * q.1.pinv‖}
    have hB_meas : MeasurableSet B_prod :=
      measurableSet_lt measurable_const (measurable_frobenius_mul_mul_pinv_prod T)
    have hsub_ev : (hmtGoodEvent A k s τ α)ᶜ ⊆
        {Ω | ¬ ((splitFn Ω).1 * (splitFn Ω).1ᵀ).PosDef} ∪ splitFn ⁻¹' B_prod := by
      intro Ω hΩ; rw [hmtGoodEvent_def] at hΩ
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hΩ
      by_cases hpd : ((splitFn Ω).1 * (splitFn Ω).1ᵀ).PosDef
      · right
        have hres_le := (residual_le_complRangeProjector_postmul_sq A Ω (splitFn Ω).1.pinv).trans
          (hT_postmul Ω hpd)
        let E_mat := T * (splitFn Ω).2 * (splitFn Ω).1.pinv
        have hsqrt_le : Real.sqrt (‖(A * Ω).complRangeProjector * A‖ ^ 2 +
              ∑ j ∈ Finset.univ.filter (fun j : Fin (min m (k + d)) ↦ k ≤ (j : ℕ)),
                ((Matrix.toEuclideanLin ((A * Ω).rangeProjector * A)).singularValues j) ^ 2) ≤
            ‖T‖ + ‖E_mat‖ :=
          (Real.sqrt_le_sqrt hres_le).trans
            ((Real.sqrt_le_sqrt (by nlinarith [norm_nonneg T, norm_nonneg E_mat])).trans_eq
              (Real.sqrt_sq (by positivity)))
        have hgt := hΩ.trans_le hsqrt_le
        rw [hmtFrobeniusBound_def, ← hT_frob] at hgt
        have hop_mul := mul_le_mul_of_nonneg_left hT_op
          (by positivity : 0 ≤ α * τ * (Real.exp 1 * Real.sqrt ((k : ℝ) + s) / ((s : ℝ) + 1)))
        simp only [Set.mem_preimage, B_prod, Set.mem_ofPred_eq]; linarith [hk_pos]
      · exact Or.inl hpd
    have hnull0 : μn.real {Ω | ¬ ((splitFn Ω).1 * (splitFn Ω).1ᵀ).PosDef} = 0 := by
      rw [Measure.real, ae_iff.mp hae_pd, ENNReal.toReal_zero]
    have hmap_B : μn.real (splitFn ⁻¹' B_prod) =
        ((stdGaussianMatrix k (k + s)).prod (stdGaussianMatrix d (k + s))).real B_prod := by
      rw [Measure.real, Measure.real, ← Measure.map_apply hmp.measurable hB_meas, hmp.map_eq]
    calc μn.real (hmtGoodEvent A k s τ α)ᶜ
        ≤ μn.real ({Ω | ¬ ((splitFn Ω).1 * (splitFn Ω).1ᵀ).PosDef} ∪ splitFn ⁻¹' B_prod) :=
          measureReal_mono hsub_ev
      _ ≤ μn.real {Ω | ¬ ((splitFn Ω).1 * (splitFn Ω).1ᵀ).PosDef} +
            μn.real (splitFn ⁻¹' B_prod) := measureReal_union_le _ _
      _ = ((stdGaussianMatrix k (k + s)).prod (stdGaussianMatrix d (k + s))).real B_prod := by
          rw [hnull0, zero_add, hmap_B]
      _ ≤ 2 * τ ^ (-(s : ℝ)) + Real.exp (-α ^ 2 / 2) :=
          measureReal_frobenius_mul_mul_pinv_prod_gt_le hs T hτ hα

/-- High-probability lower bound on `hmtGoodEvent A k s τ α` (`1 ≤ k`, `4 ≤ s`, `1 ≤ τ`, `0 ≤ α`).
-/
theorem one_sub_le_measureReal_hmtGoodEvent {m n k s : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hk : 1 ≤ k) (hs : 4 ≤ s)
    {τ α : ℝ} (hτ : 1 ≤ τ) (hα : 0 ≤ α) :
    1 - (2 * τ ^ (-(s : ℝ)) + Real.exp (-α ^ 2 / 2)) ≤
      (stdGaussianMatrix n (k + s)).real (hmtGoodEvent A k s τ α) := by
  have hcompl := probReal_compl_eq_one_sub (μ := stdGaussianMatrix n (k + s))
    (measurableSet_hmtGoodEvent A k s τ α)
  linarith [measureReal_compl_hmtGoodEvent_le A hk hs hτ hα]

open scoped Matrix.Norms.Frobenius in
/-- Oversampled Gaussian rangefinder Frobenius upper-tail bound (`1 ≤ k`, `4 ≤ s`, `1 ≤ τ`,
`0 ≤ α`). -/
theorem measureReal_frobenius_complRangeProjector_gt_hmtFrobeniusBound_le {m n k s : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hk : 1 ≤ k) (hs : 4 ≤ s)
    {τ α : ℝ} (hτ : 1 ≤ τ) (hα : 0 ≤ α) :
    (stdGaussianMatrix n (k + s)).real
        {Ω | hmtFrobeniusBound A k s τ α < ‖(A * Ω).complRangeProjector * A‖} ≤
      2 * τ ^ (-(s : ℝ)) + Real.exp (-α ^ 2 / 2) := by
  have hsub : {Ω : Matrix (Fin n) (Fin (k + s)) ℝ |
      hmtFrobeniusBound A k s τ α < ‖(A * Ω).complRangeProjector * A‖} ⊆
      (hmtGoodEvent A k s τ α)ᶜ := fun _ hΩ hgood ↦
    not_le_of_gt hΩ (frobenius_complRangeProjector_le_of_mem_hmtGoodEvent hgood)
  exact (measureReal_mono hsub).trans (measureReal_compl_hmtGoodEvent_le A hk hs hτ hα)

open scoped Matrix.Norms.Frobenius in
/-- High-probability oversampled Gaussian rangefinder Frobenius bound (`1 ≤ k`, `4 ≤ s`, `1 ≤ τ`,
`0 ≤ α`). -/
theorem one_sub_le_measureReal_frobenius_complRangeProjector_le_hmtFrobeniusBound {m n k s : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hk : 1 ≤ k) (hs : 4 ≤ s)
    {τ α : ℝ} (hτ : 1 ≤ τ) (hα : 0 ≤ α) :
    1 - (2 * τ ^ (-(s : ℝ)) + Real.exp (-α ^ 2 / 2)) ≤
      (stdGaussianMatrix n (k + s)).real
        {Ω | ‖(A * Ω).complRangeProjector * A‖ ≤ hmtFrobeniusBound A k s τ α} :=
  (one_sub_le_measureReal_hmtGoodEvent A hk hs hτ hα).trans
    (measureReal_mono fun _ hΩ ↦ frobenius_complRangeProjector_le_of_mem_hmtGoodEvent hΩ)

open scoped Matrix.Norms.Frobenius in
/-- Upper-tail Frobenius error bound for `Q = rsvdExactLeftFactor A Ω k hkm` (`1 ≤ k`, `k ≤ m`,
`4 ≤ s`, `1 ≤ τ`, `0 ≤ α`). -/
theorem measureReal_rsvdExactLeftFactor_frobenius_gt_le {m n k s : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hk : 1 ≤ k) (hkm : k ≤ m) (hs : 4 ≤ s)
    {τ α : ℝ} (hτ : 1 ≤ τ) (hα : 0 ≤ α) :
    (stdGaussianMatrix n (k + s)).real
        {Ω | hmtFrobeniusBound A k s τ α <
          ‖A - rsvdExactLeftFactor A Ω k hkm * (rsvdExactLeftFactor A Ω k hkm)ᵀ * A‖} ≤
      2 * τ ^ (-(s : ℝ)) + Real.exp (-α ^ 2 / 2) := by
  have hsub : {Ω : Matrix (Fin n) (Fin (k + s)) ℝ |
      hmtFrobeniusBound A k s τ α <
        ‖A - rsvdExactLeftFactor A Ω k hkm * (rsvdExactLeftFactor A Ω k hkm)ᵀ * A‖} ⊆
      (hmtGoodEvent A k s τ α)ᶜ := fun _ hΩ hgood ↦
    not_le_of_gt hΩ (frobenius_rsvdExactLeftFactor_le_of_mem_hmtGoodEvent hkm hgood)
  exact (measureReal_mono hsub).trans (measureReal_compl_hmtGoodEvent_le A hk hs hτ hα)

open scoped Matrix.Norms.Frobenius in
/-- High-probability Frobenius error bound for the canonical `k`-column orthonormal factor
`Q = rsvdExactLeftFactor A Ω k hkm` (`1 ≤ k`, `k ≤ m`, `4 ≤ s`, `1 ≤ τ`, `0 ≤ α`). -/
theorem one_sub_le_measureReal_rsvdExactLeftFactor_frobenius_le {m n k s : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hk : 1 ≤ k) (hkm : k ≤ m) (hs : 4 ≤ s)
    {τ α : ℝ} (hτ : 1 ≤ τ) (hα : 0 ≤ α) :
    1 - (2 * τ ^ (-(s : ℝ)) + Real.exp (-α ^ 2 / 2)) ≤
      (stdGaussianMatrix n (k + s)).real
        {Ω | ‖A - rsvdExactLeftFactor A Ω k hkm * (rsvdExactLeftFactor A Ω k hkm)ᵀ * A‖ ≤
          hmtFrobeniusBound A k s τ α} :=
  (one_sub_le_measureReal_hmtGoodEvent A hk hs hτ hα).trans
    (measureReal_mono fun _ hΩ ↦ frobenius_rsvdExactLeftFactor_le_of_mem_hmtGoodEvent hkm hΩ)

end HMTFrobeniusBounds

/-! ### 5. Concrete Non-Vacuity Witness on `m = 6, n = 6, k = 1, s = 4` -/

section NonVacuityWitness

/-- Explicit numerical lower bound `5 / 8 ≤ 1 - (2 * 2 ^ (-4) + exp (-2 ^ 2 / 2))` at `s = 4`,
`τ = 2 > 1`, and `α = 2 > 1`. -/
theorem five_eighths_le_one_sub_hmt_failure_prob_two :
    (5 / 8 : ℝ) ≤ 1 - (2 * (2 : ℝ) ^ (-(4 : ℝ)) + Real.exp (-(2 : ℝ) ^ 2 / 2)) := by
  have hpow : 2 * (2 : ℝ) ^ (-(4 : ℝ)) = 1 / 8 := by
    rw [Real.rpow_neg zero_le_two, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hexp : Real.exp (-(2 : ℝ) ^ 2 / 2) ≤ 1 / 4 := by
    rw [show -(2 : ℝ) ^ 2 / 2 = -2 by norm_num, Real.exp_neg]
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      calc (4 : ℝ) = 2 * 2 := by norm_num
        _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul he1 he1 zero_le_two (Real.exp_pos 1).le
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 4) he2
  linarith

/-- For every `6 × 6` real matrix `A`, `hmtGoodEvent A 1 4 2 2` has Gaussian probability at least
`5 / 8 > 0` and is therefore nonempty. -/
theorem hmtGoodEvent_nonempty_fin_six (A : Matrix (Fin 6) (Fin 6) ℝ) :
    (5 / 8 : ℝ) ≤ (stdGaussianMatrix 6 (1 + 4)).real (hmtGoodEvent A 1 4 2 2) ∧
      (hmtGoodEvent A 1 4 2 2).Nonempty := by
  have hprob : (5 / 8 : ℝ) ≤ (stdGaussianMatrix 6 (1 + 4)).real (hmtGoodEvent A 1 4 2 2) :=
    five_eighths_le_one_sub_hmt_failure_prob_two.trans
      (one_sub_le_measureReal_hmtGoodEvent A (le_refl 1) (le_refl 4) (by norm_num) (by norm_num))
  refine ⟨hprob, by_contra fun hempty ↦ ?_⟩
  rw [Set.not_nonempty_iff_eq_empty.mp hempty, measureReal_empty] at hprob; norm_num at hprob

open scoped Matrix.Norms.Frobenius in
/-- Non-vacuity witness on `m = 6, n = 6, k = 1, s = 4` with `τ = 2 > 1` and `α = 2 > 1`:
exhibits a nonzero `6 × 6` matrix `A`, positive probability margin, and an explicit realization
`Ω ∈ hmtGoodEvent A 1 4 2 2` whose `6 × 1` orthonormal factor `Q = rsvdExactLeftFactor A Ω 1`
satisfies the HMT Frobenius bound. -/
theorem exists_hmtGoodEvent_pos_prob_witness :
    ∃ A : Matrix (Fin 6) (Fin 6) ℝ,
      A ≠ 0 ∧ (1 : ℝ) < 2 ∧
      0 < 1 - (2 * (2 : ℝ) ^ (-(4 : ℝ)) + Real.exp (-(2 : ℝ) ^ 2 / 2)) ∧
      0 < (stdGaussianMatrix 6 (1 + 4)).real (hmtGoodEvent A 1 4 2 2) ∧
      (hmtGoodEvent A 1 4 2 2).Nonempty ∧
      ∃ Ω ∈ hmtGoodEvent A 1 4 2 2,
        (rsvdExactLeftFactor A Ω 1 (by decide)).IsUnitaryCols ∧
        ‖A - rsvdExactLeftFactor A Ω 1 (by decide) *
          (rsvdExactLeftFactor A Ω 1 (by decide))ᵀ * A‖ ≤ hmtFrobeniusBound A 1 4 2 2 := by
  let A : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal fun i : Fin 6 ↦ (6 - (i : ℝ))
  have hA_ne : A ≠ 0 := fun h0 ↦ by have h00 := congrFun (congrFun h0 0) 0; simp [A] at h00
  have hmargin : 0 < 1 - (2 * (2 : ℝ) ^ (-(4 : ℝ)) + Real.exp (-(2 : ℝ) ^ 2 / 2)) := by
    linarith [five_eighths_le_one_sub_hmt_failure_prob_two]
  obtain ⟨hprob, Ω, hΩ⟩ := hmtGoodEvent_nonempty_fin_six A
  exact ⟨A, hA_ne, by norm_num, hmargin, by linarith, ⟨Ω, hΩ⟩, Ω, hΩ,
    rsvdExactLeftFactor_isUnitaryCols A Ω 1 (by decide),
    frobenius_rsvdExactLeftFactor_le_of_mem_hmtGoodEvent (by decide) hΩ⟩

end NonVacuityWitness

end Papers.arxiv_2609_24509
