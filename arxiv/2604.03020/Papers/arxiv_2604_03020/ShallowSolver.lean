module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Cheng, Lili Ju, Zhonghua Qiao, Xiaoping
   Zhang, "Generalized Transferable Neural Networks for Steady-State Partial Differential
   Equations", arXiv:2604.03020v1, https://arxiv.org/abs/2604.03020v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Probability.Distributions.UniformSphere
public import Papers.arxiv_2604_03020.Defs
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Shallow Transferable Neural Network PDE Solver and Uniform Neuron Density

This module formalizes Section 2 of *Generalized Transferable Neural Networks for Steady-State
Partial Differential Equations* (`arXiv:2604.03020`), establishing:

1. **Least-squares equivalence (`\eqref{eq:optim_SN}`, `\eqref{eq:ls}`, `\eqref{eq:FFfg}`)**:
   For linear differential and boundary operators `L` and `B`, the weighted collocation residual
   loss `residualLoss` of any linear combination `∑ m, α m * basis m x` equals the squared
   Euclidean norm `‖A α - b‖ ^ 2` of the row-weighted collocation system with weights `√λ₁, √λ₂`.
   Minimizing `residualLoss` over the output weights `α` is therefore equivalent to solving the
   linear least-squares problem (`Matrix.IsLeastSquaresSol`), the normal equations
   `(Aᴴ * A) *ᵥ α = Aᴴ *ᵥ b`, and admits the minimum-norm Moore–Penrose pseudoinverse solution.
2. **Adaptive penalty weights (`\eqref{eq:w_p}`)**:
   Nonnegativity, normalization `λ₁ * denom₁ = 1`, and uniform residual-entry bounds
   `λ₁ * |L (basis j) (x_i)| ≤ 1`, `λ₁ * |f (x_i)| ≤ 1` (and analogously on the boundary).
3. **Gaussian-to-sphere normalization (`\eqref{eq:sample_a}`)**:
   Normalizing a standard Gaussian random vector `Z ~ N(0, I)` in a nontrivial finite-dimensional
   real inner product space yields a random unit direction distributed according to
   `TauCeti.Probability.uniformSphereMeasure E`, with `Z ω ≠ 0` and `a ω = ‖Z ω‖⁻¹ • Z ω`
   almost surely.
4. **Central symmetry and uniform neuron distribution (`thm:uniform_neuron`, `\eqref{unif1}`,
   `\eqref{unif2}`)**:
   Central symmetry of `uniformSphereMeasure E` under antipodal reflection and of
   `uniformMeasure (-1) 1` under negation, Theorem 1 (`∫ ω, neuronDensity ... ∂P = τ` for
   centrally symmetric directions `a_m` and independent offsets `r_m ~ U[0, 1]`), its rescaled
   extension to any ball `B_R(x_c)`, and Remark `\eqref{unif2}` showing
   `∫ ω, neuronDensity ... ∂P = τ` for `r_m ~ U[-1, 1]` independent of arbitrary measurable
   unit directions `a_m`.

## Main declarations

- `Papers.arxiv_2604_03020.norm_weightedLs_sub_sq`,
  `Papers.arxiv_2604_03020.residualLoss_eq_norm_weightedLs_sub_sq`,
  `Papers.arxiv_2604_03020.residualLoss_minimizer_iff_isLeastSquaresSol`,
  `Papers.arxiv_2604_03020.residualLoss_minimizer_iff_normal_mulVec`,
  `Papers.arxiv_2604_03020.residualLoss_minimizer_pinv`.
- `Papers.arxiv_2604_03020.interiorWeightDenom_nonneg`,
  `Papers.arxiv_2604_03020.adaptiveInteriorWeight_mul_denom`,
  `Papers.arxiv_2604_03020.adaptiveInteriorWeight_mul_abs_op_le_one`,
  `Papers.arxiv_2604_03020.boundaryWeightDenom_nonneg`,
  `Papers.arxiv_2604_03020.adaptiveBoundaryWeight_mul_denom`,
  `Papers.arxiv_2604_03020.adaptiveBoundaryWeight_mul_abs_op_le_one`.
- `Papers.arxiv_2604_03020.stdGaussian_ae_ne_zero`,
  `Papers.arxiv_2604_03020.hasLaw_sphereDirection_stdGaussian`,
  `Papers.arxiv_2604_03020.ae_coe_sphereDirection_eq_inv_norm_smul`.
- `Papers.arxiv_2604_03020.sphereNeg`,
  `Papers.arxiv_2604_03020.uniformSphereMeasure_map_sphereNeg`,
  `Papers.arxiv_2604_03020.uniformMeasure_neg_one_one_map_neg`,
  `Papers.arxiv_2604_03020.integral_neuronDensity_eq`,
  `Papers.arxiv_2604_03020.integral_neuronDensity_eq_of_uniformSphere`,
  `Papers.arxiv_2604_03020.integral_centeredNeuronDensity_eq`,
  `Papers.arxiv_2604_03020.integral_neuronDensity_eq_of_uniform_symm`.

## Source correspondence

`GTransNet.tex` (`arXiv:2604.03020v1`, Section 2):
- `\eqref{eq:optim_SN}`, `\eqref{eq:ls}`, `\eqref{eq:FFfg}`: `norm_weightedLs_sub_sq`,
  `residualLoss_eq_norm_weightedLs_sub_sq`, `residualLoss_minimizer_iff_isLeastSquaresSol`,
  `residualLoss_minimizer_iff_normal_mulVec`, `residualLoss_minimizer_pinv`.
- `\eqref{eq:w_p}`: `interiorWeightDenom_nonneg`, `adaptiveInteriorWeight_mul_denom`,
  `adaptiveInteriorWeight_mul_abs_op_le_one`, `adaptiveInteriorWeight_mul_abs_rhs_le_one`,
  `boundaryWeightDenom_nonneg`, `adaptiveBoundaryWeight_mul_denom`,
  `adaptiveBoundaryWeight_mul_abs_op_le_one`, `adaptiveBoundaryWeight_mul_abs_rhs_le_one`.
- `\eqref{eq:sample_a}`: `stdGaussian_ae_ne_zero`, `hasLaw_sphereDirection_stdGaussian`,
  `ae_coe_sphereDirection_eq_inv_norm_smul`.
- `thm:uniform_neuron`, `\eqref{unif1}`, `\eqref{unif2}`: `uniformSphereMeasure_map_sphereNeg`,
  `uniformMeasure_neg_one_one_map_neg`, `integral_neuronDensity_eq`,
  `integral_neuronDensity_eq_of_uniformSphere`, `integral_centeredNeuronDensity_eq`,
  `integral_neuronDensity_eq_of_uniform_symm`.
-/

public section

namespace Papers.arxiv_2604_03020

noncomputable section

open scoped InnerProductSpace Matrix

/-! ### Least-Squares Equivalence for Linear PDE Collocation -/

section LeastSquaresEquiv

variable {E : Type*} {KInt KBdy M : ℕ}

/-- With unit weights `w1 = 1` and `w2 = 1`, `weightedLsMatrix` coincides with `lsMatrix`. -/
@[simp, grind =]
theorem weightedLsMatrix_one_one (L : (E → ℝ) → E → ℝ) (B : (E → ℝ) → E → ℝ)
    (grid : CollocationGrid E KInt KBdy) (basis : Fin M → E → ℝ) :
    weightedLsMatrix 1 1 L B grid basis = lsMatrix L B grid basis := by
  ext (i | j) m <;> simp

/-- With unit weights `w1 = 1` and `w2 = 1`, `weightedLsRhs` coincides with `lsRhs`. -/
@[simp, grind =]
theorem weightedLsRhs_one_one (f g : E → ℝ) (grid : CollocationGrid E KInt KBdy) :
    weightedLsRhs 1 1 f g grid = lsRhs f g grid := by
  ext (i | j) <;> simp

/-- Squared-weight least-squares identity (`\eqref{eq:ls}`): for linear operators `L` and `B`,
the squared Euclidean norm of
`(weightedLsMatrix w1 w2 L B grid basis) α - weightedLsRhs w1 w2 f g grid`
equals `residualLoss` with penalty weights `w1 ^ 2` and `w2 ^ 2`. -/
theorem norm_weightedLs_sub_sq {L B : (E → ℝ) → E → ℝ} {f g : E → ℝ}
    {grid : CollocationGrid E KInt KBdy} {basis : Fin M → E → ℝ}
    (hL : ∀ (α : Fin M → ℝ) (i : Fin KInt),
      L (fun x ↦ ∑ m : Fin M, α m * basis m x) (grid.interiorPts i) =
        ∑ m : Fin M, α m * L (basis m) (grid.interiorPts i))
    (hB : ∀ (α : Fin M → ℝ) (j : Fin KBdy),
      B (fun x ↦ ∑ m : Fin M, α m * basis m x) (grid.boundaryPts j) =
        ∑ m : Fin M, α m * B (basis m) (grid.boundaryPts j))
    (w1 w2 : ℝ) (α : Fin M → ℝ) :
    ‖(weightedLsMatrix w1 w2 L B grid basis).toEuclideanLin (WithLp.toLp 2 α) -
        weightedLsRhs w1 w2 f g grid‖ ^ 2 =
      residualLoss L B f g grid (w1 ^ 2) (w2 ^ 2) (fun x ↦ ∑ m : Fin M, α m * basis m x) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, residualLoss_def, Finset.mul_sum,
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : ((weightedLsMatrix w1 w2 L B grid basis).toEuclideanLin (WithLp.toLp 2 α) -
        weightedLsRhs w1 w2 f g grid) (Sum.inl i) =
        w1 * (L (fun x ↦ ∑ m : Fin M, α m * basis m x) (grid.interiorPts i) -
          f (grid.interiorPts i)) := by
      simp only [PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, weightedLsMatrix_inl, weightedLsRhs_inl, hL α i]
      have hsum : (∑ m : Fin M, w1 * L (basis m) (grid.interiorPts i) * α m) =
          w1 * ∑ m : Fin M, α m * L (basis m) (grid.interiorPts i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hsum, mul_sub]
    rw [hi, Real.norm_eq_abs, sq_abs, mul_pow]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : ((weightedLsMatrix w1 w2 L B grid basis).toEuclideanLin (WithLp.toLp 2 α) -
        weightedLsRhs w1 w2 f g grid) (Sum.inr j) =
        w2 * (B (fun x ↦ ∑ m : Fin M, α m * basis m x) (grid.boundaryPts j) -
          g (grid.boundaryPts j)) := by
      simp only [PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, weightedLsMatrix_inr, weightedLsRhs_inr, hB α j]
      have hsum : (∑ m : Fin M, w2 * B (basis m) (grid.boundaryPts j) * α m) =
          w2 * ∑ m : Fin M, α m * B (basis m) (grid.boundaryPts j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hsum, mul_sub]
    rw [hj, Real.norm_eq_abs, sq_abs, mul_pow]

/-- For nonnegative penalty parameters `0 ≤ lam1` and `0 ≤ lam2`, the residual loss of a linear
combination `∑ m, α m * basis m x` equals the squared Euclidean residual of the
`(√lam1, √lam2)`-weighted collocation system. -/
theorem residualLoss_eq_norm_weightedLs_sub_sq {L B : (E → ℝ) → E → ℝ} {f g : E → ℝ}
    {grid : CollocationGrid E KInt KBdy} {basis : Fin M → E → ℝ}
    (hL : ∀ (α : Fin M → ℝ) (i : Fin KInt),
      L (fun x ↦ ∑ m : Fin M, α m * basis m x) (grid.interiorPts i) =
        ∑ m : Fin M, α m * L (basis m) (grid.interiorPts i))
    (hB : ∀ (α : Fin M → ℝ) (j : Fin KBdy),
      B (fun x ↦ ∑ m : Fin M, α m * basis m x) (grid.boundaryPts j) =
        ∑ m : Fin M, α m * B (basis m) (grid.boundaryPts j))
    {lam1 lam2 : ℝ} (h1 : 0 ≤ lam1) (h2 : 0 ≤ lam2) (α : Fin M → ℝ) :
    residualLoss L B f g grid lam1 lam2 (fun x ↦ ∑ m : Fin M, α m * basis m x) =
      ‖(weightedLsMatrix (√lam1) (√lam2) L B grid basis).toEuclideanLin (WithLp.toLp 2 α) -
        weightedLsRhs (√lam1) (√lam2) f g grid‖ ^ 2 := by
  rw [norm_weightedLs_sub_sq hL hB, Real.sq_sqrt h1, Real.sq_sqrt h2]

/-- Specialization of `residualLoss_eq_norm_weightedLs_sub_sq` to a `ShallowNet` whose output
weights `α` are optimized while hidden-layer weights and biases remain fixed. -/
theorem ShallowNet.residualLoss_eq_norm_weightedLs_sub_sq [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (net : ShallowNet E M)
    {L B : (E → ℝ) → E → ℝ} {f g : E → ℝ} {grid : CollocationGrid E KInt KBdy}
    (hL : ∀ (α : Fin M → ℝ) (i : Fin KInt),
      L (fun x ↦ ∑ m : Fin M, α m * net.hiddenUnit m x) (grid.interiorPts i) =
        ∑ m : Fin M, α m * L (net.hiddenUnit m) (grid.interiorPts i))
    (hB : ∀ (α : Fin M → ℝ) (j : Fin KBdy),
      B (fun x ↦ ∑ m : Fin M, α m * net.hiddenUnit m x) (grid.boundaryPts j) =
        ∑ m : Fin M, α m * B (net.hiddenUnit m) (grid.boundaryPts j))
    {lam1 lam2 : ℝ} (h1 : 0 ≤ lam1) (h2 : 0 ≤ lam2) (α : Fin M → ℝ) :
    residualLoss L B f g grid lam1 lam2 ({ net with outWeight := α } : ShallowNet E M).eval =
      ‖(weightedLsMatrix (√lam1) (√lam2) L B grid net.hiddenUnit).toEuclideanLin
          (WithLp.toLp 2 α) -
        weightedLsRhs (√lam1) (√lam2) f g grid‖ ^ 2 := by
  have heval : ({ net with outWeight := α } : ShallowNet E M).eval =
      fun x ↦ ∑ m : Fin M, α m * net.hiddenUnit m x :=
    funext (net.eval_eq_linear_comb α)
  rw [heval]
  exact Papers.arxiv_2604_03020.residualLoss_eq_norm_weightedLs_sub_sq hL hB h1 h2 α

/-- Specialization of `residualLoss_eq_norm_weightedLs_sub_sq` to a `TransNet` whose output
weights `α` are optimized while hidden-layer directions, offsets, and shapes remain fixed. -/
theorem TransNet.residualLoss_eq_norm_weightedLs_sub_sq [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (net : TransNet E M)
    {L B : (E → ℝ) → E → ℝ} {f g : E → ℝ} {grid : CollocationGrid E KInt KBdy}
    (hL : ∀ (α : Fin M → ℝ) (i : Fin KInt),
      L (fun x ↦ ∑ m : Fin M, α m * net.hiddenUnit m x) (grid.interiorPts i) =
        ∑ m : Fin M, α m * L (net.hiddenUnit m) (grid.interiorPts i))
    (hB : ∀ (α : Fin M → ℝ) (j : Fin KBdy),
      B (fun x ↦ ∑ m : Fin M, α m * net.hiddenUnit m x) (grid.boundaryPts j) =
        ∑ m : Fin M, α m * B (net.hiddenUnit m) (grid.boundaryPts j))
    {lam1 lam2 : ℝ} (h1 : 0 ≤ lam1) (h2 : 0 ≤ lam2) (α : Fin M → ℝ) :
    residualLoss L B f g grid lam1 lam2 ({ net with outWeight := α } : TransNet E M).eval =
      ‖(weightedLsMatrix (√lam1) (√lam2) L B grid net.hiddenUnit).toEuclideanLin
          (WithLp.toLp 2 α) -
        weightedLsRhs (√lam1) (√lam2) f g grid‖ ^ 2 := by
  have heval : ({ net with outWeight := α } : TransNet E M).eval =
      fun x ↦ ∑ m : Fin M, α m * net.hiddenUnit m x := by
    ext x
    rw [eval_def]
    rfl
  rw [heval]
  exact Papers.arxiv_2604_03020.residualLoss_eq_norm_weightedLs_sub_sq hL hB h1 h2 α

/-- Minimizing `residualLoss` over output weights `α` is equivalent to `WithLp.toLp 2 α` being a
Euclidean least-squares minimizer (`Matrix.IsLeastSquaresSol`) for the `(√lam1, √lam2)`-weighted
collocation system. -/
theorem residualLoss_minimizer_iff_isLeastSquaresSol {L B : (E → ℝ) → E → ℝ} {f g : E → ℝ}
    {grid : CollocationGrid E KInt KBdy} {basis : Fin M → E → ℝ}
    (hL : ∀ (α : Fin M → ℝ) (i : Fin KInt),
      L (fun x ↦ ∑ m : Fin M, α m * basis m x) (grid.interiorPts i) =
        ∑ m : Fin M, α m * L (basis m) (grid.interiorPts i))
    (hB : ∀ (α : Fin M → ℝ) (j : Fin KBdy),
      B (fun x ↦ ∑ m : Fin M, α m * basis m x) (grid.boundaryPts j) =
        ∑ m : Fin M, α m * B (basis m) (grid.boundaryPts j))
    {lam1 lam2 : ℝ} (h1 : 0 ≤ lam1) (h2 : 0 ≤ lam2) (α : Fin M → ℝ) :
    (∀ β : Fin M → ℝ,
        residualLoss L B f g grid lam1 lam2 (fun x ↦ ∑ m : Fin M, α m * basis m x) ≤
          residualLoss L B f g grid lam1 lam2 (fun x ↦ ∑ m : Fin M, β m * basis m x)) ↔
      (weightedLsMatrix (√lam1) (√lam2) L B grid basis).IsLeastSquaresSol
        (weightedLsRhs (√lam1) (√lam2) f g grid) (WithLp.toLp 2 α) := by
  rw [Matrix.isLeastSquaresSol_iff]
  simp_rw [residualLoss_eq_norm_weightedLs_sub_sq hL hB h1 h2,
    sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  refine ⟨fun h y ↦ ?_, fun h β ↦ h (WithLp.toLp 2 β)⟩
  simpa using h y.ofLp

/-- Minimizing `residualLoss` over output weights `α` is equivalent to the normal equations
`(Aᴴ * A) *ᵥ α = Aᴴ *ᵥ b`. -/
theorem residualLoss_minimizer_iff_normal_mulVec {L B : (E → ℝ) → E → ℝ} {f g : E → ℝ}
    {grid : CollocationGrid E KInt KBdy} {basis : Fin M → E → ℝ}
    (hL : ∀ (α : Fin M → ℝ) (i : Fin KInt),
      L (fun x ↦ ∑ m : Fin M, α m * basis m x) (grid.interiorPts i) =
        ∑ m : Fin M, α m * L (basis m) (grid.interiorPts i))
    (hB : ∀ (α : Fin M → ℝ) (j : Fin KBdy),
      B (fun x ↦ ∑ m : Fin M, α m * basis m x) (grid.boundaryPts j) =
        ∑ m : Fin M, α m * B (basis m) (grid.boundaryPts j))
    {lam1 lam2 : ℝ} (h1 : 0 ≤ lam1) (h2 : 0 ≤ lam2) (α : Fin M → ℝ) :
    (∀ β : Fin M → ℝ,
        residualLoss L B f g grid lam1 lam2 (fun x ↦ ∑ m : Fin M, α m * basis m x) ≤
          residualLoss L B f g grid lam1 lam2 (fun x ↦ ∑ m : Fin M, β m * basis m x)) ↔
      let A := weightedLsMatrix (√lam1) (√lam2) L B grid basis
      (Aᴴ * A) *ᵥ α = Aᴴ *ᵥ (weightedLsRhs (√lam1) (√lam2) f g grid).ofLp := by
  rw [residualLoss_minimizer_iff_isLeastSquaresSol hL hB h1 h2 α,
    Matrix.isLeastSquaresSol_iff_normal_mulVec]

/-- The Moore–Penrose pseudoinverse vector `((A.pinv).toEuclideanLin b).ofLp` minimizes
`residualLoss` over all output weight vectors `β : Fin M → ℝ`. -/
theorem residualLoss_minimizer_pinv {L B : (E → ℝ) → E → ℝ} {f g : E → ℝ}
    {grid : CollocationGrid E KInt KBdy} {basis : Fin M → E → ℝ}
    (hL : ∀ (α : Fin M → ℝ) (i : Fin KInt),
      L (fun x ↦ ∑ m : Fin M, α m * basis m x) (grid.interiorPts i) =
        ∑ m : Fin M, α m * L (basis m) (grid.interiorPts i))
    (hB : ∀ (α : Fin M → ℝ) (j : Fin KBdy),
      B (fun x ↦ ∑ m : Fin M, α m * basis m x) (grid.boundaryPts j) =
        ∑ m : Fin M, α m * B (basis m) (grid.boundaryPts j))
    {lam1 lam2 : ℝ} (h1 : 0 ≤ lam1) (h2 : 0 ≤ lam2) (β : Fin M → ℝ) :
    let A := weightedLsMatrix (√lam1) (√lam2) L B grid basis
    let b := weightedLsRhs (√lam1) (√lam2) f g grid
    let α_pinv : Fin M → ℝ := (A.pinv.toEuclideanLin b).ofLp
    residualLoss L B f g grid lam1 lam2 (fun x ↦ ∑ m : Fin M, α_pinv m * basis m x) ≤
      residualLoss L B f g grid lam1 lam2 (fun x ↦ ∑ m : Fin M, β m * basis m x) := by
  dsimp only
  set A := weightedLsMatrix (√lam1) (√lam2) L B grid basis
  set b := weightedLsRhs (√lam1) (√lam2) f g grid
  have hsol : A.IsLeastSquaresSol b (WithLp.toLp 2 (A.pinv.toEuclideanLin b).ofLp) := by
    rw [WithLp.toLp_ofLp]
    exact Matrix.isLeastSquaresSol_pinv A b
  exact (residualLoss_minimizer_iff_isLeastSquaresSol hL hB h1 h2 _).mpr hsol β

end LeastSquaresEquiv

/-! ### Adaptive Penalty Weight Bounds -/

section AdaptiveWeights

variable {E : Type*} {KInt KBdy M : ℕ}

/-- Every interior residual entry `|L (basis j) (pts i)|` is bounded above by
`interiorWeightDenom L f pts basis`. -/
theorem abs_op_le_interiorWeightDenom [NeZero KInt] [NeZero M]
    (L : (E → ℝ) → E → ℝ) (f : E → ℝ) (pts : Fin KInt → E) (basis : Fin M → E → ℝ)
    (i : Fin KInt) (j : Fin M) :
    |L (basis j) (pts i)| ≤ interiorWeightDenom L f pts basis := by
  rw [interiorWeightDenom_def]
  refine le_trans (le_max_of_le_left ?_)
    (Finset.le_sup' (fun k : Fin KInt ↦
      max (Finset.univ.sup' Finset.univ_nonempty fun m : Fin M ↦ |L (basis m) (pts k)|)
        |f (pts k)|) (Finset.mem_univ i))
  exact Finset.le_sup' (fun m : Fin M ↦ |L (basis m) (pts i)|) (Finset.mem_univ j)

/-- Every interior right-hand side magnitude `|f (pts i)|` is bounded above by
`interiorWeightDenom L f pts basis`. -/
theorem abs_rhs_le_interiorWeightDenom [NeZero KInt] [NeZero M]
    (L : (E → ℝ) → E → ℝ) (f : E → ℝ) (pts : Fin KInt → E) (basis : Fin M → E → ℝ)
    (i : Fin KInt) :
    |f (pts i)| ≤ interiorWeightDenom L f pts basis := by
  rw [interiorWeightDenom_def]
  exact le_trans (le_max_right _ _)
    (Finset.le_sup' (fun k : Fin KInt ↦
      max (Finset.univ.sup' Finset.univ_nonempty fun m : Fin M ↦ |L (basis m) (pts k)|)
        |f (pts k)|) (Finset.mem_univ i))

/-- The adaptive interior weight denominator is nonnegative. -/
theorem interiorWeightDenom_nonneg [NeZero KInt] [NeZero M]
    (L : (E → ℝ) → E → ℝ) (f : E → ℝ) (pts : Fin KInt → E) (basis : Fin M → E → ℝ) :
    0 ≤ interiorWeightDenom L f pts basis :=
  le_trans (abs_nonneg _) (abs_rhs_le_interiorWeightDenom L f pts basis ⟨0, NeZero.pos KInt⟩)

/-- The adaptive interior penalty weight `λ₁` is nonnegative. -/
theorem adaptiveInteriorWeight_nonneg [NeZero KInt] [NeZero M]
    (L : (E → ℝ) → E → ℝ) (f : E → ℝ) (pts : Fin KInt → E) (basis : Fin M → E → ℝ) :
    0 ≤ adaptiveInteriorWeight L f pts basis := by
  rw [adaptiveInteriorWeight_def]
  exact inv_nonneg.mpr (interiorWeightDenom_nonneg L f pts basis)

/-- When the interior denominator is positive, `adaptiveInteriorWeight * interiorWeightDenom = 1`.
-/
theorem adaptiveInteriorWeight_mul_denom [NeZero KInt] [NeZero M]
    (L : (E → ℝ) → E → ℝ) (f : E → ℝ) (pts : Fin KInt → E) (basis : Fin M → E → ℝ)
    (hpos : 0 < interiorWeightDenom L f pts basis) :
    adaptiveInteriorWeight L f pts basis * interiorWeightDenom L f pts basis = 1 := by
  rw [adaptiveInteriorWeight_def]
  exact inv_mul_cancel₀ hpos.ne'

/-- Scaling any interior residual entry `|L (basis j) (pts i)|` by `adaptiveInteriorWeight`
produces a value at most `1`. -/
theorem adaptiveInteriorWeight_mul_abs_op_le_one [NeZero KInt] [NeZero M]
    (L : (E → ℝ) → E → ℝ) (f : E → ℝ) (pts : Fin KInt → E) (basis : Fin M → E → ℝ)
    (i : Fin KInt) (j : Fin M) :
    adaptiveInteriorWeight L f pts basis * |L (basis j) (pts i)| ≤ 1 := by
  rcases eq_or_lt_of_le (interiorWeightDenom_nonneg L f pts basis) with h0 | hpos
  · simp [adaptiveInteriorWeight_def, ← h0]
  · calc adaptiveInteriorWeight L f pts basis * |L (basis j) (pts i)|
        ≤ adaptiveInteriorWeight L f pts basis * interiorWeightDenom L f pts basis :=
          mul_le_mul_of_nonneg_left (abs_op_le_interiorWeightDenom L f pts basis i j)
            (adaptiveInteriorWeight_nonneg L f pts basis)
      _ = 1 := adaptiveInteriorWeight_mul_denom L f pts basis hpos

/-- Scaling any interior right-hand side magnitude `|f (pts i)|` by `adaptiveInteriorWeight`
produces a value at most `1`. -/
theorem adaptiveInteriorWeight_mul_abs_rhs_le_one [NeZero KInt] [NeZero M]
    (L : (E → ℝ) → E → ℝ) (f : E → ℝ) (pts : Fin KInt → E) (basis : Fin M → E → ℝ)
    (i : Fin KInt) :
    adaptiveInteriorWeight L f pts basis * |f (pts i)| ≤ 1 := by
  rcases eq_or_lt_of_le (interiorWeightDenom_nonneg L f pts basis) with h0 | hpos
  · simp [adaptiveInteriorWeight_def, ← h0]
  · calc adaptiveInteriorWeight L f pts basis * |f (pts i)|
        ≤ adaptiveInteriorWeight L f pts basis * interiorWeightDenom L f pts basis :=
          mul_le_mul_of_nonneg_left (abs_rhs_le_interiorWeightDenom L f pts basis i)
            (adaptiveInteriorWeight_nonneg L f pts basis)
      _ = 1 := adaptiveInteriorWeight_mul_denom L f pts basis hpos

/-- Every boundary residual entry `|B (basis j) (pts i)|` is bounded above by
`boundaryWeightDenom B g pts basis`. -/
theorem abs_op_le_boundaryWeightDenom [NeZero KBdy] [NeZero M]
    (B : (E → ℝ) → E → ℝ) (g : E → ℝ) (pts : Fin KBdy → E) (basis : Fin M → E → ℝ)
    (i : Fin KBdy) (j : Fin M) :
    |B (basis j) (pts i)| ≤ boundaryWeightDenom B g pts basis := by
  rw [boundaryWeightDenom_def]
  refine le_trans (le_max_of_le_left ?_)
    (Finset.le_sup' (fun k : Fin KBdy ↦
      max (Finset.univ.sup' Finset.univ_nonempty fun m : Fin M ↦ |B (basis m) (pts k)|)
        |g (pts k)|) (Finset.mem_univ i))
  exact Finset.le_sup' (fun m : Fin M ↦ |B (basis m) (pts i)|) (Finset.mem_univ j)

/-- Every boundary right-hand side magnitude `|g (pts i)|` is bounded above by
`boundaryWeightDenom B g pts basis`. -/
theorem abs_rhs_le_boundaryWeightDenom [NeZero KBdy] [NeZero M]
    (B : (E → ℝ) → E → ℝ) (g : E → ℝ) (pts : Fin KBdy → E) (basis : Fin M → E → ℝ)
    (i : Fin KBdy) :
    |g (pts i)| ≤ boundaryWeightDenom B g pts basis := by
  rw [boundaryWeightDenom_def]
  exact le_trans (le_max_right _ _)
    (Finset.le_sup' (fun k : Fin KBdy ↦
      max (Finset.univ.sup' Finset.univ_nonempty fun m : Fin M ↦ |B (basis m) (pts k)|)
        |g (pts k)|) (Finset.mem_univ i))

/-- The adaptive boundary weight denominator is nonnegative. -/
theorem boundaryWeightDenom_nonneg [NeZero KBdy] [NeZero M]
    (B : (E → ℝ) → E → ℝ) (g : E → ℝ) (pts : Fin KBdy → E) (basis : Fin M → E → ℝ) :
    0 ≤ boundaryWeightDenom B g pts basis :=
  le_trans (abs_nonneg _) (abs_rhs_le_boundaryWeightDenom B g pts basis ⟨0, NeZero.pos KBdy⟩)

/-- The adaptive boundary penalty weight `λ₂` is nonnegative. -/
theorem adaptiveBoundaryWeight_nonneg [NeZero KBdy] [NeZero M]
    (B : (E → ℝ) → E → ℝ) (g : E → ℝ) (pts : Fin KBdy → E) (basis : Fin M → E → ℝ) :
    0 ≤ adaptiveBoundaryWeight B g pts basis := by
  rw [adaptiveBoundaryWeight_def]
  exact inv_nonneg.mpr (boundaryWeightDenom_nonneg B g pts basis)

/-- When the boundary denominator is positive, `adaptiveBoundaryWeight * boundaryWeightDenom = 1`.
-/
theorem adaptiveBoundaryWeight_mul_denom [NeZero KBdy] [NeZero M]
    (B : (E → ℝ) → E → ℝ) (g : E → ℝ) (pts : Fin KBdy → E) (basis : Fin M → E → ℝ)
    (hpos : 0 < boundaryWeightDenom B g pts basis) :
    adaptiveBoundaryWeight B g pts basis * boundaryWeightDenom B g pts basis = 1 := by
  rw [adaptiveBoundaryWeight_def]
  exact inv_mul_cancel₀ hpos.ne'

/-- Scaling any boundary residual entry `|B (basis j) (pts i)|` by `adaptiveBoundaryWeight`
produces a value at most `1`. -/
theorem adaptiveBoundaryWeight_mul_abs_op_le_one [NeZero KBdy] [NeZero M]
    (B : (E → ℝ) → E → ℝ) (g : E → ℝ) (pts : Fin KBdy → E) (basis : Fin M → E → ℝ)
    (i : Fin KBdy) (j : Fin M) :
    adaptiveBoundaryWeight B g pts basis * |B (basis j) (pts i)| ≤ 1 := by
  rcases eq_or_lt_of_le (boundaryWeightDenom_nonneg B g pts basis) with h0 | hpos
  · simp [adaptiveBoundaryWeight_def, ← h0]
  · calc adaptiveBoundaryWeight B g pts basis * |B (basis j) (pts i)|
        ≤ adaptiveBoundaryWeight B g pts basis * boundaryWeightDenom B g pts basis :=
          mul_le_mul_of_nonneg_left (abs_op_le_boundaryWeightDenom B g pts basis i j)
            (adaptiveBoundaryWeight_nonneg B g pts basis)
      _ = 1 := adaptiveBoundaryWeight_mul_denom B g pts basis hpos

/-- Scaling any boundary right-hand side magnitude `|g (pts i)|` by `adaptiveBoundaryWeight`
produces a value at most `1`. -/
theorem adaptiveBoundaryWeight_mul_abs_rhs_le_one [NeZero KBdy] [NeZero M]
    (B : (E → ℝ) → E → ℝ) (g : E → ℝ) (pts : Fin KBdy → E) (basis : Fin M → E → ℝ)
    (i : Fin KBdy) :
    adaptiveBoundaryWeight B g pts basis * |g (pts i)| ≤ 1 := by
  rcases eq_or_lt_of_le (boundaryWeightDenom_nonneg B g pts basis) with h0 | hpos
  · simp [adaptiveBoundaryWeight_def, ← h0]
  · calc adaptiveBoundaryWeight B g pts basis * |g (pts i)|
        ≤ adaptiveBoundaryWeight B g pts basis * boundaryWeightDenom B g pts basis :=
          mul_le_mul_of_nonneg_left (abs_rhs_le_boundaryWeightDenom B g pts basis i)
            (adaptiveBoundaryWeight_nonneg B g pts basis)
      _ = 1 := adaptiveBoundaryWeight_mul_denom B g pts basis hpos

end AdaptiveWeights

/-! ### Gaussian-to-Sphere Direction Sampling -/

section GaussianSphere

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- In a nontrivial finite-dimensional real inner product space, a standard Gaussian vector is
almost surely nonzero. -/
theorem stdGaussian_ae_ne_zero [Nontrivial E] :
    ∀ᵐ z ∂(stdGaussian E), z ≠ 0 := by
  rw [ae_iff]
  simp only [ne_eq, Classical.not_not]
  change (stdGaussian E) ({0} : Set E) = 0
  rw [stdGaussian_eq_withDensity_norm E, withDensity_apply _ (measurableSet_singleton 0)]
  have hvol : (volume : Measure E) ({0} : Set E) = 0 := measure_singleton 0
  exact setLIntegral_measure_zero ({0} : Set E) _ hvol

/-- Normalizing a standard Gaussian random vector `Z ~ N(0, I)` via `TauCeti.sphereDirection e`
produces a unit direction distributed according to `uniformSphereMeasure E`
(`\eqref{eq:sample_a}`). -/
theorem hasLaw_sphereDirection_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → E} (hZ : HasLaw Z (stdGaussian E) P) (e : Metric.sphere (0 : E) 1) :
    HasLaw (fun ω ↦ sphereDirection e (Z ω)) (uniformSphereMeasure E) P :=
  hZ.sphereDirection_stdGaussian e

/-- If `Z` has standard Gaussian law on a nontrivial finite-dimensional space `E`, then `Z ω ≠ 0`
almost surely under `P`. -/
theorem ae_ne_zero_of_hasLaw_stdGaussian [Nontrivial E] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → E} (hZ : HasLaw Z (stdGaussian E) P) :
    ∀ᵐ ω ∂P, Z ω ≠ 0 := by
  rw [ae_iff]
  simp only [ne_eq, Classical.not_not]
  change P (Z ⁻¹' ({0} : Set E)) = 0
  rw [← Measure.map_apply_of_aemeasurable hZ.aemeasurable (measurableSet_singleton 0), hZ.map_eq]
  have h0 : ∀ᵐ z ∂(stdGaussian E), z ≠ 0 := stdGaussian_ae_ne_zero (E := E)
  rw [ae_iff] at h0
  simpa using h0

/-- Almost surely under `P`, the normalized direction of a standard Gaussian vector `Z` equals
`‖Z ω‖⁻¹ • Z ω`. -/
theorem ae_coe_sphereDirection_eq_inv_norm_smul [Nontrivial E] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → E} (hZ : HasLaw Z (stdGaussian E) P) (e : Metric.sphere (0 : E) 1) :
    ∀ᵐ ω ∂P, (sphereDirection e (Z ω) : E) = ‖Z ω‖⁻¹ • Z ω := by
  filter_upwards [ae_ne_zero_of_hasLaw_stdGaussian hZ] with ω hω
  exact coe_sphereDirection_of_ne_zero e hω

end GaussianSphere

/-! ### Central Symmetry and Uniform Neuron Distribution -/

section UniformNeuronDensity

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E]

/-- Antipodal reflection `a ↦ -a` on the unit sphere `Metric.sphere (0 : E) 1`. -/
@[expose] def sphereNeg (u : Metric.sphere (0 : E) 1) : Metric.sphere (0 : E) 1 :=
  ⟨-(u : E), by simp⟩

@[simp, grind =]
lemma coe_sphereNeg (u : Metric.sphere (0 : E) 1) :
    (sphereNeg u : E) = -(u : E) :=
  rfl

lemma measurable_sphereNeg [MeasurableSpace E] [BorelSpace E] :
    Measurable (sphereNeg (E := E)) :=
  (continuous_subtype_val.neg.subtype_mk _).measurable

/-- Central symmetry of `uniformSphereMeasure E` under antipodal reflection `u ↦ -u`. -/
theorem uniformSphereMeasure_map_sphereNeg [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    (uniformSphereMeasure E).map sphereNeg = uniformSphereMeasure E := by
  have heq : (sphereNeg : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1) =
      Subtype.map (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) (fun x hx ↦ by simpa using hx) := by
    ext u
    rfl
  rw [heq]
  exact (LinearIsometryEquiv.neg ℝ).map_uniformSphereMeasure

/-- Central symmetry of `uniformMeasure (-1) 1` under negation `r ↦ -r` (`\eqref{unif2}`). -/
theorem uniformMeasure_neg_one_one_map_neg :
    (uniformMeasure (-1) 1).map Neg.neg = uniformMeasure (-1) 1 := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, uniformMeasure_apply, uniformMeasure_apply]
  have hpre : (Neg.neg ⁻¹' s) ∩ Set.Ioc (-1 : ℝ) 1 =
      (Neg.neg ⁻¹' (s ∩ Set.Ioc (-1 : ℝ) 1) \ {-1}) ∪ {1} ∩ (Neg.neg ⁻¹' s) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_sdiff,
      Set.mem_singleton_iff, Set.mem_union]
    constructor
    · rintro ⟨hxs, hx1, hx2⟩
      by_cases hx1' : x = 1
      · right
        exact ⟨hx1', hxs⟩
      · left
        have hxlt : x < 1 := lt_of_le_of_ne hx2 hx1'
        refine ⟨⟨hxs, ?_, ?_⟩, ?_⟩ <;> linarith
    · rintro (⟨⟨hxs, hx1, hx2⟩, hne⟩ | ⟨rfl, hxs⟩)
      · have hxgt : -1 < x := lt_of_le_of_ne (by linarith) (Ne.symm hne)
        refine ⟨hxs, hxgt, ?_⟩
        linarith
      · exact ⟨hxs, by norm_num, le_rfl⟩
  have hvol : (volume : Measure ℝ) ((Neg.neg ⁻¹' s) ∩ Set.Ioc (-1 : ℝ) 1) =
      (volume : Measure ℝ) (s ∩ Set.Ioc (-1 : ℝ) 1) := by
    have hs' : MeasurableSet (s ∩ Set.Ioc (-1 : ℝ) 1) := hs.inter measurableSet_Ioc
    have hdiff : (volume : Measure ℝ) (Neg.neg ⁻¹' (s ∩ Set.Ioc (-1 : ℝ) 1) \ {-1}) =
        (volume : Measure ℝ) (Neg.neg ⁻¹' (s ∩ Set.Ioc (-1 : ℝ) 1)) :=
      measure_sdiff_null (measure_singleton (-1 : ℝ))
    have hsing : (volume : Measure ℝ) ({1} ∩ (Neg.neg ⁻¹' s)) = 0 :=
      measure_mono_null Set.inter_subset_left (measure_singleton (1 : ℝ))
    have hunion : (volume : Measure ℝ)
        ((Neg.neg ⁻¹' (s ∩ Set.Ioc (-1 : ℝ) 1) \ {-1}) ∪ ({1} ∩ (Neg.neg ⁻¹' s))) =
        (volume : Measure ℝ) (Neg.neg ⁻¹' (s ∩ Set.Ioc (-1 : ℝ) 1) \ {-1}) +
          (volume : Measure ℝ) ({1} ∩ (Neg.neg ⁻¹' s)) := by
      refine measure_union ?_ (measurableSet_singleton 1 |>.inter (measurable_neg hs))
      rw [Set.disjoint_left]
      rintro x ⟨⟨_, _, hx2⟩, _⟩ ⟨rfl, _⟩
      linarith
    rw [hpre, hunion, hdiff, hsing, add_zero,
      (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage hs'.nullMeasurableSet]
  rw [hvol]

/-- Central symmetry predicate `P.map (fun ω ↦ sphereNeg (a ω)) = P.map a` for a spherical random
direction `a : Ω → Metric.sphere (0 : E) 1`. -/
def IsCentrallySymmetricSphere [MeasurableSpace E] {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (a : Ω → Metric.sphere (0 : E) 1) : Prop :=
  P.map (fun ω ↦ sphereNeg (a ω)) = P.map a

lemma isCentrallySymmetricSphere_def [MeasurableSpace E] {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (a : Ω → Metric.sphere (0 : E) 1) :
    IsCentrallySymmetricSphere P a ↔ P.map (fun ω ↦ sphereNeg (a ω)) = P.map a :=
  Iff.rfl

/-- Any random direction distributed according to `uniformSphereMeasure E` is centrally
symmetric. -/
theorem isCentrallySymmetricSphere_of_hasLaw_uniformSphere [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {a : Ω → Metric.sphere (0 : E) 1}
    (ha : HasLaw a (uniformSphereMeasure E) P) :
    IsCentrallySymmetricSphere P a := by
  rw [isCentrallySymmetricSphere_def]
  change Measure.map (sphereNeg ∘ a) P = Measure.map a P
  rw [← AEMeasurable.map_map_of_aemeasurable measurable_sphereNeg.aemeasurable ha.aemeasurable,
    ha.map_eq, uniformSphereMeasure_map_sphereNeg]

section InnerProd

variable [InnerProductSpace ℝ E]

private lemma hyperplaneDist_lt_iff_mem_Ioo (u : Metric.sphere (0 : E) 1) (r τ : ℝ) (y : E) :
    hyperplaneDist u r y < τ ↔
      r ∈ Set.Ioo (⟪(u : E), y⟫_ℝ - τ) (⟪(u : E), y⟫_ℝ + τ) := by
  rw [hyperplaneDist_eq_abs_inner_sub, abs_sub_lt_iff, Set.mem_Ioo]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

private lemma inner_sphere_bounds (u : Metric.sphere (0 : E) 1) {y : E} {τ : ℝ}
    (hy : ‖y‖ ≤ 1 - τ) :
    -(1 - τ) ≤ ⟪(u : E), y⟫_ℝ ∧ ⟪(u : E), y⟫_ℝ ≤ 1 - τ := by
  have habs : |⟪(u : E), y⟫_ℝ| ≤ 1 - τ := by
    calc |⟪(u : E), y⟫_ℝ|
        ≤ ‖(u : E)‖ * ‖y‖ := abs_real_inner_le_norm (u : E) y
      _ = 1 * ‖y‖ := by rw [norm_eq_of_mem_sphere u]
      _ = ‖y‖ := one_mul _
      _ ≤ 1 - τ := hy
  exact abs_le.mp habs

private lemma uniformMeasure_neg_one_one_Ioo_of_bounds {c τ : ℝ}
    (hc1 : -(1 - τ) ≤ c) (hc2 : c ≤ 1 - τ) :
    uniformMeasure (-1) 1 (Set.Ioo (c - τ) (c + τ)) = ENNReal.ofReal τ := by
  rw [uniformMeasure_apply]
  have hsub : Set.Ioo (c - τ) (c + τ) ⊆ Set.Ioc (-1 : ℝ) 1 := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
  have hlen : (c + τ) - (c - τ) = 2 * τ := by ring
  have htwo : (1 : ℝ) - (-1) = 2 := by norm_num
  rw [hlen, htwo, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  congr 1
  ring

private lemma uniformMeasure_zero_one_Ioo_add_neg_of_bounds {c τ : ℝ}
    (hc1 : -(1 - τ) ≤ c) (hc2 : c ≤ 1 - τ) :
    uniformMeasure 0 1 (Set.Ioo (c - τ) (c + τ)) +
      uniformMeasure 0 1 (Set.Ioo (-c - τ) (-c + τ)) = ENNReal.ofReal (2 * τ) := by
  rw [uniformMeasure_apply, uniformMeasure_apply]
  have hone : (ENNReal.ofReal ((1 : ℝ) - 0))⁻¹ = 1 := by norm_num
  rw [hone, one_mul, one_mul]
  let A : Set ℝ := Set.Ioo (c - τ) (c + τ) ∩ Set.Ico (-1 : ℝ) 0
  let B : Set ℝ := Set.Ioo (c - τ) (c + τ) ∩ Set.Ioc (0 : ℝ) 1
  have hneg : Set.Ioo (-c - τ) (-c + τ) ∩ Set.Ioc (0 : ℝ) 1 = Neg.neg ⁻¹' A := by
    ext x
    simp only [A, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc, Set.mem_Ico, Set.mem_preimage]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro x ⟨_, _, hx0⟩ ⟨_, hx0', _⟩
    linarith
  have hAB_union : A ∪ B = Set.Ioo (c - τ) (c + τ) \ {0} := by
    ext x
    simp only [A, B, Set.mem_union, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ico, Set.mem_Ioc,
      Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨h1, _, hx0⟩ | ⟨h1, hx0, _⟩)
      · exact ⟨h1, hx0.ne⟩
      · exact ⟨h1, hx0.ne'⟩
    · rintro ⟨⟨h1, h2⟩, hx0⟩
      rcases lt_or_gt_of_ne hx0 with hlt | hgt
      · left
        exact ⟨⟨h1, h2⟩, by linarith, hlt⟩
      · right
        exact ⟨⟨h1, h2⟩, hgt, by linarith⟩
  have hA_meas : MeasurableSet A := measurableSet_Ioo.inter measurableSet_Ico
  have hB_meas : MeasurableSet B := measurableSet_Ioo.inter measurableSet_Ioc
  rw [hneg, (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
    hA_meas.nullMeasurableSet, add_comm, ← measure_union hAB_disj hB_meas, hAB_union,
    measure_sdiff_null (measure_singleton (0 : ℝ)), Real.volume_Ioo]
  congr 1
  ring

private lemma indicator_hyperplaneDist_eq {Ω : Type*} (a : Ω → Metric.sphere (0 : E) 1)
    (r : Ω → ℝ) (τ : ℝ) (y : E) :
    (fun ω ↦ if hyperplaneDist (a ω) (r ω) y < τ then (1 : ℝ) else 0) =
      fun ω ↦ ({p : Metric.sphere (0 : E) 1 × ℝ | hyperplaneDist p.1 p.2 y < τ}).indicator
        (fun _ ↦ (1 : ℝ)) (a ω, r ω) := by
  ext ω
  split_ifs with hω
  · have hmem : (a ω, r ω) ∈
        {p : Metric.sphere (0 : E) 1 × ℝ | hyperplaneDist p.1 p.2 y < τ} := hω
    exact (Set.indicator_of_mem hmem (fun _ ↦ (1 : ℝ))).symm
  · have hnmem : (a ω, r ω) ∉
        {p : Metric.sphere (0 : E) 1 × ℝ | hyperplaneDist p.1 p.2 y < τ} := hω
    exact (Set.indicator_of_notMem hnmem (fun _ ↦ (1 : ℝ))).symm

section MeasurableSphere

variable [MeasurableSpace E] [BorelSpace E]

private lemma measurableSet_hyperplaneDist_lt (τ : ℝ) (y : E) :
    MeasurableSet {p : Metric.sphere (0 : E) 1 × ℝ | hyperplaneDist p.1 p.2 y < τ} := by
  have hcont : Continuous fun p : Metric.sphere (0 : E) 1 × ℝ ↦ hyperplaneDist p.1 p.2 y := by
    simp_rw [hyperplaneDist_eq_abs_inner_sub]
    fun_prop
  exact isOpen_lt hcont continuous_const |>.measurableSet

private lemma integrable_indicator_hyperplaneDist {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : Ω → Metric.sphere (0 : E) 1} {r : Ω → ℝ}
    (ha : AEMeasurable a P) (hr : AEMeasurable r P) (τ : ℝ) (y : E) :
    Integrable (fun ω ↦ if hyperplaneDist (a ω) (r ω) y < τ then (1 : ℝ) else 0) P := by
  let S : Set (Metric.sphere (0 : E) 1 × ℝ) :=
    {p : Metric.sphere (0 : E) 1 × ℝ | hyperplaneDist p.1 p.2 y < τ}
  have hS : MeasurableSet S := measurableSet_hyperplaneDist_lt τ y
  let g := (ha.prodMk hr).mk (fun ω ↦ (a ω, r ω))
  have hg_meas : Measurable g := (ha.prodMk hr).measurable_mk
  have hg_ae : (fun ω ↦ (a ω, r ω)) =ᵐ[P] g := (ha.prodMk hr).ae_eq_mk
  have hint_g : Integrable (fun ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (g ω)) P :=
    (integrable_const (1 : ℝ)).indicator (hS.preimage hg_meas)
  rw [indicator_hyperplaneDist_eq a r τ y]
  refine hint_g.congr ?_
  filter_upwards [hg_ae] with ω hω
  rw [hω]

private lemma integrable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hrest : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
      integrable_finset_sum_real s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add (hf a (Finset.mem_insert_self a s)) hrest,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_indicator_hyperplaneDist_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Ω → Metric.sphere (0 : E) 1} {r : Ω → ℝ}
    (ha : AEMeasurable a P) (hr : AEMeasurable r P) (hindep : IndepFun a r P) (τ : ℝ) (y : E) :
    ∫ ω, (if hyperplaneDist (a ω) (r ω) y < τ then (1 : ℝ) else 0) ∂P =
      ((P.map a).prod (P.map r)).real
        {p : Metric.sphere (0 : E) 1 × ℝ | hyperplaneDist p.1 p.2 y < τ} := by
  let S : Set (Metric.sphere (0 : E) 1 × ℝ) :=
    {p : Metric.sphere (0 : E) 1 × ℝ | hyperplaneDist p.1 p.2 y < τ}
  have hS : MeasurableSet S := measurableSet_hyperplaneDist_lt τ y
  have hprod : P.map (fun ω ↦ (a ω, r ω)) = (P.map a).prod (P.map r) :=
    (indepFun_iff_map_prod_eq_prod_map_map ha hr).mp hindep
  rw [indicator_hyperplaneDist_eq a r τ y, ← integral_map (ha.prodMk hr)
    (stronglyMeasurable_const.indicator hS).aestronglyMeasurable, hprod,
    integral_indicator_const (1 : ℝ) hS, smul_eq_mul, mul_one]

/-- Single-neuron hitting probability under centrally symmetric direction `a` and
`r ~ uniformMeasure 0 1`. -/
theorem integral_indicator_hyperplaneDist_of_uniform_unit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Ω → Metric.sphere (0 : E) 1} {r : Ω → ℝ}
    (ha : AEMeasurable a P) (hsym : IsCentrallySymmetricSphere P a)
    (hr : HasLaw r (uniformMeasure 0 1) P) (hindep : IndepFun a r P)
    {τ : ℝ} (hτ : 0 ≤ τ) {y : E} (hy : ‖y‖ ≤ 1 - τ) :
    ∫ ω, (if hyperplaneDist (a ω) (r ω) y < τ then (1 : ℝ) else 0) ∂P = τ := by
  let S : Set (Metric.sphere (0 : E) 1 × ℝ) :=
    {p : Metric.sphere (0 : E) 1 × ℝ | hyperplaneDist p.1 p.2 y < τ}
  have hS : MeasurableSet S := measurableSet_hyperplaneDist_lt τ y
  have : IsProbabilityMeasure (P.map a) :=
    (Measure.isProbabilityMeasure_map_iff ha).mpr inferInstance
  rw [integral_indicator_hyperplaneDist_eq ha hr.aemeasurable hindep τ y, hr.map_eq,
    Measure.real, Measure.prod_apply hS]
  let f : Metric.sphere (0 : E) 1 → ℝ≥0∞ := fun u ↦ (uniformMeasure 0 1) (Prod.mk u ⁻¹' S)
  have hf : Measurable f := _root_.measurable_measure_prodMk_left hS
  have hsym_map : (P.map a).map sphereNeg = P.map a := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_sphereNeg.aemeasurable ha]
    exact hsym
  have hlint_sym : ∫⁻ u, f u ∂(P.map a) = ∫⁻ u, f (sphereNeg u) ∂(P.map a) := by
    conv_lhs => rw [← hsym_map]
    exact lintegral_map hf measurable_sphereNeg
  have hpoint : ∀ u : Metric.sphere (0 : E) 1,
      f u + f (sphereNeg u) = ENNReal.ofReal (2 * τ) := by
    intro u
    have hpre1 : Prod.mk u ⁻¹' S = Set.Ioo (⟪(u : E), y⟫_ℝ - τ) (⟪(u : E), y⟫_ℝ + τ) := by
      ext t
      exact hyperplaneDist_lt_iff_mem_Ioo u t τ y
    have hpre2 : Prod.mk (sphereNeg u) ⁻¹' S =
        Set.Ioo (-⟪(u : E), y⟫_ℝ - τ) (-⟪(u : E), y⟫_ℝ + τ) := by
      ext t
      change hyperplaneDist (sphereNeg u) t y < τ ↔ _
      rw [hyperplaneDist_lt_iff_mem_Ioo, coe_sphereNeg, inner_neg_left]
    obtain ⟨hc1, hc2⟩ := inner_sphere_bounds u hy
    dsimp only [f]
    rw [hpre1, hpre2]
    exact uniformMeasure_zero_one_Ioo_add_neg_of_bounds hc1 hc2
  have hsum : (∫⁻ u, f u ∂(P.map a)) + (∫⁻ u, f u ∂(P.map a)) = ENNReal.ofReal (2 * τ) := by
    conv_rhs =>
      rw [← mul_one (ENNReal.ofReal (2 * τ)), ← measure_univ (μ := P.map a),
        ← lintegral_const (ENNReal.ofReal (2 * τ))]
    conv_lhs => arg 2; rw [hlint_sym]
    rw [← lintegral_add_left hf]
    exact lintegral_congr hpoint
  rw [← two_mul] at hsum
  have hhalf : ∫⁻ u, f u ∂(P.map a) = ENNReal.ofReal τ := by
    have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal τ = ENNReal.ofReal (2 * τ) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    rw [← h2] at hsum
    exact (ENNReal.mul_right_inj (by norm_num) ENNReal.ofNat_ne_top).mp hsum
  rw [hhalf, ENNReal.toReal_ofReal hτ]

/-- Single-neuron hitting probability under symmetric offset `r ~ uniformMeasure (-1) 1` and
arbitrary measurable direction `a` (`\eqref{unif2}`). -/
theorem integral_indicator_hyperplaneDist_of_uniform_symm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Ω → Metric.sphere (0 : E) 1} {r : Ω → ℝ}
    (ha : AEMeasurable a P) (hr : HasLaw r (uniformMeasure (-1) 1) P) (hindep : IndepFun a r P)
    {τ : ℝ} (hτ : 0 ≤ τ) {y : E} (hy : ‖y‖ ≤ 1 - τ) :
    ∫ ω, (if hyperplaneDist (a ω) (r ω) y < τ then (1 : ℝ) else 0) ∂P = τ := by
  let S : Set (Metric.sphere (0 : E) 1 × ℝ) :=
    {p : Metric.sphere (0 : E) 1 × ℝ | hyperplaneDist p.1 p.2 y < τ}
  have hS : MeasurableSet S := measurableSet_hyperplaneDist_lt τ y
  have : IsProbabilityMeasure (P.map a) :=
    (Measure.isProbabilityMeasure_map_iff ha).mpr inferInstance
  rw [integral_indicator_hyperplaneDist_eq ha hr.aemeasurable hindep τ y, hr.map_eq,
    Measure.real, Measure.prod_apply hS]
  have hpoint : ∀ u : Metric.sphere (0 : E) 1,
      (uniformMeasure (-1) 1) (Prod.mk u ⁻¹' S) = ENNReal.ofReal τ := by
    intro u
    have hpre : Prod.mk u ⁻¹' S = Set.Ioo (⟪(u : E), y⟫_ℝ - τ) (⟪(u : E), y⟫_ℝ + τ) := by
      ext t
      exact hyperplaneDist_lt_iff_mem_Ioo u t τ y
    obtain ⟨hc1, hc2⟩ := inner_sphere_bounds u hy
    rw [hpre]
    exact uniformMeasure_neg_one_one_Ioo_of_bounds hc1 hc2
  rw [lintegral_congr hpoint, lintegral_const, measure_univ, mul_one, ENNReal.toReal_ofReal hτ]

/-- **Theorem 1 (`thm:uniform_neuron`)**: For `1 ≤ M` (`[NeZero M]`), centrally symmetric unit
directions `a_m` and independent uniform offsets `r_m ~ U[0, 1]`, the expected empirical neuron
density `E[D_M(y)]` equals `τ` at every `y` with `‖y‖ ≤ 1 - τ`. -/
theorem integral_neuronDensity_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    {a : Fin M → Ω → Metric.sphere (0 : E) 1} {r : Fin M → Ω → ℝ}
    (ha : ∀ m : Fin M, AEMeasurable (a m) P)
    (hsym : ∀ m : Fin M, IsCentrallySymmetricSphere P (a m))
    (hr : ∀ m : Fin M, HasLaw (r m) (uniformMeasure 0 1) P)
    (hindep : ∀ m : Fin M, IndepFun (a m) (r m) P)
    {τ : ℝ} (hτ : 0 ≤ τ) {y : E} (hy : ‖y‖ ≤ 1 - τ) :
    ∫ ω, neuronDensity M (fun m ↦ a m ω) (fun m ↦ r m ω) τ y ∂P = τ := by
  simp_rw [neuronDensity_def]
  rw [integral_const_mul, integral_finset_sum_real _ _ fun m _ ↦
    integrable_indicator_hyperplaneDist (ha m) (hr m).aemeasurable τ y]
  have hsum : (∑ m : Fin M,
      ∫ ω, (if hyperplaneDist (a m ω) (r m ω) y < τ then (1 : ℝ) else 0) ∂P) = (M : ℝ) * τ := by
    simp_rw [fun m ↦ integral_indicator_hyperplaneDist_of_uniform_unit (ha m) (hsym m) (hr m)
      (hindep m) hτ hy]
    simp
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [hsum, one_div, inv_mul_cancel_left₀ hM]

/-- **Theorem 1 (`thm:uniform_neuron`) for sphere-uniform directions**: When each `a_m` is
uniformly distributed on `Metric.sphere (0 : E) 1` and independent of `r_m ~ U[0, 1]`,
`∫ ω, neuronDensity M ... ∂P = τ` for `‖y‖ ≤ 1 - τ`. -/
theorem integral_neuronDensity_eq_of_uniformSphere [FiniteDimensional ℝ E] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} [NeZero M] {a : Fin M → Ω → Metric.sphere (0 : E) 1} {r : Fin M → Ω → ℝ}
    (ha : ∀ m : Fin M, HasLaw (a m) (uniformSphereMeasure E) P)
    (hr : ∀ m : Fin M, HasLaw (r m) (uniformMeasure 0 1) P)
    (hindep : ∀ m : Fin M, IndepFun (a m) (r m) P)
    {τ : ℝ} (hτ : 0 ≤ τ) {y : E} (hy : ‖y‖ ≤ 1 - τ) :
    ∫ ω, neuronDensity M (fun m ↦ a m ω) (fun m ↦ r m ω) τ y ∂P = τ :=
  integral_neuronDensity_eq (fun m ↦ (ha m).aemeasurable)
    (fun m ↦ isCentrallySymmetricSphere_of_hasLaw_uniformSphere (ha m)) hr hindep hτ hy

/-- **Ball `B_R(x_c)` extension of Theorem 1**: For `0 < R`, `0 ≤ τ`, and
`‖y - center‖ ≤ R * (1 - τ)`, the expected centered neuron density `E[D_M^{(R)}(y)]` equals `τ`. -/
theorem integral_centeredNeuronDensity_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : ℕ} [NeZero M] {center : E} {R : ℝ} (hR : 0 < R)
    {a : Fin M → Ω → Metric.sphere (0 : E) 1} {r : Fin M → Ω → ℝ}
    (ha : ∀ m : Fin M, AEMeasurable (a m) P)
    (hsym : ∀ m : Fin M, IsCentrallySymmetricSphere P (a m))
    (hr : ∀ m : Fin M, HasLaw (r m) (uniformMeasure 0 1) P)
    (hindep : ∀ m : Fin M, IndepFun (a m) (r m) P)
    {τ : ℝ} (hτ : 0 ≤ τ) {y : E} (hy : ‖y - center‖ ≤ R * (1 - τ)) :
    ∫ ω, centeredNeuronDensity M center R (fun m ↦ a m ω) (fun m ↦ r m ω) τ y ∂P = τ := by
  simp_rw [centeredNeuronDensity_eq_neuronDensity hR]
  have hy' : ‖R⁻¹ • (y - center)‖ ≤ 1 - τ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_le_iff₀ hR]
    exact hy
  exact integral_neuronDensity_eq ha hsym hr hindep hτ hy'

/-- **Remark `\eqref{unif2}`**: When each offset `r_m` is uniformly distributed on `[-1, 1]` and
independent of `a_m`, `E[D_M(y)] = τ` holds for all `‖y‖ ≤ 1 - τ` without requiring central
symmetry or uniformity of the directions `a_m`. -/
theorem integral_neuronDensity_eq_of_uniform_symm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    {a : Fin M → Ω → Metric.sphere (0 : E) 1} {r : Fin M → Ω → ℝ}
    (ha : ∀ m : Fin M, AEMeasurable (a m) P)
    (hr : ∀ m : Fin M, HasLaw (r m) (uniformMeasure (-1) 1) P)
    (hindep : ∀ m : Fin M, IndepFun (a m) (r m) P)
    {τ : ℝ} (hτ : 0 ≤ τ) {y : E} (hy : ‖y‖ ≤ 1 - τ) :
    ∫ ω, neuronDensity M (fun m ↦ a m ω) (fun m ↦ r m ω) τ y ∂P = τ := by
  simp_rw [neuronDensity_def]
  rw [integral_const_mul, integral_finset_sum_real _ _ fun m _ ↦
    integrable_indicator_hyperplaneDist (ha m) (hr m).aemeasurable τ y]
  have hsum : (∑ m : Fin M,
      ∫ ω, (if hyperplaneDist (a m ω) (r m ω) y < τ then (1 : ℝ) else 0) ∂P) = (M : ℝ) * τ := by
    simp_rw [fun m ↦ integral_indicator_hyperplaneDist_of_uniform_symm (ha m) (hr m)
      (hindep m) hτ hy]
    simp
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [hsum, one_div, inv_mul_cancel_left₀ hM]

/-- **Ball `B_R(x_c)` extension of Remark `\eqref{unif2}`**: When each `r_m ~ U[-1, 1]` is
independent of `a_m`, `E[D_M^{(R)}(y)] = τ` holds for all `‖y - center‖ ≤ R * (1 - τ)`. -/
theorem integral_centeredNeuronDensity_eq_of_uniform_symm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : ℕ} [NeZero M] {center : E} {R : ℝ} (hR : 0 < R)
    {a : Fin M → Ω → Metric.sphere (0 : E) 1} {r : Fin M → Ω → ℝ}
    (ha : ∀ m : Fin M, AEMeasurable (a m) P)
    (hr : ∀ m : Fin M, HasLaw (r m) (uniformMeasure (-1) 1) P)
    (hindep : ∀ m : Fin M, IndepFun (a m) (r m) P)
    {τ : ℝ} (hτ : 0 ≤ τ) {y : E} (hy : ‖y - center‖ ≤ R * (1 - τ)) :
    ∫ ω, centeredNeuronDensity M center R (fun m ↦ a m ω) (fun m ↦ r m ω) τ y ∂P = τ := by
  simp_rw [centeredNeuronDensity_eq_neuronDensity hR]
  have hy' : ‖R⁻¹ • (y - center)‖ ≤ 1 - τ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_le_iff₀ hR]
    exact hy
  exact integral_neuronDensity_eq_of_uniform_symm ha hr hindep hτ hy'

end MeasurableSphere

end InnerProd

end UniformNeuronDensity

end

end Papers.arxiv_2604_03020
