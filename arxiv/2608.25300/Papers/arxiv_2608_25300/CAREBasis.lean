module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingcheng Hu, Zhaoxiang Li,
   "CARE-SAV: A Conditioning-Aware Random-Feature Framework for Energy-Stable Simulation of
   Gradient Flows", arXiv:2608.25300 (v1), https://arxiv.org/abs/2608.25300v1. Original paper
   Copyright © 2026 Bingcheng Hu, Zhaoxiang Li, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25300.RankRevealingQR

/-!
# Quadrature Inner-Product Geometry and Conditioning-Aware CARE Basis Construction

This module formalizes positive spatial quadrature rules, discrete $L^2$ inner products and
seminorms, candidate feature and operator-evaluation matrices, and the discrete $Q$-orthonormal
CARE basis construction $\Psi = \Phi \mathsf{T}$ with $\mathsf{T} = \mathsf{P}_K
\mathsf{R}_K^{-1}$ and identity discrete mass matrix $\Psi^{\mathsf{T}} W \Psi = I_K$.

## Main declarations

- `QuadratureRule`, `quadInner`, `quadNorm`, `weightedEvalVec`, `weightMatrix`,
  `sqrtWeightMatrix`, `featureMatrix`, `weightedFeatureMatrix`, `opFeatureMatrix`: positive
  spatial quadrature rules, discrete $L^2$ inner products and seminorms, Euclidean
  weighted-evaluation isometry, weight matrices, and candidate feature and operator-evaluation
  matrices.
- `careTransform`, `careBasisMatrix`, `careBasisFun`, `careSpace`, `careMassMatrix`,
  `sqrtWeightMatrix_mul_careBasisMatrix`, `careMassMatrix_eq_one`, `quadInner_careBasisFun_eq_ite`,
  `linearIndependent_careBasisFun`, `careSpace_le_rfSpan`: CARE transformation, basis functions,
  trial space $V_K^{\mathrm{CARE}} \subseteq V_M^{\mathrm{RF}}$, exact identity mass matrix, and
  linear independence.

## Source correspondence

- `CARE-SAV0824.tex` (`arXiv:2608.25300v1`):
  - Section 3.1--3.2 (quadrature inner product, feature matrices, and CARE basis construction,
    Eq. (3.6), lines 331--364): `QuadratureRule`, `quadInner`, `quadNorm`, `weightedEvalVec`,
    `weightMatrix`, `sqrtWeightMatrix`, `featureMatrix`, `weightedFeatureMatrix`,
    `opFeatureMatrix`, `careTransform`, `careBasisMatrix`, `careBasisFun`, `careSpace`,
    `careMassMatrix`, `sqrtWeightMatrix_mul_careBasisMatrix`, `careMassMatrix_eq_one`,
    `quadInner_careBasisFun_eq_ite`, `linearIndependent_careBasisFun`, `careSpace_le_rfSpan`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2608_25300

/-! ### 1. Quadrature rules, discrete $L^2$ geometry, and weighted feature matrices -/

/-- A positive $N$-point spatial quadrature rule $\{\boldsymbol{x}_q, w_q\}_{q=1}^N$ on a spatial
domain `X` with strictly positive quadrature weights $w_q > 0$. -/
@[ext]
structure QuadratureRule (X : Type*) (N : ℕ) where
  /-- Spatial quadrature nodes $\boldsymbol{x}_q \in X$. -/
  nodes : Fin N → X
  /-- Quadrature weights $w_q \in \mathbb{R}$. -/
  weights : Fin N → ℝ
  /-- Strict positivity of every quadrature weight $w_q > 0$. -/
  weights_pos : ∀ q : Fin N, 0 < weights q

section QuadratureGeometry
variable {X : Type*} {N M : ℕ}

/-- Every weight of `Q : QuadratureRule X N` is nonnegative. -/
theorem QuadratureRule.weights_nonneg (Q : QuadratureRule X N) (q : Fin N) :
    0 ≤ Q.weights q :=
  (Q.weights_pos q).le

/-- Every weight of `Q : QuadratureRule X N` is nonzero. -/
theorem QuadratureRule.weights_ne_zero (Q : QuadratureRule X N) (q : Fin N) :
    Q.weights q ≠ 0 :=
  (Q.weights_pos q).ne'

/-- Discrete quadrature inner product
$(u, v)_Q = \sum_{q=1}^N w_q u(\boldsymbol{x}_q) v(\boldsymbol{x}_q)$. -/
def quadInner (Q : QuadratureRule X N) (u v : X → ℝ) : ℝ :=
  ∑ q : Fin N, Q.weights q * u (Q.nodes q) * v (Q.nodes q)

/-- Definitional formula for `quadInner`. -/
theorem quadInner_def (Q : QuadratureRule X N) (u v : X → ℝ) :
    quadInner Q u v = ∑ q : Fin N, Q.weights q * u (Q.nodes q) * v (Q.nodes q) := rfl

/-- Discrete quadrature seminorm $\|u\|_{Q,N} = \sqrt{(u, u)_Q}$. -/
noncomputable def quadNorm (Q : QuadratureRule X N) (u : X → ℝ) : ℝ :=
  Real.sqrt (quadInner Q u u)

/-- Definitional formula for `quadNorm`. -/
theorem quadNorm_def (Q : QuadratureRule X N) (u : X → ℝ) :
    quadNorm Q u = Real.sqrt (quadInner Q u u) := rfl

/-- Weighted nodal evaluation vector
$(W^{1/2} u_{\mathrm{nodal}})_q = \sqrt{w_q}\,u(\boldsymbol{x}_q)$ in `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def weightedEvalVec (Q : QuadratureRule X N) (u : X → ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun q ↦ Real.sqrt (Q.weights q) * u (Q.nodes q)

/-- Definitional formula for `weightedEvalVec`. -/
theorem weightedEvalVec_def (Q : QuadratureRule X N) (u : X → ℝ) :
    weightedEvalVec Q u = WithLp.toLp 2 fun q ↦ Real.sqrt (Q.weights q) * u (Q.nodes q) := rfl

@[simp, grind =]
theorem weightedEvalVec_apply (Q : QuadratureRule X N) (u : X → ℝ) (q : Fin N) :
    (weightedEvalVec Q u).ofLp q = Real.sqrt (Q.weights q) * u (Q.nodes q) := rfl

@[simp, grind =]
theorem weightedEvalVec_zero (Q : QuadratureRule X N) :
    weightedEvalVec Q (0 : X → ℝ) = 0 := by
  ext q; simp

@[simp, grind =]
theorem weightedEvalVec_add (Q : QuadratureRule X N) (u v : X → ℝ) :
    weightedEvalVec Q (u + v) = weightedEvalVec Q u + weightedEvalVec Q v := by
  ext q; simp [mul_add]

@[simp, grind =]
theorem weightedEvalVec_sub (Q : QuadratureRule X N) (u v : X → ℝ) :
    weightedEvalVec Q (u - v) = weightedEvalVec Q u - weightedEvalVec Q v := by
  ext q; simp [mul_sub]

@[simp, grind =]
theorem weightedEvalVec_neg (Q : QuadratureRule X N) (u : X → ℝ) :
    weightedEvalVec Q (-u) = -weightedEvalVec Q u := by
  ext q; simp

@[simp, grind =]
theorem weightedEvalVec_smul (Q : QuadratureRule X N) (c : ℝ) (u : X → ℝ) :
    weightedEvalVec Q (c • u) = c • weightedEvalVec Q u := by
  ext q; simp [mul_left_comm]

theorem weightedEvalVec_sum {ι : Type*} (s : Finset ι) (Q : QuadratureRule X N)
    (f : ι → X → ℝ) :
    weightedEvalVec Q (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, weightedEvalVec Q (f i) := by
  ext q; simp [Finset.mul_sum]

/-- The Euclidean inner product of `weightedEvalVec Q u` and `weightedEvalVec Q v` equals
`quadInner Q u v`. -/
@[simp, grind =]
theorem inner_weightedEvalVec (Q : QuadratureRule X N) (u v : X → ℝ) :
    ⟪weightedEvalVec Q u, weightedEvalVec Q v⟫_ℝ = quadInner Q u v := by
  rw [PiLp.inner_apply, quadInner_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [weightedEvalVec_apply, RCLike.inner_apply, conj_trivial]
  calc
    Real.sqrt (Q.weights q) * v (Q.nodes q) * (Real.sqrt (Q.weights q) * u (Q.nodes q))
      = (Real.sqrt (Q.weights q) * Real.sqrt (Q.weights q)) * u (Q.nodes q) * v (Q.nodes q) := by
        ring
    _ = Q.weights q * u (Q.nodes q) * v (Q.nodes q) := by
        rw [Real.mul_self_sqrt (Q.weights_nonneg q)]

/-- The Euclidean norm of `weightedEvalVec Q u` equals `quadNorm Q u`. -/
@[simp, grind =]
theorem norm_weightedEvalVec (Q : QuadratureRule X N) (u : X → ℝ) :
    ‖weightedEvalVec Q u‖ = quadNorm Q u := by
  rw [norm_eq_sqrt_real_inner, inner_weightedEvalVec, quadNorm_def]

/-- Symmetry of `quadInner`. -/
theorem quadInner_comm (Q : QuadratureRule X N) (u v : X → ℝ) :
    quadInner Q u v = quadInner Q v u := by
  rw [← inner_weightedEvalVec, real_inner_comm, inner_weightedEvalVec]

@[simp, grind =]
theorem quadInner_zero_left (Q : QuadratureRule X N) (v : X → ℝ) :
    quadInner Q 0 v = 0 := by
  rw [← inner_weightedEvalVec, weightedEvalVec_zero, inner_zero_left]

@[simp, grind =]
theorem quadInner_zero_right (Q : QuadratureRule X N) (u : X → ℝ) :
    quadInner Q u 0 = 0 := by
  rw [← inner_weightedEvalVec, weightedEvalVec_zero, inner_zero_right]

theorem quadInner_add_left (Q : QuadratureRule X N) (u₁ u₂ v : X → ℝ) :
    quadInner Q (u₁ + u₂) v = quadInner Q u₁ v + quadInner Q u₂ v := by
  rw [← inner_weightedEvalVec, weightedEvalVec_add, inner_add_left,
    inner_weightedEvalVec, inner_weightedEvalVec]

theorem quadInner_add_right (Q : QuadratureRule X N) (u v₁ v₂ : X → ℝ) :
    quadInner Q u (v₁ + v₂) = quadInner Q u v₁ + quadInner Q u v₂ := by
  rw [← inner_weightedEvalVec, weightedEvalVec_add, inner_add_right,
    inner_weightedEvalVec, inner_weightedEvalVec]

theorem quadInner_sub_left (Q : QuadratureRule X N) (u₁ u₂ v : X → ℝ) :
    quadInner Q (u₁ - u₂) v = quadInner Q u₁ v - quadInner Q u₂ v := by
  rw [← inner_weightedEvalVec, weightedEvalVec_sub, inner_sub_left,
    inner_weightedEvalVec, inner_weightedEvalVec]

theorem quadInner_sub_right (Q : QuadratureRule X N) (u v₁ v₂ : X → ℝ) :
    quadInner Q u (v₁ - v₂) = quadInner Q u v₁ - quadInner Q u v₂ := by
  rw [← inner_weightedEvalVec, weightedEvalVec_sub, inner_sub_right,
    inner_weightedEvalVec, inner_weightedEvalVec]

@[simp, grind =]
theorem quadInner_neg_left (Q : QuadratureRule X N) (u v : X → ℝ) :
    quadInner Q (-u) v = -quadInner Q u v := by
  rw [← inner_weightedEvalVec, weightedEvalVec_neg, inner_neg_left, inner_weightedEvalVec]

@[simp, grind =]
theorem quadInner_neg_right (Q : QuadratureRule X N) (u v : X → ℝ) :
    quadInner Q u (-v) = -quadInner Q u v := by
  rw [← inner_weightedEvalVec, weightedEvalVec_neg, inner_neg_right, inner_weightedEvalVec]

theorem quadInner_smul_left (Q : QuadratureRule X N) (c : ℝ) (u v : X → ℝ) :
    quadInner Q (c • u) v = c * quadInner Q u v := by
  rw [← inner_weightedEvalVec, weightedEvalVec_smul, real_inner_smul_left, inner_weightedEvalVec]

theorem quadInner_smul_right (Q : QuadratureRule X N) (c : ℝ) (u v : X → ℝ) :
    quadInner Q u (c • v) = c * quadInner Q u v := by
  rw [← inner_weightedEvalVec, weightedEvalVec_smul, real_inner_smul_right, inner_weightedEvalVec]

theorem quadInner_sum_left {ι : Type*} (s : Finset ι) (Q : QuadratureRule X N)
    (f : ι → X → ℝ) (v : X → ℝ) :
    quadInner Q (fun x ↦ ∑ i ∈ s, f i x) v = ∑ i ∈ s, quadInner Q (f i) v := by
  rw [← inner_weightedEvalVec, weightedEvalVec_sum, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ inner_weightedEvalVec Q (f i) v

theorem quadInner_sum_right {ι : Type*} (s : Finset ι) (Q : QuadratureRule X N)
    (u : X → ℝ) (g : ι → X → ℝ) :
    quadInner Q u (fun x ↦ ∑ i ∈ s, g i x) = ∑ i ∈ s, quadInner Q u (g i) := by
  rw [← inner_weightedEvalVec, weightedEvalVec_sum, inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ inner_weightedEvalVec Q u (g i)

/-- Nonnegativity of `quadInner Q u u`. -/
theorem quadInner_self_nonneg (Q : QuadratureRule X N) (u : X → ℝ) :
    0 ≤ quadInner Q u u := by
  rw [← inner_weightedEvalVec]; exact real_inner_self_nonneg

/-- Nonnegativity of `quadNorm Q u`. -/
theorem quadNorm_nonneg (Q : QuadratureRule X N) (u : X → ℝ) :
    0 ≤ quadNorm Q u := by
  rw [← norm_weightedEvalVec]; exact norm_nonneg _

@[simp, grind =]
theorem quadNorm_zero (Q : QuadratureRule X N) :
    quadNorm Q (0 : X → ℝ) = 0 := by
  rw [← norm_weightedEvalVec, weightedEvalVec_zero, norm_zero]

@[simp, grind =]
theorem quadNorm_neg (Q : QuadratureRule X N) (u : X → ℝ) :
    quadNorm Q (-u) = quadNorm Q u := by
  rw [← norm_weightedEvalVec, weightedEvalVec_neg, norm_neg, norm_weightedEvalVec]

theorem quadNorm_smul (Q : QuadratureRule X N) (c : ℝ) (u : X → ℝ) :
    quadNorm Q (c • u) = |c| * quadNorm Q u := by
  rw [← norm_weightedEvalVec, weightedEvalVec_smul, norm_smul, Real.norm_eq_abs,
    norm_weightedEvalVec]

/-- Squaring `quadNorm Q u` recovers `quadInner Q u u`. -/
@[simp, grind =]
theorem quadNorm_sq (Q : QuadratureRule X N) (u : X → ℝ) :
    quadNorm Q u ^ 2 = quadInner Q u u :=
  Real.sq_sqrt (quadInner_self_nonneg Q u)

/-- Because every quadrature weight is strictly positive, `quadNorm Q u = 0` holds if and only if
`u` vanishes at every quadrature node. -/
theorem quadNorm_eq_zero_iff (Q : QuadratureRule X N) (u : X → ℝ) :
    quadNorm Q u = 0 ↔ ∀ q : Fin N, u (Q.nodes q) = 0 := by
  rw [← norm_weightedEvalVec, norm_eq_zero]
  constructor
  · intro h q
    have hq := congrArg (fun w : EuclideanSpace ℝ (Fin N) ↦ w.ofLp q) h
    simp only [weightedEvalVec_apply, WithLp.ofLp_zero, Pi.zero_apply, mul_eq_zero] at hq
    exact hq.resolve_left (Real.sqrt_ne_zero'.mpr (Q.weights_pos q))
  · intro h
    ext q
    simp [h q]

/-- Discrete Cauchy–Schwarz inequality $|(u, v)_Q| \le \|u\|_{Q,N} \|v\|_{Q,N}$. -/
theorem abs_quadInner_le_quadNorm (Q : QuadratureRule X N) (u v : X → ℝ) :
    |quadInner Q u v| ≤ quadNorm Q u * quadNorm Q v := by
  rw [← inner_weightedEvalVec, ← norm_weightedEvalVec, ← norm_weightedEvalVec]
  exact abs_real_inner_le_norm _ _

/-- Discrete Minkowski triangle inequality $\|u + v\|_{Q,N} \le \|u\|_{Q,N} + \|v\|_{Q,N}$. -/
theorem quadNorm_add_le (Q : QuadratureRule X N) (u v : X → ℝ) :
    quadNorm Q (u + v) ≤ quadNorm Q u + quadNorm Q v := by
  rw [← norm_weightedEvalVec, weightedEvalVec_add, ← norm_weightedEvalVec, ← norm_weightedEvalVec]
  exact norm_add_le _ _

/-- Discrete subtraction triangle inequality
$\|u - w\|_{Q,N} \le \|u - v\|_{Q,N} + \|v - w\|_{Q,N}$. -/
theorem quadNorm_sub_le (Q : QuadratureRule X N) (u v w : X → ℝ) :
    quadNorm Q (u - w) ≤ quadNorm Q (u - v) + quadNorm Q (v - w) := by
  have heq : u - w = (u - v) + (v - w) := by abel
  rw [heq]
  exact quadNorm_add_le Q (u - v) (v - w)

/-- Diagonal quadrature weight matrix
$W = \mathrm{diag}(w_1, \dots, w_N) \in \mathbb{R}^{N \times N}$. -/
def weightMatrix (Q : QuadratureRule X N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal Q.weights

/-- Definitional formula for `weightMatrix`. -/
theorem weightMatrix_def (Q : QuadratureRule X N) :
    weightMatrix Q = Matrix.diagonal Q.weights := rfl

@[simp, grind =]
theorem weightMatrix_apply (Q : QuadratureRule X N) (p q : Fin N) :
    weightMatrix Q p q = if p = q then Q.weights p else 0 := by
  rw [weightMatrix_def, Matrix.diagonal_apply]

@[simp, grind =]
theorem transpose_weightMatrix (Q : QuadratureRule X N) :
    (weightMatrix Q)ᵀ = weightMatrix Q :=
  Matrix.diagonal_transpose Q.weights

/-- Diagonal square-root quadrature weight matrix
$W^{1/2} = \mathrm{diag}(\sqrt{w_1}, \dots, \sqrt{w_N}) \in \mathbb{R}^{N \times N}$. -/
noncomputable def sqrtWeightMatrix (Q : QuadratureRule X N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun q ↦ Real.sqrt (Q.weights q)

/-- Definitional formula for `sqrtWeightMatrix`. -/
theorem sqrtWeightMatrix_def (Q : QuadratureRule X N) :
    sqrtWeightMatrix Q = Matrix.diagonal fun q ↦ Real.sqrt (Q.weights q) := rfl

@[simp, grind =]
theorem sqrtWeightMatrix_apply (Q : QuadratureRule X N) (p q : Fin N) :
    sqrtWeightMatrix Q p q = if p = q then Real.sqrt (Q.weights p) else 0 := by
  rw [sqrtWeightMatrix_def, Matrix.diagonal_apply]

@[simp, grind =]
theorem transpose_sqrtWeightMatrix (Q : QuadratureRule X N) :
    (sqrtWeightMatrix Q)ᵀ = sqrtWeightMatrix Q :=
  Matrix.diagonal_transpose _

/-- Multiplying `sqrtWeightMatrix Q` with itself yields `weightMatrix Q`. -/
@[simp, grind =]
theorem sqrtWeightMatrix_mul_self (Q : QuadratureRule X N) :
    sqrtWeightMatrix Q * sqrtWeightMatrix Q = weightMatrix Q := by
  rw [sqrtWeightMatrix_def, Matrix.diagonal_mul_diagonal, weightMatrix_def]
  congr 1; ext q
  exact Real.mul_self_sqrt (Q.weights_nonneg q)

/-- Squaring `sqrtWeightMatrix Q` yields `weightMatrix Q`. -/
@[simp, grind =]
theorem sqrtWeightMatrix_sq (Q : QuadratureRule X N) :
    sqrtWeightMatrix Q ^ 2 = weightMatrix Q := by
  rw [sq, sqrtWeightMatrix_mul_self]

/-- Symmetric factorization `(sqrtWeightMatrix Q)ᵀ * sqrtWeightMatrix Q = weightMatrix Q`. -/
@[grind =]
theorem transpose_sqrtWeightMatrix_mul_self (Q : QuadratureRule X N) :
    (sqrtWeightMatrix Q)ᵀ * sqrtWeightMatrix Q = weightMatrix Q := by
  rw [transpose_sqrtWeightMatrix, sqrtWeightMatrix_mul_self]

/-- Nonsingularity of `sqrtWeightMatrix Q` from positivity of the quadrature weights. -/
theorem isUnit_sqrtWeightMatrix (Q : QuadratureRule X N) :
    IsUnit (sqrtWeightMatrix Q) := by
  rw [Matrix.isUnit_iff_isUnit_det, sqrtWeightMatrix_def, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun q _ ↦ Real.sqrt_ne_zero'.mpr (Q.weights_pos q)

/-- Candidate feature evaluation matrix $\Phi \in \mathbb{R}^{N \times M}$ with entries
$\Phi_{q,j} = \varphi_j(\boldsymbol{x}_q)$. -/
def featureMatrix (Q : QuadratureRule X N) (φ : Fin M → X → ℝ) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun q j ↦ φ j (Q.nodes q)

/-- Definitional formula for `featureMatrix`. -/
theorem featureMatrix_def (Q : QuadratureRule X N) (φ : Fin M → X → ℝ) :
    featureMatrix Q φ = Matrix.of fun q j ↦ φ j (Q.nodes q) := rfl

@[simp, grind =]
theorem featureMatrix_apply (Q : QuadratureRule X N) (φ : Fin M → X → ℝ)
    (q : Fin N) (j : Fin M) :
    featureMatrix Q φ q j = φ j (Q.nodes q) := rfl

/-- Weighted feature matrix $\widehat{\Phi} = W^{1/2} \Phi \in \mathbb{R}^{N \times M}$. -/
noncomputable def weightedFeatureMatrix (Q : QuadratureRule X N) (φ : Fin M → X → ℝ) :
    Matrix (Fin N) (Fin M) ℝ :=
  sqrtWeightMatrix Q * featureMatrix Q φ

/-- Definitional formula for `weightedFeatureMatrix`. -/
theorem weightedFeatureMatrix_def (Q : QuadratureRule X N) (φ : Fin M → X → ℝ) :
    weightedFeatureMatrix Q φ = sqrtWeightMatrix Q * featureMatrix Q φ := rfl

@[simp, grind =]
theorem weightedFeatureMatrix_apply (Q : QuadratureRule X N) (φ : Fin M → X → ℝ)
    (q : Fin N) (j : Fin M) :
    weightedFeatureMatrix Q φ q j = Real.sqrt (Q.weights q) * φ j (Q.nodes q) := by
  rw [weightedFeatureMatrix_def, sqrtWeightMatrix_def, Matrix.diagonal_mul, featureMatrix_apply]

/-- Action of `weightedFeatureMatrix Q φ` on a Euclidean coefficient vector `a` produces the
weighted nodal evaluation vector of $\sum_{j=1}^M a_j \varphi_j$. -/
theorem weightedFeatureMatrix_toEuclideanLin (Q : QuadratureRule X N) (φ : Fin M → X → ℝ)
    (a : EuclideanSpace ℝ (Fin M)) :
    (weightedFeatureMatrix Q φ).toEuclideanLin a =
      weightedEvalVec Q (fun x ↦ ∑ j : Fin M, a.ofLp j * φ j x) := by
  ext q
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, weightedFeatureMatrix_apply,
    WithLp.ofLp_toLp, weightedEvalVec_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Operator-evaluation matrix $\mathcal{D}\Phi \in \mathbb{R}^{N \times M}$ with entries
$(\mathcal{D}\Phi)_{q,j} = (\mathcal{D}\varphi_j)(\boldsymbol{x}_q)$. -/
def opFeatureMatrix (Q : QuadratureRule X N) (D : (X → ℝ) → (X → ℝ)) (φ : Fin M → X → ℝ) :
    Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun q j ↦ D (φ j) (Q.nodes q)

/-- Definitional formula for `opFeatureMatrix`. -/
theorem opFeatureMatrix_def (Q : QuadratureRule X N) (D : (X → ℝ) → (X → ℝ))
    (φ : Fin M → X → ℝ) :
    opFeatureMatrix Q D φ = Matrix.of fun q j ↦ D (φ j) (Q.nodes q) := rfl

@[simp, grind =]
theorem opFeatureMatrix_apply (Q : QuadratureRule X N) (D : (X → ℝ) → (X → ℝ))
    (φ : Fin M → X → ℝ) (q : Fin N) (j : Fin M) :
    opFeatureMatrix Q D φ q j = D (φ j) (Q.nodes q) := rfl

/-- `opFeatureMatrix Q D φ` equals `featureMatrix Q (fun j ↦ D (φ j))`. -/
theorem opFeatureMatrix_eq_featureMatrix (Q : QuadratureRule X N) (D : (X → ℝ) → (X → ℝ))
    (φ : Fin M → X → ℝ) :
    opFeatureMatrix Q D φ = featureMatrix Q (fun j ↦ D (φ j)) := rfl

end QuadratureGeometry

/-! ### 2. CARE Basis Construction and Identity Mass Matrix -/

section CAREBasisConstruction
variable {X : Type*} {N M K : ℕ}

/-- CARE basis transformation matrix $\mathsf{T} = \mathsf{P}_K \mathsf{R}_K^{-1} \in
\mathbb{R}^{M \times K}$. -/
noncomputable def careTransform (P_K : Matrix (Fin M) (Fin K) ℝ)
    (R_K : Matrix (Fin K) (Fin K) ℝ) : Matrix (Fin M) (Fin K) ℝ :=
  P_K * R_K⁻¹

/-- Definitional formula for `careTransform`. -/
theorem careTransform_def (P_K : Matrix (Fin M) (Fin K) ℝ)
    (R_K : Matrix (Fin K) (Fin K) ℝ) :
    careTransform P_K R_K = P_K * R_K⁻¹ := rfl

/-- CARE basis nodal matrix $\Psi = \Phi \mathsf{T} \in \mathbb{R}^{N \times K}$. -/
def careBasisMatrix (Φ : Matrix (Fin N) (Fin M) ℝ) (T : Matrix (Fin M) (Fin K) ℝ) :
    Matrix (Fin N) (Fin K) ℝ :=
  Φ * T

/-- Definitional formula for `careBasisMatrix`. -/
theorem careBasisMatrix_def (Φ : Matrix (Fin N) (Fin M) ℝ) (T : Matrix (Fin M) (Fin K) ℝ) :
    careBasisMatrix Φ T = Φ * T := rfl

@[simp, grind =]
theorem careBasisMatrix_apply (Φ : Matrix (Fin N) (Fin M) ℝ) (T : Matrix (Fin M) (Fin K) ℝ)
    (q : Fin N) (j : Fin K) :
    careBasisMatrix Φ T q j = ∑ m : Fin M, Φ q m * T m j := by
  rw [careBasisMatrix_def, Matrix.mul_apply]

/-- The $j$-th CARE basis function
$\psi_j(\boldsymbol{x}) = \sum_{m=1}^M \varphi_m(\boldsymbol{x}) \mathsf{T}_{m,j}$. -/
def careBasisFun (φ : Fin M → X → ℝ) (T : Matrix (Fin M) (Fin K) ℝ) (j : Fin K) (x : X) : ℝ :=
  ∑ m : Fin M, φ m x * T m j

/-- Definitional formula for `careBasisFun`. -/
theorem careBasisFun_def (φ : Fin M → X → ℝ) (T : Matrix (Fin M) (Fin K) ℝ)
    (j : Fin K) (x : X) :
    careBasisFun φ T j x = ∑ m : Fin M, φ m x * T m j := rfl

@[simp, grind =]
theorem careBasisFun_apply (φ : Fin M → X → ℝ) (T : Matrix (Fin M) (Fin K) ℝ)
    (j : Fin K) (x : X) :
    careBasisFun φ T j x = ∑ m : Fin M, φ m x * T m j := rfl

/-- Evaluating `careBasisFun φ T` at quadrature nodes reproduces
`careBasisMatrix (featureMatrix Q φ) T`. -/
@[simp, grind =]
theorem featureMatrix_careBasisFun (Q : QuadratureRule X N) (φ : Fin M → X → ℝ)
    (T : Matrix (Fin M) (Fin K) ℝ) :
    featureMatrix Q (careBasisFun φ T) = careBasisMatrix (featureMatrix Q φ) T := by
  ext q j; simp [featureMatrix_apply, careBasisMatrix_apply]

/-- Weighted feature matrix of `careBasisFun φ T` equals
`sqrtWeightMatrix Q * careBasisMatrix (featureMatrix Q φ) T`. -/
theorem weightedFeatureMatrix_careBasisFun (Q : QuadratureRule X N) (φ : Fin M → X → ℝ)
    (T : Matrix (Fin M) (Fin K) ℝ) :
    weightedFeatureMatrix Q (careBasisFun φ T) =
      sqrtWeightMatrix Q * careBasisMatrix (featureMatrix Q φ) T := by
  rw [weightedFeatureMatrix_def, featureMatrix_careBasisFun]

/-- Conditioning-aware reduced trial space
$V_K^{\mathrm{CARE}} = \mathrm{span}\{\psi_1, \dots, \psi_K\} \subseteq (X \to \mathbb{R})$. -/
def careSpace (φ : Fin M → X → ℝ) (T : Matrix (Fin M) (Fin K) ℝ) : Submodule ℝ (X → ℝ) :=
  Submodule.span ℝ (Set.range (careBasisFun φ T))

/-- Definitional formula for `careSpace`. -/
theorem careSpace_def (φ : Fin M → X → ℝ) (T : Matrix (Fin M) (Fin K) ℝ) :
    careSpace φ T = Submodule.span ℝ (Set.range (careBasisFun φ T)) := rfl

/-- Every CARE basis function `careBasisFun φ T j` belongs to `careSpace φ T`. -/
theorem careBasisFun_mem_careSpace (φ : Fin M → X → ℝ) (T : Matrix (Fin M) (Fin K) ℝ)
    (j : Fin K) :
    careBasisFun φ T j ∈ careSpace φ T :=
  Submodule.subset_span ⟨j, rfl⟩

/-- Because each CARE basis function is a linear combination of the candidate features,
$V_K^{\mathrm{CARE}} \subseteq V_M^{\mathrm{RF}} = \mathrm{span}\{\varphi_1, \dots, \varphi_M\}$. -/
theorem careSpace_le_rfSpan (φ : Fin M → X → ℝ) (T : Matrix (Fin M) (Fin K) ℝ) :
    careSpace φ T ≤ Submodule.span ℝ (Set.range φ) := by
  rw [careSpace_def, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  have hfun : careBasisFun φ T j = ∑ m : Fin M, T m j • φ m := by
    ext x; simp [careBasisFun_apply, mul_comm]
  rw [hfun]
  exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)

/-- Discrete CARE mass matrix $\boldsymbol{M}_K^Q = \Psi^{\mathsf{T}} W \Psi \in
\mathbb{R}^{K \times K}$. -/
def careMassMatrix (Q : QuadratureRule X N) (Ψ : Matrix (Fin N) (Fin K) ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  Ψᵀ * weightMatrix Q * Ψ

/-- Definitional formula for `careMassMatrix`. -/
theorem careMassMatrix_def (Q : QuadratureRule X N) (Ψ : Matrix (Fin N) (Fin K) ℝ) :
    careMassMatrix Q Ψ = Ψᵀ * weightMatrix Q * Ψ := rfl

/-- Symmetric factorization
`careMassMatrix Q Ψ = (sqrtWeightMatrix Q * Ψ)ᵀ * (sqrtWeightMatrix Q * Ψ)`. -/
theorem careMassMatrix_eq_transpose_mul_self (Q : QuadratureRule X N)
    (Ψ : Matrix (Fin N) (Fin K) ℝ) :
    careMassMatrix Q Ψ = (sqrtWeightMatrix Q * Ψ)ᵀ * (sqrtWeightMatrix Q * Ψ) := by
  rw [careMassMatrix_def, Matrix.transpose_mul, transpose_sqrtWeightMatrix,
    Matrix.mul_assoc Ψᵀ (sqrtWeightMatrix Q) (sqrtWeightMatrix Q * Ψ),
    ← Matrix.mul_assoc (sqrtWeightMatrix Q) (sqrtWeightMatrix Q) Ψ,
    sqrtWeightMatrix_mul_self, Matrix.mul_assoc]

/-- Every discrete mass matrix `careMassMatrix Q Ψ` is symmetric (`IsSymm`) and positive
semidefinite (`PosSemidef`). -/
theorem isSymm_and_posSemidef_careMassMatrix (Q : QuadratureRule X N)
    (Ψ : Matrix (Fin N) (Fin K) ℝ) :
    (careMassMatrix Q Ψ).IsSymm ∧ (careMassMatrix Q Ψ).PosSemidef := by
  rw [careMassMatrix_eq_transpose_mul_self]
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    · set A := sqrtWeightMatrix Q * Ψ
      have hdot : dotProduct (star z) ((Aᵀ * A) *ᵥ z) = (A *ᵥ z) ⬝ᵥ (A *ᵥ z) := by
        rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [hdot]
      exact Finset.sum_nonneg fun q _ ↦ mul_self_nonneg _

/-- Entries of `careMassMatrix Q (featureMatrix Q ψ)` equal the quadrature inner products
`quadInner Q (ψ j) (ψ i)`. -/
theorem careMassMatrix_featureMatrix_apply (Q : QuadratureRule X N) (ψ : Fin K → X → ℝ)
    (i j : Fin K) :
    careMassMatrix Q (featureMatrix Q ψ) i j = quadInner Q (ψ j) (ψ i) := by
  rw [careMassMatrix_eq_transpose_mul_self, Matrix.mul_apply, quadInner_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Matrix.transpose_apply, ← weightedFeatureMatrix_def, weightedFeatureMatrix_apply]
  calc
    Real.sqrt (Q.weights q) * ψ i (Q.nodes q) * (Real.sqrt (Q.weights q) * ψ j (Q.nodes q))
      = (Real.sqrt (Q.weights q) * Real.sqrt (Q.weights q)) *
          ψ j (Q.nodes q) * ψ i (Q.nodes q) := by
        ring
    _ = Q.weights q * ψ j (Q.nodes q) * ψ i (Q.nodes q) := by
        rw [Real.mul_self_sqrt (Q.weights_nonneg q)]

/-- Leading-factor CARE weighting identity $W^{1/2} \Psi = W^{1/2} \Phi \mathsf{T} = Q_K$
whenever $W^{1/2} \Phi \mathsf{P}_K = Q_K \mathsf{R}_K$ and $\mathsf{R}_K$ is nonsingular. -/
theorem sqrtWeightMatrix_mul_careBasisMatrix (Q : QuadratureRule X N) (φ : Fin M → X → ℝ)
    {P_K : Matrix (Fin M) (Fin K) ℝ} {Q_K : Matrix (Fin N) (Fin K) ℝ}
    {R_K : Matrix (Fin K) (Fin K) ℝ}
    (hlead : sqrtWeightMatrix Q * featureMatrix Q φ * P_K = Q_K * R_K)
    (hR_K : IsUnit R_K) :
    sqrtWeightMatrix Q * careBasisMatrix (featureMatrix Q φ) (careTransform P_K R_K) = Q_K := by
  have hdet : IsUnit R_K.det := R_K.isUnit_iff_isUnit_det.mp hR_K
  calc
    sqrtWeightMatrix Q * careBasisMatrix (featureMatrix Q φ) (careTransform P_K R_K)
      = (sqrtWeightMatrix Q * featureMatrix Q φ * P_K) * R_K⁻¹ := by
        simp only [careBasisMatrix_def, careTransform_def, Matrix.mul_assoc]
    _ = Q_K * (R_K * R_K⁻¹) := by rw [hlead, Matrix.mul_assoc]
    _ = Q_K := by rw [Matrix.mul_nonsing_inv R_K hdet, Matrix.mul_one]

/-- Exact discrete mass-matrix identity $\Psi^{\mathsf{T}} W \Psi = I_K$
whenever $W^{1/2} \Psi = Q_K$ and $Q_K$ has orthonormal columns (`Q_K.IsUnitaryCols`). -/
theorem careMassMatrix_eq_one_of_sqrtWeight_mul_eq (Q : QuadratureRule X N)
    {Ψ Q_K : Matrix (Fin N) (Fin K) ℝ}
    (hΨ : sqrtWeightMatrix Q * Ψ = Q_K) (hQ_K : Q_K.IsUnitaryCols) :
    careMassMatrix Q Ψ = 1 := by
  rw [careMassMatrix_eq_transpose_mul_self, hΨ]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp hQ_K

/-- Leading-factor CARE mass-matrix identity $\Psi^{\mathsf{T}} W \Psi = I_K$ from
$W^{1/2} \Phi \mathsf{P}_K = Q_K \mathsf{R}_K$, `Q_K.IsUnitaryCols`, and `IsUnit R_K`. -/
theorem careMassMatrix_eq_one (Q : QuadratureRule X N) (φ : Fin M → X → ℝ)
    {P_K : Matrix (Fin M) (Fin K) ℝ} {Q_K : Matrix (Fin N) (Fin K) ℝ}
    {R_K : Matrix (Fin K) (Fin K) ℝ}
    (hlead : sqrtWeightMatrix Q * featureMatrix Q φ * P_K = Q_K * R_K)
    (hQ_K : Q_K.IsUnitaryCols) (hR_K : IsUnit R_K) :
    careMassMatrix Q (careBasisMatrix (featureMatrix Q φ) (careTransform P_K R_K)) = 1 :=
  careMassMatrix_eq_one_of_sqrtWeight_mul_eq Q
    (sqrtWeightMatrix_mul_careBasisMatrix Q φ hlead hR_K) hQ_K

/-- Discrete $Q$-orthonormality of the CARE basis functions: $(\psi_j, \psi_i)_Q = \delta_{ij}$
whenever $W^{1/2} \Phi \mathsf{T} = Q_K$ and `Q_K.IsUnitaryCols`. -/
theorem quadInner_careBasisFun_eq_ite_of_sqrtWeight_mul_eq (Q : QuadratureRule X N)
    (φ : Fin M → X → ℝ) {T : Matrix (Fin M) (Fin K) ℝ} {Q_K : Matrix (Fin N) (Fin K) ℝ}
    (hT : sqrtWeightMatrix Q * featureMatrix Q φ * T = Q_K) (hQ_K : Q_K.IsUnitaryCols)
    (i j : Fin K) :
    quadInner Q (careBasisFun φ T j) (careBasisFun φ T i) = if i = j then 1 else 0 := by
  have hΨ : sqrtWeightMatrix Q * featureMatrix Q (careBasisFun φ T) = Q_K := by
    rw [featureMatrix_careBasisFun, careBasisMatrix_def, ← Matrix.mul_assoc, hT]
  have hmass := careMassMatrix_eq_one_of_sqrtWeight_mul_eq Q hΨ hQ_K
  rw [← careMassMatrix_featureMatrix_apply, hmass, Matrix.one_apply]

/-- Discrete $Q$-orthonormality of the CARE basis functions constructed via
$\mathsf{T} = \mathsf{P}_K \mathsf{R}_K^{-1}$. -/
theorem quadInner_careBasisFun_eq_ite (Q : QuadratureRule X N) (φ : Fin M → X → ℝ)
    {P_K : Matrix (Fin M) (Fin K) ℝ} {Q_K : Matrix (Fin N) (Fin K) ℝ}
    {R_K : Matrix (Fin K) (Fin K) ℝ}
    (hlead : sqrtWeightMatrix Q * featureMatrix Q φ * P_K = Q_K * R_K)
    (hQ_K : Q_K.IsUnitaryCols) (hR_K : IsUnit R_K) (i j : Fin K) :
    quadInner Q (careBasisFun φ (careTransform P_K R_K) j)
      (careBasisFun φ (careTransform P_K R_K) i) = if i = j then 1 else 0 := by
  refine quadInner_careBasisFun_eq_ite_of_sqrtWeight_mul_eq Q φ ?_ hQ_K i j
  rw [Matrix.mul_assoc (sqrtWeightMatrix Q), ← careBasisMatrix_def]
  exact sqrtWeightMatrix_mul_careBasisMatrix Q φ hlead hR_K

/-- Linear independence over `ℝ` of the CARE basis functions `careBasisFun φ T` whenever
$W^{1/2} \Phi \mathsf{T} = Q_K$ with `Q_K.IsUnitaryCols`. -/
theorem linearIndependent_careBasisFun_of_sqrtWeight_mul_eq (Q : QuadratureRule X N)
    (φ : Fin M → X → ℝ) {T : Matrix (Fin M) (Fin K) ℝ} {Q_K : Matrix (Fin N) (Fin K) ℝ}
    (hT : sqrtWeightMatrix Q * featureMatrix Q φ * T = Q_K) (hQ_K : Q_K.IsUnitaryCols) :
    LinearIndependent ℝ (careBasisFun φ T) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have horth := quadInner_careBasisFun_eq_ite_of_sqrtWeight_mul_eq Q φ hT hQ_K i
  have hzero : quadInner Q (∑ j : Fin K, c j • careBasisFun φ T j) (careBasisFun φ T i) = 0 := by
    rw [hc, quadInner_zero_left]
  have hexp : quadInner Q (∑ j : Fin K, c j • careBasisFun φ T j) (careBasisFun φ T i) = c i := by
    have hsum_fn : (∑ j : Fin K, c j • careBasisFun φ T j) =
        fun x ↦ ∑ j : Fin K, (c j • careBasisFun φ T j) x := by ext x; simp
    rw [hsum_fn, quadInner_sum_left]
    simp_rw [quadInner_smul_left, horth]
    simp
  exact hexp.symm.trans hzero

/-- Linear independence over `ℝ` of the CARE basis functions constructed via
$\mathsf{T} = \mathsf{P}_K \mathsf{R}_K^{-1}$, implying $\dim V_K^{\mathrm{CARE}} = K$. -/
theorem linearIndependent_careBasisFun (Q : QuadratureRule X N) (φ : Fin M → X → ℝ)
    {P_K : Matrix (Fin M) (Fin K) ℝ} {Q_K : Matrix (Fin N) (Fin K) ℝ}
    {R_K : Matrix (Fin K) (Fin K) ℝ}
    (hlead : sqrtWeightMatrix Q * featureMatrix Q φ * P_K = Q_K * R_K)
    (hQ_K : Q_K.IsUnitaryCols) (hR_K : IsUnit R_K) :
    LinearIndependent ℝ (careBasisFun φ (careTransform P_K R_K)) := by
  refine linearIndependent_careBasisFun_of_sqrtWeight_mul_eq Q φ ?_ hQ_K
  rw [Matrix.mul_assoc (sqrtWeightMatrix Q), ← careBasisMatrix_def]
  exact sqrtWeightMatrix_mul_careBasisMatrix Q φ hlead hR_K

end CAREBasisConstruction

end Papers.arxiv_2608_25300
