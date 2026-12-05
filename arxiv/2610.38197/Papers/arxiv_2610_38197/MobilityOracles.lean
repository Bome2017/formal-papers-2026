module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyu Zhu, Xiaochen Zhang, Qingchun Hou,
   "Convex-SKM-Net: Low-Latency Block Halfspace Corrections for Neural Convex Constraint
   Satisfaction", arXiv:2610.38197 (v1), https://arxiv.org/abs/2610.38197. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.FractionalPower
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2610_38197.Defs

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.PosDef

/-!
# Mobility Equivalence, Rectangular Factors, and Convex Residual Oracles

Formalizes the affine equality nullspace reduction, positive-definite diagonal mobility
parameterization, spectral square-root coordinate transformation `ξ = P_z^{-1/2} z`, rectangular
factor `R = Nᵀ P^{1/2}` equivalence (minimum-norm Euclidean representation, weighted block QP
equivalence, single-row weighted displacement, and finite-step Dual PGD invariance), and the six
convex residual primitives with certified subgradient oracles (plus positive-semidefinite QCQP
residuals) on canonical `Mathlib` and `PaperLib` carriers.

## Main declarations

- **Affine equality reduction**: `liftCoord`, `reducedConstraint`, `mulVec_liftCoord_eq`,
  `convexOn_reducedConstraint`, `mem_hilbertSubdiff_reducedConstraint`,
  `mem_feasibleSet_reduced_iff`.
- **Positive-definite mobility parameterization**: `mobilityParam`, `mobilityParam_pos`,
  `prod_mobilityParam_eq_one`, `mobilityParam_ratio_le`, `mobilityParam_zero`, `reducedMobility`,
  `reducedMobility_posDef`.
- **Spectral coordinate transform & rectangular factor equivalence**: `mobilitySqrt`,
  `mobilityInvSqrt`, `mobilityTransformedFun`, `convexOn_mobilityTransformedFun`,
  `mem_hilbertSubdiff_mobilityTransformedFun`, `norm_sub_mobilityInvSqrt_eq`,
  `infDist_mobilityInvSqrt_image_eq`, `tendsto_mobilitySqrt_iff`, `rectFactor`,
  `rectFactor_mul_transpose`, `minNormRepVec`, `half_weighted_le_half_dotProduct_of_mulVec_eq`,
  `weightedQP_isMinOn_of_euclideanQP`, `euclideanQP_isMinOn_of_weightedQP`,
  `singleRowWeightedDisp`, `singleRowWeightedDisp_feasible_and_isMinOn`, `sqrtTransformedRow`,
  `rectTransformedRow`, `inner_sqrtTransformedRow_eq_rectTransformedRow`,
  `norm_sqrtTransformedRow_eq_rectTransformedRow`, `normalizedResidual_sqrtTransformedRow_eq`,
  `gramMatrix_sqrtTransformedRow_eq`, `dualPGD_sqrtTransformedRow_eq`,
  `primalDisp_sqrtTransformedRow_eq`, `dualPGD_primalDisp_sqrtTransformedRow_eq`.
- **Convex residual primitives & subgradient oracles**: `affineResidual`, `sqAffineResidual`,
  `softmaxWeight`, `logSumExpResidual`, `logSumExpSubgradient`, `normUnitDir`,
  `normMinusAffineResidual`, `normMinusAffineSubgradient`, `rotatedSOC_norm_sub_le_zero_iff`,
  `sqNormResidual`, `sqNormSubgradient`, `qcqpResidual`, `qcqpSubgradient`, `hermitianAffine`,
  `isHermitian_hermitianAffine`, `psdResidual`, `psdSubgradient`, together with
  `mem_hilbertSubdiff_*` and `convexOn_*` for every primitive.

## Source correspondence

Formalizes `arXiv:2610.38197v1`:
- `sections/04_method.tex` Eq. `\label{eq:reduced-setting}` and
  Section `\label{sec:mobility}` Eq. `\label{eq:mobility_primal}`.
- `sections/app_a_theory.tex` Section `\label{app:mobility-theory}`
  (coordinate convention, Eqs. (11)–(12), finite-step Dual PGD equivalence, convergence
  equivalence).
- `sections/app_b_training.tex` Section
  `\label{app:mobility-implementation}` (Eqs. (169)–(202): bounded tanh-exp parameterization,
  single-row weighted displacement, minimum Euclidean representation cost, weighted QP equivalence).
- `sections/app_c_oracles.tex` Section `\label{app:oracles}`,
  Table `\label{tab:residual-primitives}`, and Section `\label{app:qcqp-definition}`.

## Formalization Notes

None.
-/

public section

open Filter Set BigOperators Matrix
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2610_38197

/-! ### Private Helpers -/

private lemma inner_toLp_left {k : ℕ} (u : Fin k → ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    ⟪WithLp.toLp 2 u, v⟫_ℝ = u ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]

private lemma inner_toLp_right {k : ℕ} (u : EuclideanSpace ℝ (Fin k)) (v : Fin k → ℝ) :
    ⟪u, WithLp.toLp 2 v⟫_ℝ = u.ofLp ⬝ᵥ v := by
  rw [real_inner_comm, inner_toLp_left, dotProduct_comm]

private lemma inner_toLp_toLp {k : ℕ} (u v : Fin k → ℝ) :
    ⟪(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin k)), WithLp.toLp 2 v⟫_ℝ = u ⬝ᵥ v :=
  inner_toLp_left u (WithLp.toLp 2 v)

private lemma norm_sq_toLp_eq_dotProduct {k : ℕ} (u : Fin k → ℝ) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin k))‖ ^ 2 = u ⬝ᵥ u := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_toLp]

private lemma dotProduct_transpose_mulVec {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ)
    (u : Fin k → ℝ) (v : Fin l → ℝ) :
    (Mᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

private lemma toLp_mulVec_sub {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ)
    (x y : EuclideanSpace ℝ (Fin l)) :
    (WithLp.toLp 2 (M *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin k)) -
        WithLp.toLp 2 (M *ᵥ y.ofLp) =
      WithLp.toLp 2 (M *ᵥ (x - y).ofLp) := by
  ext j
  change (M *ᵥ x.ofLp) j - (M *ᵥ y.ofLp) j = (M *ᵥ (x.ofLp - y.ofLp)) j
  rw [mulVec_sub, Pi.sub_apply]

private lemma convexOn_univ_of_forall_mem_hilbertSubdiff {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : E → ℝ} {grad : E → E}
    (hsub : ∀ z, grad z ∈ Optimization.hilbertSubdiff g z) :
    ConvexOn ℝ Set.univ g := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y
  have hx := Optimization.mem_hilbertSubdiff_iff.mp (hsub z) x
  have hy := Optimization.mem_hilbertSubdiff_iff.mp (hsub z) y
  have hcomb : a • (x - z) + b • (y - z) = 0 := by
    rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
    exact sub_self z
  have hinner : a * ⟪grad z, x - z⟫_ℝ + b * ⟪grad z, y - z⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
      inner_zero_right]
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  have haz : a * g z + b * g z = g z := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  linarith

/-! ### Part 1: Affine Equality Nullspace Reduction -/

section AffineEqualityReduction

variable {n p q m : ℕ}

/-- Affine nullspace parameterization `y(z) = y_eq + N z` lifting reduced coordinates `z ∈ ℝ^q`
into decision space `ℝ^n`. -/
def liftCoord (yEq : EuclideanSpace ℝ (Fin n)) (N : Matrix (Fin n) (Fin q) ℝ)
    (z : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin n) :=
  yEq + WithLp.toLp 2 (N *ᵥ z.ofLp)

/-- Definitional unfolding of `liftCoord`. -/
theorem liftCoord_def (yEq : EuclideanSpace ℝ (Fin n)) (N : Matrix (Fin n) (Fin q) ℝ)
    (z : EuclideanSpace ℝ (Fin q)) :
    liftCoord yEq N z = yEq + WithLp.toLp 2 (N *ᵥ z.ofLp) := by rfl

@[simp]
theorem liftCoord_apply (yEq : EuclideanSpace ℝ (Fin n)) (N : Matrix (Fin n) (Fin q) ℝ)
    (z : EuclideanSpace ℝ (Fin q)) (j : Fin n) :
    liftCoord yEq N z j = yEq j + (N *ᵥ z.ofLp) j := by rfl

@[simp]
theorem liftCoord_zero (yEq : EuclideanSpace ℝ (Fin n)) (N : Matrix (Fin n) (Fin q) ℝ) :
    liftCoord yEq N 0 = yEq := by
  ext j; simp [liftCoord_apply]

/-- Reduced inequality residual `h(z) = g(y_eq + N z)` on `ℝ^q`. -/
def reducedConstraint (g : EuclideanSpace ℝ (Fin n) → ℝ) (yEq : EuclideanSpace ℝ (Fin n))
    (N : Matrix (Fin n) (Fin q) ℝ) (z : EuclideanSpace ℝ (Fin q)) : ℝ :=
  g (liftCoord yEq N z)

/-- Definitional unfolding of `reducedConstraint`. -/
theorem reducedConstraint_def (g : EuclideanSpace ℝ (Fin n) → ℝ) (yEq : EuclideanSpace ℝ (Fin n))
    (N : Matrix (Fin n) (Fin q) ℝ) (z : EuclideanSpace ℝ (Fin q)) :
    reducedConstraint g yEq N z = g (liftCoord yEq N z) := by rfl

@[simp]
theorem reducedConstraint_apply (g : EuclideanSpace ℝ (Fin n) → ℝ) (yEq : EuclideanSpace ℝ (Fin n))
    (N : Matrix (Fin n) (Fin q) ℝ) (z : EuclideanSpace ℝ (Fin q)) :
    reducedConstraint g yEq N z = g (liftCoord yEq N z) := by rfl

/-- When `C y_eq = d` and `C N = 0`, `liftCoord yEq N z` satisfies the affine equality
`C y(z) = d` for every `z ∈ ℝ^q`. -/
theorem mulVec_liftCoord_eq {C : Matrix (Fin p) (Fin n) ℝ} {d : Fin p → ℝ}
    {yEq : EuclideanSpace ℝ (Fin n)} {N : Matrix (Fin n) (Fin q) ℝ}
    (hyEq : C *ᵥ yEq.ofLp = d) (hCN : C * N = 0) (z : EuclideanSpace ℝ (Fin q)) :
    C *ᵥ (liftCoord yEq N z).ofLp = d := by
  change C *ᵥ (yEq.ofLp + N *ᵥ z.ofLp) = d
  rw [mulVec_add, mulVec_mulVec, hCN, zero_mulVec, add_zero, hyEq]

/-- Under orthonormal columns `Nᵀ N = I_q`, `liftCoord yEq N` is an Euclidean isometry. -/
theorem norm_liftCoord_sub {yEq : EuclideanSpace ℝ (Fin n)} {N : Matrix (Fin n) (Fin q) ℝ}
    (hN : Nᵀ * N = 1) (z₁ z₂ : EuclideanSpace ℝ (Fin q)) :
    ‖liftCoord yEq N z₁ - liftCoord yEq N z₂‖ = ‖z₁ - z₂‖ := by
  have hsub : liftCoord yEq N z₁ - liftCoord yEq N z₂ =
      WithLp.toLp 2 (N *ᵥ (z₁ - z₂).ofLp) := by
    rw [liftCoord_def, liftCoord_def, add_sub_add_left_eq_sub, toLp_mulVec_sub]
  have hsq : ‖liftCoord yEq N z₁ - liftCoord yEq N z₂‖ ^ 2 = ‖z₁ - z₂‖ ^ 2 := by
    rw [hsub, norm_sq_toLp_eq_dotProduct, ← dotProduct_transpose_mulVec, mulVec_mulVec, hN,
      one_mulVec, ← norm_sq_toLp_eq_dotProduct]
  nlinarith [norm_nonneg (liftCoord yEq N z₁ - liftCoord yEq N z₂), norm_nonneg (z₁ - z₂)]

/-- Convexity of `g` on `ℝ^n` is preserved under affine nullspace reduction `reducedConstraint`. -/
theorem convexOn_reducedConstraint {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (yEq : EuclideanSpace ℝ (Fin n))
    (N : Matrix (Fin n) (Fin q) ℝ) :
    ConvexOn ℝ Set.univ (reducedConstraint g yEq N) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  have hcomb : liftCoord yEq N (a • z₁ + b • z₂) =
      a • liftCoord yEq N z₁ + b • liftCoord yEq N z₂ := by
    ext j
    have hy : a * yEq j + b * yEq j = yEq j := by rw [← add_mul, hab, one_mul]
    have hlin : (N *ᵥ (a • z₁ + b • z₂).ofLp) j =
        a * (N *ᵥ z₁.ofLp) j + b * (N *ᵥ z₂.ofLp) j := by
      change (N *ᵥ (a • z₁.ofLp + b • z₂.ofLp)) j = _
      rw [mulVec_add, mulVec_smul, mulVec_smul]; rfl
    change yEq j + (N *ᵥ (a • z₁ + b • z₂).ofLp) j =
      a * (yEq j + (N *ᵥ z₁.ofLp) j) + b * (yEq j + (N *ᵥ z₂.ofLp) j)
    rw [hlin]; linarith
  rw [reducedConstraint_apply, hcomb]
  exact hg.2 (mem_univ _) (mem_univ _) ha hb hab

/-- Multiplying a decision-space subgradient `v ∈ ∂g(y_eq + N z)` by `Nᵀ` yields a reduced-space
subgradient `Nᵀ v ∈ ∂h(z)`. -/
theorem mem_hilbertSubdiff_reducedConstraint {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {yEq v : EuclideanSpace ℝ (Fin n)} {N : Matrix (Fin n) (Fin q) ℝ}
    {z : EuclideanSpace ℝ (Fin q)}
    (hv : v ∈ Optimization.hilbertSubdiff g (liftCoord yEq N z)) :
    WithLp.toLp 2 (Nᵀ *ᵥ v.ofLp) ∈
      Optimization.hilbertSubdiff (reducedConstraint g yEq N) z := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro z'
  have hstep := Optimization.mem_hilbertSubdiff_iff.mp hv (liftCoord yEq N z')
  have hdiff : liftCoord yEq N z' - liftCoord yEq N z =
      WithLp.toLp 2 (N *ᵥ (z' - z).ofLp) := by
    rw [liftCoord_def, liftCoord_def, add_sub_add_left_eq_sub, toLp_mulVec_sub]
  have hinner : ⟪WithLp.toLp 2 (Nᵀ *ᵥ v.ofLp), z' - z⟫_ℝ =
      ⟪v, liftCoord yEq N z' - liftCoord yEq N z⟫_ℝ := by
    rw [inner_toLp_left, dotProduct_transpose_mulVec, ← inner_toLp_right, ← hdiff]
  simpa only [reducedConstraint_apply, hinner] using hstep

/-- Reduced feasibility `z ∈ Ω` is equivalent to full equality-and-inequality feasibility of the
lifted point `y_eq + N z`. -/
theorem mem_feasibleSet_reduced_iff {C : Matrix (Fin p) (Fin n) ℝ} {d : Fin p → ℝ}
    {yEq : EuclideanSpace ℝ (Fin n)} {N : Matrix (Fin n) (Fin q) ℝ}
    (hyEq : C *ᵥ yEq.ofLp = d) (hCN : C * N = 0)
    (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin q)) :
    z ∈ feasibleSet (fun i ↦ reducedConstraint (g i) yEq N) ↔
      (C *ᵥ (liftCoord yEq N z).ofLp = d ∧ ∀ i, g i (liftCoord yEq N z) ≤ 0) := by
  rw [mem_feasibleSet_iff]
  exact ⟨fun hz ↦ ⟨mulVec_liftCoord_eq hyEq hCN z, hz⟩, fun h ↦ h.2⟩

end AffineEqualityReduction

/-! ### Part 2: Positive-Definite Mobility Parameterization -/

section MobilityParameterization

/-- Bounded differentiable positive diagonal mobility parameterization
`p_j = exp(ℓ tanh(t_j) - n⁻¹ ∑_k ℓ tanh(t_k))` on `ℝ^n`. -/
noncomputable def mobilityParam {n : ℕ} (ell : ℝ) (t : Fin n → ℝ) : Fin n → ℝ :=
  let v : Fin n → ℝ := fun j ↦ ell * Real.tanh (t j)
  let vbar : ℝ := (∑ j : Fin n, v j) / (n : ℝ)
  fun j ↦ Real.exp (v j - vbar)

/-- Definitional unfolding of `mobilityParam`. -/
theorem mobilityParam_def {n : ℕ} (ell : ℝ) (t : Fin n → ℝ) :
    mobilityParam ell t =
      let v : Fin n → ℝ := fun j ↦ ell * Real.tanh (t j)
      let vbar : ℝ := (∑ j : Fin n, v j) / (n : ℝ)
      fun j ↦ Real.exp (v j - vbar) := by rfl

@[simp]
theorem mobilityParam_apply {n : ℕ} (ell : ℝ) (t : Fin n → ℝ) (j : Fin n) :
    mobilityParam ell t j =
      Real.exp (ell * Real.tanh (t j) - (∑ k : Fin n, ell * Real.tanh (t k)) / (n : ℝ)) := by rfl

/-- Every coordinate of `mobilityParam ell t` is strictly positive. -/
theorem mobilityParam_pos {n : ℕ} (ell : ℝ) (t : Fin n → ℝ) (j : Fin n) :
    0 < mobilityParam ell t j := by
  rw [mobilityParam_apply]
  exact Real.exp_pos _

/-- Mean-centering of `log p` eliminates uniform scaling: `∏_j p_j = 1` for `n > 0`. -/
theorem prod_mobilityParam_eq_one {n : ℕ} [NeZero n] (ell : ℝ) (t : Fin n → ℝ) :
    ∏ j : Fin n, mobilityParam ell t j = 1 := by
  simp only [mobilityParam_apply]
  rw [← Real.exp_sum]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsum : ∑ j : Fin n,
      (ell * Real.tanh (t j) - (∑ k : Fin n, ell * Real.tanh (t k)) / (n : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hn, sub_self]
  rw [hsum, Real.exp_zero]

/-- Pairwise condition-ratio bound `p_i / p_j ≤ exp(2 ℓ)` for `ℓ > 0`. -/
theorem mobilityParam_ratio_le {n : ℕ} {ell : ℝ} (hell : 0 < ell) (t : Fin n → ℝ)
    (i j : Fin n) :
    mobilityParam ell t i / mobilityParam ell t j ≤ Real.exp (2 * ell) := by
  rw [mobilityParam_apply, mobilityParam_apply, ← Real.exp_sub, Real.exp_le_exp]
  have hi : Real.tanh (t i) < 1 := Real.tanh_lt_one (t i)
  have hj : -1 < Real.tanh (t j) := Real.neg_one_lt_tanh (t j)
  have hdiff : Real.tanh (t i) - Real.tanh (t j) < 2 := by linarith
  have hmul : ell * (Real.tanh (t i) - Real.tanh (t j)) < ell * 2 :=
    mul_lt_mul_of_pos_left hdiff hell
  linarith

/-- Zero-output initialization `t = 0` yields unit mobility weights `p = 1`. -/
@[simp]
theorem mobilityParam_zero {n : ℕ} (ell : ℝ) :
    mobilityParam ell (0 : Fin n → ℝ) = fun _ ↦ 1 := by
  ext j; simp [mobilityParam_apply, Real.tanh_zero]

/-- Zero-output initialization yields the identity diagonal mobility `P = I_n`. -/
theorem diagonal_mobilityParam_zero {n : ℕ} (ell : ℝ) :
    Matrix.diagonal (mobilityParam ell (0 : Fin n → ℝ)) = 1 := by
  rw [mobilityParam_zero, Matrix.diagonal_one]

/-- Reduced-space mobility matrix `P_z = Nᵀ diag(p) N ∈ ℝ^{q × q}`. -/
def reducedMobility {n q : ℕ} (N : Matrix (Fin n) (Fin q) ℝ) (p : Fin n → ℝ) :
    Matrix (Fin q) (Fin q) ℝ :=
  Nᵀ * Matrix.diagonal p * N

/-- Definitional unfolding of `reducedMobility`. -/
theorem reducedMobility_def {n q : ℕ} (N : Matrix (Fin n) (Fin q) ℝ) (p : Fin n → ℝ) :
    reducedMobility N p = Nᵀ * Matrix.diagonal p * N := by rfl

/-- Zero-output initialization yields `P_z = I_q` whenever `Nᵀ N = I_q`. -/
theorem reducedMobility_mobilityParam_zero {n q : ℕ} {N : Matrix (Fin n) (Fin q) ℝ}
    (hN : Nᵀ * N = 1) (ell : ℝ) :
    reducedMobility N (mobilityParam ell (0 : Fin n → ℝ)) = 1 := by
  rw [reducedMobility_def, diagonal_mobilityParam_zero, Matrix.mul_one, hN]

/-- For strictly positive diagonal weights `p_j > 0` and orthonormal columns `Nᵀ N = I_q`, the
reduced mobility `P_z = Nᵀ diag(p) N` is symmetric positive definite. -/
theorem reducedMobility_posDef {n q : ℕ} {N : Matrix (Fin n) (Fin q) ℝ} {p : Fin n → ℝ}
    (hN : Nᵀ * N = 1) (hp : ∀ j, 0 < p j) :
    (reducedMobility N p).PosDef := by
  rw [reducedMobility_def]
  have hsymm : (Nᵀ * Matrix.diagonal p * N).IsSymm := by
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
      Matrix.mul_assoc]
  refine posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_iff_isSymm.mpr hsymm, fun x hx ↦ ?_⟩
  rw [star_trivial]
  set y : Fin n → ℝ := N *ᵥ x
  have hy_ne : y ≠ 0 := by
    intro hy0
    apply hx
    calc x = (Nᵀ * N) *ᵥ x := by rw [hN, one_mulVec]
      _ = Nᵀ *ᵥ y := by rw [← mulVec_mulVec]
      _ = 0 := by rw [hy0, mulVec_zero]
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hy_ne
  have hquad : x ⬝ᵥ ((Nᵀ * Matrix.diagonal p * N) *ᵥ x) = ∑ j : Fin n, p j * (y j) ^ 2 := by
    calc x ⬝ᵥ ((Nᵀ * Matrix.diagonal p * N) *ᵥ x)
        = x ⬝ᵥ (Nᵀ *ᵥ (Matrix.diagonal p *ᵥ y)) := by
          rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
      _ = y ⬝ᵥ (Matrix.diagonal p *ᵥ y) := by
          rw [dotProduct_mulVec, vecMul_transpose]
      _ = ∑ j : Fin n, p j * (y j) ^ 2 := by
          simp only [dotProduct, mulVec_diagonal, sq]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad]
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hp j).le (sq_nonneg _))
    ⟨j₀, Finset.mem_univ j₀, mul_pos (hp j₀) (sq_pos_of_ne_zero hj₀)⟩

end MobilityParameterization

/-! ### Part 3: Coordinate Transform `ξ = P_z^{-1/2} z` & Rectangular Factor Equivalence -/

section CoordinateTransformAndRectFactor

variable {n q m b : ℕ}

/-- Spectral square root `P_z^{1/2}` of a reduced mobility matrix. -/
noncomputable def mobilitySqrt (Pz : Matrix (Fin q) (Fin q) ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.posSemidefRpow (1 / 2) Pz

/-- Definitional unfolding of `mobilitySqrt`. -/
theorem mobilitySqrt_def (Pz : Matrix (Fin q) (Fin q) ℝ) :
    mobilitySqrt Pz = Matrix.posSemidefRpow (1 / 2) Pz := by rfl

/-- Spectral inverse square root `P_z^{-1/2}` of a reduced mobility matrix. -/
noncomputable def mobilityInvSqrt (Pz : Matrix (Fin q) (Fin q) ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.posSemidefRpow (-(1 / 2)) Pz

/-- Definitional unfolding of `mobilityInvSqrt`. -/
theorem mobilityInvSqrt_def (Pz : Matrix (Fin q) (Fin q) ℝ) :
    mobilityInvSqrt Pz = Matrix.posSemidefRpow (-(1 / 2)) Pz := by rfl

theorem isSymm_mobilitySqrt (Pz : Matrix (Fin q) (Fin q) ℝ) : (mobilitySqrt Pz).IsSymm :=
  Matrix.isSymm_posSemidefRpow (1 / 2) Pz

theorem isSymm_mobilityInvSqrt (Pz : Matrix (Fin q) (Fin q) ℝ) : (mobilityInvSqrt Pz).IsSymm :=
  Matrix.isSymm_posSemidefRpow (-(1 / 2)) Pz

theorem mobilitySqrt_posDef {Pz : Matrix (Fin q) (Fin q) ℝ} (hPz : Pz.PosDef) :
    (mobilitySqrt Pz).PosDef :=
  Matrix.posSemidefRpow_posDef hPz (1 / 2)

theorem mobilityInvSqrt_posDef {Pz : Matrix (Fin q) (Fin q) ℝ} (hPz : Pz.PosDef) :
    (mobilityInvSqrt Pz).PosDef :=
  Matrix.posSemidefRpow_posDef hPz (-(1 / 2))

theorem mobilitySqrt_mul_self {Pz : Matrix (Fin q) (Fin q) ℝ} (hPz : Pz.PosDef) :
    mobilitySqrt Pz * mobilitySqrt Pz = Pz := by
  rw [mobilitySqrt_def, Matrix.posSemidefRpow_mul_posSemidefRpow hPz.posSemidef, add_halves,
    Matrix.posSemidefRpow_one hPz.isHermitian]

theorem mobilitySqrt_mul_invSqrt {Pz : Matrix (Fin q) (Fin q) ℝ} (hPz : Pz.PosDef) :
    mobilitySqrt Pz * mobilityInvSqrt Pz = 1 := by
  rw [mobilitySqrt_def, mobilityInvSqrt_def,
    Matrix.posSemidefRpow_mul_posSemidefRpow hPz.posSemidef, add_neg_cancel,
    Matrix.posSemidefRpow_zero_of_posDef hPz]

theorem mobilityInvSqrt_mul_sqrt {Pz : Matrix (Fin q) (Fin q) ℝ} (hPz : Pz.PosDef) :
    mobilityInvSqrt Pz * mobilitySqrt Pz = 1 := by
  rw [mobilityInvSqrt_def, mobilitySqrt_def,
    Matrix.posSemidefRpow_mul_posSemidefRpow hPz.posSemidef, neg_add_cancel,
    Matrix.posSemidefRpow_zero_of_posDef hPz]

theorem mobilityInvSqrt_mul_self {Pz : Matrix (Fin q) (Fin q) ℝ} (hPz : Pz.PosDef) :
    mobilityInvSqrt Pz * mobilityInvSqrt Pz = Pz⁻¹ := by
  have hdet : IsUnit Pz.det := (Matrix.isUnit_iff_isUnit_det Pz).mp hPz.isUnit
  have hmul : (mobilityInvSqrt Pz * mobilityInvSqrt Pz) * Pz = 1 := by
    calc (mobilityInvSqrt Pz * mobilityInvSqrt Pz) * Pz
        = (mobilityInvSqrt Pz * mobilityInvSqrt Pz) * (mobilitySqrt Pz * mobilitySqrt Pz) := by
          rw [mobilitySqrt_mul_self hPz]
      _ = mobilityInvSqrt Pz * (mobilityInvSqrt Pz * mobilitySqrt Pz) * mobilitySqrt Pz := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mobilityInvSqrt_mul_sqrt hPz, Matrix.mul_one, mobilityInvSqrt_mul_sqrt hPz]
  calc mobilityInvSqrt Pz * mobilityInvSqrt Pz
      = (mobilityInvSqrt Pz * mobilityInvSqrt Pz) * (Pz * Pz⁻¹) := by
        rw [Matrix.mul_nonsing_inv Pz hdet, Matrix.mul_one]
    _ = Pz⁻¹ := by rw [← Matrix.mul_assoc, hmul, Matrix.one_mul]

/-- Transformed constraint function `h̃(ξ) = f(P_z^{1/2} ξ)` in whitened coordinates `ξ ∈ ℝ^q`. -/
noncomputable def mobilityTransformedFun (Pz : Matrix (Fin q) (Fin q) ℝ)
    (f : EuclideanSpace ℝ (Fin q) → ℝ) (ξ : EuclideanSpace ℝ (Fin q)) : ℝ :=
  f (WithLp.toLp 2 (mobilitySqrt Pz *ᵥ ξ.ofLp))

/-- Definitional unfolding of `mobilityTransformedFun`. -/
theorem mobilityTransformedFun_def (Pz : Matrix (Fin q) (Fin q) ℝ)
    (f : EuclideanSpace ℝ (Fin q) → ℝ) (ξ : EuclideanSpace ℝ (Fin q)) :
    mobilityTransformedFun Pz f ξ = f (WithLp.toLp 2 (mobilitySqrt Pz *ᵥ ξ.ofLp)) := by rfl

@[simp]
theorem mobilityTransformedFun_apply (Pz : Matrix (Fin q) (Fin q) ℝ)
    (f : EuclideanSpace ℝ (Fin q) → ℝ) (ξ : EuclideanSpace ℝ (Fin q)) :
    mobilityTransformedFun Pz f ξ = f (WithLp.toLp 2 (mobilitySqrt Pz *ᵥ ξ.ofLp)) := by rfl

/-- Convexity of `f` on `ℝ^q` is preserved under `mobilityTransformedFun Pz f`. -/
theorem convexOn_mobilityTransformedFun (Pz : Matrix (Fin q) (Fin q) ℝ)
    {f : EuclideanSpace ℝ (Fin q) → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    ConvexOn ℝ Set.univ (mobilityTransformedFun Pz f) := by
  refine ⟨convex_univ, fun ξ₁ _ ξ₂ _ a b ha hb hab ↦ ?_⟩
  have hlin : (WithLp.toLp 2 (mobilitySqrt Pz *ᵥ (a • ξ₁ + b • ξ₂).ofLp) :
      EuclideanSpace ℝ (Fin q)) =
      a • WithLp.toLp 2 (mobilitySqrt Pz *ᵥ ξ₁.ofLp) +
        b • WithLp.toLp 2 (mobilitySqrt Pz *ᵥ ξ₂.ofLp) := by
    ext j
    change (mobilitySqrt Pz *ᵥ (a • ξ₁.ofLp + b • ξ₂.ofLp)) j = _
    rw [mulVec_add, mulVec_smul, mulVec_smul]; rfl
  rw [mobilityTransformedFun_apply, hlin]
  exact hf.2 (mem_univ _) (mem_univ _) ha hb hab

/-- Subgradient transformation: if `a ∈ ∂f(P_z^{1/2} ξ)`, then
`P_z^{1/2} a ∈ ∂(mobilityTransformedFun Pz f)(ξ)`. -/
theorem mem_hilbertSubdiff_mobilityTransformedFun (Pz : Matrix (Fin q) (Fin q) ℝ)
    {f : EuclideanSpace ℝ (Fin q) → ℝ} {ξ a : EuclideanSpace ℝ (Fin q)}
    (ha : a ∈ Optimization.hilbertSubdiff f (WithLp.toLp 2 (mobilitySqrt Pz *ᵥ ξ.ofLp))) :
    WithLp.toLp 2 (mobilitySqrt Pz *ᵥ a.ofLp) ∈
      Optimization.hilbertSubdiff (mobilityTransformedFun Pz f) ξ := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro ξ'
  have hstep := Optimization.mem_hilbertSubdiff_iff.mp ha
    (WithLp.toLp 2 (mobilitySqrt Pz *ᵥ ξ'.ofLp))
  have hdiff := toLp_mulVec_sub (mobilitySqrt Pz) ξ' ξ
  have hinner : ⟪WithLp.toLp 2 (mobilitySqrt Pz *ᵥ a.ofLp), ξ' - ξ⟫_ℝ =
      ⟪a, WithLp.toLp 2 (mobilitySqrt Pz *ᵥ ξ'.ofLp) -
        WithLp.toLp 2 (mobilitySqrt Pz *ᵥ ξ.ofLp)⟫_ℝ := by
    calc ⟪WithLp.toLp 2 (mobilitySqrt Pz *ᵥ a.ofLp), ξ' - ξ⟫_ℝ
        = ((mobilitySqrt Pz)ᵀ *ᵥ a.ofLp) ⬝ᵥ (ξ' - ξ).ofLp := by
          rw [inner_toLp_left, (isSymm_mobilitySqrt Pz).eq]
      _ = ⟪a, WithLp.toLp 2 (mobilitySqrt Pz *ᵥ ξ'.ofLp) -
            WithLp.toLp 2 (mobilitySqrt Pz *ᵥ ξ.ofLp)⟫_ℝ := by
          rw [dotProduct_transpose_mulVec, ← inner_toLp_right, ← hdiff]
  simpa only [mobilityTransformedFun_apply, hinner] using hstep

/-- Pointwise metric identity `‖ξ - P_z^{-1/2} z⋆‖ = √((z - z⋆)ᵀ P_z⁻¹ (z - z⋆))` for
`z = P_z^{1/2} ξ`. -/
theorem norm_sub_mobilityInvSqrt_eq {Pz : Matrix (Fin q) (Fin q) ℝ} (hPz : Pz.PosDef)
    (ξ zStar : EuclideanSpace ℝ (Fin q)) :
    let z : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (mobilitySqrt Pz *ᵥ ξ.ofLp)
    ‖ξ - WithLp.toLp 2 (mobilityInvSqrt Pz *ᵥ zStar.ofLp)‖ =
      Real.sqrt ((z - zStar).ofLp ⬝ᵥ (Pz⁻¹ *ᵥ (z - zStar).ofLp)) := by
  intro z
  have hξ : mobilityInvSqrt Pz *ᵥ z.ofLp = ξ.ofLp := by
    change mobilityInvSqrt Pz *ᵥ (mobilitySqrt Pz *ᵥ ξ.ofLp) = ξ.ofLp
    rw [mulVec_mulVec, mobilityInvSqrt_mul_sqrt hPz, one_mulVec]
  have hsub : ξ - WithLp.toLp 2 (mobilityInvSqrt Pz *ᵥ zStar.ofLp) =
      WithLp.toLp 2 (mobilityInvSqrt Pz *ᵥ (z - zStar).ofLp) := by
    ext j
    change ξ.ofLp j - (mobilityInvSqrt Pz *ᵥ zStar.ofLp) j =
      (mobilityInvSqrt Pz *ᵥ (z.ofLp - zStar.ofLp)) j
    rw [mulVec_sub, hξ]; rfl
  have hsq : ‖ξ - WithLp.toLp 2 (mobilityInvSqrt Pz *ᵥ zStar.ofLp)‖ ^ 2 =
      (z - zStar).ofLp ⬝ᵥ (Pz⁻¹ *ᵥ (z - zStar).ofLp) := by
    calc ‖ξ - WithLp.toLp 2 (mobilityInvSqrt Pz *ᵥ zStar.ofLp)‖ ^ 2
        = ((mobilityInvSqrt Pz)ᵀ *ᵥ (z - zStar).ofLp) ⬝ᵥ
            (mobilityInvSqrt Pz *ᵥ (z - zStar).ofLp) := by
          rw [hsub, norm_sq_toLp_eq_dotProduct, (isSymm_mobilityInvSqrt Pz).eq]
      _ = (z - zStar).ofLp ⬝ᵥ (Pz⁻¹ *ᵥ (z - zStar).ofLp) := by
          rw [dotProduct_transpose_mulVec, mulVec_mulVec, mobilityInvSqrt_mul_self hPz]
  rw [← Real.sqrt_sq (norm_nonneg (ξ - WithLp.toLp 2 (mobilityInvSqrt Pz *ᵥ zStar.ofLp))), hsq]

/-- Set-distance identity `dist(ξ, P_z^{-1/2} Ω) = inf_{z⋆ ∈ Ω} ‖z - z⋆‖_{P_z⁻¹}` for
`z = P_z^{1/2} ξ` and nonempty `Ω`. -/
theorem infDist_mobilityInvSqrt_image_eq {Pz : Matrix (Fin q) (Fin q) ℝ} (hPz : Pz.PosDef)
    {Ω : Set (EuclideanSpace ℝ (Fin q))} (hΩ : Ω.Nonempty) (ξ : EuclideanSpace ℝ (Fin q)) :
    let z : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (mobilitySqrt Pz *ᵥ ξ.ofLp)
    Metric.infDist ξ ((fun w ↦ WithLp.toLp 2 (mobilityInvSqrt Pz *ᵥ w.ofLp)) '' Ω) =
      sInf ((fun zStar ↦ Real.sqrt ((z - zStar).ofLp ⬝ᵥ (Pz⁻¹ *ᵥ (z - zStar).ofLp))) '' Ω) := by
  intro z
  let f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) :=
    fun w ↦ WithLp.toLp 2 (mobilityInvSqrt Pz *ᵥ w.ofLp)
  have himg_ne : ((dist ξ ·) '' (f '' Ω)).Nonempty := (hΩ.image f).image (dist ξ ·)
  rw [← (Metric.isGLB_infDist (hΩ.image f)).csInf_eq himg_ne, ← Set.image_comp]
  congr 1
  refine Set.image_congr fun zStar _ ↦ ?_
  simp only [Function.comp_apply, dist_eq_norm]
  exact norm_sub_mobilityInvSqrt_eq hPz ξ zStar

/-- Invertibility of `P_z^{1/2}` makes feasible-point sequence convergence equivalent in whitened
coordinates `ξ^k` and reduced coordinates `z^k = P_z^{1/2} ξ^k`. -/
theorem tendsto_mobilitySqrt_iff {Pz : Matrix (Fin q) (Fin q) ℝ} (hPz : Pz.PosDef)
    (Ω : Set (EuclideanSpace ℝ (Fin q))) (ξSeq : ℕ → EuclideanSpace ℝ (Fin q))
    (ξStar : EuclideanSpace ℝ (Fin q)) :
    (Tendsto ξSeq atTop (𝓝 ξStar) ∧
        ξStar ∈ (fun w : EuclideanSpace ℝ (Fin q) ↦
          WithLp.toLp 2 (mobilityInvSqrt Pz *ᵥ w.ofLp)) '' Ω) ↔
      (Tendsto (fun k ↦ WithLp.toLp 2 (mobilitySqrt Pz *ᵥ (ξSeq k).ofLp)) atTop
          (𝓝 (WithLp.toLp 2 (mobilitySqrt Pz *ᵥ ξStar.ofLp))) ∧
        WithLp.toLp 2 (mobilitySqrt Pz *ᵥ ξStar.ofLp) ∈ Ω) := by
  let L₁ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (mobilitySqrt Pz) : _ → _)
  let L₂ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (mobilityInvSqrt Pz) : _ → _)
  have hL₁_eq : ∀ v : EuclideanSpace ℝ (Fin q),
      WithLp.toLp 2 (mobilitySqrt Pz *ᵥ v.ofLp) = L₁ v := fun _ ↦ rfl
  have hL₂_eq : ∀ v : EuclideanSpace ℝ (Fin q),
      WithLp.toLp 2 (mobilityInvSqrt Pz *ᵥ v.ofLp) = L₂ v := fun _ ↦ rfl
  have h21 : ∀ v, L₂ (L₁ v) = v := fun v ↦ by
    apply WithLp.ofLp_injective 2
    change mobilityInvSqrt Pz *ᵥ (mobilitySqrt Pz *ᵥ v.ofLp) = v.ofLp
    rw [mulVec_mulVec, mobilityInvSqrt_mul_sqrt hPz, one_mulVec]
  have h12 : ∀ w, L₁ (L₂ w) = w := fun w ↦ by
    apply WithLp.ofLp_injective 2
    change mobilitySqrt Pz *ᵥ (mobilityInvSqrt Pz *ᵥ w.ofLp) = w.ofLp
    rw [mulVec_mulVec, mobilitySqrt_mul_invSqrt hPz, one_mulVec]
  have hcont₁ : Continuous L₁ := (Matrix.toEuclideanCLM (𝕜 := ℝ) (mobilitySqrt Pz)).continuous
  have hcont₂ : Continuous L₂ := (Matrix.toEuclideanCLM (𝕜 := ℝ) (mobilityInvSqrt Pz)).continuous
  simp_rw [hL₁_eq, hL₂_eq]
  constructor
  · rintro ⟨htend, w, hw, rfl⟩
    exact ⟨(hcont₁.tendsto _).comp htend, by rwa [h12]⟩
  · rintro ⟨htend, hmem⟩
    refine ⟨?_, L₁ ξStar, hmem, h21 ξStar⟩
    have hcomp := (hcont₂.tendsto (L₁ ξStar)).comp htend
    simpa only [Function.comp_def, h21] using hcomp

/-- Rectangular mobility factor `R = Nᵀ diag(√p) ∈ ℝ^{q × n}`. -/
noncomputable def rectFactor (N : Matrix (Fin n) (Fin q) ℝ) (p : Fin n → ℝ) :
    Matrix (Fin q) (Fin n) ℝ :=
  Nᵀ * Matrix.diagonal (fun j ↦ Real.sqrt (p j))

/-- Definitional unfolding of `rectFactor`. -/
theorem rectFactor_def (N : Matrix (Fin n) (Fin q) ℝ) (p : Fin n → ℝ) :
    rectFactor N p = Nᵀ * Matrix.diagonal (fun j ↦ Real.sqrt (p j)) := by rfl

/-- Factorization identity `R Rᵀ = Nᵀ diag(p) N = P_z` when `p ≥ 0`. -/
theorem rectFactor_mul_transpose (N : Matrix (Fin n) (Fin q) ℝ) {p : Fin n → ℝ}
    (hp : ∀ j, 0 ≤ p j) :
    rectFactor N p * (rectFactor N p)ᵀ = reducedMobility N p := by
  rw [rectFactor_def, reducedMobility_def, transpose_mul, transpose_transpose, diagonal_transpose]
  have hdiag : Matrix.diagonal (fun j ↦ Real.sqrt (p j) * Real.sqrt (p j)) =
      Matrix.diagonal p := by
    congr 1; ext j; exact Real.mul_self_sqrt (hp j)
  calc Nᵀ * Matrix.diagonal (fun j ↦ Real.sqrt (p j)) *
          (Matrix.diagonal (fun j ↦ Real.sqrt (p j)) * N)
      = Nᵀ * (Matrix.diagonal (fun j ↦ Real.sqrt (p j)) *
          Matrix.diagonal (fun j ↦ Real.sqrt (p j))) * N := by
        simp only [Matrix.mul_assoc]
    _ = Nᵀ * Matrix.diagonal p * N := by rw [diagonal_mul_diagonal, hdiag]

/-- Minimum-Euclidean-norm lifted vector `Δν⋆ = Rᵀ P_z⁻¹ Δz` representing `Δz` via `R Δν⋆ = Δz`. -/
noncomputable def minNormRepVec (R : Matrix (Fin q) (Fin n) ℝ) (Pz : Matrix (Fin q) (Fin q) ℝ)
    (Δz : Fin q → ℝ) : Fin n → ℝ :=
  Rᵀ *ᵥ (Pz⁻¹ *ᵥ Δz)

/-- Definitional unfolding of `minNormRepVec`. -/
theorem minNormRepVec_def (R : Matrix (Fin q) (Fin n) ℝ) (Pz : Matrix (Fin q) (Fin q) ℝ)
    (Δz : Fin q → ℝ) :
    minNormRepVec R Pz Δz = Rᵀ *ᵥ (Pz⁻¹ *ᵥ Δz) := by rfl

/-- Exact representation `R Δν⋆ = Δz` when `R Rᵀ = P_z` and `P_z ≻ 0`. -/
theorem mulVec_minNormRepVec {R : Matrix (Fin q) (Fin n) ℝ} {Pz : Matrix (Fin q) (Fin q) ℝ}
    (hR : R * Rᵀ = Pz) (hPz : Pz.PosDef) (Δz : Fin q → ℝ) :
    R *ᵥ minNormRepVec R Pz Δz = Δz := by
  have hdet : IsUnit Pz.det := (Matrix.isUnit_iff_isUnit_det Pz).mp hPz.isUnit
  rw [minNormRepVec_def, mulVec_mulVec, hR, mulVec_mulVec, Matrix.mul_nonsing_inv Pz hdet,
    one_mulVec]

/-- Attained quadratic cost `(1/2) ‖Δν⋆‖² = (1/2) Δzᵀ P_z⁻¹ Δz`. -/
theorem half_dotProduct_minNormRepVec {R : Matrix (Fin q) (Fin n) ℝ}
    {Pz : Matrix (Fin q) (Fin q) ℝ} (hR : R * Rᵀ = Pz) (hPz : Pz.PosDef) (Δz : Fin q → ℝ) :
    (1 / 2 : ℝ) * (minNormRepVec R Pz Δz ⬝ᵥ minNormRepVec R Pz Δz) =
      (1 / 2 : ℝ) * (Δz ⬝ᵥ (Pz⁻¹ *ᵥ Δz)) := by
  have hdet : IsUnit Pz.det := (Matrix.isUnit_iff_isUnit_det Pz).mp hPz.isUnit
  congr 1
  rw [minNormRepVec_def, dotProduct_transpose_mulVec, mulVec_mulVec, hR, mulVec_mulVec,
    Matrix.mul_nonsing_inv Pz hdet, one_mulVec, dotProduct_comm]

/-- Minimum Euclidean representation cost: every `Δν` satisfying `R Δν = Δz` has
`(1/2) Δzᵀ P_z⁻¹ Δz ≤ (1/2) ‖Δν‖²`. -/
theorem half_weighted_le_half_dotProduct_of_mulVec_eq {R : Matrix (Fin q) (Fin n) ℝ}
    {Pz : Matrix (Fin q) (Fin q) ℝ} (hR : R * Rᵀ = Pz) (hPz : Pz.PosDef)
    {Δz : Fin q → ℝ} {Δν : Fin n → ℝ} (hΔν : R *ᵥ Δν = Δz) :
    (1 / 2 : ℝ) * (Δz ⬝ᵥ (Pz⁻¹ *ᵥ Δz)) ≤ (1 / 2 : ℝ) * (Δν ⬝ᵥ Δν) := by
  rw [← half_dotProduct_minNormRepVec hR hPz Δz]
  set νStar := minNormRepVec R Pz Δz
  have hortho : νStar ⬝ᵥ (Δν - νStar) = 0 := by
    change (Rᵀ *ᵥ (Pz⁻¹ *ᵥ Δz)) ⬝ᵥ (Δν - νStar) = 0
    rw [dotProduct_transpose_mulVec, mulVec_sub, hΔν, mulVec_minNormRepVec hR hPz Δz, sub_self,
      dotProduct_zero]
  have hpyth : Δν ⬝ᵥ Δν = νStar ⬝ᵥ νStar + (Δν - νStar) ⬝ᵥ (Δν - νStar) := by
    have hsplit : Δν = νStar + (Δν - νStar) := (add_sub_cancel νStar Δν).symm
    conv_lhs => rw [hsplit]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hortho,
      dotProduct_comm (Δν - νStar) νStar, hortho]
    ring
  have hrem : 0 ≤ (Δν - νStar) ⬝ᵥ (Δν - νStar) := by
    simpa only [dotProduct, sq] using Finset.sum_nonneg fun j _ ↦ sq_nonneg ((Δν - νStar) j)
  linarith

/-- Equivalence of Euclidean `Δν`-QP and weighted `Δz`-QP (forward direction): any minimizer `Δν`
of `(1/2) ‖ν‖²` over `{ν | A_B R ν + s_raw ≤ 0}` maps to a minimizer `Δz = R Δν` of
`(1/2) wᵀ P_z⁻¹ w` over `{w | A_B w + s_raw ≤ 0}` with identical optimal objective value. -/
theorem weightedQP_isMinOn_of_euclideanQP {R : Matrix (Fin q) (Fin n) ℝ}
    {Pz : Matrix (Fin q) (Fin q) ℝ} (hR : R * Rᵀ = Pz) (hPz : Pz.PosDef)
    (A_B : Matrix (Fin b) (Fin q) ℝ) (sRaw : Fin b → ℝ) {Δν : Fin n → ℝ}
    (hfeas : ∀ j, ((A_B * R) *ᵥ Δν) j + sRaw j ≤ 0)
    (hmin : IsMinOn (fun ν : Fin n → ℝ ↦ (1 / 2 : ℝ) * (ν ⬝ᵥ ν))
      {ν | ∀ j, ((A_B * R) *ᵥ ν) j + sRaw j ≤ 0} Δν) :
    let Δz := R *ᵥ Δν
    (∀ j, (A_B *ᵥ Δz) j + sRaw j ≤ 0) ∧
      IsMinOn (fun w : Fin q → ℝ ↦ (1 / 2 : ℝ) * (w ⬝ᵥ (Pz⁻¹ *ᵥ w)))
        {w | ∀ j, (A_B *ᵥ w) j + sRaw j ≤ 0} Δz ∧
      (1 / 2 : ℝ) * (Δz ⬝ᵥ (Pz⁻¹ *ᵥ Δz)) = (1 / 2 : ℝ) * (Δν ⬝ᵥ Δν) := by
  intro Δz
  have hfeas_z : ∀ j, (A_B *ᵥ Δz) j + sRaw j ≤ 0 := fun j ↦ by
    simpa only [Δz, mulVec_mulVec] using hfeas j
  have hlift_feas : ∀ w : Fin q → ℝ, (∀ j, (A_B *ᵥ w) j + sRaw j ≤ 0) →
      minNormRepVec R Pz w ∈ {ν : Fin n → ℝ | ∀ j, ((A_B * R) *ᵥ ν) j + sRaw j ≤ 0} := by
    intro w hw j
    rw [← mulVec_mulVec, mulVec_minNormRepVec hR hPz w]
    exact hw j
  have hle₁ : (1 / 2 : ℝ) * (Δz ⬝ᵥ (Pz⁻¹ *ᵥ Δz)) ≤ (1 / 2 : ℝ) * (Δν ⬝ᵥ Δν) :=
    half_weighted_le_half_dotProduct_of_mulVec_eq hR hPz rfl
  have hle₂ : (1 / 2 : ℝ) * (Δν ⬝ᵥ Δν) ≤ (1 / 2 : ℝ) * (Δz ⬝ᵥ (Pz⁻¹ *ᵥ Δz)) := by
    rw [← half_dotProduct_minNormRepVec hR hPz Δz]
    exact hmin (hlift_feas Δz hfeas_z)
  have hobj_eq : (1 / 2 : ℝ) * (Δz ⬝ᵥ (Pz⁻¹ *ᵥ Δz)) = (1 / 2 : ℝ) * (Δν ⬝ᵥ Δν) :=
    le_antisymm hle₁ hle₂
  refine ⟨hfeas_z, ?_, hobj_eq⟩
  intro w hw
  calc (1 / 2 : ℝ) * (Δz ⬝ᵥ (Pz⁻¹ *ᵥ Δz))
      = (1 / 2 : ℝ) * (Δν ⬝ᵥ Δν) := hobj_eq
    _ ≤ (1 / 2 : ℝ) * (minNormRepVec R Pz w ⬝ᵥ minNormRepVec R Pz w) := hmin (hlift_feas w hw)
    _ = (1 / 2 : ℝ) * (w ⬝ᵥ (Pz⁻¹ *ᵥ w)) := half_dotProduct_minNormRepVec hR hPz w

/-- Equivalence of weighted `Δz`-QP and Euclidean `Δν`-QP (converse direction): any minimizer `Δz`
of `(1/2) wᵀ P_z⁻¹ w` over `{w | A_B w + s_raw ≤ 0}` lifts via `Δν⋆ = Rᵀ P_z⁻¹ Δz` to a minimizer
of `(1/2) ‖ν‖²` over `{ν | A_B R ν + s_raw ≤ 0}` with identical optimal objective value. -/
theorem euclideanQP_isMinOn_of_weightedQP {R : Matrix (Fin q) (Fin n) ℝ}
    {Pz : Matrix (Fin q) (Fin q) ℝ} (hR : R * Rᵀ = Pz) (hPz : Pz.PosDef)
    (A_B : Matrix (Fin b) (Fin q) ℝ) (sRaw : Fin b → ℝ) {Δz : Fin q → ℝ}
    (hfeas : ∀ j, (A_B *ᵥ Δz) j + sRaw j ≤ 0)
    (hmin : IsMinOn (fun w : Fin q → ℝ ↦ (1 / 2 : ℝ) * (w ⬝ᵥ (Pz⁻¹ *ᵥ w)))
      {w | ∀ j, (A_B *ᵥ w) j + sRaw j ≤ 0} Δz) :
    let ΔνStar := minNormRepVec R Pz Δz
    R *ᵥ ΔνStar = Δz ∧
      (∀ j, ((A_B * R) *ᵥ ΔνStar) j + sRaw j ≤ 0) ∧
      IsMinOn (fun ν : Fin n → ℝ ↦ (1 / 2 : ℝ) * (ν ⬝ᵥ ν))
        {ν | ∀ j, ((A_B * R) *ᵥ ν) j + sRaw j ≤ 0} ΔνStar ∧
      (1 / 2 : ℝ) * (ΔνStar ⬝ᵥ ΔνStar) = (1 / 2 : ℝ) * (Δz ⬝ᵥ (Pz⁻¹ *ᵥ Δz)) := by
  intro ΔνStar
  have hrep : R *ᵥ ΔνStar = Δz := mulVec_minNormRepVec hR hPz Δz
  have hfeas_ν : ∀ j, ((A_B * R) *ᵥ ΔνStar) j + sRaw j ≤ 0 := fun j ↦ by
    rw [← mulVec_mulVec, hrep]; exact hfeas j
  have hobj_eq : (1 / 2 : ℝ) * (ΔνStar ⬝ᵥ ΔνStar) = (1 / 2 : ℝ) * (Δz ⬝ᵥ (Pz⁻¹ *ᵥ Δz)) :=
    half_dotProduct_minNormRepVec hR hPz Δz
  refine ⟨hrep, hfeas_ν, ?_, hobj_eq⟩
  intro ν hν
  have hw_feas : R *ᵥ ν ∈ {w : Fin q → ℝ | ∀ j, (A_B *ᵥ w) j + sRaw j ≤ 0} := fun j ↦ by
    simpa only [mulVec_mulVec] using hν j
  calc (1 / 2 : ℝ) * (ΔνStar ⬝ᵥ ΔνStar)
      = (1 / 2 : ℝ) * (Δz ⬝ᵥ (Pz⁻¹ *ᵥ Δz)) := hobj_eq
    _ ≤ (1 / 2 : ℝ) * ((R *ᵥ ν) ⬝ᵥ (Pz⁻¹ *ᵥ (R *ᵥ ν))) := hmin hw_feas
    _ ≤ (1 / 2 : ℝ) * (ν ⬝ᵥ ν) := half_weighted_le_half_dotProduct_of_mulVec_eq hR hPz rfl

/-- Closed-form single-row weighted exact displacement
`Δz_i = -([l_i]_+ / (a_iᵀ P_z a_i)) P_z a_i`. -/
noncomputable def singleRowWeightedDisp (Pz : Matrix (Fin q) (Fin q) ℝ) (a_i : Fin q → ℝ)
    (l_i : ℝ) : Fin q → ℝ :=
  -(max 0 l_i / (a_i ⬝ᵥ (Pz *ᵥ a_i))) • (Pz *ᵥ a_i)

/-- Definitional unfolding of `singleRowWeightedDisp`. -/
theorem singleRowWeightedDisp_def (Pz : Matrix (Fin q) (Fin q) ℝ) (a_i : Fin q → ℝ) (l_i : ℝ) :
    singleRowWeightedDisp Pz a_i l_i =
      -(max 0 l_i / (a_i ⬝ᵥ (Pz *ᵥ a_i))) • (Pz *ᵥ a_i) := by rfl

/-- For `P_z ≻ 0` and `a_i ≠ 0`, `singleRowWeightedDisp Pz a_i l_i` satisfies `a_iᵀ Δz_i + l_i ≤ 0`
and globally minimizes `(1/2) Δzᵀ P_z⁻¹ Δz` over `{Δz | a_iᵀ Δz + l_i ≤ 0}`. -/
theorem singleRowWeightedDisp_feasible_and_isMinOn {Pz : Matrix (Fin q) (Fin q) ℝ}
    (hPz : Pz.PosDef) {a_i : Fin q → ℝ} (ha : a_i ≠ 0) (l_i : ℝ) :
    let Δz_i := singleRowWeightedDisp Pz a_i l_i
    a_i ⬝ᵥ Δz_i + l_i ≤ 0 ∧
      IsMinOn (fun Δz : Fin q → ℝ ↦ (1 / 2 : ℝ) * (Δz ⬝ᵥ (Pz⁻¹ *ᵥ Δz)))
        {Δz | a_i ⬝ᵥ Δz + l_i ≤ 0} Δz_i := by
  intro Δz_i
  have hqa_pos : 0 < a_i ⬝ᵥ (Pz *ᵥ a_i) := by
    simpa only [star_trivial] using (posDef_iff_dotProduct_mulVec.mp hPz).2 ha
  have hdot_i : a_i ⬝ᵥ Δz_i = -max 0 l_i := by
    dsimp only [Δz_i]
    rw [singleRowWeightedDisp_def, dotProduct_smul, smul_eq_mul, neg_mul,
      div_mul_cancel₀ _ hqa_pos.ne']
  have hfeas_i : a_i ⬝ᵥ Δz_i + l_i ≤ 0 := by
    rw [hdot_i]; linarith [le_max_right (0 : ℝ) l_i]
  refine ⟨hfeas_i, ?_⟩
  rw [isMinOn_iff]
  intro Δz hΔz
  have hdet : IsUnit Pz.det := (Matrix.isUnit_iff_isUnit_det Pz).mp hPz.isUnit
  have hinv_symm : (Pz⁻¹).IsSymm := hPz.inv.isHermitian.isSymm
  have hinv_psd : (Pz⁻¹).PosSemidef := hPz.inv.posSemidef
  have hstat : Pz⁻¹ *ᵥ Δz_i = -(max 0 l_i / (a_i ⬝ᵥ (Pz *ᵥ a_i))) • a_i := by
    dsimp only [Δz_i]
    rw [singleRowWeightedDisp_def, mulVec_smul, mulVec_mulVec, Matrix.nonsing_inv_mul Pz hdet,
      one_mulVec]
  set d := Δz - Δz_i
  have hd_nonneg : 0 ≤ d ⬝ᵥ (Pz⁻¹ *ᵥ d) := by
    simpa only [star_trivial] using hinv_psd.dotProduct_mulVec_nonneg d
  have hquad_expand : Δz ⬝ᵥ (Pz⁻¹ *ᵥ Δz) - Δz_i ⬝ᵥ (Pz⁻¹ *ᵥ Δz_i) =
      2 * ((Pz⁻¹ *ᵥ Δz_i) ⬝ᵥ d) + d ⬝ᵥ (Pz⁻¹ *ᵥ d) := by
    have hsplit : Δz = Δz_i + d := (add_sub_cancel Δz_i Δz).symm
    have hsym_d : Δz_i ⬝ᵥ (Pz⁻¹ *ᵥ d) = (Pz⁻¹ *ᵥ Δz_i) ⬝ᵥ d := by
      calc Δz_i ⬝ᵥ (Pz⁻¹ *ᵥ d)
          = ((Pz⁻¹)ᵀ *ᵥ Δz_i) ⬝ᵥ d := (dotProduct_transpose_mulVec _ _ _).symm
        _ = (Pz⁻¹ *ᵥ Δz_i) ⬝ᵥ d := by rw [hinv_symm.eq]
    conv_lhs => rw [hsplit]
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsym_d,
      dotProduct_comm d (Pz⁻¹ *ᵥ Δz_i)]
    ring
  have hcross_nonneg : 0 ≤ (Pz⁻¹ *ᵥ Δz_i) ⬝ᵥ d := by
    rw [hstat, smul_dotProduct, smul_eq_mul]
    have hd_dot : a_i ⬝ᵥ d = a_i ⬝ᵥ Δz + max 0 l_i := by
      simp only [d, dotProduct_sub, hdot_i]; ring
    rw [hd_dot]
    by_cases hl : l_i ≤ 0
    · simp [max_eq_left hl]
    · push Not at hl
      rw [max_eq_right hl.le]
      have hcoef : -(l_i / (a_i ⬝ᵥ (Pz *ᵥ a_i))) ≤ 0 :=
        neg_nonpos.mpr (div_nonneg hl.le hqa_pos.le)
      exact mul_nonneg_of_nonpos_of_nonpos hcoef hΔz
  linarith

/-- Square-root transformed row `a_sqrt = P_z^{1/2} a_i ∈ ℝ^q`. -/
noncomputable def sqrtTransformedRow (Pz : Matrix (Fin q) (Fin q) ℝ)
    (ai : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
  WithLp.toLp 2 (mobilitySqrt Pz *ᵥ ai.ofLp)

/-- Definitional unfolding of `sqrtTransformedRow`. -/
theorem sqrtTransformedRow_def (Pz : Matrix (Fin q) (Fin q) ℝ) (ai : EuclideanSpace ℝ (Fin q)) :
    sqrtTransformedRow Pz ai = WithLp.toLp 2 (mobilitySqrt Pz *ᵥ ai.ofLp) := by rfl

@[simp]
theorem sqrtTransformedRow_apply (Pz : Matrix (Fin q) (Fin q) ℝ) (ai : EuclideanSpace ℝ (Fin q))
    (k : Fin q) :
    sqrtTransformedRow Pz ai k = (mobilitySqrt Pz *ᵥ ai.ofLp) k := by rfl

/-- Rectangular-factor transformed row `a_rect = Rᵀ a_i ∈ ℝ^n`. -/
def rectTransformedRow (R : Matrix (Fin q) (Fin n) ℝ) (ai : EuclideanSpace ℝ (Fin q)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Rᵀ *ᵥ ai.ofLp)

/-- Definitional unfolding of `rectTransformedRow`. -/
theorem rectTransformedRow_def (R : Matrix (Fin q) (Fin n) ℝ) (ai : EuclideanSpace ℝ (Fin q)) :
    rectTransformedRow R ai = WithLp.toLp 2 (Rᵀ *ᵥ ai.ofLp) := by rfl

@[simp]
theorem rectTransformedRow_apply (R : Matrix (Fin q) (Fin n) ℝ) (ai : EuclideanSpace ℝ (Fin q))
    (k : Fin n) :
    rectTransformedRow R ai k = (Rᵀ *ᵥ ai.ofLp) k := by rfl

/-- Pairwise inner products of `P_z^{1/2}`-transformed rows and `Rᵀ`-transformed rows both equal
`a_iᵀ P_z a_j`. -/
theorem inner_sqrtTransformedRow_eq_rectTransformedRow {Pz : Matrix (Fin q) (Fin q) ℝ}
    {R : Matrix (Fin q) (Fin n) ℝ} (hPz : Pz.PosDef) (hR : R * Rᵀ = Pz)
    (ai aj : EuclideanSpace ℝ (Fin q)) :
    ⟪sqrtTransformedRow Pz ai, sqrtTransformedRow Pz aj⟫_ℝ = ai.ofLp ⬝ᵥ (Pz *ᵥ aj.ofLp) ∧
      ai.ofLp ⬝ᵥ (Pz *ᵥ aj.ofLp) = ⟪rectTransformedRow R ai, rectTransformedRow R aj⟫_ℝ := by
  refine ⟨?_, ?_⟩
  · calc ⟪sqrtTransformedRow Pz ai, sqrtTransformedRow Pz aj⟫_ℝ
        = ((mobilitySqrt Pz)ᵀ *ᵥ ai.ofLp) ⬝ᵥ (mobilitySqrt Pz *ᵥ aj.ofLp) := by
          rw [sqrtTransformedRow_def, sqrtTransformedRow_def, inner_toLp_toLp,
            (isSymm_mobilitySqrt Pz).eq]
      _ = ai.ofLp ⬝ᵥ (Pz *ᵥ aj.ofLp) := by
          rw [dotProduct_transpose_mulVec, mulVec_mulVec, mobilitySqrt_mul_self hPz]
  · symm
    rw [rectTransformedRow_def, rectTransformedRow_def, inner_toLp_toLp,
      dotProduct_transpose_mulVec, mulVec_mulVec, hR]

/-- Row norms of `P_z^{1/2} a_i` and `Rᵀ a_i` agree and equal `√(a_iᵀ P_z a_i)`. -/
theorem norm_sqrtTransformedRow_eq_rectTransformedRow {Pz : Matrix (Fin q) (Fin q) ℝ}
    {R : Matrix (Fin q) (Fin n) ℝ} (hPz : Pz.PosDef) (hR : R * Rᵀ = Pz)
    (ai : EuclideanSpace ℝ (Fin q)) :
    ‖sqrtTransformedRow Pz ai‖ = ‖rectTransformedRow R ai‖ ∧
      ‖rectTransformedRow R ai‖ = Real.sqrt (ai.ofLp ⬝ᵥ (Pz *ᵥ ai.ofLp)) := by
  obtain ⟨h1, h2⟩ := inner_sqrtTransformedRow_eq_rectTransformedRow hPz hR ai ai
  have hn1 : ‖sqrtTransformedRow Pz ai‖ = Real.sqrt (ai.ofLp ⬝ᵥ (Pz *ᵥ ai.ofLp)) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, h1]
  have hn2 : ‖rectTransformedRow R ai‖ = Real.sqrt (ai.ofLp ⬝ᵥ (Pz *ᵥ ai.ofLp)) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, ← h2]
  exact ⟨hn1.trans hn2.symm, hn2⟩

private lemma normDenom_sqrtTransformedRow_eq {Pz : Matrix (Fin q) (Fin q) ℝ}
    {R : Matrix (Fin q) (Fin n) ℝ} (hPz : Pz.PosDef) (hR : R * Rᵀ = Pz) (ε : ℝ)
    (ai : EuclideanSpace ℝ (Fin q)) :
    normDenom ε (sqrtTransformedRow Pz ai) = normDenom ε (rectTransformedRow R ai) := by
  rw [normDenom_def, normDenom_def, (norm_sqrtTransformedRow_eq_rectTransformedRow hPz hR ai).1]

/-- Normalized residual scores agree identically under `P_z^{1/2}` and `Rᵀ` row representations. -/
theorem normalizedResidual_sqrtTransformedRow_eq {Pz : Matrix (Fin q) (Fin q) ℝ}
    {R : Matrix (Fin q) (Fin n) ℝ} (hPz : Pz.PosDef) (hR : R * Rᵀ = Pz) (ε hval : ℝ)
    (ai : EuclideanSpace ℝ (Fin q)) :
    normalizedResidual ε hval (sqrtTransformedRow Pz ai) =
      normalizedResidual ε hval (rectTransformedRow R ai) := by
  rw [normalizedResidual_def, normalizedResidual_def, normDenom_sqrtTransformedRow_eq hPz hR ε ai]

/-- Normalized block Gram matrices agree identically under `P_z^{1/2}` and `Rᵀ` row
representations. -/
theorem gramMatrix_sqrtTransformedRow_eq {Pz : Matrix (Fin q) (Fin q) ℝ}
    {R : Matrix (Fin q) (Fin n) ℝ} (hPz : Pz.PosDef) (hR : R * Rᵀ = Pz) (ε : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin q)) (idx : Fin b → Fin m) :
    gramMatrix (blockMatrix (fullRowMatrix ε (fun i ↦ sqrtTransformedRow Pz (a i))) idx) =
      gramMatrix (blockMatrix (fullRowMatrix ε (fun i ↦ rectTransformedRow R (a i))) idx) := by
  rw [gramMatrix_def, gramMatrix_def]
  ext r₁ r₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, blockMatrix_apply, fullRowMatrix_apply]
  have hinner_norm : ⟪normalizedRow ε (sqrtTransformedRow Pz (a (idx r₁))),
      normalizedRow ε (sqrtTransformedRow Pz (a (idx r₂)))⟫_ℝ =
      ⟪normalizedRow ε (rectTransformedRow R (a (idx r₁))),
      normalizedRow ε (rectTransformedRow R (a (idx r₂)))⟫_ℝ := by
    rw [normalizedRow_def, normalizedRow_def, normalizedRow_def, normalizedRow_def,
      normDenom_sqrtTransformedRow_eq hPz hR ε (a (idx r₁)),
      normDenom_sqrtTransformedRow_eq hPz hR ε (a (idx r₂))]
    split_ifs with hd₁ hd₂
    · simp
    · simp
    · simp
    · obtain ⟨h1, h2⟩ := inner_sqrtTransformedRow_eq_rectTransformedRow hPz hR
        (a (idx r₁)) (a (idx r₂))
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_right, h1, h2]
  have hsum_eq_inner : ∀ {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)),
      (∑ l : Fin k, u l * v l) = ⟪u, v⟫_ℝ := fun u v ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hsum_eq_inner, hsum_eq_inner, hinner_norm]

private lemma dualPGDIter_congr_of_gram_eq {U₁ : Matrix (Fin b) (Fin q) ℝ}
    {U₂ : Matrix (Fin b) (Fin n) ℝ} {s₁ s₂ : Fin b → ℝ}
    (hG : gramMatrix U₁ = gramMatrix U₂) (hs : s₁ = s₂) (α : ℝ) (t : ℕ) :
    dualPGDIter U₁ s₁ α t = dualPGDIter U₂ s₂ α t := by
  induction t with
  | zero => rw [dualPGDIter_zero, dualPGDIter_zero]
  | succ t ih => rw [dualPGDIter_succ, dualPGDIter_succ, dualPGDStep_def, dualPGDStep_def, ih, hs,
      hG]

/-- Zero-initialized `T`-step Dual PGD produces identical dual iterates under `P_z^{1/2}` and `Rᵀ`
row representations. -/
theorem dualPGD_sqrtTransformedRow_eq {Pz : Matrix (Fin q) (Fin q) ℝ}
    {R : Matrix (Fin q) (Fin n) ℝ} (hPz : Pz.PosDef) (hR : R * Rᵀ = Pz) (ε : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin q)) (hval : Fin m → ℝ) (idx : Fin b → Fin m)
    (α : ℝ) (T : ℕ) :
    let U_sqrt := blockMatrix (fullRowMatrix ε (fun i ↦ sqrtTransformedRow Pz (a i))) idx
    let U_rect := blockMatrix (fullRowMatrix ε (fun i ↦ rectTransformedRow R (a i))) idx
    let s_sqrt := blockVec (fun i ↦ normalizedResidual ε (hval i) (sqrtTransformedRow Pz (a i))) idx
    let s_rect := blockVec (fun i ↦ normalizedResidual ε (hval i) (rectTransformedRow R (a i))) idx
    dualPGD U_sqrt s_sqrt α T = dualPGD U_rect s_rect α T := by
  intro U_sqrt U_rect s_sqrt s_rect
  have hG : gramMatrix U_sqrt = gramMatrix U_rect :=
    gramMatrix_sqrtTransformedRow_eq hPz hR ε a idx
  have hs : s_sqrt = s_rect := by
    ext r
    simp only [s_sqrt, s_rect, blockVec_apply]
    exact normalizedResidual_sqrtTransformedRow_eq hPz hR ε (hval (idx r)) (a (idx r))
  rw [dualPGD_def, dualPGD_def, hG, dualPGDIter_congr_of_gram_eq hG hs α T]

/-- Mapped-back reduced-space displacements agree identically for any multiplier `λ`:
`P_z^{1/2} Δ_sqrt(λ) = R Δ_rect(λ)`, and in particular for the `T`-step Dual PGD outputs. -/
theorem primalDisp_sqrtTransformedRow_eq {Pz : Matrix (Fin q) (Fin q) ℝ}
    {R : Matrix (Fin q) (Fin n) ℝ} (hPz : Pz.PosDef) (hR : R * Rᵀ = Pz) (ε : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin q)) (idx : Fin b → Fin m) (lam : Fin b → ℝ) :
    let U_sqrt := blockMatrix (fullRowMatrix ε (fun i ↦ sqrtTransformedRow Pz (a i))) idx
    let U_rect := blockMatrix (fullRowMatrix ε (fun i ↦ rectTransformedRow R (a i))) idx
    mobilitySqrt Pz *ᵥ (primalDisp U_sqrt lam).ofLp =
      R *ᵥ (primalDisp U_rect lam).ofLp := by
  intro U_sqrt U_rect
  have hrow : ∀ r : Fin b,
      mobilitySqrt Pz *ᵥ (normalizedRow ε (sqrtTransformedRow Pz (a (idx r)))).ofLp =
        R *ᵥ (normalizedRow ε (rectTransformedRow R (a (idx r)))).ofLp := fun r ↦ by
    rw [normalizedRow_def, normalizedRow_def, normDenom_sqrtTransformedRow_eq hPz hR ε (a (idx r))]
    split_ifs with hd
    · simp
    · change mobilitySqrt Pz *ᵥ (_ • (mobilitySqrt Pz *ᵥ (a (idx r)).ofLp)) =
        R *ᵥ (_ • (Rᵀ *ᵥ (a (idx r)).ofLp))
      rw [mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec, mobilitySqrt_mul_self hPz, hR]
  have hcol_sqrt : (primalDisp U_sqrt lam).ofLp =
      -∑ r : Fin b, lam r • (normalizedRow ε (sqrtTransformedRow Pz (a (idx r)))).ofLp := by
    ext k
    simp only [primalDisp_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, U_sqrt,
      blockMatrix_apply, fullRowMatrix_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  have hcol_rect : (primalDisp U_rect lam).ofLp =
      -∑ r : Fin b, lam r • (normalizedRow ε (rectTransformedRow R (a (idx r)))).ofLp := by
    ext k
    simp only [primalDisp_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, U_rect,
      blockMatrix_apply, fullRowMatrix_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  rw [hcol_sqrt, hcol_rect, mulVec_neg, mulVec_neg, neg_inj, mulVec_sum, mulVec_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mulVec_smul, mulVec_smul, hrow r]

/-- Combined finite-step Dual PGD correction equivalence: mapped back to `z`-space, `T`-step Dual
PGD under `P_z^{1/2}` and `Rᵀ` produces the exact same displacement. -/
theorem dualPGD_primalDisp_sqrtTransformedRow_eq {Pz : Matrix (Fin q) (Fin q) ℝ}
    {R : Matrix (Fin q) (Fin n) ℝ} (hPz : Pz.PosDef) (hR : R * Rᵀ = Pz) (ε : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin q)) (hval : Fin m → ℝ) (idx : Fin b → Fin m)
    (α : ℝ) (T : ℕ) :
    let U_sqrt := blockMatrix (fullRowMatrix ε (fun i ↦ sqrtTransformedRow Pz (a i))) idx
    let U_rect := blockMatrix (fullRowMatrix ε (fun i ↦ rectTransformedRow R (a i))) idx
    let s_sqrt := blockVec (fun i ↦ normalizedResidual ε (hval i) (sqrtTransformedRow Pz (a i))) idx
    let s_rect := blockVec (fun i ↦ normalizedResidual ε (hval i) (rectTransformedRow R (a i))) idx
    mobilitySqrt Pz *ᵥ (primalDisp U_sqrt (dualPGD U_sqrt s_sqrt α T)).ofLp =
      R *ᵥ (primalDisp U_rect (dualPGD U_rect s_rect α T)).ofLp := by
  intro U_sqrt U_rect s_sqrt s_rect
  have hlam : dualPGD U_sqrt s_sqrt α T = dualPGD U_rect s_rect α T :=
    dualPGD_sqrtTransformedRow_eq hPz hR ε a hval idx α T
  rw [hlam]
  exact primalDisp_sqrtTransformedRow_eq hPz hR ε a idx (dualPGD U_rect s_rect α T)

end CoordinateTransformAndRectFactor

/-! ### Part 4: Convex Residual Primitives & Certified Subgradient Oracles -/

section ConvexResidualOracles

variable {n d k : ℕ}

/-! #### 1. Affine Residual `g(y) = ⟪a, y⟫ + c` -/

/-- Affine inequality residual `g(y) = ⟪a, y⟫ + c`. -/
noncomputable def affineResidual (a : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪a, y⟫_ℝ + c

/-- Definitional unfolding of `affineResidual`. -/
theorem affineResidual_def (a : EuclideanSpace ℝ (Fin n)) (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    affineResidual a c y = ⟪a, y⟫_ℝ + c := by rfl

@[simp]
theorem affineResidual_apply (a : EuclideanSpace ℝ (Fin n)) (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    affineResidual a c y = ⟪a, y⟫_ℝ + c := by rfl

/-- Subgradient certificate `a ∈ ∂(affineResidual a c)(y)`. -/
theorem mem_hilbertSubdiff_affineResidual (a : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    a ∈ Optimization.hilbertSubdiff (affineResidual a c) y := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y'
  rw [affineResidual_apply, affineResidual_apply, inner_sub_right]
  linarith

/-- `affineResidual a c` is convex on `ℝ^n`. -/
theorem convexOn_affineResidual (a : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    ConvexOn ℝ Set.univ (affineResidual a c) :=
  convexOn_univ_of_forall_mem_hilbertSubdiff (mem_hilbertSubdiff_affineResidual a c)

/-! #### 2. Squared Affine Residual `g(y) = (1/2) (⟪a, y⟫ + c)² - b` -/

/-- Squared affine residual `g(y) = (1/2) (⟪a, y⟫ + c)² - b`. -/
noncomputable def sqAffineResidual (a : EuclideanSpace ℝ (Fin n)) (c b : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * (⟪a, y⟫_ℝ + c) ^ 2 - b

/-- Definitional unfolding of `sqAffineResidual`. -/
theorem sqAffineResidual_def (a : EuclideanSpace ℝ (Fin n)) (c b : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    sqAffineResidual a c b y = (1 / 2 : ℝ) * (⟪a, y⟫_ℝ + c) ^ 2 - b := by rfl

@[simp]
theorem sqAffineResidual_apply (a : EuclideanSpace ℝ (Fin n)) (c b : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    sqAffineResidual a c b y = (1 / 2 : ℝ) * (⟪a, y⟫_ℝ + c) ^ 2 - b := by rfl

/-- Subgradient certificate `(⟪a, y⟫ + c) • a ∈ ∂(sqAffineResidual a c b)(y)`. -/
theorem mem_hilbertSubdiff_sqAffineResidual (a : EuclideanSpace ℝ (Fin n)) (c b : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ((⟪a, y⟫_ℝ + c) • a) ∈ Optimization.hilbertSubdiff (sqAffineResidual a c b) y := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y'
  rw [sqAffineResidual_apply, sqAffineResidual_apply, real_inner_smul_left, inner_sub_right]
  nlinarith [sq_nonneg ((⟪a, y'⟫_ℝ + c) - (⟪a, y⟫_ℝ + c))]

/-- `sqAffineResidual a c b` is convex on `ℝ^n`. -/
theorem convexOn_sqAffineResidual (a : EuclideanSpace ℝ (Fin n)) (c b : ℝ) :
    ConvexOn ℝ Set.univ (sqAffineResidual a c b) :=
  convexOn_univ_of_forall_mem_hilbertSubdiff (mem_hilbertSubdiff_sqAffineResidual a c b)

/-! #### 3. Log-Sum-Exp Residual `g(y) = log(∑_j exp(⟪p_j, y⟫ + β_j)) - b` -/

/-- Softmax weight `π_j(y) = exp(⟪p_j, y⟫ + β_j) / ∑_l exp(⟪p_l, y⟫ + β_l)`. -/
noncomputable def softmaxWeight (p : Fin k → EuclideanSpace ℝ (Fin n)) (β : Fin k → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin k) : ℝ :=
  Real.exp (⟪p j, y⟫_ℝ + β j) / ∑ l : Fin k, Real.exp (⟪p l, y⟫_ℝ + β l)

/-- Definitional unfolding of `softmaxWeight`. -/
theorem softmaxWeight_def (p : Fin k → EuclideanSpace ℝ (Fin n)) (β : Fin k → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin k) :
    softmaxWeight p β y j =
      Real.exp (⟪p j, y⟫_ℝ + β j) / ∑ l : Fin k, Real.exp (⟪p l, y⟫_ℝ + β l) := by rfl

/-- Log-sum-exp residual `g(y) = log(∑_j exp(⟪p_j, y⟫ + β_j)) - b`. -/
noncomputable def logSumExpResidual (p : Fin k → EuclideanSpace ℝ (Fin n)) (β : Fin k → ℝ)
    (b : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.log (∑ j : Fin k, Real.exp (⟪p j, y⟫_ℝ + β j)) - b

/-- Definitional unfolding of `logSumExpResidual`. -/
theorem logSumExpResidual_def (p : Fin k → EuclideanSpace ℝ (Fin n)) (β : Fin k → ℝ) (b : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    logSumExpResidual p β b y = Real.log (∑ j : Fin k, Real.exp (⟪p j, y⟫_ℝ + β j)) - b := by rfl

/-- Log-sum-exp subgradient `∑_j π_j(y) p_j`. -/
noncomputable def logSumExpSubgradient (p : Fin k → EuclideanSpace ℝ (Fin n)) (β : Fin k → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin k, softmaxWeight p β y j • p j

/-- Definitional unfolding of `logSumExpSubgradient`. -/
theorem logSumExpSubgradient_def (p : Fin k → EuclideanSpace ℝ (Fin n)) (β : Fin k → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    logSumExpSubgradient p β y = ∑ j : Fin k, softmaxWeight p β y j • p j := by rfl

/-- Subgradient certificate `∑_j π_j(y) p_j ∈ ∂(logSumExpResidual p β b)(y)` for `k > 0`. -/
theorem mem_hilbertSubdiff_logSumExpResidual [NeZero k]
    (p : Fin k → EuclideanSpace ℝ (Fin n)) (β : Fin k → ℝ) (b : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    logSumExpSubgradient p β y ∈ Optimization.hilbertSubdiff (logSumExpResidual p β b) y := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y'
  set u : Fin k → ℝ := fun j ↦ ⟪p j, y⟫_ℝ + β j
  set v : Fin k → ℝ := fun j ↦ ⟪p j, y'⟫_ℝ + β j
  set Zu : ℝ := ∑ j : Fin k, Real.exp (u j)
  set Zv : ℝ := ∑ j : Fin k, Real.exp (v j)
  have hZu : 0 < Zu := Finset.sum_pos (fun j _ ↦ Real.exp_pos (u j)) Finset.univ_nonempty
  have hZv : 0 < Zv := Finset.sum_pos (fun j _ ↦ Real.exp_pos (v j)) Finset.univ_nonempty
  set c : ℝ := Real.log (Zv / Zu)
  have hexpc : Real.exp c = Zv / Zu := Real.exp_log (div_pos hZv hZu)
  have hterm : ∀ j : Fin k,
      Real.exp (u j) * (v j - u j) + (1 - c) * Real.exp (u j) ≤
        Real.exp (v j) * (Zu / Zv) := fun j ↦ by
    have h1 := Real.add_one_le_exp ((v j - c) - u j)
    rw [Real.exp_sub] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (u j)).le
    rw [mul_div_cancel₀ _ (Real.exp_pos (u j)).ne', Real.exp_sub, hexpc, div_div_eq_mul_div,
      mul_div_assoc] at h2
    linarith
  have hsum_le : ∑ j : Fin k, Real.exp (u j) * (v j - u j) + (1 - c) * Zu ≤ Zu := by
    calc ∑ j : Fin k, Real.exp (u j) * (v j - u j) + (1 - c) * Zu
        = ∑ j : Fin k, (Real.exp (u j) * (v j - u j) + (1 - c) * Real.exp (u j)) := by
          simp only [Zu, Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ ∑ j : Fin k, Real.exp (v j) * (Zu / Zv) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = Zv * (Zu / Zv) := by rw [← Finset.sum_mul]
      _ = Zu := mul_div_cancel₀ Zu hZv.ne'
  have hweighted : (∑ j : Fin k, Real.exp (u j) * (v j - u j)) / Zu ≤ c := by
    rw [div_le_iff₀ hZu]; linarith
  have hinner : ⟪logSumExpSubgradient p β y, y' - y⟫_ℝ =
      (∑ j : Fin k, Real.exp (u j) * (v j - u j)) / Zu := by
    rw [logSumExpSubgradient_def, sum_inner, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, inner_sub_right, softmaxWeight_def]
    change (Real.exp (u j) / Zu) * (⟪p j, y'⟫_ℝ - ⟪p j, y⟫_ℝ) = Real.exp (u j) * (v j - u j) / Zu
    simp only [u, v]
    ring
  have hc_eq : c = Real.log Zv - Real.log Zu := Real.log_div hZv.ne' hZu.ne'
  rw [logSumExpResidual_def, logSumExpResidual_def, hinner]
  change (Real.log Zu - b) + (∑ j : Fin k, Real.exp (u j) * (v j - u j)) / Zu ≤ Real.log Zv - b
  linarith

/-- `logSumExpResidual p β b` is convex on `ℝ^n` for `k > 0`. -/
theorem convexOn_logSumExpResidual [NeZero k] (p : Fin k → EuclideanSpace ℝ (Fin n))
    (β : Fin k → ℝ) (b : ℝ) :
    ConvexOn ℝ Set.univ (logSumExpResidual p β b) :=
  convexOn_univ_of_forall_mem_hilbertSubdiff (mem_hilbertSubdiff_logSumExpResidual p β b)

/-! #### 4. Norm Minus Affine Residual `g(y) = ‖M y + c‖ - ⟪t, y⟫ - b` -/

/-- Normalized direction `u(w) = w / ‖w‖` for `w ≠ 0` and `0` at the origin. -/
noncomputable def normUnitDir (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if w = 0 then 0 else ‖w‖⁻¹ • w

/-- Definitional unfolding of `normUnitDir`. -/
theorem normUnitDir_def (w : EuclideanSpace ℝ (Fin d)) :
    normUnitDir w = if w = 0 then 0 else ‖w‖⁻¹ • w := by rfl

/-- Second-order cone residual `g(y) = ‖M y + c‖ - ⟪t, y⟫ - b`. -/
noncomputable def normMinusAffineResidual (M : Matrix (Fin d) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (t : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖WithLp.toLp 2 (M *ᵥ y.ofLp) + c‖ - ⟪t, y⟫_ℝ - b

/-- Definitional unfolding of `normMinusAffineResidual`. -/
theorem normMinusAffineResidual_def (M : Matrix (Fin d) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin d))
    (t : EuclideanSpace ℝ (Fin n)) (b : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    normMinusAffineResidual M c t b y =
      ‖WithLp.toLp 2 (M *ᵥ y.ofLp) + c‖ - ⟪t, y⟫_ℝ - b := by rfl

/-- Selected subgradient `Mᵀ u - t` of `normMinusAffineResidual` with `u = normUnitDir (M y + c)`,
valid both away from zero and at `M y + c = 0`. -/
noncomputable def normMinusAffineSubgradient (M : Matrix (Fin d) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (t y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Mᵀ *ᵥ (normUnitDir (WithLp.toLp 2 (M *ᵥ y.ofLp) + c)).ofLp) - t

/-- Definitional unfolding of `normMinusAffineSubgradient`. -/
theorem normMinusAffineSubgradient_def (M : Matrix (Fin d) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (t y : EuclideanSpace ℝ (Fin n)) :
    normMinusAffineSubgradient M c t y =
      WithLp.toLp 2 (Mᵀ *ᵥ (normUnitDir (WithLp.toLp 2 (M *ᵥ y.ofLp) + c)).ofLp) - t := by rfl

/-- Subgradient certificate `Mᵀ u - t ∈ ∂(normMinusAffineResidual M c t b)(y)`. -/
theorem mem_hilbertSubdiff_normMinusAffineResidual (M : Matrix (Fin d) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (t : EuclideanSpace ℝ (Fin n)) (b : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    normMinusAffineSubgradient M c t y ∈
      Optimization.hilbertSubdiff (normMinusAffineResidual M c t b) y := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y'
  set w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (M *ᵥ y.ofLp) + c
  set w' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (M *ᵥ y'.ofLp) + c
  set u : EuclideanSpace ℝ (Fin d) := normUnitDir w
  have hu_self : ⟪u, w⟫_ℝ = ‖w‖ := by
    simp only [u, normUnitDir_def]
    split_ifs with hw0
    · simp [hw0]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0), one_mul]
  have hu_norm : ‖u‖ ≤ 1 := by
    simp only [u, normUnitDir_def]
    split_ifs with hw0
    · simp
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hw0)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  have hu_cs : ⟪u, w'⟫_ℝ ≤ ‖w'‖ :=
    (real_inner_le_norm u w').trans
      ((mul_le_mul_of_nonneg_right hu_norm (norm_nonneg w')).trans_eq (one_mul ‖w'‖))
  have hw_sub : w' - w = WithLp.toLp 2 (M *ᵥ (y' - y).ofLp) := by
    simp only [w, w', add_sub_add_right_eq_sub, toLp_mulVec_sub]
  have hadj : ⟪WithLp.toLp 2 (Mᵀ *ᵥ u.ofLp), y' - y⟫_ℝ = ⟪u, w'⟫_ℝ - ‖w‖ := by
    rw [inner_toLp_left, dotProduct_transpose_mulVec, ← inner_toLp_right, ← hw_sub,
      inner_sub_right, hu_self]
  rw [normMinusAffineResidual_def, normMinusAffineResidual_def, normMinusAffineSubgradient_def]
  change (‖w‖ - ⟪t, y⟫_ℝ - b) + ⟪WithLp.toLp 2 (Mᵀ *ᵥ u.ofLp) - t, y' - y⟫_ℝ ≤
    ‖w'‖ - ⟪t, y'⟫_ℝ - b
  rw [inner_sub_left, hadj, inner_sub_right]
  linarith

/-- `normMinusAffineResidual M c t b` is convex on `ℝ^n`. -/
theorem convexOn_normMinusAffineResidual (M : Matrix (Fin d) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (t : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    ConvexOn ℝ Set.univ (normMinusAffineResidual M c t b) :=
  convexOn_univ_of_forall_mem_hilbertSubdiff (mem_hilbertSubdiff_normMinusAffineResidual M c t b)

/-- **Rotated second-order cone (SOC) equivalence (`app_c_oracles.tex` L22–24, L68)**:
`‖(2 p, 2 q, v - l)‖ - v - l ≤ 0` iff `0 ≤ v + l` and `p ^ 2 + q ^ 2 ≤ v * l`. -/
theorem rotatedSOC_norm_sub_le_zero_iff (p q v l : ℝ) :
    ‖(WithLp.toLp 2 ![2 * p, 2 * q, v - l] : EuclideanSpace ℝ (Fin 3))‖ - v - l ≤ 0 ↔
      0 ≤ v + l ∧ p ^ 2 + q ^ 2 ≤ v * l := by
  set w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2 * p, 2 * q, v - l]
  have hnorm_sq : ‖w‖ ^ 2 = (2 * p) ^ 2 + (2 * q) ^ 2 + (v - l) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    change ‖2 * p‖ ^ 2 + ‖2 * q‖ ^ 2 + ‖v - l‖ ^ 2 = _
    simp only [Real.norm_eq_abs, sq_abs]
  rw [sub_sub, sub_nonpos]
  constructor
  · intro hw
    have h0 : 0 ≤ v + l := (norm_nonneg w).trans hw
    have hsq := pow_le_pow_left₀ (norm_nonneg w) hw 2
    rw [hnorm_sq] at hsq
    exact ⟨h0, by linarith⟩
  · rintro ⟨h0, hquad⟩
    have hsq : ‖w‖ ^ 2 ≤ (v + l) ^ 2 := by rw [hnorm_sq]; linarith
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg w), Real.sqrt_sq h0] at hsqrt

/-! #### 5. Squared Norm & Convex QCQP Residuals -/

/-- Squared Euclidean norm residual `g(y) = ‖F y + c‖² - b`. -/
noncomputable def sqNormResidual (F : Matrix (Fin d) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin d))
    (b : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖WithLp.toLp 2 (F *ᵥ y.ofLp) + c‖ ^ 2 - b

/-- Definitional unfolding of `sqNormResidual`. -/
theorem sqNormResidual_def (F : Matrix (Fin d) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    sqNormResidual F c b y = ‖WithLp.toLp 2 (F *ᵥ y.ofLp) + c‖ ^ 2 - b := by rfl

/-- Gradient `2 Fᵀ (F y + c)` of `sqNormResidual`. -/
noncomputable def sqNormSubgradient (F : Matrix (Fin d) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (2 : ℝ) • WithLp.toLp 2 (Fᵀ *ᵥ (WithLp.toLp 2 (F *ᵥ y.ofLp) + c).ofLp)

/-- Definitional unfolding of `sqNormSubgradient`. -/
theorem sqNormSubgradient_def (F : Matrix (Fin d) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin n)) :
    sqNormSubgradient F c y =
      (2 : ℝ) • WithLp.toLp 2 (Fᵀ *ᵥ (WithLp.toLp 2 (F *ᵥ y.ofLp) + c).ofLp) := by rfl

/-- Subgradient certificate `2 Fᵀ (F y + c) ∈ ∂(sqNormResidual F c b)(y)`. -/
theorem mem_hilbertSubdiff_sqNormResidual (F : Matrix (Fin d) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (b : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    sqNormSubgradient F c y ∈ Optimization.hilbertSubdiff (sqNormResidual F c b) y := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y'
  set w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (F *ᵥ y.ofLp) + c
  set w' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (F *ᵥ y'.ofLp) + c
  have hw_sub : w' - w = WithLp.toLp 2 (F *ᵥ (y' - y).ofLp) := by
    simp only [w, w', add_sub_add_right_eq_sub, toLp_mulVec_sub]
  have hadj : ⟪sqNormSubgradient F c y, y' - y⟫_ℝ = 2 * ⟪w, w' - w⟫_ℝ := by
    rw [sqNormSubgradient_def, real_inner_smul_left, inner_toLp_left, dotProduct_transpose_mulVec,
      ← inner_toLp_right, ← hw_sub]
  have hnorm_expand : ‖w'‖ ^ 2 = ‖w‖ ^ 2 + 2 * ⟪w, w' - w⟫_ℝ + ‖w' - w‖ ^ 2 := by
    have hsplit : w' = w + (w' - w) := (add_sub_cancel w w').symm
    conv_lhs => rw [hsplit, norm_add_sq_real]
  rw [sqNormResidual_def, sqNormResidual_def, hadj]
  change (‖w‖ ^ 2 - b) + 2 * ⟪w, w' - w⟫_ℝ ≤ ‖w'‖ ^ 2 - b
  linarith [sq_nonneg ‖w' - w‖]

/-- `sqNormResidual F c b` is convex on `ℝ^n`. -/
theorem convexOn_sqNormResidual (F : Matrix (Fin d) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin d))
    (b : ℝ) :
    ConvexOn ℝ Set.univ (sqNormResidual F c b) :=
  convexOn_univ_of_forall_mem_hilbertSubdiff (mem_hilbertSubdiff_sqNormResidual F c b)

/-- Convex QCQP inequality residual `g(y) = yᵀ H y + ⟪a, y⟫ - h`. -/
noncomputable def qcqpResidual (H : Matrix (Fin n) (Fin n) ℝ) (a : EuclideanSpace ℝ (Fin n))
    (h : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  y.ofLp ⬝ᵥ (H *ᵥ y.ofLp) + ⟪a, y⟫_ℝ - h

/-- Definitional unfolding of `qcqpResidual`. -/
theorem qcqpResidual_def (H : Matrix (Fin n) (Fin n) ℝ) (a : EuclideanSpace ℝ (Fin n)) (h : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    qcqpResidual H a h y = y.ofLp ⬝ᵥ (H *ᵥ y.ofLp) + ⟪a, y⟫_ℝ - h := by rfl

/-- Gradient `2 H y + a` of `qcqpResidual`. -/
noncomputable def qcqpSubgradient (H : Matrix (Fin n) (Fin n) ℝ) (a y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((2 : ℝ) • (H *ᵥ y.ofLp)) + a

/-- Definitional unfolding of `qcqpSubgradient`. -/
theorem qcqpSubgradient_def (H : Matrix (Fin n) (Fin n) ℝ) (a y : EuclideanSpace ℝ (Fin n)) :
    qcqpSubgradient H a y = WithLp.toLp 2 ((2 : ℝ) • (H *ᵥ y.ofLp)) + a := by rfl

/-- For positive semidefinite `H`, `2 H y + a ∈ ∂(qcqpResidual H a h)(y)`. -/
theorem mem_hilbertSubdiff_qcqpResidual {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosSemidef)
    (a : EuclideanSpace ℝ (Fin n)) (h : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    qcqpSubgradient H a y ∈ Optimization.hilbertSubdiff (qcqpResidual H a h) y := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y'
  set δ := (y' - y).ofLp
  have hsymm : H.IsSymm := hH.isHermitian.isSymm
  have hδ : 0 ≤ δ ⬝ᵥ (H *ᵥ δ) := by
    simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg δ
  have hquad : y'.ofLp ⬝ᵥ (H *ᵥ y'.ofLp) - y.ofLp ⬝ᵥ (H *ᵥ y.ofLp) =
      2 * ((H *ᵥ y.ofLp) ⬝ᵥ δ) + δ ⬝ᵥ (H *ᵥ δ) := by
    have hsplit : y'.ofLp = y.ofLp + δ := by ext j; change y' j = y j + (y' j - y j); ring
    have hsym_δ : y.ofLp ⬝ᵥ (H *ᵥ δ) = (H *ᵥ y.ofLp) ⬝ᵥ δ := by
      calc y.ofLp ⬝ᵥ (H *ᵥ δ)
          = (Hᵀ *ᵥ y.ofLp) ⬝ᵥ δ := (dotProduct_transpose_mulVec _ _ _).symm
        _ = (H *ᵥ y.ofLp) ⬝ᵥ δ := by rw [hsymm.eq]
    conv_lhs => rw [hsplit]
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsym_δ,
      dotProduct_comm δ (H *ᵥ y.ofLp)]
    ring
  have hadj : ⟪WithLp.toLp 2 ((2 : ℝ) • (H *ᵥ y.ofLp)), y' - y⟫_ℝ =
      2 * ((H *ᵥ y.ofLp) ⬝ᵥ δ) := by
    rw [inner_toLp_left, smul_dotProduct, smul_eq_mul]
  rw [qcqpResidual_def, qcqpResidual_def, qcqpSubgradient_def, inner_add_left, hadj,
    inner_sub_right]
  linarith

/-- For positive semidefinite `H`, `qcqpResidual H a h` is convex on `ℝ^n`. -/
theorem convexOn_qcqpResidual {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosSemidef)
    (a : EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    ConvexOn ℝ Set.univ (qcqpResidual H a h) :=
  convexOn_univ_of_forall_mem_hilbertSubdiff (mem_hilbertSubdiff_qcqpResidual hH a h)

/-! #### 6. PSD Residual `g(y) = -λ_min(W_0 + ∑_j y_j W_j)` -/

/-- Hermitian affine matrix pencil `W(y) = W_0 + ∑_j y_j W_j` over `ℂ`. -/
def hermitianAffine (W0 : Matrix (Fin d) (Fin d) ℂ) (W : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin d) (Fin d) ℂ :=
  W0 + ∑ j : Fin n, (y j : ℂ) • W j

/-- Definitional unfolding of `hermitianAffine`. -/
theorem hermitianAffine_def (W0 : Matrix (Fin d) (Fin d) ℂ)
    (W : Fin n → Matrix (Fin d) (Fin d) ℂ) (y : EuclideanSpace ℝ (Fin n)) :
    hermitianAffine W0 W y = W0 + ∑ j : Fin n, (y j : ℂ) • W j := by rfl

/-- When `W_0` and each `W_j` are Hermitian, `W(y) = W_0 + ∑_j y_j W_j` is Hermitian for every real
decision vector `y ∈ ℝ^n`. -/
theorem isHermitian_hermitianAffine {W0 : Matrix (Fin d) (Fin d) ℂ}
    {W : Fin n → Matrix (Fin d) (Fin d) ℂ} (hW0 : W0.IsHermitian)
    (hW : ∀ j, (W j).IsHermitian) (y : EuclideanSpace ℝ (Fin n)) :
    (hermitianAffine W0 W y).IsHermitian := by
  rw [hermitianAffine_def]
  refine hW0.add (Matrix.isHermitian_iff_isSelfAdjoint.mpr ?_)
  rw [IsSelfAdjoint, star_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_smul, RCLike.star_def, Complex.conj_ofReal,
    Matrix.isHermitian_iff_isSelfAdjoint.mp (hW j)]

/-- Positive-semidefinite constraint residual `g(y) = -λ_min(W(y))` (`[NeZero d]`). -/
noncomputable def psdResidual [NeZero d] {W0 : Matrix (Fin d) (Fin d) ℂ}
    {W : Fin n → Matrix (Fin d) (Fin d) ℂ} (hW0 : W0.IsHermitian)
    (hW : ∀ j, (W j).IsHermitian) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(isHermitian_hermitianAffine hW0 hW y).minEigenvalue

/-- Definitional unfolding of `psdResidual`. -/
theorem psdResidual_def [NeZero d] {W0 : Matrix (Fin d) (Fin d) ℂ}
    {W : Fin n → Matrix (Fin d) (Fin d) ℂ} (hW0 : W0.IsHermitian)
    (hW : ∀ j, (W j).IsHermitian) (y : EuclideanSpace ℝ (Fin n)) :
    psdResidual hW0 hW y = -(isHermitian_hermitianAffine hW0 hW y).minEigenvalue := by rfl

/-- Selected PSD subgradient vector `(-Re(v^* W_j v))_j ∈ ℝ^n` associated with a unit eigenvector
`v ∈ ℂ^d`. -/
noncomputable def psdSubgradient (W : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (v : EuclideanSpace ℂ (Fin d)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ -RCLike.re ⟪v, (W j).toEuclideanLin v⟫_ℂ

/-- Definitional unfolding of `psdSubgradient`. -/
theorem psdSubgradient_def (W : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (v : EuclideanSpace ℂ (Fin d)) :
    psdSubgradient W v = WithLp.toLp 2 fun j ↦ -RCLike.re ⟪v, (W j).toEuclideanLin v⟫_ℂ := by rfl

@[simp]
theorem psdSubgradient_apply (W : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (v : EuclideanSpace ℂ (Fin d)) (j : Fin n) :
    psdSubgradient W v j = -RCLike.re ⟪v, (W j).toEuclideanLin v⟫_ℂ := by rfl

/-- Because each `W_j` is Hermitian, the quadratic form `v^* W_j v = ⟪v, W_j v⟫_ℂ` is purely real,
so `((psdSubgradient W v j : ℝ) : ℂ) = -⟪v, (W j).toEuclideanLin v⟫_ℂ`. -/
theorem coe_psdSubgradient_apply {W : Fin n → Matrix (Fin d) (Fin d) ℂ}
    (hW : ∀ j, (W j).IsHermitian) (v : EuclideanSpace ℂ (Fin d)) (j : Fin n) :
    ((psdSubgradient W v j : ℝ) : ℂ) = -⟪v, (W j).toEuclideanLin v⟫_ℂ := by
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (hW j)
  have hconj : starRingEnd ℂ ⟪v, (W j).toEuclideanLin v⟫_ℂ = ⟪v, (W j).toEuclideanLin v⟫_ℂ := by
    rw [inner_conj_symm, hsym v v]
  have him : (⟪v, (W j).toEuclideanLin v⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp hconj
  rw [psdSubgradient_apply, Complex.ofReal_neg]
  congr 1
  exact Complex.ext rfl him.symm

/-- Existence of a unit minimum-eigenvalue eigenvector of `W(y)` at every `y ∈ ℝ^n` (including
when `λ_min(W(y))` has multiplicity `> 1`). -/
theorem exists_unit_minEigenvalue_eigenvector [NeZero d] {W0 : Matrix (Fin d) (Fin d) ℂ}
    {W : Fin n → Matrix (Fin d) (Fin d) ℂ} (hW0 : W0.IsHermitian)
    (hW : ∀ j, (W j).IsHermitian) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ v : EuclideanSpace ℂ (Fin d), ‖v‖ = 1 ∧
      (hermitianAffine W0 W y).toEuclideanLin v =
        (((isHermitian_hermitianAffine hW0 hW y).minEigenvalue : ℝ) : ℂ) • v := by
  set hHy := isHermitian_hermitianAffine hW0 hW y
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hHy
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let idx : Fin (Fintype.card (Fin d)) :=
    ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  refine ⟨b idx, b.orthonormal.1 idx, ?_⟩
  rw [hHy.minEigenvalue_eq_eigenvalues₀_last]
  exact hT.apply_eigenvectorBasis finrank_euclideanSpace idx

/-- Subgradient certificate for `-λ_min(W(y))`: for ANY unit minimum-eigenvalue eigenvector `v` of
`W(y)` (valid even at repeated minimum eigenvalues), `(-Re ⟪v, W_j v⟫_ℂ)_j ∈ ∂(psdResidual)(y)`. -/
theorem mem_hilbertSubdiff_psdResidual [NeZero d] {W0 : Matrix (Fin d) (Fin d) ℂ}
    {W : Fin n → Matrix (Fin d) (Fin d) ℂ} (hW0 : W0.IsHermitian)
    (hW : ∀ j, (W j).IsHermitian) (y : EuclideanSpace ℝ (Fin n))
    {v : EuclideanSpace ℂ (Fin d)} (hv_norm : ‖v‖ = 1)
    (hv_eig : (hermitianAffine W0 W y).toEuclideanLin v =
      (((isHermitian_hermitianAffine hW0 hW y).minEigenvalue : ℝ) : ℂ) • v) :
    psdSubgradient W v ∈ Optimization.hilbertSubdiff (psdResidual hW0 hW) y := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y'
  set hHy := isHermitian_hermitianAffine hW0 hW y
  set hHy' := isHermitian_hermitianAffine hW0 hW y'
  have hray : hHy'.minEigenvalue ≤ RCLike.re ⟪v, (hermitianAffine W0 W y').toEuclideanLin v⟫_ℂ := by
    have h := hHy'.minEigenvalue_mul_norm_sq_le_re_inner v
    rwa [hv_norm, one_pow, mul_one] at h
  have hat_y : RCLike.re ⟪v, (hermitianAffine W0 W y).toEuclideanLin v⟫_ℂ = hHy.minEigenvalue := by
    rw [hv_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm]
    simp
  have hdiff_mat : hermitianAffine W0 W y' - hermitianAffine W0 W y =
      ∑ j : Fin n, ((y' j - y j : ℝ) : ℂ) • W j := by
    rw [hermitianAffine_def, hermitianAffine_def, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.ofReal_sub, sub_smul]
  have hdiff_quad : RCLike.re ⟪v, (hermitianAffine W0 W y').toEuclideanLin v⟫_ℂ -
      RCLike.re ⟪v, (hermitianAffine W0 W y).toEuclideanLin v⟫_ℂ =
      -⟪psdSubgradient W v, y' - y⟫_ℝ := by
    have hlin : (hermitianAffine W0 W y').toEuclideanLin v -
        (hermitianAffine W0 W y).toEuclideanLin v =
        ∑ j : Fin n, ((y' j - y j : ℝ) : ℂ) • (W j).toEuclideanLin v := by
      have h1 : (hermitianAffine W0 W y' - hermitianAffine W0 W y).toEuclideanLin v =
          (hermitianAffine W0 W y').toEuclideanLin v -
            (hermitianAffine W0 W y).toEuclideanLin v := by
        simp [map_sub]
      rw [← h1, hdiff_mat, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [map_smul]
    rw [← map_sub, ← inner_sub_right, hlin, inner_sum, map_sum]
    rw [psdSubgradient_def, inner_toLp_left]
    simp only [dotProduct, neg_mul, Finset.sum_neg_distrib, neg_neg]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right]
    change RCLike.re (((y' j - y j : ℝ) : ℂ) * ⟪v, (W j).toEuclideanLin v⟫_ℂ) =
      RCLike.re ⟪v, (W j).toEuclideanLin v⟫_ℂ * (y' j - y j)
    simp
    ring
  rw [psdResidual_def, psdResidual_def]
  linarith

/-- `psdResidual hW0 hW` (`y ↦ -λ_min(W_0 + ∑_j y_j W_j)`) is convex on `ℝ^n`. -/
theorem convexOn_psdResidual [NeZero d] {W0 : Matrix (Fin d) (Fin d) ℂ}
    {W : Fin n → Matrix (Fin d) (Fin d) ℂ} (hW0 : W0.IsHermitian)
    (hW : ∀ j, (W j).IsHermitian) :
    ConvexOn ℝ Set.univ (psdResidual hW0 hW) := by
  choose v hv_norm hv_eig using exists_unit_minEigenvalue_eigenvector hW0 hW
  exact convexOn_univ_of_forall_mem_hilbertSubdiff fun y ↦
    mem_hilbertSubdiff_psdResidual hW0 hW y (hv_norm y) (hv_eig y)

end ConvexResidualOracles

end Papers.arxiv_2610_38197
