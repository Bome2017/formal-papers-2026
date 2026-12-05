module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liding Xu, Sebastian Pokutta, "Joint-Range
   Inequalities for Nonconvex QCQPs", arXiv:2608.03318, https://arxiv.org/abs/2608.03318.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Optimization.Conic.SymmFrobenius
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Core Definitions for Joint-Range Inequalities in Nonconvex QCQPs

Foundational definitions and evaluation API for Liding Xu and Sebastian Pokutta,
*Joint-Range Inequalities for Nonconvex QCQPs* (`arXiv:2608.03318`).

## Main declarations

- `sparseSymmSubmodule`, `IsSparseLifted`, `extendedQCQPFeasibleSet`: sparse symmetric matrix
  subspace $\mathbb{S}^n_{\mathcal{E}}$, sparse rank-one lifting
  $X_{\mathcal{E}} = (xx^\top)_{\mathcal{E}}$, and the extended QCQP feasible region (Section 1).
- `simpleMISet`, `simpleMICone`, `miSet`: mixed-integer rounding sets and cones (Section 2).
- `IsSFree`, `rayStepLength`: $S$-free closed convex sets and ray exit step lengths (Section 3).
- `affineJR`, `quadMap`, `quadHomog`, `quadLin`, `jointRange`, `coneJR`, `jointRangeSet`,
  `jointRangeHull`: two-row affine projection, quadratic joint range, simplicial cone, and
  joint-range hull (Sections 1 & 4).
- `bowlFn`, `parabolicBowl`, `parabolicBoundary`, `parabolicExterior`, `orthFrame2`,
  `canonTransform`, `rayQuadNu`, `rayQuadChi`, `rayQuadEval`, `IsRecessionRay`: canonical
  parabolic geometry and ray intersection coefficients (Section 4.1).
- `supportFn`, `aggQuad`, `aggLin`: support function and aggregated quadratic/linear forms
  (Section 4.3).
- `commonKernel`, `CondB1`, `CondB2`, `CondB3`, `CondB4`: fixed-direction nonconvexity
  conditions for pairs of quadratic functions (Appendix A).

## Source correspondence

- `main.tex`, Sections 1–5 and Appendix A (`eq:qcqp`,
  `eq:lifted-formulation-intro`, `eq:base-cut`, `eq.milp`, `eq.mi-set`, `eq.cone-mir`,
  `eq:intersection-step-length`, `eq:affine-map`, `eq.quadmap`, `eq:KJR`,
  `eq:projected-joint-range-set`, `eq:q-def`, `eq:coord-transform`, `eq:q-along-ray`,
  `eq:ray-coefficients`, `eq:sigma_support`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_03318

open scoped InnerProductSpace RealInnerProductSpace ENNReal Matrix

noncomputable section

public section

/-! ### Section 1: Extended QCQP Formulation and Sparse Lifting -/

/-- Sparse symmetric matrix subspace $\mathbb{S}^n_{\mathcal{E}}$ of matrices whose entries
vanish outside the index set `E`. -/
def sparseSymmSubmodule {n : ℕ} (E : Set (Fin n × Fin n)) :
    Submodule ℝ (Matrix.SymmFrobenius (Fin n)) where
  carrier := {X | ∀ i j, (i, j) ∉ E → X.toMatrix i j = 0}
  zero_mem' i j _ := by simp
  add_mem' {X Y} hX hY i j hij := by
    simp [hX i j hij, hY i j hij]
  smul_mem' c {X} hX i j hij := by
    simp [hX i j hij]

theorem mem_sparseSymmSubmodule_iff {n : ℕ} {E : Set (Fin n × Fin n)}
    {X : Matrix.SymmFrobenius (Fin n)} :
    X ∈ sparseSymmSubmodule E ↔ ∀ i j, (i, j) ∉ E → X.toMatrix i j = 0 := by
  delta sparseSymmSubmodule
  rfl

/-- Sparse rank-one lifting constraint $X_{\mathcal{E}} = (xx^\top)_{\mathcal{E}}$. -/
def IsSparseLifted {n : ℕ} (E : Set (Fin n × Fin n))
    (X : Matrix.SymmFrobenius (Fin n)) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i j, (i, j) ∈ E → X.toMatrix i j = x.ofLp i * x.ofLp j

theorem isSparseLifted_def {n : ℕ} (E : Set (Fin n × Fin n))
    (X : Matrix.SymmFrobenius (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    IsSparseLifted E X x = ∀ i j, (i, j) ∈ E → X.toMatrix i j = x.ofLp i * x.ofLp j := by
  delta IsSparseLifted
  rfl

/-- Sparse rank-one outer product $(xx^\top)_{\mathcal{E}}$ projected onto `E`. -/
def sparseOuterSelf {n : ℕ} (E : Set (Fin n × Fin n)) [DecidablePred (· ∈ E)]
    (hEsymm : ∀ i j, (i, j) ∈ E → (j, i) ∈ E)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix.SymmFrobenius (Fin n) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun i j ↦ if (i, j) ∈ E then x.ofLp i * x.ofLp j else 0)
    (by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      by_cases hij : (i, j) ∈ E
      · have hji : (j, i) ∈ E := hEsymm i j hij
        simp [hij, hji, mul_comm]
      · have hji : (j, i) ∉ E := fun h ↦ hij (hEsymm j i h)
        simp [hij, hji])

theorem sparseOuterSelf_mem {n : ℕ} (E : Set (Fin n × Fin n)) [DecidablePred (· ∈ E)]
    (hEsymm : ∀ i j, (i, j) ∈ E → (j, i) ∈ E) (x : EuclideanSpace ℝ (Fin n)) :
    sparseOuterSelf E hEsymm x ∈ sparseSymmSubmodule E := by
  rw [mem_sparseSymmSubmodule_iff]
  intro i j hij
  delta sparseOuterSelf
  have h := Matrix.SymmFrobenius.toMatrix_ofIsSymm
    (Matrix.of fun a b ↦ if (a, b) ∈ E then x.ofLp a * x.ofLp b else 0)
    (by
      ext a b
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      by_cases hab : (a, b) ∈ E
      · have hba : (b, a) ∈ E := hEsymm a b hab
        simp [hab, hba, mul_comm]
      · have hba : (b, a) ∉ E := fun h ↦ hab (hEsymm b a h)
        simp [hab, hba])
  rw [h, Matrix.of_apply]
  simp [hij]

theorem isSparseLifted_sparseOuterSelf {n : ℕ} (E : Set (Fin n × Fin n)) [DecidablePred (· ∈ E)]
    (hEsymm : ∀ i j, (i, j) ∈ E → (j, i) ∈ E) (x : EuclideanSpace ℝ (Fin n)) :
    IsSparseLifted E (sparseOuterSelf E hEsymm x) x := by
  rw [isSparseLifted_def]
  intro i j hij
  delta sparseOuterSelf
  have h := Matrix.SymmFrobenius.toMatrix_ofIsSymm
    (Matrix.of fun a b ↦ if (a, b) ∈ E then x.ofLp a * x.ofLp b else 0)
    (by
      ext a b
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      by_cases hab : (a, b) ∈ E
      · have hba : (b, a) ∈ E := hEsymm a b hab
        simp [hab, hba, mul_comm]
      · have hba : (b, a) ∉ E := fun h ↦ hab (hEsymm b a h)
        simp [hab, hba])
  rw [h, Matrix.of_apply]
  simp [hij]

/-- Standard QCQP feasible set $\{x \in \mathbb{R}^n : x^\top Q_k x + q_k^\top x \le r_k\}$. -/
def qcqpFeasibleSet {n m : ℕ} (Q : Fin m → Matrix.SymmFrobenius (Fin n))
    (q : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ k, inner ℝ x (WithLp.toLp 2 ((Q k).toMatrix *ᵥ x.ofLp)) + inner ℝ (q k) x ≤ r k}

/-- Sparse extended QCQP feasible set in $\mathbb{S}^n_{\mathcal{E}} \times \mathbb{R}^n$. -/
def extendedQCQPFeasibleSet {n m : ℕ} (E : Set (Fin n × Fin n))
    (Q : Fin m → Matrix.SymmFrobenius (Fin n))
    (q : Fin m → EuclideanSpace ℝ (Fin n)) (r : Fin m → ℝ) :
    Set (Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  {p | p.1 ∈ sparseSymmSubmodule E ∧ IsSparseLifted E p.1 p.2 ∧
    ∀ k, inner ℝ (Q k) p.1 + inner ℝ (q k) p.2 ≤ r k}

/-- Lifted affine expression $\phi + \langle \Theta, X \rangle + \theta^\top x$. -/
def liftedAffineExpr {n : ℕ} (φ : ℝ) (Θ : Matrix.SymmFrobenius (Fin n))
    (θ : EuclideanSpace ℝ (Fin n))
    (p : Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  φ + inner ℝ Θ p.1 + inner ℝ θ p.2

@[simp]
theorem liftedAffineExpr_apply {n : ℕ} (φ : ℝ) (Θ : Matrix.SymmFrobenius (Fin n))
    (θ : EuclideanSpace ℝ (Fin n)) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    liftedAffineExpr φ Θ θ (X, x) = φ + inner ℝ Θ X + inner ℝ θ x := by
  delta liftedAffineExpr
  rfl

/-- Two-dimensional affine projection map
$\mathcal{A}_{\mathrm{JR}}(X, x) = (\langle \Theta_1, X \rangle + \theta_1^\top x,
\langle \Theta_2, X \rangle + \theta_2^\top x)$. -/
def affineJR {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n))
    (p : Matrix.SymmFrobenius (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ × ℝ :=
  (inner ℝ Θ₁ p.1 + inner ℝ θ₁ p.2, inner ℝ Θ₂ p.1 + inner ℝ θ₂ p.2)

@[simp]
theorem affineJR_apply {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (X : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    affineJR Θ₁ Θ₂ θ₁ θ₂ (X, x) =
      (inner ℝ Θ₁ X + inner ℝ θ₁ x, inner ℝ Θ₂ X + inner ℝ θ₂ x) := by
  delta affineJR
  rfl

/-- Scalar inhomogeneous quadratic function $f(x) = x^\top \Theta x + \theta^\top x$. -/
def quadEval {n : ℕ} (Θ : Matrix.SymmFrobenius (Fin n)) (θ : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ x (WithLp.toLp 2 (Θ.toMatrix *ᵥ x.ofLp)) + inner ℝ θ x

theorem quadEval_def {n : ℕ} (Θ : Matrix.SymmFrobenius (Fin n)) (θ : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    quadEval Θ θ x = inner ℝ x (WithLp.toLp 2 (Θ.toMatrix *ᵥ x.ofLp)) + inner ℝ θ x := by
  delta quadEval
  rfl

/-- Scalar homogeneous quadratic form $q(x) = x^\top \Theta x$. -/
def quadHomogEval {n : ℕ} (Θ : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ x (WithLp.toLp 2 (Θ.toMatrix *ᵥ x.ofLp))

theorem quadHomogEval_def {n : ℕ} (Θ : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    quadHomogEval Θ x = inner ℝ x (WithLp.toLp 2 (Θ.toMatrix *ᵥ x.ofLp)) := by
  delta quadHomogEval
  rfl

/-- Associated quadratic map $F(x) = (f_1(x), f_2(x))$. -/
def quadMap {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) : ℝ × ℝ :=
  (quadEval Θ₁ θ₁ x, quadEval Θ₂ θ₂ x)

@[simp]
theorem quadMap_apply {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    quadMap Θ₁ Θ₂ θ₁ θ₂ x = (quadEval Θ₁ θ₁ x, quadEval Θ₂ θ₂ x) := by
  delta quadMap
  rfl

/-- Homogeneous quadratic part $F_H(x) = (x^\top \Theta_1 x, x^\top \Theta_2 x)$. -/
def quadHomog {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ × ℝ :=
  (quadHomogEval Θ₁ x, quadHomogEval Θ₂ x)

@[simp]
theorem quadHomog_apply {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    quadHomog Θ₁ Θ₂ x = (quadHomogEval Θ₁ x, quadHomogEval Θ₂ x) := by
  delta quadHomog
  rfl

/-- Linear part $F_L(x) = (\theta_1^\top x, \theta_2^\top x)$. -/
def quadLin {n : ℕ} (θ₁ θ₂ : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ × ℝ :=
  (inner ℝ θ₁ x, inner ℝ θ₂ x)

@[simp]
theorem quadLin_apply {n : ℕ} (θ₁ θ₂ : EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    quadLin θ₁ θ₂ x = (inner ℝ θ₁ x, inner ℝ θ₂ x) := by
  delta quadLin
  rfl

/-- On sparsely lifted points $X_{\mathcal{E}} = (xx^\top)_{\mathcal{E}}$, the Frobenius
pairing with $\Theta \in \mathbb{S}^n_{\mathcal{E}}$ coincides with the quadratic form
$x^\top \Theta x$. -/
theorem inner_eq_quadHomogEval_of_isSparseLifted {n : ℕ} {E : Set (Fin n × Fin n)}
    {Θ X : Matrix.SymmFrobenius (Fin n)} (hΘ : Θ ∈ sparseSymmSubmodule E)
    {x : EuclideanSpace ℝ (Fin n)} (hX : IsSparseLifted E X x) :
    inner ℝ Θ X = quadHomogEval Θ x := by
  rw [Matrix.SymmFrobenius.inner_eq_sum, quadHomogEval_def, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : (i, j) ∈ E
  · rw [hX i j hij]
    ring
  · rw [hΘ i j hij]
    simp

/-- Sparse lifting identity $\mathcal{A}_{\mathrm{JR}}(X, x) = F(x)$. -/
theorem affineJR_eq_quadMap_of_isSparseLifted {n : ℕ} {E : Set (Fin n × Fin n)}
    {Θ₁ Θ₂ X : Matrix.SymmFrobenius (Fin n)}
    (hΘ₁ : Θ₁ ∈ sparseSymmSubmodule E) (hΘ₂ : Θ₂ ∈ sparseSymmSubmodule E)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} (hX : IsSparseLifted E X x) :
    affineJR Θ₁ Θ₂ θ₁ θ₂ (X, x) = quadMap Θ₁ Θ₂ θ₁ θ₂ x := by
  rw [affineJR_apply, quadMap_apply,
    inner_eq_quadHomogEval_of_isSparseLifted hΘ₁ hX,
    inner_eq_quadHomogEval_of_isSparseLifted hΘ₂ hX,
    quadEval_def, quadEval_def, quadHomogEval_def, quadHomogEval_def]

/-- Joint range $S_{\mathrm{JR}} = F(\mathbb{R}^n) \subseteq \mathbb{R}^2$. -/
def jointRange {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) : Set (ℝ × ℝ) :=
  Set.range (quadMap Θ₁ Θ₂ θ₁ θ₂)

theorem mem_jointRange_iff {n : ℕ} {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)}
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin n)} {y : ℝ × ℝ} :
    y ∈ jointRange Θ₁ Θ₂ θ₁ θ₂ ↔ ∃ x, quadMap Θ₁ Θ₂ θ₁ θ₂ x = y := by
  delta jointRange
  rfl

/-- Homogeneous joint range $F_H(\mathbb{R}^n) \subseteq \mathbb{R}^2$. -/
def homogJointRange {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)) : Set (ℝ × ℝ) :=
  Set.range (quadHomog Θ₁ Θ₂)

theorem mem_homogJointRange_iff {n : ℕ} {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)}
    {y : ℝ × ℝ} :
    y ∈ homogJointRange Θ₁ Θ₂ ↔ ∃ x, quadHomog Θ₁ Θ₂ x = y := by
  delta homogJointRange
  rfl

/-- Projected simplicial cone $K_{\mathrm{JR}} = \{(y_1, y_2) : \phi_1 + y_1 \ge 0,\;
\phi_2 + y_2 \ge 0\}$. -/
def coneJR (φ₁ φ₂ : ℝ) : Set (ℝ × ℝ) :=
  {y | 0 ≤ φ₁ + y.1 ∧ 0 ≤ φ₂ + y.2}

@[simp]
theorem mem_coneJR_iff {φ₁ φ₂ : ℝ} {y : ℝ × ℝ} :
    y ∈ coneJR φ₁ φ₂ ↔ 0 ≤ φ₁ + y.1 ∧ 0 ≤ φ₂ + y.2 := by
  delta coneJR
  rfl

/-- Joint-range set $Y_{\mathrm{JR}} = S_{\mathrm{JR}} \cap K_{\mathrm{JR}}$. -/
def jointRangeSet {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (φ₁ φ₂ : ℝ) : Set (ℝ × ℝ) :=
  jointRange Θ₁ Θ₂ θ₁ θ₂ ∩ coneJR φ₁ φ₂

/-- Joint-range hull $H_{\mathrm{JR}} = \mathrm{cl}(\mathrm{conv}(Y_{\mathrm{JR}}))$. -/
def jointRangeHull {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (φ₁ φ₂ : ℝ) : Set (ℝ × ℝ) :=
  closedConvexHull ℝ (jointRangeSet Θ₁ Θ₂ θ₁ θ₂ φ₁ φ₂)

/-! ### Section 2: Mixed-Integer Rounding Prototypes -/

/-- Simple mixed-integer set $Y_{\mathrm{MI}} = \{(y_1, y_2) \in \mathbb{Z} \times \mathbb{R}_+ :
y_1 \le \pi_0 + y_2\}$. -/
def simpleMISet (π₀ : ℝ) : Set (ℝ × ℝ) :=
  {y | (∃ z : ℤ, (z : ℝ) = y.1) ∧ 0 ≤ y.2 ∧ y.1 ≤ π₀ + y.2}

theorem mem_simpleMISet_iff {π₀ : ℝ} {y : ℝ × ℝ} :
    y ∈ simpleMISet π₀ ↔ (∃ z : ℤ, (z : ℝ) = y.1) ∧ 0 ≤ y.2 ∧ y.1 ≤ π₀ + y.2 := by
  delta simpleMISet
  rfl

/-- Simple mixed-integer cone $K_{\mathrm{MI}} = \{(y_1, y_2) : y_1 - y_2 \le \pi_0,\;
y_2 \ge 0\}$. -/
def simpleMICone (π₀ : ℝ) : Set (ℝ × ℝ) :=
  {y | y.1 - y.2 ≤ π₀ ∧ 0 ≤ y.2}

@[simp]
theorem mem_simpleMICone_iff {π₀ : ℝ} {y : ℝ × ℝ} :
    y ∈ simpleMICone π₀ ↔ y.1 - y.2 ≤ π₀ ∧ 0 ≤ y.2 := by
  delta simpleMICone
  rfl

/-- Mixed-integer feasible set $(\mathbb{R}^{n_N} \times \mathbb{Z}^{n_I}) \cap P$. -/
def miSet {nN nI : ℕ}
    (P : Set (EuclideanSpace ℝ (Fin nN) × EuclideanSpace ℝ (Fin nI))) :
    Set (EuclideanSpace ℝ (Fin nN) × EuclideanSpace ℝ (Fin nI)) :=
  {x | x ∈ P ∧ ∀ i : Fin nI, ∃ z : ℤ, (z : ℝ) = x.2.ofLp i}

/-! ### Section 3: S-Free Sets and Ray Exit Step Lengths -/

/-- A closed convex set $C$ is $S$-free if $\mathrm{int}(C) \cap S = \varnothing$. -/
def IsSFree {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (C S : Set E) : Prop :=
  IsClosed C ∧ Convex ℝ C ∧ Disjoint (interior C) S

theorem isSFree_def {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (C S : Set E) :
    IsSFree C S = (IsClosed C ∧ Convex ℝ C ∧ Disjoint (interior C) S) := by
  delta IsSFree
  rfl

/-- Ray exit step length $\eta^* = \sup\{\eta \ge 0 : y' + \eta r \in C\} \in [0, \infty]$. -/
def rayStepLength {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (C : Set E) (y' r : E) : ENNReal :=
  sSup ((fun η : NNReal ↦ (η : ENNReal)) '' {η : NNReal | y' + (η : ℝ) • r ∈ C})

theorem rayStepLength_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (C : Set E) (y' r : E) :
    rayStepLength C y' r =
      sSup ((fun η : NNReal ↦ (η : ENNReal)) '' {η : NNReal | y' + (η : ℝ) • r ∈ C}) := by
  delta rayStepLength
  rfl

theorem coe_le_rayStepLength {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {C : Set E} {y' r : E} {η : NNReal} (h : y' + (η : ℝ) • r ∈ C) :
    (η : ENNReal) ≤ rayStepLength C y' r := by
  rw [rayStepLength_def]
  exact le_sSup ⟨η, h, rfl⟩

/-! ### Section 4.1: Canonical Parabolic Bowl and Transformed Cone -/

/-- Parabolic bowl function $q(\tilde{y}) = \tilde{y}_1 - \tilde{y}_2^2 / \Delta$. -/
def bowlFn (Δ : ℝ) (y : ℝ × ℝ) : ℝ :=
  y.1 - y.2 ^ 2 / Δ

theorem bowlFn_def (Δ : ℝ) (y : ℝ × ℝ) :
    bowlFn Δ y = y.1 - y.2 ^ 2 / Δ := by
  delta bowlFn
  rfl

/-- Parabolic bowl $C_{\mathrm{P}} = \{\tilde{y} \in \mathbb{R}^2 : q(\tilde{y}) \le 0\}$. -/
def parabolicBowl (Δ : ℝ) : Set (ℝ × ℝ) :=
  {y | bowlFn Δ y ≤ 0}

@[simp]
theorem mem_parabolicBowl_iff {Δ : ℝ} {y : ℝ × ℝ} :
    y ∈ parabolicBowl Δ ↔ bowlFn Δ y ≤ 0 := by
  delta parabolicBowl
  rfl

/-- Parabolic boundary $\mathrm{bd}(C_{\mathrm{P}}) = \{q(\tilde{y}) = 0\}$. -/
def parabolicBoundary (Δ : ℝ) : Set (ℝ × ℝ) :=
  {y | bowlFn Δ y = 0}

@[simp]
theorem mem_parabolicBoundary_iff {Δ : ℝ} {y : ℝ × ℝ} :
    y ∈ parabolicBoundary Δ ↔ bowlFn Δ y = 0 := by
  delta parabolicBoundary
  rfl

/-- Closed exterior $\mathrm{cl}(C_{\mathrm{P}}^c) = \{q(\tilde{y}) \ge 0\}$. -/
def parabolicExterior (Δ : ℝ) : Set (ℝ × ℝ) :=
  {y | 0 ≤ bowlFn Δ y}

@[simp]
theorem mem_parabolicExterior_iff {Δ : ℝ} {y : ℝ × ℝ} :
    y ∈ parabolicExterior Δ ↔ 0 ≤ bowlFn Δ y := by
  delta parabolicExterior
  rfl

/-- Action of the $2 \times 2$ frame matrix $D = [d\ d_\perp]$ with $d_\perp = (-d_2, d_1)$
on a planar vector. -/
def orthFrame2 (d y : ℝ × ℝ) : ℝ × ℝ :=
  (d.1 * y.1 - d.2 * y.2, d.2 * y.1 + d.1 * y.2)

@[simp]
theorem orthFrame2_apply (d y : ℝ × ℝ) :
    orthFrame2 d y = (d.1 * y.1 - d.2 * y.2, d.2 * y.1 + d.1 * y.2) := by
  delta orthFrame2
  rfl

/-- Inverse action $D^\top y$ for $D = [d\ d_\perp]$. -/
def orthFrame2Transpose (d y : ℝ × ℝ) : ℝ × ℝ :=
  (d.1 * y.1 + d.2 * y.2, -d.2 * y.1 + d.1 * y.2)

@[simp]
theorem orthFrame2Transpose_apply (d y : ℝ × ℝ) :
    orthFrame2Transpose d y = (d.1 * y.1 + d.2 * y.2, -d.2 * y.1 + d.1 * y.2) := by
  delta orthFrame2Transpose
  rfl

/-- Affine coordinate map $T(\tilde{y}) = D(\tilde{y} + c)$ from centered canonical
coordinates to original coordinates. -/
def canonTransform (d c y : ℝ × ℝ) : ℝ × ℝ :=
  orthFrame2 d (y.1 + c.1, y.2 + c.2)

@[simp]
theorem canonTransform_apply (d c y : ℝ × ℝ) :
    canonTransform d c y = orthFrame2 d (y.1 + c.1, y.2 + c.2) := by
  delta canonTransform
  rfl

/-- Quadratic coefficient $\nu_i = -r_{i2}^2 / \Delta$ along ray $r_i$. -/
def rayQuadNu (Δ : ℝ) (r : ℝ × ℝ) : ℝ :=
  -r.2 ^ 2 / Δ

/-- Linear coefficient $\chi_i = r_{i1} - \frac{2 y'_2}{\Delta} r_{i2}$ along ray $r_i$. -/
def rayQuadChi (Δ : ℝ) (y' r : ℝ × ℝ) : ℝ :=
  r.1 - 2 * y'.2 / Δ * r.2

/-- Quadratic restriction $h_i(\lambda) = q(y' + \lambda r_i)$ along ray $r_i$. -/
def rayQuadEval (Δ : ℝ) (y' r : ℝ × ℝ) (lam : ℝ) : ℝ :=
  rayQuadNu Δ r * lam ^ 2 + rayQuadChi Δ y' r * lam + bowlFn Δ y'

/-- Recession ray predicate $r_2 = 0 \wedge r_1 < 0$ for the left-opening parabolic bowl. -/
def IsRecessionRay (r : ℝ × ℝ) : Prop :=
  r.2 = 0 ∧ r.1 < 0

theorem isRecessionRay_def (r : ℝ × ℝ) :
    IsRecessionRay r = (r.2 = 0 ∧ r.1 < 0) := by
  delta IsRecessionRay
  rfl

/-! ### Section 4.3: Support Function and Aggregated Coefficients -/

/-- Support function $\sigma(\mu) = \sup_{y \in S} \mu^\top y \in \mathbb{R} \cup \{\infty\}$. -/
def supportFn (S : Set (ℝ × ℝ)) (μ : ℝ × ℝ) : EReal :=
  ⨆ y ∈ S, ((μ.1 * y.1 + μ.2 * y.2 : ℝ) : EReal)

theorem supportFn_def (S : Set (ℝ × ℝ)) (μ : ℝ × ℝ) :
    supportFn S μ = ⨆ y ∈ S, ((μ.1 * y.1 + μ.2 * y.2 : ℝ) : EReal) := by
  delta supportFn
  rfl

/-- Aggregated quadratic matrix $Q(\mu) = \mu_1 \Theta_1 + \mu_2 \Theta_2$. -/
def aggQuad {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)) (μ : ℝ × ℝ) :
    Matrix.SymmFrobenius (Fin n) :=
  μ.1 • Θ₁ + μ.2 • Θ₂

theorem aggQuad_def {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)) (μ : ℝ × ℝ) :
    aggQuad Θ₁ Θ₂ μ = μ.1 • Θ₁ + μ.2 • Θ₂ := by
  delta aggQuad
  rfl

/-- Aggregated linear vector $\varrho(\mu) = \mu_1 \theta_1 + \mu_2 \theta_2$. -/
def aggLin {n : ℕ} (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (μ : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  μ.1 • θ₁ + μ.2 • θ₂

theorem aggLin_def {n : ℕ} (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (μ : ℝ × ℝ) :
    aggLin θ₁ θ₂ μ = μ.1 • θ₁ + μ.2 • θ₂ := by
  delta aggLin
  rfl

/-! ### Appendix A: Fixed-Direction Nonconvexity Conditions -/

/-- Common kernel $\mathcal{N}_0 = \ker \Theta_1 \cap \ker \Theta_2$. -/
def commonKernel {n : ℕ} [DecidableEq (Fin n)]
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.ker (Matrix.toEuclideanLin Θ₁.toMatrix) ⊓
    LinearMap.ker (Matrix.toEuclideanLin Θ₂.toMatrix)

/-- Condition (b1): $\{\theta_1, \theta_2\} \subseteq (\ker \Theta_1 \cap \ker \Theta_2)^\perp$. -/
def CondB1 {n : ℕ} [DecidableEq (Fin n)]
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)) (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x ∈ commonKernel Θ₁ Θ₂, inner ℝ θ₁ x = 0 ∧ inner ℝ θ₂ x = 0

/-- Condition (b2): $d_2 \Theta_1 = d_1 \Theta_2$. -/
def CondB2 {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)) (d : ℝ × ℝ) : Prop :=
  d.2 • Θ₁ = d.1 • Θ₂

/-- Condition (b3): $-d \in F_H(\mathbb{R}^n)$. -/
def CondB3 {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)) (d : ℝ × ℝ) : Prop :=
  (-d.1, -d.2) ∈ homogJointRange Θ₁ Θ₂

/-- Condition (b4): for every $u \in F_H^{-1}(-d)$,
$d_1 \theta_2^\top u \ne d_2 \theta_1^\top u$. -/
def CondB4 {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (d : ℝ × ℝ) : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin n),
    quadHomog Θ₁ Θ₂ u = (-d.1, -d.2) → d.1 * inner ℝ θ₂ u ≠ d.2 * inner ℝ θ₁ u

end

end

end Papers.arxiv_2608_03318
