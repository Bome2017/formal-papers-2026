module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zilin Jiang, Jeck Lim, Skand Parvatikar,
   "Unbalancing unit vectors", arXiv:2609.31389, https://arxiv.org/abs/2609.31389. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Cube Sections, Quadratic Rounding, and Extremal Measures

This module formalizes the cube-section second-moment theorem, hollow quadratic rounding,
extremal trinary cube-section measures, and maximizer entry inequalities in Lean with standard
axioms for Zilin Jiang, Jeck Lim, and Skand Parvatikar, *Unbalancing unit vectors*
(`arXiv:2609.31389`).

## Main declarations

* `Papers.arxiv_2609_31389.unitCube`, `Papers.arxiv_2609_31389.signCube`,
  `Papers.arxiv_2609_31389.tritCube`: the cube `[-1, 1]^ι`, its sign vertices `{±1}^ι`, and
  its trinary points `{0, ±1}^ι` in `EuclideanSpace ℝ ι`.
* `Papers.arxiv_2609_31389.projMatrix`: the standard-basis matrix of the orthogonal projection
  `K.starProjection` onto a subspace `K ≤ EuclideanSpace ℝ ι`.
* `Papers.arxiv_2609_31389.secondMomentMatrix`: the second-moment matrix
  `(∫ v, v_i v_j ∂μ)_{i,j}` of a measure `μ` on `EuclideanSpace ℝ ι`.
* `Papers.arxiv_2609_31389.exists_probMeasure_unitCube_inter_secondMomentMatrix`:
  Ball and Prodromou's cube-section second-moment theorem, proved under standard Lean axioms
  via extreme-point dimension counting, strong induction on subspace dimension, Carathéodory
  compactness of finite-dimensional convex hulls, and geometric Hahn–Banach separation.
* `Papers.arxiv_2609_31389.exists_mem_signCube_dotProduct_mulVec_ge`: rounding a point of
  `[-1, 1]^ι` to `{±1}^ι` without decreasing a hollow quadratic form.
* `Papers.arxiv_2609_31389.exists_probMeasure_tritCube_inter_of_posSemidef_le_trace`:
  existence of a Borel probability measure supported on `{0, ±1}^ι ∩ im(Q)` with second moment
  `Proj_{im(Q)}` attaining `v^T Q v = tr(Q)` almost surely whenever `x^T Q x ≤ tr(Q)` on
  `[-1, 1]^ι ∩ im(Q)`.
* `Papers.arxiv_2609_31389.sum_abs_le_mul_mulVec_and_eq_zero_of_isMaxOn_unitCube`:
  row-entry and zero-coordinate constraints at a trinary maximizer of a symmetric hollow
  quadratic form over `[-1, 1]^ι`.

## Source correspondence

* `vaaler.tex`, `\label{thm:bp1}` (Theorem 4):
  `exists_probMeasure_unitCube_inter_secondMomentMatrix`.
* `vaaler.tex`, `\label{lem:rounding}` (Lemma 5):
  `exists_mem_signCube_dotProduct_mulVec_ge`, `dotProduct_mulVec_le_of_forall_mem_signCube`.
* `vaaler.tex`, `\label{lem:extremal}` (Lemma 7):
  `exists_probMeasure_tritCube_inter_of_posSemidef_le_trace`.
* `vaaler.tex`, `\label{lem:maximizer}` (Lemma 8):
  `sum_abs_le_mul_mulVec_and_eq_zero_of_isMaxOn_unitCube`.
-/

public section

open Filter Matrix MeasureTheory Set Submodule WithLp
open scoped ComplexOrder ENNReal InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2609_31389

/-! ### Cube subsets of Euclidean space -/

/-- The solid hypercube `[-1, 1]^ι` in `EuclideanSpace ℝ ι`. -/
def unitCube (ι : Type*) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, |x.ofLp i| ≤ 1}

theorem unitCube_def (ι : Type*) :
    unitCube ι = {x : EuclideanSpace ℝ ι | ∀ i, |x.ofLp i| ≤ 1} := by rfl

@[simp, grind =]
theorem mem_unitCube_iff {ι : Type*} {x : EuclideanSpace ℝ ι} :
    x ∈ unitCube ι ↔ ∀ i, |x.ofLp i| ≤ 1 := by rfl

theorem zero_mem_unitCube (ι : Type*) : (0 : EuclideanSpace ℝ ι) ∈ unitCube ι := by simp

theorem neg_mem_unitCube {ι : Type*} {x : EuclideanSpace ℝ ι} (hx : x ∈ unitCube ι) :
    -x ∈ unitCube ι := fun i ↦ by simpa using hx i

theorem neg_mem_unitCube_iff {ι : Type*} {x : EuclideanSpace ℝ ι} :
    -x ∈ unitCube ι ↔ x ∈ unitCube ι :=
  ⟨fun h ↦ neg_neg x ▸ neg_mem_unitCube h, neg_mem_unitCube⟩

theorem convex_unitCube (ι : Type*) : Convex ℝ (unitCube ι) := by
  intro x hx y hy a b ha hb hab i
  simp only [mem_unitCube_iff] at hx hy ⊢
  simp only [ofLp_add, ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  nlinarith [hx i, hy i]

theorem isClosed_unitCube (ι : Type*) : IsClosed (unitCube ι) := by
  have h_eq : unitCube ι = ⋂ i : ι, {x : EuclideanSpace ℝ ι | |x.ofLp i| ≤ 1} := by ext; simp
  exact h_eq ▸ isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) continuous_const

theorem isCompact_unitCube (ι : Type*) : IsCompact (unitCube ι) := by
  have h_eq : unitCube ι =
      (PiLp.homeomorph 2 (fun _ : ι ↦ ℝ)).symm '' (univ.pi fun _ : ι ↦ Icc (-1 : ℝ) 1) := by
    ext x
    exact ⟨fun hx ↦ ⟨x.ofLp, fun i _ ↦ abs_le.mp (hx i), rfl⟩,
      fun ⟨y, hy, hxy⟩ i ↦ hxy ▸ abs_le.mpr (hy i (mem_univ i))⟩
  exact h_eq ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.homeomorph 2 _).symm.continuous

theorem norm_sq_le_card_of_mem_unitCube {ι : Type*} [Fintype ι] {x : EuclideanSpace ℝ ι}
    (hx : x ∈ unitCube ι) : ‖x‖ ^ 2 ≤ (Fintype.card ι : ℝ) := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ ?_).trans_eq (by simp)
  have h1 : ‖x i‖ ≤ 1 := by simpa [Real.norm_eq_abs] using hx i
  nlinarith [norm_nonneg (x i)]

/-- The discrete hypercube `{±1}^ι` of sign vectors in `EuclideanSpace ℝ ι`. -/
def signCube (ι : Type*) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, x.ofLp i = 1 ∨ x.ofLp i = -1}

theorem signCube_def (ι : Type*) :
    signCube ι = {x : EuclideanSpace ℝ ι | ∀ i, x.ofLp i = 1 ∨ x.ofLp i = -1} := by rfl

@[simp, grind =]
theorem mem_signCube_iff {ι : Type*} {x : EuclideanSpace ℝ ι} :
    x ∈ signCube ι ↔ ∀ i, x.ofLp i = 1 ∨ x.ofLp i = -1 := by rfl

theorem abs_ofLp_of_mem_signCube {ι : Type*} {x : EuclideanSpace ℝ ι}
    (hx : x ∈ signCube ι) (i : ι) : |x.ofLp i| = 1 := by rcases hx i with h | h <;> simp [h]

theorem sq_ofLp_of_mem_signCube {ι : Type*} {x : EuclideanSpace ℝ ι}
    (hx : x ∈ signCube ι) (i : ι) : (x.ofLp i) ^ 2 = 1 := by rcases hx i with h | h <;> simp [h]

theorem signCube_subset_unitCube (ι : Type*) : signCube ι ⊆ unitCube ι := fun _ hx i ↦
  (abs_ofLp_of_mem_signCube hx i).le

/-- The trinary cube `{0, ±1}^ι` in `EuclideanSpace ℝ ι`. -/
def tritCube (ι : Type*) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, x.ofLp i = 0 ∨ x.ofLp i = 1 ∨ x.ofLp i = -1}

theorem tritCube_def (ι : Type*) :
    tritCube ι = {x : EuclideanSpace ℝ ι | ∀ i, x.ofLp i = 0 ∨ x.ofLp i = 1 ∨ x.ofLp i = -1} := by
  rfl

@[simp, grind =]
theorem mem_tritCube_iff {ι : Type*} {x : EuclideanSpace ℝ ι} :
    x ∈ tritCube ι ↔ ∀ i, x.ofLp i = 0 ∨ x.ofLp i = 1 ∨ x.ofLp i = -1 := by rfl

theorem signCube_subset_tritCube (ι : Type*) : signCube ι ⊆ tritCube ι := fun _ hx i ↦
  Or.inr (hx i)

theorem tritCube_subset_unitCube (ι : Type*) : tritCube ι ⊆ unitCube ι := fun _ hx i ↦ by
  rcases hx i with h | h | h <;> simp [h]

theorem abs_ofLp_of_mem_tritCube_of_ne_zero {ι : Type*} {x : EuclideanSpace ℝ ι}
    (hx : x ∈ tritCube ι) {i : ι} (hi : x.ofLp i ≠ 0) : |x.ofLp i| = 1 := by
  rcases hx i with h | h | h
  · exact absurd h hi
  · simp [h]
  · simp [h]

theorem sq_ofLp_of_mem_tritCube_of_ne_zero {ι : Type*} {x : EuclideanSpace ℝ ι}
    (hx : x ∈ tritCube ι) {i : ι} (hi : x.ofLp i ≠ 0) : (x.ofLp i) ^ 2 = 1 := by
  rw [← sq_abs, abs_ofLp_of_mem_tritCube_of_ne_zero hx hi, one_pow]

theorem isClosed_tritCube (ι : Type*) : IsClosed (tritCube ι) := by
  have h_eq : tritCube ι =
      ⋂ i : ι, ({x : EuclideanSpace ℝ ι | x.ofLp i = 0} ∪
        ({x : EuclideanSpace ℝ ι | x.ofLp i = 1} ∪
          {x : EuclideanSpace ℝ ι | x.ofLp i = -1})) := by ext; simp [Set.mem_iInter]
  exact h_eq ▸ isClosed_iInter fun _ ↦ (isClosed_eq (by fun_prop) continuous_const).union
    ((isClosed_eq (by fun_prop) continuous_const).union
      (isClosed_eq (by fun_prop) continuous_const))

theorem finite_tritCube (ι : Type*) [Finite ι] : (tritCube ι).Finite := by
  classical
  have := Fintype.ofFinite ι
  let T : Finset ℝ := {0, 1, -1}
  refine ((Finset.finite_toSet (Fintype.piFinset fun _ : ι ↦ T)).image
    (fun f : ι → ℝ ↦ (toLp 2 f : EuclideanSpace ℝ ι))).subset fun x hx ↦ ?_
  exact ⟨x.ofLp, by simpa [T] using hx, rfl⟩

/-- `tritCube ι` packaged as a `Finset` when `ι` is finite. -/
noncomputable def tritCubeFinset (ι : Type*) [Finite ι] : Finset (EuclideanSpace ℝ ι) :=
  (finite_tritCube ι).toFinset

@[simp, grind =]
theorem mem_tritCubeFinset_iff {ι : Type*} [Finite ι] {x : EuclideanSpace ℝ ι} :
    x ∈ tritCubeFinset ι ↔ x ∈ tritCube ι := Set.Finite.mem_toFinset _

@[simp]
theorem coe_tritCubeFinset (ι : Type*) [Finite ι] :
    (tritCubeFinset ι : Set (EuclideanSpace ℝ ι)) = tritCube ι := Set.Finite.coe_toFinset _

/-! ### Private Euclidean and matrix inner-product helpers -/

private theorem inner_euclideanSpace_eq_dotProduct {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℝ ι) : ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private theorem norm_sq_eq_dotProduct {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [dotProduct, sq]

private theorem dotProduct_mulVec_comm_of_isSymm {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (x y : ι → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  conv_lhs => rw [Matrix.dotProduct_mulVec, ← hA.eq, Matrix.vecMul_transpose, dotProduct_comm]

private theorem dotProduct_mulVec_add_add_sub_of_isSymm {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (x y : ι → ℝ) :
    (x + y) ⬝ᵥ (A *ᵥ (x + y)) + (x - y) ⬝ᵥ (A *ᵥ (x - y)) =
      2 * (x ⬝ᵥ (A *ᵥ x)) + 2 * (y ⬝ᵥ (A *ᵥ y)) := by
  have hsym := dotProduct_mulVec_comm_of_isSymm hA y x
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub, hsym]
  ring

private theorem card_abs_eq_one_le_norm_sq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ((Finset.univ.filter fun i : ι ↦ |x.ofLp i| = 1).card : ℝ) ≤ ‖x‖ ^ 2 := by
  let S := Finset.univ.filter fun i : ι ↦ |x.ofLp i| = 1
  rw [PiLp.norm_sq_eq_of_L2]
  calc (S.card : ℝ) = ∑ i ∈ S, (1 : ℝ) := by simp
    _ = ∑ i ∈ S, ‖x i‖ ^ 2 := Finset.sum_congr rfl fun i hi ↦ by
        have h2 : ‖x i‖ = 1 := by simpa [Real.norm_eq_abs] using (Finset.mem_filter.mp hi).2
        simp [h2]
    _ ≤ ∑ i : ι, ‖x i‖ ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-! ### Orthogonal projection matrices -/

/-- The matrix in the standard basis of the orthogonal projection onto a subspace `K` of
`EuclideanSpace ℝ ι`. -/
noncomputable def projMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℝ (EuclideanSpace ℝ ι)) : Matrix ι ι ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis (EuclideanSpace.basisFun ι ℝ).toBasis
    K.starProjection.toLinearMap

theorem projMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℝ (EuclideanSpace ℝ ι)) :
    projMatrix K =
      LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis
        (EuclideanSpace.basisFun ι ℝ).toBasis K.starProjection.toLinearMap := by rfl

@[simp]
theorem toEuclideanLin_projMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℝ (EuclideanSpace ℝ ι)) :
    Matrix.toEuclideanLin (projMatrix K) = K.starProjection.toLinearMap := by
  rw [projMatrix, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]

theorem projMatrix_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℝ (EuclideanSpace ℝ ι)) (x : EuclideanSpace ℝ ι) :
    projMatrix K *ᵥ x.ofLp = (K.starProjection x).ofLp := by
  change (Matrix.toEuclideanLin (projMatrix K) x).ofLp = (K.starProjection x).ofLp
  rw [toEuclideanLin_projMatrix]; rfl

theorem mulVec_projMatrix_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Submodule ℝ (EuclideanSpace ℝ ι)} {x : EuclideanSpace ℝ ι} (hx : x ∈ K) :
    projMatrix K *ᵥ x.ofLp = x.ofLp := by
  rw [projMatrix_mulVec, K.starProjection_eq_self_iff.mpr hx]

theorem mulVec_projMatrix_of_mem_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Submodule ℝ (EuclideanSpace ℝ ι)} {x : EuclideanSpace ℝ ι} (hx : x ∈ Kᗮ) :
    projMatrix K *ᵥ x.ofLp = 0 := by
  rw [projMatrix_mulVec, K.starProjection_apply_eq_zero_iff.mpr hx, ofLp_zero]

theorem isSymm_projMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℝ (EuclideanSpace ℝ ι)) : (projMatrix K).IsSymm := by
  ext i j
  let e : ι → EuclideanSpace ℝ ι := fun k ↦ toLp 2 (Pi.single k 1)
  have h : ∀ a b, (e a).ofLp ⬝ᵥ (projMatrix K *ᵥ (e b).ofLp) = ⟪e a, K.starProjection (e b)⟫_ℝ :=
    fun a b ↦ by rw [projMatrix_mulVec, inner_euclideanSpace_eq_dotProduct]
  have h1 : (projMatrix K)ᵀ i j = (e j).ofLp ⬝ᵥ (projMatrix K *ᵥ (e i).ofLp) := by simp [e]
  have h2 : projMatrix K i j = (e i).ofLp ⬝ᵥ (projMatrix K *ᵥ (e j).ofLp) := by simp [e]
  rw [h1, h2, h, h, ← K.inner_starProjection_left_eq_right, real_inner_comm]

@[simp]
theorem projMatrix_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℝ (EuclideanSpace ℝ ι)) : projMatrix K * projMatrix K = projMatrix K := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, toEuclideanLin_projMatrix]
  exact LinearMap.ext fun x ↦ K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem x)

theorem posSemidef_projMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℝ (EuclideanSpace ℝ ι)) : (projMatrix K).PosSemidef := by
  have h_eq : (projMatrix K)ᴴ * projMatrix K = projMatrix K := by
    rw [conjTranspose_eq_transpose_of_trivial, (isSymm_projMatrix K).eq, projMatrix_mul_self]
  exact h_eq ▸ posSemidef_conjTranspose_mul_self (projMatrix K)

@[simp]
theorem trace_projMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℝ (EuclideanSpace ℝ ι)) :
    (projMatrix K).trace = (Module.finrank ℝ K : ℝ) := by
  rw [projMatrix, ← LinearMap.trace_eq_matrix_trace]
  exact (⟨K.starProjection_apply_mem, fun _ hx ↦ K.starProjection_eq_self_iff.mpr hx⟩ :
    LinearMap.IsProj K K.starProjection.toLinearMap).trace

@[simp]
theorem projMatrix_bot {ι : Type*} [Fintype ι] [DecidableEq ι] :
    projMatrix (⊥ : Submodule ℝ (EuclideanSpace ℝ ι)) = 0 := by
  simp [projMatrix, starProjection_bot]

@[simp]
theorem projMatrix_top {ι : Type*} [Fintype ι] [DecidableEq ι] :
    projMatrix (⊤ : Submodule ℝ (EuclideanSpace ℝ ι)) = 1 := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_projMatrix, Matrix.toLpLin_one]
  exact LinearMap.ext fun _ ↦ (⊤ : Submodule ℝ _).starProjection_eq_self_iff.mpr trivial

theorem projMatrix_span_singleton_of_norm_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : EuclideanSpace ℝ ι} (hu : ‖u‖ = 1) :
    projMatrix (ℝ ∙ u) = Matrix.vecMulVec u.ofLp u.ofLp := by
  ext i j
  have hmul : projMatrix (ℝ ∙ u) *ᵥ Pi.single j 1 =
      (Matrix.vecMulVec u.ofLp u.ofLp) *ᵥ Pi.single j 1 := by
    have h1 := projMatrix_mulVec (ℝ ∙ u) (toLp 2 (Pi.single j 1))
    rw [ofLp_toLp, starProjection_unit_singleton ℝ hu, inner_euclideanSpace_eq_dotProduct] at h1
    rw [h1]; ext k
    simp only [ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simpa [Matrix.mulVec_single_one] using congr_fun hmul i

theorem projMatrix_mul_projMatrix_eq_zero_of_isOrtho {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K L : Submodule ℝ (EuclideanSpace ℝ ι)} (hKL : K ⟂ L) :
    projMatrix K * projMatrix L = 0 := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, toEuclideanLin_projMatrix, toEuclideanLin_projMatrix, map_zero]
  exact LinearMap.ext fun x ↦ by
    simpa using DFunLike.congr_fun hKL.starProjection_comp_starProjection x

theorem projMatrix_sup_of_isOrtho {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K L : Submodule ℝ (EuclideanSpace ℝ ι)} (hKL : K ⟂ L) :
    projMatrix (K ⊔ L) = projMatrix K + projMatrix L := by
  apply Matrix.toEuclideanLin.injective
  rw [map_add, toEuclideanLin_projMatrix, toEuclideanLin_projMatrix, toEuclideanLin_projMatrix]
  refine LinearMap.ext fun x ↦ ?_
  change (K ⊔ L).starProjection x = K.starProjection x + L.starProjection x
  refine eq_starProjection_of_mem_of_inner_eq_zero
    (add_mem (Submodule.mem_sup_left (K.starProjection_apply_mem x))
      (Submodule.mem_sup_right (L.starProjection_apply_mem x))) fun y hy ↦ ?_
  rcases Submodule.mem_sup.mp hy with ⟨u, hu, v, hv, rfl⟩
  have hK_L : K.starProjection x ∈ Lᗮ :=
    Submodule.isOrtho_iff_le.mp hKL (K.starProjection_apply_mem x)
  have hL_K : L.starProjection x ∈ Kᗮ :=
    Submodule.isOrtho_iff_le.mp hKL.symm (L.starProjection_apply_mem x)
  rw [inner_add_right]
  have h1 : ⟪x - (K.starProjection x + L.starProjection x), u⟫_ℝ = 0 := by
    rw [sub_add_eq_sub_sub, inner_sub_left, starProjection_inner_eq_zero x u hu,
      (K.mem_orthogonal' _).mp hL_K u hu, sub_zero]
  have h2 : ⟪x - (K.starProjection x + L.starProjection x), v⟫_ℝ = 0 := by
    rw [add_comm (K.starProjection x), sub_add_eq_sub_sub, inner_sub_left,
      starProjection_inner_eq_zero x v hv, (L.mem_orthogonal' _).mp hK_L v hv, sub_zero]
  rw [h1, h2, add_zero]

theorem posSemidef_one_sub_projMatrix_sub_projMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K L : Submodule ℝ (EuclideanSpace ℝ ι)} (hKL : K ⟂ L) :
    (1 - projMatrix K - projMatrix L).PosSemidef := by
  rw [sub_sub, ← projMatrix_sup_of_isOrtho hKL]
  set P := 1 - projMatrix (K ⊔ L)
  have hPsym : P.IsSymm := Matrix.IsSymm.sub Matrix.isSymm_one (isSymm_projMatrix _)
  have h_eq : Pᴴ * P = P := by
    rw [conjTranspose_eq_transpose_of_trivial, hPsym.eq]
    simp [P, sub_mul, mul_sub, projMatrix_mul_self]
  exact h_eq ▸ posSemidef_conjTranspose_mul_self P

theorem projMatrix_diag_add_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K L : Submodule ℝ (EuclideanSpace ℝ ι)} (hKL : K ⟂ L) (j : ι) :
    projMatrix K j j + projMatrix L j j ≤ 1 := by
  have h := (posSemidef_one_sub_projMatrix_sub_projMatrix hKL).diag_nonneg (i := j)
  simp only [Matrix.sub_apply, Matrix.one_apply_eq] at h
  linarith

theorem projMatrix_diag_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℝ (EuclideanSpace ℝ ι)) (j : ι) :
    0 ≤ projMatrix K j j :=
  (posSemidef_projMatrix K).diag_nonneg

theorem projMatrix_diag_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℝ (EuclideanSpace ℝ ι)) (j : ι) :
    projMatrix K j j ≤ 1 := by
  have h := projMatrix_diag_add_le_one (K := K) (L := ⊥)
    (Submodule.isOrtho_iff_inner_eq.mpr fun _ _ y hy ↦ by
      rw [(Submodule.mem_bot ℝ).mp hy, inner_zero_right]) j
  simpa using h

/-! ### Second-moment matrices and positive semidefinite trace identities -/

/-- The second-moment matrix `(∫ v, v_i v_j ∂μ)_{i,j}` of a measure `μ` on `EuclideanSpace ℝ ι`. -/
noncomputable def secondMomentMatrix {ι : Type*}
    (μ : Measure (EuclideanSpace ℝ ι)) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ v, v.ofLp i * v.ofLp j ∂μ

theorem secondMomentMatrix_def {ι : Type*} (μ : Measure (EuclideanSpace ℝ ι)) :
    secondMomentMatrix μ = Matrix.of fun i j ↦ ∫ v, v.ofLp i * v.ofLp j ∂μ := by rfl

@[simp, grind =]
theorem secondMomentMatrix_apply {ι : Type*} (μ : Measure (EuclideanSpace ℝ ι)) (i j : ι) :
    secondMomentMatrix μ i j = ∫ v, v.ofLp i * v.ofLp j ∂μ := by rfl

theorem isSymm_secondMomentMatrix {ι : Type*} (μ : Measure (EuclideanSpace ℝ ι)) :
    (secondMomentMatrix μ).IsSymm := by
  ext i j
  simp [mul_comm]

/-- Any continuous map into a normed space is integrable against a finite measure supported in
`unitCube ι`. -/
theorem integrable_of_continuous_of_support_subset_unitCube
    {ι E : Type*} [Finite ι] [NormedAddCommGroup E]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ]
    (hsupp : μ.support ⊆ unitCube ι) {f : EuclideanSpace ℝ ι → E} (hf : Continuous f) :
    Integrable f μ := by
  have := Fintype.ofFinite ι
  obtain ⟨C, hC⟩ := (isCompact_unitCube ι).exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [μ.support_mem_ae] with v hv
  exact hC v (hsupp hv)

theorem trace_mul_secondMomentMatrix_eq_integral_transpose {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ] (hsupp : μ.support ⊆ unitCube ι)
    (A : Matrix ι ι ℝ) :
    (A * secondMomentMatrix μ).trace = ∫ v, v.ofLp ⬝ᵥ (Aᵀ *ᵥ v.ofLp) ∂μ := by
  have hint : ∀ i j : ι, Integrable (fun v : EuclideanSpace ℝ ι ↦ v.ofLp j * v.ofLp i) μ :=
    fun i j ↦ integrable_of_continuous_of_support_subset_unitCube hsupp (by fun_prop)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, secondMomentMatrix_apply]
  simp_rw [← integral_const_mul]
  have hsum : ∀ i : ι, ∑ j : ι, ∫ v, A i j * (v.ofLp j * v.ofLp i) ∂μ =
      ∫ v, ∑ j : ι, A i j * (v.ofLp j * v.ofLp i) ∂μ := fun i ↦
    (integral_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul _).symm
  simp_rw [hsum]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_of_continuous_of_support_subset_unitCube hsupp (by fun_prop)]
  congr with v
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem trace_mul_secondMomentMatrix {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ] (hsupp : μ.support ⊆ unitCube ι)
    (A : Matrix ι ι ℝ) :
    (A * secondMomentMatrix μ).trace = ∫ v, v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) ∂μ := by
  rw [trace_mul_secondMomentMatrix_eq_integral_transpose hsupp A]
  congr with v
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem trace_secondMomentMatrix {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ] (hsupp : μ.support ⊆ unitCube ι) :
    (secondMomentMatrix μ).trace = ∫ v, ‖v‖ ^ 2 ∂μ := by
  classical
  have h := trace_mul_secondMomentMatrix hsupp (1 : Matrix ι ι ℝ)
  rw [one_mul] at h
  rw [h]
  congr with v
  rw [Matrix.one_mulVec, norm_sq_eq_dotProduct]

private theorem dotProduct_mulVec_secondMomentMatrix {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ] (hsupp : μ.support ⊆ unitCube ι)
    (z : ι → ℝ) :
    z ⬝ᵥ (secondMomentMatrix μ *ᵥ z) = ∫ v, (z ⬝ᵥ v.ofLp) ^ 2 ∂μ := by
  have htr := trace_mul_secondMomentMatrix hsupp (Matrix.vecMulVec z z)
  have h1 : (Matrix.vecMulVec z z * secondMomentMatrix μ).trace =
      z ⬝ᵥ (secondMomentMatrix μ *ᵥ z) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [(isSymm_secondMomentMatrix μ).apply b a]; ring
  rw [← h1, htr]
  congr with v
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem posSemidef_secondMomentMatrix {ι : Type*} [Finite ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ] (hsupp : μ.support ⊆ unitCube ι) :
    (secondMomentMatrix μ).PosSemidef := by
  have := Fintype.ofFinite ι
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_secondMomentMatrix μ)) fun z ↦ ?_
  rw [star_trivial, dotProduct_mulVec_secondMomentMatrix hsupp z]
  exact integral_nonneg fun _ ↦ sq_nonneg _

private theorem trace_mul_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    (A * B).trace = ∑ i : ι, hA.1.eigenvalues i *
      (star (hA.1.eigenvectorUnitary : Matrix ι ι ℝ) * B * hA.1.eigenvectorUnitary) i i := by
  let U : Matrix ι ι ℝ := hA.1.eigenvectorUnitary
  have hspec : A = U * diagonal hA.1.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hA.1.spectral_theorem
  conv_lhs => rw [hspec]
  rw [mul_assoc U, mul_assoc U, Matrix.trace_mul_comm U,
    mul_assoc (Matrix.diagonal _ * star U) B U, mul_assoc (Matrix.diagonal _) (star U) (B * U),
    ← mul_assoc (star U) B U]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]; rfl

/-- The trace of a product of two positive semidefinite real matrices is nonnegative. -/
theorem trace_mul_nonneg_of_posSemidef {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  classical
  rw [trace_mul_eq_sum_eigenvalues hA]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hA.eigenvalues_nonneg i) ?_
  have hconj : (star (hA.1.eigenvectorUnitary : Matrix ι ι ℝ) * B *
      hA.1.eigenvectorUnitary).PosSemidef := by
    rw [star_eq_conjTranspose]; exact hB.conjTranspose_mul_mul_same _
  exact hconj.diag_nonneg

private theorem mul_eq_zero_of_posSemidef_of_trace_mul_eq_zero {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) (htr : (A * B).trace = 0) :
    B * A = 0 := by
  classical
  let U : Matrix ι ι ℝ := hA.1.eigenvectorUnitary
  have hspec : A = U * diagonal hA.1.eigenvalues * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply] using hA.1.spectral_theorem
  have hconj : (star U * B * U).PosSemidef := by
    rw [star_eq_conjTranspose]; exact hB.conjTranspose_mul_mul_same U
  have hsum : ∑ i : ι, hA.1.eigenvalues i * (star U * B * U) i i = 0 := by
    linarith [trace_mul_eq_sum_eigenvalues (B := B) hA]
  have hterm : ∀ i : ι, hA.1.eigenvalues i * (star U * B * U) i i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hA.eigenvalues_nonneg j) hconj.diag_nonneg).mp hsum i (Finset.mem_univ i)
  have hBUd : B * (U * diagonal hA.1.eigenvalues) = 0 := by
    ext k i
    have hc := congr_fun (Matrix.mulVec_single_one (B * U) i) k
    simp only [Matrix.col_apply] at hc
    rw [← mul_assoc, Matrix.mul_diagonal, ← hc, ← Matrix.mulVec_mulVec, Matrix.zero_apply]
    rcases mul_eq_zero.mp (hterm i) with heig | hdiag
    · simp [heig]
    · have hd : (star U * B * U) i i = star (U.col i) ⬝ᵥ (B *ᵥ U.col i) := by
        simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, dotProduct, Matrix.mulVec,
          Matrix.col_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hd] at hdiag
      have hzero : B *ᵥ U.col i = 0 := hB.dotProduct_mulVec_zero_iff.mp hdiag
      simp [hzero]
  rw [hspec, ← mul_assoc, hBUd, zero_mul]

/-! ### Cube-section second-moment theorem (Ball and Prodromou) -/

/-- Perturbation lemma in `unitCube ι ∩ K`: if `v ∈ unitCube ι ∩ K` has strictly fewer than
`finrank ℝ K` coordinates of absolute value `1`, then there is a nonzero vector `w ∈ K` and
`δ > 0` such that `v ± δ • w ∈ unitCube ι ∩ K`. -/
private theorem exists_perturbation_mem_unitCube_inter
    {ι : Type*} [Fintype ι]
    {K : Submodule ℝ (EuclideanSpace ℝ ι)} {v : EuclideanSpace ℝ ι}
    (hvCube : v ∈ unitCube ι) (hvK : v ∈ K)
    (hcard : (Finset.univ.filter fun i : ι ↦ |v.ofLp i| = 1).card < Module.finrank ℝ K) :
    ∃ w : EuclideanSpace ℝ ι, w ∈ K ∧ w ≠ 0 ∧
      ∃ δ : ℝ, 0 < δ ∧ v + δ • w ∈ unitCube ι ∩ (K : Set (EuclideanSpace ℝ ι)) ∧
        v - δ • w ∈ unitCube ι ∩ (K : Set (EuclideanSpace ℝ ι)) := by
  let S := Finset.univ.filter fun i : ι ↦ |v.ofLp i| = 1
  let res : K →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun x i ↦ x.1.ofLp i.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hnot_inj : ¬ Function.Injective res := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi, Fintype.card_coe] at hle; dsimp only [S] at hle; omega
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
  push Not at hnot_inj
  obtain ⟨wK, hwK_ker, hwK_ne⟩ := hnot_inj
  let w : EuclideanSpace ℝ ι := wK.1
  have hwK : w ∈ K := wK.2
  have hw_ne : w ≠ 0 := fun h ↦ hwK_ne (Subtype.ext h)
  have hwS : ∀ i ∈ S, w.ofLp i = 0 := fun i hi ↦ congr_fun (LinearMap.mem_ker.mp hwK_ker) ⟨i, hi⟩
  have hev_i : ∀ i : ι, ∀ᶠ δ : ℝ in 𝓝[>] 0,
      |v.ofLp i + δ * w.ofLp i| ≤ 1 ∧ |v.ofLp i - δ * w.ofLp i| ≤ 1 := fun i ↦ by
    by_cases hi : i ∈ S
    · exact Eventually.of_forall fun _ ↦ by simp [hwS i hi, (Finset.mem_filter.mp hi).2]
    · have hlt : |v.ofLp i| < 1 := lt_of_le_of_ne (hvCube i)
        (fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
      have h1 := (Continuous.continuousAt (by fun_prop) :
        ContinuousAt (fun δ : ℝ ↦ |v.ofLp i + δ * w.ofLp i|) 0).eventually
          (gt_mem_nhds (by simpa using hlt))
      have h2 := (Continuous.continuousAt (by fun_prop) :
        ContinuousAt (fun δ : ℝ ↦ |v.ofLp i - δ * w.ofLp i|) 0).eventually
          (gt_mem_nhds (by simpa using hlt))
      exact nhdsWithin_le_nhds ((h1.and h2).mono fun _ h ↦ ⟨h.1.le, h.2.le⟩)
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ ∀ i : ι,
      |v.ofLp i + δ * w.ofLp i| ≤ 1 ∧ |v.ofLp i - δ * w.ofLp i| ≤ 1 :=
    Filter.Eventually.and self_mem_nhdsWithin (eventually_all.mpr hev_i)
  obtain ⟨δ, hδ_pos, hδ_cube⟩ := hev.exists
  refine ⟨w, hwK, hw_ne, δ, hδ_pos, ⟨fun i ↦ ?_, K.add_mem hvK (K.smul_mem δ hwK)⟩,
    ⟨fun i ↦ ?_, K.sub_mem hvK (K.smul_mem δ hwK)⟩⟩
  · simpa [ofLp_add, ofLp_smul] using (hδ_cube i).1
  · simpa [ofLp_sub, ofLp_smul] using (hδ_cube i).2

/-- A continuous midpoint-convex function on `unitCube ι ∩ K` attains its maximum at a point `x`
with at least `finrank ℝ K` coordinates of absolute value `1`, hence `‖x‖ ^ 2 ≥ finrank ℝ K`. -/
private theorem exists_isMaxOn_unitCube_inter_and_finrank_le_norm_sq
    {ι : Type*} [Fintype ι] (K : Submodule ℝ (EuclideanSpace ℝ ι))
    {f : EuclideanSpace ℝ ι → ℝ} (hf_cont : Continuous f)
    (hf_mid : ∀ x ∈ unitCube ι ∩ (K : Set (EuclideanSpace ℝ ι)), ∀ w ∈ K,
      x + w ∈ unitCube ι ∩ (K : Set (EuclideanSpace ℝ ι)) →
      x - w ∈ unitCube ι ∩ (K : Set (EuclideanSpace ℝ ι)) →
      2 * f x ≤ f (x + w) + f (x - w)) :
    ∃ x ∈ unitCube ι ∩ (K : Set (EuclideanSpace ℝ ι)),
      IsMaxOn f (unitCube ι ∩ (K : Set (EuclideanSpace ℝ ι))) x ∧
      (Module.finrank ℝ K : ℝ) ≤ ‖x‖ ^ 2 := by
  let P : Set (EuclideanSpace ℝ ι) := unitCube ι ∩ (K : Set (EuclideanSpace ℝ ι))
  have hP_compact : IsCompact P :=
    (isCompact_unitCube ι).inter_right (Submodule.isClosed_of_finiteDimensional K)
  obtain ⟨x₀, hx₀P, hx₀_max⟩ :=
    hP_compact.exists_isMaxOn ⟨0, zero_mem_unitCube ι, K.zero_mem⟩ hf_cont.continuousOn
  let M : ℝ := f x₀
  have hF_compact : IsCompact (P ∩ {x | f x = M}) :=
    hP_compact.inter_right (isClosed_eq hf_cont continuous_const)
  obtain ⟨xs, ⟨hxsP, hxsM⟩, hxs_norm_max⟩ := hF_compact.exists_isMaxOn ⟨x₀, hx₀P, rfl⟩
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2).continuousOn
  have hxsM_eq : f xs = M := hxsM
  refine ⟨xs, hxsP, fun y hy ↦ hxsM_eq ▸ hx₀_max hy, ?_⟩
  have hcard : Module.finrank ℝ K ≤ (Finset.univ.filter fun i : ι ↦ |xs.ofLp i| = 1).card := by
    by_contra! hlt
    obtain ⟨w, hwK, hw_ne, δ, hδ_pos, hplus, hminus⟩ :=
      exists_perturbation_mem_unitCube_inter hxsP.1 hxsP.2 hlt
    have hmid := hf_mid xs hxsP (δ • w) (K.smul_mem δ hwK) hplus hminus
    have hle_p : f (xs + δ • w) ≤ M := hx₀_max hplus
    have hle_m : f (xs - δ • w) ≤ M := hx₀_max hminus
    have heq_plus : f (xs + δ • w) = M := by linarith
    have heq_minus : f (xs - δ • w) = M := by linarith
    have hnorm_plus : ‖xs + δ • w‖ ^ 2 ≤ ‖xs‖ ^ 2 := hxs_norm_max ⟨hplus, heq_plus⟩
    have hnorm_minus : ‖xs - δ • w‖ ^ 2 ≤ ‖xs‖ ^ 2 := hxs_norm_max ⟨hminus, heq_minus⟩
    have hpara := parallelogram_law_with_norm ℝ xs (δ • w)
    have hw_pos : 0 < ‖δ • w‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow]
      exact mul_pos (pow_pos (abs_pos.mpr hδ_pos.ne') 2) (pow_pos (norm_pos_iff.mpr hw_ne) 2)
    nlinarith
  exact (Nat.cast_le.mpr hcard).trans (card_abs_eq_one_le_norm_sq xs)

/-- For every subspace `K` and positive semidefinite matrix `Q`, some point `x ∈ unitCube ι ∩ K`
satisfies `(Q * projMatrix K).trace ≤ x^T Q x`. -/
private theorem exists_mem_unitCube_inter_trace_le_dotProduct_mulVec
    {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Submodule ℝ (EuclideanSpace ℝ ι))
    {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) :
    ∃ x ∈ unitCube ι ∩ (K : Set (EuclideanSpace ℝ ι)),
      (Q * projMatrix K).trace ≤ x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := by
  suffices ∀ d : ℕ, ∀ (L : Submodule ℝ (EuclideanSpace ℝ ι)), Module.finrank ℝ L = d →
      ∀ {R : Matrix ι ι ℝ}, R.PosSemidef →
      ∃ x ∈ unitCube ι ∩ (L : Set (EuclideanSpace ℝ ι)),
        (R * projMatrix L).trace ≤ x.ofLp ⬝ᵥ (R *ᵥ x.ofLp) from
    this (Module.finrank ℝ K) K rfl hQ
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro L hd R hR
    by_cases hd0 : d = 0
    · subst hd0
      refine ⟨0, ⟨zero_mem_unitCube ι, L.zero_mem⟩, ?_⟩
      simp [Submodule.finrank_eq_zero.mp hd]
    · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
      let RL : Matrix ι ι ℝ := projMatrix L * R * projMatrix L
      have hRL_psd : RL.PosSemidef := by
        have h_eq : RL = (projMatrix L)ᴴ * R * projMatrix L := by
          rw [conjTranspose_eq_transpose_of_trivial, (isSymm_projMatrix L).eq]
        exact h_eq ▸ hR.conjTranspose_mul_mul_same (projMatrix L)
      have hRL_symm : RL.IsSymm := isHermitian_iff_isSymm.mp hRL_psd.isHermitian
      have hRL_trace : RL.trace = (R * projMatrix L).trace := by
        rw [Matrix.trace_mul_cycle (projMatrix L) R (projMatrix L), projMatrix_mul_self,
          Matrix.trace_mul_comm]
      have hRL_quad_mem : ∀ {x : EuclideanSpace ℝ ι}, x ∈ L →
          x.ofLp ⬝ᵥ (RL *ᵥ x.ofLp) = x.ofLp ⬝ᵥ (R *ᵥ x.ofLp) := by
        intro x hx
        dsimp only [RL]
        rw [mul_assoc, ← Matrix.mulVec_mulVec,
          dotProduct_mulVec_comm_of_isSymm (isSymm_projMatrix L), mulVec_projMatrix_of_mem hx,
          ← Matrix.mulVec_mulVec, mulVec_projMatrix_of_mem hx, dotProduct_comm]
      have hRL_maps_into : ∀ z : EuclideanSpace ℝ ι, Matrix.toEuclideanLin RL z ∈ L := by
        intro z
        have h_eq : Matrix.toEuclideanLin RL z =
            L.starProjection (Matrix.toEuclideanLin (R * projMatrix L) z) := by
          apply PiLp.ext; intro i
          change (RL *ᵥ z.ofLp) i = (L.starProjection (toLp 2 ((R * projMatrix L) *ᵥ z.ofLp))) i
          rw [← projMatrix_mulVec, Matrix.mulVec_mulVec, ← mul_assoc]
        exact h_eq ▸ L.starProjection_apply_mem _
      let T : L →ₗ[ℝ] L :=
        { toFun := fun x ↦ ⟨Matrix.toEuclideanLin RL x.1, hRL_maps_into x.1⟩
          map_add' := fun x y ↦ Subtype.ext (map_add (Matrix.toEuclideanLin RL) x.1 y.1)
          map_smul' := fun c x ↦ Subtype.ext (map_smul (Matrix.toEuclideanLin RL) c x.1) }
      have hT_symm : T.IsSymmetric := fun x y ↦ by
        change ⟪Matrix.toEuclideanLin RL x.1, y.1⟫_ℝ = ⟪x.1, Matrix.toEuclideanLin RL y.1⟫_ℝ
        rw [inner_euclideanSpace_eq_dotProduct, inner_euclideanSpace_eq_dotProduct]
        exact dotProduct_comm _ _ |>.trans (dotProduct_mulVec_comm_of_isSymm hRL_symm _ _)
      let imin : Fin d := ⟨d - 1, Nat.sub_lt hd_pos zero_lt_one⟩
      let μmin : ℝ := hT_symm.eigenvalues hd imin
      let bL := hT_symm.eigenvectorBasis hd
      let u : L := bL imin
      have hu_norm_L : ‖u‖ = 1 := bL.orthonormal.1 imin
      have hu_norm : ‖(u : EuclideanSpace ℝ ι)‖ = 1 := (Submodule.norm_coe u).trans hu_norm_L
      have hTu : T u = μmin • u := hT_symm.apply_eigenvectorBasis hd imin
      have hRL_u : RL *ᵥ u.1.ofLp = μmin • u.1.ofLp :=
        congr_arg WithLp.ofLp (congr_arg Subtype.val hTu)
      have hμ_nonneg : 0 ≤ μmin := by
        have h1 : ⟪u, T u⟫_ℝ = μmin := by
          rw [hTu, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm_L]; ring
        rw [← h1]
        change 0 ≤ ⟪u.1, Matrix.toEuclideanLin RL u.1⟫_ℝ
        rw [inner_euclideanSpace_eq_dotProduct]
        exact hRL_psd.dotProduct_mulVec_nonneg u.1.ofLp
      have hT_lower : ∀ z : L, μmin * ‖z‖ ^ 2 ≤ ⟪z, T z⟫_ℝ := by
        intro z
        have hinner : ⟪z, T z⟫_ℝ = ∑ j : Fin d, (bL.repr z).ofLp j * (bL.repr (T z)).ofLp j := by
          rw [← bL.repr.inner_map_map z (T z), inner_euclideanSpace_eq_dotProduct, dotProduct]
        have hnorm_z : ‖z‖ ^ 2 = ∑ j : Fin d, ((bL.repr z).ofLp j) ^ 2 := by
          rw [← bL.repr.norm_map z, norm_sq_eq_dotProduct, dotProduct]
          exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
        rw [hinner, hnorm_z, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have happ : (bL.repr (T z)).ofLp j = hT_symm.eigenvalues hd j * (bL.repr z).ofLp j :=
          hT_symm.eigenvectorBasis_apply_self_apply hd z j
        rw [happ]
        have hj_le : j ≤ imin := (Fin.le_def (a := j) (b := imin)).mpr (Nat.le_sub_one_of_lt j.2)
        have hle_eig := hT_symm.eigenvalues_antitone hd hj_le
        nlinarith [sq_nonneg ((bL.repr z).ofLp j)]
      let R' : Matrix ι ι ℝ := RL - μmin • projMatrix L
      have hR'_symm : R'.IsSymm := hRL_symm.sub ((isSymm_projMatrix L).smul μmin)
      have hR'_psd : R'.PosSemidef := by
        refine PosSemidef.of_dotProduct_mulVec_nonneg
          (isHermitian_iff_isSymm.mpr hR'_symm) fun w ↦ ?_
        let xw : EuclideanSpace ℝ ι := toLp 2 w
        let z : L := ⟨L.starProjection xw, L.starProjection_apply_mem xw⟩
        have hproj_w : projMatrix L *ᵥ w = z.1.ofLp := projMatrix_mulVec L xw
        have hw_RL : w ⬝ᵥ (RL *ᵥ w) = ⟪z, T z⟫_ℝ := by
          change w ⬝ᵥ ((projMatrix L * R * projMatrix L) *ᵥ w) =
            ⟪z.1, Matrix.toEuclideanLin RL z.1⟫_ℝ
          rw [inner_euclideanSpace_eq_dotProduct]
          change w ⬝ᵥ ((projMatrix L * R * projMatrix L) *ᵥ w) = z.1.ofLp ⬝ᵥ (RL *ᵥ z.1.ofLp)
          rw [mul_assoc, ← Matrix.mulVec_mulVec,
            dotProduct_mulVec_comm_of_isSymm (isSymm_projMatrix L), hproj_w,
            ← Matrix.mulVec_mulVec, hproj_w, dotProduct_comm, hRL_quad_mem z.2]
        have hw_proj : w ⬝ᵥ (projMatrix L *ᵥ w) = ‖z‖ ^ 2 := by
          rw [← projMatrix_mul_self L, ← Matrix.mulVec_mulVec,
            dotProduct_mulVec_comm_of_isSymm (isSymm_projMatrix L), hproj_w]
          exact (norm_sq_eq_dotProduct z.1).symm
        have hexp : star w ⬝ᵥ (R' *ᵥ w) = ⟪z, T z⟫_ℝ - μmin * ‖z‖ ^ 2 := by
          simp only [R', star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
            dotProduct_smul, smul_eq_mul, hw_RL, hw_proj]
        linarith [hT_lower z]
      have hR'_u : R' *ᵥ u.1.ofLp = 0 := by
        simp [R', Matrix.sub_mulVec, Matrix.smul_mulVec, hRL_u, mulVec_projMatrix_of_mem u.2]
      have hR'_trace : R'.trace = RL.trace - μmin * (d : ℝ) := by
        simp [R', trace_projMatrix, hd]
      let U1 : Submodule ℝ (EuclideanSpace ℝ ι) := ℝ ∙ (u : EuclideanSpace ℝ ι)
      let L' : Submodule ℝ (EuclideanSpace ℝ ι) := L ⊓ U1ᗮ
      have hL'_ortho : L' ⟂ U1 := Submodule.isOrtho_iff_le.mpr inf_le_right
      have hL_eq_sup : L = L' ⊔ U1 := by
        refine le_antisymm (fun x hx ↦ ?_) (sup_le inf_le_left fun y hy ↦ ?_)
        · have hx_decomp : x = (x - ⟪u.1, x⟫_ℝ • u.1) + ⟪u.1, x⟫_ℝ • u.1 := by abel
          rw [hx_decomp]
          refine Submodule.add_mem_sup ⟨L.sub_mem hx (L.smul_mem _ u.2), ?_⟩
            (Submodule.smul_mem U1 _ (Submodule.mem_span_singleton_self u.1))
          dsimp only [U1]
          rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
            inner_smul_left, RCLike.conj_to_real, real_inner_comm u.1 x, real_inner_self_eq_norm_sq,
            hu_norm]
          ring
        · rcases Submodule.mem_span_singleton.mp hy with ⟨r, rfl⟩
          exact L.smul_mem r u.2
      have hfinrank_L' : Module.finrank ℝ L' + 1 = d := by
        have hfr := Submodule.finrank_sup_add_finrank_inf_eq L' U1
        rw [← hL_eq_sup, hL'_ortho.disjoint.eq_bot, finrank_bot, add_zero, hd,
          finrank_span_singleton (norm_ne_zero_iff.mp (hu_norm ▸ one_ne_zero))] at hfr
        omega
      have hR'_trace_L' : (R' * projMatrix L').trace = R'.trace := by
        have hR'_mul_projL : R' * projMatrix L = R' := by
          simp [R', RL, sub_mul, mul_assoc, projMatrix_mul_self]
        have hR'_mul_span : R' * projMatrix U1 = 0 := by
          rw [projMatrix_span_singleton_of_norm_eq_one hu_norm]
          ext i j
          have hv : Matrix.vecMulVec u.1.ofLp u.1.ofLp *ᵥ Pi.single j 1 =
              (u.1.ofLp j) • u.1.ofLp := by
            ext; simp [Matrix.vecMulVec_apply, Matrix.mulVec, mul_comm]
          have hcol : (R' * Matrix.vecMulVec u.1.ofLp u.1.ofLp) *ᵥ Pi.single j 1 = 0 := by
            rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hR'_u, smul_zero]
          simpa [Matrix.mulVec_single_one] using congr_fun hcol i
        have hproj_split : projMatrix L' = projMatrix L - projMatrix U1 := by
          rw [eq_sub_iff_add_eq, ← projMatrix_sup_of_isOrtho hL'_ortho, ← hL_eq_sup]
        rw [hproj_split, mul_sub, hR'_mul_projL, hR'_mul_span, sub_zero]
      obtain ⟨y, ⟨hyCube, hyL'⟩, hy_bound⟩ :=
        ih (Module.finrank ℝ L') (by omega) L' rfl hR'_psd
      rw [hR'_trace_L'] at hy_bound
      let f : EuclideanSpace ℝ ι → ℝ := fun x ↦ x.ofLp ⬝ᵥ (R' *ᵥ x.ofLp)
      have hf_cont : Continuous f := by simp only [f, dotProduct, Matrix.mulVec]; fun_prop
      have hf_mid : ∀ x ∈ unitCube ι ∩ (L : Set (EuclideanSpace ℝ ι)), ∀ w ∈ L,
          x + w ∈ unitCube ι ∩ (L : Set (EuclideanSpace ℝ ι)) →
          x - w ∈ unitCube ι ∩ (L : Set (EuclideanSpace ℝ ι)) →
          2 * f x ≤ f (x + w) + f (x - w) := fun x _ w _ _ _ ↦ by
        have h_ident := dotProduct_mulVec_add_add_sub_of_isSymm hR'_symm x.ofLp w.ofLp
        have hw0 : 0 ≤ w.ofLp ⬝ᵥ (R' *ᵥ w.ofLp) := by
          simpa using hR'_psd.dotProduct_mulVec_nonneg w.ofLp
        dsimp only [f]
        rw [ofLp_add, ofLp_sub, h_ident]
        linarith
      obtain ⟨xs, hxsP, hxs_max, hxs_norm⟩ :=
        exists_isMaxOn_unitCube_inter_and_finrank_le_norm_sq L hf_cont hf_mid
      rw [hd] at hxs_norm
      have hf_xs : R'.trace ≤ f xs := hy_bound.trans (hxs_max ⟨hyCube, hyL'.1⟩)
      refine ⟨xs, hxsP, ?_⟩
      rw [← hRL_trace, ← hRL_quad_mem hxsP.2]
      have hxs_proj : xs.ofLp ⬝ᵥ (projMatrix L *ᵥ xs.ofLp) = ‖xs‖ ^ 2 := by
        rw [mulVec_projMatrix_of_mem hxsP.2, norm_sq_eq_dotProduct]
      have hsub : f xs = xs.ofLp ⬝ᵥ (RL *ᵥ xs.ofLp) - μmin * ‖xs‖ ^ 2 := by
        simp only [f, R', Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul, hxs_proj]
      linarith [mul_le_mul_of_nonneg_left hxs_norm hμ_nonneg]

/-- Ball and Prodromou's cube-section second-moment theorem: for every subspace `K` of
`EuclideanSpace ℝ ι`, there exists a Borel probability measure `μ` supported on
`unitCube ι ∩ K` whose second-moment matrix dominates `projMatrix K` in the positive semidefinite
order. -/
theorem exists_probMeasure_unitCube_inter_secondMomentMatrix
    {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Submodule ℝ (EuclideanSpace ℝ ι)) :
    ∃ μ : Measure (EuclideanSpace ℝ ι),
      IsProbabilityMeasure μ ∧
      μ.support ⊆ unitCube ι ∩ (K : Set (EuclideanSpace ℝ ι)) ∧
      (secondMomentMatrix μ - projMatrix K).PosSemidef := by
  let unroll : Matrix ι ι ℝ → (ι × ι → ℝ) := fun A p ↦ A p.1 p.2
  let roll : (ι × ι → ℝ) → Matrix ι ι ℝ := fun g ↦ Matrix.of fun i j ↦ g (i, j)
  let P : Set (EuclideanSpace ℝ ι) := unitCube ι ∩ (K : Set (EuclideanSpace ℝ ι))
  have hP_closed : IsClosed P :=
    (isClosed_unitCube ι).inter (Submodule.isClosed_of_finiteDimensional K)
  have hP_compact : IsCompact P :=
    (isCompact_unitCube ι).inter_right (Submodule.isClosed_of_finiteDimensional K)
  let φ : EuclideanSpace ℝ ι → (ι × ι → ℝ) := fun v p ↦ v.ofLp p.1 * v.ofLp p.2
  have hφ_cont : Continuous φ := by fun_prop
  let S : Set (ι × ι → ℝ) := φ '' P
  let C : Set (ι × ι → ℝ) := convexHull ℝ S
  have hC_convex : Convex ℝ C := convex_convexHull ℝ S
  have hC_compact : IsCompact C := (hP_compact.image hφ_cont).convexHull
  have h0_mem_C : (0 : ι × ι → ℝ) ∈ C :=
    subset_convexHull ℝ S ⟨0, ⟨zero_mem_unitCube ι, K.zero_mem⟩, by ext; simp [φ]⟩
  let Kpsd : Set (ι × ι → ℝ) := {g | (roll g).PosSemidef}
  have hKpsd_convex : Convex ℝ Kpsd := by
    intro g₁ hg₁ g₂ hg₂ a b ha hb _
    have hroll : roll (a • g₁ + b • g₂) = a • roll g₁ + b • roll g₂ := by ext; simp [roll]
    change (roll (a • g₁ + b • g₂)).PosSemidef
    exact hroll ▸ (hg₁.smul ha).add (hg₂.smul hb)
  have hKpsd_closed : IsClosed Kpsd := by
    have h_eq : Kpsd =
        (⋂ p : ι × ι, {g : ι × ι → ℝ | g (p.2, p.1) = g (p.1, p.2)}) ∩
          ⋂ z : ι → ℝ, {g : ι × ι → ℝ | 0 ≤ ∑ i : ι, z i * ∑ j : ι, g (i, j) * z j} := by
      ext g
      simp only [Kpsd, mem_ofPred_eq, posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm,
        IsSymm.ext_iff, roll, Matrix.of_apply, star_trivial, dotProduct, Matrix.mulVec,
        Set.mem_inter_iff, Set.mem_iInter, Prod.forall]
    rw [h_eq]
    exact (isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_iInter fun _ ↦ isClosed_le continuous_const (by fun_prop))
  let D : Set (ι × ι → ℝ) := C + (-Kpsd)
  have hD_convex : Convex ℝ D := hC_convex.add hKpsd_convex.neg
  have hD_closed : IsClosed D := by
    change IsClosed (C +ᵥ (-Kpsd))
    exact hKpsd_closed.neg.vadd_left_of_isCompact hC_compact
  have hproj_mem_D : unroll (projMatrix K) ∈ D := by
    by_contra hnot
    obtain ⟨L, u, hL_lt, hu_lt⟩ :=
      geometric_hahn_banach_closed_point hD_convex hD_closed hnot
    let B : Matrix ι ι ℝ := Matrix.of fun i j ↦ L (Pi.single (j, i) 1)
    let Q : Matrix ι ι ℝ := (2⁻¹ : ℝ) • (B + Bᵀ)
    have hQ_symm : Q.IsSymm := by ext; simp [Q, add_comm]
    have hL_unroll : ∀ A : Matrix ι ι ℝ, A.IsSymm → L (unroll A) = (Q * A).trace := by
      intro A hAsym
      have hg : unroll A = ∑ p : ι × ι, A p.1 p.2 • Pi.single p (1 : ℝ) := by
        ext p; simp [unroll, Finset.sum_apply, Pi.single_apply]
      have hLB : L (unroll A) = (B * A).trace := by
        rw [hg, map_sum]
        simp only [map_smul, smul_eq_mul, Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply,
          Matrix.mul_apply, B, Matrix.of_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hB_tr : (Bᵀ * A).trace = (B * A).trace := by
        rw [← Matrix.trace_transpose (Bᵀ * A), Matrix.transpose_mul, Matrix.transpose_transpose,
          hAsym.eq, Matrix.trace_mul_comm A B]
      rw [hLB]
      simp only [Q, add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, hB_tr,
        smul_eq_mul]
      ring
    have hQ_vecMulVec : ∀ z : ι → ℝ, (Q * Matrix.vecMulVec z z).trace = z ⬝ᵥ (Q *ᵥ z) := by
      intro z
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hQ_psd : Q.PosSemidef := by
      refine PosSemidef.of_dotProduct_mulVec_nonneg
        (isHermitian_iff_isSymm.mpr hQ_symm) fun z ↦ ?_
      rw [star_trivial]
      by_contra! hneg
      let t : ℝ := (|u| + 1) / (-(z ⬝ᵥ (Q *ᵥ z)))
      have ht_nonneg : 0 ≤ t := div_nonneg (by positivity) (neg_nonneg.mpr hneg.le)
      let Az : Matrix ι ι ℝ := Matrix.vecMulVec z z
      have hAz_symm : Az.IsSymm := by ext; simp [Az, Matrix.vecMulVec_apply, mul_comm]
      have hAz_psd : (t • Az).PosSemidef := by
        have h1 : Az.PosSemidef := by
          simpa [Az, star_trivial] using posSemidef_vecMulVec_self_star z
        exact h1.smul ht_nonneg
      have hmem_D : -(t • unroll Az) ∈ D := by
        refine ⟨0, h0_mem_C, -(t • unroll Az), ?_, by simp⟩
        rw [Set.mem_neg, neg_neg]
        exact hAz_psd
      have hlt_u := hL_lt _ hmem_D
      rw [map_neg, map_smul, smul_eq_mul, hL_unroll Az hAz_symm, hQ_vecMulVec z] at hlt_u
      have hprod : -(t * (z ⬝ᵥ (Q *ᵥ z))) = |u| + 1 := by
        calc -(t * (z ⬝ᵥ (Q *ᵥ z)))
            = t * (-(z ⬝ᵥ (Q *ᵥ z))) := by ring
          _ = |u| + 1 := div_mul_cancel₀ (|u| + 1) (neg_ne_zero.mpr hneg.ne)
      linarith [le_abs_self u]
    obtain ⟨x, hxP, hx_trace⟩ := exists_mem_unitCube_inter_trace_le_dotProduct_mulVec K hQ_psd
    have hφx_mem_D : φ x ∈ D := by
      refine ⟨φ x, subset_convexHull ℝ S ⟨x, hxP, rfl⟩, 0, ?_, by simp⟩
      rw [Set.mem_neg, neg_zero]
      change (roll 0).PosSemidef
      have hroll0 : roll 0 = 0 := by ext; rfl
      exact hroll0 ▸ PosSemidef.zero
    have hvec_symm : (Matrix.vecMulVec x.ofLp x.ofLp).IsSymm := by
      ext; simp [Matrix.vecMulVec_apply, mul_comm]
    have h1 := hL_lt (φ x) hφx_mem_D
    change L (unroll (Matrix.vecMulVec x.ofLp x.ofLp)) < u at h1
    rw [hL_unroll _ hvec_symm, hQ_vecMulVec] at h1
    rw [hL_unroll (projMatrix K) (isSymm_projMatrix K)] at hu_lt
    linarith
  rcases hproj_mem_D with ⟨c, hcC, nb, hnb, hsum_cb⟩
  let b : ι × ι → ℝ := -nb
  have hb_psd : (roll b).PosSemidef := Set.mem_neg.mp hnb
  obtain ⟨κ, _, z, w, hzS, _, hw_pos, hw_sum, hconv⟩ := eq_pos_convex_span_of_mem_convexHull hcC
  choose v hvP hφv using fun k : κ ↦ hzS (mem_range_self k)
  let μ : Measure (EuclideanSpace ℝ ι) :=
    ∑ k : κ, ENNReal.ofReal (w k) • Measure.dirac (v k)
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, sum_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ (hw_pos k).le), hw_sum, ENNReal.ofReal_one]
  have hμ_supp : μ.support ⊆ P := by
    refine μ.support_subset_of_isClosed hP_closed ?_
    rw [mem_ae_iff]
    simp only [μ, sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hvk : v k ∉ Pᶜ := fun h ↦ h (hvP k)
    simp [Measure.dirac_apply' _ hP_closed.isOpen_compl.measurableSet, hvk]
  have hμ_mom : secondMomentMatrix μ = roll c := by
    ext i j
    simp only [secondMomentMatrix_apply, μ]
    rw [integral_finsetSum_measure fun k _ ↦
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top]
    have hstep : ∑ k : κ, ∫ x : EuclideanSpace ℝ ι, x.ofLp i * x.ofLp j
          ∂(ENNReal.ofReal (w k) • Measure.dirac (v k)) =
        ∑ k : κ, w k * z k (i, j) := Finset.sum_congr rfl fun k _ ↦ by
      rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hw_pos k).le]
      simpa [φ] using congr_arg (w k * ·) (congr_fun (hφv k) (i, j))
    rw [hstep]
    simpa [roll, Finset.sum_apply, smul_eq_mul] using congr_fun hconv (i, j)
  have hdiff_eq : secondMomentMatrix μ - projMatrix K = roll b := by
    rw [hμ_mom]
    ext i j
    have hij : c (i, j) + nb (i, j) = projMatrix K i j := congr_fun hsum_cb (i, j)
    simp only [Matrix.sub_apply, roll, Matrix.of_apply, b, Pi.neg_apply]
    linarith
  exact ⟨μ, hμ_prob, hμ_supp, hdiff_eq ▸ hb_psd⟩

/-! ### Rounding hollow quadratic forms to sign vertices -/

/-- Rounding a vector in `unitCube ι` coordinate-by-coordinate to `signCube ι` without decreasing
a hollow quadratic form `v^T M v`. -/
theorem exists_mem_signCube_dotProduct_mulVec_ge
    {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : ∀ i, M i i = 0)
    {v : EuclideanSpace ℝ ι} (hv : v ∈ unitCube ι) :
    ∃ ε ∈ signCube ι, v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) ≤ ε.ofLp ⬝ᵥ (M *ᵥ ε.ofLp) := by
  classical
  suffices ∀ (T : Finset ι) (x : EuclideanSpace ℝ ι), x ∈ unitCube ι →
      (∀ i, i ∉ T → x.ofLp i = 1 ∨ x.ofLp i = -1) →
      ∃ ε ∈ signCube ι, x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) ≤ ε.ofLp ⬝ᵥ (M *ᵥ ε.ofLp) from
    this Finset.univ v hv fun i hi ↦ False.elim (hi (Finset.mem_univ i))
  intro T
  induction T using Finset.induction with
  | empty =>
    exact fun x _ hx_out ↦ ⟨x, fun i ↦ hx_out i (Finset.notMem_empty i), le_rfl⟩
  | @insert i₀ T _ ih =>
    intro x hxCube hx_out
    let u : ι → ℝ := Function.update x.ofLp i₀ 0
    let e : ι → ℝ := Pi.single i₀ 1
    have hupd_eq : ∀ t : ℝ, Function.update x.ofLp i₀ t = u + t • e := fun t ↦ by
      ext j; by_cases hj : j = i₀ <;> simp [u, e, hj]
    have hx_decomp : x.ofLp = u + (x.ofLp i₀) • e :=
      (Function.update_eq_self i₀ x.ofLp).symm.trans (hupd_eq (x.ofLp i₀))
    have hquad : ∀ t : ℝ, (u + t • e) ⬝ᵥ (M *ᵥ (u + t • e)) =
        u ⬝ᵥ (M *ᵥ u) + t * (e ⬝ᵥ (M *ᵥ u) + u ⬝ᵥ (M *ᵥ e)) := fun t ↦ by
      have hee : e ⬝ᵥ (M *ᵥ e) = 0 := by simpa [e, Matrix.mulVec_single_one] using hM i₀
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hee]
      ring
    let c : ℝ := e ⬝ᵥ (M *ᵥ u) + u ⬝ᵥ (M *ᵥ e)
    let t₀ : ℝ := if 0 ≤ c then 1 else -1
    have ht₀_sign : t₀ = 1 ∨ t₀ = -1 := by dsimp [t₀]; split_ifs <;> simp
    have ht₀_abs : |t₀| ≤ 1 := by rcases ht₀_sign with h | h <;> simp [h]
    have hxi₀ := abs_le.mp (hxCube i₀)
    have hstep_le : x.ofLp i₀ * c ≤ t₀ * c := by
      dsimp only [t₀]; split_ifs with hc
      · exact mul_le_mul_of_nonneg_right hxi₀.2 hc
      · exact mul_le_mul_of_nonpos_right hxi₀.1 (le_of_not_ge hc)
    let x' : EuclideanSpace ℝ ι := toLp 2 (Function.update x.ofLp i₀ t₀)
    have hx'_cube : x' ∈ unitCube ι := fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simpa [x'] using ht₀_abs
      · simpa [x', hj] using hxCube j
    have hx'_out : ∀ j, j ∉ T → x'.ofLp j = 1 ∨ x'.ofLp j = -1 := fun j hjT ↦ by
      by_cases hj : j = i₀
      · subst hj; simpa [x'] using ht₀_sign
      · simpa [x', hj] using hx_out j (by simp [hj, hjT])
    have hq_le : x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) ≤ x'.ofLp ⬝ᵥ (M *ᵥ x'.ofLp) := by
      have h1 : x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) = u ⬝ᵥ (M *ᵥ u) + x.ofLp i₀ * c := by
        conv_lhs => rw [hx_decomp]
        exact hquad (x.ofLp i₀)
      have h2 : x'.ofLp ⬝ᵥ (M *ᵥ x'.ofLp) = u ⬝ᵥ (M *ᵥ u) + t₀ * c := by
        change Function.update x.ofLp i₀ t₀ ⬝ᵥ (M *ᵥ Function.update x.ofLp i₀ t₀) = _
        rw [hupd_eq t₀, hquad t₀]
      linarith
    obtain ⟨ε, hεSign, hε_ge⟩ := ih x' hx'_cube hx'_out
    exact ⟨ε, hεSign, hq_le.trans hε_ge⟩

/-- Upper-bound corollary of hollow quadratic rounding: if `ε^T M ε ≤ B` for every
`ε ∈ signCube ι` and `M` is hollow, then `v^T M v ≤ B` for every `v ∈ unitCube ι`. -/
theorem dotProduct_mulVec_le_of_forall_mem_signCube
    {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : ∀ i, M i i = 0) {B : ℝ}
    (hB : ∀ ε ∈ signCube ι, ε.ofLp ⬝ᵥ (M *ᵥ ε.ofLp) ≤ B)
    {v : EuclideanSpace ℝ ι} (hv : v ∈ unitCube ι) :
    v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) ≤ B := by
  obtain ⟨ε, hε, hle⟩ := exists_mem_signCube_dotProduct_mulVec_ge hM hv
  exact hle.trans (hB ε hε)

/-! ### Finite-atomic probability helpers and extremal trinary measures -/

/-- If a continuous function into a `T1Space` is almost everywhere equal to a constant `c`, then it
equals `c` at every point of the measure's topological support. -/
theorem forall_mem_support_eq_of_ae_eq
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [T1Space Y]
    {μ : Measure X} {g : X → Y} (hg : Continuous g) {c : Y} (hae : ∀ᵐ v ∂μ, g v = c) :
    ∀ v ∈ μ.support, g v = c := fun v hv ↦ by
  by_contra hne
  have hopen : IsOpen {x : X | g x ≠ c} := isClosed_singleton.isOpen_compl.preimage hg
  exact ((Measure.mem_support_iff_forall v).mp hv _ (hopen.mem_nhds hne)).ne' (mem_ae_iff.mp hae)

/-- The real point-mass weight `(μ {v}).toReal` assigned by a measure `μ` to a singleton `{v}`. -/
noncomputable def probWeight {α : Type*} [MeasurableSpace α] (μ : Measure α) (v : α) : ℝ :=
  (μ {v}).toReal

theorem probWeight_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (v : α) :
    probWeight μ v = (μ {v}).toReal := by rfl

@[simp, grind =]
theorem probWeight_apply {α : Type*} [MeasurableSpace α] (μ : Measure α) (v : α) :
    probWeight μ v = (μ {v}).toReal := by rfl

theorem probWeight_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α) (v : α) :
    0 ≤ probWeight μ v := ENNReal.toReal_nonneg

theorem mem_support_of_probWeight_pos
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {v : X} (hv : 0 < probWeight μ v) : v ∈ μ.support :=
  (Measure.mem_support_iff_forall v).mpr fun _ hU ↦
    (pos_iff_ne_zero.mpr fun h ↦ by simp [probWeight, h] at hv).trans_le
      (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))

theorem probWeight_pos_iff_mem_support_of_support_subset_tritCube
    {ι : Type*} [Finite ι] {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ]
    (hsupp : μ.support ⊆ tritCube ι) {v : EuclideanSpace ℝ ι} :
    0 < probWeight μ v ↔ v ∈ μ.support := by
  have := Fintype.ofFinite ι
  refine ⟨mem_support_of_probWeight_pos, fun hv ↦ ?_⟩
  let R : Set (EuclideanSpace ℝ ι) := tritCube ι \ {v}
  have hR_closed : IsClosed R := ((finite_tritCube ι).subset sdiff_subset).isClosed
  have hpos_Rc : 0 < μ Rᶜ :=
    (Measure.mem_support_iff_forall v).mp hv Rᶜ (hR_closed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl)
  have hzero_diff : μ (Rᶜ \ {v}) = 0 :=
    measure_mono_null (t := μ.supportᶜ) (fun _ hx hvx ↦ hx.1 ⟨hsupp hvx, hx.2⟩)
      μ.measure_compl_support
  have hle : μ Rᶜ ≤ μ {v} := by
    calc μ Rᶜ ≤ μ (Rᶜ \ {v} ∪ {v}) := measure_mono fun x hx ↦
            if hxv : x = v then Or.inr hxv else Or.inl ⟨hx, hxv⟩
      _ ≤ μ (Rᶜ \ {v}) + μ {v} := measure_union_le _ _
      _ = μ {v} := by rw [hzero_diff, zero_add]
  exact ENNReal.toReal_pos (hpos_Rc.trans_le hle).ne' (measure_ne_top μ {v})

theorem integral_eq_sum_tritCubeFinset
    {ι E : Type*} [Finite ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ]
    (hsupp : μ.support ⊆ tritCube ι) (f : EuclideanSpace ℝ ι → E) :
    ∫ v, f v ∂μ = ∑ v ∈ tritCubeFinset ι, probWeight μ v • f v := by
  have := Fintype.ofFinite ι
  have hcompl : μ (tritCubeFinset ι : Set (EuclideanSpace ℝ ι))ᶜ = 0 := by
    rw [coe_tritCubeFinset]
    exact measure_mono_null (Set.compl_subset_compl.mpr hsupp) μ.measure_compl_support
  have hrest : μ.restrict (tritCubeFinset ι : Set (EuclideanSpace ℝ ι)) = μ :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hcompl)
  have hint_on : IntegrableOn f (tritCubeFinset ι : Set (EuclideanSpace ℝ ι)) μ := by
    have hmeas := (Finset.finite_toSet (tritCubeFinset ι)).measurableSet
    let g : EuclideanSpace ℝ ι → E := fun x ↦
      ∑ y ∈ tritCubeFinset ι, Set.indicator ({y} : Set (EuclideanSpace ℝ ι)) (fun _ ↦ f y) x
    have hg_meas : AEStronglyMeasurable g (μ.restrict (tritCubeFinset ι)) :=
      Finset.aestronglyMeasurable_fun_sum (tritCubeFinset ι) fun y _ ↦
        aestronglyMeasurable_const.indicator (MeasurableSet.singleton y)
    have haesm : AEStronglyMeasurable f (μ.restrict (tritCubeFinset ι)) := by
      refine hg_meas.congr ((ae_restrict_mem hmeas).mono fun x hx ↦ ?_)
      dsimp only [g]; rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx; simp [hyx.symm]
      · intro hx'; exact absurd hx hx'
    refine Integrable.of_bound haesm (∑ x ∈ tritCubeFinset ι, ‖f x‖) ?_
    filter_upwards [ae_restrict_mem hmeas] with x hx
    exact Finset.single_le_sum (fun y _ ↦ norm_nonneg (f y)) hx
  conv_lhs => rw [← hrest]
  rw [setIntegral_finset (tritCubeFinset ι) hint_on]; rfl

theorem sum_probWeight_tritCubeFinset
    {ι : Type*} [Finite ι] {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (hsupp : μ.support ⊆ tritCube ι) :
    ∑ v ∈ tritCubeFinset ι, probWeight μ v = 1 := by
  have := Fintype.ofFinite ι
  simpa using (integral_eq_sum_tritCubeFinset hsupp (fun _ : EuclideanSpace ℝ ι ↦ (1 : ℝ))).symm

theorem secondMomentMatrix_eq_sum_tritCubeFinset
    {ι : Type*} [Finite ι] {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ]
    (hsupp : μ.support ⊆ tritCube ι) (i j : ι) :
    secondMomentMatrix μ i j =
      ∑ v ∈ tritCubeFinset ι, probWeight μ v * (v.ofLp i * v.ofLp j) := by
  simpa [secondMomentMatrix_apply, smul_eq_mul] using
    integral_eq_sum_tritCubeFinset hsupp (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i * v.ofLp j)

theorem sum_probWeight_filter_ofLp_eq_zero
    {ι : Type*} [Finite ι] {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (hsupp : μ.support ⊆ tritCube ι) (j : ι) :
    ∑ v ∈ (tritCubeFinset ι).filter (fun v ↦ v.ofLp j = 0), probWeight μ v =
      1 - secondMomentMatrix μ j j := by
  classical
  have hdiag := secondMomentMatrix_eq_sum_tritCubeFinset hsupp j j
  have hsplit : ∑ v ∈ tritCubeFinset ι, probWeight μ v * (v.ofLp j * v.ofLp j) =
      ∑ v ∈ (tritCubeFinset ι).filter (fun v ↦ v.ofLp j ≠ 0), probWeight μ v := by
    rw [← Finset.sum_filter_add_sum_filter_not (tritCubeFinset ι) (fun v ↦ v.ofLp j ≠ 0)]
    have h1 : ∑ v ∈ (tritCubeFinset ι).filter (fun v ↦ v.ofLp j ≠ 0),
        probWeight μ v * (v.ofLp j * v.ofLp j) =
        ∑ v ∈ (tritCubeFinset ι).filter (fun v ↦ v.ofLp j ≠ 0), probWeight μ v :=
      Finset.sum_congr rfl fun v hv ↦ by
        rw [← sq, sq_ofLp_of_mem_tritCube_of_ne_zero
          (mem_tritCubeFinset_iff.mp (Finset.mem_filter.mp hv).1) (Finset.mem_filter.mp hv).2,
          mul_one]
    have h2 : ∑ v ∈ (tritCubeFinset ι).filter (fun v ↦ ¬ v.ofLp j ≠ 0),
        probWeight μ v * (v.ofLp j * v.ofLp j) = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by simp [not_not.mp (Finset.mem_filter.mp hv).2]
    rw [h1, h2, add_zero]
  have htot := sum_probWeight_tritCubeFinset hsupp
  rw [← Finset.sum_filter_add_sum_filter_not (tritCubeFinset ι) (fun v ↦ v.ofLp j = 0)] at htot
  change _ + ∑ v ∈ (tritCubeFinset ι).filter (fun v ↦ v.ofLp j ≠ 0), probWeight μ v = 1 at htot
  linarith

theorem toReal_measure_ofLp_eq_zero
    {ι : Type*} [Finite ι] {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    (hsupp : μ.support ⊆ tritCube ι) (j : ι) :
    (μ {v : EuclideanSpace ℝ ι | v.ofLp j = 0}).toReal = 1 - secondMomentMatrix μ j j := by
  classical
  have := Fintype.ofFinite ι
  have hind := integral_eq_sum_tritCubeFinset hsupp
    (Set.indicator {v : EuclideanSpace ℝ ι | v.ofLp j = 0} fun _ ↦ (1 : ℝ))
  have hmeas : MeasurableSet {v : EuclideanSpace ℝ ι | v.ofLp j = 0} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [integral_indicator_const _ hmeas, smul_eq_mul, mul_one, Measure.real] at hind
  rw [hind, ← sum_probWeight_filter_ofLp_eq_zero hsupp j, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v.ofLp j = 0 <;> simp [hv]

/-- Extremal cube-section measure lemma: if `Q` is positive semidefinite and `x^T Q x ≤ tr(Q)` on
`unitCube ι ∩ im(Q)`, then there exists a Borel probability measure `μ` supported on
`tritCube ι ∩ im(Q)` with `secondMomentMatrix μ = projMatrix (im(Q))` and `v^T Q v = tr(Q)`
almost surely. -/
theorem exists_probMeasure_tritCube_inter_of_posSemidef_le_trace
    {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef)
    (hle : ∀ x ∈ unitCube ι ∩ (LinearMap.range (Matrix.toEuclideanLin Q) : Set _),
      x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) ≤ Q.trace) :
    let K := LinearMap.range (Matrix.toEuclideanLin Q)
    ∃ μ : Measure (EuclideanSpace ℝ ι),
      IsProbabilityMeasure μ ∧
      μ.support ⊆ tritCube ι ∩ (K : Set (EuclideanSpace ℝ ι)) ∧
      secondMomentMatrix μ = projMatrix K ∧
      ∀ᵐ v ∂μ, v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp) = Q.trace := by
  intro K
  have hQ_symm : Q.IsSymm := isHermitian_iff_isSymm.mp hQ.isHermitian
  have hQ_pos_on_K : ∀ {w : EuclideanSpace ℝ ι}, w ∈ K → w ≠ 0 → 0 < w.ofLp ⬝ᵥ (Q *ᵥ w.ofLp) := by
    intro w hwK hw_ne
    refine lt_of_le_of_ne (hQ.dotProduct_mulVec_nonneg w.ofLp) fun hzero ↦ hw_ne ?_
    have hQw : Q *ᵥ w.ofLp = 0 :=
      (hQ.dotProduct_mulVec_zero_iff).mp (by simpa [star_trivial] using hzero.symm)
    rcases hwK with ⟨u, rfl⟩
    have hnorm0 : ‖Matrix.toEuclideanLin Q u‖ ^ 2 = 0 := by
      rw [norm_sq_eq_dotProduct]
      change (Q *ᵥ u.ofLp) ⬝ᵥ (Q *ᵥ u.ofLp) = 0
      rw [dotProduct_mulVec_comm_of_isSymm hQ_symm (Q *ᵥ u.ofLp) u.ofLp]
      have hQu : (Matrix.toEuclideanLin Q u).ofLp = Q *ᵥ u.ofLp := rfl
      rw [← hQu, hQw, dotProduct_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
  have hQ_mul_projK : Q * projMatrix K = Q := by
    have hproj_Q : projMatrix K * Q = Q := by
      ext i j
      have hcol : (projMatrix K * Q) *ᵥ Pi.single j 1 = Q *ᵥ Pi.single j 1 := by
        rw [← Matrix.mulVec_mulVec]
        exact mulVec_projMatrix_of_mem (x := toLp 2 (Q *ᵥ Pi.single j 1))
          ⟨toLp 2 (Pi.single j 1), rfl⟩
      simpa [Matrix.mulVec_single_one] using congr_fun hcol i
    calc Q * projMatrix K = (projMatrix K * Q)ᵀ := by
            rw [Matrix.transpose_mul, hQ_symm.eq, (isSymm_projMatrix K).eq]
      _ = Q := by rw [hproj_Q, hQ_symm.eq]
  obtain ⟨μ, hμ_prob, hμ_supp, hB_psd⟩ :=
    exists_probMeasure_unitCube_inter_secondMomentMatrix K
  have hsupp_cube : μ.support ⊆ unitCube ι := fun _ hv ↦ (hμ_supp hv).1
  let B : Matrix ι ι ℝ := secondMomentMatrix μ - projMatrix K
  have hQB_nonneg : 0 ≤ (Q * B).trace := trace_mul_nonneg_of_posSemidef hQ hB_psd
  have htr_mom_le : (Q * secondMomentMatrix μ).trace ≤ Q.trace := by
    rw [trace_mul_secondMomentMatrix hsupp_cube Q]
    have hint : Integrable (fun v : EuclideanSpace ℝ ι ↦ v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp)) μ :=
      integrable_of_continuous_of_support_subset_unitCube hsupp_cube (by
        simp only [dotProduct, Matrix.mulVec]; fun_prop)
    have hae_le : ∀ᵐ v ∂μ, v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp) ≤ Q.trace := by
      filter_upwards [μ.support_mem_ae] with v hv using hle v (hμ_supp hv)
    exact (integral_mono_ae hint (integrable_const Q.trace) hae_le).trans_eq (by simp)
  have hQB_trace_zero : (Q * B).trace = 0 := by
    have hexp : (Q * B).trace = (Q * secondMomentMatrix μ).trace - Q.trace := by
      simp [B, mul_sub, hQ_mul_projK]
    linarith
  have hBQ_zero : B * Q = 0 :=
    mul_eq_zero_of_posSemidef_of_trace_mul_eq_zero hQ hB_psd hQB_trace_zero
  have hmom_eq_proj : secondMomentMatrix μ = projMatrix K := by
    suffices B = 0 from sub_eq_zero.mp this
    ext i j
    have hcol : B *ᵥ Pi.single j 1 = 0 := by
      let KO : Submodule ℝ (EuclideanSpace ℝ ι) := Kᗮ
      let x : EuclideanSpace ℝ ι := toLp 2 (Pi.single j 1)
      let xK : EuclideanSpace ℝ ι := K.starProjection x
      let xO : EuclideanSpace ℝ ι := KO.starProjection x
      have hx_sum : Pi.single j (1 : ℝ) = xK.ofLp + xO.ofLp :=
        congr_arg WithLp.ofLp (K.starProjection_add_starProjection_orthogonal x).symm
      have hBxK : B *ᵥ xK.ofLp = 0 := by
        rcases K.starProjection_apply_mem x with ⟨u, hu⟩
        have hxK_eq : xK.ofLp = Q *ᵥ u.ofLp := congr_arg WithLp.ofLp hu.symm
        rw [hxK_eq, Matrix.mulVec_mulVec, hBQ_zero, Matrix.zero_mulVec]
      have hBxO : B *ᵥ xO.ofLp = 0 := by
        have hxO_mem : xO ∈ Kᗮ := KO.starProjection_apply_mem x
        have hprojO : projMatrix K *ᵥ xO.ofLp = 0 := mulVec_projMatrix_of_mem_orthogonal hxO_mem
        have hmomO_quad : xO.ofLp ⬝ᵥ (secondMomentMatrix μ *ᵥ xO.ofLp) = 0 := by
          rw [dotProduct_mulVec_secondMomentMatrix hsupp_cube xO.ofLp]
          refine integral_eq_zero_of_ae ?_
          filter_upwards [μ.support_mem_ae] with v hv
          have horth : ⟪xO, v⟫_ℝ = 0 := (K.mem_orthogonal' xO).mp hxO_mem v (hμ_supp hv).2
          rw [inner_euclideanSpace_eq_dotProduct] at horth
          simp [horth]
        have hmomO : secondMomentMatrix μ *ᵥ xO.ofLp = 0 :=
          ((posSemidef_secondMomentMatrix hsupp_cube).dotProduct_mulVec_zero_iff).mp
            (by simpa [star_trivial] using hmomO_quad)
        simp [B, Matrix.sub_mulVec, hmomO, hprojO]
      rw [hx_sum, Matrix.mulVec_add, hBxK, hBxO, add_zero]
    simpa [Matrix.mulVec_single_one] using congr_fun hcol i
  have hint_Q : Integrable (fun v : EuclideanSpace ℝ ι ↦ v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp)) μ :=
    integrable_of_continuous_of_support_subset_unitCube hsupp_cube (by
      simp only [dotProduct, Matrix.mulVec]; fun_prop)
  have hint_diff : Integrable (fun v : EuclideanSpace ℝ ι ↦ Q.trace - v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp)) μ :=
    (integrable_const Q.trace).sub hint_Q
  have hint_diff_zero : ∫ v, (Q.trace - v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp)) ∂μ = 0 := by
    rw [integral_sub (integrable_const Q.trace) hint_Q, ← trace_mul_secondMomentMatrix hsupp_cube Q,
      hmom_eq_proj, hQ_mul_projK]
    simp
  have hae_nonneg_Q : 0 ≤ᵐ[μ] fun v : EuclideanSpace ℝ ι ↦ Q.trace - v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp) := by
    filter_upwards [μ.support_mem_ae] with v hv
    exact sub_nonneg.mpr (hle v (hμ_supp hv))
  have hae_Q_eq : ∀ᵐ v ∂μ, v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp) = Q.trace := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hae_nonneg_Q hint_diff).mp hint_diff_zero]
      with v hv
    exact (sub_eq_zero.mp hv).symm
  have hsupp_Q_eq : ∀ v ∈ μ.support, v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp) = Q.trace :=
    forall_mem_support_eq_of_ae_eq (by simp only [dotProduct, Matrix.mulVec]; fun_prop) hae_Q_eq
  have hsupp_card : ∀ v ∈ μ.support,
      Module.finrank ℝ K ≤ (Finset.univ.filter fun i : ι ↦ |v.ofLp i| = 1).card := by
    intro v hv
    by_contra! hlt
    obtain ⟨w, hwK, hw_ne, δ, hδ_pos, hplus, hminus⟩ :=
      exists_perturbation_mem_unitCube_inter (hμ_supp hv).1 (hμ_supp hv).2 hlt
    have hle_plus := hle (v + δ • w) hplus
    have hle_minus := hle (v - δ • w) hminus
    have hident : (v + δ • w).ofLp ⬝ᵥ (Q *ᵥ (v + δ • w).ofLp) +
        (v - δ • w).ofLp ⬝ᵥ (Q *ᵥ (v - δ • w).ofLp) =
        2 * (v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp)) + 2 * δ ^ 2 * (w.ofLp ⬝ᵥ (Q *ᵥ w.ofLp)) := by
      have hp := dotProduct_mulVec_add_add_sub_of_isSymm hQ_symm v.ofLp (δ • w.ofLp)
      simp only [ofLp_add, ofLp_sub, ofLp_smul]
      rw [hp, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hw_pos : 0 < δ ^ 2 * (w.ofLp ⬝ᵥ (Q *ᵥ w.ofLp)) :=
      mul_pos (sq_pos_of_pos hδ_pos) (hQ_pos_on_K hwK hw_ne)
    linarith [hsupp_Q_eq v hv]
  have hsupp_norm_ge : ∀ v ∈ μ.support, (Module.finrank ℝ K : ℝ) ≤ ‖v‖ ^ 2 := fun v hv ↦
    (Nat.cast_le.mpr (hsupp_card v hv)).trans (card_abs_eq_one_le_norm_sq v)
  have hint_norm : Integrable (fun v : EuclideanSpace ℝ ι ↦ ‖v‖ ^ 2) μ :=
    integrable_of_continuous_of_support_subset_unitCube hsupp_cube (by fun_prop)
  let dK : ℝ := Module.finrank ℝ K
  have hint_ndiff : Integrable (fun v : EuclideanSpace ℝ ι ↦ ‖v‖ ^ 2 - dK) μ :=
    hint_norm.sub (integrable_const dK)
  have hint_ndiff_zero : ∫ v, (‖v‖ ^ 2 - dK) ∂μ = 0 := by
    rw [integral_sub hint_norm (integrable_const dK), ← trace_secondMomentMatrix hsupp_cube,
      hmom_eq_proj, trace_projMatrix]
    simp [dK]
  have hae_ndiff_nonneg : 0 ≤ᵐ[μ] fun v : EuclideanSpace ℝ ι ↦ ‖v‖ ^ 2 - dK := by
    filter_upwards [μ.support_mem_ae] with v hv
    exact sub_nonneg.mpr (hsupp_norm_ge v hv)
  have hae_norm_eq : ∀ᵐ v ∂μ, ‖v‖ ^ 2 = dK := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hae_ndiff_nonneg hint_ndiff).mp
      hint_ndiff_zero] with v hv
    exact sub_eq_zero.mp hv
  have hsupp_norm_eq : ∀ v ∈ μ.support, ‖v‖ ^ 2 = dK :=
    forall_mem_support_eq_of_ae_eq (by fun_prop) hae_norm_eq
  have hsupp_trit : μ.support ⊆ tritCube ι ∩ (K : Set (EuclideanSpace ℝ ι)) := by
    intro v hv
    refine ⟨fun i ↦ ?_, (hμ_supp hv).2⟩
    let S := Finset.univ.filter fun j : ι ↦ |v.ofLp j| = 1
    by_cases hi : i ∈ S
    · exact Or.inr ((abs_eq (zero_le_one' ℝ)).mp (Finset.mem_filter.mp hi).2)
    · refine Or.inl ?_
      have hsum_S : ∑ j ∈ S, ‖v j‖ ^ 2 = (S.card : ℝ) := by
        refine (Finset.sum_congr (g := fun _ ↦ (1 : ℝ)) rfl fun j hj ↦ ?_).trans (by simp)
        have h2 : ‖v j‖ = 1 := by simpa [Real.norm_eq_abs] using (Finset.mem_filter.mp hj).2
        rw [h2, one_pow]
      have htot : ∑ j ∈ S, ‖v j‖ ^ 2 + ∑ j ∈ Sᶜ, ‖v j‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [Finset.sum_add_sum_compl, PiLp.norm_sq_eq_of_L2]
      have hcard_ge : dK ≤ (S.card : ℝ) := Nat.cast_le.mpr (hsupp_card v hv)
      have hSc_nonneg : 0 ≤ ∑ j ∈ Sᶜ, ‖v j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hSc_zero : ∑ j ∈ Sᶜ, ‖v j‖ ^ 2 = 0 := by linarith [hsupp_norm_eq v hv]
      have hvi_zero : ‖v i‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hSc_zero i
          (Finset.mem_compl.mpr hi)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hvi_zero)
  exact ⟨μ, hμ_prob, hsupp_trit, hmom_eq_proj, hae_Q_eq⟩

/-! ### Entrywise constraints at trinary maximizers on the cube -/

/-- Single-coordinate update formula for a symmetric hollow quadratic form. -/
private theorem dotProduct_mulVec_add_smul_single
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hMsym : M.IsSymm) (hMhol : ∀ i, M i i = 0) (x : ι → ℝ) (k : ι) (s : ℝ) :
    (x + s • Pi.single k 1) ⬝ᵥ (M *ᵥ (x + s • Pi.single k 1)) =
      x ⬝ᵥ (M *ᵥ x) + 2 * s * (M *ᵥ x) k := by
  have h1 : Pi.single k 1 ⬝ᵥ (M *ᵥ x) = (M *ᵥ x) k := by simp
  have h2 : x ⬝ᵥ (M *ᵥ Pi.single k 1) = (M *ᵥ x) k := by
    rw [dotProduct_mulVec_comm_of_isSymm hMsym x (Pi.single k 1), h1]
  have h3 : Pi.single k 1 ⬝ᵥ (M *ᵥ Pi.single k 1) = 0 := by
    simpa [Matrix.mulVec_single_one] using hMhol k
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, h1, h2, h3]
  ring

/-- At any trinary maximizer `v ∈ tritCube ι` of `x ↦ x^T M x` over `unitCube ι` for a symmetric
hollow matrix `M`, `(M v)_j = 0` whenever `v_j = 0`, and `v_i (M v)_i ≥ ∑_{j : v_j = 0} |M_{i,j}|`
for every `i`. -/
theorem sum_abs_le_mul_mulVec_and_eq_zero_of_isMaxOn_unitCube
    {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hMsym : M.IsSymm) (hMhol : ∀ i, M i i = 0)
    {v : EuclideanSpace ℝ ι} (hv : v ∈ tritCube ι)
    (hmax : IsMaxOn (fun x : EuclideanSpace ℝ ι ↦ x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)) (unitCube ι) v) :
    (∀ i : ι, (∑ j ∈ Finset.univ.filter (fun j ↦ v.ofLp j = 0), |M i j|) ≤
      v.ofLp i * (M *ᵥ v.ofLp) i) ∧
    (∀ j : ι, v.ofLp j = 0 → (M *ᵥ v.ofLp) j = 0) := by
  classical
  have hvCube : v ∈ unitCube ι := tritCube_subset_unitCube ι hv
  have hzero_mv : ∀ j : ι, v.ofLp j = 0 → (M *ᵥ v.ofLp) j = 0 := fun j hj0 ↦ by
    have hmem_s : ∀ s : ℝ, |s| ≤ 1 → toLp 2 (v.ofLp + s • Pi.single j 1) ∈ unitCube ι := by
      intro s hs k
      by_cases hkj : k = j
      · subst hkj; simpa [hj0] using hs
      · simpa [hkj] using hvCube k
    have hp : (v.ofLp + (1 : ℝ) • Pi.single j 1) ⬝ᵥ (M *ᵥ (v.ofLp + (1 : ℝ) • Pi.single j 1)) ≤
        v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := hmax (hmem_s 1 (by norm_num))
    have hm : (v.ofLp + (-1 : ℝ) • Pi.single j 1) ⬝ᵥ (M *ᵥ (v.ofLp + (-1 : ℝ) • Pi.single j 1)) ≤
        v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := hmax (hmem_s (-1) (by norm_num))
    rw [dotProduct_mulVec_add_smul_single hMsym hMhol v.ofLp j 1] at hp
    rw [dotProduct_mulVec_add_smul_single hMsym hMhol v.ofLp j (-1)] at hm
    linarith
  have hzero_block : ∀ i j : ι, v.ofLp i = 0 → v.ofLp j = 0 → M i j = 0 := fun i j hi0 hj0 ↦ by
    by_cases hij : i = j
    · exact hij ▸ hMhol i
    · have hmem2 : ∀ s : ℝ, |s| ≤ 1 →
          toLp 2 ((v.ofLp + (1 : ℝ) • Pi.single i 1) + s • Pi.single j 1) ∈ unitCube ι := by
        intro s hs k
        by_cases hki : k = i
        · subst hki; simp [hi0, hij]
        · by_cases hkj : k = j
          · subst hkj; simpa [hj0, Pi.single_eq_of_ne (Ne.symm hij)] using hs
          · simpa [hki, hkj] using hvCube k
      have hstep : ∀ s : ℝ,
          ((v.ofLp + (1 : ℝ) • Pi.single i 1) + s • Pi.single j 1) ⬝ᵥ
            (M *ᵥ ((v.ofLp + (1 : ℝ) • Pi.single i 1) + s • Pi.single j 1)) =
            v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) + 2 * s * M i j := fun s ↦ by
        rw [dotProduct_mulVec_add_smul_single hMsym hMhol _ j s,
          dotProduct_mulVec_add_smul_single hMsym hMhol v.ofLp i 1, hzero_mv i hi0,
          Matrix.mulVec_add, one_smul, Matrix.mulVec_single_one, Pi.add_apply,
          hzero_mv j hj0, zero_add, Matrix.col_apply, hMsym.apply j i]
        ring
      have hp : ((v.ofLp + (1 : ℝ) • Pi.single i 1) + (1 : ℝ) • Pi.single j 1) ⬝ᵥ
          (M *ᵥ ((v.ofLp + (1 : ℝ) • Pi.single i 1) + (1 : ℝ) • Pi.single j 1)) ≤
          v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := hmax (hmem2 1 (by norm_num))
      have hm : ((v.ofLp + (1 : ℝ) • Pi.single i 1) + (-1 : ℝ) • Pi.single j 1) ⬝ᵥ
          (M *ᵥ ((v.ofLp + (1 : ℝ) • Pi.single i 1) + (-1 : ℝ) • Pi.single j 1)) ≤
          v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := hmax (hmem2 (-1) (by norm_num))
      rw [hstep 1] at hp
      rw [hstep (-1)] at hm
      linarith
  refine ⟨fun i ↦ ?_, hzero_mv⟩
  let Z := Finset.univ.filter fun j : ι ↦ v.ofLp j = 0
  by_cases hvi : v.ofLp i = 0
  · have hsum0 : ∑ j ∈ Z, |M i j| = 0 := Finset.sum_eq_zero fun j hj ↦ by
      rw [hzero_block i j hvi (Finset.mem_filter.mp hj).2, abs_zero]
    rw [hsum0, hvi, zero_mul]
  · have hvi_abs : |v.ofLp i| = 1 := abs_ofLp_of_mem_tritCube_of_ne_zero hv hvi
    let z : ι → ℝ := fun j ↦
      if v.ofLp j = 0 then (if 0 ≤ v.ofLp i * M i j then -1 else 1) else 0
    let w : ι → ℝ := v.ofLp + z
    have hw_cube : ∀ k : ι, |w k| ≤ 1 := fun k ↦ by
      by_cases hvk : v.ofLp k = 0
      · by_cases hsign : 0 ≤ v.ofLp i * M i k <;> simp [w, z, hvk, hsign]
      · simp [w, z, hvk, hvCube k]
    have hzv : z ⬝ᵥ (M *ᵥ v.ofLp) = 0 := Finset.sum_eq_zero fun j _ ↦ by
      by_cases hvj : v.ofLp j = 0 <;> simp [z, hvj, hzero_mv]
    have hzz : z ⬝ᵥ (M *ᵥ z) = 0 := Finset.sum_eq_zero fun j _ ↦ by
      by_cases hvj : v.ofLp j = 0
      · rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hvk : v.ofLp k = 0 <;> simp [z, hvk, hzero_block j k hvj]
      · simp [z, hvj]
    have hw_quad : w ⬝ᵥ (M *ᵥ w) = v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
      have hsym_zv := dotProduct_mulVec_comm_of_isSymm hMsym v.ofLp z
      simp only [w, Matrix.mulVec_add, add_dotProduct, dotProduct_add, hsym_zv, hzv, hzz]; ring
    have hw_flip_mem : toLp 2 (w + (-2 * v.ofLp i) • Pi.single i 1) ∈ unitCube ι := fun k ↦ by
      by_cases hki : k = i
      · subst hki
        let p : ι → ℝ := Pi.single k 1
        change |(w + (-2 * v.ofLp k) • p) k| ≤ 1
        have hval : (w + (-2 * v.ofLp k) • p) k = -v.ofLp k := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, p, Pi.single_eq_same, w, z, hvi,
            ite_false]
          ring
        rw [hval, abs_neg]; exact hvi_abs.le
      · simpa [hki] using hw_cube k
    have hflip_le : (w + (-2 * v.ofLp i) • Pi.single i 1) ⬝ᵥ
        (M *ᵥ (w + (-2 * v.ofLp i) • Pi.single i 1)) ≤ v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) :=
      hmax hw_flip_mem
    rw [dotProduct_mulVec_add_smul_single hMsym hMhol w i (-2 * v.ofLp i), hw_quad] at hflip_le
    have hexp : v.ofLp i * (M *ᵥ w) i = v.ofLp i * (M *ᵥ v.ofLp) i - ∑ j ∈ Z, |M i j| := by
      rw [show M *ᵥ w = M *ᵥ v.ofLp + M *ᵥ z from Matrix.mulVec_add M v.ofLp z,
        Pi.add_apply, mul_add]
      have hMz : v.ofLp i * (M *ᵥ z) i = -∑ j ∈ Z, |M i j| := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : ι ↦ v.ofLp j = 0)]
        have hnotZ : ∑ j ∈ Finset.univ.filter (fun j : ι ↦ ¬ v.ofLp j = 0),
            v.ofLp i * (M i j * z j) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [z, (Finset.mem_filter.mp hj).2]
        rw [hnotZ, add_zero, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hvj : v.ofLp j = 0 := (Finset.mem_filter.mp hj).2
        have habs_prod : |v.ofLp i * M i j| = |M i j| := by rw [abs_mul, hvi_abs, one_mul]
        by_cases hsign : 0 ≤ v.ofLp i * M i j
        · simp only [z, hvj, ite_true, hsign, mul_neg, mul_one]
          rw [← habs_prod, abs_of_nonneg hsign]
        · simp only [z, hvj, ite_true, hsign, ite_false, mul_one]
          rw [← habs_prod, abs_of_neg (lt_of_not_ge hsign), neg_neg]
      linarith
    linarith

end Papers.arxiv_2609_31389
