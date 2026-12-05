module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weinan Wang, "Formalization of the Galerkin
   Construction for the Two-Dimensional Navier--Stokes Equations in Lean", arXiv:2609.33033,
   https://arxiv.org/abs/2609.33033. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Transport Integration by Parts and Variational Cancellation on Rectangular Domains

This module formalizes in Lean with standard Lean axioms the spatial rectangle geometry,
divergence and Jacobian matrix operators, transport integration-by-parts identities, and
finite-dimensional variational Galerkin cancellation on axis-aligned boxes
$Q = \prod_{i=1}^d [a_i, b_i] \subset \mathbb{R}^d$.

## Main declarations

- `Papers.arxiv_2609_33033.EuclVec`, `Papers.arxiv_2609_33033.EuclMat`: ambient Euclidean
  vector space $\mathbb{R}^d$ and matrix space $\mathbb{R}^{d \times d}$.
- `Papers.arxiv_2609_33033.boxIcc`, `Papers.arxiv_2609_33033.boxInterior`,
  `Papers.arxiv_2609_33033.boxFaces`: closed rectangle $Q$, open interior $Q^\circ$, and union
  of boundary faces $\partial Q$, with topological and Lebesgue measure APIs.
- `Papers.arxiv_2609_33033.divergenceAt`, `Papers.arxiv_2609_33033.jacobianMatrix`,
  `Papers.arxiv_2609_33033.jacobianMatrixCLM`, `Papers.arxiv_2609_33033.matrixToCLM`,
  `Papers.arxiv_2609_33033.matrixTrace`, `Papers.arxiv_2609_33033.matrixTraceCLM`,
  `Papers.arxiv_2609_33033.norm_opNorm_le_norm_jacobianMatrix`: coordinate divergence, Jacobian
  matrix representation, matrix reconstruction, matrix trace, continuous linear operator packaging,
  and operator-norm bounds.
- `Papers.arxiv_2609_33033.integral_fderiv_apply_eq_neg_integral_mul_divergence`,
  `Papers.arxiv_2609_33033.integral_inner_fderiv_eq_neg_of_face_zero`,
  `Papers.arxiv_2609_33033.integral_inner_fderiv_self_eq_zero`: scalar transport integration by
  parts, skew-symmetry of divergence-free vector transport, and cubic transport cancellation on $Q$.
- `Papers.arxiv_2609_33033.IsVariationalGalerkin`,
  `Papers.arxiv_2609_33033.trilinear_skew_of_box_transport`,
  `Papers.arxiv_2609_33033.trilinear_self_eq_zero_of_box_transport`,
  `Papers.arxiv_2609_33033.isVariationalGalerkin_of_box_transport`: abstract variational Galerkin
  structure and finite-dimensional transport cancellation.

## Source correspondence

- `main.tex` (`arXiv:2609.33033`, Section 5.1–5.2, lines 708–840):
  Propositions 5.1 and 5.2.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace
open MeasureTheory Set

namespace Papers.arxiv_2609_33033

/-! ### 1. Rectangle Geometry and Vector/Matrix Operators -/

/-- Ambient $d$-dimensional Euclidean space $\mathbb{R}^d$ equipped with the $\ell^2$ inner
product. -/
abbrev EuclVec (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Ambient $d \times d$ Euclidean matrix space $\mathbb{R}^{d \times d}$ equipped with the
Frobenius ($\ell^2$) inner product. -/
abbrev EuclMat (d : ℕ) : Type := EuclideanSpace ℝ (Fin d × Fin d)

/-- Closed axis-aligned rectangle $Q = \prod_{i=1}^d [a_i, b_i] \subset \mathbb{R}^d$. -/
def boxIcc {d : ℕ} (a b : Fin d → ℝ) : Set (EuclVec d) :=
  {x | ∀ i, x i ∈ Set.Icc (a i) (b i)}

/-- Definitional unfolding of `boxIcc`. -/
theorem boxIcc_def {d : ℕ} (a b : Fin d → ℝ) :
    boxIcc a b = {x | ∀ i, x i ∈ Set.Icc (a i) (b i)} := rfl

/-- Coordinatewise membership characterization for the closed rectangle `boxIcc`. -/
@[simp, grind =]
theorem mem_boxIcc_iff {d : ℕ} {a b : Fin d → ℝ} {x : EuclVec d} :
    x ∈ boxIcc a b ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i := Iff.rfl

/-- Open axis-aligned rectangle interior $Q^\circ = \prod_{i=1}^d (a_i, b_i) \subset
\mathbb{R}^d$. -/
def boxInterior {d : ℕ} (a b : Fin d → ℝ) : Set (EuclVec d) :=
  {x | ∀ i, x i ∈ Set.Ioo (a i) (b i)}

/-- Definitional unfolding of `boxInterior`. -/
theorem boxInterior_def {d : ℕ} (a b : Fin d → ℝ) :
    boxInterior a b = {x | ∀ i, x i ∈ Set.Ioo (a i) (b i)} := rfl

/-- Coordinatewise membership characterization for the open rectangle `boxInterior`. -/
@[simp, grind =]
theorem mem_boxInterior_iff {d : ℕ} {a b : Fin d → ℝ} {x : EuclVec d} :
    x ∈ boxInterior a b ↔ ∀ i, a i < x i ∧ x i < b i := Iff.rfl

/-- Union of the boundary faces of the closed rectangle `boxIcc a b`. -/
def boxFaces {d : ℕ} (a b : Fin d → ℝ) : Set (EuclVec d) :=
  {x ∈ boxIcc a b | ∃ i, x i = a i ∨ x i = b i}

/-- Definitional unfolding of `boxFaces`. -/
theorem boxFaces_def {d : ℕ} (a b : Fin d → ℝ) :
    boxFaces a b = {x ∈ boxIcc a b | ∃ i, x i = a i ∨ x i = b i} := rfl

/-- Coordinatewise membership characterization for `boxFaces`. -/
@[simp, grind =]
theorem mem_boxFaces_iff {d : ℕ} {a b : Fin d → ℝ} {x : EuclVec d} :
    x ∈ boxFaces a b ↔ (∀ i, a i ≤ x i ∧ x i ≤ b i) ∧ ∃ i, x i = a i ∨ x i = b i := Iff.rfl

/-- Membership in `boxFaces a b` expressed via `boxIcc a b`. -/
theorem mem_boxFaces_iff_mem_boxIcc {d : ℕ} {a b : Fin d → ℝ} {x : EuclVec d} :
    x ∈ boxFaces a b ↔ x ∈ boxIcc a b ∧ ∃ i, x i = a i ∨ x i = b i := Iff.rfl

/-- The open interior of a rectangle is contained in the closed rectangle. -/
theorem boxInterior_subset_boxIcc {d : ℕ} (a b : Fin d → ℝ) :
    boxInterior a b ⊆ boxIcc a b :=
  fun _ hx i ↦ ⟨(hx i).1.le, (hx i).2.le⟩

/-- The union of faces of a rectangle is contained in the closed rectangle. -/
theorem boxFaces_subset_boxIcc {d : ℕ} (a b : Fin d → ℝ) :
    boxFaces a b ⊆ boxIcc a b :=
  fun _ hx ↦ hx.1

/-- If `a ≤ b` fails, the closed rectangle `boxIcc a b` is empty. -/
theorem boxIcc_eq_empty_of_not_le {d : ℕ} {a b : Fin d → ℝ} (h : ¬ a ≤ b) :
    boxIcc a b = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  exact h fun i ↦ (hx i).1.trans (hx i).2

private theorem boxIcc_eq_preimage_pi {d : ℕ} (a b : Fin d → ℝ) :
    boxIcc a b = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
      (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) := by
  ext x
  simp only [boxIcc_def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc,
    EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv]

private theorem boxInterior_eq_preimage_pi {d : ℕ} (a b : Fin d → ℝ) :
    boxInterior a b = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
      (Set.univ.pi fun i ↦ Set.Ioo (a i) (b i)) := by
  ext x
  simp [boxInterior_def]

/-- The rectangle `boxIcc a b` is closed in $\mathbb{R}^d$. -/
theorem isClosed_boxIcc {d : ℕ} (a b : Fin d → ℝ) : IsClosed (boxIcc a b) := by
  rw [boxIcc_eq_preimage_pi]
  exact (isClosed_set_pi fun i _ ↦ isClosed_Icc).preimage
    (EuclideanSpace.equiv (Fin d) ℝ).continuous

/-- The rectangle `boxIcc a b` is Borel measurable. -/
theorem measurableSet_boxIcc {d : ℕ} (a b : Fin d → ℝ) : MeasurableSet (boxIcc a b) :=
  (isClosed_boxIcc a b).measurableSet

/-- The rectangle `boxIcc a b` is compact in $\mathbb{R}^d$. -/
theorem isCompact_boxIcc {d : ℕ} (a b : Fin d → ℝ) : IsCompact (boxIcc a b) := by
  rw [boxIcc_eq_preimage_pi]
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun i ↦ isCompact_Icc)

/-- The rectangle interior `boxInterior a b` is open in $\mathbb{R}^d$. -/
theorem isOpen_boxInterior {d : ℕ} (a b : Fin d → ℝ) : IsOpen (boxInterior a b) := by
  rw [boxInterior_eq_preimage_pi]
  exact (isOpen_set_pi Set.finite_univ fun i _ ↦ isOpen_Ioo).preimage
    (EuclideanSpace.equiv (Fin d) ℝ).continuous

/-- The rectangle interior `boxInterior a b` is Borel measurable. -/
theorem measurableSet_boxInterior {d : ℕ} (a b : Fin d → ℝ) :
    MeasurableSet (boxInterior a b) :=
  (isOpen_boxInterior a b).measurableSet

/-- The topological interior of `boxIcc a b` equals `boxInterior a b`. -/
@[simp, grind =]
theorem interior_boxIcc_eq_boxInterior {d : ℕ} (a b : Fin d → ℝ) :
    interior (boxIcc a b) = boxInterior a b := by
  rw [boxIcc_eq_preimage_pi, boxInterior_eq_preimage_pi]
  change interior ((EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ⁻¹'
      (Set.univ.pi fun i ↦ Set.Icc (a i) (b i))) =
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph ⁻¹'
      (Set.univ.pi fun i ↦ Set.Ioo (a i) (b i))
  rw [← (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.preimage_interior,
    interior_pi_set Set.finite_univ]
  simp [interior_Icc]

/-- Complement of `boxInterior a b` inside `boxIcc a b` equals `boxFaces a b`. -/
theorem boxIcc_diff_boxInterior_eq_boxFaces {d : ℕ} (a b : Fin d → ℝ) :
    boxIcc a b \ boxInterior a b = boxFaces a b := by
  ext x
  simp only [Set.mem_sdiff, mem_boxIcc_iff, mem_boxInterior_iff, mem_boxFaces_iff]
  constructor
  · rintro ⟨hx, hnot⟩
    refine ⟨hx, ?_⟩
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    by_cases hlt : a i < x i
    · exact ⟨i, Or.inr (le_antisymm (hx i).2 (hi hlt))⟩
    · exact ⟨i, Or.inl (le_antisymm (not_lt.mp hlt) (hx i).1)⟩
  · rintro ⟨hx, i, hia | hib⟩
    · exact ⟨hx, fun hint ↦ lt_irrefl _ (hia ▸ (hint i).1)⟩
    · exact ⟨hx, fun hint ↦ lt_irrefl _ (hib ▸ (hint i).2)⟩

/-- The topological frontier of `boxIcc a b` equals `boxFaces a b`. -/
@[simp, grind =]
theorem frontier_boxIcc_eq_boxFaces {d : ℕ} (a b : Fin d → ℝ) :
    frontier (boxIcc a b) = boxFaces a b := by
  rw [(isClosed_boxIcc a b).frontier_eq, interior_boxIcc_eq_boxInterior,
    boxIcc_diff_boxInterior_eq_boxFaces]

/-- Lebesgue volume of `boxIcc a b` is finite. -/
theorem volume_boxIcc_lt_top {d : ℕ} (a b : Fin d → ℝ) :
    volume (boxIcc a b) < ⊤ :=
  (isCompact_boxIcc a b).measure_lt_top

private theorem volume_coord_eq_zero {d : ℕ} (i : Fin d) (c : ℝ) :
    volume {x : EuclVec d | x i = c} = 0 := by
  let K : Submodule ℝ (EuclVec d) := LinearMap.ker (EuclideanSpace.projₗ i : EuclVec d →ₗ[ℝ] ℝ)
  have hK_ne : K ≠ ⊤ := by
    intro htop
    have hmem : (EuclideanSpace.single i (1 : ℝ) : EuclVec d) ∈ K := htop ▸ Submodule.mem_top
    have h1 : (EuclideanSpace.single i (1 : ℝ) : EuclVec d) i = 0 := hmem
    simp at h1
  have hK_vol : volume (K : Set (EuclVec d)) = 0 :=
    Measure.addHaar_submodule volume K hK_ne
  have hshift : {x : EuclVec d | x i = c} =
      (fun x : EuclVec d ↦ x + (-c) • EuclideanSpace.single i 1) ⁻¹' (K : Set (EuclVec d)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, K, LinearMap.mem_ker,
      PiLp.projₗ_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ite_true,
      smul_eq_mul, mul_one]
    constructor <;> intro h <;> linarith
  rw [hshift, measure_preimage_add_right]
  exact hK_vol

/-- The union of faces `boxFaces a b` has Lebesgue measure zero. -/
@[simp, grind =]
theorem volume_boxFaces {d : ℕ} (a b : Fin d → ℝ) :
    volume (boxFaces a b) = 0 := by
  have hsub : boxFaces a b ⊆
      ⋃ i : Fin d, ({x : EuclVec d | x i = a i} ∪ {x : EuclVec d | x i = b i}) := by
    rintro x ⟨_, i, hia | hib⟩
    · exact Set.mem_iUnion.mpr ⟨i, Or.inl hia⟩
    · exact Set.mem_iUnion.mpr ⟨i, Or.inr hib⟩
  refine measure_mono_null hsub ?_
  exact measure_iUnion_null fun i ↦
    measure_union_null (volume_coord_eq_zero i (a i)) (volume_coord_eq_zero i (b i))

/-- Removing the open interior from `boxIcc a b` leaves a Lebesgue null set. -/
@[simp, grind =]
theorem volume_boxIcc_diff_boxInterior {d : ℕ} (a b : Fin d → ℝ) :
    volume (boxIcc a b \ boxInterior a b) = 0 := by
  rw [boxIcc_diff_boxInterior_eq_boxFaces, volume_boxFaces]

private theorem euclVec_eq_sum_single {d : ℕ} (v : EuclVec d) :
    ∑ j : Fin d, v j • (EuclideanSpace.single j (1 : ℝ) : EuclVec d) = v := by
  ext i
  simp [Pi.single_apply]

/-- Coordinate divergence $\sum_{i=1}^d (L e_i)_i$ of a continuous linear operator on
$\mathbb{R}^d$. -/
noncomputable def divergenceAt {d : ℕ} (L : EuclVec d →L[ℝ] EuclVec d) : ℝ :=
  ∑ i : Fin d, (L (EuclideanSpace.single i 1)) i

/-- Definitional unfolding of `divergenceAt`. -/
theorem divergenceAt_def {d : ℕ} (L : EuclVec d →L[ℝ] EuclVec d) :
    divergenceAt L = ∑ i : Fin d, (L (EuclideanSpace.single i 1)) i := rfl

/-- The coordinate divergence of the zero operator vanishes. -/
@[simp, grind =]
theorem divergenceAt_zero {d : ℕ} :
    divergenceAt (0 : EuclVec d →L[ℝ] EuclVec d) = 0 := by
  simp [divergenceAt_def]

/-- Matrix representation $(L e_j)_i$ of a continuous linear operator $L$ on $\mathbb{R}^d$ in
`EuclMat d`. -/
noncomputable def jacobianMatrix {d : ℕ} (L : EuclVec d →L[ℝ] EuclVec d) : EuclMat d :=
  (EuclideanSpace.equiv (Fin d × Fin d) ℝ).symm
    (fun p ↦ (L (EuclideanSpace.single p.2 1)) p.1)

/-- Definitional unfolding of `jacobianMatrix`. -/
theorem jacobianMatrix_def {d : ℕ} (L : EuclVec d →L[ℝ] EuclVec d) :
    jacobianMatrix L = (EuclideanSpace.equiv (Fin d × Fin d) ℝ).symm
      (fun p ↦ (L (EuclideanSpace.single p.2 1)) p.1) := rfl

/-- Entrywise evaluation of `jacobianMatrix`. -/
@[simp, grind =]
theorem jacobianMatrix_apply {d : ℕ} (L : EuclVec d →L[ℝ] EuclVec d) (p : Fin d × Fin d) :
    jacobianMatrix L p = (L (EuclideanSpace.single p.2 1)) p.1 := rfl

/-- Continuous linear map sending an operator $L \in \mathcal{L}(\mathbb{R}^d)$ to its matrix
`jacobianMatrix L`. -/
noncomputable def jacobianMatrixCLM (d : ℕ) : (EuclVec d →L[ℝ] EuclVec d) →L[ℝ] EuclMat d :=
  (EuclideanSpace.equiv (Fin d × Fin d) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun p : Fin d × Fin d ↦
      (EuclideanSpace.proj p.1).comp
        (ContinuousLinearMap.apply ℝ (EuclVec d) (EuclideanSpace.single p.2 1)))

/-- Evaluation of `jacobianMatrixCLM` agrees with `jacobianMatrix`. -/
@[simp, grind =]
theorem jacobianMatrixCLM_apply {d : ℕ} (L : EuclVec d →L[ℝ] EuclVec d) :
    jacobianMatrixCLM d L = jacobianMatrix L := rfl

/-- Continuous linear map reconstructing an operator on $\mathbb{R}^d$ from its matrix in
`EuclMat d`. -/
noncomputable def matrixToCLM (d : ℕ) : EuclMat d →L[ℝ] (EuclVec d →L[ℝ] EuclVec d) :=
  ∑ p : Fin d × Fin d,
    ContinuousLinearMap.smulRight (EuclideanSpace.proj p)
      ((ContinuousLinearMap.smulRight (EuclideanSpace.proj p.2)
        (EuclideanSpace.single p.1 (1 : ℝ))))

/-- Coordinatewise evaluation of `matrixToCLM`. -/
@[simp, grind =]
theorem matrixToCLM_apply {d : ℕ} (M : EuclMat d) (v : EuclVec d) (i : Fin d) :
    matrixToCLM d M v i = ∑ j : Fin d, M (i, j) * v j := by
  change (EuclideanSpace.proj i) (matrixToCLM d M v) = ∑ j : Fin d, M (i, j) * v j
  simp only [matrixToCLM, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, smul_apply, map_sum, map_smul,
    PiLp.single_apply, smul_eq_mul, mul_one, mul_ite, mul_zero, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hi'.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- `jacobianMatrix` is a left inverse to `matrixToCLM`. -/
@[simp, grind =]
theorem jacobianMatrix_matrixToCLM {d : ℕ} (M : EuclMat d) :
    jacobianMatrix (matrixToCLM d M) = M := by
  ext ⟨i, j⟩
  simp [PiLp.single_apply]

/-- `matrixToCLM` is a left inverse to `jacobianMatrix`. -/
@[simp, grind =]
theorem matrixToCLM_jacobianMatrix {d : ℕ} (L : EuclVec d →L[ℝ] EuclVec d) :
    matrixToCLM d (jacobianMatrix L) = L := by
  ext v i
  have hv := congrArg (fun u : EuclVec d ↦ (EuclideanSpace.proj i) (L u)) (euclVec_eq_sum_single v)
  simp only [map_sum, map_smul, EuclideanSpace.coe_proj, smul_eq_mul] at hv
  rw [← hv, matrixToCLM_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [jacobianMatrix_apply, mul_comm]

/-- Matrix trace $\mathrm{tr}(M) = \sum_{i=1}^d M_{ii}$ on `EuclMat d`. -/
noncomputable def matrixTrace {d : ℕ} (M : EuclMat d) : ℝ :=
  ∑ i : Fin d, M (i, i)

/-- Definitional unfolding of `matrixTrace`. -/
theorem matrixTrace_def {d : ℕ} (M : EuclMat d) :
    matrixTrace M = ∑ i : Fin d, M (i, i) := rfl

/-- Continuous linear map packaging of `matrixTrace`. -/
noncomputable def matrixTraceCLM (d : ℕ) : EuclMat d →L[ℝ] ℝ :=
  ∑ i : Fin d, EuclideanSpace.proj (i, i)

/-- Evaluation of `matrixTraceCLM` agrees with `matrixTrace`. -/
@[simp, grind =]
theorem matrixTraceCLM_apply {d : ℕ} (M : EuclMat d) :
    matrixTraceCLM d M = matrixTrace M := by
  simp [matrixTraceCLM, matrixTrace]

/-- The matrix trace of `jacobianMatrix L` equals `divergenceAt L`. -/
@[simp, grind =]
theorem matrixTrace_jacobianMatrix_eq_divergenceAt {d : ℕ} (L : EuclVec d →L[ℝ] EuclVec d) :
    matrixTrace (jacobianMatrix L) = divergenceAt L := rfl

/-- The coordinate divergence of `matrixToCLM d M` equals `matrixTrace M`. -/
@[simp, grind =]
theorem divergenceAt_matrixToCLM {d : ℕ} (M : EuclMat d) :
    divergenceAt (matrixToCLM d M) = matrixTrace M := by
  rw [← matrixTrace_jacobianMatrix_eq_divergenceAt, jacobianMatrix_matrixToCLM]

/-- The operator norm on $\mathcal{L}(\mathbb{R}^d)$ is bounded by the Frobenius norm of its
Jacobian matrix. -/
theorem norm_opNorm_le_norm_jacobianMatrix {d : ℕ} (L : EuclVec d →L[ℝ] EuclVec d) :
    ‖L‖ ≤ ‖jacobianMatrix L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound L (norm_nonneg (jacobianMatrix L)) fun v ↦ ?_
  have h_apply : ∀ i : Fin d, L v i = ∑ j : Fin d, jacobianMatrix L (i, j) * v j := by
    intro i
    have hL := matrixToCLM_jacobianMatrix L
    calc
      L v i = matrixToCLM d (jacobianMatrix L) v i := by rw [hL]
      _ = ∑ j : Fin d, jacobianMatrix L (i, j) * v j := matrixToCLM_apply _ _ _
  have h_sq : ‖L v‖ ^ 2 ≤ (‖jacobianMatrix L‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    calc
      ∑ i : Fin d, (L v i) ^ 2
          = ∑ i : Fin d, (∑ j : Fin d, jacobianMatrix L (i, j) * v j) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [h_apply i]
      _ ≤ ∑ i : Fin d,
            (∑ j : Fin d, jacobianMatrix L (i, j) ^ 2) * (∑ j : Fin d, v j ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ i : Fin d, ∑ j : Fin d, jacobianMatrix L (i, j) ^ 2) *
            (∑ j : Fin d, v j ^ 2) := by
          rw [← Finset.sum_mul]
      _ = (∑ p : Fin d × Fin d, jacobianMatrix L p ^ 2) * (∑ j : Fin d, v j ^ 2) := by
          rw [Fintype.sum_prod_type]
  exact le_of_sq_le_sq h_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-! ### 2. Transport Integration by Parts on a Rectangular Domain -/

/-- Scalar transport integration by parts on $Q = \prod_{i=1}^d [a_i, b_i]$: if $u$ and $f$ are
continuous on $Q$ and Fréchet differentiable on $Q^\circ$, and $f$ vanishes on every face of $Q$,
then $\int_Q Df(x)[u(x)]\,dx = -\int_Q f(x)\,\mathrm{div}\,u(x)\,dx$. -/
theorem integral_fderiv_apply_eq_neg_integral_mul_divergence {d : ℕ} [NeZero d]
    (a b : Fin d → ℝ) (u : EuclVec d → EuclVec d) (f : EuclVec d → ℝ)
    (Du : EuclVec d → EuclVec d →L[ℝ] EuclVec d)
    (Df : EuclVec d → EuclVec d →L[ℝ] ℝ)
    (hu_cont : ContinuousOn u (boxIcc a b))
    (hf_cont : ContinuousOn f (boxIcc a b))
    (hu_diff : ∀ x ∈ boxInterior a b, HasFDerivAt u (Du x) x)
    (hf_diff : ∀ x ∈ boxInterior a b, HasFDerivAt f (Df x) x)
    (hf_face : ∀ x ∈ boxFaces a b, f x = 0)
    (h_int_df : IntegrableOn (fun x ↦ Df x (u x)) (boxIcc a b))
    (h_int_div : IntegrableOn (fun x ↦ f x * divergenceAt (Du x)) (boxIcc a b)) :
    (∫ x in boxIcc a b, Df x (u x)) =
      - ∫ x in boxIcc a b, f x * divergenceAt (Du x) := by
  by_cases hle : a ≤ b
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
    let eL : EuclVec (n + 1) ≃L[ℝ] (Fin (n + 1) → ℝ) := EuclideanSpace.equiv (Fin (n + 1)) ℝ
    have he_vol : MeasurePreserving eL volume volume := PiLp.volume_preserving_ofLp (Fin (n + 1))
    have he_emb : MeasurableEmbedding eL := eL.toHomeomorph.measurableEmbedding
    have hIcc : eL ⁻¹' Set.Icc a b = boxIcc a b := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Icc, Pi.le_def, mem_boxIcc_iff]
      exact forall_and.symm
    have hIcc' : Set.Icc a b = eL.symm ⁻¹' boxIcc a b := by
      rw [← hIcc, eL.symm_preimage_preimage]
    let F : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ :=
      fun i y ↦ f (eL.symm y) * u (eL.symm y) i
    let F' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
      fun i y ↦
        ((Df (eL.symm y)).smulRight (u (eL.symm y) i) +
          f (eL.symm y) • ((EuclideanSpace.proj i).comp (Du (eL.symm y)))).comp
          eL.symm.toContinuousLinearMap
    have hsum_eq : ∀ y : Fin (n + 1) → ℝ,
        (∑ i : Fin (n + 1), F' i y (Pi.single i 1)) =
          Df (eL.symm y) (u (eL.symm y)) +
            f (eL.symm y) * divergenceAt (Du (eL.symm y)) := by
      intro y
      have hsingle : ∀ i : Fin (n + 1),
          eL.symm (Pi.single i 1) = EuclideanSpace.single i 1 := by
        intro i
        ext j
        simp [eL, PiLp.single_apply]
      simp only [F', ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hsingle,
        add_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, smul_apply,
        EuclideanSpace.coe_proj, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      have hu_sum := congrArg (Df (eL.symm y)) (euclVec_eq_sum_single (u (eL.symm y)))
      rw [map_sum] at hu_sum
      rw [← hu_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hFc : ∀ i, ContinuousOn (F i) (Set.Icc a b) := by
      intro i
      refine (hf_cont.comp eL.symm.continuousOn hIcc'.subset).mul ?_
      exact (EuclideanSpace.proj i).continuous.comp_continuousOn
        (hu_cont.comp eL.symm.continuousOn hIcc'.subset)
    have hFd : ∀ y ∈ (Set.univ.pi fun i ↦ Set.Ioo (a i) (b i)) \ (∅ : Set (Fin (n + 1) → ℝ)),
        ∀ i, HasFDerivAt (F i) (F' i y) y := by
      rintro y ⟨hy, -⟩ i
      have hy_int : eL.symm y ∈ boxInterior a b := by
        intro j
        exact hy j (Set.mem_univ j)
      have h1 : HasFDerivAt f (Df (eL.symm y)) (eL.symm y) := hf_diff (eL.symm y) hy_int
      have h2 : HasFDerivAt (fun x ↦ u x i)
          ((EuclideanSpace.proj i).comp (Du (eL.symm y))) (eL.symm y) :=
        ((EuclideanSpace.proj i : StrongDual ℝ (EuclVec (n + 1))).hasFDerivAt).comp
          (eL.symm y) (hu_diff (eL.symm y) hy_int)
      have hprod : HasFDerivAt (fun x ↦ f x * u x i)
          ((Df (eL.symm y)).smulRight (u (eL.symm y) i) +
            f (eL.symm y) • ((EuclideanSpace.proj i).comp (Du (eL.symm y)))) (eL.symm y) := by
        refine (h1.mul h2).congr_fderiv ?_
        ext v
        simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj, smul_eq_mul]
        ring
      exact hprod.comp y eL.symm.hasFDerivAt
    let gSum : EuclVec (n + 1) → ℝ := fun x ↦ Df x (u x) + f x * divergenceAt (Du x)
    have h_int_sum : IntegrableOn gSum (boxIcc a b) := h_int_df.add h_int_div
    have hFi : IntegrableOn (fun y ↦ ∑ i, F' i y (Pi.single i 1)) (Set.Icc a b) := by
      have hcomp : IntegrableOn (fun y ↦ gSum (eL.symm y)) (Set.Icc a b) := by
        have hpull_int : IntegrableOn ((fun y ↦ gSum (eL.symm y)) ∘ eL) (eL ⁻¹' Set.Icc a b) := by
          rw [hIcc]
          exact h_int_sum.congr_fun (fun x _ ↦ by simp [gSum]) (measurableSet_boxIcc a b)
        exact (he_vol.integrableOn_comp_preimage he_emb).mp hpull_int
      exact hcomp.congr_fun (fun y _ ↦ (hsum_eq y).symm) isClosed_Icc.measurableSet
    have hdiv_thm := integral_divergence_of_hasFDerivAt_off_countable' a b hle F F' ∅
      Set.countable_empty hFc hFd hFi
    have hface_zero : (∑ i : Fin (n + 1),
        ((∫ z in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F i (i.insertNth (b i) z)) -
          ∫ z in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove), F i (i.insertNth (a i) z))) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hfront : ∀ z ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          F i (i.insertNth (b i) z) = 0 := by
        intro z hz
        have hmem : eL.symm (i.insertNth (b i) z) ∈ boxFaces a b := by
          refine ⟨i.forall_iff_succAbove.mpr ⟨?_, fun j ↦ ?_⟩, i, Or.inr ?_⟩
          · simp [eL, hle i]
          · simpa [eL] using ⟨hz.1 j, hz.2 j⟩
          · simp [eL]
        simp [F, hf_face _ hmem]
      have hback : ∀ z ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          F i (i.insertNth (a i) z) = 0 := by
        intro z hz
        have hmem : eL.symm (i.insertNth (a i) z) ∈ boxFaces a b := by
          refine ⟨i.forall_iff_succAbove.mpr ⟨?_, fun j ↦ ?_⟩, i, Or.inl ?_⟩
          · simp [eL, hle i]
          · simpa [eL] using ⟨hz.1 j, hz.2 j⟩
          · simp [eL]
        simp [F, hf_face _ hmem]
      rw [setIntegral_eq_zero_of_forall_eq_zero hfront,
        setIntegral_eq_zero_of_forall_eq_zero hback, sub_zero]
    rw [hface_zero] at hdiv_thm
    have hpull_eq : (∫ x in eL ⁻¹' Set.Icc a b, (fun y ↦ gSum (eL.symm y)) (eL x)) =
        ∫ y in Set.Icc a b, gSum (eL.symm y) :=
      he_vol.setIntegral_preimage_emb he_emb (fun y ↦ gSum (eL.symm y)) (Set.Icc a b)
    have hpull : (∫ x in boxIcc a b, gSum x) = 0 := by
      calc
        (∫ x in boxIcc a b, gSum x)
            = ∫ x in eL ⁻¹' Set.Icc a b, (fun y ↦ gSum (eL.symm y)) (eL x) := by
              rw [hIcc]
              exact setIntegral_congr_fun (measurableSet_boxIcc a b) fun x _ ↦ by simp [gSum]
        _ = ∫ y in Set.Icc a b, gSum (eL.symm y) := hpull_eq
        _ = ∫ y in Set.Icc a b, ∑ i, F' i y (Pi.single i 1) :=
          setIntegral_congr_fun isClosed_Icc.measurableSet fun y _ ↦ (hsum_eq y).symm
        _ = 0 := hdiv_thm
    change (∫ x in boxIcc a b, (Df x (u x) + f x * divergenceAt (Du x))) = 0 at hpull
    rw [integral_add h_int_df h_int_div] at hpull
    linarith
  · rw [boxIcc_eq_empty_of_not_le hle]
    simp

/-- Skew-symmetry of divergence-free vector transport on $Q$: if $u, v, w$ are continuous on $Q$
and Fréchet differentiable on $Q^\circ$, $\mathrm{div}\,u = 0$ on $Q$, and on each boundary face
point at least one of $v$ or $w$ vanishes, then
$\int_Q \langle Dv(x)[u(x)], w(x) \rangle\,dx = -\int_Q \langle v(x), Dw(x)[u(x)] \rangle\,dx$. -/
theorem integral_inner_fderiv_eq_neg_of_face_zero {d : ℕ} [NeZero d]
    (a b : Fin d → ℝ) (u v w : EuclVec d → EuclVec d)
    (Du Dv Dw : EuclVec d → EuclVec d →L[ℝ] EuclVec d)
    (hu_cont : ContinuousOn u (boxIcc a b))
    (hv_cont : ContinuousOn v (boxIcc a b))
    (hw_cont : ContinuousOn w (boxIcc a b))
    (hu_diff : ∀ x ∈ boxInterior a b, HasFDerivAt u (Du x) x)
    (hv_diff : ∀ x ∈ boxInterior a b, HasFDerivAt v (Dv x) x)
    (hw_diff : ∀ x ∈ boxInterior a b, HasFDerivAt w (Dw x) x)
    (hvw_face : ∀ x ∈ boxFaces a b, v x = 0 ∨ w x = 0)
    (hdiv : ∀ x ∈ boxIcc a b, divergenceAt (Du x) = 0)
    (h_int_vw : IntegrableOn (fun x ↦ ⟪Dv x (u x), w x⟫_ℝ) (boxIcc a b))
    (h_int_wv : IntegrableOn (fun x ↦ ⟪v x, Dw x (u x)⟫_ℝ) (boxIcc a b)) :
    (∫ x in boxIcc a b, ⟪Dv x (u x), w x⟫_ℝ) =
      - ∫ x in boxIcc a b, ⟪v x, Dw x (u x)⟫_ℝ := by
  let f : EuclVec d → ℝ := fun x ↦ ⟪v x, w x⟫_ℝ
  let Df : EuclVec d → EuclVec d →L[ℝ] ℝ :=
    fun x ↦ (innerSL ℝ (w x)).comp (Dv x) + (innerSL ℝ (v x)).comp (Dw x)
  have hDf_apply : ∀ x : EuclVec d,
      Df x (u x) = ⟪Dv x (u x), w x⟫_ℝ + ⟪v x, Dw x (u x)⟫_ℝ := by
    intro x
    simp [Df, real_inner_comm]
  have hf_diff : ∀ x ∈ boxInterior a b, HasFDerivAt f (Df x) x := by
    intro x hx
    refine ((hv_diff x hx).inner ℝ (hw_diff x hx)).congr_fderiv ?_
    ext z
    simp only [Df, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, innerSL_apply_apply, real_inner_comm]
    ring
  have hf_face : ∀ x ∈ boxFaces a b, f x = 0 := by
    intro x hx
    rcases hvw_face x hx with hv0 | hw0
    · simp [f, hv0]
    · simp [f, hw0]
  have h_int_df : IntegrableOn (fun x ↦ Df x (u x)) (boxIcc a b) := by
    have hsum_int : IntegrableOn
        (fun x ↦ ⟪Dv x (u x), w x⟫_ℝ + ⟪v x, Dw x (u x)⟫_ℝ) (boxIcc a b) :=
      Integrable.add h_int_vw h_int_wv
    exact hsum_int.congr_fun (fun x _ ↦ (hDf_apply x).symm) (measurableSet_boxIcc a b)
  have h_div_zero : ∀ x ∈ boxIcc a b, f x * divergenceAt (Du x) = 0 := by
    intro x hx
    rw [hdiv x hx, mul_zero]
  have h_int_div : IntegrableOn (fun x ↦ f x * divergenceAt (Du x)) (boxIcc a b) :=
    (integrableOn_zero (μ := volume) (s := boxIcc a b)).congr_fun
      (fun x hx ↦ (h_div_zero x hx).symm) (measurableSet_boxIcc a b)
  have hibp := integral_fderiv_apply_eq_neg_integral_mul_divergence a b u f Du Df
    hu_cont (hv_cont.inner hw_cont) hu_diff hf_diff hf_face h_int_df h_int_div
  rw [setIntegral_eq_zero_of_forall_eq_zero h_div_zero, neg_zero] at hibp
  have hsum : (∫ x in boxIcc a b, (⟪Dv x (u x), w x⟫_ℝ + ⟪v x, Dw x (u x)⟫_ℝ)) = 0 := by
    simpa only [hDf_apply] using hibp
  rw [integral_add h_int_vw h_int_wv] at hsum
  linarith

/-- Cubic transport cancellation on $Q$: a divergence-free vector field vanishing on every face of
$Q$ satisfies $\int_Q \langle Du(x)[u(x)], u(x) \rangle\,dx = 0$. -/
theorem integral_inner_fderiv_self_eq_zero {d : ℕ} [NeZero d]
    (a b : Fin d → ℝ) (u : EuclVec d → EuclVec d)
    (Du : EuclVec d → EuclVec d →L[ℝ] EuclVec d)
    (hu_cont : ContinuousOn u (boxIcc a b))
    (hu_diff : ∀ x ∈ boxInterior a b, HasFDerivAt u (Du x) x)
    (hu_face : ∀ x ∈ boxFaces a b, u x = 0)
    (hdiv : ∀ x ∈ boxIcc a b, divergenceAt (Du x) = 0)
    (h_int : IntegrableOn (fun x ↦ ⟪Du x (u x), u x⟫_ℝ) (boxIcc a b)) :
    (∫ x in boxIcc a b, ⟪Du x (u x), u x⟫_ℝ) = 0 := by
  have h_int_symm : IntegrableOn (fun x ↦ ⟪u x, Du x (u x)⟫_ℝ) (boxIcc a b) := by
    simpa only [real_inner_comm] using h_int
  have hskew := integral_inner_fderiv_eq_neg_of_face_zero a b u u u Du Du Du
    hu_cont hu_cont hu_cont hu_diff hu_diff hu_diff
    (fun x hx ↦ Or.inl (hu_face x hx)) hdiv h_int h_int_symm
  have hcomm : (∫ x in boxIcc a b, ⟪u x, Du x (u x)⟫_ℝ) =
      ∫ x in boxIcc a b, ⟪Du x (u x), u x⟫_ℝ :=
    setIntegral_congr_fun (measurableSet_boxIcc a b) fun x _ ↦ real_inner_comm _ _
  rw [hcomm] at hskew
  linarith

/-! ### 3. Finite-Dimensional Variational Transport Cancellation -/

/-- Variational Galerkin hypotheses for a continuous bilinear diffusion form $A$ and a continuous
trilinear convection form $b$ on a real inner product space $W$: diffusion nonnegativity,
skew-symmetry in the last two arguments, and a trilinear dual bound. -/
def IsVariationalGalerkin {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (A : W →L[ℝ] W →L[ℝ] ℝ) (b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ) : Prop :=
  (∀ w, 0 ≤ A w w) ∧
  (∀ u v w, b u v w = - b u w v) ∧
  ∃ C_b : ℝ, 0 ≤ C_b ∧ ∀ u v, ‖b u v‖ ≤ C_b * ‖u‖ * ‖v‖

/-- Definitional unfolding of `IsVariationalGalerkin`. -/
theorem isVariationalGalerkin_def {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (A : W →L[ℝ] W →L[ℝ] ℝ) (b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ) :
    IsVariationalGalerkin A b =
      ((∀ w, 0 ≤ A w w) ∧
        (∀ u v w, b u v w = - b u w v) ∧
        ∃ C_b : ℝ, 0 ≤ C_b ∧ ∀ u v, ‖b u v‖ ≤ C_b * ‖u‖ * ‖v‖) := rfl

/-- Characterization of `IsVariationalGalerkin`. -/
@[simp, grind =]
theorem isVariationalGalerkin_iff {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {A : W →L[ℝ] W →L[ℝ] ℝ} {b : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ} :
    IsVariationalGalerkin A b ↔
      (∀ w, 0 ≤ A w w) ∧
      (∀ u v w, b u v w = - b u w v) ∧
      ∃ C_b : ℝ, 0 ≤ C_b ∧ ∀ u v, ‖b u v‖ ≤ C_b * ‖u‖ * ‖v‖ := Iff.rfl

/-- Skew-symmetry $b(u, v, w) = -b(u, w, v)$ for a continuous trilinear form on a real inner
product space represented by divergence-free box transport. -/
theorem trilinear_skew_of_box_transport {d : ℕ} [NeZero d]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (a b : Fin d → ℝ)
    (ℰ : W →ₗ[ℝ] (EuclVec d → EuclVec d))
    (Dℰ : W →ₗ[ℝ] (EuclVec d → EuclVec d →L[ℝ] EuclVec d))
    (B : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ)
    (hℰ_cont : ∀ w : W, ContinuousOn (ℰ w) (boxIcc a b))
    (hℰ_diff : ∀ w : W, ∀ x ∈ boxInterior a b, HasFDerivAt (ℰ w) (Dℰ w x) x)
    (hℰ_div : ∀ w : W, ∀ x ∈ boxIcc a b, divergenceAt (Dℰ w x) = 0)
    (hℰ_face : ∀ w : W, ∀ x ∈ boxFaces a b, ℰ w x = 0)
    (hB_eq : ∀ u v w : W, B u v w = ∫ x in boxIcc a b, ⟪Dℰ v x (ℰ u x), ℰ w x⟫_ℝ)
    (hB_int : ∀ u v w : W, IntegrableOn (fun x ↦ ⟪Dℰ v x (ℰ u x), ℰ w x⟫_ℝ) (boxIcc a b))
    (u v w : W) :
    B u v w = - B u w v := by
  rw [hB_eq u v w, hB_eq u w v]
  have h_int_symm : IntegrableOn (fun x ↦ ⟪ℰ v x, Dℰ w x (ℰ u x)⟫_ℝ) (boxIcc a b) := by
    simpa only [real_inner_comm] using hB_int u w v
  have hskew := integral_inner_fderiv_eq_neg_of_face_zero a b (ℰ u) (ℰ v) (ℰ w)
    (Dℰ u) (Dℰ v) (Dℰ w) (hℰ_cont u) (hℰ_cont v) (hℰ_cont w)
    (hℰ_diff u) (hℰ_diff v) (hℰ_diff w)
    (fun x hx ↦ Or.inl (hℰ_face v x hx)) (hℰ_div u) (hB_int u v w) h_int_symm
  have hcomm : (∫ x in boxIcc a b, ⟪ℰ v x, Dℰ w x (ℰ u x)⟫_ℝ) =
      ∫ x in boxIcc a b, ⟪Dℰ w x (ℰ u x), ℰ v x⟫_ℝ :=
    setIntegral_congr_fun (measurableSet_boxIcc a b) fun x _ ↦ real_inner_comm _ _
  rw [hcomm] at hskew
  exact hskew

/-- Diagonal cubic cancellation $b(u, u, u) = 0$ for a continuous trilinear form represented by
divergence-free box transport. -/
theorem trilinear_self_eq_zero_of_box_transport {d : ℕ} [NeZero d]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (a b : Fin d → ℝ)
    (ℰ : W →ₗ[ℝ] (EuclVec d → EuclVec d))
    (Dℰ : W →ₗ[ℝ] (EuclVec d → EuclVec d →L[ℝ] EuclVec d))
    (B : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ)
    (hℰ_cont : ∀ w : W, ContinuousOn (ℰ w) (boxIcc a b))
    (hℰ_diff : ∀ w : W, ∀ x ∈ boxInterior a b, HasFDerivAt (ℰ w) (Dℰ w x) x)
    (hℰ_div : ∀ w : W, ∀ x ∈ boxIcc a b, divergenceAt (Dℰ w x) = 0)
    (hℰ_face : ∀ w : W, ∀ x ∈ boxFaces a b, ℰ w x = 0)
    (hB_eq : ∀ u v w : W, B u v w = ∫ x in boxIcc a b, ⟪Dℰ v x (ℰ u x), ℰ w x⟫_ℝ)
    (hB_int : ∀ u v w : W, IntegrableOn (fun x ↦ ⟪Dℰ v x (ℰ u x), ℰ w x⟫_ℝ) (boxIcc a b))
    (u : W) :
    B u u u = 0 := by
  have hskew := trilinear_skew_of_box_transport a b ℰ Dℰ B
    hℰ_cont hℰ_diff hℰ_div hℰ_face hB_eq hB_int u u u
  linarith

/-- Any nonnegative continuous bilinear diffusion form $A$ paired with a continuous trilinear form
$B$ represented by divergence-free box transport satisfies `IsVariationalGalerkin`. -/
theorem isVariationalGalerkin_of_box_transport {d : ℕ} [NeZero d]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (a b : Fin d → ℝ)
    (ℰ : W →ₗ[ℝ] (EuclVec d → EuclVec d))
    (Dℰ : W →ₗ[ℝ] (EuclVec d → EuclVec d →L[ℝ] EuclVec d))
    (A : W →L[ℝ] W →L[ℝ] ℝ)
    (B : W →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ)
    (hA_nonneg : ∀ w : W, 0 ≤ A w w)
    (hℰ_cont : ∀ w : W, ContinuousOn (ℰ w) (boxIcc a b))
    (hℰ_diff : ∀ w : W, ∀ x ∈ boxInterior a b, HasFDerivAt (ℰ w) (Dℰ w x) x)
    (hℰ_div : ∀ w : W, ∀ x ∈ boxIcc a b, divergenceAt (Dℰ w x) = 0)
    (hℰ_face : ∀ w : W, ∀ x ∈ boxFaces a b, ℰ w x = 0)
    (hB_eq : ∀ u v w : W, B u v w = ∫ x in boxIcc a b, ⟪Dℰ v x (ℰ u x), ℰ w x⟫_ℝ)
    (hB_int : ∀ u v w : W, IntegrableOn (fun x ↦ ⟪Dℰ v x (ℰ u x), ℰ w x⟫_ℝ) (boxIcc a b)) :
    IsVariationalGalerkin A B := by
  refine ⟨hA_nonneg, trilinear_skew_of_box_transport a b ℰ Dℰ B
    hℰ_cont hℰ_diff hℰ_div hℰ_face hB_eq hB_int, ‖B‖, norm_nonneg B, fun u v ↦ ?_⟩
  calc
    ‖B u v‖ ≤ ‖B u‖ * ‖v‖ := (B u).le_opNorm v
    _ ≤ (‖B‖ * ‖u‖) * ‖v‖ := mul_le_mul_of_nonneg_right (B.le_opNorm u) (norm_nonneg v)
    _ = ‖B‖ * ‖u‖ * ‖v‖ := rfl

end Papers.arxiv_2609_33033
