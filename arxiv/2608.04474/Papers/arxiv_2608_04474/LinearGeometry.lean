module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ş. İlker Birbil, Wenhao Chi, "Local
   Violation Certification for Linear Predict-Then-Optimize Pipelines", arXiv:2608.04474 (v1),
   https://arxiv.org/abs/2608.04474. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Papers.arxiv_2608_04474.Defs
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Linear Pipeline Geometry, Optimal-Basis Region, and Local Affine Structure (`arXiv:2608.04474v1`)

This module formalizes Section 4 of Ş. İlker Birbil and Wenhao Chi,
*"Local Violation Certification for Linear Predict-Then-Optimize Pipelines"* (`arXiv:2608.04474v1`):

1. **Consequences of non-degenerate vertex optimality**:
   from `IsNondegenerateVertexOptimal A θ₀ c z₀`, we extract the unique active constraint basis
   `B₀ := activeConstraints A θ₀ z₀` of cardinality `m`, prove `IsUnit (basisMatrix A B₀ _)`,
   identify `z₀ = basicSolution A θ₀ B₀ _`, prove strict non-basic slacks, and construct dual
   multipliers `y₀ : Fin d → ℝ` satisfying `0 ≤ y₀`, `Aᵀ *ᵥ y₀ = -c`, `y₀ i = 0` off `B₀`, and
   strict positivity `0 < y₀ i` for every `i ∈ B₀`.
2. **Local affine structure**: we prove that
   `basisRegion A B b B₀ _` is a closed convex polyhedron containing `x₀` in its topological
   interior, characterize optimality of `basicSolution A θ B₀ _` by `M *ᵥ θ ≤ 0` together with
   uniqueness of optimal solutions on `basisRegion`, deduce `lpOptimalSol A c (B *ᵥ x + b) =
   C₀ *ᵥ x + d₀` (and agreement of any optimal LP selector) on `basisRegion`, and construct a
   globally Borel-measurable piecewise-affine optimal LP selector.
3. **Linear violation examples**: we formalize the
   group-fairness violation set (`fairnessViolationSet`) and minority service-level violation set
   (`serviceLevelViolationSet`) and prove their local reductions on `basisRegion` to a finite
   union of half-spaces and a single half-space, respectively.

## Main declarations

- `activeConstraints`, `IsNondegenerateVertexOptimal.activeConstraints_card_eq`,
  `IsNondegenerateVertexOptimal.isUnit_basisMatrix`,
  `IsNondegenerateVertexOptimal.eq_basicSolution`,
  `IsNondegenerateVertexOptimal.lt_of_notMem_activeConstraints`,
  `IsNondegenerateVertexOptimal.active_basis_unique`,
  `IsNondegenerateVertexOptimal.optimal_basis_unique`,
  `IsNondegenerateVertexOptimal.exists_strict_dual_multipliers`.
- `lpPrimalOptimal_basicSolution_iff_nonbasic_le`, `eq_basicSolution_of_lpPrimalOptimal`,
  `isConvexPolyhedron_basisRegion`, `convex_basisRegion`, `isClosed_basisRegion`,
  `measurableSet_basisRegion`, `IsNondegenerateVertexOptimal.mem_interior_basisRegion`,
  `IsNondegenerateVertexOptimal.lpOptimalSol_eq_affine_on_basisRegion`,
  `IsNondegenerateVertexOptimal.selector_eq_affine_on_basisRegion`, `local_affine_structure`,
  `exists_measurable_lpOptimalSol`, `exists_measurable_lpOptimalSol_of_nondegenerate`,
  `measurableSet_linearViolationSet_of_measurable`.
- `groupBurdenRow`, `overallBurdenRow`, `fairnessViolationSet`,
  `fairnessViolationSet_eq_iUnion_linearViolationSet`,
  `fairnessViolationSet_inter_basisRegion_eq`, `segmentIndicator`, `serviceLevelViolationSet`,
  `serviceLevelViolationSet_inter_basisRegion_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.04474v1`), Section 4:
- , : active basis extraction, invertibility, strict dual
  multipliers, and basis uniqueness.
- : `groupBurdenRow`, `overallBurdenRow`, `fairnessViolationSet`, and its
  reduction on `basisRegion`.
- : `segmentIndicator`, `serviceLevelViolationSet`, and its single-halfspace
  reduction on `basisRegion`.
- , : `local_affine_structure` and piecewise-affine
  measurable LP selection (`exists_measurable_lpOptimalSol_of_nondegenerate`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Topology
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2608_04474

/-! ### 1. Active Constraints, Basis Invertibility, and Strict Dual Multipliers -/

section ActiveBasis

/-- The finset of constraint indices `i : Fin d` active (`(A *ᵥ z) i = θ i`) at `z`. -/
def activeConstraints {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (θ : Fin d → ℝ)
    (z : Fin m → ℝ) : Finset (Fin d) :=
  Finset.univ.filter fun i : Fin d ↦ (A *ᵥ z) i = θ i

lemma activeConstraints_def {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (θ : Fin d → ℝ)
    (z : Fin m → ℝ) :
    activeConstraints A θ z = Finset.univ.filter fun i : Fin d ↦ (A *ᵥ z) i = θ i := by
  rfl

@[simp, grind =]
lemma mem_activeConstraints_iff {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ} {θ : Fin d → ℝ}
    {z : Fin m → ℝ} {i : Fin d} :
    i ∈ activeConstraints A θ z ↔ (A *ᵥ z) i = θ i := by
  simp [activeConstraints]

private lemma basisRows_orderIso_symm {d m : ℕ} {B₀ : Finset (Fin d)} (hcard : B₀.card = m)
    {i : Fin d} (hi : i ∈ B₀) :
    basisRows B₀ hcard ((B₀.orderIsoOfFin hcard).symm ⟨i, hi⟩) = i := by
  rw [basisRows_def, ← Finset.coe_orderIsoOfFin_apply]
  exact congrArg Subtype.val ((B₀.orderIsoOfFin hcard).apply_symm_apply ⟨i, hi⟩)

@[simp, grind =]
lemma basisMatrix_mulVec_apply {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (B₀ : Finset (Fin d))
    (hcard : B₀.card = m) (w : Fin m → ℝ) (k : Fin m) :
    (basisMatrix A B₀ hcard *ᵥ w) k = (A *ᵥ w) (basisRows B₀ hcard k) := by
  simp [basisMatrix_apply, Matrix.mulVec, dotProduct]

/-- If every row in `B₀` is active at `z`, then `A_{B₀} *ᵥ z = θ_{B₀}`. -/
lemma basisMatrix_mulVec_eq_basisRHS_of_subset {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    {θ : Fin d → ℝ} {z : Fin m → ℝ} {B₀ : Finset (Fin d)} (hcard : B₀.card = m)
    (hact : ∀ i ∈ B₀, (A *ᵥ z) i = θ i) :
    basisMatrix A B₀ hcard *ᵥ z = basisRHS θ B₀ hcard := by
  ext k
  rw [basisMatrix_mulVec_apply, basisRHS_apply]
  exact hact _ (basisRows_mem B₀ hcard k)

private lemma isUnit_of_mulVec_eq_zero_imp {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (h : ∀ w : Fin m → ℝ, M *ᵥ w = 0 → w = 0) :
    IsUnit M := by
  refine (Matrix.isUnit_iff_isUnit_det M).mpr (Ne.isUnit fun hdet ↦ ?_)
  obtain ⟨w, hw_ne, hw_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hw_ne (h w hw_mul)

/-- Any vector `z` satisfying all constraints in an invertible basis `B₀` with equality equals
`basicSolution A θ B₀ hcard`. -/
lemma eq_basicSolution_of_active {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ} {θ : Fin d → ℝ}
    {z : Fin m → ℝ} {B₀ : Finset (Fin d)} {hcard : B₀.card = m}
    (hunit : IsUnit (basisMatrix A B₀ hcard)) (hact : ∀ i ∈ B₀, (A *ᵥ z) i = θ i) :
    z = basicSolution A θ B₀ hcard := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmul := basisMatrix_mulVec_eq_basisRHS_of_subset hcard hact
  rw [basicSolution_def, ← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec]

/-- On an invertible basis `B₀`, `basicSolution A θ B₀ hcard` satisfies every constraint in `B₀`
with equality. -/
lemma mulVec_basicSolution_of_mem {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ} {θ : Fin d → ℝ}
    {B₀ : Finset (Fin d)} {hcard : B₀.card = m} (hunit : IsUnit (basisMatrix A B₀ hcard))
    {i : Fin d} (hi : i ∈ B₀) :
    (A *ᵥ basicSolution A θ B₀ hcard) i = θ i := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  let k := (B₀.orderIsoOfFin hcard).symm ⟨i, hi⟩
  have hsub : basisMatrix A B₀ hcard *ᵥ basicSolution A θ B₀ hcard = basisRHS θ B₀ hcard := by
    rw [basicSolution_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hk_eq := congrFun hsub k
  rwa [basisMatrix_mulVec_apply, basisRHS_apply, basisRows_orderIso_symm hcard hi] at hk_eq

/-- For an invertible basis `B₀`, `basicSolution A θ B₀ hcard` is primal feasible for `(A, θ)`
iff `nonbasicConstraintMatrix A B₀ hcard *ᵥ θ ≤ 0`. -/
theorem lpPrimalFeasible_basicSolution_iff {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    {θ : Fin d → ℝ} {B₀ : Finset (Fin d)} {hcard : B₀.card = m}
    (hunit : IsUnit (basisMatrix A B₀ hcard)) :
    lpPrimalFeasible A θ (basicSolution A θ B₀ hcard) ↔
      nonbasicConstraintMatrix A B₀ hcard *ᵥ θ ≤ 0 := by
  rw [lpPrimalFeasible_iff]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · change (nonbasicConstraintMatrix A B₀ hcard *ᵥ θ) i ≤ 0
    rw [nonbasicConstraintMatrix_mulVec_apply, sub_nonpos]
    exact h i.1
  · by_cases hi : i ∈ B₀
    · exact (mulVec_basicSolution_of_mem hunit hi).le
    · have hi' : (nonbasicConstraintMatrix A B₀ hcard *ᵥ θ) ⟨i, hi⟩ ≤ 0 := h ⟨i, hi⟩
      rwa [nonbasicConstraintMatrix_mulVec_apply, sub_nonpos] at hi'

/-- Invertibility of a basis submatrix `basisMatrix A B₀ hcard` implies `A.mulVec` is injective. -/
lemma injective_mulVec_of_isUnit_basisMatrix {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    {B₀ : Finset (Fin d)} {hcard : B₀.card = m} (hunit : IsUnit (basisMatrix A B₀ hcard)) :
    Function.Injective A.mulVec := by
  have hinj : ∀ w : Fin m → ℝ, A *ᵥ w = 0 → w = 0 := fun w hw ↦ by
    have hsub : basisMatrix A B₀ hcard *ᵥ w = 0 := by
      ext k; rw [basisMatrix_mulVec_apply, hw, Pi.zero_apply, Pi.zero_apply]
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    calc w = ((basisMatrix A B₀ hcard)⁻¹ * basisMatrix A B₀ hcard) *ᵥ w := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = (basisMatrix A B₀ hcard)⁻¹ *ᵥ (basisMatrix A B₀ hcard *ᵥ w) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hsub, Matrix.mulVec_zero]
  exact fun w₁ w₂ h12 ↦ sub_eq_zero.mp (hinj (w₁ - w₂) (by rw [Matrix.mulVec_sub, h12, sub_self]))

private lemma zero_of_active_annihilated {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    {θ₀ : Fin d → ℝ} {c z₀ : Fin m → ℝ} (h : IsNondegenerateVertexOptimal A θ₀ c z₀)
    {w : Fin m → ℝ} (hw : ∀ i ∈ activeConstraints A θ₀ z₀, (A *ᵥ w) i = 0) :
    w = 0 := by
  have hpoly : A.matrixPolyhedron θ₀ = A.halfspacePolyhedron θ₀ := by ext z; simp
  have hext := h.2.2.1
  rw [hpoly, Matrix.mem_extremePoints_halfspacePolyhedron_iff] at hext
  exact hext.2 w fun i hi ↦ hw i (mem_activeConstraints_iff.mpr hi)

/-- Under `IsNondegenerateVertexOptimal`, `activeConstraints A θ₀ z₀` has cardinality `m`. -/
theorem IsNondegenerateVertexOptimal.activeConstraints_card_eq {d m : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {θ₀ : Fin d → ℝ} {c z₀ : Fin m → ℝ}
    (h : IsNondegenerateVertexOptimal A θ₀ c z₀) :
    (activeConstraints A θ₀ z₀).card = m := by
  let B₀ := activeConstraints A θ₀ z₀
  let L : (Fin m → ℝ) →ₗ[ℝ] (B₀ → ℝ) :=
    { toFun := fun w i ↦ (A *ᵥ w) i.1
      map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun r u ↦ by ext i; simp [Matrix.mulVec_smul] }
  have hL_inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun w hw ↦ zero_of_active_annihilated h fun i hi ↦ congrFun hw ⟨i, hi⟩
  have hrank : m ≤ B₀.card := by
    simpa [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card] using
      LinearMap.finrank_le_finrank_of_injective hL_inj
  exact le_antisymm h.2.2.2 hrank

/-- Under `IsNondegenerateVertexOptimal`, the active basis matrix `A_{B₀}` is invertible. -/
theorem IsNondegenerateVertexOptimal.isUnit_basisMatrix {d m : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {θ₀ : Fin d → ℝ} {c z₀ : Fin m → ℝ}
    (h : IsNondegenerateVertexOptimal A θ₀ c z₀) :
    IsUnit (basisMatrix A (activeConstraints A θ₀ z₀) h.activeConstraints_card_eq) := by
  refine isUnit_of_mulVec_eq_zero_imp fun w hw ↦ zero_of_active_annihilated h fun i hi ↦ ?_
  let k := ((activeConstraints A θ₀ z₀).orderIsoOfFin h.activeConstraints_card_eq).symm ⟨i, hi⟩
  have hwk := congrFun hw k
  rwa [basisMatrix_mulVec_apply, basisRows_orderIso_symm h.activeConstraints_card_eq hi,
    Pi.zero_apply] at hwk

/-- Under `IsNondegenerateVertexOptimal`, `z₀` equals `basicSolution` on the active basis. -/
theorem IsNondegenerateVertexOptimal.eq_basicSolution {d m : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {θ₀ : Fin d → ℝ} {c z₀ : Fin m → ℝ}
    (h : IsNondegenerateVertexOptimal A θ₀ c z₀) :
    z₀ = basicSolution A θ₀ (activeConstraints A θ₀ z₀) h.activeConstraints_card_eq :=
  eq_basicSolution_of_active h.isUnit_basisMatrix fun _ hi ↦ mem_activeConstraints_iff.mp hi

/-- Under `IsNondegenerateVertexOptimal`, every non-active constraint holds strictly at `z₀`. -/
lemma IsNondegenerateVertexOptimal.lt_of_notMem_activeConstraints {d m : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {θ₀ : Fin d → ℝ} {c z₀ : Fin m → ℝ}
    (h : IsNondegenerateVertexOptimal A θ₀ c z₀) {i : Fin d}
    (hi : i ∉ activeConstraints A θ₀ z₀) :
    (A *ᵥ z₀) i < θ₀ i :=
  lt_of_le_of_ne (lpPrimalFeasible_iff.mp h.1.1 i) (mt mem_activeConstraints_iff.mpr hi)

/-- Under `IsNondegenerateVertexOptimal`, every non-basic inequality `M *ᵥ θ₀` is strictly
negative. -/
lemma IsNondegenerateVertexOptimal.nonbasicConstraintMatrix_mulVec_lt {d m : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {θ₀ : Fin d → ℝ} {c z₀ : Fin m → ℝ}
    (h : IsNondegenerateVertexOptimal A θ₀ c z₀)
    (i : nonbasicIdx (activeConstraints A θ₀ z₀)) :
    (nonbasicConstraintMatrix A (activeConstraints A θ₀ z₀)
      h.activeConstraints_card_eq *ᵥ θ₀) i < 0 := by
  rw [nonbasicConstraintMatrix_mulVec_apply, ← h.eq_basicSolution, sub_neg]
  exact h.lt_of_notMem_activeConstraints i.2

/-- Under `IsNondegenerateVertexOptimal`, `A.mulVec` is injective (`ker A = ⊥`). -/
lemma IsNondegenerateVertexOptimal.injective_mulVec {d m : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {θ₀ : Fin d → ℝ} {c z₀ : Fin m → ℝ}
    (h : IsNondegenerateVertexOptimal A θ₀ c z₀) :
    Function.Injective A.mulVec :=
  injective_mulVec_of_isUnit_basisMatrix h.isUnit_basisMatrix

/-- Uniqueness of the active basis of cardinality `m` at `z₀`. -/
theorem IsNondegenerateVertexOptimal.active_basis_unique {d m : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {θ₀ : Fin d → ℝ} {c z₀ : Fin m → ℝ}
    (h : IsNondegenerateVertexOptimal A θ₀ c z₀) {B₁ : Finset (Fin d)} (hcard₁ : B₁.card = m)
    (hact : ∀ i ∈ B₁, (A *ᵥ z₀) i = θ₀ i) :
    B₁ = activeConstraints A θ₀ z₀ :=
  Finset.eq_of_subset_of_card_le (fun i hi ↦ mem_activeConstraints_iff.mpr (hact i hi))
    (by rw [h.activeConstraints_card_eq, hcard₁])

/-- Uniqueness of an invertible `m`-basis producing an optimal basic solution at `θ₀`. -/
theorem IsNondegenerateVertexOptimal.optimal_basis_unique {d m : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {θ₀ : Fin d → ℝ} {c z₀ : Fin m → ℝ}
    (h : IsNondegenerateVertexOptimal A θ₀ c z₀) {B₁ : Finset (Fin d)} (hcard₁ : B₁.card = m)
    (hunit₁ : IsUnit (basisMatrix A B₁ hcard₁))
    (hopt₁ : lpPrimalOptimal A θ₀ c (basicSolution A θ₀ B₁ hcard₁)) :
    B₁ = activeConstraints A θ₀ z₀ :=
  h.active_basis_unique hcard₁ fun _ hi ↦
    (h.2.1 _ hopt₁) ▸ mulVec_basicSolution_of_mem hunit₁ hi

private lemma exists_pos_forall_mul_abs_le {d : ℕ} (s : Finset (Fin d)) {u : Fin d → ℝ}
    (hu : ∀ i ∈ s, 0 < u i) (g : Fin d → ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ i ∈ s, t * |g i| ≤ u i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | insert i s _ ih =>
    have hui : 0 < u i := hu i (Finset.mem_insert_self i s)
    obtain ⟨t, ht_pos, ht⟩ := ih fun j hj ↦ hu j (Finset.mem_insert_of_mem hj)
    by_cases hgi : g i = 0
    · exact ⟨t, ht_pos, (Finset.forall_mem_insert _ _ _).mpr ⟨by simp [hgi, hui.le], ht⟩⟩
    · have hgi_pos : 0 < |g i| := abs_pos.mpr hgi
      refine ⟨min t (u i / |g i|), lt_min ht_pos (div_pos hui hgi_pos),
        (Finset.forall_mem_insert _ _ _).mpr ⟨?_, fun j hj ↦ ?_⟩⟩
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)).trans_eq
          (div_mul_cancel₀ (u i) hgi_pos.ne')
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans (ht j hj)

private lemma dualFeasible_neg_iff {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ} {c : Fin m → ℝ}
    {y : Fin d → ℝ} :
    LinearProgramming.IsUnrestrictedIneqDualFeasible (-A) c y ↔
      Aᵀ *ᵥ y = -c ∧ ∀ i, 0 ≤ y i := by
  rw [LinearProgramming.isUnrestrictedIneqDualFeasible_iff, Matrix.transpose_neg,
    Matrix.neg_mulVec, neg_eq_iff_eq_neg]

private lemma cs_neg_iff {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ} {θ : Fin d → ℝ}
    {z : Fin m → ℝ} {y : Fin d → ℝ} :
    (∀ i, (((-A) *ᵥ z) i - (-θ i)) * y i = 0) ↔ ∀ i, (θ i - (A *ᵥ z) i) * y i = 0 :=
  forall_congr' fun i ↦ by
    simp only [Matrix.neg_mulVec, Pi.neg_apply]
    rw [show -(A *ᵥ z) i - -θ i = θ i - (A *ᵥ z) i by ring]

/-- Under `IsNondegenerateVertexOptimal`, there exist dual multipliers `y₀ : Fin d → ℝ` satisfying
`0 ≤ y₀`, `Aᵀ *ᵥ y₀ = -c`, `y₀ i = 0` for `i ∉ B₀`, and strictly positive `0 < y₀ i` for every
`i ∈ B₀`. -/
theorem IsNondegenerateVertexOptimal.exists_strict_dual_multipliers {d m : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {θ₀ : Fin d → ℝ} {c z₀ : Fin m → ℝ}
    (h : IsNondegenerateVertexOptimal A θ₀ c z₀) :
    ∃ y₀ : Fin d → ℝ,
      (∀ i, 0 ≤ y₀ i) ∧ Aᵀ *ᵥ y₀ = -c ∧
      (∀ i ∉ activeConstraints A θ₀ z₀, y₀ i = 0) ∧
      (∀ i ∈ activeConstraints A θ₀ z₀, 0 < y₀ i) := by
  let B₀ := activeConstraints A θ₀ z₀
  have hopt : LinearProgramming.IsUnrestrictedIneqPrimalOptimal (-A) (-θ₀) c z₀ :=
    (lpPrimalOptimal_def A θ₀ c z₀) ▸ h.1
  obtain ⟨y₀, hy₀_dual, hy₀_eq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqDualFeasible_of_isUnrestrictedIneqPrimalOptimal hopt
  have hy₀' := dualFeasible_neg_iff.mp hy₀_dual
  have hcs := cs_neg_iff.mp <|
    (LinearProgramming.unrestrictedIneq_complementary_slackness_iff
      hopt.isUnrestrictedIneqPrimalFeasible hy₀_dual).mp hy₀_eq.symm
  have hnonbasic : ∀ i ∉ B₀, y₀ i = 0 := fun i hi ↦
    (mul_eq_zero.mp (hcs i)).resolve_left
      (sub_ne_zero.mpr (h.lt_of_notMem_activeConstraints hi).ne')
  refine ⟨y₀, hy₀'.2, hy₀'.1, hnonbasic, fun i₀ hi₀ ↦ ?_⟩
  by_contra hle
  have hy₀_i0 : y₀ i₀ = 0 := le_antisymm (not_lt.mp hle) (hy₀'.2 i₀)
  let M₀ := basisMatrix A B₀ h.activeConstraints_card_eq
  have hdet : IsUnit M₀.det := (Matrix.isUnit_iff_isUnit_det M₀).mp h.isUnit_basisMatrix
  let k₀ := (B₀.orderIsoOfFin h.activeConstraints_card_eq).symm ⟨i₀, hi₀⟩
  let v : Fin m → ℝ := -(M₀⁻¹ *ᵥ Pi.single k₀ 1)
  have hMv : M₀ *ᵥ v = -Pi.single k₀ 1 := by
    dsimp only [v]
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hAv_mem {i : Fin d} (hi : i ∈ B₀) : (A *ᵥ v) i =
      if (B₀.orderIsoOfFin h.activeConstraints_card_eq).symm ⟨i, hi⟩ = k₀ then -1 else 0 := by
    let k := (B₀.orderIsoOfFin h.activeConstraints_card_eq).symm ⟨i, hi⟩
    have heq := congrFun hMv k
    rw [basisMatrix_mulVec_apply, basisRows_orderIso_symm h.activeConstraints_card_eq hi,
      Pi.neg_apply, Pi.single_apply] at heq
    rw [heq]
    split_ifs <;> norm_num
  have hAv_i0 : (A *ᵥ v) i₀ = -1 := by simpa [k₀] using hAv_mem hi₀
  obtain ⟨t, ht_pos, ht⟩ := exists_pos_forall_mul_abs_le (Finset.univ.filter fun i ↦ i ∉ B₀)
    (fun i hi ↦ sub_pos.mpr (h.lt_of_notMem_activeConstraints (Finset.mem_filter.mp hi).2))
    (A *ᵥ v)
  have hz₁_feas : lpPrimalFeasible A θ₀ (z₀ + t • v) := by
    rw [lpPrimalFeasible_iff]
    intro i
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ B₀
    · have hact : (A *ᵥ z₀) i = θ₀ i := mem_activeConstraints_iff.mp hi
      have hle0 : (A *ᵥ v) i ≤ 0 := by rw [hAv_mem hi]; split_ifs <;> norm_num
      linarith [mul_nonpos_of_nonneg_of_nonpos ht_pos.le hle0]
    · have hi_le := ht i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      have := (mul_le_mul_of_nonneg_left (le_abs_self ((A *ᵥ v) i)) ht_pos.le).trans hi_le
      linarith
  have hcv : c ⬝ᵥ v = 0 := by
    have hdot : c ⬝ᵥ v = -(y₀ ⬝ᵥ (A *ᵥ v)) := by
      rw [← neg_neg c, ← hy₀'.1, neg_dotProduct, Matrix.mulVec_transpose,
        ← Matrix.dotProduct_mulVec]
    rw [hdot, dotProduct, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i ∈ B₀
    · rw [hAv_mem hi]
      split_ifs with hk
      · have hii : i = i₀ := by
          rw [← basisRows_orderIso_symm h.activeConstraints_card_eq hi,
            ← basisRows_orderIso_symm h.activeConstraints_card_eq hi₀, hk]
        simp [hii, hy₀_i0]
      · simp
    · simp [hnonbasic i hi]
  have hz₁_opt : lpPrimalOptimal A θ₀ c (z₀ + t • v) := by
    rw [lpPrimalOptimal_iff]
    refine ⟨hz₁_feas, fun z' hz' ↦ ?_⟩
    rw [dotProduct_add, dotProduct_smul, hcv, smul_eq_mul, mul_zero, add_zero]
    exact h.1.2 z' hz'
  have hv0 : v = 0 :=
    (smul_eq_zero.mp (add_eq_left.mp (h.2.1 _ hz₁_opt))).resolve_left ht_pos.ne'
  have hcontr : (A *ᵥ v) i₀ = 0 := by simp [hv0]
  linarith

end ActiveBasis

/-! ### 2. Basis Region Polyhedron and Local Affine Structure -/

section LocalAffine

private def dualVecOfBasis {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (c : Fin m → ℝ)
    (B₀ : Finset (Fin d)) (hcard : B₀.card = m) : Fin d → ℝ :=
  fun i ↦ if hi : i ∈ B₀ then
    ((basisMatrix A B₀ hcard)⁻¹ᵀ *ᵥ (-c)) ((B₀.orderIsoOfFin hcard).symm ⟨i, hi⟩)
  else 0

private lemma transpose_mulVec_dualVecOfBasis {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    {c : Fin m → ℝ} {B₀ : Finset (Fin d)} {hcard : B₀.card = m}
    (hunit : IsUnit (basisMatrix A B₀ hcard)) :
    Aᵀ *ᵥ dualVecOfBasis A c B₀ hcard = -c := by
  have hdet := Matrix.isUnit_det_transpose _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  ext j
  have hsum : (∑ i : Fin d, Aᵀ j i * dualVecOfBasis A c B₀ hcard i) =
      ∑ k : Fin m, (basisMatrix A B₀ hcard)ᵀ j k *
        ((basisMatrix A B₀ hcard)⁻¹ᵀ *ᵥ (-c)) k := by
    calc ∑ i : Fin d, Aᵀ j i * dualVecOfBasis A c B₀ hcard i
          = ∑ i ∈ B₀, Aᵀ j i * dualVecOfBasis A c B₀ hcard i :=
            (Finset.sum_subset (Finset.subset_univ B₀) fun i _ hi ↦ by
              simp [dualVecOfBasis, hi]).symm
      _ = ∑ i : B₀, Aᵀ j i.1 * dualVecOfBasis A c B₀ hcard i.1 :=
            (Finset.sum_attach B₀ _).symm
      _ = ∑ k : Fin m, (basisMatrix A B₀ hcard)ᵀ j k *
            ((basisMatrix A B₀ hcard)⁻¹ᵀ *ᵥ (-c)) k := by
            refine (Fintype.sum_equiv (B₀.orderIsoOfFin hcard).toEquiv _ _ fun k ↦ ?_).symm
            have hmem : (B₀.orderIsoOfFin hcard k).1 ∈ B₀ := (B₀.orderIsoOfFin hcard k).2
            have hsymm : (B₀.orderIsoOfFin hcard).symm ⟨(B₀.orderIsoOfFin hcard k).1, hmem⟩ = k :=
              (B₀.orderIsoOfFin hcard).symm_apply_apply k
            simp only [RelIso.coe_fn_toEquiv, dualVecOfBasis, dite_eq_left hmem, hsymm,
              Matrix.transpose_apply, basisMatrix_apply, basisRows_def]
            simp only [Finset.coe_orderIsoOfFin_apply]
  change (∑ i : Fin d, Aᵀ j i * dualVecOfBasis A c B₀ hcard i) = (-c) j
  rw [hsum]
  change ((basisMatrix A B₀ hcard)ᵀ *ᵥ ((basisMatrix A B₀ hcard)⁻¹ᵀ *ᵥ (-c))) j = (-c) j
  rw [Matrix.transpose_nonsing_inv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

private lemma lpPrimalOptimal_basicSolution_of_dual {d m : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {θ : Fin d → ℝ} {c : Fin m → ℝ} {B₀ : Finset (Fin d)}
    {hcard : B₀.card = m} (hunit : IsUnit (basisMatrix A B₀ hcard))
    {y₀ : Fin d → ℝ} (hy₀_nonneg : ∀ i, 0 ≤ y₀ i) (hy₀_dual : Aᵀ *ᵥ y₀ = -c)
    (hy₀_nonbasic : ∀ i ∉ B₀, y₀ i = 0)
    (hfeas : nonbasicConstraintMatrix A B₀ hcard *ᵥ θ ≤ 0) :
    lpPrimalOptimal A θ c (basicSolution A θ B₀ hcard) := by
  have hp : LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-A) (-θ)
      (basicSolution A θ B₀ hcard) :=
    (lpPrimalFeasible_def A θ _).mp ((lpPrimalFeasible_basicSolution_iff hunit).mpr hfeas)
  have hd : LinearProgramming.IsUnrestrictedIneqDualFeasible (-A) c y₀ :=
    dualFeasible_neg_iff.mpr ⟨hy₀_dual, hy₀_nonneg⟩
  have hcs : ∀ i, (((-A) *ᵥ basicSolution A θ B₀ hcard) i - (-θ i)) * y₀ i = 0 :=
    cs_neg_iff.mpr fun i ↦ by
      by_cases hi : i ∈ B₀
      · rw [mulVec_basicSolution_of_mem hunit hi, sub_self, zero_mul]
      · rw [hy₀_nonbasic i hi, mul_zero]
  rw [lpPrimalOptimal_def]
  exact LinearProgramming.isUnrestrictedIneqPrimalOptimal_of_complementary_slackness hp hd hcs

/-- Under a dual-feasible basis `B₀` (`A_{B₀}` invertible and `(A_{B₀}⁻¹)ᵀ (-c) ≥ 0`),
`basicSolution A θ B₀ hcard` is optimal at `θ` iff
`nonbasicConstraintMatrix A B₀ hcard *ᵥ θ ≤ 0`. -/
theorem lpPrimalOptimal_basicSolution_iff_nonbasic_le {d m : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {θ : Fin d → ℝ} {c : Fin m → ℝ} {B₀ : Finset (Fin d)}
    {hcard : B₀.card = m} (hunit : IsUnit (basisMatrix A B₀ hcard))
    (hdual : ∀ k : Fin m, 0 ≤ ((basisMatrix A B₀ hcard)⁻¹ᵀ *ᵥ (-c)) k) :
    nonbasicConstraintMatrix A B₀ hcard *ᵥ θ ≤ 0 ↔
      lpPrimalOptimal A θ c (basicSolution A θ B₀ hcard) := by
  refine ⟨fun hle ↦ lpPrimalOptimal_basicSolution_of_dual hunit (fun i ↦ ?_)
    (transpose_mulVec_dualVecOfBasis hunit) (fun i hi ↦ by simp [dualVecOfBasis, hi]) hle,
    fun hopt ↦ (lpPrimalFeasible_basicSolution_iff hunit).mp hopt.1⟩
  by_cases hi : i ∈ B₀
  · simp only [dualVecOfBasis, dite_true, hi]; exact hdual _
  · simp [dualVecOfBasis, hi]

/-- If `y₀` satisfies dual feasibility with strict positivity `0 < y₀ i` on an invertible basis
`B₀` (and `y₀ i = 0` off `B₀`), then whenever `nonbasicConstraintMatrix A B₀ hcard *ᵥ θ ≤ 0`,
`basicSolution A θ B₀ hcard` is the unique optimal solution. -/
theorem eq_basicSolution_of_lpPrimalOptimal {d m : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {θ : Fin d → ℝ} {c z' : Fin m → ℝ} {B₀ : Finset (Fin d)}
    {hcard : B₀.card = m} (hunit : IsUnit (basisMatrix A B₀ hcard))
    {y₀ : Fin d → ℝ} (hy₀_nonneg : ∀ i, 0 ≤ y₀ i) (hy₀_dual : Aᵀ *ᵥ y₀ = -c)
    (hy₀_nonbasic : ∀ i ∉ B₀, y₀ i = 0) (hy₀_pos : ∀ i ∈ B₀, 0 < y₀ i)
    (hfeas : nonbasicConstraintMatrix A B₀ hcard *ᵥ θ ≤ 0) (hz' : lpPrimalOptimal A θ c z') :
    z' = basicSolution A θ B₀ hcard := by
  have hz := lpPrimalOptimal_basicSolution_of_dual hunit hy₀_nonneg hy₀_dual hy₀_nonbasic hfeas
  have hp : LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-A) (-θ)
      (basicSolution A θ B₀ hcard) := (lpPrimalFeasible_def A θ _).mp hz.1
  have hp' : LinearProgramming.IsUnrestrictedIneqPrimalFeasible (-A) (-θ) z' :=
    (lpPrimalFeasible_def A θ z').mp hz'.1
  have hd : LinearProgramming.IsUnrestrictedIneqDualFeasible (-A) c y₀ :=
    dualFeasible_neg_iff.mpr ⟨hy₀_dual, hy₀_nonneg⟩
  have hcs_z : ∀ i, (((-A) *ᵥ basicSolution A θ B₀ hcard) i - (-θ i)) * y₀ i = 0 :=
    cs_neg_iff.mpr fun i ↦ by
      by_cases hi : i ∈ B₀
      · rw [mulVec_basicSolution_of_mem hunit hi, sub_self, zero_mul]
      · rw [hy₀_nonbasic i hi, mul_zero]
  have heq_z' : c ⬝ᵥ z' = (-θ) ⬝ᵥ y₀ :=
    (le_antisymm (hz'.2 _ hz.1) (hz.2 _ hz'.1)).trans
      ((LinearProgramming.unrestrictedIneq_complementary_slackness_iff hp hd).mpr hcs_z)
  have hcs_z' : ∀ i, (θ i - (A *ᵥ z') i) * y₀ i = 0 := cs_neg_iff.mp <|
    (LinearProgramming.unrestrictedIneq_complementary_slackness_iff hp' hd).mp heq_z'
  refine eq_basicSolution_of_active hunit fun i hi ↦ ?_
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (hcs_z' i)).resolve_right (hy₀_pos i hi).ne')).symm

/-- Membership in `basisRegion A B b B₀ hcard` is equivalent to
`nonbasicConstraintMatrix A B₀ hcard *ᵥ affinePredictor B b x ≤ 0`. -/
lemma mem_basisRegion_iff_nonbasic_mulVec_le {d m p : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ} {B₀ : Finset (Fin d)} {hcard : B₀.card = m}
    {x : EuclideanSpace ℝ (Fin p)} :
    x ∈ basisRegion A B b B₀ hcard ↔
      nonbasicConstraintMatrix A B₀ hcard *ᵥ affinePredictor B b x ≤ 0 := by
  rw [mem_basisRegion_iff, affinePredictor_def, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  refine forall_congr' fun i ↦ ?_
  change ((nonbasicConstraintMatrix A B₀ hcard * B) *ᵥ x.ofLp) i ≤
      (-(nonbasicConstraintMatrix A B₀ hcard *ᵥ b)) i ↔
    ((nonbasicConstraintMatrix A B₀ hcard * B) *ᵥ x.ofLp) i +
      (nonbasicConstraintMatrix A B₀ hcard *ᵥ b) i ≤ 0
  exact le_neg_iff_add_nonpos_right

/-- The optimal-basis region `basisRegion A B b B₀ hcard` is a convex polyhedron. -/
theorem isConvexPolyhedron_basisRegion {d m p : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin p) ℝ) (b : Fin d → ℝ) (B₀ : Finset (Fin d)) (hcard : B₀.card = m) :
    TauCeti.IsConvexPolyhedron (basisRegion A B b B₀ hcard) := by
  let M := nonbasicConstraintMatrix A B₀ hcard
  let n : nonbasicIdx B₀ → EuclideanSpace ℝ (Fin p) := fun i ↦ WithLp.toLp 2 ((M * B) i)
  let h : nonbasicIdx B₀ → ℝ := fun i ↦ (-(M *ᵥ b)) i
  let g : nonbasicIdx B₀ → (EuclideanSpace ℝ (Fin p) →ᴬ[ℝ] ℝ) := fun i ↦
    (innerSL ℝ (n i)).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ (h i)
  have heq : basisRegion A B b B₀ hcard = {x | ∀ i, g i x ≤ 0} := by
    ext x
    rw [mem_basisRegion_iff]
    refine forall_congr' fun i ↦ ?_
    have hdot : ⟪n i, x⟫ = ((M * B) *ᵥ x.ofLp) i := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, n, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    change ((M * B) *ᵥ x.ofLp) i ≤ h i ↔ ⟪n i, x⟫ - h i ≤ 0
    rw [hdot, sub_nonpos]
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- The optimal-basis region `basisRegion A B b B₀ hcard` is convex. -/
theorem convex_basisRegion {d m p : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin p) ℝ) (b : Fin d → ℝ) (B₀ : Finset (Fin d)) (hcard : B₀.card = m) :
    Convex ℝ (basisRegion A B b B₀ hcard) :=
  (isConvexPolyhedron_basisRegion A B b B₀ hcard).convex

/-- The optimal-basis region `basisRegion A B b B₀ hcard` is topologically closed. -/
theorem isClosed_basisRegion {d m p : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin p) ℝ) (b : Fin d → ℝ) (B₀ : Finset (Fin d)) (hcard : B₀.card = m) :
    IsClosed (basisRegion A B b B₀ hcard) :=
  (isConvexPolyhedron_basisRegion A B b B₀ hcard).isClosed

/-- The optimal-basis region `basisRegion A B b B₀ hcard` is Borel measurable. -/
lemma measurableSet_basisRegion {d m p : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin d) (Fin p) ℝ) (b : Fin d → ℝ) (B₀ : Finset (Fin d)) (hcard : B₀.card = m) :
    MeasurableSet (basisRegion A B b B₀ hcard) :=
  (isClosed_basisRegion A B b B₀ hcard).measurableSet

/-- Under non-degenerate vertex optimality at `x₀`, `x₀` lies in the topological interior of
`basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀) _` (Step 2 of
`lem:local-affine`). -/
theorem IsNondegenerateVertexOptimal.mem_interior_basisRegion {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀) :
    x₀ ∈ interior (basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq) := by
  let B₀ := activeConstraints A (affinePredictor B b x₀) z₀
  let M := nonbasicConstraintMatrix A B₀ h.activeConstraints_card_eq
  let U : Set (EuclideanSpace ℝ (Fin p)) :=
    ⋂ i : nonbasicIdx B₀, {x | ((M * B) *ᵥ x.ofLp) i < (-(M *ᵥ b)) i}
  have hU_open : IsOpen U := by
    refine isOpen_iInter_of_finite fun i ↦ isOpen_lt ?_ continuous_const
    change Continuous fun x : EuclideanSpace ℝ (Fin p) ↦ ∑ j : Fin p, (M * B) i j * x.ofLp j
    fun_prop
  have hU_sub : U ⊆ basisRegion A B b B₀ h.activeConstraints_card_eq := fun x hx i ↦
    ((mem_iInter.mp hx) i).le
  have hmul : M *ᵥ affinePredictor B b x₀ = (M * B) *ᵥ x₀.ofLp + M *ᵥ b := by
    rw [affinePredictor_def, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  have hx₀_U : x₀ ∈ U := by
    rw [mem_iInter]
    intro i
    have hlt := congrFun hmul i ▸ h.nonbasicConstraintMatrix_mulVec_lt i
    change ((M * B) *ᵥ x₀.ofLp) i < (-(M *ᵥ b)) i
    simp only [Pi.add_apply, Pi.neg_apply] at hlt ⊢
    linarith
  exact mem_interior.mpr ⟨U, hU_sub, hU_open, hx₀_U⟩

/-- Under non-degenerate vertex optimality at `x₀`, `x₀` belongs to `basisRegion`. -/
lemma IsNondegenerateVertexOptimal.mem_basisRegion {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀) :
    x₀ ∈ basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq :=
  interior_subset h.mem_interior_basisRegion

/-- On `basisRegion A B b B₀ _`, the affine vector `C₀ *ᵥ x.ofLp + d₀` is optimal for the LP
at `affinePredictor B b x` (Step 3 of `lem:local-affine`). -/
theorem IsNondegenerateVertexOptimal.lpPrimalOptimal_affine_on_basisRegion {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀)
    {x : EuclideanSpace ℝ (Fin p)}
    (hx : x ∈ basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq) :
    lpPrimalOptimal A (affinePredictor B b x) c
      (affineCoeffMatrix A B (activeConstraints A (affinePredictor B b x₀) z₀)
        h.activeConstraints_card_eq *ᵥ x.ofLp +
        affineOffsetVec A b (activeConstraints A (affinePredictor B b x₀) z₀)
          h.activeConstraints_card_eq) := by
  obtain ⟨y₀, hy₀_nonneg, hy₀_dual, hy₀_nonbasic, _⟩ := h.exists_strict_dual_multipliers
  rw [← basicSolution_affinePredictor_eq]
  exact lpPrimalOptimal_basicSolution_of_dual h.isUnit_basisMatrix hy₀_nonneg hy₀_dual
    hy₀_nonbasic (mem_basisRegion_iff_nonbasic_mulVec_le.mp hx)

/-- On `basisRegion`, `C₀ *ᵥ x.ofLp + d₀` is the unique optimal LP solution at
`affinePredictor B b x`. -/
theorem IsNondegenerateVertexOptimal.unique_optimal_on_basisRegion {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀)
    {x : EuclideanSpace ℝ (Fin p)}
    (hx : x ∈ basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq)
    {z' : Fin m → ℝ} (hz' : lpPrimalOptimal A (affinePredictor B b x) c z') :
    z' = affineCoeffMatrix A B (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq *ᵥ x.ofLp +
      affineOffsetVec A b (activeConstraints A (affinePredictor B b x₀) z₀)
        h.activeConstraints_card_eq := by
  obtain ⟨y₀, hy₀_nonneg, hy₀_dual, hy₀_nonbasic, hy₀_pos⟩ := h.exists_strict_dual_multipliers
  rw [← basicSolution_affinePredictor_eq]
  exact eq_basicSolution_of_lpPrimalOptimal h.isUnit_basisMatrix hy₀_nonneg hy₀_dual
    hy₀_nonbasic hy₀_pos (mem_basisRegion_iff_nonbasic_mulVec_le.mp hx) hz'

/-- On `basisRegion`, `lpOptimalSol A c (affinePredictor B b x) = C₀ *ᵥ x.ofLp + d₀`. -/
theorem IsNondegenerateVertexOptimal.lpOptimalSol_eq_affine_on_basisRegion {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀)
    {x : EuclideanSpace ℝ (Fin p)}
    (hx : x ∈ basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq) :
    lpOptimalSol A c (affinePredictor B b x) =
      affineCoeffMatrix A B (activeConstraints A (affinePredictor B b x₀) z₀)
        h.activeConstraints_card_eq *ᵥ x.ofLp +
      affineOffsetVec A b (activeConstraints A (affinePredictor B b x₀) z₀)
        h.activeConstraints_card_eq :=
  lpOptimalSol_eq_of_unique (h.lpPrimalOptimal_affine_on_basisRegion hx)
    fun _ hz' ↦ h.unique_optimal_on_basisRegion hx hz'

/-- Any optimal LP selector `z` on `basisRegion` coincides with `C₀ *ᵥ x.ofLp + d₀` throughout
`basisRegion`. -/
theorem IsNondegenerateVertexOptimal.selector_eq_affine_on_basisRegion {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀)
    {z : EuclideanSpace ℝ (Fin p) → Fin m → ℝ}
    (hz : ∀ x ∈ basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq, lpPrimalOptimal A (affinePredictor B b x) c (z x))
    {x : EuclideanSpace ℝ (Fin p)}
    (hx : x ∈ basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq) :
    z x = affineCoeffMatrix A B (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq *ᵥ x.ofLp +
      affineOffsetVec A b (activeConstraints A (affinePredictor B b x₀) z₀)
        h.activeConstraints_card_eq :=
  h.unique_optimal_on_basisRegion hx (hz x hx)

/-- On `basisRegion`, a linear violation set for any optimal selector `z` reduces to the
half-space intersection `{x ∈ X₀ | b₀ ≤ ⟪a, x⟫}`. -/
theorem IsNondegenerateVertexOptimal.linearViolationSet_inter_basisRegion_eq {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀)
    (w : Fin m → ℝ) (γ : ℝ) {z : EuclideanSpace ℝ (Fin p) → Fin m → ℝ}
    (hz : ∀ x ∈ basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq, lpPrimalOptimal A (affinePredictor B b x) c (z x)) :
    linearViolationSet w γ z ∩
        basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
          h.activeConstraints_card_eq =
      {x ∈ basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
        h.activeConstraints_card_eq |
          violationHalfspaceOffset w (affineOffsetVec A b
            (activeConstraints A (affinePredictor B b x₀) z₀)
            h.activeConstraints_card_eq) γ ≤
          ⟪violationHalfspaceNormal (affineCoeffMatrix A B
            (activeConstraints A (affinePredictor B b x₀) z₀)
            h.activeConstraints_card_eq) w, x⟫} := by
  ext x
  simp only [mem_inter_iff, mem_linearViolationSet_iff, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨hx1, hx2⟩
  · refine ⟨hx2, ?_⟩
    rw [h.selector_eq_affine_on_basisRegion hz hx2] at hx1
    have hm := linear_violation_margin_eq_inner_sub
      (affineCoeffMatrix A B _ h.activeConstraints_card_eq)
      (affineOffsetVec A b _ h.activeConstraints_card_eq) w γ x
    linarith
  · refine ⟨?_, hx1⟩
    rw [h.selector_eq_affine_on_basisRegion hz hx1]
    have hm := linear_violation_margin_eq_inner_sub
      (affineCoeffMatrix A B _ h.activeConstraints_card_eq)
      (affineOffsetVec A b _ h.activeConstraints_card_eq) w γ x
    linarith

/-- **Local affine structure** (`lem:local-affine`): under non-degenerate vertex optimality at
`x₀`, the active basis region `X₀` is a convex polyhedron containing `x₀` in its interior, on
which `lpOptimalSol A c ∘ affinePredictor B b` is the unique optimal LP solution and equals the
affine map `C₀ *ᵥ x.ofLp + d₀`. -/
theorem local_affine_structure {d m p : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ} {c z₀ : Fin m → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀) :
    let B₀ := activeConstraints A (affinePredictor B b x₀) z₀
    let X₀ := basisRegion A B b B₀ h.activeConstraints_card_eq
    let C₀ := affineCoeffMatrix A B B₀ h.activeConstraints_card_eq
    let d₀ := affineOffsetVec A b B₀ h.activeConstraints_card_eq
    TauCeti.IsConvexPolyhedron X₀ ∧
      x₀ ∈ interior X₀ ∧
      ∀ x ∈ X₀,
        lpPrimalOptimal A (affinePredictor B b x) c (C₀ *ᵥ x.ofLp + d₀) ∧
        (∀ z', lpPrimalOptimal A (affinePredictor B b x) c z' → z' = C₀ *ᵥ x.ofLp + d₀) ∧
        lpOptimalSol A c (affinePredictor B b x) = C₀ *ᵥ x.ofLp + d₀ :=
  ⟨isConvexPolyhedron_basisRegion _ _ _ _ _, h.mem_interior_basisRegion, fun _ hx ↦
    ⟨h.lpPrimalOptimal_affine_on_basisRegion hx,
      fun _ hz' ↦ h.unique_optimal_on_basisRegion hx hz',
      h.lpOptimalSol_eq_affine_on_basisRegion hx⟩⟩

end LocalAffine

/-! ### 3. Measurable Piecewise-Affine Optimal LP Selector -/

section MeasurableSelector

/-- The linear violation set of any Borel-measurable map `z` is Borel measurable. -/
lemma measurableSet_linearViolationSet_of_measurable {p m : ℕ} (w : Fin m → ℝ) (γ : ℝ)
    {z : EuclideanSpace ℝ (Fin p) → Fin m → ℝ} (hz : Measurable z) :
    MeasurableSet (linearViolationSet w γ z) := by
  have heq : linearViolationSet w γ z = {x | γ ≤ ∑ i : Fin m, w i * z x i} := by
    ext x; simp [linearViolationSet_def, dotProduct]
  rw [heq]
  exact measurableSet_le measurable_const <|
    Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul ((measurable_pi_iff.mp hz) i)

private def kerActive {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (θ : Fin d → ℝ)
    (z : Fin m → ℝ) : Submodule ℝ (Fin m → ℝ) where
  carrier := {w | ∀ i ∈ activeConstraints A θ z, (A *ᵥ w) i = 0}
  zero_mem' := fun i _ ↦ by simp
  add_mem' := fun hu hv i hi ↦ by rw [Matrix.mulVec_add, Pi.add_apply, hu i hi, hv i hi, add_zero]
  smul_mem' := fun r u hu i hi ↦ by
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hu i hi, mul_zero]

private lemma mem_kerActive_iff {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ} {θ : Fin d → ℝ}
    {z w : Fin m → ℝ} :
    w ∈ kerActive A θ z ↔ ∀ i ∈ activeConstraints A θ z, (A *ᵥ w) i = 0 := by
  rfl

private lemma dotProduct_nonneg_of_active_nonpos {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    {θ : Fin d → ℝ} {c z w : Fin m → ℝ} (hz : lpPrimalOptimal A θ c z)
    (hw : ∀ i ∈ activeConstraints A θ z, (A *ᵥ w) i ≤ 0) :
    0 ≤ c ⬝ᵥ w := by
  let nonact := Finset.univ.filter fun i : Fin d ↦ i ∉ activeConstraints A θ z
  obtain ⟨t, ht_pos, ht⟩ := exists_pos_forall_mul_abs_le nonact
    (fun i hi ↦ sub_pos.mpr (lt_of_le_of_ne (lpPrimalFeasible_iff.mp hz.1 i)
      (mt mem_activeConstraints_iff.mpr (Finset.mem_filter.mp hi).2))) (A *ᵥ w)
  have hfeas : lpPrimalFeasible A θ (z + t • w) := by
    rw [lpPrimalFeasible_iff]
    intro i
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ activeConstraints A θ z
    · have hact : (A *ᵥ z) i = θ i := mem_activeConstraints_iff.mp hi
      linarith [mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hw i hi)]
    · have hle := ht i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      have h1 : t * (A *ᵥ w) i ≤ t * |(A *ᵥ w) i| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) ht_pos.le
      linarith
  have hopt := hz.2 _ hfeas
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, le_add_iff_nonneg_right] at hopt
  exact (mul_nonneg_iff_of_pos_left ht_pos).mp hopt

private lemma dotProduct_eq_zero_of_mem_kerActive {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    {θ : Fin d → ℝ} {c z w : Fin m → ℝ} (hz : lpPrimalOptimal A θ c z)
    (hw : w ∈ kerActive A θ z) :
    c ⬝ᵥ w = 0 := by
  have h1 := dotProduct_nonneg_of_active_nonpos hz fun i hi ↦ (mem_kerActive_iff.mp hw i hi).le
  have h2 := dotProduct_nonneg_of_active_nonpos hz fun i hi ↦ by
    rw [Matrix.mulVec_neg, Pi.neg_apply, mem_kerActive_iff.mp hw i hi, neg_zero]
  rw [dotProduct_neg, neg_nonneg] at h2
  exact le_antisymm h2 h1

private lemma exists_extreme_optimal_aux {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    {θ : Fin d → ℝ} {c : Fin m → ℝ} (hInj : Function.Injective A.mulVec) :
    ∀ (k : ℕ) (z : Fin m → ℝ), Module.finrank ℝ (kerActive A θ z) = k →
      lpPrimalOptimal A θ c z →
      ∃ z', lpPrimalOptimal A θ c z' ∧ kerActive A θ z' = ⊥ := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro z hk_eq hz_opt
    by_cases hbot : kerActive A θ z = ⊥
    · exact ⟨z, hz_opt, hbot⟩
    · obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hcw₀ : c ⬝ᵥ w₀ = 0 := dotProduct_eq_zero_of_mem_kerActive hz_opt hw₀_mem
      have hAw₀_ne : A *ᵥ w₀ ≠ 0 := fun h0 ↦ hw₀_ne (hInj (h0.trans (Matrix.mulVec_zero A).symm))
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, (A *ᵥ w₀) i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hAw₀_ne (funext hall)
      have hdir : ∃ w : Fin m → ℝ, w ∈ kerActive A θ z ∧ c ⬝ᵥ w = 0 ∧ 0 < (A *ᵥ w) i₀ := by
        rcases lt_or_gt_of_ne hi₀ with hlt | hgt
        · exact ⟨-w₀, (kerActive A θ z).neg_mem hw₀_mem, by rw [dotProduct_neg, hcw₀, neg_zero],
            by rw [Matrix.mulVec_neg, Pi.neg_apply, neg_pos]; exact hlt⟩
        · exact ⟨w₀, hw₀_mem, hcw₀, hgt⟩
      obtain ⟨w, hw_mem, hcw, hwi0⟩ := hdir
      let T := Finset.univ.filter fun i : Fin d ↦ 0 < (A *ᵥ w) i
      obtain ⟨i_star, hi_star, hmin⟩ :=
        Finset.exists_min_image T (fun i ↦ (θ i - (A *ᵥ z) i) / (A *ᵥ w) i)
          ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hwi0⟩⟩
      have hi_star_pos : 0 < (A *ᵥ w) i_star := (Finset.mem_filter.mp hi_star).2
      have hi_star_not_act : i_star ∉ activeConstraints A θ z := fun hm ↦
        hi_star_pos.ne' (mem_kerActive_iff.mp hw_mem i_star hm)
      let t₀ : ℝ := (θ i_star - (A *ᵥ z) i_star) / (A *ᵥ w) i_star
      have ht₀_pos : 0 < t₀ := div_pos
        (sub_pos.mpr (lt_of_le_of_ne (lpPrimalFeasible_iff.mp hz_opt.1 i_star)
          (mt mem_activeConstraints_iff.mpr hi_star_not_act))) hi_star_pos
      let z' : Fin m → ℝ := z + t₀ • w
      have hz'_feas : lpPrimalFeasible A θ z' := by
        rw [lpPrimalFeasible_iff]
        intro i
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hiT : i ∈ T
        · have hle := hmin i hiT
          change t₀ ≤ (θ i - (A *ᵥ z) i) / (A *ᵥ w) i at hle
          linarith [(le_div_iff₀ (Finset.mem_filter.mp hiT).2).mp hle]
        · have hi_le : (A *ᵥ w) i ≤ 0 :=
            not_lt.mp fun hlt ↦ hiT (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
          linarith [lpPrimalFeasible_iff.mp hz_opt.1 i,
            mul_nonpos_of_nonneg_of_nonpos ht₀_pos.le hi_le]
      have hz'_opt : lpPrimalOptimal A θ c z' := by
        rw [lpPrimalOptimal_iff]
        refine ⟨hz'_feas, fun z'' hz'' ↦ ?_⟩
        rw [dotProduct_add, dotProduct_smul, hcw, smul_eq_mul, mul_zero, add_zero]
        exact hz_opt.2 z'' hz''
      have hact_sub : activeConstraints A θ z ⊆ activeConstraints A θ z' := fun i hi ↦ by
        rw [mem_activeConstraints_iff, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, mem_kerActive_iff.mp hw_mem i hi, mul_zero, add_zero]
        exact mem_activeConstraints_iff.mp hi
      have hi_star_act : i_star ∈ activeConstraints A θ z' := by
        rw [mem_activeConstraints_iff, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        simp only [t₀, div_mul_cancel₀ _ hi_star_pos.ne']
        ring
      have hK_lt : kerActive A θ z' < kerActive A θ z := by
        refine lt_of_le_of_ne (fun u hu i hi ↦ mem_kerActive_iff.mp hu i (hact_sub hi)) ?_
        intro heq
        exact hi_star_pos.ne' (mem_kerActive_iff.mp (heq ▸ hw_mem) i_star hi_star_act)
      exact ih _ (hk_eq ▸ Submodule.finrank_lt_finrank_of_lt hK_lt) z' rfl hz'_opt

private lemma basis_in_active_of_ker_eq_bot {d m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    {θ : Fin d → ℝ} {z : Fin m → ℝ} (hker : kerActive A θ z = ⊥) :
    ∃ (B : Finset (Fin d)) (hcard : B.card = m),
      B ⊆ activeConstraints A θ z ∧ IsUnit (basisMatrix A B hcard) := by
  classical
  let S := activeConstraints A θ z
  let A_S : Matrix S (Fin m) ℝ := A.submatrix Subtype.val id
  have hinj : Function.Injective A_S.mulVec := by
    have hinj0 : ∀ w : Fin m → ℝ, A_S *ᵥ w = 0 → w = 0 := fun w hw ↦ by
      have hw' : w ∈ kerActive A θ z := mem_kerActive_iff.mpr fun i hi ↦ congrFun hw ⟨i, hi⟩
      rwa [hker] at hw'
    exact fun u v huv ↦ sub_eq_zero.mp (hinj0 (u - v) (by rw [Matrix.mulVec_sub, huv, sub_self]))
  have hrank : A_S.rank = m := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have hrng_eq : Set.range A_S.row = A '' (S : Set (Fin d)) := by
    ext v
    simp only [Set.mem_range, Subtype.exists, A_S]
    exact ⟨fun ⟨a, ha, hv⟩ ↦ ⟨a, ha, hv⟩, fun ⟨a, ha, hv⟩ ↦ ⟨a, ha, hv⟩⟩
  have hspan_top : Submodule.span ℝ (A '' (S : Set (Fin d))) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← hrng_eq, ← Matrix.rank_eq_finrank_span_row, hrank, Module.finrank_fin_fun]
  let h0 : LinearIndepOn ℝ A (∅ : Set (Fin d)) := linearIndepOn_empty ℝ A
  let B_set : Set (Fin d) := h0.extend (Set.empty_subset (S : Set (Fin d)))
  have hBS_set : B_set ⊆ (S : Set (Fin d)) := h0.extend_subset _
  have hBfin : B_set.Finite := S.finite_toSet.subset hBS_set
  let B : Finset (Fin d) := hBfin.toFinset
  have hB_coe : (B : Set (Fin d)) = B_set := hBfin.coe_toFinset
  have hBli : LinearIndependent ℝ (fun i : B ↦ A i.1) :=
    (h0.linearIndepOn_extend (Set.empty_subset (S : Set (Fin d)))).comp
      (fun i : B ↦ ⟨i.1, hB_coe.subset i.2⟩)
      fun _ _ hij ↦ Subtype.ext (Subtype.mk.inj hij)
  have hBspan : Submodule.span ℝ (Set.range fun i : B ↦ A i.1) = ⊤ := by
    have hr : (Set.range fun i : B ↦ A i.1) = A '' B_set := by
      ext v
      simp only [Set.mem_range, Subtype.exists, ← hB_coe]
      exact ⟨fun ⟨a, ha, hv⟩ ↦ ⟨a, ha, hv⟩, fun ⟨a, ha, hv⟩ ↦ ⟨a, ha, hv⟩⟩
    rw [hr, h0.span_image_extend_eq_span_image _, hspan_top]
  have hcard : B.card = m := by
    have hr := finrank_span_eq_card hBli
    rw [hBspan, finrank_top, Module.finrank_fin_fun] at hr
    simpa [B] using hr.symm
  have hrows_li : LinearIndependent ℝ (basisMatrix A B hcard).row := by
    let e : B ≃ Fin m := (B.orderIsoOfFin hcard).symm.toEquiv
    have he : (fun i : B ↦ A i.1) ∘ e.symm = (basisMatrix A B hcard).row := by
      ext k j
      simp [e, Matrix.row_apply, basisMatrix_apply, basisRows_def, Finset.coe_orderIsoOfFin_apply]
    exact he ▸ hBli.comp e.symm e.symm.injective
  have hunitT : IsUnit (basisMatrix A B hcard)ᵀ := by
    refine isUnit_of_mulVec_eq_zero_imp fun w hw ↦ ?_
    exact Matrix.vecMul_injective_iff.mpr hrows_li
      (show w ᵥ* basisMatrix A B hcard = 0 ᵥ* basisMatrix A B hcard by
        rw [← Matrix.mulVec_transpose, hw, Matrix.zero_vecMul])
  exact ⟨B, hcard, Finset.coe_subset.mp (hB_coe.symm ▸ hBS_set),
    (Matrix.isUnit_iff_isUnit_det _).mpr <| by
      simpa using (Matrix.isUnit_iff_isUnit_det _).mp hunitT⟩

private def IsOptimalConePair {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (c : Fin m → ℝ)
    (B S : Finset (Fin d)) : Prop :=
  ∃ hcard : B.card = m, IsUnit (basisMatrix A B hcard) ∧
    ∀ w : Fin m → ℝ, (∀ i ∈ S, (A *ᵥ w) i ≤ 0) → 0 ≤ c ⬝ᵥ w

private noncomputable def coneRegion {d m p : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B_pred : Matrix (Fin d) (Fin p) ℝ) (b : Fin d → ℝ) (B : Finset (Fin d))
    (hcard : B.card = m) (S : Finset (Fin d)) : Set (EuclideanSpace ℝ (Fin p)) :=
  basisRegion A B_pred b B hcard ∩
    ⋂ i ∈ S, {x | (A *ᵥ basicSolution A (affinePredictor B_pred b x) B hcard) i =
      affinePredictor B_pred b x i}

private lemma measurable_basicSolution_affinePredictor {d m p : ℕ}
    (A : Matrix (Fin d) (Fin m) ℝ) (B : Matrix (Fin d) (Fin p) ℝ) (b : Fin d → ℝ)
    (B₀ : Finset (Fin d)) (hcard : B₀.card = m) :
    Measurable fun x : EuclideanSpace ℝ (Fin p) ↦
      basicSolution A (affinePredictor B b x) B₀ hcard := by
  simp_rw [basicSolution_affinePredictor_eq]
  rw [measurable_pi_iff]
  intro k
  change Measurable fun x : EuclideanSpace ℝ (Fin p) ↦
    (∑ j : Fin p, affineCoeffMatrix A B B₀ hcard k j * x.ofLp j) + affineOffsetVec A b B₀ hcard k
  fun_prop

private lemma measurableSet_coneRegion {d m p : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B_pred : Matrix (Fin d) (Fin p) ℝ) (b : Fin d → ℝ) (B : Finset (Fin d))
    (hcard : B.card = m) (S : Finset (Fin d)) :
    MeasurableSet (coneRegion A B_pred b B hcard S) := by
  refine (measurableSet_basisRegion A B_pred b B hcard).inter ?_
  refine MeasurableSet.biInter (Finset.finite_toSet S).countable fun i _ ↦ ?_
  refine measurableSet_eq_fun ?_ ((measurable_pi_iff.mp (measurable_affinePredictor B_pred b)) i)
  change Measurable fun x ↦ ∑ j : Fin m, A i j *
    basicSolution A (affinePredictor B_pred b x) B hcard j
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul ((measurable_pi_iff.mp
      (measurable_basicSolution_affinePredictor A B_pred b B hcard)) j)

private lemma lpPrimalOptimal_of_coneRegion {d m p : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    {B_pred : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ} {c : Fin m → ℝ}
    {B S : Finset (Fin d)} (hpair : IsOptimalConePair A c B S) {x : EuclideanSpace ℝ (Fin p)}
    (hx : x ∈ coneRegion A B_pred b B hpair.1 S) :
    lpPrimalOptimal A (affinePredictor B_pred b x) c
      (basicSolution A (affinePredictor B_pred b x) B hpair.1) := by
  obtain ⟨hcard, hunit, hcone⟩ := hpair
  let θ := affinePredictor B_pred b x
  let z := basicSolution A θ B hcard
  rw [lpPrimalOptimal_iff]
  refine ⟨(lpPrimalFeasible_basicSolution_iff hunit).mpr
    (mem_basisRegion_iff_nonbasic_mulVec_le.mp hx.1), fun z' hz' ↦ ?_⟩
  have hle : ∀ i ∈ S, (A *ᵥ (z' - z)) i ≤ 0 := fun i hi ↦ by
    have hact : (A *ᵥ z) i = θ i := mem_iInter₂.mp hx.2 i hi
    rw [Matrix.mulVec_sub, Pi.sub_apply, hact, sub_nonpos]
    exact lpPrimalFeasible_iff.mp hz' i
  have hdot := hcone (z' - z) hle
  rwa [dotProduct_sub, sub_nonneg] at hdot

private lemma exists_optimal_cone_pair_of_feasible {d m p : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    {B_pred : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ} {c : Fin m → ℝ}
    (hInj : Function.Injective A.mulVec)
    (hDual : ∃ y : Fin d → ℝ, LinearProgramming.IsUnrestrictedIneqDualFeasible (-A) c y)
    {x : EuclideanSpace ℝ (Fin p)}
    (hFeas : ∃ z : Fin m → ℝ, lpPrimalFeasible A (affinePredictor B_pred b x) z) :
    ∃ B S : Finset (Fin d), ∃ hpair : IsOptimalConePair A c B S,
      x ∈ coneRegion A B_pred b B hpair.1 S := by
  let θ := affinePredictor B_pred b x
  obtain ⟨z₁, hz₁⟩ := hFeas
  obtain ⟨y₁, hy₁⟩ := hDual
  obtain ⟨z₂, _, hz₂_opt, _, _⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_feasible
      ⟨z₁, (lpPrimalFeasible_def A θ z₁).mp hz₁⟩ ⟨y₁, hy₁⟩
  obtain ⟨z_ext, hz_ext_opt, hker⟩ :=
    exists_extreme_optimal_aux hInj (Module.finrank ℝ (kerActive A θ z₂)) z₂ rfl
      ((lpPrimalOptimal_def A θ c z₂).mpr hz₂_opt)
  let S := activeConstraints A θ z_ext
  obtain ⟨B, hcard, hBS, hunit⟩ := basis_in_active_of_ker_eq_bot hker
  have hpair : IsOptimalConePair A c B S :=
    ⟨hcard, hunit, fun w hw ↦ dotProduct_nonneg_of_active_nonpos hz_ext_opt hw⟩
  have hz_eq : z_ext = basicSolution A θ B hcard :=
    eq_basicSolution_of_active hunit fun i hi ↦ mem_activeConstraints_iff.mp (hBS hi)
  refine ⟨B, S, hpair, mem_basisRegion_iff_nonbasic_mulVec_le.mpr
    ((lpPrimalFeasible_basicSolution_iff hunit).mp (hz_eq ▸ hz_ext_opt.1)), ?_⟩
  refine mem_iInter₂.mpr fun i hi ↦ ?_
  change (A *ᵥ basicSolution A θ B hcard) i = θ i
  rw [← hz_eq]
  exact mem_activeConstraints_iff.mp hi

private noncomputable def piecewiseConeSol {d m p : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B_pred : Matrix (Fin d) (Fin p) ℝ) (b : Fin d → ℝ)
    (L : List ({B : Finset (Fin d) // B.card = m} × Finset (Fin d)))
    (x : EuclideanSpace ℝ (Fin p)) : Fin m → ℝ :=
  match L with
  | [] => 0
  | (⟨B, hcard⟩, S) :: rest => by
    classical
    exact if x ∈ coneRegion A B_pred b B hcard S then
      basicSolution A (affinePredictor B_pred b x) B hcard
    else piecewiseConeSol A B_pred b rest x

private lemma measurable_piecewiseConeSol {d m p : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B_pred : Matrix (Fin d) (Fin p) ℝ) (b : Fin d → ℝ)
    (L : List ({B : Finset (Fin d) // B.card = m} × Finset (Fin d))) :
    Measurable (piecewiseConeSol A B_pred b L) := by
  classical
  induction L with
  | nil => exact measurable_const
  | cons hd rest ih =>
    rcases hd with ⟨⟨B, hcard⟩, S⟩
    simp only [piecewiseConeSol]
    exact Measurable.ite (measurableSet_coneRegion A B_pred b B hcard S)
      (measurable_basicSolution_affinePredictor A B_pred b B hcard) ih

private lemma lpPrimalOptimal_piecewiseConeSol {d m p : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    {B_pred : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ} {c : Fin m → ℝ}
    (L : List ({B : Finset (Fin d) // B.card = m} × Finset (Fin d)))
    (hL_valid : ∀ e ∈ L, IsOptimalConePair A c e.1.1 e.2)
    {x : EuclideanSpace ℝ (Fin p)}
    (hx_hit : ∃ e ∈ L, x ∈ coneRegion A B_pred b e.1.1 e.1.2 e.2) :
    lpPrimalOptimal A (affinePredictor B_pred b x) c (piecewiseConeSol A B_pred b L x) := by
  classical
  induction L with
  | nil => simp at hx_hit
  | cons hd rest ih =>
    rcases hd with ⟨⟨B, hcard⟩, S⟩
    simp only [piecewiseConeSol]
    split_ifs with hx
    · exact lpPrimalOptimal_of_coneRegion (hL_valid _ List.mem_cons_self) hx
    · rcases hx_hit with ⟨e, he_mem, he_x⟩
      rcases List.mem_cons.mp he_mem with rfl | he_rest
      · exact (hx he_x).elim
      · exact ih (fun e he ↦ hL_valid e (List.mem_cons_of_mem _ he)) ⟨e, he_rest, he_x⟩

/-- **Existence of a globally Borel-measurable optimal LP selector** (`ker A = ⊥` and dual
feasibility): enumerating optimal `(basis, active-set)` cones yields a globally Borel-measurable
selector `z` that returns an optimal solution at every primal-feasible input `x`. -/
theorem exists_measurable_lpOptimalSol {d m p : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    (B_pred : Matrix (Fin d) (Fin p) ℝ) (b : Fin d → ℝ) {c : Fin m → ℝ}
    (hInj : Function.Injective A.mulVec)
    (hDual : ∃ y : Fin d → ℝ, LinearProgramming.IsUnrestrictedIneqDualFeasible (-A) c y) :
    ∃ z : EuclideanSpace ℝ (Fin p) → Fin m → ℝ,
      Measurable z ∧
      ∀ x, (∃ z', lpPrimalFeasible A (affinePredictor B_pred b x) z') →
        lpPrimalOptimal A (affinePredictor B_pred b x) c (z x) := by
  classical
  let bases : List {B : Finset (Fin d) // B.card = m} :=
    (Finset.univ.powersetCard m).attach.toList.map fun s ↦
      ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
  let allPairs : List ({B : Finset (Fin d) // B.card = m} × Finset (Fin d)) :=
    bases.product (Finset.univ : Finset (Finset (Fin d))).toList
  let goodPairs := allPairs.filter fun e ↦ IsOptimalConePair A c e.1.1 e.2
  refine ⟨piecewiseConeSol A B_pred b goodPairs, measurable_piecewiseConeSol A B_pred b goodPairs,
    fun x hx_feas ↦ lpPrimalOptimal_piecewiseConeSol goodPairs
      (fun e he ↦ of_decide_eq_true (List.mem_filter.mp he).2) ?_⟩
  obtain ⟨B, S, hpair, hx_cone⟩ := exists_optimal_cone_pair_of_feasible hInj hDual hx_feas
  have hB_mem : ⟨B, hpair.1⟩ ∈ bases := by
    rw [List.mem_map]
    refine ⟨⟨B, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, hpair.1⟩⟩, ?_, rfl⟩
    rw [Finset.mem_toList]
    exact Finset.mem_attach _ _
  have hmem_all : (⟨B, hpair.1⟩, S) ∈ allPairs :=
    List.mem_product.mpr ⟨hB_mem, Finset.mem_toList.mpr (Finset.mem_univ S)⟩
  exact ⟨(⟨B, hpair.1⟩, S), List.mem_filter.mpr ⟨hmem_all, decide_eq_true hpair⟩, hx_cone⟩

/-- Under non-degenerate vertex optimality at `x₀`, there exists a globally Borel-measurable LP
selector `z` that is optimal at every feasible input and coincides with `C₀ *ᵥ x.ofLp + d₀` on
`basisRegion A B b B₀ _`. -/
theorem exists_measurable_lpOptimalSol_of_nondegenerate {d m p : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀) :
    ∃ z : EuclideanSpace ℝ (Fin p) → Fin m → ℝ,
      Measurable z ∧
      (∀ x, (∃ z', lpPrimalFeasible A (affinePredictor B b x) z') →
        lpPrimalOptimal A (affinePredictor B b x) c (z x)) ∧
      (∀ x ∈ basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
        h.activeConstraints_card_eq,
        z x = affineCoeffMatrix A B (activeConstraints A (affinePredictor B b x₀) z₀)
          h.activeConstraints_card_eq *ᵥ x.ofLp +
          affineOffsetVec A b (activeConstraints A (affinePredictor B b x₀) z₀)
            h.activeConstraints_card_eq) := by
  obtain ⟨y₀, hy₀_nn, hy₀_eq, _, _⟩ := h.exists_strict_dual_multipliers
  obtain ⟨z, hz_meas, hz_opt⟩ := exists_measurable_lpOptimalSol B b h.injective_mulVec
    ⟨y₀, dualFeasible_neg_iff.mpr ⟨hy₀_eq, hy₀_nn⟩⟩
  refine ⟨z, hz_meas, hz_opt, fun x hx ↦ h.selector_eq_affine_on_basisRegion (fun y hy ↦ ?_) hx⟩
  exact hz_opt y ⟨_, (h.lpPrimalOptimal_affine_on_basisRegion hy).1⟩

end MeasurableSelector

/-! ### 4. Examples: Group Fairness and Minority Service-Level Compliance -/

section Examples

/-- Group average burden row `u_g = |g|⁻¹ ∑_{i ∈ g} D_i` for a burden matrix `D`. -/
def groupBurdenRow {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) (g : Finset (Fin m)) : Fin m → ℝ :=
  fun j ↦ (g.card : ℝ)⁻¹ * ∑ i ∈ g, D i j

lemma groupBurdenRow_def {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) (g : Finset (Fin m)) :
    groupBurdenRow D g = fun j ↦ (g.card : ℝ)⁻¹ * ∑ i ∈ g, D i j := by
  rfl

@[simp, grind =]
lemma groupBurdenRow_apply {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) (g : Finset (Fin m))
    (j : Fin m) :
    groupBurdenRow D g j = (g.card : ℝ)⁻¹ * ∑ i ∈ g, D i j := by
  rfl

private lemma weighted_sum_rows_dotProduct {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ)
    (s : Finset (Fin m)) (α : ℝ) (z : Fin m → ℝ) :
    (fun j ↦ α * ∑ i ∈ s, D i j) ⬝ᵥ z = α * ∑ i ∈ s, (D *ᵥ z) i := by
  simp only [dotProduct, Matrix.mulVec]
  calc ∑ j : Fin m, (α * ∑ i ∈ s, D i j) * z j
      = ∑ j : Fin m, α * ∑ i ∈ s, D i j * z j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc, Finset.sum_mul]
    _ = α * ∑ j : Fin m, ∑ i ∈ s, D i j * z j := (Finset.mul_sum _ _ _).symm
    _ = α * ∑ i ∈ s, ∑ j : Fin m, D i j * z j := by rw [Finset.sum_comm]

/-- Dotting `groupBurdenRow D g` with `z` computes the group average workload
`|g|⁻¹ ∑_{i ∈ g} (D *ᵥ z) i`. -/
lemma groupBurdenRow_dotProduct {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) (g : Finset (Fin m))
    (z : Fin m → ℝ) :
    groupBurdenRow D g ⬝ᵥ z = (g.card : ℝ)⁻¹ * ∑ i ∈ g, (D *ᵥ z) i :=
  weighted_sum_rows_dotProduct D g (g.card : ℝ)⁻¹ z

/-- Overall average burden row `u = m⁻¹ ∑_{i=1}^m D_i` for a burden matrix `D`. -/
def overallBurdenRow {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) : Fin m → ℝ :=
  fun j ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, D i j

lemma overallBurdenRow_def {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) :
    overallBurdenRow D = fun j ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, D i j := by
  rfl

@[simp, grind =]
lemma overallBurdenRow_apply {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    overallBurdenRow D j = (m : ℝ)⁻¹ * ∑ i : Fin m, D i j := by
  rfl

/-- Dotting `overallBurdenRow D` with `z` computes the overall average workload
`m⁻¹ ∑_i (D *ᵥ z) i`. -/
lemma overallBurdenRow_dotProduct {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ) (z : Fin m → ℝ) :
    overallBurdenRow D ⬝ᵥ z = (m : ℝ)⁻¹ * ∑ i : Fin m, (D *ᵥ z) i :=
  weighted_sum_rows_dotProduct D Finset.univ (m : ℝ)⁻¹ z

/-- Group-fairness violation set:
`{x | τ ≤ max_r (u r - uBar) ⬝ᵥ z x}` for a nonempty finite family of protected groups `R`. -/
def fairnessViolationSet {p m : ℕ} {R : Type*} [Fintype R] [Nonempty R]
    (u : R → Fin m → ℝ) (uBar : Fin m → ℝ) (τ : ℝ)
    (z : EuclideanSpace ℝ (Fin p) → Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin p)) :=
  {x | τ ≤ Finset.univ.sup' Finset.univ_nonempty fun r ↦ (u r - uBar) ⬝ᵥ z x}

lemma fairnessViolationSet_def {p m : ℕ} {R : Type*} [Fintype R] [Nonempty R]
    (u : R → Fin m → ℝ) (uBar : Fin m → ℝ) (τ : ℝ)
    (z : EuclideanSpace ℝ (Fin p) → Fin m → ℝ) :
    fairnessViolationSet u uBar τ z =
      {x | τ ≤ Finset.univ.sup' Finset.univ_nonempty fun r ↦ (u r - uBar) ⬝ᵥ z x} := by
  rfl

@[simp, grind =]
lemma mem_fairnessViolationSet_iff {p m : ℕ} {R : Type*} [Fintype R] [Nonempty R]
    {u : R → Fin m → ℝ} {uBar : Fin m → ℝ} {τ : ℝ}
    {z : EuclideanSpace ℝ (Fin p) → Fin m → ℝ} {x : EuclideanSpace ℝ (Fin p)} :
    x ∈ fairnessViolationSet u uBar τ z ↔
      τ ≤ Finset.univ.sup' Finset.univ_nonempty fun r ↦ (u r - uBar) ⬝ᵥ z x := by
  rfl

/-- `fairnessViolationSet` decomposes as `⋃ r : R, linearViolationSet (u r - uBar) τ z`. -/
theorem fairnessViolationSet_eq_iUnion_linearViolationSet {p m : ℕ} {R : Type*} [Fintype R]
    [Nonempty R] (u : R → Fin m → ℝ) (uBar : Fin m → ℝ) (τ : ℝ)
    (z : EuclideanSpace ℝ (Fin p) → Fin m → ℝ) :
    fairnessViolationSet u uBar τ z = ⋃ r : R, linearViolationSet (u r - uBar) τ z := by
  ext x
  simp only [mem_fairnessViolationSet_iff, Finset.le_sup'_iff, Finset.mem_univ, true_and,
    mem_iUnion, mem_linearViolationSet_iff]

/-- On `basisRegion`, `fairnessViolationSet` reduces to a finite union of linear half-space
intersections `{x ∈ X₀ | b_r ≤ ⟪a_r, x⟫}`. -/
theorem fairnessViolationSet_inter_basisRegion_eq {d m p : ℕ} {R : Type*} [Fintype R] [Nonempty R]
    {A : Matrix (Fin d) (Fin m) ℝ} {B : Matrix (Fin d) (Fin p) ℝ} {b : Fin d → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀)
    (u : R → Fin m → ℝ) (uBar : Fin m → ℝ) (τ : ℝ)
    {z : EuclideanSpace ℝ (Fin p) → Fin m → ℝ}
    (hz : ∀ x ∈ basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq, lpPrimalOptimal A (affinePredictor B b x) c (z x)) :
    fairnessViolationSet u uBar τ z ∩
        basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
          h.activeConstraints_card_eq =
      ⋃ r : R, {x ∈ basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
        h.activeConstraints_card_eq |
          violationHalfspaceOffset (u r - uBar) (affineOffsetVec A b
            (activeConstraints A (affinePredictor B b x₀) z₀)
            h.activeConstraints_card_eq) τ ≤
          ⟪violationHalfspaceNormal (affineCoeffMatrix A B
            (activeConstraints A (affinePredictor B b x₀) z₀)
            h.activeConstraints_card_eq) (u r - uBar), x⟫} := by
  rw [fairnessViolationSet_eq_iUnion_linearViolationSet, Set.iUnion_inter]
  exact Set.iUnion_congr fun r ↦ h.linearViolationSet_inter_basisRegion_eq (u r - uBar) τ hz

/-- Indicator vector `e_M = ∑_{i ∈ Mseg} e_i` for a minority customer segment `Mseg`. -/
def segmentIndicator {m : ℕ} (Mseg : Finset (Fin m)) : Fin m → ℝ :=
  fun i ↦ if i ∈ Mseg then 1 else 0

lemma segmentIndicator_def {m : ℕ} (Mseg : Finset (Fin m)) :
    segmentIndicator Mseg = fun i ↦ if i ∈ Mseg then 1 else 0 := by
  rfl

@[simp, grind =]
lemma segmentIndicator_apply {m : ℕ} (Mseg : Finset (Fin m)) (i : Fin m) :
    segmentIndicator Mseg i = if i ∈ Mseg then 1 else 0 := by
  rfl

/-- `segmentIndicator Mseg` equals the sum of standard basis vectors `∑ i ∈ Mseg, Pi.single i 1`. -/
lemma segmentIndicator_eq_sum {m : ℕ} (Mseg : Finset (Fin m)) :
    segmentIndicator Mseg = ∑ i ∈ Mseg, Pi.single i (1 : ℝ) := by
  classical
  ext j
  simp [segmentIndicator_apply, Finset.sum_apply, Pi.single_apply]

/-- Dotting `segmentIndicator Mseg` with `v` sums the entries `v i` over `i ∈ Mseg`. -/
@[simp, grind =]
lemma segmentIndicator_dotProduct {m : ℕ} (Mseg : Finset (Fin m)) (v : Fin m → ℝ) :
    segmentIndicator Mseg ⬝ᵥ v = ∑ i ∈ Mseg, v i := by
  simp only [dotProduct, segmentIndicator_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_mem, Finset.univ_inter]

/-- Minority service-level violation set:
`{x | e_M ⬝ᵥ z x ≤ ρ * (e_M ⬝ᵥ θ x)}`. -/
def serviceLevelViolationSet {p m : ℕ} (Mseg : Finset (Fin m)) (ρ : ℝ)
    (θ z : EuclideanSpace ℝ (Fin p) → Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin p)) :=
  {x | segmentIndicator Mseg ⬝ᵥ z x ≤ ρ * (segmentIndicator Mseg ⬝ᵥ θ x)}

lemma serviceLevelViolationSet_def {p m : ℕ} (Mseg : Finset (Fin m)) (ρ : ℝ)
    (θ z : EuclideanSpace ℝ (Fin p) → Fin m → ℝ) :
    serviceLevelViolationSet Mseg ρ θ z =
      {x | segmentIndicator Mseg ⬝ᵥ z x ≤ ρ * (segmentIndicator Mseg ⬝ᵥ θ x)} := by
  rfl

@[simp, grind =]
lemma mem_serviceLevelViolationSet_iff {p m : ℕ} {Mseg : Finset (Fin m)} {ρ : ℝ}
    {θ z : EuclideanSpace ℝ (Fin p) → Fin m → ℝ} {x : EuclideanSpace ℝ (Fin p)} :
    x ∈ serviceLevelViolationSet Mseg ρ θ z ↔
      segmentIndicator Mseg ⬝ᵥ z x ≤ ρ * (segmentIndicator Mseg ⬝ᵥ θ x) := by
  rfl

/-- On `basisRegion` (when the predictor outputs `m`-dimensional demand targets `B x + b`),
`serviceLevelViolationSet` reduces to the single linear half-space intersection
`{x ∈ X₀ | b_level ≤ ⟪a_level, x⟫}` with `a_level = (ρ • Bᵀ - C₀ᵀ) *ᵥ e_M` and
`b_level = e_M ⬝ᵥ d₀ - ρ * (e_M ⬝ᵥ b)`. -/
theorem serviceLevelViolationSet_inter_basisRegion_eq {m p : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin m) (Fin p) ℝ} {b : Fin m → ℝ}
    {c z₀ : Fin m → ℝ} {x₀ : EuclideanSpace ℝ (Fin p)}
    (h : IsNondegenerateVertexOptimal A (affinePredictor B b x₀) c z₀)
    (Mseg : Finset (Fin m)) (ρ : ℝ) {z : EuclideanSpace ℝ (Fin p) → Fin m → ℝ}
    (hz : ∀ x ∈ basisRegion A B b (activeConstraints A (affinePredictor B b x₀) z₀)
      h.activeConstraints_card_eq, lpPrimalOptimal A (affinePredictor B b x) c (z x)) :
    let B₀ := activeConstraints A (affinePredictor B b x₀) z₀
    let C₀ := affineCoeffMatrix A B B₀ h.activeConstraints_card_eq
    let d₀ := affineOffsetVec A b B₀ h.activeConstraints_card_eq
    let eM := segmentIndicator Mseg
    let aLevel : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 ((ρ • Bᵀ - C₀ᵀ) *ᵥ eM)
    let bLevel : ℝ := eM ⬝ᵥ d₀ - ρ * (eM ⬝ᵥ b)
    serviceLevelViolationSet Mseg ρ (affinePredictor B b) z ∩
        basisRegion A B b B₀ h.activeConstraints_card_eq =
      {x ∈ basisRegion A B b B₀ h.activeConstraints_card_eq | bLevel ≤ ⟪aLevel, x⟫} := by
  ext x
  simp only [mem_inter_iff, mem_serviceLevelViolationSet_iff, Set.mem_ofPred_eq]
  have hinner (x : EuclideanSpace ℝ (Fin p)) :
      ⟪WithLp.toLp 2 ((ρ • Bᵀ - (affineCoeffMatrix A B _
        h.activeConstraints_card_eq)ᵀ) *ᵥ segmentIndicator Mseg), x⟫ =
        ρ * (segmentIndicator Mseg ⬝ᵥ (B *ᵥ x.ofLp)) -
          segmentIndicator Mseg ⬝ᵥ
            (affineCoeffMatrix A B _ h.activeConstraints_card_eq *ᵥ x.ofLp) := by
    have hdot : ∀ M' : Matrix (Fin m) (Fin p) ℝ,
        ⟪WithLp.toLp 2 (M'ᵀ *ᵥ segmentIndicator Mseg), x⟫ =
          segmentIndicator Mseg ⬝ᵥ (M' *ᵥ x.ofLp) := fun M' ↦ by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
    have hlin : WithLp.toLp 2 (ρ • (Bᵀ *ᵥ segmentIndicator Mseg) -
        (affineCoeffMatrix A B _ h.activeConstraints_card_eq)ᵀ *ᵥ segmentIndicator Mseg) =
        ρ • WithLp.toLp 2 (Bᵀ *ᵥ segmentIndicator Mseg) -
          WithLp.toLp 2 ((affineCoeffMatrix A B _ h.activeConstraints_card_eq)ᵀ *ᵥ
            segmentIndicator Mseg) := rfl
    rw [hlin, inner_sub_left, inner_smul_left, conj_trivial, hdot B, hdot _]
  have hpred : affinePredictor B b x = B *ᵥ x.ofLp + b := affinePredictor_def B b x
  constructor <;> rintro ⟨hx1, hx2⟩
  · refine ⟨hx2, ?_⟩
    rw [h.selector_eq_affine_on_basisRegion hz hx2, hpred, dotProduct_add, dotProduct_add] at hx1
    rw [hinner x]
    linarith
  · refine ⟨?_, hx1⟩
    rw [h.selector_eq_affine_on_basisRegion hz hx1, hpred, dotProduct_add, dotProduct_add]
    rw [hinner x] at hx2
    linarith

end Examples

end Papers.arxiv_2608_04474
