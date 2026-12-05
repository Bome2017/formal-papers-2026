module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Kasumba, Ronald Katende,
   "Physics-Informed Residuals for Adaptive Mesh Refinement in Finite-Difference PDE Solvers",
   arXiv:2606.02475, https://arxiv.org/abs/2606.02475. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.AdaptiveMarking
public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.SpaceTimePrism.Inverse

import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Cell Subdivision, Marking Rules, and AMR Loop for PINN-Guided Refinement

Formalization under standard Lean axioms of the geometric cell hierarchy, dyadic subdivision,
non-strict threshold marking, greedy decreasing-sort Dörfler marking with cardinality optimality,
and bounded adaptive mesh refinement (AMR) loop from Henry Kasumba and Ronald Katende,
*"Physics-Informed Residuals for Adaptive Mesh Refinement in Finite-Difference PDE Solvers"*
(`arXiv:2606.02475`).

## Main declarations

* **Cell carrier & disjoint meshes**: `AxisBox`, `AxisBox.toOpens`, `AxisBox.volume`,
  `AxisBox.volume_pos`, `AxisBox.volume_eq_measureReal`, `HasDisjointInteriors`,
  `meshTotalVolume`.
* **Canonical `2 ^ d` dyadic subdivision**: `AxisBox.midpoint`, `AxisBox.child`,
  `AxisBox.children`, `AxisBox.child_injective`, `AxisBox.card_children`,
  `AxisBox.hasDisjointInteriors_children`, `AxisBox.volume_child`, `AxisBox.sum_children_volume`,
  `AxisBox.child_ne_self`, `refineMesh`, `hasDisjointInteriors_refineMesh`,
  `meshTotalVolume_refineMesh`, `isConformingRefinementStep_refineMesh`, `card_refineMesh`.
* **Uniform grids**: `uniformGridCell`, `uniformGrid`, `card_uniformGrid`,
  `hasDisjointInteriors_uniformGrid`, `meshTotalVolume_uniformGrid`,
  `card_refineMesh_uniform_iterate` (including the 1D Burgers `192`, 2D NLS `2304`, and 3D
  Navier–Stokes `512` uniform refinement cell counts).
* **Non-strict threshold marking**: `thresholdMark`, `globalThresholdMark_subset_thresholdMark`,
  `thresholdMark_nonempty`, `thresholdMark_eq_self_of_maxIndicator_eq_zero`, `thresholdMark_anti`,
  `thresholdMark_const_mul`, `isDorflerMarked_thresholdMark`,
  `exists_thresholdMark_vs_globalThresholdMark_gap`.
* **Greedy decreasing-sort Dörfler marking**: `greedyDorflerMark`, `greedyDorflerMark_subset`,
  `isDorflerMarked_greedyDorflerMark`, `greedyDorflerMark_nonempty`,
  `card_greedyDorflerMark_le_of_isDorflerMarked`,
  `exists_mem_erase_sum_sq_lt_of_greedyDorflerMark_nonempty`,
  `sum_sq_erase_lt_of_isMinOn_greedyDorflerMark`.
* **Adaptive loop (Algorithm 1)**: `MarkingRule`, `paperThresholdParam`, `paperDorflerParam`,
  `paperMaxLevel`, `markMesh`, `amrStep`, `amrMeshSeq`, `amrStopLevel`, `amrStopLevel_le`,
  `amrStopLevel_stop_cond`, `hasDisjointInteriors_amrMeshSeq`, `meshTotalVolume_amrMeshSeq`,
  `monotone_card_amrMeshSeq`, `binev_devore_amrMeshSeq`, and 1D concrete non-vacuity witnesses.

## Source correspondence

`arxiv_final_copy.tex`:
* §2.1: cell geometry `K`, measure `|K|`, 1D bisection, 2D quad,
  and 3D octree subdivision.
* §2.3: max indicator
  `\eqref{eq:pinnamr_max_indicator}`, non-strict threshold marking
  `\eqref{eq:pinnamr_threshold_marking}`, decreasing-sort Dörfler marking
  `\eqref{eq:pinnamr_dorfler_marking}`.
* §2.4: bounded
  solve–estimate–mark–refine loop with `repeat ... until (S_ℓ ≤ ε ∨ ℓ = L_max)`.
* §2.6–2.9: `τ = 0.60`, `ϑ = 0.45`, `L_max = 5`,
  and initial uniform grids (`48`, `12 × 12`, `4 × 4 × 4`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_02475

open MeasureTheory Set TopologicalSpace

/-! ### 1. Genuine Cell Carrier `AxisBox` and Disjoint Meshes -/
section AxisBoxAndMeshes

/-- An axis-aligned hyperrectangular mesh cell `∏_{i} (lower i, upper i)` in dimension `d` with
strictly positive coordinate widths `lower i < upper i`. -/
@[ext]
structure AxisBox (d : ℕ) where
  /-- Lower coordinate endpoints of the cell. -/
  lower : Fin d → ℝ
  /-- Upper coordinate endpoints of the cell. -/
  upper : Fin d → ℝ
  /-- Strict positivity of every coordinate width. -/
  lower_lt_upper : ∀ i, lower i < upper i

noncomputable instance instDecidableEqAxisBox (d : ℕ) : DecidableEq (AxisBox d) :=
  Classical.decEq (AxisBox d)

/-- The canonical unit hypercube `(0, 1)^d` as an `AxisBox d`. -/
def AxisBox.unit (d : ℕ) : AxisBox d where
  lower := 0
  upper := 1
  lower_lt_upper _ := zero_lt_one

instance instInhabitedAxisBox (d : ℕ) : Inhabited (AxisBox d) := ⟨AxisBox.unit d⟩

/-- Open interior of `K` as a `TopologicalSpace.Opens` subset of `EuclideanSpace ℝ (Fin d)`. -/
def AxisBox.toOpens {d : ℕ} (K : AxisBox d) : Opens (EuclideanSpace ℝ (Fin d)) :=
  FiniteElement.openBox K.lower K.upper

theorem AxisBox.toOpens_def {d : ℕ} (K : AxisBox d) :
    K.toOpens = FiniteElement.openBox K.lower K.upper := rfl

@[simp, grind =]
theorem AxisBox.mem_toOpens_iff {d : ℕ} {K : AxisBox d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ K.toOpens ↔ ∀ i, K.lower i < x i ∧ x i < K.upper i := by
  rw [AxisBox.toOpens_def, FiniteElement.mem_openBox_iff]

/-- Every `AxisBox` has nonempty open interior. -/
theorem AxisBox.nonempty_toOpens {d : ℕ} (K : AxisBox d) :
    (K.toOpens : Set (EuclideanSpace ℝ (Fin d))).Nonempty := by
  rw [AxisBox.toOpens_def]
  exact FiniteElement.nonempty_openBox K.lower_lt_upper

/-- Every `AxisBox` has bounded open interior in `EuclideanSpace ℝ (Fin d)`. -/
theorem AxisBox.isBounded_toOpens {d : ℕ} (K : AxisBox d) :
    Bornology.IsBounded (K.toOpens : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [AxisBox.toOpens_def]
  exact FiniteElement.isBounded_openBox K.lower K.upper

/-- Lebesgue measure `|K| = ∏ i, (upper i - lower i)` of an axis-aligned cell `K`. -/
def AxisBox.volume {d : ℕ} (K : AxisBox d) : ℝ :=
  ∏ i : Fin d, (K.upper i - K.lower i)

theorem AxisBox.volume_def {d : ℕ} (K : AxisBox d) :
    K.volume = ∏ i : Fin d, (K.upper i - K.lower i) := rfl

/-- Every `AxisBox` has strictly positive volume. -/
theorem AxisBox.volume_pos {d : ℕ} (K : AxisBox d) : 0 < K.volume :=
  Finset.prod_pos fun i _ ↦ sub_pos.mpr (K.lower_lt_upper i)

/-- The algebraic box volume `K.volume` equals the finite real Lebesgue measure of `K.toOpens`. -/
theorem AxisBox.volume_eq_measureReal {d : ℕ} (K : AxisBox d) :
    K.volume = MeasureTheory.volume.real (K.toOpens : Set (EuclideanSpace ℝ (Fin d))) := by
  have hne : MeasureTheory.volume (K.toOpens : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ := by
    rw [AxisBox.toOpens_def]
    exact FiniteElement.volume_openBox_ne_top K.lower K.upper
  have hvol : MeasureTheory.volume (K.toOpens : Set (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal K.volume := by
    rw [AxisBox.toOpens_def, AxisBox.volume_def]
    exact FiniteElement.volume_openBox_of_le fun i ↦ (K.lower_lt_upper i).le
  rw [MeasureTheory.measureReal_def, hvol, ENNReal.toReal_ofReal (AxisBox.volume_pos K).le]

/-- Distinct cells in a valid mesh `T` have pairwise disjoint open interiors. -/
def HasDisjointInteriors {d : ℕ} (T : Finset (AxisBox d)) : Prop :=
  ∀ K₁ ∈ T, ∀ K₂ ∈ T, K₁ ≠ K₂ →
    Disjoint (K₁.toOpens : Set (EuclideanSpace ℝ (Fin d)))
      (K₂.toOpens : Set (EuclideanSpace ℝ (Fin d)))

theorem hasDisjointInteriors_def {d : ℕ} (T : Finset (AxisBox d)) :
    HasDisjointInteriors T =
      (∀ K₁ ∈ T, ∀ K₂ ∈ T, K₁ ≠ K₂ →
        Disjoint (K₁.toOpens : Set (EuclideanSpace ℝ (Fin d)))
          (K₂.toOpens : Set (EuclideanSpace ℝ (Fin d)))) := rfl

@[grind =]
theorem hasDisjointInteriors_iff {d : ℕ} {T : Finset (AxisBox d)} :
    HasDisjointInteriors T ↔
      ∀ K₁ ∈ T, ∀ K₂ ∈ T, K₁ ≠ K₂ →
        Disjoint (K₁.toOpens : Set (EuclideanSpace ℝ (Fin d)))
          (K₂.toOpens : Set (EuclideanSpace ℝ (Fin d))) := Iff.rfl

@[simp]
theorem hasDisjointInteriors_empty (d : ℕ) : HasDisjointInteriors (∅ : Finset (AxisBox d)) := by
  rw [hasDisjointInteriors_iff]
  intro K₁ hK₁; exact absurd hK₁ (Finset.notMem_empty _)

@[simp]
theorem hasDisjointInteriors_singleton {d : ℕ} (K : AxisBox d) :
    HasDisjointInteriors ({K} : Finset (AxisBox d)) := by
  rw [hasDisjointInteriors_iff]
  intro K₁ h₁ K₂ h₂ hne
  rw [Finset.mem_singleton] at h₁ h₂
  exact absurd (h₁.trans h₂.symm) hne

theorem HasDisjointInteriors.mono {d : ℕ} {T₁ T₂ : Finset (AxisBox d)}
    (hsub : T₁ ⊆ T₂) (hT₂ : HasDisjointInteriors T₂) : HasDisjointInteriors T₁ := by
  rw [hasDisjointInteriors_iff] at hT₂ ⊢
  exact fun K₁ h₁ K₂ h₂ ↦ hT₂ K₁ (hsub h₁) K₂ (hsub h₂)

/-- Total domain volume covered by the cells of `T`. -/
def meshTotalVolume {d : ℕ} (T : Finset (AxisBox d)) : ℝ :=
  ∑ K ∈ T, K.volume

theorem meshTotalVolume_def {d : ℕ} (T : Finset (AxisBox d)) :
    meshTotalVolume T = ∑ K ∈ T, K.volume := rfl

@[simp]
theorem meshTotalVolume_empty (d : ℕ) : meshTotalVolume (∅ : Finset (AxisBox d)) = 0 := by
  simp [meshTotalVolume_def]

@[simp]
theorem meshTotalVolume_singleton {d : ℕ} (K : AxisBox d) :
    meshTotalVolume ({K} : Finset (AxisBox d)) = K.volume := by
  simp [meshTotalVolume_def]

theorem meshTotalVolume_nonneg {d : ℕ} (T : Finset (AxisBox d)) : 0 ≤ meshTotalVolume T := by
  rw [meshTotalVolume_def]
  exact Finset.sum_nonneg fun K _ ↦ (AxisBox.volume_pos K).le

end AxisBoxAndMeshes

/-! ### 2. Canonical `2 ^ d` Dyadic Subdivision -/
section DyadicSubdivision

/-- Coordinate midpoint `(lower i + upper i) / 2` of cell `K` along axis `i`. -/
noncomputable def AxisBox.midpoint {d : ℕ} (K : AxisBox d) (i : Fin d) : ℝ :=
  (K.lower i + K.upper i) / 2

theorem AxisBox.midpoint_def {d : ℕ} (K : AxisBox d) (i : Fin d) :
    K.midpoint i = (K.lower i + K.upper i) / 2 := rfl

theorem AxisBox.lower_lt_midpoint {d : ℕ} (K : AxisBox d) (i : Fin d) :
    K.lower i < K.midpoint i := by
  rw [AxisBox.midpoint_def]; linarith [K.lower_lt_upper i]

theorem AxisBox.midpoint_lt_upper {d : ℕ} (K : AxisBox d) (i : Fin d) :
    K.midpoint i < K.upper i := by
  rw [AxisBox.midpoint_def]; linarith [K.lower_lt_upper i]

/-- Dyadic child box indexed by orthant sign vector `σ : Fin d → Bool` (`false` selects the lower
half `[lower i, midpoint i]`, `true` selects the upper half `[midpoint i, upper i]`). -/
noncomputable def AxisBox.child {d : ℕ} (K : AxisBox d) (σ : Fin d → Bool) : AxisBox d where
  lower i := if σ i then K.midpoint i else K.lower i
  upper i := if σ i then K.upper i else K.midpoint i
  lower_lt_upper i := by
    cases h : σ i
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact K.lower_lt_midpoint i
    · simp only [↓reduceIte]; exact K.midpoint_lt_upper i

@[simp, grind =]
theorem AxisBox.child_lower {d : ℕ} (K : AxisBox d) (σ : Fin d → Bool) (i : Fin d) :
    (K.child σ).lower i = if σ i then K.midpoint i else K.lower i := rfl

@[simp, grind =]
theorem AxisBox.child_upper {d : ℕ} (K : AxisBox d) (σ : Fin d → Bool) (i : Fin d) :
    (K.child σ).upper i = if σ i then K.upper i else K.midpoint i := rfl

/-- Distinct orthant codes `σ` produce distinct child boxes. -/
theorem AxisBox.child_injective {d : ℕ} (K : AxisBox d) : Function.Injective K.child := by
  intro σ₁ σ₂ heq
  ext i
  by_contra hne
  have hlow : (K.child σ₁).lower i = (K.child σ₂).lower i := by rw [heq]
  rw [AxisBox.child_lower, AxisBox.child_lower] at hlow
  cases h₁ : σ₁ i <;> cases h₂ : σ₂ i
  · exact absurd (h₁.trans h₂.symm) hne
  · simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte] at hlow
    exact (K.lower_lt_midpoint i).ne hlow
  · simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte] at hlow
    exact (K.lower_lt_midpoint i).ne' hlow
  · exact absurd (h₁.trans h₂.symm) hne

/-- The `Finset` of all `2 ^ d` dyadic children of `K` (bisection in 1D, quad in 2D, octree in 3D).
-/
noncomputable def AxisBox.children {d : ℕ} (K : AxisBox d) : Finset (AxisBox d) :=
  Finset.univ.image K.child

theorem AxisBox.children_def {d : ℕ} (K : AxisBox d) :
    K.children = Finset.univ.image K.child := rfl

@[simp, grind =]
theorem AxisBox.mem_children_iff {d : ℕ} {K C : AxisBox d} :
    C ∈ K.children ↔ ∃ σ : Fin d → Bool, K.child σ = C := by
  simp [AxisBox.children_def]

/-- Every cell `K` has exactly `2 ^ d` dyadic children (`2` in 1D, `4` in 2D, `8` in 3D). -/
@[simp]
theorem AxisBox.card_children {d : ℕ} (K : AxisBox d) : K.children.card = 2 ^ d := by
  rw [AxisBox.children_def, Finset.card_image_of_injective _ K.child_injective, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Distinct dyadic children of `K` have disjoint open interiors. -/
theorem AxisBox.children_disjoint_of_ne {d : ℕ} {K : AxisBox d} {σ₁ σ₂ : Fin d → Bool}
    (h : σ₁ ≠ σ₂) :
    Disjoint ((K.child σ₁).toOpens : Set (EuclideanSpace ℝ (Fin d)))
      ((K.child σ₂).toOpens : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hex : ∃ i, σ₁ i ≠ σ₂ i := by
    by_contra hnot; apply h; ext i; exact Bool.eq_iff_iff.mpr (by
      have hi := not_exists.mp hnot i; rw [not_ne_iff] at hi; simp [hi])
  obtain ⟨i, hi⟩ := hex
  have h₁ := (AxisBox.mem_toOpens_iff.mp hx₁) i
  have h₂ := (AxisBox.mem_toOpens_iff.mp hx₂) i
  rw [AxisBox.child_lower, AxisBox.child_upper] at h₁ h₂
  cases hs₁ : σ₁ i <;> cases hs₂ : σ₂ i
  · exact absurd (hs₁.trans hs₂.symm) hi
  · simp only [hs₁, hs₂, Bool.false_eq_true, ↓reduceIte] at h₁ h₂; linarith
  · simp only [hs₁, hs₂, Bool.false_eq_true, ↓reduceIte] at h₁ h₂; linarith
  · exact absurd (hs₁.trans hs₂.symm) hi

/-- The children finset `K.children` has pairwise disjoint open interiors. -/
theorem AxisBox.hasDisjointInteriors_children {d : ℕ} (K : AxisBox d) :
    HasDisjointInteriors K.children := by
  rw [hasDisjointInteriors_iff]
  intro C₁ h₁ C₂ h₂ hne
  obtain ⟨σ₁, rfl⟩ := AxisBox.mem_children_iff.mp h₁
  obtain ⟨σ₂, rfl⟩ := AxisBox.mem_children_iff.mp h₂
  exact AxisBox.children_disjoint_of_ne fun h ↦ hne (by rw [h])

/-- Every child box's open interior is contained in its parent's open interior. -/
theorem AxisBox.child_toOpens_subset {d : ℕ} (K : AxisBox d) (σ : Fin d → Bool) :
    ((K.child σ).toOpens : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (K.toOpens : Set (EuclideanSpace ℝ (Fin d))) := by
  intro x hx
  rw [SetLike.mem_coe, AxisBox.mem_toOpens_iff] at hx ⊢
  intro i
  have hxi := hx i
  cases hs : σ i <;> simp only [hs, AxisBox.child_lower, AxisBox.child_upper, Bool.false_eq_true,
    ↓reduceIte] at hxi
  · exact ⟨hxi.1, hxi.2.trans (K.midpoint_lt_upper i)⟩
  · exact ⟨(K.lower_lt_midpoint i).trans hxi.1, hxi.2⟩

/-- Each dyadic child has volume `K.volume / 2 ^ d`. -/
theorem AxisBox.volume_child {d : ℕ} (K : AxisBox d) (σ : Fin d → Bool) :
    (K.child σ).volume = K.volume / 2 ^ d := by
  have hside : ∀ i : Fin d, (K.child σ).upper i - (K.child σ).lower i =
      (K.upper i - K.lower i) / 2 := fun i ↦ by
    cases hs : σ i <;> simp only [hs, AxisBox.child_lower, AxisBox.child_upper,
      AxisBox.midpoint_def, Bool.false_eq_true, ↓reduceIte] <;> ring
  rw [AxisBox.volume_def, AxisBox.volume_def]
  simp_rw [hside, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
    ← inv_pow]

/-- Child volumes sum back to the parent cell volume `K.volume`. -/
theorem AxisBox.sum_children_volume {d : ℕ} (K : AxisBox d) :
    ∑ C ∈ K.children, C.volume = K.volume := by
  rw [AxisBox.children_def, Finset.sum_image (fun σ₁ _ σ₂ _ h ↦ K.child_injective h)]
  simp_rw [AxisBox.volume_child, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

/-- In positive spatial dimension `1 ≤ d`, no dyadic child equals its parent. -/
theorem AxisBox.child_ne_self {d : ℕ} (hd : 1 ≤ d) (K : AxisBox d) (σ : Fin d → Bool) :
    K.child σ ≠ K := by
  let i : Fin d := ⟨0, hd⟩
  intro heq
  cases hs : σ i
  · have hup : (K.child σ).upper i = K.upper i := by rw [heq]
    simp only [hs, AxisBox.child_upper, Bool.false_eq_true, ↓reduceIte] at hup
    exact (K.midpoint_lt_upper i).ne hup
  · have hlow : (K.child σ).lower i = K.lower i := by rw [heq]
    simp only [hs, AxisBox.child_lower, ↓reduceIte] at hlow
    exact (K.lower_lt_midpoint i).ne' hlow

/-- One-step dyadic refinement of mesh `T` along marked cells `M`. -/
noncomputable def refineMesh {d : ℕ} (T M : Finset (AxisBox d)) : Finset (AxisBox d) :=
  (T \ M) ∪ M.biUnion AxisBox.children

theorem refineMesh_def {d : ℕ} (T M : Finset (AxisBox d)) :
    refineMesh T M = (T \ M) ∪ M.biUnion AxisBox.children := rfl

@[simp, grind =]
theorem mem_refineMesh_iff {d : ℕ} {T M : Finset (AxisBox d)} {C : AxisBox d} :
    C ∈ refineMesh T M ↔ (C ∈ T ∧ C ∉ M) ∨ ∃ K ∈ M, C ∈ K.children := by
  simp [refineMesh_def]

private lemma disjoint_toOpens_of_mem_children_of_ne {d : ℕ} {T : Finset (AxisBox d)}
    (hT : HasDisjointInteriors T) {K₁ K₂ C : AxisBox d} (h₁ : K₁ ∈ T) (h₂ : K₂ ∈ T)
    (hne : K₁ ≠ K₂) (hC : C ∈ K₁.children) :
    Disjoint (C.toOpens : Set (EuclideanSpace ℝ (Fin d)))
      (K₂.toOpens : Set (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨σ, rfl⟩ := AxisBox.mem_children_iff.mp hC
  exact ((hasDisjointInteriors_iff.mp hT) K₁ h₁ K₂ h₂ hne).mono_left (K₁.child_toOpens_subset σ)

private lemma disjoint_children_of_ne {d : ℕ} {T : Finset (AxisBox d)}
    (hT : HasDisjointInteriors T) {K₁ K₂ : AxisBox d} (h₁ : K₁ ∈ T) (h₂ : K₂ ∈ T)
    (hne : K₁ ≠ K₂) : Disjoint K₁.children K₂.children := by
  rw [Finset.disjoint_left]
  intro C hC₁ hC₂
  obtain ⟨σ₁, rfl⟩ := AxisBox.mem_children_iff.mp hC₁
  obtain ⟨σ₂, hσ₂⟩ := AxisBox.mem_children_iff.mp hC₂
  have hdisj := ((hasDisjointInteriors_iff.mp hT) K₁ h₁ K₂ h₂ hne).mono
    (K₁.child_toOpens_subset σ₁) (hσ₂ ▸ K₂.child_toOpens_subset σ₂)
  obtain ⟨x, hx⟩ := (K₁.child σ₁).nonempty_toOpens
  exact Set.disjoint_left.mp hdisj hx hx

private lemma disjoint_coarse_biUnion_children {d : ℕ} (hd : 1 ≤ d) {T M : Finset (AxisBox d)}
    (hMT : M ⊆ T) (hT : HasDisjointInteriors T) :
    Disjoint T (M.biUnion AxisBox.children) := by
  rw [Finset.disjoint_left]
  intro C hCT hCM
  rw [Finset.mem_biUnion] at hCM
  obtain ⟨K, hKM, hCK⟩ := hCM
  obtain ⟨σ, rfl⟩ := AxisBox.mem_children_iff.mp hCK
  rcases eq_or_ne (K.child σ) K with heq | hne
  · exact K.child_ne_self hd σ heq
  · have hdisj := ((hasDisjointInteriors_iff.mp hT) (K.child σ) hCT K (hMT hKM) hne).mono_right
      (K.child_toOpens_subset σ)
    obtain ⟨x, hx⟩ := (K.child σ).nonempty_toOpens
    exact Set.disjoint_left.mp hdisj hx hx

private lemma disjoint_sdiff_biUnion_children {d : ℕ} {T M : Finset (AxisBox d)}
    (hMT : M ⊆ T) (hT : HasDisjointInteriors T) :
    Disjoint (T \ M) (M.biUnion AxisBox.children) := by
  rw [Finset.disjoint_left]
  intro C hCs hCM
  rw [Finset.mem_sdiff] at hCs
  rw [Finset.mem_biUnion] at hCM
  obtain ⟨K, hKM, hCK⟩ := hCM
  have hne : K ≠ C := fun heq ↦ hCs.2 (heq ▸ hKM)
  have hdisj := disjoint_toOpens_of_mem_children_of_ne hT (hMT hKM) hCs.1 hne hCK
  obtain ⟨x, hx⟩ := C.nonempty_toOpens
  exact Set.disjoint_left.mp hdisj hx hx

private lemma card_biUnion_children {d : ℕ} {T M : Finset (AxisBox d)}
    (hMT : M ⊆ T) (hT : HasDisjointInteriors T) :
    (M.biUnion AxisBox.children).card = 2 ^ d * M.card := by
  rw [Finset.card_biUnion fun K₁ h₁ K₂ h₂ hne ↦ disjoint_children_of_ne hT (hMT h₁) (hMT h₂) hne]
  simp_rw [AxisBox.card_children, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Refining a disjoint-interior mesh preserves pairwise disjoint interiors. -/
theorem hasDisjointInteriors_refineMesh {d : ℕ} {T M : Finset (AxisBox d)}
    (hMT : M ⊆ T) (hT : HasDisjointInteriors T) :
    HasDisjointInteriors (refineMesh T M) := by
  rw [hasDisjointInteriors_iff]
  intro C₁ h₁ C₂ h₂ hne
  rw [mem_refineMesh_iff] at h₁ h₂
  rcases h₁ with ⟨hC₁T, hC₁M⟩ | ⟨K₁, hK₁M, hC₁⟩ <;>
      rcases h₂ with ⟨hC₂T, hC₂M⟩ | ⟨K₂, hK₂M, hC₂⟩
  · exact (hasDisjointInteriors_iff.mp hT) C₁ hC₁T C₂ hC₂T hne
  · exact (disjoint_toOpens_of_mem_children_of_ne hT (hMT hK₂M) hC₁T
      (fun h ↦ hC₁M (h ▸ hK₂M)) hC₂).symm
  · exact disjoint_toOpens_of_mem_children_of_ne hT (hMT hK₁M) hC₂T
      (fun h ↦ hC₂M (h ▸ hK₁M)) hC₁
  · rcases eq_or_ne K₁ K₂ with rfl | hKne
    · exact (hasDisjointInteriors_iff.mp K₁.hasDisjointInteriors_children) C₁ hC₁ C₂ hC₂ hne
    · obtain ⟨σ₁, rfl⟩ := AxisBox.mem_children_iff.mp hC₁
      obtain ⟨σ₂, rfl⟩ := AxisBox.mem_children_iff.mp hC₂
      exact ((hasDisjointInteriors_iff.mp hT) K₁ (hMT hK₁M) K₂ (hMT hK₂M) hKne).mono
        (K₁.child_toOpens_subset σ₁) (K₂.child_toOpens_subset σ₂)

/-- Dyadic mesh refinement preserves the total cell volume `meshTotalVolume`. -/
theorem meshTotalVolume_refineMesh {d : ℕ} {T M : Finset (AxisBox d)}
    (hMT : M ⊆ T) (hT : HasDisjointInteriors T) :
    meshTotalVolume (refineMesh T M) = meshTotalVolume T := by
  rw [meshTotalVolume_def, meshTotalVolume_def, refineMesh_def,
    Finset.sum_union (disjoint_sdiff_biUnion_children hMT hT),
    Finset.sum_biUnion fun K₁ h₁ K₂ h₂ hne ↦ disjoint_children_of_ne hT (hMT h₁) (hMT h₂) hne]
  simp_rw [AxisBox.sum_children_volume]
  exact Finset.sum_sdiff hMT

/-- For `1 ≤ d`, dyadic refinement of `M ⊆ T` is a conforming refinement step in the sense of
`FiniteElement.IsConformingRefinementStep`. -/
theorem isConformingRefinementStep_refineMesh {d : ℕ} (hd : 1 ≤ d) {T M : Finset (AxisBox d)}
    (hMT : M ⊆ T) (hT : HasDisjointInteriors T) :
    FiniteElement.IsConformingRefinementStep T (refineMesh T M) M := by
  have h2le : 2 ≤ 2 ^ d := calc
    2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have hcard_eq : (M.biUnion AxisBox.children).card = 2 ^ d * M.card :=
    card_biUnion_children hMT hT
  refine FiniteElement.isConformingRefinementStep_of_subdivision (Finset.Subset.refl M) hMT
    (disjoint_coarse_biUnion_children hd hMT hT) (refineMesh_def T M) ?_ fun hne ↦ ?_
  · rw [hcard_eq]; nlinarith
  · rw [hcard_eq]; have := Finset.card_pos.mpr hne; nlinarith

/-- Exact cell-count formula after refining `M ⊆ T` in dimension `d`. -/
theorem card_refineMesh {d : ℕ} {T M : Finset (AxisBox d)}
    (hMT : M ⊆ T) (hT : HasDisjointInteriors T) :
    (refineMesh T M).card = T.card + (2 ^ d - 1) * M.card := by
  rw [refineMesh_def, Finset.card_union_of_disjoint (disjoint_sdiff_biUnion_children hMT hT),
    Finset.card_sdiff_of_subset hMT, card_biUnion_children hMT hT]
  have hle : M.card ≤ T.card := Finset.card_le_card hMT
  have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  zify [hle, hpow]
  ring

end DyadicSubdivision

/-! ### 3. Uniform Grids and Repeated Uniform Refinement Counts -/
section UniformGrids

/-- Single cell at multi-index `idx : Fin d → Fin n` of the `n ^ d` uniform Cartesian subdivision of
the hyperrectangle `∏ i, (a i, b i)`. -/
noncomputable def uniformGridCell {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ i, a i < b i)
    (n : ℕ) (hn : 0 < n) (idx : Fin d → Fin n) : AxisBox d where
  lower i := a i + (idx i : ℝ) * ((b i - a i) / n)
  upper i := a i + ((idx i : ℝ) + 1) * ((b i - a i) / n)
  lower_lt_upper i := by
    have hstep : 0 < (b i - a i) / n := div_pos (sub_pos.mpr (hab i)) (Nat.cast_pos.mpr hn)
    linarith

@[simp, grind =]
theorem uniformGridCell_lower {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ i, a i < b i)
    (n : ℕ) (hn : 0 < n) (idx : Fin d → Fin n) (i : Fin d) :
    (uniformGridCell a b hab n hn idx).lower i = a i + (idx i : ℝ) * ((b i - a i) / n) := rfl

@[simp, grind =]
theorem uniformGridCell_upper {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ i, a i < b i)
    (n : ℕ) (hn : 0 < n) (idx : Fin d → Fin n) (i : Fin d) :
    (uniformGridCell a b hab n hn idx).upper i =
      a i + ((idx i : ℝ) + 1) * ((b i - a i) / n) := rfl

theorem uniformGridCell_injective {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ i, a i < b i)
    (n : ℕ) (hn : 0 < n) : Function.Injective (uniformGridCell a b hab n hn) := by
  intro idx₁ idx₂ heq
  ext i
  have hlow : (uniformGridCell a b hab n hn idx₁).lower i =
      (uniformGridCell a b hab n hn idx₂).lower i := by rw [heq]
  simp only [uniformGridCell_lower, add_right_inj] at hlow
  have hstep : (b i - a i) / (n : ℝ) ≠ 0 :=
    (div_pos (sub_pos.mpr (hab i)) (Nat.cast_pos.mpr hn)).ne'
  exact Nat.cast_injective (mul_right_cancel₀ hstep hlow)

theorem uniformGridCell_volume {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ i, a i < b i)
    (n : ℕ) (hn : 0 < n) (idx : Fin d → Fin n) :
    (uniformGridCell a b hab n hn idx).volume = (∏ i : Fin d, (b i - a i)) / (n : ℝ) ^ d := by
  have hside : ∀ i : Fin d,
      (uniformGridCell a b hab n hn idx).upper i - (uniformGridCell a b hab n hn idx).lower i =
        (b i - a i) * (n : ℝ)⁻¹ := fun i ↦ by
    simp only [uniformGridCell_upper, uniformGridCell_lower, div_eq_mul_inv]; ring
  rw [AxisBox.volume_def]
  simp_rw [hside, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, inv_pow,
    ← div_eq_mul_inv]

/-- Uniform Cartesian mesh of `n ^ d` cells partitioning `∏ i, (a i, b i)`. -/
noncomputable def uniformGrid {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ i, a i < b i)
    (n : ℕ) (hn : 0 < n) : Finset (AxisBox d) :=
  Finset.univ.image (uniformGridCell a b hab n hn)

theorem uniformGrid_def {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ i, a i < b i)
    (n : ℕ) (hn : 0 < n) :
    uniformGrid a b hab n hn = Finset.univ.image (uniformGridCell a b hab n hn) := rfl

@[simp, grind =]
theorem mem_uniformGrid_iff {d : ℕ} {a b : Fin d → ℝ} {hab : ∀ i, a i < b i}
    {n : ℕ} {hn : 0 < n} {K : AxisBox d} :
    K ∈ uniformGrid a b hab n hn ↔ ∃ idx : Fin d → Fin n, uniformGridCell a b hab n hn idx = K :=
  by simp [uniformGrid_def]

/-- A uniform Cartesian `n`-per-axis grid in `d` dimensions has `n ^ d` cells. -/
@[simp]
theorem card_uniformGrid {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ i, a i < b i)
    (n : ℕ) (hn : 0 < n) : (uniformGrid a b hab n hn).card = n ^ d := by
  rw [uniformGrid_def, Finset.card_image_of_injective _ (uniformGridCell_injective a b hab n hn),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Cells in `uniformGrid` have pairwise disjoint open interiors. -/
theorem hasDisjointInteriors_uniformGrid {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ i, a i < b i)
    (n : ℕ) (hn : 0 < n) : HasDisjointInteriors (uniformGrid a b hab n hn) := by
  rw [hasDisjointInteriors_iff]
  intro K₁ h₁ K₂ h₂ hne
  obtain ⟨idx₁, rfl⟩ := mem_uniformGrid_iff.mp h₁
  obtain ⟨idx₂, rfl⟩ := mem_uniformGrid_iff.mp h₂
  have hex : ∃ i, idx₁ i ≠ idx₂ i := by
    by_contra hnot; apply hne; congr 1; funext i; by_contra hni; exact hnot ⟨i, hni⟩
  obtain ⟨i, hi⟩ := hex
  have hstep : 0 < (b i - a i) / (n : ℝ) := div_pos (sub_pos.mpr (hab i)) (Nat.cast_pos.mpr hn)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have h₁i := (AxisBox.mem_toOpens_iff.mp hx₁) i
  have h₂i := (AxisBox.mem_toOpens_iff.mp hx₂) i
  simp only [uniformGridCell_lower, uniformGridCell_upper] at h₁i h₂i
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
  · have hcast : ((idx₁ i : ℕ) : ℝ) + 1 ≤ ((idx₂ i : ℕ) : ℝ) := by exact_mod_cast hlt
    have hmul : (((idx₁ i : ℕ) : ℝ) + 1) * ((b i - a i) / n) ≤
        ((idx₂ i : ℕ) : ℝ) * ((b i - a i) / n) := mul_le_mul_of_nonneg_right hcast hstep.le
    linarith
  · have hcast : ((idx₂ i : ℕ) : ℝ) + 1 ≤ ((idx₁ i : ℕ) : ℝ) := by exact_mod_cast hgt
    have hmul : (((idx₂ i : ℕ) : ℝ) + 1) * ((b i - a i) / n) ≤
        ((idx₁ i : ℕ) : ℝ) * ((b i - a i) / n) := mul_le_mul_of_nonneg_right hcast hstep.le
    linarith

/-- Total volume of `uniformGrid a b hab n hn` equals `∏ i, (b i - a i)`. -/
theorem meshTotalVolume_uniformGrid {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ i, a i < b i)
    (n : ℕ) (hn : 0 < n) :
    meshTotalVolume (uniformGrid a b hab n hn) = ∏ i : Fin d, (b i - a i) := by
  rw [meshTotalVolume_def, uniformGrid_def,
    Finset.sum_image fun idx₁ _ idx₂ _ h ↦ uniformGridCell_injective a b hab n hn h]
  simp_rw [uniformGridCell_volume, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  have hne : ((n : ℝ) ^ d) ≠ 0 := pow_ne_zero d (Nat.cast_pos.mpr hn).ne'
  field_simp

private lemma hasDisjointInteriors_fullRefine_iterate {d : ℕ} (T₀ : Finset (AxisBox d))
    (hT₀ : HasDisjointInteriors T₀) (L : ℕ) :
    HasDisjointInteriors ((fun T ↦ refineMesh T T)^[L] T₀) := by
  induction L with
  | zero => exact hT₀
  | succ L ih =>
    rw [Function.iterate_succ_apply']
    exact hasDisjointInteriors_refineMesh (Finset.Subset.refl _) ih

/-- Repeated full dyadic refinement `L` times multiplies cell count by `(2 ^ d) ^ L`. -/
theorem card_fullRefine_iterate {d : ℕ} {T₀ : Finset (AxisBox d)}
    (hT₀ : HasDisjointInteriors T₀) (L : ℕ) :
    ((fun T ↦ refineMesh T T)^[L] T₀).card = T₀.card * (2 ^ d) ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Function.iterate_succ_apply',
      card_refineMesh (Finset.Subset.refl _) (hasDisjointInteriors_fullRefine_iterate T₀ hT₀ L), ih,
      pow_succ]
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    zify [hpow]
    ring

/-- Iterating full dyadic refinement `L` times from a `n ^ d` uniform grid produces `n ^ d * (2 ^
d) ^ L` cells. -/
theorem card_refineMesh_uniform_iterate {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ i, a i < b i)
    (n : ℕ) (hn : 0 < n) (L : ℕ) :
    ((fun T ↦ refineMesh T T)^[L] (uniformGrid a b hab n hn)).card = n ^ d * (2 ^ d) ^ L := by
  rw [card_fullRefine_iterate (hasDisjointInteriors_uniformGrid a b hab n hn), card_uniformGrid]

end UniformGrids

/-! ### 4. Non-Strict Maximum-Threshold Marking -/
section ThresholdMarking

variable {α : Type*}

/-- Non-strict maximum-threshold marking rule: select `K ∈ T` satisfying
`τ * FiniteElement.maxIndicator T η ≤ η K`. -/
noncomputable def thresholdMark (T : Finset α) (η : α → ℝ) (τ : ℝ) : Finset α :=
  T.filter fun K ↦ τ * FiniteElement.maxIndicator T η ≤ η K

theorem thresholdMark_def (T : Finset α) (η : α → ℝ) (τ : ℝ) :
    thresholdMark T η τ = T.filter (fun K ↦ τ * FiniteElement.maxIndicator T η ≤ η K) := rfl

@[simp, grind =]
theorem mem_thresholdMark {T : Finset α} {η : α → ℝ} {τ : ℝ} {K : α} :
    K ∈ thresholdMark T η τ ↔ K ∈ T ∧ τ * FiniteElement.maxIndicator T η ≤ η K := by
  simp [thresholdMark_def]

@[simp]
theorem thresholdMark_empty (η : α → ℝ) (τ : ℝ) :
    thresholdMark (∅ : Finset α) η τ = ∅ := by
  simp [thresholdMark_def]

/-- Every element selected by `thresholdMark` lies in `T`. -/
theorem thresholdMark_subset (T : Finset α) (η : α → ℝ) (τ : ℝ) :
    thresholdMark T η τ ⊆ T :=
  Finset.filter_subset _ _

/-- Strict global threshold marking is always a subset of non-strict `thresholdMark`. -/
theorem globalThresholdMark_subset_thresholdMark (T : Finset α) (η : α → ℝ) (τ : ℝ) :
    FiniteElement.globalThresholdMark T η τ ⊆ thresholdMark T η τ := by
  intro K hK
  rw [FiniteElement.mem_globalThresholdMark] at hK
  rw [mem_thresholdMark]
  exact ⟨hK.1, hK.2.le⟩

/-- On a nonempty mesh with nonnegative indicators and `τ ≤ 1`, `thresholdMark` is nonempty
(since any maximizer of `η` is marked). -/
theorem thresholdMark_nonempty {T : Finset α} {η : α → ℝ} {τ : ℝ}
    (hT : T.Nonempty) (hη : ∀ K ∈ T, 0 ≤ η K) (hτ : τ ≤ 1) :
    (thresholdMark T η τ).Nonempty := by
  obtain ⟨K₀, hK₀, heq⟩ := FiniteElement.exists_mem_eq_maxIndicator (η := η) hT
  have hmax : 0 ≤ FiniteElement.maxIndicator T η := FiniteElement.maxIndicator_nonneg hη
  refine ⟨K₀, mem_thresholdMark.mpr ⟨hK₀, ?_⟩⟩
  rw [heq]
  simpa using mul_le_mul_of_nonneg_right hτ hmax

/-- When `FiniteElement.maxIndicator T η = 0` and indicators are nonnegative, `thresholdMark`
marks every cell of `T`. -/
theorem thresholdMark_eq_self_of_maxIndicator_eq_zero {T : Finset α} {η : α → ℝ} (τ : ℝ)
    (hη : ∀ K ∈ T, 0 ≤ η K) (hmax : FiniteElement.maxIndicator T η = 0) :
    thresholdMark T η τ = T := by
  ext K
  rw [mem_thresholdMark]
  exact ⟨fun h ↦ h.1, fun hK ↦ ⟨hK, by rw [hmax, mul_zero]; exact hη K hK⟩⟩

/-- Non-strict threshold marking is antitone in `τ` whenever `0 ≤ FiniteElement.maxIndicator T η`.
-/
theorem thresholdMark_anti {T : Finset α} {η : α → ℝ} (hη : 0 ≤ FiniteElement.maxIndicator T η)
    {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) : thresholdMark T η τ₂ ⊆ thresholdMark T η τ₁ := by
  intro K hK
  rw [mem_thresholdMark] at hK ⊢
  exact ⟨hK.1, (mul_le_mul_of_nonneg_right hτ hη).trans hK.2⟩

private lemma maxIndicator_const_mul {T : Finset α} {η : α → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    FiniteElement.maxIndicator T (fun K ↦ c * η K) = c * FiniteElement.maxIndicator T η := by
  by_cases hT : T.Nonempty
  · apply le_antisymm
    · rw [FiniteElement.maxIndicator_le_iff hT]
      intro K hK
      exact mul_le_mul_of_nonneg_left (FiniteElement.le_maxIndicator hK) hc
    · obtain ⟨K₀, hK₀, heq⟩ := FiniteElement.exists_mem_eq_maxIndicator (η := η) hT
      rw [← heq]
      exact FiniteElement.le_maxIndicator (η := fun K ↦ c * η K) hK₀
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT, FiniteElement.maxIndicator_empty,
      FiniteElement.maxIndicator_empty, mul_zero]

/-- Positive scaling of the indicator field leaves `thresholdMark` invariant. -/
theorem thresholdMark_const_mul (T : Finset α) (η : α → ℝ) (τ : ℝ) {c : ℝ} (hc : 0 < c) :
    thresholdMark T (fun K ↦ c * η K) τ = thresholdMark T η τ := by
  ext K
  rw [mem_thresholdMark, mem_thresholdMark, maxIndicator_const_mul hc.le]
  refine and_congr_right fun _ ↦ ?_
  rw [← mul_assoc, mul_comm τ c, mul_assoc, mul_le_mul_iff_right₀ hc]

/-- Non-strict threshold marking with `τ ≤ 1` and nonnegative indicators satisfies Dörfler bulk
marking with parameter `1 / (1 + (T.card - 1) * τ ^ 2)`. -/
theorem isDorflerMarked_thresholdMark {T : Finset α} {η : α → ℝ} {τ : ℝ}
    (hη : ∀ K ∈ T, 0 ≤ η K) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    FiniteElement.IsDorflerMarked T (thresholdMark T η τ) η
      (1 / (1 + ((T.card - 1 : ℕ) : ℝ) * τ ^ 2)) := by
  classical
  rw [FiniteElement.isDorflerMarked_iff]
  refine ⟨thresholdMark_subset T η τ, ?_⟩
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  set M := thresholdMark T η τ
  by_cases hpos : 0 < FiniteElement.maxIndicator T η
  · obtain ⟨K₀, hK₀T, hK₀eq⟩ := FiniteElement.exists_mem_eq_maxIndicator (η := η)
      (FiniteElement.nonempty_of_maxIndicator_pos hpos)
    have hK₀M : K₀ ∈ M := by
      rw [mem_thresholdMark, hK₀eq]
      exact ⟨hK₀T, by simpa using mul_le_mul_of_nonneg_right hτ1 hpos.le⟩
    have hMsub : M ⊆ T := thresholdMark_subset T η τ
    have hMsum : (FiniteElement.maxIndicator T η) ^ 2 ≤ ∑ K ∈ M, (η K) ^ 2 :=
      hK₀eq ▸ Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hK₀M
    have hcard : ((T \ M).card : ℝ) ≤ ((T.card - 1 : ℕ) : ℝ) := by
      rw [Finset.card_sdiff_of_subset hMsub]
      exact Nat.cast_le.mpr (Nat.sub_le_sub_left (Finset.card_pos.mpr ⟨K₀, hK₀M⟩) T.card)
    have hsdiff : ∑ K ∈ T \ M, (η K) ^ 2 ≤
        ((T \ M).card : ℝ) * (τ * FiniteElement.maxIndicator T η) ^ 2 :=
      (Finset.sum_le_sum (g := fun _ ↦ (τ * FiniteElement.maxIndicator T η) ^ 2) fun K hK ↦ by
        rw [Finset.mem_sdiff, mem_thresholdMark] at hK
        have hlt : η K < τ * FiniteElement.maxIndicator T η :=
          lt_of_not_ge fun h ↦ hK.2 ⟨hK.1, h⟩
        exact pow_le_pow_left₀ (hη K hK.1) hlt.le 2).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    have hsplit : ∑ K ∈ T, (η K) ^ 2 = ∑ K ∈ M, (η K) ^ 2 + ∑ K ∈ T \ M, (η K) ^ 2 := by
      rw [← Finset.sum_sdiff hMsub, add_comm]
    have hprod_nn : 0 ≤ τ * FiniteElement.maxIndicator T η := mul_nonneg hτ0 hpos.le
    have h1 := mul_le_mul_of_nonneg_right hcard (sq_nonneg (τ * FiniteElement.maxIndicator T η))
    have h2 : ((T.card - 1 : ℕ) : ℝ) * (τ * FiniteElement.maxIndicator T η) ^ 2 ≤
        ((T.card - 1 : ℕ) : ℝ) * τ ^ 2 * ∑ K ∈ M, (η K) ^ 2 := by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hMsum (by positivity)
    linarith [hprod_nn]
  · have hz : ∀ K ∈ T, η K = 0 := fun K hK ↦
      le_antisymm ((FiniteElement.le_maxIndicator hK).trans (le_of_not_gt hpos)) (hη K hK)
    rw [Finset.sum_eq_zero fun K hK ↦ by simp [hz K hK],
      Finset.sum_eq_zero fun K hK ↦ by simp [hz K (thresholdMark_subset T η τ hK)], mul_zero]

/-- Separation witness between non-strict `thresholdMark` and strict
`FiniteElement.globalThresholdMark`: at `τ = 0.60` on `η = ![5, 3]`, both elements are marked by
`thresholdMark` whereas only `{0}` is marked by `globalThresholdMark`; at `τ = 1`, `thresholdMark`
still marks `{0}` while `globalThresholdMark` is empty. -/
theorem exists_thresholdMark_vs_globalThresholdMark_gap :
    ∃ (T : Finset (Fin 2)) (η : Fin 2 → ℝ),
      thresholdMark T η 0.60 = {0, 1} ∧
      FiniteElement.globalThresholdMark T η 0.60 = {0} ∧
      thresholdMark T η 1 = {0} ∧
      FiniteElement.globalThresholdMark T η 1 = ∅ := by
  let T : Finset (Fin 2) := Finset.univ
  let η : Fin 2 → ℝ := ![5, 3]
  have hmax : FiniteElement.maxIndicator T η = 5 := by
    apply le_antisymm
    · rw [FiniteElement.maxIndicator_le_iff ⟨0, Finset.mem_univ 0⟩]
      intro i _; fin_cases i <;> norm_num [η]
    · have h0 := FiniteElement.le_maxIndicator (T := T) (η := η) (Finset.mem_univ 0)
      norm_num [η] at h0
      exact h0
  refine ⟨T, η, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [T, η, hmax] <;> norm_num

end ThresholdMarking

/-! ### 5. Greedy Decreasing-Sort Dörfler Marking and Cardinality Optimality -/
section GreedyDorflerMarking

variable {α : Type*}

/-- Greedy decreasing-sort Dörfler marking: sort `T.toList` in nonincreasing order of `(η K) ^ 2`
using `List.mergeSort` and take the minimal prefix whose squared indicator sum is at least
`θ * ∑ K ∈ T, (η K) ^ 2` (defaulting to all of `T` when `1 < θ` prevents reaching the bound). -/
noncomputable def greedyDorflerMark (T : Finset α) (η : α → ℝ) (θ : ℝ) : Finset α :=
  let L := T.toList.mergeSort (fun K₁ K₂ ↦ decide ((η K₂) ^ 2 ≤ (η K₁) ^ 2))
  let target := θ * ∑ K ∈ T, (η K) ^ 2
  let k := Nat.find (⟨L.length, Or.inl rfl⟩ :
    ∃ m : ℕ, m = L.length ∨ target ≤ ((L.take m).map (fun K ↦ (η K) ^ 2)).sum)
  ⟨↑(L.take k), (T.nodup_toList.perm (List.mergeSort_perm _ _).symm).take⟩

theorem greedyDorflerMark_def (T : Finset α) (η : α → ℝ) (θ : ℝ) :
    greedyDorflerMark T η θ =
      let L := T.toList.mergeSort (fun K₁ K₂ ↦ decide ((η K₂) ^ 2 ≤ (η K₁) ^ 2))
      let target := θ * ∑ K ∈ T, (η K) ^ 2
      let k := Nat.find (⟨L.length, Or.inl rfl⟩ :
        ∃ m : ℕ, m = L.length ∨ target ≤ ((L.take m).map (fun K ↦ (η K) ^ 2)).sum)
      ⟨↑(L.take k), (T.nodup_toList.perm (List.mergeSort_perm _ _).symm).take⟩ := rfl

private lemma mergeSort_sq_perm (T : Finset α) (η : α → ℝ) :
    (T.toList.mergeSort (fun K₁ K₂ ↦ decide ((η K₂) ^ 2 ≤ (η K₁) ^ 2))).Perm T.toList :=
  List.mergeSort_perm T.toList _

private lemma mergeSort_sq_pairwise (T : Finset α) (η : α → ℝ) :
    (T.toList.mergeSort (fun K₁ K₂ ↦ decide ((η K₂) ^ 2 ≤ (η K₁) ^ 2))).Pairwise
      (fun K₁ K₂ ↦ (η K₂) ^ 2 ≤ (η K₁) ^ 2) := by
  have hpw := List.pairwise_mergeSort
    (le := fun K₁ K₂ : α ↦ decide ((η K₂) ^ 2 ≤ (η K₁) ^ 2))
    (fun _ _ _ h₁ h₂ ↦ by
      simp only [decide_eq_true_eq] at h₁ h₂ ⊢
      exact le_trans h₂ h₁)
    (fun a b ↦ by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total ((η b) ^ 2) ((η a) ^ 2))
    T.toList
  exact hpw.imp fun h ↦ of_decide_eq_true h

private lemma sum_sq_list_perm_finset (T : Finset α) (η : α → ℝ)
    {L : List α} (hL : L.Perm T.toList) :
    (L.map (fun K ↦ (η K) ^ 2)).sum = ∑ K ∈ T, (η K) ^ 2 := by
  have hmap : (L.map (fun K ↦ (η K) ^ 2)).Perm (T.toList.map (fun K ↦ (η K) ^ 2)) := hL.map _
  rw [hmap.sum_eq, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private lemma list_take_eq_take_sub_one_append {l : List α} {k : ℕ}
    (hk0 : 0 < k) (hkle : k ≤ l.length) :
    l.take k = l.take (k - 1) ++ [l[k - 1]] := by
  cases k with
  | zero => exact absurd hk0 (lt_irrefl 0)
  | succ m =>
    change l.take (m + 1) = l.take m ++ [l[m]]
    rw [List.take_add_one, List.getElem?_eq_getElem (Nat.lt_of_succ_le hkle), Option.toList_some]

private lemma sum_sq_take_k_eq_sum_greedyDorfler (T : Finset α) (η : α → ℝ) (θ : ℝ) :
    let L := T.toList.mergeSort (fun K₁ K₂ ↦ decide ((η K₂) ^ 2 ≤ (η K₁) ^ 2))
    let target := θ * ∑ K ∈ T, (η K) ^ 2
    let k := Nat.find (⟨L.length, Or.inl rfl⟩ :
      ∃ m : ℕ, m = L.length ∨ target ≤ ((L.take m).map (fun K ↦ (η K) ^ 2)).sum)
    ∑ K ∈ greedyDorflerMark T η θ, (η K) ^ 2 = ((L.take k).map (fun K ↦ (η K) ^ 2)).sum := by
  rfl

/-- Every element selected by `greedyDorflerMark` belongs to `T`. -/
theorem greedyDorflerMark_subset (T : Finset α) (η : α → ℝ) (θ : ℝ) :
    greedyDorflerMark T η θ ⊆ T := by
  intro K hK
  rw [greedyDorflerMark_def] at hK
  change K ∈ (T.toList.mergeSort _).take _ at hK
  exact Finset.mem_toList.mp ((mergeSort_sq_perm T η).mem_iff.mp (List.mem_of_mem_take hK))

/-- For any `θ ≤ 1`, `greedyDorflerMark T η θ` satisfies `FiniteElement.IsDorflerMarked`. -/
theorem isDorflerMarked_greedyDorflerMark {T : Finset α} {η : α → ℝ} {θ : ℝ} (hθ : θ ≤ 1) :
    FiniteElement.IsDorflerMarked T (greedyDorflerMark T η θ) η θ := by
  rw [FiniteElement.isDorflerMarked_iff]
  refine ⟨greedyDorflerMark_subset T η θ, ?_⟩
  let L := T.toList.mergeSort (fun K₁ K₂ ↦ decide ((η K₂) ^ 2 ≤ (η K₁) ^ 2))
  let target := θ * ∑ K ∈ T, (η K) ^ 2
  let k := Nat.find (⟨L.length, Or.inl rfl⟩ :
    ∃ m : ℕ, m = L.length ∨ target ≤ ((L.take m).map (fun K ↦ (η K) ^ 2)).sum)
  change target ≤ ∑ K ∈ greedyDorflerMark T η θ, (η K) ^ 2
  rw [sum_sq_take_k_eq_sum_greedyDorfler]
  change target ≤ ((L.take k).map (fun K ↦ (η K) ^ 2)).sum
  have hspec : k = L.length ∨ target ≤ ((L.take k).map (fun K ↦ (η K) ^ 2)).sum :=
    Nat.find_spec (⟨L.length, Or.inl rfl⟩ :
      ∃ m : ℕ, m = L.length ∨ target ≤ ((L.take m).map (fun K ↦ (η K) ^ 2)).sum)
  rcases hspec with hlen | hle
  · rw [hlen, List.take_length, sum_sq_list_perm_finset T η (mergeSort_sq_perm T η)]
    have hnn : 0 ≤ ∑ K ∈ T, (η K) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    simpa [target] using mul_le_mul_of_nonneg_right hθ hnn
  · exact hle

/-- Whenever `0 < θ` and total squared indicator mass is positive, `greedyDorflerMark` is
nonempty. -/
theorem greedyDorflerMark_nonempty {T : Finset α} {η : α → ℝ} {θ : ℝ}
    (hθ : 0 < θ) (hsum : 0 < ∑ K ∈ T, (η K) ^ 2) : (greedyDorflerMark T η θ).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  let L := T.toList.mergeSort (fun K₁ K₂ ↦ decide ((η K₂) ^ 2 ≤ (η K₁) ^ 2))
  let target := θ * ∑ K ∈ T, (η K) ^ 2
  let k := Nat.find (⟨L.length, Or.inl rfl⟩ :
    ∃ m : ℕ, m = L.length ∨ target ≤ ((L.take m).map (fun K ↦ (η K) ^ 2)).sum)
  have hk_le : k ≤ L.length := Nat.find_min' _ (Or.inl rfl)
  have hcard : (greedyDorflerMark T η θ).card = k := by
    change (L.take k).length = k
    exact List.length_take_of_le hk_le
  have hk0 : k = 0 := by rw [← hcard, hemp, Finset.card_empty]
  have hspec : k = L.length ∨ target ≤ ((L.take k).map (fun K ↦ (η K) ^ 2)).sum :=
    Nat.find_spec (⟨L.length, Or.inl rfl⟩ :
      ∃ m : ℕ, m = L.length ∨ target ≤ ((L.take m).map (fun K ↦ (η K) ^ 2)).sum)
  rw [hk0] at hspec
  rcases hspec with hlen | hle
  · have hT0 : T = ∅ := by
      rw [← Finset.card_eq_zero, ← Finset.length_toList, ← (mergeSort_sq_perm T η).length_eq]
      exact hlen.symm
    rw [hT0, Finset.sum_empty] at hsum
    exact lt_irrefl 0 hsum
  · simp only [List.take_zero, List.map_nil, List.sum_nil] at hle
    linarith [mul_pos hθ hsum]

private lemma pairwise_append_last_le_of_take {l : List α} {r : α → α → Prop}
    (hp : l.Pairwise r) {k : ℕ} (hk0 : 0 < k) (hk_le : k ≤ l.length) :
    (∀ a ∈ l.take k, a = l[k - 1] ∨ r a l[k - 1]) ∧
      (∀ b ∈ l.drop k, r l[k - 1] b) := by
  have hk1 : k - 1 < l.length := by omega
  have hsplit : l = l.take (k - 1) ++ l[k - 1] :: l.drop k := by
    conv_lhs => rw [← List.take_append_drop (k - 1) l]
    congr 1
    rw [List.drop_eq_getElem_cons hk1, show k - 1 + 1 = k by omega]
  have hp' : (l.take (k - 1) ++ l[k - 1] :: l.drop k).Pairwise r := hsplit ▸ hp
  rw [List.pairwise_append] at hp'
  obtain ⟨_, hp2, hcross⟩ := hp'
  rw [List.pairwise_cons] at hp2
  have htake : l.take k = l.take (k - 1) ++ [l[k - 1]] :=
    list_take_eq_take_sub_one_append hk0 hk_le
  refine ⟨fun a ha ↦ ?_, hp2.1⟩
  rw [htake, List.mem_append, List.mem_singleton] at ha
  rcases ha with ha | rfl
  · exact Or.inr (hcross a ha l[k - 1] (by simp))
  · exact Or.inl rfl

/-- **Cardinality optimality of `greedyDorflerMark`**: for every subset `M'` satisfying
`FiniteElement.IsDorflerMarked T M' η θ`, `(greedyDorflerMark T η θ).card ≤ M'.card`. -/
theorem card_greedyDorflerMark_le_of_isDorflerMarked {T M' : Finset α} {η : α → ℝ} {θ : ℝ}
    (hM' : FiniteElement.IsDorflerMarked T M' η θ) :
    (greedyDorflerMark T η θ).card ≤ M'.card := by
  classical
  set P := greedyDorflerMark T η θ
  by_cases hP : P.Nonempty
  · by_contra hlt
    push Not at hlt
    let L := T.toList.mergeSort (fun K₁ K₂ ↦ decide ((η K₂) ^ 2 ≤ (η K₁) ^ 2))
    let k := Nat.find (⟨L.length, Or.inl rfl⟩ :
      ∃ m : ℕ, m = L.length ∨ θ * ∑ K ∈ T, (η K) ^ 2 ≤ ((L.take m).map (fun K ↦ (η K) ^ 2)).sum)
    have hk_le : k ≤ L.length := Nat.find_min' _ (Or.inl rfl)
    have hcard : P.card = k := by
      change (L.take k).length = k
      exact List.length_take_of_le hk_le
    have hk_pos : 0 < k := by rw [← hcard]; exact Finset.card_pos.mpr hP
    have hdrop_lt : ((L.take (k - 1)).map (fun K ↦ (η K) ^ 2)).sum <
        θ * ∑ K ∈ T, (η K) ^ 2 := by
      have hnot := Nat.find_min (⟨L.length, Or.inl rfl⟩ :
        ∃ m : ℕ, m = L.length ∨
          θ * ∑ K ∈ T, (η K) ^ 2 ≤ ((L.take m).map (fun K ↦ (η K) ^ 2)).sum)
        (Nat.sub_lt hk_pos zero_lt_one)
      push Not at hnot
      exact hnot.2
    have hpw : L.Pairwise (fun K₁ K₂ ↦ (η K₂) ^ 2 ≤ (η K₁) ^ 2) := mergeSort_sq_pairwise T η
    obtain ⟨htake_ge, hdrop_le⟩ := pairwise_append_last_le_of_take hpw hk_pos hk_le
    let c : ℝ := (η L[k - 1]) ^ 2
    have hc_nn : 0 ≤ c := sq_nonneg _
    have hP_ge : ∀ a ∈ P, c ≤ (η a) ^ 2 := fun a ha ↦ by
      have haL : a ∈ L.take k := ha
      rcases htake_ge a haL with rfl | hrel
      · exact le_rfl
      · exact hrel
    have hM'_le : ∀ b ∈ M' \ P, (η b) ^ 2 ≤ c := fun b hb ↦ by
      rw [Finset.mem_sdiff] at hb
      have hbL : b ∈ L := (mergeSort_sq_perm T η).mem_iff.mpr
        (Finset.mem_toList.mpr ((FiniteElement.isDorflerMarked_iff.mp hM').1 hb.1))
      rw [← List.take_append_drop k L, List.mem_append] at hbL
      rcases hbL with hbt | hbd
      · exact absurd hbt hb.2
      · exact hdrop_le b hbd
    have hcard_diff : (M' \ P).card + 1 ≤ (P \ M').card := by
      have h1 := Finset.card_sdiff_add_card_inter P M'
      have h2 := Finset.card_sdiff_add_card_inter M' P
      rw [Finset.inter_comm] at h2
      omega
    have hsum_P_eq : ∑ K ∈ P, (η K) ^ 2 =
        ((L.take (k - 1)).map (fun K ↦ (η K) ^ 2)).sum + c := by
      change ∑ K ∈ greedyDorflerMark T η θ, (η K) ^ 2 = _
      rw [sum_sq_take_k_eq_sum_greedyDorfler]
      change ((L.take k).map (fun K ↦ (η K) ^ 2)).sum = _
      rw [list_take_eq_take_sub_one_append hk_pos hk_le, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
    have hM'_sum_le : ∑ K ∈ M', (η K) ^ 2 + c ≤ ∑ K ∈ P, (η K) ^ 2 := by
      have hsdiff_M' : M' \ (P ∩ M') = M' \ P := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
      have hsdiff_P : P \ (P ∩ M') = P \ M' := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
      have hsplitM' : ∑ K ∈ M' \ P, (η K) ^ 2 + ∑ K ∈ P ∩ M', (η K) ^ 2 =
          ∑ K ∈ M', (η K) ^ 2 := by
        rw [← hsdiff_M']
        exact Finset.sum_sdiff Finset.inter_subset_right
      have hsplitP : ∑ K ∈ P \ M', (η K) ^ 2 + ∑ K ∈ P ∩ M', (η K) ^ 2 =
          ∑ K ∈ P, (η K) ^ 2 := by
        rw [← hsdiff_P]
        exact Finset.sum_sdiff Finset.inter_subset_left
      have hs1 : ∑ K ∈ M' \ P, (η K) ^ 2 ≤ ((M' \ P).card : ℝ) * c :=
        (Finset.sum_le_sum fun b hb ↦ hM'_le b hb).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul])
      have hs2 : ((P \ M').card : ℝ) * c ≤ ∑ K ∈ P \ M', (η K) ^ 2 := by
        calc
          ((P \ M').card : ℝ) * c = ∑ _ ∈ P \ M', c := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ a ∈ P \ M', (η a) ^ 2 :=
            Finset.sum_le_sum fun a ha ↦ hP_ge a (Finset.sdiff_subset ha)
      have hcard_mul : (((M' \ P).card : ℝ) + 1) * c ≤ ((P \ M').card : ℝ) * c :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_diff) hc_nn
      linarith
    have hM'_ge : θ * ∑ K ∈ T, (η K) ^ 2 ≤ ∑ K ∈ M', (η K) ^ 2 :=
      (FiniteElement.isDorflerMarked_iff.mp hM').2
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hP, Finset.card_empty]
    exact Nat.zero_le _

/-- **Sharp minimal-prefix characterization** (existence form): if `M = greedyDorflerMark T η θ`
is nonempty, there exists a minimum-indicator element `K₀ ∈ M` whose removal drops the squared sum
strictly below `θ * ∑ K ∈ T, (η K) ^ 2`. -/
theorem exists_mem_erase_sum_sq_lt_of_greedyDorflerMark_nonempty [DecidableEq α]
    {T : Finset α} {η : α → ℝ} {θ : ℝ}
    (hM : (greedyDorflerMark T η θ).Nonempty) :
    ∃ K₀ ∈ greedyDorflerMark T η θ,
      (∀ K ∈ greedyDorflerMark T η θ, (η K₀) ^ 2 ≤ (η K) ^ 2) ∧
      ∑ K ∈ (greedyDorflerMark T η θ).erase K₀, (η K) ^ 2 < θ * ∑ K ∈ T, (η K) ^ 2 := by
  set M := greedyDorflerMark T η θ
  let L := T.toList.mergeSort (fun K₁ K₂ ↦ decide ((η K₂) ^ 2 ≤ (η K₁) ^ 2))
  let k := Nat.find (⟨L.length, Or.inl rfl⟩ :
    ∃ m : ℕ, m = L.length ∨ θ * ∑ K ∈ T, (η K) ^ 2 ≤ ((L.take m).map (fun K ↦ (η K) ^ 2)).sum)
  have hk_le : k ≤ L.length := Nat.find_min' _ (Or.inl rfl)
  have hcard : M.card = k := by
    change (L.take k).length = k
    exact List.length_take_of_le hk_le
  have hk_pos : 0 < k := by rw [← hcard]; exact Finset.card_pos.mpr hM
  have hdrop_lt : ((L.take (k - 1)).map (fun K ↦ (η K) ^ 2)).sum <
      θ * ∑ K ∈ T, (η K) ^ 2 := by
    have hnot := Nat.find_min (⟨L.length, Or.inl rfl⟩ :
      ∃ m : ℕ, m = L.length ∨
        θ * ∑ K ∈ T, (η K) ^ 2 ≤ ((L.take m).map (fun K ↦ (η K) ^ 2)).sum)
      (Nat.sub_lt hk_pos zero_lt_one)
    push Not at hnot
    exact hnot.2
  have htake : L.take k = L.take (k - 1) ++ [L[k - 1]] :=
    list_take_eq_take_sub_one_append hk_pos hk_le
  let K₀ : α := L[k - 1]
  have hK₀M : K₀ ∈ M := by
    have hmem : K₀ ∈ L.take (k - 1) ++ [L[k - 1]] :=
      List.mem_append_right _ (List.mem_singleton.mpr rfl)
    rw [← htake] at hmem
    exact hmem
  have hpw : L.Pairwise (fun K₁ K₂ ↦ (η K₂) ^ 2 ≤ (η K₁) ^ 2) := mergeSort_sq_pairwise T η
  obtain ⟨htake_ge, _⟩ := pairwise_append_last_le_of_take hpw hk_pos hk_le
  have hmin : ∀ K ∈ M, (η K₀) ^ 2 ≤ (η K) ^ 2 := fun K hK ↦ by
    have hKL : K ∈ L.take k := hK
    rcases htake_ge K hKL with rfl | hrel
    · exact le_rfl
    · exact hrel
  have hsum_eq : ∑ K ∈ M, (η K) ^ 2 =
      ((L.take (k - 1)).map (fun K ↦ (η K) ^ 2)).sum + (η K₀) ^ 2 := by
    change ∑ K ∈ greedyDorflerMark T η θ, (η K) ^ 2 = _
    rw [sum_sq_take_k_eq_sum_greedyDorfler]
    change ((L.take k).map (fun K ↦ (η K) ^ 2)).sum = _
    rw [htake, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have herase : ∑ K ∈ M.erase K₀, (η K) ^ 2 + (η K₀) ^ 2 = ∑ K ∈ M, (η K) ^ 2 := by
    rw [add_comm]; exact Finset.add_sum_erase M (fun K ↦ (η K) ^ 2) hK₀M
  refine ⟨K₀, hK₀M, hmin, ?_⟩
  linarith

/-- Removing ANY minimum-squared-indicator element from a nonempty `greedyDorflerMark T η θ` drops
the squared sum strictly below `θ * ∑ K ∈ T, (η K) ^ 2`. -/
theorem sum_sq_erase_lt_of_isMinOn_greedyDorflerMark [DecidableEq α]
    {T : Finset α} {η : α → ℝ} {θ : ℝ}
    (hM : (greedyDorflerMark T η θ).Nonempty) {K₁ : α} (hK₁ : K₁ ∈ greedyDorflerMark T η θ)
    (hmin₁ : ∀ K ∈ greedyDorflerMark T η θ, (η K₁) ^ 2 ≤ (η K) ^ 2) :
    ∑ K ∈ (greedyDorflerMark T η θ).erase K₁, (η K) ^ 2 < θ * ∑ K ∈ T, (η K) ^ 2 := by
  obtain ⟨K₀, hK₀, hmin₀, hlt₀⟩ := exists_mem_erase_sum_sq_lt_of_greedyDorflerMark_nonempty hM
  have heq_sq : (η K₁) ^ 2 = (η K₀) ^ 2 := le_antisymm (hmin₁ K₀ hK₀) (hmin₀ K₁ hK₁)
  have h0 := Finset.add_sum_erase (greedyDorflerMark T η θ) (fun K ↦ (η K) ^ 2) hK₀
  have h1 := Finset.add_sum_erase (greedyDorflerMark T η θ) (fun K ↦ (η K) ^ 2) hK₁
  linarith

end GreedyDorflerMarking

/-! ### 6. Adaptive Loop (Algorithm 1) -/
section AlgorithmOne

/-- Adaptive cell marking strategy used in the solve–estimate–mark–refine loop. -/
inductive MarkingRule
  /-- Non-strict maximum-threshold marking with parameter `τ`. -/
  | threshold (τ : ℝ)
  /-- Greedy decreasing-sort Dörfler bulk marking with parameter `θ`. -/
  | dorfler (θ : ℝ)

instance instNontrivialMarkingRule : Nontrivial MarkingRule :=
  ⟨⟨.threshold 0, .dorfler 0, nofun⟩⟩

/-- Threshold parameter `τ = 0.60` used in the reported experiments. -/
def paperThresholdParam : ℝ := 0.60

theorem paperThresholdParam_def : paperThresholdParam = 0.60 := rfl

/-- Dörfler bulk parameter `ϑ = 0.45` used in the reported experiments. -/
def paperDorflerParam : ℝ := 0.45

theorem paperDorflerParam_def : paperDorflerParam = 0.45 := rfl

/-- Maximum refinement budget `L_max = 5` used in the reported experiments. -/
def paperMaxLevel : ℕ := 5

theorem paperMaxLevel_def : paperMaxLevel = 5 := rfl

/-- Select the marked cell subset of `T` according to `rule`. -/
noncomputable def markMesh {d : ℕ} (T : Finset (AxisBox d)) (η : AxisBox d → ℝ) :
    MarkingRule → Finset (AxisBox d)
  | .threshold τ => thresholdMark T η τ
  | .dorfler θ => greedyDorflerMark T η θ

theorem markMesh_def {d : ℕ} (T : Finset (AxisBox d)) (η : AxisBox d → ℝ) (rule : MarkingRule) :
    markMesh T η rule = match rule with
      | .threshold τ => thresholdMark T η τ
      | .dorfler θ => greedyDorflerMark T η θ := rfl

@[simp, grind =]
theorem markMesh_threshold {d : ℕ} (T : Finset (AxisBox d)) (η : AxisBox d → ℝ) (τ : ℝ) :
    markMesh T η (.threshold τ) = thresholdMark T η τ := rfl

@[simp, grind =]
theorem markMesh_dorfler {d : ℕ} (T : Finset (AxisBox d)) (η : AxisBox d → ℝ) (θ : ℝ) :
    markMesh T η (.dorfler θ) = greedyDorflerMark T η θ := rfl

theorem markMesh_subset {d : ℕ} (T : Finset (AxisBox d)) (η : AxisBox d → ℝ)
    (rule : MarkingRule) : markMesh T η rule ⊆ T := by
  cases rule with
  | threshold τ => exact thresholdMark_subset T η τ
  | dorfler θ => exact greedyDorflerMark_subset T η θ

/-- Single solve–estimate–mark–refine transition on mesh `T`. -/
noncomputable def amrStep {d : ℕ} (T : Finset (AxisBox d)) (η : AxisBox d → ℝ)
    (rule : MarkingRule) : Finset (AxisBox d) :=
  refineMesh T (markMesh T η rule)

theorem amrStep_def {d : ℕ} (T : Finset (AxisBox d)) (η : AxisBox d → ℝ) (rule : MarkingRule) :
    amrStep T η rule = refineMesh T (markMesh T η rule) := rfl

theorem hasDisjointInteriors_amrStep {d : ℕ} {T : Finset (AxisBox d)}
    (hT : HasDisjointInteriors T) (η : AxisBox d → ℝ) (rule : MarkingRule) :
    HasDisjointInteriors (amrStep T η rule) :=
  hasDisjointInteriors_refineMesh (markMesh_subset T η rule) hT

theorem meshTotalVolume_amrStep {d : ℕ} {T : Finset (AxisBox d)}
    (hT : HasDisjointInteriors T) (η : AxisBox d → ℝ) (rule : MarkingRule) :
    meshTotalVolume (amrStep T η rule) = meshTotalVolume T :=
  meshTotalVolume_refineMesh (markMesh_subset T η rule) hT

theorem isConformingRefinementStep_amrStep {d : ℕ} (hd : 1 ≤ d) {T : Finset (AxisBox d)}
    (hT : HasDisjointInteriors T) (η : AxisBox d → ℝ) (rule : MarkingRule) :
    FiniteElement.IsConformingRefinementStep T (amrStep T η rule) (markMesh T η rule) :=
  isConformingRefinementStep_refineMesh hd (markMesh_subset T η rule) hT

/-- Sequence of meshes generated by iterating `amrStep` from `T₀` with level-dependent indicators
`η ℓ`. -/
noncomputable def amrMeshSeq {d : ℕ} (T₀ : Finset (AxisBox d)) (η : ℕ → AxisBox d → ℝ)
    (rule : MarkingRule) : ℕ → Finset (AxisBox d)
  | 0 => T₀
  | ℓ + 1 => amrStep (amrMeshSeq T₀ η rule ℓ) (η ℓ) rule

@[simp, grind =]
theorem amrMeshSeq_zero {d : ℕ} (T₀ : Finset (AxisBox d)) (η : ℕ → AxisBox d → ℝ)
    (rule : MarkingRule) : amrMeshSeq T₀ η rule 0 = T₀ := rfl

@[simp, grind =]
theorem amrMeshSeq_succ {d : ℕ} (T₀ : Finset (AxisBox d)) (η : ℕ → AxisBox d → ℝ)
    (rule : MarkingRule) (ℓ : ℕ) :
    amrMeshSeq T₀ η rule (ℓ + 1) = amrStep (amrMeshSeq T₀ η rule ℓ) (η ℓ) rule := rfl

/-- Bounded `repeat ... until (S ℓ (T ℓ) ≤ ε ∨ ℓ = L_max)` stopping level for the adaptive mesh
refinement loop. Returns `0` when `L_max = 0`, and otherwise the first level `1 ≤ ℓ ≤ L_max` where
`S ℓ (T ℓ) ≤ ε` or `ℓ = L_max`. -/
noncomputable def amrStopLevel {d : ℕ} (T₀ : Finset (AxisBox d)) (η : ℕ → AxisBox d → ℝ)
    (rule : MarkingRule) (S : ℕ → Finset (AxisBox d) → ℝ) (ε : ℝ) (L_max : ℕ) : ℕ :=
  if h0 : L_max = 0 then 0
  else
    let T := amrMeshSeq T₀ η rule
    Nat.find (⟨L_max, Nat.pos_of_ne_zero h0, Or.inr rfl⟩ :
      ∃ ℓ : ℕ, 0 < ℓ ∧ (S ℓ (T ℓ) ≤ ε ∨ ℓ = L_max))

theorem amrStopLevel_def {d : ℕ} (T₀ : Finset (AxisBox d)) (η : ℕ → AxisBox d → ℝ)
    (rule : MarkingRule) (S : ℕ → Finset (AxisBox d) → ℝ) (ε : ℝ) (L_max : ℕ) :
    amrStopLevel T₀ η rule S ε L_max =
      if h0 : L_max = 0 then 0
      else
        let T := amrMeshSeq T₀ η rule
        Nat.find (⟨L_max, Nat.pos_of_ne_zero h0, Or.inr rfl⟩ :
          ∃ ℓ : ℕ, 0 < ℓ ∧ (S ℓ (T ℓ) ≤ ε ∨ ℓ = L_max)) := rfl

@[simp]
theorem amrStopLevel_zero {d : ℕ} (T₀ : Finset (AxisBox d)) (η : ℕ → AxisBox d → ℝ)
    (rule : MarkingRule) (S : ℕ → Finset (AxisBox d) → ℝ) (ε : ℝ) :
    amrStopLevel T₀ η rule S ε 0 = 0 := by
  rw [amrStopLevel_def]; exact dite_eq_left rfl

theorem amrStopLevel_pos {d : ℕ} (T₀ : Finset (AxisBox d)) (η : ℕ → AxisBox d → ℝ)
    (rule : MarkingRule) (S : ℕ → Finset (AxisBox d) → ℝ) (ε : ℝ) {L_max : ℕ}
    (hL : 0 < L_max) : 0 < amrStopLevel T₀ η rule S ε L_max := by
  rw [amrStopLevel_def, dite_eq_right (Nat.ne_of_gt hL)]
  exact (Nat.find_spec (⟨L_max, hL, Or.inr rfl⟩ :
    ∃ ℓ : ℕ, 0 < ℓ ∧ (S ℓ (amrMeshSeq T₀ η rule ℓ) ≤ ε ∨ ℓ = L_max))).1

/-- Stopping level never exceeds `L_max`. -/
theorem amrStopLevel_le {d : ℕ} (T₀ : Finset (AxisBox d)) (η : ℕ → AxisBox d → ℝ)
    (rule : MarkingRule) (S : ℕ → Finset (AxisBox d) → ℝ) (ε : ℝ) (L_max : ℕ) :
    amrStopLevel T₀ η rule S ε L_max ≤ L_max := by
  rw [amrStopLevel_def]
  split_ifs with h0
  · subst h0; exact le_rfl
  · exact Nat.find_min' _ ⟨Nat.pos_of_ne_zero h0, Or.inr rfl⟩

/-- At `L = amrStopLevel`, either the stopping diagnostic `S L (T L) ≤ ε` holds or the budget
`L = L_max` is reached. -/
theorem amrStopLevel_stop_cond {d : ℕ} (T₀ : Finset (AxisBox d)) (η : ℕ → AxisBox d → ℝ)
    (rule : MarkingRule) (S : ℕ → Finset (AxisBox d) → ℝ) (ε : ℝ) (L_max : ℕ) :
    let L := amrStopLevel T₀ η rule S ε L_max
    S L (amrMeshSeq T₀ η rule L) ≤ ε ∨ L = L_max := by
  rw [amrStopLevel_def]
  split_ifs with h0
  · exact Or.inr h0.symm
  · exact (Nat.find_spec (⟨L_max, Nat.pos_of_ne_zero h0, Or.inr rfl⟩ :
      ∃ ℓ : ℕ, 0 < ℓ ∧ (S ℓ (amrMeshSeq T₀ η rule ℓ) ≤ ε ∨ ℓ = L_max))).2

/-- Every mesh in `amrMeshSeq` preserves pairwise disjoint cell interiors. -/
theorem hasDisjointInteriors_amrMeshSeq {d : ℕ} {T₀ : Finset (AxisBox d)}
    (hT₀ : HasDisjointInteriors T₀) (η : ℕ → AxisBox d → ℝ) (rule : MarkingRule) (ℓ : ℕ) :
    HasDisjointInteriors (amrMeshSeq T₀ η rule ℓ) := by
  induction ℓ with
  | zero => exact hT₀
  | succ ℓ ih => exact hasDisjointInteriors_amrStep ih (η ℓ) rule

/-- Every mesh in `amrMeshSeq` preserves total domain volume `meshTotalVolume`. -/
theorem meshTotalVolume_amrMeshSeq {d : ℕ} {T₀ : Finset (AxisBox d)}
    (hT₀ : HasDisjointInteriors T₀) (η : ℕ → AxisBox d → ℝ) (rule : MarkingRule) (ℓ : ℕ) :
    meshTotalVolume (amrMeshSeq T₀ η rule ℓ) = meshTotalVolume T₀ := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => rw [amrMeshSeq_succ, meshTotalVolume_amrStep
      (hasDisjointInteriors_amrMeshSeq hT₀ η rule ℓ), ih]

/-- For `1 ≤ d`, every step of `amrMeshSeq` is a conforming refinement step. -/
theorem isConformingRefinementStep_amrMeshSeq {d : ℕ} (hd : 1 ≤ d) {T₀ : Finset (AxisBox d)}
    (hT₀ : HasDisjointInteriors T₀) (η : ℕ → AxisBox d → ℝ) (rule : MarkingRule) (ℓ : ℕ) :
    FiniteElement.IsConformingRefinementStep (amrMeshSeq T₀ η rule ℓ)
      (amrMeshSeq T₀ η rule (ℓ + 1)) (markMesh (amrMeshSeq T₀ η rule ℓ) (η ℓ) rule) := by
  rw [amrMeshSeq_succ]
  exact isConformingRefinementStep_amrStep hd
    (hasDisjointInteriors_amrMeshSeq hT₀ η rule ℓ) (η ℓ) rule

/-- Mesh cardinality along `amrMeshSeq` is monotonically nondecreasing when `1 ≤ d`. -/
theorem monotone_card_amrMeshSeq {d : ℕ} (hd : 1 ≤ d) {T₀ : Finset (AxisBox d)}
    (hT₀ : HasDisjointInteriors T₀) (η : ℕ → AxisBox d → ℝ) (rule : MarkingRule) :
    Monotone (fun ℓ ↦ (amrMeshSeq T₀ η rule ℓ).card) :=
  FiniteElement.monotone_card_of_isConformingRefinementStep
    (isConformingRefinementStep_amrMeshSeq hd hT₀ η rule)

/-- Binev–DeVore refinement-tree leaf bound for `amrMeshSeq` (`b = 2 ^ d`, `1 ≤ d`):
`(2 ^ d - 1) * (T₀.card + ∑ i < L, #(T (i + 1) \ T i)) ≤ 2 ^ d * #(T L)`. -/
theorem binev_devore_amrMeshSeq {d : ℕ} (hd : 1 ≤ d) {T₀ : Finset (AxisBox d)}
    (hT₀ : HasDisjointInteriors T₀) (η : ℕ → AxisBox d → ℝ) (rule : MarkingRule) (L : ℕ) :
    (2 ^ d - 1) * (T₀.card +
      ∑ i ∈ Finset.range L,
        (amrMeshSeq T₀ η rule (i + 1) \ amrMeshSeq T₀ η rule i).card) ≤
      2 ^ d * (amrMeshSeq T₀ η rule L).card := by
  have hb : 2 ≤ 2 ^ d := calc
    2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have hbranch : ∀ i < L,
      2 ^ d * (amrMeshSeq T₀ η rule i \ amrMeshSeq T₀ η rule (i + 1)).card ≤
        (amrMeshSeq T₀ η rule (i + 1) \ amrMeshSeq T₀ η rule i).card := by
    intro i _
    set Ti := amrMeshSeq T₀ η rule i
    set M := markMesh Ti (η i) rule
    have hTi : HasDisjointInteriors Ti := hasDisjointInteriors_amrMeshSeq hT₀ η rule i
    have hMT : M ⊆ Ti := markMesh_subset Ti (η i) rule
    have hdisj : Disjoint Ti (M.biUnion AxisBox.children) :=
      disjoint_coarse_biUnion_children hd hMT hTi
    have hsucc : amrMeshSeq T₀ η rule (i + 1) = (Ti \ M) ∪ M.biUnion AxisBox.children := by
      rw [amrMeshSeq_succ, amrStep_def, refineMesh_def]
    have hsdiff_left : Ti \ amrMeshSeq T₀ η rule (i + 1) = M := by
      rw [hsucc]
      ext C
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
      refine ⟨fun ⟨hCT, h1, _⟩ ↦ ?_, fun hCM ↦ ⟨hMT hCM, fun h ↦ h.2 hCM, ?_⟩⟩
      · by_contra hCM; exact h1 ⟨hCT, hCM⟩
      · exact Finset.disjoint_left.mp hdisj (hMT hCM)
    have hsdiff_right : amrMeshSeq T₀ η rule (i + 1) \ Ti = M.biUnion AxisBox.children := by
      rw [hsucc]
      ext C
      simp only [Finset.mem_sdiff, Finset.mem_union]
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hC ↦ ⟨Or.inr hC, fun hCT ↦
        Finset.disjoint_left.mp hdisj hCT hC⟩⟩
      rcases h1 with h1 | h1
      · exact absurd h1.1 h2
      · exact h1
    rw [hsdiff_left, hsdiff_right, card_biUnion_children hMT hTi]
  simpa using FiniteElement.binev_devore_leaf_bound (b := 2 ^ d) hb
    (T := amrMeshSeq T₀ η rule) hbranch

end AlgorithmOne

/-! ### 7. Benchmark Uniform Counts and Concrete Non-Vacuity Witnesses -/
section BenchmarkAndNonVacuityWitnesses

/-- Uniform baseline cell counts in the paper: Burgers (`48 * 2^2 = 192`), NLS (`12^2 * 4^2 =
2304`), and Navier–Stokes (`4^3 * 8^1 = 512`). -/
theorem card_uniform_refine_benchmarks :
    let z1 : Fin 1 → ℝ := fun _ ↦ 0
    let o1 : Fin 1 → ℝ := fun _ ↦ 1
    let z2 : Fin 2 → ℝ := fun _ ↦ 0
    let o2 : Fin 2 → ℝ := fun _ ↦ 1
    let z3 : Fin 3 → ℝ := fun _ ↦ 0
    let tp3 : Fin 3 → ℝ := fun _ ↦ 2 * Real.pi
    ((fun T ↦ refineMesh T T)^[2] (uniformGrid z1 o1 (fun _ ↦ zero_lt_one) 48
      (by norm_num))).card = 192 ∧
    ((fun T ↦ refineMesh T T)^[2] (uniformGrid z2 o2 (fun _ ↦ zero_lt_one) 12
      (by norm_num))).card = 2304 ∧
    ((fun T ↦ refineMesh T T)^[1] (uniformGrid z3 tp3 (fun _ ↦ by positivity) 4
      (by norm_num))).card = 512 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_refineMesh_uniform_iterate]; norm_num
  · rw [card_refineMesh_uniform_iterate]; norm_num
  · rw [card_refineMesh_uniform_iterate]; norm_num

/-- Concrete 1D non-vacuity run witness on a `4`-cell `uniformGrid` over `(0, 1)` for both
`MarkingRule.threshold paperThresholdParam` (`0.60`) and `MarkingRule.dorfler paperDorflerParam`
(`0.45`): both select only the left-end cell `(0, 1/4)`, stop cleanly at level `1 ≤ paperMaxLevel`,
increase cardinality from `4` to `5`, preserve disjoint interiors and unit volume `1`, and satisfy
the Binev–DeVore leaf bound. -/
theorem exists_amr_1d_witness_both_rules :
    ∃ (T₀ : Finset (AxisBox 1)) (η : ℕ → AxisBox 1 → ℝ) (S : ℕ → Finset (AxisBox 1) → ℝ),
      T₀.card = 4 ∧ HasDisjointInteriors T₀ ∧ meshTotalVolume T₀ = 1 ∧
      let L_thr := amrStopLevel T₀ η (.threshold paperThresholdParam) S 0 paperMaxLevel
      let T_thr := amrMeshSeq T₀ η (.threshold paperThresholdParam)
      let L_dor := amrStopLevel T₀ η (.dorfler paperDorflerParam) S 0 paperMaxLevel
      let T_dor := amrMeshSeq T₀ η (.dorfler paperDorflerParam)
      L_thr = 1 ∧ (T_thr L_thr).card = 5 ∧ HasDisjointInteriors (T_thr L_thr) ∧
        meshTotalVolume (T_thr L_thr) = 1 ∧
      L_dor = 1 ∧ (T_dor L_dor).card = 5 ∧ HasDisjointInteriors (T_dor L_dor) ∧
        meshTotalVolume (T_dor L_dor) = 1 := by
  let a : Fin 1 → ℝ := fun _ ↦ 0
  let b : Fin 1 → ℝ := fun _ ↦ 1
  have hab : ∀ i : Fin 1, a i < b i := fun _ ↦ zero_lt_one
  let T₀ := uniformGrid a b hab 4 (by norm_num)
  let cell : Fin 4 → AxisBox 1 := fun j ↦ uniformGridCell a b hab 4 (by norm_num) (fun _ ↦ j)
  let η₀ : AxisBox 1 → ℝ := fun K ↦ if K.midpoint 0 < 1 / 4 then 10 else 1
  let η : ℕ → AxisBox 1 → ℝ := fun _ ↦ η₀
  let S : ℕ → Finset (AxisBox 1) → ℝ := fun _ T ↦ if 5 ≤ T.card then 0 else 1
  have hT₀_card : T₀.card = 4 := by simp [T₀]
  have hT₀_disj : HasDisjointInteriors T₀ :=
    hasDisjointInteriors_uniformGrid a b hab 4 (by norm_num)
  have hT₀_vol : meshTotalVolume T₀ = 1 := by
    rw [meshTotalVolume_uniformGrid]; simp [a, b]
  have hcell_inj : Function.Injective cell := by
    intro j₁ j₂ h
    have := uniformGridCell_injective a b hab 4 (by norm_num) h
    exact congrFun this 0
  have hT₀_eq : T₀ = (Finset.univ : Finset (Fin 4)).image cell := by
    ext K
    rw [mem_uniformGrid_iff, Finset.mem_image]
    refine ⟨fun ⟨idx, h⟩ ↦ ⟨idx 0, Finset.mem_univ _, ?_⟩, fun ⟨j, _, h⟩ ↦ ⟨fun _ ↦ j, h⟩⟩
    rw [← h]
    exact congrArg (uniformGridCell a b hab 4 (by norm_num)) (by funext i; fin_cases i; rfl)
  have hη_val : ∀ j : Fin 4, η₀ (cell j) = if j = 0 then 10 else 1 := fun j ↦ by
    fin_cases j <;> simp only [η₀, cell, AxisBox.midpoint_def, uniformGridCell_lower,
      uniformGridCell_upper, a, b] <;> norm_num
  have hsum_sq : ∑ K ∈ T₀, (η₀ K) ^ 2 = 103 := by
    rw [hT₀_eq, Finset.sum_image fun j₁ _ j₂ _ h ↦ hcell_inj h]
    simp_rw [hη_val, Fin.sum_univ_four]
    norm_num
  have hc0 : cell 0 ∈ T₀ := by rw [hT₀_eq]; exact Finset.mem_image_of_mem cell (Finset.mem_univ 0)
  have hmax : FiniteElement.maxIndicator T₀ η₀ = 10 := by
    apply le_antisymm
    · rw [FiniteElement.maxIndicator_le_iff ⟨cell 0, hc0⟩]
      intro K hK
      rw [hT₀_eq, Finset.mem_image] at hK
      obtain ⟨j, _, rfl⟩ := hK
      rw [hη_val j]; split_ifs <;> norm_num
    · have hle := FiniteElement.le_maxIndicator (T := T₀) (η := η₀) hc0
      have h0 : η₀ (cell 0) = 10 := by simpa using hη_val 0
      linarith
  have hthr_mark : thresholdMark T₀ η₀ paperThresholdParam = {cell 0} := by
    ext K
    rw [mem_thresholdMark, Finset.mem_singleton, hmax, paperThresholdParam_def]
    refine ⟨fun ⟨hKT, hle⟩ ↦ ?_, ?_⟩
    · rw [hT₀_eq, Finset.mem_image] at hKT
      obtain ⟨j, _, rfl⟩ := hKT
      rw [hη_val j] at hle
      fin_cases j
      · rfl
      all_goals norm_num at hle
    · rintro rfl
      refine ⟨hc0, ?_⟩
      rw [hη_val 0]; norm_num
  have hdor_mark : greedyDorflerMark T₀ η₀ paperDorflerParam = {cell 0} := by
    set M := greedyDorflerMark T₀ η₀ paperDorflerParam
    have hdor0 : FiniteElement.IsDorflerMarked T₀ {cell 0} η₀ paperDorflerParam := by
      rw [FiniteElement.isDorflerMarked_iff, paperDorflerParam_def, hsum_sq]
      refine ⟨Finset.singleton_subset_iff.mpr hc0, ?_⟩
      rw [Finset.sum_singleton, hη_val 0]; norm_num
    have hle1 : M.card ≤ 1 := by
      simpa using card_greedyDorflerMark_le_of_isDorflerMarked hdor0
    have hpos : (M : Finset (AxisBox 1)).Nonempty := by
      refine greedyDorflerMark_nonempty ?_ ?_
      · rw [paperDorflerParam_def]; norm_num
      · rw [hsum_sq]; norm_num
    have hcard1 : M.card = 1 := le_antisymm hle1 (Finset.card_pos.mpr hpos)
    obtain ⟨K, hKM⟩ := Finset.card_eq_one.mp hcard1
    have hM_dor : FiniteElement.IsDorflerMarked T₀ M η₀ paperDorflerParam :=
      isDorflerMarked_greedyDorflerMark
        (by rw [paperDorflerParam_def]; norm_num : paperDorflerParam ≤ 1)
    have hK_sum : paperDorflerParam * ∑ J ∈ T₀, (η₀ J) ^ 2 ≤ (η₀ K) ^ 2 := by
      have h2 := (FiniteElement.isDorflerMarked_iff.mp hM_dor).2
      rwa [hKM, Finset.sum_singleton] at h2
    have hKT : K ∈ T₀ := greedyDorflerMark_subset T₀ η₀ paperDorflerParam
      (by rw [show greedyDorflerMark T₀ η₀ paperDorflerParam = M from rfl, hKM]
          exact Finset.mem_singleton_self K)
    rw [hT₀_eq, Finset.mem_image] at hKT
    obtain ⟨j, _, rfl⟩ := hKT
    rw [hsum_sq, paperDorflerParam_def, hη_val j] at hK_sum
    have hj0 : j = 0 := by fin_cases j <;> norm_num at hK_sum; rfl
    rw [hKM, hj0]
  have hstep_thr_card : (amrMeshSeq T₀ η (.threshold paperThresholdParam) 1).card = 5 := by
    rw [amrMeshSeq_succ, amrMeshSeq_zero, amrStep_def, markMesh_threshold, hthr_mark,
      card_refineMesh (Finset.singleton_subset_iff.mpr hc0) hT₀_disj, hT₀_card]
    norm_num
  have hstep_dor_card : (amrMeshSeq T₀ η (.dorfler paperDorflerParam) 1).card = 5 := by
    rw [amrMeshSeq_succ, amrMeshSeq_zero, amrStep_def, markMesh_dorfler, hdor_mark,
      card_refineMesh (Finset.singleton_subset_iff.mpr hc0) hT₀_disj, hT₀_card]
    norm_num
  have hL_thr : amrStopLevel T₀ η (.threshold paperThresholdParam) S 0 paperMaxLevel = 1 := by
    have hpos := amrStopLevel_pos T₀ η (.threshold paperThresholdParam) S 0
      (L_max := paperMaxLevel) (by rw [paperMaxLevel_def]; norm_num)
    have hle : amrStopLevel T₀ η (.threshold paperThresholdParam) S 0 paperMaxLevel ≤ 1 := by
      rw [amrStopLevel_def, dite_eq_right (by rw [paperMaxLevel_def]; norm_num)]
      exact Nat.find_min' _ ⟨Nat.one_pos, Or.inl (by
        dsimp only [S]; rw [hstep_thr_card]; norm_num)⟩
    omega
  have hL_dor : amrStopLevel T₀ η (.dorfler paperDorflerParam) S 0 paperMaxLevel = 1 := by
    have hpos := amrStopLevel_pos T₀ η (.dorfler paperDorflerParam) S 0
      (L_max := paperMaxLevel) (by rw [paperMaxLevel_def]; norm_num)
    have hle : amrStopLevel T₀ η (.dorfler paperDorflerParam) S 0 paperMaxLevel ≤ 1 := by
      rw [amrStopLevel_def, dite_eq_right (by rw [paperMaxLevel_def]; norm_num)]
      exact Nat.find_min' _ ⟨Nat.one_pos, Or.inl (by
        dsimp only [S]; rw [hstep_dor_card]; norm_num)⟩
    omega
  refine ⟨T₀, η, S, hT₀_card, hT₀_disj, hT₀_vol, ?_⟩
  dsimp only
  rw [hL_thr, hL_dor]
  exact ⟨rfl, hstep_thr_card, hasDisjointInteriors_amrMeshSeq hT₀_disj η _ 1,
    (meshTotalVolume_amrMeshSeq hT₀_disj η _ 1).trans hT₀_vol,
    rfl, hstep_dor_card, hasDisjointInteriors_amrMeshSeq hT₀_disj η _ 1,
    (meshTotalVolume_amrMeshSeq hT₀_disj η _ 1).trans hT₀_vol⟩

end BenchmarkAndNonVacuityWitnesses

end Papers.arxiv_2606_02475
