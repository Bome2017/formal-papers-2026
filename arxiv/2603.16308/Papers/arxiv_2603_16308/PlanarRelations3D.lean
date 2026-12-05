module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Trybus, "Three-Dimensional Affine
   Spatial Logics", arXiv:2603.16308, https://arxiv.org/abs/2603.16308. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16308.ThreeDimGeometry

import Mathlib.Data.Fin.VecNotation

/-!
# Three-Dimensional Planar Line Relations

Formalizes the planar line relations in Section 4 (`main.tex:365-372`) of Adam Trybus,
*"Three-Dimensional Affine Spatial Logics"* (`arXiv:2603.16308`):

* `Coincident2In3D`, `Parallel2In3D`, and `Point2In3D`: First-order definable planar line
  relations inside any bounding plane `∂y` in `ℝ³`.
* `coincident2In3D_iff` and `parallel2In3D_iff`: Exact geometric characterizations of coincident
  and disjoint parallel lines in `∂y`.
* `planar_relations_3d_counterexamples`: Counterexamples documenting the 3D fan and prism cases
  omitted from `main.tex:365-368`.
-/

public section

namespace Papers.arxiv_2603_16308

open Set Matrix

section PlanarRelationsIn3D

/-- Two planes `∂y₁, ∂y₂` intersecting a reference plane `∂y` in lines determine coincident lines
in `∂y` (`coincident_2`, `main.tex:365`, repaired to include 3D fans). -/
def Coincident2In3D (y₁ y₂ y : ROQ 3) : Prop :=
  IsLine3D y₁ y ∧ IsLine3D y₂ y ∧ (y₁ = y₂ ∨ y₁ = y₂ᶜ ∨ IsFan3D y₁ y₂ y)

/-- Two planes `∂y₁, ∂y₂` intersecting a reference plane `∂y` in lines determine distinct parallel
lines in `∂y` (`parallel_2`, `main.tex:367`, repaired to include 3D prisms). -/
def Parallel2In3D (y₁ y₂ y : ROQ 3) : Prop :=
  IsLine3D y₁ y ∧ IsLine3D y₂ y ∧ (IsParallelHalfSpaces y₁ y₂ ∨ IsPrism3D y₁ y₂ y)

/-- Two planes `∂y₁, ∂y₂` intersecting a reference plane `∂y` in lines determine lines meeting at
a single point in `∂y` (`point_2`, `main.tex:370`). -/
def Point2In3D (y₁ y₂ y : ROQ 3) : Prop :=
  IsLine3D y₁ y ∧ IsLine3D y₂ y ∧ IsCorner3D y₁ y₂ y

/-- First-order definability of `Coincident2In3D` in `M³`. -/
theorem spatialDef_coincident2In3D {α : Type*} (i₁ i₂ iy : α) :
    SpatialDef 3 (fun v : α → ROQ 3 => Coincident2In3D (v i₁) (v i₂) (v iy)) :=
  (spatialDef_isLine3D i₁ iy).and ((spatialDef_isLine3D i₂ iy).and
    ((spatialDef_eq i₁ i₂).or ((spatialDef_eq_compl i₁ i₂).or (spatialDef_isFan3D i₁ i₂ iy))))

/-- First-order definability of `Parallel2In3D` in `M³`. -/
theorem spatialDef_parallel2In3D {α : Type*} (i₁ i₂ iy : α) :
    SpatialDef 3 (fun v : α → ROQ 3 => Parallel2In3D (v i₁) (v i₂) (v iy)) :=
  (spatialDef_isLine3D i₁ iy).and ((spatialDef_isLine3D i₂ iy).and
    ((spatialDef_isParallelHalfSpaces i₁ i₂).or (spatialDef_isPrism3D i₁ i₂ iy)))

/-- First-order definability of `Point2In3D` in `M³`. -/
theorem spatialDef_point2In3D {α : Type*} (i₁ i₂ iy : α) :
    SpatialDef 3 (fun v : α → ROQ 3 => Point2In3D (v i₁) (v i₂) (v iy)) :=
  (spatialDef_isLine3D i₁ iy).and ((spatialDef_isLine3D i₂ iy).and (spatialDef_isCorner3D i₁ i₂ iy))

/-- Exact defining characterization of `Coincident2In3D`. -/
theorem coincident2In3D_mem_iff (y₁ y₂ y : ROQ 3) :
    Coincident2In3D y₁ y₂ y ↔
      IsLine3D y₁ y ∧ IsLine3D y₂ y ∧ (y₁ = y₂ ∨ y₁ = y₂ᶜ ∨ IsFan3D y₁ y₂ y) := by
  rfl

/-- Exact defining characterization of `Parallel2In3D`. -/
theorem parallel2In3D_mem_iff (y₁ y₂ y : ROQ 3) :
    Parallel2In3D y₁ y₂ y ↔
      IsLine3D y₁ y ∧ IsLine3D y₂ y ∧ (IsParallelHalfSpaces y₁ y₂ ∨ IsPrism3D y₁ y₂ y) := by
  rfl

/-- Exact geometric characterization of `Coincident2In3D` inside the reference plane `∂y`. -/
theorem coincident2In3D_iff {y₁ y₂ y : ROQ 3} (hl₁ : IsLine3D y₁ y) (hl₂ : IsLine3D y₂ y) :
    Coincident2In3D y₁ y₂ y ↔
      frontier (y₁ : Set (EuclideanSpace ℝ (Fin 3))) ∩
          frontier (y : Set (EuclideanSpace ℝ (Fin 3))) =
        frontier (y₂ : Set (EuclideanSpace ℝ (Fin 3))) ∩
          frontier (y : Set (EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨a₁, ha₁, c₁, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp (isLine3D_left_hs hl₁)
  obtain ⟨a, ha, c, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp (isLine3D_right_hs hl₁)
  obtain ⟨a₂, ha₂, c₂, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp (isLine3D_left_hs hl₂)
  have hfr1 : frontier ((ROQ.rationalHalfSpace a₁ ha₁ c₁ : ROQ 3) : Set _) =
      rationalHyperplane a₁ c₁ := by
    rw [ROQ.coe_rationalHalfSpace, frontier_rationalHalfSpaceSet ha₁ c₁]
  have hfr2 : frontier ((ROQ.rationalHalfSpace a₂ ha₂ c₂ : ROQ 3) : Set _) =
      rationalHyperplane a₂ c₂ := by
    rw [ROQ.coe_rationalHalfSpace, frontier_rationalHalfSpaceSet ha₂ c₂]
  have hfr : frontier ((ROQ.rationalHalfSpace a ha c : ROQ 3) : Set _) =
      rationalHyperplane a c := by
    rw [ROQ.coe_rationalHalfSpace, frontier_rationalHalfSpaceSet ha c]
  have hnp1 : ¬ ∃ q : ℚ, q ≠ 0 ∧ a = q • a₁ := (isLine3D_iff ha₁ ha c₁ c).mp hl₁
  by_cases h12 : IsLine3D (ROQ.rationalHalfSpace a₁ ha₁ c₁) (ROQ.rationalHalfSpace a₂ ha₂ c₂)
  · have hnot_eq : ROQ.rationalHalfSpace a₁ ha₁ c₁ ≠ ROQ.rationalHalfSpace a₂ ha₂ c₂ :=
      isLine3D_ne h12
    have hnot_c : ROQ.rationalHalfSpace a₁ ha₁ c₁ ≠ (ROQ.rationalHalfSpace a₂ ha₂ c₂)ᶜ :=
      isLine3D_ne_compl h12
    have hpw' : PairwiseLines3D (ROQ.rationalHalfSpace a₁ ha₁ c₁)
        (ROQ.rationalHalfSpace a ha c) (ROQ.rationalHalfSpace a₂ ha₂ c₂) :=
      (pairwiseLines3D_iff _ _ _).mpr ⟨hl₁, h12, isLine3D_symm hl₂⟩
    have hpw'' : PairwiseLines3D (ROQ.rationalHalfSpace a₂ ha₂ c₂)
        (ROQ.rationalHalfSpace a ha c) (ROQ.rationalHalfSpace a₁ ha₁ c₁) :=
      (pairwiseLines3D_iff _ _ _).mpr ⟨hl₂, isLine3D_symm h12, isLine3D_symm hl₁⟩
    constructor
    · rintro ⟨_, _, heq | hc | hfan⟩
      · exact (hnot_eq heq).elim
      · exact (hnot_c hc).elim
      · have hsub1 := (three_planes_classification hpw').2.2.1.mp (isFan3D_swap23 hfan)
        have hsub2 := (three_planes_classification hpw'').2.2.1.mp (isFan3D_cycle hfan)
        exact subset_antisymm (subset_inter hsub1 inter_subset_right)
          (subset_inter hsub2 inter_subset_right)
    · intro hline_eq
      refine ⟨hl₁, hl₂, Or.inr (Or.inr ?_)⟩
      have hsub1 :
          frontier ((ROQ.rationalHalfSpace a₁ ha₁ c₁ : ROQ 3) : Set (EuclideanSpace ℝ (Fin 3))) ∩
          frontier ((ROQ.rationalHalfSpace a ha c : ROQ 3) : Set (EuclideanSpace ℝ (Fin 3))) ⊆
          frontier ((ROQ.rationalHalfSpace a₂ ha₂ c₂ : ROQ 3) :
            Set (EuclideanSpace ℝ (Fin 3))) := by
        rw [hline_eq]; exact inter_subset_left
      exact isFan3D_swap23 ((three_planes_classification hpw').2.2.1.mpr hsub1)
  · rw [isLine3D_iff ha₁ ha₂ c₁ c₂, not_not] at h12
    obtain ⟨q, hq, ha2_eq⟩ := h12
    constructor
    · rintro ⟨_, _, heq | hc | hfan⟩
      · rw [heq]
      · rw [hc, ROQ.rationalHalfSpace_compl, hfr2, ROQ.coe_rationalHalfSpace,
          frontier_rationalHalfSpaceSet (neg_ne_zero.mpr ha₂) (-c₂)]
        congr 1; ext x
        simp only [mem_rationalHyperplane_iff, ratDot_neg_left, Rat.cast_neg]
        constructor <;> intro h <;> linarith
      · exfalso
        have h12' := ((pairwiseLines3D_iff _ _ _).mp (isFan3D_pairwiseLines hfan)).1
        exact (isLine3D_iff ha₁ ha₂ c₁ c₂).mp h12' ⟨q, hq, ha2_eq⟩
    · intro hline_eq
      refine ⟨hl₁, hl₂, ?_⟩
      by_cases hc : c₂ = q * c₁
      · rcases (rationalHalfSpace_sameBoundary_iff ha₁ ha₂ c₁ c₂).mpr ⟨q, hq, ha2_eq, hc⟩ with
          h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exfalso
        obtain ⟨x, hx1, hx⟩ := ratDot_pair_surjective ha₁ ha hnp1 (c₁ : ℝ) (c : ℝ)
        have hmem1 : x ∈ frontier ((ROQ.rationalHalfSpace a₁ ha₁ c₁ : ROQ 3) : Set _) ∩
            frontier ((ROQ.rationalHalfSpace a ha c : ROQ 3) : Set _) :=
          ⟨hfr1.symm ▸ (mem_rationalHyperplane_iff _ _ _).mpr hx1,
            hfr.symm ▸ (mem_rationalHyperplane_iff _ _ _).mpr hx⟩
        rw [hline_eq] at hmem1
        have hx2 : ratDot a₂ x = (c₂ : ℝ) := (mem_rationalHyperplane_iff _ _ _).mp (hfr2 ▸ hmem1.1)
        rw [ha2_eq, ratDot_smul_left, hx1] at hx2
        have hneq : (c₂ : ℝ) ≠ (q : ℝ) * (c₁ : ℝ) := by exact_mod_cast hc
        exact hneq hx2.symm

/-- Exact geometric characterization of `Parallel2In3D` inside the reference plane `∂y`. -/
theorem parallel2In3D_iff {y₁ y₂ y : ROQ 3} (hl₁ : IsLine3D y₁ y) (hl₂ : IsLine3D y₂ y) :
    Parallel2In3D y₁ y₂ y ↔
      Disjoint (frontier (y₁ : Set (EuclideanSpace ℝ (Fin 3))) ∩
          frontier (y : Set (EuclideanSpace ℝ (Fin 3))))
        (frontier (y₂ : Set (EuclideanSpace ℝ (Fin 3))) ∩
          frontier (y : Set (EuclideanSpace ℝ (Fin 3)))) := by
  obtain ⟨a₁, ha₁, c₁, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp (isLine3D_left_hs hl₁)
  obtain ⟨a, ha, c, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp (isLine3D_right_hs hl₁)
  obtain ⟨a₂, ha₂, c₂, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp (isLine3D_left_hs hl₂)
  have hfr1 : frontier ((ROQ.rationalHalfSpace a₁ ha₁ c₁ : ROQ 3) : Set _) =
      rationalHyperplane a₁ c₁ := by
    rw [ROQ.coe_rationalHalfSpace, frontier_rationalHalfSpaceSet ha₁ c₁]
  have hfr2 : frontier ((ROQ.rationalHalfSpace a₂ ha₂ c₂ : ROQ 3) : Set _) =
      rationalHyperplane a₂ c₂ := by
    rw [ROQ.coe_rationalHalfSpace, frontier_rationalHalfSpaceSet ha₂ c₂]
  have hfr : frontier ((ROQ.rationalHalfSpace a ha c : ROQ 3) : Set _) =
      rationalHyperplane a c := by
    rw [ROQ.coe_rationalHalfSpace, frontier_rationalHalfSpaceSet ha c]
  have hdisj_eq :
      Disjoint (frontier ((ROQ.rationalHalfSpace a₁ ha₁ c₁ : ROQ 3) :
          Set (EuclideanSpace ℝ (Fin 3))) ∩
          frontier ((ROQ.rationalHalfSpace a ha c : ROQ 3) : Set (EuclideanSpace ℝ (Fin 3))))
        (frontier ((ROQ.rationalHalfSpace a₂ ha₂ c₂ : ROQ 3) :
          Set (EuclideanSpace ℝ (Fin 3))) ∩
          frontier ((ROQ.rationalHalfSpace a ha c : ROQ 3) : Set (EuclideanSpace ℝ (Fin 3)))) ↔
      frontier ((ROQ.rationalHalfSpace a₁ ha₁ c₁ : ROQ 3) : Set (EuclideanSpace ℝ (Fin 3))) ∩
        frontier ((ROQ.rationalHalfSpace a₂ ha₂ c₂ : ROQ 3) : Set (EuclideanSpace ℝ (Fin 3))) ∩
        frontier ((ROQ.rationalHalfSpace a ha c : ROQ 3) :
          Set (EuclideanSpace ℝ (Fin 3))) = ∅ := by
    rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem,
      Set.eq_empty_iff_forall_notMem]
    simp only [mem_inter_iff]
    constructor <;> (intro h x; have := h x; tauto)
  rw [hdisj_eq]
  by_cases h12 : IsLine3D (ROQ.rationalHalfSpace a₁ ha₁ c₁) (ROQ.rationalHalfSpace a₂ ha₂ c₂)
  · have hpw : PairwiseLines3D (ROQ.rationalHalfSpace a₁ ha₁ c₁)
        (ROQ.rationalHalfSpace a₂ ha₂ c₂) (ROQ.rationalHalfSpace a ha c) :=
      (pairwiseLines3D_iff _ _ _).mpr ⟨h12, hl₁, hl₂⟩
    have hnot_par : ¬ IsParallelHalfSpaces (ROQ.rationalHalfSpace a₁ ha₁ c₁)
        (ROQ.rationalHalfSpace a₂ ha₂ c₂) := by
      rw [isParallelHalfSpaces_iff ha₁ ha₂ c₁ c₂]
      rintro ⟨q, hq, hqa, _⟩
      exact (isLine3D_iff ha₁ ha₂ c₁ c₂).mp h12 ⟨q, hq, hqa⟩
    constructor
    · rintro ⟨_, _, hpar | hprism⟩
      · exact (hnot_par hpar).elim
      · exact (three_planes_classification hpw).2.1.mp hprism
    · intro hemp
      exact ⟨hl₁, hl₂, Or.inr ((three_planes_classification hpw).2.1.mpr hemp)⟩
  · have hnot_prism : ¬ IsPrism3D (ROQ.rationalHalfSpace a₁ ha₁ c₁)
        (ROQ.rationalHalfSpace a₂ ha₂ c₂) (ROQ.rationalHalfSpace a ha c) := fun h =>
      h12 ((pairwiseLines3D_iff _ _ _).mp (isPrism3D_pairwiseLines h)).1
    rw [isLine3D_iff ha₁ ha₂ c₁ c₂, not_not] at h12
    obtain ⟨q, hq, ha2_eq⟩ := h12
    have hnp1 : ¬ ∃ r : ℚ, r ≠ 0 ∧ a = r • a₁ := (isLine3D_iff ha₁ ha c₁ c).mp hl₁
    constructor
    · rintro ⟨_, _, hpar | hprism⟩
      · rw [isParallelHalfSpaces_iff ha₁ ha₂ c₁ c₂] at hpar
        obtain ⟨q', hq', hqa', hqc'⟩ := hpar
        ext x
        simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
        rintro ⟨⟨hx1, hx2⟩, _⟩
        rw [hfr1, mem_rationalHyperplane_iff] at hx1
        rw [hfr2, mem_rationalHyperplane_iff, hqa', ratDot_smul_left, hx1] at hx2
        have hneq : (c₂ : ℝ) ≠ (q' : ℝ) * (c₁ : ℝ) := by exact_mod_cast hqc'
        exact hneq hx2.symm
      · exact (hnot_prism hprism).elim
    · intro hemp
      refine ⟨hl₁, hl₂, Or.inl ?_⟩
      rw [isParallelHalfSpaces_iff ha₁ ha₂ c₁ c₂]
      refine ⟨q, hq, ha2_eq, fun hc => ?_⟩
      obtain ⟨x, hx1, hx⟩ := ratDot_pair_surjective ha₁ ha hnp1 (c₁ : ℝ) (c : ℝ)
      have hx2 : ratDot a₂ x = (c₂ : ℝ) := by
        rw [ha2_eq, ratDot_smul_left, hx1, hc]; push_cast; rfl
      have hmem : x ∈ frontier ((ROQ.rationalHalfSpace a₁ ha₁ c₁ : ROQ 3) : Set _) ∩
          frontier ((ROQ.rationalHalfSpace a₂ ha₂ c₂ : ROQ 3) : Set _) ∩
          frontier ((ROQ.rationalHalfSpace a ha c : ROQ 3) : Set _) :=
        ⟨⟨hfr1.symm ▸ (mem_rationalHyperplane_iff _ _ _).mpr hx1,
          hfr2.symm ▸ (mem_rationalHyperplane_iff _ _ _).mpr hx2⟩,
          hfr.symm ▸ (mem_rationalHyperplane_iff _ _ _).mpr hx⟩
      rw [hemp] at hmem; exact hmem

/-- Counterexamples clarifying `main.tex:365-368`:
(1) Two distinct non-complementary planes `{x = 0}` and `{x + z = 0}` intersect `{z = 0}` in the
same line `{x = 0, z = 0}` (forming a 3D fan).
(2) Two non-parallel planes `{x = 0}` and `{x + z = 1}` intersect `{z = 0}` in distinct parallel
lines `{x = 0, z = 0}` and `{x = 1, z = 0}` (forming a 3D prism). -/
theorem planar_relations_3d_counterexamples :
    let y₁ := stdFrame3 0
    let y := stdFrame3 2
    let yFan := ROQ.rationalHalfSpace ![1, 0, 1]
      (by intro h; have := congrFun h 0; simp at this) 0
    let yPrism := ROQ.rationalHalfSpace ![1, 0, 1]
      (by intro h; have := congrFun h 0; simp at this) 1
    (y₁ ≠ yFan ∧ y₁ ≠ yFanᶜ ∧ Coincident2In3D y₁ yFan y) ∧
    (¬ IsParallelHalfSpaces y₁ yPrism ∧ Parallel2In3D y₁ yPrism y) := by
  have hne0 : (![1, 0, 0] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  have hne2 : (![0, 0, 1] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 2; simp at this
  have hneF : (![1, 0, 1] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  have hl1 : IsLine3D (stdFrame3 0) (stdFrame3 2) := by
    rw [stdFrame3_zero, stdFrame3_two, isLine3D_iff hne0 hne2 0 0]
    rintro ⟨q, _, hq⟩; have := congrFun hq 2; simp at this
  have hlF : IsLine3D (ROQ.rationalHalfSpace ![1, 0, 1] hneF 0) (stdFrame3 2) := by
    rw [stdFrame3_two, isLine3D_iff hneF hne2 0 0]
    rintro ⟨q, hq0, hq⟩; have h0 : (0 : ℚ) = q := by simpa using congrFun hq 0
    exact hq0 h0.symm
  have hlP : IsLine3D (ROQ.rationalHalfSpace ![1, 0, 1] hneF 1) (stdFrame3 2) := by
    rw [stdFrame3_two, isLine3D_iff hneF hne2 1 0]
    rintro ⟨q, hq0, hq⟩; have h0 : (0 : ℚ) = q := by simpa using congrFun hq 0
    exact hq0 h0.symm
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [stdFrame3_zero, ne_eq, rationalHalfSpace_eq_iff hne0 hneF 0 0]
    rintro ⟨q, _, hq, _⟩; have := congrFun hq 2; simp at this
  · rw [stdFrame3_zero, ROQ.rationalHalfSpace_compl, ne_eq,
      rationalHalfSpace_eq_iff hne0 (neg_ne_zero.mpr hneF) 0 (-0)]
    rintro ⟨q, _, hq, _⟩; have := congrFun hq 2; simp at this
  · rw [coincident2In3D_iff hl1 hlF, stdFrame3_zero, stdFrame3_two, ROQ.coe_rationalHalfSpace,
      ROQ.coe_rationalHalfSpace, ROQ.coe_rationalHalfSpace,
      frontier_rationalHalfSpaceSet hne0 0, frontier_rationalHalfSpaceSet hneF 0,
      frontier_rationalHalfSpaceSet hne2 0]
    ext p
    simp only [mem_inter_iff, mem_rationalHyperplane_iff, ratDot3_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Rat.cast_zero, Rat.cast_one, one_mul, zero_mul, add_zero, zero_add]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩
  · rw [stdFrame3_zero, isParallelHalfSpaces_iff hne0 hneF 0 1]
    rintro ⟨q, _, hq, _⟩; have := congrFun hq 2; simp at this
  · rw [parallel2In3D_iff hl1 hlP, stdFrame3_zero, stdFrame3_two, ROQ.coe_rationalHalfSpace,
      ROQ.coe_rationalHalfSpace, ROQ.coe_rationalHalfSpace,
      frontier_rationalHalfSpaceSet hne0 0, frontier_rationalHalfSpaceSet hneF 1,
      frontier_rationalHalfSpaceSet hne2 0, Set.disjoint_iff_inter_eq_empty]
    ext p
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, mem_rationalHyperplane_iff,
      ratDot3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Rat.cast_zero, Rat.cast_one, one_mul, zero_mul,
      add_zero, zero_add]
    rintro ⟨⟨h1, h2⟩, ⟨h3, _⟩⟩
    linarith

end PlanarRelationsIn3D

end Papers.arxiv_2603_16308
