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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Data.Fin.VecNotation

/-!
# Geometric Addition and Multiplication of Line Segments in a Plane

Formalizes the planar geometric definitions of addition (`main.tex:374-392`) and multiplication
(`main.tex:406-422`) of line segments from Section 4 of Adam Trybus, *"Three-Dimensional Affine
Spatial Logics"* (`arXiv:2603.16308`), following Bennett (1995) and Hilbert's affine calculus of
segments, and proves their exact equivalence with coordinate addition and multiplication in `ℝ²`.

## Main definitions
* `PlaneSegmentAdd`: Affine geometric definition of `OA + OB = OC` along a line `l₃` relative to a
  transversal axis `l₁` meeting `l₃` at `O`.
* `PlaneSegmentMul`: Affine geometric definition of `OA · OB = OC` along `l₃` relative to axes
  `l₁`, `l₃` and unit line `l₂`.

## Main results
* `planeSegmentAdd_std_iff`: On standard axes `{x = 0}` and `{y = 0}` in `ℝ²`,
  `PlaneSegmentAdd 0 (a, 0) (b, 0) (c, 0) l₁ l₃ ↔ a + b = c`.
* `planeSegmentMul_std_iff`: On standard axes `{x = 0}`, `{y = 0}`, and unit line `{x + y = 1}`
  in `ℝ²`, `PlaneSegmentMul 0 (1, 0) (0, 1) (a, 0) (b, 0) (c, 0) l₁ l₂ l₃ ↔ a * b = c`.
-/

public section

namespace Papers.arxiv_2603_16308

open Set

section GeometricPlaneArithmetic

/-- Geometric definition of addition `OA + OB = OC` of line segments along `l₃` in a plane
(`main.tex:374-392`, following Bennett 1995). -/
def PlaneSegmentAdd {E : Type*} [AddCommGroup E] [Module ℝ E]
    (O A B C : E) (l₁ l₃ : AffineSubspace ℝ E) : Prop :=
  Module.finrank ℝ l₁.direction = 1 ∧
  Module.finrank ℝ l₃.direction = 1 ∧
  (l₁ : Set E) ∩ (l₃ : Set E) = {O} ∧
  ∃ m lA lB lC : AffineSubspace ℝ E,
    Module.finrank ℝ m.direction = 1 ∧
    Module.finrank ℝ lA.direction = 1 ∧
    Module.finrank ℝ lB.direction = 1 ∧
    Module.finrank ℝ lC.direction = 1 ∧
    m.Parallel l₃ ∧ Disjoint (m : Set E) (l₃ : Set E) ∧
    lA.Parallel l₁ ∧ (lA : Set E) ∩ (l₃ : Set E) = {A} ∧
    (lB : Set E) ∩ (l₃ : Set E) = {B} ∧
    (∃ J : E, (l₁ : Set E) ∩ (m : Set E) = {J} ∧ J ∈ lB) ∧
    lC.Parallel lB ∧ (lC : Set E) ∩ (l₃ : Set E) = {C} ∧
    (∃ M : E, (lA : Set E) ∩ (m : Set E) = {M} ∧ M ∈ lC)

/-- Geometric definition of multiplication `OA · OB = OC` of line segments along `l₃` in a plane
with unit line `l₂` (`main.tex:406-422`, following Bennett 1995). -/
def PlaneSegmentMul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (O I J A B C : E) (l₁ l₂ l₃ : AffineSubspace ℝ E) : Prop :=
  Module.finrank ℝ l₁.direction = 1 ∧
  Module.finrank ℝ l₂.direction = 1 ∧
  Module.finrank ℝ l₃.direction = 1 ∧
  (l₁ : Set E) ∩ (l₃ : Set E) = {O} ∧
  (l₂ : Set E) ∩ (l₁ : Set E) = {J} ∧
  (l₂ : Set E) ∩ (l₃ : Set E) = {I} ∧
  O ≠ I ∧ O ≠ J ∧
  ∃ lA lB lC : AffineSubspace ℝ E,
    Module.finrank ℝ lA.direction = 1 ∧
    Module.finrank ℝ lB.direction = 1 ∧
    Module.finrank ℝ lC.direction = 1 ∧
    lA.Parallel l₂ ∧ (lA : Set E) ∩ (l₃ : Set E) = {A} ∧
    (lB : Set E) ∩ (l₃ : Set E) = {B} ∧
    J ∈ lB ∧
    lC.Parallel lB ∧ (lC : Set E) ∩ (l₃ : Set E) = {C} ∧
    (∃ M : E, (lA : Set E) ∩ (l₁ : Set E) = {M} ∧ M ∈ lC)

/-- The affine line through `p` with direction spanned by `v` in `ℝ²`. -/
noncomputable def planeLine2 (p v : EuclideanSpace ℝ (Fin 2)) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  AffineSubspace.mk' p (Submodule.span ℝ {v})

private theorem mem_planeLine2 {p v q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ planeLine2 p v ↔ ∃ t : ℝ, q = p + t • v := by
  simp only [planeLine2, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩; exact ⟨t, eq_add_of_sub_eq' ht.symm⟩
  · rintro ⟨t, rfl⟩; exact ⟨t, by abel⟩

private theorem finrank_planeLine2 {p v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    Module.finrank ℝ (planeLine2 p v).direction = 1 := by
  rw [planeLine2, AffineSubspace.direction_mk', finrank_span_singleton hv]

private theorem parallel_planeLine2 (p₁ p₂ v : EuclideanSpace ℝ (Fin 2)) :
    (planeLine2 p₁ v).Parallel (planeLine2 p₂ v) :=
  ⟨p₂ - p₁, by
    ext q
    simp only [AffineSubspace.mem_map, mem_planeLine2]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨p₁ + t • v, ⟨t, rfl⟩, ?_⟩
      change (p₂ - p₁) + (p₁ + t • v) = p₂ + t • v
      abel
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨t, ?_⟩
      change (p₂ - p₁) + (p₁ + t • v) = p₂ + t • v
      abel⟩

/-- Coordinate equivalence of `PlaneSegmentAdd` on the standard plane `ℝ²` with axes
`l₁ = {x = 0}` and `l₃ = {y = 0}`: `PlaneSegmentAdd 0 (a,0) (b,0) (c,0) l₁ l₃ ↔ a + b = c`. -/
theorem planeSegmentAdd_std_iff (a b c : ℝ) :
    let eX : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let eY : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    PlaneSegmentAdd (0 : EuclideanSpace ℝ (Fin 2)) (a • eX) (b • eX) (c • eX)
      (planeLine2 0 eY) (planeLine2 0 eX) ↔ a + b = c := by
  intro eX eY
  have heX : eX ≠ 0 := fun h => by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h; simp [eX] at this
  have heY : eY ≠ 0 := fun h => by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h; simp [eY] at this
  have h13 : (planeLine2 0 eY : Set (EuclideanSpace ℝ (Fin 2))) ∩
      (planeLine2 0 eX : Set (EuclideanSpace ℝ (Fin 2))) = {0} := by
    ext q; simp only [mem_inter_iff, SetLike.mem_coe, mem_planeLine2, mem_singleton_iff, zero_add]
    constructor
    · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
      have hs0 : s = 0 := by
        have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) ht
        simpa [eX, eY] using h1
      subst hs0; simp
    · rintro rfl; exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  constructor
  · rintro ⟨_, _, _, m, lA, lB, lC, _, _, _, _, hm_par, hm_disj, hlA_par, hlA_int, hlB_int,
      ⟨J, hJm, hJ_lB⟩, hlC_par, hlC_int, ⟨M, hMA, hMC⟩⟩
    have hJ_l1 : J ∈ planeLine2 0 eY := (hJm.symm.subset (mem_singleton J)).1
    have hJm' : J ∈ m := (hJm.symm.subset (mem_singleton J)).2
    obtain ⟨k, hk⟩ := mem_planeLine2.mp hJ_l1
    rw [zero_add] at hk
    have hk_ne : k ≠ 0 := by
      intro hk0; subst hk0; simp only [zero_smul] at hk
      have hJ0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ m := hk ▸ hJm'
      have h03 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ planeLine2 0 eX :=
        mem_planeLine2.mpr ⟨0, by simp⟩
      exact Set.disjoint_left.mp hm_disj hJ0 h03
    have hM_lA : M ∈ lA := (hMA.symm.subset (mem_singleton M)).1
    have hM_m : M ∈ m := (hMA.symm.subset (mem_singleton M)).2
    have hA_lA : a • eX ∈ lA := (hlA_int.symm.subset (mem_singleton _)).1
    have hB_lB : b • eX ∈ lB := (hlB_int.symm.subset (mem_singleton _)).1
    have hC_lC : c • eX ∈ lC := (hlC_int.symm.subset (mem_singleton _)).1
    have hdir_m : m.direction = (planeLine2 0 eX).direction := hm_par.direction_eq
    have hdir_lA : lA.direction = (planeLine2 0 eY).direction := hlA_par.direction_eq
    have hdir_lC : lC.direction = lB.direction := hlC_par.direction_eq
    have hM_sub_J : M - J ∈ Submodule.span ℝ {eX} := by
      have h : M -ᵥ J ∈ m.direction := AffineSubspace.vsub_mem_direction hM_m hJm'
      rw [hdir_m] at h; simpa [planeLine2] using h
    have hM_sub_A : M - a • eX ∈ Submodule.span ℝ {eY} := by
      have h : M -ᵥ a • eX ∈ lA.direction := AffineSubspace.vsub_mem_direction hM_lA hA_lA
      rw [hdir_lA] at h; simpa [planeLine2] using h
    obtain ⟨t₁, ht₁⟩ := Submodule.mem_span_singleton.mp hM_sub_J
    obtain ⟨t₂, ht₂⟩ := Submodule.mem_span_singleton.mp hM_sub_A
    have hM0 : M 0 = a := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) ht₂
      simp [eX, eY] at this; linarith
    have hM1 : M 1 = k := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) ht₁
      simp [eX, eY, hk] at this; linarith
    have hC_sub_M : c • eX - M ∈ lB.direction := by
      have h : c • eX -ᵥ M ∈ lC.direction := AffineSubspace.vsub_mem_direction hC_lC hMC
      rw [hdir_lC] at h; simpa using h
    have hB_sub_J : b • eX - J ∈ lB.direction :=
      AffineSubspace.vsub_mem_direction hB_lB hJ_lB
    have hBJ_ne : b • eX - J ≠ 0 := by
      intro h0
      have hk0 : k = 0 := by
        have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h0
        simpa [eX, eY, hk] using this
      exact hk_ne hk0
    have hspan_lB : Submodule.span ℝ {b • eX - J} = lB.direction := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_singleton_le_iff_mem]; exact hB_sub_J
      · rw [finrank_span_singleton hBJ_ne, ‹Module.finrank ℝ lB.direction = 1›]
    rw [← hspan_lB] at hC_sub_M
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hC_sub_M
    have hs1 : s * (-k) = -k := by
      have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hs
      simpa [hk, hM1, eX, eY] using h
    have hs_eq : s = 1 := by
      have : (s - 1) * (-k) = 0 := by linarith
      have hnk : -k ≠ 0 := neg_ne_zero.mpr hk_ne
      linarith [(mul_eq_zero.mp this).resolve_right hnk]
    have hs0 : b = c - a := by
      have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hs
      simpa [hk, hM0, hs_eq, eX, eY] using h
    linarith
  · rintro rfl
    let m := planeLine2 eY eX
    let lA := planeLine2 (a • eX) eY
    let vB : EuclideanSpace ℝ (Fin 2) := b • eX - eY
    have hvB : vB ≠ 0 := fun h => by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h; simp [vB, eX, eY] at this
    let lB := planeLine2 (b • eX) vB
    let lC := planeLine2 ((a + b) • eX) vB
    refine ⟨finrank_planeLine2 heY, finrank_planeLine2 heX, h13,
      m, lA, lB, lC, finrank_planeLine2 heX, finrank_planeLine2 heY, finrank_planeLine2 hvB,
      finrank_planeLine2 hvB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact parallel_planeLine2 eY 0 eX
    · rw [Set.disjoint_iff_inter_eq_empty]; ext q
      simp only [mem_inter_iff, SetLike.mem_coe, m, mem_planeLine2, mem_empty_iff_false, iff_false]
      rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) ht; simp [eX, eY] at this
    · exact parallel_planeLine2 (a • eX) 0 eY
    · ext q
      simp only [mem_inter_iff, SetLike.mem_coe, lA, mem_planeLine2, mem_singleton_iff, zero_add]
      constructor
      · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
        have hs0 : s = 0 := by
          have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) ht
          simpa [eX, eY] using h1
        subst hs0; simp
      · rintro rfl; exact ⟨⟨0, by simp⟩, ⟨a, rfl⟩⟩
    · ext q
      simp only [mem_inter_iff, SetLike.mem_coe, lB, mem_planeLine2, mem_singleton_iff, zero_add]
      constructor
      · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
        have hs0 : s = 0 := by
          have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) ht
          simpa [vB, eX, eY] using h1
        subst hs0; simp
      · rintro rfl; exact ⟨⟨0, by simp⟩, ⟨b, rfl⟩⟩
    · refine ⟨eY, ?_, mem_planeLine2.mpr ⟨-1, by simp [vB]⟩⟩
      ext q
      simp only [mem_inter_iff, SetLike.mem_coe, m, mem_planeLine2, mem_singleton_iff, zero_add]
      constructor
      · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
        have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) ht
        have hs1 : s = 1 := by simpa [eX, eY] using h1
        subst hs1; simp
      · rintro rfl; exact ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
    · exact parallel_planeLine2 ((a + b) • eX) (b • eX) vB
    · ext q
      simp only [mem_inter_iff, SetLike.mem_coe, lC, mem_planeLine2, mem_singleton_iff, zero_add]
      constructor
      · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
        have hs0 : s = 0 := by
          have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) ht
          simpa [vB, eX, eY] using h1
        subst hs0; simp
      · rintro rfl; exact ⟨⟨0, by simp⟩, ⟨a + b, rfl⟩⟩
    · refine ⟨a • eX + eY, ?_, mem_planeLine2.mpr ⟨-1, by simp [vB, add_smul]⟩⟩
      ext q; simp only [mem_inter_iff, SetLike.mem_coe, lA, m, mem_planeLine2, mem_singleton_iff]
      constructor
      · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
        have hs1 : s = 1 := by
          have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) ht
          simpa [eX, eY] using h1
        subst hs1; simp
      · rintro rfl; exact ⟨⟨1, by simp⟩, ⟨a, by abel⟩⟩

/-- Coordinate equivalence of `PlaneSegmentMul` on the standard plane `ℝ²` with axes
`l₁ = {x = 0}`, `l₃ = {y = 0}`, and unit line `l₂ = {x + y = 1}`:
`PlaneSegmentMul 0 (1,0) (0,1) (a,0) (b,0) (c,0) l₁ l₂ l₃ ↔ a * b = c`. -/
theorem planeSegmentMul_std_iff (a b c : ℝ) :
    let eX : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let eY : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    PlaneSegmentMul (0 : EuclideanSpace ℝ (Fin 2)) eX eY (a • eX) (b • eX) (c • eX)
      (planeLine2 0 eY) (planeLine2 eX (eY - eX)) (planeLine2 0 eX) ↔ a * b = c := by
  intro eX eY
  have heX : eX ≠ 0 := fun h => by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h; simp [eX] at this
  have heY : eY ≠ 0 := fun h => by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h; simp [eY] at this
  have heU : eY - eX ≠ 0 := fun h => by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h; simp [eX, eY] at this
  have h13 : (planeLine2 0 eY : Set (EuclideanSpace ℝ (Fin 2))) ∩
      (planeLine2 0 eX : Set (EuclideanSpace ℝ (Fin 2))) = {0} := by
    ext q; simp only [mem_inter_iff, SetLike.mem_coe, mem_planeLine2, mem_singleton_iff, zero_add]
    constructor
    · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) ht
      have hs0 : s = 0 := by simpa [eX, eY] using h1
      subst hs0; simp
    · rintro rfl; exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  have h21 : (planeLine2 eX (eY - eX) : Set (EuclideanSpace ℝ (Fin 2))) ∩
      (planeLine2 0 eY : Set (EuclideanSpace ℝ (Fin 2))) = {eY} := by
    ext q; simp only [mem_inter_iff, SetLike.mem_coe, mem_planeLine2, mem_singleton_iff, zero_add]
    constructor
    · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) ht; simp [eX, eY] at h0
      have hs1 : s = 1 := by linarith
      subst hs1; simp
    · rintro rfl; exact ⟨⟨1, by simp⟩, ⟨1, by simp⟩⟩
  have h23 : (planeLine2 eX (eY - eX) : Set (EuclideanSpace ℝ (Fin 2))) ∩
      (planeLine2 0 eX : Set (EuclideanSpace ℝ (Fin 2))) = {eX} := by
    ext q; simp only [mem_inter_iff, SetLike.mem_coe, mem_planeLine2, mem_singleton_iff, zero_add]
    constructor
    · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) ht
      have hs0 : s = 0 := by simpa [eX, eY] using h1
      subst hs0; simp
    · rintro rfl; exact ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, lA, lB, lC, _, _, _, hlA_par, hlA_int, hlB_int, hJ_lB,
      hlC_par, hlC_int, ⟨M, hMA, hMC⟩⟩
    have hM_lA : M ∈ lA := (hMA.symm.subset (mem_singleton M)).1
    have hM_l1 : M ∈ planeLine2 0 eY := (hMA.symm.subset (mem_singleton M)).2
    have hA_lA : a • eX ∈ lA := (hlA_int.symm.subset (mem_singleton _)).1
    have hB_lB : b • eX ∈ lB := (hlB_int.symm.subset (mem_singleton _)).1
    have hC_lC : c • eX ∈ lC := (hlC_int.symm.subset (mem_singleton _)).1
    have hdir_lA : lA.direction = (planeLine2 eX (eY - eX)).direction := hlA_par.direction_eq
    have hdir_lC : lC.direction = lB.direction := hlC_par.direction_eq
    obtain ⟨mY, hmY⟩ := mem_planeLine2.mp hM_l1
    rw [zero_add] at hmY
    have hM_sub_A : M - a • eX ∈ Submodule.span ℝ {eY - eX} := by
      have h : M -ᵥ a • eX ∈ lA.direction := AffineSubspace.vsub_mem_direction hM_lA hA_lA
      rw [hdir_lA] at h; simpa [planeLine2] using h
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hM_sub_A
    have ht0 : t = a := by
      have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) ht
      have h' : -t = -a := by simpa [hmY, eX, eY] using h
      linarith
    have ht1 : t = mY := by
      have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) ht
      simpa [hmY, eX, eY] using h
    have hmY_eq : mY = a := by linarith
    have hC_sub_M : c • eX - M ∈ lB.direction := by
      have h : c • eX -ᵥ M ∈ lC.direction := AffineSubspace.vsub_mem_direction hC_lC hMC
      rw [hdir_lC] at h; simpa using h
    have hB_sub_J : b • eX - eY ∈ lB.direction :=
      AffineSubspace.vsub_mem_direction hB_lB hJ_lB
    have hBJ_ne : b • eX - eY ≠ 0 := fun h0 => by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h0; simp [eX, eY] at this
    have hspan_lB : Submodule.span ℝ {b • eX - eY} = lB.direction := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_singleton_le_iff_mem]; exact hB_sub_J
      · rw [finrank_span_singleton hBJ_ne, ‹Module.finrank ℝ lB.direction = 1›]
    rw [← hspan_lB] at hC_sub_M
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hC_sub_M
    have hs1 : s = a := by
      have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hs
      simpa [hmY, hmY_eq, eX, eY] using h
    have hs0 : s * b = c := by
      have h := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hs
      simpa [hmY, hmY_eq, eX, eY] using h
    rw [hs1] at hs0
    exact hs0
  · rintro rfl
    let lA := planeLine2 (a • eX) (eY - eX)
    let vB : EuclideanSpace ℝ (Fin 2) := b • eX - eY
    have hvB : vB ≠ 0 := fun h => by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h; simp [vB, eX, eY] at this
    let lB := planeLine2 (b • eX) vB
    let lC := planeLine2 ((a * b) • eX) vB
    refine ⟨finrank_planeLine2 heY, finrank_planeLine2 heU, finrank_planeLine2 heX,
      h13, h21, h23, heX.symm, heY.symm,
      lA, lB, lC, finrank_planeLine2 heU, finrank_planeLine2 hvB, finrank_planeLine2 hvB,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact parallel_planeLine2 (a • eX) eX (eY - eX)
    · ext q
      simp only [mem_inter_iff, SetLike.mem_coe, lA, mem_planeLine2, mem_singleton_iff, zero_add]
      constructor
      · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
        have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) ht
        have hs0 : s = 0 := by simpa [eX, eY] using h1
        subst hs0; simp
      · rintro rfl; exact ⟨⟨0, by simp⟩, ⟨a, rfl⟩⟩
    · ext q
      simp only [mem_inter_iff, SetLike.mem_coe, lB, mem_planeLine2, mem_singleton_iff, zero_add]
      constructor
      · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
        have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) ht
        have hs0 : s = 0 := by simpa [vB, eX, eY] using h1
        subst hs0; simp
      · rintro rfl; exact ⟨⟨0, by simp⟩, ⟨b, rfl⟩⟩
    · exact mem_planeLine2.mpr ⟨-1, by simp [vB]⟩
    · exact parallel_planeLine2 ((a * b) • eX) (b • eX) vB
    · ext q
      simp only [mem_inter_iff, SetLike.mem_coe, lC, mem_planeLine2, mem_singleton_iff, zero_add]
      constructor
      · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
        have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) ht
        have hs0 : s = 0 := by simpa [vB, eX, eY] using h1
        subst hs0; simp
      · rintro rfl; exact ⟨⟨0, by simp⟩, ⟨a * b, rfl⟩⟩
    · refine ⟨a • eY, ?_, mem_planeLine2.mpr ⟨-a, by
          simp only [vB, smul_sub, neg_smul, mul_smul]
          ext i; fin_cases i <;> simp [eX, eY]⟩⟩
      ext q
      simp only [mem_inter_iff, SetLike.mem_coe, lA, mem_planeLine2, mem_singleton_iff, zero_add]
      constructor
      · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
        have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) ht; simp [eX, eY] at h0
        have hs : s = a := by linarith
        subst hs; simp [smul_sub]
      · rintro rfl; exact ⟨⟨a, by simp [smul_sub]⟩, ⟨a, rfl⟩⟩

end GeometricPlaneArithmetic

end Papers.arxiv_2603_16308
