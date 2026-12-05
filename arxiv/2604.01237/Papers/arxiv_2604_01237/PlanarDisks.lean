module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric L. Grinberg, "Helly's Theorem--A Very
   Early Introduction", arXiv:2604.01237 (v1), https://arxiv.org/abs/2604.01237v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Planar Disks, Venn Diagrams, and Minimalist Helly

This module formalizes Section 6 ("Recalling Venn Diagrams") of Eric L. Grinberg,
*Helly's Theorem--A Very Early Introduction* (`arXiv:2604.01237v1`), under standard Lean axioms.

Rather than deducing Helly's theorem in the plane from Radon's or Carathéodory's theorem, Section 6
develops the geometry of closed planar disks in `EuclideanSpace ℝ (Fin 2)` directly and proves
Helly's theorem for finite families of planar disks via an elementary induction using closest-point
pairs and separating perpendicular / tangent-ray geometry.

## Main declarations

* `Papers.arxiv_2604_01237.SetsMeet`: binary relation expressing that two sets have nonempty
  intersection (`(A ∩ B).Nonempty`).
* `Papers.arxiv_2604_01237.planarPoint`: constructor for points `(x, y)` in the Euclidean plane
  `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2604_01237.PlanarDisk` and `Papers.arxiv_2604_01237.IsPlanarDisk`: closed
  Euclidean disks of positive radius in `EuclideanSpace ℝ (Fin 2)`, together with center/radius
  uniqueness (`PlanarDisk.toSet_injective`).
* `Papers.arxiv_2604_01237.vennDiskA`, `Papers.arxiv_2604_01237.vennDiskB`,
  `Papers.arxiv_2604_01237.vennDiskC`, and
  `Papers.arxiv_2604_01237.vennDisks_pairwise_meet_and_not_all_meet`: the exact three TikZ disks
  illustrating pairwise intersection with empty triple intersection.
* `Papers.arxiv_2604_01237.PlanarDisk.MeetProperly`,
  `Papers.arxiv_2604_01237.PlanarDisk.Osculate`,
  `Papers.arxiv_2604_01237.PlanarDisk.OneContainedInOther`,
  `Papers.arxiv_2604_01237.PlanarDisk.meetProperly_boundary_inter_two_points`, and
  `Papers.arxiv_2604_01237.PlanarDisk.setsMeet_trichotomy`: proper (lens with two-point boundary
  circle intersection and nonempty interior) and improper (osculation or containment) ways in which
  two planar disks meet.
* `Papers.arxiv_2604_01237.minimalist_helly_family`,
  `Papers.arxiv_2604_01237.minimalist_helly_planarDisk_finset`, and
  `Papers.arxiv_2604_01237.minimalist_helly`: Minimalist Helly for planar disks, proved directly
  without Radon's or Carathéodory's theorem via closest-point pairs and perpendicular / tangent-ray
  separation, together with the concrete four-disk witness `minimalist_helly_nonvacuous`.
* `Papers.arxiv_2604_01237.tetrahedralFace`, `Papers.arxiv_2604_01237.stdTetrahedron`,
  `Papers.arxiv_2604_01237.tetrahedralFace_three_inter_nonempty`,
  `Papers.arxiv_2604_01237.tetrahedralFace_iInter_eq_empty`,
  `Papers.arxiv_2604_01237.no_planar_disk_venn_for_tetrahedron`, and
  `Papers.arxiv_2604_01237.no_planar_disk_venn_matching_tetrahedron`: impossibility of
  representing the intersection pattern of the four triangular faces of a tetrahedron by planar
  disks.

## Source correspondence

* `arXiv:2604.01237v1`, §6, lines 164–180 (three-disk Venn diagram): `vennDiskA`, `vennDiskB`,
  `vennDiskC`, `vennDisks_pairwise_meet_and_not_all_meet`.
* `arXiv:2604.01237v1`, §6, line 185 ("sets meet"): `SetsMeet`, `setsMeet_def`, `setsMeet_iff`.
* `arXiv:2604.01237v1`, §6, lines 187–188, 280–385 (Theorem 2, Minimalist Helly, and Radon-free
  proof and remark): `minimalist_helly_family`, `minimalist_helly`, `minimalist_helly_nonvacuous`.
* `arXiv:2604.01237v1`, §6, lines 191–211 (tetrahedral faces vs. planar disk Venn diagrams):
  `tetrahedralFace`, `stdTetrahedron`, `tetrahedralFace_three_inter_nonempty`,
  `tetrahedralFace_iInter_eq_empty`, `no_planar_disk_venn_for_tetrahedron`,
  `no_planar_disk_venn_matching_tetrahedron`.
* `arXiv:2604.01237v1`, §6, lines 214–277 (proper lens intersection, osculation, and containment):
  `PlanarDisk.MeetProperly`, `PlanarDisk.Osculate`, `PlanarDisk.OneContainedInOther`,
  `PlanarDisk.setsMeet_toSet_iff`, `PlanarDisk.osculate_iff_dist_eq_add`,
  `PlanarDisk.oneContainedInOther_iff_dist_le_abs_sub`,
  `PlanarDisk.meetProperly_boundary_inter_two_points`, `PlanarDisk.setsMeet_trichotomy`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace
open Finset Set

namespace Papers.arxiv_2604_01237

/-! ### Set Meeting and Euclidean Plane Coordinates -/

section SetsMeet

/-- Two sets `A` and `B` in a type `α` *meet* if their intersection `A ∩ B` is nonempty. -/
def SetsMeet {α : Type*} (A B : Set α) : Prop :=
  (A ∩ B).Nonempty

/-- Unfolding equation for `SetsMeet`. -/
theorem setsMeet_def {α : Type*} (A B : Set α) : SetsMeet A B = (A ∩ B).Nonempty := by
  rfl

@[simp, grind =]
theorem setsMeet_iff {α : Type*} {A B : Set α} : SetsMeet A B ↔ (A ∩ B).Nonempty := by
  rfl

/-- Symmetry of `SetsMeet`. -/
theorem SetsMeet.symm {α : Type*} {A B : Set α} (h : SetsMeet A B) : SetsMeet B A := by
  rwa [setsMeet_iff, Set.inter_comm]

/-- Commutativity equivalence for `SetsMeet`. -/
theorem setsMeet_comm {α : Type*} (A B : Set α) : SetsMeet A B ↔ SetsMeet B A :=
  ⟨SetsMeet.symm, SetsMeet.symm⟩

end SetsMeet

section PlanarCoordinates

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := by
  by_contra hlt
  have hpos : 0 < a + b := by linarith
  nlinarith

private lemma lt_of_sq_lt_sq_nonneg {a b : ℝ} (h : a ^ 2 < b ^ 2) (hb : 0 ≤ b) : a < b := by
  by_contra hle
  have hnonneg : 0 ≤ a + b := by linarith
  nlinarith

private lemma eq_of_sq_eq_sq_nonneg {a b : ℝ} (h : a ^ 2 = b ^ 2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a = b :=
  le_antisymm (le_of_sq_le_sq_nonneg h.le hb) (le_of_sq_le_sq_nonneg h.symm.le ha)

/-- Construct the point `(x, y)` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarPoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

@[simp]
theorem planarPoint_zero (x y : ℝ) : planarPoint x y 0 = x := by
  rfl

@[simp]
theorem planarPoint_one (x y : ℝ) : planarPoint x y 1 = y := by
  rfl

@[simp]
theorem planarPoint_zero_zero : planarPoint 0 0 = 0 := by
  ext i; fin_cases i <;> rfl

@[simp]
theorem planarPoint_add (x₁ y₁ x₂ y₂ : ℝ) :
    planarPoint x₁ y₁ + planarPoint x₂ y₂ = planarPoint (x₁ + x₂) (y₁ + y₂) := by
  ext i; fin_cases i <;> rfl

@[simp]
theorem planarPoint_sub (x₁ y₁ x₂ y₂ : ℝ) :
    planarPoint x₁ y₁ - planarPoint x₂ y₂ = planarPoint (x₁ - x₂) (y₁ - y₂) := by
  ext i; fin_cases i <;> rfl

@[simp]
theorem planarPoint_smul (c x y : ℝ) :
    c • planarPoint x y = planarPoint (c * x) (c * y) := by
  ext i; fin_cases i <;> rfl

private lemma norm_sq_eq_coords (p : EuclideanSpace ℝ (Fin 2)) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp

private lemma inner_eq_coords (p q : EuclideanSpace ℝ (Fin 2)) :
    ⟪p, q⟫_ℝ = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

@[simp]
theorem norm_planarPoint_sq (x y : ℝ) : ‖planarPoint x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_sq_eq_coords]; simp

private lemma norm_planarPoint_one_zero : ‖planarPoint 1 0‖ = 1 :=
  eq_of_sq_eq_sq_nonneg (by simp) (norm_nonneg _) zero_le_one

@[simp]
theorem dist_planarPoint_sq (x₁ y₁ x₂ y₂ : ℝ) :
    dist (planarPoint x₁ y₁) (planarPoint x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [dist_eq_norm, planarPoint_sub, norm_planarPoint_sq]

@[simp]
theorem inner_planarPoint (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪planarPoint x₁ y₁, planarPoint x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  rw [inner_eq_coords]; simp

/-- Counterclockwise 90-degree rotation `(x, y) ↦ (-y, x)` on `EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def perp2 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarPoint (-v 1) (v 0)

private lemma norm_perp2_sq (v : EuclideanSpace ℝ (Fin 2)) : ‖perp2 v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [perp2, norm_planarPoint_sq, norm_sq_eq_coords]; ring

private lemma inner_perp2_self (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, perp2 v⟫_ℝ = 0 := by
  rw [inner_eq_coords, perp2]; simp; ring

private lemma inner_self_perp2 (v : EuclideanSpace ℝ (Fin 2)) : ⟪perp2 v, v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_perp2_self]

private lemma norm_sq_smul_eq_ortho_decomp (v x : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 • x = ⟪x, v⟫_ℝ • v + ⟪x, perp2 v⟫_ℝ • perp2 v := by
  ext i
  rw [norm_sq_eq_coords, inner_eq_coords, inner_eq_coords]
  fin_cases i <;> simp [perp2] <;> ring

private lemma norm_sq_mul_inner_eq_ortho (v x u : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 * ⟪x, u⟫_ℝ = ⟪x, v⟫_ℝ * ⟪u, v⟫_ℝ + ⟪x, perp2 v⟫_ℝ * ⟪u, perp2 v⟫_ℝ := by
  have h := congrArg (fun w ↦ ⟪w, u⟫_ℝ) (norm_sq_smul_eq_ortho_decomp v x)
  rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm u v, real_inner_comm u (perp2 v)] at h
  exact h

private lemma norm_sq_mul_norm_sq_eq_ortho (v u : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 * ‖u‖ ^ 2 = ⟪u, v⟫_ℝ ^ 2 + ⟪u, perp2 v⟫_ℝ ^ 2 := by
  have h := norm_sq_mul_inner_eq_ortho v u u
  rwa [real_inner_self_eq_norm_sq, ← sq, ← sq] at h

private lemma ortho_unit_combo_sq {e : EuclideanSpace ℝ (Fin 2)} (he : ‖e‖ = 1) (α β : ℝ) :
    ‖α • e + β • perp2 e‖ ^ 2 = α ^ 2 + β ^ 2 := by
  have he_perp : ‖perp2 e‖ = 1 :=
    eq_of_sq_eq_sq_nonneg (by rw [norm_perp2_sq, he]) (norm_nonneg _) zero_le_one
  rw [norm_add_sq_real, norm_smul, norm_smul, he, he_perp, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right, inner_perp2_self,
    mul_zero, mul_zero, mul_zero, add_zero]

end PlanarCoordinates

/-! ### Closed Planar Disks and Uniqueness of Center and Radius -/

/-- A closed Euclidean disk of strictly positive radius in `EuclideanSpace ℝ (Fin 2)`. -/
@[ext]
structure PlanarDisk where
  /-- Center of the planar disk. -/
  center : EuclideanSpace ℝ (Fin 2)
  /-- Radius of the planar disk. -/
  radius : ℝ
  /-- Positivity of the radius. -/
  radius_pos : 0 < radius

namespace PlanarDisk

/-- Underlying closed point set `Metric.closedBall d.center d.radius` of a planar disk `d`. -/
noncomputable def toSet (d : PlanarDisk) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall d.center d.radius

/-- Boundary circle `Metric.sphere d.center d.radius` of a planar disk `d`. -/
noncomputable def boundaryCircle (d : PlanarDisk) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.sphere d.center d.radius

theorem toSet_def (d : PlanarDisk) : d.toSet = Metric.closedBall d.center d.radius := by
  rfl

theorem boundaryCircle_def (d : PlanarDisk) :
    d.boundaryCircle = Metric.sphere d.center d.radius := by
  rfl

@[simp, grind =]
theorem mem_toSet_iff {d : PlanarDisk} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ d.toSet ↔ dist p d.center ≤ d.radius := by
  rfl

@[simp, grind =]
theorem mem_boundaryCircle_iff {d : PlanarDisk} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ d.boundaryCircle ↔ dist p d.center = d.radius := by
  rfl

/-- Every planar disk is nonempty since it contains its center. -/
theorem toSet_nonempty (d : PlanarDisk) : d.toSet.Nonempty :=
  ⟨d.center, by simp [d.radius_pos.le]⟩

/-- Inclusion of one planar disk in another is equivalent to `dist c₁ c₂ + r₁ ≤ r₂`. -/
theorem toSet_subset_toSet_iff {d₁ d₂ : PlanarDisk} :
    d₁.toSet ⊆ d₂.toSet ↔ dist d₁.center d₂.center + d₁.radius ≤ d₂.radius := by
  constructor
  · intro hsub
    by_cases hc : d₁.center = d₂.center
    · have hp : d₂.center + d₁.radius • planarPoint 1 0 ∈ d₁.toSet := by
        rw [mem_toSet_iff, ← hc, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg d₁.radius_pos.le, norm_planarPoint_one_zero, mul_one]
      have hp2 := mem_toSet_iff.mp (hsub hp)
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg d₁.radius_pos.le,
        norm_planarPoint_one_zero, mul_one] at hp2
      simpa [hc] using hp2
    · let w := d₁.center - d₂.center
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hc)
      let p := d₁.center + (d₁.radius * ‖w‖⁻¹) • w
      have hp1 : p ∈ d₁.toSet := by
        rw [mem_toSet_iff, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (mul_nonneg d₁.radius_pos.le (inv_nonneg.mpr hw_pos.le)),
          mul_assoc, inv_mul_cancel₀ hw_pos.ne', mul_one]
      have hp2 : dist p d₂.center ≤ d₂.radius := mem_toSet_iff.mp (hsub hp1)
      have hdiff : p - d₂.center = (1 + d₁.radius * ‖w‖⁻¹) • w := by simp only [p, w]; module
      have hpos_coef : 0 ≤ 1 + d₁.radius * ‖w‖⁻¹ :=
        add_nonneg zero_le_one (mul_nonneg d₁.radius_pos.le (inv_nonneg.mpr hw_pos.le))
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hpos_coef, add_mul, one_mul,
        mul_assoc, inv_mul_cancel₀ hw_pos.ne', mul_one] at hp2
      rwa [dist_eq_norm]
  · intro hle p hp
    rw [mem_toSet_iff] at hp ⊢
    exact (dist_triangle p d₁.center d₂.center).trans (by linarith)

/-- A planar disk is uniquely determined by its underlying closed ball `toSet`. -/
theorem toSet_injective : Function.Injective PlanarDisk.toSet := by
  intro d₁ d₂ hEq
  have h12 := toSet_subset_toSet_iff.mp hEq.le
  have h21 := toSet_subset_toSet_iff.mp hEq.symm.le
  rw [dist_comm] at h21
  have hd_nonneg := dist_nonneg (x := d₁.center) (y := d₂.center)
  ext1
  · exact dist_eq_zero.mp (by linarith)
  · linarith

@[simp]
theorem toSet_inj {d₁ d₂ : PlanarDisk} : d₁.toSet = d₂.toSet ↔ d₁ = d₂ :=
  toSet_injective.eq_iff

end PlanarDisk

/-- A subset `D` of `EuclideanSpace ℝ (Fin 2)` is a planar disk if it is a closed Euclidean ball of
strictly positive radius. -/
def IsPlanarDisk (D : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ D = Metric.closedBall c r

/-- Unfolding equation for `IsPlanarDisk`. -/
theorem isPlanarDisk_def (D : Set (EuclideanSpace ℝ (Fin 2))) :
    IsPlanarDisk D = ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ D = Metric.closedBall c r :=
  by rfl

@[simp, grind =]
theorem isPlanarDisk_iff {D : Set (EuclideanSpace ℝ (Fin 2))} :
    IsPlanarDisk D ↔ ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ D = Metric.closedBall c r :=
  by rfl

/-- Every `PlanarDisk` yields a set satisfying `IsPlanarDisk`. -/
theorem PlanarDisk.isPlanarDisk_toSet (d : PlanarDisk) : IsPlanarDisk d.toSet :=
  ⟨d.center, d.radius, d.radius_pos, d.toSet_def⟩

/-! ### Proper and Improper Ways Planar Disks Meet -/

namespace PlanarDisk

/-- Two planar disks *meet properly* when the distance between their centers lies strictly between
the absolute difference and the sum of their radii (`|r₁ - r₂| < dist c₁ c₂ < r₁ + r₂`), forming a
lens bounded by two circular arcs. -/
def MeetProperly (d₁ d₂ : PlanarDisk) : Prop :=
  |d₁.radius - d₂.radius| < dist d₁.center d₂.center ∧
    dist d₁.center d₂.center < d₁.radius + d₂.radius

/-- Two planar disks *osculate* when their intersection consists of a unique point. -/
def Osculate (d₁ d₂ : PlanarDisk) : Prop :=
  ∃! p, p ∈ d₁.toSet ∩ d₂.toSet

/-- Two planar disks meet by *containment* when one disk is a subset of the other. -/
def OneContainedInOther (d₁ d₂ : PlanarDisk) : Prop :=
  d₁.toSet ⊆ d₂.toSet ∨ d₂.toSet ⊆ d₁.toSet

@[simp, grind =]
theorem meetProperly_iff {d₁ d₂ : PlanarDisk} :
    d₁.MeetProperly d₂ ↔
      |d₁.radius - d₂.radius| < dist d₁.center d₂.center ∧
        dist d₁.center d₂.center < d₁.radius + d₂.radius := by
  rfl

@[simp, grind =]
theorem osculate_iff {d₁ d₂ : PlanarDisk} :
    d₁.Osculate d₂ ↔ ∃! p, p ∈ d₁.toSet ∩ d₂.toSet := by
  rfl

@[simp, grind =]
theorem oneContainedInOther_iff {d₁ d₂ : PlanarDisk} :
    d₁.OneContainedInOther d₂ ↔ d₁.toSet ⊆ d₂.toSet ∨ d₂.toSet ⊆ d₁.toSet := by
  rfl

/-- Two planar disks meet if and only if the distance between their centers is at most the sum of
their radii. -/
theorem setsMeet_toSet_iff (d₁ d₂ : PlanarDisk) :
    SetsMeet d₁.toSet d₂.toSet ↔ dist d₁.center d₂.center ≤ d₁.radius + d₂.radius := by
  constructor
  · rintro ⟨p, hp₁, hp₂⟩
    rw [mem_toSet_iff] at hp₁ hp₂
    have htri := dist_triangle d₁.center p d₂.center
    rw [dist_comm d₁.center p] at htri
    linarith
  · intro hdist
    let D := dist d₁.center d₂.center
    by_cases hle : D ≤ d₁.radius
    · refine ⟨d₂.center, ?_, by simp [d₂.radius_pos.le]⟩
      rw [mem_toSet_iff, dist_comm]; exact hle
    · push Not at hle
      have hD_pos : 0 < D := d₁.radius_pos.trans hle
      let t := d₁.radius / D
      let p := d₁.center + t • (d₂.center - d₁.center)
      refine ⟨p, ?_, ?_⟩
      · rw [mem_toSet_iff, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (div_nonneg d₁.radius_pos.le hD_pos.le),
          ← dist_eq_norm', div_mul_cancel₀ _ hD_pos.ne']
      · have hdiff : p - d₂.center = (t - 1) • (d₂.center - d₁.center) := by simp only [p]; module
        have ht1 : t ≤ 1 := (div_le_one hD_pos).mpr hle.le
        rw [mem_toSet_iff, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr ht1), neg_sub, ← dist_eq_norm', sub_mul, one_mul,
          div_mul_cancel₀ _ hD_pos.ne']
        linarith

/-- Whenever `dist d₁.center d₂.center < d₁.radius + d₂.radius`, the open balls of `d₁` and `d₂`
meet, so `interior (d₁.toSet ∩ d₂.toSet)` is nonempty. -/
private lemma interior_inter_nonempty_of_dist_lt_add {d₁ d₂ : PlanarDisk}
    (hlt : dist d₁.center d₂.center < d₁.radius + d₂.radius) :
    (interior (d₁.toSet ∩ d₂.toSet)).Nonempty := by
  rw [interior_inter, toSet_def, toSet_def,
    interior_closedBall d₁.center d₁.radius_pos.ne',
    interior_closedBall d₂.center d₂.radius_pos.ne']
  let D := dist d₁.center d₂.center
  by_cases hle : D < d₁.radius
  · refine ⟨d₂.center, ?_, Metric.mem_ball_self d₂.radius_pos⟩
    rw [Metric.mem_ball, dist_comm]; exact hle
  · push Not at hle
    have hD_pos : 0 < D := d₁.radius_pos.trans_le hle
    let δ := min (d₁.radius / 2) ((d₁.radius + d₂.radius - D) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos d₁.radius_pos) (half_pos (sub_pos.mpr hlt))
    have hδ_lt : δ < d₁.radius := (min_le_left _ _).trans_lt (half_lt_self d₁.radius_pos)
    let t := (d₁.radius - δ) / D
    have ht_pos : 0 < t := div_pos (sub_pos.mpr hδ_lt) hD_pos
    have ht_lt_one : t < 1 := (div_lt_one hD_pos).mpr (by linarith)
    let q := d₁.center + t • (d₂.center - d₁.center)
    refine ⟨q, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le, ← dist_eq_norm', div_mul_cancel₀ _ hD_pos.ne']
      linarith
    · have hdiff : q - d₂.center = (t - 1) • (d₂.center - d₁.center) := by simp only [q]; module
      have hδ_le₂ : δ ≤ (d₁.radius + d₂.radius - D) / 2 := min_le_right _ _
      rw [Metric.mem_ball, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
        abs_of_neg (sub_neg.mpr ht_lt_one), neg_sub, ← dist_eq_norm', sub_mul, one_mul,
        div_mul_cancel₀ _ hD_pos.ne']
      linarith

/-- Two planar disks osculate (meet in a unique point) if and only if the distance between their
centers equals the sum of their radii. -/
theorem osculate_iff_dist_eq_add (d₁ d₂ : PlanarDisk) :
    d₁.Osculate d₂ ↔ dist d₁.center d₂.center = d₁.radius + d₂.radius := by
  constructor
  · intro ⟨p, hp, hp_uniq⟩
    have hle := (setsMeet_toSet_iff d₁ d₂).mp ⟨p, hp⟩
    rcases hle.lt_or_eq with hlt | heq
    · exfalso
      obtain ⟨q, hq⟩ := interior_inter_nonempty_of_dist_lt_add hlt
      rw [interior_inter, toSet_def, toSet_def,
        interior_closedBall d₁.center d₁.radius_pos.ne',
        interior_closedBall d₂.center d₂.radius_pos.ne'] at hq
      rcases hq with ⟨hq₁, hq₂⟩
      rw [Metric.mem_ball] at hq₁ hq₂
      let ε := min (d₁.radius - dist q d₁.center) (d₂.radius - dist q d₂.center) / 2
      have hε_pos : 0 < ε := half_pos (lt_min (sub_pos.mpr hq₁) (sub_pos.mpr hq₂))
      let q' := q + ε • planarPoint 1 0
      have hq_mem : q ∈ d₁.toSet ∩ d₂.toSet := ⟨hq₁.le, hq₂.le⟩
      have hq'_mem : q' ∈ d₁.toSet ∩ d₂.toSet := by
        have hstep : dist q' q = ε := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hε_pos.le, norm_planarPoint_one_zero, mul_one]
        have h1 : ε ≤ (d₁.radius - dist q d₁.center) / 2 :=
          div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        have h2 : ε ≤ (d₂.radius - dist q d₂.center) / 2 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        exact ⟨mem_toSet_iff.mpr (by linarith [dist_triangle q' q d₁.center]),
          mem_toSet_iff.mpr (by linarith [dist_triangle q' q d₂.center])⟩
      have h0 : q' 0 = q 0 :=
        congrArg (fun x ↦ x 0) ((hp_uniq q' hq'_mem).trans (hp_uniq q hq_mem).symm)
      simp [q'] at h0
      linarith
    · exact heq
  · intro heq
    let D := dist d₁.center d₂.center
    have hD_pos : 0 < D := by dsimp [D]; linarith [d₁.radius_pos, d₂.radius_pos]
    let p := d₁.center + (d₁.radius / D) • (d₂.center - d₁.center)
    refine ⟨p, ?_, ?_⟩
    · constructor
      · rw [mem_toSet_iff, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (div_nonneg d₁.radius_pos.le hD_pos.le),
          ← dist_eq_norm', div_mul_cancel₀ _ hD_pos.ne']
      · have hdiff : p - d₂.center = (-(d₂.radius / D)) • (d₂.center - d₁.center) := by
          have ht : d₁.radius / D - 1 = -(d₂.radius / D) := by
            have hD_ne : D ≠ 0 := hD_pos.ne'
            rw [div_sub_one hD_ne, ← neg_div]
            congr 1; dsimp [D]; linarith
          calc p - d₂.center
              = (d₁.radius / D - 1) • (d₂.center - d₁.center) := by simp only [p]; module
            _ = (-(d₂.radius / D)) • (d₂.center - d₁.center) := by rw [ht]
        rw [mem_toSet_iff, dist_eq_norm, hdiff, norm_smul, norm_neg,
          Real.norm_of_nonneg (div_nonneg d₂.radius_pos.le hD_pos.le),
          ← dist_eq_norm', div_mul_cancel₀ _ hD_pos.ne']
    · rintro q ⟨hq₁, hq₂⟩
      rw [mem_toSet_iff, dist_eq_norm] at hq₁ hq₂
      let u₁ := q - d₁.center
      let u₂ := d₂.center - q
      have hu₁ : ‖u₁‖ ≤ d₁.radius := hq₁
      have hu₂ : ‖u₂‖ ≤ d₂.radius := by rwa [← norm_neg, neg_sub] at hq₂
      have hsum : u₁ + u₂ = d₂.center - d₁.center := sub_add_sub_cancel' q d₁.center d₂.center
      have hsum_norm : ‖u₁ + u₂‖ = d₁.radius + d₂.radius := by
        rw [hsum, ← dist_eq_norm', heq]
      have htri : ‖u₁ + u₂‖ ≤ ‖u₁‖ + ‖u₂‖ := norm_add_le u₁ u₂
      have hu₁_eq : ‖u₁‖ = d₁.radius := by linarith
      have hu₂_eq : ‖u₂‖ = d₂.radius := by linarith
      have hinner : ⟪u₁, u₂⟫_ℝ = d₁.radius * d₂.radius := by
        have hsq := norm_add_sq_real u₁ u₂
        rw [hsum_norm, hu₁_eq, hu₂_eq] at hsq
        linarith
      have hcomb_sq : ‖d₂.radius • u₁ - d₁.radius • u₂‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, norm_smul, norm_smul,
          Real.norm_of_nonneg d₂.radius_pos.le, Real.norm_of_nonneg d₁.radius_pos.le,
          hu₁_eq, hu₂_eq, real_inner_smul_left, real_inner_smul_right, hinner]
        ring
      have hcomb : d₂.radius • u₁ = d₁.radius • u₂ :=
        sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hcomb_sq))
      have hD_smul : D • u₁ = d₁.radius • (d₂.center - d₁.center) := by
        calc D • u₁
            = (d₁.radius + d₂.radius) • u₁ := by dsimp [D]; rw [heq]
          _ = d₁.radius • u₁ + d₂.radius • u₁ := add_smul _ _ _
          _ = d₁.radius • u₁ + d₁.radius • u₂ := by rw [hcomb]
          _ = d₁.radius • (d₂.center - d₁.center) := by rw [← smul_add, hsum]
      have hu₁_val : u₁ = (d₁.radius / D) • (d₂.center - d₁.center) := by
        rw [div_eq_inv_mul, mul_smul, ← hD_smul, inv_smul_smul₀ hD_pos.ne']
      calc q = d₁.center + u₁ := (add_sub_cancel d₁.center q).symm
        _ = p := by rw [hu₁_val]

/-- One planar disk is contained in the other if and only if the distance between their centers is
at most `|d₁.radius - d₂.radius|`. -/
theorem oneContainedInOther_iff_dist_le_abs_sub (d₁ d₂ : PlanarDisk) :
    d₁.OneContainedInOther d₂ ↔ dist d₁.center d₂.center ≤ |d₁.radius - d₂.radius| := by
  rw [oneContainedInOther_iff, toSet_subset_toSet_iff, toSet_subset_toSet_iff,
    dist_comm d₂.center d₁.center, le_abs]
  exact ⟨fun h ↦ h.elim (fun h₁ ↦ Or.inr (by linarith)) (fun h₂ ↦ Or.inl (by linarith)),
    fun h ↦ h.elim (fun h₁ ↦ Or.inr (by linarith)) (fun h₂ ↦ Or.inl (by linarith))⟩

/-- When two planar disks meet properly, their boundary circles intersect in exactly two distinct
points `p ≠ q` and the interior of their lens intersection `d₁.toSet ∩ d₂.toSet` is nonempty. -/
theorem meetProperly_boundary_inter_two_points {d₁ d₂ : PlanarDisk}
    (h : d₁.MeetProperly d₂) :
    (∃ p q : EuclideanSpace ℝ (Fin 2),
      p ≠ q ∧ d₁.boundaryCircle ∩ d₂.boundaryCircle = {p, q}) ∧
      (interior (d₁.toSet ∩ d₂.toSet)).Nonempty := by
  refine ⟨?_, interior_inter_nonempty_of_dist_lt_add h.2⟩
  rcases h with ⟨hgt, hlt⟩
  let D := dist d₁.center d₂.center
  have hD_pos : 0 < D := (abs_nonneg _).trans_lt hgt
  let e := D⁻¹ • (d₂.center - d₁.center)
  have he_diff : D • e = d₂.center - d₁.center := smul_inv_smul₀ hD_pos.ne' _
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hD_pos.le), ← dist_eq_norm',
      inv_mul_cancel₀ hD_pos.ne']
  have he_norm_sq : ‖e‖ ^ 2 = 1 := by rw [he_norm, one_pow]
  have heperp_norm_sq : ‖perp2 e‖ ^ 2 = 1 := (norm_perp2_sq e).trans he_norm_sq
  have heperp_norm : ‖perp2 e‖ = 1 :=
    eq_of_sq_eq_sq_nonneg (by rw [heperp_norm_sq, one_pow]) (norm_nonneg _) zero_le_one
  have hcombo_sq : ∀ α β : ℝ, ‖α • e + β • perp2 e‖ ^ 2 = α ^ 2 + β ^ 2 :=
    ortho_unit_combo_sq he_norm
  let a := (D ^ 2 + d₁.radius ^ 2 - d₂.radius ^ 2) / (2 * D)
  have hrad_pos : 0 < d₁.radius ^ 2 - a ^ 2 := by
    have hsq1 : (d₁.radius - d₂.radius) ^ 2 < D ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_pos hD_pos])
    have hsq2 : D ^ 2 < (d₁.radius + d₂.radius) ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_pos hD_pos, abs_of_pos (add_pos d₁.radius_pos d₂.radius_pos)])
    have hident :
        d₁.radius ^ 2 - a ^ 2 =
          ((d₁.radius + d₂.radius) ^ 2 - D ^ 2) * (D ^ 2 - (d₁.radius - d₂.radius) ^ 2) /
            (4 * D ^ 2) := by
      simp only [a]; field_simp [hD_pos.ne']; ring
    rw [hident]
    exact div_pos (mul_pos (sub_pos.mpr hsq2) (sub_pos.mpr hsq1)) (by positivity)
  let hht := Real.sqrt (d₁.radius ^ 2 - a ^ 2)
  have hh_pos : 0 < hht := Real.sqrt_pos.mpr hrad_pos
  have hh_sq : hht ^ 2 = d₁.radius ^ 2 - a ^ 2 := Real.sq_sqrt hrad_pos.le
  let p := d₁.center + a • e + hht • perp2 e
  let q := d₁.center + a • e - hht • perp2 e
  refine ⟨p, q, ?_, ?_⟩
  · intro hpq
    have hdiff : (2 * hht) • perp2 e = 0 := by
      calc (2 * hht) • perp2 e = p - q := by simp only [p, q]; module
        _ = 0 := sub_eq_zero.mpr hpq
    have h0 : ‖(2 * hht) • perp2 e‖ = 0 := by simp [hdiff]
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * hht), heperp_norm, mul_one] at h0
    linarith
  · ext z
    simp only [Set.mem_inter_iff, mem_boundaryCircle_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    let w := z - d₁.center
    let ξ := ⟪w, e⟫_ℝ
    let η := ⟪w, perp2 e⟫_ℝ
    have hw_decomp : w = ξ • e + η • perp2 e := by
      simpa [he_norm_sq] using norm_sq_smul_eq_ortho_decomp e w
    have hw_norm_sq : ‖w‖ ^ 2 = ξ ^ 2 + η ^ 2 := by
      simpa [he_norm_sq] using norm_sq_mul_norm_sq_eq_ortho e w
    have hw2_eq : z - d₂.center = (ξ - D) • e + η • perp2 e := by
      calc z - d₂.center = w - D • e := by rw [he_diff]; simp only [w]; module
        _ = (ξ • e + η • perp2 e) - D • e := by rw [hw_decomp]
        _ = (ξ - D) • e + η • perp2 e := by module
    have hw2_norm_sq : ‖z - d₂.center‖ ^ 2 = (ξ - D) ^ 2 + η ^ 2 := by
      rw [hw2_eq, hcombo_sq]
    constructor
    · rintro ⟨hz₁, hz₂⟩
      rw [dist_eq_norm] at hz₁ hz₂
      have h1 : ξ ^ 2 + η ^ 2 = d₁.radius ^ 2 := by rw [← hw_norm_sq, hz₁]
      have h2 : (ξ - D) ^ 2 + η ^ 2 = d₂.radius ^ 2 := by rw [← hw2_norm_sq, hz₂]
      have hξ : ξ = a := by
        rw [eq_div_iff (by positivity : (2 * D : ℝ) ≠ 0)]
        linarith
      have hη_sq : η ^ 2 = hht ^ 2 := by rw [hh_sq, ← hξ]; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hη_sq with hη | hη
      · left
        calc z = d₁.center + w := (add_sub_cancel d₁.center z).symm
          _ = d₁.center + (a • e + hht • perp2 e) := by rw [hw_decomp, hξ, hη]
          _ = p := by simp only [p]; module
      · right
        calc z = d₁.center + w := (add_sub_cancel d₁.center z).symm
          _ = d₁.center + (a • e + (-hht) • perp2 e) := by rw [hw_decomp, hξ, hη]
          _ = q := by simp only [q]; module
    · have check_pt : ∀ s : ℝ, s ^ 2 = hht ^ 2 →
          let z' := d₁.center + a • e + s • perp2 e
          dist z' d₁.center = d₁.radius ∧ dist z' d₂.center = d₂.radius := by
        intro s hs_sq z'
        have hw' : z' - d₁.center = a • e + s • perp2 e := by simp only [z']; module
        have hw1_sq : ‖z' - d₁.center‖ ^ 2 = d₁.radius ^ 2 := by
          rw [hw', hcombo_sq, hs_sq, hh_sq]; ring
        have hw2' : z' - d₂.center = (a - D) • e + s • perp2 e := by
          calc z' - d₂.center = (z' - d₁.center) - D • e := by rw [he_diff]; module
            _ = (a - D) • e + s • perp2 e := by rw [hw']; module
        have hw2'_sq : ‖z' - d₂.center‖ ^ 2 = d₂.radius ^ 2 := by
          rw [hw2', hcombo_sq, hs_sq, hh_sq]
          simp only [a]; field_simp [hD_pos.ne']; ring
        have hd1 : dist z' d₁.center = d₁.radius := by
          rw [dist_eq_norm]
          exact eq_of_sq_eq_sq_nonneg hw1_sq (norm_nonneg _) d₁.radius_pos.le
        have hd2 : dist z' d₂.center = d₂.radius := by
          rw [dist_eq_norm]
          exact eq_of_sq_eq_sq_nonneg hw2'_sq (norm_nonneg _) d₂.radius_pos.le
        exact ⟨hd1, hd2⟩
      rintro (rfl | rfl)
      · exact check_pt hht rfl
      · simpa [q, sub_eq_add_neg, neg_smul] using check_pt (-hht) (neg_sq hht)

/-- Two planar disks meet in at most one of the three ways (`MeetProperly`, `Osculate`,
`OneContainedInOther`), and if they meet then at least one of the three holds. -/
theorem setsMeet_trichotomy (d₁ d₂ : PlanarDisk) :
    (SetsMeet d₁.toSet d₂.toSet ↔
      d₁.MeetProperly d₂ ∨ d₁.Osculate d₂ ∨ d₁.OneContainedInOther d₂) ∧
      ¬ (d₁.MeetProperly d₂ ∧ d₁.Osculate d₂) ∧
      ¬ (d₁.MeetProperly d₂ ∧ d₁.OneContainedInOther d₂) ∧
      ¬ (d₁.Osculate d₂ ∧ d₁.OneContainedInOther d₂) := by
  rw [setsMeet_toSet_iff, meetProperly_iff, osculate_iff_dist_eq_add,
    oneContainedInOther_iff_dist_le_abs_sub]
  have habs_lt : |d₁.radius - d₂.radius| < d₁.radius + d₂.radius :=
    abs_lt.mpr ⟨by linarith [d₁.radius_pos], by linarith [d₂.radius_pos]⟩
  refine ⟨⟨fun hle ↦ ?_, ?_⟩, fun ⟨⟨_, hlt⟩, heq⟩ ↦ by linarith,
    fun ⟨⟨hgt, _⟩, hcont⟩ ↦ by linarith, fun ⟨heq, hcont⟩ ↦ by linarith⟩
  · rcases le_or_gt (dist d₁.center d₂.center) |d₁.radius - d₂.radius| with hcont | hgt
    · exact Or.inr (Or.inr hcont)
    · exact hle.lt_or_eq.elim (fun hlt ↦ Or.inl ⟨hgt, hlt⟩) (fun heq ↦ Or.inr (Or.inl heq))
  · rintro (⟨_, hlt⟩ | heq | hcont)
    · exact hlt.le
    · exact heq.le
    · exact hcont.trans habs_lt.le

end PlanarDisk

/-! ### Exact Three-Disk Venn Diagram -/

/-- First disk of the three-disk Venn configuration, centered at `(-3 / 5, -3 / 5)` with radius
`3 / 2`. -/
noncomputable def vennDiskA : PlanarDisk where
  center := planarPoint (-3 / 5) (-3 / 5)
  radius := 3 / 2
  radius_pos := by norm_num

/-- Second disk of the three-disk Venn configuration, centered at polar coordinates `(60°, 2)`
(`(2 cos(π / 3), 2 sin(π / 3))`) with radius `3 / 2`. -/
noncomputable def vennDiskB : PlanarDisk where
  center := planarPoint (2 * Real.cos (Real.pi / 3)) (2 * Real.sin (Real.pi / 3))
  radius := 3 / 2
  radius_pos := by norm_num

/-- Third disk of the three-disk Venn configuration, centered at polar coordinates `(-17°, 11 / 5)`
(`((11 / 5) cos(-17π / 180), (11 / 5) sin(-17π / 180))`) with radius `7 / 5`. -/
noncomputable def vennDiskC : PlanarDisk where
  center := planarPoint ((11 / 5) * Real.cos (-17 * Real.pi / 180))
    ((11 / 5) * Real.sin (-17 * Real.pi / 180))
  radius := 7 / 5
  radius_pos := by norm_num

@[simp] theorem vennDiskA_center : vennDiskA.center = planarPoint (-3 / 5) (-3 / 5) := by rfl
@[simp] theorem vennDiskA_radius : vennDiskA.radius = 3 / 2 := by rfl
@[simp] theorem vennDiskB_center :
    vennDiskB.center = planarPoint (2 * Real.cos (Real.pi / 3)) (2 * Real.sin (Real.pi / 3)) := by
  rfl
@[simp] theorem vennDiskB_radius : vennDiskB.radius = 3 / 2 := by rfl
@[simp] theorem vennDiskC_center :
    vennDiskC.center = planarPoint ((11 / 5) * Real.cos (-17 * Real.pi / 180))
      ((11 / 5) * Real.sin (-17 * Real.pi / 180)) := by rfl
@[simp] theorem vennDiskC_radius : vennDiskC.radius = 7 / 5 := by rfl

private lemma venn_trig_bounds :
    (173 / 100 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 174 / 100 ∧
      (955 / 1000 : ℝ) < Real.cos (-17 * Real.pi / 180) ∧
      Real.cos (-17 * Real.pi / 180) ≤ 1 ∧
      (-3 / 10 : ℝ) < Real.sin (-17 * Real.pi / 180) ∧
      Real.sin (-17 * Real.pi / 180) < -28 / 100 := by
  have hsq3_lo : (173 / 100 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsq3_hi : Real.sqrt 3 < 174 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  let θ := 17 * Real.pi / 180
  have hθ_lo : (29 / 100 : ℝ) < θ := by have := Real.pi_gt_d2; dsimp [θ]; linarith
  have hθ_hi : θ < 3 / 10 := by have := Real.pi_lt_d2; dsimp [θ]; linarith
  have hθ_pos : 0 < θ := by linarith
  have hneg_eq : (-17 * Real.pi / 180 : ℝ) = -θ := by dsimp [θ]; ring
  have hcos_lo : (955 / 1000 : ℝ) < Real.cos (-17 * Real.pi / 180) := by
    rw [hneg_eq, Real.cos_neg]
    have h1 := Real.one_sub_sq_div_two_lt_cos hθ_pos.ne'
    have h2 : θ ^ 2 < (3 / 10 : ℝ) ^ 2 := pow_lt_pow_left₀ hθ_hi hθ_pos.le (by norm_num)
    linarith
  have hsin_lo : (-3 / 10 : ℝ) < Real.sin (-17 * Real.pi / 180) := by
    rw [hneg_eq, Real.sin_neg]; linarith [Real.sin_le hθ_pos.le]
  have hsin_hi : Real.sin (-17 * Real.pi / 180) < -28 / 100 := by
    rw [hneg_eq, Real.sin_neg]
    have h1 := Real.sin_ge_sub_cube hθ_pos.le
    have hcube : θ ^ 3 < (3 / 10 : ℝ) ^ 3 := pow_lt_pow_left₀ hθ_hi hθ_pos.le (by norm_num)
    linarith
  exact ⟨hsq3_lo, hsq3_hi, hcos_lo, Real.cos_le_one _, hsin_lo, hsin_hi⟩

/-- Each pair among `vennDiskA`, `vennDiskB`, and `vennDiskC` meets properly in a lens. -/
theorem vennDisks_pairwise_meetProperly :
    vennDiskA.MeetProperly vennDiskB ∧
      vennDiskA.MeetProperly vennDiskC ∧
      vennDiskB.MeetProperly vennDiskC := by
  obtain ⟨hsq3_lo, hsq3_hi, hcos_lo, hcos_hi, hsin_lo, hsin_hi⟩ := venn_trig_bounds
  have hcB : vennDiskB.center = planarPoint 1 (Real.sqrt 3) := by
    rw [vennDiskB_center, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ext i; fin_cases i <;> simp; ring
  let c := Real.cos (-17 * Real.pi / 180)
  let s := Real.sin (-17 * Real.pi / 180)
  have hdAB_sq : dist vennDiskA.center vennDiskB.center ^ 2 =
      (-3 / 5 - 1) ^ 2 + (-3 / 5 - Real.sqrt 3) ^ 2 := by rw [hcB, vennDiskA_center]; simp
  have hdAC_sq : dist vennDiskA.center vennDiskC.center ^ 2 =
      (-3 / 5 - 11 / 5 * c) ^ 2 + (-3 / 5 - 11 / 5 * s) ^ 2 := by simp [c, s]
  have hdBC_sq : dist vennDiskB.center vennDiskC.center ^ 2 =
      (1 - 11 / 5 * c) ^ 2 + (Real.sqrt 3 - 11 / 5 * s) ^ 2 := by rw [hcB]; simp [c, s]
  refine ⟨PlanarDisk.meetProperly_iff.mpr ⟨?_, ?_⟩,
    PlanarDisk.meetProperly_iff.mpr ⟨?_, ?_⟩,
    PlanarDisk.meetProperly_iff.mpr ⟨?_, ?_⟩⟩
  · rw [vennDiskA_radius, vennDiskB_radius, sub_self, abs_zero]
    exact lt_of_sq_lt_sq_nonneg (by rw [hdAB_sq]; nlinarith only [hsq3_lo, hsq3_hi]) dist_nonneg
  · rw [vennDiskA_radius, vennDiskB_radius]
    exact lt_of_sq_lt_sq_nonneg (by rw [hdAB_sq]; nlinarith only [hsq3_lo, hsq3_hi]) (by norm_num)
  · rw [vennDiskA_radius, vennDiskC_radius, show |(3 / 2 : ℝ) - 7 / 5| = 1 / 10 by norm_num]
    exact lt_of_sq_lt_sq_nonneg
      (by rw [hdAC_sq]; nlinarith only [hcos_lo, hcos_hi, hsin_lo, hsin_hi]) dist_nonneg
  · rw [vennDiskA_radius, vennDiskC_radius]
    exact lt_of_sq_lt_sq_nonneg
      (by rw [hdAC_sq]; nlinarith only [hcos_lo, hcos_hi, hsin_lo, hsin_hi]) (by norm_num)
  · rw [vennDiskB_radius, vennDiskC_radius, show |(3 / 2 : ℝ) - 7 / 5| = 1 / 10 by norm_num]
    exact lt_of_sq_lt_sq_nonneg
      (by rw [hdBC_sq]; nlinarith only [hsq3_lo, hsq3_hi, hcos_lo, hcos_hi, hsin_lo, hsin_hi])
      dist_nonneg
  · rw [vennDiskB_radius, vennDiskC_radius]
    exact lt_of_sq_lt_sq_nonneg
      (by rw [hdBC_sq]; nlinarith only [hsq3_lo, hsq3_hi, hcos_lo, hcos_hi, hsin_lo, hsin_hi])
      (by norm_num)

/-- Every two disks among `vennDiskA`, `vennDiskB`, and `vennDiskC` meet, yet the intersection of
all three disks is empty. -/
theorem vennDisks_pairwise_meet_and_not_all_meet :
    SetsMeet vennDiskA.toSet vennDiskB.toSet ∧
      SetsMeet vennDiskA.toSet vennDiskC.toSet ∧
      SetsMeet vennDiskB.toSet vennDiskC.toSet ∧
      vennDiskA.toSet ∩ vennDiskB.toSet ∩ vennDiskC.toSet = ∅ := by
  obtain ⟨hpAB, hpAC, hpBC⟩ := vennDisks_pairwise_meetProperly
  obtain ⟨hsq3_lo, hsq3_hi, hcos_lo, hcos_hi, hsin_lo, hsin_hi⟩ := venn_trig_bounds
  have hcB : vennDiskB.center = planarPoint 1 (Real.sqrt 3) := by
    rw [vennDiskB_center, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ext i; fin_cases i <;> simp; ring
  let c := Real.cos (-17 * Real.pi / 180)
  let s := Real.sin (-17 * Real.pi / 180)
  have hdAB_sq : dist vennDiskA.center vennDiskB.center ^ 2 =
      (-3 / 5 - 1) ^ 2 + (-3 / 5 - Real.sqrt 3) ^ 2 := by rw [hcB, vennDiskA_center]; simp
  have hdAC_sq : dist vennDiskA.center vennDiskC.center ^ 2 =
      (-3 / 5 - 11 / 5 * c) ^ 2 + (-3 / 5 - 11 / 5 * s) ^ 2 := by simp [c, s]
  have hdBC_sq : dist vennDiskB.center vennDiskC.center ^ 2 =
      (1 - 11 / 5 * c) ^ 2 + (Real.sqrt 3 - 11 / 5 * s) ^ 2 := by rw [hcB]; simp [c, s]
  have hsum_gt :
      (21 : ℝ) < dist vennDiskA.center vennDiskB.center ^ 2 +
        dist vennDiskA.center vennDiskC.center ^ 2 +
        dist vennDiskB.center vennDiskC.center ^ 2 := by
    rw [hdAB_sq, hdAC_sq, hdBC_sq]
    nlinarith only [hsq3_lo, hsq3_hi, hcos_lo, hcos_hi, hsin_lo, hsin_hi]
  refine ⟨(PlanarDisk.setsMeet_toSet_iff _ _).mpr hpAB.2.le,
    (PlanarDisk.setsMeet_toSet_iff _ _).mpr hpAC.2.le,
    (PlanarDisk.setsMeet_toSet_iff _ _).mpr hpBC.2.le, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro p ⟨⟨hpA, hpB⟩, hpC⟩
  rw [PlanarDisk.mem_toSet_iff] at hpA hpB hpC
  rw [vennDiskA_radius] at hpA
  rw [vennDiskB_radius] at hpB
  rw [vennDiskC_radius] at hpC
  have hpA_sq := pow_le_pow_left₀ dist_nonneg hpA 2
  have hpB_sq := pow_le_pow_left₀ dist_nonneg hpB 2
  have hpC_sq := pow_le_pow_left₀ dist_nonneg hpC 2
  have hlagrange :
      dist vennDiskA.center vennDiskB.center ^ 2 +
        dist vennDiskA.center vennDiskC.center ^ 2 +
        dist vennDiskB.center vennDiskC.center ^ 2 ≤
      3 * (dist p vennDiskA.center ^ 2 + dist p vennDiskB.center ^ 2 +
        dist p vennDiskC.center ^ 2) := by
    simp only [dist_eq_norm, norm_sq_eq_coords, PiLp.sub_apply]
    have h0 := sq_nonneg (3 * p 0 - vennDiskA.center 0 - vennDiskB.center 0 - vennDiskC.center 0)
    have h1 := sq_nonneg (3 * p 1 - vennDiskA.center 1 - vennDiskB.center 1 - vennDiskC.center 1)
    linarith only [h0, h1]
  linarith only [hpA_sq, hpB_sq, hpC_sq, hlagrange, hsum_gt]

/-! ### Minimalist Helly (Radon-Free Closest-Point Proof) -/

/-- Existence of a closest point pair between two nonempty compact subsets of a metric space. -/
private lemma exists_closest_pair {X : Type*} [MetricSpace X] {T G : Set X}
    (hT : IsCompact T) (hTn : T.Nonempty) (hG : IsCompact G) (hGn : G.Nonempty) :
    ∃ x₀ ∈ T, ∃ p₀ ∈ G, ∀ x ∈ T, ∀ y ∈ G, dist x₀ p₀ ≤ dist x y := by
  obtain ⟨⟨x₀, p₀⟩, ⟨hx₀, hp₀⟩, hmin⟩ :=
    (hT.prod hG).exists_isMinOn (hTn.prod hGn) (continuous_fst.dist continuous_snd).continuousOn
  exact ⟨x₀, hx₀, p₀, hp₀, fun x hx y hy ↦ isMinOn_iff.mp hmin (x, y) ⟨hx, hy⟩⟩

/-- Variational characterization of a closest point in a convex set `K` to an external target `b`:
if `a ∈ K` minimizes `‖x - b‖` over `x ∈ K`, then `⟪x - a, b - a⟫_ℝ ≤ 0` for all `x ∈ K`. -/
private lemma inner_le_zero_of_norm_sub_min {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hK : Convex ℝ K) {a b : E} (ha : a ∈ K)
    (hmin : ∀ x ∈ K, ‖a - b‖ ≤ ‖x - b‖) {x : E} (hx : x ∈ K) :
    ⟪x - a, b - a⟫_ℝ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hxa_ne : x - a ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  have hxa_sq_pos : 0 < ‖x - a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxa_ne)
  let τ := min (1 : ℝ) (⟪x - a, b - a⟫_ℝ / ‖x - a‖ ^ 2)
  have hτ_pos : 0 < τ := lt_min zero_lt_one (div_pos hpos hxa_sq_pos)
  have hτ_le_one : τ ≤ 1 := min_le_left _ _
  have hτ_mul : τ * ‖x - a‖ ^ 2 ≤ ⟪x - a, b - a⟫_ℝ :=
    (le_div_iff₀ hxa_sq_pos).mp (min_le_right _ _)
  let z := (1 - τ) • a + τ • x
  have hz_mem : z ∈ K := hK ha hx (sub_nonneg.mpr hτ_le_one) hτ_pos.le (sub_add_cancel 1 τ)
  have hnorm_le : ‖a - b‖ ^ 2 ≤ ‖z - b‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hmin z hz_mem) 2
  have hz_sub : z - b = (a - b) + τ • (x - a) := by simp only [z]; module
  have hexp :
      ‖z - b‖ ^ 2 = ‖a - b‖ ^ 2 - 2 * τ * ⟪x - a, b - a⟫_ℝ + τ ^ 2 * ‖x - a‖ ^ 2 := by
    rw [hz_sub, norm_add_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg hτ_pos.le, mul_pow]
    have hab : ⟪a - b, x - a⟫_ℝ = -⟪x - a, b - a⟫_ℝ := by
      rw [show a - b = -(b - a) from (neg_sub b a).symm, inner_neg_left, real_inner_comm]
    rw [hab]; ring
  rw [hexp] at hnorm_le
  nlinarith only [hτ_pos, hpos, hτ_mul, hnorm_le]

/-- If a point `p₀` lies on the boundary circle of a planar disk `d`, then every `z ∈ d.toSet`
satisfies `‖z - p₀‖ ^ 2 ≤ 2 * ⟪z - p₀, d.center - p₀⟫_ℝ`. -/
private lemma norm_sub_sq_le_two_inner_of_mem_disk {d : PlanarDisk}
    {p₀ z : EuclideanSpace ℝ (Fin 2)} (hp₀ : dist p₀ d.center = d.radius) (hz : z ∈ d.toSet) :
    ‖z - p₀‖ ^ 2 ≤ 2 * ⟪z - p₀, d.center - p₀⟫_ℝ := by
  have hu : ‖d.center - p₀‖ = d.radius := by rwa [← dist_eq_norm']
  have hz_norm : ‖(z - p₀) - (d.center - p₀)‖ ≤ ‖d.center - p₀‖ := by
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hu]
    exact PlanarDisk.mem_toSet_iff.mp hz
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hz_norm 2
  rw [norm_sub_sq_real] at hsq
  linarith

/-- If `p₀` lies on the boundary circle of `d` and `0 < ⟪w, d.center - p₀⟫_ℝ`, then moving from
`p₀` along `w` by any small step `0 ≤ τ ≤ 2 * ⟪w, d.center - p₀⟫_ℝ / ‖w‖ ^ 2` stays inside `d`. -/
private lemma add_smul_mem_disk_of_boundary {d : PlanarDisk} {p₀ w : EuclideanSpace ℝ (Fin 2)}
    (hp₀ : dist p₀ d.center = d.radius) (hw : 0 < ⟪w, d.center - p₀⟫_ℝ) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 2 * ⟪w, d.center - p₀⟫_ℝ / ‖w‖ ^ 2) :
    p₀ + τ • w ∈ d.toSet := by
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  have hτ_mul : τ * ‖w‖ ^ 2 ≤ 2 * ⟪w, d.center - p₀⟫_ℝ := (le_div_iff₀ hw_sq_pos).mp hτ
  have hu : ‖d.center - p₀‖ = d.radius := by rwa [← dist_eq_norm']
  rw [PlanarDisk.mem_toSet_iff, dist_eq_norm]
  refine le_of_sq_le_sq_nonneg ?_ d.radius_pos.le
  have hdiff : p₀ + τ • w - d.center = τ • w - (d.center - p₀) := by module
  rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hτ0, mul_pow,
    real_inner_smul_left, hu]
  nlinarith only [hτ0, hτ_mul]

/-- Helper for Case (ii): if a slope parameter `s_param` strictly dominates `β k / α k` when
`0 < α k`, lies strictly below `β k / α k` when `α k < 0`, and `β k < 0` whenever `α k = 0`,
then `0 < s_param * α k - β k` for all `k ∈ A`. -/
private lemma pos_linear_of_slope_bounds {ι : Type*} {A : Finset ι} {α β : ι → ℝ} {s_param : ℝ}
    (hzero : ∀ k ∈ A, α k = 0 → β k < 0)
    (hpos : ∀ k ∈ A, 0 < α k → β k / α k < s_param)
    (hneg : ∀ k ∈ A, α k < 0 → s_param < β k / α k) :
    ∀ k ∈ A, 0 < s_param * α k - β k := by
  intro k hkA
  rcases lt_trichotomy (α k) 0 with hk_neg | hk_zero | hk_pos
  · have hmul := mul_lt_mul_of_neg_right (hneg k hkA hk_neg) hk_neg
    rw [div_mul_cancel₀ _ hk_neg.ne] at hmul; linarith
  · have hβ := hzero k hkA hk_zero
    rw [hk_zero, mul_zero, zero_sub]; linarith
  · have hmul := mul_lt_mul_of_pos_right (hpos k hkA hk_pos) hk_pos
    rw [div_mul_cancel₀ _ hk_pos.ne'] at hmul; linarith

/-- At a closest point `p₀ ∈ G = ⋂ i ∈ s', (D i).toSet` along `v` (`0 < ‖v‖ ^ 2`), every
direction `s_param • perp2 v - v` is blocked by at least one active boundary circle `i ∈ A`. -/
private lemma active_arc_blocks_ray {ι : Type*} {s' A : Finset ι}
    {D : ι → PlanarDisk} (hs'_ne : s'.Nonempty) {p₀ v : EuclideanSpace ℝ (Fin 2)}
    (hp₀ : p₀ ∈ ⋂ i ∈ s', (D i).toSet) (hv_sq_pos : 0 < ‖v‖ ^ 2)
    (hG_sep : ∀ y ∈ ⋂ i ∈ s', (D i).toSet, 0 ≤ ⟪y - p₀, v⟫_ℝ)
    (hA_iff : ∀ k, k ∈ A ↔ k ∈ s' ∧ dist p₀ (D k).center = (D k).radius)
    (s_param : ℝ) :
    ∃ i ∈ A, s_param * ⟪(D i).center - p₀, perp2 v⟫_ℝ - ⟪(D i).center - p₀, v⟫_ℝ ≤ 0 := by
  classical
  let u : ι → EuclideanSpace ℝ (Fin 2) := fun i ↦ (D i).center - p₀
  have hp₀_le : ∀ i ∈ s', dist p₀ (D i).center ≤ (D i).radius :=
    fun i hi ↦ PlanarDisk.mem_toSet_iff.mp (Set.mem_iInter₂.mp hp₀ i hi)
  let w := s_param • perp2 v - v
  have hw_neg : ⟪w, v⟫_ℝ < 0 := by
    have h1 : ⟪w, v⟫_ℝ = -‖v‖ ^ 2 := by
      simp only [w, inner_sub_left, real_inner_smul_left, inner_self_perp2,
        real_inner_self_eq_norm_sq, mul_zero, zero_sub]
    linarith
  have hnot_all : ¬ (∀ i ∈ A, 0 < ⟪w, u i⟫_ℝ) := by
    intro hw_inward
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hw_neg
    have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hw_norm_pos
    let stepBound : ι → ℝ := fun i ↦
      if i ∈ A then 2 * ⟪w, u i⟫_ℝ / ‖w‖ ^ 2
      else ((D i).radius - dist p₀ (D i).center) / ‖w‖
    have hstep_pos : ∀ i ∈ s', 0 < stepBound i := by
      intro i hi; dsimp only [stepBound]; split_ifs with hiA
      · exact div_pos (by linarith [hw_inward i hiA]) hw_sq_pos
      · have hne : dist p₀ (D i).center ≠ (D i).radius :=
          fun heq ↦ hiA ((hA_iff i).mpr ⟨hi, heq⟩)
        exact div_pos (sub_pos.mpr (lt_of_le_of_ne (hp₀_le i hi) hne)) hw_norm_pos
    let τ := (s'.image stepBound).min' (hs'_ne.image stepBound)
    obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ :=
      Finset.mem_image.mp (Finset.min'_mem _ (hs'_ne.image stepBound))
    have hτ_pos : 0 < τ := by dsimp [τ]; rw [← hk₀_eq]; exact hstep_pos k₀ hk₀_mem
    have hy_mem : p₀ + τ • w ∈ ⋂ i ∈ s', (D i).toSet := Set.mem_biInter fun i hi ↦ by
      have hτ_le := Finset.min'_le _ _ (Finset.mem_image_of_mem stepBound hi)
      dsimp only [stepBound] at hτ_le; split_ifs at hτ_le with hiA
      · exact add_smul_mem_disk_of_boundary ((hA_iff i).mp hiA).2
          (hw_inward i hiA) hτ_pos.le hτ_le
      · rw [PlanarDisk.mem_toSet_iff]
        have hmul := (le_div_iff₀ hw_norm_pos).mp hτ_le
        have hstep : dist (p₀ + τ • w) p₀ = τ * ‖w‖ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ_pos.le]
        linarith [dist_triangle (p₀ + τ • w) p₀ (D i).center]
    have h0 := hG_sep (p₀ + τ • w) hy_mem
    rw [add_sub_cancel_left, real_inner_smul_left] at h0
    nlinarith only [hτ_pos, hw_neg, h0]
  push Not at hnot_all
  obtain ⟨i, hiA, hle⟩ := hnot_all
  refine ⟨i, hiA, ?_⟩
  have hexp : ⟪w, u i⟫_ℝ = s_param * ⟪u i, perp2 v⟫_ℝ - ⟪u i, v⟫_ℝ := by
    simp only [w, inner_sub_left, real_inner_smul_left]
    rw [real_inner_comm (perp2 v) (u i), real_inner_comm v (u i)]
  linarith

/-- Perpendicular / tangent-ray contradiction for the inductive step of Minimalist Helly:
handles both panel (i) (arc interior perpendicular) and panel (ii) (corner tangent rays). -/
private lemma helly_arc_or_corner_contradiction {ι : Type*}
    {s s' A : Finset ι} {D : ι → PlanarDisk} {t : ι}
    (ht : t ∈ s) (hs'_sub : s' ⊆ s)
    (h_le_three : ∀ J ⊆ s, #J ≤ 3 → (⋂ i ∈ J, (D i).toSet).Nonempty)
    {p₀ v : EuclideanSpace ℝ (Fin 2)} (hv_sq_pos : 0 < ‖v‖ ^ 2)
    (hT_sep : ∀ z ∈ (D t).toSet, ⟪z - p₀, v⟫_ℝ < 0)
    (hA_mem : ∀ k ∈ A, k ∈ s' ∧ dist p₀ (D k).center = (D k).radius)
    (hparam_block : ∀ s_param : ℝ,
      ∃ i ∈ A, s_param * ⟪(D i).center - p₀, perp2 v⟫_ℝ - ⟪(D i).center - p₀, v⟫_ℝ ≤ 0) :
    False := by
  classical
  let u : ι → EuclideanSpace ℝ (Fin 2) := fun i ↦ (D i).center - p₀
  let α : ι → ℝ := fun i ↦ ⟪u i, perp2 v⟫_ℝ
  let β : ι → ℝ := fun i ↦ ⟪u i, v⟫_ℝ
  by_cases hcase1 : ∃ i ∈ A, α i = 0 ∧ 0 ≤ β i
  · obtain ⟨i, hiA, hα0, hβ_nonneg⟩ := hcase1
    obtain ⟨hi_s', hp₀_bd⟩ := hA_mem i hiA
    have hβ_sq_pos : 0 < β i ^ 2 := by
      have hu_eq : ‖u i‖ = (D i).radius := by dsimp [u]; rwa [← dist_eq_norm']
      have hparseval := norm_sq_mul_norm_sq_eq_ortho v (u i)
      change ‖v‖ ^ 2 * ‖u i‖ ^ 2 = β i ^ 2 + α i ^ 2 at hparseval
      rw [hu_eq, hα0] at hparseval
      linarith [mul_pos hv_sq_pos (sq_pos_of_pos (D i).radius_pos)]
    have hβ_pos : 0 < β i := hβ_nonneg.eq_or_lt.resolve_left fun h0 ↦ by
      rw [← h0] at hβ_sq_pos; norm_num at hβ_sq_pos
    let J : Finset ι := {t, i}
    have hJ_sub : J ⊆ s := fun k hk ↦ by
      rcases Finset.mem_insert.mp hk with rfl | hk1
      · exact ht
      · exact Finset.mem_singleton.mp hk1 ▸ hs'_sub hi_s'
    obtain ⟨z, hzJ⟩ := h_le_three J hJ_sub ((Finset.card_insert_le t {i}).trans (by simp))
    have hzv_neg : ⟪z - p₀, v⟫_ℝ < 0 := hT_sep z (Set.mem_iInter₂.mp hzJ t (by simp [J]))
    have hzu_nonneg : 0 ≤ ⟪z - p₀, u i⟫_ℝ := by
      have hzDi := Set.mem_iInter₂.mp hzJ i (by simp [J])
      linarith [norm_sub_sq_le_two_inner_of_mem_disk hp₀_bd hzDi, sq_nonneg ‖z - p₀‖]
    have hortho := norm_sq_mul_inner_eq_ortho v (z - p₀) (u i)
    change ‖v‖ ^ 2 * ⟪z - p₀, u i⟫_ℝ = ⟪z - p₀, v⟫_ℝ * β i + ⟪z - p₀, perp2 v⟫_ℝ * α i at hortho
    rw [hα0, mul_zero, add_zero] at hortho
    linarith [mul_nonneg hv_sq_pos.le hzu_nonneg, mul_neg_of_neg_of_pos hzv_neg hβ_pos]
  · push Not at hcase1
    let A_pos := A.filter fun i ↦ 0 < α i
    let A_neg := A.filter fun i ↦ α i < 0
    let slopeFn : ι → ℝ := fun k ↦ β k / α k
    have hA_pos_ne : A_pos.Nonempty := by
      by_contra h_empty
      rw [Finset.not_nonempty_iff_eq_empty] at h_empty
      let B_neg := A_neg.image slopeFn ∪ {0}
      let s_param := B_neg.min' (by simp [B_neg]) - 1
      obtain ⟨k, hkA, hkle⟩ := hparam_block s_param
      have hgt := pos_linear_of_slope_bounds (s_param := s_param) hcase1
        (fun m hmA hm_pos ↦ False.elim <| Finset.notMem_empty m <|
          h_empty ▸ Finset.mem_filter.mpr ⟨hmA, hm_pos⟩)
        (fun m hmA hm_neg ↦ by
          have hmem : slopeFn m ∈ B_neg := Finset.mem_union_left _
            (Finset.mem_image_of_mem slopeFn (Finset.mem_filter.mpr ⟨hmA, hm_neg⟩))
          linarith [Finset.min'_le B_neg (slopeFn m) hmem]) k hkA
      linarith
    have hA_neg_ne : A_neg.Nonempty := by
      by_contra h_empty
      rw [Finset.not_nonempty_iff_eq_empty] at h_empty
      let B_pos := A_pos.image slopeFn ∪ {0}
      let s_param := B_pos.max' (by simp [B_pos]) + 1
      obtain ⟨k, hkA, hkle⟩ := hparam_block s_param
      have hgt := pos_linear_of_slope_bounds (s_param := s_param) hcase1
        (fun m hmA hm_pos ↦ by
          have hmem : slopeFn m ∈ B_pos := Finset.mem_union_left _
            (Finset.mem_image_of_mem slopeFn (Finset.mem_filter.mpr ⟨hmA, hm_pos⟩))
          linarith [Finset.le_max' B_pos (slopeFn m) hmem])
        (fun m hmA hm_neg ↦ False.elim <| Finset.notMem_empty m <|
          h_empty ▸ Finset.mem_filter.mpr ⟨hmA, hm_neg⟩) k hkA
      linarith
    obtain ⟨i, hi_pos, hi_max_eq⟩ :=
      Finset.mem_image.mp (Finset.max'_mem (A_pos.image slopeFn) (hA_pos_ne.image slopeFn))
    obtain ⟨j, hj_neg, hj_min_eq⟩ :=
      Finset.mem_image.mp (Finset.min'_mem (A_neg.image slopeFn) (hA_neg_ne.image slopeFn))
    have hiA : i ∈ A := (Finset.mem_filter.mp hi_pos).1
    have hαi_pos : 0 < α i := (Finset.mem_filter.mp hi_pos).2
    have hjA : j ∈ A := (Finset.mem_filter.mp hj_neg).1
    have hαj_neg : α j < 0 := (Finset.mem_filter.mp hj_neg).2
    have hslope_le : slopeFn j ≤ slopeFn i := by
      by_contra hgt; push Not at hgt
      let s_param := (slopeFn i + slopeFn j) / 2
      obtain ⟨k, hkA, hkle⟩ := hparam_block s_param
      have hpos_k := pos_linear_of_slope_bounds (s_param := s_param) hcase1
        (fun m hmA hm_pos ↦ by
          have hle_i : slopeFn m ≤ slopeFn i := hi_max_eq ▸ Finset.le_max' _ _
            (Finset.mem_image_of_mem slopeFn (Finset.mem_filter.mpr ⟨hmA, hm_pos⟩))
          dsimp [s_param]; linarith)
        (fun m hmA hm_neg ↦ by
          have hj_le : slopeFn j ≤ slopeFn m := hj_min_eq ▸ Finset.min'_le _ _
            (Finset.mem_image_of_mem slopeFn (Finset.mem_filter.mpr ⟨hmA, hm_neg⟩))
          dsimp [s_param]; linarith) k hkA
      linarith
    have hdet_nonneg : 0 ≤ α i * β j - α j * β i := by
      dsimp [slopeFn] at hslope_le
      have h1 : α i * (β j / α j) ≤ β i := by
        have hmul := mul_le_mul_of_nonneg_left hslope_le hαi_pos.le
        rwa [mul_div_cancel₀ _ hαi_pos.ne'] at hmul
      have h2 := mul_le_mul_of_nonpos_left h1 hαj_neg.le
      have h3 : α j * (α i * (β j / α j)) = α i * β j := by field_simp [hαj_neg.ne]
      linarith
    let J : Finset ι := {t, i, j}
    have hJ_sub : J ⊆ s := fun k hk ↦ by
      simp only [J, Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with hkt | hki | hkj
      · exact hkt ▸ ht
      · exact hki ▸ hs'_sub (hA_mem i hiA).1
      · exact hkj ▸ hs'_sub (hA_mem j hjA).1
    have hJ_card : #J ≤ 3 :=
      (Finset.card_insert_le t {i, j}).trans (Nat.add_le_add_right (Finset.card_insert_le i {j}) 1)
    obtain ⟨z, hzJ⟩ := h_le_three J hJ_sub hJ_card
    let δ := z - p₀
    have hδv_neg : ⟪δ, v⟫_ℝ < 0 := hT_sep z (Set.mem_iInter₂.mp hzJ t (by simp [J]))
    have hδ_sq_pos : 0 < ‖δ‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hδv_neg)
    have hbd_i : ‖v‖ ^ 2 * ‖δ‖ ^ 2 ≤ 2 * (⟪δ, v⟫_ℝ * β i + ⟪δ, perp2 v⟫_ℝ * α i) := by
      have hzDi := Set.mem_iInter₂.mp hzJ i (by simp [J])
      have h2 := mul_le_mul_of_nonneg_left
        (norm_sub_sq_le_two_inner_of_mem_disk (hA_mem i hiA).2 hzDi) hv_sq_pos.le
      have hortho := norm_sq_mul_inner_eq_ortho v δ (u i)
      change ‖v‖ ^ 2 * ⟪δ, u i⟫_ℝ = ⟪δ, v⟫_ℝ * β i + ⟪δ, perp2 v⟫_ℝ * α i at hortho
      linarith
    have hbd_j : ‖v‖ ^ 2 * ‖δ‖ ^ 2 ≤ 2 * (⟪δ, v⟫_ℝ * β j + ⟪δ, perp2 v⟫_ℝ * α j) := by
      have hzDj := Set.mem_iInter₂.mp hzJ j (by simp [J])
      have h2 := mul_le_mul_of_nonneg_left
        (norm_sub_sq_le_two_inner_of_mem_disk (hA_mem j hjA).2 hzDj) hv_sq_pos.le
      have hortho := norm_sq_mul_inner_eq_ortho v δ (u j)
      change ‖v‖ ^ 2 * ⟪δ, u j⟫_ℝ = ⟪δ, v⟫_ℝ * β j + ⟪δ, perp2 v⟫_ℝ * α j at hortho
      linarith
    have wi := mul_le_mul_of_nonneg_left hbd_i (neg_nonneg.mpr hαj_neg.le)
    have wj := mul_le_mul_of_nonneg_left hbd_j hαi_pos.le
    have hlhs_pos : 0 < (α i - α j) * (‖v‖ ^ 2 * ‖δ‖ ^ 2) :=
      mul_pos (by linarith) (mul_pos hv_sq_pos hδ_sq_pos)
    have hrhs_nonpos : 2 * ⟪δ, v⟫_ℝ * (α i * β j - α j * β i) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hdet_nonneg
    linarith

private lemma minimalist_helly_family_aux {ι : Type*} {D : ι → PlanarDisk} :
    ∀ n ≥ 3, ∀ {s : Finset ι}, #s = n →
      (∀ I ⊆ s, #I = 3 → (⋂ i ∈ I, (D i).toSet).Nonempty) →
      (⋂ i ∈ s, (D i).toSet).Nonempty := by
  classical
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro s hs hthree
    exact hthree s Finset.Subset.rfl hs
  | succ n hn ih =>
    intro s hcard hthree
    have h_le_three : ∀ J ⊆ s, #J ≤ 3 → (⋂ i ∈ J, (D i).toSet).Nonempty := by
      intro J hJ_sub hJ_card
      obtain ⟨I, hJI, hIs, hI_card⟩ :=
        Finset.exists_subsuperset_card_eq hJ_sub hJ_card (by omega : 3 ≤ #s)
      obtain ⟨z, hz⟩ := hthree I hIs hI_card
      exact ⟨z, Set.mem_biInter fun i hi ↦ Set.mem_iInter₂.mp hz i (hJI hi)⟩
    obtain ⟨t, ht⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
    let s' := s.erase t
    have hs'_sub : s' ⊆ s := Finset.erase_subset t s
    have hs'_card : #s' = n := by rw [Finset.card_erase_of_mem ht, hcard]; rfl
    have hs'_nonempty : s'.Nonempty := Finset.card_pos.mp (by omega)
    let G : Set (EuclideanSpace ℝ (Fin 2)) := ⋂ i ∈ s', (D i).toSet
    let T : Set (EuclideanSpace ℝ (Fin 2)) := (D t).toSet
    have hG_nonempty : G.Nonempty :=
      ih hs'_card fun I hI hI3 ↦ hthree I (hI.trans hs'_sub) hI3
    have hs_decomp : (⋂ i ∈ s, (D i).toSet) = T ∩ G := by
      conv_lhs => rw [← Finset.insert_erase ht]
      exact Finset.set_biInter_insert t s' fun i ↦ (D i).toSet
    rw [hs_decomp]
    by_contra hdisj
    have hT_compact : IsCompact T := isCompact_closedBall (D t).center (D t).radius
    have hT_convex : Convex ℝ T := convex_closedBall (D t).center (D t).radius
    have ⟨i₀, hi₀⟩ := hs'_nonempty
    have hG_compact : IsCompact G :=
      (isCompact_closedBall (D i₀).center (D i₀).radius).of_isClosed_subset
        (isClosed_biInter fun i _ ↦ Metric.isClosed_closedBall)
        (fun x hx ↦ Set.mem_iInter₂.mp hx i₀ hi₀)
    have hG_convex : Convex ℝ G := convex_iInter₂ fun i _ ↦
      convex_closedBall (D i).center (D i).radius
    obtain ⟨x₀, hx₀, p₀, hp₀, hmin⟩ :=
      exists_closest_pair hT_compact (D t).toSet_nonempty hG_compact hG_nonempty
    have hx₀_ne_p₀ : x₀ ≠ p₀ := fun heq ↦ hdisj ⟨x₀, hx₀, heq ▸ hp₀⟩
    let v := p₀ - x₀
    have hv_sq_pos : 0 < ‖v‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx₀_ne_p₀.symm))
    have hT_sep : ∀ z ∈ T, ⟪z - p₀, v⟫_ℝ < 0 := by
      intro z hz
      have h1 : ⟪z - x₀, v⟫_ℝ ≤ 0 := inner_le_zero_of_norm_sub_min hT_convex hx₀
        (fun x hx ↦ by simpa [dist_eq_norm] using hmin x hx p₀ hp₀) hz
      have hsplit : z - p₀ = (z - x₀) - v := by simp only [v]; module
      rw [hsplit, inner_sub_left, real_inner_self_eq_norm_sq]; linarith
    have hG_sep : ∀ y ∈ G, 0 ≤ ⟪y - p₀, v⟫_ℝ := by
      intro y hy
      have h1 : ⟪y - p₀, x₀ - p₀⟫_ℝ ≤ 0 := inner_le_zero_of_norm_sub_min hG_convex hp₀
        (fun y' hy' ↦ by
          have hm := hmin x₀ hx₀ y' hy'
          rwa [dist_comm x₀ p₀, dist_comm x₀ y', dist_eq_norm, dist_eq_norm] at hm) hy
      rw [show x₀ - p₀ = -v from (neg_sub p₀ x₀).symm, inner_neg_right] at h1; linarith
    let A := s'.filter fun i ↦ dist p₀ (D i).center = (D i).radius
    exact helly_arc_or_corner_contradiction ht hs'_sub h_le_three hv_sq_pos hT_sep
      (fun _ hk ↦ Finset.mem_filter.mp hk)
      (active_arc_blocks_ray hs'_nonempty hp₀ hv_sq_pos hG_sep fun _ ↦ Finset.mem_filter)

/-- **Minimalist Helly (indexed family form)**: For any finite index set `s` of size at least `3`
and family `D : ι → PlanarDisk` of planar disks, if every `3`-element subfamily of `s` has a
common point, then the entire family over `s` has a common point. Proved directly without Radon's
or Carathéodory's theorem via closest-point pairs and perpendicular / tangent-ray separation. -/
theorem minimalist_helly_family {ι : Type*} {s : Finset ι} {D : ι → PlanarDisk}
    (hN : 3 ≤ #s)
    (hthree : ∀ I ⊆ s, #I = 3 → (⋂ i ∈ I, (D i).toSet).Nonempty) :
    (⋂ i ∈ s, (D i).toSet).Nonempty :=
  minimalist_helly_family_aux #s hN rfl hthree

/-- **Minimalist Helly (`Finset PlanarDisk` form)**: If `𝒞` is a finite collection of at least
three `PlanarDisk`s in the plane and every three disks in `𝒞` meet, then all disks in `𝒞` meet. -/
theorem minimalist_helly_planarDisk_finset {𝒞 : Finset PlanarDisk}
    (hN : 3 ≤ #𝒞)
    (hthree : ∀ 𝒯 ⊆ 𝒞, #𝒯 = 3 → (⋂ d ∈ 𝒯, d.toSet).Nonempty) :
    (⋂ d ∈ 𝒞, d.toSet).Nonempty :=
  minimalist_helly_family hN hthree

/-- **Minimalist Helly**: Let `𝒞` be a collection of `N` disks in the Euclidean plane with
`3 ≤ N`. If every three disks in `𝒞` have nonempty intersection, then all disks in `𝒞` have
nonempty intersection. -/
theorem minimalist_helly {𝒞 : Finset (Set (EuclideanSpace ℝ (Fin 2)))}
    (hN : 3 ≤ #𝒞)
    (hdisks : ∀ D ∈ 𝒞, IsPlanarDisk D)
    (hthree : ∀ 𝒯 ⊆ 𝒞, #𝒯 = 3 → (⋂₀ (𝒯 : Set (Set (EuclideanSpace ℝ (Fin 2))))).Nonempty) :
    (⋂₀ (𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2))))).Nonempty := by
  let liftDisk : {D // D ∈ 𝒞} → PlanarDisk := fun x ↦
    let hc := Classical.choose (hdisks x.1 x.2)
    let hspec := Classical.choose_spec (hdisks x.1 x.2)
    let hr := Classical.choose hspec
    let hr_spec := Classical.choose_spec hspec
    ⟨hc, hr, hr_spec.1⟩
  have hlift_set : ∀ x : {D // D ∈ 𝒞}, (liftDisk x).toSet = x.1 := fun x ↦ by
    let hspec := Classical.choose_spec (hdisks x.1 x.2)
    let hr_spec := Classical.choose_spec hspec
    exact (liftDisk x).toSet_def.trans hr_spec.2.symm
  have hcard_attach : 3 ≤ #𝒞.attach := by simpa using hN
  have hthree_attach :
      ∀ I ⊆ 𝒞.attach, #I = 3 → (⋂ x ∈ I, (liftDisk x).toSet).Nonempty := by
    intro I _ hI_card
    let emb : {D // D ∈ 𝒞} ↪ Set (EuclideanSpace ℝ (Fin 2)) :=
      ⟨Subtype.val, Subtype.val_injective⟩
    let 𝒯 := I.map emb
    have h𝒯_sub : 𝒯 ⊆ 𝒞 := fun D hD ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hD
      exact x.2
    obtain ⟨p, hp⟩ := hthree 𝒯 h𝒯_sub (by simpa [𝒯] using hI_card)
    refine ⟨p, Set.mem_biInter fun x hx ↦ ?_⟩
    rw [hlift_set x]
    exact hp x.1 (Finset.mem_map_of_mem emb hx)
  obtain ⟨p, hp⟩ := minimalist_helly_family hcard_attach hthree_attach
  refine ⟨p, fun D hD ↦ ?_⟩
  have hD' : D ∈ 𝒞 := Finset.mem_coe.mp hD
  have hmem := Set.mem_iInter₂.mp hp ⟨D, hD'⟩ (Finset.mem_attach _ _)
  rwa [hlift_set ⟨D, hD'⟩] at hmem

/-- Non-vacuity witness for `minimalist_helly`: four distinct unit planar disks centered at
`(±1/2, 0)` and `(0, ±1/2)` that pairwise meet properly and satisfy all hypotheses of
`minimalist_helly` with `#𝒞 = 4`. -/
theorem minimalist_helly_nonvacuous :
    ∃ (d : Fin 4 → PlanarDisk) (𝒞 : Finset (Set (EuclideanSpace ℝ (Fin 2)))),
      Function.Injective d ∧
      (∀ i j, i ≠ j → (d i).MeetProperly (d j)) ∧
      #𝒞 = 4 ∧
      (∀ D ∈ 𝒞, IsPlanarDisk D) ∧
      (∀ i, (d i).toSet ∈ 𝒞) ∧
      (∀ 𝒯 ⊆ 𝒞, #𝒯 = 3 → (⋂₀ (𝒯 : Set (Set (EuclideanSpace ℝ (Fin 2))))).Nonempty) ∧
      (⋂₀ (𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2))))).Nonempty := by
  classical
  let d : Fin 4 → PlanarDisk :=
    ![⟨planarPoint (1 / 2) 0, 1, zero_lt_one⟩,
      ⟨planarPoint (-1 / 2) 0, 1, zero_lt_one⟩,
      ⟨planarPoint 0 (1 / 2), 1, zero_lt_one⟩,
      ⟨planarPoint 0 (-1 / 2), 1, zero_lt_one⟩]
  have hd_inj : Function.Injective d := by
    intro i j hij
    have h01 : (d i).center 0 + 2 * (d i).center 1 = (d j).center 0 + 2 * (d j).center 1 := by
      rw [hij]
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; norm_num [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          planarPoint_zero, planarPoint_one] at h01)
  have hd_proper : ∀ i j, i ≠ j → (d i).MeetProperly (d j) := by
    intro i j hij
    rw [PlanarDisk.meetProperly_iff]
    have hrad : (d i).radius = 1 ∧ (d j).radius = 1 := by
      fin_cases i <;> fin_cases j <;> simp [d]
    rw [hrad.1, hrad.2]
    have hdist_bounds :
        (1 / 4 : ℝ) < dist (d i).center (d j).center ^ 2 ∧
          dist (d i).center (d j).center ^ 2 < (2 : ℝ) ^ 2 := by
      fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢ <;> norm_num
    refine ⟨?_, ?_⟩
    · rw [sub_self, abs_zero]
      exact lt_of_sq_lt_sq_nonneg (by linarith [hdist_bounds.1]) dist_nonneg
    · exact (lt_of_sq_lt_sq_nonneg hdist_bounds.2 (by norm_num)).trans_eq (by norm_num)
  let f : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦ (d i).toSet
  let 𝒞 : Finset (Set (EuclideanSpace ℝ (Fin 2))) := Finset.univ.image f
  have h𝒞_card : #𝒞 = 4 := by
    have hf_inj : Function.Injective f := PlanarDisk.toSet_injective.comp hd_inj
    dsimp only [𝒞]
    rw [Finset.card_image_of_injective _ hf_inj]
    simp
  have h𝒞_disks : ∀ D ∈ 𝒞, IsPlanarDisk D := by
    intro D hD
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hD
    exact (d i).isPlanarDisk_toSet
  have h0_mem : ∀ D ∈ 𝒞, (0 : EuclideanSpace ℝ (Fin 2)) ∈ D := by
    intro D hD
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hD
    rw [show f i = (d i).toSet from rfl, PlanarDisk.mem_toSet_iff, ← planarPoint_zero_zero]
    have hsq : dist (planarPoint 0 0) (d i).center ^ 2 ≤ (d i).radius ^ 2 := by
      fin_cases i <;> simp [d] <;> norm_num
    exact le_of_sq_le_sq_nonneg hsq (d i).radius_pos.le
  have hthree :
      ∀ 𝒯 ⊆ 𝒞, #𝒯 = 3 → (⋂₀ (𝒯 : Set (Set (EuclideanSpace ℝ (Fin 2))))).Nonempty :=
    fun 𝒯 h𝒯 _ ↦ ⟨0, fun D hD ↦ h0_mem D (h𝒯 hD)⟩
  exact ⟨d, 𝒞, hd_inj, hd_proper, h𝒞_card, h𝒞_disks,
    fun i ↦ Finset.mem_image_of_mem f (Finset.mem_univ i), hthree,
    minimalist_helly (by omega) h𝒞_disks hthree⟩

/-! ### Tetrahedral Faces vs. Planar Disk Venn Diagrams -/

section Tetrahedron

/-- The `i`-th closed triangular face of a 3-simplex `Δ : Affine.Simplex ℝ E 3`, defined as the
convex hull of the three vertices opposite `Δ.points i`. -/
def tetrahedralFace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Δ : Affine.Simplex ℝ E 3) (i : Fin 4) : Set E :=
  convexHull ℝ (Δ.points '' {j : Fin 4 | j ≠ i})

/-- Unfolding equation for `tetrahedralFace`. -/
theorem tetrahedralFace_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Δ : Affine.Simplex ℝ E 3) (i : Fin 4) :
    tetrahedralFace Δ i = convexHull ℝ (Δ.points '' {j : Fin 4 | j ≠ i}) := by
  rfl

@[simp]
theorem point_mem_tetrahedralFace_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Δ : Affine.Simplex ℝ E 3) {i j : Fin 4} :
    Δ.points j ∈ tetrahedralFace Δ i ↔ j ≠ i := by
  constructor
  · intro hj
    have hspan : Δ.points j ∈ affineSpan ℝ (Δ.points '' ({i}ᶜ : Set (Fin 4))) :=
      convexHull_subset_affineSpan (Δ.points '' ({i}ᶜ : Set (Fin 4))) hj
    simpa using (Δ.mem_affineSpan_image_iff (fs := ({i}ᶜ : Set (Fin 4))) (i := j)).mp hspan
  · exact fun hne ↦ subset_convexHull ℝ _ ⟨j, hne, rfl⟩

/-- The four triangular faces of a 3-simplex are pairwise distinct subsets of `E`. -/
theorem tetrahedralFace_injective {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Δ : Affine.Simplex ℝ E 3) : Function.Injective (tetrahedralFace Δ) := by
  intro i j hij
  by_contra hne
  have hmem : Δ.points j ∈ tetrahedralFace Δ i :=
    (point_mem_tetrahedralFace_iff Δ).mpr (Ne.symm hne)
  rw [hij, point_mem_tetrahedralFace_iff] at hmem
  exact hmem rfl

/-- Any three faces of a tetrahedron `Δ : Affine.Simplex ℝ E 3` share a common meeting point
(namely, the vertex opposite the omitted fourth face). -/
theorem tetrahedralFace_three_inter_nonempty {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Δ : Affine.Simplex ℝ E 3) :
    ∀ I : Finset (Fin 4), #I = 3 → (⋂ i ∈ I, tetrahedralFace Δ i).Nonempty := by
  intro I hI
  have hne_univ : I ≠ Finset.univ := fun huniv ↦ by rw [huniv] at hI; simp at hI
  obtain ⟨k, hk⟩ : ∃ k : Fin 4, k ∉ I := by
    by_contra hall; push Not at hall; exact hne_univ (Finset.eq_univ_of_forall hall)
  refine ⟨Δ.points k, Set.mem_biInter fun i hi ↦ ?_⟩
  rw [point_mem_tetrahedralFace_iff]
  exact fun hki ↦ hk (hki ▸ hi)

/-- No point is common to all four faces of a tetrahedron `Δ : Affine.Simplex ℝ E 3`. -/
theorem tetrahedralFace_iInter_eq_empty {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Δ : Affine.Simplex ℝ E 3) :
    (⋂ i : Fin 4, tetrahedralFace Δ i) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro p hp
  have hp_span : ∀ i : Fin 4, p ∈ affineSpan ℝ (Set.range (Δ.faceOpposite i).points) := by
    intro i
    have hsub := convexHull_subset_affineSpan (Δ.points '' ({i}ᶜ : Set (Fin 4)))
      (Set.mem_iInter.mp hp i)
    rwa [Δ.range_faceOpposite_points i]
  have hp_all : p ∈ affineSpan ℝ (Set.range Δ.points) :=
    (Δ.affineSpan_faceOpposite_le 0) (hp_span 0)
  obtain ⟨w, hw_sum, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hp_all
  have hw_zero : ∀ i : Fin 4, w i = 0 := fun i ↦
    (Affine.Simplex.affineCombination_mem_affineSpan_faceOpposite_iff hw_sum).mp (hp_span i)
  have h01 : (0 : ℝ) = 1 := by
    calc (0 : ℝ) = ∑ i : Fin 4, w i := by simp [hw_zero]
      _ = 1 := hw_sum
  exact zero_ne_one h01

/-- Construct a point `(x, y, z)` in Euclidean 3-space `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def spacePoint (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x, y, z]

/-- Standard non-degenerate tetrahedron in `EuclideanSpace ℝ (Fin 3)` with vertices `(0, 0, 0)`,
`(1, 0, 0)`, `(0, 1, 0)`, and `(0, 0, 1)`. -/
noncomputable def stdTetrahedron : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 where
  points := ![spacePoint 0 0 0, spacePoint 1 0 0, spacePoint 0 1 0, spacePoint 0 0 1]
  independent := by
    let pts : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
      ![spacePoint 0 0 0, spacePoint 1 0 0, spacePoint 0 1 0, spacePoint 0 0 1]
    rw [affineIndependent_iff_of_fintype]
    intro w hw hs
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw 0,
      Finset.weightedVSubOfPoint_apply] at hs
    rw [Fin.sum_univ_four] at hw hs
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hs
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hs
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hs
    simp only [PiLp.add_apply, PiLp.smul_apply, vsub_eq_sub, sub_zero, PiLp.zero_apply,
      smul_eq_mul, spacePoint] at h0 h1 h2
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1 h2
    intro i
    fin_cases i <;> simp_all

/-- No four-indexed family of planar disks can have every three-element subfamily intersecting
while the intersection of all four disks is empty. -/
theorem no_planar_disk_venn_for_tetrahedron :
    ¬ ∃ D : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ i, IsPlanarDisk (D i)) ∧
      (∀ I : Finset (Fin 4), #I = 3 → (⋂ i ∈ I, D i).Nonempty) ∧
      (⋂ i : Fin 4, D i) = ∅ := by
  rintro ⟨D, hdisks, hthree, hempty⟩
  let liftD : Fin 4 → PlanarDisk := fun i ↦
    let hc := Classical.choose (hdisks i)
    let hspec := Classical.choose_spec (hdisks i)
    let hr := Classical.choose hspec
    let hr_spec := Classical.choose_spec hspec
    ⟨hc, hr, hr_spec.1⟩
  have hlift_eq : ∀ i, (liftD i).toSet = D i := fun i ↦ by
    let hspec := Classical.choose_spec (hdisks i)
    let hr_spec := Classical.choose_spec hspec
    exact (liftD i).toSet_def.trans hr_spec.2.symm
  have hall : (⋂ i ∈ (Finset.univ : Finset (Fin 4)), (liftD i).toSet).Nonempty :=
    minimalist_helly_family (s := Finset.univ) (by simp) fun I _ hI ↦ by
      obtain ⟨p, hp⟩ := hthree I hI
      exact ⟨p, Set.mem_biInter fun i hi ↦ by
        rw [hlift_eq i]; exact Set.mem_iInter₂.mp hp i hi⟩
  obtain ⟨p, hp⟩ := hall
  have hp_mem : p ∈ ⋂ i : Fin 4, D i := Set.mem_iInter.mpr fun i ↦ by
    rw [← hlift_eq i]; exact Set.mem_iInter₂.mp hp i (Finset.mem_univ i)
  rw [hempty] at hp_mem
  exact Set.notMem_empty p hp_mem

/-- No four-element `Finset` of planar disks has every three-disk subfamily meeting while all four
fail to meet. -/
theorem no_four_planar_disks_three_meet_empty_inter
    {𝒞 : Finset (Set (EuclideanSpace ℝ (Fin 2)))} (hcard : #𝒞 = 4)
    (hdisks : ∀ D ∈ 𝒞, IsPlanarDisk D)
    (hthree : ∀ 𝒯 ⊆ 𝒞, #𝒯 = 3 → (⋂₀ (𝒯 : Set (Set (EuclideanSpace ℝ (Fin 2))))).Nonempty) :
    (⋂₀ (𝒞 : Set (Set (EuclideanSpace ℝ (Fin 2))))).Nonempty :=
  minimalist_helly (by omega) hdisks hthree

/-- Planar disk-based Venn diagrams cannot represent the intersection pattern of the four
triangular faces of any tetrahedron `Δ : Affine.Simplex ℝ E 3` across nonempty index subsets. -/
theorem no_planar_disk_venn_matching_tetrahedron {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Δ : Affine.Simplex ℝ E 3) :
    ¬ ∃ D : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ i, IsPlanarDisk (D i)) ∧
      ∀ I : Finset (Fin 4), I.Nonempty →
        ((⋂ i ∈ I, D i).Nonempty ↔ (⋂ i ∈ I, tetrahedralFace Δ i).Nonempty) := by
  rintro ⟨D, hdisks, hmatch⟩
  apply no_planar_disk_venn_for_tetrahedron
  refine ⟨D, hdisks, ?_, ?_⟩
  · intro I hI
    exact (hmatch I (Finset.card_pos.mp (by omega))).mpr
      (tetrahedralFace_three_inter_nonempty Δ I hI)
  · rw [← Set.not_nonempty_iff_eq_empty]
    rintro ⟨p, hp⟩
    have huniv : (⋂ i ∈ (Finset.univ : Finset (Fin 4)), D i).Nonempty :=
      ⟨p, Set.mem_biInter fun i _ ↦ Set.mem_iInter.mp hp i⟩
    obtain ⟨q, hq⟩ := (hmatch Finset.univ Finset.univ_nonempty).mp huniv
    have hq_mem : q ∈ ⋂ i : Fin 4, tetrahedralFace Δ i :=
      Set.mem_iInter.mpr fun i ↦ Set.mem_iInter₂.mp hq i (Finset.mem_univ i)
    rw [tetrahedralFace_iInter_eq_empty Δ] at hq_mem
    exact Set.notMem_empty q hq_mem

end Tetrahedron

end Papers.arxiv_2604_01237
