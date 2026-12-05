module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Matić, Radoš Radoičić, "A
   computer-assisted proof of Kuperberg's six-cylinder conjecture", arXiv:2607.24691,
   https://arxiv.org/abs/2607.24691. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-!
# Configuration Space of Touching Non-Overlapping Cylinders

Geometric definitions of infinite solid unit cylinders touching the unit ball in `ℝ³`, the
reduction to non-overlapping configurations in `SO(3)` via the safe zone `safeZone` (`\mathcal{D}`),
and the explicit six-cylinder regular-hexagon witness attaining the bound `6`.

## Main declarations

* `Papers.arxiv_2607_24691.unitBall`, `unitCylinder`, `IsUnitCylinder`, `TouchesUnitBall`:
  canonical subsets of `EuclideanSpace ℝ (Fin 3)` for the unit ball and touching unit cylinders.
* `Papers.arxiv_2607_24691.u₀`, `v₀`, `baseAxis`, `rotateVec`, `safeZone`,
  `IsNonOverlapping`: safe zone `\mathcal{D} ⊆ SO(3)` and non-overlapping subsets of `SO(3)`.
* `Papers.arxiv_2607_24691.touchesUnitBall_unitCylinder_iff`,
  `disjoint_interior_unitCylinder_iff`, `nonOverlapping_of_touching_cylinders`:
  exact geometric reduction from touching non-overlapping unit cylinders to `IsNonOverlapping`.
* `Papers.arxiv_2607_24691.exists_six_cylinders_touching_unitBall`, `safeZone_nonempty`:
  regular-hexagon construction showing six touching non-overlapping unit cylinders exist.

## Source correspondence

* `cylindersKuperberg.tex` (`arXiv:2607.24691`):
  - Section 1.1: unit ball, cylinder touching, disjoint
    interiors, and the six-cylinder regular-hexagon construction.
  - Section 2, `\label{def:nonOverlappingX}`:
    `safeZone`, `IsNonOverlapping`, and `nonOverlapping_of_touching_cylinders`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24691

open scoped RealInnerProductSpace Matrix

/-- The closed unit ball `B = {x ∈ ℝ³ | ‖x‖ ≤ 1}` centered at the origin. -/
noncomputable def unitBall : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 1

theorem unitBall_def : unitBall = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [unitBall]

@[simp]
theorem mem_unitBall_iff (x : EuclideanSpace ℝ (Fin 3)) : x ∈ unitBall ↔ ‖x‖ ≤ 1 := by
  rw [unitBall_def, Metric.mem_closedBall, dist_zero_right]

/-- The line in `ℝ³` passing through `p` with direction `v`. -/
def lineAt (p v : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  Set.range fun t : ℝ ↦ p + t • v

theorem lineAt_def (p v : EuclideanSpace ℝ (Fin 3)) :
    lineAt p v = Set.range fun t : ℝ ↦ p + t • v := by
  rw [lineAt]

@[simp]
theorem mem_lineAt_iff {p v x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ lineAt p v ↔ ∃ t : ℝ, p + t • v = x := by
  rw [lineAt_def, Set.mem_range]

theorem lineAt_nonempty (p v : EuclideanSpace ℝ (Fin 3)) : (lineAt p v).Nonempty :=
  ⟨p, mem_lineAt_iff.mpr ⟨0, by simp⟩⟩

/-- Closed solid infinite right circular cylinder of radius `1` around the axis `lineAt p v`. -/
noncomputable def unitCylinder (p v : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | Metric.infDist x (lineAt p v) ≤ 1}

theorem unitCylinder_def (p v : EuclideanSpace ℝ (Fin 3)) :
    unitCylinder p v = {x | Metric.infDist x (lineAt p v) ≤ 1} := by
  rw [unitCylinder]

@[simp]
theorem mem_unitCylinder_iff {p v x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ unitCylinder p v ↔ Metric.infDist x (lineAt p v) ≤ 1 := by
  rw [unitCylinder_def, Set.mem_ofPred_eq]

/-- A subset `C ⊆ ℝ³` is a closed solid infinite unit cylinder if it equals `unitCylinder p v`
for some base point `p` and unit direction vector `v`. -/
def IsUnitCylinder (C : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ p v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 ∧ C = unitCylinder p v

theorem isUnitCylinder_def (C : Set (EuclideanSpace ℝ (Fin 3))) :
    IsUnitCylinder C ↔ ∃ p v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 ∧ C = unitCylinder p v := by
  rw [IsUnitCylinder]

/-- A cylinder `C` touches the unit ball `unitBall` if it intersects `unitBall` and is disjoint
from the open unit ball `Metric.ball 0 1`. -/
def TouchesUnitBall (C : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  (C ∩ unitBall).Nonempty ∧ Disjoint C (Metric.ball 0 1)

theorem touchesUnitBall_def (C : Set (EuclideanSpace ℝ (Fin 3))) :
    TouchesUnitBall C ↔ (C ∩ unitBall).Nonempty ∧ Disjoint C (Metric.ball 0 1) := by
  rw [TouchesUnitBall]

/-- Reference unit normal `u₀ = (0, 0, 1)`. -/
noncomputable def u₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

/-- Reference unit direction `v₀ = (1, 0, 0)`. -/
noncomputable def v₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

private lemma u₀_def : u₀ = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by rw [u₀]
private lemma v₀_def : v₀ = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by rw [v₀]

@[simp]
theorem u₀_apply (i : Fin 3) : u₀ i = if i = 2 then 1 else 0 := by
  rw [u₀_def, EuclideanSpace.single, PiLp.single_apply]

@[simp]
theorem v₀_apply (i : Fin 3) : v₀ i = if i = 0 then 1 else 0 := by
  rw [v₀_def, EuclideanSpace.single, PiLp.single_apply]

@[simp]
theorem norm_u₀ : ‖u₀‖ = 1 := by simp [u₀_def]

@[simp]
theorem norm_v₀ : ‖v₀‖ = 1 := by simp [v₀_def]

@[simp]
theorem inner_u₀_v₀ : ⟪u₀, v₀⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp

/-- Reference tangent axis `ℓ₀ = {2 u₀ + t v₀ | t ∈ ℝ}`. -/
noncomputable def baseAxis : Set (EuclideanSpace ℝ (Fin 3)) := lineAt (2 • u₀) v₀

theorem baseAxis_def : baseAxis = lineAt (2 • u₀) v₀ := by rw [baseAxis]

/-- Action of a rotation `g ∈ SO(3)` on `EuclideanSpace ℝ (Fin 3)`. -/
def rotateVec (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (g.1 *ᵥ WithLp.ofLp x)

theorem rotateVec_def (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    rotateVec g x = WithLp.toLp 2 (g.1 *ᵥ WithLp.ofLp x) := by
  rw [rotateVec]

@[simp]
theorem ofLp_rotateVec (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    WithLp.ofLp (rotateVec g x) = g.1 *ᵥ WithLp.ofLp x := by
  rw [rotateVec_def, WithLp.ofLp_toLp]

@[simp]
theorem rotateVec_apply (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    rotateVec g x i = (g.1 *ᵥ WithLp.ofLp x) i :=
  congrFun (ofLp_rotateVec g x) i

@[simp]
theorem rotateVec_one (x : EuclideanSpace ℝ (Fin 3)) : rotateVec 1 x = x := by
  ext i
  simp

@[simp]
theorem rotateVec_mul (g₁ g₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    rotateVec (g₁ * g₂) x = rotateVec g₁ (rotateVec g₂ x) := by
  ext i
  simp

theorem rotateVec_add (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    rotateVec g (x + y) = rotateVec g x + rotateVec g y := by
  ext i
  simp [Matrix.mulVec_add]

theorem rotateVec_sub (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    rotateVec g (x - y) = rotateVec g x - rotateVec g y := by
  ext i
  simp [Matrix.mulVec_sub]

theorem rotateVec_smul (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    rotateVec g (r • x) = r • rotateVec g x := by
  ext i
  simp [Matrix.mulVec_smul]

theorem inner_rotateVec (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪rotateVec g x, rotateVec g y⟫ = ⟪x, y⟫ := by
  have hO : g.1ᵀ * g.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp g.2.1
  have hdot : dotProduct (g.1 *ᵥ WithLp.ofLp y) (g.1 *ᵥ WithLp.ofLp x) =
      dotProduct (WithLp.ofLp y) (WithLp.ofLp x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hO,
      Matrix.one_mulVec]
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, rotateVec_apply, dotProduct]
    using hdot

theorem norm_rotateVec (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖rotateVec g x‖ = ‖x‖ := by
  have hsq : ‖rotateVec g x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_rotateVec]
  nlinarith [norm_nonneg (rotateVec g x), norm_nonneg x]

theorem dist_rotateVec (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    dist (rotateVec g x) (rotateVec g y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← rotateVec_sub, norm_rotateVec]

theorem rotateVec_bijective (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Function.Bijective (rotateVec g) := by
  refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨rotateVec g⁻¹ y, ?_⟩⟩
  · have := congrArg (rotateVec g⁻¹) h
    simpa [← rotateVec_mul] using this
  · rw [← rotateVec_mul, mul_inv_cancel, rotateVec_one]

theorem rotateVec_lineAt (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (p v : EuclideanSpace ℝ (Fin 3)) :
    rotateVec g '' lineAt p v = lineAt (rotateVec g p) (rotateVec g v) := by
  ext y
  simp only [Set.mem_image, mem_lineAt_iff]
  constructor
  · rintro ⟨x, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, by rw [rotateVec_add, rotateVec_smul]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨p + t • v, ⟨t, rfl⟩, by rw [rotateVec_add, rotateVec_smul]⟩

/-- The safe zone `\mathcal{D} ⊆ SO(3)`: rotations `g` for which `dist(ℓ₀, g · ℓ₀) ≥ 2`. -/
noncomputable def safeZone : Set (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
  {g | ∀ x ∈ baseAxis, ∀ y ∈ rotateVec g '' baseAxis, 2 ≤ dist x y}

theorem safeZone_def :
    safeZone = {g | ∀ x ∈ baseAxis, ∀ y ∈ rotateVec g '' baseAxis, 2 ≤ dist x y} := by
  rw [safeZone]

@[simp]
theorem mem_safeZone_iff (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    g ∈ safeZone ↔ ∀ x ∈ baseAxis, ∀ y ∈ rotateVec g '' baseAxis, 2 ≤ dist x y := by
  rw [safeZone_def, Set.mem_ofPred_eq]

/-- A subset `X ⊆ SO(3)` is non-overlapping if `g⁻¹ * g' ∈ safeZone` for all distinct `g, g' ∈ X`.
-/
def IsNonOverlapping (X : Set (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) : Prop :=
  X.Pairwise fun g g' ↦ g⁻¹ * g' ∈ safeZone

theorem isNonOverlapping_def (X : Set (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :
    IsNonOverlapping X ↔ X.Pairwise fun g g' ↦ g⁻¹ * g' ∈ safeZone := by
  rw [IsNonOverlapping]

theorem safeZone_inv_iff (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    g⁻¹ ∈ safeZone ↔ g ∈ safeZone := by
  have hsym : ∀ h : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      h ∈ safeZone → h⁻¹ ∈ safeZone := by
    intro h hh x hx y hy
    rcases hy with ⟨z, hz, rfl⟩
    have hxy := hh z hz (rotateVec h x) ⟨x, hx, rfl⟩
    rw [← dist_rotateVec h⁻¹ z (rotateVec h x), ← rotateVec_mul, inv_mul_cancel,
      rotateVec_one, dist_comm] at hxy
    exact hxy
  exact ⟨fun h ↦ by simpa using hsym g⁻¹ h, hsym g⟩

/-- Distance between `x` and `lineAt p v` is attained at the orthogonal projection. -/
private lemma norm_sub_proj_le {p v x : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) (t : ℝ) :
    ‖x - (p + ⟪x - p, v⟫ • v)‖ ≤ ‖x - (p + t • v)‖ := by
  set c := ⟪x - p, v⟫
  set w := x - (p + c • v)
  have hwv : ⟪w, v⟫ = 0 := by
    simp only [w, c]
    rw [show x - (p + ⟪x - p, v⟫ • v) = (x - p) - ⟪x - p, v⟫ • v by abel]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv, one_pow, mul_one,
      sub_self]
  have hde : x - (p + t • v) = w + (c - t) • v := by simp only [w]; module
  have hsq : ‖x - (p + t • v)‖ ^ 2 = ‖w‖ ^ 2 + (c - t) ^ 2 * ‖v‖ ^ 2 := by
    rw [hde, norm_add_sq_real, real_inner_smul_right, hwv, mul_zero, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hle : ‖w‖ ^ 2 ≤ ‖x - (p + t • v)‖ ^ 2 := by
    rw [hsq]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  nlinarith [norm_nonneg w, norm_nonneg (x - (p + t • v))]

theorem infDist_lineAt_eq_of_unit {p v x : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) :
    Metric.infDist x (lineAt p v) = ‖x - (p + ⟪x - p, v⟫ • v)‖ := by
  rw [Metric.infDist_eq_iInf]
  let _ : Nonempty (lineAt p v) := (lineAt_nonempty p v).to_subtype
  apply le_antisymm
  · have hbdd : BddBelow (Set.range fun y : lineAt p v ↦ dist x y) :=
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ dist_nonneg⟩
    refine le_trans (ciInf_le hbdd ⟨p + ⟪x - p, v⟫ • v,
      mem_lineAt_iff.mpr ⟨⟪x - p, v⟫, rfl⟩⟩) ?_
    simp [dist_eq_norm]
  · refine le_ciInf ?_
    rintro ⟨y, hy⟩
    rcases mem_lineAt_iff.mp hy with ⟨t, rfl⟩
    rw [dist_eq_norm]
    exact norm_sub_proj_le hv t

theorem infDist_lineAt_sq_of_unit {p v x : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) :
    Metric.infDist x (lineAt p v) ^ 2 = ‖x - p‖ ^ 2 - ⟪x - p, v⟫ ^ 2 := by
  rw [infDist_lineAt_eq_of_unit hv]
  have heq : x - (p + ⟪x - p, v⟫ • v) = (x - p) - ⟪x - p, v⟫ • v := by abel
  rw [heq, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hv, mul_one,
    sq_abs]
  ring

theorem interior_unitCylinder_eq {p v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) :
    interior (unitCylinder p v) = {x | Metric.infDist x (lineAt p v) < 1} := by
  have hopen : IsOpen {x | Metric.infDist x (lineAt p v) < 1} :=
    isOpen_lt (Metric.continuous_infDist_pt _) continuous_const
  apply subset_antisymm
  · intro x hx
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    rcases hx with ⟨ε, hε, hball⟩
    have hx_le : Metric.infDist x (lineAt p v) ≤ 1 := hball (Metric.mem_ball_self hε)
    rcases lt_or_eq_of_le hx_le with hlt | heq
    · exact hlt
    · exfalso
      set w := x - (p + ⟪x - p, v⟫ • v)
      have hw1 : ‖w‖ = 1 := by simpa [infDist_lineAt_eq_of_unit hv] using heq
      set δ := min (ε / 2) 1
      have hδ : 0 < δ := lt_min (half_pos hε) zero_lt_one
      set y := x + δ • w
      have hy_ball : y ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_eq_norm, show y - x = δ • w by simp [y], norm_smul, hw1,
          mul_one, Real.norm_of_nonneg hδ.le]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
      have hy_le : Metric.infDist y (lineAt p v) ≤ 1 := hball hy_ball
      have hwy : y - (p + ⟪y - p, v⟫ • v) = (1 + δ) • w := by
        have hwv : ⟪w, v⟫ = 0 := by
          simp only [w]
          rw [show x - (p + ⟪x - p, v⟫ • v) = (x - p) - ⟪x - p, v⟫ • v by abel,
            inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv, one_pow,
            mul_one, sub_self]
        have hinner : ⟪y - p, v⟫ = ⟪x - p, v⟫ := by
          rw [show y - p = (x - p) + δ • w by simp only [y]; abel, inner_add_left,
            real_inner_smul_left, hwv, mul_zero, add_zero]
        rw [hinner]
        simp only [y, w]
        module
      have hy_eq : Metric.infDist y (lineAt p v) = 1 + δ := by
        rw [infDist_lineAt_eq_of_unit hv, hwy, norm_smul, hw1, mul_one,
          Real.norm_of_nonneg (by linarith)]
      linarith
  · exact interior_maximal (fun _ hx ↦ mem_unitCylinder_iff.mpr (le_of_lt hx)) hopen

theorem disjoint_interior_unitCylinder_iff {p₁ v₁ p₂ v₂ : EuclideanSpace ℝ (Fin 3)}
    (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) :
    Disjoint (interior (unitCylinder p₁ v₁)) (interior (unitCylinder p₂ v₂)) ↔
      ∀ x ∈ lineAt p₁ v₁, ∀ y ∈ lineAt p₂ v₂, 2 ≤ dist x y := by
  rw [interior_unitCylinder_eq hv₁, interior_unitCylinder_eq hv₂, Set.disjoint_iff]
  constructor
  · intro h x hx y hy
    by_contra hlt
    push Not at hlt
    set m : EuclideanSpace ℝ (Fin 3) := ((1 / 2 : ℝ)) • (x + y)
    have hmx : Metric.infDist m (lineAt p₁ v₁) < 1 := by
      have hle : Metric.infDist m (lineAt p₁ v₁) ≤ dist m x := Metric.infDist_le_dist_of_mem hx
      have hdm : dist m x = (1 / 2 : ℝ) * dist x y := by
        rw [dist_eq_norm, dist_eq_norm,
          show m - x = (1 / 2 : ℝ) • (y - x) by simp [m]; module, norm_smul,
          Real.norm_of_nonneg (by norm_num), norm_sub_rev]
      linarith
    have hmy : Metric.infDist m (lineAt p₂ v₂) < 1 := by
      have hle : Metric.infDist m (lineAt p₂ v₂) ≤ dist m y := Metric.infDist_le_dist_of_mem hy
      have hdm : dist m y = (1 / 2 : ℝ) * dist x y := by
        rw [dist_eq_norm, dist_eq_norm,
          show m - y = (1 / 2 : ℝ) • (x - y) by simp [m]; module, norm_smul,
          Real.norm_of_nonneg (by norm_num)]
      linarith
    exact h ⟨hmx, hmy⟩
  · intro h z ⟨hz₁, hz₂⟩
    rw [Set.mem_ofPred_eq, infDist_lineAt_eq_of_unit hv₁] at hz₁
    rw [Set.mem_ofPred_eq, infDist_lineAt_eq_of_unit hv₂] at hz₂
    set x₁ := p₁ + ⟪z - p₁, v₁⟫ • v₁
    set x₂ := p₂ + ⟪z - p₂, v₂⟫ • v₂
    have hx₁ : x₁ ∈ lineAt p₁ v₁ := mem_lineAt_iff.mpr ⟨_, rfl⟩
    have hx₂ : x₂ ∈ lineAt p₂ v₂ := mem_lineAt_iff.mpr ⟨_, rfl⟩
    have h2 : 2 ≤ dist x₁ x₂ := h x₁ hx₁ x₂ hx₂
    have htri : dist x₁ x₂ ≤ dist x₁ z + dist z x₂ := dist_triangle _ _ _
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev x₁ z] at htri
    rw [dist_eq_norm] at h2
    linarith

theorem touchesUnitBall_unitCylinder_iff {p v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) :
    TouchesUnitBall (unitCylinder p v) ↔
      ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ ⟪u, v⟫ = 0 ∧ lineAt p v = lineAt (2 • u) v := by
  constructor
  · rintro ⟨⟨b, hb_cyl, hb_ball⟩, hdisj⟩
    have hline_ge2 : ∀ x ∈ lineAt p v, 2 ≤ ‖x‖ := by
      intro x hx
      by_contra hlt
      push Not at hlt
      rcases le_or_gt ‖x‖ 0 with hx0 | hxpos
      · have : x = 0 := norm_le_zero_iff.mp hx0
        subst this
        have h0c : (0 : EuclideanSpace ℝ (Fin 3)) ∈ unitCylinder p v := by
          rw [mem_unitCylinder_iff, Metric.infDist_zero_of_mem hx]
          norm_num
        exact Set.disjoint_left.mp hdisj h0c (Metric.mem_ball_self zero_lt_one)
      · set m2 : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • x
        have hm2_ball : m2 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
          linarith
        have hm2_cyl : m2 ∈ unitCylinder p v := by
          rw [mem_unitCylinder_iff]
          have hle := Metric.infDist_le_dist_of_mem (x := m2) hx
          have hdm : dist m2 x = (1 / 2 : ℝ) * ‖x‖ := by
            rw [dist_eq_norm, show m2 - x = (-(1 / 2 : ℝ)) • x by simp [m2]; module,
              norm_smul, Real.norm_eq_abs]
            norm_num
          linarith
        exact Set.disjoint_left.mp hdisj hm2_cyl hm2_ball
    have hb_norm : ‖b‖ ≤ 1 := (mem_unitBall_iff b).mp hb_ball
    have hb_inf : Metric.infDist b (lineAt p v) ≤ 1 := mem_unitCylinder_iff.mp hb_cyl
    set x₀ := p + ⟪b - p, v⟫ • v
    have hx₀_mem : x₀ ∈ lineAt p v := mem_lineAt_iff.mpr ⟨_, rfl⟩
    have hbx₀ : ‖b - x₀‖ ≤ 1 := by simpa [infDist_lineAt_eq_of_unit hv, x₀] using hb_inf
    have hx₀_ge2 : 2 ≤ ‖x₀‖ := hline_ge2 x₀ hx₀_mem
    have hx₀_le2 : ‖x₀‖ ≤ ‖b‖ + ‖b - x₀‖ := by
      calc ‖x₀‖ = ‖b - (b - x₀)‖ := by abel_nf
        _ ≤ ‖b‖ + ‖b - x₀‖ := norm_sub_le _ _
    have hx₀_eq2 : ‖x₀‖ = 2 := by linarith
    have hx₀_perp : ⟪x₀, v⟫ = 0 := by
      have hq : ∀ t : ℝ, 0 ≤ 2 * t * ⟪x₀, v⟫ + t ^ 2 := fun t ↦ by
        have ht := hline_ge2 (x₀ + t • v) (mem_lineAt_iff.mpr ⟨⟪b - p, v⟫ + t, by
          simp only [x₀]; module⟩)
        have hsq : 4 ≤ ‖x₀ + t • v‖ ^ 2 := by nlinarith
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hv, mul_one,
          sq_abs, hx₀_eq2] at hsq
        linarith
      by_contra hne
      have ht := hq (-⟪x₀, v⟫)
      nlinarith [sq_pos_of_ne_zero hne]
    set u : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • x₀
    refine ⟨u, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num), hx₀_eq2]; norm_num
    · rw [real_inner_smul_left, hx₀_perp, mul_zero]
    · have h2u : 2 • u = x₀ := by simp only [u]; module
      rw [h2u]
      ext y
      simp only [mem_lineAt_iff]
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨t - ⟪b - p, v⟫, by simp only [x₀]; module⟩
      · rintro ⟨t, rfl⟩
        exact ⟨⟪b - p, v⟫ + t, by simp only [x₀]; module⟩
  · rintro ⟨u, hu, huv, hline⟩
    rw [unitCylinder_def, hline]
    refine ⟨⟨u, ?_, ?_⟩, ?_⟩
    · rw [Set.mem_ofPred_eq]
      have hle : Metric.infDist u (lineAt (2 • u) v) ≤ dist u (2 • u) :=
        Metric.infDist_le_dist_of_mem (mem_lineAt_iff.mpr ⟨0, by simp⟩)
      have hdu : dist u (2 • u) = 1 := by
        rw [dist_eq_norm, show u - 2 • u = -u by module, norm_neg, hu]
      linarith
    · simp [hu]
    · rw [Set.disjoint_left]
      intro x hx hxball
      rw [Set.mem_ofPred_eq] at hx
      rw [Metric.mem_ball, dist_zero_right] at hxball
      set y := 2 • u + ⟪x - 2 • u, v⟫ • v
      have hxy : ‖x - y‖ ≤ 1 := by simpa [infDist_lineAt_eq_of_unit hv, y] using hx
      have hy_norm : 2 ≤ ‖y‖ := by
        have hy2 : ‖y‖ ^ 2 = 4 + ⟪x - 2 • u, v⟫ ^ 2 := by
          have h2u : (2 : ℕ) • u = (2 : ℝ) • u := by module
          simp only [y, h2u]
          rw [norm_add_sq_real, norm_smul (2 : ℝ) u, Real.norm_of_nonneg (by norm_num), hu,
            mul_one, real_inner_smul_left, real_inner_smul_right, huv, mul_zero, mul_zero,
            norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs]
          ring
        nlinarith [sq_nonneg ⟪x - 2 • u, v⟫, norm_nonneg y]
      have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
        calc ‖y‖ = ‖x - (x - y)‖ := by abel_nf
          _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
      linarith

/-- Given orthonormal `u, v ∈ ℝ³`, there exists `g ∈ SO(3)` mapping `(u₀, v₀)` to `(u, v)`. -/
theorem exists_so3_of_orthonormal {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) :
    ∃ g : Matrix.specialOrthogonalGroup (Fin 3) ℝ, rotateVec g u₀ = u ∧ rotateVec g v₀ = v := by
  set uf : Fin 3 → ℝ := WithLp.ofLp u
  set vf : Fin 3 → ℝ := WithLp.ofLp v
  set wf : Fin 3 → ℝ := uf ⨯₃ vf
  have hu_dot : dotProduct uf uf = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by rw [hu, one_pow]
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply] at hsq
    simpa [dotProduct, Fin.sum_univ_three, uf, sq] using hsq
  have hv_dot : dotProduct vf vf = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply] at hsq
    simpa [dotProduct, Fin.sum_univ_three, vf, sq] using hsq
  have huv_dot : dotProduct uf vf = 0 := by
    have h0 := huv
    rw [PiLp.inner_apply] at h0
    simpa [dotProduct, Fin.sum_univ_three, uf, vf, mul_comm] using h0
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if j = 0 then vf i else if j = 1 then wf i else uf i
  have hM_mulVec0 : M *ᵥ (WithLp.ofLp v₀) = vf := by
    ext i
    simp [M, Matrix.mulVec, dotProduct]
  have hM_mulVec2 : M *ᵥ (WithLp.ofLp u₀) = uf := by
    ext i
    simp [M, Matrix.mulVec, dotProduct]
  have hw_dot : dotProduct wf wf = 1 := by
    have h1 := hu_dot; have h2 := hv_dot; have h3 := huv_dot
    simp only [dotProduct, Fin.sum_univ_three] at h1 h2 h3
    have hid : dotProduct wf wf =
        (uf 0 * uf 0 + uf 1 * uf 1 + uf 2 * uf 2) *
          (vf 0 * vf 0 + vf 1 * vf 1 + vf 2 * vf 2) -
          (uf 0 * vf 0 + uf 1 * vf 1 + uf 2 * vf 2) ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_three, wf, cross_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hid, h1, h2, h3]
    ring
  have huw_dot : dotProduct uf wf = 0 := by
    simp only [dotProduct, Fin.sum_univ_three, wf, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hvw_dot : dotProduct vf wf = 0 := by
    simp only [dotProduct, Fin.sum_univ_three, wf, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hM_orth : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply,
        M, Matrix.of_apply]
    all_goals
      try simp only [↓reduceIte]
    · simpa [dotProduct, Fin.sum_univ_three] using hv_dot
    · simpa [dotProduct, Fin.sum_univ_three] using hvw_dot
    · simpa [dotProduct, Fin.sum_univ_three, mul_comm] using huv_dot
    · simpa [dotProduct, Fin.sum_univ_three, mul_comm] using hvw_dot
    · simpa [dotProduct, Fin.sum_univ_three] using hw_dot
    · simpa [dotProduct, Fin.sum_univ_three, mul_comm] using huw_dot
    · simpa [dotProduct, Fin.sum_univ_three] using huv_dot
    · simpa [dotProduct, Fin.sum_univ_three] using huw_dot
    · simpa [dotProduct, Fin.sum_univ_three] using hu_dot
  have hM_det : M.det = 1 := by
    rw [Matrix.det_fin_three]
    have h1 := hu_dot; have h2 := hv_dot; have h3 := huv_dot
    simp only [dotProduct, Fin.sum_univ_three] at h1 h2 h3
    have hid : M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
        M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0 =
        (uf 0 * uf 0 + uf 1 * uf 1 + uf 2 * uf 2) *
          (vf 0 * vf 0 + vf 1 * vf 1 + vf 2 * vf 2) -
          (uf 0 * vf 0 + uf 1 * vf 1 + uf 2 * vf 2) ^ 2 := by
      simp only [M, Matrix.of_apply, wf, cross_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      norm_num; ring
    rw [hid, h1, h2, h3]
    ring
  refine ⟨⟨M, hM_orth, hM_det⟩, ?_, ?_⟩
  · ext i; exact congrFun hM_mulVec2 i
  · ext i; exact congrFun hM_mulVec0 i

/-- Reduction theorem (Section 2): every set of pairwise non-overlapping unit cylinders touching
the unit ball maps injectively onto a `IsNonOverlapping` subset of `SO(3)`. -/
theorem nonOverlapping_of_touching_cylinders
    (S : Set (Set (EuclideanSpace ℝ (Fin 3))))
    (hCyl : ∀ C ∈ S, IsUnitCylinder C)
    (hTouch : ∀ C ∈ S, TouchesUnitBall C)
    (hDisj : S.Pairwise fun C₁ C₂ ↦ Disjoint (interior C₁) (interior C₂)) :
    ∃ X : Set (Matrix.specialOrthogonalGroup (Fin 3) ℝ),
      IsNonOverlapping X ∧ ∃ f : S → X, Function.Bijective f := by
  classical
  have hrep : ∀ C : S, ∃ g : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      C.1 = {x | Metric.infDist x (rotateVec g '' baseAxis) ≤ 1} := by
    rintro ⟨C, hC⟩
    obtain ⟨p, v, hv, rfl⟩ := hCyl C hC
    obtain ⟨u, hu, huv, hline⟩ := (touchesUnitBall_unitCylinder_iff hv).mp (hTouch _ hC)
    obtain ⟨g, hgu, hgv⟩ := exists_so3_of_orthonormal hu hv huv
    refine ⟨g, ?_⟩
    dsimp only
    rw [unitCylinder_def, hline, baseAxis_def, rotateVec_lineAt,
      show rotateVec g (2 • u₀) = 2 • u by
        rw [two_smul ℕ u₀, rotateVec_add, hgu, ← two_smul ℕ u], hgv]
  choose g hg using hrep
  refine ⟨Set.range g, ?_, fun c ↦ ⟨g c, Set.mem_range_self c⟩, ?_, ?_⟩
  · rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ hne
    have hc_ne : c₁ ≠ c₂ := fun heq ↦ hne (congrArg g heq)
    have hdisj_c : Disjoint (interior c₁.1) (interior c₂.1) :=
      hDisj c₁.2 c₂.2 (Subtype.coe_ne_coe.mpr hc_ne)
    rw [hg c₁, hg c₂, baseAxis_def, rotateVec_lineAt, rotateVec_lineAt,
      ← unitCylinder_def, ← unitCylinder_def] at hdisj_c
    have h1 : ‖rotateVec (g c₁) v₀‖ = 1 := by simp [norm_rotateVec]
    have h2 : ‖rotateVec (g c₂) v₀‖ = 1 := by simp [norm_rotateVec]
    have hdist := (disjoint_interior_unitCylinder_iff h1 h2).mp hdisj_c
    intro x hx y hy
    rcases hy with ⟨z, hz, rfl⟩
    have hx' : rotateVec (g c₁) x ∈ lineAt (rotateVec (g c₁) (2 • u₀)) (rotateVec (g c₁) v₀) := by
      rw [← rotateVec_lineAt]; exact ⟨x, hx, rfl⟩
    have hy' : rotateVec (g c₁) (rotateVec ((g c₁)⁻¹ * g c₂) z) ∈
        lineAt (rotateVec (g c₂) (2 • u₀)) (rotateVec (g c₂) v₀) := by
      rw [← rotateVec_mul, mul_inv_cancel_left, ← rotateVec_lineAt]
      exact ⟨z, hz, rfl⟩
    have hd := hdist _ hx' _ hy'
    rwa [dist_rotateVec] at hd
  · intro c₁ c₂ hgeq
    have hg_eq : g c₁ = g c₂ := Subtype.ext_iff.mp hgeq
    have hce : c₁.1 = c₂.1 := by rw [hg c₁, hg c₂, hg_eq]
    exact Subtype.ext hce
  · rintro ⟨x, c, rfl⟩
    exact ⟨c, rfl⟩

/-- Explicit six-cylinder regular-hexagon configuration (Section 1.1) touching `unitBall`. -/
private noncomputable def hexCenter (k : Fin 6) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![2 * Real.cos (k.1 * Real.pi / 3), 2 * Real.sin (k.1 * Real.pi / 3), 0]

private noncomputable def hexDir : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

private noncomputable def hexCyl (k : Fin 6) : Set (EuclideanSpace ℝ (Fin 3)) :=
  unitCylinder (hexCenter k) hexDir

private lemma norm_hexDir : ‖hexDir‖ = 1 := by simp [hexDir]

private lemma norm_hexCenter (k : Fin 6) : ‖hexCenter k‖ = 2 := by
  have hsq : ‖hexCenter k‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [hexCenter, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Real.norm_eq_abs, sq_abs, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    have hcs := Real.cos_sq_add_sin_sq (k.1 * Real.pi / 3)
    linarith
  nlinarith [norm_nonneg (hexCenter k)]

private lemma inner_hexCenter_hexDir (k : Fin 6) : ⟪hexCenter k, hexDir⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [hexCenter, hexDir, EuclideanSpace.single]

private lemma cos_int_mul_pi_div_three_le_half (m : ℤ) (hm1 : -5 ≤ m) (hm2 : m ≤ 5) (hm0 : m ≠ 0) :
    Real.cos ((m : ℝ) * Real.pi / 3) ≤ 1 / 2 := by
  have hneg : ∀ k : ℤ, Real.cos (((-k : ℤ) : ℝ) * Real.pi / 3) = Real.cos ((k : ℝ) * Real.pi / 3) :=
    fun k ↦ by push_cast; rw [show (-k : ℝ) * Real.pi / 3 = -((k : ℝ) * Real.pi / 3) by ring,
      Real.cos_neg]
  wlog hmpos : 0 < m generalizing m
  · have hm_lt : m < 0 := lt_of_le_of_ne (le_of_not_gt hmpos) hm0
    rw [← neg_neg m, hneg]
    exact this (-m) (by omega) (by omega) (by omega) (by omega)
  interval_cases m <;> simp only [Int.cast_one, Int.cast_ofNat]
  · simp only [one_mul, Real.cos_pi_div_three, le_refl]
  · rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    norm_num
  · rw [show (3 : ℝ) * Real.pi / 3 = Real.pi by ring, Real.cos_pi]; norm_num
  · rw [show (4 : ℝ) * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_three]
    norm_num
  · rw [show (5 : ℝ) * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub,
      Real.cos_pi_div_three]

private lemma hex_cos_diff_le_half {j k : Fin 6} (hjk : j ≠ k) :
    Real.cos ((j.1 : ℝ) * Real.pi / 3 - (k.1 : ℝ) * Real.pi / 3) ≤ 1 / 2 := by
  have hne : (j.1 : ℤ) - (k.1 : ℤ) ≠ 0 := by
    intro h; exact hjk (Fin.ext (by omega))
  have h := cos_int_mul_pi_div_three_le_half ((j.1 : ℤ) - (k.1 : ℤ))
    (by omega) (by omega) hne
  rwa [show (((j.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℝ) * Real.pi / 3 =
    (j.1 : ℝ) * Real.pi / 3 - (k.1 : ℝ) * Real.pi / 3 by push_cast; ring] at h

private lemma dist_hexCenter_ge {j k : Fin 6} (hjk : j ≠ k) :
    2 ≤ dist (hexCenter j) (hexCenter k) := by
  have hsq : 4 ≤ ‖hexCenter j - hexCenter k‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_hexCenter, norm_hexCenter]
    have hdot : ⟪hexCenter j, hexCenter k⟫ =
        4 * Real.cos ((j.1 : ℝ) * Real.pi / 3 - (k.1 : ℝ) * Real.pi / 3) := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [hexCenter, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, RCLike.inner_apply, conj_trivial]
      rw [Real.cos_sub]
      ring
    linarith [hex_cos_diff_le_half hjk]
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (hexCenter j - hexCenter k)]

/-- Six pairwise non-overlapping infinite unit cylinders can simultaneously touch a unit ball. -/
theorem exists_six_cylinders_touching_unitBall :
    ∃ S : Set (Set (EuclideanSpace ℝ (Fin 3))),
      S.Finite ∧ S.ncard = 6 ∧
      (∀ C ∈ S, IsUnitCylinder C) ∧
      (∀ C ∈ S, TouchesUnitBall C) ∧
      S.Pairwise fun C₁ C₂ ↦ Disjoint (interior C₁) (interior C₂) := by
  have hinj : Function.Injective hexCyl := by
    intro j k heq
    by_contra hne
    have h1 : hexCenter j ∈ hexCyl j := by
      rw [hexCyl, mem_unitCylinder_iff]
      have h0 : hexCenter j ∈ lineAt (hexCenter j) hexDir := mem_lineAt_iff.mpr ⟨0, by simp⟩
      rw [Metric.infDist_zero_of_mem h0]; norm_num
    rw [heq, hexCyl, mem_unitCylinder_iff, infDist_lineAt_eq_of_unit norm_hexDir] at h1
    have hperp : ⟪hexCenter j - hexCenter k, hexDir⟫ = 0 := by
      rw [inner_sub_left, inner_hexCenter_hexDir, inner_hexCenter_hexDir, sub_self]
    rw [hperp, zero_smul, add_zero, ← dist_eq_norm] at h1
    linarith [dist_hexCenter_ge hne]
  refine ⟨Set.range hexCyl, Set.finite_range hexCyl, ?_, ?_, ?_, ?_⟩
  · rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
  · rintro _ ⟨k, rfl⟩
    exact ⟨hexCenter k, hexDir, norm_hexDir, rfl⟩
  · rintro _ ⟨k, rfl⟩
    rw [hexCyl, touchesUnitBall_unitCylinder_iff norm_hexDir]
    refine ⟨(1 / 2 : ℝ) • hexCenter k, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_hexCenter]; norm_num
    · rw [real_inner_smul_left, inner_hexCenter_hexDir, mul_zero]
    · rw [show 2 • ((1 / 2 : ℝ) • hexCenter k) = hexCenter k by module]
  · rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hne
    have hjk : j ≠ k := fun h ↦ hne (congrArg hexCyl h)
    rw [hexCyl, hexCyl, disjoint_interior_unitCylinder_iff norm_hexDir norm_hexDir]
    intro x hx y hy
    rcases mem_lineAt_iff.mp hx with ⟨t₁, rfl⟩
    rcases mem_lineAt_iff.mp hy with ⟨t₂, rfl⟩
    have hsq : 4 ≤ ‖(hexCenter j + t₁ • hexDir) - (hexCenter k + t₂ • hexDir)‖ ^ 2 := by
      have hde : (hexCenter j + t₁ • hexDir) - (hexCenter k + t₂ • hexDir) =
          (hexCenter j - hexCenter k) + (t₁ - t₂) • hexDir := by module
      have hperp : ⟪hexCenter j - hexCenter k, hexDir⟫ = 0 := by
        rw [inner_sub_left, inner_hexCenter_hexDir, inner_hexCenter_hexDir, sub_self]
      rw [hde, norm_add_sq_real, real_inner_smul_right, hperp, mul_zero, mul_zero, add_zero,
        norm_smul, Real.norm_eq_abs, norm_hexDir, mul_one, sq_abs]
      have hd := dist_hexCenter_ge hjk
      rw [dist_eq_norm] at hd
      nlinarith [sq_nonneg (t₁ - t₂), norm_nonneg (hexCenter j - hexCenter k)]
    rw [dist_eq_norm]
    nlinarith [norm_nonneg ((hexCenter j + t₁ • hexDir) - (hexCenter k + t₂ • hexDir))]

/-- The safe zone `safeZone ⊆ SO(3)` is nonempty (in fact contains six mutually non-overlapping
rotations). -/
theorem safeZone_nonempty : safeZone.Nonempty := by
  obtain ⟨S, _, hcard, hCyl, hTouch, hDisj⟩ := exists_six_cylinders_touching_unitBall
  obtain ⟨X, hX, f, hbij⟩ := nonOverlapping_of_touching_cylinders S hCyl hTouch hDisj
  have hXcard : X.ncard = 6 := by
    have hfinS : S.Finite := Set.finite_of_ncard_pos (by omega)
    have : Finite S := hfinS.to_subtype
    have hXfin : X.Finite := Set.finite_coe_iff.mp (Finite.of_equiv S (Equiv.ofBijective f hbij))
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hbij),
      Nat.card_coe_set_eq, hcard]
  have h2 : ∃ g₁ ∈ X, ∃ g₂ ∈ X, g₁ ≠ g₂ := by
    by_contra hsub
    push Not at hsub
    have hXfin : X.Finite := Set.finite_of_ncard_pos (by omega)
    have hcard_le : X.ncard ≤ 1 := (Set.ncard_le_one hXfin).mpr fun a ha b hb ↦ hsub a ha b hb
    omega
  rcases h2 with ⟨g₁, hg₁, g₂, hg₂, hne⟩
  exact ⟨g₁⁻¹ * g₂, hX hg₁ hg₂ hne⟩

end Papers.arxiv_2607_24691
