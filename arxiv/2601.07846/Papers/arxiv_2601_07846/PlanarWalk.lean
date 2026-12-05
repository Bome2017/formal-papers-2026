module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John TM Campbell, "Patterned Numbers: A
   Novel Number Classification with Structural and Quantum Algebraic Perspectives",
   arXiv:2601.07846 (v1), https://arxiv.org/abs/2601.07846. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
public import Mathlib.Topology.Connected.PathConnected
public import Papers.arxiv_2601_07846.Defs

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.TwoDim

/-!
# Planar Turtle Walk, Polyline Geometry, and Rectangular Component Helpers

This module provides the Euclidean planar turtle-walk kinematics, compact polyline sets, segment
coordinate characterizations, and rectangular open-component lemmas underlying Sections 8.1–8.3 of
Campbell (2026), *Patterned Numbers: A Novel Number Classification with Structural and Quantum
Algebraic Perspectives* (`arXiv:2601.07846v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_07846.Plane`, `Papers.arxiv_2601_07846.planeOrientation`,
  `Papers.arxiv_2601_07846.turnAngle`, `Papers.arxiv_2601_07846.turnRot`: Euclidean plane
  and oriented $\pm \pi / 2$ turn rotations.
* `Papers.arxiv_2601_07846.turtleStep`, `Papers.arxiv_2601_07846.turtleState`,
  `Papers.arxiv_2601_07846.turtleVertices`, `Papers.arxiv_2601_07846.polylineSet`: discrete
  unit-step turtle walks and continuous compact polylines.
* `Papers.arxiv_2601_07846.mem_segment_horizontal_iff`,
  `Papers.arxiv_2601_07846.mem_segment_vertical_iff`, `Papers.arxiv_2601_07846.joinedIn_hseg`,
  `Papers.arxiv_2601_07846.joinedIn_vseg`, `Papers.arxiv_2601_07846.rectIoo`,
  `Papers.arxiv_2601_07846.rectIcc`,
  `Papers.arxiv_2601_07846.connectedComponentIn_compl_rectIoo`: planar path-connectivity and
  enclosed rectangular complement characterizations.

## Source correspondence

* `main.tex:232-277` (Section 8.1.1–8.1.2): `Plane`, `planeOrientation`, `turnAngle`, `turnRot`,
  `turtleStep`, `turtleState`, `turtleVertices`, `turtleVertices_step_dist`, `polylineSet`.
-/

public section

namespace Papers.arxiv_2601_07846

open Set
open scoped Real EuclideanSpace

/-! ### 1. Planar Orientation and Turn Rotations -/

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Standard positive orientation of `Plane` induced by `EuclideanSpace.basisFun (Fin 2) ℝ`. -/
noncomputable def planeOrientation : Orientation ℝ Plane (Fin 2) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation

/-- Definitional unfolding of `planeOrientation`. -/
theorem planeOrientation_def :
    planeOrientation = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation := (rfl)

/-- Oriented rotation angle associated to a discrete turn (`π / 2` for `L`, `-π / 2` for `R`). -/
noncomputable def turnAngle : Turn → Real.Angle
  | .L => ((Real.pi / 2 : ℝ) : Real.Angle)
  | .R => ((-Real.pi / 2 : ℝ) : Real.Angle)

/-- Left turn angle is `π / 2`. -/
@[simp]
theorem turnAngle_L : turnAngle Turn.L = ((Real.pi / 2 : ℝ) : Real.Angle) := (rfl)

/-- Right turn angle is `-π / 2`. -/
@[simp]
theorem turnAngle_R : turnAngle Turn.R = ((-Real.pi / 2 : ℝ) : Real.Angle) := (rfl)

/-- Linear isometry of `Plane` given by rotating by `turnAngle t` with respect to
`planeOrientation`. -/
noncomputable def turnRot (t : Turn) : Plane ≃ₗᵢ[ℝ] Plane :=
  planeOrientation.rotation (turnAngle t)

/-- Definitional unfolding of `turnRot`. -/
theorem turnRot_def (t : Turn) : turnRot t = planeOrientation.rotation (turnAngle t) := (rfl)

private lemma planeOrientation_map_complex :
    Orientation.map (Fin 2)
      Complex.orthonormalBasisOneI.repr.symm.toLinearEquiv planeOrientation =
      Complex.orientation := by
  let f : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hb : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map f.toLinearEquiv =
      Complex.basisOneI := by
    apply DFunLike.coe_injective
    funext i
    fin_cases i
    · simp only [Module.Basis.coe_map, Function.comp_apply, LinearIsometryEquiv.coe_toLinearEquiv,
        EuclideanSpace.basisFun_toBasis, PiLp.basisFun_apply]
      change f (EuclideanSpace.single 0 (1 : ℝ)) = Complex.basisOneI 0
      rw [Complex.orthonormalBasisOneI_repr_symm_apply]
      simp
    · simp only [Module.Basis.coe_map, Function.comp_apply, LinearIsometryEquiv.coe_toLinearEquiv,
        EuclideanSpace.basisFun_toBasis, PiLp.basisFun_apply]
      change f (EuclideanSpace.single 1 (1 : ℝ)) = Complex.basisOneI 1
      rw [Complex.orthonormalBasisOneI_repr_symm_apply]
      simp
  rw [planeOrientation_def, ← Module.Basis.orientation_map, hb, Complex.orientation]

/-- Coordinate action of a left turn `π / 2`: `(x, y) ↦ (-y, x)`. -/
@[simp]
theorem turnRot_L_apply (x y : ℝ) : turnRot Turn.L !₂[x, y] = !₂[-y, x] := by
  let f : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  apply f.injective
  have hrot : turnRot Turn.L !₂[x, y] = planeOrientation.rightAngleRotation !₂[x, y] := by
    rw [turnRot_def, turnAngle_L, Orientation.rotation_pi_div_two]
  rw [hrot, Orientation.rightAngleRotation_map_complex planeOrientation f
    planeOrientation_map_complex]
  change Complex.I * f !₂[x, y] = f !₂[-y, x]
  rw [Complex.orthonormalBasisOneI_repr_symm_apply, Complex.orthonormalBasisOneI_repr_symm_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_neg]
  linear_combination (y : ℂ) * Complex.I_sq

/-- Coordinate action of a right turn `-π / 2`: `(x, y) ↦ (y, -x)`. -/
@[simp]
theorem turnRot_R_apply (x y : ℝ) : turnRot Turn.R !₂[x, y] = !₂[y, -x] := by
  have hneg : turnRot Turn.R !₂[x, y] = -turnRot Turn.L !₂[x, y] := by
    rw [turnRot_def, turnAngle_R, turnRot_def, turnAngle_L]
    exact (planeOrientation.neg_rotation_pi_div_two !₂[x, y]).symm
  rw [hneg, turnRot_L_apply]
  ext i
  fin_cases i <;> simp

/-- `turnRot t` preserves Euclidean norm. -/
theorem turnRot_norm (t : Turn) (v : Plane) : ‖turnRot t v‖ = ‖v‖ :=
  (turnRot t).norm_map v

/-- Inverse of a left turn is a right turn. -/
@[simp]
theorem turnRot_L_symm : (turnRot Turn.L).symm = turnRot Turn.R := by
  apply LinearIsometryEquiv.ext
  intro v
  have hv : v = !₂[v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  rw [LinearIsometryEquiv.symm_apply_eq]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  rw [turnRot_R_apply, turnRot_L_apply]
  ext i
  fin_cases i <;> simp

/-- Inverse of a right turn is a left turn. -/
@[simp]
theorem turnRot_R_symm : (turnRot Turn.R).symm = turnRot Turn.L := by
  rw [← turnRot_L_symm, LinearIsometryEquiv.symm_symm]

/-! ### 2. Discrete Turtle Walk and Compact Polylines -/

/-- One turtle walk step: advance position by current heading, then rotate heading by `turnRot t`.
-/
noncomputable def turtleStep (st : Plane × Plane) (t : Turn) : Plane × Plane :=
  (st.1 + st.2, turnRot t st.2)

/-- Definitional unfolding of `turtleStep`. -/
theorem turtleStep_def (st : Plane × Plane) (t : Turn) :
    turtleStep st t = (st.1 + st.2, turnRot t st.2) := (rfl)

/-- Applied rewrite for `turtleStep`. -/
@[simp]
theorem turtleStep_apply (pos dir : Plane) (t : Turn) :
    turtleStep (pos, dir) t = (pos + dir, turnRot t dir) := (rfl)

/-- Final `(position, heading)` state after executing a turn list from `(0, (1, 0))`. -/
noncomputable def turtleState (turns : List Turn) : Plane × Plane :=
  turns.foldl turtleStep (0, !₂[1, 0])

/-- Definitional unfolding of `turtleState`. -/
theorem turtleState_def (turns : List Turn) :
    turtleState turns = turns.foldl turtleStep (0, !₂[1, 0]) := (rfl)

/-- Sequence of vertices visited by the turtle walk starting at `0` with initial heading `(1, 0)`.
-/
noncomputable def turtleVertices (turns : List Turn) : List Plane :=
  (turns.scanl turtleStep (0, !₂[1, 0])).map Prod.fst

/-- Definitional unfolding of `turtleVertices`. -/
theorem turtleVertices_def (turns : List Turn) :
    turtleVertices turns = (turns.scanl turtleStep (0, !₂[1, 0])).map Prod.fst := (rfl)

/-- Empty turn sequence produces the singleton vertex list `[0]`. -/
@[simp]
theorem turtleVertices_nil : turtleVertices [] = [0] := by
  rw [turtleVertices_def, List.scanl_nil, List.map_singleton]

/-- Number of vertices equals `turns.length + 1`. -/
@[simp]
theorem turtleVertices_length (turns : List Turn) :
    (turtleVertices turns).length = turns.length + 1 := by
  simp [turtleVertices_def]

private lemma dist_scanl_succ (st : Plane × Plane) (hst : ‖st.2‖ = 1) (turns : List Turn)
    (i : ℕ) (hi : i + 1 < (turns.scanl turtleStep st).length) :
    dist ((turns.scanl turtleStep st)[i + 1]).1 ((turns.scanl turtleStep st)[i]).1 = 1 := by
  induction turns generalizing st i with
  | nil =>
    simp at hi
  | cons t rest ih =>
    rcases st with ⟨pos, dir⟩
    cases i with
    | zero =>
      simp [dist_eq_norm, turtleStep_apply, hst]
    | succ j =>
      have hj : j + 1 < (rest.scanl turtleStep (turtleStep (pos, dir) t)).length := by
        simpa [List.scanl_cons] using hi
      have hst' : ‖(turtleStep (pos, dir) t).2‖ = 1 := by
        simp [turtleStep_apply, hst]
      simpa [List.scanl_cons] using ih (turtleStep (pos, dir) t) hst' j hj

/-- Every consecutive step in `turtleVertices turns` has Euclidean length `1`. -/
theorem turtleVertices_step_dist (turns : List Turn) (i : ℕ)
    (hi : i + 1 < (turtleVertices turns).length) :
    dist ((turtleVertices turns)[i + 1]) ((turtleVertices turns)[i]) = 1 := by
  have h1 : ‖(!₂[1, 0] : Plane)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
  have hi' : i + 1 < (turns.scanl turtleStep (0, !₂[1, 0])).length := by
    simpa [turtleVertices_def] using hi
  simpa [turtleVertices_def] using dist_scanl_succ (0, !₂[1, 0]) h1 turns i hi'

/-- Continuous polyline set in `Plane` traced by a list of vertices. -/
def polylineSet : List Plane → Set Plane
  | [] => ∅
  | [p] => {p}
  | p :: q :: rest => segment ℝ p q ∪ polylineSet (q :: rest)

/-- `polylineSet [] = ∅`. -/
@[simp]
theorem polylineSet_nil : polylineSet [] = ∅ := (rfl)

/-- `polylineSet [p] = {p}`. -/
@[simp]
theorem polylineSet_singleton (p : Plane) : polylineSet [p] = {p} := (rfl)

/-- Cons rewrite for `polylineSet` on at least two vertices. -/
theorem polylineSet_cons_cons (p q : Plane) (rest : List Plane) :
    polylineSet (p :: q :: rest) = segment ℝ p q ∪ polylineSet (q :: rest) := (rfl)

/-- Every vertex in `verts` belongs to `polylineSet verts`. -/
theorem mem_polylineSet_of_mem {verts : List Plane} {p : Plane} (hp : p ∈ verts) :
    p ∈ polylineSet verts := by
  induction verts with
  | nil => simp at hp
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hp
      simp [hp]
    | cons b tail =>
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact Or.inl (left_mem_segment ℝ p b)
      · exact Or.inr (ih hp')

/-- Any point on the `i`-th edge `segment ℝ verts[i] verts[i + 1]` lies in `polylineSet verts`. -/
theorem mem_polylineSet_of_idx (verts : List Plane) (i : ℕ)
    (hi : i + 1 < verts.length) {z : Plane} (hz : z ∈ segment ℝ verts[i] verts[i + 1]) :
    z ∈ polylineSet verts := by
  induction verts generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    rcases rest with _ | ⟨b, tail⟩
    · simp at hi
    · cases i with
      | zero => exact Or.inl hz
      | succ j => exact Or.inr (ih j (by simpa using hi) hz)

/-- Any closed segment in `Plane` is compact. -/
theorem isCompact_segment_plane (p q : Plane) : IsCompact (segment ℝ p q) := by
  rw [segment_eq_image']
  exact isCompact_Icc.image (by fun_prop)

/-- Every finite polyline set is compact. -/
theorem isCompact_polylineSet (verts : List Plane) : IsCompact (polylineSet verts) := by
  induction verts with
  | nil => simp
  | cons p rest ih =>
    cases rest with
    | nil => simp
    | cons q tail =>
      rw [polylineSet_cons_cons]
      exact (isCompact_segment_plane p q).union ih

/-- Every finite polyline set is closed. -/
theorem isClosed_polylineSet (verts : List Plane) : IsClosed (polylineSet verts) :=
  (isCompact_polylineSet verts).isClosed

/-- Every finite polyline set is bounded. -/
theorem isBounded_polylineSet (verts : List Plane) : Bornology.IsBounded (polylineSet verts) :=
  (isCompact_polylineSet verts).isBounded

/-! ### 3. Coordinate Segments, Path Connectivity, and Open Rectangles -/

private lemma vec2_eq_of_coords {z : Plane} {a b : ℝ} (h0 : z 0 = a) (h1 : z 1 = b) :
    z = !₂[a, b] := by
  ext i
  fin_cases i <;> simp [h0, h1]

/-- Coordinate characterization of a horizontal segment `[!₂[a, y] -[ℝ] !₂[b, y]]` for `a ≤ b`.
-/
theorem mem_segment_horizontal_iff {a b y : ℝ} (hab : a ≤ b) {z : Plane} :
    z ∈ segment ℝ !₂[a, y] !₂[b, y] ↔ z 0 ∈ Set.Icc a b ∧ z 1 = y := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change a ≤ (1 - t) * a + t * b; nlinarith
    · change (1 - t) * a + t * b ≤ b; nlinarith
    · change (1 - t) * y + t * y = y; ring
  · rintro ⟨⟨hza, hzb⟩, hzy⟩
    rcases eq_or_lt_of_le hab with rfl | hlt
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have hza_eq : z 0 = a := le_antisymm hzb hza
      dsimp only
      rw [sub_zero, one_smul, zero_smul, add_zero]
      exact (vec2_eq_of_coords hza_eq hzy).symm
    · refine ⟨(z 0 - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hza) (sub_pos.mpr hlt).le,
        (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hzb a)⟩, ?_⟩
      have hne : b - a ≠ 0 := (sub_pos.mpr hlt).ne'
      ext i
      fin_cases i
      · change (1 - (z 0 - a) / (b - a)) * a + (z 0 - a) / (b - a) * b = z 0
        field_simp [hne]
        ring
      · change (1 - (z 0 - a) / (b - a)) * y + (z 0 - a) / (b - a) * y = z 1
        rw [hzy]
        ring

/-- Coordinate characterization of a vertical segment `[!₂[x, a] -[ℝ] !₂[x, b]]` for `a ≤ b`. -/
theorem mem_segment_vertical_iff {x a b : ℝ} (hab : a ≤ b) {z : Plane} :
    z ∈ segment ℝ !₂[x, a] !₂[x, b] ↔ z 0 = x ∧ z 1 ∈ Set.Icc a b := by
  rw [segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨?_, ⟨?_, ?_⟩⟩
    · change (1 - t) * x + t * x = x; ring
    · change a ≤ (1 - t) * a + t * b; nlinarith
    · change (1 - t) * a + t * b ≤ b; nlinarith
  · rintro ⟨hzx, ⟨hza, hzb⟩⟩
    rcases eq_or_lt_of_le hab with rfl | hlt
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have hza_eq : z 1 = a := le_antisymm hzb hza
      dsimp only
      rw [sub_zero, one_smul, zero_smul, add_zero]
      exact (vec2_eq_of_coords hzx hza_eq).symm
    · refine ⟨(z 1 - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hza) (sub_pos.mpr hlt).le,
        (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hzb a)⟩, ?_⟩
      have hne : b - a ≠ 0 := (sub_pos.mpr hlt).ne'
      ext i
      fin_cases i
      · change (1 - (z 1 - a) / (b - a)) * x + (z 1 - a) / (b - a) * x = z 0
        rw [hzx]
        ring
      · change (1 - (z 1 - a) / (b - a)) * a + (z 1 - a) / (b - a) * b = z 1
        field_simp [hne]
        ring

/-- Horizontal segment path-connection inside `F : Set Plane`. -/
theorem joinedIn_hseg {F : Set Plane} {x₁ x₂ y : ℝ}
    (h : ∀ z : Plane, z 0 ∈ Set.Icc (min x₁ x₂) (max x₁ x₂) → z 1 = y → z ∈ F) :
    JoinedIn F !₂[x₁, y] !₂[x₂, y] := by
  apply JoinedIn.of_segment_subset
  rcases le_total x₁ x₂ with hx | hx
  · intro z hz
    rw [mem_segment_horizontal_iff hx] at hz
    exact h z ⟨by simpa [min_eq_left hx] using hz.1.1,
      by simpa [max_eq_right hx] using hz.1.2⟩ hz.2
  · intro z hz
    rw [segment_symm, mem_segment_horizontal_iff hx] at hz
    exact h z ⟨by simpa [min_eq_right hx] using hz.1.1,
      by simpa [max_eq_left hx] using hz.1.2⟩ hz.2

/-- Vertical segment path-connection inside `F : Set Plane`. -/
theorem joinedIn_vseg {F : Set Plane} {x y₁ y₂ : ℝ}
    (h : ∀ z : Plane, z 0 = x → z 1 ∈ Set.Icc (min y₁ y₂) (max y₁ y₂) → z ∈ F) :
    JoinedIn F !₂[x, y₁] !₂[x, y₂] := by
  apply JoinedIn.of_segment_subset
  rcases le_total y₁ y₂ with hy | hy
  · intro z hz
    rw [mem_segment_vertical_iff hy] at hz
    exact h z hz.1 ⟨by simpa [min_eq_left hy] using hz.2.1,
      by simpa [max_eq_right hy] using hz.2.2⟩
  · intro z hz
    rw [segment_symm, mem_segment_vertical_iff hy] at hz
    exact h z hz.1 ⟨by simpa [min_eq_right hy] using hz.2.1,
      by simpa [max_eq_left hy] using hz.2.2⟩

/-- Symmetric L-shaped path-connection (horizontal then vertical) inside `F : Set Plane`. -/
theorem joinedIn_hv_symm {F : Set Plane} {x₁ y₁ x₂ y₂ : ℝ}
    (hh : ∀ z : Plane, z 0 ∈ Set.Icc (min x₁ x₂) (max x₁ x₂) → z 1 = y₁ → z ∈ F)
    (hv : ∀ z : Plane, z 0 = x₂ → z 1 ∈ Set.Icc (min y₁ y₂) (max y₁ y₂) → z ∈ F) :
    JoinedIn F !₂[x₂, y₂] !₂[x₁, y₁] :=
  ((joinedIn_hseg hh).trans (joinedIn_vseg hv)).symm

/-- Symmetric L-shaped path-connection (vertical then horizontal) inside `F : Set Plane`. -/
theorem joinedIn_vh_symm {F : Set Plane} {x₁ y₁ x₂ y₂ : ℝ}
    (hv : ∀ z : Plane, z 0 = x₁ → z 1 ∈ Set.Icc (min y₁ y₂) (max y₁ y₂) → z ∈ F)
    (hh : ∀ z : Plane, z 0 ∈ Set.Icc (min x₁ x₂) (max x₁ x₂) → z 1 = y₂ → z ∈ F) :
    JoinedIn F !₂[x₂, y₂] !₂[x₁, y₁] :=
  ((joinedIn_vseg hv).trans (joinedIn_hseg hh)).symm

/-- The complement of any bounded subset of `Plane` is unbounded. -/
theorem not_isBounded_compl_of_isBounded {S : Set Plane} (hS : Bornology.IsBounded S) :
    ¬ Bornology.IsBounded Sᶜ := by
  intro hSc
  obtain ⟨r₁, hr₁⟩ := hS.subset_ball 0
  obtain ⟨r₂, hr₂⟩ := hSc.subset_ball 0
  let R : ℝ := max (max r₁ r₂) 0 + 1
  let p : Plane := !₂[R, 0]
  have hp_norm : ‖p‖ = R := by
    have hR : 0 ≤ R := by positivity
    rw [← sq_eq_sq₀ (norm_nonneg _) hR, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [p, sq]
  have hpS : p ∉ S := by
    intro hp
    have hlt := mem_ball_zero_iff.mp (hr₁ hp)
    rw [hp_norm] at hlt
    linarith [le_max_left r₁ r₂, le_max_left (max r₁ r₂) 0]
  have hlt2 := mem_ball_zero_iff.mp (hr₂ hpS)
  rw [hp_norm] at hlt2
  linarith [le_max_right r₁ r₂, le_max_left (max r₁ r₂) 0]

/-- If `U ⊆ Sᶜ` is open and preconnected with `closure U ∩ Sᶜ ⊆ U`, then `U` is an exact
connected component of `Sᶜ`. -/
theorem connectedComponentIn_compl_eq_of_isOpen {S U : Set Plane}
    (hUopen : IsOpen U) (hUconn : IsPreconnected U) (hUS : U ⊆ Sᶜ)
    (hfr : closure U ∩ Sᶜ ⊆ U) {z : Plane} (hz : z ∈ U) :
    connectedComponentIn Sᶜ z = U := by
  apply Subset.antisymm
  · exact isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hUopen
      ⟨z, mem_connectedComponentIn (hUS hz), hz⟩
      (fun w ⟨hwcl, hwC⟩ ↦ hfr ⟨hwcl, connectedComponentIn_subset Sᶜ z hwC⟩)
  · exact hUconn.subset_connectedComponentIn hz hUS

/-- Open axis-aligned rectangle `(x₁, x₂) × (y₁, y₂)` in `Plane`. -/
def rectIoo (x₁ x₂ y₁ y₂ : ℝ) : Set Plane :=
  {p | p 0 ∈ Set.Ioo x₁ x₂ ∧ p 1 ∈ Set.Ioo y₁ y₂}

/-- Closed axis-aligned rectangle `[x₁, x₂] × [y₁, y₂]` in `Plane`. -/
def rectIcc (x₁ x₂ y₁ y₂ : ℝ) : Set Plane :=
  {p | p 0 ∈ Set.Icc x₁ x₂ ∧ p 1 ∈ Set.Icc y₁ y₂}

/-- Membership characterization for `rectIoo`. -/
@[simp]
theorem mem_rectIoo {x₁ x₂ y₁ y₂ : ℝ} {p : Plane} :
    p ∈ rectIoo x₁ x₂ y₁ y₂ ↔ p 0 ∈ Set.Ioo x₁ x₂ ∧ p 1 ∈ Set.Ioo y₁ y₂ := Iff.rfl

/-- Membership characterization for `rectIcc`. -/
@[simp]
theorem mem_rectIcc {x₁ x₂ y₁ y₂ : ℝ} {p : Plane} :
    p ∈ rectIcc x₁ x₂ y₁ y₂ ↔ p 0 ∈ Set.Icc x₁ x₂ ∧ p 1 ∈ Set.Icc y₁ y₂ := Iff.rfl

/-- Every `rectIoo` is open in `Plane`. -/
theorem isOpen_rectIoo (x₁ x₂ y₁ y₂ : ℝ) : IsOpen (rectIoo x₁ x₂ y₁ y₂) :=
  (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1))

/-- Every `rectIcc` is closed in `Plane`. -/
theorem isClosed_rectIcc (x₁ x₂ y₁ y₂ : ℝ) : IsClosed (rectIcc x₁ x₂ y₁ y₂) :=
  (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1))

/-- Every `rectIcc` (and hence every `rectIoo`) is bounded in `Plane`. -/
theorem isBounded_rectIcc (x₁ x₂ y₁ y₂ : ℝ) : Bornology.IsBounded (rectIcc x₁ x₂ y₁ y₂) := by
  let M : ℝ := max (max |x₁| |x₂|) (max |y₁| |y₂|)
  refine (Metric.isBounded_ball (x := (0 : Plane)) (r := 2 * M + 1)).subset fun p hp ↦ ?_
  rw [Metric.mem_ball, dist_zero_right]
  have hx1 : |p 0| ≤ M := by
    rw [abs_le]
    have h := (mem_rectIcc.mp hp).1
    refine ⟨?_, ?_⟩
    · dsimp only [M]
      linarith [h.1, neg_abs_le x₁, le_max_left |x₁| |x₂|,
        le_max_left (max |x₁| |x₂|) (max |y₁| |y₂|)]
    · dsimp only [M]
      linarith [h.2, le_abs_self x₂, le_max_right |x₁| |x₂|,
        le_max_left (max |x₁| |x₂|) (max |y₁| |y₂|)]
  have hy1 : |p 1| ≤ M := by
    rw [abs_le]
    have h := (mem_rectIcc.mp hp).2
    refine ⟨?_, ?_⟩
    · dsimp only [M]
      linarith [h.1, neg_abs_le y₁, le_max_left |y₁| |y₂|,
        le_max_right (max |x₁| |x₂|) (max |y₁| |y₂|)]
    · dsimp only [M]
      linarith [h.2, le_abs_self y₂, le_max_right |y₁| |y₂|,
        le_max_right (max |x₁| |x₂|) (max |y₁| |y₂|)]
  have hM : 0 ≤ M := by positivity
  have h0 : p 0 ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs (p 0)]; exact sq_le_sq' (by linarith [abs_nonneg (p 0)]) hx1
  have h1 : p 1 ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs (p 1)]; exact sq_le_sq' (by linarith [abs_nonneg (p 1)]) hy1
  have hsq : ‖p‖ ^ 2 < (2 * M + 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    nlinarith
  nlinarith [norm_nonneg p]

/-- Boundedness of any open rectangle `rectIoo`. -/
theorem isBounded_rectIoo (x₁ x₂ y₁ y₂ : ℝ) : Bornology.IsBounded (rectIoo x₁ x₂ y₁ y₂) :=
  (isBounded_rectIcc x₁ x₂ y₁ y₂).subset fun _ hp ↦ ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩

/-- Convexity of any open rectangle `rectIoo` in `Plane`. -/
theorem convex_rect_Ioo (x₁ x₂ y₁ y₂ : ℝ) : Convex ℝ (rectIoo x₁ x₂ y₁ y₂) := by
  intro p hp q hq a b ha hb hab
  simp only [mem_rectIoo, Set.mem_Ioo, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
  have hull_lt : ∀ u v lo hi : ℝ, lo < u → u < hi → lo < v → v < hi →
      lo < a * u + b * v ∧ a * u + b * v < hi := by
    intro u v lo hi hu1 hu2 hv1 hv2
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      subst ha0 hb1; exact ⟨by linarith, by linarith⟩
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 : 0 < a * (u - lo) + b * (v - lo) :=
        add_pos_of_pos_of_nonneg (mul_pos hapos (sub_pos.mpr hu1))
          (mul_nonneg hb (sub_nonneg.mpr hv1.le))
      have h2 : 0 < a * (hi - u) + b * (hi - v) :=
        add_pos_of_pos_of_nonneg (mul_pos hapos (sub_pos.mpr hu2))
          (mul_nonneg hb (sub_nonneg.mpr hv2.le))
      refine ⟨?_, ?_⟩
      · have hlo : a * u + b * v - lo = a * (u - lo) + b * (v - lo) := by
          calc a * u + b * v - lo = a * u + b * v - (a + b) * lo := by rw [hab, one_mul]
            _ = a * (u - lo) + b * (v - lo) := by ring
        linarith
      · have hhi : hi - (a * u + b * v) = a * (hi - u) + b * (hi - v) := by
          calc hi - (a * u + b * v) = (a + b) * hi - (a * u + b * v) := by rw [hab, one_mul]
            _ = a * (hi - u) + b * (hi - v) := by ring
        linarith
  exact ⟨hull_lt (p 0) (q 0) x₁ x₂ hp.1.1 hp.1.2 hq.1.1 hq.1.2,
    hull_lt (p 1) (q 1) y₁ y₂ hp.2.1 hp.2.2 hq.2.1 hq.2.2⟩

/-- If `rectIoo x₁ x₂ y₁ y₂ ⊆ Sᶜ` and all four boundary edges lie in `S`, then `rectIoo x₁ x₂ y₁ y₂`
is an exact connected component of `Sᶜ`. -/
theorem connectedComponentIn_compl_rectIoo {S : Set Plane} {x₁ x₂ y₁ y₂ : ℝ}
    (hsub : rectIoo x₁ x₂ y₁ y₂ ⊆ Sᶜ)
    (hbot : ∀ p : Plane, p 0 ∈ Set.Icc x₁ x₂ → p 1 = y₁ → p ∈ S)
    (htop : ∀ p : Plane, p 0 ∈ Set.Icc x₁ x₂ → p 1 = y₂ → p ∈ S)
    (hlft : ∀ p : Plane, p 0 = x₁ → p 1 ∈ Set.Icc y₁ y₂ → p ∈ S)
    (hrgt : ∀ p : Plane, p 0 = x₂ → p 1 ∈ Set.Icc y₁ y₂ → p ∈ S)
    {z : Plane} (hz : z ∈ rectIoo x₁ x₂ y₁ y₂) :
    connectedComponentIn Sᶜ z = rectIoo x₁ x₂ y₁ y₂ := by
  refine connectedComponentIn_compl_eq_of_isOpen (isOpen_rectIoo x₁ x₂ y₁ y₂)
    (convex_rect_Ioo x₁ x₂ y₁ y₂).isPreconnected hsub ?_ hz
  rintro w ⟨hwcl, hwSc⟩
  have hcl : closure (rectIoo x₁ x₂ y₁ y₂) ⊆ rectIcc x₁ x₂ y₁ y₂ :=
    closure_minimal (fun _ hp ↦ ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩)
      (isClosed_rectIcc x₁ x₂ y₁ y₂)
  obtain ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ := hcl hwcl
  rcases eq_or_lt_of_le hx1 with h | hx1'
  · exact absurd (hlft w h.symm ⟨hy1, hy2⟩) hwSc
  · rcases eq_or_lt_of_le hx2 with h | hx2'
    · exact absurd (hrgt w h ⟨hy1, hy2⟩) hwSc
    · rcases eq_or_lt_of_le hy1 with h | hy1'
      · exact absurd (hbot w ⟨hx1, hx2⟩ h.symm) hwSc
      · rcases eq_or_lt_of_le hy2 with h | hy2'
        · exact absurd (htop w ⟨hx1, hx2⟩ h) hwSc
        · exact ⟨⟨hx1', hx2'⟩, ⟨hy1', hy2'⟩⟩

end Papers.arxiv_2601_07846
