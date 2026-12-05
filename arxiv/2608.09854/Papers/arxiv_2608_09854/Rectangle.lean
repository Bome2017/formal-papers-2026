module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Bose, Jean Lou de Carufel, Anil
   Maheshwari, Bobby Miraftab, Michiel Smid, Leonidas Theocharous, "On the Spanning Ratio of the
   Greedy Triangulation for Convex Point Sets", arXiv:2608.09854,
   https://arxiv.org/abs/2608.09854. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09854.ChainBounds

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rigid Motions, Supporting Lines, and the Narrow Rectangle Reduction

Formalizes the rigid-motion and reflection invariance layer together with Observation 4
(`obs:path-in-triangle`) and Lemma 2 (`lem:rectangle`) of `arXiv:2608.09854`:

* `RigidMotion` and `reflectY`: orientation-preserving planar isometries and vertical reflection,
  preserving convex position, segment crossing, greedy edge orders, and `greedyTriangulation`.
* `CCWPolygon.existsUnique_hullPath_subset_triangle` (**Observation 4**, `obs:path-in-triangle`):
  for nonadjacent vertices `u, v`, when the supporting lines `λ_u(H)` and `λ_v(H)` intersect at
  `x`, exactly one of the two hull paths from `u` to `v` lies in `△ x u v`.
* `CCWPolygon.hullPath_le_sqrt290_or_exists_rigidMotion_rect` (**Lemma 2**, `lem:rectangle`):
  either one hull path from `u` to `v` has length at most `√290 * |uv|`, or after a rigid motion
  placing the midpoint of `uv` at the origin, every point of `ch(P)` with `|x| ≤ 3|uv|` satisfies
  `|y| ≤ (12/17)|uv|`.

## Main definitions

* `RigidMotion`, `RigidMotion.apply`, `RigidMotion.inv`, `reflectY`.
* `cross2`, `CCWPolygon.tangentDet`, `CCWPolygon.tangentIntersection`.

## Main results

* `CCWPolygon.existsUnique_hullPath_subset_triangle` (Observation `obs:path-in-triangle`).
* `CCWPolygon.hullPath_le_sqrt290_or_exists_rigidMotion_rect` (Lemma `lem:rectangle`).
-/

public section

namespace Papers.arxiv_2608_09854

open Set

/-! ### Helper lemmas for affine bijections and `Fin.cast` -/

private lemma segmentsCross_of_affine_bij {f g : Point → Point}
    (hfg : ∀ p, f (g p) = p) (hgf : ∀ p, g (f p) = p)
    (hline : ∀ (a b : Point) (t : ℝ),
      f (AffineMap.lineMap a b t) = AffineMap.lineMap (f a) (f b) t)
    (a b c d : Point) :
    SegmentsCross (f a) (f b) (f c) (f d) ↔ SegmentsCross a b c d := by
  have hline_g : ∀ (a b : Point) (t : ℝ),
      g (AffineMap.lineMap a b t) = AffineMap.lineMap (g a) (g b) t := by
    intro a b t
    have h := hline (g a) (g b) t
    rw [hfg a, hfg b] at h
    have hg := congrArg g h
    simpa [hgf] using hg.symm
  simp only [segmentsCross_iff]
  constructor
  · rintro ⟨p, hp1, hp2⟩
    rw [openSegment_eq_image_lineMap] at hp1 hp2
    rcases hp1 with ⟨s, hs, hsp⟩
    rcases hp2 with ⟨t, ht, htp⟩
    refine ⟨g p, ?_, ?_⟩
    · rw [openSegment_eq_image_lineMap]
      refine ⟨s, hs, ?_⟩
      rw [← hsp, hline_g, hgf, hgf]
    · rw [openSegment_eq_image_lineMap]
      refine ⟨t, ht, ?_⟩
      rw [← htp, hline_g, hgf, hgf]
  · rintro ⟨p, hp1, hp2⟩
    rw [openSegment_eq_image_lineMap] at hp1 hp2
    rcases hp1 with ⟨s, hs, hsp⟩
    rcases hp2 with ⟨t, ht, htp⟩
    refine ⟨f p, ?_, ?_⟩
    · rw [openSegment_eq_image_lineMap]
      exact ⟨s, hs, by rw [← hsp, hline]⟩
    · rw [openSegment_eq_image_lineMap]
      exact ⟨t, ht, by rw [← htp, hline]⟩

/-- Casting `Fin n` along an equality preserves `CycOrder`. -/
theorem cycOrder_finCast {n m : ℕ} (h : n = m) {i j k : Fin n} (ho : CycOrder i j k) :
    CycOrder (Fin.cast h i) (Fin.cast h j) (Fin.cast h k) := by
  subst h; exact ho

/-! ### Planar rigid motions -/

/-- An orientation-preserving planar rigid motion: rotation by unit vector `(c, s)` followed by
translation by `t`. -/
@[ext]
structure RigidMotion where
  /-- Cosine component of rotation. -/
  c : ℝ
  /-- Sine component of rotation. -/
  s : ℝ
  /-- Unit-circle constraint `c^2 + s^2 = 1`. -/
  unit : c ^ 2 + s ^ 2 = 1
  /-- Translation vector. -/
  t : Point

/-- Apply a rigid motion `Φ` to a planar point `p`. -/
def RigidMotion.apply (Φ : RigidMotion) (p : Point) : Point :=
  mkPt (Φ.c * p 0 - Φ.s * p 1 + Φ.t 0) (Φ.s * p 0 + Φ.c * p 1 + Φ.t 1)

@[simp] theorem RigidMotion.apply_zero (Φ : RigidMotion) (p : Point) :
    Φ.apply p 0 = Φ.c * p 0 - Φ.s * p 1 + Φ.t 0 := by
  unfold RigidMotion.apply; exact mkPt_zero _ _

@[simp] theorem RigidMotion.apply_one (Φ : RigidMotion) (p : Point) :
    Φ.apply p 1 = Φ.s * p 0 + Φ.c * p 1 + Φ.t 1 := by
  unfold RigidMotion.apply; exact mkPt_one _ _

/-- Inverse rigid motion of `Φ`. -/
def RigidMotion.inv (Φ : RigidMotion) : RigidMotion where
  c := Φ.c
  s := -Φ.s
  unit := by nlinarith [Φ.unit]
  t := mkPt (-(Φ.c * Φ.t 0 + Φ.s * Φ.t 1)) (-(-Φ.s * Φ.t 0 + Φ.c * Φ.t 1))

theorem RigidMotion.inv_apply_apply (Φ : RigidMotion) (p : Point) :
    Φ.inv.apply (Φ.apply p) = p := by
  refine point_ext ?_ ?_
  · simp only [RigidMotion.apply_zero, RigidMotion.apply_one, RigidMotion.inv, mkPt_zero]
    have hu := Φ.unit
    calc Φ.c * (Φ.c * p 0 - Φ.s * p 1 + Φ.t 0) - -Φ.s * (Φ.s * p 0 + Φ.c * p 1 + Φ.t 1) +
          -(Φ.c * Φ.t 0 + Φ.s * Φ.t 1)
        = (Φ.c ^ 2 + Φ.s ^ 2) * p 0 := by ring
      _ = p 0 := by rw [hu, one_mul]
  · simp only [RigidMotion.apply_zero, RigidMotion.apply_one, RigidMotion.inv, mkPt_one]
    have hu := Φ.unit
    calc -Φ.s * (Φ.c * p 0 - Φ.s * p 1 + Φ.t 0) + Φ.c * (Φ.s * p 0 + Φ.c * p 1 + Φ.t 1) +
          -(-Φ.s * Φ.t 0 + Φ.c * Φ.t 1)
        = (Φ.c ^ 2 + Φ.s ^ 2) * p 1 := by ring
      _ = p 1 := by rw [hu, one_mul]

theorem RigidMotion.apply_inv_apply (Φ : RigidMotion) (p : Point) :
    Φ.apply (Φ.inv.apply p) = p := by
  refine point_ext ?_ ?_
  · simp only [RigidMotion.apply_zero, RigidMotion.apply_one, RigidMotion.inv, mkPt_zero, mkPt_one]
    have hu := Φ.unit
    calc Φ.c * (Φ.c * p 0 - -Φ.s * p 1 + -(Φ.c * Φ.t 0 + Φ.s * Φ.t 1)) -
          Φ.s * (-Φ.s * p 0 + Φ.c * p 1 + -(-Φ.s * Φ.t 0 + Φ.c * Φ.t 1)) + Φ.t 0
        = (Φ.c ^ 2 + Φ.s ^ 2) * p 0 + (1 - (Φ.c ^ 2 + Φ.s ^ 2)) * Φ.t 0 := by ring
      _ = p 0 := by rw [hu]; ring
  · simp only [RigidMotion.apply_zero, RigidMotion.apply_one, RigidMotion.inv, mkPt_zero, mkPt_one]
    have hu := Φ.unit
    calc Φ.s * (Φ.c * p 0 - -Φ.s * p 1 + -(Φ.c * Φ.t 0 + Φ.s * Φ.t 1)) +
          Φ.c * (-Φ.s * p 0 + Φ.c * p 1 + -(-Φ.s * Φ.t 0 + Φ.c * Φ.t 1)) + Φ.t 1
        = (Φ.c ^ 2 + Φ.s ^ 2) * p 1 + (1 - (Φ.c ^ 2 + Φ.s ^ 2)) * Φ.t 1 := by ring
      _ = p 1 := by rw [hu]; ring

theorem RigidMotion.apply_injective (Φ : RigidMotion) : Function.Injective Φ.apply :=
  fun a b h ↦ by simpa [Φ.inv_apply_apply] using congrArg Φ.inv.apply h

theorem RigidMotion.dist_apply (Φ : RigidMotion) (p q : Point) :
    dist (Φ.apply p) (Φ.apply q) = dist p q := by
  have hsq : dist (Φ.apply p) (Φ.apply q) ^ 2 = dist p q ^ 2 := by
    rw [dist_sq_eq, dist_sq_eq]
    simp only [RigidMotion.apply_zero, RigidMotion.apply_one]
    have hu := Φ.unit
    calc (Φ.c * p 0 - Φ.s * p 1 + Φ.t 0 - (Φ.c * q 0 - Φ.s * q 1 + Φ.t 0)) ^ 2 +
          (Φ.s * p 0 + Φ.c * p 1 + Φ.t 1 - (Φ.s * q 0 + Φ.c * q 1 + Φ.t 1)) ^ 2
        = (Φ.c ^ 2 + Φ.s ^ 2) * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by ring
      _ = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by rw [hu, one_mul]
  nlinarith [dist_nonneg (x := Φ.apply p) (y := Φ.apply q), dist_nonneg (x := p) (y := q)]

theorem RigidMotion.orient_apply (Φ : RigidMotion) (a b c : Point) :
    orient (Φ.apply a) (Φ.apply b) (Φ.apply c) = orient a b c := by
  simp only [orient_eq, RigidMotion.apply_zero, RigidMotion.apply_one]
  have hu := Φ.unit
  calc (Φ.c * b 0 - Φ.s * b 1 + Φ.t 0 - (Φ.c * a 0 - Φ.s * a 1 + Φ.t 0)) *
        (Φ.s * c 0 + Φ.c * c 1 + Φ.t 1 - (Φ.s * a 0 + Φ.c * a 1 + Φ.t 1)) -
      (Φ.s * b 0 + Φ.c * b 1 + Φ.t 1 - (Φ.s * a 0 + Φ.c * a 1 + Φ.t 1)) *
        (Φ.c * c 0 - Φ.s * c 1 + Φ.t 0 - (Φ.c * a 0 - Φ.s * a 1 + Φ.t 0))
      = (Φ.c ^ 2 + Φ.s ^ 2) *
          ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) := by ring
    _ = (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := by rw [hu, one_mul]

theorem RigidMotion.apply_lineMap (Φ : RigidMotion) (a b : Point) (t : ℝ) :
    Φ.apply (AffineMap.lineMap a b t) = AffineMap.lineMap (Φ.apply a) (Φ.apply b) t := by
  refine point_ext ?_ ?_
  · simp only [AffineMap.lineMap_apply_module, RigidMotion.apply_zero, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]; ring
  · simp only [AffineMap.lineMap_apply_module, RigidMotion.apply_one, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]; ring

theorem RigidMotion.segmentsCross_apply (Φ : RigidMotion) (a b c d : Point) :
    SegmentsCross (Φ.apply a) (Φ.apply b) (Φ.apply c) (Φ.apply d) ↔ SegmentsCross a b c d :=
  segmentsCross_of_affine_bij Φ.apply_inv_apply Φ.inv_apply_apply Φ.apply_lineMap a b c d

private def RigidMotion.toLinearMap (Φ : RigidMotion) : Point →ₗ[ℝ] Point where
  toFun p := mkPt (Φ.c * p 0 - Φ.s * p 1) (Φ.s * p 0 + Φ.c * p 1)
  map_add' p q := by
    refine point_ext ?_ ?_
    · simp only [mkPt_zero, PiLp.add_apply]; ring
    · simp only [mkPt_one, PiLp.add_apply]; ring
  map_smul' r p := by
    refine point_ext ?_ ?_
    · simp only [mkPt_zero, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
    · simp only [mkPt_one, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private noncomputable def RigidMotion.toAffineMap (Φ : RigidMotion) : Point →ᵃ[ℝ] Point :=
  Φ.toLinearMap.toAffineMap + AffineMap.const ℝ Point Φ.t

private lemma RigidMotion.toAffineMap_apply (Φ : RigidMotion) (p : Point) :
    Φ.toAffineMap p = Φ.apply p := by
  refine point_ext ?_ ?_
  · simp [RigidMotion.toAffineMap, RigidMotion.toLinearMap]
  · simp [RigidMotion.toAffineMap, RigidMotion.toLinearMap]

theorem RigidMotion.image_convexHull (Φ : RigidMotion) (S : Set Point) :
    Φ.apply '' convexHull ℝ S = convexHull ℝ (Φ.apply '' S) := by
  have heq : Φ.apply = Φ.toAffineMap := funext (fun p ↦ (Φ.toAffineMap_apply p).symm)
  rw [heq]
  exact Φ.toAffineMap.image_convexHull S

theorem RigidMotion.isInConvexPosition_image (Φ : RigidMotion) {P : Finset Point}
    (hP : EuclideanGeometry.IsInConvexPosition P) :
    EuclideanGeometry.IsInConvexPosition (P.image Φ.apply) := by
  classical
  rw [EuclideanGeometry.isInConvexPosition_iff]
  intro y hy hmem
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  rw [Finset.coe_image] at hmem
  have hsdiff : Φ.apply '' (P : Set Point) \ {Φ.apply x} =
      Φ.apply '' ((P : Set Point) \ {x}) := by
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hne⟩
      exact ⟨w, ⟨hw, fun hwx ↦ hne (congrArg Φ.apply hwx)⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hne⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, fun h ↦ hne (Φ.apply_injective h)⟩
  rw [hsdiff, ← Φ.image_convexHull] at hmem
  obtain ⟨w, hw, hwx⟩ := hmem
  have hweq : w = x := Φ.apply_injective hwx
  rw [hweq] at hw
  exact EuclideanGeometry.isInConvexPosition_iff.mp hP x hx hw

/-- Map a `CCWPolygon P` along an orientation-preserving rigid motion `Φ`. -/
noncomputable def CCWPolygon.mapRigidMotion {P : Finset Point} (C : CCWPolygon P)
    (Φ : RigidMotion) : CCWPolygon (P.image Φ.apply) := by
  classical
  have hcard : (P.image Φ.apply).card = P.card :=
    Finset.card_image_of_injective P Φ.apply_injective
  refine
    { three_le := by rw [hcard]; exact C.three_le
      equiv := (finCongr hcard).trans
        (C.equiv.trans
          { toFun := fun x ↦ ⟨Φ.apply x.1, Finset.mem_image_of_mem Φ.apply x.2⟩
            invFun := fun y ↦
              ⟨Φ.inv.apply y.1, by
                obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp y.2
                rw [← hzy, Φ.inv_apply_apply]; exact hz⟩
            left_inv := fun x ↦ Subtype.ext (Φ.inv_apply_apply x.1)
            right_inv := fun y ↦ Subtype.ext (Φ.apply_inv_apply y.1) })
      orient_pos := ?_ }
  intro i j k hord
  have hord' : CycOrder (Fin.cast hcard i) (Fin.cast hcard j) (Fin.cast hcard k) :=
    cycOrder_finCast hcard hord
  have hpos := C.orient_pos_pt hord'
  simp only [Equiv.trans_apply, finCongr_apply, Equiv.coe_fn_mk, Φ.orient_apply]
  simpa only [CCWPolygon.pt_eq] using hpos

theorem CCWPolygon.mapRigidMotion_pt {P : Finset Point} (C : CCWPolygon P) (Φ : RigidMotion)
    (i : Fin (P.image Φ.apply).card) :
    (C.mapRigidMotion Φ).pt i =
      Φ.apply (C.pt (Fin.cast (Finset.card_image_of_injective P Φ.apply_injective) i)) := by
  classical
  rw [CCWPolygon.pt_eq, CCWPolygon.pt_eq]
  simp [CCWPolygon.mapRigidMotion]

/-! ### Vertical reflection `reflectY` -/

/-- Vertical reflection across the `x`-axis: `(x, y) ↦ (x, -y)`. -/
def reflectY (p : Point) : Point := mkPt (p 0) (-p 1)

@[simp] theorem reflectY_zero (p : Point) : reflectY p 0 = p 0 := by
  unfold reflectY; exact mkPt_zero _ _

@[simp] theorem reflectY_one (p : Point) : reflectY p 1 = -p 1 := by
  unfold reflectY; exact mkPt_one _ _

theorem reflectY_involutive : Function.Involutive reflectY := fun p ↦ by
  refine point_ext ?_ ?_ <;> simp

theorem reflectY_injective : Function.Injective reflectY := reflectY_involutive.injective

theorem dist_reflectY (p q : Point) : dist (reflectY p) (reflectY q) = dist p q := by
  have hsq : dist (reflectY p) (reflectY q) ^ 2 = dist p q ^ 2 := by
    rw [dist_sq_eq, dist_sq_eq]; simp only [reflectY_zero, reflectY_one]; ring
  nlinarith [dist_nonneg (x := reflectY p) (y := reflectY q), dist_nonneg (x := p) (y := q)]

theorem orient_reflectY (a b c : Point) :
    orient (reflectY a) (reflectY b) (reflectY c) = -orient a b c := by
  simp only [orient_eq, reflectY_zero, reflectY_one]; ring

theorem reflectY_lineMap (a b : Point) (t : ℝ) :
    reflectY (AffineMap.lineMap a b t) = AffineMap.lineMap (reflectY a) (reflectY b) t := by
  refine point_ext ?_ ?_
  · simp only [AffineMap.lineMap_apply_module, reflectY_zero, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
  · simp only [AffineMap.lineMap_apply_module, reflectY_one, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]; ring

theorem segmentsCross_reflectY (a b c d : Point) :
    SegmentsCross (reflectY a) (reflectY b) (reflectY c) (reflectY d) ↔ SegmentsCross a b c d :=
  segmentsCross_of_affine_bij reflectY_involutive reflectY_involutive reflectY_lineMap a b c d

private def reflectYLinearMap : Point →ₗ[ℝ] Point where
  toFun := reflectY
  map_add' p q := by refine point_ext ?_ ?_ <;> simp [add_comm]
  map_smul' r p := by refine point_ext ?_ ?_ <;> simp

theorem image_convexHull_reflectY (S : Set Point) :
    reflectY '' convexHull ℝ S = convexHull ℝ (reflectY '' S) :=
  reflectYLinearMap.image_convexHull S

theorem isInConvexPosition_reflectY {P : Finset Point}
    (hP : EuclideanGeometry.IsInConvexPosition P) :
    EuclideanGeometry.IsInConvexPosition (P.image reflectY) := by
  classical
  rw [EuclideanGeometry.isInConvexPosition_iff]
  intro y hy hmem
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  rw [Finset.coe_image] at hmem
  have hsdiff : reflectY '' (P : Set Point) \ {reflectY x} =
      reflectY '' ((P : Set Point) \ {x}) := by
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hne⟩
      exact ⟨w, ⟨hw, fun hwx ↦ hne (congrArg reflectY hwx)⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hne⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, fun h ↦ hne (reflectY_injective h)⟩
  rw [hsdiff, ← image_convexHull_reflectY] at hmem
  obtain ⟨w, hw, hwx⟩ := hmem
  have hweq : w = x := reflectY_injective hwx
  rw [hweq] at hw
  exact EuclideanGeometry.isInConvexPosition_iff.mp hP x hx hw

/-- Reversing indices in `Fin n` reverses strict cyclic order. -/
theorem cycOrder_rev {n : ℕ} {i j k : Fin n} (h : CycOrder i j k) :
    CycOrder (Fin.rev i) (Fin.rev k) (Fin.rev j) := by
  rcases h.lt_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (CycOrder.of_lt (Fin.rev_lt_rev.mpr h2) (Fin.rev_lt_rev.mpr h1)).cycle.cycle
  · exact CycOrder.of_lt (Fin.rev_lt_rev.mpr h2) (Fin.rev_lt_rev.mpr h1)
  · exact (CycOrder.of_lt (Fin.rev_lt_rev.mpr h2) (Fin.rev_lt_rev.mpr h1)).cycle

/-- Map a `CCWPolygon P` under vertical reflection `reflectY` (reversing the cyclic order so the
reflected polygon remains counterclockwise). -/
noncomputable def CCWPolygon.mapReflectY {P : Finset Point} (C : CCWPolygon P) :
    CCWPolygon (P.image reflectY) := by
  classical
  have hcard : (P.image reflectY).card = P.card :=
    Finset.card_image_of_injective P reflectY_injective
  refine
    { three_le := by rw [hcard]; exact C.three_le
      equiv := (finCongr hcard).trans
        (Fin.revPerm.trans
          (C.equiv.trans
            { toFun := fun x ↦ ⟨reflectY x.1, Finset.mem_image_of_mem reflectY x.2⟩
              invFun := fun y ↦
                ⟨reflectY y.1, by
                  obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp y.2
                  rw [← hzy, reflectY_involutive]; exact hz⟩
              left_inv := fun x ↦ Subtype.ext (reflectY_involutive x.1)
              right_inv := fun y ↦ Subtype.ext (reflectY_involutive y.1) }))
      orient_pos := ?_ }
  intro i j k hord
  have hord' : CycOrder (Fin.cast hcard i) (Fin.cast hcard j) (Fin.cast hcard k) :=
    cycOrder_finCast hcard hord
  have hpos := C.orient_pos_pt (cycOrder_rev hord')
  simp only [Equiv.trans_apply, finCongr_apply, Fin.revPerm_apply, Equiv.coe_fn_mk,
    orient_reflectY]
  rw [CCWPolygon.pt_eq, CCWPolygon.pt_eq, CCWPolygon.pt_eq, orient_swap_bc] at hpos
  linarith

theorem CCWPolygon.mapReflectY_pt {P : Finset Point} (C : CCWPolygon P)
    (i : Fin (P.image reflectY).card) :
    (C.mapReflectY).pt i =
      reflectY
        (C.pt (Fin.rev (Fin.cast (Finset.card_image_of_injective P reflectY_injective) i))) := by
  classical
  rw [CCWPolygon.pt_eq, CCWPolygon.pt_eq]
  simp [CCWPolygon.mapReflectY]

/-! ### Supporting lines and Observation 4 (`obs:path-in-triangle`) -/

/-- Two-dimensional determinant / cross product `a₀ b₁ - a₁ b₀`. -/
def cross2 (a b : Point) : ℝ := a 0 * b 1 - a 1 * b 0

theorem cross2_eq (a b : Point) : cross2 a b = a 0 * b 1 - a 1 * b 0 := by rfl

/-- Direction determinant between the first edge `u → u₁` and last edge `v₁ → v` of
`C.ccwHullPath i j`. It vanishes iff the supporting lines `λ_u(H)` and `λ_v(H)` are parallel. -/
def CCWPolygon.tangentDet {P : Finset Point} (C : CCWPolygon P) (i j : Fin P.card) : ℝ :=
  cross2 (C.pt (cycNext i) - C.pt i) (C.pt j - C.pt (cycPrev j))

theorem CCWPolygon.tangentDet_eq {P : Finset Point} (C : CCWPolygon P) (i j : Fin P.card) :
    C.tangentDet i j = cross2 (C.pt (cycNext i) - C.pt i) (C.pt j - C.pt (cycPrev j)) := by rfl

/-- Intersection point `x(H) = λ_u(H) ∩ λ_v(H)` for the CCW hull path `H = C.ccwHullPath i j`
(meaningful when `C.tangentDet i j ≠ 0`). -/
noncomputable def CCWPolygon.tangentIntersection {P : Finset Point} (C : CCWPolygon P)
    (i j : Fin P.card) : Point :=
  let u := C.pt i
  let u₁ := C.pt (cycNext i)
  let v₁ := C.pt (cycPrev j)
  let v := C.pt j
  u + (orient v₁ v u / C.tangentDet i j) • (u₁ - u)

theorem CCWPolygon.tangentIntersection_eq {P : Finset Point} (C : CCWPolygon P)
    (i j : Fin P.card) :
    C.tangentIntersection i j =
      C.pt i + (orient (C.pt (cycPrev j)) (C.pt j) (C.pt i) / C.tangentDet i j) •
        (C.pt (cycNext i) - C.pt i) := by rfl

/-- `C.tangentIntersection i j` also lies on the supporting line `λ_v(H)` through `v` and `v₁`. -/
theorem CCWPolygon.tangentIntersection_eq_right {P : Finset Point} (C : CCWPolygon P)
    {i j : Fin P.card} (hD : C.tangentDet i j ≠ 0) :
    C.tangentIntersection i j =
      C.pt j + (orient (C.pt i) (C.pt (cycNext i)) (C.pt j) / C.tangentDet i j) •
        (C.pt (cycPrev j) - C.pt j) := by
  rw [C.tangentIntersection_eq]
  have hDeq : C.tangentDet i j =
      ((C.pt (cycNext i)) 0 - (C.pt i) 0) * ((C.pt j) 1 - (C.pt (cycPrev j)) 1) -
      ((C.pt (cycNext i)) 1 - (C.pt i) 1) * ((C.pt j) 0 - (C.pt (cycPrev j)) 0) := by
    rw [C.tangentDet_eq, cross2_eq]; simp
  refine point_ext ?_ ?_
  · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp [hD]
    simp only [orient_eq, hDeq]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp [hD]
    simp only [orient_eq, hDeq]; ring

private lemma orient_hullEdge_nonneg_convexHull {P : Finset Point} (C : CCWPolygon P)
    (i : Fin P.card) {z : Point} (hz : z ∈ convexHull ℝ (P : Set Point)) :
    0 ≤ orient (C.pt i) (C.pt (cycNext i)) z := by
  have hconv : Convex ℝ {p : Point | 0 ≤ orient (C.pt i) (C.pt (cycNext i)) p} := by
    intro a ha b hb r s hr hs hrs
    change 0 ≤ orient (C.pt i) (C.pt (cycNext i)) (r • a + s • b)
    rw [orient_convex_combo_right _ _ a b hrs]
    exact add_nonneg (mul_nonneg hr ha) (mul_nonneg hs hb)
  have hsub : (P : Set Point) ⊆ {p : Point | 0 ≤ orient (C.pt i) (C.pt (cycNext i)) p} := by
    intro p hp
    have hpeq : C.pt (C.idx p hp) = p := C.pt_idx hp
    rw [← hpeq]
    exact C.orient_hullEdge_nonneg i (C.idx p hp)
  exact convexHull_min hsub hconv hz

private lemma cycOrder_cycPrev_self_of_nonadj {n : ℕ} (hn : 2 ≤ n) {i j : Fin n}
    (hji : j ≠ i) (hjn : j ≠ cycNext i) : CycOrder (cycPrev j) j i := by
  have hprev_ne_i : i ≠ cycPrev j := fun h ↦ by
    have : j = cycNext i := by rw [h, cycNext_cycPrev]
    exact hjn this
  have h1 := cycOrder_cycNext_of_ne hn (i := cycPrev j) (k := i) hprev_ne_i
    (by rw [cycNext_cycPrev]; exact Ne.symm hji)
  rwa [cycNext_cycPrev] at h1

/-- **Observation 4 (`obs:path-in-triangle`)**: For nonadjacent vertices `u = C.pt i` and
`v = C.pt j`, if the supporting lines `λ_u(H)` and `λ_v(H)` for `H = C.ccwHullPath i j`
intersect (`C.tangentDet i j ≠ 0`) at `x = C.tangentIntersection i j`, then exactly one of the
two hull paths from `u` to `v` is contained in `convexHull ℝ {x, u, v}`. -/
theorem CCWPolygon.existsUnique_hullPath_subset_triangle {P : Finset Point} (C : CCWPolygon P)
    {i j : Fin P.card} (hji : j ≠ i) (hjn : j ≠ cycNext i) (hjp : j ≠ cycPrev i)
    (hD : C.tangentDet i j ≠ 0) :
    let x := C.tangentIntersection i j
    ((∀ z ∈ C.ccwHullPath i j, z ∈ convexHull ℝ ({x, C.pt i, C.pt j} : Set Point)) ∧
      ¬ (∀ z ∈ C.cwHullPath i j, z ∈ convexHull ℝ ({x, C.pt i, C.pt j} : Set Point))) ∨
    ((∀ z ∈ C.cwHullPath i j, z ∈ convexHull ℝ ({x, C.pt i, C.pt j} : Set Point)) ∧
      ¬ (∀ z ∈ C.ccwHullPath i j, z ∈ convexHull ℝ ({x, C.pt i, C.pt j} : Set Point))) := by
  have h3 := C.three_le
  set u := C.pt i
  set u₁ := C.pt (cycNext i)
  set v₁ := C.pt (cycPrev j)
  set v := C.pt j
  set D := C.tangentDet i j
  set x := C.tangentIntersection i j
  have hord_n : CycOrder i (cycNext i) j := cycOrder_cycNext_of_ne (by omega) hji hjn
  have hord_p : CycOrder (cycPrev j) j i := cycOrder_cycPrev_self_of_nonadj (by omega) hji hjn
  have ho_u : 0 < orient u u₁ v := C.orient_pos_pt hord_n
  have ho_v : 0 < orient v₁ v u := C.orient_pos_pt hord_p
  set s := orient v₁ v u / D
  set t := orient u u₁ v / D
  have hx_left : x = u + s • (u₁ - u) := C.tangentIntersection_eq i j
  have hx_right : x = v + t • (v₁ - v) := C.tangentIntersection_eq_right hD
  have hor_ux : ∀ z : Point, orient u x z = s * orient u u₁ z := fun z ↦ by
    rw [hx_left]; simp only [orient_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]; ring
  have hor_xv : ∀ z : Point, orient x v z = t * orient v₁ v z := fun z ↦ by
    rw [hx_right]; simp only [orient_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]; ring
  have hset1 : ({x, u, v} : Set Point) = {u, x, v} := by ext z; simp [or_comm, or_left_comm]
  have hset2 : ({x, u, v} : Set Point) = {u, v, x} := by ext z; simp [or_comm, or_left_comm]
  rcases lt_or_gt_of_ne hD with hDneg | hDpos
  · right
    have hs_neg : s < 0 := div_neg_of_pos_of_neg ho_v hDneg
    have ht_neg : t < 0 := div_neg_of_pos_of_neg ho_u hDneg
    have htri_pos : 0 < orient u v x := by
      rw [orient_swap_bc, hor_ux v]; nlinarith
    constructor
    · intro z hz
      rw [C.cwHullPath_eq, List.mem_reverse, C.mem_ccwHullPath_iff] at hz
      obtain ⟨k, hk, rfl⟩ := hz
      rw [hset2, mem_convexHull_triple_iff_orient htri_pos]
      refine ⟨?_, ?_, ?_⟩
      · rcases hk with rfl | rfl | hord
        · simp [v]
        · simp [u]
        · exact (C.orient_pos_pt hord.cycle.cycle).le
      · rw [orient_swap_ab, hor_xv]
        have hv1 := C.orient_hullEdge_nonneg (cycPrev j) k
        rw [cycNext_cycPrev] at hv1
        nlinarith
      · rw [orient_swap_ab, hor_ux]
        have hu1 := C.orient_hullEdge_nonneg i k
        nlinarith
    · intro hall
      have hu1_mem : u₁ ∈ C.ccwHullPath i j :=
        (C.mem_ccwHullPath_iff i j).mpr ⟨cycNext i, Or.inr (Or.inr hord_n), rfl⟩
      have hin := hall u₁ hu1_mem
      rw [hset2, mem_convexHull_triple_iff_orient htri_pos] at hin
      have hneg : orient u v u₁ < 0 := by rw [orient_swap_bc]; linarith
      linarith [hin.1]
  · left
    have hs_pos : 0 < s := div_pos ho_v hDpos
    have ht_pos : 0 < t := div_pos ho_u hDpos
    have htri_pos : 0 < orient u x v := by rw [hor_ux v]; exact mul_pos hs_pos ho_u
    constructor
    · intro z hz
      rw [C.mem_ccwHullPath_iff] at hz
      obtain ⟨k, hk, rfl⟩ := hz
      rw [hset1, mem_convexHull_triple_iff_orient htri_pos]
      refine ⟨?_, ?_, ?_⟩
      · rw [hor_ux]; exact mul_nonneg hs_pos.le (C.orient_hullEdge_nonneg i k)
      · rw [hor_xv]
        have hv1 := C.orient_hullEdge_nonneg (cycPrev j) k
        rw [cycNext_cycPrev] at hv1
        exact mul_nonneg ht_pos.le hv1
      · rcases hk with rfl | rfl | hord
        · simp [u]
        · simp [v]
        · exact (C.orient_pos_pt hord.cycle.cycle).le
    · intro hall
      have hord_pi : CycOrder j (cycPrev i) i := by
        have h1 := cycOrder_cycNext_of_ne (by omega) (i := cycPrev i) (k := j) hjp
          (by rw [cycNext_cycPrev]; exact hji)
        rw [cycNext_cycPrev] at h1
        exact h1.cycle.cycle
      have hpi_mem : C.pt (cycPrev i) ∈ C.cwHullPath i j := by
        rw [C.cwHullPath_eq, List.mem_reverse, C.mem_ccwHullPath_iff]
        exact ⟨cycPrev i, Or.inr (Or.inr hord_pi), rfl⟩
      have hin := hall (C.pt (cycPrev i)) hpi_mem
      rw [hset1, mem_convexHull_triple_iff_orient htri_pos] at hin
      have hpos : 0 < orient v (C.pt (cycPrev i)) u := C.orient_pos_pt hord_pi
      rw [orient_swap_bc] at hpos
      linarith [hin.2.2]

/-! ### Lemma 2 (`lem:rectangle`) -/

private lemma one_div_sin_arctan_one_div_seventeen :
    1 / Real.sin (Real.arctan (1 / 17 : ℝ)) = Real.sqrt 290 := by
  rw [Real.sin_arctan]
  have h1 : (1 : ℝ) + (1 / 17 : ℝ) ^ 2 = 290 / 289 := by norm_num
  rw [h1, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 290)]
  have h17 : Real.sqrt 289 = 17 := by
    rw [show (289 : ℝ) = 17 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h17]
  field_simp

/-- Construct a rigid motion mapping midpoint `m` to `0` and unit vector `d` to `(1, 0)`. -/
private def frameAt (m d : Point) (hd : d 0 ^ 2 + d 1 ^ 2 = 1) : RigidMotion where
  c := d 0
  s := -d 1
  unit := by nlinarith
  t := mkPt (-(d 0 * m 0 + d 1 * m 1)) (-(-d 1 * m 0 + d 0 * m 1))

private lemma frameAt_apply_zero (m d : Point) (hd : d 0 ^ 2 + d 1 ^ 2 = 1) (p : Point) :
    (frameAt m d hd).apply p 0 = d 0 * (p 0 - m 0) + d 1 * (p 1 - m 1) := by
  simp only [frameAt, RigidMotion.apply_zero, mkPt_zero]; ring

private lemma frameAt_apply_one (m d : Point) (hd : d 0 ^ 2 + d 1 ^ 2 = 1) (p : Point) :
    (frameAt m d hd).apply p 1 = -d 1 * (p 0 - m 0) + d 0 * (p 1 - m 1) := by
  simp only [frameAt, RigidMotion.apply_one, mkPt_one]; ring

private lemma frameAt_midpoint_zero (u v d : Point) (hd : d 0 ^ 2 + d 1 ^ 2 = 1) :
    (frameAt ((1 / 2 : ℝ) • (u + v)) d hd).apply u +
      (frameAt ((1 / 2 : ℝ) • (u + v)) d hd).apply v = 0 := by
  refine point_ext ?_ ?_
  · simp only [PiLp.add_apply, PiLp.zero_apply, frameAt_apply_zero, PiLp.smul_apply, smul_eq_mul]
    ring
  · simp only [PiLp.add_apply, PiLp.zero_apply, frameAt_apply_one, PiLp.smul_apply, smul_eq_mul]
    ring

/-- Construct the unit angle-bisector direction `d` for a small wedge `∠ u x v < 2 arctan(1/17)`. -/
private lemma exists_wedge_bisector (u v x : Point)
    (hor_ne : orient u x v ≠ 0)
    (hφ : EuclideanGeometry.angle u x v < 2 * Real.arctan (1 / 17 : ℝ)) :
    ∃ (d : Point), d 0 ^ 2 + d 1 ^ 2 = 1 ∧ ∃ (ch sh : ℝ),
      0 < ch ∧ 0 < sh ∧ sh / ch < 1 / 17 ∧
      0 < ‖u - x‖ ∧ 0 < ‖v - x‖ ∧
      d 0 * (u 0 - x 0) + d 1 * (u 1 - x 1) = ‖u - x‖ * ch ∧
      d 0 * (v 0 - x 0) + d 1 * (v 1 - x 1) = ‖v - x‖ * ch ∧
      ((0 < orient u x v ∧
          -d 1 * (u 0 - x 0) + d 0 * (u 1 - x 1) = ‖u - x‖ * sh ∧
          -d 1 * (v 0 - x 0) + d 0 * (v 1 - x 1) = -(‖v - x‖ * sh)) ∨
        (orient u x v < 0 ∧
          -d 1 * (u 0 - x 0) + d 0 * (u 1 - x 1) = -(‖u - x‖ * sh) ∧
          -d 1 * (v 0 - x 0) + d 0 * (v 1 - x 1) = ‖v - x‖ * sh)) := by
  set φ := EuclideanGeometry.angle u x v
  have hux_ne : u - x ≠ 0 := fun h ↦ hor_ne (by rw [sub_eq_zero.mp h]; simp)
  have hvx_ne : v - x ≠ 0 := fun h ↦ hor_ne (by rw [sub_eq_zero.mp h]; simp)
  have hnu_pos : 0 < ‖u - x‖ := norm_pos_iff.mpr hux_ne
  have hnv_pos : 0 < ‖v - x‖ := norm_pos_iff.mpr hvx_ne
  let e₁ : Point := ‖u - x‖⁻¹ • (u - x)
  let e₂ : Point := ‖v - x‖⁻¹ • (v - x)
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnu_pos),
      inv_mul_cancel₀ hnu_pos.ne']
  have he₂_norm : ‖e₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv_pos),
      inv_mul_cancel₀ hnv_pos.ne']
  have he₁_sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    have h := dist_sq_eq e₁ 0
    simp only [dist_zero_right, he₁_norm, one_pow, PiLp.zero_apply, sub_zero] at h; linarith
  have he₂_sq : e₂ 0 ^ 2 + e₂ 1 ^ 2 = 1 := by
    have h := dist_sq_eq e₂ 0
    simp only [dist_zero_right, he₂_norm, one_pow, PiLp.zero_apply, sub_zero] at h; linarith
  have hφ_eq : φ = InnerProductGeometry.angle e₁ e₂ := by
    change EuclideanGeometry.angle u x v = InnerProductGeometry.angle e₁ e₂
    simp only [EuclideanGeometry.angle, vsub_eq_sub, e₁, e₂]
    rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr hnu_pos),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr hnv_pos)]
  have hcos_eq : e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1 = Real.cos φ := by
    rw [hφ_eq, InnerProductGeometry.cos_angle, he₁_norm, he₂_norm, mul_one, div_one,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, mul_comm]
  have hcross_e : cross2 e₁ e₂ = -((‖u - x‖⁻¹ * ‖v - x‖⁻¹) * orient u x v) := by
    simp only [cross2_eq, orient_eq, e₁, e₂, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  have hcross_ne : cross2 e₁ e₂ ≠ 0 := by
    rw [hcross_e]; exact neg_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero (inv_ne_zero hnu_pos.ne') (inv_ne_zero hnv_pos.ne')) hor_ne)
  have hcos_sq_lt : Real.cos φ ^ 2 < 1 := by
    have hlag : (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1) ^ 2 + cross2 e₁ e₂ ^ 2 = 1 := by
      rw [cross2_eq]
      calc (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1) ^ 2 + (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) ^ 2
          = (e₁ 0 ^ 2 + e₁ 1 ^ 2) * (e₂ 0 ^ 2 + e₂ 1 ^ 2) := by ring
        _ = 1 := by rw [he₁_sq, he₂_sq, mul_one]
    rw [← hcos_eq]; nlinarith [sq_pos_of_ne_zero hcross_ne]
  have hφ_pos : 0 < φ := by
    refine lt_of_le_of_ne (EuclideanGeometry.angle_nonneg u x v) fun h0 ↦ ?_
    rw [← h0, Real.cos_zero] at hcos_sq_lt; norm_num at hcos_sq_lt
  have hφ_half_lt : φ / 2 < Real.arctan (1 / 17 : ℝ) := by linarith
  have hφ_half_lt_pi2 : φ / 2 < Real.pi / 2 := lt_trans hφ_half_lt (Real.arctan_lt_pi_div_two _)
  have hcos_half_pos : 0 < Real.cos (φ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ_half_lt_pi2⟩
  have hsin_half_pos : 0 < Real.sin (φ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcos_dbl : 1 + Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 := by
    have h := Real.cos_two_mul (φ / 2)
    rw [show 2 * (φ / 2) = φ by ring] at h; linarith
  let d : Point := (2 * Real.cos (φ / 2))⁻¹ • (e₁ + e₂)
  have hcne : 2 * Real.cos (φ / 2) ≠ 0 := by linarith
  have hd_unit : d 0 ^ 2 + d 1 ^ 2 = 1 := by
    simp only [d, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    field_simp [hcne]
    calc (e₁ 0 + e₂ 0) ^ 2 + (e₁ 1 + e₂ 1) ^ 2
        = (e₁ 0 ^ 2 + e₁ 1 ^ 2) + (e₂ 0 ^ 2 + e₂ 1 ^ 2) +
            2 * (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1) := by ring
      _ = 2 + 2 * Real.cos φ := by rw [he₁_sq, he₂_sq, hcos_eq]; ring
      _ = 2 ^ 2 * Real.cos (φ / 2) ^ 2 := by nlinarith [hcos_dbl]
  have hdot_d_e1 : d 0 * e₁ 0 + d 1 * e₁ 1 = Real.cos (φ / 2) := by
    simp only [d, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    field_simp [hcne]
    calc e₁ 0 * (e₁ 0 + e₂ 0) + e₁ 1 * (e₁ 1 + e₂ 1)
        = (e₁ 0 ^ 2 + e₁ 1 ^ 2) + (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1) := by ring
      _ = 1 + Real.cos φ := by rw [he₁_sq, hcos_eq]
      _ = 2 * Real.cos (φ / 2) ^ 2 := hcos_dbl
  have hdot_d_e2 : d 0 * e₂ 0 + d 1 * e₂ 1 = Real.cos (φ / 2) := by
    simp only [d, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    field_simp [hcne]
    calc e₂ 0 * (e₁ 0 + e₂ 0) + e₂ 1 * (e₁ 1 + e₂ 1)
        = (e₂ 0 ^ 2 + e₂ 1 ^ 2) + (e₁ 0 * e₂ 0 + e₁ 1 * e₂ 1) := by ring
      _ = 1 + Real.cos φ := by rw [he₂_sq, hcos_eq]
      _ = 2 * Real.cos (φ / 2) ^ 2 := hcos_dbl
  have hcross_d_e1_sq : cross2 d e₁ ^ 2 = Real.sin (φ / 2) ^ 2 := by
    have h1 : (d 0 * e₁ 0 + d 1 * e₁ 1) ^ 2 + cross2 d e₁ ^ 2 =
        (d 0 ^ 2 + d 1 ^ 2) * (e₁ 0 ^ 2 + e₁ 1 ^ 2) := by rw [cross2_eq]; ring
    rw [hdot_d_e1, hd_unit, he₁_sq, mul_one] at h1
    linarith [Real.sin_sq_add_cos_sq (φ / 2)]
  have hcross_d_e1_eq : cross2 d e₁ = -(2 * Real.cos (φ / 2))⁻¹ * cross2 e₁ e₂ := by
    simp only [cross2_eq, d, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
  have hcross_d_e2_eq : cross2 d e₂ = -cross2 d e₁ := by
    simp only [cross2_eq, d, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
  have htan_lt : Real.sin (φ / 2) / Real.cos (φ / 2) < 1 / 17 := by
    rw [← Real.tan_eq_sin_div_cos, ← Real.tan_arctan (1 / 17 : ℝ)]
    exact Real.strictMonoOn_tan
      ⟨by linarith [Real.pi_pos], hφ_half_lt_pi2⟩
      ⟨by linarith [Real.pi_pos, Real.arctan_pos.mpr (by norm_num : (0 : ℝ) < 1 / 17)],
        Real.arctan_lt_pi_div_two _⟩ hφ_half_lt
  have he1_scale : u 0 - x 0 = ‖u - x‖ * e₁ 0 ∧ u 1 - x 1 = ‖u - x‖ * e₁ 1 := by
    constructor <;>
    · simp only [e₁, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; field_simp [hnu_pos.ne']
  have he2_scale : v 0 - x 0 = ‖v - x‖ * e₂ 0 ∧ v 1 - x 1 = ‖v - x‖ * e₂ 1 := by
    constructor <;>
    · simp only [e₂, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; field_simp [hnv_pos.ne']
  have hdu : d 0 * (u 0 - x 0) + d 1 * (u 1 - x 1) = ‖u - x‖ * Real.cos (φ / 2) := by
    rw [he1_scale.1, he1_scale.2, ← hdot_d_e1]; ring
  have hdv : d 0 * (v 0 - x 0) + d 1 * (v 1 - x 1) = ‖v - x‖ * Real.cos (φ / 2) := by
    rw [he2_scale.1, he2_scale.2, ← hdot_d_e2]; ring
  have hpu : -d 1 * (u 0 - x 0) + d 0 * (u 1 - x 1) = ‖u - x‖ * cross2 d e₁ := by
    rw [he1_scale.1, he1_scale.2, cross2_eq]; ring
  have hpv : -d 1 * (v 0 - x 0) + d 0 * (v 1 - x 1) = ‖v - x‖ * (-cross2 d e₁) := by
    rw [he2_scale.1, he2_scale.2, ← hcross_d_e2_eq, cross2_eq]; ring
  refine ⟨d, hd_unit, ⟨Real.cos (φ / 2), Real.sin (φ / 2), hcos_half_pos, hsin_half_pos,
    htan_lt, hnu_pos, hnv_pos, hdu, hdv, ?_⟩⟩
  rcases lt_or_gt_of_ne hor_ne with hneg | hpos
  · right
    have hce_pos : 0 < cross2 e₁ e₂ := by
      rw [hcross_e]
      have hinv : 0 < ‖u - x‖⁻¹ * ‖v - x‖⁻¹ := mul_pos (inv_pos.mpr hnu_pos) (inv_pos.mpr hnv_pos)
      have hprod : (‖u - x‖⁻¹ * ‖v - x‖⁻¹) * orient u x v < 0 := mul_neg_of_pos_of_neg hinv hneg
      linarith
    have hcd_neg : cross2 d e₁ < 0 := by
      rw [hcross_d_e1_eq]
      have hprod : (2 * Real.cos (φ / 2))⁻¹ * cross2 e₁ e₂ > 0 :=
        mul_pos (inv_pos.mpr (by linarith)) hce_pos
      linarith
    have hcd_val : cross2 d e₁ = -Real.sin (φ / 2) := by
      have hsq : (cross2 d e₁ - Real.sin (φ / 2)) * (cross2 d e₁ + Real.sin (φ / 2)) = 0 := by
        linarith [hcross_d_e1_sq]
      rcases mul_eq_zero.mp hsq with h | h <;> linarith
    refine ⟨hneg, ?_, ?_⟩
    · rw [hpu, hcd_val]; ring
    · rw [hpv, hcd_val]; ring
  · left
    have hce_neg : cross2 e₁ e₂ < 0 := by
      rw [hcross_e]
      have hinv : 0 < ‖u - x‖⁻¹ * ‖v - x‖⁻¹ := mul_pos (inv_pos.mpr hnu_pos) (inv_pos.mpr hnv_pos)
      have hprod : 0 < (‖u - x‖⁻¹ * ‖v - x‖⁻¹) * orient u x v := mul_pos hinv hpos
      linarith
    have hcd_pos : 0 < cross2 d e₁ := by
      rw [hcross_d_e1_eq]
      have hprod : (2 * Real.cos (φ / 2))⁻¹ * cross2 e₁ e₂ < 0 :=
        mul_neg_of_pos_of_neg (inv_pos.mpr (by linarith)) hce_neg
      linarith
    have hcd_val : cross2 d e₁ = Real.sin (φ / 2) := by
      have hsq : (cross2 d e₁ - Real.sin (φ / 2)) * (cross2 d e₁ + Real.sin (φ / 2)) = 0 := by
        linarith [hcross_d_e1_sq]
      rcases mul_eq_zero.mp hsq with h | h <;> linarith
    refine ⟨hpos, ?_, ?_⟩
    · rw [hpu, hcd_val]
    · rw [hpv, hcd_val]; ring

/-- Factoring the wedge-bisector construction for Lemma 2 when `D ≠ 0` and `∠ u x v < τ`. -/
private lemma rect_of_small_angle {P : Finset Point} (C : CCWPolygon P) {i j : Fin P.card}
    (hD : C.tangentDet i j ≠ 0)
    (ho_u : 0 < orient (C.pt i) (C.pt (cycNext i)) (C.pt j))
    (ho_v : 0 < orient (C.pt (cycPrev j)) (C.pt j) (C.pt i))
    (hφ : EuclideanGeometry.angle (C.pt i) (C.tangentIntersection i j) (C.pt j) <
      2 * Real.arctan (1 / 17 : ℝ)) :
    ∃ Φ : RigidMotion, Φ.apply (C.pt i) + Φ.apply (C.pt j) = 0 ∧
      ∀ z ∈ convexHull ℝ (Φ.apply '' (P : Set Point)),
        |z 0| ≤ 3 * dist (C.pt i) (C.pt j) →
          |z 1| ≤ (12 / 17 : ℝ) * dist (C.pt i) (C.pt j) := by
  set u := C.pt i
  set u₁ := C.pt (cycNext i)
  set v₁ := C.pt (cycPrev j)
  set v := C.pt j
  set L := dist u v
  set D := C.tangentDet i j
  set x := C.tangentIntersection i j
  set s := orient v₁ v u / D
  set t := orient u u₁ v / D
  have hx_left : x = u + s • (u₁ - u) := C.tangentIntersection_eq i j
  have hx_right : x = v + t • (v₁ - v) := C.tangentIntersection_eq_right hD
  have hor_uxv : orient u x v = s * orient u u₁ v := by
    rw [hx_left]; simp only [orient_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]; ring
  have hor_uxv_ne : orient u x v ≠ 0 := by
    rw [hor_uxv]; exact mul_ne_zero (div_ne_zero ho_v.ne' hD) ho_u.ne'
  obtain ⟨d, hd_unit, ch, sh, hch_pos, hsh_pos, hρ_lt, hnu_pos, hnv_pos, hdu, hdv, hcases⟩ :=
    exists_wedge_bisector u v x hor_uxv_ne hφ
  set ρ := sh / ch
  have hρ_pos : 0 < ρ := div_pos hsh_pos hch_pos
  let m : Point := (1 / 2 : ℝ) • (u + v)
  let Φ := frameAt m d hd_unit
  refine ⟨Φ, frameAt_midpoint_zero u v d hd_unit, fun z hz hzx ↦ ?_⟩
  rw [← Φ.image_convexHull] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  have hor_p1 : 0 ≤ orient u u₁ p := orient_hullEdge_nonneg_convexHull C i hp
  have hor_p2 : 0 ≤ orient v₁ v p := by
    have := orient_hullEdge_nonneg_convexHull C (cycPrev j) hp
    rwa [cycNext_cycPrev] at this
  have huv0 : Φ.apply u + Φ.apply v = 0 := frameAt_midpoint_zero u v d hd_unit
  have hv0_eq : Φ.apply v 0 = -Φ.apply u 0 := by
    have h := congrArg (fun q : Point ↦ q 0) huv0
    simp only [PiLp.add_apply, PiLp.zero_apply] at h; linarith
  have hv1_eq : Φ.apply v 1 = -Φ.apply u 1 := by
    have h := congrArg (fun q : Point ↦ q 1) huv0
    simp only [PiLp.add_apply, PiLp.zero_apply] at h; linarith
  have hu0_bd : |Φ.apply u 0| ≤ L / 2 := by
    have huv_x : |Φ.apply u 0 - Φ.apply v 0| ≤ L :=
      (abs_sub_zero_le_dist _ _).trans_eq (Φ.dist_apply u v)
    rw [hv0_eq, sub_neg_eq_add, ← two_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at huv_x; linarith
  have hu1_bd : |Φ.apply u 1| ≤ L / 2 := by
    have huv_y : |Φ.apply u 1 - Φ.apply v 1| ≤ L :=
      (abs_sub_one_le_dist _ _).trans_eq (Φ.dist_apply u v)
    rw [hv1_eq, sub_neg_eq_add, ← two_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at huv_y; linarith
  have hv0_bd : |Φ.apply v 0| ≤ L / 2 := by rw [hv0_eq, abs_neg]; exact hu0_bd
  have hv1_bd : |Φ.apply v 1| ≤ L / 2 := by rw [hv1_eq, abs_neg]; exact hu1_bd
  have hux_0 : Φ.apply u 0 - Φ.apply x 0 = ‖u - x‖ * ch := by
    simp only [Φ, frameAt_apply_zero]; linarith
  have hvx_0 : Φ.apply v 0 - Φ.apply x 0 = ‖v - x‖ * ch := by
    simp only [Φ, frameAt_apply_zero]; linarith
  have hor_ux_p : orient u x p = s * orient u u₁ p := by
    rw [hx_left]; simp only [orient_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]; ring
  have hor_xv_p : orient x v p = t * orient v₁ v p := by
    rw [hx_right]; simp only [orient_eq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]; ring
  have hbound_of : ∀ (a b : Point), |a 0| ≤ L / 2 → |a 1| ≤ L / 2 →
      |b 0| ≤ L / 2 → |b 1| ≤ L / 2 →
      Φ.apply p 1 - a 1 ≤ ρ * (Φ.apply p 0 - a 0) →
      -ρ * (Φ.apply p 0 - b 0) ≤ Φ.apply p 1 - b 1 →
      |Φ.apply p 1| ≤ (12 / 17 : ℝ) * L := by
    intro a b ha0 ha1 hb0 hb1 hup hlo
    have hmul_up : ρ * (Φ.apply p 0 - a 0) ≤ ρ * (|Φ.apply p 0| + |a 0|) :=
      mul_le_mul_of_nonneg_left
        (by linarith [le_abs_self (Φ.apply p 0), neg_le_abs (a 0)]) hρ_pos.le
    have hmul_lo : ρ * (Φ.apply p 0 - b 0) ≤ ρ * (|Φ.apply p 0| + |b 0|) :=
      mul_le_mul_of_nonneg_left
        (by linarith [le_abs_self (Φ.apply p 0), neg_le_abs (b 0)]) hρ_pos.le
    have h1 : Φ.apply p 1 ≤ ρ * |Φ.apply p 0| + |a 1| + ρ * |a 0| := by
      linarith [le_abs_self (a 1)]
    have h2 : -Φ.apply p 1 ≤ ρ * |Φ.apply p 0| + |b 1| + ρ * |b 0| := by
      have heq : -ρ * (Φ.apply p 0 - b 0) = -(ρ * (Φ.apply p 0 - b 0)) := by ring
      linarith [neg_le_abs (b 1), heq]
    have hL0 : 0 ≤ L := dist_nonneg
    have h3 : ρ * |Φ.apply p 0| ≤ ρ * (3 * L) := mul_le_mul_of_nonneg_left hzx hρ_pos.le
    have h4 : ρ * |a 0| ≤ ρ * (L / 2) := mul_le_mul_of_nonneg_left ha0 hρ_pos.le
    have h5 : ρ * |b 0| ≤ ρ * (L / 2) := mul_le_mul_of_nonneg_left hb0 hρ_pos.le
    have h6 : ρ * (7 / 2 * L) ≤ (1 / 17 : ℝ) * (7 / 2 * L) :=
      mul_le_mul_of_nonneg_right hρ_lt.le (by linarith)
    rw [abs_le]; constructor <;> linarith
  rcases hcases with ⟨hpos, hpu, hpv⟩ | ⟨hneg, hpu, hpv⟩
  · -- `orient u x v > 0`, so `s > 0`, `D > 0`, `t > 0`.
    have hs_pos : 0 < s := by
      by_contra hle; push Not at hle
      have : s * orient u u₁ v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle ho_u.le
      linarith
    have hD_pos : 0 < D := by
      rcases lt_or_gt_of_ne hD with hDn | hDp
      · exfalso; have := div_neg_of_pos_of_neg ho_v hDn; linarith
      · exact hDp
    have ht_pos : 0 < t := div_pos ho_u hD_pos
    have h1 : 0 ≤ orient (Φ.apply u) (Φ.apply x) (Φ.apply p) := by
      rw [Φ.orient_apply, hor_ux_p]; exact mul_nonneg hs_pos.le hor_p1
    have h2 : 0 ≤ orient (Φ.apply x) (Φ.apply v) (Φ.apply p) := by
      rw [Φ.orient_apply, hor_xv_p]; exact mul_nonneg ht_pos.le hor_p2
    have hux_1 : Φ.apply u 1 - Φ.apply x 1 = ‖u - x‖ * sh := by
      simp only [Φ, frameAt_apply_one]; linarith
    have hvx_1 : Φ.apply v 1 - Φ.apply x 1 = -(‖v - x‖ * sh) := by
      simp only [Φ, frameAt_apply_one]; linarith
    have hhalf_u : orient (Φ.apply u) (Φ.apply x) (Φ.apply p) =
        -‖u - x‖ * (ch * (Φ.apply p 1 - Φ.apply u 1) - sh * (Φ.apply p 0 - Φ.apply u 0)) := by
      rw [orient_eq]
      have h0 : Φ.apply x 0 - Φ.apply u 0 = -(‖u - x‖ * ch) := by linarith
      have h1' : Φ.apply x 1 - Φ.apply u 1 = -(‖u - x‖ * sh) := by linarith
      rw [h0, h1']; ring
    have hhalf_v : orient (Φ.apply x) (Φ.apply v) (Φ.apply p) =
        ‖v - x‖ * (ch * (Φ.apply p 1 - Φ.apply v 1) + sh * (Φ.apply p 0 - Φ.apply v 0)) := by
      rw [orient_eq]
      have h0 : Φ.apply p 0 - Φ.apply x 0 =
          (Φ.apply p 0 - Φ.apply v 0) + (Φ.apply v 0 - Φ.apply x 0) := by ring
      have h1' : Φ.apply p 1 - Φ.apply x 1 =
          (Φ.apply p 1 - Φ.apply v 1) + (Φ.apply v 1 - Φ.apply x 1) := by ring
      rw [h0, h1', hvx_0, hvx_1]; ring
    rw [hhalf_u] at h1
    rw [hhalf_v] at h2
    have hup : Φ.apply p 1 - Φ.apply u 1 ≤ ρ * (Φ.apply p 0 - Φ.apply u 0) := by
      have hlin : ch * (Φ.apply p 1 - Φ.apply u 1) - sh * (Φ.apply p 0 - Φ.apply u 0) ≤ 0 :=
        nonpos_of_mul_nonpos_right (by linarith) hnu_pos
      dsimp [ρ]; rw [div_mul_eq_mul_div, le_div_iff₀ hch_pos]; linarith
    have hlo : -ρ * (Φ.apply p 0 - Φ.apply v 0) ≤ Φ.apply p 1 - Φ.apply v 1 := by
      have hlin : 0 ≤ ch * (Φ.apply p 1 - Φ.apply v 1) + sh * (Φ.apply p 0 - Φ.apply v 0) :=
        nonneg_of_mul_nonneg_right h2 hnv_pos
      dsimp [ρ]; rw [neg_mul, div_mul_eq_mul_div, ← neg_div, div_le_iff₀ hch_pos]; linarith
    exact hbound_of (Φ.apply u) (Φ.apply v) hu0_bd hu1_bd hv0_bd hv1_bd hup hlo
  · -- `orient u x v < 0`, so `s < 0`, `D < 0`, `t < 0`.
    have hs_neg : s < 0 := by
      by_contra hge; push Not at hge
      have : 0 ≤ s * orient u u₁ v := mul_nonneg hge ho_u.le
      linarith
    have hD_neg : D < 0 := by
      rcases lt_or_gt_of_ne hD with hDn | hDp
      · exact hDn
      · exfalso; have := div_pos ho_v hDp; linarith
    have ht_neg : t < 0 := div_neg_of_pos_of_neg ho_u hD_neg
    have h1 : orient (Φ.apply u) (Φ.apply x) (Φ.apply p) ≤ 0 := by
      rw [Φ.orient_apply, hor_ux_p]; exact mul_nonpos_of_nonpos_of_nonneg hs_neg.le hor_p1
    have h2 : orient (Φ.apply x) (Φ.apply v) (Φ.apply p) ≤ 0 := by
      rw [Φ.orient_apply, hor_xv_p]; exact mul_nonpos_of_nonpos_of_nonneg ht_neg.le hor_p2
    have hux_1 : Φ.apply u 1 - Φ.apply x 1 = -(‖u - x‖ * sh) := by
      simp only [Φ, frameAt_apply_one]; linarith
    have hvx_1 : Φ.apply v 1 - Φ.apply x 1 = ‖v - x‖ * sh := by
      simp only [Φ, frameAt_apply_one]; linarith
    have hhalf_u : orient (Φ.apply u) (Φ.apply x) (Φ.apply p) =
        -‖u - x‖ * (ch * (Φ.apply p 1 - Φ.apply u 1) + sh * (Φ.apply p 0 - Φ.apply u 0)) := by
      rw [orient_eq]
      have h0 : Φ.apply x 0 - Φ.apply u 0 = -(‖u - x‖ * ch) := by linarith
      have h1' : Φ.apply x 1 - Φ.apply u 1 = ‖u - x‖ * sh := by linarith
      rw [h0, h1']; ring
    have hhalf_v : orient (Φ.apply x) (Φ.apply v) (Φ.apply p) =
        ‖v - x‖ * (ch * (Φ.apply p 1 - Φ.apply v 1) - sh * (Φ.apply p 0 - Φ.apply v 0)) := by
      rw [orient_eq]
      have h0 : Φ.apply p 0 - Φ.apply x 0 =
          (Φ.apply p 0 - Φ.apply v 0) + (Φ.apply v 0 - Φ.apply x 0) := by ring
      have h1' : Φ.apply p 1 - Φ.apply x 1 =
          (Φ.apply p 1 - Φ.apply v 1) + (Φ.apply v 1 - Φ.apply x 1) := by ring
      rw [h0, h1', hvx_0, hvx_1]; ring
    rw [hhalf_u] at h1
    rw [hhalf_v] at h2
    have hlo : -ρ * (Φ.apply p 0 - Φ.apply u 0) ≤ Φ.apply p 1 - Φ.apply u 1 := by
      have hlin : 0 ≤ ch * (Φ.apply p 1 - Φ.apply u 1) + sh * (Φ.apply p 0 - Φ.apply u 0) :=
        nonneg_of_mul_nonneg_right (by linarith) hnu_pos
      dsimp [ρ]; rw [neg_mul, div_mul_eq_mul_div, ← neg_div, div_le_iff₀ hch_pos]; linarith
    have hup : Φ.apply p 1 - Φ.apply v 1 ≤ ρ * (Φ.apply p 0 - Φ.apply v 0) := by
      have hlin : ch * (Φ.apply p 1 - Φ.apply v 1) - sh * (Φ.apply p 0 - Φ.apply v 0) ≤ 0 :=
        nonpos_of_mul_nonpos_right h2 hnv_pos
      dsimp [ρ]; rw [div_mul_eq_mul_div, le_div_iff₀ hch_pos]; linarith
    exact hbound_of (Φ.apply v) (Φ.apply u) hv0_bd hv1_bd hu0_bd hu1_bd hup hlo

/-- **Lemma 2 (`lem:rectangle`)**: For any two vertices `u = C.pt i` and `v = C.pt j` of a convex
polygon `C` with `L = |uv|`, either one of the two hull paths from `u` to `v` has length at most
`√290 * L`, or there exists a rigid motion `Φ` placing the midpoint of `uv` at the origin such that
every point of `ch(Φ(P))` with `|x| ≤ 3L` satisfies `|y| ≤ (12 / 17) L`.
(This generalizes Lemma 2 of `arXiv:2608.09854` by omitting the unused hypotheses
`∠ u > 2π/3` and `∠ v > 2π/3`.) -/
theorem CCWPolygon.hullPath_le_sqrt290_or_exists_rigidMotion_rect {P : Finset Point}
    (C : CCWPolygon P) (i j : Fin P.card) :
    let u := C.pt i
    let v := C.pt j
    let L := dist u v
    (chainLength (C.ccwHullPath i j) ≤ Real.sqrt 290 * L ∨
      chainLength (C.cwHullPath i j) ≤ Real.sqrt 290 * L) ∨
    (∃ Φ : RigidMotion, Φ.apply u + Φ.apply v = 0 ∧
      ∀ z ∈ convexHull ℝ (Φ.apply '' (P : Set Point)),
        |z 0| ≤ 3 * L → |z 1| ≤ (12 / 17 : ℝ) * L) := by
  have h3 := C.three_le
  set u := C.pt i
  set v := C.pt j
  set L := dist u v
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt 290 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  by_cases hji : j = i
  · subst hji
    left; left
    have hp : C.ccwHullPath j j = [C.pt j] := by simp [C.ccwHullPath_eq, cycShift_zero]
    rw [hp, chainLength_singleton]
    exact mul_nonneg (Real.sqrt_nonneg _) dist_nonneg
  · by_cases hjn : j = cycNext i
    · subst hjn
      left; left
      have hd : cycDist i (cycNext i) = 1 := cycDist_cycNext (by omega) i
      have hp : C.ccwHullPath i (cycNext i) = [C.pt i, C.pt (cycNext i)] := by
        simp [C.ccwHullPath_eq, hd, List.range_succ, cycShift_zero, cycShift_one]
      rw [hp, chainLength_pair]
      nlinarith [dist_nonneg (x := C.pt i) (y := C.pt (cycNext i))]
    · by_cases hjp : j = cycPrev i
      · subst hjp
        left; right
        have hd : cycDist (cycPrev i) i = 1 := by
          have := cycDist_cycNext (by omega) (cycPrev i)
          rwa [cycNext_cycPrev] at this
        have hp : C.cwHullPath i (cycPrev i) = [C.pt i, C.pt (cycPrev i)] := by
          simp [C.cwHullPath_eq, C.ccwHullPath_eq, hd, List.range_succ, cycShift_zero,
            cycShift_one, cycNext_cycPrev]
        rw [hp, chainLength_pair]
        nlinarith [dist_nonneg (x := C.pt i) (y := C.pt (cycPrev i))]
      · set u₁ := C.pt (cycNext i)
        set v₁ := C.pt (cycPrev j)
        set D := C.tangentDet i j
        have hL_pos : 0 < L := dist_pos.mpr fun h ↦ hji (C.pt_injective h).symm
        have hord_n : CycOrder i (cycNext i) j := cycOrder_cycNext_of_ne (by omega) hji hjn
        have hord_p : CycOrder (cycPrev j) j i := cycOrder_cycPrev_self_of_nonadj (by omega) hji hjn
        have ho_u : 0 < orient u u₁ v := C.orient_pos_pt hord_n
        have ho_v : 0 < orient v₁ v u := C.orient_pos_pt hord_p
        by_cases hD : D = 0
        · right
          have hu1_ne : u₁ ≠ u := fun h ↦
            cycNext_ne (by omega) i (C.pt_injective h)
          have hL1_pos : 0 < dist u₁ u := dist_pos.mpr hu1_ne
          let d : Point := (dist u₁ u)⁻¹ • (u₁ - u)
          have hd_unit : d 0 ^ 2 + d 1 ^ 2 = 1 := by
            have hsq := dist_sq_eq u₁ u
            simp only [d, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            field_simp [hL1_pos.ne']; nlinarith
          let m : Point := (1 / 2 : ℝ) • (u + v)
          let Φ := frameAt m d hd_unit
          refine ⟨Φ, frameAt_midpoint_zero u v d hd_unit, fun z hz _ ↦ ?_⟩
          rw [← Φ.image_convexHull] at hz
          obtain ⟨p, hp, rfl⟩ := hz
          have hor_p1 : 0 ≤ orient u u₁ p := orient_hullEdge_nonneg_convexHull C i hp
          have hor_p2 : 0 ≤ orient v₁ v p := by
            have := orient_hullEdge_nonneg_convexHull C (cycPrev j) hp
            rwa [cycNext_cycPrev] at this
          have hDeq : (u₁ 0 - u 0) * (v 1 - v₁ 1) - (u₁ 1 - u 1) * (v 0 - v₁ 0) = 0 := by
            simpa [D, C.tangentDet_eq, cross2_eq] using hD
          set dot_ab := (u₁ 0 - u 0) * (v 0 - v₁ 0) + (u₁ 1 - u 1) * (v 1 - v₁ 1)
          set norm_a_sq := (u₁ 0 - u 0) ^ 2 + (u₁ 1 - u 1) ^ 2
          have hna_pos : 0 < norm_a_sq := by have := dist_sq_eq u₁ u; nlinarith
          have hid : ∀ w : Point, dot_ab * cross2 (u₁ - u) w = norm_a_sq * cross2 (v - v₁) w := by
            intro w
            simp only [dot_ab, norm_a_sq, cross2_eq, PiLp.sub_apply]
            have h := congrArg (· * ((u₁ 0 - u 0) * w 0 + (u₁ 1 - u 1) * w 1)) hDeq
            linarith [h]
          have hdot_neg : dot_ab < 0 := by
            have h1 := hid (u - v)
            have hc1 : cross2 (u₁ - u) (u - v) = -orient u u₁ v := by
              simp only [cross2_eq, orient_eq, PiLp.sub_apply]; ring
            have hc2 : cross2 (v - v₁) (u - v) = orient v₁ v u := by
              simp only [cross2_eq, orient_eq, PiLp.sub_apply]; ring
            rw [hc1, hc2] at h1; nlinarith
          have hcross_pv_le : cross2 (u₁ - u) (p - v) ≤ 0 := by
            have h1 := hid (p - v)
            have hc2 : cross2 (v - v₁) (p - v) = orient v₁ v p := by
              simp only [cross2_eq, orient_eq, PiLp.sub_apply]; ring
            rw [hc2] at h1; nlinarith
          have hdiff_u : Φ.apply p 1 - Φ.apply u 1 = (dist u₁ u)⁻¹ * orient u u₁ p := by
            simp only [Φ, frameAt_apply_one, d, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
              orient_eq]; ring
          have hdiff_v : Φ.apply p 1 - Φ.apply v 1 = (dist u₁ u)⁻¹ * cross2 (u₁ - u) (p - v) := by
            simp only [Φ, frameAt_apply_one, d, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
              cross2_eq]; ring
          have hy_ge : Φ.apply u 1 ≤ Φ.apply p 1 := by
            have : 0 ≤ (dist u₁ u)⁻¹ * orient u u₁ p :=
              mul_nonneg (inv_nonneg.mpr hL1_pos.le) hor_p1
            linarith
          have hy_le : Φ.apply p 1 ≤ Φ.apply v 1 := by
            have : (dist u₁ u)⁻¹ * cross2 (u₁ - u) (p - v) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hL1_pos.le) hcross_pv_le
            linarith
          have huv0 : Φ.apply u + Φ.apply v = 0 := frameAt_midpoint_zero u v d hd_unit
          have hv1_eq : Φ.apply v 1 = -Φ.apply u 1 := by
            have h := congrArg (fun q : Point ↦ q 1) huv0
            simp only [PiLp.add_apply, PiLp.zero_apply] at h; linarith
          have huv_y : |Φ.apply u 1 - Φ.apply v 1| ≤ L :=
            (abs_sub_one_le_dist _ _).trans_eq (Φ.dist_apply u v)
          have hu1_bd : |Φ.apply u 1| ≤ L / 2 := by
            rw [hv1_eq, sub_neg_eq_add, ← two_mul, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)] at huv_y; linarith
          have hv1_bd : |Φ.apply v 1| ≤ L / 2 := by rw [hv1_eq, abs_neg]; exact hu1_bd
          rw [abs_le] at hu1_bd hv1_bd ⊢
          constructor <;> linarith
        · set x := C.tangentIntersection i j
          set φ := EuclideanGeometry.angle u x v
          set τ := 2 * Real.arctan (1 / 17 : ℝ)
          have hτ_pos : 0 < τ := by
            have := Real.arctan_pos.mpr (by norm_num : (0 : ℝ) < 1 / 17); linarith
          have hτ_lt_pi : τ < Real.pi := by
            have := Real.arctan_lt_pi_div_two (1 / 17 : ℝ); linarith
          by_cases hφ : τ ≤ φ
          · left
            have htri_bd : dist u x + dist x v ≤ Real.sqrt 290 * L := by
              have h1 := dist_add_dist_le_div_sin_half_angle u v x hτ_pos hτ_lt_pi hφ
              have hhalf : τ / 2 = Real.arctan (1 / 17 : ℝ) := by dsimp [τ]; ring
              rw [hhalf, div_eq_mul_inv, ← one_div, one_div_sin_arctan_one_div_seventeen, mul_comm]
                at h1
              exact h1
            have hset_eq : ({x, u, v} : Set Point) = {u, x, v} := by
              ext z; simp [or_comm, or_left_comm]
            rcases C.existsUnique_hullPath_subset_triangle hji hjn hjp hD with ⟨hsub, _⟩ | ⟨hsub, _⟩
            · left
              have hlen := convexChain_length_le_triangle_sides
                (C.ccwHullPath_isStrictConvexChain i j) (C.ccwHullPath_head? i j)
                (C.ccwHullPath_getLast? i j) (fun z hz ↦ by rw [← hset_eq]; exact hsub z hz)
              linarith
            · right
              have hlen := convexChain_length_le_triangle_sides
                (C.cwHullPath_isStrictConvexChain i j) (C.cwHullPath_head? i j)
                (C.cwHullPath_getLast? i j) (fun z hz ↦ by rw [← hset_eq]; exact hsub z hz)
              linarith
          · right
            exact rect_of_small_angle C hD ho_u ho_v (not_le.mp hφ)

end Papers.arxiv_2608_09854
