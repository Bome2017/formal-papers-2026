module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Denis Paliy, Rafał Wrona,
   "Short Proofs for the Minimum Number of Determined Circles", arXiv:2610.18918 (v1),
   https://arxiv.org/abs/2610.18918. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18918.Defs
public import Mathlib.Geometry.Euclidean.Inversion.ImageHyperplane

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Inversion and Carrier Lower Bounds

Planar circle point counts, unit-radius inversion about a point, the bijection between circles
passing through the inversion center and planar lines avoiding it, line-through-center
preservation, and carrier lower-bound estimates for determined circles under standard Lean axioms.

## Main declarations

- **Circle point counts and planar intersection helpers**:
  `Papers.arxiv_2610_18918.circlePointCount`,
  `Papers.arxiv_2610_18918.circlePointCount_def`,
  `Papers.arxiv_2610_18918.circlePointCount_eq`,
  `Papers.arxiv_2610_18918.pairwise_ne_of_not_collinear`,
  `Papers.arxiv_2610_18918.eq_or_eq_of_mem_sphere_of_mem_sphere`,
  `Papers.arxiv_2610_18918.mem_determinedCircles_iff_circlePointCount`,
  `Papers.arxiv_2610_18918.mem_determinedCircles_of_three_le_circlePointCount`.
- **Planar unit-radius inversion and point-erased inversion**:
  `Papers.arxiv_2610_18918.invertMap`, `Papers.arxiv_2610_18918.invertMap_def`,
  `Papers.arxiv_2610_18918.invertMap_apply`, `Papers.arxiv_2610_18918.invertMap_symm_eq`,
  `Papers.arxiv_2610_18918.invertMap_self`, `Papers.arxiv_2610_18918.invertMap_eq_self_iff`,
  `Papers.arxiv_2610_18918.invertMap_ne_self`, `Papers.arxiv_2610_18918.invertMap_involutive`,
  `Papers.arxiv_2610_18918.invertMap_injective`, `Papers.arxiv_2610_18918.invertErase`,
  `Papers.arxiv_2610_18918.invertErase_def`, `Papers.arxiv_2610_18918.mem_invertErase_iff`,
  `Papers.arxiv_2610_18918.self_notMem_invertErase`,
  `Papers.arxiv_2610_18918.card_invertErase`.
- **Circle-line correspondence and incidence preservation under inversion**:
  `Papers.arxiv_2610_18918.invertMap_mem_line_iff`,
  `Papers.arxiv_2610_18918.circleToLine`, `Papers.arxiv_2610_18918.circleToLine_def`,
  `Papers.arxiv_2610_18918.isPlanarLine_circleToLine`,
  `Papers.arxiv_2610_18918.notMem_circleToLine`,
  `Papers.arxiv_2610_18918.mem_circleToLine_invertMap_iff`,
  `Papers.arxiv_2610_18918.circleToLine_injOn`,
  `Papers.arxiv_2610_18918.exists_perpBisector_eq_of_isPlanarLine`,
  `Papers.arxiv_2610_18918.lineToCircle`,
  `Papers.arxiv_2610_18918.circleToLine_lineToCircle`,
  `Papers.arxiv_2610_18918.lineToCircle_circleToLine`,
  `Papers.arxiv_2610_18918.mem_lineToCircle_self`,
  `Papers.arxiv_2610_18918.radius_pos_lineToCircle`,
  `Papers.arxiv_2610_18918.mem_lineToCircle_iff`,
  `Papers.arxiv_2610_18918.linePointCount_invertErase_of_mem`,
  `Papers.arxiv_2610_18918.linePointCount_invertErase_circleToLine`,
  `Papers.arxiv_2610_18918.circlePointCount_lineToCircle`,
  `Papers.arxiv_2610_18918.not_collinear_invertErase`,
  `Papers.arxiv_2610_18918.linePointCount_invertErase_le_of_le`,
  `Papers.arxiv_2610_18918.card_circlesThrough_eq_linesAvoiding`,
  `Papers.arxiv_2610_18918.card_linesThrough_eq`,
  `Papers.arxiv_2610_18918.sum_inv_linePointCount_add_one_eq_determinedCirclesCount`.
- **Carrier lower-bound estimates**:
  `Papers.arxiv_2610_18918.determinedCirclesCount_ge_carrierBound`,
  `Papers.arxiv_2610_18918.four_mul_determinedCirclesCount_ge_carrierPoly`,
  `Papers.arxiv_2610_18918.nineteen_le_determinedCirclesCount_of_five_le_carrier`,
  `Papers.arxiv_2610_18918.upperBoundCircles_le_of_carrier`.

## Source correspondence

`main_.tex` (`arXiv:2610.18918v1`, Sections 2 and 3):

- Carrier lower-bound estimates (`\eqref{eq:carrier-count}` and `\eqref{eq:carrier}`):
  `determinedCirclesCount_ge_carrierBound`, `four_mul_determinedCirclesCount_ge_carrierPoly`,
  `nineteen_le_determinedCirclesCount_of_five_le_carrier`, `upperBoundCircles_le_of_carrier`.
- Planar inversion about `p`, circle-to-line bijection, line-through-`p` preservation, and
  incidence identities: `invertMap`, `invertErase`, `circleToLine`, `lineToCircle`,
  `not_collinear_invertErase`, `linePointCount_invertErase_le_of_le`,
  `card_circlesThrough_eq_linesAvoiding`, `card_linesThrough_eq`,
  `sum_inv_linePointCount_add_one_eq_determinedCirclesCount`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_18918

open AffineSubspace
open scoped RealInnerProductSpace

private lemma coplanar_plane (S : Set (EuclideanSpace ℝ (Fin 2))) : Coplanar ℝ S := by
  rw [Coplanar]
  have hrank : Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
    have h := Module.finrank_eq_rank ℝ (EuclideanSpace ℝ (Fin 2))
    rw [finrank_euclideanSpace_fin] at h
    exact h.symm
  exact (Submodule.rank_le (vectorSpan ℝ S)).trans_eq hrank

/-! ### Part 1: Circle point counts and planar intersection helpers -/

section CircleIntersection

/-- Number of points of `P` lying on a circle `s` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def circlePointCount
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) : ℕ := by
  classical exact (P.filter fun p ↦ p ∈ s).card

/-- Definitional unfolding of `circlePointCount`. -/
theorem circlePointCount_def
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
    [DecidablePred fun p : EuclideanSpace ℝ (Fin 2) ↦ p ∈ s] :
    circlePointCount P s = (P.filter fun p ↦ p ∈ s).card := by
  classical
  dsimp only [circlePointCount]
  congr 1
  ext p
  simp

/-- Simp and grind equation for `circlePointCount`. -/
@[simp, grind =]
theorem circlePointCount_eq
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
    [DecidablePred fun p : EuclideanSpace ℝ (Fin 2) ↦ p ∈ s] :
    circlePointCount P s = (P.filter fun p ↦ p ∈ s).card :=
  circlePointCount_def P s

/-- Three non-collinear points in `EuclideanSpace ℝ (Fin 2)` are pairwise distinct. -/
theorem pairwise_ne_of_not_collinear
    {a b c : EuclideanSpace ℝ (Fin 2)}
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h
    exact hnc (by simpa using collinear_pair ℝ a c)
  · subst h
    have hset : ({a, b, a} : Set (EuclideanSpace ℝ (Fin 2))) = {a, b} := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    exact hnc (hset ▸ collinear_pair ℝ a b)
  · subst h
    exact hnc (by simpa using collinear_pair ℝ a b)

/-- Any three points lying on two distinct circles in `EuclideanSpace ℝ (Fin 2)` have at least
two equal. -/
theorem eq_or_eq_of_mem_sphere_of_mem_sphere
    {s₁ s₂ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))}
    {a b c : EuclideanSpace ℝ (Fin 2)}
    (hs : s₁ ≠ s₂) (hab : a ≠ b)
    (ha₁ : a ∈ s₁) (hb₁ : b ∈ s₁) (hc₁ : c ∈ s₁)
    (ha₂ : a ∈ s₂) (hb₂ : b ∈ s₂) (hc₂ : c ∈ s₂) :
    c = a ∨ c = b :=
  EuclideanGeometry.eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
    (V := EuclideanSpace ℝ (Fin 2)) finrank_euclideanSpace_fin
    hs hab ha₁ hb₁ hc₁ ha₂ hb₂ hc₂

/-- A circle is determined by `P` iff it has positive radius and contains at least `3` points
of `P`. -/
theorem mem_determinedCircles_iff_circlePointCount
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))} :
    s ∈ determinedCircles P ↔ 0 < s.radius ∧ 3 ≤ circlePointCount P s := by
  classical
  rw [mem_determinedCircles_iff_radius_pos, circlePointCount_def]

/-- Any circle containing at least `3` points of `P` has positive radius and belongs to
`determinedCircles P`. -/
theorem mem_determinedCircles_of_three_le_circlePointCount
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))}
    (h : 3 ≤ circlePointCount P s) :
    0 < s.radius ∧ s ∈ determinedCircles P := by
  classical
  rw [circlePointCount_def] at h
  obtain ⟨a, ha, b, hb, _, _, hab, _, _⟩ :=
    Finset.two_lt_card.mp (by omega : 2 < (P.filter (· ∈ s)).card)
  simp only [Finset.mem_filter] at ha hb
  have hr : 0 < s.radius := by
    refine lt_of_le_of_ne (s.radius_nonneg_of_mem ha.2) fun hr0 ↦ ?_
    have ha0 : a = s.center := by
      rw [← dist_eq_zero, EuclideanGeometry.mem_sphere.mp ha.2, ← hr0]
    have hb0 : b = s.center := by
      rw [← dist_eq_zero, EuclideanGeometry.mem_sphere.mp hb.2, ← hr0]
    exact hab (ha0.trans hb0.symm)
  exact ⟨hr, mem_determinedCircles_iff_radius_pos.mpr ⟨hr, h⟩⟩

end CircleIntersection

/-! ### Part 2: Planar unit-radius inversion and point-erased inversion -/

section PlanarInversion

/-- Unit-radius Euclidean inversion centered at `p` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def invertMap (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ≃ EuclideanSpace ℝ (Fin 2) where
  toFun := EuclideanGeometry.inversion p 1
  invFun := EuclideanGeometry.inversion p 1
  left_inv := EuclideanGeometry.inversion_involutive p one_ne_zero
  right_inv := EuclideanGeometry.inversion_involutive p one_ne_zero

/-- Definitional unfolding of `invertMap`. -/
theorem invertMap_def (p : EuclideanSpace ℝ (Fin 2)) :
    (invertMap p : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      EuclideanGeometry.inversion p 1 :=
  rfl

/-- Grind evaluation of `invertMap`. -/
@[grind =]
theorem invertMap_apply (p x : EuclideanSpace ℝ (Fin 2)) :
    invertMap p x = EuclideanGeometry.inversion p 1 x :=
  rfl

/-- `invertMap p` is its own inverse equivalence. -/
@[simp]
theorem invertMap_symm_eq (p : EuclideanSpace ℝ (Fin 2)) :
    (invertMap p).symm = invertMap p :=
  rfl

/-- `invertMap p` fixes the inversion center `p`. -/
@[simp]
theorem invertMap_self (p : EuclideanSpace ℝ (Fin 2)) :
    invertMap p p = p :=
  EuclideanGeometry.inversion_self p 1

/-- `invertMap p x = p` iff `x = p`. -/
@[simp]
theorem invertMap_eq_self_iff (p x : EuclideanSpace ℝ (Fin 2)) :
    invertMap p x = p ↔ x = p :=
  EuclideanGeometry.inversion_eq_center one_ne_zero

/-- `invertMap p` maps points distinct from `p` to points distinct from `p`. -/
theorem invertMap_ne_self {p x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ p) :
    invertMap p x ≠ p :=
  (invertMap_eq_self_iff p x).not.mpr hx

/-- `invertMap p` is an involution. -/
theorem invertMap_involutive (p : EuclideanSpace ℝ (Fin 2)) :
    Function.Involutive (invertMap p) :=
  (invertMap p).left_inv

/-- `invertMap p` applied twice returns the input point. -/
@[simp]
theorem invertMap_invertMap (p x : EuclideanSpace ℝ (Fin 2)) :
    invertMap p (invertMap p x) = x :=
  (invertMap p).left_inv x

/-- `invertMap p` is injective. -/
theorem invertMap_injective (p : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (invertMap p) :=
  (invertMap p).injective

/-- Image of `P \ {p}` under unit-radius inversion centered at `p`. -/
noncomputable def invertErase
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical exact (P.erase p).image (invertMap p)

/-- Definitional unfolding of `invertErase`. -/
theorem invertErase_def
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2))
    [DecidableEq (EuclideanSpace ℝ (Fin 2))] :
    invertErase P p = (P.erase p).image (invertMap p) := by
  classical
  ext q
  simp [invertErase]

/-- Membership characterization for `invertErase P p`. -/
@[simp, grind =]
theorem mem_invertErase_iff
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} :
    q ∈ invertErase P p ↔ q ≠ p ∧ invertMap p q ∈ P := by
  classical
  rw [invertErase_def, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Finset.mem_erase] at hx
    exact ⟨invertMap_ne_self hx.1, by simpa using hx.2⟩
  · rintro ⟨hq, hmem⟩
    exact ⟨invertMap p q, Finset.mem_erase.mpr ⟨invertMap_ne_self hq, hmem⟩,
      invertMap_involutive p q⟩

/-- The inversion center `p` never belongs to `invertErase P p`. -/
theorem self_notMem_invertErase
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∉ invertErase P p := by
  rw [mem_invertErase_iff]
  simp

/-- When `p ∈ P`, `invertErase P p` has cardinality `P.card - 1`. -/
theorem card_invertErase
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ P) :
    (invertErase P p).card = P.card - 1 := by
  classical
  rw [invertErase_def, Finset.card_image_of_injective _ (invertMap_injective p),
    Finset.card_erase_of_mem hp]

end PlanarInversion

/-! ### Part 3: Circle-line correspondence and incidence preservation under inversion -/

section CircleLineCorrespondence

private lemma finrank_direction_affineSpan_pair
    {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    Module.finrank ℝ
      (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hpq)]

private lemma isPlanarLine_of_mem_of_finrank_direction_eq_one
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {m : EuclideanSpace ℝ (Fin 2)} (hm : m ∈ ℓ)
    (hdir : Module.finrank ℝ ℓ.direction = 1) :
    IsPlanarLine ℓ := by
  obtain ⟨⟨v, hv_mem⟩, hv0⟩ :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := ℓ.direction)).mp (by omega)
  have hv_ne : v ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  let q : EuclideanSpace ℝ (Fin 2) := v +ᵥ m
  have hmq : m ≠ q := fun h ↦ hv_ne (by simpa [q] using h.symm)
  have hq : q ∈ ℓ := AffineSubspace.vadd_mem_of_mem_direction hv_mem hm
  have hle : (affineSpan ℝ ({m, q} : Set (EuclideanSpace ℝ (Fin 2)))).direction ≤ ℓ.direction :=
    AffineSubspace.direction_le (affineSpan_le.mpr (Set.pair_subset hm hq))
  have hdir_eq : affineSpan ℝ ({m, q} : Set (EuclideanSpace ℝ (Fin 2))) = ℓ :=
    AffineSubspace.ext_of_direction_eq
      (Submodule.eq_of_le_of_finrank_eq hle
        ((finrank_direction_affineSpan_pair hmq).trans hdir.symm))
      ⟨m, left_mem_affineSpan_pair ℝ m q, hm⟩
  exact ⟨m, q, hmq, hdir_eq.symm⟩

private lemma finrank_direction_perpBisector
    {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    Module.finrank ℝ (AffineSubspace.perpBisector p q).direction = 1 := by
  rw [AffineSubspace.direction_perpBisector]
  have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (q -ᵥ p))
  rw [finrank_span_singleton (vsub_ne_zero.mpr hpq.symm), finrank_euclideanSpace_fin] at hadd
  omega

private lemma isPlanarLine_perpBisector
    {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    IsPlanarLine (AffineSubspace.perpBisector p q) :=
  isPlanarLine_of_mem_of_finrank_direction_eq_one
    (AffineSubspace.midpoint_mem_perpBisector p q)
    (finrank_direction_perpBisector hpq)

/-- Unit-radius inversion about a point `p ∈ ℓ` preserves membership in a planar line `ℓ`. -/
theorem invertMap_mem_line_iff
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hℓ : IsPlanarLine ℓ)
    {p x : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ ℓ) :
    invertMap p x ∈ ℓ ↔ x ∈ ℓ := by
  rcases hℓ with ⟨a, b, _, rfl⟩
  constructor
  · intro hx
    have h1 := EuclideanGeometry.mapsTo_inversion_affineSubspace_of_mem (R := 1) hp hx
    rwa [← invertMap_apply, invertMap_invertMap] at h1
  · intro hx
    exact EuclideanGeometry.mapsTo_inversion_affineSubspace_of_mem hp hx

/-- Planar line corresponding under unit-radius inversion at `p` to a circle `s` passing
through `p`. -/
noncomputable def circleToLine
    (p : EuclideanSpace ℝ (Fin 2))
    (s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  AffineSubspace.perpBisector p (invertMap p s.center)

/-- Definitional unfolding of `circleToLine`. -/
theorem circleToLine_def
    (p : EuclideanSpace ℝ (Fin 2))
    (s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) :
    circleToLine p s = AffineSubspace.perpBisector p (invertMap p s.center) :=
  rfl

private lemma center_ne_of_mem_of_radius_pos
    {p : EuclideanSpace ℝ (Fin 2)}
    {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))}
    (hp : p ∈ s) (hr : 0 < s.radius) :
    s.center ≠ p := by
  intro h
  rw [EuclideanGeometry.mem_sphere, h, dist_self] at hp
  linarith

/-- For a circle `s` of positive radius passing through `p`, `circleToLine p s` is a planar
line. -/
theorem isPlanarLine_circleToLine
    {p : EuclideanSpace ℝ (Fin 2)}
    {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))}
    (hp : p ∈ s) (hr : 0 < s.radius) :
    IsPlanarLine (circleToLine p s) := by
  rw [circleToLine_def]
  exact isPlanarLine_perpBisector (invertMap_ne_self (center_ne_of_mem_of_radius_pos hp hr)).symm

/-- For a circle `s` of positive radius passing through `p`, `circleToLine p s` avoids `p`. -/
theorem notMem_circleToLine
    {p : EuclideanSpace ℝ (Fin 2)}
    {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))}
    (hp : p ∈ s) (hr : 0 < s.radius) :
    p ∉ circleToLine p s := by
  rw [circleToLine_def, AffineSubspace.left_mem_perpBisector, eq_comm, invertMap_eq_self_iff]
  exact center_ne_of_mem_of_radius_pos hp hr

/-- Inversion maps punctured points of `s` onto `circleToLine p s`. -/
theorem mem_circleToLine_invertMap_iff
    {p x : EuclideanSpace ℝ (Fin 2)}
    {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))}
    (hp : p ∈ s) (hr : 0 < s.radius) :
    invertMap p x ∈ circleToLine p s ↔ x ∈ s ∧ x ≠ p := by
  rw [circleToLine_def, invertMap_apply, invertMap_apply,
    EuclideanGeometry.inversion_mem_perpBisector_inversion_iff'
      one_ne_zero (center_ne_of_mem_of_radius_pos hp hr),
    EuclideanGeometry.mem_sphere, dist_comm s.center p, EuclideanGeometry.mem_sphere.mp hp]

/-- `circleToLine p` is injective on circles of positive radius passing through `p`. -/
theorem circleToLine_injOn (p : EuclideanSpace ℝ (Fin 2)) :
    Set.InjOn (circleToLine p) {s | p ∈ s ∧ 0 < s.radius} := by
  rintro s₁ ⟨hp₁, hr₁⟩ s₂ ⟨hp₂, hr₂⟩ heq
  obtain ⟨q₁, q₂, hq12, hline⟩ := isPlanarLine_circleToLine hp₁ hr₁
  have hq1_mem₁ : q₁ ∈ circleToLine p s₁ := hline ▸ left_mem_affineSpan_pair ℝ q₁ q₂
  have hq2_mem₁ : q₂ ∈ circleToLine p s₁ := hline ▸ right_mem_affineSpan_pair ℝ q₁ q₂
  have hq1_mem₂ : q₁ ∈ circleToLine p s₂ := heq ▸ hq1_mem₁
  have hq2_mem₂ : q₂ ∈ circleToLine p s₂ := heq ▸ hq2_mem₁
  have hx1_s₁ : invertMap p q₁ ∈ s₁ :=
    ((mem_circleToLine_invertMap_iff hp₁ hr₁ (x := invertMap p q₁)).mp
      (by simpa using hq1_mem₁)).1
  have hx2_s₁ : invertMap p q₂ ∈ s₁ :=
    ((mem_circleToLine_invertMap_iff hp₁ hr₁ (x := invertMap p q₂)).mp
      (by simpa using hq2_mem₁)).1
  have hx1_s₂ : invertMap p q₁ ∈ s₂ :=
    ((mem_circleToLine_invertMap_iff hp₂ hr₂ (x := invertMap p q₁)).mp
      (by simpa using hq1_mem₂)).1
  have hx2_s₂ : invertMap p q₂ ∈ s₂ :=
    ((mem_circleToLine_invertMap_iff hp₂ hr₂ (x := invertMap p q₂)).mp
      (by simpa using hq2_mem₂)).1
  have hx1_ne : invertMap p q₁ ≠ p :=
    invertMap_ne_self fun h ↦ notMem_circleToLine hp₁ hr₁ (h ▸ hq1_mem₁)
  have hx2_ne : invertMap p q₂ ≠ p :=
    invertMap_ne_self fun h ↦ notMem_circleToLine hp₁ hr₁ (h ▸ hq2_mem₁)
  have hx12_ne : invertMap p q₁ ≠ invertMap p q₂ :=
    (invertMap_injective p).ne hq12
  by_contra hs_ne
  rcases eq_or_eq_of_mem_sphere_of_mem_sphere hs_ne hx1_ne
    hx1_s₁ hp₁ hx2_s₁ hx1_s₂ hp₂ hx2_s₂ with h | h
  · exact hx12_ne h.symm
  · exact hx2_ne h

/-- Every planar line `ℓ` avoiding `p` is the perpendicular bisector of `[p, y]` for some
`y ≠ p`. -/
theorem exists_perpBisector_eq_of_isPlanarLine
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hℓ : IsPlanarLine ℓ)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ ℓ) :
    ∃ y : EuclideanSpace ℝ (Fin 2), y ≠ p ∧ AffineSubspace.perpBisector p y = ℓ := by
  rcases hℓ with ⟨a, b, hab, rfl⟩
  set L := affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2)))
  have ha : a ∈ L := left_mem_affineSpan_pair ℝ a b
  have hdir1 : Module.finrank ℝ L.direction = 1 := finrank_direction_affineSpan_pair hab
  have hcomp : CompleteSpace L.direction := FiniteDimensional.completeSpace ℝ L.direction
  let u : EuclideanSpace ℝ (Fin 2) := L.direction.starProjection (p -ᵥ a)
  let m : EuclideanSpace ℝ (Fin 2) := u +ᵥ a
  have hm : m ∈ L := AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.starProjection_apply_mem L.direction _) ha
  have hmp : m ≠ p := fun h ↦ hp (h ▸ hm)
  let y : EuclideanSpace ℝ (Fin 2) := Equiv.pointReflection m p
  have hyp : y ≠ p := by
    intro h
    have hmid : midpoint ℝ p y = m := midpoint_pointReflection_right m p
    rw [h, midpoint_self] at hmid
    exact hmp hmid.symm
  refine ⟨y, hyp, ?_⟩
  have hle : L.direction ≤ (AffineSubspace.perpBisector p y).direction := by
    rw [AffineSubspace.direction_perpBisector]
    intro w hw
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    have hy_vsub : y -ᵥ p = (-2 : ℝ) • ((p -ᵥ a) - u) := by
      simp only [y, Equiv.pointReflection_apply, m, vadd_eq_add, vsub_eq_sub]
      module
    rw [hy_vsub, inner_smul_left]
    have horth : ⟪(p -ᵥ a) - u, w⟫ = 0 :=
      Submodule.starProjection_inner_eq_zero (p -ᵥ a) w hw
    rw [horth, mul_zero]
  have hdir_eq : L.direction = (AffineSubspace.perpBisector p y).direction :=
    Submodule.eq_of_le_of_finrank_eq hle
      (hdir1.trans (finrank_direction_perpBisector hyp.symm).symm)
  have hm_perp : m ∈ AffineSubspace.perpBisector p y := by
    have hmid : midpoint ℝ p y = m := midpoint_pointReflection_right m p
    rw [← hmid]
    exact AffineSubspace.midpoint_mem_perpBisector p y
  exact (AffineSubspace.ext_of_direction_eq hdir_eq ⟨m, hm, hm_perp⟩).symm

/-- Circle passing through `p` corresponding under unit-radius inversion at `p` to a planar line
`ℓ` avoiding `p`. -/
noncomputable def lineToCircle
    (p : EuclideanSpace ℝ (Fin 2))
    (ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :
    EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) := by
  classical exact
    if h : IsPlanarLine ℓ ∧ p ∉ ℓ then
      let c := invertMap p (exists_perpBisector_eq_of_isPlanarLine h.1 h.2).choose
      ⟨c, dist p c⟩
    else
      ⟨0, 0⟩

/-- `circleToLine p` is a left inverse to `lineToCircle p` on planar lines avoiding `p`. -/
theorem circleToLine_lineToCircle
    {p : EuclideanSpace ℝ (Fin 2)}
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hℓ : IsPlanarLine ℓ) (hp : p ∉ ℓ) :
    circleToLine p (lineToCircle p ℓ) = ℓ := by
  classical
  have h : IsPlanarLine ℓ ∧ p ∉ ℓ := ⟨hℓ, hp⟩
  rw [circleToLine_def, lineToCircle]
  split_ifs
  dsimp only
  rw [invertMap_involutive]
  exact (exists_perpBisector_eq_of_isPlanarLine hℓ hp).choose_spec.2

/-- The circle `lineToCircle p ℓ` passes through the inversion center `p`. -/
theorem mem_lineToCircle_self
    {p : EuclideanSpace ℝ (Fin 2)}
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hℓ : IsPlanarLine ℓ) (hp : p ∉ ℓ) :
    p ∈ lineToCircle p ℓ := by
  classical
  have h : IsPlanarLine ℓ ∧ p ∉ ℓ := ⟨hℓ, hp⟩
  rw [EuclideanGeometry.mem_sphere, lineToCircle]
  split_ifs
  rfl

/-- The circle `lineToCircle p ℓ` has positive radius when `ℓ` is a planar line avoiding `p`. -/
theorem radius_pos_lineToCircle
    {p : EuclideanSpace ℝ (Fin 2)}
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hℓ : IsPlanarLine ℓ) (hp : p ∉ ℓ) :
    0 < (lineToCircle p ℓ).radius := by
  classical
  have h : IsPlanarLine ℓ ∧ p ∉ ℓ := ⟨hℓ, hp⟩
  rw [lineToCircle]
  split_ifs
  dsimp only
  rw [dist_pos]
  exact (invertMap_ne_self (exists_perpBisector_eq_of_isPlanarLine hℓ hp).choose_spec.1).symm

/-- `lineToCircle p` is a left inverse to `circleToLine p` on circles of positive radius
passing through `p`. -/
theorem lineToCircle_circleToLine
    {p : EuclideanSpace ℝ (Fin 2)}
    {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))}
    (hp : p ∈ s) (hr : 0 < s.radius) :
    lineToCircle p (circleToLine p s) = s := by
  have hℓ := isPlanarLine_circleToLine hp hr
  have hpℓ := notMem_circleToLine hp hr
  exact circleToLine_injOn p
    ⟨mem_lineToCircle_self hℓ hpℓ, radius_pos_lineToCircle hℓ hpℓ⟩
    ⟨hp, hr⟩
    (circleToLine_lineToCircle hℓ hpℓ)

/-- Point membership characterization for `lineToCircle p ℓ` away from `p`. -/
theorem mem_lineToCircle_iff
    {p x : EuclideanSpace ℝ (Fin 2)}
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hℓ : IsPlanarLine ℓ) (hp : p ∉ ℓ) (hx : x ≠ p) :
    x ∈ lineToCircle p ℓ ↔ invertMap p x ∈ ℓ := by
  have hmem := mem_circleToLine_invertMap_iff
    (mem_lineToCircle_self hℓ hp) (radius_pos_lineToCircle hℓ hp) (x := x)
  rw [circleToLine_lineToCircle hℓ hp] at hmem
  exact ⟨fun hxs ↦ hmem.mpr ⟨hxs, hx⟩, fun hxℓ ↦ (hmem.mp hxℓ).1⟩

/-- A planar line through `p` loses `p` and preserves all other incidences in `invertErase P p`. -/
theorem linePointCount_invertErase_of_mem
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)}
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hpP : p ∈ P) (hℓ : IsPlanarLine ℓ) (hpℓ : p ∈ ℓ) :
    linePointCount (invertErase P p) ℓ = linePointCount P ℓ - 1 := by
  classical
  rw [linePointCount_def, linePointCount_def]
  have hfilt : (invertErase P p).filter (· ∈ ℓ) = ((P.filter (· ∈ ℓ)).erase p).image
      (invertMap p) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_erase, mem_invertErase_iff]
    constructor
    · rintro ⟨⟨hq, hqP⟩, hqℓ⟩
      exact ⟨invertMap p q, ⟨invertMap_ne_self hq, hqP,
        (invertMap_mem_line_iff hℓ hpℓ).mpr hqℓ⟩, invertMap_involutive p q⟩
    · rintro ⟨x, ⟨hx, hxP, hxℓ⟩, rfl⟩
      exact ⟨⟨invertMap_ne_self hx, by simpa using hxP⟩,
        (invertMap_mem_line_iff hℓ hpℓ).mpr hxℓ⟩
  rw [hfilt, Finset.card_image_of_injective _ (invertMap_injective p),
    Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hpP, hpℓ⟩)]

/-- For a circle `s` of positive radius through `p ∈ P`, `circleToLine p s` contains one fewer
point of `invertErase P p` than `s` contains of `P`. -/
theorem linePointCount_invertErase_circleToLine
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)}
    {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))}
    (hpP : p ∈ P) (hps : p ∈ s) (hrs : 0 < s.radius) :
    linePointCount (invertErase P p) (circleToLine p s) = circlePointCount P s - 1 := by
  classical
  rw [linePointCount_def, circlePointCount_def]
  have hfilt : (invertErase P p).filter (· ∈ circleToLine p s) =
      ((P.filter (· ∈ s)).erase p).image (invertMap p) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_erase, mem_invertErase_iff]
    constructor
    · rintro ⟨⟨hq, hqP⟩, hqℓ⟩
      have hqℓ' : invertMap p (invertMap p q) ∈ circleToLine p s := by simpa using hqℓ
      obtain ⟨hxs, hxne⟩ := (mem_circleToLine_invertMap_iff hps hrs).mp hqℓ'
      exact ⟨invertMap p q, ⟨hxne, hqP, hxs⟩, invertMap_involutive p q⟩
    · rintro ⟨x, ⟨hx, hxP, hxs⟩, rfl⟩
      exact ⟨⟨invertMap_ne_self hx, by simpa using hxP⟩,
        (mem_circleToLine_invertMap_iff hps hrs).mpr ⟨hxs, hx⟩⟩
  rw [hfilt, Finset.card_image_of_injective _ (invertMap_injective p),
    Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hpP, hps⟩)]

/-- For a planar line `ℓ` avoiding `p ∈ P`, `lineToCircle p ℓ` contains one more point of `P`
than `ℓ` contains of `invertErase P p`. -/
theorem circlePointCount_lineToCircle
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)}
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hpP : p ∈ P) (hℓ : IsPlanarLine ℓ) (hpℓ : p ∉ ℓ) :
    circlePointCount P (lineToCircle p ℓ) = linePointCount (invertErase P p) ℓ + 1 := by
  classical
  set s := lineToCircle p ℓ
  have hps : p ∈ s := mem_lineToCircle_self hℓ hpℓ
  have hrs : 0 < s.radius := radius_pos_lineToCircle hℓ hpℓ
  have hcnt := linePointCount_invertErase_circleToLine hpP hps hrs
  rw [circleToLine_lineToCircle hℓ hpℓ] at hcnt
  have hpos : 0 < circlePointCount P s := by
    rw [circlePointCount_def]
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpP, hps⟩⟩
  omega

/-- Inverting an admissible point set `P` about `p ∈ P` yields a non-collinear configuration
`invertErase P p`. -/
theorem not_collinear_invertErase
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsAdmissible P)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ P) :
    ¬ Collinear ℝ (invertErase P p : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  obtain ⟨ℓ, hℓ, hsub⟩ := (collinear_iff_exists_isPlanarLine _).mp hcol
  by_cases hpℓ : p ∈ ℓ
  · have hPsub : (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ℓ := by
      intro x hx
      rcases eq_or_ne x p with rfl | hxp
      · exact hpℓ
      · have hinv : invertMap p x ∈ invertErase P p :=
          mem_invertErase_iff.mpr ⟨invertMap_ne_self hxp, by simpa using hx⟩
        exact (invertMap_mem_line_iff hℓ hpℓ).mp (hsub hinv)
    exact hP.1 (hℓ.collinear.subset hPsub)
  · set s := lineToCircle p ℓ
    have hps : p ∈ s := mem_lineToCircle_self hℓ hpℓ
    have hPsub : (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ s := by
      intro x hx
      rcases eq_or_ne x p with rfl | hxp
      · exact hps
      · have hinv : invertMap p x ∈ invertErase P p :=
          mem_invertErase_iff.mpr ⟨invertMap_ne_self hxp, by simpa using hx⟩
        exact (mem_lineToCircle_iff hℓ hpℓ hxp).mpr (hsub hinv)
    exact hP.2 ⟨EuclideanGeometry.cospherical_iff_exists_sphere.mpr ⟨s, hPsub⟩, coplanar_plane _⟩

/-- If every line and circle determined by `P` has at most `M` points of `P`, then every line
determined by `invertErase P p` (`p ∈ P`) has at most `M - 1` points of `invertErase P p`. -/
theorem linePointCount_invertErase_le_of_le
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ P) {M : ℕ}
    (hL : ∀ ℓ ∈ determinedLines P, linePointCount P ℓ ≤ M)
    (hC : ∀ s ∈ determinedCircles P, circlePointCount P s ≤ M) :
    ∀ ℓ ∈ determinedLines (invertErase P p),
      linePointCount (invertErase P p) ℓ ≤ M - 1 := by
  intro ℓ hℓ_det
  obtain ⟨hℓ, h2⟩ := mem_determinedLines_iff.mp hℓ_det
  by_cases hpℓ : p ∈ ℓ
  · have hcnt := linePointCount_invertErase_of_mem hp hℓ hpℓ
    have hℓP : ℓ ∈ determinedLines P := mem_determinedLines_iff.mpr ⟨hℓ, by omega⟩
    have hleM := hL ℓ hℓP
    omega
  · have hcnt : circlePointCount P (lineToCircle p ℓ) = linePointCount (invertErase P p) ℓ + 1 :=
      circlePointCount_lineToCircle hp hℓ hpℓ
    have hsP : lineToCircle p ℓ ∈ determinedCircles P :=
      (mem_determinedCircles_of_three_le_circlePointCount (by omega)).2
    have hleM := hC (lineToCircle p ℓ) hsP
    omega

/-- For `p ∈ P` and `k ≥ 2`, `(k + 1)`-point circles of `P` passing through `p` biject with
`k`-point lines of `invertErase P p` avoiding `p`. -/
theorem card_circlesThrough_eq_linesAvoiding
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ P)
    {k : ℕ} (hk : 2 ≤ k)
    [DecidablePred fun s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) ↦
      p ∈ s ∧ circlePointCount P s = k + 1]
    [DecidablePred fun ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) ↦
      p ∉ ℓ ∧ linePointCount (invertErase P p) ℓ = k] :
    ((determinedCircles P).filter fun s ↦ p ∈ s ∧ circlePointCount P s = k + 1).card =
      ((determinedLines (invertErase P p)).filter fun ℓ ↦
        p ∉ ℓ ∧ linePointCount (invertErase P p) ℓ = k).card := by
  classical
  let A := (determinedCircles P).filter fun s ↦ p ∈ s ∧ circlePointCount P s = k + 1
  let B := (determinedLines (invertErase P p)).filter fun ℓ ↦
    p ∉ ℓ ∧ linePointCount (invertErase P p) ℓ = k
  change A.card = B.card
  have hB_eq : B = A.image (circleToLine p) := by
    ext ℓ
    simp only [B, A, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hℓ_det, hpℓ, hcnt⟩
      obtain ⟨hℓ, _⟩ := mem_determinedLines_iff.mp hℓ_det
      set s := lineToCircle p ℓ
      have hscnt : circlePointCount P s = k + 1 := by
        rw [circlePointCount_lineToCircle hp hℓ hpℓ, hcnt]
      have hs_det : s ∈ determinedCircles P :=
        (mem_determinedCircles_of_three_le_circlePointCount (by omega)).2
      exact ⟨s, ⟨hs_det, mem_lineToCircle_self hℓ hpℓ, hscnt⟩,
        circleToLine_lineToCircle hℓ hpℓ⟩
    · rintro ⟨s, ⟨hs_det, hps, hscnt⟩, rfl⟩
      have hrs : 0 < s.radius := (mem_determinedCircles_iff_circlePointCount.mp hs_det).1
      have hℓ := isPlanarLine_circleToLine hps hrs
      have hpℓ := notMem_circleToLine hps hrs
      have hcnt : linePointCount (invertErase P p) (circleToLine p s) = k := by
        rw [linePointCount_invertErase_circleToLine hp hps hrs, hscnt]
        omega
      exact ⟨mem_determinedLines_iff.mpr ⟨hℓ, by omega⟩, hpℓ, hcnt⟩
  have hinj : Set.InjOn (circleToLine p) (A : Set _) := by
    refine (circleToLine_injOn p).mono fun s hs ↦ ?_
    simp only [A, Finset.mem_coe, Finset.mem_filter] at hs
    exact ⟨hs.2.1, (mem_determinedCircles_iff_circlePointCount.mp hs.1).1⟩
  rw [hB_eq, Finset.card_image_of_injOn hinj]

/-- For `p ∈ P` and `k ≥ 2`, `(k + 1)`-point lines of `P` passing through `p` coincide with
`k`-point lines of `invertErase P p` passing through `p`. -/
theorem card_linesThrough_eq
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ P)
    {k : ℕ} (hk : 2 ≤ k)
    [DecidablePred fun ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) ↦
      p ∈ ℓ ∧ linePointCount P ℓ = k + 1]
    [DecidablePred fun ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) ↦
      p ∈ ℓ ∧ linePointCount (invertErase P p) ℓ = k] :
    ((determinedLines P).filter fun ℓ ↦ p ∈ ℓ ∧ linePointCount P ℓ = k + 1).card =
      ((determinedLines (invertErase P p)).filter fun ℓ ↦
        p ∈ ℓ ∧ linePointCount (invertErase P p) ℓ = k).card := by
  classical
  congr 1
  ext ℓ
  simp only [Finset.mem_filter, mem_determinedLines_iff]
  constructor
  · rintro ⟨⟨hℓ, _⟩, hpℓ, hcnt⟩
    have hcnt' : linePointCount (invertErase P p) ℓ = k := by
      rw [linePointCount_invertErase_of_mem hp hℓ hpℓ, hcnt]
      omega
    exact ⟨⟨hℓ, by omega⟩, hpℓ, hcnt'⟩
  · rintro ⟨⟨hℓ, _⟩, hpℓ, hcnt⟩
    have hcnt' : linePointCount P ℓ = k + 1 := by
      have hle : linePointCount (invertErase P p) ℓ = linePointCount P ℓ - 1 :=
        linePointCount_invertErase_of_mem hp hℓ hpℓ
      have hpos : 0 < linePointCount P ℓ := by
        rw [linePointCount_def]
        exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpℓ⟩⟩
      omega
    exact ⟨⟨hℓ, by omega⟩, hpℓ, hcnt'⟩

private lemma exists_mem_determinedCircles_of_isAdmissible
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsAdmissible P) :
    ∃ s, s ∈ determinedCircles P := by
  have h4 := four_le_card_of_isAdmissible hP
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
  let ℓ := affineSpan ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 2)))
  have hℓ : IsPlanarLine ℓ := isPlanarLine_affineSpan_pair hab
  have hc_ex : ∃ c ∈ P, c ∉ ℓ := by
    by_contra hall
    push Not at hall
    exact hP.1 (hℓ.collinear.subset fun x hx ↦ hall x hx)
  obtain ⟨c, hc, hcℓ⟩ := hc_ex
  have hnc : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hcol
    obtain ⟨m, hm, hsub⟩ := (collinear_iff_exists_isPlanarLine _).mp hcol
    have hm_eq : m = ℓ := hm.eq_of_mem_of_mem hℓ hab
      (hsub (Set.mem_insert a _))
      (hsub (Set.mem_insert_of_mem a (Set.mem_insert b _)))
      (left_mem_affineSpan_pair ℝ a b) (right_mem_affineSpan_pair ℝ a b)
    exact hcℓ (hm_eq ▸ hsub (Set.mem_insert_of_mem a
      (Set.mem_insert_of_mem b (Set.mem_singleton c))))
  obtain ⟨has, hbs, hcs⟩ := mem_circumcircle_of_not_collinear hnc
  exact ⟨circumcircle a b c,
    mem_determinedCircles_iff.mpr ⟨a, ha, b, hb, c, hc, hnc, has, hbs, hcs⟩⟩

/-- Double-counting identity relating the reciprocal line weights of `invertErase P p` avoiding `p`
summed over all `p ∈ P` to the total number of determined circles of `P`. -/
theorem sum_inv_linePointCount_add_one_eq_determinedCirclesCount
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsAdmissible P)
    [∀ p : EuclideanSpace ℝ (Fin 2),
      DecidablePred fun ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) ↦ p ∉ ℓ] :
    ∑ p ∈ P,
      ∑ ℓ ∈ (determinedLines (invertErase P p)).filter (fun ℓ ↦ p ∉ ℓ),
        (1 : ℚ) / (linePointCount (invertErase P p) ℓ + 1) =
      determinedCirclesCount P := by
  classical
  have hinner : ∀ p ∈ P,
      ∑ ℓ ∈ (determinedLines (invertErase P p)).filter (fun ℓ ↦ p ∉ ℓ),
        (1 : ℚ) / (linePointCount (invertErase P p) ℓ + 1) =
      ∑ s ∈ (determinedCircles P).filter (fun s ↦ p ∈ s),
        (1 : ℚ) / circlePointCount P s := by
    intro p hp
    let C_p := (determinedCircles P).filter (fun s ↦ p ∈ s)
    let L_p := (determinedLines (invertErase P p)).filter (fun ℓ ↦ p ∉ ℓ)
    change ∑ ℓ ∈ L_p, (1 : ℚ) / (linePointCount (invertErase P p) ℓ + 1) =
      ∑ s ∈ C_p, (1 : ℚ) / circlePointCount P s
    have hL_eq : L_p = C_p.image (circleToLine p) := by
      ext ℓ
      simp only [L_p, C_p, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hℓ_det, hpℓ⟩
        obtain ⟨hℓ, h2⟩ := mem_determinedLines_iff.mp hℓ_det
        set s := lineToCircle p ℓ
        have hscnt : circlePointCount P s = linePointCount (invertErase P p) ℓ + 1 :=
          circlePointCount_lineToCircle hp hℓ hpℓ
        have hs_det : s ∈ determinedCircles P :=
          (mem_determinedCircles_of_three_le_circlePointCount (by omega)).2
        exact ⟨s, ⟨hs_det, mem_lineToCircle_self hℓ hpℓ⟩, circleToLine_lineToCircle hℓ hpℓ⟩
      · rintro ⟨s, ⟨hs_det, hps⟩, rfl⟩
        obtain ⟨hrs, h3⟩ := mem_determinedCircles_iff_circlePointCount.mp hs_det
        have hℓ := isPlanarLine_circleToLine hps hrs
        have hpℓ := notMem_circleToLine hps hrs
        have hcnt := linePointCount_invertErase_circleToLine hp hps hrs
        exact ⟨mem_determinedLines_iff.mpr ⟨hℓ, by omega⟩, hpℓ⟩
    have hinj : Set.InjOn (circleToLine p) (C_p : Set _) := by
      refine (circleToLine_injOn p).mono fun s hs ↦ ?_
      simp only [C_p, Finset.mem_coe, Finset.mem_filter] at hs
      exact ⟨hs.2, (mem_determinedCircles_iff_circlePointCount.mp hs.1).1⟩
    rw [hL_eq, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [C_p, Finset.mem_filter] at hs
    obtain ⟨hrs, _⟩ := mem_determinedCircles_iff_circlePointCount.mp hs.1
    rw [linePointCount_invertErase_circleToLine hp hs.2 hrs]
    have hpos : 1 ≤ circlePointCount P s := by
      have h3 := (mem_determinedCircles_iff_circlePointCount.mp hs.1).2
      omega
    have hcast : ((circlePointCount P s - 1 : ℕ) : ℚ) + 1 = (circlePointCount P s : ℚ) := by
      rw [Nat.cast_sub hpos, Nat.cast_one, sub_add_cancel]
    rw [hcast]
  have hsum_eq :
      ∑ p ∈ P,
        ∑ ℓ ∈ (determinedLines (invertErase P p)).filter (fun ℓ ↦ p ∉ ℓ),
          (1 : ℚ) / (linePointCount (invertErase P p) ℓ + 1) =
      ∑ p ∈ P, ∑ s ∈ determinedCircles P,
        if p ∈ s then (1 : ℚ) / circlePointCount P s else 0 := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [hinner p hp, Finset.sum_filter]
  rw [hsum_eq, Finset.sum_comm]
  have hcircle : ∀ s ∈ determinedCircles P,
      (∑ p ∈ P, if p ∈ s then (1 : ℚ) / circlePointCount P s else 0) = 1 := by
    intro s hs
    have h3 : 3 ≤ circlePointCount P s :=
      (mem_determinedCircles_iff_circlePointCount.mp hs).2
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [(circlePointCount_def P s).symm]
    have hne0 : (circlePointCount P s : ℚ) ≠ 0 :=
      by exact_mod_cast (by omega : circlePointCount P s ≠ 0)
    exact mul_one_div_cancel hne0
  obtain ⟨s₀, hs₀⟩ := exists_mem_determinedCircles_of_isAdmissible hP
  rw [← Finset.add_sum_erase (determinedCircles P) _ hs₀, hcircle s₀ hs₀]
  have hrest :
      (∑ s ∈ (determinedCircles P).erase s₀,
        ∑ p ∈ P, if p ∈ s then (1 : ℚ) / circlePointCount P s else 0) =
      ∑ _s ∈ (determinedCircles P).erase s₀, (1 : ℚ) :=
    Finset.sum_congr rfl fun s hs ↦ hcircle s (Finset.erase_subset s₀ (determinedCircles P) hs)
  rw [hrest, Finset.sum_const, nsmul_eq_mul, mul_one, determinedCirclesCount_def]
  have hpos_det : 1 ≤ (determinedCircles P).card := Finset.card_pos.mpr ⟨s₀, hs₀⟩
  rw [Finset.card_erase_of_mem hs₀, Nat.cast_sub hpos_det, Nat.cast_one]
  ring

end CircleLineCorrespondence

/-! ### Part 4: Carrier lower-bound estimates -/

section CarrierLowerBounds

private lemma two_mul_card_le_of_pairwiseDisjoint_card_eq_two
    {α : Type*} {K : Finset α} {F : Finset (Finset α)}
    (hsub : ∀ e ∈ F, e ⊆ K) (hcard : ∀ e ∈ F, e.card = 2)
    (hdisj : Set.PairwiseDisjoint (F : Set (Finset α)) id) :
    2 * F.card ≤ K.card := by
  classical
  have hU_sub : F.biUnion id ⊆ K := Finset.biUnion_subset.mpr hsub
  have hsum : (∑ u ∈ F, (id u).card) = ∑ _u ∈ F, 2 :=
    Finset.sum_congr rfl fun e he ↦ hcard e he
  have hU_card : (F.biUnion id).card = 2 * F.card := by
    rw [Finset.card_biUnion hdisj, hsum, Finset.sum_const, smul_eq_mul, mul_comm]
  exact hU_card ▸ Finset.card_le_card hU_sub

private lemma card_biUnion_ge_sum_sub
    {α β : Type*} [DecidableEq β]
    (R : Finset α) (C : α → Finset β) (M : ℕ)
    (hinter : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → (C x ∩ C y).card ≤ M) :
    (∑ x ∈ R, ((C x).card : ℤ)) - ((R.card.choose 2 : ℕ) : ℤ) * (M : ℤ) ≤
      ((R.biUnion C).card : ℤ) := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    simp
  | insert x R hx ih =>
    have hinter' : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → (C a ∩ C b).card ≤ M :=
      fun a ha b hb hab ↦ hinter a (Finset.mem_insert_of_mem ha)
        b (Finset.mem_insert_of_mem hb) hab
    have ih' := ih hinter'
    have h_inter_eq : C x ∩ R.biUnion C = R.biUnion fun y ↦ C x ∩ C y :=
      Finset.inter_biUnion (C x) R C
    have h_inter_le : ((C x ∩ R.biUnion C).card : ℤ) ≤ (R.card : ℤ) * (M : ℤ) := by
      rw [h_inter_eq]
      have h1 : (R.biUnion fun y ↦ C x ∩ C y).card ≤ ∑ y ∈ R, (C x ∩ C y).card :=
        Finset.card_biUnion_le
      have h2 : ∑ y ∈ R, (C x ∩ C y).card ≤ ∑ _y ∈ R, M :=
        Finset.sum_le_sum fun y hy ↦
          hinter x (Finset.mem_insert_self x R) y (Finset.mem_insert_of_mem hy)
            (fun hxy ↦ hx (hxy ▸ hy))
      simp only [Finset.sum_const, smul_eq_mul] at h2
      exact_mod_cast h1.trans h2
    have h_union : (((C x ∪ R.biUnion C).card : ℕ) : ℤ) + ((C x ∩ R.biUnion C).card : ℤ) =
        ((C x).card : ℤ) + ((R.biUnion C).card : ℤ) := by
      exact_mod_cast Finset.card_union_add_card_inter (C x) (R.biUnion C)
    have h_choose : ((insert x R).card.choose 2 : ℕ) = R.card.choose 2 + R.card := by
      rw [Finset.card_insert_of_notMem hx, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [Finset.biUnion_insert, Finset.sum_insert hx, h_choose]
    push_cast
    linarith

private noncomputable def pairCircleWith
    (x : EuclideanSpace ℝ (Fin 2))
    (e : Finset (EuclideanSpace ℝ (Fin 2))) :
    EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) := by
  classical exact
    if h : ∃ a b : EuclideanSpace ℝ (Fin 2), a ≠ b ∧ e = {a, b} then
      circumcircle x h.choose h.choose_spec.choose
    else
      ⟨0, 0⟩

private lemma pairCircleWith_pair
    (x : EuclideanSpace ℝ (Fin 2))
    {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    (hnc : ¬ Collinear ℝ ({x, a, b} : Set (EuclideanSpace ℝ (Fin 2)))) :
    pairCircleWith x ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) = circumcircle x a b := by
  classical
  have hex : ∃ u v : EuclideanSpace ℝ (Fin 2),
      u ≠ v ∧ ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) = {u, v} := ⟨a, b, hab, rfl⟩
  simp only [pairCircleWith, hex, ↓reduceDIte]
  let u := hex.choose
  let v := hex.choose_spec.choose
  have huv_fin : ({u, v} : Finset (EuclideanSpace ℝ (Fin 2))) = {a, b} :=
    hex.choose_spec.choose_spec.2.symm
  have huv_set : ({x, u, v} : Set (EuclideanSpace ℝ (Fin 2))) = {x, a, b} := by
    have hcoe := congrArg
      (fun s : Finset (EuclideanSpace ℝ (Fin 2)) ↦ (s : Set (EuclideanSpace ℝ (Fin 2)))) huv_fin
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      congrArg (insert x) hcoe
  have hnc' : ¬ Collinear ℝ ({x, u, v} : Set (EuclideanSpace ℝ (Fin 2))) := huv_set ▸ hnc
  obtain ⟨hx', hu', hv'⟩ := mem_circumcircle_of_not_collinear hnc'
  have hsub : ({x, a, b} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ circumcircle x u v := by
    rw [← huv_set]
    intro z hz
    rcases hz with rfl | rfl | rfl <;> assumption
  change circumcircle x u v = circumcircle x a b
  exact eq_circumcircle_of_mem hnc
    (hsub (Set.mem_insert x _))
    (hsub (Set.mem_insert_of_mem x (Set.mem_insert a _)))
    (hsub (Set.mem_insert_of_mem x (Set.mem_insert_of_mem a (Set.mem_singleton b))))

private lemma carrier_biUnion_bound
    [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    [DecidableEq (EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))]
    [∀ s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
      DecidablePred fun x : EuclideanSpace ℝ (Fin 2) ↦ x ∈ s]
    {P K : Finset (EuclideanSpace ℝ (Fin 2))}
    (hKP : K ⊆ P) {k G_card : ℕ} (hk : K.card = k)
    (C : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))))
    (hC_card : ∀ x ∈ P \ K, G_card ≤ (C x).card)
    (hC_mem : ∀ x ∈ P \ K, ∀ s ∈ C x, x ∈ s)
    (hC_two : ∀ x ∈ P \ K, ∀ s ∈ C x, (K.filter (· ∈ s)).card = 2)
    (hC_inj : ∀ x ∈ P \ K, Set.InjOn (fun s ↦ K.filter (· ∈ s))
      (↑(C x) : Set (EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))))) :
    (((P.card - k : ℕ) : ℤ) * (G_card : ℤ) -
        (((P.card - k).choose 2 : ℕ) : ℤ) * ((k / 2 : ℕ) : ℤ)) ≤
      (((P \ K).biUnion C).card : ℤ) := by
  set R := P \ K
  have hR_card : R.card = P.card - k := by rw [Finset.card_sdiff_of_subset hKP, hk]
  have hinter : ∀ x₁ ∈ R, ∀ x₂ ∈ R, x₁ ≠ x₂ → (C x₁ ∩ C x₂).card ≤ k / 2 := by
    intro x₁ hx₁ x₂ hx₂ hx12
    set I := C x₁ ∩ C x₂
    set F := I.image fun s ↦ K.filter (· ∈ s)
    have hF_sub : ∀ e ∈ F, e ⊆ K := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨s, _, rfl⟩
      exact Finset.filter_subset _ _
    have hF_card : ∀ e ∈ F, e.card = 2 := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨s, hs, rfl⟩
      exact hC_two x₁ hx₁ s (Finset.mem_inter.mp hs).1
    have hF_disj : Set.PairwiseDisjoint (F : Set (Finset (EuclideanSpace ℝ (Fin 2)))) id := by
      rintro e₁ he₁ e₂ he₂ he12
      rcases Finset.mem_coe.mp he₁ |> Finset.mem_image.mp with ⟨s₁, hs₁, rfl⟩
      rcases Finset.mem_coe.mp he₂ |> Finset.mem_image.mp with ⟨s₂, hs₂, rfl⟩
      have hs12 : s₁ ≠ s₂ := fun h ↦ he12 (congrArg (fun s ↦ K.filter (· ∈ s)) h)
      have hx1K : x₁ ∉ K := (Finset.mem_sdiff.mp hx₁).2
      have hx2K : x₂ ∉ K := (Finset.mem_sdiff.mp hx₂).2
      have hx1_s1 : x₁ ∈ s₁ := hC_mem x₁ hx₁ s₁ (Finset.mem_inter.mp hs₁).1
      have hx2_s1 : x₂ ∈ s₁ := hC_mem x₂ hx₂ s₁ (Finset.mem_inter.mp hs₁).2
      have hx1_s2 : x₁ ∈ s₂ := hC_mem x₁ hx₁ s₂ (Finset.mem_inter.mp hs₂).1
      have hx2_s2 : x₂ ∈ s₂ := hC_mem x₂ hx₂ s₂ (Finset.mem_inter.mp hs₂).2
      dsimp only [Function.onFun, id]
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      rw [Finset.mem_filter] at hc₁ hc₂
      rcases eq_or_eq_of_mem_sphere_of_mem_sphere hs12 hx12
        hx1_s1 hx2_s1 hc₁.2 hx1_s2 hx2_s2 hc₂.2 with rfl | rfl
      · exact hx1K hc₁.1
      · exact hx2K hc₁.1
    have h2F : 2 * F.card ≤ k :=
      hk ▸ two_mul_card_le_of_pairwiseDisjoint_card_eq_two hF_sub hF_card hF_disj
    have hI_inj : Set.InjOn (fun s ↦ K.filter (· ∈ s)) (I : Set _) :=
      (hC_inj x₁ hx₁).mono Finset.inter_subset_left
    have hFI : F.card = I.card := Finset.card_image_of_injOn hI_inj
    omega
  have hunion := card_biUnion_ge_sum_sub R C (k / 2) hinter
  have hsum : (R.card : ℤ) * (G_card : ℤ) ≤ ∑ x ∈ R, ((C x).card : ℤ) := by
    have h1 : ∑ _x ∈ R, G_card ≤ ∑ x ∈ R, (C x).card :=
      Finset.sum_le_sum fun x hx ↦ hC_card x hx
    simp only [Finset.sum_const, smul_eq_mul] at h1
    exact_mod_cast h1
  rw [hR_card] at hunion hsum
  linarith

private lemma pair_unpack_mem
    {a : EuclideanSpace ℝ (Fin 2)} {e : Finset (EuclideanSpace ℝ (Fin 2))}
    (he : e.card = 2) (ha : a ∈ e) :
    ∃ b : EuclideanSpace ℝ (Fin 2), a ≠ b ∧ e = {a, b} := by
  obtain ⟨u, v, huv, he_eq⟩ := Finset.card_eq_two.mp he
  subst he_eq
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨v, huv, rfl⟩
  · exact ⟨u, huv.symm, Finset.pair_comm u a⟩

/-- General carrier lower-bound estimate for an admissible configuration containing a `k`-point
circle (`k ≥ 3`) or a `k`-point line (`k ≥ 2`). -/
theorem determinedCirclesCount_ge_carrierBound
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsAdmissible P) {k : ℕ}
    (hk : (∃ s, 3 ≤ k ∧ circlePointCount P s = k) ∨
      (∃ ℓ, IsPlanarLine ℓ ∧ 2 ≤ k ∧ linePointCount P ℓ = k)) :
    (1 : ℤ) + ((P.card - k : ℕ) : ℤ) * (k.choose 2 : ℤ) -
        (((P.card - k + 1).choose 2 : ℕ) : ℤ) * (k / 2 : ℤ) ≤
      determinedCirclesCount P := by
  classical
  have hcop : Coplanar ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) := coplanar_plane _
  have hdiv_cast : ((k / 2 : ℕ) : ℤ) = (k : ℤ) / 2 := by omega
  have h_choose_r : ((P.card - k + 1).choose 2 : ℕ) = (P.card - k).choose 2 + (P.card - k) := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  rcases hk with ⟨s₀, hk3, hscnt⟩ | ⟨ℓ₀, hℓ₀, hk2, hℓcnt⟩
  · obtain ⟨_, hs₀_det⟩ :=
      mem_determinedCircles_of_three_le_circlePointCount (hscnt ▸ hk3)
    set K := P.filter (· ∈ s₀)
    have hKP : K ⊆ P := Finset.filter_subset _ _
    have hkK : K.card = k := (circlePointCount_def P s₀).symm.trans hscnt
    have hK_lt : k < P.card := by
      by_contra hge
      have hle : P.card ≤ K.card := by omega
      have hPK : P = K := (Finset.eq_of_subset_of_card_le hKP hle).symm
      exact hP.2 ⟨EuclideanGeometry.cospherical_iff_exists_sphere.mpr
        ⟨s₀, fun x hx ↦ (Finset.mem_filter.mp (hPK ▸ hx)).2⟩, hcop⟩
    set U := K.powersetCard 2
    let good : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2)) → Prop :=
      fun x e ↦ ∃ a b : EuclideanSpace ℝ (Fin 2),
        a ≠ b ∧ e = {a, b} ∧ ¬ Collinear ℝ ({x, a, b} : Set (EuclideanSpace ℝ (Fin 2)))
    let C : EuclideanSpace ℝ (Fin 2) →
        Finset (EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) :=
      fun x ↦ (U.filter (good x)).image (pairCircleWith x)
    have he_pair : ∀ x ∈ P \ K, ∀ e ∈ U.filter (good x),
        pairCircleWith x e ∈ determinedCircles P ∧
          x ∈ pairCircleWith x e ∧
          K.filter (· ∈ pairCircleWith x e) = e := by
      intro x hx e he
      have hxP : x ∈ P := (Finset.mem_sdiff.mp hx).1
      have hxs₀ : x ∉ s₀ := fun h ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxP, h⟩)
      obtain ⟨heU, a, b, hab, rfl, hnc⟩ := Finset.mem_filter.mp he
      have he_sub := (Finset.mem_powersetCard.mp heU).1
      have haK : a ∈ K := he_sub (Finset.mem_insert_self a {b})
      have hbK : b ∈ K := he_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      rw [pairCircleWith_pair x hab hnc]
      set s' := circumcircle x a b
      obtain ⟨hxs', has', hbs'⟩ := mem_circumcircle_of_not_collinear hnc
      refine ⟨mem_determinedCircles_iff.mpr
        ⟨x, hxP, a, hKP haK, b, hKP hbK, hnc, hxs', has', hbs'⟩, hxs', ?_⟩
      have hs'_ne : s' ≠ s₀ := fun h ↦ hxs₀ (h ▸ hxs')
      ext c
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hcK, hcs'⟩
        exact eq_or_eq_of_mem_sphere_of_mem_sphere hs'_ne hab has' hbs' hcs'
          (Finset.mem_filter.mp haK).2 (Finset.mem_filter.mp hbK).2 (Finset.mem_filter.mp hcK).2
      · rintro (rfl | rfl)
        · exact ⟨haK, has'⟩
        · exact ⟨hbK, hbs'⟩
    have hC_sub : ∀ x ∈ P \ K, C x ⊆ determinedCircles P := fun x hx s' hs' ↦ by
      rcases Finset.mem_image.mp hs' with ⟨e, he, rfl⟩; exact (he_pair x hx e he).1
    have hC_mem : ∀ x ∈ P \ K, ∀ s' ∈ C x, x ∈ s' := fun x hx s' hs' ↦ by
      rcases Finset.mem_image.mp hs' with ⟨e, he, rfl⟩; exact (he_pair x hx e he).2.1
    have hC_two : ∀ x ∈ P \ K, ∀ s' ∈ C x, (K.filter (· ∈ s')).card = 2 := fun x hx s' hs' ↦ by
      rcases Finset.mem_image.mp hs' with ⟨e, he, rfl⟩
      rw [(he_pair x hx e he).2.2]
      exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
    have hC_inj : ∀ x ∈ P \ K, Set.InjOn (fun s' ↦ K.filter (· ∈ s'))
        (↑(C x) : Set (EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))) := by
      intro x hx s₁ hs₁ s₂ hs₂ hfilt
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hs₁) with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hs₂) with ⟨e₂, he₂, rfl⟩
      dsimp only at hfilt
      rw [(he_pair x hx e₁ he₁).2.2, (he_pair x hx e₂ he₂).2.2] at hfilt
      rw [hfilt]
    have hC_card : ∀ x ∈ P \ K, k.choose 2 - k / 2 ≤ (C x).card := by
      intro x hx
      have hxK : x ∉ K := (Finset.mem_sdiff.mp hx).2
      have hinj_e : Set.InjOn (pairCircleWith x) (U.filter (good x) : Set _) := by
        intro e₁ he₁ e₂ he₂ heq
        rw [← (he_pair x hx e₁ he₁).2.2, ← (he_pair x hx e₂ he₂).2.2, heq]
      rw [Finset.card_image_of_injOn hinj_e]
      set B := U \ U.filter (good x)
      have hB_sub : ∀ e ∈ B, e ⊆ K := fun e he ↦
        (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).1
      have hB_card : ∀ e ∈ B, e.card = 2 := fun e he ↦
        (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp he).1).2
      have hB_mem_line : ∀ e ∈ B, ∀ a b : EuclideanSpace ℝ (Fin 2),
          a ≠ b → e = {a, b} → b ∈ affineSpan ℝ ({x, a} : Set (EuclideanSpace ℝ (Fin 2))) := by
        intro e he a b hab he_eq
        have haK : a ∈ K := hB_sub e he (he_eq ▸ Finset.mem_insert_self a {b})
        rw [Finset.mem_sdiff, Finset.mem_filter] at he
        have hcol : Collinear ℝ ({x, a, b} : Set (EuclideanSpace ℝ (Fin 2))) := by
          by_contra hnc
          exact he.2 ⟨he.1, a, b, hab, he_eq, hnc⟩
        have hxa : x ≠ a := fun h ↦ hxK (h ▸ haK)
        let ℓ := affineSpan ℝ ({x, a} : Set (EuclideanSpace ℝ (Fin 2)))
        obtain ⟨m, hm, hsub⟩ := (collinear_iff_exists_isPlanarLine _).mp hcol
        have hm_eq : m = ℓ := hm.eq_of_mem_of_mem (isPlanarLine_affineSpan_pair hxa) hxa
          (hsub (Set.mem_insert x _))
          (hsub (Set.mem_insert_of_mem x (Set.mem_insert a _)))
          (left_mem_affineSpan_pair ℝ x a) (right_mem_affineSpan_pair ℝ x a)
        change b ∈ ℓ
        rw [← hm_eq]
        exact hsub (Set.mem_insert_of_mem x (Set.mem_insert_of_mem a (Set.mem_singleton b)))
      have hB_disj : Set.PairwiseDisjoint (B : Set (Finset (EuclideanSpace ℝ (Fin 2)))) id := by
        rintro e₁ he₁ e₂ he₂ he12
        change Disjoint e₁ e₂
        rw [Finset.disjoint_left]
        intro a ha₁ ha₂
        have he₁B := Finset.mem_coe.mp he₁
        have he₂B := Finset.mem_coe.mp he₂
        obtain ⟨b₁, hab₁, rfl⟩ := pair_unpack_mem (hB_card e₁ he₁B) ha₁
        obtain ⟨b₂, hab₂, rfl⟩ := pair_unpack_mem (hB_card e₂ he₂B) ha₂
        have hxa : x ≠ a := fun h ↦ hxK (h ▸ hB_sub _ he₁B ha₁)
        let ℓ := affineSpan ℝ ({x, a} : Set (EuclideanSpace ℝ (Fin 2)))
        have hb₁ℓ : b₁ ∈ ℓ := hB_mem_line _ he₁B a b₁ hab₁ rfl
        have hb₂ℓ : b₂ ∈ ℓ := hB_mem_line _ he₂B a b₂ hab₂ rfl
        have haK : a ∈ K := hB_sub _ he₁B ha₁
        have hb₁K : b₁ ∈ K :=
          hB_sub _ he₁B (Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁))
        have hb₂K : b₂ ∈ K :=
          hB_sub _ he₂B (Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂))
        have hb12 : b₁ = b₂ := by
          rcases (isPlanarLine_affineSpan_pair hxa).inter_sphere_card_le_two
            (right_mem_affineSpan_pair ℝ x a) hb₁ℓ hb₂ℓ
            (Finset.mem_filter.mp haK).2
            (Finset.mem_filter.mp hb₁K).2
            (Finset.mem_filter.mp hb₂K).2 with h | h | h
          · exact (hab₁ h).elim
          · exact (hab₂ h).elim
          · exact h
        exact he12 (hb12 ▸ rfl)
      have h2B : 2 * B.card ≤ k :=
        hkK ▸ two_mul_card_le_of_pairwiseDisjoint_card_eq_two hB_sub hB_card hB_disj
      have hU_card : U.card = k.choose 2 := by rw [Finset.card_powersetCard, hkK]
      have hfilt_card : (U.filter (good x)).card + B.card = U.card := by
        rw [← Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (good x) U), add_comm]
      omega
    have hbi := carrier_biUnion_bound hKP hkK C hC_card hC_mem hC_two hC_inj
    have hs₀_not_mem : s₀ ∉ (P \ K).biUnion C := by
      rw [Finset.mem_biUnion]
      rintro ⟨x, hx, hs'⟩
      have hxP : x ∈ P := (Finset.mem_sdiff.mp hx).1
      have hxs₀ : x ∉ s₀ := fun h ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxP, h⟩)
      exact hxs₀ (hC_mem x hx s₀ hs')
    have hdet_sub : insert s₀ ((P \ K).biUnion C) ⊆ determinedCircles P :=
      Finset.insert_subset_iff.mpr ⟨hs₀_det, Finset.biUnion_subset.mpr hC_sub⟩
    have hdet_card : 1 + ((P \ K).biUnion C).card ≤ determinedCirclesCount P := by
      rw [determinedCirclesCount_def, add_comm 1 _, ← Finset.card_insert_of_notMem hs₀_not_mem]
      exact Finset.card_le_card hdet_sub
    have hle_choose : k / 2 ≤ k.choose 2 := by
      rw [Nat.choose_two_right]
      exact Nat.div_le_div_right (Nat.le_mul_of_pos_right k (by omega))
    have hsub_cast : ((k.choose 2 - k / 2 : ℕ) : ℤ) = (k.choose 2 : ℤ) - ((k / 2 : ℕ) : ℤ) := by
      omega
    have hdet_z : (1 : ℤ) + (((P \ K).biUnion C).card : ℤ) ≤ determinedCirclesCount P := by
      exact_mod_cast hdet_card
    rw [hsub_cast, hdiv_cast] at hbi
    rw [h_choose_r]
    push_cast
    linarith
  · set K := P.filter (· ∈ ℓ₀)
    have hKP : K ⊆ P := Finset.filter_subset _ _
    have hkK : K.card = k := (linePointCount_def P ℓ₀).symm.trans hℓcnt
    have hK_lt : k < P.card := by
      by_contra hge
      have hle : P.card ≤ K.card := by omega
      have hPK : P = K := (Finset.eq_of_subset_of_card_le hKP hle).symm
      have hPsub : (P : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ℓ₀ := fun x hx ↦ by
        rw [hPK] at hx
        exact (Finset.mem_filter.mp hx).2
      exact hP.1 (hℓ₀.collinear.subset hPsub)
    set U := K.powersetCard 2
    let C : EuclideanSpace ℝ (Fin 2) →
        Finset (EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) :=
      fun x ↦ U.image (pairCircleWith x)
    have he_pair : ∀ x ∈ P \ K, ∀ e ∈ U,
        pairCircleWith x e ∈ determinedCircles P ∧
          x ∈ pairCircleWith x e ∧
          K.filter (· ∈ pairCircleWith x e) = e := by
      intro x hx e heU
      have hxP : x ∈ P := (Finset.mem_sdiff.mp hx).1
      have hxℓ₀ : x ∉ ℓ₀ := fun h ↦ (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxP, h⟩)
      obtain ⟨he_sub, he_card⟩ := Finset.mem_powersetCard.mp heU
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he_card
      have haK : a ∈ K := he_sub (Finset.mem_insert_self a {b})
      have hbK : b ∈ K := he_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      have haℓ₀ : a ∈ ℓ₀ := (Finset.mem_filter.mp haK).2
      have hbℓ₀ : b ∈ ℓ₀ := (Finset.mem_filter.mp hbK).2
      have hnc : ¬ Collinear ℝ ({x, a, b} : Set (EuclideanSpace ℝ (Fin 2))) := by
        intro hcol
        obtain ⟨m, hm, hsub⟩ := (collinear_iff_exists_isPlanarLine _).mp hcol
        have hm_eq : m = ℓ₀ := hm.eq_of_mem_of_mem hℓ₀ hab
          (hsub (Set.mem_insert_of_mem x (Set.mem_insert a _)))
          (hsub (Set.mem_insert_of_mem x (Set.mem_insert_of_mem a (Set.mem_singleton b))))
          haℓ₀ hbℓ₀
        exact hxℓ₀ (hm_eq ▸ hsub (Set.mem_insert x _))
      rw [pairCircleWith_pair x hab hnc]
      obtain ⟨hxs', has', hbs'⟩ := mem_circumcircle_of_not_collinear hnc
      refine ⟨mem_determinedCircles_iff.mpr
        ⟨x, hxP, a, hKP haK, b, hKP hbK, hnc, hxs', has', hbs'⟩, hxs', ?_⟩
      ext c
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hcK, hcs'⟩
        rcases hℓ₀.inter_sphere_card_le_two haℓ₀ hbℓ₀
          (Finset.mem_filter.mp hcK).2 has' hbs' hcs' with h | h | h
        · exact (hab h).elim
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      · rintro (rfl | rfl)
        · exact ⟨haK, has'⟩
        · exact ⟨hbK, hbs'⟩
    have hC_sub : ∀ x ∈ P \ K, C x ⊆ determinedCircles P := fun x hx s' hs' ↦ by
      rcases Finset.mem_image.mp hs' with ⟨e, he, rfl⟩; exact (he_pair x hx e he).1
    have hC_mem : ∀ x ∈ P \ K, ∀ s' ∈ C x, x ∈ s' := fun x hx s' hs' ↦ by
      rcases Finset.mem_image.mp hs' with ⟨e, he, rfl⟩; exact (he_pair x hx e he).2.1
    have hC_two : ∀ x ∈ P \ K, ∀ s' ∈ C x, (K.filter (· ∈ s')).card = 2 := fun x hx s' hs' ↦ by
      rcases Finset.mem_image.mp hs' with ⟨e, he, rfl⟩
      rw [(he_pair x hx e he).2.2]; exact (Finset.mem_powersetCard.mp he).2
    have hC_inj : ∀ x ∈ P \ K, Set.InjOn (fun s' ↦ K.filter (· ∈ s'))
        (↑(C x) : Set (EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))) := by
      intro x hx s₁ hs₁ s₂ hs₂ hfilt
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hs₁) with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hs₂) with ⟨e₂, he₂, rfl⟩
      dsimp only at hfilt
      rw [(he_pair x hx e₁ he₁).2.2, (he_pair x hx e₂ he₂).2.2] at hfilt; rw [hfilt]
    have hC_card : ∀ x ∈ P \ K, k.choose 2 ≤ (C x).card := fun x hx ↦ by
      have hinj_e : Set.InjOn (pairCircleWith x) (U : Set _) := fun e₁ he₁ e₂ he₂ heq ↦ by
        rw [← (he_pair x hx e₁ he₁).2.2, ← (he_pair x hx e₂ he₂).2.2, heq]
      rw [Finset.card_image_of_injOn hinj_e, Finset.card_powersetCard, hkK]
    have hbi := carrier_biUnion_bound hKP hkK C hC_card hC_mem hC_two hC_inj
    have hdet_z : (((P \ K).biUnion C).card : ℤ) ≤ determinedCirclesCount P := by
      exact_mod_cast (determinedCirclesCount_def P ▸
        Finset.card_le_card (Finset.biUnion_subset.mpr hC_sub))
    have hr1 : (1 : ℤ) ≤ ((P.card - k : ℕ) : ℤ) := by omega
    have hk_half : (1 : ℤ) ≤ (k : ℤ) / 2 := by omega
    have hmul : (1 : ℤ) ≤ ((P.card - k : ℕ) : ℤ) * ((k : ℤ) / 2) := by nlinarith
    rw [h_choose_r]; push_cast; rw [hdiv_cast] at hbi; linarith

private lemma carrier_le_card_of_isAdmissible
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsAdmissible P) {k : ℕ}
    (hk : (∃ s, 3 ≤ k ∧ circlePointCount P s = k) ∨
      (∃ ℓ, IsPlanarLine ℓ ∧ 2 ≤ k ∧ linePointCount P ℓ = k)) :
    k < P.card := by
  classical
  have hcop : Coplanar ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) := coplanar_plane _
  rcases hk with ⟨s, _, hscnt⟩ | ⟨ℓ, hℓ, _, hℓcnt⟩
  · by_contra hge
    have hle : P.card ≤ (P.filter (· ∈ s)).card := by rw [← circlePointCount_def, hscnt]; omega
    have hPK : P = P.filter (· ∈ s) :=
      (Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hle).symm
    exact hP.2 ⟨EuclideanGeometry.cospherical_iff_exists_sphere.mpr
      ⟨s, fun x hx ↦ (Finset.mem_filter.mp (hPK ▸ hx)).2⟩, hcop⟩
  · by_contra hge
    have hle : P.card ≤ (P.filter (· ∈ ℓ)).card := by rw [← linePointCount_def, hℓcnt]; omega
    have hPK : P = P.filter (· ∈ ℓ) :=
      (Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hle).symm
    exact hP.1 (hℓ.collinear.subset fun x hx ↦ (Finset.mem_filter.mp (hPK ▸ hx)).2)

private lemma two_mul_choose_two_int (m : ℕ) :
    2 * ((m.choose 2 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  rw [Nat.choose_two_right]
  have hdvd : 2 ∣ m * (m - 1) := Nat.even_mul_pred_self m |>.two_dvd
  have h2 : ((2 * (m * (m - 1) / 2) : ℕ) : ℤ) = ((m * (m - 1) : ℕ) : ℤ) :=
    congrArg Nat.cast (Nat.mul_div_cancel' hdvd)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · push_cast [hm] at h2 ⊢
    exact h2

/-- Polynomial carrier lower-bound estimate `4 + (n - k) * k * (3 * k - n - 3) ≤ 4 * C(P)`. -/
theorem four_mul_determinedCirclesCount_ge_carrierPoly
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsAdmissible P) {k : ℕ}
    (hk : (∃ s, 3 ≤ k ∧ circlePointCount P s = k) ∨
      (∃ ℓ, IsPlanarLine ℓ ∧ 2 ≤ k ∧ linePointCount P ℓ = k)) :
    (4 : ℤ) + ((P.card : ℤ) - k) * k * (3 * k - (P.card : ℤ) - 3) ≤
      4 * (determinedCirclesCount P : ℤ) := by
  have hk_lt : k < P.card := carrier_le_card_of_isAdmissible hP hk
  have hbound := determinedCirclesCount_ge_carrierBound hP hk
  have h4 : (4 : ℤ) + 4 * (((P.card - k : ℕ) : ℤ) * (k.choose 2 : ℤ)) -
      4 * ((((P.card - k + 1).choose 2 : ℕ) : ℤ) * ((k : ℤ) / 2)) ≤
      4 * (determinedCirclesCount P : ℤ) := by linarith
  have hk_cast : ((P.card - k : ℕ) : ℤ) = (P.card : ℤ) - (k : ℤ) := by
    rw [Nat.cast_sub hk_lt.le]
  have hk1_cast : ((P.card - k + 1 : ℕ) : ℤ) = (P.card : ℤ) - (k : ℤ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one, hk_cast]
  have hterm1 : 4 * (((P.card - k : ℕ) : ℤ) * (k.choose 2 : ℤ)) =
      2 * ((P.card : ℤ) - k) * ((k : ℤ) * ((k : ℤ) - 1)) := by
    calc 4 * (((P.card - k : ℕ) : ℤ) * (k.choose 2 : ℤ))
        = 2 * ((P.card - k : ℕ) : ℤ) * (2 * ((k.choose 2 : ℕ) : ℤ)) := by ring
      _ = 2 * ((P.card : ℤ) - k) * ((k : ℤ) * ((k : ℤ) - 1)) := by
          rw [hk_cast, two_mul_choose_two_int]
  have hterm2 : 4 * ((((P.card - k + 1).choose 2 : ℕ) : ℤ) * ((k : ℤ) / 2)) =
      ((P.card : ℤ) - k + 1) * ((P.card : ℤ) - k) * (2 * ((k : ℤ) / 2)) := by
    calc 4 * ((((P.card - k + 1).choose 2 : ℕ) : ℤ) * ((k : ℤ) / 2))
        = (2 * (((P.card - k + 1).choose 2 : ℕ) : ℤ)) * (2 * ((k : ℤ) / 2)) := by ring
      _ = ((P.card : ℤ) - k + 1) * ((P.card : ℤ) - k) * (2 * ((k : ℤ) / 2)) := by
          rw [two_mul_choose_two_int (P.card - k + 1), hk1_cast]
          ring
  have hhalf : 2 * ((k : ℤ) / 2) ≤ (k : ℤ) := by omega
  have hnonneg : (0 : ℤ) ≤ ((P.card : ℤ) - (k : ℤ) + 1) * ((P.card : ℤ) - (k : ℤ)) := by
    have h1 : (0 : ℤ) ≤ (P.card : ℤ) - (k : ℤ) := by omega
    nlinarith
  have hmul_half : ((P.card : ℤ) - (k : ℤ) + 1) * ((P.card : ℤ) - (k : ℤ)) *
      (2 * ((k : ℤ) / 2)) ≤
      ((P.card : ℤ) - (k : ℤ) + 1) * ((P.card : ℤ) - (k : ℤ)) * (k : ℤ) :=
    mul_le_mul_of_nonneg_left hhalf hnonneg
  rw [hterm1, hterm2] at h4
  nlinarith

/-- For an admissible `8`-point configuration with a `k`-point line or circle (`k ≥ 5`), at least
`19` circles are determined. -/
theorem nineteen_le_determinedCirclesCount_of_five_le_carrier
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsAdmissible P)
    (hcard : P.card = 8) {k : ℕ} (hk5 : 5 ≤ k)
    (hk : (∃ s, circlePointCount P s = k) ∨
      (∃ ℓ, IsPlanarLine ℓ ∧ linePointCount P ℓ = k)) :
    19 ≤ determinedCirclesCount P := by
  have hk' : (∃ s, 3 ≤ k ∧ circlePointCount P s = k) ∨
      (∃ ℓ, IsPlanarLine ℓ ∧ 2 ≤ k ∧ linePointCount P ℓ = k) := by
    rcases hk with ⟨s, hs⟩ | ⟨ℓ, hℓ, hℓcnt⟩
    · exact Or.inl ⟨s, by omega, hs⟩
    · exact Or.inr ⟨ℓ, hℓ, by omega, hℓcnt⟩
  have hk_lt : k < P.card := carrier_le_card_of_isAdmissible hP hk'
  have hbound := determinedCirclesCount_ge_carrierBound hP hk'
  rw [hcard] at hbound
  rcases (by omega : k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl <;>
    · simp only [Nat.choose_two_right] at hbound
      norm_num at hbound
      omega

/-- For an admissible configuration of `n ≥ 15` points having a line or circle with `k > n / 2`
points, at least `upperBoundCircles n` circles are determined. -/
theorem upperBoundCircles_le_of_carrier
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsAdmissible P)
    (hcard : 15 ≤ P.card) {k : ℕ} (hk_half : P.card < 2 * k)
    (hk : (∃ s, circlePointCount P s = k) ∨
      (∃ ℓ, IsPlanarLine ℓ ∧ linePointCount P ℓ = k)) :
    upperBoundCircles P.card ≤ determinedCirclesCount P := by
  have hk' : (∃ s, 3 ≤ k ∧ circlePointCount P s = k) ∨
      (∃ ℓ, IsPlanarLine ℓ ∧ 2 ≤ k ∧ linePointCount P ℓ = k) := by
    rcases hk with ⟨s, hs⟩ | ⟨ℓ, hℓ, hℓcnt⟩
    · exact Or.inl ⟨s, by omega, hs⟩
    · exact Or.inr ⟨ℓ, hℓ, by omega, hℓcnt⟩
  have hk_lt : k < P.card := carrier_le_card_of_isAdmissible hP hk'
  have hle_1 : (P.card - 1) / 2 ≤ 1 + (P.card - 1).choose 2 := by
    rw [Nat.choose_two_right]
    have hpos : 0 < P.card - 1 - 1 := by omega
    have hmul := Nat.div_le_div_right (c := 2) (Nat.le_mul_of_pos_right (P.card - 1) hpos)
    omega
  rcases Nat.eq_or_lt_of_le (Nat.le_pred_of_lt hk_lt) with hk_eq | hk_le
  · have hk_pred : k = P.card - 1 := hk_eq
    have hbound := determinedCirclesCount_ge_carrierBound hP hk'
    have hsub : P.card - k = 1 := by omega
    have hc11 : (1 + 1).choose 2 = 1 := rfl
    rw [hsub, hc11] at hbound
    have hup : (upperBoundCircles P.card : ℤ) =
        (1 : ℤ) + (1 : ℤ) * (k.choose 2 : ℤ) - (1 : ℤ) * ((k : ℤ) / 2) := by
      rw [upperBoundCircles_def]
      push_cast [hle_1]
      rw [← hk_pred]
      ring
    simp only [Nat.cast_one] at hbound
    have hle_z : (upperBoundCircles P.card : ℤ) ≤ (determinedCirclesCount P : ℤ) := by linarith
    exact_mod_cast hle_z
  · have hk_le' : k < P.card - 1 := hk_le
    have hpoly := four_mul_determinedCirclesCount_ge_carrierPoly hP hk'
    have h4up : 4 * (upperBoundCircles P.card : ℤ) ≤
        (4 : ℤ) + 2 * ((P.card : ℤ) - 1) * ((P.card : ℤ) - 3) + 2 := by
      rw [upperBoundCircles_def]
      push_cast [hle_1]
      have hch : 2 * (((P.card - 1).choose 2 : ℕ) : ℤ) =
          ((P.card : ℤ) - 1) * ((P.card : ℤ) - 2) := by
        rw [two_mul_choose_two_int (P.card - 1), Nat.cast_sub (by omega), Nat.cast_one]
        ring
      have hdiv : (P.card : ℤ) - 2 ≤ 2 * (((P.card - 1 : ℕ) : ℤ) / 2) := by omega
      calc 4 * (1 + (((P.card - 1).choose 2 : ℕ) : ℤ) - ((P.card - 1 : ℕ) : ℤ) / 2)
          = 4 + 2 * (2 * (((P.card - 1).choose 2 : ℕ) : ℤ)) -
              2 * (2 * (((P.card - 1 : ℕ) : ℤ) / 2)) := by ring
        _ ≤ 4 + 2 * (((P.card : ℤ) - 1) * ((P.card : ℤ) - 2)) -
              2 * ((P.card : ℤ) - 2) := by rw [hch]; linarith
        _ = 4 + 2 * ((P.card : ℤ) - 1) * ((P.card : ℤ) - 3) + 2 := by ring
    have hdiff_id :
        4 * (((P.card : ℤ) - k) * k * (3 * k - (P.card : ℤ) - 3) -
            2 * ((P.card : ℤ) - 1) * ((P.card : ℤ) - 3)) =
        ((P.card : ℤ) - 1 - k) * (((P.card : ℤ) - 1) * ((P.card : ℤ) - 15) +
          (2 * (k : ℤ) - P.card - 1) * (4 * (P.card : ℤ) - 6 +
            3 * (2 * (k : ℤ) - P.card - 1))) := by ring
    have hu : (0 : ℤ) ≤ 2 * (k : ℤ) - P.card - 1 := by omega
    have hlin : (0 : ℤ) ≤ 4 * (P.card : ℤ) - 6 + 3 * (2 * (k : ℤ) - P.card - 1) := by omega
    have hprod_u : (0 : ℤ) ≤
        (2 * (k : ℤ) - P.card - 1) * (4 * (P.card : ℤ) - 6 + 3 * (2 * (k : ℤ) - P.card - 1)) :=
      mul_nonneg hu hlin
    rcases (by omega : P.card = 15 ∨ 16 ≤ P.card) with hn15_eq | hn16
    · have h4up15 : 4 * (upperBoundCircles P.card : ℤ) =
          (4 : ℤ) + 2 * ((P.card : ℤ) - 1) * ((P.card : ℤ) - 3) := by
        rw [hn15_eq, upperBoundCircles_def]; simp only [Nat.choose_two_right]; norm_num
      have h4diff : 0 ≤ 4 * (((P.card : ℤ) - k) * k * (3 * k - (P.card : ℤ) - 3) -
          2 * ((P.card : ℤ) - 1) * ((P.card : ℤ) - 3)) := by
        rw [hdiff_id, hn15_eq]
        have h1 : (0 : ℤ) ≤ (15 : ℤ) - 1 - k := by omega
        have h2 : (0 : ℤ) ≤ (2 * (k : ℤ) - 15 - 1) *
            (4 * (15 : ℤ) - 6 + 3 * (2 * (k : ℤ) - 15 - 1)) := by nlinarith
        simpa using mul_nonneg h1 h2
      have hle_z : (upperBoundCircles P.card : ℤ) ≤ (determinedCirclesCount P : ℤ) := by linarith
      exact_mod_cast hle_z
    · have hd : (1 : ℤ) ≤ (P.card : ℤ) - 1 - k := by omega
      have h1 : (14 : ℤ) ≤ ((P.card : ℤ) - 1) * ((P.card : ℤ) - 15) := by nlinarith
      have hsum14 : (14 : ℤ) ≤ ((P.card : ℤ) - 1) * ((P.card : ℤ) - 15) +
          (2 * (k : ℤ) - P.card - 1) * (4 * (P.card : ℤ) - 6 +
            3 * (2 * (k : ℤ) - P.card - 1)) := by linarith
      have h4diff : 14 ≤ 4 * (((P.card : ℤ) - k) * k * (3 * k - (P.card : ℤ) - 3) -
          2 * ((P.card : ℤ) - 1) * ((P.card : ℤ) - 3)) := by rw [hdiff_id]; nlinarith
      have hle_z : (upperBoundCircles P.card : ℤ) ≤ (determinedCirclesCount P : ℤ) := by linarith
      exact_mod_cast hle_z

end CarrierLowerBounds

end Papers.arxiv_2610_18918
