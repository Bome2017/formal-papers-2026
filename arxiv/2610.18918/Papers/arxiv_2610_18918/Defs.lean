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

public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldBMY
public import PaperLib.Geometry.HyperplaneArrangement.Melchior
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Sphere.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Planar Incidence Bridges, Determined Circles, and the Standard Upper Bound

Foundational definitions, Euclidean plane incidence bridges to Melchior's inequality and Langer's
orbifold Bogomolov–Miyaoka–Yau inequality, circle-counting primitives, and the standard
antipodal-pair unit-circle upper bound construction (`f(n) ≤ g(n)`) for Erdős Problem 506 under
standard Lean axioms.

## Main declarations

- **Planar lines and incidence bridges**: `Papers.arxiv_2610_18918.IsPlanarLine`,
  `Papers.arxiv_2610_18918.isPlanarLine_def`, `Papers.arxiv_2610_18918.isPlanarLine_iff`,
  `Papers.arxiv_2610_18918.isPlanarLine_affineSpan_pair`,
  `Papers.arxiv_2610_18918.IsPlanarLine.eq_affineSpan_of_mem`,
  `Papers.arxiv_2610_18918.IsPlanarLine.eq_of_mem_of_mem`,
  `Papers.arxiv_2610_18918.IsPlanarLine.collinear`,
  `Papers.arxiv_2610_18918.collinear_iff_exists_isPlanarLine`,
  `Papers.arxiv_2610_18918.IsPlanarLine.inter_sphere_card_le_two`,
  `Papers.arxiv_2610_18918.linePointCount`, `Papers.arxiv_2610_18918.linePointCount_def`,
  `Papers.arxiv_2610_18918.linePointCount_eq`, `Papers.arxiv_2610_18918.determinedLines`,
  `Papers.arxiv_2610_18918.determinedLines_def`,
  `Papers.arxiv_2610_18918.mem_determinedLines_iff`,
  `Papers.arxiv_2610_18918.lineMultiplicityCount`,
  `Papers.arxiv_2610_18918.lineMultiplicityCount_def`,
  `Papers.arxiv_2610_18918.melchior_inequality_plane`,
  `Papers.arxiv_2610_18918.exists_ordinaryLine_of_not_collinear`,
  `Papers.arxiv_2610_18918.langer_inequality_plane`.
- **Admissibility and determined circles**: `Papers.arxiv_2610_18918.IsAdmissible`,
  `Papers.arxiv_2610_18918.isAdmissible_def`, `Papers.arxiv_2610_18918.isAdmissible_iff`,
  `Papers.arxiv_2610_18918.four_le_card_of_isAdmissible`,
  `Papers.arxiv_2610_18918.existsUnique_circumcircle`,
  `Papers.arxiv_2610_18918.circumcircle`,
  `Papers.arxiv_2610_18918.mem_circumcircle_of_not_collinear`,
  `Papers.arxiv_2610_18918.eq_circumcircle_of_mem`,
  `Papers.arxiv_2610_18918.determinedCircles`,
  `Papers.arxiv_2610_18918.mem_determinedCircles_iff`,
  `Papers.arxiv_2610_18918.mem_determinedCircles_iff_radius_pos`,
  `Papers.arxiv_2610_18918.determinedCirclesCount`,
  `Papers.arxiv_2610_18918.determinedCirclesCount_def`,
  `Papers.arxiv_2610_18918.upperBoundCircles`, `Papers.arxiv_2610_18918.upperBoundCircles_def`,
  `Papers.arxiv_2610_18918.minDeterminedCircles`,
  `Papers.arxiv_2610_18918.minDeterminedCircles_def`.
- **Standard upper bound construction**: `Papers.arxiv_2610_18918.standardConfig`,
  `Papers.arxiv_2610_18918.card_standardConfig`,
  `Papers.arxiv_2610_18918.isAdmissible_standardConfig`,
  `Papers.arxiv_2610_18918.determinedCirclesCount_standardConfig`,
  `Papers.arxiv_2610_18918.minDeterminedCircles_le_of_isAdmissible`,
  `Papers.arxiv_2610_18918.exists_isAdmissible_eq_minDeterminedCircles`,
  `Papers.arxiv_2610_18918.minDeterminedCircles_le_upperBoundCircles`.

## Source correspondence

`main_.tex` (`arXiv:2610.18918v1`, Section 1):

- Admissible point sets, determined circles `C(P)`, `f(n)`, and `g(n)`:
  `IsAdmissible`, `existsUnique_circumcircle`, `circumcircle`, `determinedCircles`,
  `determinedCirclesCount`, `upperBoundCircles`, `minDeterminedCircles`.
- Standard upper bound construction (`\eqref{eq:standard-upper}`):
  `standardConfig`, `card_standardConfig`, `isAdmissible_standardConfig`,
  `determinedCirclesCount_standardConfig`, `minDeterminedCircles_le_upperBoundCircles`.
- Planar Sylvester–Gallai, Melchior, and Langer incidence bridges (used in Sections 2 and 3):
  `melchior_inequality_plane`, `exists_ordinaryLine_of_not_collinear`, `langer_inequality_plane`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_18918

open AffineSubspace

/-! ### Part 1: Planar lines and incidence bridges on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarLines

private lemma finrank_direction_affineSpan_pair_plane
    {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    Module.finrank ℝ
      (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hpq)]

/-- A planar line in `EuclideanSpace ℝ (Fin 2)` is the affine span of two distinct points. -/
def IsPlanarLine (ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ p q : EuclideanSpace ℝ (Fin 2),
    p ≠ q ∧ ℓ = affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `IsPlanarLine`. -/
theorem isPlanarLine_def (ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsPlanarLine ℓ ↔ ∃ p q : EuclideanSpace ℝ (Fin 2),
      p ≠ q ∧ ℓ = affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rfl

/-- Simp and grind characterization of `IsPlanarLine`. -/
@[simp, grind =]
theorem isPlanarLine_iff (ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsPlanarLine ℓ ↔ ∃ p q : EuclideanSpace ℝ (Fin 2),
      p ≠ q ∧ ℓ = affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rfl

/-- The affine span of two distinct points in `EuclideanSpace ℝ (Fin 2)` is a planar line. -/
theorem isPlanarLine_affineSpan_pair {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    IsPlanarLine (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))) :=
  ⟨p, q, hpq, rfl⟩

/-- Any two distinct points on a planar line `ℓ` span `ℓ`. -/
theorem IsPlanarLine.eq_affineSpan_of_mem
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hℓ : IsPlanarLine ℓ)
    {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) (hp : p ∈ ℓ) (hq : q ∈ ℓ) :
    ℓ = affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rcases hℓ with ⟨a, b, hab, rfl⟩
  exact AffineSubspace.ext_of_direction_eq
    (Submodule.eq_of_le_of_finrank_eq
      (AffineSubspace.direction_le (affineSpan_le.mpr (Set.pair_subset hp hq)))
      ((finrank_direction_affineSpan_pair_plane hpq).trans
        (finrank_direction_affineSpan_pair_plane hab).symm)).symm
    ⟨p, hp, left_mem_affineSpan_pair ℝ p q⟩

/-- Two planar lines sharing two distinct points are equal. -/
theorem IsPlanarLine.eq_of_mem_of_mem
    {ℓ₁ ℓ₂ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (h₁ : IsPlanarLine ℓ₁) (h₂ : IsPlanarLine ℓ₂)
    {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q)
    (hp₁ : p ∈ ℓ₁) (hq₁ : q ∈ ℓ₁) (hp₂ : p ∈ ℓ₂) (hq₂ : q ∈ ℓ₂) :
    ℓ₁ = ℓ₂ :=
  (h₁.eq_affineSpan_of_mem hpq hp₁ hq₁).trans (h₂.eq_affineSpan_of_mem hpq hp₂ hq₂).symm

/-- Every planar line is a collinear set of points. -/
theorem IsPlanarLine.collinear
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hℓ : IsPlanarLine ℓ) :
    Collinear ℝ (ℓ : Set (EuclideanSpace ℝ (Fin 2))) := by
  rcases hℓ with ⟨p, q, hpq, rfl⟩
  rw [collinear_iff_finrank_le_one]
  have hdir :
      vectorSpan ℝ (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) =
      (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))).direction :=
    rfl
  rw [hdir, finrank_direction_affineSpan_pair_plane hpq]

/-- A subset of `EuclideanSpace ℝ (Fin 2)` is collinear iff it is contained in a planar line. -/
theorem collinear_iff_exists_isPlanarLine (s : Set (EuclideanSpace ℝ (Fin 2))) :
    Collinear ℝ s ↔
      ∃ ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
        IsPlanarLine ℓ ∧ s ⊆ (ℓ : Set (EuclideanSpace ℝ (Fin 2))) := by
  constructor
  · intro hs
    rcases (collinear_iff_exists_forall_eq_smul_vadd s).mp hs with ⟨p₀, v, hv⟩
    by_cases hv0 : v = 0
    · let q : EuclideanSpace ℝ (Fin 2) := p₀ + !₂[1, 0]
      have hpq : p₀ ≠ q := fun h ↦ by
        have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
        simp [q] at h0
      refine ⟨affineSpan ℝ ({p₀, q} : Set _), isPlanarLine_affineSpan_pair hpq, fun p hp ↦ ?_⟩
      obtain ⟨r, rfl⟩ := hv p hp
      rw [hv0, smul_zero, zero_vadd]
      exact left_mem_affineSpan_pair ℝ p₀ q
    · let q : EuclideanSpace ℝ (Fin 2) := v +ᵥ p₀
      have hpq : p₀ ≠ q := fun h ↦ hv0 (by simpa [q] using h.symm)
      refine ⟨affineSpan ℝ ({p₀, q} : Set _), isPlanarLine_affineSpan_pair hpq, fun p hp ↦ ?_⟩
      obtain ⟨r, rfl⟩ := hv p hp
      refine vadd_mem_of_mem_direction ?_ (left_mem_affineSpan_pair ℝ p₀ q)
      rw [direction_affineSpan, vectorSpan_pair]
      exact Submodule.smul_mem _ r
        (Submodule.mem_span_singleton.mpr ⟨-1, by simp [q]⟩)
  · rintro ⟨ℓ, hℓ, hsub⟩
    exact hℓ.collinear.subset hsub

/-- Any three points lying on both a planar line and a circle have at least two equal. -/
theorem IsPlanarLine.inter_sphere_card_le_two
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} (hℓ : IsPlanarLine ℓ)
    {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))}
    {a b c : EuclideanSpace ℝ (Fin 2)}
    (haℓ : a ∈ ℓ) (hbℓ : b ∈ ℓ) (hcℓ : c ∈ ℓ)
    (has : a ∈ s) (hbs : b ∈ s) (hcs : c ∈ s) :
    a = b ∨ a = c ∨ b = c := by
  by_contra hne
  push Not at hne
  rcases hne with ⟨hab, hac, hbc⟩
  have hcosph : EuclideanGeometry.Cospherical ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) :=
    s.cospherical.subset fun x hx ↦ by rcases hx with rfl | rfl | rfl <;> assumption
  have hind : AffineIndependent ℝ ![a, b, c] :=
    hcosph.affineIndependent_of_ne hab hac hbc
  have hcol : Collinear ℝ (Set.range ![a, b, c]) := by
    refine hℓ.collinear.subset fun x hx ↦ ?_
    rcases Set.mem_range.mp hx with ⟨i, rfl⟩
    fin_cases i <;> assumption
  exact (affineIndependent_iff_not_collinear.mp hind) hcol

/-- Number of points of `P` lying on an affine subspace `ℓ` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def linePointCount
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : ℕ := by
  classical exact (P.filter fun p ↦ p ∈ ℓ).card

/-- Definitional unfolding of `linePointCount`. -/
theorem linePointCount_def
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    [DecidablePred fun p : EuclideanSpace ℝ (Fin 2) ↦ p ∈ ℓ] :
    linePointCount P ℓ = (P.filter fun p ↦ p ∈ ℓ).card := by
  classical
  dsimp only [linePointCount]
  congr 1
  ext p
  simp

/-- Simp and grind equation for `linePointCount`. -/
@[simp, grind =]
theorem linePointCount_eq
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
    [DecidablePred fun p : EuclideanSpace ℝ (Fin 2) ↦ p ∈ ℓ] :
    linePointCount P ℓ = (P.filter fun p ↦ p ∈ ℓ).card :=
  linePointCount_def P ℓ

private lemma two_le_linePointCount_iff
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :
    2 ≤ linePointCount P ℓ ↔
      ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ p ∈ ℓ ∧ q ∈ ℓ := by
  classical
  rw [linePointCount_def, Nat.succ_le_iff, Finset.one_lt_card_iff]
  constructor
  · rintro ⟨p, q, hp, hq, hne⟩
    simp only [Finset.mem_filter] at hp hq
    exact ⟨p, hp.1, q, hq.1, hne, hp.2, hq.2⟩
  · rintro ⟨p, hp, q, hq, hne, hpℓ, hqℓ⟩
    exact ⟨p, q, Finset.mem_filter.mpr ⟨hp, hpℓ⟩, Finset.mem_filter.mpr ⟨hq, hqℓ⟩, hne⟩

/-- Finite set of planar lines spanned by distinct pairs of points in `P`. -/
noncomputable def determinedLines
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) := by
  classical exact P.offDiag.image fun pq ↦
    affineSpan ℝ ({pq.1, pq.2} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `determinedLines`. -/
theorem determinedLines_def
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    [DecidableEq (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))] :
    determinedLines P = P.offDiag.image fun pq ↦
      affineSpan ℝ ({pq.1, pq.2} : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  ext ℓ
  simp [determinedLines]

/-- Membership characterization for `determinedLines P`. -/
@[simp, grind =]
theorem mem_determinedLines_iff
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))} :
    ℓ ∈ determinedLines P ↔ IsPlanarLine ℓ ∧ 2 ≤ linePointCount P ℓ := by
  classical
  rw [determinedLines_def, Finset.mem_image, two_le_linePointCount_iff]
  constructor
  · rintro ⟨⟨p, q⟩, hpq, rfl⟩
    rcases Finset.mem_offDiag.mp hpq with ⟨hp, hq, hne⟩
    exact ⟨isPlanarLine_affineSpan_pair hne,
      p, hp, q, hq, hne, left_mem_affineSpan_pair ℝ p q, right_mem_affineSpan_pair ℝ p q⟩
  · rintro ⟨hℓ, p, hp, q, hq, hne, hpℓ, hqℓ⟩
    exact ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hne⟩,
      (hℓ.eq_affineSpan_of_mem hne hpℓ hqℓ).symm⟩

/-- Number of determined planar lines of `P` containing exactly `k` points of `P`. -/
noncomputable def lineMultiplicityCount
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) : ℕ :=
  ((determinedLines P).filter fun ℓ ↦ linePointCount P ℓ = k).card

/-- Definitional unfolding of `lineMultiplicityCount`. -/
theorem lineMultiplicityCount_def
    (P : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    lineMultiplicityCount P k =
      ((determinedLines P).filter fun ℓ ↦ linePointCount P ℓ = k).card := by
  rfl

private def planeLinearEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] ℝ × ℝ where
  toFun p := (p 0, p 1)
  invFun p := !₂[p.1, p.2]
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def planeAffineEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] ℝ × ℝ :=
  planeLinearEquiv.toAffineEquiv

private lemma collinear_planeAffineEquiv_image_iff (s : Set (EuclideanSpace ℝ (Fin 2))) :
    Collinear ℝ (planeAffineEquiv '' s) ↔ Collinear ℝ s := by
  simp only [collinear_iff_exists_forall_eq_smul_vadd, vadd_eq_add]
  constructor
  · rintro ⟨q₀, w, hq⟩
    refine ⟨planeLinearEquiv.symm q₀, planeLinearEquiv.symm w, fun p hp ↦ ?_⟩
    obtain ⟨r, hr⟩ := hq (planeAffineEquiv p) ⟨p, hp, rfl⟩
    refine ⟨r, ?_⟩
    have h1 := congrArg planeLinearEquiv.symm hr
    simpa [planeAffineEquiv] using h1
  · rintro ⟨p₀, v, hp⟩
    refine ⟨planeLinearEquiv p₀, planeLinearEquiv v, fun q hq ↦ ?_⟩
    rcases hq with ⟨p, hp_mem, rfl⟩
    obtain ⟨r, rfl⟩ := hp p hp_mem
    exact ⟨r, by simp [planeAffineEquiv]⟩

private lemma lineMultiplicityCount_eq_affineLineMultiplicityCount
    (Q : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) :
    lineMultiplicityCount Q k =
      Projectivization.affineLineMultiplicityCount (Q.image planeAffineEquiv) k := by
  classical
  let e := planeAffineEquiv
  let S := Q.image e
  let mapL : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → AffineSubspace ℝ (ℝ × ℝ) :=
    AffineSubspace.map e.toAffineMap
  let invL : AffineSubspace ℝ (ℝ × ℝ) → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    AffineSubspace.map e.symm.toAffineMap
  have hinv : ∀ ℓ, invL (mapL ℓ) = ℓ := fun ℓ ↦ by
    ext p
    simp [invL, mapL, AffineSubspace.mem_map]
  have hinj : Function.Injective mapL := fun ℓ₁ ℓ₂ h ↦ by
    rw [← hinv ℓ₁, h, hinv ℓ₂]
  have hmem : ∀ (p : EuclideanSpace ℝ (Fin 2))
      (ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
      e p ∈ mapL ℓ ↔ p ∈ ℓ := fun p ℓ ↦ by
    simp [mapL, AffineSubspace.mem_map]
  have hspan : ∀ p q : EuclideanSpace ℝ (Fin 2),
      mapL (affineSpan ℝ ({p, q} : Set _)) = affineSpan ℝ ({e p, e q} : Set _) := fun p q ↦ by
    simp [mapL, AffineSubspace.map_span]
  have hcnt : ∀ ℓ, Projectivization.affinePointCount S (mapL ℓ) = linePointCount Q ℓ := fun ℓ ↦ by
    rw [Projectivization.affinePointCount_def, linePointCount_def]
    have hfilt : S.filter (· ∈ mapL ℓ) = (Q.filter (· ∈ ℓ)).image e := by
      ext q
      simp only [S, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hqm⟩
        exact ⟨p, ⟨hp, (hmem p ℓ).mp hqm⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hpℓ⟩, rfl⟩
        exact ⟨⟨p, hp, rfl⟩, (hmem p ℓ).mpr hpℓ⟩
    rw [hfilt, Finset.card_image_of_injective _ e.injective]
  have hdet : Projectivization.determinedAffineLines S = (determinedLines Q).image mapL := by
    ext m
    rw [Projectivization.determinedAffineLines_def, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩
      rcases Finset.mem_offDiag.mp hxy with ⟨hx, hy, hne⟩
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
      refine ⟨affineSpan ℝ ({p, q} : Set _), ?_, hspan p q⟩
      rw [determinedLines_def, Finset.mem_image]
      exact ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, fun h ↦ hne (congrArg e h)⟩, rfl⟩
    · rintro ⟨ℓ, hℓ, rfl⟩
      rw [determinedLines_def, Finset.mem_image] at hℓ
      rcases hℓ with ⟨⟨p, q⟩, hpq, rfl⟩
      rcases Finset.mem_offDiag.mp hpq with ⟨hp, hq, hne⟩
      exact ⟨(e p, e q), Finset.mem_offDiag.mpr
        ⟨Finset.mem_image_of_mem e hp, Finset.mem_image_of_mem e hq, e.injective.ne hne⟩,
        (hspan p q).symm⟩
  rw [lineMultiplicityCount_def, Projectivization.affineLineMultiplicityCount_def, hdet]
  have hfilt_det :
      ((determinedLines Q).image mapL).filter
          (fun m ↦ Projectivization.affinePointCount S m = k) =
        ((determinedLines Q).filter fun ℓ ↦ linePointCount Q ℓ = k).image mapL := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨ℓ, hℓ, rfl⟩, hcnt_eq⟩
      exact ⟨ℓ, ⟨hℓ, (hcnt ℓ).symm.trans hcnt_eq⟩, rfl⟩
    · rintro ⟨ℓ, ⟨hℓ, hcnt_eq⟩, rfl⟩
      exact ⟨⟨ℓ, hℓ, rfl⟩, (hcnt ℓ).trans hcnt_eq⟩
  rw [hfilt_det, Finset.card_image_of_injective _ hinj]

private lemma sum_determinedLines_eq_sum_lineMultiplicityCount
    {M : Type*} [AddCommMonoid M]
    (Q : Finset (EuclideanSpace ℝ (Fin 2))) (f : ℕ → M) :
    ∑ ℓ ∈ determinedLines Q, f (linePointCount Q ℓ) =
      ∑ k ∈ Finset.Icc 2 Q.card, lineMultiplicityCount Q k • f k := by
  classical
  have hmaps : ∀ ℓ ∈ determinedLines Q, linePointCount Q ℓ ∈ Finset.Icc 2 Q.card :=
    fun ℓ hℓ ↦ Finset.mem_Icc.mpr
      ⟨(mem_determinedLines_iff.mp hℓ).2,
        by rw [linePointCount_def]; exact Finset.card_filter_le _ _⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Finset.sum_congr rfl fun ℓ hℓ ↦ congrArg f (Finset.mem_filter.mp hℓ).2,
      Finset.sum_const, lineMultiplicityCount_def]

/-- **Melchior's inequality** for finite non-collinear point configurations in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem melchior_inequality_plane
    {Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (Q : Set (EuclideanSpace ℝ (Fin 2)))) :
    (3 : ℤ) ≤ ∑ ℓ ∈ determinedLines Q, (3 - (linePointCount Q ℓ : ℤ)) := by
  let S := Q.image planeAffineEquiv
  have hnc_S : ¬ Collinear ℝ (S : Set (ℝ × ℝ)) := by
    rw [Finset.coe_image, collinear_planeAffineEquiv_image_iff]
    exact hnc
  have hmel := Projectivization.melchior_inequality_affinePoints hnc_S
  have hsum := sum_determinedLines_eq_sum_lineMultiplicityCount Q (fun k ↦ (3 - (k : ℤ)))
  rw [hsum]
  have hcard : S.card = Q.card := Finset.card_image_of_injective Q planeAffineEquiv.injective
  rw [hcard] at hmel
  refine hmel.trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [lineMultiplicityCount_eq_affineLineMultiplicityCount, nsmul_eq_mul, mul_comm]

/-- **Sylvester–Gallai ordinary-line theorem** for finite non-collinear point configurations in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_ordinaryLine_of_not_collinear
    {Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (Q : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ ℓ ∈ determinedLines Q, linePointCount Q ℓ = 2 := by
  let S := Q.image planeAffineEquiv
  have hnc_S : ¬ Collinear ℝ (S : Set (ℝ × ℝ)) := by
    rw [Finset.coe_image, collinear_planeAffineEquiv_image_iff]
    exact hnc
  have ht2 := Projectivization.three_le_affineLineMultiplicityCount_two hnc_S
  rw [← lineMultiplicityCount_eq_affineLineMultiplicityCount, lineMultiplicityCount_def] at ht2
  obtain ⟨ℓ, hℓ⟩ := Finset.card_pos.mp (by omega : 0 < ((determinedLines Q).filter
    fun ℓ ↦ linePointCount Q ℓ = 2).card)
  rw [Finset.mem_filter] at hℓ
  exact ⟨ℓ, hℓ.1, hℓ.2⟩

/-- **Langer's inequality** for finite non-collinear point configurations in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem langer_inequality_plane
    {Q : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (Q : Set (EuclideanSpace ℝ (Fin 2))))
    (hle : ∀ ℓ ∈ determinedLines Q, 3 * linePointCount Q ℓ ≤ 2 * Q.card) :
    ⌈((Q.card : ℚ) * ((Q.card : ℚ) + 3)) / 3⌉ ≤
      ∑ ℓ ∈ determinedLines Q, (linePointCount Q ℓ : ℤ) := by
  classical
  have hQ3 : 3 ≤ Q.card := by
    by_contra hlt
    have hle2 : Q.card ≤ 2 := by omega
    rcases Nat.le_succ_iff.mp hle2 with hle1 | h2
    · rcases Nat.le_succ_iff.mp hle1 with h0 | h1
      · have hQ0 : Q = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hQ0, Finset.coe_empty] at hnc
        exact hnc (collinear_empty ℝ _)
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        rw [ha, Finset.coe_singleton] at hnc
        exact hnc (collinear_singleton ℝ a)
    · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp h2
      rw [hab, Finset.coe_insert, Finset.coe_singleton] at hnc
      exact hnc (collinear_pair ℝ a b)
  let e := planeAffineEquiv
  let S := Q.image e
  have hcard : S.card = Q.card := Finset.card_image_of_injective Q e.injective
  have hS_hle : ∀ m : AffineSubspace ℝ (ℝ × ℝ), Module.finrank ℝ m.direction = 1 →
      3 * Projectivization.affinePointCount S m ≤ 2 * S.card := by
    intro m hm
    let ℓ := m.map e.symm.toAffineMap
    have hmem : ∀ p : EuclideanSpace ℝ (Fin 2), e p ∈ m ↔ p ∈ ℓ := by
      intro p
      simp only [ℓ, AffineSubspace.mem_map, AffineEquiv.coe_toAffineMap]
      exact ⟨fun hp ↦ ⟨e p, hp, e.symm_apply_apply p⟩,
        fun ⟨q, hq, hqp⟩ ↦ (e.symm_apply_eq.mp hqp) ▸ hq⟩
    have hcnt : Projectivization.affinePointCount S m = linePointCount Q ℓ := by
      rw [Projectivization.affinePointCount_def, linePointCount_def]
      have hfilt : S.filter (· ∈ m) = (Q.filter (· ∈ ℓ)).image e := by
        ext q
        simp only [S, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨p, hp, rfl⟩, hqm⟩
          exact ⟨p, ⟨hp, (hmem p).mp hqm⟩, rfl⟩
        · rintro ⟨p, ⟨hp, hpℓ⟩, rfl⟩
          exact ⟨⟨p, hp, rfl⟩, (hmem p).mpr hpℓ⟩
      rw [hfilt, Finset.card_image_of_injective _ e.injective]
    rw [hcnt, hcard]
    by_cases h2 : 2 ≤ linePointCount Q ℓ
    · obtain ⟨p, hp, q, hq, hpq, hpℓ, hqℓ⟩ := (two_le_linePointCount_iff Q ℓ).mp h2
      have hdir1 : Module.finrank ℝ ℓ.direction = 1 := by
        dsimp only [ℓ]
        rw [AffineSubspace.map_direction]
        exact (Submodule.equivMapOfInjective e.symm.linear.toLinearMap
          e.symm.linear.injective m.direction).symm.finrank_eq.trans hm
      have hℓ_eq : affineSpan ℝ ({p, q} : Set _) = ℓ :=
        AffineSubspace.ext_of_direction_eq
          (Submodule.eq_of_le_of_finrank_eq
            (AffineSubspace.direction_le (affineSpan_le.mpr (Set.pair_subset hpℓ hqℓ)))
            ((finrank_direction_affineSpan_pair_plane hpq).trans hdir1.symm))
          ⟨p, left_mem_affineSpan_pair ℝ p q, hpℓ⟩
      have hℓ_det : ℓ ∈ determinedLines Q := by
        rw [determinedLines_def, Finset.mem_image]
        exact ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, hℓ_eq⟩
      exact hle ℓ hℓ_det
    · omega
  have hlanger := (Projectivization.langer_affine_point_ineqs_of_satisfiesLangerOrbifoldBMY
    Projectivization.satisfiesLangerOrbifoldBMY_real S).1 hS_hle
  have hineq : ((Q.card : ℚ) * ((Q.card : ℚ) + 3)) / 3 ≤
      ∑ k ∈ Finset.Icc 2 Q.card, (k : ℚ) * (lineMultiplicityCount Q k : ℚ) := by
    have h1 := hlanger.1
    rw [hcard] at h1
    refine h1.trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [lineMultiplicityCount_eq_affineLineMultiplicityCount]
  have hsum_q :
      ∑ k ∈ Finset.Icc 2 Q.card, (k : ℚ) * (lineMultiplicityCount Q k : ℚ) =
        ((∑ ℓ ∈ determinedLines Q, (linePointCount Q ℓ : ℤ) : ℤ) : ℚ) := by
    have hs := sum_determinedLines_eq_sum_lineMultiplicityCount Q (fun k ↦ (k : ℚ))
    simp only [nsmul_eq_mul, mul_comm (lineMultiplicityCount Q _ : ℚ)] at hs
    rw [← hs]
    push_cast
    rfl
  rw [hsum_q] at hineq
  exact Int.ceil_le.mpr hineq

end PlanarLines

/-! ### Part 2: Admissibility, circumcircles, and determined circles -/

section DeterminedCircles

/-- A finite planar point configuration `P ⊆ EuclideanSpace ℝ (Fin 2)` is admissible if its points
are neither all collinear nor all concyclic. -/
def IsAdmissible (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
    ¬ EuclideanGeometry.Concyclic (P : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `IsAdmissible`. -/
theorem isAdmissible_def (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsAdmissible P ↔
      ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ¬ EuclideanGeometry.Concyclic (P : Set (EuclideanSpace ℝ (Fin 2))) := by
  rfl

/-- Simp and grind characterization of `IsAdmissible`. -/
@[simp, grind =]
theorem isAdmissible_iff (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsAdmissible P ↔
      ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        ¬ EuclideanGeometry.Concyclic (P : Set (EuclideanSpace ℝ (Fin 2))) := by
  rfl

private lemma coplanar_plane (s : Set (EuclideanSpace ℝ (Fin 2))) : Coplanar ℝ s := by
  rw [Coplanar]
  have hrank : Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
    have h := Module.finrank_eq_rank ℝ (EuclideanSpace ℝ (Fin 2))
    rw [finrank_euclideanSpace_fin] at h
    exact h.symm
  exact (Submodule.rank_le (vectorSpan ℝ s)).trans_eq hrank

/-- Any three non-collinear points in `EuclideanSpace ℝ (Fin 2)` lie on a unique circle. -/
theorem existsUnique_circumcircle
    {a b c : EuclideanSpace ℝ (Fin 2)}
    (h : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃! s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
      a ∈ s ∧ b ∈ s ∧ c ∈ s := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![a, b, c]
  have hrange : Set.range p = {a, b, c} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, p,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hind : AffineIndependent ℝ p :=
    affineIndependent_iff_not_collinear.mpr (hrange ▸ h)
  have hdir : (affineSpan ℝ (Set.range p)).direction = ⊤ := by
    rw [direction_affineSpan]
    exact Submodule.eq_top_of_finrank_eq
      ((hind.finrank_vectorSpan (Fintype.card_fin 3)).trans finrank_euclideanSpace_fin.symm)
  have hspan : affineSpan ℝ (Set.range p) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hv : x -ᵥ p 0 ∈ (affineSpan ℝ (Set.range p)).direction := by rw [hdir]; trivial
    simpa using vadd_mem_of_mem_direction hv (mem_affineSpan ℝ (Set.mem_range_self 0))
  obtain ⟨s, ⟨_, hs_sub⟩, hs_uniq⟩ := hind.existsUnique_dist_eq
  have hsub_iff : ∀ cs : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)),
      Set.range p ⊆ (cs : Set (EuclideanSpace ℝ (Fin 2))) ↔ a ∈ cs ∧ b ∈ cs ∧ c ∈ cs := by
    intro cs
    rw [hrange]
    refine ⟨fun hsub ↦ ⟨hsub (Set.mem_insert a _),
      hsub (Set.mem_insert_of_mem a (Set.mem_insert b _)),
      hsub (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton c)))⟩,
      fun ⟨ha, hb, hc⟩ x hx ↦ ?_⟩
    rcases hx with rfl | rfl | rfl <;> assumption
  refine ⟨s, (hsub_iff s).mp hs_sub, fun cs hcs ↦ hs_uniq cs ⟨?_, (hsub_iff cs).mpr hcs⟩⟩
  rw [hspan]
  exact mem_top ℝ _ _

/-- The unique circle passing through three non-collinear points in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def circumcircle
    (a b c : EuclideanSpace ℝ (Fin 2)) :
    EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) := by
  classical exact
    if h : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) then
      (existsUnique_circumcircle h).choose
    else
      ⟨0, 0⟩

/-- Three non-collinear points lie on their `circumcircle`. -/
theorem mem_circumcircle_of_not_collinear
    {a b c : EuclideanSpace ℝ (Fin 2)}
    (h : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    a ∈ circumcircle a b c ∧ b ∈ circumcircle a b c ∧ c ∈ circumcircle a b c := by
  classical
  simpa [circumcircle, h] using (existsUnique_circumcircle h).choose_spec.1

/-- Any circle passing through three non-collinear points equals their `circumcircle`. -/
theorem eq_circumcircle_of_mem
    {a b c : EuclideanSpace ℝ (Fin 2)}
    (h : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))))
    {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    s = circumcircle a b c := by
  classical
  simpa [circumcircle, h] using (existsUnique_circumcircle h).choose_spec.2 s ⟨ha, hb, hc⟩

/-- Every admissible planar configuration contains at least `4` points. -/
theorem four_le_card_of_isAdmissible
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsAdmissible P) : 4 ≤ P.card := by
  by_contra hlt
  have hle3 : P.card ≤ 3 := by omega
  rcases Nat.le_succ_iff.mp hle3 with hle2 | h3
  · rcases Nat.le_succ_iff.mp hle2 with hle1 | h2
    · rcases Nat.le_succ_iff.mp hle1 with h0 | h1
      · have hP0 : P = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [isAdmissible_iff, hP0, Finset.coe_empty] at hP
        exact hP.1 (collinear_empty ℝ _)
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        rw [isAdmissible_iff, ha, Finset.coe_singleton] at hP
        exact hP.1 (collinear_singleton ℝ a)
    · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp h2
      rw [isAdmissible_iff, hab, Finset.coe_insert, Finset.coe_singleton] at hP
      exact hP.1 (collinear_pair ℝ a b)
  · obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.mp h3
    have hnc : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
      simpa using hP.1
    obtain ⟨s, ⟨has, hbs, hcs⟩, _⟩ := existsUnique_circumcircle hnc
    have hcosph : EuclideanGeometry.Cospherical
        (({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) :=
      EuclideanGeometry.cospherical_iff_exists_sphere.mpr ⟨s, fun x hx ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;> assumption⟩
    exact hP.2 ⟨hcosph, coplanar_plane _⟩

/-- Finite set of circles determined by non-collinear triples of points in `P`. -/
noncomputable def determinedCircles
    (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    Finset (EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact ((P ×ˢ (P ×ˢ P)).filter fun abc ↦
    ¬ Collinear ℝ ({abc.1, abc.2.1, abc.2.2} : Set (EuclideanSpace ℝ (Fin 2)))).image
    fun abc ↦ circumcircle abc.1 abc.2.1 abc.2.2

/-- Membership characterization for `determinedCircles P`. -/
theorem mem_determinedCircles_iff
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))} :
    s ∈ determinedCircles P ↔
      ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P,
        ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ∧
          a ∈ s ∧ b ∈ s ∧ c ∈ s := by
  classical
  rw [determinedCircles, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, b, c⟩, habc, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product] at habc
    rcases habc with ⟨⟨ha, hb, hc⟩, hnc⟩
    obtain ⟨has, hbs, hcs⟩ := mem_circumcircle_of_not_collinear hnc
    exact ⟨a, ha, b, hb, c, hc, hnc, has, hbs, hcs⟩
  · rintro ⟨a, ha, b, hb, c, hc, hnc, has, hbs, hcs⟩
    refine ⟨(a, b, c), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hb, hc⟩⟩, hnc⟩,
      (eq_circumcircle_of_mem hnc has hbs hcs).symm⟩

private lemma pairwise_ne_of_not_collinear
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

/-- A circle is determined by `P` iff it has positive radius and contains at least `3` points
of `P`. -/
theorem mem_determinedCircles_iff_radius_pos
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))}
    [DecidablePred fun p : EuclideanSpace ℝ (Fin 2) ↦ p ∈ s] :
    s ∈ determinedCircles P ↔ 0 < s.radius ∧ 3 ≤ (P.filter (· ∈ s)).card := by
  rw [mem_determinedCircles_iff]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, hnc, has, hbs, hcs⟩
    obtain ⟨hab, hac, hbc⟩ := pairwise_ne_of_not_collinear hnc
    refine ⟨lt_of_le_of_ne (s.radius_nonneg_of_mem has) fun hr0 ↦ ?_, ?_⟩
    · have ha0 : a = s.center := by
        rw [← dist_eq_zero, EuclideanGeometry.mem_sphere.mp has, ← hr0]
      have hb0 : b = s.center := by
        rw [← dist_eq_zero, EuclideanGeometry.mem_sphere.mp hbs, ← hr0]
      exact hab (ha0.trans hb0.symm)
    · have hsub : ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ P.filter (· ∈ s) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨‹_›, ‹_›⟩
      have hcard3 : ({a, b, c} : Finset (EuclideanSpace ℝ (Fin 2))).card = 3 := by
        simp [Finset.card_insert_of_notMem, hab, hac, hbc]
      exact hcard3 ▸ Finset.card_le_card hsub
  · rintro ⟨_, hcard⟩
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
      Finset.two_lt_card.mp (by omega : 2 < (P.filter (· ∈ s)).card)
    simp only [Finset.mem_filter] at ha hb hc
    have hcosph : EuclideanGeometry.Cospherical
        ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) :=
      s.cospherical.subset fun x hx ↦ by
        rcases hx with rfl | rfl | rfl
        · exact ha.2
        · exact hb.2
        · exact hc.2
    have hind : AffineIndependent ℝ ![a, b, c] :=
      hcosph.affineIndependent_of_ne hab hac hbc
    have hrange : Set.range ![a, b, c] = {a, b, c} := by
      ext x
      simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_succ, IsEmpty.exists_iff, or_false,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have hnc : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) :=
      hrange ▸ affineIndependent_iff_not_collinear.mp hind
    exact ⟨a, ha.1, b, hb.1, c, hc.1, hnc, ha.2, hb.2, hc.2⟩

/-- Number of distinct circles determined by `P`. -/
noncomputable def determinedCirclesCount (P : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  (determinedCircles P).card

/-- Definitional unfolding of `determinedCirclesCount`. -/
theorem determinedCirclesCount_def (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    determinedCirclesCount P = (determinedCircles P).card := by
  rfl

/-- Standard upper bound function `g(n) = 1 + choose(n - 1, 2) - ⌊(n - 1) / 2⌋`. -/
def upperBoundCircles (n : ℕ) : ℕ :=
  1 + (n - 1).choose 2 - (n - 1) / 2

/-- Definitional unfolding of `upperBoundCircles`. -/
theorem upperBoundCircles_def (n : ℕ) :
    upperBoundCircles n = 1 + (n - 1).choose 2 - (n - 1) / 2 := by
  rfl

/-- Minimum number `f(n)` of distinct circles determined by an admissible `n`-point planar
configuration. -/
noncomputable def minDeterminedCircles (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
    P.card = n ∧ IsAdmissible P ∧ determinedCirclesCount P = k}

/-- Definitional unfolding of `minDeterminedCircles`. -/
theorem minDeterminedCircles_def (n : ℕ) :
    minDeterminedCircles n = sInf {k : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = n ∧ IsAdmissible P ∧ determinedCirclesCount P = k} := by
  rfl

end DeterminedCircles

/-! ### Part 3: Standard upper bound construction -/

section StandardConstruction

private noncomputable def standardAngle (n j : ℕ) : ℝ :=
  ((j + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)

private noncomputable def unitCirclePoint (α : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos α, Real.sin α]

private noncomputable def standardPosPts (n : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical exact (Finset.range (n - 1 - (n - 1) / 2)).image fun j ↦
    unitCirclePoint (standardAngle n j)

private noncomputable def standardNegPts (n : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical exact (Finset.range ((n - 1) / 2)).image fun j ↦
    - unitCirclePoint (standardAngle n j)

private noncomputable def standardCirclePts (n : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical exact standardPosPts n ∪ standardNegPts n

/-- Standard upper-bound configuration of `n` points consisting of the origin together with `n - 1`
points on the unit circle arranged in `⌊(n - 1) / 2⌋` antipodal pairs (plus one unmatched point
when `n - 1` is odd). -/
noncomputable def standardConfig (n : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  let k := (n - 1) / 2
  let θ : ℕ → ℝ := fun j ↦ ((j + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)
  let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun α ↦ !₂[Real.cos α, Real.sin α]
  exact insert 0
    (((Finset.range (n - 1 - k)).image fun j ↦ u (θ j)) ∪
      ((Finset.range k).image fun j ↦ - u (θ j)))

private lemma standardConfig_eq (n : ℕ) :
    standardConfig n = insert 0 (standardCirclePts n) := by
  classical
  rfl

private lemma standardAngle_pos_and_lt_pi {n j : ℕ} (hn : 4 ≤ n)
    (hj : j < n - 1 - (n - 1) / 2) :
    0 < standardAngle n j ∧ standardAngle n j < Real.pi := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hj_lt : ((j + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : j + 1 < n)
  refine ⟨by rw [standardAngle]; positivity, ?_⟩
  rw [standardAngle, div_lt_iff₀ hn_pos, mul_comm Real.pi (n : ℝ)]
  exact mul_lt_mul_of_pos_right hj_lt Real.pi_pos

private lemma injOn_unitCirclePoint_standardAngle {n : ℕ} (hn : 4 ≤ n) :
    Set.InjOn (fun j ↦ unitCirclePoint (standardAngle n j))
      (Finset.range (n - 1 - (n - 1) / 2)) := by
  intro j₁ hj₁ j₂ hj₂ heq
  rw [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
  have h1 := standardAngle_pos_and_lt_pi hn hj₁
  have h2 := standardAngle_pos_and_lt_pi hn hj₂
  have hcos : Real.cos (standardAngle n j₁) = Real.cos (standardAngle n j₂) :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hang : standardAngle n j₁ < standardAngle n j₂ := by
      rw [standardAngle, standardAngle, div_lt_div_iff_of_pos_right hn_pos]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : j₁ + 1 < j₂ + 1)) Real.pi_pos
    exact (Real.strictAntiOn_cos ⟨h1.1.le, h1.2.le⟩ ⟨h2.1.le, h2.2.le⟩ hang).ne hcos.symm
  · have hang : standardAngle n j₂ < standardAngle n j₁ := by
      rw [standardAngle, standardAngle, div_lt_div_iff_of_pos_right hn_pos]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast (by omega : j₂ + 1 < j₁ + 1)) Real.pi_pos
    exact (Real.strictAntiOn_cos ⟨h2.1.le, h2.2.le⟩ ⟨h1.1.le, h1.2.le⟩ hang).ne hcos

private lemma norm_unitCirclePoint (α : ℝ) : ‖unitCirclePoint α‖ = 1 := by
  have hsq : ‖unitCirclePoint α‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [unitCirclePoint, Real.cos_sq_add_sin_sq]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]

private lemma mem_unitCircle_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ (⟨0, 1⟩ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) ↔ ‖p‖ = 1 := by
  simp [EuclideanGeometry.mem_sphere, dist_zero_right]

private lemma mem_standardCirclePts_norm_eq_one {n : ℕ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ standardCirclePts n) : ‖p‖ = 1 := by
  classical
  rw [standardCirclePts, Finset.mem_union] at hp
  rcases hp with hp | hp
  · rw [standardPosPts, Finset.mem_image] at hp
    rcases hp with ⟨j, _, rfl⟩
    exact norm_unitCirclePoint _
  · rw [standardNegPts, Finset.mem_image] at hp
    rcases hp with ⟨j, _, rfl⟩
    rw [norm_neg]
    exact norm_unitCirclePoint _

private lemma pos_coord1_of_mem_standardPosPts {n : ℕ} (hn : 4 ≤ n)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ standardPosPts n) : 0 < p 1 := by
  classical
  rw [standardPosPts, Finset.mem_image] at hp
  rcases hp with ⟨j, hj, rfl⟩
  have h := standardAngle_pos_and_lt_pi hn (Finset.mem_range.mp hj)
  exact Real.sin_pos_of_pos_of_lt_pi h.1 h.2

private lemma neg_coord1_of_mem_standardNegPts {n : ℕ} (hn : 4 ≤ n)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ standardNegPts n) : p 1 < 0 := by
  classical
  rw [standardNegPts, Finset.mem_image] at hp
  rcases hp with ⟨j, hj, rfl⟩
  have hj' : j < n - 1 - (n - 1) / 2 := by have := Finset.mem_range.mp hj; omega
  have h := standardAngle_pos_and_lt_pi hn hj'
  have hsin : 0 < Real.sin (standardAngle n j) := Real.sin_pos_of_pos_of_lt_pi h.1 h.2
  change -Real.sin (standardAngle n j) < 0
  linarith

private lemma card_standardCirclePts {n : ℕ} (hn : 4 ≤ n) :
    (standardCirclePts n).card = n - 1 := by
  classical
  have hdisj : Disjoint (standardPosPts n) (standardNegPts n) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    linarith [pos_coord1_of_mem_standardPosPts hn hp1, neg_coord1_of_mem_standardNegPts hn hp2]
  have hpos_card : (standardPosPts n).card = n - 1 - (n - 1) / 2 := by
    rw [standardPosPts, Finset.card_image_of_injOn (injOn_unitCirclePoint_standardAngle hn),
      Finset.card_range]
  have hneg_inj : Set.InjOn (fun j ↦ - unitCirclePoint (standardAngle n j))
      (Finset.range ((n - 1) / 2)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
    exact injOn_unitCirclePoint_standardAngle hn
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) (neg_inj.mp heq)
  have hneg_card : (standardNegPts n).card = (n - 1) / 2 := by
    rw [standardNegPts, Finset.card_image_of_injOn hneg_inj, Finset.card_range]
  rw [standardCirclePts, Finset.card_union_of_disjoint hdisj, hpos_card, hneg_card]
  omega

/-- For `n ≥ 4`, `standardConfig n` has cardinality `n`. -/
theorem card_standardConfig {n : ℕ} (hn : 4 ≤ n) : (standardConfig n).card = n := by
  classical
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ standardCirclePts n := fun h ↦ by
    have hnorm := mem_standardCirclePts_norm_eq_one h
    simp at hnorm
  rw [standardConfig_eq, Finset.card_insert_of_notMem h0, card_standardCirclePts hn]
  omega

private lemma collinear_zero_unit_iff {b c : EuclideanSpace ℝ (Fin 2)}
    (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hbc : b ≠ c) :
    Collinear ℝ ({0, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ↔ c = -b := by
  constructor
  · intro hcol
    obtain ⟨v, hv⟩ :=
      (collinear_iff_of_mem (Set.mem_insert (0 : EuclideanSpace ℝ (Fin 2)) _)).mp hcol
    obtain ⟨r₁, hr₁⟩ := hv b (Set.mem_insert_of_mem 0 (Set.mem_insert b _))
    obtain ⟨r₂, hr₂⟩ :=
      hv c (Set.mem_insert_of_mem 0 (Set.mem_insert_of_mem b (Set.mem_singleton c)))
    rw [vadd_eq_add, add_zero] at hr₁ hr₂
    have h1 : |r₁| * ‖v‖ = 1 := by simpa [norm_smul, Real.norm_eq_abs, hr₁] using hb
    have h2 : |r₂| * ‖v‖ = 1 := by simpa [norm_smul, Real.norm_eq_abs, hr₂] using hc
    have hvn0 : ‖v‖ ≠ 0 := fun hv0 ↦ by simp [hv0] at h1
    have habs : |r₁| = |r₂| := mul_right_cancel₀ hvn0 (h1.trans h2.symm)
    rcases abs_eq_abs.mp habs with rfl | rfl
    · exact (hbc (hr₁.trans hr₂.symm)).elim
    · rw [hr₁, hr₂, neg_smul, neg_neg]
  · rintro rfl
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨0, b, fun x hx ↦ ?_⟩
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩

/-- For `n ≥ 4`, `standardConfig n` is admissible (neither collinear nor concyclic). -/
theorem isAdmissible_standardConfig {n : ℕ} (hn : 4 ≤ n) : IsAdmissible (standardConfig n) := by
  classical
  have hsub_circle : standardCirclePts n ⊆ standardConfig n := by
    rw [standardConfig_eq]
    exact Finset.subset_insert 0 (standardCirclePts n)
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ standardConfig n := by
    rw [standardConfig_eq]
    exact Finset.mem_insert_self 0 (standardCirclePts n)
  refine ⟨fun hcol ↦ ?_, fun hconc ↦ ?_⟩
  · have hj0 : 0 ∈ Finset.range (n - 1 - (n - 1) / 2) := Finset.mem_range.mpr (by omega)
    have hj1 : 1 ∈ Finset.range (n - 1 - (n - 1) / 2) := Finset.mem_range.mpr (by omega)
    let b := unitCirclePoint (standardAngle n 0)
    let c := unitCirclePoint (standardAngle n 1)
    have hb_pos : b ∈ standardPosPts n := Finset.mem_image_of_mem _ hj0
    have hc_pos : c ∈ standardPosPts n := Finset.mem_image_of_mem _ hj1
    have hb_mem : b ∈ standardConfig n := hsub_circle (Finset.mem_union_left _ hb_pos)
    have hc_mem : c ∈ standardConfig n := hsub_circle (Finset.mem_union_left _ hc_pos)
    have hbc : b ≠ c := fun h ↦ by
      have := injOn_unitCirclePoint_standardAngle hn
        (Finset.mem_coe.mpr hj0) (Finset.mem_coe.mpr hj1) h
      omega
    have hneg : c ≠ -b := fun h ↦ by
      have hc1 := pos_coord1_of_mem_standardPosPts hn hc_pos
      have hb1 := pos_coord1_of_mem_standardPosPts hn hb_pos
      have hcoord := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
      simp only [PiLp.neg_apply] at hcoord
      linarith
    have hcol3 : Collinear ℝ ({0, b, c} : Set (EuclideanSpace ℝ (Fin 2))) :=
      hcol.subset fun x hx ↦ by
        rcases hx with rfl | rfl | rfl <;> exact Finset.mem_coe.mpr ‹_›
    exact hneg ((collinear_zero_unit_iff (norm_unitCirclePoint _) (norm_unitCirclePoint _) hbc).mp
      hcol3)
  · obtain ⟨s, hs⟩ := EuclideanGeometry.cospherical_iff_exists_sphere.mp hconc.Cospherical
    have hcard3 : 2 < (standardCirclePts n).card := by
      rw [card_standardCirclePts hn]; omega
    obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hcard3
    let S₀ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨0, 1⟩
    have hs_ne : s ≠ S₀ := fun h ↦ by
      have h0s : (0 : EuclideanSpace ℝ (Fin 2)) ∈ s := hs (Finset.mem_coe.mpr h0_mem)
      rw [h, mem_unitCircle_iff] at h0s
      simp at h0s
    have hp1_s : p₁ ∈ s := hs (Finset.mem_coe.mpr (hsub_circle hp₁))
    have hp2_s : p₂ ∈ s := hs (Finset.mem_coe.mpr (hsub_circle hp₂))
    have hp3_s : p₃ ∈ s := hs (Finset.mem_coe.mpr (hsub_circle hp₃))
    have hp1_S0 : p₁ ∈ S₀ := (mem_unitCircle_iff p₁).mpr (mem_standardCirclePts_norm_eq_one hp₁)
    have hp2_S0 : p₂ ∈ S₀ := (mem_unitCircle_iff p₂).mpr (mem_standardCirclePts_norm_eq_one hp₂)
    have hp3_S0 : p₃ ∈ S₀ := (mem_unitCircle_iff p₃).mpr (mem_standardCirclePts_norm_eq_one hp₃)
    have hor := EuclideanGeometry.eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
      (V := EuclideanSpace ℝ (Fin 2)) finrank_euclideanSpace_fin
      hs_ne h12 hp1_s hp2_s hp3_s hp1_S0 hp2_S0 hp3_S0
    rcases hor with h | h
    · exact h13 h.symm
    · exact h23 h.symm

private lemma circumcircle_eq_of_set_eq
    {a b c a' b' c' : EuclideanSpace ℝ (Fin 2)}
    (hset : ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) = {a', b', c'})
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    circumcircle a b c = circumcircle a' b' c' := by
  have hnc' : ¬ Collinear ℝ ({a', b', c'} : Set (EuclideanSpace ℝ (Fin 2))) := hset ▸ hnc
  obtain ⟨ha', hb', hc'⟩ := mem_circumcircle_of_not_collinear hnc'
  have hsub : ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ circumcircle a' b' c' := by
    rw [hset]
    intro x hx
    rcases hx with rfl | rfl | rfl <;> assumption
  exact (eq_circumcircle_of_mem hnc
    (hsub (Set.mem_insert a _))
    (hsub (Set.mem_insert_of_mem a (Set.mem_insert b _)))
    (hsub (Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton c))))).symm

private noncomputable def pairCircle
    (e : Finset (EuclideanSpace ℝ (Fin 2))) :
    EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) := by
  classical exact
    if h : ∃ x y : EuclideanSpace ℝ (Fin 2), x ≠ y ∧ e = {x, y} then
      circumcircle 0 h.choose h.choose_spec.choose
    else
      ⟨0, 0⟩

private lemma pairCircle_pair
    {b c : EuclideanSpace ℝ (Fin 2)} (hbc : b ≠ c)
    (hnc : ¬ Collinear ℝ ({0, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :
    pairCircle ({b, c} : Finset (EuclideanSpace ℝ (Fin 2))) = circumcircle 0 b c := by
  classical
  have hex : ∃ x y : EuclideanSpace ℝ (Fin 2),
      x ≠ y ∧ ({b, c} : Finset (EuclideanSpace ℝ (Fin 2))) = {x, y} := ⟨b, c, hbc, rfl⟩
  simp only [pairCircle, hex, ↓reduceDIte]
  have heq_fin : ({hex.choose, hex.choose_spec.choose} : Finset (EuclideanSpace ℝ (Fin 2))) =
      {b, c} := hex.choose_spec.choose_spec.2.symm
  have heq_set : ({0, hex.choose, hex.choose_spec.choose} : Set (EuclideanSpace ℝ (Fin 2))) =
      {0, b, c} := by
    have hcoe := congrArg
      (fun s : Finset (EuclideanSpace ℝ (Fin 2)) ↦ (s : Set (EuclideanSpace ℝ (Fin 2)))) heq_fin
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      congrArg (insert (0 : EuclideanSpace ℝ (Fin 2))) hcoe
  have hnc' : ¬ Collinear ℝ
      ({0, hex.choose, hex.choose_spec.choose} : Set (EuclideanSpace ℝ (Fin 2))) :=
    heq_set ▸ hnc
  exact circumcircle_eq_of_set_eq heq_set hnc'

private noncomputable def antiPair (n j : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical exact {unitCirclePoint (standardAngle n j), - unitCirclePoint (standardAngle n j)}

private lemma mem_antiPair_image_iff {n : ℕ} (hn : 4 ≤ n)
    {b c : EuclideanSpace ℝ (Fin 2)}
    (hb : b ∈ standardCirclePts n) (hc : c ∈ standardCirclePts n) :
    ({b, c} : Finset (EuclideanSpace ℝ (Fin 2))) ∈
      (Finset.range ((n - 1) / 2)).image (antiPair n) ↔ c = -b := by
  classical
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j, hj, hj_eq⟩
    have hj_pos : j < n - 1 - (n - 1) / 2 := by have := Finset.mem_range.mp hj; omega
    have hpos := pos_coord1_of_mem_standardPosPts hn
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj_pos))
    have hneg := neg_coord1_of_mem_standardNegPts hn (Finset.mem_image_of_mem _ hj)
    have hmem : b ∈ antiPair n j := hj_eq ▸ Finset.mem_insert_self b {c}
    have hcmem : c ∈ antiPair n j :=
      hj_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c)
    rw [antiPair, Finset.mem_insert, Finset.mem_singleton] at hmem hcmem
    rcases hmem with rfl | rfl <;> rcases hcmem with hcb | hcb
    · exfalso
      have hmem2 : - unitCirclePoint (standardAngle n j) ∈
          ({unitCirclePoint (standardAngle n j), c} : Finset _) :=
        hj_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem2
      rcases hmem2 with h | h
      · have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
        linarith
      · have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) (h.trans hcb)
        linarith
    · exact hcb
    · rw [hcb, neg_neg]
    · exfalso
      have hmem1 : unitCirclePoint (standardAngle n j) ∈
          ({- unitCirclePoint (standardAngle n j), c} : Finset _) :=
        hj_eq.symm ▸ Finset.mem_insert_self _ _
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem1
      rcases hmem1 with h | h
      · have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
        linarith
      · have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) (h.trans hcb)
        linarith
  · rintro rfl
    rw [standardCirclePts, Finset.mem_union] at hb hc
    rcases hb with hb | hb
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      rcases hc with hc | hc
      · exfalso
        have hpos1 := pos_coord1_of_mem_standardPosPts hn (Finset.mem_image_of_mem _ hj)
        have hpos2 := pos_coord1_of_mem_standardPosPts hn hc
        simp only [PiLp.neg_apply] at hpos2
        linarith
      · obtain ⟨j', hj', hj'eq⟩ := Finset.mem_image.mp hc
        have heq_u : unitCirclePoint (standardAngle n j) = unitCirclePoint (standardAngle n j') :=
          neg_inj.mp hj'eq.symm
        have hj_eq : j = j' := injOn_unitCirclePoint_standardAngle hn
          (Finset.mem_coe.mpr hj)
          (Finset.mem_coe.mpr (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj'; omega)))
          heq_u
        exact ⟨j, hj_eq ▸ hj', rfl⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      refine ⟨j, hj, ?_⟩
      rw [antiPair, neg_neg, Finset.pair_comm]

/-- For `n ≥ 4`, `standardConfig n` determines `upperBoundCircles n` circles. -/
theorem determinedCirclesCount_standardConfig {n : ℕ} (hn : 4 ≤ n) :
    determinedCirclesCount (standardConfig n) = upperBoundCircles n := by
  classical
  let S₀ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) := ⟨0, 1⟩
  let C := standardCirclePts n
  let U := C.powersetCard 2
  let A := (Finset.range ((n - 1) / 2)).image (antiPair n)
  have hA_sub : A ⊆ U := by
    intro e he
    rw [Finset.mem_image] at he
    rcases he with ⟨j, hj, rfl⟩
    have hj_pos : j < n - 1 - (n - 1) / 2 := by have := Finset.mem_range.mp hj; omega
    have hu_mem : unitCirclePoint (standardAngle n j) ∈ C :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj_pos))
    have hnu_mem : - unitCirclePoint (standardAngle n j) ∈ C :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)
    have hne : unitCirclePoint (standardAngle n j) ≠ - unitCirclePoint (standardAngle n j) := by
      intro h
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
      have hpos := pos_coord1_of_mem_standardPosPts hn
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj_pos))
      have hneg := neg_coord1_of_mem_standardNegPts hn (Finset.mem_image_of_mem _ hj)
      linarith
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ ?_, Finset.card_pair hne⟩
    rw [antiPair, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hA_inj : Set.InjOn (antiPair n) (Finset.range ((n - 1) / 2)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
    have hj₁' : j₁ < n - 1 - (n - 1) / 2 := by omega
    have hj₂' : j₂ < n - 1 - (n - 1) / 2 := by omega
    have hmem : unitCirclePoint (standardAngle n j₁) ∈ antiPair n j₂ :=
      heq ▸ Finset.mem_insert_self _ _
    rw [antiPair, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact injOn_unitCirclePoint_standardAngle hn
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hj₁'))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr hj₂')) h
    · exfalso
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
      have hpos := pos_coord1_of_mem_standardPosPts hn
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj₁'))
      have hneg := neg_coord1_of_mem_standardNegPts hn
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj₂))
      linarith
  have hUA_card : (U \ A).card = (n - 1).choose 2 - (n - 1) / 2 := by
    rw [Finset.card_sdiff_of_subset hA_sub, Finset.card_powersetCard,
      card_standardCirclePts hn, Finset.card_image_of_injOn hA_inj, Finset.card_range]
  have he_unpack : ∀ e ∈ U \ A, ∃ b ∈ C, ∃ c ∈ C,
      b ≠ c ∧ c ≠ -b ∧ e = {b, c} ∧ ¬ Collinear ℝ ({0, b, c} : Set _) := by
    intro e he
    rw [Finset.mem_sdiff, Finset.mem_powersetCard] at he
    obtain ⟨⟨he_sub, he_card⟩, he_notA⟩ := he
    obtain ⟨b, c, hbc, rfl⟩ := Finset.card_eq_two.mp he_card
    have hbC : b ∈ C := he_sub (Finset.mem_insert_self b {c})
    have hcC : c ∈ C := he_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
    have hneg : c ≠ -b := (mem_antiPair_image_iff hn hbC hcC).not.mp he_notA
    have hnc : ¬ Collinear ℝ ({0, b, c} : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [collinear_zero_unit_iff
        (mem_standardCirclePts_norm_eq_one hbC) (mem_standardCirclePts_norm_eq_one hcC) hbc]
      exact hneg
    exact ⟨b, hbC, c, hcC, hbc, hneg, rfl, hnc⟩
  have hdet_eq :
      determinedCircles (standardConfig n) = insert S₀ ((U \ A).image pairCircle) := by
    ext s
    rw [Finset.mem_insert, Finset.mem_image, mem_determinedCircles_iff]
    constructor
    · rintro ⟨a, ha, b, hb, c, hc, hnc, has, hbs, hcs⟩
      obtain ⟨hab, hac, hbc⟩ := pairwise_ne_of_not_collinear hnc
      rw [standardConfig_eq, Finset.mem_insert] at ha hb hc
      rcases ha with rfl | haC
      · have hb0 : b ≠ 0 := hab.symm
        have hc0 : c ≠ 0 := hac.symm
        have hbC : b ∈ C := hb.resolve_left hb0
        have hcC : c ∈ C := hc.resolve_left hc0
        right
        have hneg : c ≠ -b :=
          (collinear_zero_unit_iff (mem_standardCirclePts_norm_eq_one hbC)
            (mem_standardCirclePts_norm_eq_one hcC) hbc).not.mp hnc
        have heUA : ({b, c} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ U \ A := by
          rw [Finset.mem_sdiff, Finset.mem_powersetCard, mem_antiPair_image_iff hn hbC hcC]
          refine ⟨⟨fun x hx ↦ ?_, Finset.card_pair hbc⟩, hneg⟩
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        refine ⟨{b, c}, heUA, ?_⟩
        rw [pairCircle_pair hbc hnc, eq_circumcircle_of_mem hnc has hbs hcs]
      · rcases hb with rfl | hbC
        · have hc0 : c ≠ 0 := hbc.symm
          have hcC : c ∈ C := hc.resolve_left hc0
          right
          have hset : ({0, a, c} : Set (EuclideanSpace ℝ (Fin 2))) = {a, 0, c} :=
            Set.insert_comm 0 a {c}
          have hnc' : ¬ Collinear ℝ ({0, a, c} : Set (EuclideanSpace ℝ (Fin 2))) := hset ▸ hnc
          have hneg : c ≠ -a :=
            (collinear_zero_unit_iff (mem_standardCirclePts_norm_eq_one haC)
              (mem_standardCirclePts_norm_eq_one hcC) hac).not.mp hnc'
          have heUA : ({a, c} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ U \ A := by
            rw [Finset.mem_sdiff, Finset.mem_powersetCard, mem_antiPair_image_iff hn haC hcC]
            refine ⟨⟨fun x hx ↦ ?_, Finset.card_pair hac⟩, hneg⟩
            rw [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          refine ⟨{a, c}, heUA, ?_⟩
          rw [pairCircle_pair hac hnc', eq_circumcircle_of_mem hnc' hbs has hcs]
        · rcases hc with rfl | hcC
          · right
            have hset : ({0, a, b} : Set (EuclideanSpace ℝ (Fin 2))) = {a, b, 0} := by
              ext x
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
              tauto
            have hnc' : ¬ Collinear ℝ ({0, a, b} : Set (EuclideanSpace ℝ (Fin 2))) := hset ▸ hnc
            have hneg : b ≠ -a :=
              (collinear_zero_unit_iff (mem_standardCirclePts_norm_eq_one haC)
                (mem_standardCirclePts_norm_eq_one hbC) hab).not.mp hnc'
            have heUA : ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ U \ A := by
              rw [Finset.mem_sdiff, Finset.mem_powersetCard, mem_antiPair_image_iff hn haC hbC]
              refine ⟨⟨fun x hx ↦ ?_, Finset.card_pair hab⟩, hneg⟩
              rw [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            refine ⟨{a, b}, heUA, ?_⟩
            rw [pairCircle_pair hab hnc', eq_circumcircle_of_mem hnc' hcs has hbs]
          · left
            have haS : a ∈ S₀ := (mem_unitCircle_iff a).mpr (mem_standardCirclePts_norm_eq_one haC)
            have hbS : b ∈ S₀ := (mem_unitCircle_iff b).mpr (mem_standardCirclePts_norm_eq_one hbC)
            have hcS : c ∈ S₀ := (mem_unitCircle_iff c).mpr (mem_standardCirclePts_norm_eq_one hcC)
            exact (eq_circumcircle_of_mem hnc has hbs hcs).trans
              (eq_circumcircle_of_mem hnc haS hbS hcS).symm
    · rintro (rfl | ⟨e, heUA, rfl⟩)
      · have hcard3 : 2 < C.card := by rw [card_standardCirclePts hn]; omega
        obtain ⟨a, haC, b, hbC, c, hcC, hab, hac, hbc⟩ := Finset.two_lt_card.mp hcard3
        have haS : a ∈ S₀ := (mem_unitCircle_iff a).mpr (mem_standardCirclePts_norm_eq_one haC)
        have hbS : b ∈ S₀ := (mem_unitCircle_iff b).mpr (mem_standardCirclePts_norm_eq_one hbC)
        have hcS : c ∈ S₀ := (mem_unitCircle_iff c).mpr (mem_standardCirclePts_norm_eq_one hcC)
        have hcosph : EuclideanGeometry.Cospherical
            ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) :=
          S₀.cospherical.subset fun x hx ↦ by rcases hx with rfl | rfl | rfl <;> assumption
        have hind : AffineIndependent ℝ ![a, b, c] :=
          hcosph.affineIndependent_of_ne hab hac hbc
        have hrange : Set.range ![a, b, c] = {a, b, c} := by
          ext x
          simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_succ, IsEmpty.exists_iff, or_false,
            Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto
        have hnc : ¬ Collinear ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2))) :=
          hrange ▸ affineIndependent_iff_not_collinear.mp hind
        rw [standardConfig_eq]
        exact ⟨a, Finset.mem_insert_of_mem haC, b, Finset.mem_insert_of_mem hbC,
          c, Finset.mem_insert_of_mem hcC, hnc, haS, hbS, hcS⟩
      · obtain ⟨b, hbC, c, hcC, hbc, _, rfl, hnc⟩ := he_unpack e heUA
        rw [pairCircle_pair hbc hnc, standardConfig_eq]
        obtain ⟨h0s, hbs, hcs⟩ := mem_circumcircle_of_not_collinear hnc
        exact ⟨0, Finset.mem_insert_self 0 _, b, Finset.mem_insert_of_mem hbC,
          c, Finset.mem_insert_of_mem hcC, hnc, h0s, hbs, hcs⟩
  have hS₀_not_mem : S₀ ∉ (U \ A).image pairCircle := by
    rw [Finset.mem_image]
    rintro ⟨e, heUA, heq⟩
    obtain ⟨b, _, c, _, hbc, _, rfl, hnc⟩ := he_unpack e heUA
    rw [pairCircle_pair hbc hnc] at heq
    have h0s : (0 : EuclideanSpace ℝ (Fin 2)) ∈ circumcircle 0 b c :=
      (mem_circumcircle_of_not_collinear hnc).1
    rw [heq, mem_unitCircle_iff] at h0s
    simp at h0s
  have hpair_inj : Set.InjOn pairCircle (U \ A : Finset (Finset (EuclideanSpace ℝ (Fin 2)))) := by
    intro e₁ he₁ e₂ he₂ heq
    rw [Finset.mem_coe] at he₁ he₂
    obtain ⟨b₁, hb₁C, c₁, hc₁C, hbc₁, _, rfl, hnc₁⟩ := he_unpack e₁ he₁
    obtain ⟨b₂, hb₂C, c₂, hc₂C, hbc₂, _, rfl, hnc₂⟩ := he_unpack e₂ he₂
    rw [pairCircle_pair hbc₁ hnc₁, pairCircle_pair hbc₂ hnc₂] at heq
    set s := circumcircle 0 b₁ c₁
    have hs_ne : s ≠ S₀ := fun h ↦ by
      have h0s : (0 : EuclideanSpace ℝ (Fin 2)) ∈ s := (mem_circumcircle_of_not_collinear hnc₁).1
      rw [h, mem_unitCircle_iff] at h0s
      simp at h0s
    have hb₁s : b₁ ∈ s := (mem_circumcircle_of_not_collinear hnc₁).2.1
    have hc₁s : c₁ ∈ s := (mem_circumcircle_of_not_collinear hnc₁).2.2
    have hb₂s : b₂ ∈ s := heq ▸ (mem_circumcircle_of_not_collinear hnc₂).2.1
    have hc₂s : c₂ ∈ s := heq ▸ (mem_circumcircle_of_not_collinear hnc₂).2.2
    have hb₁S : b₁ ∈ S₀ := (mem_unitCircle_iff b₁).mpr (mem_standardCirclePts_norm_eq_one hb₁C)
    have hc₁S : c₁ ∈ S₀ := (mem_unitCircle_iff c₁).mpr (mem_standardCirclePts_norm_eq_one hc₁C)
    have hb₂S : b₂ ∈ S₀ := (mem_unitCircle_iff b₂).mpr (mem_standardCirclePts_norm_eq_one hb₂C)
    have hc₂S : c₂ ∈ S₀ := (mem_unitCircle_iff c₂).mpr (mem_standardCirclePts_norm_eq_one hc₂C)
    have hor1 := EuclideanGeometry.eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
      (V := EuclideanSpace ℝ (Fin 2)) finrank_euclideanSpace_fin
      hs_ne hbc₁ hb₁s hc₁s hb₂s hb₁S hc₁S hb₂S
    have hor2 := EuclideanGeometry.eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
      (V := EuclideanSpace ℝ (Fin 2)) finrank_euclideanSpace_fin
      hs_ne hbc₁ hb₁s hc₁s hc₂s hb₁S hc₁S hc₂S
    rcases hor1 with rfl | rfl <;> rcases hor2 with h | h
    · exact (hbc₂ h.symm).elim
    · rw [h]
    · rw [h, Finset.pair_comm]
    · exact (hbc₂ h.symm).elim
  rw [determinedCirclesCount_def, hdet_eq, Finset.card_insert_of_notMem hS₀_not_mem,
    Finset.card_image_of_injOn hpair_inj, hUA_card, upperBoundCircles_def]
  have hle_choose : (n - 1) / 2 ≤ (n - 1).choose 2 := by
    rw [Nat.choose_two_right]
    exact Nat.div_le_div_right (Nat.le_mul_of_pos_right (n - 1) (by omega))
  omega

/-- Any admissible `P` bounds `minDeterminedCircles P.card` from above by
`determinedCirclesCount P`. -/
theorem minDeterminedCircles_le_of_isAdmissible
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hP : IsAdmissible P) :
    minDeterminedCircles P.card ≤ determinedCirclesCount P :=
  Nat.sInf_le ⟨P, rfl, hP, rfl⟩

/-- For every `n ≥ 4`, there exists an admissible `n`-point configuration achieving
`minDeterminedCircles n` circles. -/
theorem exists_isAdmissible_eq_minDeterminedCircles {n : ℕ} (hn : 4 ≤ n) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = n ∧ IsAdmissible P ∧ determinedCirclesCount P = minDeterminedCircles n := by
  have hne : ({k : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = n ∧ IsAdmissible P ∧ determinedCirclesCount P = k}).Nonempty :=
    ⟨determinedCirclesCount (standardConfig n),
      standardConfig n, card_standardConfig hn, isAdmissible_standardConfig hn, rfl⟩
  exact Nat.sInf_mem hne

/-- Standard upper bound `f(n) ≤ g(n)` for every `n ≥ 4`. -/
theorem minDeterminedCircles_le_upperBoundCircles {n : ℕ} (hn : 4 ≤ n) :
    minDeterminedCircles n ≤ upperBoundCircles n := by
  have hle := minDeterminedCircles_le_of_isAdmissible (isAdmissible_standardConfig hn)
  rwa [card_standardConfig hn, determinedCirclesCount_standardConfig hn] at hle

end StandardConstruction

end Papers.arxiv_2610_18918
