module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gábor P. Nagy, Douglas S. McNeil, Attila Vajda,
"Carlet's cyclic-additive conjecture for the Kasami monomials", arXiv:2610.07905,
https://arxiv.org/abs/2610.07905. Original paper copyright (c) 2026 Gábor P. Nagy,
Douglas S. McNeil, Attila Vajda, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Projective Fermat Cubic and Hessian Addition Laws

This module formalizes the projective Fermat cubic `X³ + Y³ + Z³ = 0` in characteristic two,
its abelian group structure with origin `(1 : 1 : 0)` transported from the nonsingular Weierstrass
model `y² + y = x³ + 1`, base-change functoriality, and the projective and affine Hessian addition
laws and `3`-torsion points from Section 8.1 of Gábor P. Nagy, Douglas S. McNeil, and Attila Vajda,
*Carlet's cyclic-additive conjecture for the Kasami monomials* (`arXiv:2610.07905`).

## Main declarations

- Projective Fermat cubic and chart constructors:
  `FermatCubic.ProjTriple`, `FermatCubic.projSetoid`, `FermatCubic.Point`, `FermatCubic.mkProj`,
  `FermatCubic.mkAffine`, `FermatCubic.mkInf`, `FermatCubic.weierstrassModel`,
  `FermatCubic.equivWeierstrass`, `FermatCubic.map`.
- Projective Hessian addition laws:
  `FermatCubic.projHessianX`, `FermatCubic.projHessianY`, `FermatCubic.projHessianZ`,
  `FermatCubic.hessianD0`, `FermatCubic.hessianNx`, `FermatCubic.hessianNy`,
  `FermatCubic.mkProj_add_mkProj`, `FermatCubic.projHessian_eq_zero_iff`,
  `FermatCubic.neg_mkProj`, `FermatCubic.two_nsmul_mkProj`.

## Source correspondence

`conjecture-proof-v3.tex` (`arXiv:2610.07905`) under standard Lean
axioms:
- Section 8.1:
  `FermatCubic.Point`, `FermatCubic.mkProj`, `FermatCubic.mkAffine`, `FermatCubic.mkInf`,
  `FermatCubic.mkProj_add_mkProj`, `FermatCubic.projHessian_eq_zero_iff`,
  `FermatCubic.neg_mkProj`, `FermatCubic.two_nsmul_mkProj`, `FermatCubic.hessianD0`,
  `FermatCubic.hessianNx`, `FermatCubic.hessianNy`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07905.FermatCubic

/-! ### Projective Fermat cubic and chart constructors -/

section ProjectiveCarrier

/-- Nonzero triples `(X, Y, Z) ∈ L³` satisfying the Fermat cubic equation `X³ + Y³ + Z³ = 0`. -/
abbrev ProjTriple (L : Type*) [Field L] : Type _ :=
  {p : L × L × L // p ≠ (0, 0, 0) ∧ p.1 ^ 3 + p.2.1 ^ 3 + p.2.2 ^ 3 = 0}

/-- Projective equivalence relation on `ProjTriple L` modulo multiplication by `Lˣ`. -/
def projSetoid (L : Type*) [Field L] : Setoid (ProjTriple L) where
  r p p' := ∃ u : Lˣ, p'.1 = ((u : L) * p.1.1, (u : L) * p.1.2.1, (u : L) * p.1.2.2)
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro p
      exact ⟨1, by simp⟩
    · intro p p' hrel
      rcases hrel with ⟨u, hu⟩
      refine ⟨u⁻¹, ?_⟩
      ext <;> simp [hu]
    · intro p₁ p₂ p₃ hr₁ hr₂
      rcases hr₁ with ⟨u₁, hu₁⟩
      rcases hr₂ with ⟨u₂, hu₂⟩
      refine ⟨u₂ * u₁, ?_⟩
      ext <;> simp [hu₁, hu₂, mul_assoc]

/-- The projective Fermat cubic `X³ + Y³ + Z³ = 0` over a field `L`. -/
def Point (L : Type*) [Field L] : Type _ :=
  Quotient (projSetoid L)

variable {L : Type*} [Field L]

/-- Construct a point on the projective Fermat cubic from homogeneous coordinates `(X : Y : Z)`. -/
def mkProj (X Y Z : L) (hne : (X, Y, Z) ≠ (0, 0, 0))
    (hcub : X ^ 3 + Y ^ 3 + Z ^ 3 = 0) : Point L :=
  Quotient.mk (projSetoid L) (⟨(X, Y, Z), hne, hcub⟩ : ProjTriple L)

lemma mkProj_def (X Y Z : L) (hne : (X, Y, Z) ≠ (0, 0, 0))
    (hcub : X ^ 3 + Y ^ 3 + Z ^ 3 = 0) :
    mkProj X Y Z hne hcub =
      Quotient.mk (projSetoid L) (⟨(X, Y, Z), hne, hcub⟩ : ProjTriple L) := rfl

/-- Two homogeneous triples represent the same projective Fermat point if and only if they differ
by a nonzero scalar factor. -/
theorem mkProj_eq_mkProj_iff {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : L}
    {hne₁ : (X₁, Y₁, Z₁) ≠ (0, 0, 0)} {hcub₁ : X₁ ^ 3 + Y₁ ^ 3 + Z₁ ^ 3 = 0}
    {hne₂ : (X₂, Y₂, Z₂) ≠ (0, 0, 0)} {hcub₂ : X₂ ^ 3 + Y₂ ^ 3 + Z₂ ^ 3 = 0} :
    mkProj X₁ Y₁ Z₁ hne₁ hcub₁ = mkProj X₂ Y₂ Z₂ hne₂ hcub₂ ↔
      ∃ c : L, c ≠ 0 ∧ X₂ = c * X₁ ∧ Y₂ = c * Y₁ ∧ Z₂ = c * Z₁ := by
  have hq : @Quotient.mk (ProjTriple L) (projSetoid L) ⟨(X₁, Y₁, Z₁), hne₁, hcub₁⟩ =
      @Quotient.mk (ProjTriple L) (projSetoid L) ⟨(X₂, Y₂, Z₂), hne₂, hcub₂⟩ ↔
      (projSetoid L).r ⟨(X₁, Y₁, Z₁), hne₁, hcub₁⟩ ⟨(X₂, Y₂, Z₂), hne₂, hcub₂⟩ :=
    Quotient.eq (r := projSetoid L)
  change (@Quotient.mk (ProjTriple L) (projSetoid L) ⟨(X₁, Y₁, Z₁), hne₁, hcub₁⟩ =
      @Quotient.mk (ProjTriple L) (projSetoid L) ⟨(X₂, Y₂, Z₂), hne₂, hcub₂⟩) ↔ _
  rw [hq]
  change (∃ u : Lˣ, (X₂, Y₂, Z₂) = ((u : L) * X₁, (u : L) * Y₁, (u : L) * Z₁)) ↔ _
  constructor
  · rintro ⟨u, hu⟩
    simp only [Prod.mk.injEq] at hu
    exact ⟨u, u.ne_zero, hu.1, hu.2.1, hu.2.2⟩
  · rintro ⟨c, hc, hX, hY, hZ⟩
    exact ⟨Units.mk0 c hc, Prod.ext hX (Prod.ext hY hZ)⟩

lemma smul_triple_ne_zero {X Y Z c : L} (hc : c ≠ 0) (hne : (X, Y, Z) ≠ (0, 0, 0)) :
    (c * X, c * Y, c * Z) ≠ (0, 0, 0) := by
  intro h
  simp only [Prod.mk.injEq, mul_eq_zero, hc, false_or] at h
  exact hne (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))

lemma smul_triple_cubic {X Y Z : L} (c : L) (hcub : X ^ 3 + Y ^ 3 + Z ^ 3 = 0) :
    (c * X) ^ 3 + (c * Y) ^ 3 + (c * Z) ^ 3 = 0 := by
  linear_combination c ^ 3 * hcub

/-- Scaling homogeneous coordinates by a nonzero scalar `c` leaves the projective point
unchanged. -/
theorem mkProj_mul_left {X Y Z c : L} (hc : c ≠ 0)
    {hne' : (c * X, c * Y, c * Z) ≠ (0, 0, 0)}
    {hcub' : (c * X) ^ 3 + (c * Y) ^ 3 + (c * Z) ^ 3 = 0}
    (hne : (X, Y, Z) ≠ (0, 0, 0)) (hcub : X ^ 3 + Y ^ 3 + Z ^ 3 = 0) :
    mkProj (c * X) (c * Y) (c * Z) hne' hcub' = mkProj X Y Z hne hcub :=
  (mkProj_eq_mkProj_iff.mpr ⟨c, hc, rfl, rfl, rfl⟩).symm

/-- Every point of `Point L` arises from `mkProj`. -/
theorem exists_mkProj (P : Point L) :
    ∃ (X Y Z : L) (hne : (X, Y, Z) ≠ (0, 0, 0)) (hcub : X ^ 3 + Y ^ 3 + Z ^ 3 = 0),
      P = mkProj X Y Z hne hcub := by
  rcases Quotient.exists_rep P with ⟨⟨⟨X, Y, Z⟩, hne, hcub⟩, rfl⟩
  exact ⟨X, Y, Z, hne, hcub, rfl⟩

/-- Finite instance on the projective Fermat cubic over a finite field. -/
instance instFinitePoint [Finite L] : Finite (Point L) := by
  have : Finite (ProjTriple L) := by unfold ProjTriple; infer_instance
  exact Quotient.finite (projSetoid L)

/-- Finite-type instance on the projective Fermat cubic over a finite field. -/
noncomputable instance instFintypePoint [Fintype L] : Fintype (Point L) := by
  classical
  have : Fintype (ProjTriple L) := by unfold ProjTriple; infer_instance
  exact Fintype.ofSurjective (Quotient.mk (projSetoid L)) Quotient.mk_surjective

end ProjectiveCarrier

section CharTwoCharts

open scoped CharTwo

section NoCharNeeded

variable {L : Type*} [Field L]

private lemma affine_triple_ne_zero (w t : L) : (w, t, (1 : L)) ≠ (0, 0, 0) := by
  simp

private lemma inf_triple_ne_zero (a : L) : ((1 : L), a, (0 : L)) ≠ (0, 0, 0) := by
  simp

lemma fromWeierstrass_ne_zero (x y : L) : (y, y + 1, x) ≠ (0, 0, 0) := by
  intro h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨rfl, h1, -⟩
  simp at h1

lemma four_pow_triple_ne_zero {X Y Z : L} (hne : (X, Y, Z) ≠ (0, 0, 0)) :
    (Y ^ 4, X ^ 4, Z ^ 4) ≠ (0, 0, 0) := by
  intro h
  simp only [Prod.mk.injEq, pow_eq_zero_iff (by norm_num : 4 ≠ 0)] at h
  exact hne (Prod.ext h.2.1 (Prod.ext h.1 h.2.2))

end NoCharNeeded

/-- The nonsingular Weierstrass curve `y² + y = x³ + 1` isomorphic to the Fermat cubic in
characteristic two. -/
def weierstrassModel (R : Type*) [CommRing R] : WeierstrassCurve R :=
  ⟨0, 0, 1, 0, 1⟩

lemma weierstrassModel_equation_iff {L : Type*} [Field L] (x y : L) :
    (weierstrassModel L).toAffine.Equation x y ↔ y ^ 2 + y = x ^ 3 + 1 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [weierstrassModel]

variable {L : Type*} [Field L] [CharP L 2]

private lemma affine_triple_cubic {w t : L} (h : w ^ 3 + t ^ 3 = 1) :
    w ^ 3 + t ^ 3 + (1 : L) ^ 3 = 0 := by
  rw [h, one_pow, CharTwo.add_self_eq_zero]

/-- Affine chart constructor `(w, t) ↦ (w : t : 1)` on the Fermat cubic `w³ + t³ = 1` in
characteristic two. -/
def mkAffine (w t : L) (h : w ^ 3 + t ^ 3 = 1) : Point L :=
  mkProj w t 1 (by simp) (by rw [h, one_pow, CharTwo.add_self_eq_zero])

lemma mkAffine_def (w t : L) (h : w ^ 3 + t ^ 3 = 1) :
    mkAffine w t h =
      mkProj w t 1 (by simp) (by rw [h, one_pow, CharTwo.add_self_eq_zero]) := rfl

private lemma inf_triple_cubic {a : L} (ha : a ^ 3 = 1) :
    (1 : L) ^ 3 + a ^ 3 + (0 : L) ^ 3 = 0 := by
  rw [one_pow, ha, zero_pow three_ne_zero, add_zero, CharTwo.add_self_eq_zero]

/-- Point-at-infinity constructor `a ↦ (1 : a : 0)` for `a³ = 1` in characteristic two. -/
def mkInf (a : L) (ha : a ^ 3 = 1) : Point L :=
  mkProj 1 a 0 (by simp)
    (by rw [one_pow, ha, zero_pow three_ne_zero, add_zero, CharTwo.add_self_eq_zero])

lemma mkInf_def (a : L) (ha : a ^ 3 = 1) :
    mkInf a ha = mkProj 1 a 0 (by simp)
      (by rw [one_pow, ha, zero_pow three_ne_zero, add_zero, CharTwo.add_self_eq_zero]) := rfl

@[simp, grind =]
theorem mkAffine_inj {w₁ t₁ w₂ t₂ : L} {h₁ : w₁ ^ 3 + t₁ ^ 3 = 1}
    {h₂ : w₂ ^ 3 + t₂ ^ 3 = 1} :
    mkAffine w₁ t₁ h₁ = mkAffine w₂ t₂ h₂ ↔ w₁ = w₂ ∧ t₁ = t₂ := by
  rw [mkAffine_def, mkAffine_def, mkProj_eq_mkProj_iff]
  constructor
  · rintro ⟨c, -, hw, ht, hc1⟩
    have hc : c = 1 := by simpa using hc1.symm
    subst hc
    exact ⟨by simpa using hw.symm, by simpa using ht.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨1, one_ne_zero, by simp, by simp, by simp⟩

@[simp, grind =]
theorem mkInf_inj {a₁ a₂ : L} {ha₁ : a₁ ^ 3 = 1} {ha₂ : a₂ ^ 3 = 1} :
    mkInf a₁ ha₁ = mkInf a₂ ha₂ ↔ a₁ = a₂ := by
  rw [mkInf_def, mkInf_def, mkProj_eq_mkProj_iff]
  constructor
  · rintro ⟨c, -, hc1, ha, -⟩
    have hc : c = 1 := by simpa using hc1.symm
    subst hc
    simpa using ha.symm
  · rintro rfl
    exact ⟨1, one_ne_zero, by simp, by simp, by simp⟩

@[simp]
theorem mkAffine_ne_mkInf {w t a : L} {h : w ^ 3 + t ^ 3 = 1} {ha : a ^ 3 = 1} :
    mkAffine w t h ≠ mkInf a ha := by
  rw [mkAffine_def, mkInf_def, Ne, mkProj_eq_mkProj_iff]
  rintro ⟨c, hc, -, -, h0⟩
  rw [mul_one] at h0
  exact hc h0.symm

@[simp]
theorem mkInf_ne_mkAffine {w t a : L} {h : w ^ 3 + t ^ 3 = 1} {ha : a ^ 3 = 1} :
    mkInf a ha ≠ mkAffine w t h :=
  mkAffine_ne_mkInf.symm

lemma div_cubic_of_proj {X Y Z : L} (hZ : Z ≠ 0) (hcub : X ^ 3 + Y ^ 3 + Z ^ 3 = 0) :
    (X / Z) ^ 3 + (Y / Z) ^ 3 = 1 := by
  have hZ3 : Z ^ 3 ≠ 0 := pow_ne_zero 3 hZ
  have hXY : X ^ 3 + Y ^ 3 = Z ^ 3 := CharTwo.add_eq_zero.mp hcub
  rw [div_pow, div_pow, ← add_div, hXY, div_self hZ3]

/-- When `Z ≠ 0`, `(X : Y : Z)` equals the affine point `(X / Z, Y / Z)`. -/
theorem mkProj_eq_mkAffine_of_ne_zero {X Y Z : L} (hne : (X, Y, Z) ≠ (0, 0, 0))
    (hcub : X ^ 3 + Y ^ 3 + Z ^ 3 = 0) (hZ : Z ≠ 0) :
    mkProj X Y Z hne hcub = mkAffine (X / Z) (Y / Z) (div_cubic_of_proj hZ hcub) := by
  rw [mkAffine_def, mkProj_eq_mkProj_iff]
  refine ⟨Z⁻¹, inv_ne_zero hZ, ?_, ?_, ?_⟩
  · ring
  · ring
  · exact (inv_mul_cancel₀ hZ).symm

lemma ratio_cube_eq_one_of_Z_eq_zero {X Y Z : L} (hne : (X, Y, Z) ≠ (0, 0, 0))
    (hcub : X ^ 3 + Y ^ 3 + Z ^ 3 = 0) (hZ : Z = 0) :
    X ≠ 0 ∧ (Y / X) ^ 3 = 1 := by
  subst hZ
  simp only [zero_pow three_ne_zero, add_zero] at hcub
  have hXY : X ^ 3 = Y ^ 3 := CharTwo.add_eq_zero.mp hcub
  have hX : X ≠ 0 := by
    intro hX0
    subst hX0
    simp only [zero_pow three_ne_zero] at hXY
    have hY0 : Y = 0 := (pow_eq_zero_iff three_ne_zero).mp hXY.symm
    exact hne (by simp [hY0])
  refine ⟨hX, ?_⟩
  rw [div_pow, ← hXY, div_self (pow_ne_zero 3 hX)]

/-- When `Z = 0`, `(X : Y : Z)` equals the point at infinity `(1 : Y / X : 0)`. -/
theorem mkProj_eq_mkInf_of_eq_zero {X Y Z : L} (hne : (X, Y, Z) ≠ (0, 0, 0))
    (hcub : X ^ 3 + Y ^ 3 + Z ^ 3 = 0) (hZ : Z = 0) :
    mkProj X Y Z hne hcub =
      mkInf (Y / X) (ratio_cube_eq_one_of_Z_eq_zero hne hcub hZ).2 := by
  have hX : X ≠ 0 := (ratio_cube_eq_one_of_Z_eq_zero hne hcub hZ).1
  rw [mkInf_def, mkProj_eq_mkProj_iff]
  refine ⟨X⁻¹, inv_ne_zero hX, (inv_mul_cancel₀ hX).symm, ?_, ?_⟩
  · ring
  · simp [hZ]

/-- Partition of `Point L`: every projective Fermat point is either an affine point `mkAffine w t h`
or a point at infinity `mkInf a ha`. -/
theorem eq_mkAffine_or_eq_mkInf (P : Point L) :
    (∃ (w t : L) (h : w ^ 3 + t ^ 3 = 1), P = mkAffine w t h) ∨
      (∃ (a : L) (ha : a ^ 3 = 1), P = mkInf a ha) := by
  rcases exists_mkProj P with ⟨X, Y, Z, hne, hcub, rfl⟩
  by_cases hZ : Z = 0
  · right
    exact ⟨Y / X, (ratio_cube_eq_one_of_Z_eq_zero hne hcub hZ).2,
      mkProj_eq_mkInf_of_eq_zero hne hcub hZ⟩
  · left
    exact ⟨X / Z, Y / Z, div_cubic_of_proj hZ hcub,
      mkProj_eq_mkAffine_of_ne_zero hne hcub hZ⟩

/-! ### Weierstrass equivalence and abelian group structure -/

lemma weierstrassModel_Δ : (weierstrassModel L).Δ = 1 := by
  rw [WeierstrassCurve.Δ_of_char_two]
  simp [weierstrassModel]

/-- Nonsingularity of `weierstrassModel L` in characteristic two (`Δ = 1`). -/
instance instIsEllipticWeierstrassModel : (weierstrassModel L).IsElliptic where
  isUnit := by
    rw [weierstrassModel_Δ]
    exact isUnit_one

lemma weierstrassModel_negY (x y : L) :
    (weierstrassModel L).toAffine.negY x y = y + 1 := by
  simp [WeierstrassCurve.Affine.negY, weierstrassModel]

lemma toWeierstrass_eq_of_proj {X Y Z : L} (hcub : X ^ 3 + Y ^ 3 + Z ^ 3 = 0)
    (hXY : X + Y ≠ 0) :
    (weierstrassModel L).toAffine.Equation (Z / (X + Y)) (X / (X + Y)) := by
  rw [weierstrassModel_equation_iff]
  have h3 : (X + Y) ^ 3 ≠ 0 := pow_ne_zero 3 hXY
  apply mul_right_cancel₀ h3
  have hcalc1 : ((X / (X + Y)) ^ 2 + X / (X + Y)) * (X + Y) ^ 3 =
      X ^ 2 * (X + Y) + X * (X + Y) ^ 2 := by
    field_simp
  have hcalc2 : ((Z / (X + Y)) ^ 3 + 1) * (X + Y) ^ 3 = Z ^ 3 + (X + Y) ^ 3 := by
    field_simp
  rw [hcalc1, hcalc2]
  apply CharTwo.add_eq_zero.mp
  calc
    X ^ 2 * (X + Y) + X * (X + Y) ^ 2 + (Z ^ 3 + (X + Y) ^ 3)
        = (X ^ 3 + Y ^ 3 + Z ^ 3) + 2 * (X ^ 3 + 3 * X ^ 2 * Y + 2 * X * Y ^ 2) := by ring
    _ = 0 := by simp [hcub]

/-- Auxiliary map sending a homogeneous Fermat cubic triple to the corresponding affine Weierstrass
point on `y² + y = x³ + 1`. -/
noncomputable def tripleToWeierstrass (p : ProjTriple L) :
    (weierstrassModel L).toAffine.Point := by
  classical
  exact if hXY : p.1.1 + p.1.2.1 = 0 then 0
    else WeierstrassCurve.Affine.Point.mk (toWeierstrass_eq_of_proj p.2.2 hXY)

lemma fromWeierstrass_cubic {x y : L}
    (heq : (weierstrassModel L).toAffine.Equation x y) :
    y ^ 3 + (y + 1) ^ 3 + x ^ 3 = 0 := by
  rw [weierstrassModel_equation_iff] at heq
  have h1 : y ^ 2 + y + x ^ 3 + 1 = 0 := by
    have := CharTwo.add_eq_zero.mpr heq
    calc y ^ 2 + y + x ^ 3 + 1 = (y ^ 2 + y) + (x ^ 3 + 1) := by ring
      _ = 0 := this
  calc
    y ^ 3 + (y + 1) ^ 3 + x ^ 3
        = (y ^ 2 + y + x ^ 3 + 1) + 2 * (y ^ 3 + y ^ 2 + y) := by ring
    _ = 0 := by simp [h1]

end CharTwoCharts

section EquivWeierstrass

open scoped CharTwo

/-- Explicit bijection between `Point L` and the Mathlib nonsingular Weierstrass point type of
`y² + y = x³ + 1`, sending `[1 : 1 : 0]` to `0` and `[X : Y : Z]` (with `X + Y ≠ 0`) to
`(Z / (X + Y), X / (X + Y))`, with inverse `(x, y) ↦ [y : y + 1 : x]`. -/
noncomputable def equivWeierstrass (L : Type*) [Field L] [CharP L 2] :
    Point L ≃ (weierstrassModel L).toAffine.Point where
  toFun := Quotient.lift tripleToWeierstrass (by
    intro p₁ p₂ hrel
    rcases p₁ with ⟨⟨X₁, Y₁, Z₁⟩, hne₁, hcub₁⟩
    rcases p₂ with ⟨⟨X₂, Y₂, Z₂⟩, hne₂, hcub₂⟩
    rcases hrel with ⟨u, hu⟩
    classical
    simp only [Prod.mk.injEq] at hu
    rcases hu with ⟨rfl, rfl, rfl⟩
    simp only [tripleToWeierstrass]
    have hu0 : (u : L) ≠ 0 := u.ne_zero
    have hadd : (u : L) * X₁ + (u : L) * Y₁ = (u : L) * (X₁ + Y₁) := (mul_add _ _ _).symm
    by_cases hXY : X₁ + Y₁ = 0
    · have hXY' : (u : L) * X₁ + (u : L) * Y₁ = 0 := by rw [hadd, hXY, mul_zero]
      rw [dite_eq_left hXY, dite_eq_left hXY']
    · have hXY' : (u : L) * X₁ + (u : L) * Y₁ ≠ 0 := by
        rw [hadd]
        exact mul_ne_zero hu0 hXY
      rw [dite_eq_right hXY, dite_eq_right hXY']
      simp only [WeierstrassCurve.Affine.Point.mk, WeierstrassCurve.Affine.Point.some.injEq]
      refine ⟨?_, ?_⟩ <;> rw [hadd, mul_div_mul_left _ _ hu0])
  invFun
    | .zero => mkInf 1 (by simp)
    | .some x y h =>
      mkProj y (y + 1) x (fromWeierstrass_ne_zero x y)
        (fromWeierstrass_cubic h.1)
  left_inv P := by
    classical
    rcases exists_mkProj P with ⟨X, Y, Z, hne, hcub, rfl⟩
    change (match tripleToWeierstrass ⟨(X, Y, Z), hne, hcub⟩ with
      | .zero => mkInf 1 (by simp)
      | .some x y h => mkProj y (y + 1) x (fromWeierstrass_ne_zero x y)
          (fromWeierstrass_cubic h.1)) = mkProj X Y Z hne hcub
    simp only [tripleToWeierstrass]
    by_cases hXY : X + Y = 0
    · rw [dite_eq_left hXY]
      change mkInf 1 (by simp) = mkProj X Y Z hne hcub
      have hYX : Y = X := CharTwo.add_eq_zero.mp (by rwa [add_comm] at hXY)
      have hZ3 : Z ^ 3 = 0 := by simpa [hYX] using hcub
      have hZ : Z = 0 := (pow_eq_zero_iff three_ne_zero).mp hZ3
      have hX : X ≠ 0 := by
        intro hX0
        exact hne (by simp [hX0, hYX, hZ])
      rw [mkInf_def, mkProj_eq_mkProj_iff]
      exact ⟨X, hX, (mul_one X).symm, by rw [hYX, mul_one], by rw [hZ, mul_zero]⟩
    · rw [dite_eq_right hXY]
      simp only [WeierstrassCurve.Affine.Point.mk]
      rw [mkProj_eq_mkProj_iff]
      refine ⟨X + Y, hXY, ?_, ?_, ?_⟩
      · exact (mul_div_cancel₀ X hXY).symm
      · have h1 : (X + Y) * (X / (X + Y) + 1) = X + (X + Y) := by
          rw [mul_add, mul_one, mul_div_cancel₀ X hXY]
        rw [h1, CharTwo.add_cancel_left]
      · exact (mul_div_cancel₀ Z hXY).symm
  right_inv Q := by
    classical
    rcases Q with (_ | ⟨x, y, h⟩)
    · change tripleToWeierstrass ⟨(1, 1, 0), inf_triple_ne_zero 1,
        inf_triple_cubic (by simp)⟩ = 0
      simp [tripleToWeierstrass]
    · change tripleToWeierstrass ⟨(y, y + 1, x), fromWeierstrass_ne_zero x y,
        fromWeierstrass_cubic h.1⟩ = .some x y h
      have hy1 : y + (y + 1) = 1 := by simp
      have hy0 : y + (y + 1) ≠ 0 := by rw [hy1]; exact one_ne_zero
      simp only [tripleToWeierstrass, dite_eq_right hy0, WeierstrassCurve.Affine.Point.mk,
        WeierstrassCurve.Affine.Point.some.injEq]
      rw [hy1, div_one, div_one]
      exact ⟨rfl, rfl⟩

variable {L : Type*} [Field L] [CharP L 2]

lemma equivWeierstrass_mkProj_of_add_eq_zero {X Y Z : L} (hne : (X, Y, Z) ≠ (0, 0, 0))
    (hcub : X ^ 3 + Y ^ 3 + Z ^ 3 = 0) (hXY : X + Y = 0) :
    equivWeierstrass L (mkProj X Y Z hne hcub) = 0 := by
  change tripleToWeierstrass ⟨(X, Y, Z), hne, hcub⟩ = 0
  simp [tripleToWeierstrass, hXY]

lemma equivWeierstrass_mkProj_of_add_ne_zero {X Y Z : L} (hne : (X, Y, Z) ≠ (0, 0, 0))
    (hcub : X ^ 3 + Y ^ 3 + Z ^ 3 = 0) (hXY : X + Y ≠ 0) :
    equivWeierstrass L (mkProj X Y Z hne hcub) =
      WeierstrassCurve.Affine.Point.mk (toWeierstrass_eq_of_proj hcub hXY) := by
  change tripleToWeierstrass ⟨(X, Y, Z), hne, hcub⟩ = _
  simp [tripleToWeierstrass, hXY]

/-- Abelian group structure on the projective Fermat cubic `Point L` with origin `(1 : 1 : 0)`,
transported across `equivWeierstrass L` from the nonsingular Weierstrass model `y² + y = x³ + 1`. -/
noncomputable instance instAddCommGroupPoint : AddCommGroup (Point L) := by
  let _ : DecidableEq L := Classical.decEq L
  exact (equivWeierstrass L).addCommGroup

private lemma equivWeierstrass_zero : equivWeierstrass L 0 = 0 := by
  let _ : DecidableEq L := Classical.decEq L
  exact (equivWeierstrass L).apply_symm_apply 0

private lemma equivWeierstrass_add [inst : DecidableEq L] (A B : Point L) :
    equivWeierstrass L (A + B) = equivWeierstrass L A + equivWeierstrass L B := by
  obtain rfl : inst = Classical.decEq L := Subsingleton.elim _ _
  exact (equivWeierstrass L).apply_symm_apply _

private lemma equivWeierstrass_neg (A : Point L) :
    equivWeierstrass L (-A) = -equivWeierstrass L A := by
  let _ : DecidableEq L := Classical.decEq L
  exact (equivWeierstrass L).apply_symm_apply _

private lemma equivWeierstrass_symm_add [DecidableEq L]
    (Q₁ Q₂ : (weierstrassModel L).toAffine.Point) :
    (equivWeierstrass L).symm (Q₁ + Q₂) =
      (equivWeierstrass L).symm Q₁ + (equivWeierstrass L).symm Q₂ := by
  apply (equivWeierstrass L).injective
  rw [equivWeierstrass_add]
  simp

private lemma equivWeierstrass_symm_sub [DecidableEq L]
    (Q₁ Q₂ : (weierstrassModel L).toAffine.Point) :
    (equivWeierstrass L).symm (Q₁ - Q₂) =
      (equivWeierstrass L).symm Q₁ - (equivWeierstrass L).symm Q₂ := by
  apply (equivWeierstrass L).injective
  rw [sub_eq_add_neg, sub_eq_add_neg, equivWeierstrass_add, equivWeierstrass_neg]
  simp

/-- The additive identity on `Point L` is the point at infinity `(1 : 1 : 0)`. -/
theorem zero_eq_mkInf : (0 : Point L) = mkInf 1 (by simp) := by
  apply (equivWeierstrass L).injective
  rw [equivWeierstrass_zero, mkInf_def, equivWeierstrass_mkProj_of_add_eq_zero _ _ (by simp)]

/-- Inhabited instance on `Point L` with default `(1 : 1 : 0)`. -/
noncomputable instance instInhabitedPoint : Inhabited (Point L) := ⟨0⟩

@[simp, grind =]
theorem mkInf_one : mkInf (1 : L) (by simp) = 0 := zero_eq_mkInf.symm

@[simp, grind =]
theorem mkInf_eq_zero_iff {a : L} {ha : a ^ 3 = 1} : mkInf a ha = 0 ↔ a = 1 := by
  rw [zero_eq_mkInf, mkInf_inj]

@[simp]
theorem mkAffine_ne_zero {w t : L} {h : w ^ 3 + t ^ 3 = 1} : mkAffine w t h ≠ 0 := by
  rw [zero_eq_mkInf]
  exact mkAffine_ne_mkInf

/-- A projective point `(X : Y : Z)` equals the origin `0` if and only if `X = Y` (equivalently
`X + Y = 0` in characteristic two). -/
theorem mkProj_eq_zero_iff {X Y Z : L} (hne : (X, Y, Z) ≠ (0, 0, 0))
    (hcub : X ^ 3 + Y ^ 3 + Z ^ 3 = 0) :
    mkProj X Y Z hne hcub = 0 ↔ X + Y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hXY
    have he := congr_arg (equivWeierstrass L) h
    rw [equivWeierstrass_mkProj_of_add_ne_zero hne hcub hXY, equivWeierstrass_zero] at he
    exact WeierstrassCurve.Affine.Point.some_ne_zero _ he
  · apply (equivWeierstrass L).injective
    rw [equivWeierstrass_mkProj_of_add_eq_zero hne hcub h, equivWeierstrass_zero]

/-- A point `Q` on the Weierstrass model corresponds to a point at infinity of `Point L` if and
only if `Q = 0` or its `x`-coordinate vanishes. -/
private lemma symm_eq_mkInf_iff (Q : (weierstrassModel L).toAffine.Point) :
    (∃ (a : L) (ha : a ^ 3 = 1), (equivWeierstrass L).symm Q = mkInf a ha) ↔
      Q = 0 ∨ ∃ (y : L) (h : (weierstrassModel L).toAffine.Nonsingular 0 y),
        Q = .some 0 y h := by
  rcases Q with (_ | ⟨x, y, h⟩)
  · simp only [WeierstrassCurve.Affine.Point.zero_def, true_or, iff_true]
    exact ⟨1, by simp, rfl⟩
  · constructor
    · rintro ⟨a, ha, heq⟩
      right
      have hsymm : (equivWeierstrass L).symm (WeierstrassCurve.Affine.Point.some x y h) =
          mkProj y (y + 1) x (fromWeierstrass_ne_zero x y) (fromWeierstrass_cubic h.1) := rfl
      rw [hsymm, mkInf_def, mkProj_eq_mkProj_iff] at heq
      rcases heq with ⟨c, hc_ne, -, -, hx⟩
      have hx0 : x = 0 := (mul_eq_zero.mp hx.symm).resolve_left hc_ne
      subst hx0
      exact ⟨y, h, rfl⟩
    · rintro (h0 | ⟨y', h', heq⟩)
      · exact absurd h0 (WeierstrassCurve.Affine.Point.some_ne_zero h)
      · injection heq with hx hy
        subst hx hy
        have heq0 : y ^ 2 + y = 1 := by
          have := (weierstrassModel_equation_iff 0 y).mp h.1
          simpa using this
        have hy_ne : y ≠ 0 := by
          intro hy0
          subst hy0
          simp at heq0
        have hy3 : y ^ 3 = 1 := by
          calc y ^ 3 = y * y ^ 2 := by ring
            _ = y * (y + 1) := by rw [CharTwo.add_eq_iff_eq_add.mp heq0, add_comm]
            _ = y ^ 2 + y := by ring
            _ = 1 := heq0
        refine ⟨y, hy3, ?_⟩
        have hsymm : (equivWeierstrass L).symm (WeierstrassCurve.Affine.Point.some 0 y h) =
            mkProj y (y + 1) 0 (fromWeierstrass_ne_zero 0 y) (fromWeierstrass_cubic h.1) := rfl
        rw [hsymm, mkInf_def, mkProj_eq_mkProj_iff]
        refine ⟨y⁻¹, inv_ne_zero hy_ne, (inv_mul_cancel₀ hy_ne).symm, ?_, by simp⟩
        have hy2 : y + 1 = y ^ 2 := by
          have := CharTwo.add_eq_iff_eq_add.mp heq0
          rw [this, add_comm]
        rw [hy2]
        field_simp

end EquivWeierstrass

/-! ### Base-change functoriality -/

section Functoriality

open scoped CharTwo

section MapTriples

variable {L L' : Type*} [Field L] [Field L']

lemma map_triple_ne_zero (f : L →+* L') {X Y Z : L} (hne : (X, Y, Z) ≠ (0, 0, 0)) :
    (f X, f Y, f Z) ≠ (0, 0, 0) := by
  intro h
  simp only [Prod.mk.injEq, map_eq_zero] at h
  exact hne (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))

private lemma map_triple_cubic (f : L →+* L') {X Y Z : L} (hcub : X ^ 3 + Y ^ 3 + Z ^ 3 = 0) :
    (f X) ^ 3 + (f Y) ^ 3 + (f Z) ^ 3 = 0 := by
  simpa [map_add, map_pow] using congr_arg f hcub

end MapTriples

variable {L L' L'' : Type*} [Field L] [CharP L 2] [Field L'] [CharP L' 2]
  [Field L''] [CharP L'' 2]

/-- Underlying function of base-change functoriality on `Point L` induced by `f : L →+* L'`. -/
def mapFun (f : L →+* L') : Point L → Point L' :=
  Quotient.map
    (fun p ↦ ⟨(f p.1.1, f p.1.2.1, f p.1.2.2),
      map_triple_ne_zero f p.2.1, by simpa [map_add, map_pow] using congr_arg f p.2.2⟩)
    (by
      intro p₁ p₂ hrel
      rcases hrel with ⟨u, hu⟩
      refine ⟨Units.map f.toMonoidHom u, ?_⟩
      ext <;> simp [hu])

lemma equivWeierstrass_mapFun (f : L →+* L') (P : Point L) :
    equivWeierstrass L' (mapFun f P) =
      match equivWeierstrass L P with
      | .zero => .zero
      | .some x y h => WeierstrassCurve.Affine.Point.mk (x := f x) (y := f y) (by
          rw [weierstrassModel_equation_iff]
          have heq := (weierstrassModel_equation_iff x y).mp h.1
          simpa [map_add, map_pow] using congr_arg f heq) := by
  rcases exists_mkProj P with ⟨X, Y, Z, hne, hcub, rfl⟩
  have hmk : mapFun f (mkProj X Y Z hne hcub) =
      mkProj (f X) (f Y) (f Z) (map_triple_ne_zero f hne) (map_triple_cubic f hcub) := rfl
  rw [hmk]
  by_cases hXY : X + Y = 0
  · have hfXY : f X + f Y = 0 := by rw [← map_add, hXY, map_zero]
    rw [equivWeierstrass_mkProj_of_add_eq_zero hne hcub hXY,
      equivWeierstrass_mkProj_of_add_eq_zero _ _ hfXY]
    rfl
  · have hfXY : f X + f Y ≠ 0 := by
      rw [← map_add]
      exact (map_ne_zero f).mpr hXY
    rw [equivWeierstrass_mkProj_of_add_ne_zero hne hcub hXY,
      equivWeierstrass_mkProj_of_add_ne_zero _ _ hfXY]
    simp only [WeierstrassCurve.Affine.Point.mk, WeierstrassCurve.Affine.Point.some.injEq]
    rw [← map_add, ← map_div₀, ← map_div₀]
    exact ⟨rfl, rfl⟩

/-- Base-change group homomorphism `Point L →+ Point L'` induced by a ring homomorphism
`f : L →+* L'` between fields of characteristic two. -/
noncomputable def map (f : L →+* L') : Point L →+ Point L' where
  toFun := mapFun f
  map_zero' := by
    rw [zero_eq_mkInf, zero_eq_mkInf, mkInf_def, mkInf_def]
    have hmk : mapFun f (mkProj (1 : L) 1 0 (inf_triple_ne_zero (1 : L))
          (inf_triple_cubic (by simp))) =
        mkProj (f 1) (f 1) (f 0)
          (map_triple_ne_zero f (inf_triple_ne_zero (1 : L)))
          (map_triple_cubic f (inf_triple_cubic (by simp))) := rfl
    rw [hmk, mkProj_eq_mkProj_iff]
    exact ⟨1, one_ne_zero, by simp, by simp, by simp⟩
  map_add' P₁ P₂ := by
    classical
    let _ : DecidableEq L := Classical.decEq L
    let _ : DecidableEq L' := Classical.decEq L'
    apply (equivWeierstrass L').injective
    rw [equivWeierstrass_add, equivWeierstrass_mapFun, equivWeierstrass_mapFun,
      equivWeierstrass_mapFun, equivWeierstrass_add]
    rcases equivWeierstrass L P₁ with (_ | ⟨x₁, y₁, h₁⟩) <;>
      rcases equivWeierstrass L P₂ with (_ | ⟨x₂, y₂, h₂⟩)
    · rfl
    · simp [← WeierstrassCurve.Affine.Point.zero_def]
    · simp [← WeierstrassCurve.Affine.Point.zero_def]
    · by_cases hxy : x₁ = x₂ ∧ y₁ = (weierstrassModel L).toAffine.negY x₂ y₂
      · rcases hxy with ⟨rfl, hy⟩
        rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy]
        have hy' : f y₁ = (weierstrassModel L').toAffine.negY (f x₁) (f y₂) := by
          rw [weierstrassModel_negY] at hy ⊢
          simpa [map_add] using congr_arg f hy
        simp only [WeierstrassCurve.Affine.Point.mk]
        rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy']
        rfl
      · rw [WeierstrassCurve.Affine.Point.add_some hxy]
        have hxy' : ¬(f x₁ = f x₂ ∧ f y₁ = (weierstrassModel L').toAffine.negY (f x₂) (f y₂)) := by
          rintro ⟨hfx, hfy⟩
          apply hxy
          refine ⟨f.injective hfx, ?_⟩
          rw [weierstrassModel_negY] at hfy ⊢
          apply f.injective
          simpa [map_add] using hfy
        simp only [WeierstrassCurve.Affine.Point.mk]
        rw [WeierstrassCurve.Affine.Point.add_some hxy']
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        have hslope : (weierstrassModel L').toAffine.slope (f x₁) (f x₂) (f y₁) (f y₂) =
            f ((weierstrassModel L).toAffine.slope x₁ x₂ y₁ y₂) := by
          by_cases hx : x₁ = x₂
          · subst hx
            have hy : y₁ ≠ (weierstrassModel L).toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
            have hy' : f y₁ ≠ (weierstrassModel L').toAffine.negY (f x₁) (f y₂) :=
              fun h ↦ hxy' ⟨rfl, h⟩
            rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy,
              WeierstrassCurve.Affine.slope_of_Y_ne rfl hy']
            simp [weierstrassModel, WeierstrassCurve.Affine.negY]
          · have hx' : f x₁ ≠ f x₂ := fun h ↦ hx (f.injective h)
            rw [WeierstrassCurve.Affine.slope_of_X_ne hx,
              WeierstrassCurve.Affine.slope_of_X_ne hx']
            simp
        have haddX : (weierstrassModel L').toAffine.addX (f x₁) (f x₂)
              ((weierstrassModel L').toAffine.slope (f x₁) (f x₂) (f y₁) (f y₂)) =
            f ((weierstrassModel L).toAffine.addX x₁ x₂
              ((weierstrassModel L).toAffine.slope x₁ x₂ y₁ y₂)) := by
          rw [hslope]
          simp [WeierstrassCurve.Affine.addX, weierstrassModel]
        refine ⟨haddX.symm, ?_⟩
        rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.addY, haddX, hslope]
        simp [WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY, weierstrassModel]

@[simp, grind =]
theorem map_mkProj (f : L →+* L') (X Y Z : L) (hne : (X, Y, Z) ≠ (0, 0, 0))
    (hcub : X ^ 3 + Y ^ 3 + Z ^ 3 = 0) :
    map f (mkProj X Y Z hne hcub) =
      mkProj (f X) (f Y) (f Z) (map_triple_ne_zero f hne)
        (by simpa [map_add, map_pow] using congr_arg f hcub) := rfl

@[simp, grind =]
theorem map_mkAffine (f : L →+* L') (w t : L) (h : w ^ 3 + t ^ 3 = 1) :
    map f (mkAffine w t h) =
      mkAffine (f w) (f t) (by simpa [map_add, map_pow] using congr_arg f h) := by
  rw [mkAffine_def, mkAffine_def, map_mkProj, mkProj_eq_mkProj_iff]
  exact ⟨1, one_ne_zero, by simp, by simp, by simp⟩

@[simp, grind =]
theorem map_mkInf (f : L →+* L') (a : L) (ha : a ^ 3 = 1) :
    map f (mkInf a ha) = mkInf (f a) (by simpa [map_pow] using congr_arg f ha) := by
  rw [mkInf_def, mkInf_def, map_mkProj, mkProj_eq_mkProj_iff]
  exact ⟨1, one_ne_zero, by simp, by simp, by simp⟩

/-- Base-change along any field homomorphism is injective on `Point`. -/
theorem map_injective (f : L →+* L') : Function.Injective (map f) := by
  intro P₁ P₂ h
  rcases eq_mkAffine_or_eq_mkInf P₁ with (⟨w₁, t₁, hw₁, rfl⟩ | ⟨a₁, ha₁, rfl⟩) <;>
    rcases eq_mkAffine_or_eq_mkInf P₂ with (⟨w₂, t₂, hw₂, rfl⟩ | ⟨a₂, ha₂, rfl⟩)
  · simp only [map_mkAffine, mkAffine_inj] at h ⊢
    exact ⟨f.injective h.1, f.injective h.2⟩
  · simp only [map_mkAffine, map_mkInf] at h
    exact absurd h mkAffine_ne_mkInf
  · simp only [map_mkAffine, map_mkInf] at h
    exact absurd h mkInf_ne_mkAffine
  · simp only [map_mkInf, mkInf_inj] at h ⊢
    exact f.injective h

@[simp]
theorem map_id (P : Point L) : map (RingHom.id L) P = P := by
  rcases exists_mkProj P with ⟨X, Y, Z, hne, hcub, rfl⟩
  rw [map_mkProj]
  rfl

theorem map_comp (g : L' →+* L'') (f : L →+* L') (P : Point L) :
    map g (map f P) = map (g.comp f) P := by
  rcases exists_mkProj P with ⟨X, Y, Z, hne, hcub, rfl⟩
  rw [map_mkProj, map_mkProj, map_mkProj]
  rfl

end Functoriality

/-! ### Projective and affine Hessian addition laws -/

section HessianDefs

variable {L : Type*} [Field L]

/-- Projective Hessian `X`-coordinate `Y₁² X₂ Z₂ + Y₂² X₁ Z₁`. -/
def projHessianX (X₁ Y₁ Z₁ X₂ Y₂ Z₂ : L) : L :=
  Y₁ ^ 2 * X₂ * Z₂ + Y₂ ^ 2 * X₁ * Z₁

lemma projHessianX_def (X₁ Y₁ Z₁ X₂ Y₂ Z₂ : L) :
    projHessianX X₁ Y₁ Z₁ X₂ Y₂ Z₂ = Y₁ ^ 2 * X₂ * Z₂ + Y₂ ^ 2 * X₁ * Z₁ := rfl

/-- Projective Hessian `Y`-coordinate `X₁² Y₂ Z₂ + X₂² Y₁ Z₁`. -/
def projHessianY (X₁ Y₁ Z₁ X₂ Y₂ Z₂ : L) : L :=
  X₁ ^ 2 * Y₂ * Z₂ + X₂ ^ 2 * Y₁ * Z₁

lemma projHessianY_def (X₁ Y₁ Z₁ X₂ Y₂ Z₂ : L) :
    projHessianY X₁ Y₁ Z₁ X₂ Y₂ Z₂ = X₁ ^ 2 * Y₂ * Z₂ + X₂ ^ 2 * Y₁ * Z₁ := rfl

/-- Projective Hessian `Z`-coordinate `X₁ Y₁ Z₂² + X₂ Y₂ Z₁²`. -/
def projHessianZ (X₁ Y₁ Z₁ X₂ Y₂ Z₂ : L) : L :=
  X₁ * Y₁ * Z₂ ^ 2 + X₂ * Y₂ * Z₁ ^ 2

lemma projHessianZ_def (X₁ Y₁ Z₁ X₂ Y₂ Z₂ : L) :
    projHessianZ X₁ Y₁ Z₁ X₂ Y₂ Z₂ = X₁ * Y₁ * Z₂ ^ 2 + X₂ * Y₂ * Z₁ ^ 2 := rfl

/-- Affine Hessian denominator `D₀(w₁, t₁, w₂, t₂) = w₁ t₁ + w₂ t₂`. -/
def hessianD0 (w₁ t₁ w₂ t₂ : L) : L :=
  w₁ * t₁ + w₂ * t₂

lemma hessianD0_def (w₁ t₁ w₂ t₂ : L) :
    hessianD0 w₁ t₁ w₂ t₂ = w₁ * t₁ + w₂ * t₂ := rfl

/-- Affine Hessian `w`-numerator `Nₓ(w₁, t₁, w₂, t₂) = t₁² w₂ + t₂² w₁`. -/
def hessianNx (w₁ t₁ w₂ t₂ : L) : L :=
  t₁ ^ 2 * w₂ + t₂ ^ 2 * w₁

lemma hessianNx_def (w₁ t₁ w₂ t₂ : L) :
    hessianNx w₁ t₁ w₂ t₂ = t₁ ^ 2 * w₂ + t₂ ^ 2 * w₁ := rfl

/-- Affine Hessian `t`-numerator `N_y(w₁, t₁, w₂, t₂) = w₁² t₂ + w₂² t₁`. -/
def hessianNy (w₁ t₁ w₂ t₂ : L) : L :=
  w₁ ^ 2 * t₂ + w₂ ^ 2 * t₁

lemma hessianNy_def (w₁ t₁ w₂ t₂ : L) :
    hessianNy w₁ t₁ w₂ t₂ = w₁ ^ 2 * t₂ + w₂ ^ 2 * t₁ := rfl

lemma projHessianX_one (w₁ t₁ w₂ t₂ : L) :
    projHessianX w₁ t₁ 1 w₂ t₂ 1 = hessianNx w₁ t₁ w₂ t₂ := by
  unfold projHessianX hessianNx; ring

lemma projHessianY_one (w₁ t₁ w₂ t₂ : L) :
    projHessianY w₁ t₁ 1 w₂ t₂ 1 = hessianNy w₁ t₁ w₂ t₂ := by
  unfold projHessianY hessianNy; ring

lemma projHessianZ_one (w₁ t₁ w₂ t₂ : L) :
    projHessianZ w₁ t₁ 1 w₂ t₂ 1 = hessianD0 w₁ t₁ w₂ t₂ := by
  unfold projHessianZ hessianD0; ring

end HessianDefs

section HessianLaws

open scoped CharTwo

variable {L : Type*} [Field L] [CharP L 2]

/-- The projective Hessian coordinates satisfy the Fermat cubic identity whenever both input
triples lie on the Fermat cubic. -/
theorem projHessian_cubic {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : L}
    (hcub₁ : X₁ ^ 3 + Y₁ ^ 3 + Z₁ ^ 3 = 0) (hcub₂ : X₂ ^ 3 + Y₂ ^ 3 + Z₂ ^ 3 = 0) :
    (projHessianX X₁ Y₁ Z₁ X₂ Y₂ Z₂) ^ 3 + (projHessianY X₁ Y₁ Z₁ X₂ Y₂ Z₂) ^ 3 +
      (projHessianZ X₁ Y₁ Z₁ X₂ Y₂ Z₂) ^ 3 = 0 := by
  unfold projHessianX projHessianY projHessianZ
  have hpoly :
      (Y₁ ^ 2 * X₂ * Z₂ + Y₂ ^ 2 * X₁ * Z₁) ^ 3 +
        (X₁ ^ 2 * Y₂ * Z₂ + X₂ ^ 2 * Y₁ * Z₁) ^ 3 +
        (X₁ * Y₁ * Z₂ ^ 2 + X₂ * Y₂ * Z₁ ^ 2) ^ 3 =
      (X₁ ^ 3 + Y₁ ^ 3 + Z₁ ^ 3) *
        (Z₁ ^ 3 * X₂ ^ 3 * Y₂ ^ 3 - Y₁ ^ 3 * X₂ ^ 3 * Y₂ ^ 3 + Y₁ ^ 3 * X₂ ^ 6 +
          3 * X₁ * Y₁ * Z₁ * X₂ ^ 2 * Y₂ ^ 2 * Z₂ ^ 2 + X₁ ^ 3 * Y₂ ^ 6 -
          X₁ ^ 3 * X₂ ^ 3 * Y₂ ^ 3) +
      (X₂ ^ 3 + Y₂ ^ 3 + Z₂ ^ 3) *
        (Y₁ ^ 6 * X₂ ^ 3 + 3 * X₁ ^ 2 * Y₁ ^ 2 * Z₁ ^ 2 * X₂ * Y₂ * Z₂ +
          X₁ ^ 3 * Y₁ ^ 3 * Z₂ ^ 3 - X₁ ^ 3 * Y₁ ^ 3 * Y₂ ^ 3 -
          X₁ ^ 3 * Y₁ ^ 3 * X₂ ^ 3 + X₁ ^ 6 * Y₂ ^ 3) -
      2 * (Y₁ ^ 3 * X₂ ^ 3 - X₁ ^ 3 * Y₂ ^ 3) ^ 2 := by
    ring
  rw [hpoly, hcub₁, hcub₂]
  simp

/-- Negation on the projective Fermat cubic swaps the `X` and `Y` coordinates:
`-(X : Y : Z) = (Y : X : Z)`. -/
@[simp, grind =]
theorem neg_mkProj (X Y Z : L) (hne : (X, Y, Z) ≠ (0, 0, 0))
    (hcub : X ^ 3 + Y ^ 3 + Z ^ 3 = 0) :
    -mkProj X Y Z hne hcub =
      mkProj Y X Z
        (fun h ↦ hne (by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)))
        (by rw [add_comm (Y ^ 3) (X ^ 3)]; exact hcub) := by
  classical
  let _ : DecidableEq L := Classical.decEq L
  apply (equivWeierstrass L).injective
  have hneg : equivWeierstrass L (-mkProj X Y Z hne hcub) =
      -equivWeierstrass L (mkProj X Y Z hne hcub) :=
    (equivWeierstrass L).apply_symm_apply _
  rw [hneg]
  by_cases hXY : X + Y = 0
  · have hYX : Y + X = 0 := by rwa [add_comm]
    rw [equivWeierstrass_mkProj_of_add_eq_zero hne hcub hXY,
      equivWeierstrass_mkProj_of_add_eq_zero _ _ hYX, neg_zero]
  · have hYX : Y + X ≠ 0 := by rwa [add_comm]
    rw [equivWeierstrass_mkProj_of_add_ne_zero hne hcub hXY,
      equivWeierstrass_mkProj_of_add_ne_zero _ _ hYX]
    simp only [WeierstrassCurve.Affine.Point.mk, WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.some.injEq, weierstrassModel_negY]
    rw [add_comm Y X]
    refine ⟨rfl, ?_⟩
    have h1 : X / (X + Y) + 1 = (X + (X + Y)) / (X + Y) := by
      rw [add_div, div_self hXY]
    rw [h1, CharTwo.add_cancel_left]

lemma four_pow_triple_cubic {X Y Z : L} (hcub : X ^ 3 + Y ^ 3 + Z ^ 3 = 0) :
    (Y ^ 4) ^ 3 + (X ^ 4) ^ 3 + (Z ^ 4) ^ 3 = 0 := by
  have h4 : (Y ^ 4) ^ 3 + (X ^ 4) ^ 3 + (Z ^ 4) ^ 3 = (X ^ 3 + Y ^ 3 + Z ^ 3) ^ 4 := by
    ring_nf
    simp
  rw [h4, hcub, zero_pow (by norm_num)]

/-- Doubling on the projective Fermat cubic in characteristic two is given by
`[2](X : Y : Z) = (Y⁴ : X⁴ : Z⁴)`. -/
theorem two_nsmul_mkProj (X Y Z : L) (hne : (X, Y, Z) ≠ (0, 0, 0))
    (hcub : X ^ 3 + Y ^ 3 + Z ^ 3 = 0) :
    (2 : ℕ) • mkProj X Y Z hne hcub =
      mkProj (Y ^ 4) (X ^ 4) (Z ^ 4) (four_pow_triple_ne_zero hne)
        (four_pow_triple_cubic hcub) := by
  classical
  let _ : DecidableEq L := Classical.decEq L
  rw [two_nsmul]
  apply (equivWeierstrass L).injective
  rw [equivWeierstrass_add]
  by_cases hXY : X + Y = 0
  · have hYX4 : Y ^ 4 + X ^ 4 = 0 := by
      have h1 : Y ^ 4 + X ^ 4 = (X + Y) ^ 4 := by ring_nf; simp
      rw [h1, hXY, zero_pow (by norm_num)]
    rw [equivWeierstrass_mkProj_of_add_eq_zero hne hcub hXY, add_zero,
      equivWeierstrass_mkProj_of_add_eq_zero _ _ hYX4]
  · have hYX4 : Y ^ 4 + X ^ 4 ≠ 0 := by
      have h1 : Y ^ 4 + X ^ 4 = (X + Y) ^ 4 := by ring_nf; simp
      rw [h1]
      exact pow_ne_zero 4 hXY
    rw [equivWeierstrass_mkProj_of_add_ne_zero hne hcub hXY,
      equivWeierstrass_mkProj_of_add_ne_zero _ _ hYX4]
    set x := Z / (X + Y)
    set y := X / (X + Y)
    have heq : y ^ 2 + y = x ^ 3 + 1 :=
      (weierstrassModel_equation_iff x y).mp (toWeierstrass_eq_of_proj hcub hXY)
    have hy_ne : y ≠ (weierstrassModel L).toAffine.negY x y := by
      rw [weierstrassModel_negY]
      intro h
      have h01 : (0 : L) = 1 := by
        have h' := congr_arg (y + ·) h
        simp only [CharTwo.add_self_eq_zero, ← add_assoc, zero_add] at h'
        exact h'
      exact zero_ne_one h01
    simp only [WeierstrassCurve.Affine.Point.mk]
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne]
    simp only [WeierstrassCurve.Affine.Point.some.injEq]
    have hslope : (weierstrassModel L).toAffine.slope x x y y = x ^ 2 := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne, weierstrassModel_negY]
      have hden : y - (y + 1) = 1 := by ring_nf; simp
      rw [hden, div_one]
      simp [weierstrassModel]
    have haddX : (weierstrassModel L).toAffine.addX x x
        ((weierstrassModel L).toAffine.slope x x y y) = x ^ 4 := by
      rw [hslope, WeierstrassCurve.Affine.addX]
      simp [weierstrassModel]
      ring
    have haddY : (weierstrassModel L).toAffine.addY x x y
        ((weierstrassModel L).toAffine.slope x x y y) = y ^ 4 + 1 := by
      rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, haddX, hslope,
        weierstrassModel_negY]
      have hx3 : x ^ 3 = y ^ 2 + y + 1 := by
        have := CharTwo.add_eq_zero.mpr heq
        apply CharTwo.add_eq_zero.mp
        calc x ^ 3 + (y ^ 2 + y + 1) = (y ^ 2 + y) + (x ^ 3 + 1) := by ring
          _ = 0 := this
      have hx6 : x ^ 2 * (x ^ 4 - x) + y + 1 = (x ^ 3) ^ 2 + x ^ 3 + y + 1 := by
        ring_nf
        simp
      rw [hx6, hx3]
      ring_nf
      simp
    have hsum4 : Y ^ 4 + X ^ 4 = (X + Y) ^ 4 := by ring_nf; simp
    refine ⟨?_, ?_⟩
    · rw [haddX, hsum4, ← div_pow]
    · rw [haddY, hsum4]
      have hy1 : y ^ 4 + 1 = (y + 1) ^ 4 := by ring_nf; simp
      have hyX : y + 1 = Y / (X + Y) := by
        have : X / (X + Y) + 1 = (X + (X + Y)) / (X + Y) := by rw [add_div, div_self hXY]
        rw [this, CharTwo.add_cancel_left]
      rw [hy1, hyX, div_pow]

/-- Key algebraic scaling lemma relating the projective Hessian triple on Weierstrass
representatives `[y₁ : y₁ + 1 : x₁]` and `[y₂ : y₂ + 1 : x₂]` (with `x₁ ≠ x₂`) to the
Weierstrass sum `(x₃, y₃)` and difference `x`-coordinate. -/
private lemma projHessian_weierstrass_ne {x₁ y₁ x₂ y₂ : L}
    (h₁ : y₁ ^ 2 + y₁ = x₁ ^ 3 + 1) (h₂ : y₂ ^ 2 + y₂ = x₂ ^ 3 + 1) (hx : x₁ ≠ x₂) :
    let ℓ := (y₁ - y₂) / (x₁ - x₂)
    let x₃ := ℓ ^ 2 - x₁ - x₂
    let y₃ := ℓ * (x₃ - x₁) + y₁ + 1
    let δ := 1 + y₁ + y₂ + x₁ * x₂ * (x₁ + x₂)
    let c := (x₁ + x₂) * δ
    projHessianX y₁ (y₁ + 1) x₁ y₂ (y₂ + 1) x₂ = c * y₃ ∧
      projHessianY y₁ (y₁ + 1) x₁ y₂ (y₂ + 1) x₂ = c * (y₃ + 1) ∧
      projHessianZ y₁ (y₁ + 1) x₁ y₂ (y₂ + 1) x₂ = c * x₃ ∧
      ((y₁ - (y₂ + 1)) / (x₁ - x₂)) ^ 2 - x₁ - x₂ = δ / (x₁ + x₂) ^ 2 := by
  have hx_sub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have heq₁ : y₁ ^ 2 = x₁ ^ 3 + y₁ + 1 := by
    apply CharTwo.add_eq_zero.mp
    have := CharTwo.add_eq_zero.mpr h₁
    calc y₁ ^ 2 + (x₁ ^ 3 + y₁ + 1) = (y₁ ^ 2 + y₁) + (x₁ ^ 3 + 1) := by ring
      _ = 0 := this
  have heq₂ : y₂ ^ 2 = x₂ ^ 3 + y₂ + 1 := by
    apply CharTwo.add_eq_zero.mp
    have := CharTwo.add_eq_zero.mpr h₂
    calc y₂ ^ 2 + (x₂ ^ 3 + y₂ + 1) = (y₂ ^ 2 + y₂) + (x₂ ^ 3 + 1) := by ring
      _ = 0 := this
  have hy1_3 : y₁ ^ 3 = y₁ * (x₁ ^ 3 + y₁ + 1) := by rw [pow_succ', heq₁]
  have hy2_3 : y₂ ^ 3 = y₂ * (x₂ ^ 3 + y₂ + 1) := by rw [pow_succ', heq₂]
  have hy1_4 : y₁ ^ 4 = (x₁ ^ 3 + y₁ + 1) ^ 2 := by
    calc y₁ ^ 4 = (y₁ ^ 2) ^ 2 := by ring
      _ = (x₁ ^ 3 + y₁ + 1) ^ 2 := by rw [heq₁]
  have hy2_4 : y₂ ^ 4 = (x₂ ^ 3 + y₂ + 1) ^ 2 := by
    calc y₂ ^ 4 = (y₂ ^ 2) ^ 2 := by ring
      _ = (x₂ ^ 3 + y₂ + 1) ^ 2 := by rw [heq₂]
  dsimp only
  have hsub_eq : x₁ - x₂ = x₁ + x₂ := CharTwo.sub_eq_add x₁ x₂
  have hx_add_ne : x₁ + x₂ ≠ 0 := hsub_eq ▸ hx_sub
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply mul_right_cancel₀ (pow_ne_zero 3 hx_sub)
    unfold projHessianX
    field_simp
    ring_nf
    simp only [CharTwo.ofNat_eq_mod, Nat.mod_self, Nat.cast_zero, mul_zero, add_zero,
      CharTwo.neg_eq]
    simp only [hy1_4, hy2_4, hy1_3, hy2_3, heq₁, heq₂]
    ring_nf
    simp only [heq₁, heq₂, CharTwo.ofNat_eq_mod, Nat.mod_self, Nat.cast_zero, mul_zero, add_zero]
    ring_nf
    simp
  · apply mul_right_cancel₀ (pow_ne_zero 3 hx_sub)
    unfold projHessianY
    field_simp
    ring_nf
    simp only [CharTwo.ofNat_eq_mod, Nat.mod_self, Nat.cast_zero, mul_zero, add_zero,
      CharTwo.neg_eq]
    simp only [hy1_4, hy2_4, hy1_3, hy2_3, heq₁, heq₂]
    ring_nf
    simp only [heq₁, heq₂, CharTwo.ofNat_eq_mod, Nat.mod_self, Nat.cast_zero, mul_zero, add_zero]
    ring_nf
    simp
  · apply mul_right_cancel₀ (pow_ne_zero 2 hx_sub)
    unfold projHessianZ
    field_simp
    ring_nf
    simp only [CharTwo.ofNat_eq_mod, Nat.mod_self, Nat.cast_zero, mul_zero, add_zero,
      CharTwo.neg_eq]
    simp only [hy1_3, hy2_3, heq₁, heq₂]
    ring_nf
    simp only [heq₁, heq₂, CharTwo.ofNat_eq_mod, Nat.mod_self, Nat.cast_zero, mul_zero, add_zero]
    ring_nf
    simp
  · apply mul_right_cancel₀ (pow_ne_zero 2 hx_add_ne)
    rw [hsub_eq]
    have hx_sq : (x₁ + x₂) ^ 2 ≠ 0 := pow_ne_zero 2 hx_add_ne
    have h1 : (((y₁ - (y₂ + 1)) / (x₁ + x₂)) ^ 2 - x₁ - x₂) * (x₁ + x₂) ^ 2 =
        (y₁ - (y₂ + 1)) ^ 2 - (x₁ + x₂) * (x₁ + x₂) ^ 2 := by
      rw [div_pow, sub_sub, sub_mul, div_mul_cancel₀ _ hx_sq]
    have h2 : (1 + y₁ + y₂ + x₁ * x₂ * (x₁ + x₂)) / (x₁ + x₂) ^ 2 * (x₁ + x₂) ^ 2 =
        1 + y₁ + y₂ + x₁ * x₂ * (x₁ + x₂) := div_mul_cancel₀ _ hx_sq
    rw [h1, h2]
    ring_nf
    simp only [heq₁, heq₂, CharTwo.ofNat_eq_mod, Nat.mod_self, Nat.cast_zero, mul_zero, add_zero]
    ring_nf
    simp

/-- Combined classification of the projective Hessian triple: either `(X₃, Y₃, Z₃) = (0, 0, 0)` and
`P₁ - P₂` is a point at infinity, or `(X₃, Y₃, Z₃) ≠ (0, 0, 0)` and `P₁ + P₂ = (X₃ : Y₃ : Z₃)`. -/
private theorem projHessian_master {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : L}
    (hne₁ : (X₁, Y₁, Z₁) ≠ (0, 0, 0)) (hcub₁ : X₁ ^ 3 + Y₁ ^ 3 + Z₁ ^ 3 = 0)
    (hne₂ : (X₂, Y₂, Z₂) ≠ (0, 0, 0)) (hcub₂ : X₂ ^ 3 + Y₂ ^ 3 + Z₂ ^ 3 = 0) :
    ((projHessianX X₁ Y₁ Z₁ X₂ Y₂ Z₂, projHessianY X₁ Y₁ Z₁ X₂ Y₂ Z₂,
        projHessianZ X₁ Y₁ Z₁ X₂ Y₂ Z₂) = (0, 0, 0) ↔
      ∃ (a : L) (ha : a ^ 3 = 1),
        mkProj X₁ Y₁ Z₁ hne₁ hcub₁ - mkProj X₂ Y₂ Z₂ hne₂ hcub₂ = mkInf a ha) ∧
    (∀ hne₃ : (projHessianX X₁ Y₁ Z₁ X₂ Y₂ Z₂, projHessianY X₁ Y₁ Z₁ X₂ Y₂ Z₂,
        projHessianZ X₁ Y₁ Z₁ X₂ Y₂ Z₂) ≠ (0, 0, 0),
      mkProj X₁ Y₁ Z₁ hne₁ hcub₁ + mkProj X₂ Y₂ Z₂ hne₂ hcub₂ =
        mkProj (projHessianX X₁ Y₁ Z₁ X₂ Y₂ Z₂) (projHessianY X₁ Y₁ Z₁ X₂ Y₂ Z₂)
          (projHessianZ X₁ Y₁ Z₁ X₂ Y₂ Z₂) hne₃ (projHessian_cubic hcub₁ hcub₂)) := by
  classical
  let _ : DecidableEq L := Classical.decEq L
  suffices hcanon : ∀ (Q₁ Q₂ : (weierstrassModel L).toAffine.Point)
      {A₁ B₁ C₁ A₂ B₂ C₂ : L}
      (ha₁ : (A₁, B₁, C₁) ≠ (0, 0, 0)) (hc₁ : A₁ ^ 3 + B₁ ^ 3 + C₁ ^ 3 = 0)
      (ha₂ : (A₂, B₂, C₂) ≠ (0, 0, 0)) (hc₂ : A₂ ^ 3 + B₂ ^ 3 + C₂ ^ 3 = 0),
      mkProj A₁ B₁ C₁ ha₁ hc₁ = (equivWeierstrass L).symm Q₁ →
      mkProj A₂ B₂ C₂ ha₂ hc₂ = (equivWeierstrass L).symm Q₂ →
      ((projHessianX A₁ B₁ C₁ A₂ B₂ C₂, projHessianY A₁ B₁ C₁ A₂ B₂ C₂,
          projHessianZ A₁ B₁ C₁ A₂ B₂ C₂) = (0, 0, 0) ↔
        ∃ (a : L) (ha : a ^ 3 = 1),
          mkProj A₁ B₁ C₁ ha₁ hc₁ - mkProj A₂ B₂ C₂ ha₂ hc₂ = mkInf a ha) ∧
      (∀ ha₃ : (projHessianX A₁ B₁ C₁ A₂ B₂ C₂, projHessianY A₁ B₁ C₁ A₂ B₂ C₂,
          projHessianZ A₁ B₁ C₁ A₂ B₂ C₂) ≠ (0, 0, 0),
        mkProj A₁ B₁ C₁ ha₁ hc₁ + mkProj A₂ B₂ C₂ ha₂ hc₂ =
          mkProj (projHessianX A₁ B₁ C₁ A₂ B₂ C₂) (projHessianY A₁ B₁ C₁ A₂ B₂ C₂)
            (projHessianZ A₁ B₁ C₁ A₂ B₂ C₂) ha₃ (projHessian_cubic hc₁ hc₂)) by
    exact hcanon (equivWeierstrass L (mkProj X₁ Y₁ Z₁ hne₁ hcub₁))
      (equivWeierstrass L (mkProj X₂ Y₂ Z₂ hne₂ hcub₂)) hne₁ hcub₁ hne₂ hcub₂
      ((equivWeierstrass L).symm_apply_apply _).symm
      ((equivWeierstrass L).symm_apply_apply _).symm
  intro Q₁ Q₂ A₁ B₁ C₁ A₂ B₂ C₂ ha₁ hc₁ ha₂ hc₂ hQ₁ hQ₂
  have hscale : ∀ {U₁ V₁ W₁ U₂ V₂ W₂ : L}
      (hu₁ : (U₁, V₁, W₁) ≠ (0, 0, 0)) (hcu₁ : U₁ ^ 3 + V₁ ^ 3 + W₁ ^ 3 = 0)
      (hu₂ : (U₂, V₂, W₂) ≠ (0, 0, 0)) (hcu₂ : U₂ ^ 3 + V₂ ^ 3 + W₂ ^ 3 = 0),
      mkProj A₁ B₁ C₁ ha₁ hc₁ = mkProj U₁ V₁ W₁ hu₁ hcu₁ →
      mkProj A₂ B₂ C₂ ha₂ hc₂ = mkProj U₂ V₂ W₂ hu₂ hcu₂ →
      (((projHessianX U₁ V₁ W₁ U₂ V₂ W₂, projHessianY U₁ V₁ W₁ U₂ V₂ W₂,
          projHessianZ U₁ V₁ W₁ U₂ V₂ W₂) = (0, 0, 0) ↔
        ∃ (a : L) (ha : a ^ 3 = 1),
          mkProj U₁ V₁ W₁ hu₁ hcu₁ - mkProj U₂ V₂ W₂ hu₂ hcu₂ = mkInf a ha) ∧
      (∀ hu₃ : (projHessianX U₁ V₁ W₁ U₂ V₂ W₂, projHessianY U₁ V₁ W₁ U₂ V₂ W₂,
          projHessianZ U₁ V₁ W₁ U₂ V₂ W₂) ≠ (0, 0, 0),
        mkProj U₁ V₁ W₁ hu₁ hcu₁ + mkProj U₂ V₂ W₂ hu₂ hcu₂ =
          mkProj (projHessianX U₁ V₁ W₁ U₂ V₂ W₂) (projHessianY U₁ V₁ W₁ U₂ V₂ W₂)
            (projHessianZ U₁ V₁ W₁ U₂ V₂ W₂) hu₃ (projHessian_cubic hcu₁ hcu₂))) →
      ((projHessianX A₁ B₁ C₁ A₂ B₂ C₂, projHessianY A₁ B₁ C₁ A₂ B₂ C₂,
          projHessianZ A₁ B₁ C₁ A₂ B₂ C₂) = (0, 0, 0) ↔
        ∃ (a : L) (ha : a ^ 3 = 1),
          mkProj A₁ B₁ C₁ ha₁ hc₁ - mkProj A₂ B₂ C₂ ha₂ hc₂ = mkInf a ha) ∧
      (∀ ha₃ : (projHessianX A₁ B₁ C₁ A₂ B₂ C₂, projHessianY A₁ B₁ C₁ A₂ B₂ C₂,
          projHessianZ A₁ B₁ C₁ A₂ B₂ C₂) ≠ (0, 0, 0),
        mkProj A₁ B₁ C₁ ha₁ hc₁ + mkProj A₂ B₂ C₂ ha₂ hc₂ =
          mkProj (projHessianX A₁ B₁ C₁ A₂ B₂ C₂) (projHessianY A₁ B₁ C₁ A₂ B₂ C₂)
            (projHessianZ A₁ B₁ C₁ A₂ B₂ C₂) ha₃ (projHessian_cubic hc₁ hc₂)) := by
    intro U₁ V₁ W₁ U₂ V₂ W₂ hu₁ hcu₁ hu₂ hcu₂ he₁ he₂ hU
    rw [he₁, he₂]
    rcases mkProj_eq_mkProj_iff.mp he₁.symm with ⟨c₁, hc1_ne, rfl, rfl, rfl⟩
    rcases mkProj_eq_mkProj_iff.mp he₂.symm with ⟨c₂, hc2_ne, rfl, rfl, rfl⟩
    have hc12 : c₁ ^ 2 * c₂ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc1_ne) (pow_ne_zero 2 hc2_ne)
    have hHX : projHessianX (c₁ * U₁) (c₁ * V₁) (c₁ * W₁) (c₂ * U₂) (c₂ * V₂) (c₂ * W₂) =
        c₁ ^ 2 * c₂ ^ 2 * projHessianX U₁ V₁ W₁ U₂ V₂ W₂ := by unfold projHessianX; ring
    have hHY : projHessianY (c₁ * U₁) (c₁ * V₁) (c₁ * W₁) (c₂ * U₂) (c₂ * V₂) (c₂ * W₂) =
        c₁ ^ 2 * c₂ ^ 2 * projHessianY U₁ V₁ W₁ U₂ V₂ W₂ := by unfold projHessianY; ring
    have hHZ : projHessianZ (c₁ * U₁) (c₁ * V₁) (c₁ * W₁) (c₂ * U₂) (c₂ * V₂) (c₂ * W₂) =
        c₁ ^ 2 * c₂ ^ 2 * projHessianZ U₁ V₁ W₁ U₂ V₂ W₂ := by unfold projHessianZ; ring
    have hzero_iff :
        (projHessianX (c₁ * U₁) (c₁ * V₁) (c₁ * W₁) (c₂ * U₂) (c₂ * V₂) (c₂ * W₂),
         projHessianY (c₁ * U₁) (c₁ * V₁) (c₁ * W₁) (c₂ * U₂) (c₂ * V₂) (c₂ * W₂),
         projHessianZ (c₁ * U₁) (c₁ * V₁) (c₁ * W₁) (c₂ * U₂) (c₂ * V₂) (c₂ * W₂)) = (0, 0, 0) ↔
        (projHessianX U₁ V₁ W₁ U₂ V₂ W₂, projHessianY U₁ V₁ W₁ U₂ V₂ W₂,
         projHessianZ U₁ V₁ W₁ U₂ V₂ W₂) = (0, 0, 0) := by
      simp [hHX, hHY, hHZ, hc12]
    refine ⟨hzero_iff.trans hU.1, fun ha₃ ↦ ?_⟩
    have hu₃ : (projHessianX U₁ V₁ W₁ U₂ V₂ W₂, projHessianY U₁ V₁ W₁ U₂ V₂ W₂,
        projHessianZ U₁ V₁ W₁ U₂ V₂ W₂) ≠ (0, 0, 0) := fun h ↦ ha₃ (hzero_iff.mpr h)
    rw [hU.2 hu₃, mkProj_eq_mkProj_iff]
    exact ⟨c₁ ^ 2 * c₂ ^ 2, hc12, hHX, hHY, hHZ⟩
  rcases Q₁ with (_ | ⟨x₁, y₁, h₁⟩) <;> rcases Q₂ with (_ | ⟨x₂, y₂, h₂⟩)
  · -- Case 1: `Q₁ = 0`, `Q₂ = 0`
    have hQ₁' : mkProj A₁ B₁ C₁ ha₁ hc₁ =
        mkProj (1 : L) 1 0 (inf_triple_ne_zero (1 : L)) (inf_triple_cubic (by simp)) := hQ₁
    have hQ₂' : mkProj A₂ B₂ C₂ ha₂ hc₂ =
        mkProj (1 : L) 1 0 (inf_triple_ne_zero (1 : L)) (inf_triple_cubic (by simp)) := hQ₂
    apply hscale (inf_triple_ne_zero (1 : L)) (inf_triple_cubic (by simp))
      (inf_triple_ne_zero (1 : L)) (inf_triple_cubic (by simp)) hQ₁' hQ₂'
    have hH0 : (projHessianX (1 : L) 1 0 1 1 0, projHessianY (1 : L) 1 0 1 1 0,
        projHessianZ (1 : L) 1 0 1 1 0) = (0, 0, 0) := by
      simp [projHessianX, projHessianY, projHessianZ]
    refine ⟨?_, fun hu₃ ↦ absurd hH0 hu₃⟩
    rw [iff_true_intro hH0, true_iff, sub_self]
    exact ⟨1, by simp, zero_eq_mkInf⟩
  · -- Case 2: `Q₁ = 0`, `Q₂ = .some x₂ y₂ h₂`
    have hQ₁' : mkProj A₁ B₁ C₁ ha₁ hc₁ =
        mkProj (1 : L) 1 0 (inf_triple_ne_zero (1 : L)) (inf_triple_cubic (by simp)) := hQ₁
    have hQ₂' : mkProj A₂ B₂ C₂ ha₂ hc₂ =
        mkProj y₂ (y₂ + 1) x₂ (fromWeierstrass_ne_zero x₂ y₂)
          (fromWeierstrass_cubic h₂.1) := hQ₂
    apply hscale (inf_triple_ne_zero (1 : L)) (inf_triple_cubic (by simp))
      (fromWeierstrass_ne_zero x₂ y₂) (fromWeierstrass_cubic h₂.1) hQ₁' hQ₂'
    have hHX : projHessianX 1 1 0 y₂ (y₂ + 1) x₂ = x₂ * y₂ := by unfold projHessianX; ring
    have hHY : projHessianY 1 1 0 y₂ (y₂ + 1) x₂ = x₂ * (y₂ + 1) := by unfold projHessianY; ring
    have hHZ : projHessianZ 1 1 0 y₂ (y₂ + 1) x₂ = x₂ * x₂ := by unfold projHessianZ; ring
    have hzero : (projHessianX 1 1 0 y₂ (y₂ + 1) x₂, projHessianY 1 1 0 y₂ (y₂ + 1) x₂,
        projHessianZ 1 1 0 y₂ (y₂ + 1) x₂) = (0, 0, 0) ↔ x₂ = 0 := by
      rw [hHX, hHY, hHZ]
      constructor
      · intro h
        simp only [Prod.mk.injEq, mul_eq_zero] at h
        rcases h.1 with hx0 | hy0
        · exact hx0
        · subst hy0; simpa using h.2.1
      · rintro rfl; simp
    have h0 : mkProj (1 : L) 1 0 (inf_triple_ne_zero (1 : L)) (inf_triple_cubic (by simp)) =
        (0 : Point L) := by
      rw [zero_eq_mkInf, mkInf_def]
    refine ⟨?_, ?_⟩
    · rw [hzero, h0, zero_sub, neg_mkProj]
      have hns_neg : (weierstrassModel L).toAffine.Nonsingular x₂
          ((weierstrassModel L).toAffine.negY x₂ y₂) :=
        (WeierstrassCurve.Affine.nonsingular_neg ..).mpr h₂
      have hsymm : mkProj (y₂ + 1) y₂ x₂
          (fun h ↦ fromWeierstrass_ne_zero x₂ y₂
            (by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)))
          (by rw [add_comm ((y₂ + 1) ^ 3)]; exact fromWeierstrass_cubic h₂.1) =
          (equivWeierstrass L).symm (-WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) := by
        rw [WeierstrassCurve.Affine.Point.neg_some]
        change mkProj (y₂ + 1) y₂ x₂ _ _ =
          mkProj ((weierstrassModel L).toAffine.negY x₂ y₂)
            ((weierstrassModel L).toAffine.negY x₂ y₂ + 1) x₂
            (fromWeierstrass_ne_zero x₂ ((weierstrassModel L).toAffine.negY x₂ y₂))
            (fromWeierstrass_cubic hns_neg.1)
        rw [mkProj_eq_mkProj_iff, weierstrassModel_negY]
        exact ⟨1, one_ne_zero, by simp, by simp, by simp⟩
      rw [hsymm, symm_eq_mkInf_iff, WeierstrassCurve.Affine.Point.neg_some]
      constructor
      · rintro rfl
        exact Or.inr ⟨_, hns_neg, rfl⟩
      · rintro (h0' | ⟨_, _, heq_pt⟩)
        · exact absurd h0' (WeierstrassCurve.Affine.Point.some_ne_zero hns_neg)
        · injection heq_pt with hx0 _
    · intro hu₃
      have hx2_ne : x₂ ≠ 0 := fun h ↦ hu₃ (hzero.mpr h)
      rw [h0, zero_add, mkProj_eq_mkProj_iff]
      exact ⟨x₂, hx2_ne, hHX, hHY, hHZ⟩
  · -- Case 3: `Q₁ = .some x₁ y₁ h₁`, `Q₂ = 0`
    have hQ₁' : mkProj A₁ B₁ C₁ ha₁ hc₁ =
        mkProj y₁ (y₁ + 1) x₁ (fromWeierstrass_ne_zero x₁ y₁)
          (fromWeierstrass_cubic h₁.1) := hQ₁
    have hQ₂' : mkProj A₂ B₂ C₂ ha₂ hc₂ =
        mkProj (1 : L) 1 0 (inf_triple_ne_zero (1 : L)) (inf_triple_cubic (by simp)) := hQ₂
    apply hscale (fromWeierstrass_ne_zero x₁ y₁) (fromWeierstrass_cubic h₁.1)
      (inf_triple_ne_zero (1 : L)) (inf_triple_cubic (by simp)) hQ₁' hQ₂'
    have hHX : projHessianX y₁ (y₁ + 1) x₁ 1 1 0 = x₁ * y₁ := by unfold projHessianX; ring
    have hHY : projHessianY y₁ (y₁ + 1) x₁ 1 1 0 = x₁ * (y₁ + 1) := by unfold projHessianY; ring
    have hHZ : projHessianZ y₁ (y₁ + 1) x₁ 1 1 0 = x₁ * x₁ := by unfold projHessianZ; ring
    have hzero : (projHessianX y₁ (y₁ + 1) x₁ 1 1 0, projHessianY y₁ (y₁ + 1) x₁ 1 1 0,
        projHessianZ y₁ (y₁ + 1) x₁ 1 1 0) = (0, 0, 0) ↔ x₁ = 0 := by
      rw [hHX, hHY, hHZ]
      constructor
      · intro h
        simp only [Prod.mk.injEq, mul_eq_zero] at h
        rcases h.1 with hx0 | hy0
        · exact hx0
        · subst hy0; simpa using h.2.1
      · rintro rfl; simp
    have h0 : mkProj (1 : L) 1 0 (inf_triple_ne_zero (1 : L)) (inf_triple_cubic (by simp)) =
        (0 : Point L) := by
      rw [zero_eq_mkInf, mkInf_def]
    refine ⟨?_, ?_⟩
    · rw [hzero, h0, sub_zero]
      have hsymm : mkProj y₁ (y₁ + 1) x₁ (fromWeierstrass_ne_zero x₁ y₁)
          (fromWeierstrass_cubic h₁.1) =
          (equivWeierstrass L).symm (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) := rfl
      rw [hsymm, symm_eq_mkInf_iff]
      constructor
      · rintro rfl
        exact Or.inr ⟨y₁, h₁, rfl⟩
      · rintro (h0' | ⟨_, _, heq_pt⟩)
        · exact absurd h0' (WeierstrassCurve.Affine.Point.some_ne_zero h₁)
        · injection heq_pt with hx0 _
    · intro hu₃
      have hx1_ne : x₁ ≠ 0 := fun h ↦ hu₃ (hzero.mpr h)
      rw [h0, add_zero, mkProj_eq_mkProj_iff]
      exact ⟨x₁, hx1_ne, hHX, hHY, hHZ⟩
  · -- Case 4: `Q₁ = .some x₁ y₁ h₁`, `Q₂ = .some x₂ y₂ h₂`
    have hQ₁' : mkProj A₁ B₁ C₁ ha₁ hc₁ =
        mkProj y₁ (y₁ + 1) x₁ (fromWeierstrass_ne_zero x₁ y₁)
          (fromWeierstrass_cubic h₁.1) := hQ₁
    have hQ₂' : mkProj A₂ B₂ C₂ ha₂ hc₂ =
        mkProj y₂ (y₂ + 1) x₂ (fromWeierstrass_ne_zero x₂ y₂)
          (fromWeierstrass_cubic h₂.1) := hQ₂
    apply hscale (fromWeierstrass_ne_zero x₁ y₁) (fromWeierstrass_cubic h₁.1)
      (fromWeierstrass_ne_zero x₂ y₂) (fromWeierstrass_cubic h₂.1) hQ₁' hQ₂'
    have heq₁ : y₁ ^ 2 + y₁ = x₁ ^ 3 + 1 := (weierstrassModel_equation_iff x₁ y₁).mp h₁.1
    have heq₂ : y₂ ^ 2 + y₂ = x₂ ^ 3 + 1 := (weierstrassModel_equation_iff x₂ y₂).mp h₂.1
    by_cases hx : x₁ = x₂
    · subst hx
      rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.1 h₂.1 rfl with rfl | hy
      · -- Subcase 4a: `Q₁ = Q₂` (`x₁ = x₂`, `y₁ = y₂`)
        have hH0 : (projHessianX y₁ (y₁ + 1) x₁ y₁ (y₁ + 1) x₁,
            projHessianY y₁ (y₁ + 1) x₁ y₁ (y₁ + 1) x₁,
            projHessianZ y₁ (y₁ + 1) x₁ y₁ (y₁ + 1) x₁) = (0, 0, 0) := by
          simp [projHessianX, projHessianY, projHessianZ]
        refine ⟨?_, fun hu₃ ↦ absurd hH0 hu₃⟩
        rw [iff_true_intro hH0, true_iff, sub_self]
        exact ⟨1, by simp, zero_eq_mkInf⟩
      · -- Subcase 4b: `Q₁ = -Q₂` (`x₁ = x₂`, `y₁ = y₂ + 1`)
        rw [weierstrassModel_negY] at hy
        subst hy
        have hy21 : y₂ + 1 + 1 = y₂ := by simp
        have hHX : projHessianX (y₂ + 1) (y₂ + 1 + 1) x₁ y₂ (y₂ + 1) x₁ = x₁ ^ 4 := by
          rw [hy21]; unfold projHessianX
          have hcub : (y₂ + 1) ^ 3 + y₂ ^ 3 = x₁ ^ 3 := by
            apply CharTwo.add_eq_zero.mp
            have := CharTwo.add_eq_zero.mpr heq₂
            calc (y₂ + 1) ^ 3 + y₂ ^ 3 + x₁ ^ 3
                = ((y₂ ^ 2 + y₂) + (x₁ ^ 3 + 1)) + 2 * (y₂ ^ 3 + y₂ ^ 2 + y₂) := by ring
              _ = 0 := by simp [this]
          calc y₂ ^ 2 * y₂ * x₁ + (y₂ + 1) ^ 2 * (y₂ + 1) * x₁
              = ((y₂ + 1) ^ 3 + y₂ ^ 3) * x₁ := by ring
            _ = x₁ ^ 3 * x₁ := by rw [hcub]
            _ = x₁ ^ 4 := by ring
        have hHY : projHessianY (y₂ + 1) (y₂ + 1 + 1) x₁ y₂ (y₂ + 1) x₁ = x₁ ^ 4 := by
          rw [hy21]; unfold projHessianY
          have hcub : (y₂ + 1) ^ 3 + y₂ ^ 3 = x₁ ^ 3 := by
            apply CharTwo.add_eq_zero.mp
            have := CharTwo.add_eq_zero.mpr heq₂
            calc (y₂ + 1) ^ 3 + y₂ ^ 3 + x₁ ^ 3
                = ((y₂ ^ 2 + y₂) + (x₁ ^ 3 + 1)) + 2 * (y₂ ^ 3 + y₂ ^ 2 + y₂) := by ring
              _ = 0 := by simp [this]
          calc (y₂ + 1) ^ 2 * (y₂ + 1) * x₁ + y₂ ^ 2 * y₂ * x₁
              = ((y₂ + 1) ^ 3 + y₂ ^ 3) * x₁ := by ring
            _ = x₁ ^ 3 * x₁ := by rw [hcub]
            _ = x₁ ^ 4 := by ring
        have hHZ : projHessianZ (y₂ + 1) (y₂ + 1 + 1) x₁ y₂ (y₂ + 1) x₁ = 0 := by
          rw [hy21]; unfold projHessianZ; ring_nf; simp
        have hzero : (projHessianX (y₂ + 1) (y₂ + 1 + 1) x₁ y₂ (y₂ + 1) x₁,
            projHessianY (y₂ + 1) (y₂ + 1 + 1) x₁ y₂ (y₂ + 1) x₁,
            projHessianZ (y₂ + 1) (y₂ + 1 + 1) x₁ y₂ (y₂ + 1) x₁) = (0, 0, 0) ↔ x₁ = 0 := by
          rw [hHX, hHY, hHZ]
          simp [pow_eq_zero_iff (by norm_num : 4 ≠ 0)]
        have hPneg : mkProj (y₂ + 1) (y₂ + 1 + 1) x₁
              (fromWeierstrass_ne_zero x₁ (y₂ + 1)) (fromWeierstrass_cubic h₁.1) =
            -mkProj y₂ (y₂ + 1) x₁ (fromWeierstrass_ne_zero x₁ y₂)
              (fromWeierstrass_cubic h₂.1) := by
          rw [neg_mkProj, mkProj_eq_mkProj_iff]
          exact ⟨1, one_ne_zero, by simp, by simp [hy21], by simp⟩
        refine ⟨?_, ?_⟩
        · rw [hzero, hPneg]
          have hsub : -mkProj y₂ (y₂ + 1) x₁ (fromWeierstrass_ne_zero x₁ y₂)
                (fromWeierstrass_cubic h₂.1) -
              mkProj y₂ (y₂ + 1) x₁ (fromWeierstrass_ne_zero x₁ y₂)
                (fromWeierstrass_cubic h₂.1) =
              -((2 : ℕ) • mkProj y₂ (y₂ + 1) x₁ (fromWeierstrass_ne_zero x₁ y₂)
                (fromWeierstrass_cubic h₂.1)) := by
            rw [two_nsmul]; abel
          rw [hsub, two_nsmul_mkProj, neg_mkProj]
          constructor
          · rintro rfl
            have h01 : y₂ ^ 2 + y₂ = 1 := by simpa using heq₂
            have hy2_ne : y₂ ≠ 0 := by
              intro hy0; subst hy0; simp at h01
            have hy2_3 : y₂ ^ 3 = 1 := by
              calc y₂ ^ 3 = y₂ * y₂ ^ 2 := by ring
                _ = y₂ * (y₂ + 1) := by rw [CharTwo.add_eq_iff_eq_add.mp h01, add_comm]
                _ = y₂ ^ 2 + y₂ := by ring
                _ = 1 := h01
            have hy4 : y₂ ^ 4 = y₂ := by rw [pow_succ, hy2_3, one_mul]
            have hy14 : (y₂ + 1) ^ 4 = y₂ ^ 2 := by
              have h1 : y₂ + 1 = y₂ ^ 2 := by
                rw [CharTwo.add_eq_iff_eq_add.mp h01, add_comm]
              rw [h1]
              calc (y₂ ^ 2) ^ 4 = (y₂ ^ 3) ^ 2 * y₂ ^ 2 := by ring
                _ = y₂ ^ 2 := by rw [hy2_3, one_pow, one_mul]
            refine ⟨y₂, hy2_3, ?_⟩
            rw [mkInf_def, mkProj_eq_mkProj_iff]
            refine ⟨y₂ ^ 2, pow_ne_zero 2 hy2_ne, ?_, ?_, by simp⟩
            · rw [hy4]
              calc (1 : L) = y₂ ^ 3 := hy2_3.symm
                _ = y₂ ^ 2 * y₂ := by ring
            · rw [hy14]
              calc y₂ = y₂ ^ 4 := hy4.symm
                _ = y₂ ^ 2 * y₂ ^ 2 := by ring
          · rintro ⟨a, ha, heq_inf⟩
            rw [mkInf_def, mkProj_eq_mkProj_iff] at heq_inf
            rcases heq_inf with ⟨c, hc_ne, -, -, hZ4⟩
            have hx4 : x₁ ^ 4 = 0 := by
              have := congr_arg (c⁻¹ * ·) hZ4
              simpa [hc_ne] using this.symm
            exact (pow_eq_zero_iff (by norm_num : 4 ≠ 0)).mp hx4
        · intro hu₃
          have hx1_ne : x₁ ≠ 0 := fun h ↦ hu₃ (hzero.mpr h)
          rw [hPneg, neg_add_cancel, zero_eq_mkInf, mkInf_def, mkProj_eq_mkProj_iff]
          exact ⟨x₁ ^ 4, pow_ne_zero 4 hx1_ne, by rw [hHX, mul_one], by rw [hHY, mul_one],
            by rw [hHZ, mul_zero]⟩
    · -- Subcase 4c: `x₁ ≠ x₂`
      obtain ⟨hHX, hHY, hHZ, hdiffX⟩ := projHessian_weierstrass_ne heq₁ heq₂ hx
      set ℓ := (y₁ - y₂) / (x₁ - x₂)
      set x₃ := ℓ ^ 2 - x₁ - x₂
      set y₃ := ℓ * (x₃ - x₁) + y₁ + 1
      set δ := 1 + y₁ + y₂ + x₁ * x₂ * (x₁ + x₂)
      set c := (x₁ + x₂) * δ
      have hx_add : x₁ + x₂ ≠ 0 := fun h ↦ hx (CharTwo.add_eq_zero.mp h)
      have hzero : (projHessianX y₁ (y₁ + 1) x₁ y₂ (y₂ + 1) x₂,
          projHessianY y₁ (y₁ + 1) x₁ y₂ (y₂ + 1) x₂,
          projHessianZ y₁ (y₁ + 1) x₁ y₂ (y₂ + 1) x₂) = (0, 0, 0) ↔ δ = 0 := by
        rw [hHX, hHY, hHZ]
        constructor
        · intro h
          simp only [Prod.mk.injEq, mul_eq_zero] at h
          rcases h.1 with hc0 | hy0
          · exact (mul_eq_zero.mp hc0).resolve_left hx_add
          · rcases h.2.1 with hc0 | hy1
            · exact (mul_eq_zero.mp hc0).resolve_left hx_add
            · rw [hy0, zero_add] at hy1
              exact absurd hy1 one_ne_zero
        · intro hδ
          have hc0 : c = 0 := by simp [c, hδ]
          simp [hc0]
      refine ⟨?_, ?_⟩
      · rw [hzero]
        have hsymm_sub : mkProj y₁ (y₁ + 1) x₁ (fromWeierstrass_ne_zero x₁ y₁)
              (fromWeierstrass_cubic h₁.1) -
            mkProj y₂ (y₂ + 1) x₂ (fromWeierstrass_ne_zero x₂ y₂)
              (fromWeierstrass_cubic h₂.1) =
            (equivWeierstrass L).symm
              (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ -
                WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) := by
          change (equivWeierstrass L).symm (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) -
              (equivWeierstrass L).symm (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) = _
          exact (equivWeierstrass_symm_sub (L := L) _ _).symm
        rw [hsymm_sub, symm_eq_mkInf_iff]
        rw [sub_eq_add_neg, WeierstrassCurve.Affine.Point.neg_some,
          WeierstrassCurve.Affine.Point.add_of_X_ne hx]
        simp only [WeierstrassCurve.Affine.Point.some_ne_zero, false_or,
          WeierstrassCurve.Affine.Point.some.injEq]
        have hXdiff : (weierstrassModel L).toAffine.addX x₁ x₂
            ((weierstrassModel L).toAffine.slope x₁ x₂ y₁
              ((weierstrassModel L).toAffine.negY x₂ y₂)) = δ / (x₁ + x₂) ^ 2 := by
          rw [WeierstrassCurve.Affine.slope_of_X_ne hx, weierstrassModel_negY,
            WeierstrassCurve.Affine.addX]
          simp only [weierstrassModel, zero_mul, sub_zero, add_zero]
          exact hdiffX
        constructor
        · intro hδ
          have hX0 : (weierstrassModel L).toAffine.addX x₁ x₂
              ((weierstrassModel L).toAffine.slope x₁ x₂ y₁
                ((weierstrassModel L).toAffine.negY x₂ y₂)) = 0 := by
            rw [hXdiff, hδ, zero_div]
          refine ⟨_, ?_, hX0, rfl⟩
          have hns := WeierstrassCurve.Affine.nonsingular_add h₁
            ((WeierstrassCurve.Affine.nonsingular_neg ..).mpr h₂) (fun h ↦ hx h.1)
          rwa [hX0] at hns
        · rintro ⟨_, _, hX0, -⟩
          rw [hXdiff, div_eq_zero_iff] at hX0
          exact hX0.resolve_right (pow_ne_zero 2 hx_add)
      · intro hu₃
        have hδ : δ ≠ 0 := fun h ↦ hu₃ (hzero.mpr h)
        have hc_ne : c ≠ 0 := mul_ne_zero hx_add hδ
        have hsymm_add : mkProj y₁ (y₁ + 1) x₁ (fromWeierstrass_ne_zero x₁ y₁)
              (fromWeierstrass_cubic h₁.1) +
            mkProj y₂ (y₂ + 1) x₂ (fromWeierstrass_ne_zero x₂ y₂)
              (fromWeierstrass_cubic h₂.1) =
            (equivWeierstrass L).symm
              (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
                WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) := by
          change (equivWeierstrass L).symm (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) +
              (equivWeierstrass L).symm (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) = _
          exact (equivWeierstrass_symm_add (L := L) _ _).symm
        rw [hsymm_add, WeierstrassCurve.Affine.Point.add_of_X_ne hx]
        set x3w := (weierstrassModel L).toAffine.addX x₁ x₂
          ((weierstrassModel L).toAffine.slope x₁ x₂ y₁ y₂)
        set y3w := (weierstrassModel L).toAffine.addY x₁ x₂ y₁
          ((weierstrassModel L).toAffine.slope x₁ x₂ y₁ y₂)
        have hns3 : (weierstrassModel L).toAffine.Nonsingular x3w y3w :=
          WeierstrassCurve.Affine.nonsingular_add h₁ h₂ (fun h ↦ hx h.1)
        change mkProj y3w (y3w + 1) x3w (fromWeierstrass_ne_zero x3w y3w)
            (fromWeierstrass_cubic hns3.1) =
          mkProj (projHessianX y₁ (y₁ + 1) x₁ y₂ (y₂ + 1) x₂)
            (projHessianY y₁ (y₁ + 1) x₁ y₂ (y₂ + 1) x₂)
            (projHessianZ y₁ (y₁ + 1) x₁ y₂ (y₂ + 1) x₂) hu₃
            (projHessian_cubic (fromWeierstrass_cubic h₁.1) (fromWeierstrass_cubic h₂.1))
        have hslope_eq : (weierstrassModel L).toAffine.slope x₁ x₂ y₁ y₂ = ℓ :=
          WeierstrassCurve.Affine.slope_of_X_ne hx
        have haddX_eq : x3w = x₃ := by
          rw [show x3w = (weierstrassModel L).toAffine.addX x₁ x₂
            ((weierstrassModel L).toAffine.slope x₁ x₂ y₁ y₂) from rfl, hslope_eq,
            WeierstrassCurve.Affine.addX]
          simp [weierstrassModel, x₃]
        have haddY_eq : y3w = y₃ := by
          rw [show y3w = (weierstrassModel L).toAffine.addY x₁ x₂ y₁
            ((weierstrassModel L).toAffine.slope x₁ x₂ y₁ y₂) from rfl,
            WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
            ← show x3w = (weierstrassModel L).toAffine.addX x₁ x₂
              ((weierstrassModel L).toAffine.slope x₁ x₂ y₁ y₂) from rfl,
            haddX_eq, hslope_eq, weierstrassModel_negY]
        rw [mkProj_eq_mkProj_iff]
        exact ⟨c, hc_ne, by rw [haddY_eq, hHX], by rw [haddY_eq, hHY], by rw [haddX_eq, hHZ]⟩

/-- Projective Hessian addition law: whenever `(X₃, Y₃, Z₃) ≠ (0, 0, 0)`,
`(X₁ : Y₁ : Z₁) + (X₂ : Y₂ : Z₂) = (X₃ : Y₃ : Z₃)`. -/
theorem mkProj_add_mkProj {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : L}
    (hne₁ : (X₁, Y₁, Z₁) ≠ (0, 0, 0)) (hcub₁ : X₁ ^ 3 + Y₁ ^ 3 + Z₁ ^ 3 = 0)
    (hne₂ : (X₂, Y₂, Z₂) ≠ (0, 0, 0)) (hcub₂ : X₂ ^ 3 + Y₂ ^ 3 + Z₂ ^ 3 = 0)
    (hne₃ : (projHessianX X₁ Y₁ Z₁ X₂ Y₂ Z₂, projHessianY X₁ Y₁ Z₁ X₂ Y₂ Z₂,
      projHessianZ X₁ Y₁ Z₁ X₂ Y₂ Z₂) ≠ (0, 0, 0)) :
    mkProj X₁ Y₁ Z₁ hne₁ hcub₁ + mkProj X₂ Y₂ Z₂ hne₂ hcub₂ =
      mkProj (projHessianX X₁ Y₁ Z₁ X₂ Y₂ Z₂) (projHessianY X₁ Y₁ Z₁ X₂ Y₂ Z₂)
        (projHessianZ X₁ Y₁ Z₁ X₂ Y₂ Z₂) hne₃ (projHessian_cubic hcub₁ hcub₂) :=
  (projHessian_master hne₁ hcub₁ hne₂ hcub₂).2 hne₃

/-- Exceptional locus of the projective Hessian formula: `(X₃, Y₃, Z₃) = (0, 0, 0)` if and only
if `P₁ - P₂` is a point at infinity. -/
theorem projHessian_eq_zero_iff {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : L}
    (hne₁ : (X₁, Y₁, Z₁) ≠ (0, 0, 0)) (hcub₁ : X₁ ^ 3 + Y₁ ^ 3 + Z₁ ^ 3 = 0)
    (hne₂ : (X₂, Y₂, Z₂) ≠ (0, 0, 0)) (hcub₂ : X₂ ^ 3 + Y₂ ^ 3 + Z₂ ^ 3 = 0) :
    (projHessianX X₁ Y₁ Z₁ X₂ Y₂ Z₂, projHessianY X₁ Y₁ Z₁ X₂ Y₂ Z₂,
      projHessianZ X₁ Y₁ Z₁ X₂ Y₂ Z₂) = (0, 0, 0) ↔
      ∃ (a : L) (ha : a ^ 3 = 1),
        mkProj X₁ Y₁ Z₁ hne₁ hcub₁ - mkProj X₂ Y₂ Z₂ hne₂ hcub₂ = mkInf a ha :=
  (projHessian_master hne₁ hcub₁ hne₂ hcub₂).1

end HessianLaws

end Papers.arxiv_2610_07905.FermatCubic
