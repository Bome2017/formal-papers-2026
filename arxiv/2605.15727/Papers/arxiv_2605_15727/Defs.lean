module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadi,
"On the number of directions formed by Cartesian products in $\mathbb{F}_{p^2}^2$",
arXiv:2605.15727v1, https://arxiv.org/abs/2605.15727v1.
Original paper copyright (c) 2026 Ali Mohammadi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.FieldTheory.FiniteDirection.Redei
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.CharP.Frobenius

/-!
# Direction Sets, Rédei Polynomials, and Multiplicity Parameters for Planar Point Sets

Given a finite subset `A` of a field `F`, its Cartesian product `A ×ˢ A` in the affine plane
`F × F` determines the set of slopes `FiniteField.cartesianDirections A` consisting of all ratios
`(a₁ - a₂) / (a₃ - a₄)` with `a₁, a₂, a₃, a₄ ∈ A` and `a₃ ≠ a₄`. More generally, any finite point
set `U : Finset (F × F)` determines the direction set `FiniteField.pointSetDirections U` of slopes
`(p₁.2 - p₂.2) / (p₁.1 - p₂.1)` for `p₁, p₂ ∈ U` with `p₁.1 ≠ p₂.1`.

For each slope `y : F` and intercept parameter `z : F`, the affine line
`FiniteField.affineSlopeLine y z = {p : F × F | p.2 = y * p.1 - z}` meets `U` in
`FiniteField.linePointCount U y z` points. These intersection multiplicities are encoded by the
bivariate Rédei polynomial `FiniteField.pointSetRedeiPoly U` in `(Polynomial F)[X]` and, when `F`
is finite of cardinality `q = Fintype.card F`, its Euclidean quotient
`FiniteField.pointSetRedeiQuot U` and negated remainder `FiniteField.pointSetRedeiAux U` satisfying
`R(X, Y) * Q(X, Y) = X ^ q + H(X, Y)`. From these we define the geometric multiplicity parameters
`FiniteField.geomMultiplicity` and `FiniteField.minGeomMultiplicity` together with the algebraic
multiplicity parameters `FiniteField.algMultiplicity` and `FiniteField.minAlgMultiplicity`, and
establish the structural divisibility, degree, collinearity, and polynomial-expansion properties of
Fancsali, Sziklai, and Takáts.

## Main declarations

* `FiniteField.cartesianDirections`: slopes `(a₁ - a₂) / (a₃ - a₄)` formed by `A ×ˢ A`.
* `FiniteField.pointSetDirections`: slopes `(p₁.2 - p₂.2) / (p₁.1 - p₂.1)` formed by `U ⊆ F × F`.
* `FiniteField.affineSlopeLine`, `FiniteField.linePointCount`: affine lines `p.2 = y * p.1 - z` and
  point-line incidence counts `#{p ∈ U | y * p.1 - p.2 = z}`.
* `FiniteField.pointSetRedeiPoly`, `FiniteField.pointSetRedeiQuot`,
  `FiniteField.pointSetRedeiAux`: bivariate Rédei polynomial `R(X, Y)`, quotient `Q(X, Y)`, and
  auxiliary polynomial `H(X, Y)` satisfying `R * Q = X ^ q + H`.
* `FiniteField.geomMultiplicity`, `FiniteField.minGeomMultiplicity`: geometric line-intersection
  `p`-power multiplicity `s(y)` and minimum `s = min_{y ∈ D} s(y)`.
* `FiniteField.algMultiplicity`, `FiniteField.minAlgMultiplicity`: algebraic `p`-power expansion
  multiplicity `t(y)` of `H(X, y)` and minimum `t = min_{y ∈ D} t(y)`.
* `FiniteField.geomMultiplicity_le_algMultiplicity`,
  `FiniteField.minGeomMultiplicity_le_minAlgMultiplicity`: the comparison `s(y) ≤ t(y)` and `s ≤ t`
  derived from `R(X, y), H(X, y), Q(X, y) ∈ F[X^{s(y)}]`.

## Source correspondence

* `directions.tex`:
  * Section 1, pigeonhole observation (line 82):
    `FiniteField.pointSetDirections_eq_univ_of_card_lt`.
  * Section 1, Cartesian direction set $D(A)$ and subfield obstruction (lines 89–98):
    `FiniteField.cartesianDirections`, `FiniteField.mem_cartesianDirections_iff`,
    `FiniteField.cartesianDirections_map_affine`,
    `FiniteField.cartesianDirections_subset_subfield_of_subset_affine`.
  * Section 2, Rédei polynomial $R(X, Y)$, lines $\ell_{y,z}$, $Q(X, Y)$, and $H(X, Y)$
    (lines 111–123): `FiniteField.affineSlopeLine`, `FiniteField.linePointCount`,
    `FiniteField.pointSetRedeiPoly`, `FiniteField.pointSetRedeiQuot`,
    `FiniteField.pointSetRedeiAux`, `FiniteField.pointSetRedeiPoly_mul_quot`,
    `FiniteField.evalY_pointSetRedeiPoly_eq_prod_pow`,
    `FiniteField.rootMultiplicity_evalY_pointSetRedeiPoly`,
    `FiniteField.natDegree_coeff_pointSetRedeiAux_le`,
    `FiniteField.evalY_pointSetRedeiAux_of_notMem_pointSetDirections`.
  * `\label{def:sdef}` (lines 124–127): `FiniteField.geomMultiplicity`,
    `FiniteField.minGeomMultiplicity`, `FiniteField.geomMultiplicity_dvd_linePointCount`,
    `FiniteField.exists_not_mul_geomMultiplicity_dvd_linePointCount`.
  * `\label{def:tdef}` (lines 129–139): `FiniteField.algMultiplicity`,
    `FiniteField.minAlgMultiplicity`,
    `FiniteField.pointSetDirections_eq_singleton_iff_natDegree_eq_zero`,
    `FiniteField.two_le_natDegree_evalY_pointSetRedeiAux`,
    `FiniteField.evalY_pointSetRedeiAux_mem_expand_sdiff`,
    `FiniteField.exists_notMem_expand_pow_algMultiplicity`.
  * Section 2, Propositions 9 and 11 of Fancsali–Sziklai–Takáts (lines 140–145):
    `FiniteField.evalY_pointSetRedeiPoly_mem_expand_sdiff`,
    `FiniteField.evalY_pointSetRedeiAux_mem_expand_geomMultiplicity`,
    `FiniteField.evalY_pointSetRedeiQuot_mem_expand_geomMultiplicity`,
    `FiniteField.geomMultiplicity_le_algMultiplicity`,
    `FiniteField.minGeomMultiplicity_le_minAlgMultiplicity`.
-/

@[expose] public section

open scoped Finset Pointwise Polynomial

namespace Papers.arxiv_2605_15727

namespace FiniteField

open _root_.FiniteField

/-! ### 1. Cartesian Product Directions and Point-Set Directions -/

section Directions

variable {F : Type*} [Field F]

/-- The set of affine directions (slopes) `(a₁ - a₂) / (a₃ - a₄)` determined by the Cartesian
product `A ×ˢ A` of a finite subset `A : Finset F`, with `a₁, a₂, a₃, a₄ ∈ A` and `a₃ ≠ a₄`. -/
noncomputable def cartesianDirections (A : Finset F) : Finset F :=
  let _ := Classical.decEq F
  ((A ×ˢ A) ×ˢ A.offDiag).image fun q ↦ (q.1.1 - q.1.2) / (q.2.1 - q.2.2)

/-- Definitional unfolding of `FiniteField.cartesianDirections`. -/
theorem cartesianDirections_def (A : Finset F) :
    cartesianDirections A =
      let _ := Classical.decEq F
      ((A ×ˢ A) ×ˢ A.offDiag).image fun q ↦ (q.1.1 - q.1.2) / (q.2.1 - q.2.2) :=
  rfl

@[simp, grind =]
theorem mem_cartesianDirections_iff {A : Finset F} {r : F} :
    r ∈ cartesianDirections A ↔
      ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ a₃ ∈ A, ∃ a₄ ∈ A, a₃ ≠ a₄ ∧ (a₁ - a₂) / (a₃ - a₄) = r := by
  let _ := Classical.decEq F
  change r ∈ ((A ×ˢ A) ×ˢ A.offDiag).image (fun q ↦ (q.1.1 - q.1.2) / (q.2.1 - q.2.2)) ↔ _
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_offDiag, Prod.exists]
  exact ⟨fun ⟨a₁, a₂, a₃, a₄, ⟨⟨ha₁, ha₂⟩, ha₃, ha₄, hne⟩, hr⟩ ↦
      ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, hne, hr⟩,
    fun ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, hne, hr⟩ ↦
      ⟨a₁, a₂, a₃, a₄, ⟨⟨ha₁, ha₂⟩, ha₃, ha₄, hne⟩, hr⟩⟩

@[simp]
theorem cartesianDirections_empty : cartesianDirections (∅ : Finset F) = ∅ := by
  ext r; simp

/-- `cartesianDirections` is monotone with respect to subset inclusion. -/
theorem cartesianDirections_mono {A B : Finset F} (hAB : A ⊆ B) :
    cartesianDirections A ⊆ cartesianDirections B := fun r hr ↦ by
  rw [mem_cartesianDirections_iff] at hr ⊢
  obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, hne, rfl⟩ := hr
  exact ⟨a₁, hAB ha₁, a₂, hAB ha₂, a₃, hAB ha₃, a₄, hAB ha₄, hne, rfl⟩

/-- Any finite set `A : Finset F` with `2 ≤ #A` determines the horizontal direction `0`. -/
theorem zero_mem_cartesianDirections {A : Finset F} (hA : 2 ≤ #A) :
    (0 : F) ∈ cartesianDirections A := by
  obtain ⟨a₃, ha₃, a₄, ha₄, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < #A)
  exact mem_cartesianDirections_iff.mpr ⟨a₃, ha₃, a₃, ha₃, a₃, ha₃, a₄, ha₄, hne, by simp⟩

/-- Any finite set `A : Finset F` with `2 ≤ #A` determines the diagonal direction `1`. -/
theorem one_mem_cartesianDirections {A : Finset F} (hA : 2 ≤ #A) :
    (1 : F) ∈ cartesianDirections A := by
  obtain ⟨a₃, ha₃, a₄, ha₄, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < #A)
  exact mem_cartesianDirections_iff.mpr
    ⟨a₃, ha₃, a₄, ha₄, a₃, ha₃, a₄, ha₄, hne, div_self (sub_ne_zero.mpr hne)⟩

/-- Any finite set `A : Finset F` with `2 ≤ #A` determines at least two distinct directions. -/
theorem two_le_card_cartesianDirections {A : Finset F} (hA : 2 ≤ #A) :
    2 ≤ #(cartesianDirections A) :=
  Finset.one_lt_card.mpr
    ⟨0, zero_mem_cartesianDirections hA, 1, one_mem_cartesianDirections hA, zero_ne_one⟩

/-- Symmetry of `FiniteField.cartesianDirections` under negation (`D(A) = -D(A)`). -/
theorem neg_mem_cartesianDirections_iff {A : Finset F} {r : F} :
    -r ∈ cartesianDirections A ↔ r ∈ cartesianDirections A := by
  have hneg : ∀ {s : F}, s ∈ cartesianDirections A → -s ∈ cartesianDirections A := fun hs ↦ by
    obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, hne, rfl⟩ := mem_cartesianDirections_iff.mp hs
    exact mem_cartesianDirections_iff.mpr ⟨a₂, ha₂, a₁, ha₁, a₃, ha₃, a₄, ha₄, hne, by ring⟩
  exact ⟨fun h ↦ by simpa using hneg h, hneg⟩

/-- Nonzero directions in `cartesianDirections A` are closed under multiplicative inversion. -/
theorem inv_mem_cartesianDirections_iff {A : Finset F} {r : F} (hr : r ≠ 0) :
    r⁻¹ ∈ cartesianDirections A ↔ r ∈ cartesianDirections A := by
  have hinv : ∀ {s : F}, s ≠ 0 → s ∈ cartesianDirections A → s⁻¹ ∈ cartesianDirections A :=
    fun hs0 hs ↦ by
      obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, hne, rfl⟩ := mem_cartesianDirections_iff.mp hs
      have hne12 : a₁ ≠ a₂ := fun h ↦ hs0 (by simp [h])
      exact mem_cartesianDirections_iff.mpr ⟨a₃, ha₃, a₄, ha₄, a₁, ha₁, a₂, ha₂, hne12,
        (inv_div _ _).symm⟩
  exact ⟨fun h ↦ by simpa using hinv (inv_ne_zero hr) h, hinv hr⟩

/-- If `0 ∈ A` and `1 ∈ A`, then `A ⊆ cartesianDirections A`. -/
theorem subset_cartesianDirections_of_zero_mem_of_one_mem {A : Finset F}
    (h0 : (0 : F) ∈ A) (h1 : (1 : F) ∈ A) : A ⊆ cartesianDirections A := fun a ha ↦
  mem_cartesianDirections_iff.mpr ⟨a, ha, 0, h0, 1, h1, 0, h0, one_ne_zero, by simp⟩

/-- `cartesianDirections` is invariant under invertible affine maps `x ↦ c * x + d` (`c ≠ 0`). -/
theorem cartesianDirections_map_affine {c : F} (hc : c ≠ 0) (d : F) (A : Finset F) :
    cartesianDirections
      (A.map ⟨fun x ↦ c * x + d, (add_left_injective d).comp (mul_right_injective₀ hc)⟩) =
      cartesianDirections A := by
  ext r
  simp only [mem_cartesianDirections_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
  have hscale : ∀ x₁ x₂ x₃ x₄ : F,
      (c * x₁ + d - (c * x₂ + d)) / (c * x₃ + d - (c * x₄ + d)) = (x₁ - x₂) / (x₃ - x₄) :=
    fun x₁ x₂ x₃ x₄ ↦ by
      rw [show c * x₁ + d - (c * x₂ + d) = c * (x₁ - x₂) by ring,
        show c * x₃ + d - (c * x₄ + d) = c * (x₃ - x₄) by ring, mul_div_mul_left _ _ hc]
  exact ⟨fun ⟨_, ⟨a₁, ha₁, he₁⟩, _, ⟨a₂, ha₂, he₂⟩, _, ⟨a₃, ha₃, he₃⟩, _, ⟨a₄, ha₄, he₄⟩,
      hne, hr⟩ ↦ ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄,
        fun h ↦ hne (by rw [← he₃, ← he₄, h]),
        by rw [← hr, ← he₁, ← he₂, ← he₃, ← he₄, hscale]⟩,
    fun ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, hne, hr⟩ ↦
      ⟨_, ⟨a₁, ha₁, rfl⟩, _, ⟨a₂, ha₂, rfl⟩, _, ⟨a₃, ha₃, rfl⟩, _, ⟨a₄, ha₄, rfl⟩,
        fun h ↦ hne (mul_left_cancel₀ hc (add_right_cancel h)),
        (hscale a₁ a₂ a₃ a₄).trans hr⟩⟩

/-- Image-form affine invariance of `cartesianDirections` under `x ↦ c * x + d` (`c ≠ 0`). -/
theorem cartesianDirections_image_affine [DecidableEq F] {c : F} (hc : c ≠ 0) (d : F)
    (A : Finset F) :
    cartesianDirections (A.image fun x ↦ c * x + d) = cartesianDirections A := by
  have heq : (A.image fun x ↦ c * x + d) =
      A.map ⟨fun x ↦ c * x + d, (add_left_injective d).comp (mul_right_injective₀ hc)⟩ := by
    ext y; simp
  rw [heq, cartesianDirections_map_affine hc d A]

/-- If `A` is contained in a subfield `K : Subfield F`, then so is `cartesianDirections A`. -/
theorem cartesianDirections_subset_subfield {A : Finset F} {K : Subfield F}
    (hA : (A : Set F) ⊆ (K : Set F)) :
    (cartesianDirections A : Set F) ⊆ (K : Set F) := fun r hr ↦ by
  obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, _, rfl⟩ := mem_cartesianDirections_iff.mp hr
  exact K.div_mem (K.sub_mem (hA ha₁) (hA ha₂)) (K.sub_mem (hA ha₃) (hA ha₄))

/-- If `A` is contained in an affine image `(fun x ↦ c * x + d) '' K` of a subfield `K`, then
`cartesianDirections A` is contained in `K`. -/
theorem cartesianDirections_subset_subfield_of_subset_affine {A : Finset F} {K : Subfield F}
    {c d : F} (hA : (A : Set F) ⊆ (fun x : F ↦ c * x + d) '' (K : Set F)) :
    (cartesianDirections A : Set F) ⊆ (K : Set F) := fun r hr ↦ by
  obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, hne, rfl⟩ := mem_cartesianDirections_iff.mp hr
  obtain ⟨k₁, hk₁, rfl⟩ := hA ha₁
  obtain ⟨k₂, hk₂, rfl⟩ := hA ha₂
  obtain ⟨k₃, hk₃, rfl⟩ := hA ha₃
  obtain ⟨k₄, hk₄, rfl⟩ := hA ha₄
  have hc : c ≠ 0 := fun h0 ↦ hne (by subst h0; ring)
  rw [show c * k₁ + d - (c * k₂ + d) = c * (k₁ - k₂) by ring,
    show c * k₃ + d - (c * k₄ + d) = c * (k₃ - k₄) by ring, mul_div_mul_left _ _ hc]
  exact K.div_mem (K.sub_mem hk₁ hk₂) (K.sub_mem hk₃ hk₄)

/-- The set of affine directions (non-vertical slopes) `(p₁.2 - p₂.2) / (p₁.1 - p₂.1)` determined
by a finite planar point set `U : Finset (F × F)` for `p₁, p₂ ∈ U` with `p₁.1 ≠ p₂.1`. -/
noncomputable def pointSetDirections (U : Finset (F × F)) : Finset F :=
  let _ := Classical.decEq F
  ((U ×ˢ U).filter fun q ↦ q.1.1 ≠ q.2.1).image fun q ↦ (q.1.2 - q.2.2) / (q.1.1 - q.2.1)

/-- Definitional unfolding of `FiniteField.pointSetDirections`. -/
theorem pointSetDirections_def (U : Finset (F × F)) :
    pointSetDirections U =
      let _ := Classical.decEq F
      ((U ×ˢ U).filter fun q ↦ q.1.1 ≠ q.2.1).image fun q ↦ (q.1.2 - q.2.2) / (q.1.1 - q.2.1) :=
  rfl

@[simp, grind =]
theorem mem_pointSetDirections_iff {U : Finset (F × F)} {y : F} :
    y ∈ pointSetDirections U ↔
      ∃ p₁ ∈ U, ∃ p₂ ∈ U, p₁.1 ≠ p₂.1 ∧ (p₁.2 - p₂.2) / (p₁.1 - p₂.1) = y := by
  let _ := Classical.decEq F
  change y ∈ ((U ×ˢ U).filter fun q ↦ q.1.1 ≠ q.2.1).image
    (fun q ↦ (q.1.2 - q.2.2) / (q.1.1 - q.2.1)) ↔ _
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  exact ⟨fun ⟨⟨p₁, p₂⟩, ⟨⟨hp₁, hp₂⟩, hne⟩, hy⟩ ↦ ⟨p₁, hp₁, p₂, hp₂, hne, hy⟩,
    fun ⟨p₁, hp₁, p₂, hp₂, hne, hy⟩ ↦ ⟨(p₁, p₂), ⟨⟨hp₁, hp₂⟩, hne⟩, hy⟩⟩

@[simp]
theorem pointSetDirections_empty : pointSetDirections (∅ : Finset (F × F)) = ∅ := by
  ext y; simp

/-- If `U` determines at least one direction, then `2 ≤ #U`. -/
theorem two_le_card_of_mem_pointSetDirections {U : Finset (F × F)} {y : F}
    (hy : y ∈ pointSetDirections U) : 2 ≤ #U := by
  obtain ⟨p₁, hp₁, p₂, hp₂, hne, _⟩ := mem_pointSetDirections_iff.mp hy
  exact Finset.one_lt_card.mpr ⟨p₁, hp₁, p₂, hp₂, fun h ↦ hne (congrArg Prod.fst h)⟩

/-- If `U` determines at least one direction, then `U` is nonempty. -/
theorem nonempty_of_mem_pointSetDirections {U : Finset (F × F)} {y : F}
    (hy : y ∈ pointSetDirections U) : U.Nonempty := by
  obtain ⟨p₁, hp₁, _⟩ := mem_pointSetDirections_iff.mp hy
  exact ⟨p₁, hp₁⟩

@[simp]
theorem pointSetDirections_product (A : Finset F) :
    pointSetDirections (A ×ˢ A) = cartesianDirections A := by
  ext y
  simp only [mem_pointSetDirections_iff, Finset.mem_product, mem_cartesianDirections_iff,
    Prod.exists]
  exact ⟨fun ⟨a₃, a₁, ⟨ha₃, ha₁⟩, a₄, a₂, ⟨ha₄, ha₂⟩, hne, hy⟩ ↦
      ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, hne, hy⟩,
    fun ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, a₄, ha₄, hne, hy⟩ ↦
      ⟨a₃, a₁, ⟨ha₃, ha₁⟩, a₄, a₂, ⟨ha₄, ha₂⟩, hne, hy⟩⟩

/-- Over a finite field `F`, any point set `U : Finset (F × F)` with `Fintype.card F < #U`
determines every affine direction in `F` by the pigeonhole principle on parallel lines. -/
theorem pointSetDirections_eq_univ_of_card_lt [Fintype F] {U : Finset (F × F)}
    (hU : Fintype.card F < #U) : pointSetDirections U = Finset.univ := by
  ext y
  simp only [Finset.mem_univ, iff_true, mem_pointSetDirections_iff]
  have hlt : #(Finset.univ : Finset F) < #U := by simpa using hU
  obtain ⟨p₁, hp₁, p₂, hp₂, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (f := fun p : F × F ↦ y * p.1 - p.2) (fun _ _ ↦ Finset.mem_univ _)
  have hne1 : p₁.1 ≠ p₂.1 :=
    fun h1 ↦ hne (Prod.ext h1 (by rw [h1] at heq; linear_combination -heq))
  exact ⟨p₁, hp₁, p₂, hp₂, hne1,
    (div_eq_iff (sub_ne_zero.mpr hne1)).mpr (by linear_combination -heq)⟩

end Directions

/-! ### 2. Affine Lines `\ell_{y,z}` and Intersection Multiplicities -/

section AffineLines

variable {F : Type*} [Field F]

/-- The affine line `\ell_{y,z} = {(x, y * x - z) | x : F}` of slope `y` and intercept `-z`. -/
def affineSlopeLine (y z : F) : Set (F × F) :=
  {p : F × F | p.2 = y * p.1 - z}

/-- Definitional unfolding of `FiniteField.affineSlopeLine`. -/
theorem affineSlopeLine_def (y z : F) :
    affineSlopeLine y z = {p : F × F | p.2 = y * p.1 - z} :=
  rfl

@[simp, grind =]
theorem mem_affineSlopeLine_iff {y z : F} {p : F × F} :
    p ∈ affineSlopeLine y z ↔ p.2 = y * p.1 - z :=
  Iff.rfl

/-- Parametrized range presentation `{(x, y * x - z) | x : F}` of `affineSlopeLine y z`. -/
theorem affineSlopeLine_eq_range (y z : F) :
    affineSlopeLine y z = Set.range fun x : F ↦ (x, y * x - z) := by
  ext ⟨x, w⟩; simp [eq_comm]

/-- Number of points of `U : Finset (F × F)` lying on `affineSlopeLine y z`, i.e., satisfying
`y * p.1 - p.2 = z`. -/
noncomputable def linePointCount (U : Finset (F × F)) (y z : F) : ℕ :=
  let _ := Classical.decEq F
  #{p ∈ U | y * p.1 - p.2 = z}

/-- Definitional unfolding of `FiniteField.linePointCount`. -/
theorem linePointCount_def (U : Finset (F × F)) (y z : F) :
    linePointCount U y z =
      let _ := Classical.decEq F
      #{p ∈ U | y * p.1 - p.2 = z} :=
  rfl

/-- Filter-cardinality expression for `linePointCount` under `[DecidableEq F]`. -/
theorem linePointCount_eq_card_filter [DecidableEq F] (U : Finset (F × F)) (y z : F) :
    linePointCount U y z = #{p ∈ U | y * p.1 - p.2 = z} := by
  dsimp only [linePointCount_def]
  congr 1
  ext p
  simp only [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_filter]

/-- `linePointCount U y z` equals the cardinality of the intersection `(U : Set (F × F))` with
`affineSlopeLine y z`. -/
theorem linePointCount_eq_ncard_inter_affineSlopeLine (U : Finset (F × F)) (y z : F) :
    linePointCount U y z = ((U : Set (F × F)) ∩ affineSlopeLine y z).ncard := by
  classical
  rw [linePointCount_eq_card_filter, ← Set.ncard_coe_finset]
  congr 1
  ext ⟨x, w⟩
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_coe,
    mem_affineSlopeLine_iff]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩

@[simp]
theorem linePointCount_empty (y z : F) : linePointCount (∅ : Finset (F × F)) y z = 0 := by
  classical simp [linePointCount_eq_card_filter]

/-- Every line intersection count is bounded above by `#U`. -/
theorem linePointCount_le_card (U : Finset (F × F)) (y z : F) :
    linePointCount U y z ≤ #U := by
  classical
  rw [linePointCount_eq_card_filter]
  exact Finset.card_filter_le _ _

theorem linePointCount_pos_iff {U : Finset (F × F)} {y z : F} :
    0 < linePointCount U y z ↔ ∃ p ∈ U, y * p.1 - p.2 = z := by
  classical
  rw [linePointCount_eq_card_filter, Finset.card_pos]
  simp [Finset.Nonempty]

theorem linePointCount_eq_zero_iff {U : Finset (F × F)} {y z : F} :
    linePointCount U y z = 0 ↔ ∀ p ∈ U, y * p.1 - p.2 ≠ z := by
  classical
  rw [linePointCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- A direction `y` belongs to `pointSetDirections U` if and only if some line of slope `y`
contains at least two points of `U`. -/
theorem mem_pointSetDirections_iff_exists_two_le_linePointCount {U : Finset (F × F)} {y : F} :
    y ∈ pointSetDirections U ↔ ∃ z : F, 2 ≤ linePointCount U y z := by
  classical
  simp_rw [linePointCount_eq_card_filter]
  constructor
  · intro hy
    obtain ⟨p₁, hp₁, p₂, hp₂, hne1, hy⟩ := mem_pointSetDirections_iff.mp hy
    refine ⟨y * p₁.1 - p₁.2, Finset.one_lt_card.mpr ⟨p₁, by simp [hp₁], p₂, ?_,
      fun h ↦ hne1 (by rw [h])⟩⟩
    rw [Finset.mem_filter]; rw [div_eq_iff (sub_ne_zero.mpr hne1)] at hy
    exact ⟨hp₂, by linear_combination hy⟩
  · rintro ⟨z, hz⟩
    have hlt : 1 < #{p ∈ U | y * p.1 - p.2 = z} := by omega
    obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp hlt
    simp only [Finset.mem_filter] at hp₁ hp₂
    have hne1 : p₁.1 ≠ p₂.1 := fun h1 ↦ hne (Prod.ext h1 (by
      have heq := hp₁.2.trans hp₂.2.symm; rw [h1] at heq; linear_combination -heq))
    exact mem_pointSetDirections_iff.mpr ⟨p₁, hp₁.1, p₂, hp₂.1, hne1,
      (div_eq_iff (sub_ne_zero.mpr hne1)).mpr (by linear_combination hp₂.2 - hp₁.2)⟩

/-- A slope `y : F` is not determined by `U` if and only if `p ↦ y * p.1 - p.2` is injective on `U`.
-/
theorem notMem_pointSetDirections_iff {U : Finset (F × F)} {y : F} :
    y ∉ pointSetDirections U ↔ Set.InjOn (fun p : F × F ↦ y * p.1 - p.2) (U : Set (F × F)) := by
  rw [mem_pointSetDirections_iff]
  constructor
  · intro hy p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    by_contra hne
    have hne1 : p₁.1 ≠ p₂.1 :=
      fun h1 ↦ hne (Prod.ext h1 (by rw [h1] at heq; linear_combination -heq))
    exact hy ⟨p₁, hp₁, p₂, hp₂, hne1,
      (div_eq_iff (sub_ne_zero.mpr hne1)).mpr (by linear_combination -heq)⟩
  · rintro hinj ⟨p₁, hp₁, p₂, hp₂, hne1, hy⟩
    rw [div_eq_iff (sub_ne_zero.mpr hne1)] at hy
    exact hne1 (congrArg Prod.fst (hinj hp₁ hp₂ (by linear_combination -hy)))

/-- If `y ∉ pointSetDirections U`, every line of slope `y` contains at most one point of `U`. -/
theorem linePointCount_le_one_of_notMem_pointSetDirections {U : Finset (F × F)} {y : F}
    (hy : y ∉ pointSetDirections U) (z : F) : linePointCount U y z ≤ 1 := by
  by_contra hgt
  exact hy (mem_pointSetDirections_iff_exists_two_le_linePointCount.mpr ⟨z, by omega⟩)

/-- Summing `linePointCount U y z` over the image of `U` under `p ↦ y * p.1 - p.2` yields `#U`. -/
theorem sum_image_linePointCount [DecidableEq F] (U : Finset (F × F)) (y : F) :
    ∑ z ∈ U.image (fun p ↦ y * p.1 - p.2), linePointCount U y z = #U := by
  simp_rw [linePointCount_eq_card_filter]
  rw [← Finset.card_biUnion]
  · congr 1; ext p
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hp, _⟩ ↦ hp, fun hp ↦ ⟨y * p.1 - p.2, Finset.mem_image.mpr ⟨p, hp, rfl⟩,
      hp, rfl⟩⟩
  · exact fun z₁ _ z₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
      hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)

/-- Over a finite field `F`, summing `linePointCount U y z` over all `z : F` yields `#U`. -/
theorem sum_linePointCount [Fintype F] (U : Finset (F × F)) (y : F) :
    ∑ z : F, linePointCount U y z = #U := by
  classical
  rw [← sum_image_linePointCount U y]
  exact (Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦
    linePointCount_eq_zero_iff.mpr fun p hp hpeq ↦ hz (Finset.mem_image.mpr ⟨p, hp, hpeq⟩)).symm

/-- For a Cartesian product `A ×ˢ A`, the image of `p ↦ y * p.1 - p.2` is `y • A - A`. -/
theorem image_slope_product [DecidableEq F] (A : Finset F) (y : F) :
    (A ×ˢ A).image (fun p : F × F ↦ y * p.1 - p.2) = y • A - A := by
  ext z
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists, Finset.mem_sub,
    Finset.mem_smul_finset, smul_eq_mul]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hz⟩ ↦ ⟨y * a, ⟨a, ha, rfl⟩, b, hb, hz⟩,
    fun ⟨_, ⟨a, ha, rfl⟩, b, hb, hz⟩ ↦ ⟨a, b, ⟨ha, hb⟩, hz⟩⟩

/-- For `A ×ˢ A`, `linePointCount (A ×ˢ A) y z` is positive iff `z ∈ y • A - A`. -/
theorem linePointCount_product_pos_iff [DecidableEq F] {A : Finset F} {y z : F} :
    0 < linePointCount (A ×ˢ A) y z ↔ z ∈ y • A - A := by
  rw [linePointCount_pos_iff, ← image_slope_product]; simp

/-- Each line of slope `y` intersects a Cartesian product `A ×ˢ A` in at most `#A` points. -/
theorem linePointCount_product_le_card (A : Finset F) (y z : F) :
    linePointCount (A ×ˢ A) y z ≤ #A := by
  classical
  rw [linePointCount_eq_card_filter]
  refine Finset.card_le_card_of_injOn Prod.fst
    (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1) fun p₁ hp₁ p₂ hp₂ h1 ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
  exact Prod.ext h1 (by have heq := hp₁.2.trans hp₂.2.symm; rw [h1] at heq; linear_combination -heq)

/-- Summing `linePointCount (A ×ˢ A) y z` over `z ∈ y • A - A` gives `#A ^ 2`. -/
theorem sum_linePointCount_product [DecidableEq F] (A : Finset F) (y : F) :
    ∑ z ∈ y • A - A, linePointCount (A ×ˢ A) y z = #A ^ 2 := by
  rw [← image_slope_product, sum_image_linePointCount, Finset.card_product, sq]

end AffineLines

/-! ### 3. Bivariate Rédei Polynomial `R(X, Y)`, Quotient `Q(X, Y)`, and Auxiliary `H(X, Y)` -/

section PointSetRedeiPoly

variable {F : Type*} [Field F]

/-- The bivariate Rédei polynomial `R(X, Y) ∈ (Polynomial F)[X]` of a finite planar point set
`U : Finset (F × F)`, defined as `∏ p ∈ U, (X - C (C p.1 * Y - C p.2))`. -/
noncomputable def pointSetRedeiPoly (U : Finset (F × F)) : (Polynomial F)[X] :=
  ∏ p ∈ U, (Polynomial.X - Polynomial.C (Polynomial.C p.1 * Polynomial.X - Polynomial.C p.2))

/-- Definitional unfolding of `FiniteField.pointSetRedeiPoly`. -/
theorem pointSetRedeiPoly_def (U : Finset (F × F)) :
    pointSetRedeiPoly U =
      ∏ p ∈ U, (Polynomial.X - Polynomial.C (Polynomial.C p.1 * Polynomial.X - Polynomial.C p.2)) :=
  rfl

@[simp]
theorem pointSetRedeiPoly_empty : pointSetRedeiPoly (∅ : Finset (F × F)) = 1 :=
  Finset.prod_empty

/-- `pointSetRedeiPoly U` is monic in `X`. -/
theorem monic_pointSetRedeiPoly (U : Finset (F × F)) : (pointSetRedeiPoly U).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

/-- `pointSetRedeiPoly U` has `X`-degree equal to `#U`. -/
theorem natDegree_pointSetRedeiPoly (U : Finset (F × F)) :
    (pointSetRedeiPoly U).natDegree = #U := by
  rw [pointSetRedeiPoly_def,
    Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
  simp_rw [Polynomial.natDegree_X_sub_C]
  simp

/-- Total-degree bound for `pointSetRedeiPoly U`: the `Y`-degree of its `X^i`-coefficient is at most
`#U - i`. -/
theorem natDegree_coeff_pointSetRedeiPoly_le (U : Finset (F × F)) (i : ℕ) :
    ((pointSetRedeiPoly U).coeff i).natDegree ≤ #U - i := by
  classical
  revert i
  induction U using Finset.induction_on with
  | empty =>
    intro i
    by_cases hi : i = 0 <;> simp [hi, Polynomial.coeff_one]
  | insert p S hp ih =>
    intro i
    rw [pointSetRedeiPoly_def, Finset.prod_insert hp, ← pointSetRedeiPoly_def,
      Finset.card_insert_of_notMem hp]
    set P := pointSetRedeiPoly S
    set L : Polynomial F := Polynomial.C p.1 * Polynomial.X - Polynomial.C p.2
    have hLdeg : L.natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp))
    have hcoeff : ((Polynomial.X - Polynomial.C L) * P).coeff i =
        (if i = 0 then 0 else P.coeff (i - 1)) - L * P.coeff i := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases i <;> simp
    rw [hcoeff]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · cases i with
      | zero => simp
      | succ j => simpa using (ih j).trans (by omega)
    · by_cases hPi : P.coeff i = 0
      · simp [hPi]
      · have hi_le : i ≤ #S := by
          have := Polynomial.le_natDegree_of_ne_zero hPi
          rwa [natDegree_pointSetRedeiPoly] at this
        have hmul := Polynomial.natDegree_mul_le (p := L) (q := P.coeff i)
        have h1 := ih i
        omega

@[simp, grind =]
theorem evalY_pointSetRedeiPoly (U : Finset (F × F)) (y : F) :
    evalY y (pointSetRedeiPoly U) =
      ∏ p ∈ U, (Polynomial.X - Polynomial.C (y * p.1 - p.2)) := by
  rw [pointSetRedeiPoly_def, map_prod]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [map_sub, evalY_X, evalY_C, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_C, mul_comm]

/-- Specializing `pointSetRedeiPoly U` at `Y = y` yields a monic polynomial in `F[X]`. -/
theorem monic_evalY_pointSetRedeiPoly (U : Finset (F × F)) (y : F) :
    (evalY y (pointSetRedeiPoly U)).Monic := by
  rw [evalY_pointSetRedeiPoly]
  exact Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

/-- Specializing `pointSetRedeiPoly U` at `Y = y` yields a polynomial of degree `#U`. -/
theorem natDegree_evalY_pointSetRedeiPoly (U : Finset (F × F)) (y : F) :
    (evalY y (pointSetRedeiPoly U)).natDegree = #U := by
  rw [evalY_pointSetRedeiPoly,
    Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
  simp_rw [Polynomial.natDegree_X_sub_C]
  simp

/-- Grouping factors of `evalY y (pointSetRedeiPoly U)` over the image of `p ↦ y * p.1 - p.2`. -/
theorem evalY_pointSetRedeiPoly_eq_prod_image [DecidableEq F] (U : Finset (F × F)) (y : F) :
    evalY y (pointSetRedeiPoly U) =
      ∏ z ∈ U.image (fun p ↦ y * p.1 - p.2),
        (Polynomial.X - Polynomial.C z) ^ linePointCount U y z := by
  rw [evalY_pointSetRedeiPoly]
  have hfiber : ∀ z : F,
      ∏ p ∈ {q ∈ U | y * q.1 - q.2 = z}, (Polynomial.X - Polynomial.C (y * p.1 - p.2)) =
        (Polynomial.X - Polynomial.C z) ^ linePointCount U y z := fun z ↦ by
    rw [linePointCount_eq_card_filter, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  simp_rw [← hfiber]
  rw [← Finset.prod_biUnion]
  · refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun hp ↦ ⟨y * p.1 - p.2, Finset.mem_image.mpr ⟨p, hp, rfl⟩, hp, rfl⟩,
      fun ⟨_, _, hp, _⟩ ↦ hp⟩
  · exact fun z₁ _ z₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
      hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)

/-- For a Cartesian product `A ×ˢ A`, `evalY y (pointSetRedeiPoly (A ×ˢ A))` factors over
`z ∈ y • A - A` as `∏ z ∈ y • A - A, (X - C z) ^ linePointCount (A ×ˢ A) y z`. -/
theorem evalY_pointSetRedeiPoly_product [DecidableEq F] (A : Finset F) (y : F) :
    evalY y (pointSetRedeiPoly (A ×ˢ A)) =
      ∏ z ∈ y • A - A, (Polynomial.X - Polynomial.C z) ^ linePointCount (A ×ˢ A) y z := by
  rw [evalY_pointSetRedeiPoly_eq_prod_image, image_slope_product]

private lemma rootMultiplicity_pow_self {g : Polynomial F} (hg : g ≠ 0) (c : F) (s : ℕ) :
    (g ^ s).rootMultiplicity c = s * g.rootMultiplicity c := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero s hg) hg), ih]; ring

private lemma rootMultiplicity_finset_prod {ι : Type*} (S : Finset ι) (p : ι → Polynomial F)
    (hp : ∀ i ∈ S, p i ≠ 0) (c : F) :
    (∏ i ∈ S, p i).rootMultiplicity c = ∑ i ∈ S, (p i).rootMultiplicity c := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hpS : ∀ i ∈ S, p i ≠ 0 := fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Polynomial.rootMultiplicity_mul
      (mul_ne_zero (hp a (Finset.mem_insert_self a S)) (Finset.prod_ne_zero_iff.mpr hpS)), ih hpS]

/-- The multiplicity of `z : F` as a root of `evalY y (pointSetRedeiPoly U)` equals
`linePointCount U y z`. -/
theorem rootMultiplicity_evalY_pointSetRedeiPoly (U : Finset (F × F)) (y z : F) :
    (evalY y (pointSetRedeiPoly U)).rootMultiplicity z = linePointCount U y z := by
  classical
  rw [evalY_pointSetRedeiPoly_eq_prod_image,
    rootMultiplicity_finset_prod _
      (fun t : F ↦ (Polynomial.X - Polynomial.C t) ^ linePointCount U y t)
      (fun t _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero t)) z]
  by_cases hz : z ∈ U.image (fun p ↦ y * p.1 - p.2)
  · rw [Finset.sum_eq_single z]
    · rw [rootMultiplicity_pow_self (Polynomial.X_sub_C_ne_zero z),
        Polynomial.rootMultiplicity_X_sub_C, ite_eq_left rfl, mul_one]
    · intro t _ htz
      rw [rootMultiplicity_pow_self (Polynomial.X_sub_C_ne_zero t),
        Polynomial.rootMultiplicity_X_sub_C, ite_eq_right htz.symm, mul_zero]
    · exact fun hz' ↦ absurd hz hz'
  · rw [Finset.sum_eq_zero]
    · exact (linePointCount_eq_zero_iff.mpr fun p hp hpeq ↦
        hz (Finset.mem_image.mpr ⟨p, hp, hpeq⟩)).symm
    · intro t ht
      have htz : t ≠ z := fun h ↦ hz (h ▸ ht)
      rw [rootMultiplicity_pow_self (Polynomial.X_sub_C_ne_zero t),
        Polynomial.rootMultiplicity_X_sub_C, ite_eq_right htz.symm, mul_zero]

private lemma natDegree_coeff_divModByMonic_le {R : (Polynomial F)[X]} (hR : R.Monic)
    (hRdeg : ∀ j : ℕ, (R.coeff j).natDegree ≤ R.natDegree - j) (M : ℕ) :
    ∀ (n : ℕ) (A : (Polynomial F)[X]),
      (∀ k : ℕ, n < k → A.coeff k = 0) →
      (∀ k : ℕ, M < k → A.coeff k = 0) →
      (∀ j : ℕ, (A.coeff j).natDegree ≤ M - j) →
      ∀ j : ℕ, ((A %ₘ R).coeff j).natDegree ≤ M - j ∧
        ((A /ₘ R).coeff j).natDegree ≤ M - R.natDegree - j := by
  set d := R.natDegree
  by_cases hd0 : d = 0
  · intro _ A _ _ hAdeg j
    rw [Polynomial.eq_one_of_monic_natDegree_zero hR hd0, Polynomial.modByMonic_one,
      Polynomial.divByMonic_one, hd0, Nat.sub_zero]
    exact ⟨by simp, hAdeg j⟩
  · have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hdeg_lt_of_supp : ∀ {B : (Polynomial F)[X]} {m : ℕ}, m < d →
        (∀ k : ℕ, m < k → B.coeff k = 0) → B.degree < R.degree := fun {B m} hmd hBsupp ↦ by
      by_cases hB0 : B = 0
      · rw [hB0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hR.ne_zero]
        exact WithBot.bot_lt_coe d
      · rw [Polynomial.degree_eq_natDegree hB0, Polynomial.degree_eq_natDegree hR.ne_zero,
          Nat.cast_lt]
        have hle : B.natDegree ≤ m := by
          by_contra hgt
          exact hB0 (Polynomial.leadingCoeff_eq_zero.mp (hBsupp B.natDegree (by omega)))
        omega
    intro n
    induction n with
    | zero =>
      intro A hAsupp _ hAdeg j
      have hlt := hdeg_lt_of_supp hd_pos hAsupp
      rw [(Polynomial.modByMonic_eq_self_iff hR).mpr hlt,
        (Polynomial.divByMonic_eq_zero_iff hR).mpr hlt]
      exact ⟨hAdeg j, by simp⟩
    | succ n ih =>
      intro A hAsupp hAM hAdeg j
      by_cases hnd : n + 1 < d
      · have hlt := hdeg_lt_of_supp hnd hAsupp
        rw [(Polynomial.modByMonic_eq_self_iff hR).mpr hlt,
          (Polynomial.divByMonic_eq_zero_iff hR).mpr hlt]
        exact ⟨hAdeg j, by simp⟩
      · by_cases hAn1 : A.coeff (n + 1) = 0
        · refine ih A (fun k hk ↦ ?_) hAM hAdeg j
          by_cases hk1 : k = n + 1
          · exact hk1 ▸ hAn1
          · exact hAsupp k (by omega)
        · have hnM : n + 1 ≤ M := by
            by_contra hgt; exact hAn1 (hAM (n + 1) (by omega))
          let c : Polynomial F := A.coeff (n + 1)
          let Q₁ : (Polynomial F)[X] := Polynomial.C c * Polynomial.X ^ (n + 1 - d)
          let A' : (Polynomial F)[X] := A - R * Q₁
          have hQR_coeff : ∀ k : ℕ, (R * Q₁).coeff k =
              if n + 1 - d ≤ k then c * R.coeff (k - (n + 1 - d)) else 0 := fun k ↦ by
            rw [show R * Q₁ = Polynomial.C c * (Polynomial.X ^ (n + 1 - d) * R) by
              dsimp only [Q₁]; ring, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
            split_ifs <;> simp
          have hA'_supp : ∀ k : ℕ, n < k → A'.coeff k = 0 := fun k hk ↦ by
            dsimp only [A']; rw [Polynomial.coeff_sub, hQR_coeff]
            by_cases hk1 : k = n + 1
            · subst hk1
              rw [ite_eq_left (by omega), show n + 1 - (n + 1 - d) = d by omega,
                show R.coeff d = R.leadingCoeff from rfl, hR.leadingCoeff, mul_one, sub_self]
            · rw [hAsupp k (by omega), ite_eq_left (by omega),
                Polynomial.coeff_eq_zero_of_natDegree_lt
                  (show R.natDegree < k - (n + 1 - d) by change d < _; omega), mul_zero, sub_zero]
          have hA'_deg : ∀ k : ℕ, (A'.coeff k).natDegree ≤ M - k := fun k ↦ by
            by_cases hkn : n < k
            · rw [hA'_supp k hkn, Polynomial.natDegree_zero]; exact Nat.zero_le _
            · dsimp only [A']; rw [Polynomial.coeff_sub, hQR_coeff]
              refine (Polynomial.natDegree_sub_le _ _).trans (max_le (hAdeg k) ?_)
              split_ifs with hkd
              · refine Polynomial.natDegree_mul_le.trans ?_
                have hcdeg : c.natDegree ≤ M - (n + 1) := hAdeg (n + 1)
                have hrdeg := hRdeg (k - (n + 1 - d))
                omega
              · simp
          have hdivmod := Polynomial.div_modByMonic_unique (f := A) (A' /ₘ R + Q₁) (A' %ₘ R) hR
            ⟨by rw [mul_add, ← add_assoc, Polynomial.modByMonic_add_div]; dsimp only [A']; ring,
              Polynomial.degree_modByMonic_lt A' hR⟩
          obtain ⟨hmod_ih, hdiv_ih⟩ := ih A' hA'_supp (fun k hk ↦ hA'_supp k (by omega)) hA'_deg j
          rw [hdivmod.2, hdivmod.1, Polynomial.coeff_add]
          refine ⟨hmod_ih, (Polynomial.natDegree_add_le _ _).trans (max_le hdiv_ih ?_)⟩
          dsimp only [Q₁]; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          split_ifs with hj
          · subst hj; rw [mul_one]; exact (hAdeg (n + 1)).trans (by omega)
          · simp

end PointSetRedeiPoly

section PointSetRedeiQuotAux

variable {F : Type*} [Field F] [Fintype F]

/-- Over a finite field `F`, `evalY y (pointSetRedeiPoly U)` factors over all `z : F` as
`∏ z : F, (X - C z) ^ linePointCount U y z`. -/
theorem evalY_pointSetRedeiPoly_eq_prod_pow (U : Finset (F × F)) (y : F) :
    evalY y (pointSetRedeiPoly U) =
      ∏ z : F, (Polynomial.X - Polynomial.C z) ^ linePointCount U y z := by
  classical
  rw [evalY_pointSetRedeiPoly_eq_prod_image]
  refine Finset.prod_subset (Finset.subset_univ _) fun z _ hz ↦ ?_
  rw [linePointCount_eq_zero_iff.mpr fun p hp hpeq ↦ hz (Finset.mem_image.mpr ⟨p, hp, hpeq⟩),
    pow_zero]

/-- The bivariate Rédei quotient `Q(X, Y) := (X ^ Fintype.card F) /ₘ pointSetRedeiPoly U`. -/
noncomputable def pointSetRedeiQuot (U : Finset (F × F)) : (Polynomial F)[X] :=
  (Polynomial.X ^ Fintype.card F) /ₘ pointSetRedeiPoly U

/-- Definitional unfolding of `FiniteField.pointSetRedeiQuot`. -/
theorem pointSetRedeiQuot_def (U : Finset (F × F)) :
    pointSetRedeiQuot U = (Polynomial.X ^ Fintype.card F) /ₘ pointSetRedeiPoly U := rfl

/-- The bivariate auxiliary polynomial `H(X, Y) := -((X ^ Fintype.card F) %ₘ pointSetRedeiPoly U)`.
-/
noncomputable def pointSetRedeiAux (U : Finset (F × F)) : (Polynomial F)[X] :=
  -((Polynomial.X ^ Fintype.card F) %ₘ pointSetRedeiPoly U)

/-- Definitional unfolding of `FiniteField.pointSetRedeiAux`. -/
theorem pointSetRedeiAux_def (U : Finset (F × F)) :
    pointSetRedeiAux U = -((Polynomial.X ^ Fintype.card F) %ₘ pointSetRedeiPoly U) := rfl

/-- Fundamental Rédei division identity `R(X, Y) * Q(X, Y) = X ^ Fintype.card F + H(X, Y)`. -/
theorem pointSetRedeiPoly_mul_quot (U : Finset (F × F)) :
    pointSetRedeiPoly U * pointSetRedeiQuot U =
      Polynomial.X ^ Fintype.card F + pointSetRedeiAux U := by
  rw [pointSetRedeiQuot_def, pointSetRedeiAux_def]
  linear_combination Polynomial.modByMonic_add_div (Polynomial.X ^ Fintype.card F)
    (pointSetRedeiPoly U)

@[simp, grind =]
theorem evalY_pointSetRedeiQuot (U : Finset (F × F)) (y : F) :
    evalY y (pointSetRedeiQuot U) =
      (Polynomial.X ^ Fintype.card F) /ₘ evalY y (pointSetRedeiPoly U) := by
  rw [pointSetRedeiQuot_def, evalY_def, Polynomial.coe_mapRingHom,
    Polynomial.map_divByMonic _ (monic_pointSetRedeiPoly U), Polynomial.map_pow, Polynomial.map_X]

@[simp, grind =]
theorem evalY_pointSetRedeiAux (U : Finset (F × F)) (y : F) :
    evalY y (pointSetRedeiAux U) =
      -((Polynomial.X ^ Fintype.card F) %ₘ evalY y (pointSetRedeiPoly U)) := by
  rw [pointSetRedeiAux_def, map_neg, evalY_def, Polynomial.coe_mapRingHom,
    Polynomial.map_modByMonic _ (monic_pointSetRedeiPoly U), Polynomial.map_pow, Polynomial.map_X]

/-- Specialized Rédei identity `R(X, y) * Q(X, y) = X ^ Fintype.card F + H(X, y)`. -/
theorem evalY_pointSetRedeiPoly_mul_quot (U : Finset (F × F)) (y : F) :
    evalY y (pointSetRedeiPoly U) * evalY y (pointSetRedeiQuot U) =
      Polynomial.X ^ Fintype.card F + evalY y (pointSetRedeiAux U) := by
  simpa only [map_mul, map_add, map_pow, evalY_X] using
    congrArg (evalY y) (pointSetRedeiPoly_mul_quot U)

private lemma natDegree_neg_modByMonic_lt {R : Type*} [CommRing R] [Nontrivial R]
    (P : R[X]) {Q : R[X]} (hQ : Q.Monic) (hpos : 0 < Q.natDegree) :
    (-(P %ₘ Q)).natDegree < Q.natDegree := by
  rw [Polynomial.natDegree_neg]
  by_cases h0 : P %ₘ Q = 0
  · rwa [h0, Polynomial.natDegree_zero]
  · have hdeg := Polynomial.degree_modByMonic_lt P hQ
    rwa [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hQ.ne_zero,
      Nat.cast_lt] at hdeg

/-- For a nonempty point set `U`, `pointSetRedeiAux U` has `X`-degree strictly less than `#U`. -/
theorem natDegree_pointSetRedeiAux_lt {U : Finset (F × F)} (hU : U.Nonempty) :
    (pointSetRedeiAux U).natDegree < #U := by
  rw [pointSetRedeiAux_def, ← natDegree_pointSetRedeiPoly U]
  exact natDegree_neg_modByMonic_lt _ (monic_pointSetRedeiPoly U)
    (by rw [natDegree_pointSetRedeiPoly]; exact Finset.card_pos.mpr hU)

/-- For a nonempty point set `U`, `evalY y (pointSetRedeiAux U)` has degree `< #U`. -/
theorem natDegree_evalY_pointSetRedeiAux_lt {U : Finset (F × F)} (hU : U.Nonempty) (y : F) :
    (evalY y (pointSetRedeiAux U)).natDegree < #U := by
  rw [evalY_pointSetRedeiAux, ← natDegree_evalY_pointSetRedeiPoly U y]
  exact natDegree_neg_modByMonic_lt _ (monic_evalY_pointSetRedeiPoly U y)
    (by rw [natDegree_evalY_pointSetRedeiPoly]; exact Finset.card_pos.mpr hU)

/-- `pointSetRedeiQuot U` has `X`-degree `Fintype.card F - #U`. -/
theorem natDegree_pointSetRedeiQuot (U : Finset (F × F)) :
    (pointSetRedeiQuot U).natDegree = Fintype.card F - #U := by
  rw [pointSetRedeiQuot_def, Polynomial.natDegree_divByMonic _ (monic_pointSetRedeiPoly U),
    Polynomial.natDegree_X_pow, natDegree_pointSetRedeiPoly]

/-- `evalY y (pointSetRedeiQuot U)` has degree `Fintype.card F - #U`. -/
theorem natDegree_evalY_pointSetRedeiQuot (U : Finset (F × F)) (y : F) :
    (evalY y (pointSetRedeiQuot U)).natDegree = Fintype.card F - #U := by
  rw [evalY_pointSetRedeiQuot,
    Polynomial.natDegree_divByMonic _ (monic_evalY_pointSetRedeiPoly U y),
    Polynomial.natDegree_X_pow, natDegree_evalY_pointSetRedeiPoly]

/-- When `#U ≤ Fintype.card F`, `evalY y (pointSetRedeiQuot U)` is monic. -/
theorem monic_evalY_pointSetRedeiQuot {U : Finset (F × F)} (hU : #U ≤ Fintype.card F) (y : F) :
    (evalY y (pointSetRedeiQuot U)).Monic := by
  by_cases hne : U.Nonempty
  · have hdegH := (natDegree_evalY_pointSetRedeiAux_lt hne y).trans_le hU
    have hmonRHS : (Polynomial.X ^ Fintype.card F + evalY y (pointSetRedeiAux U)).Monic := by
      rw [Polynomial.Monic.def, Polynomial.leadingCoeff,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hdegH),
        Polynomial.natDegree_X_pow, Polynomial.coeff_add, Polynomial.coeff_X_pow_self,
        Polynomial.coeff_eq_zero_of_natDegree_lt hdegH, add_zero]
    have hlead : (evalY y (pointSetRedeiPoly U) * evalY y (pointSetRedeiQuot U)).leadingCoeff = 1 :=
      by rw [evalY_pointSetRedeiPoly_mul_quot]; exact hmonRHS.leadingCoeff
    rwa [Polynomial.leadingCoeff_mul, (monic_evalY_pointSetRedeiPoly U y).leadingCoeff,
      one_mul] at hlead
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, evalY_pointSetRedeiQuot,
      pointSetRedeiPoly_empty, map_one, Polynomial.divByMonic_one]
    exact Polynomial.monic_X_pow _

private lemma natDegree_coeff_X_pow_divMod (U : Finset (F × F)) (i : ℕ) :
    (((Polynomial.X ^ Fintype.card F) %ₘ pointSetRedeiPoly U).coeff i).natDegree ≤
        Fintype.card F - i ∧
      (((Polynomial.X ^ Fintype.card F) /ₘ pointSetRedeiPoly U).coeff i).natDegree ≤
        Fintype.card F - #U - i := by
  have hsupp : ∀ k : ℕ, Fintype.card F < k →
      (Polynomial.X ^ Fintype.card F : (Polynomial F)[X]).coeff k = 0 :=
    fun k hk ↦ by rw [Polynomial.coeff_X_pow, ite_eq_right (Nat.ne_of_gt hk)]
  have hdeg : ∀ j : ℕ,
      ((Polynomial.X ^ Fintype.card F : (Polynomial F)[X]).coeff j).natDegree ≤
        Fintype.card F - j := fun j ↦ by rw [Polynomial.coeff_X_pow]; split_ifs <;> simp
  have h := natDegree_coeff_divModByMonic_le (monic_pointSetRedeiPoly U)
    (fun j ↦ by rw [natDegree_pointSetRedeiPoly]; exact natDegree_coeff_pointSetRedeiPoly_le U j)
    (Fintype.card F) (Fintype.card F) (Polynomial.X ^ Fintype.card F) hsupp hsupp hdeg i
  rwa [natDegree_pointSetRedeiPoly] at h

/-- Total bivariate degree bound for `pointSetRedeiAux U`: the `Y`-degree of its `X^i`-coefficient
is at most `Fintype.card F - i`. -/
theorem natDegree_coeff_pointSetRedeiAux_le (U : Finset (F × F)) (i : ℕ) :
    ((pointSetRedeiAux U).coeff i).natDegree ≤ Fintype.card F - i := by
  rw [pointSetRedeiAux_def, Polynomial.coeff_neg, Polynomial.natDegree_neg]
  exact (natDegree_coeff_X_pow_divMod U i).1

/-- Total bivariate degree bound for `pointSetRedeiQuot U`: the `Y`-degree of its `X^i`-coefficient
is at most `Fintype.card F - #U - i`. -/
theorem natDegree_coeff_pointSetRedeiQuot_le (U : Finset (F × F)) (i : ℕ) :
    ((pointSetRedeiQuot U).coeff i).natDegree ≤ Fintype.card F - #U - i :=
  (natDegree_coeff_X_pow_divMod U i).2

/-- When `y ∉ pointSetDirections U`, `evalY y (pointSetRedeiPoly U)` divides
`X ^ Fintype.card F - X`. -/
theorem evalY_pointSetRedeiPoly_dvd_X_pow_card_sub_X {U : Finset (F × F)} {y : F}
    (hy : y ∉ pointSetDirections U) :
    evalY y (pointSetRedeiPoly U) ∣ Polynomial.X ^ Fintype.card F - Polynomial.X := by
  have hinj := notMem_pointSetDirections_iff.mp hy
  rw [evalY_pointSetRedeiPoly]
  refine Finset.prod_dvd_of_coprime
    (fun p₁ hp₁ p₂ hp₂ hne ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun heq ↦ hne (hinj hp₁ hp₂ heq))))
    fun p _ ↦ ?_
  rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, FiniteField.pow_card, sub_self]

/-- Non-direction evaluation of `pointSetRedeiAux U`: if `2 ≤ #U` and `y ∉ pointSetDirections U`,
then `evalY y (pointSetRedeiAux U) = -X`. -/
theorem evalY_pointSetRedeiAux_of_notMem_pointSetDirections {U : Finset (F × F)} {y : F}
    (hU : 2 ≤ #U) (hy : y ∉ pointSetDirections U) :
    evalY y (pointSetRedeiAux U) = -Polynomial.X := by
  obtain ⟨Q, hQ⟩ := evalY_pointSetRedeiPoly_dvd_X_pow_card_sub_X hy
  have hdeg : (Polynomial.X : Polynomial F).degree < (evalY y (pointSetRedeiPoly U)).degree := by
    rw [Polynomial.degree_X,
      Polynomial.degree_eq_natDegree (monic_evalY_pointSetRedeiPoly U y).ne_zero,
      natDegree_evalY_pointSetRedeiPoly]
    exact_mod_cast (by omega : 1 < #U)
  have hmod := (Polynomial.div_modByMonic_unique (f := Polynomial.X ^ Fintype.card F) Q Polynomial.X
    (monic_evalY_pointSetRedeiPoly U y) ⟨by linear_combination -hQ, hdeg⟩).2
  rw [evalY_pointSetRedeiAux, hmod]

end PointSetRedeiQuotAux

/-! ### 4. Geometric and Algebraic Multiplicity Parameters (`s(y)`, `s`, `t(y)`, `t`) -/

section GeomMultiplicity

variable {F : Type*} [Field F]

/-- Geometric multiplicity `s(y)` of a slope `y : F` with respect to `U : Finset (F × F)`: for
nonempty `U`, the greatest power of `ringChar F` dividing `linePointCount U y z` for every `z : F`,
and `1` when `U = ∅`. -/
noncomputable def geomMultiplicity (U : Finset (F × F)) (y : F) : ℕ :=
  if U.Nonempty then ringChar F ^ sSup {k : ℕ | ∀ z : F, ringChar F ^ k ∣ linePointCount U y z}
  else 1

/-- Definitional unfolding of `FiniteField.geomMultiplicity`. -/
theorem geomMultiplicity_def (U : Finset (F × F)) (y : F) :
    geomMultiplicity U y =
      if U.Nonempty then ringChar F ^ sSup {k : ℕ | ∀ z : F, ringChar F ^ k ∣ linePointCount U y z}
      else 1 :=
  rfl

/-- Minimum geometric multiplicity `s := min_{y ∈ D} s(y)` over determined directions, defaulting to
`1` when `pointSetDirections U` is empty. -/
noncomputable def minGeomMultiplicity (U : Finset (F × F)) : ℕ :=
  if hD : (pointSetDirections U).Nonempty then
    (pointSetDirections U).inf' hD (geomMultiplicity U)
  else 1

/-- Definitional unfolding of `FiniteField.minGeomMultiplicity`. -/
theorem minGeomMultiplicity_def (U : Finset (F × F)) :
    minGeomMultiplicity U =
      if hD : (pointSetDirections U).Nonempty then
        (pointSetDirections U).inf' hD (geomMultiplicity U)
      else 1 :=
  rfl

private lemma geomMultiplicity_exp_mem_and_succ_notMem {U : Finset (F × F)} (hU : U.Nonempty)
    (y : F) :
    let S := {k : ℕ | ∀ z : F, ringChar F ^ k ∣ linePointCount U y z}
    sSup S ∈ S ∧ sSup S + 1 ∉ S := by
  intro S
  have h0 : 0 ∈ S := fun z ↦ by simp
  obtain ⟨p₀, hp₀⟩ := hU
  have hpos₀ : 0 < linePointCount U y (y * p₀.1 - p₀.2) :=
    linePointCount_pos_iff.mpr ⟨p₀, hp₀, rfl⟩
  have hbdd : BddAbove S := ⟨#U, fun k hk ↦ by
    have hdvd := hk (y * p₀.1 - p₀.2)
    rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | hp0
    · have hle1 : k < ringChar F ^ k := Nat.lt_pow_self hp.one_lt
      have hle2 := Nat.le_of_dvd hpos₀ hdvd
      have hle3 := linePointCount_le_card U y (y * p₀.1 - p₀.2)
      omega
    · by_cases hk0 : k = 0
      · omega
      · rw [hp0, zero_pow hk0, zero_dvd_iff] at hdvd; omega⟩
  exact ⟨Nat.sSup_mem ⟨0, h0⟩ hbdd, fun hsucc ↦ absurd (le_csSup hbdd hsucc) (by omega)⟩

/-- `geomMultiplicity U y` is always a power of `ringChar F`. -/
theorem exists_geomMultiplicity_eq_pow (U : Finset (F × F)) (y : F) :
    ∃ e : ℕ, geomMultiplicity U y = ringChar F ^ e := by
  rw [geomMultiplicity_def]; split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨0, (pow_zero _).symm⟩

/-- `geomMultiplicity U y` divides `linePointCount U y z` for every `z : F`. -/
theorem geomMultiplicity_dvd_linePointCount (U : Finset (F × F)) (y z : F) :
    geomMultiplicity U y ∣ linePointCount U y z := by
  rw [geomMultiplicity_def]; split_ifs with hU
  · exact (geomMultiplicity_exp_mem_and_succ_notMem hU y).1 z
  · exact one_dvd _

/-- `geomMultiplicity U y` is bounded below by `1`. -/
theorem one_le_geomMultiplicity (U : Finset (F × F)) (y : F) : 1 ≤ geomMultiplicity U y := by
  by_cases hU : U.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hU
    exact Nat.pos_of_dvd_of_pos (geomMultiplicity_dvd_linePointCount U y _)
      (linePointCount_pos_iff.mpr ⟨p₀, hp₀, rfl⟩)
  · simp [geomMultiplicity_def, hU]

/-- `geomMultiplicity U y` is strictly positive. -/
theorem geomMultiplicity_pos (U : Finset (F × F)) (y : F) : 0 < geomMultiplicity U y :=
  one_le_geomMultiplicity U y

/-- For nonempty `U`, `geomMultiplicity U y ≤ #U`. -/
theorem geomMultiplicity_le_card {U : Finset (F × F)} (hU : U.Nonempty) (y : F) :
    geomMultiplicity U y ≤ #U := by
  obtain ⟨p₀, hp₀⟩ := hU
  exact (Nat.le_of_dvd (linePointCount_pos_iff.mpr ⟨p₀, hp₀, rfl⟩)
    (geomMultiplicity_dvd_linePointCount U y _)).trans (linePointCount_le_card U y _)

/-- Maximality of `geomMultiplicity U y`: for nonempty `U`, `ringChar F * geomMultiplicity U y`
fails to divide `linePointCount U y z` for at least one `z : F`. -/
theorem exists_not_mul_geomMultiplicity_dvd_linePointCount {U : Finset (F × F)} (hU : U.Nonempty)
    (y : F) : ∃ z : F, ¬ (ringChar F * geomMultiplicity U y ∣ linePointCount U y z) := by
  have hnot := (geomMultiplicity_exp_mem_and_succ_notMem hU y).2
  change ¬ ∀ z : F, ringChar F ^ (_ + 1) ∣ linePointCount U y z at hnot
  push Not at hnot
  obtain ⟨z, hz⟩ := hnot
  exact ⟨z, by rwa [geomMultiplicity_def, ite_eq_left hU, ← pow_succ']⟩

/-- For `y ∈ pointSetDirections U`, `minGeomMultiplicity U ≤ geomMultiplicity U y`. -/
theorem minGeomMultiplicity_le_geomMultiplicity {U : Finset (F × F)} {y : F}
    (hy : y ∈ pointSetDirections U) : minGeomMultiplicity U ≤ geomMultiplicity U y := by
  rw [minGeomMultiplicity_def, dite_eq_left ⟨y, hy⟩]
  exact Finset.inf'_le _ hy

/-- When `pointSetDirections U` is nonempty, `minGeomMultiplicity U` is attained on `D`. -/
theorem exists_mem_pointSetDirections_geomMultiplicity_eq {U : Finset (F × F)}
    (hD : (pointSetDirections U).Nonempty) :
    ∃ y ∈ pointSetDirections U, geomMultiplicity U y = minGeomMultiplicity U := by
  rw [minGeomMultiplicity_def, dite_eq_left hD]
  obtain ⟨y, hy, heq⟩ := Finset.exists_mem_eq_inf' hD (geomMultiplicity U)
  exact ⟨y, hy, heq.symm⟩

/-- `minGeomMultiplicity U` is always a power of `ringChar F`. -/
theorem exists_minGeomMultiplicity_eq_pow (U : Finset (F × F)) :
    ∃ e : ℕ, minGeomMultiplicity U = ringChar F ^ e := by
  by_cases hD : (pointSetDirections U).Nonempty
  · obtain ⟨y, _, hy⟩ := exists_mem_pointSetDirections_geomMultiplicity_eq hD
    exact hy ▸ exists_geomMultiplicity_eq_pow U y
  · rw [minGeomMultiplicity_def, dite_eq_right hD]; exact ⟨0, (pow_zero _).symm⟩

/-- `minGeomMultiplicity U` is bounded below by `1`. -/
theorem one_le_minGeomMultiplicity (U : Finset (F × F)) : 1 ≤ minGeomMultiplicity U := by
  by_cases hD : (pointSetDirections U).Nonempty
  · obtain ⟨y, _, hy⟩ := exists_mem_pointSetDirections_geomMultiplicity_eq hD
    exact hy ▸ one_le_geomMultiplicity U y
  · simp [minGeomMultiplicity_def, hD]

end GeomMultiplicity

section GeomMultiplicityFinite

variable {F : Type*} [Field F] [Finite F]

private lemma mem_expand_pow_iff_exists_pow (e : ℕ) (g : Polynomial F) :
    g ∈ (Polynomial.expand F (ringChar F ^ e)).range ↔
      ∃ f : Polynomial F, g = f ^ ringChar F ^ e := by
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  rw [AlgHom.mem_range, exists_pow_iff_forall_hasseDeriv_eq_zero e g,
    forall_hasseDeriv_eq_zero_iff_exists_expand hp e g]
  exact ⟨fun ⟨h, hh⟩ ↦ ⟨h, hh.symm⟩, fun ⟨h, hh⟩ ↦ ⟨h, hh.symm⟩⟩

/-- For `y ∈ pointSetDirections U`, `evalY y (pointSetRedeiPoly U)` lies in
`(expand F (geomMultiplicity U y)).range \ (expand F (ringChar F * geomMultiplicity U y)).range`. -/
theorem evalY_pointSetRedeiPoly_mem_expand_sdiff {U : Finset (F × F)} {y : F}
    (hy : y ∈ pointSetDirections U) :
    evalY y (pointSetRedeiPoly U) ∈
      ((Polynomial.expand F (geomMultiplicity U y)).range : Set (Polynomial F)) \
        ((Polynomial.expand F (ringChar F * geomMultiplicity U y)).range : Set (Polynomial F)) := by
  let _ := Fintype.ofFinite F
  have hU : U.Nonempty := nonempty_of_mem_pointSetDirections hy
  set e := sSup {k : ℕ | ∀ z : F, ringChar F ^ k ∣ linePointCount U y z}
  have hgeom : geomMultiplicity U y = ringChar F ^ e := by rw [geomMultiplicity_def, ite_eq_left hU]
  rw [Set.mem_sdiff, SetLike.mem_coe, SetLike.mem_coe, hgeom, ← pow_succ']
  constructor
  · rw [mem_expand_pow_iff_exists_pow]
    choose m hm using fun z : F ↦ hgeom ▸ geomMultiplicity_dvd_linePointCount U y z
    refine ⟨∏ z : F, (Polynomial.X - Polynomial.C z) ^ m z, ?_⟩
    rw [evalY_pointSetRedeiPoly_eq_prod_pow, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun z _ ↦ by rw [← pow_mul, mul_comm, ← hm z]
  · intro hmem
    obtain ⟨g, hg⟩ := (mem_expand_pow_iff_exists_pow (e + 1) _).mp hmem
    have hg0 : g ≠ 0 := by
      rintro rfl
      have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
      rw [zero_pow (pow_ne_zero _ hp.ne_zero)] at hg
      exact (monic_evalY_pointSetRedeiPoly U y).ne_zero hg
    obtain ⟨z, hz⟩ := exists_not_mul_geomMultiplicity_dvd_linePointCount hU y
    exact hz (by
      rw [hgeom, ← pow_succ', ← rootMultiplicity_evalY_pointSetRedeiPoly, hg,
        rootMultiplicity_pow_self hg0]
      exact dvd_mul_right _ _)

end GeomMultiplicityFinite

section AlgMultiplicity

variable {F : Type*} [Field F] [Fintype F]

/-- Algebraic multiplicity `t(y)` of a slope `y : F` with respect to `U : Finset (F × F)` over a
finite field `F`: equal to `Fintype.card F` when `H(X, y) := evalY y (pointSetRedeiAux U)` is
constant (`natDegree = 0`), and otherwise the largest power `p ^ k` (`p = ringChar F`) for which
`H(X, y)` lies in `(Polynomial.expand F (p ^ k)).range`. -/
noncomputable def algMultiplicity (U : Finset (F × F)) (y : F) : ℕ :=
  let Hy := evalY y (pointSetRedeiAux U)
  if Hy.natDegree = 0 then Fintype.card F
  else ringChar F ^ sSup {k : ℕ | Hy ∈ (Polynomial.expand F (ringChar F ^ k)).range}

/-- Definitional unfolding of `FiniteField.algMultiplicity`. -/
theorem algMultiplicity_def (U : Finset (F × F)) (y : F) :
    algMultiplicity U y =
      let Hy := evalY y (pointSetRedeiAux U)
      if Hy.natDegree = 0 then Fintype.card F
      else ringChar F ^ sSup {k : ℕ | Hy ∈ (Polynomial.expand F (ringChar F ^ k)).range} :=
  rfl

/-- Minimum algebraic multiplicity `t := min_{y ∈ D} t(y)` over determined directions, defaulting to
`Fintype.card F` when `pointSetDirections U` is empty. -/
noncomputable def minAlgMultiplicity (U : Finset (F × F)) : ℕ :=
  if hD : (pointSetDirections U).Nonempty then
    (pointSetDirections U).inf' hD (algMultiplicity U)
  else Fintype.card F

/-- Definitional unfolding of `FiniteField.minAlgMultiplicity`. -/
theorem minAlgMultiplicity_def (U : Finset (F × F)) :
    minAlgMultiplicity U =
      if hD : (pointSetDirections U).Nonempty then
        (pointSetDirections U).inf' hD (algMultiplicity U)
      else Fintype.card F :=
  rfl

private lemma X_sub_C_pow_card (z : F) :
    (Polynomial.X - Polynomial.C z : Polynomial F) ^ Fintype.card F =
      Polynomial.X ^ Fintype.card F - Polynomial.C z := by
  obtain ⟨h, hp, hcard⟩ := FiniteField.card F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp⟩
  calc (Polynomial.X - Polynomial.C z : Polynomial F) ^ Fintype.card F
      = (Polynomial.X - Polynomial.C z) ^ (ringChar F ^ (h : ℕ)) := by rw [hcard]
    _ = Polynomial.X ^ (ringChar F ^ (h : ℕ)) - (Polynomial.C z) ^ (ringChar F ^ (h : ℕ)) :=
        sub_pow_char_pow _ _ _
    _ = Polynomial.X ^ Fintype.card F - Polynomial.C (z ^ Fintype.card F) := by
        rw [← hcard, Polynomial.C_pow]
    _ = Polynomial.X ^ Fintype.card F - Polynomial.C z := by rw [FiniteField.pow_card]

/-- Collinearity characterization: for `y ∈ pointSetDirections U`, `pointSetDirections U = {y}` if
and only if `evalY y (pointSetRedeiAux U)` has degree `0` (is constant). -/
theorem pointSetDirections_eq_singleton_iff_natDegree_eq_zero {U : Finset (F × F)} {y : F}
    (hy : y ∈ pointSetDirections U) :
    pointSetDirections U = {y} ↔ (evalY y (pointSetRedeiAux U)).natDegree = 0 := by
  constructor
  · intro hD
    obtain ⟨p₁, hp₁, p₂, hp₂, hne12, hy12⟩ := mem_pointSetDirections_iff.mp hy
    set z := y * p₁.1 - p₁.2
    have hp2z : y * p₂.1 - p₂.2 = z := by
      rw [div_eq_iff (sub_ne_zero.mpr hne12)] at hy12
      dsimp only [z]; linear_combination hy12
    have hall : ∀ p ∈ U, y * p.1 - p.2 = z := fun p hp ↦ by
      by_cases h1 : p.1 ≠ p₁.1
      · have hmem : (p.2 - p₁.2) / (p.1 - p₁.1) ∈ pointSetDirections U :=
          mem_pointSetDirections_iff.mpr ⟨p, hp, p₁, hp₁, h1, rfl⟩
        rw [hD, Finset.mem_singleton, div_eq_iff (sub_ne_zero.mpr h1)] at hmem
        dsimp only [z]; linear_combination -hmem
      · push Not at h1
        have h2 : p.1 ≠ p₂.1 := h1 ▸ hne12
        have hmem : (p.2 - p₂.2) / (p.1 - p₂.1) ∈ pointSetDirections U :=
          mem_pointSetDirections_iff.mpr ⟨p, hp, p₂, hp₂, h2, rfl⟩
        rw [hD, Finset.mem_singleton, div_eq_iff (sub_ne_zero.mpr h2)] at hmem
        linear_combination -hmem + hp2z
    have hUle : #U ≤ Fintype.card F := by
      have hinj : Set.InjOn Prod.fst (U : Set (F × F)) := fun q₁ hq₁ q₂ hq₂ hfst ↦
        Prod.ext hfst (by
          have heq := (hall q₁ hq₁).trans (hall q₂ hq₂).symm
          rw [hfst] at heq; linear_combination -heq)
      exact (Finset.card_le_card_of_injOn Prod.fst (fun _ _ ↦ Finset.mem_univ _) hinj).trans_eq
        Finset.card_univ
    have hR : evalY y (pointSetRedeiPoly U) = (Polynomial.X - Polynomial.C z) ^ #U := by
      rw [evalY_pointSetRedeiPoly, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun p hp ↦ by rw [hall p hp]
    have hpow : (Polynomial.X - Polynomial.C z : Polynomial F) ^ #U *
        (Polynomial.X - Polynomial.C z) ^ (Fintype.card F - #U) =
        Polynomial.X ^ Fintype.card F - Polynomial.C z := by
      rw [← pow_add, Nat.add_sub_of_le hUle, X_sub_C_pow_card]
    have hdeg : (Polynomial.C z : Polynomial F).degree < (evalY y (pointSetRedeiPoly U)).degree :=
      calc (Polynomial.C z : Polynomial F).degree ≤ 0 := Polynomial.degree_C_le
        _ < (#U : WithBot ℕ) := by exact_mod_cast Finset.card_pos.mpr ⟨p₁, hp₁⟩
        _ = (evalY y (pointSetRedeiPoly U)).degree := by
          rw [Polynomial.degree_eq_natDegree (monic_evalY_pointSetRedeiPoly U y).ne_zero,
            natDegree_evalY_pointSetRedeiPoly]
    have hmod := (Polynomial.div_modByMonic_unique (f := Polynomial.X ^ Fintype.card F)
      ((Polynomial.X - Polynomial.C z) ^ (Fintype.card F - #U)) (Polynomial.C z)
      (monic_evalY_pointSetRedeiPoly U y) ⟨by rw [hR]; linear_combination hpow, hdeg⟩).2
    rw [evalY_pointSetRedeiAux, hmod, ← map_neg, Polynomial.natDegree_C]
  · intro hdeg0
    obtain ⟨a, ha⟩ : ∃ a : F, evalY y (pointSetRedeiAux U) = Polynomial.C a :=
      ⟨_, Polynomial.eq_C_of_natDegree_eq_zero hdeg0⟩
    have hprod : evalY y (pointSetRedeiPoly U) * evalY y (pointSetRedeiQuot U) =
        (Polynomial.X - Polynomial.C (-a)) ^ Fintype.card F := by
      rw [evalY_pointSetRedeiPoly_mul_quot, ha, X_sub_C_pow_card, map_neg, sub_neg_eq_add]
    have hall : ∀ p ∈ U, y * p.1 - p.2 = -a := fun p hp ↦ by
      have hev := congrArg (Polynomial.eval (y * p.1 - p.2)) hprod
      rw [Polynomial.eval_mul, evalY_pointSetRedeiPoly, Polynomial.eval_prod,
        Finset.prod_eq_zero hp (by simp), zero_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, eq_comm, pow_eq_zero_iff Fintype.card_ne_zero,
        sub_eq_zero] at hev
      exact hev
    refine Finset.Subset.antisymm (fun y' hy' ↦ ?_) (Finset.singleton_subset_iff.mpr hy)
    obtain ⟨p₁, hp₁, p₂, hp₂, hne12, rfl⟩ := mem_pointSetDirections_iff.mp hy'
    rw [Finset.mem_singleton, div_eq_iff (sub_ne_zero.mpr hne12)]
    linear_combination (hall p₂ hp₂) - (hall p₁ hp₁)

/-- Constant-polynomial form of the collinearity characterization for `pointSetDirections U = {y}`.
-/
theorem pointSetDirections_eq_singleton_iff_exists_eq_C {U : Finset (F × F)} {y : F}
    (hy : y ∈ pointSetDirections U) :
    pointSetDirections U = {y} ↔ ∃ a : F, evalY y (pointSetRedeiAux U) = Polynomial.C a := by
  rw [pointSetDirections_eq_singleton_iff_natDegree_eq_zero hy]
  exact ⟨fun h ↦ ⟨_, Polynomial.eq_C_of_natDegree_eq_zero h⟩,
    fun ⟨a, ha⟩ ↦ by rw [ha, Polynomial.natDegree_C]⟩

/-- When `pointSetDirections U = {y}`, `algMultiplicity U y = Fintype.card F`. -/
theorem algMultiplicity_eq_card_of_pointSetDirections_eq_singleton {U : Finset (F × F)} {y : F}
    (hD : pointSetDirections U = {y}) :
    algMultiplicity U y = Fintype.card F := by
  have hy : y ∈ pointSetDirections U := by simp [hD]
  have h0 := (pointSetDirections_eq_singleton_iff_natDegree_eq_zero hy).mp hD
  rw [algMultiplicity_def]; dsimp only; rw [ite_eq_left h0]

/-- When `2 ≤ #(pointSetDirections U)` and `y ∈ pointSetDirections U`,
`evalY y (pointSetRedeiAux U)` is neither constant nor linear: its `X`-degree is at least `2`. -/
theorem two_le_natDegree_evalY_pointSetRedeiAux {U : Finset (F × F)} {y : F}
    (hD : 2 ≤ #(pointSetDirections U)) (hy : y ∈ pointSetDirections U) :
    2 ≤ (evalY y (pointSetRedeiAux U)).natDegree := by
  set Hy := evalY y (pointSetRedeiAux U)
  have hne0 : Hy.natDegree ≠ 0 := fun h0 ↦ by
    have hsing := (pointSetDirections_eq_singleton_iff_natDegree_eq_zero hy).mpr h0
    rw [hsing, Finset.card_singleton] at hD; omega
  have hne1 : Hy.natDegree ≠ 1 := by
    intro h1
    have hlin : Hy = Polynomial.C (Hy.coeff 1) * Polynomial.X + Polynomial.C (Hy.coeff 0) :=
      Polynomial.eq_X_add_C_of_natDegree_le_one h1.le
    have hc1 : Hy.coeff 1 ≠ 0 := by
      rw [← h1]
      exact Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ by rw [h0] at h1; simp at h1
    obtain ⟨z, hz⟩ := mem_pointSetDirections_iff_exists_two_le_linePointCount.mp hy
    rw [← rootMultiplicity_evalY_pointSetRedeiPoly] at hz
    have hdvdP : (Polynomial.X - Polynomial.C z) ^ 2 ∣ Polynomial.X ^ Fintype.card F + Hy := by
      rw [← evalY_pointSetRedeiPoly_mul_quot]
      exact dvd_mul_of_dvd_left
        (dvd_trans (pow_dvd_pow _ hz) (Polynomial.pow_rootMultiplicity_dvd _ z)) _
    obtain ⟨K, hK⟩ := hdvdP
    have hderP : Polynomial.derivative (Polynomial.X ^ Fintype.card F + Hy) =
        Polynomial.C (Hy.coeff 1) := by
      have hcard0 : (Fintype.card F : F) = 0 := FiniteField.cast_card_eq_zero F
      rw [map_add, Polynomial.derivative_X_pow, hcard0, map_zero, zero_mul, zero_add]
      nth_rw 1 [hlin]
      rw [map_add, Polynomial.derivative_C_mul_X, Polynomial.derivative_C, add_zero]
    have hderRHS : Polynomial.derivative ((Polynomial.X - Polynomial.C z) ^ 2 * K) =
        (Polynomial.X - Polynomial.C z) *
          (K + (Polynomial.X - Polynomial.C z) * Polynomial.derivative K + K) := by
      rw [sq, mul_assoc, Polynomial.derivative_mul, Polynomial.derivative_mul,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
        one_mul]
      ring
    have heval :=
      congrArg (Polynomial.eval z) (hderP.symm.trans (congrArg Polynomial.derivative hK))
    rw [hderRHS, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_mul] at heval
    exact hc1 heval
  omega

private lemma algMultiplicity_exp_props {U : Finset (F × F)} {y : F}
    (hdeg : (evalY y (pointSetRedeiAux U)).natDegree ≠ 0) :
    let Hy := evalY y (pointSetRedeiAux U)
    let S := {k : ℕ | Hy ∈ (Polynomial.expand F (ringChar F ^ k)).range}
    BddAbove S ∧ sSup S ∈ S ∧ sSup S + 1 ∉ S ∧ ringChar F ^ sSup S ∣ Hy.natDegree := by
  intro Hy S
  change Hy.natDegree ≠ 0 at hdeg
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have h0 : 0 ∈ S := ⟨Hy, by simp⟩
  have hdvd_of_mem : ∀ k ∈ S, ringChar F ^ k ∣ Hy.natDegree := by
    rintro k ⟨g, hg⟩
    change Polynomial.expand F (ringChar F ^ k) g = Hy at hg
    rw [← hg, Polynomial.natDegree_expand, mul_comm]
    exact dvd_mul_right _ _
  have hbdd : BddAbove S := ⟨Hy.natDegree, fun k hk ↦ by
    have hlt1 : k < ringChar F ^ k := Nat.lt_pow_self hp.one_lt
    have hle2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hdeg) (hdvd_of_mem k hk)
    omega⟩
  have hmem := Nat.sSup_mem ⟨0, h0⟩ hbdd
  exact ⟨hbdd, hmem, fun hsucc ↦ absurd (le_csSup hbdd hsucc) (by omega), hdvd_of_mem _ hmem⟩

/-- `algMultiplicity U y` is always a power of `ringChar F`. -/
theorem exists_algMultiplicity_eq_pow (U : Finset (F × F)) (y : F) :
    ∃ e : ℕ, algMultiplicity U y = ringChar F ^ e := by
  rw [algMultiplicity_def]; dsimp only
  split_ifs
  · obtain ⟨h, _, hcard⟩ := FiniteField.card F (ringChar F)
    exact ⟨h, hcard⟩
  · exact ⟨_, rfl⟩

/-- `algMultiplicity U y` is bounded below by `1`. -/
theorem one_le_algMultiplicity (U : Finset (F × F)) (y : F) :
    1 ≤ algMultiplicity U y := by
  obtain ⟨e, he⟩ := exists_algMultiplicity_eq_pow U y
  rw [he]
  exact pow_pos (CharP.char_is_prime F (ringChar F)).pos e

/-- When `2 ≤ #(pointSetDirections U)` and `y ∈ pointSetDirections U`, `algMultiplicity U y`
divides `(evalY y (pointSetRedeiAux U)).natDegree`. -/
theorem algMultiplicity_dvd_natDegree {U : Finset (F × F)} {y : F}
    (hD : 2 ≤ #(pointSetDirections U)) (hy : y ∈ pointSetDirections U) :
    algMultiplicity U y ∣ (evalY y (pointSetRedeiAux U)).natDegree := by
  have hdeg2 := two_le_natDegree_evalY_pointSetRedeiAux hD hy
  have hne0 : (evalY y (pointSetRedeiAux U)).natDegree ≠ 0 := by omega
  rw [algMultiplicity_def]; dsimp only; rw [ite_eq_right hne0]
  exact (algMultiplicity_exp_props hne0).2.2.2

/-- When `2 ≤ #(pointSetDirections U)` and `y ∈ pointSetDirections U`,
`algMultiplicity U y < #U`. -/
theorem algMultiplicity_lt_card_pointSet {U : Finset (F × F)} {y : F}
    (hD : 2 ≤ #(pointSetDirections U)) (hy : y ∈ pointSetDirections U) :
    algMultiplicity U y < #U := by
  have hdeg2 := two_le_natDegree_evalY_pointSetRedeiAux hD hy
  exact (Nat.le_of_dvd (by omega) (algMultiplicity_dvd_natDegree hD hy)).trans_lt
    (natDegree_evalY_pointSetRedeiAux_lt (nonempty_of_mem_pointSetDirections hy) y)

/-- When `#U ≤ Fintype.card F`, `2 ≤ #(pointSetDirections U)`, and `y ∈ pointSetDirections U`,
`algMultiplicity U y < Fintype.card F`. -/
theorem algMultiplicity_lt_card {U : Finset (F × F)} {y : F} (hUq : #U ≤ Fintype.card F)
    (hD : 2 ≤ #(pointSetDirections U)) (hy : y ∈ pointSetDirections U) :
    algMultiplicity U y < Fintype.card F :=
  (algMultiplicity_lt_card_pointSet hD hy).trans_le hUq

/-- Maximality characterization of `algMultiplicity U y` via `Polynomial.expand`: for
`2 ≤ #(pointSetDirections U)` and `y ∈ pointSetDirections U`, `evalY y (pointSetRedeiAux U)` lies in
`(expand F (algMultiplicity U y)).range \ (expand F (ringChar F * algMultiplicity U y)).range`. -/
theorem evalY_pointSetRedeiAux_mem_expand_sdiff {U : Finset (F × F)} {y : F}
    (hD : 2 ≤ #(pointSetDirections U)) (hy : y ∈ pointSetDirections U) :
    evalY y (pointSetRedeiAux U) ∈
      ((Polynomial.expand F (algMultiplicity U y)).range : Set (Polynomial F)) \
        ((Polynomial.expand F (ringChar F * algMultiplicity U y)).range : Set (Polynomial F)) := by
  have hdeg2 := two_le_natDegree_evalY_pointSetRedeiAux hD hy
  have hne0 : (evalY y (pointSetRedeiAux U)).natDegree ≠ 0 := by omega
  obtain ⟨_, hmem, hnot, _⟩ := algMultiplicity_exp_props hne0
  rw [Set.mem_sdiff, SetLike.mem_coe, SetLike.mem_coe, algMultiplicity_def]
  dsimp only
  rw [ite_eq_right hne0, ← pow_succ']
  exact ⟨hmem, hnot⟩

/-- Power-root characterization of `algMultiplicity U y`: for `2 ≤ #(pointSetDirections U)` and
`y ∈ pointSetDirections U`, there exists `f ∉ (Polynomial.expand F (ringChar F)).range` such that
`evalY y (pointSetRedeiAux U) = f ^ algMultiplicity U y`. -/
theorem exists_notMem_expand_pow_algMultiplicity {U : Finset (F × F)} {y : F}
    (hD : 2 ≤ #(pointSetDirections U)) (hy : y ∈ pointSetDirections U) :
    ∃ f : Polynomial F, f ∉ (Polynomial.expand F (ringChar F)).range ∧
      evalY y (pointSetRedeiAux U) = f ^ algMultiplicity U y := by
  have hdeg2 := two_le_natDegree_evalY_pointSetRedeiAux hD hy
  have hne0 : (evalY y (pointSetRedeiAux U)).natDegree ≠ 0 := by omega
  obtain ⟨_, hmem, hnot, _⟩ := algMultiplicity_exp_props hne0
  set e := sSup {k : ℕ | evalY y (pointSetRedeiAux U) ∈
    (Polynomial.expand F (ringChar F ^ k)).range}
  obtain ⟨f, hf⟩ := (mem_expand_pow_iff_exists_pow e _).mp hmem
  refine ⟨f, fun hf_exp ↦ hnot ?_, ?_⟩
  · have hf_exp1 : f ∈ (Polynomial.expand F (ringChar F ^ 1)).range := by simpa using hf_exp
    obtain ⟨f₁, rfl⟩ := (mem_expand_pow_iff_exists_pow 1 f).mp hf_exp1
    exact (mem_expand_pow_iff_exists_pow (e + 1) _).mpr
      ⟨f₁, by rw [hf, ← pow_mul, ← pow_add, add_comm]⟩
  · rw [algMultiplicity_def]; dsimp only; rwa [ite_eq_right hne0]

/-- For `y ∈ pointSetDirections U`, `minAlgMultiplicity U ≤ algMultiplicity U y`. -/
theorem minAlgMultiplicity_le_algMultiplicity {U : Finset (F × F)} {y : F}
    (hy : y ∈ pointSetDirections U) : minAlgMultiplicity U ≤ algMultiplicity U y := by
  rw [minAlgMultiplicity_def, dite_eq_left ⟨y, hy⟩]
  exact Finset.inf'_le _ hy

/-- When `pointSetDirections U` is nonempty, `minAlgMultiplicity U` is attained on `D`. -/
theorem exists_mem_pointSetDirections_algMultiplicity_eq {U : Finset (F × F)}
    (hD : (pointSetDirections U).Nonempty) :
    ∃ y ∈ pointSetDirections U, algMultiplicity U y = minAlgMultiplicity U := by
  rw [minAlgMultiplicity_def, dite_eq_left hD]
  obtain ⟨y, hy, heq⟩ := Finset.exists_mem_eq_inf' hD (algMultiplicity U)
  exact ⟨y, hy, heq.symm⟩

/-- `minAlgMultiplicity U` is bounded below by `1`. -/
theorem one_le_minAlgMultiplicity (U : Finset (F × F)) : 1 ≤ minAlgMultiplicity U := by
  by_cases hD : (pointSetDirections U).Nonempty
  · obtain ⟨y, _, hy⟩ := exists_mem_pointSetDirections_algMultiplicity_eq hD
    exact hy ▸ one_le_algMultiplicity U y
  · rw [minAlgMultiplicity_def, dite_eq_right hD]; exact Fintype.card_pos

/-- When `#U ≤ Fintype.card F` and `2 ≤ #(pointSetDirections U)`,
`minAlgMultiplicity U < Fintype.card F`. -/
theorem minAlgMultiplicity_lt_card {U : Finset (F × F)} (hUq : #U ≤ Fintype.card F)
    (hD : 2 ≤ #(pointSetDirections U)) : minAlgMultiplicity U < Fintype.card F := by
  obtain ⟨y, hy⟩ : (pointSetDirections U).Nonempty := Finset.card_pos.mp (by omega)
  exact (minAlgMultiplicity_le_algMultiplicity hy).trans_lt (algMultiplicity_lt_card hUq hD hy)

/-! ### 5. Expansion Properties of `H(X, y)` and `Q(X, y)` and `s(y) ≤ t(y)` -/

private lemma evalY_quot_and_aux_mem_expand_geomMultiplicity {U : Finset (F × F)} {y : F}
    (hUq : #U ≤ Fintype.card F) (hy : y ∈ pointSetDirections U) :
    evalY y (pointSetRedeiQuot U) ∈ (Polynomial.expand F (geomMultiplicity U y)).range ∧
      evalY y (pointSetRedeiAux U) ∈ (Polynomial.expand F (geomMultiplicity U y)).range := by
  have hU : U.Nonempty := nonempty_of_mem_pointSetDirections hy
  have hmemR : evalY y (pointSetRedeiPoly U) ∈
      (Polynomial.expand F (geomMultiplicity U y)).range :=
    (evalY_pointSetRedeiPoly_mem_expand_sdiff hy).1
  obtain ⟨r₀, hr₀⟩ := hmemR
  change Polynomial.expand F (geomMultiplicity U y) r₀ = evalY y (pointSetRedeiPoly U) at hr₀
  have hs_pos : 0 < geomMultiplicity U y := geomMultiplicity_pos U y
  have hr₀_monic : r₀.Monic :=
    (Polynomial.monic_expand_iff hs_pos).mp (hr₀.symm ▸ monic_evalY_pointSetRedeiPoly U y)
  obtain ⟨e, he⟩ := exists_geomMultiplicity_eq_pow U y
  obtain ⟨h, hp, hcard⟩ := FiniteField.card F (ringChar F)
  have he_le_h : e ≤ h := (Nat.pow_le_pow_iff_right hp.one_lt).mp
    (by rw [← he, ← hcard]; exact (geomMultiplicity_le_card hU y).trans hUq)
  have hq_mul : Fintype.card F = geomMultiplicity U y * ringChar F ^ ((h : ℕ) - e) := by
    rw [hcard, he, ← pow_add, Nat.add_sub_of_le he_le_h]
  set m := ringChar F ^ ((h : ℕ) - e)
  set q₀ := (Polynomial.X ^ m) /ₘ r₀
  set rem₀ := (Polynomial.X ^ m) %ₘ r₀
  have hexp_div : Polynomial.expand F (geomMultiplicity U y) rem₀ +
      evalY y (pointSetRedeiPoly U) * Polynomial.expand F (geomMultiplicity U y) q₀ =
      Polynomial.X ^ Fintype.card F := by
    have h1 := congrArg (Polynomial.expand F (geomMultiplicity U y))
      (Polynomial.modByMonic_add_div (Polynomial.X ^ m) r₀)
    rwa [map_add, map_mul, hr₀, map_pow, Polynomial.expand_X, ← pow_mul, ← hq_mul] at h1
  have hexp_deg : (Polynomial.expand F (geomMultiplicity U y) rem₀).degree <
      (evalY y (pointSetRedeiPoly U)).degree := by
    by_cases hrem0 : rem₀ = 0
    · rw [hrem0, map_zero, Polynomial.degree_zero,
        Polynomial.degree_eq_natDegree (monic_evalY_pointSetRedeiPoly U y).ne_zero,
        natDegree_evalY_pointSetRedeiPoly]
      exact WithBot.bot_lt_coe _
    · have hrem_lt : rem₀.natDegree < r₀.natDegree := by
        have hlt := Polynomial.degree_modByMonic_lt (Polynomial.X ^ m) hr₀_monic
        rwa [Polynomial.degree_eq_natDegree hrem0,
          Polynomial.degree_eq_natDegree hr₀_monic.ne_zero, Nat.cast_lt] at hlt
      rw [Polynomial.degree_eq_natDegree ((Polynomial.expand_ne_zero hs_pos).mpr hrem0),
        Polynomial.degree_eq_natDegree (monic_evalY_pointSetRedeiPoly U y).ne_zero, ← hr₀,
        Nat.cast_lt, Polynomial.natDegree_expand, Polynomial.natDegree_expand]
      exact Nat.mul_lt_mul_of_pos_right hrem_lt hs_pos
  have huniq := Polynomial.div_modByMonic_unique (f := Polynomial.X ^ Fintype.card F)
    (Polynomial.expand F (geomMultiplicity U y) q₀)
    (Polynomial.expand F (geomMultiplicity U y) rem₀)
    (monic_evalY_pointSetRedeiPoly U y) ⟨hexp_div, hexp_deg⟩
  refine ⟨⟨q₀, ?_⟩, ⟨-rem₀, ?_⟩⟩
  · change Polynomial.expand F (geomMultiplicity U y) q₀ = evalY y (pointSetRedeiQuot U)
    rw [evalY_pointSetRedeiQuot, huniq.1]
  · change Polynomial.expand F (geomMultiplicity U y) (-rem₀) = evalY y (pointSetRedeiAux U)
    rw [evalY_pointSetRedeiAux, huniq.2, map_neg]

/-- When `#U ≤ Fintype.card F` and `y ∈ pointSetDirections U`, `evalY y (pointSetRedeiAux U)` lies
in `(Polynomial.expand F (geomMultiplicity U y)).range`. -/
theorem evalY_pointSetRedeiAux_mem_expand_geomMultiplicity {U : Finset (F × F)} {y : F}
    (hUq : #U ≤ Fintype.card F) (hy : y ∈ pointSetDirections U) :
    evalY y (pointSetRedeiAux U) ∈ (Polynomial.expand F (geomMultiplicity U y)).range :=
  (evalY_quot_and_aux_mem_expand_geomMultiplicity hUq hy).2

/-- When `#U ≤ Fintype.card F` and `y ∈ pointSetDirections U`, `evalY y (pointSetRedeiQuot U)` lies
in `(Polynomial.expand F (geomMultiplicity U y)).range`. -/
theorem evalY_pointSetRedeiQuot_mem_expand_geomMultiplicity {U : Finset (F × F)} {y : F}
    (hUq : #U ≤ Fintype.card F) (hy : y ∈ pointSetDirections U) :
    evalY y (pointSetRedeiQuot U) ∈ (Polynomial.expand F (geomMultiplicity U y)).range :=
  (evalY_quot_and_aux_mem_expand_geomMultiplicity hUq hy).1

/-- When `#U ≤ Fintype.card F` and `y ∈ pointSetDirections U`, `geomMultiplicity U y` divides
`algMultiplicity U y`. -/
theorem geomMultiplicity_dvd_algMultiplicity {U : Finset (F × F)} {y : F}
    (hUq : #U ≤ Fintype.card F) (hy : y ∈ pointSetDirections U) :
    geomMultiplicity U y ∣ algMultiplicity U y := by
  obtain ⟨e, he⟩ := exists_geomMultiplicity_eq_pow U y
  obtain ⟨h, hp, hcard⟩ := FiniteField.card F (ringChar F)
  rw [algMultiplicity_def]; dsimp only
  split_ifs with hdeg0
  · rw [he, hcard]
    exact pow_dvd_pow (ringChar F) ((Nat.pow_le_pow_iff_right hp.one_lt).mp (by
      rw [← he, ← hcard]
      exact (geomMultiplicity_le_card (nonempty_of_mem_pointSetDirections hy) y).trans hUq))
  · have hexp := evalY_pointSetRedeiAux_mem_expand_geomMultiplicity hUq hy
    rw [he] at hexp ⊢
    exact pow_dvd_pow (ringChar F) (le_csSup (algMultiplicity_exp_props hdeg0).1 hexp)

/-- When `#U ≤ Fintype.card F` and `y ∈ pointSetDirections U`,
`geomMultiplicity U y ≤ algMultiplicity U y`. -/
theorem geomMultiplicity_le_algMultiplicity {U : Finset (F × F)} {y : F}
    (hUq : #U ≤ Fintype.card F) (hy : y ∈ pointSetDirections U) :
    geomMultiplicity U y ≤ algMultiplicity U y :=
  Nat.le_of_dvd (one_le_algMultiplicity U y) (geomMultiplicity_dvd_algMultiplicity hUq hy)

/-- When `#U ≤ Fintype.card F`, `minGeomMultiplicity U ≤ minAlgMultiplicity U`. -/
theorem minGeomMultiplicity_le_minAlgMultiplicity {U : Finset (F × F)}
    (hUq : #U ≤ Fintype.card F) : minGeomMultiplicity U ≤ minAlgMultiplicity U := by
  by_cases hD : (pointSetDirections U).Nonempty
  · rw [minAlgMultiplicity_def, dite_eq_left hD]
    exact Finset.le_inf' hD _ fun y hy ↦ (minGeomMultiplicity_le_geomMultiplicity hy).trans
      (geomMultiplicity_le_algMultiplicity hUq hy)
  · rw [minGeomMultiplicity_def, dite_eq_right hD, minAlgMultiplicity_def, dite_eq_right hD]
    exact Fintype.card_pos

end AlgMultiplicity

end FiniteField

end Papers.arxiv_2605_15727
