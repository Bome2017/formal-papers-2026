module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarkko Kari, Sébastien Labbé, Pieter
   Mostert, "An aperiodic set of Wang tiles for every quadratic irrational", arXiv:2606.24693,
   https://arxiv.org/abs/2606.24693. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2606_24693.ColorBounds
public import Papers.arxiv_2606_24693.QuadraticPairs
public import Papers.arxiv_2606_24693.StripeDensity

import PaperLib.Dynamics.SymbolicDynamics.WangPeriodicity
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Main Theorem B, Example 8.5, and Quadratic Number Field Witnesses

This module proves Main Theorem B of Kari, Labbé, and Mostert (`arXiv:2606.24693v1`), constructs
the explicit 108-tile aperiodic Wang tile set of Example 8.5 with exact golden-ratio stripe
densities, documents the prose vertical-carry sign witness on Example 8.5, and instantiates Main
Theorem B on concrete real quadratic number fields `ℚ(√5)` and `ℚ(√7)` (including an asymmetric
irrational pair `α ≠ β`).

## Main declarations

* `exists_stripe_densities_irrational_of_determinesQuad`,
  `isAperiodic_of_determinesQuad_of_irrational`:
  aperiodicity bridge showing that whenever a finite striped Wang tile set determines an integer
  quadrilateral `ABDC` with non-parallel opposite sides and at least one real solution with an
  irrational coordinate, every valid tiling has irrational stripe densities `(α', β')` solving the
  quadrilateral equation, `WangSet.HasNoPeriodicTiling S.tiles` holds, and admitting a valid tiling
  yields `WangSet.IsAperiodic S.tiles`.
* `exists_stripedWangSet_of_quadraticField_pair`,
  `exists_aperiodic_stripedWangSet_of_irrational_quadraticField_pair`,
  `exists_stripedWangSet_of_numberField_hom`:
  Main Theorem B for pairs `(α, β) ∈ [0, 1]^2` in a real quadratic intermediate field
  `K : IntermediateField ℚ ℝ` with `Module.finrank ℚ ↥K = 2` (and arbitrary characteristic-zero
  degree-2 field `K` with a ring homomorphism `φ : K →+* ℝ`) whose coordinates are either both
  irrational or both rational.
* `ex85I0`, `ex85I1`, `ex85J0`, `ex85J1`,
  `ex85StripedSet`, `finite_tiles_ex85StripedSet`,
  `determinesQuad_ex85StripedSet`, `card_ex85TileFinset`,
  `natCard_ex85StripedSet_tiles`, `quadSolSet_ex85`,
  `ex85StripedSet_admits_balDefaultTiling`, `isAperiodic_ex85StripedSet`,
  `stripeDensities_ex85StripedSet`:
  explicit 108-tile saturated striped Wang set for `(1, 1), (0, 1), (1, 0), (-1, -1)`, its
  unique `[0, 1]^2` solution `(φ⁻¹, φ⁻¹)`, admissibility of `balDefaultTiling`, aperiodicity, and
  unique stripe densities `φ⁻¹` across all valid tilings.
* `ex85_vertical_carry_sign_witness`:
  concrete witness at `(i, j) = (1, 1)` on Example 8.5 demonstrating the vertical-carry fractional
  part sign discrepancy in the prose display of `main.tex` lines 3974–3975.
* `ratSqrtFiveField`, `finrank_ratSqrtFiveField`,
  `inv_goldenRatio_mem_ratSqrtFiveField`,
  `ratSqrtSevenField`, `finrank_ratSqrtSevenField`,
  `ex_aperiodic_ratSqrtSevenField_asymmetric`:
  quadratic number field witnesses `ℚ(√5)` and `ℚ(√7)` of degree `2`, plus an asymmetric
  instantiation `α = (5 + √7)/8 ≠ (5 - √7)/12 = β`.

## Source correspondence

* `main.tex`:
  -  (lines 755–787, 4040–4081):
    `exists_stripe_densities_irrational_of_determinesQuad`,
    `isAperiodic_of_determinesQuad_of_irrational`,
    `exists_stripedWangSet_of_quadraticField_pair`,
    `exists_aperiodic_stripedWangSet_of_irrational_quadraticField_pair`,
    `exists_stripedWangSet_of_numberField_hom`.
  - Example 8.5 (lines 4101–4160): `ex85I0`, `ex85I1`, `ex85J0`,
    `ex85J1`, `ex85StripedSet`, `finite_tiles_ex85StripedSet`,
    `determinesQuad_ex85StripedSet`, `card_ex85TileFinset`,
    `natCard_ex85StripedSet_tiles`, `quadSolSet_ex85`,
    `ex85StripedSet_admits_balDefaultTiling`, `isAperiodic_ex85StripedSet`,
    `stripeDensities_ex85StripedSet`.

## Formalization Notes

* On `main.tex` lines 3974–3975 (end of proof of ), the vertical carry
  formula is printed with `- {j β} (C_2 - D_2)` and `- {j β} (A_2 - B_2)` instead of `+`.
  `ex85_vertical_carry_sign_witness` certifies on Example 8.5's genuine parameters at
  `(i, j) = (1, 1)` that `d_{1, 1} = 1`, which fails the printed minus-sign formula and satisfies
  the repaired plus-sign identity.
-/

@[expose] public section

open Filter Set Polynomial

namespace Papers.arxiv_2606_24693

open Dynamics

/-! ### General aperiodicity bridge for generic irrational balanced tile sets -/

/-- If `S : StripedWangSet I J` has finite tile set, determines an integer quadrilateral `ABDC`
with non-parallel opposite sides, and `quadSolSet` contains a point `(α₀, β₀)` with at least one
irrational coordinate, then every valid `S.tiles`-tiling `w` has vertical and horizontal stripe
densities `(α', β')` solving `quadEval ... α' β' = (0, 0)` with both `α'` and `β'` irrational,
and `S.tiles` admits no periodic valid tiling. -/
theorem exists_stripe_densities_irrational_of_determinesQuad {I J : Type*}
    (S : StripedWangSet I J) (hfin : S.tiles.Finite) {A B C D : ℤ × ℤ}
    (hQ : S.DeterminesQuad (intPoint A) (intPoint B) (intPoint C) (intPoint D))
    (hgen : HasNonParallelOppositeSides (intPoint A) (intPoint B) (intPoint C) (intPoint D))
    {α₀ β₀ : ℝ}
    (h₀ : (α₀, β₀) ∈ quadSolSet (intPoint A) (intPoint B) (intPoint C) (intPoint D))
    (hirr : Irrational α₀ ∨ Irrational β₀) :
    (∀ w : ℤ × ℤ → WangTile I J, IsWangTiling S.tiles w →
      ∃ α' β' : ℝ,
        S.HasVertStripeDensity w α' ∧
        S.HasHorizStripeDensity w β' ∧
        quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α' β' = (0, 0) ∧
        Irrational α' ∧ Irrational β') ∧
    WangSet.HasNoPeriodicTiling S.tiles := by
  have hsols : (quadSolSet (intPoint A) (intPoint B) (intPoint C) (intPoint D)).Finite :=
    finite_quadSolSet_of_hasNonParallelOppositeSides hgen
  have hall : ∀ w : ℤ × ℤ → WangTile I J, IsWangTiling S.tiles w →
      ∃ α' β' : ℝ,
        S.HasVertStripeDensity w α' ∧
        S.HasHorizStripeDensity w β' ∧
        quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α' β' = (0, 0) ∧
        Irrational α' ∧ Irrational β' := by
    intro w hw
    obtain ⟨α', β', hv, hh, heval⟩ :=
      exists_stripe_densities_of_finite_solutions S hfin hQ hsols (mem_wangSubshift_iff.mpr hw)
    obtain ⟨hα'_irr, hβ'_irr⟩ :=
      irrational_of_mem_quadSolSet_generic_int hgen h₀ hirr (mem_quadSolSet_iff.mpr heval)
    exact ⟨α', β', hv, hh, heval, hα'_irr, hβ'_irr⟩
  refine ⟨hall, WangSet.hasNoPeriodicTiling_of_forall_not_hasIndependentPeriods hfin ?_⟩
  intro w hw hper
  obtain ⟨α', _, hv, _, _, hα'_irr, _⟩ := hall w hw
  obtain ⟨q, hq⟩ := exists_rat_hasTileDensity_of_hasIndependentPeriods hper S.vertStriped
  have hEq : α' = (q : ℝ) := (S.hasVertStripeDensity_iff.mp hv).unique hq
  exact hα'_irr ⟨q, hEq.symm⟩

/-- Variant of `exists_stripe_densities_irrational_of_determinesQuad` concluding
`WangSet.IsAperiodic S.tiles` when `S.tiles` also admits a valid tiling. -/
theorem isAperiodic_of_determinesQuad_of_irrational {I J : Type*}
    (S : StripedWangSet I J) (hfin : S.tiles.Finite) {A B C D : ℤ × ℤ}
    (hQ : S.DeterminesQuad (intPoint A) (intPoint B) (intPoint C) (intPoint D))
    (hgen : HasNonParallelOppositeSides (intPoint A) (intPoint B) (intPoint C) (intPoint D))
    {α₀ β₀ : ℝ}
    (h₀ : (α₀, β₀) ∈ quadSolSet (intPoint A) (intPoint B) (intPoint C) (intPoint D))
    (hirr : Irrational α₀ ∨ Irrational β₀)
    (htil : ∃ w : ℤ × ℤ → WangTile I J, IsWangTiling S.tiles w) :
    WangSet.IsAperiodic S.tiles :=
  WangSet.isAperiodic_iff.mpr
    ⟨htil, (exists_stripe_densities_irrational_of_determinesQuad S hfin hQ hgen h₀ hirr).2⟩

/-! ### Main Theorem B -/

/-- For every pair `(α, β) ∈ [0, 1]^2` of elements of a real quadratic number field
`K : IntermediateField ℚ ℝ` (`Module.finrank ℚ ↥K = 2`) such that `α` and `β` are either both
irrational or both rational, there exists a finite striped Wang tile set `S` and four non-collinear
integer vertices `A, B, C, D : ℤ × ℤ` such that:
(i) `(α, β)` solves `quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0)`,
(ii) `S` determines the quadrilateral `ABDC` whose opposite sides are not parallel,
(iii) `S` admits a valid tiling with vertical stripe density `α` and horizontal stripe density `β`,
(iv) every valid tiling of `S.tiles` has vertical and horizontal stripe densities solving the
quadrilateral equation. Moreover, if `α` and `β` are both irrational, `S.tiles` is aperiodic. -/
theorem exists_stripedWangSet_of_quadraticField_pair (K : IntermediateField ℚ ℝ)
    (hK : Module.finrank ℚ ↥K = 2) {α β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hαK : α ∈ K) (hβK : β ∈ K)
    (hparity : (Irrational α ∧ Irrational β) ∨ (¬ Irrational α ∧ ¬ Irrational β)) :
    ∃ (S : StripedWangSet (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ)) (A B C D : ℤ × ℤ),
      S.tiles.Finite ∧
      ¬ AreCollinearSet ({intPoint A, intPoint B, intPoint C, intPoint D} : Set (ℝ × ℝ)) ∧
      quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0) ∧
      S.DeterminesQuad (intPoint A) (intPoint B) (intPoint C) (intPoint D) ∧
      HasNonParallelOppositeSides (intPoint A) (intPoint B) (intPoint C) (intPoint D) ∧
      (∃ w : ℤ × ℤ → WangTile (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ),
        IsWangTiling S.tiles w ∧ S.HasVertStripeDensity w α ∧ S.HasHorizStripeDensity w β) ∧
      (∀ w : ℤ × ℤ → WangTile (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ), IsWangTiling S.tiles w →
        ∃ α' β' : ℝ, S.HasVertStripeDensity w α' ∧ S.HasHorizStripeDensity w β' ∧
          quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α' β' = (0, 0)) ∧
      (Irrational α ∧ Irrational β → WangSet.IsAperiodic S.tiles) := by
  obtain ⟨A, B, C, D, hnc, hnp, hsol⟩ :=
    (exists_generic_int_quad_iff_same_irrationality K hK hαK hβK).mpr hparity
  let S := balStripedSet A B C D α β 0 0
  have hfin : S.tiles.Finite := finite_tiles_balStripedSet hα hβ hsol 0 0
  have hQ : S.DeterminesQuad (intPoint A) (intPoint B) (intPoint C) (intPoint D) :=
    determinesQuad_balStripedSet A B C D hα hβ 0 0
  have hgen : HasNonParallelOppositeSides (intPoint A) (intPoint B) (intPoint C) (intPoint D) :=
    hasNonParallelOppositeSides_intPoint_iff.mpr hnp
  have hncolR :
      ¬ AreCollinearSet ({intPoint A, intPoint B, intPoint C, intPoint D} : Set (ℝ × ℝ)) := by
    rw [areCollinearSet_four_iff, areCollinearFour_intPoint_iff]
    exact hnc
  have htil : ∃ w : ℤ × ℤ → WangTile (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ),
      IsWangTiling S.tiles w ∧ S.HasVertStripeDensity w α ∧ S.HasHorizStripeDensity w β :=
    ⟨balDefaultTiling A B C D α β 0 0, isWangTiling_balDefaultTiling A B C D α β 0 0,
      hasVertStripeDensity_balDefaultTiling A B C D hα β 0 0,
      hasHorizStripeDensity_balDefaultTiling A B C D α hβ 0 0⟩
  have hsols : (quadSolSet (intPoint A) (intPoint B) (intPoint C) (intPoint D)).Finite :=
    finite_quadSolSet_of_hasNonParallelOppositeSides hgen
  have hevery : ∀ w : ℤ × ℤ → WangTile (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ), IsWangTiling S.tiles w →
      ∃ α' β' : ℝ, S.HasVertStripeDensity w α' ∧ S.HasHorizStripeDensity w β' ∧
        quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α' β' = (0, 0) := by
    intro w hw
    exact exists_stripe_densities_of_finite_solutions S hfin hQ hsols (mem_wangSubshift_iff.mpr hw)
  have haper : Irrational α ∧ Irrational β → WangSet.IsAperiodic S.tiles := by
    rintro ⟨hα_irr, _⟩
    exact isAperiodic_of_determinesQuad_of_irrational S hfin hQ hgen
      (mem_quadSolSet_iff.mpr hsol) (Or.inl hα_irr) ⟨htil.choose, htil.choose_spec.1⟩
  exact ⟨S, A, B, C, D, hfin, hncolR, hsol, hQ, hgen, htil, hevery, haper⟩

/-- Specialization of `(α, β) ∈ [0, 1]^2` in a real quadratic number field
`K : IntermediateField ℚ ℝ` (`Module.finrank ℚ ↥K = 2`) to irrational pairs, concluding
`WangSet.IsAperiodic S.tiles` unconditionally alongside all four properties. -/
theorem exists_aperiodic_stripedWangSet_of_irrational_quadraticField_pair
    (K : IntermediateField ℚ ℝ) (hK : Module.finrank ℚ ↥K = 2) {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hαK : α ∈ K) (hβK : β ∈ K) (hα_irr : Irrational α) (hβ_irr : Irrational β) :
    ∃ (S : StripedWangSet (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ)) (A B C D : ℤ × ℤ),
      S.tiles.Finite ∧
      ¬ AreCollinearSet ({intPoint A, intPoint B, intPoint C, intPoint D} : Set (ℝ × ℝ)) ∧
      quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0) ∧
      S.DeterminesQuad (intPoint A) (intPoint B) (intPoint C) (intPoint D) ∧
      HasNonParallelOppositeSides (intPoint A) (intPoint B) (intPoint C) (intPoint D) ∧
      (∃ w : ℤ × ℤ → WangTile (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ),
        IsWangTiling S.tiles w ∧ S.HasVertStripeDensity w α ∧ S.HasHorizStripeDensity w β) ∧
      (∀ w : ℤ × ℤ → WangTile (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ), IsWangTiling S.tiles w →
        ∃ α' β' : ℝ, S.HasVertStripeDensity w α' ∧ S.HasHorizStripeDensity w β' ∧
          quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α' β' = (0, 0)) ∧
      WangSet.IsAperiodic S.tiles := by
  obtain ⟨S, A, B, C, D, hfin, hncol, hsol, hQ, hgen, htil, hevery, haper⟩ :=
    exists_stripedWangSet_of_quadraticField_pair K hK hα hβ hαK hβK (Or.inl ⟨hα_irr, hβ_irr⟩)
  exact ⟨S, A, B, C, D, hfin, hncol, hsol, hQ, hgen, htil, hevery, haper ⟨hα_irr, hβ_irr⟩⟩

/-- Embedding-invariant form for an abstract characteristic-zero quadratic number field `K`
(`Module.finrank ℚ K = 2`) mapped into `ℝ` along a ring homomorphism `φ : K →+* ℝ`. -/
theorem exists_stripedWangSet_of_numberField_hom {K : Type*} [Field K] [CharZero K]
    (hK : Module.finrank ℚ K = 2) (φ : K →+* ℝ) {α₀ β₀ : K}
    (hα : φ α₀ ∈ Set.Icc (0 : ℝ) 1) (hβ : φ β₀ ∈ Set.Icc (0 : ℝ) 1)
    (hparity : (Irrational (φ α₀) ∧ Irrational (φ β₀)) ∨
      (¬ Irrational (φ α₀) ∧ ¬ Irrational (φ β₀))) :
    ∃ (S : StripedWangSet (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ)) (A B C D : ℤ × ℤ),
      S.tiles.Finite ∧
      ¬ AreCollinearSet ({intPoint A, intPoint B, intPoint C, intPoint D} : Set (ℝ × ℝ)) ∧
      quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) (φ α₀) (φ β₀) = (0, 0) ∧
      S.DeterminesQuad (intPoint A) (intPoint B) (intPoint C) (intPoint D) ∧
      HasNonParallelOppositeSides (intPoint A) (intPoint B) (intPoint C) (intPoint D) ∧
      (∃ w : ℤ × ℤ → WangTile (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ),
        IsWangTiling S.tiles w ∧
        S.HasVertStripeDensity w (φ α₀) ∧ S.HasHorizStripeDensity w (φ β₀)) ∧
      (∀ w : ℤ × ℤ → WangTile (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ), IsWangTiling S.tiles w →
        ∃ α' β' : ℝ, S.HasVertStripeDensity w α' ∧ S.HasHorizStripeDensity w β' ∧
          quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α' β' = (0, 0)) ∧
      (Irrational (φ α₀) ∧ Irrational (φ β₀) → WangSet.IsAperiodic S.tiles) := by
  let φAlg : K →ₐ[ℚ] ℝ := φ.toRatAlgHom
  let K' : IntermediateField ℚ ℝ := φAlg.fieldRange
  have hfinK' : Module.finrank ℚ ↥K' = 2 := by
    have hinj : Function.Injective φAlg := fun _ _ hxy ↦ φ.injective hxy
    have heq : LinearMap.range φAlg.toLinearMap = K'.toSubalgebra.toSubmodule := by
      ext x
      simp [K', φAlg]
    have hlin : Module.finrank ℚ (LinearMap.range φAlg.toLinearMap) = Module.finrank ℚ K :=
      (LinearEquiv.ofInjective φAlg.toLinearMap hinj).finrank_eq.symm
    change Module.finrank ℚ K'.toSubalgebra.toSubmodule = 2
    rw [← heq, hlin, hK]
  exact exists_stripedWangSet_of_quadraticField_pair K' hfinK' hα hβ
    ⟨α₀, rfl⟩ ⟨β₀, rfl⟩ hparity

/-! ### Explicit 108-tile aperiodic Wang tile set -/

/-- Horizontal unstriped edge colors `I₀ = {0} × {0} × {0, 1, 2}` for `(1, 1), (0, 1), (1, 0),
(-1, -1)`. -/
def ex85I0 : Finset (ℤ × ℤ × ℤ) :=
  {(0, 0, 0), (0, 0, 1), (0, 0, 2)}

theorem ex85I0_def : ex85I0 = {(0, 0, 0), (0, 0, 1), (0, 0, 2)} := rfl

/-- Horizontal striped edge colors `I₁ = {1} × {0, 1} × {0, 1, 2}` for `(1, 1), (0, 1), (1, 0),
(-1, -1)`. -/
def ex85I1 : Finset (ℤ × ℤ × ℤ) :=
  {(1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2)}

theorem ex85I1_def :
    ex85I1 = {(1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2)} := rfl

/-- Vertical unstriped edge colors `J₀ = {0} × {0, 1, 2} × {0}` for `(1, 1), (0, 1), (1, 0),
(-1, -1)`. -/
def ex85J0 : Finset (ℤ × ℤ × ℤ) :=
  {(0, 0, 0), (0, 1, 0), (0, 2, 0)}

theorem ex85J0_def : ex85J0 = {(0, 0, 0), (0, 1, 0), (0, 2, 0)} := rfl

/-- Vertical striped edge colors `J₁ = {1} × {0, 1, 2} × {0, 1}` for `(1, 1), (0, 1), (1, 0),
(-1, -1)`. -/
def ex85J1 : Finset (ℤ × ℤ × ℤ) :=
  {(1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (1, 2, 0), (1, 2, 1)}

theorem ex85J1_def :
    ex85J1 = {(1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (1, 2, 0), (1, 2, 1)} := rfl

@[simp] theorem card_ex85I0 : ex85I0.card = 3 := by decide
@[simp] theorem card_ex85I1 : ex85I1.card = 6 := by decide
@[simp] theorem card_ex85J0 : ex85J0.card = 3 := by decide
@[simp] theorem card_ex85J1 : ex85J1.card = 6 := by decide

/-- Every color in `ex85I0` has stripe bit `0`. -/
theorem fst_of_mem_ex85I0 {x : ℤ × ℤ × ℤ} (hx : x ∈ ex85I0) : x.1 = 0 := by
  fin_cases hx <;> rfl

/-- Every color in `ex85I1` has stripe bit `1`. -/
theorem fst_of_mem_ex85I1 {x : ℤ × ℤ × ℤ} (hx : x ∈ ex85I1) : x.1 = 1 := by
  fin_cases hx <;> rfl

/-- Every color in `ex85J0` has stripe bit `0`. -/
theorem fst_of_mem_ex85J0 {y : ℤ × ℤ × ℤ} (hy : y ∈ ex85J0) : y.1 = 0 := by
  fin_cases hy <;> rfl

/-- Every color in `ex85J1` has stripe bit `1`. -/
theorem fst_of_mem_ex85J1 {y : ℤ × ℤ × ℤ} (hy : y ∈ ex85J1) : y.1 = 1 := by
  fin_cases hy <;> rfl

/-- Explicit 108-tile saturated striped Wang set over `ex85I0`, `ex85I1`, `ex85J0`, `ex85J1` and
integer vertices `A = (1, 1), B = (0, 1), C = (1, 0), D = (-1, -1)`. -/
def ex85StripedSet : StripedWangSet (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) :=
  saturatedStripedSet ex85I0 ex85I1 ex85J0 ex85J1 (1, 1) (0, 1) (1, 0) (-1, -1)
    (fun _ hx ↦ fst_of_mem_ex85I0 hx)
    (fun _ hx ↦ fst_of_mem_ex85I1 hx)
    (fun _ hy ↦ fst_of_mem_ex85J0 hy)
    (fun _ hy ↦ fst_of_mem_ex85J1 hy)

theorem ex85StripedSet_def :
    ex85StripedSet =
      saturatedStripedSet ex85I0 ex85I1 ex85J0 ex85J1 (1, 1) (0, 1) (1, 0) (-1, -1)
        (fun _ hx ↦ fst_of_mem_ex85I0 hx)
        (fun _ hx ↦ fst_of_mem_ex85I1 hx)
        (fun _ hy ↦ fst_of_mem_ex85J0 hy)
        (fun _ hy ↦ fst_of_mem_ex85J1 hy) := rfl

@[simp, grind =] theorem tiles_ex85StripedSet :
    ex85StripedSet.tiles =
      (saturatedTileFinset ex85I0 ex85I1 ex85J0 ex85J1 (1, 1) (0, 1) (1, 0) (-1, -1) :
        Set (WangTile (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ))) := by
  rw [ex85StripedSet_def, tiles_saturatedStripedSet]

@[simp, grind =] theorem hOnes_ex85StripedSet :
    ex85StripedSet.hOnes = {c : ℤ × ℤ × ℤ | c.1 = 1} := by
  rw [ex85StripedSet_def, hOnes_saturatedStripedSet]

@[simp, grind =] theorem vOnes_ex85StripedSet :
    ex85StripedSet.vOnes = {c : ℤ × ℤ × ℤ | c.1 = 1} := by
  rw [ex85StripedSet_def, vOnes_saturatedStripedSet]

/-- `ex85StripedSet.tiles` is finite. -/
theorem finite_tiles_ex85StripedSet : ex85StripedSet.tiles.Finite := by
  rw [ex85StripedSet_def]
  exact finite_tiles_saturatedStripedSet _ _ _ _ _ _ _ _ _ _ _ _

/-- `ex85StripedSet` determines the quadrilateral `A = (1, 1), B = (0, 1), C = (1, 0),
D = (-1, -1)`. -/
theorem determinesQuad_ex85StripedSet :
    ex85StripedSet.DeterminesQuad
      (intPoint (1, 1)) (intPoint (0, 1)) (intPoint (1, 0)) (intPoint (-1, -1)) := by
  rw [ex85StripedSet_def]
  exact determinesQuad_saturatedStripedSet _ _ _ _ _ _ _ _ _ _ _ _

private lemma card_ex85Part0 : (saturatedPartFinset ex85I0 ex85J0 (1, 1)).card = 4 := by
  rw [card_saturatedPartFinset_of_fst_eq (fun _ hy ↦ fst_of_mem_ex85J0 hy)]
  decide

private lemma card_ex85Part1 : (saturatedPartFinset ex85I1 ex85J0 (0, 1)).card = 20 := by
  rw [card_saturatedPartFinset_of_fst_eq (fun _ hy ↦ fst_of_mem_ex85J0 hy)]
  decide

private lemma card_ex85Part2 : (saturatedPartFinset ex85I0 ex85J1 (1, 0)).card = 20 := by
  rw [card_saturatedPartFinset_of_fst_eq (fun _ hy ↦ fst_of_mem_ex85J1 hy)]
  decide

private lemma card_ex85Part3 : (saturatedPartFinset ex85I1 ex85J1 (-1, -1)).card = 64 := by
  rw [card_saturatedPartFinset_of_fst_eq (fun _ hy ↦ fst_of_mem_ex85J1 hy)]
  decide

/-- The saturated tile `Finset` over `ex85I0`, `ex85I1`, `ex85J0`, `ex85J1` and
`(1, 1), (0, 1), (1, 0), (-1, -1)` has exact cardinality `108` (`4 + 20 + 20 + 64`). -/
theorem card_ex85TileFinset :
    (saturatedTileFinset ex85I0 ex85I1 ex85J0 ex85J1 (1, 1) (0, 1) (1, 0) (-1, -1)).card = 108 := by
  rw [card_saturatedTileFinset
    (fun _ hx ↦ fst_of_mem_ex85I0 hx)
    (fun _ hx ↦ fst_of_mem_ex85I1 hx)
    (fun _ hy ↦ fst_of_mem_ex85J0 hy)
    (fun _ hy ↦ fst_of_mem_ex85J1 hy),
    card_ex85Part0, card_ex85Part1, card_ex85Part2, card_ex85Part3]

/-- `ex85StripedSet.tiles` has exact cardinality `108`. -/
theorem natCard_ex85StripedSet_tiles : Nat.card ↥ex85StripedSet.tiles = 108 := by
  rw [tiles_ex85StripedSet, Nat.card_eq_fintype_card]
  simpa using card_ex85TileFinset

/-- For the integer quadrilateral `A = (1, 1), B = (0, 1), C = (1, 0), D = (-1, -1)`,
`quadSolSet` equals `{(φ⁻¹, φ⁻¹), (-φ, -φ)}`, and `(φ⁻¹, φ⁻¹)` is the unique solution in
`[0, 1] × [0, 1]`. -/
theorem quadSolSet_ex85 :
    quadSolSet (intPoint (1, 1)) (intPoint (0, 1)) (intPoint (1, 0)) (intPoint (-1, -1)) =
      {(Real.goldenRatio⁻¹, Real.goldenRatio⁻¹), (-Real.goldenRatio, -Real.goldenRatio)} ∧
    ∀ p ∈ quadSolSet (intPoint (1, 1)) (intPoint (0, 1)) (intPoint (1, 0)) (intPoint (-1, -1)),
      p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 →
      p = (Real.goldenRatio⁻¹, Real.goldenRatio⁻¹) := by
  have hnp : HasNonParallelOppositeSides
      (intPoint (1, 1)) (intPoint (0, 1)) (intPoint (1, 0)) (intPoint (-1, -1)) := by
    norm_num [hasNonParallelOppositeSides_iff, intPoint_def, Prod.sub_def]
  have hdisc :
      quadDiscr (intPoint (1, 1)) (intPoint (0, 1)) (intPoint (1, 0)) (intPoint (-1, -1)) = 5 := by
    norm_num [quadDiscr_def, intPoint_def]
  have hsolset :
      quadSolSet (intPoint (1, 1)) (intPoint (0, 1)) (intPoint (1, 0)) (intPoint (-1, -1)) =
        {(Real.goldenRatio⁻¹, Real.goldenRatio⁻¹), (-Real.goldenRatio, -Real.goldenRatio)} := by
    rw [quadSolSet_of_generic_discr_nonneg hnp (by rw [hdisc]; norm_num), hdisc]
    have hden₁ :
        det2 (intPoint (1, 1)) (intPoint (0, 1)) + det2 (intPoint (0, 1)) (intPoint (1, 0)) +
          det2 (intPoint (1, 0)) (intPoint (-1, -1)) +
          det2 (intPoint (-1, -1)) (intPoint (1, 1)) = -1 := by
      norm_num [intPoint_def, det2_def]
    have hden₂ :
        det2 (intPoint (1, 1)) (intPoint (1, 0)) + det2 (intPoint (1, 0)) (intPoint (0, 1)) +
          det2 (intPoint (0, 1)) (intPoint (-1, -1)) +
          det2 (intPoint (-1, -1)) (intPoint (1, 1)) = 1 := by
      norm_num [intPoint_def, det2_def]
    have hnum₁ :
        2 * det2 (intPoint (1, 1)) (intPoint (0, 1)) + det2 (intPoint (0, 1)) (intPoint (1, 0)) +
          det2 (intPoint (-1, -1)) (intPoint (1, 1)) = 1 := by
      norm_num [intPoint_def, det2_def]
    have hnum₂ :
        2 * det2 (intPoint (1, 1)) (intPoint (1, 0)) + det2 (intPoint (1, 0)) (intPoint (0, 1)) +
          det2 (intPoint (-1, -1)) (intPoint (1, 1)) = -1 := by
      norm_num [intPoint_def, det2_def]
    rw [hden₁, hden₂, hnum₁, hnum₂]
    have hp1 : (1 + √5) / (2 * (-1 : ℝ)) = -Real.goldenRatio := by
      rw [Real.goldenRatio]
      ring
    have hp2 : (-1 - √5) / (2 * (1 : ℝ)) = -Real.goldenRatio := by
      rw [Real.goldenRatio]
      ring
    have hm1 : (1 - √5) / (2 * (-1 : ℝ)) = Real.goldenRatio⁻¹ := by
      rw [Real.inv_goldenRatio, Real.goldenConj]
      ring
    have hm2 : (-1 + √5) / (2 * (1 : ℝ)) = Real.goldenRatio⁻¹ := by
      rw [Real.inv_goldenRatio, Real.goldenConj]
      ring
    rw [hp1, hp2, hm1, hm2, Set.pair_comm]
  refine ⟨hsolset, fun p hp hpIcc ↦ ?_⟩
  rw [hsolset] at hp
  rcases hp with rfl | rfl
  · rfl
  · exfalso
    have hpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
    have h0 : 0 ≤ -Real.goldenRatio := hpIcc.1.1
    linarith

private lemma inv_goldenRatio_mem_Icc : Real.goldenRatio⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨inv_nonneg.mpr Real.goldenRatio_pos.le,
    inv_le_one_of_one_le₀ Real.one_lt_goldenRatio.le⟩

private lemma ex85_tau_sub_sigma :
    balTau1 (1, 1) (1, 0) Real.goldenRatio⁻¹ - balSigma1 (0, 1) (-1, -1) Real.goldenRatio⁻¹ =
      Real.goldenRatio ∧
    balTau2 (1, 1) (0, 1) Real.goldenRatio⁻¹ - balSigma2 (1, 0) (-1, -1) Real.goldenRatio⁻¹ =
      Real.goldenRatio := by
  have hphi_inv : 1 + Real.goldenRatio⁻¹ = Real.goldenRatio := by
    rw [Real.inv_goldenRatio, ← Real.goldenRatio_add_goldenConj]
    ring
  have h1 :
      balTau1 (1, 1) (1, 0) Real.goldenRatio⁻¹ - balSigma1 (0, 1) (-1, -1) Real.goldenRatio⁻¹ =
        1 + Real.goldenRatio⁻¹ := by
    simp only [balTau1_def, balSigma1_def]
    ring
  have h2 :
      balTau2 (1, 1) (0, 1) Real.goldenRatio⁻¹ - balSigma2 (1, 0) (-1, -1) Real.goldenRatio⁻¹ =
        1 + Real.goldenRatio⁻¹ := by
    simp only [balTau2_def, balSigma2_def]
    ring
  exact ⟨h1.trans hphi_inv, h2.trans hphi_inv⟩

private lemma ceil_goldenRatio_eq_two : ⌈Real.goldenRatio⌉ = 2 := by
  rw [Int.ceil_eq_iff]
  norm_num
  exact ⟨Real.one_lt_goldenRatio, Real.goldenRatio_lt_two.le⟩

/-- The balanced default tiling at `A = (1, 1), B = (0, 1), C = (1, 0), D = (-1, -1)`,
`α = β = Real.goldenRatio⁻¹`, `y₀ = z₀ = 0` is a valid tiling of `ex85StripedSet.tiles` with
vertical and horizontal stripe densities equal to `Real.goldenRatio⁻¹`. -/
theorem ex85StripedSet_admits_balDefaultTiling :
    let w := balDefaultTiling (1, 1) (0, 1) (1, 0) (-1, -1)
      Real.goldenRatio⁻¹ Real.goldenRatio⁻¹ 0 0
    IsWangTiling ex85StripedSet.tiles w ∧
      ex85StripedSet.HasVertStripeDensity w Real.goldenRatio⁻¹ ∧
      ex85StripedSet.HasHorizStripeDensity w Real.goldenRatio⁻¹ := by
  have hsol : quadEval (intPoint (1, 1)) (intPoint (0, 1)) (intPoint (1, 0)) (intPoint (-1, -1))
      Real.goldenRatio⁻¹ Real.goldenRatio⁻¹ = (0, 0) := by
    have hmem : (Real.goldenRatio⁻¹, Real.goldenRatio⁻¹) ∈
        quadSolSet (intPoint (1, 1)) (intPoint (0, 1)) (intPoint (1, 0)) (intPoint (-1, -1)) := by
      rw [quadSolSet_ex85.1]
      exact Or.inl rfl
    exact mem_quadSolSet_iff.mp hmem
  have hI0_eq : balZeroHZeros (1, 1) (0, 1) (1, 0) (-1, -1) Real.goldenRatio⁻¹ = ex85I0 := by
    rw [balZeroHZeros_def, ex85_tau_sub_sigma.2, balDigitZeroFinset_of_nonneg
      Real.goldenRatio_pos.le, ceil_goldenRatio_eq_two]
    decide
  have hI1_eq : balZeroHOnes (1, 1) (0, 1) (1, 0) (-1, -1) Real.goldenRatio⁻¹ = ex85I1 := by
    rw [balZeroHOnes_def, ex85_tau_sub_sigma.2, balDigitZeroFinset_of_nonneg
      Real.goldenRatio_pos.le, ceil_goldenRatio_eq_two]
    decide
  have hJ0_eq : balZeroVZeros (1, 1) (0, 1) (1, 0) (-1, -1) Real.goldenRatio⁻¹ = ex85J0 := by
    rw [balZeroVZeros_def, ex85_tau_sub_sigma.1, balDigitZeroFinset_of_nonneg
      Real.goldenRatio_pos.le, ceil_goldenRatio_eq_two]
    decide
  have hJ1_eq : balZeroVOnes (1, 1) (0, 1) (1, 0) (-1, -1) Real.goldenRatio⁻¹ = ex85J1 := by
    rw [balZeroVOnes_def, ex85_tau_sub_sigma.1, balDigitZeroFinset_of_nonneg
      Real.goldenRatio_pos.le, ceil_goldenRatio_eq_two]
    decide
  have hwest : ∀ n : ℤ × ℤ,
      (balDefaultTiling (1, 1) (0, 1) (1, 0) (-1, -1)
        Real.goldenRatio⁻¹ Real.goldenRatio⁻¹ 0 0 n).west ∈ ex85I0 ∪ ex85I1 := fun n ↦ by
    rw [← hI0_eq, ← hI1_eq]
    exact balDefaultTiling_zero_west_mem inv_goldenRatio_mem_Icc hsol n
  have hsouth : ∀ n : ℤ × ℤ,
      (balDefaultTiling (1, 1) (0, 1) (1, 0) (-1, -1)
        Real.goldenRatio⁻¹ Real.goldenRatio⁻¹ 0 0 n).south ∈ ex85J0 ∪ ex85J1 := fun n ↦ by
    rw [← hJ0_eq, ← hJ1_eq]
    exact balDefaultTiling_zero_south_mem inv_goldenRatio_mem_Icc hsol n
  rw [ex85StripedSet_def]
  exact saturatedStripedSet_admits_balDefaultTiling
    (fun _ hx ↦ fst_of_mem_ex85I0 hx)
    (fun _ hx ↦ fst_of_mem_ex85I1 hx)
    (fun _ hy ↦ fst_of_mem_ex85J0 hy)
    (fun _ hy ↦ fst_of_mem_ex85J1 hy)
    inv_goldenRatio_mem_Icc inv_goldenRatio_mem_Icc 0 0 hwest hsouth

/-- The 108-tile Wang set `ex85StripedSet.tiles` is aperiodic. -/
theorem isAperiodic_ex85StripedSet : WangSet.IsAperiodic ex85StripedSet.tiles := by
  have hgen : HasNonParallelOppositeSides
      (intPoint (1, 1)) (intPoint (0, 1)) (intPoint (1, 0)) (intPoint (-1, -1)) := by
    norm_num [hasNonParallelOppositeSides_iff, intPoint_def, Prod.sub_def]
  have h₀ : (Real.goldenRatio⁻¹, Real.goldenRatio⁻¹) ∈
      quadSolSet (intPoint (1, 1)) (intPoint (0, 1)) (intPoint (1, 0)) (intPoint (-1, -1)) := by
    rw [quadSolSet_ex85.1]
    exact Or.inl rfl
  have hirr : Irrational Real.goldenRatio⁻¹ := Real.goldenRatio_irrational.inv
  exact isAperiodic_of_determinesQuad_of_irrational ex85StripedSet
    finite_tiles_ex85StripedSet determinesQuad_ex85StripedSet hgen h₀ (Or.inl hirr)
    ⟨_, ex85StripedSet_admits_balDefaultTiling.1⟩

/-- Every valid tiling `w` of `ex85StripedSet.tiles` has both vertical and horizontal stripe
densities equal to `Real.goldenRatio⁻¹`. -/
theorem stripeDensities_ex85StripedSet
    {w : ℤ × ℤ → WangTile (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ)}
    (hw : IsWangTiling ex85StripedSet.tiles w) :
    ex85StripedSet.HasVertStripeDensity w Real.goldenRatio⁻¹ ∧
      ex85StripedSet.HasHorizStripeDensity w Real.goldenRatio⁻¹ := by
  have hunit : {p : ℝ × ℝ |
      p.1 ∈ Set.Icc 0 1 ∧ p.2 ∈ Set.Icc 0 1 ∧
        quadEval (intPoint (1, 1)) (intPoint (0, 1)) (intPoint (1, 0))
          (intPoint (-1, -1)) p.1 p.2 = (0, 0)}.Finite :=
    (finite_quadSolSet_of_hasNonParallelOppositeSides
      (by norm_num [hasNonParallelOppositeSides_iff, intPoint_def, Prod.sub_def])).subset
      fun _ hp ↦ hp.2.2
  obtain ⟨α, β, hα, hβ, hv, hh, heval⟩ :=
    exists_stripe_densities_of_finite_unit_solutions ex85StripedSet
      finite_tiles_ex85StripedSet determinesQuad_ex85StripedSet hunit hw
  have hp : (α, β) = (Real.goldenRatio⁻¹, Real.goldenRatio⁻¹) :=
    quadSolSet_ex85.2 (α, β) (mem_quadSolSet_iff.mpr heval) ⟨hα, hβ⟩
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hp
  exact ⟨hv, hh⟩

/-- Concrete witness on `A = (1, 1), B = (0, 1), C = (1, 0), D = (-1, -1)`, `α = β = φ⁻¹`,
`z₀ = 0`, `i = 1, j = 1` for the vertical carry `d_{1, 1}`: `balDigit α 1 = 1` and `d_{1, 1} = 1`,
which satisfies the plus-sign fractional-part formula with `C.2 - D.2 = 0 - (-1)` whereas the
corresponding minus-sign expression is strictly negative. -/
theorem ex85_vertical_carry_sign_witness :
    let A : ℤ × ℤ := (1, 1)
    let B : ℤ × ℤ := (0, 1)
    let C : ℤ × ℤ := (1, 0)
    let D : ℤ × ℤ := (-1, -1)
    let α : ℝ := Real.goldenRatio⁻¹
    let β : ℝ := Real.goldenRatio⁻¹
    let z := balSeq 0 (balSigma2 C D β) (balTau2 A B β) α
    let d₁₁ : ℤ := balCarry 0 β α A.2 C.2 B.2 D.2 1 1
    balDigit α 1 = 1 ∧
      d₁₁ = 1 ∧
      (d₁₁ : ℝ) = Int.fract (((1 : ℤ) : ℝ) * z 2) - Int.fract (((1 : ℤ) : ℝ) * z 1) +
        Int.fract (((1 : ℤ) : ℝ) * β) * ((C.2 - D.2 : ℤ) : ℝ) ∧
      Int.fract (((1 : ℤ) : ℝ) * z 2) - Int.fract (((1 : ℤ) : ℝ) * z 1) -
        Int.fract (((1 : ℤ) : ℝ) * β) * ((C.2 - D.2 : ℤ) : ℝ) < 0 ∧
      (d₁₁ : ℝ) ≠ Int.fract (((1 : ℤ) : ℝ) * z 2) - Int.fract (((1 : ℤ) : ℝ) * z 1) -
        Int.fract (((1 : ℤ) : ℝ) * β) * ((C.2 - D.2 : ℤ) : ℝ) := by
  dsimp only
  set α : ℝ := Real.goldenRatio⁻¹
  set β : ℝ := Real.goldenRatio⁻¹
  set z := balSeq 0 (balSigma2 (1, 0) (-1, -1) β) (balTau2 (1, 1) (0, 1) β) α
  have hphi_gt : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hphi_lt : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  have hα_pos : 0 < α := inv_pos.mpr Real.goldenRatio_pos
  have hα_lt : α < 1 := inv_lt_one_of_one_lt₀ hphi_gt
  have hα_gt_half : (1 / 2 : ℝ) < α := by
    have hinv : (2 : ℝ)⁻¹ < Real.goldenRatio⁻¹ :=
      inv_lt_inv₀ (by norm_num : (0 : ℝ) < 2) Real.goldenRatio_pos |>.mpr hphi_lt
    simpa [α] using hinv
  have h2α_lo : 1 < 2 * α := by linarith
  have h2α_hi : 2 * α < 2 := by linarith
  have hfl1 : ⌊((1 : ℤ) : ℝ) * α⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hfl2 : ⌊((1 + 1 : ℤ) : ℝ) * α⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hdig1 : balDigit α 1 = 1 := by
    rw [balDigit_def, hfl2]
    simpa using hfl1
  have hsol : quadEval (intPoint (1, 1)) (intPoint (0, 1)) (intPoint (1, 0)) (intPoint (-1, -1))
      α β = (0, 0) := by
    have hmem : (α, β) ∈
        quadSolSet (intPoint (1, 1)) (intPoint (0, 1)) (intPoint (1, 0)) (intPoint (-1, -1)) := by
      rw [quadSolSet_ex85.1]
      exact Or.inl rfl
    exact mem_quadSolSet_iff.mp hmem
  have havg2 : balSigma2 (1, 0) (-1, -1) β * α + balTau2 (1, 1) (0, 1) β * (1 - α) = 0 :=
    balSigma2_mul_add_balTau2_mul hsol
  have hz1_eq : z 1 = 1 := by
    have h := balSeq_zero_init_eq_fract havg2 1
    rw [ex85_tau_sub_sigma.2] at h
    have hfr1 : Int.fract (((1 : ℤ) : ℝ) * α) = α := by
      rw [Int.cast_one, one_mul]
      exact Int.fract_eq_self.mpr ⟨hα_pos.le, hα_lt⟩
    rw [hfr1, mul_inv_cancel₀ Real.goldenRatio_ne_zero] at h
    exact h
  have hz2_eq : z 2 = 2 - Real.goldenRatio := by
    have h := balSeq_zero_init_eq_fract havg2 2
    rw [ex85_tau_sub_sigma.2] at h
    have hfr2 : Int.fract (((2 : ℤ) : ℝ) * α) = 2 * α - 1 := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith, by linarith, 1, by push_cast; ring⟩
    rw [hfr2, mul_sub, mul_one] at h
    have hmul : Real.goldenRatio * (2 * α) = 2 := by
      dsimp [α]
      rw [mul_left_comm, mul_inv_cancel₀ Real.goldenRatio_ne_zero, mul_one]
    linarith
  have hd11 : balCarry 0 β α 1 0 1 (-1) 1 1 = 1 := by
    rw [balCarry_of_balDigit_eq_one 0 β 1 0 1 (-1) 1 hdig1]
    have hseq : balSeq 0 ((1 - β) * ((0 : ℤ) : ℝ) + β * ((-1 : ℤ) : ℝ))
        ((1 - β) * ((1 : ℤ) : ℝ) + β * ((1 : ℤ) : ℝ)) α = z := rfl
    have hfl_z1 : ⌊((1 : ℤ) : ℝ) * z 1⌋ = 1 := by
      rw [Int.cast_one, one_mul, hz1_eq, Int.floor_one]
    have hfl_z2 : ⌊((1 : ℤ) : ℝ) * z 2⌋ = 0 := by
      rw [Int.cast_one, one_mul, hz2_eq, Int.floor_eq_iff]
      norm_num
      exact ⟨by linarith, by linarith⟩
    rw [hseq, show (1 + 1 : ℤ) = 2 from rfl, hfl_z1, hfl_z2, hfl1]
    norm_num
  have hplus : (balCarry 0 β α 1 0 1 (-1) 1 1 : ℝ) =
      Int.fract (((1 : ℤ) : ℝ) * z 2) - Int.fract (((1 : ℤ) : ℝ) * z 1) +
        Int.fract (((1 : ℤ) : ℝ) * β) * ((0 - (-1) : ℤ) : ℝ) := by
    exact cast_balCarry_of_balDigit_eq_one 0 β 1 0 1 (-1) 1 hdig1
  have hfrz1 : Int.fract (((1 : ℤ) : ℝ) * z 1) = 0 := by
    rw [Int.cast_one, one_mul, hz1_eq, Int.fract_one]
  have hfrz2 : Int.fract (((1 : ℤ) : ℝ) * z 2) = 2 - Real.goldenRatio := by
    rw [Int.cast_one, one_mul, hz2_eq]
    exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  have hfrb : Int.fract (((1 : ℤ) : ℝ) * β) = β := by
    rw [Int.cast_one, one_mul]
    exact Int.fract_eq_self.mpr ⟨hα_pos.le, hα_lt⟩
  have hneg : Int.fract (((1 : ℤ) : ℝ) * z 2) - Int.fract (((1 : ℤ) : ℝ) * z 1) -
      Int.fract (((1 : ℤ) : ℝ) * β) * ((0 - (-1) : ℤ) : ℝ) < 0 := by
    rw [hfrz2, hfrz1, hfrb]
    have hphi_inv : β = Real.goldenRatio - 1 := by
      dsimp [β]
      rw [Real.inv_goldenRatio, ← Real.goldenRatio_add_goldenConj]
      ring
    have h5_gt : (2 : ℝ) < √5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hphi_gt_32 : (3 / 2 : ℝ) < Real.goldenRatio := by
      rw [Real.goldenRatio]
      linarith
    rw [hphi_inv]
    norm_num
    linarith
  have hne : (balCarry 0 β α 1 0 1 (-1) 1 1 : ℝ) ≠
      Int.fract (((1 : ℤ) : ℝ) * z 2) - Int.fract (((1 : ℤ) : ℝ) * z 1) -
        Int.fract (((1 : ℤ) : ℝ) * β) * ((0 - (-1) : ℤ) : ℝ) := by
    have hd11R : (balCarry 0 β α 1 0 1 (-1) 1 1 : ℝ) = 1 := by rw [hd11, Int.cast_one]
    linarith
  exact ⟨hdig1, hd11, hplus, hneg, hne⟩

/-! ### Concrete quadratic number field witnesses (`ℚ(√5)` and `ℚ(√7)`) -/

private lemma finrank_adjoin_sqrt_prime (p : ℕ) (hp : Nat.Prime p) :
    Module.finrank ℚ ↥(IntermediateField.adjoin ℚ ({√(p : ℝ)} : Set ℝ)) = 2 := by
  let x : ℝ := √(p : ℝ)
  let f : ℚ[X] := X ^ 2 - C (p : ℚ)
  have hf_monic : f.Monic := monic_X_pow_sub_C (p : ℚ) (by decide)
  have hf_deg : f.natDegree = 2 := natDegree_X_pow_sub_C (p : ℚ)
  have hf_eval : aeval x f = 0 := by
    simp [f, x, Real.sq_sqrt (Nat.cast_nonneg p)]
  have hx_int : IsIntegral ℚ x := ⟨f, hf_monic, hf_eval⟩
  have hnot_root : ∀ q : ℚ, ¬ f.IsRoot q := by
    intro q hq
    rw [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C] at hq
    have hq_sq : (q : ℝ) ^ 2 = (p : ℝ) := by
      have hq' : q ^ 2 = (p : ℚ) := sub_eq_zero.mp hq
      exact_mod_cast hq'
    have hirr : Irrational (√(p : ℝ)) := hp.irrational_sqrt
    have heq : √(p : ℝ) = |(q : ℝ)| := by
      rw [← Real.sqrt_sq (abs_nonneg (q : ℝ)), sq_abs, hq_sq]
    rcases abs_choice (q : ℝ) with habs | habs
    · exact hirr ⟨q, (heq.trans habs).symm⟩
    · exact hirr ⟨-q, by rw [Rat.cast_neg, ← habs, ← heq]⟩
  have hf_irred : Irreducible f :=
    irreducible_of_degree_le_three_of_not_isRoot (by rw [hf_deg]; decide) hnot_root
  have hmin : minpoly ℚ x = f := (minpoly.eq_of_irreducible_of_monic hf_irred hf_eval hf_monic).symm
  change Module.finrank ℚ ↥(IntermediateField.adjoin ℚ ({x} : Set ℝ)) = 2
  rw [IntermediateField.adjoin.finrank hx_int, hmin, hf_deg]

/-- The real quadratic number field `ℚ(√5) : IntermediateField ℚ ℝ`. -/
noncomputable def ratSqrtFiveField : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ ({√(5 : ℝ)} : Set ℝ)

theorem ratSqrtFiveField_def :
    ratSqrtFiveField = IntermediateField.adjoin ℚ ({√(5 : ℝ)} : Set ℝ) := rfl

/-- `[ℚ(√5) : ℚ] = 2`. -/
theorem finrank_ratSqrtFiveField : Module.finrank ℚ ↥ratSqrtFiveField = 2 :=
  finrank_adjoin_sqrt_prime 5 (by decide)

/-- `Real.goldenRatio⁻¹ ∈ ratSqrtFiveField`. -/
theorem inv_goldenRatio_mem_ratSqrtFiveField : Real.goldenRatio⁻¹ ∈ ratSqrtFiveField := by
  have h5 : √(5 : ℝ) ∈ ratSqrtFiveField :=
    IntermediateField.mem_adjoin_simple_self ℚ (√(5 : ℝ))
  have hinv : Real.goldenRatio⁻¹ = (√(5 : ℝ) - 1) / 2 := by
    have hconj := Real.inv_goldenRatio
    rw [Real.goldenConj] at hconj
    rw [hconj]
    ring
  rw [hinv]
  exact div_mem (sub_mem h5 (one_mem ratSqrtFiveField))
    (algebraMap_mem ratSqrtFiveField 2)

/-- The real quadratic number field `ℚ(√7) : IntermediateField ℚ ℝ`. -/
noncomputable def ratSqrtSevenField : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ ({√(7 : ℝ)} : Set ℝ)

theorem ratSqrtSevenField_def :
    ratSqrtSevenField = IntermediateField.adjoin ℚ ({√(7 : ℝ)} : Set ℝ) := rfl

/-- `[ℚ(√7) : ℚ] = 2`. -/
theorem finrank_ratSqrtSevenField : Module.finrank ℚ ↥ratSqrtSevenField = 2 :=
  finrank_adjoin_sqrt_prime 7 (by decide)

/-- Asymmetric irrational-pair instantiation on `ℚ(√7)` constructing a finite aperiodic striped
Wang tile set admitting a valid tiling with distinct vertical and horizontal stripe densities
`α = (5 + √7) / 8 ≠ (5 - √7) / 12 = β` in `[0, 1]`. -/
theorem ex_aperiodic_ratSqrtSevenField_asymmetric :
    let α : ℝ := (5 + √7) / 8
    let β : ℝ := (5 - √7) / 12
    α ≠ β ∧
      ∃ (S : StripedWangSet (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ)) (A B C D : ℤ × ℤ),
        S.tiles.Finite ∧
        ¬ AreCollinearSet ({intPoint A, intPoint B, intPoint C, intPoint D} : Set (ℝ × ℝ)) ∧
        quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α β = (0, 0) ∧
        S.DeterminesQuad (intPoint A) (intPoint B) (intPoint C) (intPoint D) ∧
        HasNonParallelOppositeSides (intPoint A) (intPoint B) (intPoint C) (intPoint D) ∧
        (∃ w : ℤ × ℤ → WangTile (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ),
          IsWangTiling S.tiles w ∧ S.HasVertStripeDensity w α ∧ S.HasHorizStripeDensity w β) ∧
        (∀ w : ℤ × ℤ → WangTile (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ), IsWangTiling S.tiles w →
          ∃ α' β' : ℝ, S.HasVertStripeDensity w α' ∧ S.HasHorizStripeDensity w β' ∧
            quadEval (intPoint A) (intPoint B) (intPoint C) (intPoint D) α' β' = (0, 0)) ∧
        WangSet.IsAperiodic S.tiles := by
  dsimp only
  have h7_lo : (2 : ℝ) < √7 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h7_hi : √7 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hα_Icc : (5 + √7) / 8 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hβ_Icc : (5 - √7) / 12 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hne : (5 + √7) / 8 ≠ (5 - √7) / 12 := by linarith
  have h7_mem : √(7 : ℝ) ∈ ratSqrtSevenField :=
    IntermediateField.mem_adjoin_simple_self ℚ (√(7 : ℝ))
  have hαK : (5 + √7) / 8 ∈ ratSqrtSevenField :=
    div_mem (add_mem (algebraMap_mem ratSqrtSevenField 5) h7_mem)
      (algebraMap_mem ratSqrtSevenField 8)
  have hβK : (5 - √7) / 12 ∈ ratSqrtSevenField :=
    div_mem (sub_mem (algebraMap_mem ratSqrtSevenField 5) h7_mem)
      (algebraMap_mem ratSqrtSevenField 12)
  have h7_irr : Irrational (√7) := (by norm_num : Nat.Prime 7).irrational_sqrt
  have hα_irr : Irrational ((5 + √7) / 8) := by
    have h1 := h7_irr.ratCast_add 5
    have h2 := h1.ratCast_mul (show (1 / 8 : ℚ) ≠ 0 by norm_num)
    convert h2 using 1
    push_cast
    ring
  have hβ_irr : Irrational ((5 - √7) / 12) := by
    have h1 := h7_irr.ratCast_sub 5
    have h2 := h1.ratCast_mul (show (1 / 12 : ℚ) ≠ 0 by norm_num)
    convert h2 using 1
    push_cast
    ring
  exact ⟨hne, exists_aperiodic_stripedWangSet_of_irrational_quadraticField_pair
    ratSqrtSevenField finrank_ratSqrtSevenField hα_Icc hβ_Icc hαK hβK hα_irr hβ_irr⟩

end Papers.arxiv_2606_24693
