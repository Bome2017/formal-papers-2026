module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George M. Bergman, "Criteria for existence
   of semigroup homomorphisms and projective rank functions", arXiv:2603.20628,
   https://arxiv.org/abs/2603.20628. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2603_20628.MainTheorem
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.Algebra.Category.ModuleCat.FinitePresentation
public import TauCeti.CategoryTheory.GrothendieckGroup.ObjectCodeMonoid

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.DirectSum.Finsupp
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Projective Rank Functions on Rings

Formalization of Section 2 of George M. Bergman, *Criteria for existence of semigroup homomorphisms
and projective rank functions* (`arXiv:2603.20628`), characterizing the existence of `ℕ`-valued
and `(1/n)ℕ`-valued projective rank functions (and their nondegenerate variants) on an arbitrary
associative ring `R`.

## Main declarations

- `Papers.«arxiv-2603.20628».FgProjCat`: abbreviation for the full subcategory of finitely
  generated projective left `R`-modules.
- `Papers.«arxiv-2603.20628».ProjectiveRankFunction`,
  `Papers.«arxiv-2603.20628».ProjectiveRankFunction.IsNondegenerate`: `ℕ`-valued projective rank
  functions and nondegeneracy.
- `Papers.«arxiv-2603.20628».divNatSubmonoid`,
  `Papers.«arxiv-2603.20628».ScaledProjectiveRankFunction`:
  the additive submonoid `(1/n)ℕ ⊆ ℚ` and `(1/n)ℕ`-valued projective rank functions.
- `Papers.«arxiv-2603.20628».NonzeroFgProjClass`: commutative semigroup of nonzero isomorphism
  classes of finitely generated projective left `R`-modules.
- `Papers.«arxiv-2603.20628».IsGeneratingProjSet`: generating condition on a set `X` of nonzero
  finitely generated projective left `R`-modules.
- `Papers.«arxiv-2603.20628».exists_scaledProjectiveRankFunction_iff`,
  `Papers.«arxiv-2603.20628».exists_nondegenerate_scaledProjectiveRankFunction_iff`:
  existence criteria for `(1/n)ℕ`-valued projective rank functions (general and nondegenerate).
- `Papers.«arxiv-2603.20628».exists_projectiveRankFunction_iff`,
  `Papers.«arxiv-2603.20628».exists_nondegenerate_projectiveRankFunction_iff`:
  existence criteria for `ℕ`-valued projective rank functions (general and nondegenerate).
- `Papers.«arxiv-2603.20628».no_mulHom_nat_to_nonzeroFgProj_rat`: counterexample showing `P = ℕ`
  cannot map into the semigroup of nonzero projective classes over `ℚ`.
- `Papers.«arxiv-2603.20628».nonvacuity_projectiveRank_rat`: non-vacuity witness over `ℚ`.

## Source correspondence

- `smgp_map.tex` (`arXiv:2603.20628`, Section 2):
  - `\label{T.proj}` and `\label{d.proj}`: `exists_projectiveRankFunction_iff`,
    `exists_nondegenerate_projectiveRankFunction_iff`.
  - `(1/n)ℕ`-valued projective rank functions (Section 2, final paragraph):
    `ScaledProjectiveRankFunction`, `exists_scaledProjectiveRankFunction_iff`,
    `exists_nondegenerate_scaledProjectiveRankFunction_iff`.

## Formalization notes

In `smgp_map.tex` (`arXiv:2603.20628`, Section 2, proof of
`\label{T.proj}`), the first paragraph states taking `P = ℕ` with `S` the semigroup of isomorphism
classes of nonzero finitely generated projective modules and `f : P → S` sending `1` to `[R]`.
Over `R = ℚ`, no such semigroup homomorphism `ℕ → S` exists (`no_mulHom_nat_to_nonzeroFgProj_rat`)
because `f(0) + [R] = [R]` cannot hold in `S`; taking `P = ℕ+` (with `T = ℕ` for the general case
and `T = ℕ+` for the nondegenerate case) repairs the proof cleanly. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2603_20628

open CategoryTheory CategoryTheory.Limits ZeroObject
open scoped DirectSum

universe u

/-! ### 1. Canonical Carriers and Projective Rank Functions -/

section RankFunctions

/-- The full subcategory of finitely generated projective left `R`-modules. -/
abbrev FgProjCat (R : Type u) [Ring R] :=
  (TauCeti.finiteProjectiveModules R).FullSubcategory

/-- A `ℕ`-valued projective rank function on an associative ring `R`: an additive monoid
homomorphism from isomorphism classes of finitely generated projective left `R`-modules to `ℕ`
sending the regular module `R` to `1`. -/
@[ext]
structure ProjectiveRankFunction (R : Type u) [Ring R] where
  /-- Additive map on isomorphism classes of finitely generated projective left `R`-modules. -/
  toAddMonoidHom :
    TauCeti.ObjectCode.{u} (TauCeti.finiteProjectiveModules R).FullSubcategory →+ ℕ
  /-- Normalization sending the regular left `R`-module `R` to `1`. -/
  map_regular :
    toAddMonoidHom (TauCeti.objectCode.{u} (TauCeti.finiteProjectiveModulesRegular R)) = 1

/-- A projective rank function is *nondegenerate* if it assigns a positive natural number to every
nonzero finitely generated projective left `R`-module. -/
def ProjectiveRankFunction.IsNondegenerate {R : Type u} [Ring R]
    (ρ : ProjectiveRankFunction R) : Prop :=
  ∀ M : (TauCeti.finiteProjectiveModules R).FullSubcategory,
    Nontrivial M.obj → 0 < ρ.toAddMonoidHom (TauCeti.objectCode.{u} M)

/-- Definitional equality for `ProjectiveRankFunction.IsNondegenerate`. -/
lemma ProjectiveRankFunction.isNondegenerate_def {R : Type u} [Ring R]
    (ρ : ProjectiveRankFunction R) :
    ρ.IsNondegenerate =
      ∀ M : (TauCeti.finiteProjectiveModules R).FullSubcategory,
        Nontrivial M.obj → 0 < ρ.toAddMonoidHom (TauCeti.objectCode.{u} M) := by
  unfold ProjectiveRankFunction.IsNondegenerate; rfl

/-- Characterization of `ProjectiveRankFunction.IsNondegenerate`. -/
lemma ProjectiveRankFunction.isNondegenerate_iff {R : Type u} [Ring R]
    {ρ : ProjectiveRankFunction R} :
    ρ.IsNondegenerate ↔
      ∀ M : (TauCeti.finiteProjectiveModules R).FullSubcategory,
        Nontrivial M.obj → 0 < ρ.toAddMonoidHom (TauCeti.objectCode.{u} M) := by
  unfold ProjectiveRankFunction.IsNondegenerate; rfl

/-- The additive submonoid `(1/n)ℕ ⊆ ℚ` consisting of rational numbers `k / n` with `k : ℕ`. -/
def divNatSubmonoid (n : ℕ+) : AddSubmonoid ℚ where
  carrier := {q : ℚ | ∃ k : ℕ, q = (k : ℚ) / (n : ℚ)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
    refine ⟨k₁ + k₂, ?_⟩
    push_cast
    rw [add_div]

/-- Definitional equality for the carrier of `divNatSubmonoid`. -/
lemma divNatSubmonoid_carrier_def (n : ℕ+) :
    (divNatSubmonoid n : Set ℚ) = {q : ℚ | ∃ k : ℕ, q = (k : ℚ) / (n : ℚ)} := by
  unfold divNatSubmonoid; rfl

/-- Membership characterization for `divNatSubmonoid`. -/
@[simp]
lemma mem_divNatSubmonoid_iff (n : ℕ+) {q : ℚ} :
    q ∈ divNatSubmonoid n ↔ ∃ k : ℕ, q = (k : ℚ) / (n : ℚ) := by
  unfold divNatSubmonoid; rfl

/-- The element `1 = n / n` in `(1/n)ℕ`. -/
def oneMemDivNatSubmonoid (n : ℕ+) : divNatSubmonoid n :=
  ⟨1, ⟨(n : ℕ), by
    have hn : ((n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt n.pos)
    exact (div_self hn).symm⟩⟩

/-- The underlying rational value of `oneMemDivNatSubmonoid n` is `1`. -/
@[simp]
lemma coe_oneMemDivNatSubmonoid (n : ℕ+) :
    ((oneMemDivNatSubmonoid n : divNatSubmonoid n) : ℚ) = 1 := by
  unfold oneMemDivNatSubmonoid; rfl

/-- The additive monoid isomorphism `(1/n)ℕ ≃+ ℕ` sending `k / n ↦ k`. -/
noncomputable def divNatSubmonoidEquivNat (n : ℕ+) : divNatSubmonoid n ≃+ ℕ where
  toFun q := ((mem_divNatSubmonoid_iff n).mp q.2).choose
  invFun k := ⟨(k : ℚ) / (n : ℚ), (mem_divNatSubmonoid_iff n).mpr ⟨k, rfl⟩⟩
  left_inv q := by
    apply Subtype.ext
    exact ((mem_divNatSubmonoid_iff n).mp q.2).choose_spec.symm
  right_inv k := by
    have hn : ((n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt n.pos)
    have hspec : (k : ℚ) / (n : ℚ) =
        (((mem_divNatSubmonoid_iff n).mp ⟨k, rfl⟩).choose : ℚ) / (n : ℚ) :=
      ((mem_divNatSubmonoid_iff n).mp ⟨k, rfl⟩).choose_spec
    have hmul := congrArg (· * ((n : ℕ) : ℚ)) hspec
    simp only [div_mul_cancel₀ _ hn] at hmul
    exact Nat.cast_injective hmul.symm
  map_add' q₁ q₂ := by
    have hn : ((n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt n.pos)
    let k₁ := ((mem_divNatSubmonoid_iff n).mp q₁.2).choose
    let k₂ := ((mem_divNatSubmonoid_iff n).mp q₂.2).choose
    let k₁₂ := ((mem_divNatSubmonoid_iff n).mp (q₁ + q₂).2).choose
    have h₁ : (q₁ : ℚ) = (k₁ : ℚ) / (n : ℚ) := ((mem_divNatSubmonoid_iff n).mp q₁.2).choose_spec
    have h₂ : (q₂ : ℚ) = (k₂ : ℚ) / (n : ℚ) := ((mem_divNatSubmonoid_iff n).mp q₂.2).choose_spec
    have h₁₂ : ((q₁ + q₂ : divNatSubmonoid n) : ℚ) = (k₁₂ : ℚ) / (n : ℚ) :=
      ((mem_divNatSubmonoid_iff n).mp (q₁ + q₂).2).choose_spec
    have heq : (k₁₂ : ℚ) / (n : ℚ) = ((k₁ + k₂ : ℕ) : ℚ) / (n : ℚ) := by
      rw [← h₁₂, AddSubmonoid.coe_add, h₁, h₂, ← add_div]
      push_cast
      rfl
    have hmul := congrArg (· * ((n : ℕ) : ℚ)) heq
    simp only [div_mul_cancel₀ _ hn] at hmul
    exact Nat.cast_injective hmul

/-- Rational value of a member of `divNatSubmonoid n` in terms of `divNatSubmonoidEquivNat`. -/
lemma coe_eq_divNatSubmonoidEquivNat_div (n : ℕ+) (q : divNatSubmonoid n) :
    (q : ℚ) = (divNatSubmonoidEquivNat n q : ℚ) / (n : ℚ) := by
  have h := congrArg Subtype.val ((divNatSubmonoidEquivNat n).left_inv q)
  exact h.symm

/-- Applying `(divNatSubmonoidEquivNat n).symm` gives `k / n`. -/
@[simp]
lemma coe_divNatSubmonoidEquivNat_symm (n : ℕ+) (k : ℕ) :
    (((divNatSubmonoidEquivNat n).symm k : divNatSubmonoid n) : ℚ) = (k : ℚ) / (n : ℚ) := by
  unfold divNatSubmonoidEquivNat; rfl

/-- `divNatSubmonoidEquivNat n` sends `1` to `n`. -/
@[simp]
lemma divNatSubmonoidEquivNat_oneMem (n : ℕ+) :
    divNatSubmonoidEquivNat n (oneMemDivNatSubmonoid n) = (n : ℕ) := by
  have hn : ((n : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt n.pos)
  have h := coe_eq_divNatSubmonoidEquivNat_div n (oneMemDivNatSubmonoid n)
  rw [coe_oneMemDivNatSubmonoid] at h
  have hmul := congrArg (· * ((n : ℕ) : ℚ)) h
  simp only [one_mul, div_mul_cancel₀ _ hn] at hmul
  exact Nat.cast_injective hmul.symm

/-- Positivity in `(1/n)ℕ ⊆ ℚ` corresponds to positivity in `ℕ` under `divNatSubmonoidEquivNat`. -/
lemma coe_pos_iff_divNatSubmonoidEquivNat_pos (n : ℕ+) (q : divNatSubmonoid n) :
    (0 : ℚ) < (q : ℚ) ↔ 0 < divNatSubmonoidEquivNat n q := by
  rw [coe_eq_divNatSubmonoidEquivNat_div n q]
  have hn : (0 : ℚ) < ((n : ℕ) : ℚ) := Nat.cast_pos.mpr n.pos
  constructor
  · intro h
    by_contra h0
    have hk : divNatSubmonoidEquivNat n q = 0 := by omega
    rw [hk] at h
    simp at h
  · intro h
    exact div_pos (Nat.cast_pos.mpr h) hn

/-- A `(1/n)ℕ`-valued projective rank function on an associative ring `R`. -/
@[ext]
structure ScaledProjectiveRankFunction (R : Type u) [Ring R] (n : ℕ+) where
  /-- Additive map on isomorphism classes of finitely generated projective left `R`-modules
  into `(1/n)ℕ ⊆ ℚ`. -/
  toAddMonoidHom :
    TauCeti.ObjectCode.{u} (TauCeti.finiteProjectiveModules R).FullSubcategory →+
      divNatSubmonoid n
  /-- Normalization sending the regular left `R`-module `R` to `1`. -/
  map_regular :
    toAddMonoidHom (TauCeti.objectCode.{u} (TauCeti.finiteProjectiveModulesRegular R)) =
      oneMemDivNatSubmonoid n

/-- A `(1/n)ℕ`-valued projective rank function is *nondegenerate* if it assigns a positive rational
number to every nonzero finitely generated projective left `R`-module. -/
def ScaledProjectiveRankFunction.IsNondegenerate {R : Type u} [Ring R] {n : ℕ+}
    (ρ : ScaledProjectiveRankFunction R n) : Prop :=
  ∀ M : (TauCeti.finiteProjectiveModules R).FullSubcategory,
    Nontrivial M.obj → (0 : ℚ) < (ρ.toAddMonoidHom (TauCeti.objectCode.{u} M) : ℚ)

/-- Definitional equality for `ScaledProjectiveRankFunction.IsNondegenerate`. -/
lemma ScaledProjectiveRankFunction.isNondegenerate_def {R : Type u} [Ring R] {n : ℕ+}
    (ρ : ScaledProjectiveRankFunction R n) :
    ρ.IsNondegenerate =
      ∀ M : (TauCeti.finiteProjectiveModules R).FullSubcategory,
        Nontrivial M.obj → (0 : ℚ) < (ρ.toAddMonoidHom (TauCeti.objectCode.{u} M) : ℚ) := by
  unfold ScaledProjectiveRankFunction.IsNondegenerate; rfl

/-- Characterization of `ScaledProjectiveRankFunction.IsNondegenerate`. -/
lemma ScaledProjectiveRankFunction.isNondegenerate_iff {R : Type u} [Ring R] {n : ℕ+}
    {ρ : ScaledProjectiveRankFunction R n} :
    ρ.IsNondegenerate ↔
      ∀ M : (TauCeti.finiteProjectiveModules R).FullSubcategory,
        Nontrivial M.obj → (0 : ℚ) < (ρ.toAddMonoidHom (TauCeti.objectCode.{u} M) : ℚ) := by
  unfold ScaledProjectiveRankFunction.IsNondegenerate; rfl

/-- Equivalence between `(1/1)ℕ`-valued projective rank functions and `ℕ`-valued projective rank
functions. -/
noncomputable def scaledProjectiveRankFunctionOneEquiv (R : Type u) [Ring R] :
    ScaledProjectiveRankFunction R 1 ≃ ProjectiveRankFunction R where
  toFun ρ :=
    { toAddMonoidHom := (divNatSubmonoidEquivNat 1).toAddMonoidHom.comp ρ.toAddMonoidHom
      map_regular := by
        simp [ρ.map_regular] }
  invFun ρ :=
    { toAddMonoidHom := (divNatSubmonoidEquivNat 1).symm.toAddMonoidHom.comp ρ.toAddMonoidHom
      map_regular := by
        apply (divNatSubmonoidEquivNat 1).injective
        simp [ρ.map_regular] }
  left_inv ρ := by
    ext x
    simp
  right_inv ρ := by
    ext x
    simp

/-- `scaledProjectiveRankFunctionOneEquiv` preserves nondegeneracy. -/
lemma scaledProjectiveRankFunctionOneEquiv_isNondegenerate_iff {R : Type u} [Ring R]
    (ρ : ScaledProjectiveRankFunction R 1) :
    (scaledProjectiveRankFunctionOneEquiv R ρ).IsNondegenerate ↔ ρ.IsNondegenerate := by
  rw [ProjectiveRankFunction.isNondegenerate_iff, ScaledProjectiveRankFunction.isNondegenerate_iff]
  constructor
  · intro h M hM
    exact (coe_pos_iff_divNatSubmonoidEquivNat_pos 1 _).mpr (h M hM)
  · intro h M hM
    exact (coe_pos_iff_divNatSubmonoidEquivNat_pos 1 _).mp (h M hM)

end RankFunctions

/-! ### 2. Semigroup of Nonzero F.G. Projective Classes and Module-Isomorphism Bridges -/

section ProjectiveClasses

variable {R : Type u} [Ring R]

private def fgProjIsoOfLinearEquiv {M N : FgProjCat R} (e : M.obj ≃ₗ[R] N.obj) : M ≅ N :=
  (TauCeti.finiteProjectiveModules R).isoMk e.toModuleIso

private def linearEquivOfFgProjIso {M N : FgProjCat R} (e : M ≅ N) : M.obj ≃ₗ[R] N.obj :=
  ((TauCeti.finiteProjectiveModules R).ι.mapIso e).toLinearEquiv

/-- Two objects in `FgProjCat R` have the same `ObjectCode` if and only if their underlying left
`R`-modules are linearly isomorphic. -/
lemma objectCode_eq_iff_nonempty_linearEquiv {M N : FgProjCat R} :
    TauCeti.objectCode.{u} M = TauCeti.objectCode.{u} N ↔ Nonempty (M.obj ≃ₗ[R] N.obj) := by
  rw [TauCeti.objectCode_eq_objectCode_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨linearEquivOfFgProjIso e⟩, fun ⟨e⟩ ↦ ⟨fgProjIsoOfLinearEquiv e⟩⟩

/-- Construct an object of `FgProjCat R` from a finitely generated projective left `R`-module. -/
def fgProjOf (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] : FgProjCat R :=
  ⟨ModuleCat.of R M, TauCeti.finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩

/-- The underlying module of `fgProjOf M` is definitionally `M`. -/
lemma fgProjOf_obj (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    (fgProjOf (R := R) M).obj = ModuleCat.of R M := by
  unfold fgProjOf; rfl

private def subsingletonLinearEquiv (M N : Type u) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Subsingleton M] [Subsingleton N] : M ≃ₗ[R] N where
  toFun _ := 0
  invFun _ := 0
  left_inv x := Subsingleton.elim _ x
  right_inv y := Subsingleton.elim _ y
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- The isomorphism class of a finitely generated projective module is `0` if and only if the
module is a subsingleton (the zero module). -/
lemma objectCode_eq_zero_iff_subsingleton (M : FgProjCat R) :
    TauCeti.objectCode.{u} M = 0 ↔ Subsingleton M.obj := by
  have h0 : (0 : TauCeti.ObjectCode.{u} (FgProjCat R)) = TauCeti.objectCode.{u} (0 : FgProjCat R) :=
    TauCeti.objectCode_zero.symm
  rw [h0, objectCode_eq_iff_nonempty_linearEquiv]
  have hzero_sub : Subsingleton ((0 : FgProjCat R).obj) := by
    let PUnitObj : FgProjCat R := fgProjOf (R := R) PUnit
    have hPUnit_sub : Subsingleton PUnitObj.obj := by
      rw [fgProjOf_obj]
      infer_instance
    have hPUnit_zero : IsZero PUnitObj := by
      refine ⟨fun Y ↦ ⟨⟨⟨(TauCeti.finiteProjectiveModules R).homMk 0⟩, fun f ↦ ?_⟩⟩,
        fun Y ↦ ⟨⟨⟨(TauCeti.finiteProjectiveModules R).homMk 0⟩, fun f ↦ ?_⟩⟩⟩
      · apply ObjectProperty.hom_ext
        ext x
        have hx : x = 0 := Subsingleton.elim x 0
        rw [hx]
        simp
      · apply ObjectProperty.hom_ext
        ext x
        exact Subsingleton.elim _ _
    have hiso : (0 : FgProjCat R) ≅ PUnitObj :=
      (Limits.isZero_zero (FgProjCat R)).iso hPUnit_zero
    exact (linearEquivOfFgProjIso hiso).toEquiv.subsingleton
  exact ⟨fun ⟨e⟩ ↦ e.toEquiv.subsingleton,
    fun _ ↦ ⟨subsingletonLinearEquiv (R := R) _ _⟩⟩

/-- The isomorphism class of a finitely generated projective module is nonzero if and only if the
module is nontrivial. -/
lemma objectCode_ne_zero_iff_nontrivial (M : FgProjCat R) :
    TauCeti.objectCode.{u} M ≠ 0 ↔ Nontrivial M.obj := by
  rw [ne_eq, objectCode_eq_zero_iff_subsingleton, not_subsingleton_iff_nontrivial]

/-- Nondegeneracy of a `ProjectiveRankFunction` is equivalent to positivity on all nonzero classes
in `ObjectCode`. -/
lemma ProjectiveRankFunction.isNondegenerate_iff_pos_of_ne_zero (ρ : ProjectiveRankFunction R) :
    ρ.IsNondegenerate ↔
      ∀ x : TauCeti.ObjectCode.{u} (TauCeti.finiteProjectiveModules R).FullSubcategory,
        x ≠ 0 → 0 < ρ.toAddMonoidHom x := by
  rw [ProjectiveRankFunction.isNondegenerate_iff]
  constructor
  · intro h x hx
    obtain ⟨M, rfl⟩ := TauCeti.objectCode_surjective x
    exact h M ((objectCode_ne_zero_iff_nontrivial M).mp hx)
  · intro h M hM
    exact h (TauCeti.objectCode.{u} M) ((objectCode_ne_zero_iff_nontrivial M).mpr hM)

/-- Nondegeneracy of a `ScaledProjectiveRankFunction` is equivalent to positivity on all nonzero
classes in `ObjectCode`. -/
lemma ScaledProjectiveRankFunction.isNondegenerate_iff_pos_of_ne_zero {n : ℕ+}
    (ρ : ScaledProjectiveRankFunction R n) :
    ρ.IsNondegenerate ↔
      ∀ x : TauCeti.ObjectCode.{u} (TauCeti.finiteProjectiveModules R).FullSubcategory,
        x ≠ 0 → (0 : ℚ) < (ρ.toAddMonoidHom x : ℚ) := by
  rw [ScaledProjectiveRankFunction.isNondegenerate_iff]
  constructor
  · intro h x hx
    obtain ⟨M, rfl⟩ := TauCeti.objectCode_surjective x
    exact h M ((objectCode_ne_zero_iff_nontrivial M).mp hx)
  · intro h M hM
    exact h (TauCeti.objectCode.{u} M) ((objectCode_ne_zero_iff_nontrivial M).mpr hM)

private lemma biprod_obj_linearEquiv_prod (M N : FgProjCat R) :
    Nonempty ((M ⊞ N).obj ≃ₗ[R] M.obj × N.obj) := by
  let P : FgProjCat R := ⟨ModuleCat.of R (M.obj × N.obj),
    TauCeti.finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩
  let b : BinaryBicone M N :=
    { pt := P
      fst := ⟨ModuleCat.ofHom (LinearMap.fst R M.obj N.obj)⟩
      snd := ⟨ModuleCat.ofHom (LinearMap.snd R M.obj N.obj)⟩
      inl := ⟨ModuleCat.ofHom (LinearMap.inl R M.obj N.obj)⟩
      inr := ⟨ModuleCat.ofHom (LinearMap.inr R M.obj N.obj)⟩
      inl_fst := by apply ObjectProperty.hom_ext; ext x; rfl
      inl_snd := by apply ObjectProperty.hom_ext; ext x; rfl
      inr_fst := by apply ObjectProperty.hom_ext; ext x; rfl
      inr_snd := by apply ObjectProperty.hom_ext; ext x; rfl }
  have hb : b.IsBilimit :=
    { isLimit := BinaryFan.isLimitMk
        (fun s ↦ ⟨ModuleCat.ofHom (s.fst.hom.hom.prod s.snd.hom.hom)⟩)
        (fun s ↦ by apply ObjectProperty.hom_ext; ext x; rfl)
        (fun s ↦ by apply ObjectProperty.hom_ext; ext x; rfl)
        (fun s m hm1 hm2 ↦ by
          apply ObjectProperty.hom_ext
          ext x
          · exact congrArg (fun f : s.pt ⟶ M ↦ f.hom x) hm1
          · exact congrArg (fun f : s.pt ⟶ N ↦ f.hom x) hm2)
      isColimit := BinaryCofan.isColimitMk
        (fun s ↦ ⟨ModuleCat.ofHom (s.inl.hom.hom.coprod s.inr.hom.hom)⟩)
        (fun s ↦ by
          apply ObjectProperty.hom_ext
          apply ModuleCat.hom_ext
          exact LinearMap.coprod_inl _ _)
        (fun s ↦ by
          apply ObjectProperty.hom_ext
          apply ModuleCat.hom_ext
          exact LinearMap.coprod_inr _ _)
        (fun s m hm1 hm2 ↦ by
          apply ObjectProperty.hom_ext
          apply ModuleCat.hom_ext
          apply LinearMap.prod_ext
          · have h1 : m.hom.hom.comp (LinearMap.inl R M.obj N.obj) = s.inl.hom.hom :=
              congrArg (fun f : M ⟶ s.pt ↦ f.hom.hom) hm1
            exact h1.trans (LinearMap.coprod_inl _ _).symm
          · have h2 : m.hom.hom.comp (LinearMap.inr R M.obj N.obj) = s.inr.hom.hom :=
              congrArg (fun f : N ⟶ s.pt ↦ f.hom.hom) hm2
            exact h2.trans (LinearMap.coprod_inr _ _).symm) }
  have hiso : P ≅ M ⊞ N := biprod.uniqueUpToIso M N hb
  exact ⟨(linearEquivOfFgProjIso hiso).symm⟩

/-- The `ObjectCode` of a Cartesian product of finitely generated projective modules is the sum
of their `ObjectCode`s. -/
lemma objectCode_prod (M N : FgProjCat R) :
    TauCeti.objectCode.{u} (fgProjOf (R := R) (M.obj × N.obj)) =
      TauCeti.objectCode.{u} M + TauCeti.objectCode.{u} N := by
  rw [← TauCeti.objectCode_biprod, objectCode_eq_iff_nonempty_linearEquiv, fgProjOf_obj]
  obtain ⟨e⟩ := biprod_obj_linearEquiv_prod M N
  exact ⟨e.symm⟩

/-- Adding any class to a nonzero class in `ObjectCode (FgProjCat R)` yields a nonzero class. -/
lemma add_ne_zero_of_ne_zero {x y : TauCeti.ObjectCode.{u} (FgProjCat R)}
    (h : x ≠ 0 ∨ y ≠ 0) : x + y ≠ 0 := by
  obtain ⟨M, rfl⟩ := TauCeti.objectCode_surjective x
  obtain ⟨N, rfl⟩ := TauCeti.objectCode_surjective y
  rw [← objectCode_prod, objectCode_ne_zero_iff_nontrivial]
  rcases h with hx | hy
  · have hM : Nontrivial M.obj := (objectCode_ne_zero_iff_nontrivial M).mp hx
    obtain ⟨a, b, hab⟩ := hM.exists_pair_ne
    exact ⟨⟨(a, 0), (b, 0), fun heq ↦ hab (congrArg Prod.fst heq)⟩⟩
  · have hN : Nontrivial N.obj := (objectCode_ne_zero_iff_nontrivial N).mp hy
    obtain ⟨a, b, hab⟩ := hN.exists_pair_ne
    exact ⟨⟨(0, a), (0, b), fun heq ↦ hab (congrArg Prod.snd heq)⟩⟩

variable (R) in
/-- The type of nonzero isomorphism classes of finitely generated projective left `R`-modules. -/
@[ext]
structure NonzeroFgProjClass : Type u where
  /-- The underlying nonzero isomorphism class in `ObjectCode`. -/
  val : TauCeti.ObjectCode.{u} (TauCeti.finiteProjectiveModules R).FullSubcategory
  /-- Proof that the underlying isomorphism class is nonzero. -/
  ne_zero : val ≠ 0

noncomputable instance : AddCommSemigroup (NonzeroFgProjClass R) where
  add x y := ⟨x.val + y.val, add_ne_zero_of_ne_zero (Or.inl x.ne_zero)⟩
  add_assoc x y z := NonzeroFgProjClass.ext (add_assoc x.val y.val z.val)
  add_comm x y := NonzeroFgProjClass.ext (add_comm x.val y.val)

@[simp]
lemma NonzeroFgProjClass.val_add (x y : NonzeroFgProjClass R) :
    (x + y).val = x.val + y.val := rfl

private lemma module_projective_fin_pi (c : ℕ) (M : Type u)
    [AddCommGroup M] [Module R M] [Module.Projective R M] :
    Module.Projective R (Fin c → M) :=
  Module.Projective.of_equiv' (DirectSum.linearEquivFunOnFintype R (Fin c) (fun _ ↦ M))

/-- The `c`-fold Cartesian power `Fin c → M.obj` as an object of `FgProjCat R`. -/
def fgProjFinPi (c : ℕ) (M : FgProjCat R) : FgProjCat R :=
  have : Module.Projective R (Fin c → M.obj) := module_projective_fin_pi (R := R) c M.obj
  fgProjOf (R := R) (Fin c → M.obj)

/-- The underlying module of `fgProjFinPi c M` is `Fin c → M.obj`. -/
lemma fgProjFinPi_obj (c : ℕ) (M : FgProjCat R) :
    (fgProjFinPi c M).obj = ModuleCat.of R (Fin c → M.obj) := by
  unfold fgProjFinPi fgProjOf; rfl

private lemma fgProj_fin_pi_linearEquiv_prod_succ (c : ℕ) (M : Type u)
    [AddCommGroup M] [Module R M] :
    Nonempty ((Fin (c + 1) → M) ≃ₗ[R] M × (Fin c → M)) := by
  let e : (Fin (c + 1) → M) ≃ₗ[R] M × (Fin c → M) :=
    { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
      invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := fun f ↦ by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j; simp
      right_inv := fun p ↦ by
        ext
        · simp
        · simp
      map_add' := fun f g ↦ by
        ext <;> simp
      map_smul' := fun r f ↦ by
        ext <;> simp }
  exact ⟨e⟩

/-- The `ObjectCode` of `fgProjFinPi c M` equals `c • objectCode M`. -/
lemma objectCode_fin_pi (c : ℕ) (M : FgProjCat R) :
    TauCeti.objectCode.{u} (fgProjFinPi c M) = c • TauCeti.objectCode.{u} M := by
  induction c with
  | zero =>
    rw [zero_smul, objectCode_eq_zero_iff_subsingleton, fgProjFinPi_obj]
    infer_instance
  | succ k ih =>
    calc TauCeti.objectCode.{u} (fgProjFinPi (k + 1) M)
        = TauCeti.objectCode.{u} (fgProjOf (R := R) (M.obj × (fgProjFinPi k M).obj)) := by
          rw [objectCode_eq_iff_nonempty_linearEquiv, fgProjFinPi_obj, fgProjOf_obj]
          change Nonempty ((Fin (k + 1) → M.obj) ≃ₗ[R] M.obj × (fgProjFinPi k M).obj)
          rw [fgProjFinPi_obj]
          exact fgProj_fin_pi_linearEquiv_prod_succ k M.obj
      _ = TauCeti.objectCode.{u} M + TauCeti.objectCode.{u} (fgProjFinPi k M) :=
          objectCode_prod M (fgProjFinPi k M)
      _ = TauCeti.objectCode.{u} M + k • TauCeti.objectCode.{u} M := by rw [ih]
      _ = k • TauCeti.objectCode.{u} M + TauCeti.objectCode.{u} M := add_comm _ _
      _ = (k + 1) • TauCeti.objectCode.{u} M := (succ_nsmul _ _).symm

private lemma directSum_fin_succ_linearEquiv (n : ℕ) (M : Fin (n + 1) → Type u)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    Nonempty ((⨁ i : Fin (n + 1), M i) ≃ₗ[R] M 0 × (⨁ i : Fin n, M i.succ)) := by
  let e1 := DirectSum.linearEquivFunOnFintype R (Fin (n + 1)) M
  let e3 := (DirectSum.linearEquivFunOnFintype R (Fin n) (fun i ↦ M i.succ)).symm
  let e2 : (∀ i : Fin (n + 1), M i) ≃ₗ[R] M 0 × (∀ i : Fin n, M i.succ) :=
    { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
      invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := fun f ↦ by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j; simp
      right_inv := fun p ↦ by
        rcases p with ⟨a, b⟩
        ext
        · simp
        · simp
      map_add' := fun f g ↦ by
        ext <;> simp
      map_smul' := fun r f ↦ by
        ext <;> simp }
  exact ⟨e1.trans (e2.trans (LinearEquiv.prodCongr (LinearEquiv.refl R (M 0)) e3))⟩

/-- The `ObjectCode` of a finite direct sum `⨁ i : Fin n, (P i).obj` is `∑ i, objectCode (P i)`. -/
lemma objectCode_directSum {n : ℕ} (P : Fin n → FgProjCat R) :
    TauCeti.objectCode.{u} (fgProjOf (R := R) (⨁ i : Fin n, (P i).obj)) =
      ∑ i : Fin n, TauCeti.objectCode.{u} (P i) := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty, objectCode_eq_zero_iff_subsingleton]
    rw [fgProjOf_obj]
    exact (DirectSum.linearEquivFunOnFintype R (Fin 0) (fun i ↦ (P i).obj)).toEquiv.subsingleton
  | succ k ih =>
    rw [Fin.sum_univ_succ, ← ih (fun i ↦ P i.succ), ← objectCode_prod,
      objectCode_eq_iff_nonempty_linearEquiv]
    rw [fgProjOf_obj, fgProjOf_obj]
    exact directSum_fin_succ_linearEquiv k (fun i ↦ (P i).obj)

/-- The underlying module of `TauCeti.finiteProjectiveModulesRegular R` is linearly isomorphic to
the regular left `R`-module `R`. -/
lemma regularModule_linearEquiv :
    Nonempty ((TauCeti.finiteProjectiveModulesRegular R).obj ≃ₗ[R] R) := by
  let P₀ : FgProjCat R := TauCeti.finiteProjectiveModulesRegular R
  let R₀ : ModuleCat.{u} R := ModuleCat.of R R
  let F := (TauCeti.finitePresentationModules R).ι ⋙
    (TauCeti.finiteProjectiveModules R).restrictedPreadditiveYoneda
  let G := (TauCeti.finitePresentationModules R).ι ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}
  let α : F ⋙ (evaluation (FgProjCat R)ᵒᵖ AddCommGrpCat.{u}).obj (Opposite.op P₀) ≅ G :=
    (Functor.isoWhiskerRight (TauCeti.finitePresentationEquivalenceModCompιIso R) _).symm ≪≫
      TauCeti.finitePresentationEquivalenceModCompEvaluationIso R
  let MP₀ : (TauCeti.finitePresentationModules R).FullSubcategory :=
    ⟨P₀.obj, TauCeti.finitePresentationModules_iff.mpr
      (Module.finitePresentation_of_projective R P₀.obj)⟩
  let MR₀ : (TauCeti.finitePresentationModules R).FullSubcategory :=
    ⟨R₀, TauCeti.finitePresentationModules_iff.mpr
      (Module.finitePresentation_of_projective R R₀)⟩
  let f : P₀.obj ⟶ R₀ :=
    (α.app MR₀).inv ((1 : R) : G.obj MR₀)
  let u : P₀.obj := (α.app MP₀).hom (𝟙 P₀.obj)
  let g : R₀ ⟶ P₀.obj :=
    ModuleCat.ofHom ((LinearMap.ringLmapEquivSelf R ℕ P₀.obj).symm u)
  have hfg : (α.app MR₀).hom f = ((1 : R) : G.obj MR₀) :=
    ConcreteCategory.congr_hom (α.app MR₀).inv_hom_id ((1 : R) : G.obj MR₀)
  have hf_comp : f ≫ g = 𝟙 P₀.obj := by
    have hinj : Function.Injective (α.app MP₀).hom := by
      intro x y hxy
      calc x = ((α.app MP₀).hom ≫ (α.app MP₀).inv) x :=
            (ConcreteCategory.congr_hom (α.app MP₀).hom_inv_id x).symm
        _ = (α.app MP₀).inv ((α.app MP₀).hom x) := rfl
        _ = (α.app MP₀).inv ((α.app MP₀).hom y) := congrArg _ hxy
        _ = y := ConcreteCategory.congr_hom (α.app MP₀).hom_inv_id y
    apply hinj
    have hnat := ConcreteCategory.congr_hom
      (α.hom.naturality (⟨g⟩ : MR₀ ⟶ MP₀)) f
    have h1 : (α.app MP₀).hom (f ≫ g) = g.hom ((α.app MR₀).hom f) := hnat
    rw [hfg] at h1
    have hg1 : g.hom (1 : R) = u := by
      change ((LinearMap.ringLmapEquivSelf R ℕ P₀.obj).symm u) (1 : R) = u
      simp
    exact h1.trans hg1
  have hg_comp : g ≫ f = 𝟙 R₀ := by
    have hnat := ConcreteCategory.congr_hom
      (α.hom.naturality (⟨f⟩ : MP₀ ⟶ MR₀)) (𝟙 P₀.obj)
    have hid_f : (𝟙 P₀.obj ≫ f : P₀.obj ⟶ R₀) = f := Category.id_comp f
    have h1 : (α.app MR₀).hom f = f.hom ((α.app MP₀).hom (𝟙 P₀.obj)) := by
      change (α.app MR₀).hom (𝟙 P₀.obj ≫ f : P₀.obj ⟶ R₀) =
        f.hom ((α.app MP₀).hom (𝟙 P₀.obj)) at hnat
      rwa [hid_f] at hnat
    have hfu : f.hom u = (1 : R) := h1.symm.trans hfg
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    have hg1 : g.hom (1 : R) = u := by
      change ((LinearMap.ringLmapEquivSelf R ℕ P₀.obj).symm u) (1 : R) = u
      simp
    change f.hom (g.hom (1 : R)) = (1 : R)
    rw [hg1, hfu]
  let hiso : P₀.obj ≅ R₀ := ⟨f, g, hf_comp, hg_comp⟩
  exact ⟨hiso.toLinearEquiv⟩

/-- Bridge between module isomorphisms `R^c ≃ₗ[R] ⨁ i, (P i)^{cs i}` and equations in
`ObjectCode (FgProjCat R)`. -/
lemma nonempty_linearEquiv_fin_directSum_iff_objectCode_eq
    {n : ℕ} (P : Fin n → FgProjCat R) (c : ℕ) (cs : Fin n → ℕ) :
    Nonempty ((Fin c → R) ≃ₗ[R] (⨁ i : Fin n, (Fin (cs i) → (P i).obj))) ↔
      c • TauCeti.objectCode.{u} (TauCeti.finiteProjectiveModulesRegular R) =
        ∑ i : Fin n, cs i • TauCeti.objectCode.{u} (P i) := by
  obtain ⟨eR⟩ := regularModule_linearEquiv (R := R)
  let Q : Fin n → FgProjCat R := fun i ↦ fgProjFinPi (cs i) (P i)
  have hL : c • TauCeti.objectCode.{u} (TauCeti.finiteProjectiveModulesRegular R) =
      TauCeti.objectCode.{u} (fgProjFinPi c (fgProjOf (R := R) R)) := by
    have h1 : TauCeti.objectCode.{u} (TauCeti.finiteProjectiveModulesRegular R) =
        TauCeti.objectCode.{u} (fgProjOf (R := R) R) :=
      objectCode_eq_iff_nonempty_linearEquiv.mpr ⟨eR⟩
    rw [h1, ← objectCode_fin_pi c (fgProjOf (R := R) R)]
  have hR : ∑ i : Fin n, cs i • TauCeti.objectCode.{u} (P i) =
      TauCeti.objectCode.{u} (fgProjOf (R := R) (⨁ i : Fin n, (Q i).obj)) := by
    rw [objectCode_directSum Q]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (objectCode_fin_pi (cs i) (P i)).symm
  rw [hL, hR, objectCode_eq_iff_nonempty_linearEquiv, fgProjFinPi_obj, fgProjOf_obj]
  have hL_eq : (fgProjOf (R := R) R).obj = ModuleCat.of R R := fgProjOf_obj (R := R) R
  let eL : (Fin c → R) ≃ₗ[R] (Fin c → (fgProjOf (R := R) R).obj) :=
    { toFun := fun f i ↦ f i
      invFun := fun f i ↦ f i
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hDS : Nonempty ((⨁ i : Fin n, (Q i).obj) ≃ₗ[R] (⨁ i : Fin n, (Fin (cs i) → (P i).obj))) := by
    let ePi : (∀ i : Fin n, (Q i).obj) ≃ₗ[R] (∀ i : Fin n, (Fin (cs i) → (P i).obj)) :=
      { toFun := fun f i ↦ f i
        invFun := fun f i ↦ f i
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact ⟨(DirectSum.linearEquivFunOnFintype R (Fin n) _).trans
      (ePi.trans (DirectSum.linearEquivFunOnFintype R (Fin n) _).symm)⟩
  obtain ⟨eDS⟩ := hDS
  exact ⟨fun ⟨e⟩ ↦ ⟨eL.symm.trans (e.trans eDS.symm)⟩, fun ⟨e⟩ ↦ ⟨eL.trans (e.trans eDS)⟩⟩

/-- Every finitely generated projective left `R`-module is a direct summand of a finite free module
`Fin c → R`. -/
lemma exists_fin_direct_summand (M : FgProjCat R) :
    ∃ (c : ℕ) (K : FgProjCat R), Nonempty ((Fin c → R) ≃ₗ[R] M.obj × K.obj) := by
  obtain ⟨c, π, hπ_surj⟩ := Module.Finite.exists_fin' R M.obj
  let Ksub : Submodule R (Fin c → R) := LinearMap.ker π
  obtain ⟨σ, hσ⟩ :=
    LinearMap.exists_rightInverse_of_surjective π (LinearMap.range_eq_top.mpr hπ_surj)
  have hsplit : Nonempty ((Ksub × M.obj) ≃ₗ[R] (Fin c → R)) :=
    ⟨lequivProdOfRightSplitExact (Submodule.subtype_injective Ksub)
      (Submodule.range_subtype Ksub) hσ⟩
  obtain ⟨e⟩ := hsplit
  let e' : (Fin c → R) ≃ₗ[R] M.obj × Ksub :=
    e.symm.trans (LinearEquiv.prodComm R Ksub M.obj)
  let s_map : (Fin c → R) →ₗ[R] Ksub :=
    (LinearMap.snd R M.obj Ksub).comp e'.toLinearMap
  let i_map : Ksub →ₗ[R] (Fin c → R) :=
    e'.symm.toLinearMap.comp (LinearMap.inr R M.obj Ksub)
  have hK_fin : Module.Finite R Ksub :=
    Module.Finite.of_surjective s_map
      ((LinearMap.snd_surjective (R := R) (M := M.obj) (M₂ := Ksub)).comp e'.surjective)
  have hsi : s_map.comp i_map = LinearMap.id := by
    ext x
    simp [s_map, i_map]
  have : Module.Projective R (Fin c → R) := inferInstance
  have hK_proj : Module.Projective R Ksub :=
    Module.Projective.of_split i_map s_map hsi
  exact ⟨c, fgProjOf (R := R) Ksub, ⟨e'⟩⟩

variable (R) in
/-- For a nontrivial ring `R`, the class of the regular module `R` in `NonzeroFgProjClass R`. -/
noncomputable def regularNonzeroClass [Nontrivial R] :
    NonzeroFgProjClass R :=
  ⟨TauCeti.objectCode.{u} (TauCeti.finiteProjectiveModulesRegular R), by
    rw [objectCode_ne_zero_iff_nontrivial]
    obtain ⟨eR⟩ := regularModule_linearEquiv (R := R)
    exact eR.toEquiv.nontrivial⟩

@[simp]
lemma regularNonzeroClass_val [Nontrivial R] :
    (regularNonzeroClass R).val =
      TauCeti.objectCode.{u} (TauCeti.finiteProjectiveModulesRegular R) := by
  unfold regularNonzeroClass; rfl

/-- Every nonzero finitely generated projective class divides some positive multiple of `[R]` in
the semigroup `Multiplicative (NonzeroFgProjClass R)`. -/
lemma exists_pos_isSemigroupDivisor_regular [Nontrivial R] (x : NonzeroFgProjClass R) :
    ∃ c : ℕ+,
      IsSemigroupDivisor (Multiplicative.ofAdd x)
        (semigroupPow (Multiplicative.ofAdd (regularNonzeroClass R)) c) := by
  obtain ⟨M, hM⟩ := TauCeti.objectCode_surjective x.val
  have hM_nontriv : Nontrivial M.obj :=
    (objectCode_ne_zero_iff_nontrivial M).mp (hM.symm ▸ x.ne_zero)
  obtain ⟨c, K, ⟨e⟩⟩ := exists_fin_direct_summand M
  have hc_pos : 0 < c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    subst hc0
    have hsub : Subsingleton (M.obj × K.obj) := e.symm.toEquiv.subsingleton
    obtain ⟨a, b, hab⟩ := hM_nontriv.exists_pair_ne
    exact hab (congrArg Prod.fst (Subsingleton.elim (a, (0 : K.obj)) (b, 0)))
  let c' : ℕ+ := ⟨c, hc_pos⟩
  have hcode : (c' : ℕ) • TauCeti.objectCode.{u} (TauCeti.finiteProjectiveModulesRegular R) =
      x.val + TauCeti.objectCode.{u} K := by
    obtain ⟨eR⟩ := regularModule_linearEquiv (R := R)
    have hreg : TauCeti.objectCode.{u} (TauCeti.finiteProjectiveModulesRegular R) =
        TauCeti.objectCode.{u} (fgProjOf (R := R) R) :=
      objectCode_eq_iff_nonempty_linearEquiv.mpr ⟨eR⟩
    rw [hreg, ← hM, ← objectCode_prod, ← objectCode_fin_pi, objectCode_eq_iff_nonempty_linearEquiv]
    exact ⟨e⟩
  have hpow_val : (Multiplicative.toAdd
      (semigroupPow (Multiplicative.ofAdd (regularNonzeroClass R)) c')).val =
      (c' : ℕ) • TauCeti.objectCode.{u} (TauCeti.finiteProjectiveModulesRegular R) := by
    induction c' using PNat.recOn with
    | one => simp
    | succ k ih =>
      rw [semigroupPow_succ, toAdd_mul, NonzeroFgProjClass.val_add, ih, toAdd_ofAdd,
        regularNonzeroClass_val, PNat.add_coe, PNat.one_coe, add_nsmul, one_nsmul]
  refine ⟨c', ?_⟩
  by_cases hK : TauCeti.objectCode.{u} K = 0
  · have hxeq : Multiplicative.toAdd
        (semigroupPow (Multiplicative.ofAdd (regularNonzeroClass R)) c') = x := by
      apply NonzeroFgProjClass.ext
      rw [hpow_val, hcode, hK, add_zero]
    have heq : semigroupPow (Multiplicative.ofAdd (regularNonzeroClass R)) c' =
        Multiplicative.ofAdd x := by
      simpa using congrArg Multiplicative.ofAdd hxeq
    rw [heq]
    exact isSemigroupDivisor_refl _
  · let kcls : NonzeroFgProjClass R := ⟨TauCeti.objectCode.{u} K, hK⟩
    have hxeq : Multiplicative.toAdd
        (semigroupPow (Multiplicative.ofAdd (regularNonzeroClass R)) c') = x + kcls := by
      apply NonzeroFgProjClass.ext
      rw [hpow_val, hcode, NonzeroFgProjClass.val_add]
    have heq : semigroupPow (Multiplicative.ofAdd (regularNonzeroClass R)) c' =
        Multiplicative.ofAdd x * Multiplicative.ofAdd kcls := by
      rw [← ofAdd_add]
      exact congrArg Multiplicative.ofAdd hxeq
    rw [heq]
    exact isSemigroupDivisor_mul_right _ _

end ProjectiveClasses

/-! ### 3. Main Criteria for Projective and Scaled Projective Rank Functions -/

section MainCriteria

/-- Generating condition on a set `X` of finitely generated projective left `R`-modules: every
member of `X` is nonzero, and every finitely generated projective left `R`-module is isomorphic to
a finite direct sum of members of `X` (`\label{T.proj}`). -/
def IsGeneratingProjSet (R : Type u) [Ring R]
    (X : Set (TauCeti.finiteProjectiveModules R).FullSubcategory) : Prop :=
  (∀ M ∈ X, Nontrivial M.obj) ∧
    ∀ M : (TauCeti.finiteProjectiveModules R).FullSubcategory,
      ∃ (n : ℕ) (P : Fin n → X), Nonempty (M.obj ≃ₗ[R] (⨁ i : Fin n, (P i).1.obj))

/-- Definitional equality for `IsGeneratingProjSet`. -/
lemma isGeneratingProjSet_def (R : Type u) [Ring R]
    (X : Set (TauCeti.finiteProjectiveModules R).FullSubcategory) :
    IsGeneratingProjSet R X =
      ((∀ M ∈ X, Nontrivial M.obj) ∧
        ∀ M : (TauCeti.finiteProjectiveModules R).FullSubcategory,
          ∃ (n : ℕ) (P : Fin n → X), Nonempty (M.obj ≃ₗ[R] (⨁ i : Fin n, (P i).1.obj))) := by
  unfold IsGeneratingProjSet; rfl

/-- Characterization of `IsGeneratingProjSet`. -/
lemma isGeneratingProjSet_iff {R : Type u} [Ring R]
    {X : Set (TauCeti.finiteProjectiveModules R).FullSubcategory} :
    IsGeneratingProjSet R X ↔
      (∀ M ∈ X, Nontrivial M.obj) ∧
        ∀ M : (TauCeti.finiteProjectiveModules R).FullSubcategory,
          ∃ (n : ℕ) (P : Fin n → X), Nonempty (M.obj ≃ₗ[R] (⨁ i : Fin n, (P i).1.obj)) := by
  unfold IsGeneratingProjSet; rfl

private lemma isCancelMul_multiplicative_nat : IsCancelMul (Multiplicative ℕ) := by
  have hL : IsLeftCancelMul (Multiplicative ℕ) :=
    ⟨fun a b c h ↦ by
      have hval := congrArg Multiplicative.toAdd h
      simp only [toAdd_mul] at hval
      exact Multiplicative.toAdd.injective (by omega)⟩
  have hR : IsRightCancelMul (Multiplicative ℕ) :=
    ⟨fun a b c h ↦ by
      have hval := congrArg Multiplicative.toAdd h
      simp only [toAdd_mul] at hval
      exact Multiplicative.toAdd.injective (by omega)⟩
  exact ⟨⟩

private lemma hasFiniteWeakDivisorsOn_multiplicative_nat_univ :
    HasFiniteWeakDivisorsOn (Multiplicative ℕ) Set.univ := by
  classical
  rw [hasFiniteWeakDivisorsOn_iff]
  intro A hA _
  by_cases hAne : A.Nonempty
  · let Af : Finset (Multiplicative ℕ) := hA.toFinset
    have hAf_ne : (Af.image Multiplicative.toAdd).Nonempty := by
      obtain ⟨a₀, ha₀⟩ := hAne
      exact ⟨Multiplicative.toAdd a₀, Finset.mem_image_of_mem _ (hA.mem_toFinset.mpr ha₀)⟩
    let M : ℕ := (Af.image Multiplicative.toAdd).sup' hAf_ne id
    have hle_M : ∀ a ∈ A, Multiplicative.toAdd a ≤ M := fun a ha ↦
      Finset.le_sup' (f := id) (Finset.mem_image_of_mem _ (hA.mem_toFinset.mpr ha))
    have hpow_le : ∀ (d : ℕ+) (t : Multiplicative ℕ),
        t ∈ semigroupPowSet A d → Multiplicative.toAdd t ≤ (d : ℕ) * M := by
      intro d
      induction d using PNat.recOn with
      | one =>
        intro t ht
        rw [semigroupPowSet_one] at ht
        simpa using hle_M t ht
      | succ k ih =>
        intro t ht
        rw [mem_semigroupPowSet_succ_iff] at ht
        rcases ht with ⟨x, hx, a, ha, rfl⟩
        have hx_le := ih x hx
        have ha_le := hle_M a ha
        rw [toAdd_mul, PNat.add_coe, PNat.one_coe, Nat.add_mul, one_mul]
        omega
    let boundSet : Finset (Multiplicative ℕ) :=
      (Finset.range (M + 1)).image Multiplicative.ofAdd
    refine boundSet.finite_toSet.subset ?_
    intro s hs
    rw [mem_weakDivisors_iff, isWeakDivisor_iff] at hs
    rcases hs with ⟨d, t, ht, hdiv⟩
    let sv : ℕ := Multiplicative.toAdd s
    let tv : ℕ := Multiplicative.toAdd t
    have hs_eq : s = Multiplicative.ofAdd sv := rfl
    have ht_eq : t = Multiplicative.ofAdd tv := rfl
    rw [hs_eq, semigroupPow_multiplicative, ht_eq, smul_eq_mul,
      isSemigroupDivisor_multiplicative_nat_iff] at hdiv
    have hdm : (d : ℕ) * sv ≤ (d : ℕ) * M := le_trans hdiv (hpow_le d t ht)
    have hs_le : sv ≤ M := Nat.le_of_mul_le_mul_left hdm d.pos
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨sv, Finset.mem_range.mpr (by omega), rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hAne, weakDivisors_empty]
    exact Set.finite_empty

private def generatingClassSet {R : Type u} [Ring R]
    (X : Set (FgProjCat R)) : Set (Multiplicative (NonzeroFgProjClass R)) :=
  {s | ∃ M ∈ X, (Multiplicative.toAdd s).val = TauCeti.objectCode.{u} M}

private lemma closure_generatingClassSet_eq_top {R : Type u} [Ring R]
    {X : Set (FgProjCat R)} (hX : IsGeneratingProjSet R X) :
    Subsemigroup.closure (generatingClassSet X) = ⊤ := by
  rw [eq_top_iff]
  intro s _
  let y : NonzeroFgProjClass R := Multiplicative.toAdd s
  have hs_eq : s = Multiplicative.ofAdd y := rfl
  obtain ⟨M, hM⟩ := TauCeti.objectCode_surjective y.val
  obtain ⟨n, P, ⟨e⟩⟩ := (isGeneratingProjSet_iff.mp hX).2 M
  have hsum : y.val = ∑ i : Fin n, TauCeti.objectCode.{u} (P i).1 := by
    rw [← hM, ← objectCode_directSum (fun i ↦ (P i).1), objectCode_eq_iff_nonempty_linearEquiv,
      fgProjOf_obj]
    exact ⟨e⟩
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    exact y.ne_zero hsum
  have hP_ne : ∀ i : Fin n, TauCeti.objectCode.{u} (P i).1 ≠ 0 := fun i ↦
    (objectCode_ne_zero_iff_nontrivial (P i).1).mpr
      ((isGeneratingProjSet_iff.mp hX).1 (P i).1 (P i).2)
  let cls : Fin n → NonzeroFgProjClass R := fun i ↦ ⟨TauCeti.objectCode.{u} (P i).1, hP_ne i⟩
  have hcls_mem : ∀ i : Fin n, Multiplicative.ofAdd (cls i) ∈ generatingClassSet X :=
    fun i ↦ ⟨(P i).1, (P i).2, rfl⟩
  have hind : ∀ (m : ℕ) (hm : 0 < m) (f : Fin m → NonzeroFgProjClass R),
      (∀ i, Multiplicative.ofAdd (f i) ∈ generatingClassSet X) →
      ∃ z : NonzeroFgProjClass R,
        z.val = ∑ i : Fin m, (f i).val ∧
        Multiplicative.ofAdd z ∈ Subsemigroup.closure (generatingClassSet X) := by
    intro m
    induction m with
    | zero => intro hm; omega
    | succ k ih =>
      intro _ f hf
      cases k with
      | zero =>
        refine ⟨f 0, ?_, Subsemigroup.subset_closure (hf 0)⟩
        simp
      | succ l =>
        obtain ⟨z', hz'_val, hz'_mem⟩ :=
          ih (Nat.succ_pos l) (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
        refine ⟨f 0 + z', ?_, ?_⟩
        · rw [NonzeroFgProjClass.val_add, hz'_val]
          exact (Fin.sum_univ_succ (fun i ↦ (f i).val)).symm
        · rw [ofAdd_add]
          exact Subsemigroup.mul_mem _ (Subsemigroup.subset_closure (hf 0)) hz'_mem
  obtain ⟨z, hz_val, hz_mem⟩ := hind n hn_pos cls hcls_mem
  have hyz : y = z := by
    apply NonzeroFgProjClass.ext
    rw [hsum, hz_val]
  rw [hs_eq, hyz]
  exact hz_mem

private noncomputable def regularMulHom (R : Type u) [Ring R] [Nontrivial R] :
    Multiplicative ℕ+ →ₙ* Multiplicative (NonzeroFgProjClass R) where
  toFun c := semigroupPow (Multiplicative.ofAdd (regularNonzeroClass R)) (Multiplicative.toAdd c)
  map_mul' c₁ c₂ :=
    semigroupPow_add (Multiplicative.ofAdd (regularNonzeroClass R))
      (Multiplicative.toAdd c₁) (Multiplicative.toAdd c₂)

private lemma regularMulHom_val {R : Type u} [Ring R] [Nontrivial R] (c : ℕ+) :
    (Multiplicative.toAdd (regularMulHom R (Multiplicative.ofAdd c))).val =
      (c : ℕ) • TauCeti.objectCode.{u} (TauCeti.finiteProjectiveModulesRegular R) := by
  change (Multiplicative.toAdd
    (semigroupPow (Multiplicative.ofAdd (regularNonzeroClass R)) c)).val = _
  induction c using PNat.recOn with
  | one => simp
  | succ k ih =>
    rw [semigroupPow_succ, toAdd_mul, NonzeroFgProjClass.val_add, ih, toAdd_ofAdd,
      regularNonzeroClass_val, PNat.add_coe, PNat.one_coe, add_nsmul, one_nsmul]

private lemma extend_mulHom_to_addMonoidHom {R : Type u} [Ring R]
    {M : Type*} [AddCommMonoid M]
    (φ : Multiplicative (NonzeroFgProjClass R) →ₙ* Multiplicative M) :
    ∃ ψ : TauCeti.ObjectCode.{u} (FgProjCat R) →+ M,
      ∀ x : NonzeroFgProjClass R, ψ x.val = Multiplicative.toAdd (φ (Multiplicative.ofAdd x)) := by
  classical
  let ψFun : TauCeti.ObjectCode.{u} (FgProjCat R) → M :=
    fun x ↦ if hx : x = 0 then 0 else Multiplicative.toAdd (φ (Multiplicative.ofAdd ⟨x, hx⟩))
  refine ⟨{
    toFun := ψFun
    map_zero' := by simp [ψFun]
    map_add' := fun x y ↦ by
      by_cases hx : x = 0
      · subst hx; simp [ψFun]
      · by_cases hy : y = 0
        · subst hy; simp [ψFun]
        · have hxy : x + y ≠ 0 := add_ne_zero_of_ne_zero (Or.inl hx)
          have hadd : (⟨x + y, hxy⟩ : NonzeroFgProjClass R) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
          have hmul := φ.map_mul (Multiplicative.ofAdd ⟨x, hx⟩) (Multiplicative.ofAdd ⟨y, hy⟩)
          rw [← ofAdd_add, ← hadd] at hmul
          have htoAdd := congrArg Multiplicative.toAdd hmul
          rw [toAdd_mul] at htoAdd
          simp [ψFun, hx, hy, hxy, htoAdd] }, fun x ↦ by simp [ψFun, x.ne_zero]⟩

private lemma freeSemigroup_lift_val_eq_sum_count {R : Type u} [Ring R]
    {n : ℕ} (x : Fin n → NonzeroFgProjClass R)
    (w : FreeSemigroup (Fin n)) :
    (Multiplicative.toAdd
      (FreeSemigroup.lift (fun i ↦ Multiplicative.ofAdd (x i)) w)).val =
      ∑ i : Fin n, (wordLetters w).count i • (x i).val := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a =>
    simp only [FreeSemigroup.lift_of, toAdd_ofAdd, wordLetters_of]
    have hsum : ∑ i : Fin n, ([a].count i) • (x i).val =
        ([a].count a) • (x a).val := by
      refine Finset.sum_eq_single a (fun b _ hba ↦ ?_) (fun ha ↦ (ha (Finset.mem_univ a)).elim)
      have hcnt : [a].count b = 0 := List.count_eq_zero.mpr (by simp [hba])
      rw [hcnt, zero_smul]
    rw [hsum]
    simp
  | ih2 a v _ ih =>
    rw [map_mul, FreeSemigroup.lift_of, toAdd_mul, NonzeroFgProjClass.val_add, toAdd_ofAdd, ih,
      wordLetters_mul, wordLetters_of]
    have hsum : ∑ i : Fin n, ([a] ++ wordLetters v).count i • (x i).val =
        ∑ i : Fin n, ([a].count i • (x i).val + (wordLetters v).count i • (x i).val) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [List.count_append, add_nsmul]
    rw [hsum, Finset.sum_add_distrib]
    congr 1
    have hsum_a : ∑ i : Fin n, ([a].count i) • (x i).val =
        ([a].count a) • (x a).val := by
      refine Finset.sum_eq_single a (fun b _ hba ↦ ?_) (fun ha ↦ (ha (Finset.mem_univ a)).elim)
      have hcnt : [a].count b = 0 := List.count_eq_zero.mpr (by simp [hba])
      rw [hcnt, zero_smul]
    rw [hsum_a]
    simp

private lemma freeSemigroup_lift_nat_eq_sum_count {n : ℕ}
    (t : Fin n → ℕ) (w : FreeSemigroup (Fin n)) :
    Multiplicative.toAdd (FreeSemigroup.lift (fun i ↦ Multiplicative.ofAdd (t i)) w) =
      ∑ i : Fin n, t i * (wordLetters w).count i := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a =>
    simp only [FreeSemigroup.lift_of, toAdd_ofAdd, wordLetters_of]
    have hsum : ∑ i : Fin n, t i * [a].count i = t a * [a].count a := by
      refine Finset.sum_eq_single a (fun b _ hba ↦ ?_) (fun ha ↦ (ha (Finset.mem_univ a)).elim)
      have hcnt : [a].count b = 0 := List.count_eq_zero.mpr (by simp [hba])
      rw [hcnt, mul_zero]
    rw [hsum]
    simp
  | ih2 a v _ ih =>
    rw [map_mul, FreeSemigroup.lift_of, toAdd_mul, toAdd_ofAdd, ih, wordLetters_mul,
      wordLetters_of]
    have hsum : ∑ i : Fin n, t i * ([a] ++ wordLetters v).count i =
        ∑ i : Fin n, (t i * [a].count i + t i * (wordLetters v).count i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [List.count_append, mul_add]
    rw [hsum, Finset.sum_add_distrib]
    congr 1
    have hsum_a : ∑ i : Fin n, t i * [a].count i = t a * [a].count a := by
      refine Finset.sum_eq_single a (fun b _ hba ↦ ?_) (fun ha ↦ (ha (Finset.mem_univ a)).elim)
      have hcnt : [a].count b = 0 := List.count_eq_zero.mpr (by simp [hba])
      rw [hcnt, mul_zero]
    rw [hsum_a]
    simp

private lemma freeSemigroup_lift_pnat_eq_sum_count {n : ℕ}
    (t : Fin n → ℕ+) (w : FreeSemigroup (Fin n)) :
    ((Multiplicative.toAdd (FreeSemigroup.lift (fun i ↦ Multiplicative.ofAdd (t i)) w) : ℕ+) : ℕ) =
      ∑ i : Fin n, (t i : ℕ) * (wordLetters w).count i := by
  let toNatHom : Multiplicative ℕ+ →ₙ* Multiplicative ℕ :=
    { toFun := fun z ↦ Multiplicative.ofAdd ((Multiplicative.toAdd z : ℕ+) : ℕ)
      map_mul' := fun z₁ z₂ ↦ by rw [← ofAdd_add, toAdd_mul, PNat.add_coe] }
  have hcomp : toNatHom (FreeSemigroup.lift (fun i ↦ Multiplicative.ofAdd (t i)) w) =
      FreeSemigroup.lift (fun i ↦ Multiplicative.ofAdd ((t i : ℕ+) : ℕ)) w := by
    induction w using FreeSemigroup.recOnMul with
    | ih1 a => simp [toNatHom]
    | ih2 a v ha ih =>
      rw [map_mul, map_mul, map_mul, ha, ih]
  have hval := congrArg Multiplicative.toAdd hcomp
  simpa [toNatHom] using hval.trans (freeSemigroup_lift_nat_eq_sum_count (fun i ↦ (t i : ℕ)) w)

private lemma not_scaledProjectiveRankFunction_of_subsingleton {R : Type u} [Ring R]
    [Subsingleton R] (m : ℕ+) (ρ : ScaledProjectiveRankFunction R m) : False := by
  have hreg0 : TauCeti.objectCode.{u} (TauCeti.finiteProjectiveModulesRegular R) = 0 := by
    rw [objectCode_eq_zero_iff_subsingleton]
    obtain ⟨eR⟩ := regularModule_linearEquiv (R := R)
    exact eR.toEquiv.subsingleton
  have h01 : (0 : divNatSubmonoid m) = oneMemDivNatSubmonoid m := by
    rw [← ρ.toAddMonoidHom.map_zero, ← hreg0, ρ.map_regular]
  have hq := congrArg (fun z : divNatSubmonoid m ↦ (z : ℚ)) h01
  simp at hq

private lemma subsingleton_empty_directSum_linearEquiv {R : Type u} [Ring R] [Subsingleton R]
    (X : Set (FgProjCat R)) :
    Nonempty ((Fin 1 → R) ≃ₗ[R]
      (⨁ i : Fin 0, (Fin (Fin.elim0 i) → (Fin.elim0 (α := X) i).1.obj))) :=
  have : Subsingleton (⨁ i : Fin 0, (Fin (Fin.elim0 i) → (Fin.elim0 (α := X) i).1.obj)) :=
    (DirectSum.linearEquivFunOnFintype R (Fin 0) _).toEquiv.subsingleton
  ⟨subsingletonLinearEquiv (R := R) _ _⟩

private lemma scaledProjectiveRankFunction_apply_iso {R : Type u} [Ring R] {m : ℕ+}
    (ρ : ScaledProjectiveRankFunction R m) {n : ℕ} (P : Fin n → FgProjCat R)
    (c : ℕ) (cs : Fin n → ℕ)
    (hiso : Nonempty ((Fin c → R) ≃ₗ[R] (⨁ i : Fin n, (Fin (cs i) → (P i).obj)))) :
    (m : ℕ) * c = ∑ i, divNatSubmonoidEquivNat m
      (ρ.toAddMonoidHom (TauCeti.objectCode.{u} (P i))) * cs i := by
  have hcode := (nonempty_linearEquiv_fin_directSum_iff_objectCode_eq P c cs).mp hiso
  let φ : TauCeti.ObjectCode.{u} (FgProjCat R) →+ ℕ :=
    (divNatSubmonoidEquivNat m).toAddMonoidHom.comp ρ.toAddMonoidHom
  have hφ_reg : φ (TauCeti.objectCode.{u} (TauCeti.finiteProjectiveModulesRegular R)) = (m : ℕ) :=
    by simp [φ, ρ.map_regular]
  have happ := congrArg φ hcode
  rw [map_nsmul, hφ_reg, smul_eq_mul, mul_comm c (m : ℕ), map_sum] at happ
  rw [happ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_nsmul, smul_eq_mul, mul_comm]
  rfl

private lemma word_relation_to_directSum_iso {R : Type u} [Ring R] [Nontrivial R]
    {X : Set (FgProjCat R)} (p : Multiplicative ℕ+) {n : ℕ}
    (w : FreeSemigroup (Fin n)) (x : Fin n → generatingClassSet X)
    (hw : FreeSemigroup.lift (fun i ↦ (x i : Multiplicative (NonzeroFgProjClass R))) w =
      regularMulHom R p) :
    ∃ P : Fin n → X,
      Nonempty ((Fin ((Multiplicative.toAdd p : ℕ+) : ℕ) → R) ≃ₗ[R]
        (⨁ i : Fin n, (Fin ((wordLetters w).count i) → (P i).1.obj))) := by
  choose P_fn hP_mem hP_code using fun i ↦ (x i).2
  let P : Fin n → X := fun i ↦ ⟨P_fn i, hP_mem i⟩
  let c : ℕ := ((Multiplicative.toAdd p : ℕ+) : ℕ)
  let cs : Fin n → ℕ := fun i ↦ (wordLetters w).count i
  refine ⟨P, (nonempty_linearEquiv_fin_directSum_iff_objectCode_eq (fun i ↦ (P i).1) c cs).mpr ?_⟩
  have hw_val := congrArg (fun z ↦ (Multiplicative.toAdd z).val) hw
  let x' : Fin n → NonzeroFgProjClass R := fun i ↦ Multiplicative.toAdd (x i).1
  have hx_eq : (fun i ↦ (x i : Multiplicative (NonzeroFgProjClass R))) =
      fun i ↦ Multiplicative.ofAdd (x' i) := rfl
  rw [hx_eq, freeSemigroup_lift_val_eq_sum_count] at hw_val
  have hp_eq : p = Multiplicative.ofAdd (Multiplicative.toAdd p) := rfl
  rw [hp_eq, regularMulHom_val] at hw_val
  rw [← hw_val]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact congrArg (cs i • ·) (hP_code i)

/-- Criterion for the existence of a `(1/m)ℕ`-valued projective rank function on an arbitrary
associative ring `R`: given a generating set `X` of nonzero finitely generated projective left
`R`-modules, `R` admits a `(1/m)ℕ`-valued projective rank function if and only if for every module
isomorphism `R^c ≃ₗ[R] ⨁ i, (P i)^{cs i}` with `P i ∈ X`, `m * c` is a `ℕ`-linear combination of
the exponents `cs i` (`smgp_map.tex`, Section 2). -/
theorem exists_scaledProjectiveRankFunction_iff
    {R : Type u} [Ring R] (m : ℕ+)
    (X : Set (TauCeti.finiteProjectiveModules R).FullSubcategory)
    (hX : IsGeneratingProjSet R X) :
    Nonempty (ScaledProjectiveRankFunction R m) ↔
      ∀ (n : ℕ) (P : Fin n → X) (c : ℕ) (cs : Fin n → ℕ),
        Nonempty ((Fin c → R) ≃ₗ[R] (⨁ i : Fin n, (Fin (cs i) → (P i).1.obj))) →
          ∃ t : Fin n → ℕ, (m : ℕ) * c = ∑ i, t i * cs i := by
  by_cases hR : Subsingleton R
  · constructor
    · rintro ⟨ρ⟩
      exact (not_scaledProjectiveRankFunction_of_subsingleton m ρ).elim
    · intro hcond
      obtain ⟨t, ht⟩ := hcond 0 Fin.elim0 1 Fin.elim0 (subsingleton_empty_directSum_linearEquiv X)
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_one] at ht
      exact (Nat.ne_of_gt m.pos ht).elim
  · have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
    constructor
    · rintro ⟨ρ⟩ n P c cs hiso
      exact ⟨_, scaledProjectiveRankFunction_apply_iso ρ (fun i ↦ (P i).1) c cs hiso⟩
    · intro hcond
      let g : Multiplicative ℕ+ →ₙ* Multiplicative ℕ :=
        { toFun := fun c ↦ Multiplicative.ofAdd ((m : ℕ) * ((Multiplicative.toAdd c : ℕ+) : ℕ))
          map_mul' := fun c₁ c₂ ↦ by
            rw [← ofAdd_add, toAdd_mul, PNat.add_coe, mul_add] }
      have hcanc : IsCancelMul (Multiplicative ℕ) := isCancelMul_multiplicative_nat
      have hpwr : IsPowerCancellative (Multiplicative ℕ) := isPowerCancellative_multiplicative_nat
      have hfin : HasFiniteWeakDivisorsOn (Multiplicative ℕ) (Set.range g) :=
        hasFiniteWeakDivisorsOn_multiplicative_nat_univ.of_univ (Set.range g)
      have hdiv : ∀ s : Multiplicative (NonzeroFgProjClass R),
          ∃ p : Multiplicative ℕ+, IsSemigroupDivisor s (regularMulHom R p) := fun s ↦ by
        obtain ⟨c, hc⟩ := exists_pos_isSemigroupDivisor_regular (Multiplicative.toAdd s)
        exact ⟨Multiplicative.ofAdd c, hc⟩
      have hreal : IsSingleRelationRealizable (regularMulHom R) g (generatingClassSet X) := by
        classical
        rw [isSingleRelationRealizable_iff]
        intro p n w x hw
        obtain ⟨P, hiso⟩ := word_relation_to_directSum_iso p w x hw
        obtain ⟨t, ht⟩ := hcond n P ((Multiplicative.toAdd p : ℕ+) : ℕ)
          (fun i ↦ (wordLetters w).count i) hiso
        refine ⟨fun i ↦ Multiplicative.ofAdd (t i), ?_⟩
        apply Multiplicative.toAdd.injective
        rw [freeSemigroup_lift_nat_eq_sum_count]
        exact ht.symm
      obtain ⟨h_hom, hcomp⟩ :=
        (@exists_mulHom_comp_eq_iff _ _ _ _ _ _ (regularMulHom R) g (generatingClassSet X)
          (closure_generatingClassSet_eq_top hX) hdiv hcanc hpwr hfin).mp hreal
      obtain ⟨ψ, hψ⟩ := extend_mulHom_to_addMonoidHom h_hom
      refine ⟨{
        toAddMonoidHom := (divNatSubmonoidEquivNat m).symm.toAddMonoidHom.comp ψ
        map_regular := by
          apply (divNatSubmonoidEquivNat m).injective
          simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
            divNatSubmonoidEquivNat_oneMem, AddEquiv.apply_symm_apply]
          have h1 := hψ (regularNonzeroClass R)
          rw [regularNonzeroClass_val] at h1
          rw [h1]
          have hc1 : (h_hom.comp (regularMulHom R)) (Multiplicative.ofAdd (1 : ℕ+)) =
              g (Multiplicative.ofAdd (1 : ℕ+)) := by rw [hcomp]
          have hc2 := congrArg Multiplicative.toAdd hc1
          dsimp [g, regularMulHom] at hc2
          simpa using hc2 }⟩

/-- Criterion for the existence of a nondegenerate `(1/m)ℕ`-valued projective rank function on an
arbitrary associative ring `R`: given a generating set `X` of nonzero finitely generated projective
left `R`-modules, `R` admits a nondegenerate `(1/m)ℕ`-valued projective rank function if and only
if for every module isomorphism `R^c ≃ₗ[R] ⨁ i, (P i)^{cs i}` with `P i ∈ X`, `m * c` is a linear
combination of `cs i` with *positive* integer coefficients
(`smgp_map.tex`, Section 2). -/
theorem exists_nondegenerate_scaledProjectiveRankFunction_iff
    {R : Type u} [Ring R] (m : ℕ+)
    (X : Set (TauCeti.finiteProjectiveModules R).FullSubcategory)
    (hX : IsGeneratingProjSet R X) :
    (∃ ρ : ScaledProjectiveRankFunction R m, ρ.IsNondegenerate) ↔
      ∀ (n : ℕ) (P : Fin n → X) (c : ℕ) (cs : Fin n → ℕ),
        Nonempty ((Fin c → R) ≃ₗ[R] (⨁ i : Fin n, (Fin (cs i) → (P i).1.obj))) →
          ∃ t : Fin n → ℕ, (∀ i, 0 < t i) ∧ (m : ℕ) * c = ∑ i, t i * cs i := by
  by_cases hR : Subsingleton R
  · constructor
    · rintro ⟨ρ, _⟩
      exact (not_scaledProjectiveRankFunction_of_subsingleton m ρ).elim
    · intro hcond
      obtain ⟨t, _, ht⟩ :=
        hcond 0 Fin.elim0 1 Fin.elim0 (subsingleton_empty_directSum_linearEquiv X)
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_one] at ht
      exact (Nat.ne_of_gt m.pos ht).elim
  · have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
    constructor
    · rintro ⟨ρ, hρ⟩ n P c cs hiso
      refine ⟨_, fun i ↦ ?_, scaledProjectiveRankFunction_apply_iso ρ (fun i ↦ (P i).1) c cs hiso⟩
      have hPi_nontriv : Nontrivial (P i).1.obj :=
        (isGeneratingProjSet_iff.mp hX).1 (P i).1 (P i).2
      have hpos_rat := ScaledProjectiveRankFunction.isNondegenerate_iff.mp hρ (P i).1 hPi_nontriv
      exact (coe_pos_iff_divNatSubmonoidEquivNat_pos m _).mp hpos_rat
    · intro hcond
      let g : Multiplicative ℕ+ →ₙ* Multiplicative ℕ+ :=
        { toFun := fun c ↦ Multiplicative.ofAdd (m * Multiplicative.toAdd c)
          map_mul' := fun c₁ c₂ ↦ by
            rw [← ofAdd_add, toAdd_mul, mul_add] }
      have hcanc : IsCancelMul (Multiplicative ℕ+) := isCancelMul_multiplicative_pnat
      have hpwr : IsPowerCancellative (Multiplicative ℕ+) := isPowerCancellative_multiplicative_pnat
      have hfin : HasFiniteWeakDivisorsOn (Multiplicative ℕ+) (Set.range g) :=
        hasFiniteWeakDivisorsOn_multiplicative_pnat_univ.of_univ (Set.range g)
      have hdiv : ∀ s : Multiplicative (NonzeroFgProjClass R),
          ∃ p : Multiplicative ℕ+, IsSemigroupDivisor s (regularMulHom R p) := fun s ↦ by
        obtain ⟨c, hc⟩ := exists_pos_isSemigroupDivisor_regular (Multiplicative.toAdd s)
        exact ⟨Multiplicative.ofAdd c, hc⟩
      have hreal : IsSingleRelationRealizable (regularMulHom R) g (generatingClassSet X) := by
        classical
        rw [isSingleRelationRealizable_iff]
        intro p n w x hw
        obtain ⟨P, hiso⟩ := word_relation_to_directSum_iso p w x hw
        obtain ⟨t, ht_pos, ht⟩ := hcond n P ((Multiplicative.toAdd p : ℕ+) : ℕ)
          (fun i ↦ (wordLetters w).count i) hiso
        let tp : Fin n → ℕ+ := fun i ↦ ⟨t i, ht_pos i⟩
        refine ⟨fun i ↦ Multiplicative.ofAdd (tp i), ?_⟩
        apply Multiplicative.toAdd.injective
        apply PNat.eq
        rw [freeSemigroup_lift_pnat_eq_sum_count]
        exact ht.symm
      obtain ⟨h_hom, hcomp⟩ :=
        (@exists_mulHom_comp_eq_iff _ _ _ _ _ _ (regularMulHom R) g (generatingClassSet X)
          (closure_generatingClassSet_eq_top hX) hdiv hcanc hpwr hfin).mp hreal
      let toNatHom : Multiplicative ℕ+ →ₙ* Multiplicative ℕ :=
        { toFun := fun z ↦ Multiplicative.ofAdd ((Multiplicative.toAdd z : ℕ+) : ℕ)
          map_mul' := fun z₁ z₂ ↦ by
            rw [← ofAdd_add, toAdd_mul, PNat.add_coe] }
      obtain ⟨ψ, hψ⟩ := extend_mulHom_to_addMonoidHom (toNatHom.comp h_hom)
      let ρ : ScaledProjectiveRankFunction R m :=
        { toAddMonoidHom := (divNatSubmonoidEquivNat m).symm.toAddMonoidHom.comp ψ
          map_regular := by
            apply (divNatSubmonoidEquivNat m).injective
            simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
              divNatSubmonoidEquivNat_oneMem, AddEquiv.apply_symm_apply]
            have h1 := hψ (regularNonzeroClass R)
            rw [regularNonzeroClass_val] at h1
            rw [h1]
            have hc1 : (h_hom.comp (regularMulHom R)) (Multiplicative.ofAdd (1 : ℕ+)) =
                g (Multiplicative.ofAdd (1 : ℕ+)) := by rw [hcomp]
            have hc2 := congrArg (fun z ↦ ((Multiplicative.toAdd z : ℕ+) : ℕ)) hc1
            dsimp [g, regularMulHom, toNatHom] at hc2 ⊢
            simpa using hc2 }
      refine ⟨ρ, ?_⟩
      rw [ScaledProjectiveRankFunction.isNondegenerate_iff_pos_of_ne_zero]
      intro x hx
      rw [coe_pos_iff_divNatSubmonoidEquivNat_pos]
      simp only [ρ, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.apply_symm_apply]
      have hx_val := hψ ⟨x, hx⟩
      change 0 < ψ (⟨x, hx⟩ : NonzeroFgProjClass R).val
      rw [hx_val]
      exact (Multiplicative.toAdd (h_hom (Multiplicative.ofAdd ⟨x, hx⟩))).pos

/-- Criterion for the existence of a `ℕ`-valued projective rank function (`\label{T.proj}`, part 1):
given an associative ring `R` and a generating set `X` of nonzero finitely generated projective
left `R`-modules, `R` admits a projective rank function if and only if for every module isomorphism
`R^c ≃ₗ[R] ⨁ i, (P i)^{cs i}` with `P i ∈ X`, `c` is a `ℕ`-linear combination of `cs i`. -/
theorem exists_projectiveRankFunction_iff
    {R : Type u} [Ring R]
    (X : Set (TauCeti.finiteProjectiveModules R).FullSubcategory)
    (hX : IsGeneratingProjSet R X) :
    Nonempty (ProjectiveRankFunction R) ↔
      ∀ (n : ℕ) (P : Fin n → X) (c : ℕ) (cs : Fin n → ℕ),
        Nonempty ((Fin c → R) ≃ₗ[R] (⨁ i : Fin n, (Fin (cs i) → (P i).1.obj))) →
          ∃ t : Fin n → ℕ, c = ∑ i, t i * cs i := by
  rw [← Equiv.nonempty_congr (scaledProjectiveRankFunctionOneEquiv R),
    exists_scaledProjectiveRankFunction_iff 1 X hX]
  simp only [PNat.one_coe, one_mul]

/-- Criterion for the existence of a nondegenerate `ℕ`-valued projective rank function
(`\label{T.proj}`, part 2): given an associative ring `R` and a generating set `X` of nonzero
finitely generated projective left `R`-modules, `R` admits a nondegenerate projective rank function
if and only if for every module isomorphism `R^c ≃ₗ[R] ⨁ i, (P i)^{cs i}` with `P i ∈ X`, `c` is a
linear combination of `cs i` with positive integer coefficients. -/
theorem exists_nondegenerate_projectiveRankFunction_iff
    {R : Type u} [Ring R]
    (X : Set (TauCeti.finiteProjectiveModules R).FullSubcategory)
    (hX : IsGeneratingProjSet R X) :
    (∃ ρ : ProjectiveRankFunction R, ρ.IsNondegenerate) ↔
      ∀ (n : ℕ) (P : Fin n → X) (c : ℕ) (cs : Fin n → ℕ),
        Nonempty ((Fin c → R) ≃ₗ[R] (⨁ i : Fin n, (Fin (cs i) → (P i).1.obj))) →
          ∃ t : Fin n → ℕ, (∀ i, 0 < t i) ∧ c = ∑ i, t i * cs i := by
  have hequiv : (∃ ρ : ProjectiveRankFunction R, ρ.IsNondegenerate) ↔
      (∃ ρ : ScaledProjectiveRankFunction R 1, ρ.IsNondegenerate) := by
    constructor
    · rintro ⟨ρ, hρ⟩
      refine ⟨(scaledProjectiveRankFunctionOneEquiv R).symm ρ, ?_⟩
      rw [← scaledProjectiveRankFunctionOneEquiv_isNondegenerate_iff,
        Equiv.apply_symm_apply]
      exact hρ
    · rintro ⟨ρ, hρ⟩
      exact ⟨scaledProjectiveRankFunctionOneEquiv R ρ,
        (scaledProjectiveRankFunctionOneEquiv_isNondegenerate_iff ρ).mpr hρ⟩
  rw [hequiv, exists_nondegenerate_scaledProjectiveRankFunction_iff 1 X hX]
  simp only [PNat.one_coe, one_mul]

end MainCriteria

/-! ### 4. Counterexample for `P = ℕ` and Non-Vacuity Witness over `ℚ` -/

section CounterexampleAndNonVacuity

/-- The `ℚ`-dimension map on isomorphism classes of finitely generated projective `ℚ`-modules. -/
noncomputable def ratFinrankHom : TauCeti.ObjectCode.{0} (FgProjCat ℚ) →+ ℕ where
  toFun x := Module.finrank ℚ (Function.surjInv TauCeti.objectCode_surjective x).obj
  map_zero' := by
    have hcode : TauCeti.objectCode.{0}
        (Function.surjInv TauCeti.objectCode_surjective (0 : TauCeti.ObjectCode.{0} (FgProjCat ℚ)))
        = 0 :=
      Function.surjInv_eq TauCeti.objectCode_surjective 0
    have hsub : Subsingleton
        (Function.surjInv TauCeti.objectCode_surjective
          (0 : TauCeti.ObjectCode.{0} (FgProjCat ℚ))).obj :=
      (objectCode_eq_zero_iff_subsingleton _).mp hcode
    exact Module.finrank_zero_of_subsingleton
  map_add' x y := by
    let Mx := Function.surjInv TauCeti.objectCode_surjective x
    let My := Function.surjInv TauCeti.objectCode_surjective y
    let Mxy := Function.surjInv TauCeti.objectCode_surjective (x + y)
    have hx : TauCeti.objectCode.{0} Mx = x := Function.surjInv_eq TauCeti.objectCode_surjective x
    have hy : TauCeti.objectCode.{0} My = y := Function.surjInv_eq TauCeti.objectCode_surjective y
    have hxy : TauCeti.objectCode.{0} Mxy = x + y :=
      Function.surjInv_eq TauCeti.objectCode_surjective (x + y)
    have hprod : TauCeti.objectCode.{0} Mxy =
        TauCeti.objectCode.{0} (fgProjOf (R := ℚ) (Mx.obj × My.obj)) := by
      rw [hxy, objectCode_prod, hx, hy]
    obtain ⟨e⟩ := objectCode_eq_iff_nonempty_linearEquiv.mp hprod
    rw [fgProjOf_obj] at e
    calc Module.finrank ℚ Mxy.obj
        = Module.finrank ℚ (Mx.obj × My.obj) := e.finrank_eq
      _ = Module.finrank ℚ Mx.obj + Module.finrank ℚ My.obj := Module.finrank_prod

@[simp]
lemma ratFinrankHom_objectCode (M : FgProjCat ℚ) :
    ratFinrankHom (TauCeti.objectCode.{0} M) = Module.finrank ℚ M.obj := by
  change Module.finrank ℚ
    (Function.surjInv TauCeti.objectCode_surjective (TauCeti.objectCode.{0} M)).obj = _
  have hcode : TauCeti.objectCode.{0}
      (Function.surjInv TauCeti.objectCode_surjective (TauCeti.objectCode.{0} M)) =
      TauCeti.objectCode.{0} M :=
    Function.surjInv_eq TauCeti.objectCode_surjective _
  obtain ⟨e⟩ := objectCode_eq_iff_nonempty_linearEquiv.mp hcode
  exact e.finrank_eq

/-- Concrete `ℕ`-valued projective rank function on `ℚ` given by vector-space dimension. -/
noncomputable def ratProjectiveRankFunction : ProjectiveRankFunction ℚ where
  toAddMonoidHom := ratFinrankHom
  map_regular := by
    rw [ratFinrankHom_objectCode]
    obtain ⟨eR⟩ := regularModule_linearEquiv (R := ℚ)
    rw [eR.finrank_eq]
    exact Module.finrank_self ℚ

/-- `ratProjectiveRankFunction` is nondegenerate. -/
lemma ratProjectiveRankFunction_isNondegenerate : ratProjectiveRankFunction.IsNondegenerate := by
  rw [ProjectiveRankFunction.isNondegenerate_iff]
  intro M hM
  change 0 < ratFinrankHom (TauCeti.objectCode.{0} M)
  rw [ratFinrankHom_objectCode]
  exact Module.finrank_pos_iff.mpr hM

/-- Counterexample showing that over `R = ℚ`, there is no semigroup homomorphism from
`Multiplicative ℕ` (including `0`) to `Multiplicative (NonzeroFgProjClass ℚ)` sending `1` to `[ℚ]`
(justifying `P = ℕ+` in the proof of `\label{T.proj}`). -/
theorem no_mulHom_nat_to_nonzeroFgProj_rat :
    ¬ ∃ f : Multiplicative ℕ →ₙ* Multiplicative (NonzeroFgProjClass ℚ),
      f (Multiplicative.ofAdd 1) = Multiplicative.ofAdd (regularNonzeroClass ℚ) := by
  rintro ⟨f, hf1⟩
  have h01 : f (Multiplicative.ofAdd 0 * Multiplicative.ofAdd 1) = f (Multiplicative.ofAdd 1) := by
    rw [← ofAdd_add, zero_add]
  rw [map_mul, hf1] at h01
  have hval := congrArg (fun z ↦ ratFinrankHom (Multiplicative.toAdd z).val) h01
  rw [toAdd_mul, NonzeroFgProjClass.val_add, map_add, toAdd_ofAdd, regularNonzeroClass_val] at hval
  have hreg_dim : ratFinrankHom (TauCeti.objectCode.{0} (TauCeti.finiteProjectiveModulesRegular ℚ))
      = 1 := ratProjectiveRankFunction.map_regular
  rw [hreg_dim] at hval
  let x0 : NonzeroFgProjClass ℚ := Multiplicative.toAdd (f (Multiplicative.ofAdd 0))
  obtain ⟨M0, hM0⟩ := TauCeti.objectCode_surjective x0.val
  have hM0_nontriv : Nontrivial M0.obj :=
    (objectCode_ne_zero_iff_nontrivial M0).mp (hM0.symm ▸ x0.ne_zero)
  have hpos : 0 < ratFinrankHom x0.val := by
    rw [← hM0, ratFinrankHom_objectCode]
    exact Module.finrank_pos_iff.mpr hM0_nontriv
  change ratFinrankHom x0.val + 1 = 1 at hval
  omega

/-- Non-vacuity witness for `exists_projectiveRankFunction_iff` and
`exists_nondegenerate_projectiveRankFunction_iff` over `R = ℚ` with
`X = {TauCeti.finiteProjectiveModulesRegular ℚ}`. -/
theorem nonvacuity_projectiveRank_rat :
    let X : Set (FgProjCat ℚ) := {TauCeti.finiteProjectiveModulesRegular ℚ}
    IsGeneratingProjSet ℚ X ∧
      ∃ ρ : ProjectiveRankFunction ℚ, ρ.IsNondegenerate := by
  intro X
  refine ⟨?_, ⟨ratProjectiveRankFunction, ratProjectiveRankFunction_isNondegenerate⟩⟩
  rw [isGeneratingProjSet_iff]
  obtain ⟨eR⟩ := regularModule_linearEquiv (R := ℚ)
  refine ⟨?_, ?_⟩
  · intro M hM
    rw [Set.mem_singleton_iff] at hM
    subst hM
    exact eR.toEquiv.nontrivial
  · intro M
    let b := Module.Free.chooseBasis ℚ M.obj
    let n : ℕ := Fintype.card (Module.Free.ChooseBasisIndex ℚ M.obj)
    let e_idx : Module.Free.ChooseBasisIndex ℚ M.obj ≃ Fin n := Fintype.equivFin _
    let e1 : M.obj ≃ₗ[ℚ] (Fin n → ℚ) := (b.reindex e_idx).equivFun
    let P : Fin n → X := fun _ ↦ ⟨TauCeti.finiteProjectiveModulesRegular ℚ, rfl⟩
    let e2 : (Fin n → ℚ) ≃ₗ[ℚ] (∀ i : Fin n, (P i).1.obj) :=
      LinearEquiv.piCongrRight fun _ ↦ eR.symm
    let e3 : (∀ i : Fin n, (P i).1.obj) ≃ₗ[ℚ] (⨁ i : Fin n, (P i).1.obj) :=
      (DirectSum.linearEquivFunOnFintype ℚ (Fin n) (fun i ↦ (P i).1.obj)).symm
    exact ⟨n, P, ⟨e1.trans (e2.trans e3)⟩⟩

end CounterexampleAndNonVacuity

end Papers.arxiv_2603_20628
