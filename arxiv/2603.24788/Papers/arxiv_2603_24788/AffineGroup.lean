module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swastik Kopparty, Itzhak Tamo, "Algebraic
   Expander Codes", arXiv:2603.24788 (v1), https://arxiv.org/abs/2603.24788. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Field.Defs

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots

/-!
# Affine Group $\mathrm{AGL}(1, \mathbb{F})$, Regular Orbit, and Invariant Polynomials

This module formalizes Section 2.1 (and the regular orbit identification of Section 2.5) of
Swastik Kopparty and Itzhak Tamo, *Algebraic Expander Codes* (`arXiv:2603.24788v1`):

- **Affine group $\mathrm{AGL}(1, \mathbb{F})$ and subgroups** (Section 2.1): `affineMap`,
  `translationHom`, `translationSubgroup`, `scalingHom`, `scalingSubgroup`, and
  `disjoint_translationSubgroup_scalingSubgroup`.
- **Regular orbit $\Omega$** (Sections 2.1 & 2.5): `card_fixedPoints_le_one`,
  `exists_trivial_stabilizer`, `orbit`, and `orbitEquiv : A ≃ orbit A α`.
- **Invariant polynomials** (Section 2.1): `IsInvariantPoly`, `affineToPoly`,
  `isInvariantPoly_prod_affineToPoly`, `annihilatorPoly U`, `scalingPoly V`, and their invariance,
  monicity, and degree formulas.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2603_24788

open Polynomial

/-! ### Section 2.1: Affine Group $\mathrm{AGL}(1, \mathbb{F})$ and Subgroups -/

section AffineGroup

variable {F : Type*} [Field F]

/-- The affine transformation `x ↦ a * x + b` in `AGL(1, F) = (F ≃ᵃ[F] F)`. -/
def affineMap (b : F) (a : Fˣ) : F ≃ᵃ[F] F where
  toEquiv := (Equiv.mulLeft₀ (a : F) a.ne_zero).trans (Equiv.addRight b)
  linear :=
    { toFun := fun v ↦ (a : F) * v, map_add' := fun v₁ v₂ ↦ mul_add (a : F) v₁ v₂
      map_smul' := fun c v ↦ by simp [mul_left_comm], invFun := fun v ↦ ((a⁻¹ : Fˣ) : F) * v
      left_inv := fun v ↦ by simp, right_inv := fun v ↦ by simp }
  map_vadd' p v := by change (a : F) * (v + p) + b = (a : F) * v + ((a : F) * p + b); ring

/-- Explicit constructor equation for `affineMap`. -/
theorem affineMap_def (b : F) (a : Fˣ) :
    affineMap b a =
      { toEquiv := (Equiv.mulLeft₀ (a : F) a.ne_zero).trans (Equiv.addRight b)
        linear :=
          { toFun := fun v ↦ (a : F) * v, map_add' := fun v₁ v₂ ↦ mul_add (a : F) v₁ v₂
            map_smul' := fun c v ↦ by simp [mul_left_comm]
            invFun := fun v ↦ ((a⁻¹ : Fˣ) : F) * v
            left_inv := fun v ↦ by simp, right_inv := fun v ↦ by simp }
        map_vadd' := fun p v ↦ by
          change (a : F) * (v + p) + b = (a : F) * v + ((a : F) * p + b); ring } := (rfl)

/-- Pointwise evaluation of `affineMap b a` at `x : F`. -/
@[simp]
theorem affineMap_apply (b : F) (a : Fˣ) (x : F) : affineMap b a x = (a : F) * x + b := (rfl)

/-- `affineMap 0 1` is the identity element of `F ≃ᵃ[F] F`. -/
@[simp]
theorem affineMap_one : affineMap (0 : F) (1 : Fˣ) = 1 := by ext x; simp

/-- Multiplication law in `AGL(1, F)`: `(x ↦ a₁ * x + b₁) ∘ (x ↦ a₂ * x + b₂)`. -/
theorem affineMap_mul (b₁ : F) (a₁ : Fˣ) (b₂ : F) (a₂ : Fˣ) :
    affineMap b₁ a₁ * affineMap b₂ a₂ = affineMap (b₁ + (a₁ : F) * b₂) (a₁ * a₂) := by
  ext x; change affineMap b₁ a₁ (affineMap b₂ a₂ x) = _
  simp only [affineMap_apply, Units.val_mul]; ring

/-- Inverse formula in `AGL(1, F)`. -/
theorem affineMap_inv (b : F) (a : Fˣ) :
    (affineMap b a)⁻¹ = affineMap (-((a⁻¹ : Fˣ) : F) * b) a⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, affineMap_mul]; simp

/-- Two affine maps `affineMap b₁ a₁` and `affineMap b₂ a₂` agree iff `b₁ = b₂` and `a₁ = a₂`. -/
theorem affineMap_inj {b₁ b₂ : F} {a₁ a₂ : Fˣ} :
    affineMap b₁ a₁ = affineMap b₂ a₂ ↔ b₁ = b₂ ∧ a₁ = a₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hb, ha⟩ ↦ by rw [hb, ha]⟩
  have h0 : affineMap b₁ a₁ 0 = affineMap b₂ a₂ 0 := congrFun (congrArg DFunLike.coe h) 0
  have h1 : affineMap b₁ a₁ 1 = affineMap b₂ a₂ 1 := congrFun (congrArg DFunLike.coe h) 1
  simp only [affineMap_apply, mul_zero, zero_add, mul_one] at h0 h1
  refine ⟨h0, Units.ext ?_⟩
  calc (a₁ : F) = (a₁ : F) + b₁ - b₁ := by ring
    _ = (a₂ : F) + b₂ - b₂ := by rw [h1, h0]
    _ = (a₂ : F) := by ring

/-- Every element of `F ≃ᵃ[F] F` has the form `affineMap b a` for unique `b : F` and `a : Fˣ`. -/
theorem exists_affineMap (φ : F ≃ᵃ[F] F) : ∃ (b : F) (a : Fˣ), φ = affineMap b a := by
  let b : F := φ 0; let c : F := φ.linear 1
  have hlin : ∀ x : F, φ.linear x = c * x := fun x ↦ by
    have hx : x = x • (1 : F) := by simp
    calc φ.linear x = φ.linear (x • (1 : F)) := by rw [← hx]
      _ = x • φ.linear 1 := φ.linear.map_smul x 1
      _ = c * x := by simp [c, mul_comm]
  have hc : c ≠ 0 := fun hc0 ↦ one_ne_zero (φ.linear.injective (by simp [hlin, hc0]))
  refine ⟨b, Units.mk0 c hc, ?_⟩; ext x
  have hv : φ x = φ.linear x +ᵥ φ 0 := by simpa [vadd_eq_add] using φ.map_vadd 0 x
  rw [hv, vadd_eq_add, hlin x, affineMap_apply, Units.val_mk0, add_comm]

/-- Group homomorphism embedding `(F, +)` as pure translations into `AGL(1, F)`. -/
def translationHom : Multiplicative F →* (F ≃ᵃ[F] F) where
  toFun u := affineMap (Multiplicative.toAdd u) 1
  map_one' := by simp
  map_mul' u v := by rw [toAdd_mul, affineMap_mul]; simp

/-- Defining formula for `translationHom`. -/
theorem translationHom_def :
    (translationHom : Multiplicative F →* (F ≃ᵃ[F] F)) =
      { toFun := fun u ↦ affineMap (Multiplicative.toAdd u) 1, map_one' := by simp
        map_mul' := fun u v ↦ by rw [toAdd_mul, affineMap_mul]; simp } := (rfl)

/-- Evaluation of `translationHom`. -/
@[simp]
theorem translationHom_apply (u : Multiplicative F) :
    translationHom u = affineMap (Multiplicative.toAdd u) 1 := (rfl)

/-- The pure translation subgroup `{x ↦ x + u : u ∈ U} ≤ AGL(1, F)` for `U ≤ (F, +)`. -/
def translationSubgroup (U : AddSubgroup F) : Subgroup (F ≃ᵃ[F] F) where
  carrier := { φ | ∃ u ∈ U, φ = affineMap u 1 }
  mul_mem' := by
    rintro _ _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩
    exact ⟨u₁ + u₂, U.add_mem hu₁ hu₂, by rw [affineMap_mul]; simp⟩
  one_mem' := ⟨0, U.zero_mem, affineMap_one.symm⟩
  inv_mem' := by rintro _ ⟨u, hu, rfl⟩; exact ⟨-u, U.neg_mem hu, by rw [affineMap_inv]; simp⟩

/-- Carrier definition of `translationSubgroup`. -/
theorem translationSubgroup_def (U : AddSubgroup F) :
    (translationSubgroup U : Set (F ≃ᵃ[F] F)) = { φ | ∃ u ∈ U, φ = affineMap u 1 } := (rfl)

/-- Membership characterization for `translationSubgroup U`. -/
@[simp]
theorem mem_translationSubgroup {U : AddSubgroup F} {φ : F ≃ᵃ[F] F} :
    φ ∈ translationSubgroup U ↔ ∃ u ∈ U, φ = affineMap u 1 := Iff.rfl

/-- Canonical bijection between `U : AddSubgroup F` and `translationSubgroup U`. -/
def translationSubgroupEquiv (U : AddSubgroup F) : U ≃ translationSubgroup U where
  toFun u := ⟨affineMap u.1 1, ⟨u.1, u.2, rfl⟩⟩
  invFun φ := ⟨φ.1 0, by obtain ⟨u, hu, hφ⟩ := φ.2; simpa [hφ] using hu⟩
  left_inv u := by ext; simp
  right_inv φ := by ext x; obtain ⟨u, _, hφ⟩ := φ.2; simp [hφ]

/-- Underlying affine map of `translationSubgroupEquiv U u`. -/
@[simp]
theorem coe_translationSubgroupEquiv (U : AddSubgroup F) (u : U) :
    (translationSubgroupEquiv U u : F ≃ᵃ[F] F) = affineMap u.1 1 := (rfl)

/-- Cardinality of `translationSubgroup U` equals `Fintype.card U`. -/
theorem card_translationSubgroup (U : AddSubgroup F) [Fintype (translationSubgroup U)] [Fintype U] :
    Fintype.card (translationSubgroup U) = Fintype.card U :=
  (Fintype.card_congr (translationSubgroupEquiv U)).symm

/-- Group homomorphism embedding `(Fˣ, *)` as pure scalings into `AGL(1, F)`. -/
def scalingHom : Fˣ →* (F ≃ᵃ[F] F) where
  toFun a := affineMap 0 a
  map_one' := affineMap_one
  map_mul' a₁ a₂ := by rw [affineMap_mul]; simp

/-- Defining formula for `scalingHom`. -/
theorem scalingHom_def :
    (scalingHom : Fˣ →* (F ≃ᵃ[F] F)) =
      { toFun := fun a ↦ affineMap 0 a, map_one' := affineMap_one
        map_mul' := fun a₁ a₂ ↦ by rw [affineMap_mul]; simp } := (rfl)

/-- Evaluation of `scalingHom`. -/
@[simp]
theorem scalingHom_apply (a : Fˣ) : scalingHom a = affineMap 0 a := (rfl)

/-- The pure scaling subgroup `{x ↦ a * x : a ∈ V} ≤ AGL(1, F)` for `V ≤ (Fˣ, *)`. -/
def scalingSubgroup (V : Subgroup Fˣ) : Subgroup (F ≃ᵃ[F] F) where
  carrier := { φ | ∃ a ∈ V, φ = affineMap 0 a }
  mul_mem' := by
    rintro _ _ ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, rfl⟩
    exact ⟨a₁ * a₂, V.mul_mem ha₁ ha₂, by rw [affineMap_mul]; simp⟩
  one_mem' := ⟨1, V.one_mem, affineMap_one.symm⟩
  inv_mem' := by rintro _ ⟨a, ha, rfl⟩; exact ⟨a⁻¹, V.inv_mem ha, by rw [affineMap_inv]; simp⟩

/-- Carrier definition of `scalingSubgroup`. -/
theorem scalingSubgroup_def (V : Subgroup Fˣ) :
    (scalingSubgroup V : Set (F ≃ᵃ[F] F)) = { φ | ∃ a ∈ V, φ = affineMap 0 a } := (rfl)

/-- Membership characterization for `scalingSubgroup V`. -/
@[simp]
theorem mem_scalingSubgroup {V : Subgroup Fˣ} {φ : F ≃ᵃ[F] F} :
    φ ∈ scalingSubgroup V ↔ ∃ a ∈ V, φ = affineMap 0 a := Iff.rfl

/-- Canonical bijection between `V : Subgroup Fˣ` and `scalingSubgroup V`. -/
def scalingSubgroupEquiv (V : Subgroup Fˣ) : V ≃ scalingSubgroup V where
  toFun a := ⟨affineMap 0 a.1, ⟨a.1, a.2, rfl⟩⟩
  invFun φ := ⟨Units.mk0 (φ.1 1) (by obtain ⟨a, _, hφ⟩ := φ.2; simp [hφ]), by
    obtain ⟨a, ha, hφ⟩ := φ.2
    have hunit : Units.mk0 (φ.1 1) (by simp [hφ]) = a := Units.ext (by simp [hφ])
    rwa [hunit]⟩
  left_inv a := by ext; simp
  right_inv φ := by ext x; obtain ⟨a, _, hφ⟩ := φ.2; simp [hφ]

/-- Underlying affine map of `scalingSubgroupEquiv V a`. -/
@[simp]
theorem coe_scalingSubgroupEquiv (V : Subgroup Fˣ) (a : V) :
    (scalingSubgroupEquiv V a : F ≃ᵃ[F] F) = affineMap 0 a.1 := (rfl)

/-- Cardinality of `scalingSubgroup V` equals `Fintype.card V`. -/
theorem card_scalingSubgroup (V : Subgroup Fˣ) [Fintype (scalingSubgroup V)] [Fintype V] :
    Fintype.card (scalingSubgroup V) = Fintype.card V :=
  (Fintype.card_congr (scalingSubgroupEquiv V)).symm

/-- Pure translation and pure scaling subgroups intersect trivially (`G ∩ H = {1}`). -/
theorem disjoint_translationSubgroup_scalingSubgroup (U : AddSubgroup F) (V : Subgroup Fˣ) :
    Disjoint (translationSubgroup U) (scalingSubgroup V) := by
  rw [Subgroup.disjoint_def]; rintro φ ⟨u, _, rfl⟩ ⟨a, _, hφ⟩
  obtain ⟨hu0, _⟩ := affineMap_inj.mp hφ; rw [hu0]; exact affineMap_one

end AffineGroup

/-! ### Sections 2.1 & 2.5: Regular Orbit $\Omega$ -/

section RegularOrbit

variable {F : Type*} [Field F]

/-- Any non-identity affine transformation `φ ≠ 1` in `AGL(1, F)` fixes at most one point. -/
theorem card_fixedPoints_le_one [Fintype F] [DecidableEq F] {φ : F ≃ᵃ[F] F} (hφ : φ ≠ 1) :
    (Finset.univ.filter fun x : F ↦ φ x = x).card ≤ 1 := by
  rw [Finset.card_le_one]; intro x hx y hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  obtain ⟨b, a, rfl⟩ := exists_affineMap φ; simp only [affineMap_apply] at hx hy
  by_cases ha : a = 1
  · subst ha; simp only [Units.val_one, one_mul] at hx
    have hb0 : b = 0 := by calc b = (x + b) - x := by ring
      _ = x - x := by rw [hx]
      _ = 0 := sub_self x
    exact absurd (by rw [hb0]; exact affineMap_one) hφ
  · have ha1 : (a : F) - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ ha (Units.ext h)
    have hdiff : ((a : F) - 1) * (x - y) = 0 := by
      calc ((a : F) - 1) * (x - y) = ((a : F) * x + b - x) - ((a : F) * y + b - y) := by ring
        _ = (x - x) - (y - y) := by rw [hx, hy]
        _ = 0 := by ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left ha1)

/-- If `|A| ≤ |F|`, there exists `α : F` whose stabilizer in `A` is trivial. -/
theorem exists_trivial_stabilizer [Fintype F] (A : Subgroup (F ≃ᵃ[F] F)) [Fintype A]
    (hA : Fintype.card A ≤ Fintype.card F) : ∃ α : F, ∀ φ ∈ A, φ α = α → φ = 1 := by
  classical
  let bad : Finset F :=
    (Finset.univ.erase (1 : A)).biUnion fun φ ↦ Finset.univ.filter fun x : F ↦ φ.1 x = x
  have hbad_le : bad.card ≤ (Finset.univ.erase (1 : A)).card := by
    calc bad.card ≤ ∑ φ ∈ Finset.univ.erase (1 : A),
            (Finset.univ.filter fun x : F ↦ φ.1 x = x).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ Finset.univ.erase (1 : A), 1 := Finset.sum_le_sum fun φ hφ ↦
            card_fixedPoints_le_one (fun h1 ↦ (Finset.mem_erase.mp hφ).1 (Subtype.ext h1))
      _ = (Finset.univ.erase (1 : A)).card := by simp
  have herase : (Finset.univ.erase (1 : A)).card = Fintype.card A - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (1 : A)), Finset.card_univ]
  have hpos : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨1⟩
  have hlt : bad.card < (Finset.univ : Finset F).card := by rw [Finset.card_univ]; omega
  obtain ⟨α, _, hα⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨α, fun φ hφA hφα ↦ ?_⟩; by_contra hne
  exact hα (Finset.mem_biUnion.mpr ⟨⟨φ, hφA⟩,
    Finset.mem_erase.mpr ⟨fun h1 ↦ hne (congrArg Subtype.val h1), Finset.mem_univ _⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ α, hφα⟩⟩)

/-- The orbit `Ω = {φ(α) : φ ∈ A}` as a finite subset of `F`. -/
noncomputable def orbit [Fintype F] (A : Subgroup (F ≃ᵃ[F] F)) (α : F) : Finset F := by
  classical exact (Set.range fun φ : A ↦ φ.1 α).toFinset

/-- Defining equation for `orbit A α`. -/
theorem orbit_def [Fintype F] (A : Subgroup (F ≃ᵃ[F] F)) (α : F) :
    orbit A α = by classical exact (Set.range fun φ : A ↦ φ.1 α).toFinset := (rfl)

/-- Membership in `orbit A α`. -/
@[simp]
theorem mem_orbit [Fintype F] {A : Subgroup (F ≃ᵃ[F] F)} {α x : F} :
    x ∈ orbit A α ↔ ∃ φ ∈ A, φ α = x := by classical simp [orbit]

/-- The regular action bijection `ι : A ≃ orbit A α` sending `φ ↦ φ(α)`. -/
noncomputable def orbitEquiv [Fintype F] {A : Subgroup (F ≃ᵃ[F] F)} {α : F}
    (hα : ∀ φ ∈ A, φ α = α → φ = 1) : A ≃ orbit A α where
  toFun φ := ⟨φ.1 α, mem_orbit.mpr ⟨φ.1, φ.2, rfl⟩⟩
  invFun y := ⟨Classical.choose (mem_orbit.mp y.2),
    (Classical.choose_spec (mem_orbit.mp y.2)).1⟩
  left_inv φ := by
    ext1; dsimp only
    set ψ := Classical.choose (mem_orbit.mp (mem_orbit.mpr ⟨φ.1, φ.2, rfl⟩))
    have hψ : ψ ∈ A ∧ ψ α = φ.1 α :=
      Classical.choose_spec (mem_orbit.mp (mem_orbit.mpr ⟨φ.1, φ.2, rfl⟩))
    have hfix : (ψ⁻¹ * φ.1) α = α := by
      change ψ.symm (φ.1 α) = α; rw [← hψ.2]; exact ψ.symm_apply_apply α
    have h1 : ψ⁻¹ * φ.1 = 1 := hα _ (A.mul_mem (A.inv_mem hψ.1) φ.2) hfix
    calc ψ = ψ * (ψ⁻¹ * φ.1) := by rw [h1, mul_one]
      _ = φ.1 := mul_inv_cancel_left ψ φ.1
  right_inv y := Subtype.ext (Classical.choose_spec (mem_orbit.mp y.2)).2

/-- Evaluation of `orbitEquiv hα` at `φ : A`. -/
@[simp]
theorem orbitEquiv_apply [Fintype F] {A : Subgroup (F ≃ᵃ[F] F)} {α : F}
    (hα : ∀ φ ∈ A, φ α = α → φ = 1) (φ : A) : (orbitEquiv hα φ : F) = φ.1 α := (rfl)

/-- When `α` has trivial stabilizer in `A`, `|(orbit A α)| = |A|`. -/
theorem card_orbit [Fintype F] {A : Subgroup (F ≃ᵃ[F] F)} [Fintype A] {α : F}
    (hα : ∀ φ ∈ A, φ α = α → φ = 1) : (orbit A α).card = Fintype.card A := by
  rw [← Fintype.card_coe, Fintype.card_congr (orbitEquiv hα)]

end RegularOrbit

/-! ### Section 2.1: Invariant Polynomials -/

section InvariantPolynomials

variable {F : Type*} [Field F]

/-- A polynomial `f : F[X]` is `G`-invariant if `f(φ(x)) = f(x)` for all `φ ∈ G` and `x : F`. -/
def IsInvariantPoly (G : Subgroup (F ≃ᵃ[F] F)) (f : F[X]) : Prop :=
  ∀ φ ∈ G, ∀ x : F, f.eval (φ x) = f.eval x

/-- Definitional unfolding of `IsInvariantPoly`. -/
theorem isInvariantPoly_def (G : Subgroup (F ≃ᵃ[F] F)) (f : F[X]) :
    IsInvariantPoly G f = ∀ φ ∈ G, ∀ x : F, f.eval (φ x) = f.eval x := (rfl)

/-- Characterization of `IsInvariantPoly G f`. -/
@[simp]
theorem isInvariantPoly_iff {G : Subgroup (F ≃ᵃ[F] F)} {f : F[X]} :
    IsInvariantPoly G f ↔ ∀ φ ∈ G, ∀ x : F, f.eval (φ x) = f.eval x := Iff.rfl

/-- Applying `IsInvariantPoly` to `φ ∈ G` and `x : F`. -/
theorem IsInvariantPoly.eval_eq {G : Subgroup (F ≃ᵃ[F] F)} {f : F[X]}
    (hf : IsInvariantPoly G f) {φ : F ≃ᵃ[F] F} (hφ : φ ∈ G) (x : F) :
    f.eval (φ x) = f.eval x := hf φ hφ x

/-- Constant polynomials are `G`-invariant. -/
theorem isInvariantPoly_C (G : Subgroup (F ≃ᵃ[F] F)) (c : F) :
    IsInvariantPoly G (C c) := fun _ _ _ ↦ by simp

/-- Sum of `G`-invariant polynomials is `G`-invariant. -/
theorem isInvariantPoly_add {G : Subgroup (F ≃ᵃ[F] F)} {f₁ f₂ : F[X]}
    (hf₁ : IsInvariantPoly G f₁) (hf₂ : IsInvariantPoly G f₂) :
    IsInvariantPoly G (f₁ + f₂) := fun φ hφ x ↦ by simp [hf₁ φ hφ x, hf₂ φ hφ x]

/-- Product of `G`-invariant polynomials is `G`-invariant. -/
theorem isInvariantPoly_mul {G : Subgroup (F ≃ᵃ[F] F)} {f₁ f₂ : F[X]}
    (hf₁ : IsInvariantPoly G f₁) (hf₂ : IsInvariantPoly G f₂) :
    IsInvariantPoly G (f₁ * f₂) := fun φ hφ x ↦ by simp [hf₁ φ hφ x, hf₂ φ hφ x]

/-- Powers of a `G`-invariant polynomial are `G`-invariant. -/
theorem isInvariantPoly_pow {G : Subgroup (F ≃ᵃ[F] F)} {f : F[X]}
    (hf : IsInvariantPoly G f) (n : ℕ) :
    IsInvariantPoly G (f ^ n) := fun φ hφ x ↦ by simp [hf φ hφ x]

/-- Composition `p.comp u` with a `G`-invariant polynomial `u` is `G`-invariant. -/
theorem isInvariantPoly_comp {G : Subgroup (F ≃ᵃ[F] F)} {u : F[X]}
    (hu : IsInvariantPoly G u) (p : F[X]) :
    IsInvariantPoly G (p.comp u) := fun φ hφ x ↦ by simp [Polynomial.eval_comp, hu φ hφ x]

/-- The affine linear polynomial `φ(X) = φ.linear 1 * X + φ 0` associated to `φ : F ≃ᵃ[F] F`. -/
noncomputable def affineToPoly (φ : F ≃ᵃ[F] F) : F[X] := C (φ.linear 1) * X + C (φ 0)

/-- Defining formula for `affineToPoly`. -/
theorem affineToPoly_def (φ : F ≃ᵃ[F] F) :
    affineToPoly φ = C (φ.linear 1) * X + C (φ 0) := (rfl)

/-- Evaluating `affineToPoly φ` at `x : F` recovers `φ x`. -/
@[simp]
theorem eval_affineToPoly (φ : F ≃ᵃ[F] F) (x : F) : (affineToPoly φ).eval x = φ x := by
  obtain ⟨b, a, rfl⟩ := exists_affineMap φ; simp [affineToPoly, affineMap]

/-- For any finite subgroup `G ≤ AGL(1, F)`, the orbit-product `∏ g ∈ G, g(X)` is `G`-invariant
(equation (1) of Section 2.1). -/
theorem isInvariantPoly_prod_affineToPoly (G : Subgroup (F ≃ᵃ[F] F)) [Fintype G] :
    IsInvariantPoly G (∏ g : G, affineToPoly g.1) := by
  intro φ hφ x; rw [Polynomial.eval_prod, Polynomial.eval_prod]
  refine Finset.prod_bij (fun g _ ↦ g * ⟨φ, hφ⟩)
    (fun g _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ mul_right_cancel h)
    (fun h _ ↦ ⟨h * ⟨φ, hφ⟩⁻¹, Finset.mem_univ _, mul_inv_cancel_right _ _⟩) fun g _ ↦ ?_
  simp only [eval_affineToPoly]; rfl

/-- The annihilator (subspace) polynomial `∏_{u ∈ U} (X - u)` of `U ≤ (F, +)`. -/
noncomputable def annihilatorPoly [Fintype F] (U : AddSubgroup F) : F[X] := by
  classical exact ∏ u ∈ (U : Set F).toFinset, (X - C u)

/-- Defining product formula for `annihilatorPoly`. -/
theorem annihilatorPoly_def [Fintype F] (U : AddSubgroup F) :
    annihilatorPoly U = by
      classical exact ∏ u ∈ (U : Set F).toFinset, (X - C u) := (rfl)

/-- Product form of `annihilatorPoly U` indexed by `u : U`. -/
theorem annihilatorPoly_eq_prod [Fintype F] (U : AddSubgroup F) [inst : Fintype U] :
    annihilatorPoly U = ∏ u : U, (X - C (u.1 : F)) := by
  classical
  have h1 : @Finset.univ U (Subtype.fintype (· ∈ U)) = @Finset.univ U inst :=
    congrArg (@Finset.univ U) (Subsingleton.elim _ _)
  have h2 : (∏ u ∈ (U : Set F).toFinset, (X - C u)) =
      ∏ u ∈ @Finset.univ U (Subtype.fintype (· ∈ U)), (X - C (u.1 : F)) :=
    Finset.prod_subtype (U : Set F).toFinset (fun _ ↦ Set.mem_toFinset) fun u ↦ (X - C u)
  rw [annihilatorPoly_def, ← h1]; convert h2

/-- Pointwise evaluation of `annihilatorPoly U`. -/
theorem eval_annihilatorPoly [Fintype F] (U : AddSubgroup F) (x : F) :
    (annihilatorPoly U).eval x = by classical exact ∏ u ∈ (U : Set F).toFinset, (x - u) := by
  classical simp [annihilatorPoly, Polynomial.eval_prod]

/-- Pointwise evaluation of `annihilatorPoly U` as a product over `U`. -/
@[simp]
theorem eval_annihilatorPoly_eq_prod [Fintype F] (U : AddSubgroup F) [Fintype U] (x : F) :
    (annihilatorPoly U).eval x = ∏ u : U, (x - u.1) := by
  rw [annihilatorPoly_eq_prod, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun u _ ↦ by simp

/-- Roots of `annihilatorPoly U` are precisely the elements of `U`. -/
@[simp]
theorem eval_annihilatorPoly_eq_zero_iff [Fintype F] (U : AddSubgroup F) {x : F} :
    (annihilatorPoly U).eval x = 0 ↔ x ∈ U := by
  classical
  rw [eval_annihilatorPoly, Finset.prod_eq_zero_iff]
  simp only [Set.mem_toFinset, sub_eq_zero]
  exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ hu, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- Equation (2) of Section 2.1:
`∏ g ∈ translationSubgroup U, affineToPoly g = annihilatorPoly U`. -/
theorem prod_affineToPoly_translationSubgroup_eq_annihilatorPoly [Fintype F] (U : AddSubgroup F)
    [Fintype (translationSubgroup U)] :
    ∏ g : translationSubgroup U, affineToPoly g.1 = annihilatorPoly U := by
  classical
  have h1 : ∏ g : translationSubgroup U, affineToPoly g.1 =
      ∏ u : U, (X + C (u.1 : F)) :=
    (Fintype.prod_equiv (translationSubgroupEquiv U) _ _ fun u ↦ by
      simp [affineToPoly, affineMap]).symm
  rw [h1, annihilatorPoly]
  have h2 : ∏ u : U, (X + C (u.1 : F)) = ∏ u ∈ (U : Set F).toFinset, (X + C u) := by
    simpa [Set.mem_toFinset] using (Finset.prod_subtype (U : Set F).toFinset
      (fun u ↦ by simp [Set.mem_toFinset]) fun u ↦ (X + C u)).symm
  rw [h2]
  refine Finset.prod_bij (fun u _ ↦ -u) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ neg_inj.mp h)
    (fun w hw ↦ ?_) fun u _ ↦ by rw [C_neg, sub_neg_eq_add]
  · rw [Set.mem_toFinset] at hu ⊢; exact U.neg_mem hu
  · rw [Set.mem_toFinset] at hw; exact ⟨-w, Set.mem_toFinset.mpr (U.neg_mem hw), neg_neg w⟩

/-- `annihilatorPoly U` is invariant under `translationSubgroup U`. -/
theorem isInvariantPoly_annihilatorPoly [Fintype F] (U : AddSubgroup F) :
    IsInvariantPoly (translationSubgroup U) (annihilatorPoly U) := by
  classical
  rintro φ ⟨v, hv, rfl⟩ x
  rw [eval_annihilatorPoly, eval_annihilatorPoly, affineMap_apply, Units.val_one, one_mul]
  refine Finset.prod_bij (fun u _ ↦ u - v) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ sub_left_inj.mp h)
    (fun w hw ↦ ?_) fun u _ ↦ by ring
  · rw [Set.mem_toFinset] at hu ⊢; exact U.sub_mem hu hv
  · rw [Set.mem_toFinset] at hw
    exact ⟨w + v, Set.mem_toFinset.mpr (U.add_mem hw hv), add_sub_cancel_right w v⟩

/-- `annihilatorPoly U` is monic. -/
theorem monic_annihilatorPoly [Fintype F] (U : AddSubgroup F) : (annihilatorPoly U).Monic := by
  classical exact Polynomial.monic_prod_of_monic _ _ fun u _ ↦ Polynomial.monic_X_sub_C u

/-- `annihilatorPoly U` has `natDegree = Fintype.card U`. -/
theorem natDegree_annihilatorPoly [Fintype F] (U : AddSubgroup F) [Fintype U] :
    (annihilatorPoly U).natDegree = Fintype.card U := by
  classical
  rw [annihilatorPoly, Polynomial.natDegree_prod_of_monic _ _
    (fun u _ ↦ Polynomial.monic_X_sub_C u)]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  convert Set.toFinset_card (U : Set F)

/-- The scaling invariant polynomial `X ^ |V|` associated to `V ≤ (Fˣ, *)`. -/
noncomputable def scalingPoly (V : Subgroup Fˣ) [Fintype V] : F[X] := X ^ Fintype.card V

/-- Defining monomial formula for `scalingPoly`. -/
theorem scalingPoly_def (V : Subgroup Fˣ) [Fintype V] :
    scalingPoly V = X ^ Fintype.card V := (rfl)

/-- Pointwise evaluation of `scalingPoly V`. -/
@[simp]
theorem eval_scalingPoly (V : Subgroup Fˣ) [Fintype V] (x : F) :
    (scalingPoly V).eval x = x ^ Fintype.card V := by simp [scalingPoly]

/-- Equation (3) of Section 2.1:
`∏ h ∈ scalingSubgroup V, affineToPoly h = C (∏ v : V, (v.1 : F)) * scalingPoly V`. -/
theorem prod_affineToPoly_scalingSubgroup_eq (V : Subgroup Fˣ) [Fintype V]
    [Fintype (scalingSubgroup V)] :
    ∏ h : scalingSubgroup V, affineToPoly h.1 =
      C (∏ v : V, (v.1 : F)) * scalingPoly V := by
  have h1 : ∏ h : scalingSubgroup V, affineToPoly h.1 = ∏ v : V, (C (v.1 : F) * X) :=
    (Fintype.prod_equiv (scalingSubgroupEquiv V) _ _ fun v ↦ by
      simp [affineToPoly, affineMap]).symm
  rw [h1, Finset.prod_mul_distrib, map_prod, Finset.prod_const, Finset.card_univ, scalingPoly_def]

/-- `scalingPoly V` is invariant under `scalingSubgroup V`. -/
theorem isInvariantPoly_scalingPoly (V : Subgroup Fˣ) [Fintype V] :
    IsInvariantPoly (scalingSubgroup V) (scalingPoly V) := by
  rintro φ ⟨a, ha, rfl⟩ x
  simp only [eval_scalingPoly, affineMap_apply, add_zero, mul_pow]
  have ha_pow : (a : F) ^ Fintype.card V = 1 :=
    congrArg (fun u : V ↦ (u.1 : F)) (pow_card_eq_one (x := (⟨a, ha⟩ : V)))
  rw [ha_pow, one_mul]

/-- `scalingPoly V` is monic. -/
theorem monic_scalingPoly (V : Subgroup Fˣ) [Fintype V] :
    (scalingPoly V).Monic := Polynomial.monic_X_pow _

/-- `scalingPoly V` has `natDegree = Fintype.card V`. -/
theorem natDegree_scalingPoly (V : Subgroup Fˣ) [Fintype V] :
    (scalingPoly V).natDegree = Fintype.card V := Polynomial.natDegree_X_pow _

end InvariantPolynomials

end Papers.arxiv_2603_24788

end
