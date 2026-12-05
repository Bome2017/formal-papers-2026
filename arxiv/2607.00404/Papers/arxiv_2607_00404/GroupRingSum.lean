module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ján Mináč, Tung T. Nguyen, Nguyen Duy
   Tân, "Sums of units in finite rings and applications to Cayley graphs", arXiv:2607.00404,
   https://arxiv.org/abs/2607.00404v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.Sylow
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2607_00404.MatrixTwoSum
public import TauCeti.Algebra.MonoidAlgebra.Augmentation

import PaperLib.RingTheory.Jacobson.Quotient
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Papers.arxiv_2607_00404.SumOfUnits
import TauCeti.Algebra.MonoidAlgebra.Exactness
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Infinitesimal Unit Quotients and Sums of Normalized Units in Group Rings

This module formalizes Proposition 3.2 and Section 3.2 of
`arxiv.tex` under standard Lean axioms.

## Main declarations

* `unitPreimageSubgroup`, `unitPreimageSet`, `unitPreimageSet_eq_preimage_of_ker_le_jacobson`,
  `hasNSumProperty_unitPreimageSet_iff`: unit preimage `U_Φ`, equality `U_Φ = Φ⁻¹(U)` under
  `ker Φ ≤ Ring.jacobson R`, and lifting of `HasNSumProperty`.
* `two_le_and_card_ne_two_of_hasNSumProperty`, `augUnitSubgroup`, `augUnitSet`,
  `hasNSumProperty_mul_card_augUnitSet`: necessary conditions `2 ≤ n ∧ Nat.card F ≠ 2`,
  augmentation-normalized units `U_{ε_G}`, and the `(n * |G|)`-sum property of `F[G]`.
* `quotientAugmentation`, `isNilpotent_ker_augmentation_of_isPGroup`,
  `isNilpotent_ker_quotientAugmentation_of_isPGroup`,
  `jacobson_monoidAlgebra_eq_ker_augmentation_of_isPGroup`,
  `hasNSumProperty_augUnitSet_of_isPGroup_char`,
  `hasNSumProperty_augUnitSet_of_normal_isPGroup_char`: relative augmentation `ε_{G, H}`,
  Jennings–Passman nilpotency of `Δ(G, H)` in characteristic `p`, and normal `p`-subgroup lifting.
* `subgroupAverage`, `NormalComplementRing`, `normalComplementSplitEquiv`,
  `normalComplementSplitEquiv_mem_iff_mem_augUnitSet`,
  `hasNSumProperty_augUnitSet_of_normal_isUnit_card`, `hasNSumProperty_augUnitSet_of_isUnit_card`,
  `hasNSumProperty_augUnitSet_of_isPGroup`,
  `hasNSumProperty_augUnitSet_of_isUnit_card_and_isPGroup_quotient`,
  `hasNSumProperty_augUnitSet_of_normal_sylow`: central idempotent splitting
  `F[G] ≃+* F[G ⧸ H] × Δ(G, H)` when `|H|` is invertible in `F`, semisimple and `p`-group
  corollaries across all characteristics, and normal Sylow `p`-subgroup reduction.
* `hasNSumProperty_augUnitSet_of_commGroup`, `hasNSumProperty_augUnitSet_dihedralGroup`,
  `hasNSumProperty_augUnitSet_of_commGroup_or_dihedralGroup`,
  `not_hasNSumProperty_augUnitSet_zmod_two`, `dihedral_three_zmod_three_witness`,
  `dihedral_five_zmod_five_proper_subgroup_witness`: finite abelian and dihedral groups, plus
  sharpness and non-vacuity witnesses.

## Source correspondence

Proposition 3.2 (lines 599–615) and Section 3.2 (lines 730–821) of
`arxiv.tex`:
* Proposition `\label{prop:infinitesiamal-quotient}`:
  `unitPreimageSet_eq_preimage_of_ker_le_jacobson`, `hasNSumProperty_unitPreimageSet_iff`.
* Section 3.2 setup and Remark: `two_le_and_card_ne_two_of_hasNSumProperty`, `augUnitSubgroup`,
  `augUnitSet`, `hasNSumProperty_mul_card_augUnitSet`.
* Propositions `\label{prop:p-group}`, `\label{prop:quotient-F[G]-semisimple}`,
  `\label{prop:p-group-all}`, `\label{prop:F[G]-p-adic-normal}`, Corollary
  `\label{cor:semisimple}`, the `G ⧸ H` `p`-group corollary, and the finite abelian/dihedral
  proposition: proved in Sections 3–5 below.
-/

universe u

public section

namespace Papers.arxiv_2607_00404

/-! ### 1. Infinitesimal Quotients and Unit Preimages -/

section InfinitesimalQuotient

/-- Preimage subgroup `U_Φ = {u ∈ Rˣ | Φ(u) ∈ U}` of a subgroup `U ≤ R'ˣ` along a ring
homomorphism `Φ : R →+* R'`. -/
def unitPreimageSubgroup {R R' : Type*} [Ring R] [Ring R'] (Φ : R →+* R')
    (U : Subgroup R'ˣ) : Subgroup Rˣ :=
  U.comap (Units.map Φ.toMonoidHom)

/-- Definitional unfolding of `unitPreimageSubgroup`. -/
theorem unitPreimageSubgroup_def {R R' : Type*} [Ring R] [Ring R'] (Φ : R →+* R')
    (U : Subgroup R'ˣ) :
    unitPreimageSubgroup Φ U = U.comap (Units.map Φ.toMonoidHom) := by rfl

/-- Membership characterization for `unitPreimageSubgroup`. -/
@[simp, grind =]
theorem mem_unitPreimageSubgroup_iff {R R' : Type*} [Ring R] [Ring R'] {Φ : R →+* R'}
    {U : Subgroup R'ˣ} {u : Rˣ} :
    u ∈ unitPreimageSubgroup Φ U ↔ Units.map Φ.toMonoidHom u ∈ U := by rfl

/-- Subset `{r ∈ R | IsUnit r ∧ Φ(r) ∈ U}` of `R` consisting of units whose `Φ`-image belongs to
`U ≤ R'ˣ`. -/
def unitPreimageSet {R R' : Type*} [Ring R] [Ring R'] (Φ : R →+* R')
    (U : Subgroup R'ˣ) : Set R :=
  {r : R | IsUnit r ∧ Φ r ∈ Units.val '' (U : Set R'ˣ)}

/-- Definitional unfolding of `unitPreimageSet`. -/
theorem unitPreimageSet_def {R R' : Type*} [Ring R] [Ring R'] (Φ : R →+* R')
    (U : Subgroup R'ˣ) :
    unitPreimageSet Φ U = {r : R | IsUnit r ∧ Φ r ∈ Units.val '' (U : Set R'ˣ)} := by rfl

/-- Membership characterization for `unitPreimageSet`. -/
@[simp, grind =]
theorem mem_unitPreimageSet_iff {R R' : Type*} [Ring R] [Ring R'] {Φ : R →+* R'}
    {U : Subgroup R'ˣ} {r : R} :
    r ∈ unitPreimageSet Φ U ↔ IsUnit r ∧ Φ r ∈ Units.val '' (U : Set R'ˣ) := by rfl

/-- Coercing `unitPreimageSubgroup Φ U` into `R` recovers `unitPreimageSet Φ U`. -/
@[simp]
theorem coe_unitPreimageSubgroup {R R' : Type*} [Ring R] [Ring R'] (Φ : R →+* R')
    (U : Subgroup R'ˣ) :
    Units.val '' ((unitPreimageSubgroup Φ U : Subgroup Rˣ) : Set Rˣ) = unitPreimageSet Φ U := by
  ext r
  refine ⟨fun ⟨u, hu, hr⟩ ↦ hr ▸ ⟨u.isUnit, ⟨Units.map Φ.toMonoidHom u, hu, rfl⟩⟩, ?_⟩
  rintro ⟨hr, v, hv, hΦr⟩
  have heq : Units.map Φ.toMonoidHom hr.unit = v := by ext; simpa [hr.unit_spec] using hΦr.symm
  exact ⟨hr.unit, (SetLike.mem_coe.trans mem_unitPreimageSubgroup_iff).mpr (heq ▸ hv),
    hr.unit_spec⟩

/-- The identity `1` always belongs to `unitPreimageSet Φ U`. -/
theorem one_mem_unitPreimageSet {R R' : Type*} [Ring R] [Ring R'] (Φ : R →+* R')
    (U : Subgroup R'ˣ) : (1 : R) ∈ unitPreimageSet Φ U :=
  ⟨isUnit_one, ⟨1, U.one_mem, by simp⟩⟩

/-- When `Φ : R →+* R'` is surjective with `ker Φ ≤ Ring.jacobson R`, units lift across `Φ`, so
`unitPreimageSet Φ U` coincides with the full set-theoretic preimage `Φ ⁻¹' U`. -/
theorem unitPreimageSet_eq_preimage_of_ker_le_jacobson {R R' : Type*} [Ring R] [Ring R']
    (Φ : R →+* R') (U : Subgroup R'ˣ) (hΦ : Function.Surjective Φ)
    (hker : RingHom.ker Φ ≤ Ring.jacobson R) :
    unitPreimageSet Φ U = Φ ⁻¹' (Units.val '' (U : Set R'ˣ)) := by
  have : IsLocalHom Φ := Ring.isLocalHom_of_surjective_of_ker_le_jacobson hΦ hker
  ext r
  rw [mem_unitPreimageSet_iff, Set.mem_preimage]
  exact ⟨fun h ↦ h.2, fun ⟨v, hv, hΦr⟩ ↦ ⟨(isUnit_map_iff Φ r).mp (hΦr ▸ v.isUnit), v, hv, hΦr⟩⟩

/-- If `Φ : R →+* R'` is surjective with `ker Φ ≤ Ring.jacobson R`, then `R` has the `n`-sum
property with respect to `unitPreimageSet Φ U` if and only if `R'` has the `n`-sum property with
respect to `U`. -/
theorem hasNSumProperty_unitPreimageSet_iff {R R' : Type*} [Ring R] [Ring R']
    (Φ : R →+* R') (U : Subgroup R'ˣ) (n : ℕ) (hΦ : Function.Surjective Φ)
    (hker : RingHom.ker Φ ≤ Ring.jacobson R) :
    HasNSumProperty n (unitPreimageSet Φ U) ↔
      HasNSumProperty n (Units.val '' (U : Set R'ˣ)) := by
  refine ⟨HasNSumProperty.map_of_surjective Φ.toAddMonoidHom hΦ fun _ hr ↦ hr.2, fun hR' ↦ ?_⟩
  have hpre := unitPreimageSet_eq_preimage_of_ker_le_jacobson Φ U hΦ hker
  rcases n with _ | m
  · obtain ⟨f, _, hsum⟩ := hR' 1
    have h1jac : (1 : R) ∈ Ring.jacobson R :=
      hker (RingHom.mem_ker.mpr (by rw [map_one, ← (by simpa using hsum : (0 : R') = 1)]))
    obtain ⟨u, hu0⟩ : IsUnit (0 : R) := by
      simpa using (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp h1jac) (-1)
    have h01R : (0 : R) = 1 := by rw [← Units.mul_inv u, hu0, zero_mul]
    have : Subsingleton R := subsingleton_of_zero_eq_one h01R
    exact fun _ ↦ ⟨Fin.elim0, fun i ↦ Fin.elim0 i, Subsingleton.elim _ _⟩
  · intro v
    obtain ⟨f, hfU, hsum⟩ := hR' (Φ v)
    choose y hy using fun i ↦ hΦ (f i)
    let d : R := v - ∑ i, y i
    have hd_ker : Φ d = 0 := by simp [d, hy, hsum]
    refine ⟨Fin.cons (y 0 + d) (fun j : Fin m ↦ y j.succ), fun i ↦ ?_, ?_⟩
    · rw [hpre, Set.mem_preimage]
      exact Fin.cases (by simp [hy 0, hd_ker, hfU 0]) (fun j ↦ by simp [hy j.succ, hfU j.succ]) i
    · rw [Fin.sum_cons]
      calc
        (y 0 + d) + ∑ j : Fin m, y j.succ = d + (y 0 + ∑ j : Fin m, y j.succ) := by abel
        _ = d + ∑ i, y i := by rw [Fin.sum_univ_succ]
        _ = v := sub_add_cancel v _

end InfinitesimalQuotient

/-! ### 2. Augmentation-Normalized Units and the `(n |G|)`-Sum Property -/

section AugmentationUnits

/-- If a field `F` has the `n`-sum property with respect to a subset `S` of units, then
necessarily `2 ≤ n` and `Nat.card F ≠ 2`. -/
theorem two_le_and_card_ne_two_of_hasNSumProperty {F : Type*} [Field F] {n : ℕ} {S : Set F}
    (hS : S ⊆ {x : F | IsUnit x}) (hn : HasNSumProperty n S) :
    2 ≤ n ∧ Nat.card F ≠ 2 := by
  have h2le : 2 ≤ n := by
    rcases n with _ | _ | k
    · obtain ⟨_, _, hsum⟩ := hn 1; simp at hsum
    · obtain ⟨f, hfS, hsum⟩ := hn 0
      exact absurd ((by simpa [Fin.sum_univ_one] using hsum : f 0 = 0) ▸ hS (hfS 0))
        not_isUnit_zero
    · omega
  refine ⟨h2le, fun hcard2 ↦ ?_⟩
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨e⟩ := exists_zmod_two_ringEquiv_of_divisionRing F hcard2
  have hz2 : HasNSumProperty n {u : ZMod 2 | IsUnit u} :=
    HasNSumProperty.map_of_surjective e.toAddMonoidHom e.surjective
      (fun _ hx ↦ (hS hx).map e.toRingHom) hn
  obtain ⟨f₀, hf₀, hs₀⟩ := hz2 0
  obtain ⟨f₁, hf₁, hs₁⟩ := hz2 1
  have h0eq : ∑ _i : Fin n, (1 : ZMod 2) = 0 := by
    simpa [fun i ↦ zmod_two_unit_eq_one (hf₀ i)] using hs₀
  have h1eq : ∑ _i : Fin n, (1 : ZMod 2) = 1 := by
    simpa [fun i ↦ zmod_two_unit_eq_one (hf₁ i)] using hs₁
  exact (by decide : (0 : ZMod 2) ≠ 1) (h0eq.symm.trans h1eq)

/-- Subgroup `U_{ε_G} = {u ∈ F[G]ˣ | ε_G(u) ∈ U}` of augmentation-normalized units in `F[G]`. -/
noncomputable def augUnitSubgroup (G : Type*) [Group G] {F : Type*} [Ring F]
    (U : Subgroup Fˣ) : Subgroup (MonoidAlgebra F G)ˣ :=
  unitPreimageSubgroup (MonoidAlgebra.augmentation F G) U

/-- Definitional unfolding of `augUnitSubgroup`. -/
theorem augUnitSubgroup_def (G : Type*) [Group G] {F : Type*} [Ring F] (U : Subgroup Fˣ) :
    augUnitSubgroup G U =
      unitPreimageSubgroup (MonoidAlgebra.augmentation F G) U := by rfl

/-- Membership characterization for `augUnitSubgroup`. -/
@[simp, grind =]
theorem mem_augUnitSubgroup_iff {F G : Type*} [Ring F] [Group G] {U : Subgroup Fˣ}
    {u : (MonoidAlgebra F G)ˣ} :
    u ∈ augUnitSubgroup G U ↔
      Units.map (MonoidAlgebra.augmentation F G).toMonoidHom u ∈ U := by rfl

/-- Subset `{r ∈ F[G] | IsUnit r ∧ ε_G(r) ∈ U}` of augmentation-normalized units in `F[G]`. -/
noncomputable def augUnitSet (G : Type*) [Group G] {F : Type*} [Ring F] (U : Subgroup Fˣ) :
    Set (MonoidAlgebra F G) :=
  unitPreimageSet (MonoidAlgebra.augmentation F G) U

/-- Definitional unfolding of `augUnitSet`. -/
theorem augUnitSet_def (G : Type*) [Group G] {F : Type*} [Ring F] (U : Subgroup Fˣ) :
    augUnitSet G U = unitPreimageSet (MonoidAlgebra.augmentation F G) U := by rfl

/-- Membership characterization for `augUnitSet`. -/
@[simp, grind =]
theorem mem_augUnitSet_iff {F G : Type*} [Ring F] [Group G] {U : Subgroup Fˣ}
    {r : MonoidAlgebra F G} :
    r ∈ augUnitSet G U ↔
      IsUnit r ∧ MonoidAlgebra.augmentation F G r ∈ Units.val '' (U : Set Fˣ) := by rfl

/-- Coercing `augUnitSubgroup G U` to `MonoidAlgebra F G` yields `augUnitSet G U`. -/
@[simp]
theorem coe_augUnitSubgroup (G : Type*) [Group G] {F : Type*} [Ring F] (U : Subgroup Fˣ) :
    Units.val '' ((augUnitSubgroup G U : Subgroup (MonoidAlgebra F G)ˣ) :
      Set (MonoidAlgebra F G)ˣ) = augUnitSet G U :=
  coe_unitPreimageSubgroup (MonoidAlgebra.augmentation F G) U

/-- The identity `1` belongs to `augUnitSet G U`. -/
theorem one_mem_augUnitSet (G : Type*) [Group G] {F : Type*} [Ring F] (U : Subgroup Fˣ) :
    (1 : MonoidAlgebra F G) ∈ augUnitSet G U :=
  one_mem_unitPreimageSet (MonoidAlgebra.augmentation F G) U

/-- Any monomial `single g a` with `a ∈ U` belongs to `augUnitSet G U`. -/
theorem single_mem_augUnitSet {F G : Type*} [Ring F] [Group G] {U : Subgroup Fˣ} (g : G)
    {a : F} (ha : a ∈ Units.val '' (U : Set Fˣ)) :
    MonoidAlgebra.single g a ∈ augUnitSet G U := by
  obtain ⟨u, huU, rfl⟩ := ha
  rw [mem_augUnitSet_iff, MonoidAlgebra.augmentation_single]
  exact ⟨⟨⟨MonoidAlgebra.single g (u : F), MonoidAlgebra.single g⁻¹ (↑u⁻¹ : F),
    by simp [MonoidAlgebra.one_def], by simp [MonoidAlgebra.one_def]⟩, rfl⟩, ⟨u, huU, rfl⟩⟩

/-- The augmentation map `augmentation F G : MonoidAlgebra F G →+* F` is surjective. -/
theorem augmentation_surjective (F G : Type*) [Ring F] [Group G] :
    Function.Surjective (MonoidAlgebra.augmentation F G) :=
  fun a ↦ ⟨MonoidAlgebra.single 1 a, by simp⟩

/-- If `F[G]` has the `n`-sum property with respect to `augUnitSet G U`, then `F` has the
`n`-sum property with respect to `U`. -/
theorem hasNSumProperty_of_augUnitSet {F G : Type*} [Ring F] [Group G] (U : Subgroup Fˣ) {n : ℕ}
    (hG : HasNSumProperty n (augUnitSet G U)) :
    HasNSumProperty n (Units.val '' (U : Set Fˣ)) :=
  HasNSumProperty.map_of_surjective (MonoidAlgebra.augmentation F G).toAddMonoidHom
    (augmentation_surjective F G) (fun _ hx ↦ (mem_augUnitSet_iff.mp hx).2) hG

/-- A group isomorphism `G₁ ≃* G₂` transports the `n`-sum property for `augUnitSet`. -/
theorem hasNSumProperty_augUnitSet_of_mulEquiv {F G₁ G₂ : Type*} [Ring F] [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (U : Subgroup Fˣ) {n : ℕ}
    (h₁ : HasNSumProperty n (augUnitSet G₁ U)) :
    HasNSumProperty n (augUnitSet G₂ U) := by
  let Φ := MonoidAlgebra.mapDomainRingEquiv F e
  refine HasNSumProperty.map_of_surjective Φ.toAddMonoidHom Φ.surjective (fun x hx ↦ ?_) h₁
  rw [mem_augUnitSet_iff] at hx ⊢
  refine ⟨hx.1.map Φ.toRingHom, ?_⟩
  simpa [Φ, MonoidAlgebra.augmentation_mapDomainRingEquiv] using hx.2

/-- Over a trivial group `Q`, the `n`-sum property for `augUnitSet Q U` follows directly from
that of `U` in `F`. -/
theorem hasNSumProperty_augUnitSet_of_subsingleton {F Q : Type*} [Ring F] [Group Q]
    [Subsingleton Q] (U : Subgroup Fˣ) {n : ℕ}
    (hF : HasNSumProperty n (Units.val '' (U : Set Fˣ))) :
    HasNSumProperty n (augUnitSet Q U) := by
  refine HasNSumProperty.map_of_surjective (MonoidAlgebra.singleAddHom (1 : Q))
    (fun x ↦ ⟨MonoidAlgebra.augmentation F Q x, ?_⟩)
    (fun _ ha ↦ single_mem_augUnitSet 1 ha) hF
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single q a =>
    rw [Subsingleton.elim q 1, MonoidAlgebra.augmentation_single]
    rfl

/-- If `F` has the `n`-sum property with respect to `U ≤ Fˣ` and `G` is finite, then `F[G]`
always has the `(n * Fintype.card G)`-sum property with respect to `augUnitSet G U`. -/
theorem hasNSumProperty_mul_card_augUnitSet {F G : Type*} [Ring F] [Group G] [Fintype G]
    (U : Subgroup Fˣ) {n : ℕ}
    (hF : HasNSumProperty n (Units.val '' (U : Set Fˣ))) :
    HasNSumProperty (n * Fintype.card G) (augUnitSet G U) := by
  classical
  intro x
  choose f hfU hsum using fun g : G ↦ hF (x.coeff g)
  let e : Fin (n * Fintype.card G) ≃ Fin n × G :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin n)) (Fintype.equivFin G).symm)
  refine ⟨fun k ↦ MonoidAlgebra.single (e k).2 (f (e k).2 (e k).1),
    fun k ↦ single_mem_augUnitSet (e k).2 (hfU (e k).2 (e k).1), ?_⟩
  calc
    ∑ k : Fin (n * Fintype.card G), MonoidAlgebra.single (e k).2 (f (e k).2 (e k).1)
      = ∑ p : Fin n × G, MonoidAlgebra.single p.2 (f p.2 p.1) :=
      Equiv.sum_comp e (fun p : Fin n × G ↦ MonoidAlgebra.single p.2 (f p.2 p.1))
    _ = ∑ g : G, ∑ i : Fin n, MonoidAlgebra.single g (f g i) :=
      Fintype.sum_prod_type_right (fun p : Fin n × G ↦ MonoidAlgebra.single p.2 (f p.2 p.1))
    _ = ∑ g : G, MonoidAlgebra.single g (∑ i : Fin n, f g i) := by
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      exact (map_sum (MonoidAlgebra.singleAddHom g) (f g) Finset.univ).symm
    _ = ∑ g : G, MonoidAlgebra.single g (x.coeff g) := by simp [hsum]
    _ = x := by
      ext g
      simp

end AugmentationUnits

/-! ### 3. Relative Augmentation Ideal, Nilpotency, and Normal `p`-Subgroups -/

section RelativeAugmentationAndPGroups

/-- Relative augmentation homomorphism `ε_{G, H} : F[G] →+* F[G ⧸ H]` induced by the canonical
quotient map `G →* G ⧸ H` for a normal subgroup `H` of `G`. -/
noncomputable def quotientAugmentation {F G : Type*} [Ring F] [Group G] (H : Subgroup G)
    [H.Normal] : MonoidAlgebra F G →+* MonoidAlgebra F (G ⧸ H) :=
  MonoidAlgebra.mapDomainRingHom F (QuotientGroup.mk' H)

/-- Definitional unfolding of `quotientAugmentation`. -/
theorem quotientAugmentation_def {F G : Type*} [Ring F] [Group G] (H : Subgroup G) [H.Normal] :
    quotientAugmentation (F := F) H = MonoidAlgebra.mapDomainRingHom F (QuotientGroup.mk' H) := by
  rfl

/-- Evaluation of `quotientAugmentation` on a basis element `single g a`. -/
@[simp, grind =]
theorem quotientAugmentation_single {F G : Type*} [Ring F] [Group G] (H : Subgroup G) [H.Normal]
    (g : G) (a : F) :
    quotientAugmentation H (MonoidAlgebra.single g a) =
      MonoidAlgebra.single (QuotientGroup.mk' H g) a := by
  simp [quotientAugmentation_def]

/-- Surjectivity of `quotientAugmentation H : F[G] →+* F[G ⧸ H]`. -/
theorem quotientAugmentation_surjective {F G : Type*} [Ring F] [Group G] (H : Subgroup G)
    [H.Normal] : Function.Surjective (quotientAugmentation (F := F) H) := by
  intro y
  induction y using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨xa, rfl⟩ := ha
    obtain ⟨xb, rfl⟩ := hb
    exact ⟨xa + xb, map_add _ _ _⟩
  | single q c =>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
    exact ⟨MonoidAlgebra.single g c, quotientAugmentation_single H g c⟩

/-- The augmentation map on `G ⧸ H` composed with `quotientAugmentation H` equals the
augmentation map on `G`. -/
theorem augmentation_comp_quotientAugmentation {F G : Type*} [Ring F] [Group G] (H : Subgroup G)
    [H.Normal] :
    (MonoidAlgebra.augmentation F (G ⧸ H)).comp (quotientAugmentation H) =
      MonoidAlgebra.augmentation F G :=
  MonoidAlgebra.augmentation_comp_mapDomainRingHom F (QuotientGroup.mk' H)

/-- Pointwise compatibility of `augmentation` with `quotientAugmentation`. -/
@[simp]
theorem augmentation_quotientAugmentation {F G : Type*} [Ring F] [Group G] (H : Subgroup G)
    [H.Normal] (x : MonoidAlgebra F G) :
    MonoidAlgebra.augmentation F (G ⧸ H) (quotientAugmentation H x) =
      MonoidAlgebra.augmentation F G x := by
  simpa using RingHom.congr_fun (augmentation_comp_quotientAugmentation (F := F) H) x

/-- Pulling back `augUnitSubgroup (G ⧸ H) U` along `quotientAugmentation H` recovers
`augUnitSet G U`. -/
theorem unitPreimageSet_quotientAugmentation {F G : Type*} [Ring F] [Group G] (H : Subgroup G)
    [H.Normal] (U : Subgroup Fˣ) :
    unitPreimageSet (quotientAugmentation (F := F) H) (augUnitSubgroup (G ⧸ H) U) =
      augUnitSet G U := by
  ext x
  rw [mem_unitPreimageSet_iff, coe_augUnitSubgroup, mem_augUnitSet_iff, mem_augUnitSet_iff,
    augmentation_quotientAugmentation]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, h.1.map (quotientAugmentation H), h.2⟩⟩

private lemma charP_monoidAlgebra {F G : Type*} [Ring F] [Group G] (p : ℕ) [CharP F p] :
    CharP (MonoidAlgebra F G) p := by
  have hsingle : ∀ n : ℕ, (n : MonoidAlgebra F G) = MonoidAlgebra.single 1 (n : F) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ih, MonoidAlgebra.one_def, ← MonoidAlgebra.single_add, ← Nat.cast_succ]
  refine ⟨fun n ↦ ?_⟩
  rw [← CharP.cast_eq_zero_iff F p n]
  exact ⟨fun h ↦ by simpa using congrArg (MonoidAlgebra.augmentation F G) h,
    fun h ↦ by rw [hsingle n, h, MonoidAlgebra.single_zero]⟩

private lemma ideal_mul_le_mul_right {R : Type*} [Ring R] {A B : Ideal R} (C : Ideal R)
    (h : A ≤ B) : A * C ≤ B * C := by
  rw [Submodule.mul_le]
  exact fun _ ha _ hc ↦ Submodule.mul_mem_mul (h ha) hc

private lemma ideal_pow_mono {R : Type*} [Ring R] {A B : Ideal R} (h : A ≤ B) :
    ∀ k : ℕ, A ^ k ≤ B ^ k
  | 0 => le_rfl
  | k + 1 => by
    rw [Submodule.pow_succ, Submodule.pow_succ]
    refine (ideal_mul_le_mul_right A (ideal_pow_mono h k)).trans ?_
    rw [Submodule.mul_le]
    exact fun _ hb _ ha ↦ Submodule.mul_mem_mul hb (h ha)

private lemma ideal_pow_one {R : Type*} [Ring R] (I : Ideal R) : I ^ 1 = I := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, Submodule.pow_succ, Submodule.pow_zero, Ideal.one_eq_top]
  refine le_antisymm ?_ (fun x hx ↦ ?_)
  · rw [Submodule.mul_le]
    exact fun r _ _ hx ↦ I.mul_mem_left r hx
  · simpa using Submodule.mul_mem_mul (Submodule.mem_top : (1 : R) ∈ (⊤ : Ideal R)) hx

private lemma ideal_pow_add_le {R : Type*} [Ring R] (I : Ideal R) (a : ℕ) :
    ∀ {b : ℕ}, 1 ≤ b → I ^ (a + b) ≤ I ^ a * I ^ b
  | 0, hb => absurd hb (by omega)
  | 1, _ => by rw [Submodule.pow_succ, ideal_pow_one]
  | b + 2, _ => by
    rw [show a + (b + 2) = (a + (b + 1)) + 1 from by omega, Submodule.pow_succ,
      show b + 2 = (b + 1) + 1 from rfl, Submodule.pow_succ]
    refine (ideal_mul_le_mul_right I (ideal_pow_add_le I a (by omega))).trans ?_
    rw [Submodule.mul_le]
    intro xy hxy z hz
    refine Submodule.mul_induction_on hxy (fun x hx y hy ↦ ?_)
      (fun u v hu hv ↦ by rw [add_mul]; exact (I ^ a * (I ^ (b + 1) * I)).add_mem hu hv)
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hx (Submodule.mul_mem_mul hy hz)

private lemma ideal_pow_mul_le {R : Type*} [Ring R] (I : Ideal R) {a : ℕ} (ha : 1 ≤ a) :
    ∀ {b : ℕ}, 1 ≤ b → I ^ (a * b) ≤ (I ^ a) ^ b
  | 0, hb => absurd hb (by omega)
  | 1, _ => by rw [mul_one, ideal_pow_one]
  | b + 2, _ => by
    rw [show a * (b + 2) = a * (b + 1) + a from by ring,
      show b + 2 = (b + 1) + 1 from rfl, Submodule.pow_succ]
    exact (ideal_pow_add_le I (a * (b + 1)) ha).trans
      (ideal_mul_le_mul_right (I ^ a) (ideal_pow_mul_le I ha (by omega)))

private lemma ringHom_map_ideal_pow_le {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    {I : Ideal R} {J : Ideal S} (hIJ : ∀ x ∈ I, φ x ∈ J) :
    ∀ k : ℕ, ∀ x ∈ I ^ k, φ x ∈ J ^ k
  | 0, _, _ => by rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | k + 1, x, hx => by
    rw [Submodule.pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx
      (fun a ha b hb ↦ by
        rw [map_mul]
        exact Submodule.mul_mem_mul (ringHom_map_ideal_pow_le φ hIJ k a ha) (hIJ b hb))
      (fun a b ha hb ↦ by rw [map_add]; exact (J ^ k * J).add_mem ha hb)

private lemma central_mul_ideal_pow {R : Type*} [Ring R] {I : Ideal R} {w : R}
    (hcomm : ∀ r : R, Commute w r) (hgen : ∀ x ∈ I, ∃ r : R, x = r * w) :
    ∀ k : ℕ, ∀ x ∈ I ^ k, ∃ r : R, x = r * w ^ k
  | 0, x, _ => ⟨x, by simp⟩
  | k + 1, x, hx => by
    rw [Submodule.pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb ↦ ?_) (fun a b ⟨ra, hra⟩ ⟨rb, hrb⟩ ↦ ?_)
    · obtain ⟨ra, rfl⟩ := central_mul_ideal_pow hcomm hgen k a ha
      obtain ⟨rb, rfl⟩ := hgen b hb
      have hwk : Commute (w ^ k) rb := (hcomm rb).pow_left k
      refine ⟨ra * rb, ?_⟩
      calc
        ra * w ^ k * (rb * w) = ra * (w ^ k * rb) * w := by simp [mul_assoc]
        _ = ra * (rb * w ^ k) * w := by rw [hwk.eq]
        _ = ra * rb * w ^ (k + 1) := by rw [pow_succ]; simp [mul_assoc]
    · exact ⟨ra + rb, by rw [hra, hrb, add_mul]⟩

/-- For any finite `p`-group `H` and commutative ring `F` of prime characteristic `p`, the
augmentation ideal `ker (augmentation F H)` is nilpotent. -/
theorem isNilpotent_ker_augmentation_of_isPGroup {F : Type*} [CommRing F] {p : ℕ}
    [Fact p.Prime] [CharP F p] {H : Type u} [Group H] [Finite H] (hH : IsPGroup p H) :
    IsNilpotent (RingHom.ker (MonoidAlgebra.augmentation F H)) := by
  suffices hmain : ∀ (c : ℕ) {K : Type u} [Group K] [Finite K],
      Nat.card K = c → IsPGroup p K →
      IsNilpotent (RingHom.ker (MonoidAlgebra.augmentation F K)) from
    hmain (Nat.card H) rfl hH
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro K _ _ hcard hK
    rcases le_or_gt c 1 with hc1 | hc_gt1
    · have hsub : Subsingleton K := Finite.card_le_one_iff_subsingleton.mp (hcard ▸ hc1)
      refine ⟨1, ?_⟩
      rw [ideal_pow_one, Submodule.zero_eq_bot, TauCeti.MonoidAlgebra.ker_augmentation_eq_span,
        Ideal.span_eq_bot]
      rintro _ ⟨k, rfl⟩
      dsimp only
      rw [Subsingleton.elim k 1, ← MonoidAlgebra.one_def, sub_self]
    · have : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp (hcard ▸ hc_gt1)
      obtain ⟨z, hz_mem, hz_not_bot⟩ := IsConcreteLE.exists_of_lt hK.bot_lt_center
      have hz1 : z ≠ 1 := Subgroup.mem_bot.not.mp hz_not_bot
      let Z₀ : Subgroup K := Subgroup.zpowers z
      have hZ₀_le : Z₀ ≤ Subgroup.center K := Subgroup.zpowers_le.mpr hz_mem
      have : Z₀.Normal :=
        ⟨fun x hx g ↦ by
          have hxc : g * x = x * g := Subgroup.mem_center_iff.mp (hZ₀_le hx) g
          simpa [mul_assoc, hxc] using hx⟩
      have hcardZ₀ : 1 < Nat.card Z₀ := by
        have : Nontrivial Z₀ := ⟨⟨1, Z₀.one_mem⟩, ⟨z, Subgroup.mem_zpowers z⟩,
          fun h ↦ hz1 (congrArg Subtype.val h).symm⟩
        exact Finite.one_lt_card
      have hcardQ_lt : Nat.card (K ⧸ Z₀) < c := by
        have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup Z₀
        have hQpos : 0 < Nat.card (K ⧸ Z₀) := Nat.card_pos
        nlinarith
      have : Finite (K ⧸ Z₀) := Quotient.finite _
      obtain ⟨m₀, hm₀⟩ := ih (Nat.card (K ⧸ Z₀)) hcardQ_lt rfl (hK.to_quotient Z₀)
      let m := m₀ + 1
      have hm : (RingHom.ker (MonoidAlgebra.augmentation F (K ⧸ Z₀))) ^ m = 0 := by
        rw [Submodule.pow_succ, hm₀, zero_mul]
      let π := quotientAugmentation (F := F) Z₀
      have hπ_aug : ∀ x ∈ RingHom.ker (MonoidAlgebra.augmentation F K),
          π x ∈ RingHom.ker (MonoidAlgebra.augmentation F (K ⧸ Z₀)) := by
        intro x hx; rw [RingHom.mem_ker] at hx ⊢; simpa [π] using hx
      have hpow_le_ker : (RingHom.ker (MonoidAlgebra.augmentation F K)) ^ m ≤
          RingHom.ker π := fun x hx ↦ by
        have hmem := ringHom_map_ideal_pow_le π hπ_aug m x hx
        rw [hm, Submodule.zero_eq_bot, Submodule.mem_bot] at hmem
        exact RingHom.mem_ker.mpr hmem
      let w : MonoidAlgebra F K := MonoidAlgebra.single z 1 - 1
      have hw_comm : ∀ r : MonoidAlgebra F K, Commute w r := fun r ↦ by
        induction r using MonoidAlgebra.induction_linear with
        | zero => exact Commute.zero_right w
        | add a b ha hb => exact ha.add_right hb
        | single k a =>
          have hzk : z * k = k * z := (Subgroup.mem_center_iff.mp hz_mem k).symm
          change (MonoidAlgebra.single z 1 - 1) * MonoidAlgebra.single k a =
            MonoidAlgebra.single k a * (MonoidAlgebra.single z 1 - 1)
          rw [sub_mul, mul_sub, one_mul, mul_one, MonoidAlgebra.single_mul_single,
            MonoidAlgebra.single_mul_single, one_mul, mul_one, hzk]
      have hkerπ_le : RingHom.ker π ≤ Ideal.span ({w} : Set (MonoidAlgebra F K)) := by
        change RingHom.ker (quotientAugmentation (F := F) Z₀) ≤ _
        rw [quotientAugmentation_def, TauCeti.MonoidAlgebra.ker_mapDomainRingHom_eq_span,
          Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        have hkZ : (k : K) ∈ Subgroup.closure ({z} : Set K) := by
          obtain ⟨t, ht⟩ :=
            Subgroup.mem_zpowers_iff.mp ((QuotientGroup.eq_one_iff (k : K)).mp k.2)
          exact ht ▸ Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_singleton z)) t
        simpa [w] using TauCeti.MonoidAlgebra.single_sub_one_mem_span_of_mem_closure F hkZ
      have hspan_gen : ∀ x ∈ Ideal.span ({w} : Set (MonoidAlgebra F K)),
          ∃ r : MonoidAlgebra F K, x = r * w := fun x hx ↦ by
        refine Submodule.span_induction (fun y hy ↦ ?_) ⟨0, (zero_mul w).symm⟩
          (fun a b _ _ ⟨ra, hra⟩ ⟨rb, hrb⟩ ↦ ⟨ra + rb, by rw [hra, hrb, add_mul]⟩)
          (fun c a _ ⟨ra, hra⟩ ↦ ⟨c * ra, by rw [hra]; exact (mul_assoc c ra w).symm⟩) hx
        rcases Set.mem_singleton_iff.mp hy with rfl
        exact ⟨1, (one_mul w).symm⟩
      obtain ⟨e, he⟩ := hK z
      have : CharP (MonoidAlgebra F K) p := charP_monoidAlgebra p
      have hw_pow : w ^ (p ^ e) = 0 := by
        change (MonoidAlgebra.single z (1 : F) - 1) ^ (p ^ e) = 0
        rw [sub_pow_char_pow_of_commute p e (Commute.one_right _), one_pow,
          MonoidAlgebra.single_pow, one_pow, he, ← MonoidAlgebra.one_def, sub_self]
      have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p (Fact.out : p.Prime).pos
      refine ⟨m * p ^ e, ?_⟩
      rw [Submodule.zero_eq_bot, eq_bot_iff]
      intro x hx
      have hx₁ := ideal_pow_mul_le (RingHom.ker (MonoidAlgebra.augmentation F K))
        (by omega : 1 ≤ m) hpe_pos hx
      have hx' : x ∈ (Ideal.span ({w} : Set (MonoidAlgebra F K))) ^ (p ^ e) :=
        ideal_pow_mono (hpow_le_ker.trans hkerπ_le) (p ^ e) hx₁
      obtain ⟨r, rfl⟩ := central_mul_ideal_pow hw_comm hspan_gen (p ^ e) x hx'
      simp [hw_pow]

/-- Jennings–Passman nilpotency of the relative augmentation ideal: for any commutative ring `F`
of prime characteristic `p` and finite normal `p`-subgroup `H` of `G`, the kernel
`ker (quotientAugmentation H)` is a nilpotent two-sided ideal of `F[G]`. -/
theorem isNilpotent_ker_quotientAugmentation_of_isPGroup {F G : Type*} [CommRing F] {p : ℕ}
    [Fact p.Prime] [CharP F p] [Group G] {H : Subgroup G} [Finite H] [H.Normal]
    (hH : IsPGroup p H) :
    IsNilpotent (RingHom.ker (quotientAugmentation (F := F) H)) := by
  let ι : MonoidAlgebra F H →+* MonoidAlgebra F G := MonoidAlgebra.mapDomainRingHom F H.subtype
  let ΔH : Ideal (MonoidAlgebra F H) := RingHom.ker (MonoidAlgebra.augmentation F H)
  let J : ℕ → Ideal (MonoidAlgebra F G) := fun k ↦ Ideal.span (ι '' (ΔH ^ k : Set _))
  have hconj : ∀ (g : G) (c : F) (u : MonoidAlgebra F H),
      ι u * MonoidAlgebra.single g c =
        MonoidAlgebra.single g c *
          ι (MonoidAlgebra.mapDomainRingHom F
            (MulAut.conjNormal (H := H) g⁻¹).toMonoidHom u) := by
    intro g c u
    induction u using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, add_mul, ha, hb, map_add, map_add, mul_add]
    | single h d =>
      simp only [ι, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single,
        Subgroup.coe_subtype, MonoidAlgebra.single_mul_single, MulEquiv.coe_toMonoidHom]
      have hgrp : (h : G) * g = g * ((MulAut.conjNormal (H := H) g⁻¹ h : H) : G) := by
        change (h : G) * g = g * (g⁻¹ * (h : G) * (g⁻¹)⁻¹)
        group
      rw [hgrp, mul_comm d c]
  have hconj_pow : ∀ (g : G) (k : ℕ), ∀ u ∈ ΔH ^ k,
      MonoidAlgebra.mapDomainRingHom F (MulAut.conjNormal (H := H) g⁻¹).toMonoidHom u ∈
        ΔH ^ k := by
    intro g k
    refine ringHom_map_ideal_pow_le _ (fun u hu ↦ ?_) k
    rw [RingHom.mem_ker] at hu ⊢
    have hcomp := MonoidAlgebra.augmentation_comp_mapDomainRingHom F
      (MulAut.conjNormal (H := H) g⁻¹).toMonoidHom
    have hval : MonoidAlgebra.augmentation F H
        (MonoidAlgebra.mapDomainRingHom F (MulAut.conjNormal (H := H) g⁻¹).toMonoidHom u) =
        MonoidAlgebra.augmentation F H u := RingHom.congr_fun hcomp u
    rw [hval, hu]
  have hright_mul : ∀ (k : ℕ) (r b : MonoidAlgebra F G),
      (∀ u' ∈ ΔH ^ k, ι u' * b ∈ J (k + 1)) →
      ∀ u ∈ ΔH ^ k, (ι u * r) * b ∈ J (k + 1) := by
    intro k r b hb
    induction r using MonoidAlgebra.induction_linear with
    | zero => intro u _; simp
    | add r₁ r₂ ih₁ ih₂ =>
      intro u hu; rw [mul_add, add_mul]; exact (J (k + 1)).add_mem (ih₁ u hu) (ih₂ u hu)
    | single g c =>
      intro u hu; rw [hconj g c u, mul_assoc]
      exact (J (k + 1)).mul_mem_left _ (hb _ (hconj_pow g k u hu))
  have hmul_J : ∀ k : ℕ, J k * J 1 ≤ J (k + 1) := fun k ↦ by
    rw [Submodule.mul_le]
    intro a ha b hb
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [add_mul]; exact (J (k + 1)).add_mem hx hy)
      (fun r x _ hx ↦ by rw [smul_eq_mul, mul_assoc]; exact (J (k + 1)).mul_mem_left r hx) ha
    obtain ⟨u, hu, rfl⟩ := hx
    revert u hu
    refine Submodule.span_induction (fun y hy u hu ↦ ?_) (fun u _ ↦ by simp)
      (fun x y _ _ hx hy u hu ↦ by rw [mul_add]; exact (J (k + 1)).add_mem (hx u hu) (hy u hu))
      (fun r x _ hx u hu ↦ by rw [smul_eq_mul, ← mul_assoc]; exact hright_mul k r x hx u hu) hb
    obtain ⟨v, hv, rfl⟩ := hy
    rw [← map_mul]
    refine Ideal.subset_span ⟨u * v, ?_, rfl⟩
    rw [SetLike.mem_coe, Submodule.pow_succ]
    rw [SetLike.mem_coe, ideal_pow_one] at hv
    exact Submodule.mul_mem_mul hu hv
  have hJ1 : RingHom.ker (quotientAugmentation (F := F) H) = J 1 := by
    have hexact : MonoidHom.mrange H.subtype = MonoidHom.mker (QuotientGroup.mk' H) := by
      ext g
      simp only [MonoidHom.mem_mrange, Subgroup.coe_subtype, Subtype.exists, exists_prop,
        exists_eq_right, MonoidHom.mem_mker]
      exact (QuotientGroup.eq_one_iff g).symm
    have hmap := TauCeti.MonoidAlgebra.map_ker_augmentation_eq_ker_mapDomainRingHom F H.subtype
      (QuotientGroup.mk' H) hexact
    rw [quotientAugmentation_def, ← hmap]
    simp [J, ΔH, ι, Ideal.map, ideal_pow_one]
  have hpow_le : ∀ k : ℕ, 1 ≤ k →
      (RingHom.ker (quotientAugmentation (F := F) H)) ^ k ≤ J k := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hk with hm0 | hm_pos
      · obtain rfl : 0 = m := by omega
        rw [ideal_pow_one, hJ1]
      · rw [Submodule.pow_succ]
        have hstep : (RingHom.ker (quotientAugmentation (F := F) H)) ^ m *
            RingHom.ker (quotientAugmentation (F := F) H) ≤ J m * J 1 :=
          calc
            (RingHom.ker (quotientAugmentation (F := F) H)) ^ m *
                RingHom.ker (quotientAugmentation (F := F) H)
              ≤ J m * RingHom.ker (quotientAugmentation (F := F) H) :=
              ideal_mul_le_mul_right _ (ih (by omega))
            _ = J m * J 1 := by rw [hJ1]
        exact hstep.trans (hmul_J m)
  obtain ⟨k, hk⟩ := isNilpotent_ker_augmentation_of_isPGroup (F := F) hH
  refine ⟨k + 1, ?_⟩
  have hzero : ΔH ^ (k + 1) = ⊥ := by
    rw [Submodule.pow_succ, show ΔH ^ k = 0 from hk, zero_mul, Submodule.zero_eq_bot]
  rw [Submodule.zero_eq_bot, eq_bot_iff]
  exact (hpow_le (k + 1) (by omega)).trans (by simp [J, hzero])

private lemma ideal_le_jacobson_of_isNilpotent {R : Type*} [Ring R] {I : Ideal R}
    (hI : IsNilpotent I) : I ≤ Ring.jacobson R := by
  obtain ⟨k, hk⟩ := hI
  refine fun x hx ↦ TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul fun y ↦ ⟨k, ?_⟩
  have hpow : (y * x) ^ k ∈ I ^ k := Ideal.pow_mem_pow (I.mul_mem_left y hx) k
  rwa [hk, Submodule.zero_eq_bot, Submodule.mem_bot] at hpow

/-- For a finite normal `p`-subgroup `H` of `G` and commutative ring `F` of characteristic `p`,
`ker (quotientAugmentation H)` is contained in `Ring.jacobson (MonoidAlgebra F G)`. -/
theorem ker_quotientAugmentation_le_jacobson_of_isPGroup {F G : Type*} [CommRing F] {p : ℕ}
    [Fact p.Prime] [CharP F p] [Group G] {H : Subgroup G} [Finite H] [H.Normal]
    (hH : IsPGroup p H) :
    RingHom.ker (quotientAugmentation (F := F) H) ≤ Ring.jacobson (MonoidAlgebra F G) :=
  ideal_le_jacobson_of_isNilpotent (isNilpotent_ker_quotientAugmentation_of_isPGroup hH)

/-- For a finite `p`-group `G` and commutative ring `F` of characteristic `p`,
`ker (augmentation F G) ≤ Ring.jacobson (MonoidAlgebra F G)`. -/
theorem ker_augmentation_le_jacobson_of_isPGroup {F G : Type*} [CommRing F] {p : ℕ}
    [Fact p.Prime] [CharP F p] [Group G] [Finite G] (hG : IsPGroup p G) :
    RingHom.ker (MonoidAlgebra.augmentation F G) ≤
      Ring.jacobson (MonoidAlgebra F G) :=
  ideal_le_jacobson_of_isNilpotent (isNilpotent_ker_augmentation_of_isPGroup hG)

/-- Over a field `F` of prime characteristic `p` and a finite `p`-group `G`, the Jacobson radical
of `F[G]` equals the augmentation ideal `ker (augmentation F G)`. -/
theorem jacobson_monoidAlgebra_eq_ker_augmentation_of_isPGroup {F G : Type*} [Field F] {p : ℕ}
    [Fact p.Prime] [CharP F p] [Group G] [Finite G] (hG : IsPGroup p G) :
    Ring.jacobson (MonoidAlgebra F G) =
      RingHom.ker (MonoidAlgebra.augmentation F G) := by
  refine le_antisymm ?_ (ker_augmentation_le_jacobson_of_isPGroup hG)
  intro x hx
  rw [RingHom.mem_ker]
  by_contra hne
  have hu : IsUnit (1 + MonoidAlgebra.single 1 (- (MonoidAlgebra.augmentation F G x)⁻¹) *
      x) :=
    (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx) _
  have haug : IsUnit (MonoidAlgebra.augmentation F G
      (1 + MonoidAlgebra.single 1 (- (MonoidAlgebra.augmentation F G x)⁻¹) * x)) :=
    hu.map (MonoidAlgebra.augmentation F G)
  rw [map_add, map_one, map_mul, MonoidAlgebra.augmentation_single, neg_mul,
    inv_mul_cancel₀ hne, add_neg_cancel] at haug
  exact not_isUnit_zero haug

/-- If `G` is a finite `p`-group, `char(F) = p`, and `F` has the `n`-sum property with respect to
`U ≤ Fˣ`, then `F[G]` has the `n`-sum property with respect to `augUnitSet G U`. -/
theorem hasNSumProperty_augUnitSet_of_isPGroup_char {F G : Type*} [CommRing F] {p : ℕ}
    [Fact p.Prime] [CharP F p] [Group G] [Finite G] (hG : IsPGroup p G) (U : Subgroup Fˣ)
    {n : ℕ} (hF : HasNSumProperty n (Units.val '' (U : Set Fˣ))) :
    HasNSumProperty n (augUnitSet G U) := by
  rw [augUnitSet_def]
  exact (hasNSumProperty_unitPreimageSet_iff (MonoidAlgebra.augmentation F G) U n
    (augmentation_surjective F G) (ker_augmentation_le_jacobson_of_isPGroup hG)).mpr hF

/-- If `H` is a finite normal `p`-subgroup of `G` with `char(F) = p` and `F[G ⧸ H]` has the
`n`-sum property with respect to `augUnitSet (G ⧸ H) U`, then `F[G]` has the `n`-sum property
with respect to `augUnitSet G U`. -/
theorem hasNSumProperty_augUnitSet_of_normal_isPGroup_char {F G : Type*} [CommRing F] {p : ℕ}
    [Fact p.Prime] [CharP F p] [Group G] (H : Subgroup G) [Finite H] [H.Normal]
    (hH : IsPGroup p H) (U : Subgroup Fˣ) {n : ℕ}
    (hGH : HasNSumProperty n (augUnitSet (G ⧸ H) U)) :
    HasNSumProperty n (augUnitSet G U) := by
  rw [← unitPreimageSet_quotientAugmentation H U]
  refine (hasNSumProperty_unitPreimageSet_iff (quotientAugmentation H)
    (augUnitSubgroup (G ⧸ H) U) n (quotientAugmentation_surjective H)
    (ker_quotientAugmentation_le_jacobson_of_isPGroup hH)).mpr ?_
  rwa [coe_augUnitSubgroup]

/-- Conditional normal Sylow `p`-subgroup lifting: if `P` is a finite normal Sylow `p`-subgroup
of `G` in characteristic `p` and `F[G ⧸ P]` has the `n`-sum property with respect to
`augUnitSet (G ⧸ P) U`, then so does `F[G]`. -/
theorem hasNSumProperty_augUnitSet_of_normal_sylow_of_quotient {F G : Type*} [CommRing F]
    {p : ℕ} [Fact p.Prime] [CharP F p] [Group G] (P : Sylow p G) [Finite (P : Subgroup G)]
    [(P : Subgroup G).Normal] (U : Subgroup Fˣ) {n : ℕ}
    (hGP : HasNSumProperty n (augUnitSet (G ⧸ (P : Subgroup G)) U)) :
    HasNSumProperty n (augUnitSet G U) :=
  hasNSumProperty_augUnitSet_of_normal_isPGroup_char (P : Subgroup G) P.isPGroup U hGP

end RelativeAugmentationAndPGroups

/-! ### 4. Central Idempotent Splitting and Semisimple / Mixed Corollaries -/

section CentralIdempotentSplitting

/-- Normalized subgroup average `e_H = |H|⁻¹ • ∑_{h ∈ H} h` in `MonoidAlgebra F G` for a finite
subgroup `H` whose order is invertible in `F`. -/
noncomputable def subgroupAverage {F G : Type*} [Ring F] [Group G] (H : Subgroup G) [Finite H]
    (hcard : IsUnit (Nat.card H : F)) : MonoidAlgebra F G :=
  let _ : Fintype H := Fintype.ofFinite H
  (↑hcard.unit⁻¹ : F) • ∑ h : H, MonoidAlgebra.single (h : G) (1 : F)

/-- Explicit `Finset.univ` sum formula for `subgroupAverage` under any `Fintype H` instance. -/
theorem subgroupAverage_eq_sum {F G : Type*} [Ring F] [Group G] (H : Subgroup G) [Fintype H]
    (hcard : IsUnit (Nat.card H : F)) :
    subgroupAverage H hcard =
      (↑hcard.unit⁻¹ : F) • ∑ h : H, MonoidAlgebra.single (h : G) (1 : F) := by
  have hfin : @Finset.univ H (Fintype.ofFinite H) = @Finset.univ H _ :=
    Subsingleton.elim (Fintype.ofFinite H) _ ▸ rfl
  change (↑hcard.unit⁻¹ : F) •
      Finset.sum (@Finset.univ H (Fintype.ofFinite H))
        (fun h : H ↦ MonoidAlgebra.single (h : G) (1 : F)) = _
  rw [hfin]

/-- Left multiplication by `h ∈ H` fixes `subgroupAverage H hcard`. -/
theorem single_mul_subgroupAverage {F G : Type*} [CommRing F] [Group G] (H : Subgroup G)
    [Finite H] (hcard : IsUnit (Nat.card H : F)) (k : H) :
    MonoidAlgebra.single (k : G) (1 : F) * subgroupAverage H hcard = subgroupAverage H hcard := by
  have : Fintype H := Fintype.ofFinite H
  rw [subgroupAverage_eq_sum, mul_smul_comm, Finset.mul_sum]
  congr 1
  refine (Finset.sum_congr rfl fun h _ ↦ ?_).trans
    (Equiv.sum_comp (Equiv.mulLeft k) (fun h : H ↦ MonoidAlgebra.single (h : G) (1 : F)))
  simp [MonoidAlgebra.single_mul_single]

/-- Right multiplication by `h ∈ H` fixes `subgroupAverage H hcard`. -/
theorem subgroupAverage_mul_single {F G : Type*} [CommRing F] [Group G] (H : Subgroup G)
    [Finite H] (hcard : IsUnit (Nat.card H : F)) (k : H) :
    subgroupAverage H hcard * MonoidAlgebra.single (k : G) (1 : F) = subgroupAverage H hcard := by
  have : Fintype H := Fintype.ofFinite H
  rw [subgroupAverage_eq_sum, smul_mul_assoc, Finset.sum_mul]
  congr 1
  refine (Finset.sum_congr rfl fun h _ ↦ ?_).trans
    (Equiv.sum_comp (Equiv.mulRight k) (fun h : H ↦ MonoidAlgebra.single (h : G) (1 : F)))
  simp [MonoidAlgebra.single_mul_single]

/-- When `H` is normal in `G`, `subgroupAverage H hcard` is central in `MonoidAlgebra F G`. -/
theorem commute_subgroupAverage {F G : Type*} [CommRing F] [Group G] (H : Subgroup G) [Finite H]
    [H.Normal] (hcard : IsUnit (Nat.card H : F)) (x : MonoidAlgebra F G) :
    Commute x (subgroupAverage H hcard) := by
  have : Fintype H := Fintype.ofFinite H
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact Commute.zero_left _
  | add a b ha hb => exact ha.add_left hb
  | single g a =>
    change MonoidAlgebra.single g a * subgroupAverage H hcard =
      subgroupAverage H hcard * MonoidAlgebra.single g a
    rw [subgroupAverage_eq_sum, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine (Finset.sum_congr rfl fun h _ ↦ ?_).trans
      (Equiv.sum_comp (MulAut.conjNormal g).toEquiv
        (fun k : H ↦ MonoidAlgebra.single (k : G) (1 : F) * MonoidAlgebra.single g a))
    simp only [MonoidAlgebra.single_mul_single, one_mul, mul_one]
    have hconj : g * (h : G) = ((MulAut.conjNormal g h : H) : G) * g := by
      change g * (h : G) = (g * (h : G) * g⁻¹) * g
      group
    rw [hconj]
    rfl

/-- `subgroupAverage H hcard` is an idempotent in `MonoidAlgebra F G`. -/
@[simp]
theorem subgroupAverage_mul_self {F G : Type*} [CommRing F] [Group G] (H : Subgroup G) [Finite H]
    (hcard : IsUnit (Nat.card H : F)) :
    subgroupAverage H hcard * subgroupAverage H hcard = subgroupAverage H hcard := by
  have : Fintype H := Fintype.ofFinite H
  have hsum : (∑ h : H, MonoidAlgebra.single (h : G) (1 : F) * subgroupAverage H hcard) =
      (Nat.card H : F) • subgroupAverage H hcard := by
    rw [Finset.sum_congr rfl fun h _ ↦ single_mul_subgroupAverage H hcard h, Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul F]
  have hinv : (↑hcard.unit⁻¹ : F) * (Nat.card H : F) = 1 := by simp
  calc
    subgroupAverage H hcard * subgroupAverage H hcard
      = ((↑hcard.unit⁻¹ : F) • ∑ h : H, MonoidAlgebra.single (h : G) (1 : F)) *
          subgroupAverage H hcard := by rw [subgroupAverage_eq_sum]
    _ = (↑hcard.unit⁻¹ : F) •
          ∑ h : H, MonoidAlgebra.single (h : G) (1 : F) * subgroupAverage H hcard := by
      rw [smul_mul_assoc, Finset.sum_mul]
    _ = ((↑hcard.unit⁻¹ : F) * (Nat.card H : F)) • subgroupAverage H hcard := by
      rw [hsum, smul_smul]
    _ = subgroupAverage H hcard := by rw [hinv, one_smul]

/-- `quotientAugmentation H` maps `subgroupAverage H hcard` to `1`. -/
@[simp]
theorem quotientAugmentation_subgroupAverage {F G : Type*} [CommRing F] [Group G]
    (H : Subgroup G) [Finite H] [H.Normal] (hcard : IsUnit (Nat.card H : F)) :
    quotientAugmentation H (subgroupAverage H hcard) = 1 := by
  have : Fintype H := Fintype.ofFinite H
  have hsmul : ∀ (c : F) (y : MonoidAlgebra F G),
      quotientAugmentation H (c • y) = c • quotientAugmentation H y := fun c y ↦ by
    rw [Algebra.smul_def, map_mul, Algebra.smul_def]
    exact congrArg (· * quotientAugmentation H y) (by simp [quotientAugmentation_def])
  have hterm : ∀ h : H,
      quotientAugmentation H (MonoidAlgebra.single (h : G) (1 : F)) = 1 := fun h ↦ by
    have hq1 : QuotientGroup.mk' H (h : G) = 1 := (QuotientGroup.eq_one_iff (h : G)).mpr h.2
    rw [quotientAugmentation_single, hq1, MonoidAlgebra.one_def]
  have hinv : (↑hcard.unit⁻¹ : F) * (Nat.card H : F) = 1 := by simp
  rw [subgroupAverage_eq_sum, hsmul, map_sum, Finset.sum_congr rfl fun h _ ↦ hterm h,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul F,
    smul_smul, hinv, one_smul]

/-- An element `z : MonoidAlgebra F G` belongs to `ker (quotientAugmentation H)` if and only if
`z * subgroupAverage H hcard = 0`. -/
theorem mem_ker_quotientAugmentation_iff_mul_subgroupAverage_eq_zero {F G : Type*} [CommRing F]
    [Group G] (H : Subgroup G) [Finite H] [H.Normal] (hcard : IsUnit (Nat.card H : F))
    {z : MonoidAlgebra F G} :
    z ∈ RingHom.ker (quotientAugmentation (F := F) H) ↔
      z * subgroupAverage H hcard = 0 := by
  constructor
  · intro hz
    rw [quotientAugmentation_def, TauCeti.MonoidAlgebra.ker_mapDomainRingHom_eq_span] at hz
    refine Submodule.span_induction (fun x hx ↦ ?_) (zero_mul _)
      (fun a b _ _ ha hb ↦ by rw [add_mul, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [smul_eq_mul, mul_assoc, ha, mul_zero]) hz
    obtain ⟨k, rfl⟩ := hx
    have hkH : (k : G) ∈ H := (QuotientGroup.eq_one_iff (k : G)).mp k.2
    rw [sub_mul, one_mul, single_mul_subgroupAverage H hcard ⟨(k : G), hkH⟩, sub_self]
  · intro hz
    rw [RingHom.mem_ker]
    have hsplit : z = z * (1 - subgroupAverage H hcard) := by rw [mul_sub, mul_one, hz, sub_zero]
    rw [hsplit, map_mul, map_sub, map_one, quotientAugmentation_subgroupAverage, sub_self,
      mul_zero]

/-- Complementary factor `Δ(G, H) = {z ∈ F[G] | z * e_H = 0}` of `MonoidAlgebra F G` with
multiplicative identity `1 - e_H`. -/
@[ext]
structure NormalComplementRing {F G : Type*} [CommRing F] [Group G] (H : Subgroup G) [Finite H]
    [H.Normal] (hcard : IsUnit (Nat.card H : F)) where
  /-- Underlying element of `MonoidAlgebra F G`. -/
  val : MonoidAlgebra F G
  /-- Right annihilation by the central idempotent `subgroupAverage H hcard`. -/
  mul_subgroupAverage : val * subgroupAverage H hcard = 0

noncomputable instance instRingNormalComplementRing {F G : Type*} [CommRing F] [Group G]
    (H : Subgroup G) [Finite H] [H.Normal] (hcard : IsUnit (Nat.card H : F)) :
    Ring (NormalComplementRing H hcard) where
  zero := ⟨0, zero_mul _⟩
  one := ⟨1 - subgroupAverage H hcard, by
    rw [sub_mul, one_mul, subgroupAverage_mul_self, sub_self]⟩
  add a b := ⟨a.val + b.val, by rw [add_mul, a.2, b.2, add_zero]⟩
  neg a := ⟨-a.val, by rw [neg_mul, a.2, neg_zero]⟩
  sub a b := ⟨a.val - b.val, by rw [sub_mul, a.2, b.2, sub_zero]⟩
  mul a b := ⟨a.val * b.val, by rw [mul_assoc, b.2, mul_zero]⟩
  nsmul n a := ⟨n • a.val, by rw [nsmul_eq_mul, mul_assoc, a.2, mul_zero]⟩
  zsmul n a := ⟨n • a.val, by rw [zsmul_eq_mul, mul_assoc, a.2, mul_zero]⟩
  natCast n := ⟨(n : MonoidAlgebra F G) * (1 - subgroupAverage H hcard), by
    rw [mul_assoc, sub_mul, one_mul, subgroupAverage_mul_self, sub_self, mul_zero]⟩
  intCast n := ⟨(n : MonoidAlgebra F G) * (1 - subgroupAverage H hcard), by
    rw [mul_assoc, sub_mul, one_mul, subgroupAverage_mul_self, sub_self, mul_zero]⟩
  add_assoc a b c := NormalComplementRing.ext (add_assoc a.val b.val c.val)
  zero_add a := NormalComplementRing.ext (zero_add a.val)
  add_zero a := NormalComplementRing.ext (add_zero a.val)
  add_comm a b := NormalComplementRing.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := NormalComplementRing.ext (sub_eq_add_neg a.val b.val)
  nsmul_zero a := NormalComplementRing.ext (zero_smul ℕ a.val)
  nsmul_succ n a := NormalComplementRing.ext (succ_nsmul a.val n)
  zsmul_zero' a := NormalComplementRing.ext (zero_smul ℤ a.val)
  zsmul_succ' n a := NormalComplementRing.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := NormalComplementRing.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := NormalComplementRing.ext (neg_add_cancel a.val)
  mul_assoc a b c := NormalComplementRing.ext (mul_assoc a.val b.val c.val)
  one_mul a := NormalComplementRing.ext <| by
    change (1 - subgroupAverage H hcard) * a.val = a.val
    rw [sub_mul, one_mul, ← (commute_subgroupAverage H hcard a.val).eq, a.2, sub_zero]
  mul_one a := NormalComplementRing.ext <| by
    change a.val * (1 - subgroupAverage H hcard) = a.val; rw [mul_sub, mul_one, a.2, sub_zero]
  left_distrib a b c := NormalComplementRing.ext (mul_add a.val b.val c.val)
  right_distrib a b c := NormalComplementRing.ext (add_mul a.val b.val c.val)
  zero_mul a := NormalComplementRing.ext (zero_mul a.val)
  mul_zero a := NormalComplementRing.ext (mul_zero a.val)
  natCast_zero := NormalComplementRing.ext <| by
    change ((0 : ℕ) : MonoidAlgebra F G) * (1 - subgroupAverage H hcard) = 0; simp
  natCast_succ n := NormalComplementRing.ext <| by
    change ((n + 1 : ℕ) : MonoidAlgebra F G) * (1 - subgroupAverage H hcard) =
      (n : MonoidAlgebra F G) * (1 - subgroupAverage H hcard) + (1 - subgroupAverage H hcard)
    simp [add_mul]
  intCast_ofNat n := NormalComplementRing.ext <| by
    change ((n : ℤ) : MonoidAlgebra F G) * (1 - subgroupAverage H hcard) =
      (n : MonoidAlgebra F G) * (1 - subgroupAverage H hcard); simp
  intCast_negSucc n := NormalComplementRing.ext <| by
    change (Int.negSucc n : MonoidAlgebra F G) * (1 - subgroupAverage H hcard) =
      -(((n + 1 : ℕ) : MonoidAlgebra F G) * (1 - subgroupAverage H hcard))
    rw [Int.cast_negSucc, neg_mul]

/-- Central idempotent ring decomposition
`MonoidAlgebra F G ≃+* MonoidAlgebra F (G ⧸ H) × NormalComplementRing H hcard`. -/
noncomputable def normalComplementSplitEquiv {F G : Type*} [CommRing F] [Group G]
    (H : Subgroup G) [Finite H] [H.Normal] (hcard : IsUnit (Nat.card H : F)) :
    MonoidAlgebra F G ≃+* MonoidAlgebra F (G ⧸ H) × NormalComplementRing H hcard := by
  let e := subgroupAverage H hcard
  have he_idem : e * e = e := subgroupAverage_mul_self H hcard
  have he_comm : ∀ x : MonoidAlgebra F G, x * e = e * x :=
    fun x ↦ commute_subgroupAverage H hcard x
  have h1e_idem : (1 - e) * (1 - e) = 1 - e := by
    calc
      (1 - e) * (1 - e) = (1 - e) * 1 - (1 - e) * e := mul_sub _ _ _
      _ = (1 - e) - (1 * e - e * e) := by rw [mul_one, sub_mul]
      _ = 1 - e := by rw [one_mul, he_idem, sub_self, sub_zero]
  let proj₂ : MonoidAlgebra F G →+* NormalComplementRing H hcard :=
    { toFun := fun x ↦ ⟨x * (1 - e), by
        change x * (1 - e) * e = 0
        rw [mul_assoc, sub_mul, one_mul, he_idem, sub_self, mul_zero]⟩
      map_one' := NormalComplementRing.ext (one_mul (1 - e))
      map_mul' := fun x y ↦ NormalComplementRing.ext <| by
        change (x * y) * (1 - e) = (x * (1 - e)) * (y * (1 - e))
        have hycomm : (1 - e) * y = y * (1 - e) := by
          rw [sub_mul, mul_sub, one_mul, mul_one, ← he_comm y]
        calc
          (x * y) * (1 - e) = x * (y * ((1 - e) * (1 - e))) := by rw [h1e_idem, mul_assoc]
          _ = x * ((y * (1 - e)) * (1 - e)) := by rw [mul_assoc y]
          _ = x * (((1 - e) * y) * (1 - e)) := by rw [hycomm]
          _ = (x * (1 - e)) * (y * (1 - e)) := by simp [mul_assoc]
      map_zero' := NormalComplementRing.ext (zero_mul (1 - e))
      map_add' := fun x y ↦ NormalComplementRing.ext (add_mul x y (1 - e)) }
  let Φ : MonoidAlgebra F G →+* MonoidAlgebra F (G ⧸ H) × NormalComplementRing H hcard :=
    (quotientAugmentation (F := F) H).prod proj₂
  refine RingEquiv.ofBijective Φ ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hx1 : quotientAugmentation H x = 0 := congrArg Prod.fst hx
    have hx2 : x * (1 - e) = 0 := congrArg (fun p ↦ p.2.val) hx
    have hxe : x * e = 0 :=
      (mem_ker_quotientAugmentation_iff_mul_subgroupAverage_eq_zero H hcard).mp
        (RingHom.mem_ker.mpr hx1)
    calc
      x = x * e + x * (1 - e) := by rw [mul_sub, mul_one, add_sub_cancel]
      _ = 0 := by rw [hxe, hx2, add_zero]
  · rintro ⟨y, z⟩
    obtain ⟨x₀, rfl⟩ := quotientAugmentation_surjective H y
    refine ⟨x₀ * e + z.val, Prod.ext ?_ (NormalComplementRing.ext ?_)⟩
    · have hz_ker : quotientAugmentation H z.val = 0 :=
        RingHom.mem_ker.mp
          ((mem_ker_quotientAugmentation_iff_mul_subgroupAverage_eq_zero H hcard).mpr z.2)
      change quotientAugmentation H (x₀ * e + z.val) = quotientAugmentation H x₀
      rw [map_add, map_mul, quotientAugmentation_subgroupAverage H hcard, mul_one, hz_ker,
        add_zero]
    · change (x₀ * e + z.val) * (1 - e) = z.val
      have he1e : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he_idem, sub_self]
      rw [add_mul, mul_assoc, he1e, mul_zero, zero_add, mul_sub, mul_one, z.2, sub_zero]

/-- Under `normalComplementSplitEquiv`, `augmentation F G` factors through the first projection
followed by `augmentation F (G ⧸ H)`. -/
@[simp]
theorem augmentation_normalComplementSplitEquiv_fst {F G : Type*} [CommRing F] [Group G]
    (H : Subgroup G) [Finite H] [H.Normal] (hcard : IsUnit (Nat.card H : F))
    (x : MonoidAlgebra F G) :
    MonoidAlgebra.augmentation F (G ⧸ H) (normalComplementSplitEquiv H hcard x).1 =
      MonoidAlgebra.augmentation F G x :=
  augmentation_quotientAugmentation H x

/-- Under `normalComplementSplitEquiv`, `augUnitSet G U` corresponds to the product
`augUnitSet (G ⧸ H) U ×ˢ {w : NormalComplementRing H hcard | IsUnit w}`. -/
theorem normalComplementSplitEquiv_mem_iff_mem_augUnitSet {F G : Type*} [CommRing F] [Group G]
    (H : Subgroup G) [Finite H] [H.Normal] (hcard : IsUnit (Nat.card H : F))
    (U : Subgroup Fˣ) (x : MonoidAlgebra F G) :
    normalComplementSplitEquiv H hcard x ∈
        augUnitSet (G ⧸ H) U ×ˢ {w : NormalComplementRing H hcard | IsUnit w} ↔
      x ∈ augUnitSet G U := by
  let Φ := normalComplementSplitEquiv H hcard
  simp only [Set.mem_prod, mem_augUnitSet_iff, augmentation_normalComplementSplitEquiv_fst]
  have hu : IsUnit (Φ x).1 ∧ IsUnit (Φ x).2 ↔ IsUnit x :=
    Prod.isUnit_iff.symm.trans
      ⟨fun h ↦ by simpa [Φ] using h.map Φ.symm.toRingHom, fun h ↦ h.map Φ.toRingHom⟩
  exact ⟨fun ⟨⟨h1, haug⟩, h2⟩ ↦ ⟨hu.mp ⟨h1, h2⟩, haug⟩,
    fun ⟨hx, haug⟩ ↦ ⟨⟨(hu.mpr hx).1, haug⟩, (hu.mpr hx).2⟩⟩

/-- If `H` is a normal subgroup of a finite group `G` with `|H|` invertible in the finite field
`F` and `F[G ⧸ H]` has the `n`-sum property with respect to `augUnitSet (G ⧸ H) U`, then `F[G]`
has the `n`-sum property with respect to `augUnitSet G U`. -/
theorem hasNSumProperty_augUnitSet_of_normal_isUnit_card {F G : Type*} [Field F] [Finite F]
    [Group G] [Finite G] (H : Subgroup G) [H.Normal] (hcard : IsUnit (Nat.card H : F))
    (U : Subgroup Fˣ) {n : ℕ}
    (hGH : HasNSumProperty n (augUnitSet (G ⧸ H) U)) :
    HasNSumProperty n (augUnitSet G U) := by
  obtain ⟨h2le, hne2⟩ := two_le_and_card_ne_two_of_hasNSumProperty
    (by rintro _ ⟨u, _, rfl⟩; exact u.isUnit) (hasNSumProperty_of_augUnitSet U hGH)
  let Φ := normalComplementSplitEquiv H hcard
  let R₂ := NormalComplementRing H hcard
  have h2R₂ : HasTwoSumProperty R₂ :=
    hasTwoSumProperty_of_surjective ((RingHom.snd _ R₂).comp Φ.toRingHom)
      (Prod.snd_surjective.comp Φ.surjective)
      ((field_monoidAlgebra_hasTwoSumProperty_iff F G).mpr hne2)
  have hnR₂ : HasNSumProperty n {w : R₂ | IsUnit w} :=
    HasNSumProperty.of_le_of_one_mem h2le isUnit_one h2R₂
  refine HasNSumProperty.map_of_surjective Φ.symm.toAddMonoidHom Φ.symm.surjective
    (fun p hp ↦ ?_) (hGH.prod hnR₂)
  exact (normalComplementSplitEquiv_mem_iff_mem_augUnitSet H hcard U (Φ.symm p)).mp
    (by simpa [Φ] using hp)

/-- Semisimple case: if `|G|` is invertible in the finite field `F` and `F` has the `n`-sum
property with respect to `U ≤ Fˣ`, then `F[G]` has the `n`-sum property with respect to
`augUnitSet G U`. -/
theorem hasNSumProperty_augUnitSet_of_isUnit_card {F G : Type*} [Field F] [Finite F]
    [Group G] [Finite G] (hcard : IsUnit (Nat.card G : F)) (U : Subgroup Fˣ) {n : ℕ}
    (hF : HasNSumProperty n (Units.val '' (U : Set Fˣ))) :
    HasNSumProperty n (augUnitSet G U) := by
  have hcardTop : IsUnit (Nat.card (⊤ : Subgroup G) : F) := by
    simpa [Subgroup.card_top] using hcard
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  exact hasNSumProperty_augUnitSet_of_normal_isUnit_card (⊤ : Subgroup G) hcardTop U
    (hasNSumProperty_augUnitSet_of_subsingleton U hF)

private lemma charP_of_prime_cast_eq_zero {F : Type*} [Field F] {p : ℕ} (hp : p.Prime)
    (hp0 : (p : F) = 0) : CharP F p := by
  have h : ringChar F = p :=
    (hp.eq_one_or_self_of_dvd _ ((ringChar.spec F p).mp hp0)).resolve_left CharP.ringChar_ne_one
  exact h ▸ ringChar.charP F

/-- For any finite `p`-group `G` (regardless of whether `p = char(F)` or `p ≠ char(F)`) and
finite field `F` with the `n`-sum property with respect to `U ≤ Fˣ`, `F[G]` has the `n`-sum
property with respect to `augUnitSet G U`. -/
theorem hasNSumProperty_augUnitSet_of_isPGroup {F G : Type*} [Field F] [Finite F]
    [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) (U : Subgroup Fˣ) {n : ℕ}
    (hF : HasNSumProperty n (Units.val '' (U : Set Fˣ))) :
    HasNSumProperty n (augUnitSet G U) := by
  by_cases hp0 : (p : F) = 0
  · have : CharP F p := charP_of_prime_cast_eq_zero Fact.out hp0
    exact hasNSumProperty_augUnitSet_of_isPGroup_char hG U hF
  · obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hG
    have hcard : IsUnit (Nat.card G : F) := by
      rw [hk, Nat.cast_pow]; exact (isUnit_iff_ne_zero.mpr hp0).pow k
    exact hasNSumProperty_augUnitSet_of_isUnit_card hcard U hF

/-- If `H` is a normal subgroup of `G` with `|H|` invertible in `F` and `G ⧸ H` is a `p`-group,
then `F[G]` has the `n`-sum property with respect to `augUnitSet G U`. -/
theorem hasNSumProperty_augUnitSet_of_isUnit_card_and_isPGroup_quotient {F G : Type*} [Field F]
    [Finite F] [Group G] [Finite G] (H : Subgroup G) [H.Normal]
    (hcard : IsUnit (Nat.card H : F)) {p : ℕ} [Fact p.Prime] (hGH : IsPGroup p (G ⧸ H))
    (U : Subgroup Fˣ) {n : ℕ}
    (hF : HasNSumProperty n (Units.val '' (U : Set Fˣ))) :
    HasNSumProperty n (augUnitSet G U) :=
  let _ : Finite (G ⧸ H) := Quotient.finite _
  hasNSumProperty_augUnitSet_of_normal_isUnit_card H hcard U
    (hasNSumProperty_augUnitSet_of_isPGroup hGH U hF)

/-- Unconditional normal Sylow `p`-subgroup theorem: if `G` is a finite group possessing a normal
Sylow `p`-subgroup `P` where `p = char(F)`, and `F` has the `n`-sum property with respect to
`U ≤ Fˣ`, then `F[G]` has the `n`-sum property with respect to `augUnitSet G U`. -/
theorem hasNSumProperty_augUnitSet_of_normal_sylow {F G : Type*} [Field F] [Finite F] {p : ℕ}
    [Fact p.Prime] [CharP F p] [Group G] [Finite G] (P : Sylow p G)
    [(P : Subgroup G).Normal] (U : Subgroup Fˣ) {n : ℕ}
    (hF : HasNSumProperty n (Units.val '' (U : Set Fˣ))) :
    HasNSumProperty n (augUnitSet G U) := by
  have : Finite (G ⧸ (P : Subgroup G)) := Quotient.finite _
  have hnot_dvd : ¬ p ∣ Nat.card (G ⧸ (P : Subgroup G)) :=
    Subgroup.index_eq_card (P : Subgroup G) ▸ P.not_dvd_index
  have hne0 : (Nat.card (G ⧸ (P : Subgroup G)) : F) ≠ 0 :=
    fun h0 ↦ hnot_dvd ((CharP.cast_eq_zero_iff F p _).mp h0)
  exact hasNSumProperty_augUnitSet_of_normal_sylow_of_quotient P U
    (hasNSumProperty_augUnitSet_of_isUnit_card (isUnit_iff_ne_zero.mpr hne0) U hF)

end CentralIdempotentSplitting

/-! ### 5. Finite Abelian Groups, Dihedral Groups, and Witnesses -/

section AbelianAndDihedral

private lemma hasNSumProperty_augUnitSet_of_prime_normal {F G : Type*} [Field F] [Finite F]
    [Group G] [Finite G] (H : Subgroup G) [H.Normal] {p : ℕ} (hp : p.Prime)
    (hcardH : Nat.card H = p) (U : Subgroup Fˣ) {n : ℕ}
    (hGH : HasNSumProperty n (augUnitSet (G ⧸ H) U)) :
    HasNSumProperty n (augUnitSet G U) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hp0 : (p : F) = 0
  · have : CharP F p := charP_of_prime_cast_eq_zero hp hp0
    exact hasNSumProperty_augUnitSet_of_normal_isPGroup_char H
      (IsPGroup.of_card (n := 1) (by simpa using hcardH)) U hGH
  · exact hasNSumProperty_augUnitSet_of_normal_isUnit_card H
      (hcardH ▸ isUnit_iff_ne_zero.mpr hp0) U hGH

/-- Every finite abelian group `G` over a finite field `F` with the `n`-sum property with respect
to `U ≤ Fˣ` satisfies the `n`-sum property for `F[G]` with respect to `augUnitSet G U`. -/
theorem hasNSumProperty_augUnitSet_of_commGroup {F : Type*} [Field F] [Finite F]
    {G : Type u} [CommGroup G] [Finite G] (U : Subgroup Fˣ) {n : ℕ}
    (hF : HasNSumProperty n (Units.val '' (U : Set Fˣ))) :
    HasNSumProperty n (augUnitSet G U) := by
  suffices hmain : ∀ (m : ℕ) {K : Type u} [CommGroup K] [Finite K],
      Nat.card K = m → HasNSumProperty n (augUnitSet K U) from
    hmain (Nat.card G) rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro K _ _ hcard
    rcases le_or_gt m 1 with hm1 | hm_gt1
    · have hsub : Subsingleton K := Finite.card_le_one_iff_subsingleton.mp (hcard ▸ hm1)
      exact hasNSumProperty_augUnitSet_of_subsingleton U hF
    · let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have : Fact p.Prime := ⟨hp⟩
      have hdvd : p ∣ Nat.card K := hcard ▸ Nat.minFac_dvd m
      obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
      let H : Subgroup K := Subgroup.zpowers g
      have hcardH : Nat.card H = p := by
        rw [Nat.card_zpowers, hg]
      have hfinQ : Finite (K ⧸ H) := Quotient.finite _
      have hlt : Nat.card (K ⧸ H) < m := by
        have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup H
        have hp_gt1 : 1 < p := hp.one_lt
        have hQpos : 0 < Nat.card (K ⧸ H) := Nat.card_pos
        nlinarith
      have hKH : HasNSumProperty n (augUnitSet (K ⧸ H) U) :=
        ih (Nat.card (K ⧸ H)) hlt rfl
      exact hasNSumProperty_augUnitSet_of_prime_normal H hp hcardH U hKH

/-- Canonical quotient homomorphism `DihedralGroup (p * k) →* DihedralGroup k` reducing rotation
and reflection indices modulo `k`. -/
def dihedralModHom (p k : ℕ) : DihedralGroup (p * k) →* DihedralGroup k where
  toFun x :=
    match x with
    | .r i => .r (ZMod.castHom (dvd_mul_left k p) (ZMod k) i)
    | .sr i => .sr (ZMod.castHom (dvd_mul_left k p) (ZMod k) i)
  map_one' := by rw [DihedralGroup.one_def, DihedralGroup.one_def]; simp
  map_mul' x y := by cases x <;> cases y <;> simp [map_add, map_sub]

@[simp]
private lemma dihedralModHom_r (p k : ℕ) (i : ZMod (p * k)) :
    dihedralModHom p k (.r i) = .r (ZMod.castHom (dvd_mul_left k p) (ZMod k) i) := by
  rfl

@[simp]
private lemma dihedralModHom_sr (p k : ℕ) (i : ZMod (p * k)) :
    dihedralModHom p k (.sr i) = .sr (ZMod.castHom (dvd_mul_left k p) (ZMod k) i) := by
  rfl

/-- For `k ≠ 0`, `dihedralModHom p k : DihedralGroup (p * k) →* DihedralGroup k` is surjective. -/
theorem dihedralModHom_surjective (p k : ℕ) [NeZero k] :
    Function.Surjective (dihedralModHom p k) := fun y ↦ by
  cases y with
  | r j =>
    refine ⟨.r (j.val : ZMod (p * k)), ?_⟩
    rw [dihedralModHom_r, map_natCast, ZMod.natCast_zmod_val]
  | sr j =>
    refine ⟨.sr (j.val : ZMod (p * k)), ?_⟩
    rw [dihedralModHom_sr, map_natCast, ZMod.natCast_zmod_val]

/-- Every finite dihedral group `DihedralGroup m` (`m ≠ 0`) over a finite field `F` with the
`n`-sum property with respect to `U ≤ Fˣ` satisfies the `n`-sum property for
`F[DihedralGroup m]` with respect to `augUnitSet (DihedralGroup m) U`. -/
theorem hasNSumProperty_augUnitSet_dihedralGroup {F : Type*} [Field F] [Finite F]
    (m : ℕ) [NeZero m] (U : Subgroup Fˣ) {n : ℕ}
    (hF : HasNSumProperty n (Units.val '' (U : Set Fˣ))) :
    HasNSumProperty n (augUnitSet (DihedralGroup m) U) := by
  suffices hmain : ∀ k : ℕ, 1 ≤ k → HasNSumProperty n (augUnitSet (DihedralGroup k) U) from
    hmain m (Nat.pos_of_ne_zero (NeZero.ne m))
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk1
    have : NeZero k := ⟨by omega⟩
    rcases eq_or_lt_of_le hk1 with rfl | hk_gt1
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have h2 : IsPGroup 2 (DihedralGroup 1) :=
        IsPGroup.of_card (n := 1) (by rw [DihedralGroup.nat_card]; rfl)
      exact hasNSumProperty_augUnitSet_of_isPGroup h2 U hF
    · let p := k.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      obtain ⟨q, hkq⟩ := Nat.minFac_dvd k
      have hq1 : 1 ≤ q := by
        rcases eq_zero_or_pos q with rfl | hpos
        · simp at hkq; omega
        · omega
      have hq_lt : q < k := by have := hp.two_le; nlinarith
      have : NeZero q := ⟨by omega⟩
      have : NeZero (p * q) := ⟨by nlinarith⟩
      let φ := dihedralModHom p q
      let H := φ.ker
      let eQ : (DihedralGroup (p * q) ⧸ H) ≃* DihedralGroup q :=
        QuotientGroup.quotientKerEquivOfSurjective φ (dihedralModHom_surjective p q)
      have hcardH : Nat.card H = p := by
        have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup H
        rw [DihedralGroup.nat_card, Nat.card_congr eQ.toEquiv, DihedralGroup.nat_card] at hlag
        nlinarith
      have hQuot : HasNSumProperty n (augUnitSet (DihedralGroup (p * q) ⧸ H) U) :=
        hasNSumProperty_augUnitSet_of_mulEquiv eQ.symm U (ih q hq_lt hq1)
      exact hkq ▸ hasNSumProperty_augUnitSet_of_prime_normal H hp hcardH U hQuot

/-- Formulation of `hasNSumProperty_augUnitSet_dihedralGroup` with an explicit `1 ≤ m` bound. -/
theorem hasNSumProperty_augUnitSet_dihedralGroup_of_one_le {F : Type*} [Field F] [Finite F]
    {m : ℕ} (hm : 1 ≤ m) (U : Subgroup Fˣ) {n : ℕ}
    (hF : HasNSumProperty n (Units.val '' (U : Set Fˣ))) :
    HasNSumProperty n (augUnitSet (DihedralGroup m) U) :=
  let _ : NeZero m := ⟨by omega⟩
  hasNSumProperty_augUnitSet_dihedralGroup m U hF

/-- If `G` is a finite group that is either commutative (`IsMulCommutative G`) or isomorphic to
`DihedralGroup m` for some `1 ≤ m`, then `F[G]` has the `n`-sum property with respect to
`augUnitSet G U`. -/
theorem hasNSumProperty_augUnitSet_of_commGroup_or_dihedralGroup {F G : Type*} [Field F]
    [Finite F] [Group G] [Finite G]
    (hG : IsMulCommutative G ∨ ∃ m : ℕ, 1 ≤ m ∧ Nonempty (G ≃* DihedralGroup m))
    (U : Subgroup Fˣ) {n : ℕ}
    (hF : HasNSumProperty n (Units.val '' (U : Set Fˣ))) :
    HasNSumProperty n (augUnitSet G U) := by
  rcases hG with hcomm | ⟨m, hm, ⟨e⟩⟩
  · let cG : CommGroup G :=
      { (inferInstance : Group G) with mul_comm := fun a b ↦ mul_comm' a b }
    exact @hasNSumProperty_augUnitSet_of_commGroup F _ _ G cG _ U n hF
  · exact hasNSumProperty_augUnitSet_of_mulEquiv e.symm U
      (hasNSumProperty_augUnitSet_dihedralGroup_of_one_le hm U hF)

/-! #### Sharpness and Non-Vacuity Witnesses -/

/-- Over `ZMod 2`, no group ring `MonoidAlgebra (ZMod 2) G` can satisfy the `n`-sum property with
respect to `augUnitSet G U` for any `n : ℕ` and any subgroup `U ≤ (ZMod 2)ˣ`. -/
theorem not_hasNSumProperty_augUnitSet_zmod_two (G : Type*) [Group G] (U : Subgroup (ZMod 2)ˣ)
    (n : ℕ) : ¬ HasNSumProperty n (augUnitSet G U) := fun h ↦ by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (two_le_and_card_ne_two_of_hasNSumProperty (by rintro _ ⟨u, _, rfl⟩; exact u.isUnit)
    (hasNSumProperty_of_augUnitSet U h)).2 (by simp)

/-- Non-vacuity witness on `MonoidAlgebra (ZMod 3) (DihedralGroup 3)`: `DihedralGroup 3` (`D₆`)
is non-abelian, has order `6` divisible by `char(ZMod 3) = 3` (not semisimple), and is not a
`p`-group for any prime `p`, yet `MonoidAlgebra (ZMod 3) (DihedralGroup 3)` has the `2`-sum
property with respect to `augUnitSet (DihedralGroup 3) ⊤`. -/
theorem dihedral_three_zmod_three_witness :
    ¬ IsMulCommutative (DihedralGroup 3) ∧
      ¬ IsUnit (Nat.card (DihedralGroup 3) : ZMod 3) ∧
      (∀ p : ℕ, p.Prime → ¬ IsPGroup p (DihedralGroup 3)) ∧
      HasNSumProperty 2 (augUnitSet (DihedralGroup 3) (⊤ : Subgroup (ZMod 3)ˣ)) := by
  refine ⟨DihedralGroup.not_commutative (by decide) (by decide), ?_, ?_, ?_⟩
  · rw [show (Nat.card (DihedralGroup 3) : ZMod 3) = 0 by rw [DihedralGroup.nat_card]; decide]
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact not_isUnit_zero
  · intro p hp hP
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
    rw [DihedralGroup.nat_card] at hk
    have h2pk : 2 ∣ p ^ k := hk ▸ ⟨3, rfl⟩
    have h3pk : 3 ∣ p ^ k := hk ▸ ⟨2, by norm_num⟩
    have hp2 : 2 = p :=
      (hp.eq_one_or_self_of_dvd 2 (Nat.prime_two.dvd_of_dvd_pow h2pk)).resolve_left (by decide)
    exact (by decide : ¬ (3 ∣ 2)) (hp2.symm ▸ (by decide : Nat.Prime 3).dvd_of_dvd_pow h3pk)
  · have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hF3 : HasTwoSumProperty (ZMod 3) := hasTwoSumProperty_of_field (by simp)
    have hset : Units.val '' ((⊤ : Subgroup (ZMod 3)ˣ) : Set (ZMod 3)ˣ) =
        {u : ZMod 3 | IsUnit u} := by
      ext x; exact ⟨fun ⟨u, _, hx⟩ ↦ hx ▸ u.isUnit, fun hx ↦ ⟨hx.unit, trivial, hx.unit_spec⟩⟩
    rw [hasTwoSumProperty_def, ← hset] at hF3
    exact hasNSumProperty_augUnitSet_dihedralGroup 3 ⊤ hF3

/-- Proper-subgroup witness on `MonoidAlgebra (ZMod 5) (DihedralGroup 5)`: `U = ⟨-1⟩ < (ZMod 5)ˣ`
is a proper subgroup containing `-1`, `ZMod 5` has the `4`-sum property with respect to `U`,
`DihedralGroup 5` (`D₁₀`) is non-abelian with non-invertible order `10 = 0` in `ZMod 5`, and
`MonoidAlgebra (ZMod 5) (DihedralGroup 5)` has the `4`-sum property with respect to
`augUnitSet (DihedralGroup 5) U`. -/
theorem dihedral_five_zmod_five_proper_subgroup_witness :
    let U : Subgroup (ZMod 5)ˣ := Subgroup.zpowers (-1)
    U ≠ ⊤ ∧ (-1 : (ZMod 5)ˣ) ∈ U ∧
      ¬ IsMulCommutative (DihedralGroup 5) ∧
      ¬ IsUnit (Nat.card (DihedralGroup 5) : ZMod 5) ∧
      HasNSumProperty 4 (augUnitSet (DihedralGroup 5) U) := by
  intro U
  have h1 : (1 : ZMod 5) ∈ Units.val '' (U : Set (ZMod 5)ˣ) := ⟨1, U.one_mem, rfl⟩
  have hm1 : (-1 : ZMod 5) ∈ Units.val '' (U : Set (ZMod 5)ˣ) :=
    ⟨-1, Subgroup.mem_zpowers (-1), rfl⟩
  have hmk : ∀ (a b c d x : ZMod 5), a ∈ Units.val '' (U : Set (ZMod 5)ˣ) →
      b ∈ Units.val '' (U : Set (ZMod 5)ˣ) → c ∈ Units.val '' (U : Set (ZMod 5)ˣ) →
      d ∈ Units.val '' (U : Set (ZMod 5)ˣ) → a + b + c + d = x →
      ∃ f : Fin 4 → ZMod 5, (∀ i, f i ∈ Units.val '' (U : Set (ZMod 5)ˣ)) ∧ ∑ i, f i = x :=
    fun a b c d x ha hb hc hd hs ↦ ⟨![a, b, c, d], fun i ↦ by fin_cases i <;> assumption,
      by rw [Fin.sum_univ_four]; simpa [add_assoc] using hs⟩
  refine ⟨?_, Subgroup.mem_zpowers (-1), DihedralGroup.not_commutative (by decide) (by decide),
    ?_, ?_⟩
  · intro htop
    let u2 : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ trivial : u2 ∈ U)
    have hsq : u2 * u2 = 1 := by
      rw [← hk, ← mul_zpow, show (-1 : (ZMod 5)ˣ) * (-1) = 1 by ext; decide, one_zpow]
    exact (by decide : (4 : ZMod 5) ≠ 1) (congrArg Units.val hsq)
  · rw [show (Nat.card (DihedralGroup 5) : ZMod 5) = 0 by rw [DihedralGroup.nat_card]; decide]
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact not_isUnit_zero
  · have hsum5 : HasNSumProperty 4 (Units.val '' (U : Set (ZMod 5)ˣ)) := fun x ↦ by
      fin_cases x
      · exact hmk 1 1 (-1) (-1) 0 h1 h1 hm1 hm1 rfl
      · exact hmk (-1) (-1) (-1) (-1) 1 hm1 hm1 hm1 hm1 rfl
      · exact hmk 1 1 1 (-1) 2 h1 h1 h1 hm1 rfl
      · exact hmk 1 (-1) (-1) (-1) 3 h1 hm1 hm1 hm1 rfl
      · exact hmk 1 1 1 1 4 h1 h1 h1 h1 rfl
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact hasNSumProperty_augUnitSet_dihedralGroup 5 U hsum5

end AbelianAndDihedral

end Papers.arxiv_2607_00404
