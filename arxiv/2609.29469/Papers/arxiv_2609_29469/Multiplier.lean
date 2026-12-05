module

/- Source paper attribution (adapted work):
   Title: A geometric proof of Peck's theorem
   Authors: Kavita Dhanda, Josh Flynn, Alan Haynes
   Source: https://arxiv.org/abs/2609.29469 (arXiv:2609.29469, 2026-09-24, math.NT)
   Copyright: Copyright (c) 2026 Kavita Dhanda, Josh Flynn, Alan Haynes
   License: Creative Commons Attribution 4.0 International (CC BY 4.0)
   License URL: https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: Provided as-is without warranties per Section 5 of CC BY 4.0.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: Prepared without endorsement by the original authors or arXiv. -/

public import Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.RingTheory.DedekindDomain.Different
public import TauCeti.Algebra.Ring.Subgroup
import Mathlib.GroupTheory.IndexNSmul
import TauCeti.Algebra.Module.Lattice
import TauCeti.NumberTheory.NumberField.Units.Basic

/-!
# Multiplier Rings and Unit Lattices for Full Lattices in Number Fields

This module formalizes the multiplier ring `Z_Λ` of a full `ℤ`-lattice `Λ` in a number field `K`,
its unit group `Z_Λˣ`, its action on the trace-dual lattice `Λ*`, and its full-rank embedding into
the Dirichlet unit lattice, from Section 2 (`lem.Multiplier`) and Section 4 of Dhanda, Flynn, and
Haynes, *A geometric proof of Peck's theorem* (`arXiv:2609.29469`).

## Main declarations

* `Papers.arxiv_2609_29469.multiplierRing`: the multiplier ring
  `{γ : 𝓞 K | ∀ x ∈ Λ, (γ : K) * x ∈ Λ}` as a subring of `𝓞 K`, defined as the preimage of
  `Λ.toAddSubgroup.multiplierRing`.
* `Papers.arxiv_2609_29469.multiplierUnitsSubgroup`: `Z_Λˣ` realized as a subgroup of `(𝓞 K)ˣ`,
  with `Papers.arxiv_2609_29469.multiplierUnitsEquiv`.
* `Papers.arxiv_2609_29469.mul_mem_traceDual_of_mem_multiplierRing` and
  `Papers.arxiv_2609_29469.unit_smul_traceDual_eq`: action of `Z_Λ` and `Z_Λˣ` on
  `Submodule.traceDual ℤ ℚ Λ`.
* `Papers.arxiv_2609_29469.exists_pos_nat_smul_le_multiplierRing`,
  `Papers.arxiv_2609_29469.instIsLattice_multiplierLattice`,
  `Papers.arxiv_2609_29469.finiteIndex_multiplierUnitsSubgroup`,
  `Papers.arxiv_2609_29469.isZLattice_logEmbedding_multiplierUnits`, and
  `Papers.arxiv_2609_29469.natCard_quotient_multiplierRing_span_nat`: commensurability of `Z_Λ`
  with `𝓞 K`, full-lattice structure of `Z_Λ` and its log-unit image, and quotient cardinality
  `|Z_Λ ⧸ m Z_Λ| = m ^ [K : ℚ]`.

## Source correspondence

* `PeckGeomV2.11.tex` (arXiv:2609.29469), Section 2 (`lem.Multiplier`, lines 229–240):
  `multiplierRing`, `mul_mem_traceDual_of_mem_multiplierRing`, `unit_smul_traceDual_eq`,
  `finiteIndex_multiplierUnitsSubgroup`, `isZLattice_logEmbedding_multiplierUnits`.
* `PeckGeomV2.11.tex` (arXiv:2609.29469), Section 4 (quotient cardinality):
  `finite_quotient_multiplierRing_span_nat`, `natCard_quotient_multiplierRing_span_nat`.

## Formalization Notes

None.
-/

@[expose] public section

open Module NumberField NumberField.Units
open scoped NumberField Pointwise

namespace Papers.arxiv_2609_29469

section MultiplierRing

variable {K : Type*} [Field K]

/-- The multiplier ring `Z_Λ = {γ ∈ 𝓞 K | γ Λ ⊆ Λ}` of a `ℤ`-submodule `Λ` of `K`,
defined as the preimage of `Λ.toAddSubgroup.multiplierRing` in `𝓞 K`. -/
def multiplierRing (Λ : Submodule ℤ K) : Subring (𝓞 K) :=
  Λ.toAddSubgroup.multiplierRing.comap (IsScalarTower.toAlgHom ℤ (𝓞 K) K).toRingHom

/-- Canonical `comap` definition of `multiplierRing`. -/
theorem multiplierRing_eq_comap (Λ : Submodule ℤ K) :
    multiplierRing Λ =
      Λ.toAddSubgroup.multiplierRing.comap (IsScalarTower.toAlgHom ℤ (𝓞 K) K).toRingHom :=
  rfl

/-- Carrier characterization of `multiplierRing`. -/
theorem multiplierRing_def (Λ : Submodule ℤ K) :
    (multiplierRing Λ : Set (𝓞 K)) = {γ : 𝓞 K | ∀ x ∈ Λ, (γ : K) * x ∈ Λ} := by
  ext γ
  simp [multiplierRing, AddSubgroup.mem_multiplierRing]

@[simp, grind =]
theorem mem_multiplierRing {Λ : Submodule ℤ K} {γ : 𝓞 K} :
    γ ∈ multiplierRing Λ ↔ ∀ x ∈ Λ, (γ : K) * x ∈ Λ :=
  AddSubgroup.mem_multiplierRing

/-- Canonical coercion from units of the multiplier ring `Z_Λ` into the ambient field `K`. -/
instance instCoeMultiplierUnits (Λ : Submodule ℤ K) : CoeOut (multiplierRing Λ)ˣ K :=
  ⟨fun u ↦ (((u : multiplierRing Λ) : 𝓞 K) : K)⟩

theorem multiplierRing_unit_coe_def {Λ : Submodule ℤ K} (u : (multiplierRing Λ)ˣ) :
    (u : K) = (((u : multiplierRing Λ) : 𝓞 K) : K) := rfl

theorem multiplierRing_unit_coe_one (Λ : Submodule ℤ K) :
    ((1 : (multiplierRing Λ)ˣ) : K) = 1 := rfl

theorem multiplierRing_unit_coe_mul {Λ : Submodule ℤ K} (u v : (multiplierRing Λ)ˣ) :
    ((u * v : (multiplierRing Λ)ˣ) : K) = (u : K) * (v : K) := by
  simp only [multiplierRing_unit_coe_def, Units.val_mul, Subring.coe_mul, map_mul]

@[simp]
theorem multiplierRing_unit_coe_inv {Λ : Submodule ℤ K} (u : (multiplierRing Λ)ˣ) :
    ((u⁻¹ : (multiplierRing Λ)ˣ) : K) = (u : K)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← multiplierRing_unit_coe_mul, inv_mul_cancel, multiplierRing_unit_coe_one]

/-- The group `Z_Λˣ` embedded as a subgroup of `(𝓞 K)ˣ`. -/
def multiplierUnitsSubgroup (Λ : Submodule ℤ K) : Subgroup (𝓞 K)ˣ :=
  (Units.map (multiplierRing Λ).subtype.toMonoidHom).range

/-- Explicit range definition of `multiplierUnitsSubgroup`. -/
theorem multiplierUnitsSubgroup_def (Λ : Submodule ℤ K) :
    multiplierUnitsSubgroup Λ = (Units.map (multiplierRing Λ).subtype.toMonoidHom).range := rfl

/-- Multiplicative isomorphism between `(multiplierRing Λ)ˣ` and `multiplierUnitsSubgroup Λ`. -/
noncomputable def multiplierUnitsEquiv (Λ : Submodule ℤ K) :
    (multiplierRing Λ)ˣ ≃* multiplierUnitsSubgroup Λ :=
  MonoidHom.ofInjective (Units.map_injective (f := (multiplierRing Λ).subtype.toMonoidHom)
    Subtype.coe_injective)

@[simp]
theorem coe_multiplierUnitsEquiv (Λ : Submodule ℤ K) (u : (multiplierRing Λ)ˣ) :
    (multiplierUnitsEquiv Λ u : (𝓞 K)ˣ) =
      Units.map (multiplierRing Λ).subtype.toMonoidHom u :=
  MonoidHom.ofInjective_apply _ (x := u)

@[simp]
theorem coe_multiplierUnitsEquiv_symm (Λ : Submodule ℤ K) (u : multiplierUnitsSubgroup Λ) :
    (((multiplierUnitsEquiv Λ).symm u : (multiplierRing Λ)ˣ) : multiplierRing Λ).val =
      ((u : (𝓞 K)ˣ) : 𝓞 K) := by
  have h := congrArg (fun v : (𝓞 K)ˣ ↦ (v : 𝓞 K))
    (MonoidHom.apply_ofInjective_symm
      (Units.map_injective (f := (multiplierRing Λ).subtype.toMonoidHom) Subtype.coe_injective) u)
  rw [Units.coe_map] at h
  exact h

theorem coe_coe_multiplierUnitsEquiv (Λ : Submodule ℤ K) (u : (multiplierRing Λ)ˣ) :
    ((multiplierUnitsEquiv Λ u : (𝓞 K)ˣ) : K) = (u : K) := by
  have h := congrArg (fun v : (𝓞 K)ˣ ↦ (v : K)) (coe_multiplierUnitsEquiv Λ u)
  rw [Units.coe_map] at h
  exact h

private theorem inv_mem_multiplierRing_of_unit [NumberField K] {Λ : Submodule ℤ K}
    {u : (𝓞 K)ˣ} (hu : (u : 𝓞 K) ∈ multiplierRing Λ) :
    ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ∈ multiplierRing Λ := by
  let P := minpoly ℤ (u : 𝓞 K)
  let q : 𝓞 K := Polynomial.eval₂ (Int.castRingHom (𝓞 K)) (u : 𝓞 K) P.divX
  have hq : q ∈ multiplierRing Λ := by
    let q' : multiplierRing Λ :=
      Polynomial.eval₂ (Int.castRingHom (multiplierRing Λ)) ⟨(u : 𝓞 K), hu⟩ P.divX
    have hcomp : (multiplierRing Λ).subtype.comp (Int.castRingHom (multiplierRing Λ)) =
        Int.castRingHom (𝓞 K) := RingHom.ext_int _ _
    have hcoe : (q' : 𝓞 K) = q := by
      change (multiplierRing Λ).subtype q' = q
      rw [Polynomial.hom_eval₂ P.divX (Int.castRingHom (multiplierRing Λ))
        (multiplierRing Λ).subtype ⟨(u : 𝓞 K), hu⟩, hcomp]
      rfl
    exact hcoe ▸ q'.2
  have hroot : (u : 𝓞 K) * q + (P.coeff 0 : 𝓞 K) = 0 := by
    have hdiv := congrArg (Polynomial.eval₂ (Int.castRingHom (𝓞 K)) (u : 𝓞 K))
      (Polynomial.X_mul_divX_add P)
    have hp0 : Polynomial.eval₂ (Int.castRingHom (𝓞 K)) (u : 𝓞 K) P = 0 := by
      simpa [Polynomial.aeval_def] using minpoly.aeval ℤ (u : 𝓞 K)
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C,
      hp0] at hdiv
    simpa [q, eq_intCast] using hdiv
  have hinv_eq : ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * (P.coeff 0 : 𝓞 K) = -q := by
    have h1 := congrArg (fun t ↦ ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * t) hroot
    simp only [mul_add, ← mul_assoc, Units.inv_mul, one_mul, mul_zero] at h1
    exact eq_neg_of_add_eq_zero_right h1
  rcases TauCeti.NumberField.Units.coeff_zero_minpoly_eq_one_or_neg_one u with hc | hc
  · rw [hc, Int.cast_one, mul_one] at hinv_eq
    rw [hinv_eq]
    exact (multiplierRing Λ).neg_mem hq
  · rw [hc, Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_inj] at hinv_eq
    rw [hinv_eq]
    exact hq

@[simp]
theorem mem_multiplierUnitsSubgroup [NumberField K] {Λ : Submodule ℤ K} {u : (𝓞 K)ˣ} :
    u ∈ multiplierUnitsSubgroup Λ ↔ (u : 𝓞 K) ∈ multiplierRing Λ := by
  constructor
  · rintro ⟨v, rfl⟩
    exact (v : multiplierRing Λ).2
  · intro hu
    refine ⟨⟨⟨(u : 𝓞 K), hu⟩, ⟨((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K), inv_mem_multiplierRing_of_unit hu⟩,
      Subtype.ext (Units.mul_inv u), Subtype.ext (Units.inv_mul u)⟩, ?_⟩
    ext
    rfl

end MultiplierRing

section TraceDual

variable {K : Type*} [Field K] [CharZero K]

/-- Multiplication by any element of `Z_Λ` stabilizes the trace dual `Λ*`. -/
theorem mul_mem_traceDual_of_mem_multiplierRing {Λ : Submodule ℤ K} {γ : 𝓞 K}
    (hγ : γ ∈ multiplierRing Λ) {x : K} (hx : x ∈ Submodule.traceDual ℤ ℚ Λ) :
    (γ : K) * x ∈ Submodule.traceDual ℤ ℚ Λ := by
  rw [Submodule.mem_traceDual] at hx ⊢
  intro a ha
  have hcomm : Algebra.traceForm ℚ K ((γ : K) * x) a = Algebra.traceForm ℚ K x ((γ : K) * a) := by
    simp only [Algebra.traceForm_apply]
    ring_nf
  rw [hcomm]
  exact hx ((γ : K) * a) (mem_multiplierRing.mp hγ a ha)

/-- Multiplication by a unit of `Z_Λ` preserves membership in the trace dual `Λ*`. -/
theorem unit_mul_mem_traceDual_iff {Λ : Submodule ℤ K} (u : (multiplierRing Λ)ˣ) {x : K} :
    (u : K) * x ∈ Submodule.traceDual ℤ ℚ Λ ↔ x ∈ Submodule.traceDual ℤ ℚ Λ := by
  refine ⟨fun h ↦ ?_, fun h ↦ mul_mem_traceDual_of_mem_multiplierRing (u : multiplierRing Λ).2 h⟩
  have h' := mul_mem_traceDual_of_mem_multiplierRing (u⁻¹ : (multiplierRing Λ)ˣ).1.2 h
  have hu : ((u⁻¹ : (multiplierRing Λ)ˣ) : K) * ((u : K) * x) = x := by
    rw [multiplierRing_unit_coe_inv, ← mul_assoc, inv_mul_cancel₀, one_mul]
    intro h0
    have h1 := congrArg (fun t : K ↦ ((u⁻¹ : (multiplierRing Λ)ˣ) : K) * t) h0
    rw [← multiplierRing_unit_coe_mul, inv_mul_cancel, multiplierRing_unit_coe_one, mul_zero] at h1
    exact one_ne_zero h1
  simpa only [multiplierRing_unit_coe_def, hu] using h'

/-- Every unit `u ∈ Z_Λˣ` fixes the trace-dual lattice `Λ*` setwise: `u • Λ* = Λ*`. -/
theorem unit_smul_traceDual_eq {Λ : Submodule ℤ K} (u : (multiplierRing Λ)ˣ) :
    (u : K) • Submodule.traceDual ℤ ℚ Λ = Submodule.traceDual ℤ ℚ Λ := by
  ext x
  rw [Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (unit_mul_mem_traceDual_iff u).mpr hy
  · intro hx
    refine ⟨((u⁻¹ : (multiplierRing Λ)ˣ) : K) * x, (unit_mul_mem_traceDual_iff u⁻¹).mpr hx, ?_⟩
    have hu : (u : K) * ((u⁻¹ : (multiplierRing Λ)ˣ) : K) = 1 := by
      rw [← multiplierRing_unit_coe_mul, mul_inv_cancel, multiplierRing_unit_coe_one]
    simp only [smul_eq_mul, ← mul_assoc, hu, one_mul]

end TraceDual

section LatticeStructure

variable {K : Type*} [Field K] [NumberField K]

/-- The ring of integers `𝓞 K` viewed as a `ℤ`-submodule of `K` is a full `ℤ`-lattice. -/
private theorem isLattice_integralClosure :
    ((integralClosure ℤ K).toSubmodule : Submodule ℤ K).IsFullLattice ℚ := by
  have heq : (integralClosure ℤ K).toSubmodule =
      Submodule.span ℤ (Set.range (NumberField.integralBasis K)) := by
    ext x
    rw [NumberField.mem_span_integralBasis]
    exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩
  rw [heq]
  exact Submodule.isFullLattice_span (Set.finite_range _) (NumberField.integralBasis K).span_eq

private theorem exists_pos_nat_smul_commensurable (Λ : Submodule ℤ K) [Λ.IsFullLattice ℚ] :
    ∃ N₁ N₂ : ℕ, 0 < N₁ ∧ 0 < N₂ ∧
      (∀ x ∈ (integralClosure ℤ K).toSubmodule, (N₁ : ℤ) • x ∈ Λ) ∧
      (∀ x ∈ Λ, (N₂ : ℤ) • x ∈ (integralClosure ℤ K).toSubmodule) := by
  have hOK := isLattice_integralClosure (K := K)
  obtain ⟨r₁, hr₁, h₁⟩ := Submodule.IsLattice.exists_ne_zero_forall_smul_mem ℚ Λ
    (Submodule.IsFullLattice.span_eq_top (A := ℚ) (M := Λ)) hOK.fg
  obtain ⟨r₂, hr₂, h₂⟩ := Submodule.IsLattice.exists_ne_zero_forall_smul_mem ℚ
    (integralClosure ℤ K).toSubmodule hOK.span_eq_top (Submodule.IsLattice.fg ℚ Λ)
  refine ⟨r₁.natAbs, r₂.natAbs, Int.natAbs_pos.mpr hr₁, Int.natAbs_pos.mpr hr₂, ?_, ?_⟩
  · intro x hx
    rcases Int.natAbs_eq r₁ with hr | hr
    · rw [← hr]; exact h₁ x hx
    · have hneg : (r₁.natAbs : ℤ) • x = -(r₁ • x) := by
        rw [neg_eq_iff_eq_neg.mp hr.symm, neg_smul]
      rw [hneg]
      exact Λ.neg_mem (h₁ x hx)
  · intro x hx
    rcases Int.natAbs_eq r₂ with hr | hr
    · rw [← hr]; exact h₂ x hx
    · have hneg : (r₂.natAbs : ℤ) • x = -(r₂ • x) := by
        rw [neg_eq_iff_eq_neg.mp hr.symm, neg_smul]
      rw [hneg]
      exact (integralClosure ℤ K).toSubmodule.neg_mem (h₂ x hx)

/-- There exists a positive integer `N` such that `N • 𝓞 K ⊆ Z_Λ` inside `𝓞 K`. -/
theorem exists_pos_nat_smul_le_multiplierRing (Λ : Submodule ℤ K) [Λ.IsFullLattice ℚ] :
    ∃ N : ℕ, 0 < N ∧
      (N : ℤ) • (⊤ : Submodule ℤ (𝓞 K)) ≤ (multiplierRing Λ).toAddSubgroup.toIntSubmodule := by
  obtain ⟨N₁, N₂, hN₁, hN₂, h₁, h₂⟩ := exists_pos_nat_smul_commensurable Λ
  refine ⟨N₁ * N₂, Nat.mul_pos hN₁ hN₂, ?_⟩
  intro z hz
  rw [Submodule.mem_smul_pointwise_iff_exists] at hz
  obtain ⟨γ, -, rfl⟩ := hz
  change ((N₁ * N₂ : ℕ) : ℤ) • γ ∈ multiplierRing Λ
  rw [mem_multiplierRing]
  intro y hy
  obtain ⟨δ, hδ⟩ : ∃ δ : 𝓞 K, (δ : K) = (N₂ : ℤ) • y := by
    have hmem := h₂ y hy
    exact ⟨⟨(N₂ : ℤ) • y, hmem⟩, rfl⟩
  have hprod : (γ : K) * ((N₂ : ℤ) • y) ∈ (integralClosure ℤ K).toSubmodule := by
    rw [← hδ]
    exact (γ * δ).2
  have hstep : (((((N₁ * N₂ : ℕ) : ℤ) • γ : 𝓞 K) : K) * y) =
      (N₁ : ℤ) • ((γ : K) * ((N₂ : ℤ) • y)) := by
    simp only [zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul]
    push_cast
    ring
  rw [hstep]
  exact h₁ _ hprod

omit [NumberField K] in
/-- The multiplier ring `Z_Λ` embedded as a `ℤ`-submodule of `K`. -/
def multiplierLattice (Λ : Submodule ℤ K) : Submodule ℤ K :=
  ((multiplierRing Λ).toAddSubgroup.toIntSubmodule).map
    (IsScalarTower.toAlgHom ℤ (𝓞 K) K).toLinearMap

omit [NumberField K] in
@[simp]
theorem mem_multiplierLattice {Λ : Submodule ℤ K} {x : K} :
    x ∈ multiplierLattice Λ ↔ ∃ γ ∈ multiplierRing Λ, (γ : K) = x := by
  simp only [multiplierLattice, Submodule.mem_map]
  rfl

omit [NumberField K] in
/-- The `ℤ`-linear equivalence between `multiplierRing Λ` and `multiplierLattice Λ`. -/
noncomputable def multiplierLatticeEquiv (Λ : Submodule ℤ K) :
    multiplierRing Λ ≃ₗ[ℤ] multiplierLattice Λ :=
  let f : multiplierRing Λ →ₗ[ℤ] K :=
    (IsScalarTower.toAlgHom ℤ (𝓞 K) K).toLinearMap.comp
      (multiplierRing Λ).toAddSubgroup.toIntSubmodule.subtype
  have hf : Function.Injective f :=
    RingOfIntegers.coe_injective.comp Subtype.coe_injective
  (LinearEquiv.ofInjective f hf).trans <|
    LinearEquiv.ofEq (LinearMap.range f) (multiplierLattice Λ) <| by
      ext x
      simp only [LinearMap.mem_range, mem_multiplierLattice]
      constructor
      · rintro ⟨⟨γ, hγ⟩, rfl⟩
        exact ⟨γ, hγ, rfl⟩
      · rintro ⟨γ, hγ, rfl⟩
        exact ⟨⟨γ, hγ⟩, rfl⟩

/-- The multiplier ring `Z_Λ` mapped into `K` is a full `ℤ`-lattice in `K`. -/
instance instIsLattice_multiplierLattice (Λ : Submodule ℤ K) [Λ.IsFullLattice ℚ] :
    (multiplierLattice Λ).IsFullLattice ℚ := by
  have : ((integralClosure ℤ K).toSubmodule : Submodule ℤ K).IsFullLattice ℚ :=
    isLattice_integralClosure (K := K)
  obtain ⟨N, hN, hNle⟩ := exists_pos_nat_smul_le_multiplierRing Λ
  refine Submodule.IsFullLattice.of_nsmul_mem_of_nsmul_mem
    (N := (integralClosure ℤ K).toSubmodule) (M := multiplierLattice Λ) hN.ne' ?_ ?_
  · intro v hv
    let γ : 𝓞 K := ⟨v, hv⟩
    have hmem : (N : ℤ) • γ ∈ (multiplierRing Λ).toAddSubgroup.toIntSubmodule :=
      hNle (Submodule.smul_mem_pointwise_smul γ (N : ℤ) ⊤ Submodule.mem_top)
    rw [mem_multiplierLattice]
    refine ⟨(N : ℤ) • γ, hmem, ?_⟩
    change (N : ℤ) • v = N • v
    exact natCast_zsmul v N
  · intro v hv
    obtain ⟨γ, -, rfl⟩ := mem_multiplierLattice.mp hv
    exact (N • γ).2

/-- `Z_Λ` is a free `ℤ`-module. -/
instance instModuleFree_multiplierRing (Λ : Submodule ℤ K) [Λ.IsFullLattice ℚ] :
    Module.Free ℤ (multiplierRing Λ) :=
  have := Submodule.IsLattice.free ℚ (multiplierLattice Λ)
  Module.Free.of_equiv (multiplierLatticeEquiv Λ).symm

/-- `Z_Λ` is a finitely generated `ℤ`-module. -/
instance instModuleFinite_multiplierRing (Λ : Submodule ℤ K) [Λ.IsFullLattice ℚ] :
    Module.Finite ℤ (multiplierRing Λ) :=
  have := Submodule.IsLattice.finite ℚ (multiplierLattice Λ)
  Module.Finite.equiv (multiplierLatticeEquiv Λ).symm

/-- The `ℤ`-rank of `Z_Λ` equals the degree `[K : ℚ]`. -/
theorem finrank_multiplierRing (Λ : Submodule ℤ K) [Λ.IsFullLattice ℚ] :
    Module.finrank ℤ (multiplierRing Λ) = Module.finrank ℚ K := by
  rw [(multiplierLatticeEquiv Λ).finrank_eq]
  exact Submodule.finrank_eq_finrank ℚ (multiplierLattice Λ)
    (Submodule.IsFullLattice.span_eq_top (A := ℚ) (M := multiplierLattice Λ))

/-- The unit group `Z_Λˣ` has finite index in `(𝓞 K)ˣ`. -/
theorem finiteIndex_multiplierUnitsSubgroup (Λ : Submodule ℤ K) [Λ.IsFullLattice ℚ] :
    (multiplierUnitsSubgroup Λ).FiniteIndex := by
  obtain ⟨N, hN, hNle⟩ := exists_pos_nat_smul_le_multiplierRing Λ
  let I : Ideal (𝓞 K) := Ideal.span {(N : 𝓞 K)}
  have hI : I ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hN.ne'
  have : Finite (𝓞 K ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI
  have : Finite (𝓞 K ⧸ I)ˣ := Finite.of_injective Units.val Units.val_injective
  let φ : (𝓞 K)ˣ →* (𝓞 K ⧸ I)ˣ := Units.map (Ideal.Quotient.mk I).toMonoidHom
  have hker : φ.ker.FiniteIndex := Subgroup.finiteIndex_ker φ
  refine Subgroup.finiteIndex_of_le (H := φ.ker) ?_
  intro u hu
  rw [MonoidHom.mem_ker, Units.ext_iff] at hu
  have hsub : (u : 𝓞 K) - 1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
    have hu' : Ideal.Quotient.mk I (u : 𝓞 K) = 1 := by simpa [φ] using hu
    rw [hu', sub_self]
  obtain ⟨γ, hγ⟩ := Ideal.mem_span_singleton.mp hsub
  have hu_eq : (u : 𝓞 K) = 1 + (N : ℤ) • γ := by
    have : (u : 𝓞 K) - 1 = (N : ℤ) • γ := by
      simpa [zsmul_eq_mul, Int.cast_natCast] using hγ
    exact eq_add_of_sub_eq' this
  rw [mem_multiplierUnitsSubgroup, hu_eq]
  refine (multiplierRing Λ).add_mem (multiplierRing Λ).one_mem ?_
  exact hNle (Submodule.smul_mem_pointwise_smul γ (N : ℤ) ⊤ Submodule.mem_top)

/-- Typeclass instance witnessing that `Z_Λˣ` has finite index in `(𝓞 K)ˣ`. -/
instance instFiniteIndex_multiplierUnitsSubgroup (Λ : Submodule ℤ K) [Λ.IsFullLattice ℚ] :
    (multiplierUnitsSubgroup Λ).FiniteIndex :=
  finiteIndex_multiplierUnitsSubgroup Λ

omit [NumberField K] in
private theorem ideal_span_nat_toAddSubgroup_eq_range (Λ : Submodule ℤ K) (m : ℕ) :
    (Ideal.span {(m : multiplierRing Λ)}).toAddSubgroup =
      (nsmulAddMonoidHom (α := multiplierRing Λ) m).range := by
  ext x
  simp only [Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_right,
    AddMonoidHom.mem_range, nsmulAddMonoidHom_apply, nsmul_eq_mul]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, rfl⟩

/-- For `m ≥ 1`, the quotient ring `Z_Λ ⧸ m Z_Λ` is finite. -/
theorem finite_quotient_multiplierRing_span_nat (Λ : Submodule ℤ K) [Λ.IsFullLattice ℚ]
    {m : ℕ} (hm : 1 ≤ m) :
    Finite (multiplierRing Λ ⧸ Ideal.span {(m : multiplierRing Λ)}) := by
  have hfin_idx : (Ideal.span {(m : multiplierRing Λ)}).toAddSubgroup.FiniteIndex := by
    rw [AddSubgroup.finiteIndex_iff, ideal_span_nat_toAddSubgroup_eq_range,
      AddSubgroup.index_range_nsmul]
    exact pow_ne_zero _ (by omega)
  exact AddSubgroup.finite_quotient_of_finiteIndex

/-- The quotient ring `Z_Λ ⧸ m Z_Λ` has cardinality `m ^ [K : ℚ]`. -/
theorem natCard_quotient_multiplierRing_span_nat (Λ : Submodule ℤ K) [Λ.IsFullLattice ℚ]
    (m : ℕ) :
    Nat.card (multiplierRing Λ ⧸ Ideal.span {(m : multiplierRing Λ)}) =
      m ^ Module.finrank ℚ K := by
  change Nat.card (multiplierRing Λ ⧸ (Ideal.span {(m : multiplierRing Λ)}).toAddSubgroup) = _
  rw [← AddSubgroup.index_eq_card, ideal_span_nat_toAddSubgroup_eq_range,
    AddSubgroup.index_range_nsmul, finrank_multiplierRing]

section LogLattice

/-- The image of `Z_Λˣ` under `NumberField.Units.logEmbedding K` in `logSpace K`. -/
noncomputable def multiplierUnitLattice (Λ : Submodule ℤ K) :
    Submodule ℤ (NumberField.Units.dirichletUnitTheorem.logSpace K) :=
  ((multiplierUnitsSubgroup Λ).toAddSubgroup.map
    (NumberField.Units.logEmbedding K)).toIntSubmodule

theorem multiplierUnitLattice_def (Λ : Submodule ℤ K) :
    multiplierUnitLattice Λ =
      ((multiplierUnitsSubgroup Λ).toAddSubgroup.map
        (NumberField.Units.logEmbedding K)).toIntSubmodule := rfl

@[simp]
theorem mem_multiplierUnitLattice {Λ : Submodule ℤ K}
    {y : NumberField.Units.dirichletUnitTheorem.logSpace K} :
    y ∈ multiplierUnitLattice Λ ↔
      ∃ u ∈ multiplierUnitsSubgroup Λ,
        NumberField.Units.logEmbedding K (Additive.ofMul u) = y := by
  change y ∈ (multiplierUnitsSubgroup Λ).toAddSubgroup.map (NumberField.Units.logEmbedding K) ↔ _
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.toMul, (Additive.mem_toAddSubgroup _ _).mp hx, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨Additive.ofMul u, (Additive.mem_toAddSubgroup _ _).mpr hu, rfl⟩

/-- The log-unit lattice of `Z_Λˣ` is contained in `unitLattice K`. -/
theorem multiplierUnitLattice_le_unitLattice (Λ : Submodule ℤ K) :
    multiplierUnitLattice Λ ≤ NumberField.Units.unitLattice K := by
  intro y hy
  obtain ⟨u, _, rfl⟩ := mem_multiplierUnitLattice.mp hy
  exact ⟨Additive.ofMul u, Submodule.mem_top, rfl⟩

/-- The log-unit lattice of `Z_Λˣ` has finite relative index in `unitLattice K`. -/
theorem isFiniteRelIndex_multiplierUnitLattice (Λ : Submodule ℤ K) [Λ.IsFullLattice ℚ] :
    (multiplierUnitLattice Λ).toAddSubgroup.IsFiniteRelIndex
      (NumberField.Units.unitLattice K).toAddSubgroup := by
  have hfin : (multiplierUnitsSubgroup Λ).toAddSubgroup.FiniteIndex :=
    (Subgroup.finiteIndex_toAddSubgroup_iff).mpr (finiteIndex_multiplierUnitsSubgroup Λ)
  have hrel : (multiplierUnitsSubgroup Λ).toAddSubgroup.IsFiniteRelIndex
      (⊤ : AddSubgroup (Additive (𝓞 K)ˣ)) :=
    AddSubgroup.isFiniteRelIndex_of_finiteIndex
  have hmap := hrel.map (NumberField.Units.logEmbedding K)
  have htop : (⊤ : AddSubgroup (Additive (𝓞 K)ˣ)).map (NumberField.Units.logEmbedding K) =
      (NumberField.Units.unitLattice K).toAddSubgroup := by
    ext y
    simp [NumberField.Units.unitLattice]
  rwa [htop] at hmap

/-- The log-unit lattice of `Z_Λˣ` inherits the discrete topology from `unitLattice K`. -/
instance instDiscreteTopology_multiplierUnitLattice (Λ : Submodule ℤ K) :
    DiscreteTopology (multiplierUnitLattice Λ) := by
  classical
  have hle := multiplierUnitLattice_le_unitLattice Λ
  exact DiscreteTopology.of_continuous_injective
    (f := Submodule.inclusion hle) (continuous_induced_dom.subtype_mk _)
    (Submodule.inclusion_injective hle)

/-- The log-unit lattice of `Z_Λˣ` is finitely generated over `ℤ`. -/
instance instModuleFinite_multiplierUnitLattice (Λ : Submodule ℤ K) :
    Module.Finite ℤ (multiplierUnitLattice Λ) := by
  have hfin : Module.Finite ℤ (NumberField.Units.unitLattice K) :=
    Module.Finite.equiv (NumberField.Units.logEmbeddingEquiv K)
  exact Module.Finite.of_injective (Submodule.inclusion (multiplierUnitLattice_le_unitLattice Λ))
    (Submodule.inclusion_injective _)

/-- The log-unit lattice of `Z_Λˣ` is free over `ℤ`. -/
instance instModuleFree_multiplierUnitLattice (Λ : Submodule ℤ K) :
    Module.Free ℤ (multiplierUnitLattice Λ) := by
  have : Module.IsTorsionFree ℤ (NumberField.Units.dirichletUnitTheorem.logSpace K) :=
    Module.IsTorsionFree.trans_faithfulSMul ℤ ℝ _
  exact Module.free_of_finite_type_torsion_free'

/-- The logarithmic image `φ(Z_Λˣ)` is a full `ℤ`-lattice (`IsZLattice ℝ`) in `logSpace K`. -/
theorem isZLattice_logEmbedding_multiplierUnits (Λ : Submodule ℤ K) [Λ.IsFullLattice ℚ]
    [DecidableEq (InfinitePlace K)] :
    IsZLattice ℝ (multiplierUnitLattice Λ) where
  span_top := by
    have hrel := isFiniteRelIndex_multiplierUnitLattice Λ
    let H := (multiplierUnitLattice Λ).toAddSubgroup.addSubgroupOf
      (NumberField.Units.unitLattice K).toAddSubgroup
    have hH : H.FiniteIndex := AddSubgroup.IsFiniteRelIndex.to_finiteIndex_addSubgroupOf
    have hn : H.index ≠ 0 := hH.index_ne_zero
    rw [eq_top_iff, ← (NumberField.Units.instZLattice_unitLattice K).span_top]
    refine Submodule.span_le.mpr fun x hx ↦ ?_
    have hmem : H.index • (⟨x, hx⟩ : (NumberField.Units.unitLattice K).toAddSubgroup) ∈ H :=
      H.nsmul_index_mem ⟨x, hx⟩
    have hmul : H.index • x ∈ multiplierUnitLattice Λ := AddSubgroup.mem_addSubgroupOf.mp hmem
    have hsp : (H.index : ℝ)⁻¹ • (H.index • x) ∈
        Submodule.span ℝ
          (multiplierUnitLattice Λ : Set (NumberField.Units.dirichletUnitTheorem.logSpace K)) :=
      Submodule.smul_mem _ ((H.index : ℝ)⁻¹) (Submodule.subset_span hmul)
    have hnR : (H.index : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rwa [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hnR, one_smul] at hsp

/-- Typeclass instance witnessing that `φ(Z_Λˣ)` is a full `ℤ`-lattice in `logSpace K`. -/
instance instIsZLattice_multiplierUnitLattice (Λ : Submodule ℤ K) [Λ.IsFullLattice ℚ]
    [DecidableEq (InfinitePlace K)] :
    IsZLattice ℝ (multiplierUnitLattice Λ) :=
  isZLattice_logEmbedding_multiplierUnits Λ

/-- The `ℤ`-rank of `φ(Z_Λˣ)` equals `NumberField.Units.rank K`. -/
theorem finrank_multiplierUnitLattice (Λ : Submodule ℤ K) [Λ.IsFullLattice ℚ] :
    Module.finrank ℤ (multiplierUnitLattice Λ) = NumberField.Units.rank K := by
  have hrel := isFiniteRelIndex_multiplierUnitLattice Λ
  have hfin : Module.Finite ℤ (NumberField.Units.unitLattice K).toAddSubgroup :=
    Module.Finite.equiv (NumberField.Units.logEmbeddingEquiv K)
  have htf : Module.IsTorsionFree ℤ (NumberField.Units.unitLattice K).toAddSubgroup := by
    have : Module.IsTorsionFree ℤ (NumberField.Units.dirichletUnitTheorem.logSpace K) :=
      Module.IsTorsionFree.trans_faithfulSMul ℤ ℝ _
    infer_instance
  have hfr : Module.finrank ℤ (multiplierUnitLattice Λ).toAddSubgroup =
      Module.finrank ℤ (NumberField.Units.unitLattice K).toAddSubgroup :=
    AddSubgroup.finrank_eq_of_isFiniteRelIndex
      (fun _ hx ↦ multiplierUnitLattice_le_unitLattice Λ hx)
  rw [show Module.finrank ℤ (multiplierUnitLattice Λ) =
      Module.finrank ℤ (multiplierUnitLattice Λ).toAddSubgroup from rfl, hfr]
  exact NumberField.Units.unitLattice_rank K

end LogLattice

end LatticeStructure

end Papers.arxiv_2609_29469
