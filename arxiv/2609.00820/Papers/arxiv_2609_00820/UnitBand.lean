module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiro Hiranouchi, "Krasner Completions of
   Filtered Bands", arXiv:2609.00820, https://arxiv.org/abs/2609.00820. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Papers.arxiv_2609_00820.FilteredBand

import Mathlib.Algebra.BigOperators.Fin

/-!
# Unit Bands and the Adic Comparison Theorem

This module formalizes Section 3.4 (*Unit bands*, together with the adic-completion statement in
Section 1) of Toshiro Hiranouchi, *"Krasner Completions of Filtered Bands"* (`arXiv:2609.00820`):

1. **Unit bands (`\eqref{def:uband}`)**: `unitSubband`, `UnitBand`, `UnitBand.ofUnit`,
   `UnitBand.unitsEquiv`, `UnitBand.instIsIdyll`, `UnitBand.mapHom`, `UnitBand.mapEquiv`.
2. **Principal unit subgroups for $I \subseteq \mathrm{Jac}(R)$**:
   `isUnit_one_add_of_mem_pow_of_le_jacobson`, `isUnit_mk_pow_iff_of_le_jacobson`,
   `jacobsonPrincipalUnitSubgroup`, `unitsQuotientEquivModPowUnits`, `unitBandFiltration`.
3. **Finite-level quotient band isomorphism**:
   `unitBandFiniteLevelHom`, `unitBandFiniteLevelEquiv`,
   `mapHom_factorPow_unitBandFiniteLevelEquiv`.
4. **Adic comparison theorem**: `AdicModPowUnitLimit`,
   `AdicCompletionHelpers.unitsEquivModPowUnitLimit`, `unitBandModPowTower`,
   `unitBandAdicLimitModPowEquiv`, `unitBandAdicComparisonEquiv`,
   `unitBandAdicComparisonEquiv_comp_mapHom_algebraMap`.
-/

public section

namespace Papers.arxiv_2609_00820

open scoped Band

universe u v w

/-! ### Section 1: Unit Band $B^\times(R) = R^\times \cup \{0\}$ -/

/-- The unit subband $B^\times(R) = R^\times \cup \{0\}$ inside `R` (with `Band.ofCommRing R`). -/
def unitSubband (R : Type u) [CommRing R] : Subband R where
  carrier := {x : R | x = 0 ∨ IsUnit x}
  one_mem' := Or.inr isUnit_one
  mul_mem' := by
    rintro x y (rfl | hx) (rfl | hy)
    exacts [Or.inl (zero_mul 0), Or.inl (zero_mul y), Or.inl (mul_zero x), Or.inr (hx.mul hy)]
  zero_mem' := Or.inl rfl
  eps_mem' := by rw [eps_ofCommRing]; exact Or.inr isUnit_one.neg

lemma unitSubband_def (R : Type u) [CommRing R] :
    (unitSubband R : Set R) = {x : R | x = 0 ∨ IsUnit x} := by rfl
@[simp, grind =] theorem mem_unitSubband_iff {R : Type u} [CommRing R] {x : R} :
    x ∈ unitSubband R ↔ x = 0 ∨ IsUnit x := by rfl

/-- Carrier of the unit band $B^\times(R) = R^\times \cup \{0\}$ of a commutative ring `R`. -/
abbrev UnitBand (R : Type u) [CommRing R] : Type u := ↥(unitSubband R)

namespace UnitBand

section Basic
variable {R : Type u} [CommRing R]

/-- Embed a ring unit `u : Rˣ` into `UnitBand R`. -/
def ofUnit (u : Rˣ) : UnitBand R := ⟨(u : R), mem_unitSubband_iff.mpr (Or.inr u.isUnit)⟩

lemma ofUnit_def (u : Rˣ) :
    ofUnit u = ⟨(u : R), mem_unitSubband_iff.mpr (Or.inr u.isUnit)⟩ := by rfl
@[simp, grind =] lemma coe_ofUnit (u : Rˣ) : (ofUnit u : R) = (u : R) := by rfl
@[simp, grind =] lemma ofUnit_one : ofUnit (1 : Rˣ) = 1 := by rfl
@[simp, grind =] lemma ofUnit_mul (u v : Rˣ) : ofUnit (u * v) = ofUnit u * ofUnit v := by rfl
@[simp, grind =] lemma ofUnit_addInv (u : Rˣ) : ofUnit (-u) = Band.addInv (ofUnit u) :=
  Subtype.ext <| by
    rw [coe_ofUnit, Units.val_neg, Subband.coe_addInv, coe_ofUnit, Band.addInv_ofCommRing]
theorem ofUnit_injective : Function.Injective (ofUnit (R := R)) := fun _ _ h ↦
  Units.ext (congrArg Subtype.val h)
@[simp, grind =] lemma ofUnit_inj {u v : Rˣ} : ofUnit u = ofUnit v ↔ u = v :=
  ofUnit_injective.eq_iff

/-- Every element of `UnitBand R` is either `0` or `ofUnit u` for some `u : Rˣ`. -/
theorem eq_zero_or_exists_ofUnit (x : UnitBand R) : x = 0 ∨ ∃ u : Rˣ, x = ofUnit u := by
  rcases mem_unitSubband_iff.mp x.2 with hx0 | hxu
  · exact Or.inl (Subtype.ext hx0)
  · exact Or.inr ⟨hxu.unit, Subtype.ext hxu.unit_spec.symm⟩

/-- `UnitBand R` inherits `Subsingleton` from `R`. -/
instance instSubsingleton [Subsingleton R] : Subsingleton (UnitBand R) :=
  ⟨fun x y ↦ Subtype.ext (Subsingleton.elim x.1 y.1)⟩
/-- `UnitBand R` inherits `Nontrivial` from `R`. -/
instance instNontrivial [Nontrivial R] : Nontrivial (UnitBand R) :=
  Subband.instNontrivial (unitSubband R)

theorem ofUnit_ne_zero [Nontrivial R] (u : Rˣ) : ofUnit u ≠ 0 := fun h ↦
  Units.ne_zero u (congrArg Subtype.val h)
theorem mem_nullSet_iff {m : Multiset (UnitBand R)} :
    m ∈ Band.nullSet ↔ (m.map Subtype.val).sum = 0 := by
  rw [Subband.mem_nullSet_iff, Band.mem_nullSet_ofCommRing_iff]
@[simp] theorem isNullFamily_iff {ι : Type*} {t : Finset ι} {a : ι → UnitBand R} :
    Band.IsNullFamily t a ↔ ∑ i ∈ t, (a i : R) = 0 := by
  rw [Subband.isNullFamily_iff, isNullFamily_ofCommRing_iff]
theorem sum_of_mem_nullIdeal_iff {ι : Type*} {t : Finset ι} {a : ι → UnitBand R} :
    (∑ i ∈ t, PointedFormalSum.of (a i)) ∈ Band.nullIdeal (UnitBand R) ↔
      ∑ i ∈ t, (a i : R) = 0 := by
  rw [Band.sum_of_mem_nullIdeal_iff, isNullFamily_iff]
@[grind =] theorem mem_nullLocus_iff {r : ℕ} {a : Fin r → UnitBand R} :
    a ∈ nullLocus (UnitBand R) r ↔ ∑ i, (a i : R) = 0 := by
  rw [Papers.arxiv_2609_00820.mem_nullLocus_iff, isNullFamily_iff]

variable (R) in
/-- Canonical multiplicative isomorphism `Rˣ ≃* (UnitBand R)ˣ` (valid for any commutative ring). -/
noncomputable def unitsEquiv : Rˣ ≃* (UnitBand R)ˣ where
  toFun u :=
    { val := ofUnit u, inv := ofUnit u⁻¹,
      val_inv := Subtype.ext u.mul_inv, inv_val := Subtype.ext u.inv_mul }
  invFun w :=
    { val := (w : UnitBand R).1, inv := ((w⁻¹ : (UnitBand R)ˣ) : UnitBand R).1,
      val_inv := congrArg Subtype.val w.mul_inv, inv_val := congrArg Subtype.val w.inv_val }
  left_inv _ := Units.ext rfl
  right_inv _ := Units.ext (Subtype.ext rfl)
  map_mul' _ _ := Units.ext (Subtype.ext rfl)

lemma unitsEquiv_def :
    (unitsEquiv R : Rˣ → (UnitBand R)ˣ) = fun u ↦
      { val := ofUnit u, inv := ofUnit u⁻¹,
        val_inv := by rw [← ofUnit_mul, mul_inv_cancel, ofUnit_one],
        inv_val := by rw [← ofUnit_mul, inv_mul_cancel, ofUnit_one] } := by rfl
@[simp, grind =] lemma coe_unitsEquiv_apply (u : Rˣ) :
    ((unitsEquiv R u : (UnitBand R)ˣ) : UnitBand R) = ofUnit u := by rfl
@[simp, grind =] lemma val_unitsEquiv_symm_apply (w : (UnitBand R)ˣ) :
    (((unitsEquiv R).symm w : Rˣ) : R) = (w : UnitBand R).1 := by rfl

@[simp, grind =] theorem isUnit_iff {x : UnitBand R} : IsUnit x ↔ IsUnit (x : R) :=
  ⟨fun hx ↦ ((unitsEquiv R).symm hx.unit).isUnit,
    fun hx ↦ ⟨unitsEquiv R hx.unit, Subtype.ext hx.unit_spec⟩⟩

theorem subsingleton_units_of_subsingleton [Subsingleton R] :
    Subsingleton Rˣ ∧ Subsingleton (UnitBand R)ˣ := ⟨inferInstance, inferInstance⟩

/-- For any nontrivial commutative ring `R`, `UnitBand R` is an idyll (`Band.IsIdyll`). -/
instance instIsIdyll [Nontrivial R] : Band.IsIdyll (UnitBand R) :=
  Subband.isIdyll (unitSubband R) fun a ha ha0 ↦ by
    obtain ⟨u, rfl⟩ := (mem_unitSubband_iff.mp ha).resolve_left ha0
    exact ⟨↑u⁻¹, mem_unitSubband_iff.mpr (Or.inr u⁻¹.isUnit), u.mul_inv⟩

end Basic

section Functoriality
variable {R : Type u} {S : Type v} {T : Type w} [CommRing R] [CommRing S] [CommRing T]

/-- Functorial band morphism `UnitBand R →ᵇ UnitBand S` induced by `f : R →+* S`. -/
def mapHom (f : R →+* S) : UnitBand R →ᵇ UnitBand S where
  toFun x :=
    ⟨f x.1, mem_unitSubband_iff.mpr <|
      (mem_unitSubband_iff.mp x.2).imp (fun hx ↦ by simp [hx]) (fun hx ↦ hx.map f)⟩
  map_zero' := Subtype.ext f.map_zero
  map_one' := Subtype.ext f.map_one
  map_mul' x y := Subtype.ext (f.map_mul x.1 y.1)
  map_nullSet' s hs := by
    rw [Subband.mem_nullSet_iff, Band.mem_nullSet_ofCommRing_iff] at hs ⊢
    rw [Multiset.map_map]
    change (s.map (f ∘ Subtype.val)).sum = 0
    rw [← Multiset.map_map, ← map_multiset_sum, hs, map_zero]

lemma mapHom_def (f : R →+* S) :
    (mapHom f : UnitBand R → UnitBand S) = fun x ↦
      ⟨f x.1, mem_unitSubband_iff.mpr <|
        (mem_unitSubband_iff.mp x.2).imp (fun hx ↦ by simp [hx]) (fun hx ↦ hx.map f)⟩ := by rfl
@[simp, grind =] lemma coe_mapHom_apply (f : R →+* S) (x : UnitBand R) :
    (mapHom f x : S) = f (x : R) := by rfl
@[simp, grind =] lemma mapHom_ofUnit (f : R →+* S) (u : Rˣ) :
    mapHom f (ofUnit u) = ofUnit (Units.map f.toMonoidHom u) := by rfl
@[simp] lemma mapHom_id : mapHom (RingHom.id R) = BandHom.id (UnitBand R) := by ext; rfl
lemma mapHom_comp (g : S →+* T) (f : R →+* S) :
    mapHom (g.comp f) = (mapHom g).comp (mapHom f) := by ext; rfl

/-- Functorial band equivalence `UnitBand R ≃ᵇ UnitBand S` induced by `e : R ≃+* S`. -/
noncomputable def mapEquiv (e : R ≃+* S) : UnitBand R ≃ᵇ UnitBand S :=
  BandEquiv.ofBandHom (mapHom (e : R →+* S)) (mapHom (e.symm : S →+* R))
    (by rw [← mapHom_comp, e.symm_comp, mapHom_id])
    (by rw [← mapHom_comp, e.comp_symm, mapHom_id])

lemma mapEquiv_def (e : R ≃+* S) : (mapEquiv e).toBandHom = mapHom (e : R →+* S) :=
  BandEquiv.toBandHom_ofBandHom _ _ _ _
@[simp, grind =] lemma coe_mapEquiv_apply (e : R ≃+* S) (x : UnitBand R) :
    (mapEquiv e x : S) = e (x : R) := by
  dsimp only [mapEquiv]; rw [BandEquiv.ofBandHom_apply, coe_mapHom_apply]; rfl
@[grind =] lemma coe_mapEquiv_symm_apply (e : R ≃+* S) (y : UnitBand S) :
    ((mapEquiv e).symm y : R) = e.symm (y : S) := by
  dsimp only [mapEquiv]; rw [BandEquiv.ofBandHom_symm_apply, coe_mapHom_apply]; rfl
@[simp, grind =] lemma mapEquiv_ofUnit (e : R ≃+* S) (u : Rˣ) :
    mapEquiv e (ofUnit u) = ofUnit (Units.mapEquiv e.toMulEquiv u) :=
  Subtype.ext (coe_mapEquiv_apply e (ofUnit u))
@[simp] lemma toBandHom_mapEquiv (e : R ≃+* S) :
    (mapEquiv e).toBandHom = mapHom (e : R →+* S) := mapEquiv_def e
@[simp] lemma mapEquiv_refl : mapEquiv (RingEquiv.refl R) = BandEquiv.refl (UnitBand R) :=
  BandEquiv.ext fun x ↦ Subtype.ext (coe_mapEquiv_apply (RingEquiv.refl R) x)
@[simp] lemma mapEquiv_symm (e : R ≃+* S) : (mapEquiv e).symm = mapEquiv e.symm :=
  BandEquiv.ext fun y ↦ Subtype.ext (coe_mapEquiv_symm_apply e y)
lemma mapEquiv_trans (e₁ : R ≃+* S) (e₂ : S ≃+* T) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) :=
  BandEquiv.ext fun x ↦ Subtype.ext <| by
    rw [coe_mapEquiv_apply, BandEquiv.trans_apply, coe_mapEquiv_apply, coe_mapEquiv_apply]; rfl

end Functoriality
end UnitBand

/-! ### Section 2: Principal Unit Subgroups $U_n = 1 + I^n$ for $I \subseteq \mathrm{Jac}(R)$ -/

section PrincipalUnits
variable {R : Type u} [CommRing R]

/-- For `I ≤ Ideal.jacobson ⊥` and `n ≥ 1`, every `x ∈ I ^ n.1` satisfies `IsUnit (1 + x)`. -/
theorem isUnit_one_add_of_mem_pow_of_le_jacobson (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥)
    (n : {n : ℕ // 1 ≤ n}) {x : R} (hx : x ∈ I ^ n.1) : IsUnit (1 + x) := by
  have hxJ : x ∈ Ring.jacobson R :=
    Ideal.jacobson_bot (R := R) ▸ hI (Ideal.pow_le_self (Nat.one_le_iff_ne_zero.mp n.2) hx)
  simpa [add_comm] using (Ring.mem_jacobson_iff.mp hxJ) 1

/-- For `I ≤ Ideal.jacobson ⊥` and `n ≥ 1`, `r : R` is a unit mod `I ^ n.1` iff `IsUnit r`. -/
theorem isUnit_mk_pow_iff_of_le_jacobson (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥)
    (n : {n : ℕ // 1 ≤ n}) {r : R} : IsUnit (Ideal.Quotient.mk (I ^ n.1) r) ↔ IsUnit r := by
  refine ⟨fun h ↦ ?_, fun hr ↦ hr.map (Ideal.Quotient.mk (I ^ n.1))⟩
  obtain ⟨q, hq⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hmem : r * s - 1 ∈ I ^ n.1 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, hq, sub_self]
  exact isUnit_of_mul_isUnit_left
    (by simpa [add_sub_cancel] using isUnit_one_add_of_mem_pow_of_le_jacobson I hI n hmem)

/-- Over a nontrivial ring `R`, any ideal `I ≤ Ideal.jacobson ⊥` has `Nontrivial (R ⧸ I ^ n.1)`. -/
theorem nontrivial_quotient_pow_of_le_jacobson [Nontrivial R] (I : Ideal R)
    (hI : I ≤ Ideal.jacobson ⊥) (n : {n : ℕ // 1 ≤ n}) : Nontrivial (R ⧸ I ^ n.1) :=
  Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ not_isUnit_zero (M₀ := R) (by
    simpa using isUnit_one_add_of_mem_pow_of_le_jacobson I hI n
      (show (-1 : R) ∈ I ^ n.1 from htop ▸ Submodule.mem_top))

/-- Principal congruence unit subgroup $U_n = \{u \in R^\times \mid u - 1 \in I^n\}$ for `n ≥ 1`. -/
def jacobsonPrincipalUnitSubgroup (I : Ideal R) (n : {n : ℕ // 1 ≤ n}) : Subgroup Rˣ where
  carrier := {u : Rˣ | (u : R) - 1 ∈ I ^ n.1}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    change ((u * v : Rˣ) : R) - 1 ∈ I ^ n.1
    rw [show ((u * v : Rˣ) : R) - 1 = (u : R) * ((v : R) - 1) + ((u : R) - 1) by
      rw [Units.val_mul]; ring]
    exact add_mem (Ideal.mul_mem_left _ (u : R) hv) hu
  inv_mem' {u} hu := by
    change ((u⁻¹ : Rˣ) : R) - 1 ∈ I ^ n.1
    rw [show ((u⁻¹ : Rˣ) : R) - 1 = -((u⁻¹ : Rˣ) : R) * ((u : R) - 1) by
      rw [neg_mul, mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one, neg_sub]]
    exact Ideal.mul_mem_left _ _ hu

lemma jacobsonPrincipalUnitSubgroup_def (I : Ideal R) (n : {n : ℕ // 1 ≤ n}) :
    (jacobsonPrincipalUnitSubgroup I n : Set Rˣ) = {u : Rˣ | (u : R) - 1 ∈ I ^ n.1} := by rfl
@[simp, grind =] theorem mem_jacobsonPrincipalUnitSubgroup_iff {I : Ideal R}
    {n : {n : ℕ // 1 ≤ n}} {u : Rˣ} :
    u ∈ jacobsonPrincipalUnitSubgroup I n ↔ (u : R) - 1 ∈ I ^ n.1 := by rfl
theorem jacobsonPrincipalUnitSubgroup_antitone (I : Ideal R) :
    Antitone (jacobsonPrincipalUnitSubgroup I) :=
  fun _ _ hmn _ hu ↦ Ideal.pow_le_pow_right hmn hu

/-- When `I ≤ Ideal.jacobson ⊥`, the image of `jacobsonPrincipalUnitSubgroup I n` is $1 + I^n$. -/
theorem image_val_jacobsonPrincipalUnitSubgroup (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥)
    (n : {n : ℕ // 1 ≤ n}) :
    Units.val '' (jacobsonPrincipalUnitSubgroup I n : Set Rˣ) =
      (fun x : R ↦ 1 + x) '' ((I ^ n.1 : Ideal R) : Set R) := by
  ext r; refine ⟨fun ⟨u, hu, hr⟩ ↦ ⟨(u : R) - 1, hu, by rw [← hr]; ring⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  have hu := isUnit_one_add_of_mem_pow_of_le_jacobson I hI n hx
  exact ⟨hu.unit, by
    rw [SetLike.mem_coe, mem_jacobsonPrincipalUnitSubgroup_iff, hu.unit_spec, add_sub_cancel_left]
    exact hx, hu.unit_spec⟩

/-- When `I ≤ Ideal.jacobson ⊥`, every unit of `R ⧸ I ^ n.1` lifts to `Rˣ`. -/
theorem units_map_mk_pow_surjective (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥)
    (n : {n : ℕ // 1 ≤ n}) :
    Function.Surjective (Units.map (Ideal.Quotient.mk (I ^ n.1)).toMonoidHom) := fun w ↦ by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (w : R ⧸ I ^ n.1)
  have hu : IsUnit r := (isUnit_mk_pow_iff_of_le_jacobson I hI n).mp (hr.symm ▸ w.isUnit)
  exact ⟨hu.unit, Units.ext (by simpa using hr)⟩

/-- The kernel of `Rˣ →* (R ⧸ I ^ n.1)ˣ` is `jacobsonPrincipalUnitSubgroup I n`. -/
theorem ker_units_map_mk_pow (I : Ideal R) (n : {n : ℕ // 1 ≤ n}) :
    (Units.map (Ideal.Quotient.mk (I ^ n.1)).toMonoidHom).ker =
      jacobsonPrincipalUnitSubgroup I n := by
  ext u; rw [MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, Units.val_one]
  change Ideal.Quotient.mk (I ^ n.1) (u : R) = 1 ↔ u ∈ jacobsonPrincipalUnitSubgroup I n
  rw [← map_one (Ideal.Quotient.mk (I ^ n.1)), Ideal.Quotient.mk_eq_mk_iff_sub_mem,
    mem_jacobsonPrincipalUnitSubgroup_iff]

/-- Canonical multiplicative isomorphism $R^\times / (1 + I^n) \simeq (R / I^n)^\times$. -/
noncomputable def unitsQuotientEquivModPowUnits (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥)
    (n : {n : ℕ // 1 ≤ n}) : Rˣ ⧸ jacobsonPrincipalUnitSubgroup I n ≃* (R ⧸ I ^ n.1)ˣ :=
  QuotientGroup.liftEquiv (jacobsonPrincipalUnitSubgroup I n)
    (units_map_mk_pow_surjective I hI n) (ker_units_map_mk_pow I n).symm

@[simp, grind =] theorem val_unitsQuotientEquivModPowUnits_mk (I : Ideal R)
    (hI : I ≤ Ideal.jacobson ⊥) (n : {n : ℕ // 1 ≤ n}) (u : Rˣ) :
    ((unitsQuotientEquivModPowUnits I hI n (QuotientGroup.mk u) : (R ⧸ I ^ n.1)ˣ) : R ⧸ I ^ n.1) =
      Ideal.Quotient.mk (I ^ n.1) (u : R) := by rfl

/-- Decreasing principal-unit filtration $\mathcal{U} = (1 + I^n)_{n \ge 1}$ on `UnitBand R`. -/
noncomputable def unitBandFiltration (I : Ideal R) :
    BandFiltration (UnitBand R) {n : ℕ // 1 ≤ n} where
  subgroup n := (jacobsonPrincipalUnitSubgroup I n).map (UnitBand.unitsEquiv R).toMonoidHom
  antitone' _ _ hmn := Subgroup.map_mono (jacobsonPrincipalUnitSubgroup_antitone I hmn)

lemma unitBandFiltration_def (I : Ideal R) (n : {n : ℕ // 1 ≤ n}) :
    unitBandFiltration I n =
      (jacobsonPrincipalUnitSubgroup I n).map (UnitBand.unitsEquiv R).toMonoidHom := by rfl
@[simp, grind =] theorem mem_unitBandFiltration_iff {I : Ideal R} {n : {n : ℕ // 1 ≤ n}}
    {w : (UnitBand R)ˣ} : w ∈ unitBandFiltration I n ↔ (w : UnitBand R).1 - 1 ∈ I ^ n.1 := by
  rw [unitBandFiltration_def, Subgroup.mem_map]
  refine ⟨fun ⟨u, hu, hwu⟩ ↦ hwu ▸ hu, fun hw ↦ ⟨(UnitBand.unitsEquiv R).symm w, hw,
    (UnitBand.unitsEquiv R).apply_symm_apply w⟩⟩

end PrincipalUnits

/-! ### Section 3: Finite-Level Quotient Band Isomorphism -/

section FiniteLevel
variable {R : Type u} [CommRing R]

/-- Canonical finite-level reduction band morphism $B^\times(R) / U_n \to B^\times(R / I^n)$. -/
noncomputable def unitBandFiniteLevelHom (I : Ideal R) (n : {n : ℕ // 1 ≤ n}) :
    QuotientBand (UnitBand R) (unitBandFiltration I n) →ᵇ UnitBand (R ⧸ I ^ n.1) :=
  QuotientBand.lift (unitBandFiltration I n) (UnitBand.mapHom (Ideal.Quotient.mk (I ^ n.1)))
    (fun w hw ↦ Subtype.ext <| by
      change Ideal.Quotient.mk (I ^ n.1) (w : UnitBand R).1 = 1
      rw [← map_one (Ideal.Quotient.mk (I ^ n.1)), Ideal.Quotient.mk_eq_mk_iff_sub_mem]
      exact mem_unitBandFiltration_iff.mp hw)

lemma unitBandFiniteLevelHom_def (I : Ideal R) (n : {n : ℕ // 1 ≤ n}) :
    (unitBandFiniteLevelHom I n).comp (QuotientBand.mkBandHom (unitBandFiltration I n)) =
      UnitBand.mapHom (Ideal.Quotient.mk (I ^ n.1)) :=
  QuotientBand.lift_comp_mkBandHom _ _ _
@[simp, grind =] lemma unitBandFiniteLevelHom_mk (I : Ideal R) (n : {n : ℕ // 1 ≤ n})
    (x : UnitBand R) :
    unitBandFiniteLevelHom I n (QuotientBand.mk (unitBandFiltration I n) x) =
      UnitBand.mapHom (Ideal.Quotient.mk (I ^ n.1)) x :=
  QuotientBand.lift_mk _ _ _ x

private lemma subsingleton_of_mk_unit_eq_zero (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥)
    (n : {n : ℕ // 1 ≤ n}) (u : Rˣ) (h0 : Ideal.Quotient.mk (I ^ n.1) (u : R) = 0) :
    Subsingleton R := by
  have hu0_q : IsUnit (0 : R ⧸ I ^ n.1) := h0 ▸ u.isUnit.map (Ideal.Quotient.mk (I ^ n.1))
  have htop : I ^ n.1 = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← Ideal.Quotient.eq_zero_iff_mem, map_one]
    exact (isUnit_zero_iff.mp hu0_q).symm
  exact subsingleton_of_zero_eq_one (isUnit_zero_iff.mp (by
    simpa using isUnit_one_add_of_mem_pow_of_le_jacobson I hI n
      (show (-1 : R) ∈ I ^ n.1 from htop ▸ Submodule.mem_top)))

/-- When `I ≤ Ideal.jacobson ⊥`, `unitBandFiniteLevelHom I n` is bijective. -/
theorem unitBandFiniteLevelHom_bijective (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥)
    (n : {n : ℕ // 1 ≤ n}) : Function.Bijective (unitBandFiniteLevelHom I n) := by
  refine ⟨fun q₁ q₂ hq ↦ ?_, fun y ↦ ?_⟩
  · revert hq
    refine QuotientBand.ind₂ (fun x₁ x₂ h ↦ ?_) q₁ q₂
    have hmk : Ideal.Quotient.mk (I ^ n.1) x₁.1 = Ideal.Quotient.mk (I ^ n.1) x₂.1 := by
      simpa [unitBandFiniteLevelHom_mk] using congrArg Subtype.val h
    rcases UnitBand.eq_zero_or_exists_ofUnit x₁ with rfl | ⟨u₁, rfl⟩
    · rcases UnitBand.eq_zero_or_exists_ofUnit x₂ with rfl | ⟨u₂, rfl⟩
      · rfl
      · have := subsingleton_of_mk_unit_eq_zero I hI n u₂ (by simpa using hmk.symm)
        exact Subsingleton.elim _ _
    · rcases UnitBand.eq_zero_or_exists_ofUnit x₂ with rfl | ⟨u₂, rfl⟩
      · have := subsingleton_of_mk_unit_eq_zero I hI n u₁ (by simpa using hmk)
        exact Subsingleton.elim _ _
      · rw [QuotientBand.mk_eq_mk_iff]
        have hdiff : (u₂ : R) - (u₁ : R) ∈ I ^ n.1 :=
          (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hmk.symm
        have hu12 : u₁⁻¹ * u₂ ∈ jacobsonPrincipalUnitSubgroup I n := by
          rw [mem_jacobsonPrincipalUnitSubgroup_iff, Units.val_mul,
            show ((u₁⁻¹ : Rˣ) : R) * (u₂ : R) - 1 =
              ((u₁⁻¹ : Rˣ) : R) * ((u₂ : R) - (u₁ : R)) by rw [mul_sub, u₁.inv_mul]]
          exact Ideal.mul_mem_left _ _ hdiff
        refine ⟨UnitBand.unitsEquiv R (u₁⁻¹ * u₂), Subgroup.mem_map_of_mem _ hu12, Subtype.ext ?_⟩
        change (u₂ : R) = (u₁ : R) * (((u₁⁻¹ : Rˣ) : R) * (u₂ : R)); simp
  · rcases UnitBand.eq_zero_or_exists_ofUnit y with rfl | ⟨v, rfl⟩
    · exact ⟨0, map_zero _⟩
    · obtain ⟨u, hu⟩ := units_map_mk_pow_surjective I hI n v
      exact ⟨QuotientBand.mk (unitBandFiltration I n) (UnitBand.ofUnit u),
        by rw [unitBandFiniteLevelHom_mk, UnitBand.mapHom_ofUnit, hu]⟩

/-- When `I ≤ Ideal.jacobson ⊥`, `unitBandFiniteLevelHom I n` reflects null relations. -/
theorem unitBandFiniteLevelHom_reflectsNull (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥)
    (n : {n : ℕ // 1 ≤ n}) : (unitBandFiniteLevelHom I n).ReflectsNull := by
  rw [BandHom.reflectsNull_iff_forall_fin]
  intro r q hnull
  choose a ha using fun i ↦ QuotientBand.mk_surjective (unitBandFiltration I n) (q i)
  rw [show q = fun i ↦ QuotientBand.mk (unitBandFiltration I n) (a i) from
    funext fun i ↦ (ha i).symm] at hnull ⊢
  rw [UnitBand.isNullFamily_iff] at hnull
  have hsum_mem : ∑ i : Fin r, (a i : R) ∈ I ^ n.1 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    simpa [unitBandFiniteLevelHom_mk] using hnull
  rw [QuotientBand.fin_isNullFamily_mk_iff]
  by_cases hall : ∀ i : Fin r, (a i : R) = 0
  · refine ⟨fun _ ↦ 1, fun _ ↦ (unitBandFiltration I n).one_mem, ?_⟩
    rw [UnitBand.isNullFamily_iff]; exact Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
  · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
    have hu₀ : IsUnit (a i₀ : R) := (mem_unitSubband_iff.mp (a i₀).2).resolve_left hi₀
    let v₀ : Rˣ := hu₀.unit; let s : R := ∑ i : Fin r, (a i : R)
    let x₀ : R := -((v₀⁻¹ : Rˣ) : R) * s
    have hx₀ : x₀ ∈ I ^ n.1 := Ideal.mul_mem_left _ _ hsum_mem
    have h1x₀ : IsUnit (1 + x₀) := isUnit_one_add_of_mem_pow_of_le_jacobson I hI n hx₀
    have hu₀_mem : h1x₀.unit ∈ jacobsonPrincipalUnitSubgroup I n := by
      rw [mem_jacobsonPrincipalUnitSubgroup_iff, h1x₀.unit_spec, add_sub_cancel_left]; exact hx₀
    let u : Fin r → Rˣ := fun i ↦ if i = i₀ then h1x₀.unit else 1
    refine ⟨fun i ↦ UnitBand.unitsEquiv R (u i), fun i ↦ Subgroup.mem_map_of_mem _ ?_, ?_⟩
    · dsimp only [u]; split_ifs
      exacts [hu₀_mem, (jacobsonPrincipalUnitSubgroup I n).one_mem]
    · rw [UnitBand.isNullFamily_iff]
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin r)),
          ((a i * ((UnitBand.unitsEquiv R (u i) : (UnitBand R)ˣ) : UnitBand R) : UnitBand R) : R) =
            (a i : R) + (if i = i₀ then (v₀ : R) * x₀ else 0) := fun i _ ↦ by
        change (a i : R) * (u i : R) = _
        dsimp only [u]; split_ifs with hi
        · subst hi; rw [h1x₀.unit_spec, ← hu₀.unit_spec, mul_add, mul_one]
        · rw [Units.val_one, mul_one, add_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i₀,
        ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ i₀)).elim]
      change s + (v₀ : R) * (-((v₀⁻¹ : Rˣ) : R) * s) = 0
      rw [← mul_assoc, mul_neg, v₀.mul_inv, neg_mul, one_mul, add_neg_cancel]

/-- For `I ≤ Ideal.jacobson ⊥` and `n ≥ 1`, $B^\times(R) / (1 + I^n) \simeq B^\times(R / I^n)$. -/
noncomputable def unitBandFiniteLevelEquiv (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥)
    (n : {n : ℕ // 1 ≤ n}) :
    QuotientBand (UnitBand R) (unitBandFiltration I n) ≃ᵇ UnitBand (R ⧸ I ^ n.1) :=
  BandEquiv.ofBijectiveReflects (unitBandFiniteLevelHom I n)
    (unitBandFiniteLevelHom_bijective I hI n) (unitBandFiniteLevelHom_reflectsNull I hI n)

@[simp, grind =] theorem unitBandFiniteLevelEquiv_mk (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥)
    (n : {n : ℕ // 1 ≤ n}) (x : UnitBand R) :
    unitBandFiniteLevelEquiv I hI n (QuotientBand.mk (unitBandFiltration I n) x) =
      UnitBand.mapHom (Ideal.Quotient.mk (I ^ n.1)) x := by
  dsimp only [unitBandFiniteLevelEquiv]
  rw [BandEquiv.ofBijectiveReflects_apply, unitBandFiniteLevelHom_mk]
@[simp] theorem toBandHom_unitBandFiniteLevelEquiv (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥)
    (n : {n : ℕ // 1 ≤ n}) :
    (unitBandFiniteLevelEquiv I hI n).toBandHom = unitBandFiniteLevelHom I n :=
  BandEquiv.toBandHom_ofBijectiveReflects _ _ _

/-- Compatibility of `unitBandFiniteLevelEquiv` with transition maps for `m ≤ n`. -/
theorem mapHom_factorPow_unitBandFiniteLevelEquiv (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥)
    {m n : {n : ℕ // 1 ≤ n}} (hmn : m ≤ n)
    (q : QuotientBand (UnitBand R) (unitBandFiltration I n)) :
    UnitBand.mapHom (Ideal.Quotient.factorPow I hmn) (unitBandFiniteLevelEquiv I hI n q) =
      unitBandFiniteLevelEquiv I hI m
        (QuotientBand.transition ((unitBandFiltration I).antitone hmn) q) :=
  QuotientBand.ind (fun _ ↦ by
    rw [QuotientBand.transition_mk, unitBandFiniteLevelEquiv_mk, unitBandFiniteLevelEquiv_mk]
    exact Subtype.ext rfl) q

end FiniteLevel

/-! ### Section 4: Adic Comparison Theorem -/

/-- Inverse limit $\varprojlim_{n \ge 1} (R / I^n)^\times$ of the unit groups of $R / I^n$. -/
@[expose] def AdicModPowUnitLimit {R : Type u} [CommRing R] (I : Ideal R) : Type u :=
  {u : ∀ n : {n : ℕ // 1 ≤ n}, (R ⧸ I ^ n.1)ˣ //
    ∀ ⦃m n : {n : ℕ // 1 ≤ n}⦄ (hmn : m ≤ n),
      Units.map (Ideal.Quotient.factorPow I hmn : R ⧸ I ^ n.1 →* R ⧸ I ^ m.1) (u n) = u m}

namespace AdicModPowUnitLimit
variable {R : Type u} [CommRing R] {I : Ideal R}

/-- Coordinate evaluation of `u : AdicModPowUnitLimit I` at `n : {n : ℕ // 1 ≤ n}`. -/
instance instCoeFun (I : Ideal R) :
    CoeFun (AdicModPowUnitLimit I) (fun _ ↦ ∀ n : {n : ℕ // 1 ≤ n}, (R ⧸ I ^ n.1)ˣ) := ⟨Subtype.val⟩

@[ext] theorem ext {u₁ u₂ : AdicModPowUnitLimit I}
    (h : ∀ n : {n : ℕ // 1 ≤ n}, u₁ n = u₂ n) : u₁ = u₂ := Subtype.ext (funext h)
@[simp, grind =] theorem map_eq (u : AdicModPowUnitLimit I) {m n : {n : ℕ // 1 ≤ n}}
    (hmn : m ≤ n) :
    Units.map (Ideal.Quotient.factorPow I hmn : R ⧸ I ^ n.1 →* R ⧸ I ^ m.1) (u n) = u m := u.2 hmn

/-- Abelian group structure on `AdicModPowUnitLimit I`. -/
instance instCommGroup (I : Ideal R) : CommGroup (AdicModPowUnitLimit I) where
  one := ⟨fun _ ↦ 1, fun _ _ _ ↦ map_one _⟩
  mul u₁ u₂ := ⟨fun n ↦ u₁ n * u₂ n, fun _ _ hmn ↦ by rw [map_mul, u₁.2 hmn, u₂.2 hmn]⟩
  inv u := ⟨fun n ↦ (u n)⁻¹, fun _ _ hmn ↦ by rw [map_inv, u.2 hmn]⟩
  mul_assoc u₁ u₂ u₃ := ext fun n ↦ mul_assoc (u₁ n) (u₂ n) (u₃ n)
  one_mul u := ext fun n ↦ one_mul (u n)
  mul_one u := ext fun n ↦ mul_one (u n)
  inv_mul_cancel u := ext fun n ↦ inv_mul_cancel (u n)
  mul_comm u₁ u₂ := ext fun n ↦ mul_comm (u₁ n) (u₂ n)

@[simp] lemma one_apply (n : {n : ℕ // 1 ≤ n}) : (1 : AdicModPowUnitLimit I) n = 1 := by rfl
@[simp, grind =] lemma mul_apply (u₁ u₂ : AdicModPowUnitLimit I) (n : {n : ℕ // 1 ≤ n}) :
    (u₁ * u₂) n = u₁ n * u₂ n := by rfl
@[simp, grind =] lemma inv_apply (u : AdicModPowUnitLimit I) (n : {n : ℕ // 1 ≤ n}) :
    u⁻¹ n = (u n)⁻¹ := by rfl

end AdicModPowUnitLimit

namespace AdicCompletionHelpers
variable {R : Type u} [CommRing R] (I : Ideal R)

/-- Compatibility of `AdicCompletion.evalₐ I` with `Ideal.Quotient.factorPow I` for `m ≤ n`. -/
theorem factorPow_evalₐ {m n : ℕ} (hmn : m ≤ n) (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hmn (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  induction x using AdicCompletion.induction_on with
  | h f =>
    rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factor_mk]
    exact AdicCompletion.Ideal.mk_eq_mk I hmn f

/-- Elements of `AdicCompletion I R` are determined by `evalₐ I n.1` for all `n ≥ 1`. -/
theorem ext_evalₐ_ge_one {I : Ideal R} {x y : AdicCompletion I R}
    (h : ∀ n : {n : ℕ // 1 ≤ n}, AdicCompletion.evalₐ I n.1 x = AdicCompletion.evalₐ I n.1 y) :
    x = y :=
  AdicCompletion.ext_evalₐ fun
    | 0 => @Subsingleton.elim _ (Ideal.Quotient.subsingleton_iff.mpr (by simp)) _ _
    | k + 1 => h ⟨k + 1, Nat.le_add_left 1 k⟩

/-- Construct an element of `AdicCompletion I R` from a compatible family in `R ⧸ I ^ n.1`. -/
noncomputable def ofCompatibleGeOne (g : ∀ n : {n : ℕ // 1 ≤ n}, R ⧸ I ^ n.1)
    (hg : ∀ ⦃m n : {n : ℕ // 1 ≤ n}⦄ (hmn : m ≤ n),
      Ideal.Quotient.factorPow I hmn (g n) = g m) : AdicCompletion I R :=
  let c : ℕ → R := fun
    | 0 => 0
    | k + 1 => Quotient.out (g ⟨k + 1, Nat.le_add_left 1 k⟩)
  AdicCompletion.mk I R <| AdicCompletion.AdicCauchySequence.mk I R c fun
    | 0 => by rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact SModEq.top
    | m + 1 => by
      let n₁ : {n : ℕ // 1 ≤ n} := ⟨m + 1, Nat.le_add_left 1 m⟩
      let n₂ : {n : ℕ // 1 ≤ n} := ⟨m + 2, Nat.le_add_left 1 (m + 1)⟩
      have h12 : n₁ ≤ n₂ := Nat.le_succ (m + 1)
      have hmk : Ideal.Quotient.mk (I ^ (m + 1)) (c (m + 1)) =
          Ideal.Quotient.mk (I ^ (m + 1)) (c (m + 2)) :=
        (Ideal.Quotient.mk_out (g n₁)).trans <| (hg h12).symm.trans <|
          congrArg (Ideal.Quotient.factorPow I h12) (Ideal.Quotient.mk_out (g n₂)).symm
      rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
      exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hmk

@[simp, grind =] theorem evalₐ_ofCompatibleGeOne (g : ∀ n : {n : ℕ // 1 ≤ n}, R ⧸ I ^ n.1)
    (hg : ∀ ⦃m n : {n : ℕ // 1 ≤ n}⦄ (hmn : m ≤ n), Ideal.Quotient.factorPow I hmn (g n) = g m)
    (n : {n : ℕ // 1 ≤ n}) : AdicCompletion.evalₐ I n.1 (ofCompatibleGeOne I g hg) = g n := by
  rcases n with ⟨k, hk⟩; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [ofCompatibleGeOne, AdicCompletion.evalₐ_mk]; exact Ideal.Quotient.mk_out (g ⟨m + 1, hk⟩)

/-- Construct a unit of `AdicCompletion I R` from `u : AdicModPowUnitLimit I`. -/
noncomputable def ofModPowUnitLimit (u : AdicModPowUnitLimit I) : (AdicCompletion I R)ˣ :=
  let gVal : ∀ n : {n : ℕ // 1 ≤ n}, R ⧸ I ^ n.1 := fun n ↦ (u n : R ⧸ I ^ n.1)
  let hgVal : ∀ ⦃m n : {n : ℕ // 1 ≤ n}⦄ (hmn : m ≤ n),
      Ideal.Quotient.factorPow I hmn (gVal n) = gVal m :=
    fun _ _ hmn ↦ congrArg Units.val (u.2 hmn)
  let gInv : ∀ n : {n : ℕ // 1 ≤ n}, R ⧸ I ^ n.1 := fun n ↦ ((u n)⁻¹ : (R ⧸ I ^ n.1)ˣ)
  let hgInv : ∀ ⦃m n : {n : ℕ // 1 ≤ n}⦄ (hmn : m ≤ n),
      Ideal.Quotient.factorPow I hmn (gInv n) = gInv m := fun m n hmn ↦
    congrArg Units.val ((map_inv (Units.map (Ideal.Quotient.factorPow I hmn :
      R ⧸ I ^ n.1 →* R ⧸ I ^ m.1)) (u n)).trans (congrArg Inv.inv (u.2 hmn)))
  { val := ofCompatibleGeOne I gVal hgVal
    inv := ofCompatibleGeOne I gInv hgInv
    val_inv := ext_evalₐ_ge_one fun n ↦ by
      rw [map_mul, map_one, evalₐ_ofCompatibleGeOne I gVal hgVal,
        evalₐ_ofCompatibleGeOne I gInv hgInv]; exact (u n).mul_inv
    inv_val := ext_evalₐ_ge_one fun n ↦ by
      rw [map_mul, map_one, evalₐ_ofCompatibleGeOne I gInv hgInv,
        evalₐ_ofCompatibleGeOne I gVal hgVal]; exact (u n).inv_mul }

@[simp, grind =] theorem evalₐ_ofModPowUnitLimit (u : AdicModPowUnitLimit I)
    (n : {n : ℕ // 1 ≤ n}) :
    AdicCompletion.evalₐ I n.1 (ofModPowUnitLimit I u : AdicCompletion I R) =
      (u n : R ⧸ I ^ n.1) :=
  evalₐ_ofCompatibleGeOne I (fun k ↦ (u k : R ⧸ I ^ k.1))
    (fun _ _ hmn ↦ congrArg Units.val (u.2 hmn)) n

/-- Canonical multiplicative isomorphism `(AdicCompletion I R)ˣ ≃* AdicModPowUnitLimit I`. -/
noncomputable def unitsEquivModPowUnitLimit :
    (AdicCompletion I R)ˣ ≃* AdicModPowUnitLimit I where
  toFun u :=
    ⟨fun n ↦ Units.map (AdicCompletion.evalₐ I n.1).toRingHom.toMonoidHom u, fun _ _ hmn ↦
      Units.ext (factorPow_evalₐ I hmn (u : AdicCompletion I R))⟩
  invFun := ofModPowUnitLimit I
  left_inv _ := Units.ext <| ext_evalₐ_ge_one fun n ↦ evalₐ_ofModPowUnitLimit I _ n
  right_inv u := AdicModPowUnitLimit.ext fun n ↦ Units.ext (evalₐ_ofModPowUnitLimit I u n)
  map_mul' x y := AdicModPowUnitLimit.ext fun n ↦
    Units.ext (map_mul (AdicCompletion.evalₐ I n.1)
      (x : AdicCompletion I R) (y : AdicCompletion I R))

@[simp, grind =] theorem val_unitsEquivModPowUnitLimit_apply (u : (AdicCompletion I R)ˣ)
    (n : {n : ℕ // 1 ≤ n}) :
    ((unitsEquivModPowUnitLimit I u n : (R ⧸ I ^ n.1)ˣ) : R ⧸ I ^ n.1) =
      AdicCompletion.evalₐ I n.1 (u : AdicCompletion I R) := by rfl
@[simp, grind =] theorem evalₐ_unitsEquivModPowUnitLimit_symm (u : AdicModPowUnitLimit I)
    (n : {n : ℕ // 1 ≤ n}) :
    AdicCompletion.evalₐ I n.1 ((unitsEquivModPowUnitLimit I).symm u : AdicCompletion I R) =
      (u n : R ⧸ I ^ n.1) := evalₐ_ofModPowUnitLimit I u n

/-- An element `x : AdicCompletion I R` is a unit iff `evalₐ I n.1 x` is a unit for all `n ≥ 1`. -/
theorem isUnit_iff_forall_evalₐ_ge_one {I : Ideal R} {x : AdicCompletion I R} :
    IsUnit x ↔ ∀ n : {n : ℕ // 1 ≤ n}, IsUnit (AdicCompletion.evalₐ I n.1 x) := by
  refine ⟨fun hx n ↦ hx.map (AdicCompletion.evalₐ I n.1).toRingHom, fun h ↦ ?_⟩
  let u : AdicModPowUnitLimit I :=
    ⟨fun n ↦ (h n).unit, fun m n hmn ↦ Units.ext <| by
      change Ideal.Quotient.factorPow I hmn ↑(h n).unit = ↑(h m).unit
      rw [(h n).unit_spec, (h m).unit_spec, factorPow_evalₐ]⟩
  exact ⟨(unitsEquivModPowUnitLimit I).symm u,
    ext_evalₐ_ge_one fun n ↦ (evalₐ_unitsEquivModPowUnitLimit_symm I u n).trans (h n).unit_spec⟩

end AdicCompletionHelpers

section AdicComparison
variable {R : Type u} [CommRing R]

/-- Projective tower $(B^\times(R / I^n))_{n \ge 1}$ of unit bands along `factorPow`. -/
@[expose] noncomputable def unitBandModPowTower (I : Ideal R) :
    BandTower.{0, u} {n : ℕ // 1 ≤ n} where
  obj n := UnitBand (R ⧸ I ^ n.1)
  map {_ _} hmn := UnitBand.mapHom (Ideal.Quotient.factorPow I hmn)
  map_refl _ h := by
    rw [show Ideal.Quotient.factorPow I h = RingHom.id _ from
      RingHom.ext fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl, UnitBand.mapHom_id]
  map_comp {_ _ _} _ _ := by
    rw [← UnitBand.mapHom_comp]
    exact congrArg UnitBand.mapHom (RingHom.ext fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl)

@[simp] lemma unitBandModPowTower_obj (I : Ideal R) (n : {n : ℕ // 1 ≤ n}) :
    (unitBandModPowTower I).obj n = UnitBand (R ⧸ I ^ n.1) := by rfl
@[simp, grind =] lemma unitBandModPowTower_map (I : Ideal R) {m n : {n : ℕ // 1 ≤ n}}
    (hmn : m ≤ n) :
    (unitBandModPowTower I).map hmn = UnitBand.mapHom (Ideal.Quotient.factorPow I hmn) := by rfl

/-- Canonical band morphism $B^\times(\widehat{R}) \to \varprojlim_{n \ge 1} B^\times(R / I^n)$. -/
noncomputable def unitBandAdicLimitModPowHom (I : Ideal R) :
    UnitBand (AdicCompletion I R) →ᵇ (unitBandModPowTower I).Limit :=
  (unitBandModPowTower I).lift
    (fun n ↦ UnitBand.mapHom (AdicCompletion.evalₐ I n.1).toRingHom)
    (fun _ _ hmn ↦ BandHom.ext fun x ↦
      Subtype.ext (AdicCompletionHelpers.factorPow_evalₐ I hmn x.1))

@[simp, grind =] lemma unitBandAdicLimitModPowHom_apply (I : Ideal R)
    (x : UnitBand (AdicCompletion I R)) (n : {n : ℕ // 1 ≤ n}) :
    unitBandAdicLimitModPowHom I x n =
      UnitBand.mapHom (AdicCompletion.evalₐ I n.1).toRingHom x := BandTower.lift_apply _ _ _ x n

theorem unitBandAdicLimitModPowHom_injective (I : Ideal R) :
    Function.Injective (unitBandAdicLimitModPowHom I) := fun x y hxy ↦
  Subtype.ext <| AdicCompletionHelpers.ext_evalₐ_ge_one fun n ↦ by
    have hn := congrArg (fun z : (unitBandModPowTower I).Limit ↦ z n) hxy
    rw [unitBandAdicLimitModPowHom_apply, unitBandAdicLimitModPowHom_apply] at hn
    simpa [UnitBand.coe_mapHom_apply] using congrArg Subtype.val hn

theorem unitBandAdicLimitModPowHom_surjective (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥) :
    Function.Surjective (unitBandAdicLimitModPowHom I) := fun z ↦ by
  rcases subsingleton_or_nontrivial R with _ | _
  · have : Subsingleton (unitBandModPowTower I).Limit :=
      ⟨fun a b ↦ BandTower.Limit.ext fun n ↦
        @Subsingleton.elim _ (by rw [unitBandModPowTower_obj]; infer_instance) (a n) (b n)⟩
    exact ⟨0, Subsingleton.elim _ _⟩
  · have hIdyll : ∀ n : {n : ℕ // 1 ≤ n}, Band.IsIdyll ((unitBandModPowTower I).obj n) := fun n ↦ by
      have := nontrivial_quotient_pow_of_le_jacobson I hI n; exact UnitBand.instIsIdyll
    let _ := hIdyll
    rcases (unitBandModPowTower I).eq_zero_or_forall_ne_zero z with rfl | hne
    · exact ⟨0, map_zero _⟩
    · let g : ∀ n : {n : ℕ // 1 ≤ n}, R ⧸ I ^ n.1 := fun n ↦ (z n).1
      have hg : ∀ ⦃m n : {n : ℕ // 1 ≤ n}⦄ (hmn : m ≤ n),
          Ideal.Quotient.factorPow I hmn (g n) = g m := fun _ _ hmn ↦ congrArg Subtype.val (z.2 hmn)
      let x := AdicCompletionHelpers.ofCompatibleGeOne I g hg
      have hx_eval := AdicCompletionHelpers.evalₐ_ofCompatibleGeOne I g hg
      have hx_unit : IsUnit x := AdicCompletionHelpers.isUnit_iff_forall_evalₐ_ge_one.mpr fun n ↦ by
        rw [hx_eval n]
        exact (mem_unitSubband_iff.mp (z n).2).resolve_left fun hv0 ↦ hne n (Subtype.ext hv0)
      refine ⟨⟨x, mem_unitSubband_iff.mpr (Or.inr hx_unit)⟩, BandTower.Limit.ext fun n ↦ ?_⟩
      rw [unitBandAdicLimitModPowHom_apply]; exact Subtype.ext (hx_eval n)

theorem unitBandAdicLimitModPowHom_reflectsNull (I : Ideal R) :
    (unitBandAdicLimitModPowHom I).ReflectsNull := by
  rw [BandHom.reflectsNull_iff_forall_fin]; intro r a hnull
  rw [BandTower.isNullFamily_iff] at hnull; rw [UnitBand.isNullFamily_iff]
  refine AdicCompletionHelpers.ext_evalₐ_ge_one fun n ↦ ?_
  rw [map_sum, map_zero]
  simpa [unitBandAdicLimitModPowHom_apply, UnitBand.coe_mapHom_apply] using
    UnitBand.isNullFamily_iff.mp (hnull n)

/-- For `I ≤ Ideal.jacobson ⊥`,
$B^\times(\widehat{R}) \simeq \varprojlim_{n \ge 1} B^\times(R / I^n)$. -/
noncomputable def unitBandAdicLimitModPowEquiv (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥) :
    UnitBand (AdicCompletion I R) ≃ᵇ (unitBandModPowTower I).Limit :=
  BandEquiv.ofBijectiveReflects (unitBandAdicLimitModPowHom I)
    ⟨unitBandAdicLimitModPowHom_injective I, unitBandAdicLimitModPowHom_surjective I hI⟩
    (unitBandAdicLimitModPowHom_reflectsNull I)

@[simp, grind =] theorem unitBandAdicLimitModPowEquiv_apply (I : Ideal R)
    (hI : I ≤ Ideal.jacobson ⊥) (x : UnitBand (AdicCompletion I R)) (n : {n : ℕ // 1 ≤ n}) :
    unitBandAdicLimitModPowEquiv I hI x n =
      UnitBand.mapHom (AdicCompletion.evalₐ I n.1).toRingHom x :=
  (congrArg (fun y : (unitBandModPowTower I).Limit ↦ y n)
    (BandEquiv.ofBijectiveReflects_apply (unitBandAdicLimitModPowHom I)
      ⟨unitBandAdicLimitModPowHom_injective I, unitBandAdicLimitModPowHom_surjective I hI⟩
      (unitBandAdicLimitModPowHom_reflectsNull I) x)).trans (unitBandAdicLimitModPowHom_apply I x n)

/-- Adic comparison isomorphism of bands: for `I ≤ Ideal.jacobson ⊥`,
$B^\times(\widehat{R}) \simeq \widehat{B^\times(R)}_{\mathcal{U}}$. -/
noncomputable def unitBandAdicComparisonEquiv (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥) :
    UnitBand (AdicCompletion I R) ≃ᵇ (unitBandFiltration I).KrasnerCompletion :=
  (unitBandAdicLimitModPowEquiv I hI).trans <|
    ((unitBandFiltration I).equivTowerLimit (S := unitBandModPowTower I)
      (unitBandFiniteLevelEquiv I hI)
      (fun _ _ hmn q ↦ mapHom_factorPow_unitBandFiniteLevelEquiv I hI hmn q)).symm

@[simp, grind =] theorem unitBandFiniteLevelEquiv_unitBandAdicComparisonEquiv (I : Ideal R)
    (hI : I ≤ Ideal.jacobson ⊥) (x : UnitBand (AdicCompletion I R)) (n : {n : ℕ // 1 ≤ n}) :
    unitBandFiniteLevelEquiv I hI n (unitBandAdicComparisonEquiv I hI x n) =
      UnitBand.mapHom (AdicCompletion.evalₐ I n.1).toRingHom x :=
  (congrArg (unitBandFiniteLevelEquiv I hI n) <|
    BandFiltration.equivTowerLimit_symm_apply (unitBandFiltration I)
      (S := unitBandModPowTower I) (unitBandFiniteLevelEquiv I hI)
      (fun _ _ hmn q ↦ mapHom_factorPow_unitBandFiniteLevelEquiv I hI hmn q)
      (unitBandAdicLimitModPowEquiv I hI x) n).trans <|
    ((unitBandFiniteLevelEquiv I hI n).apply_symm_apply _).trans
      (unitBandAdicLimitModPowEquiv_apply I hI x n)

/-- Compatibility of `unitBandAdicComparisonEquiv` with the canonical map from `UnitBand R`. -/
theorem unitBandAdicComparisonEquiv_comp_mapHom_algebraMap (I : Ideal R)
    (hI : I ≤ Ideal.jacobson ⊥) :
    (unitBandAdicComparisonEquiv I hI).toBandHom.comp
        (UnitBand.mapHom (algebraMap R (AdicCompletion I R))) =
      (unitBandFiltration I).canonicalHom :=
  BandHom.ext fun x ↦ BandFiltration.KrasnerCompletion.ext fun n ↦
    (unitBandFiniteLevelEquiv I hI n).injective <| by
      change unitBandFiniteLevelEquiv I hI n
          (unitBandAdicComparisonEquiv I hI (UnitBand.mapHom (algebraMap R _) x) n) =
        unitBandFiniteLevelEquiv I hI n ((unitBandFiltration I).canonicalHom x n)
      rw [unitBandFiniteLevelEquiv_unitBandAdicComparisonEquiv,
        BandFiltration.canonicalHom_apply, unitBandFiniteLevelEquiv_mk]
      exact Subtype.ext <| by
        change AdicCompletion.evalₐ I n.1 (algebraMap R (AdicCompletion I R) x.1) = _
        rw [AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of]; rfl

end AdicComparison
end Papers.arxiv_2609_00820
end
