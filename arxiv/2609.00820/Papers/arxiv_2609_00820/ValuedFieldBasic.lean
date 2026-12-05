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

public import PaperLib.Algebra.Band.KrasnerQuotient
public import Mathlib.Topology.Algebra.Valued.ValuedField
public import Papers.arxiv_2609_00820.BandFiltration

import Mathlib.Algebra.BigOperators.Fin

/-!
# Valued Fields: Value Groups, Principal Unit Filtrations, and Quotient Comparison

This module formalizes the foundations of Section 3.1 of Toshiro Hiranouchi,
*"Krasner Completions of Filtered Bands"* (`arXiv:2609.00820`):

1. **Canonical value group and principal unit filtration (`ValuedField.AddValueGroup`,
   `ValuedField.NonnegValueGroup`, `ValuedField.unitSubgroup`, `ValuedField.bandFiltration`)**:
   additive value group $\Gamma = v(K^\times)$, nonnegative cone $\Gamma_{\ge 0}$, principal unit
   subgroups $U_v^\gamma = \{u \in K^\times \mid v(u - 1) > \gamma\}$, filtration on `K`, and
   order-preserving transport to `UniformSpace.Completion K`.
2. **Comparison with Krasner's quotient hyperfields (`ValuedField.fieldQuotientBandEquiv`)**:
   canonical band isomorphism $K / U_v^\gamma \simeq B(K^\times / U_v^\gamma \cup \{0\})$.
3. **Ultrametric null-relation criterion
   (`ValuedField.finset_sum_of_mk_bandFiltration_mem_nullIdeal_iff`,
   `ValuedField.isNullFamily_mk_bandFiltration_iff`,
   `ValuedField.sum_of_mk_bandFiltration_mem_nullIdeal_iff`)**:
   valuation-theoretic characterization of finite formal null sums in $K / U_v^\gamma$.

## Source correspondence

- Source paper: `band.tex` (`arXiv:2609.00820`)
  - `\label{prop:field-quotient}`: `Papers.arxiv_2609_00820.ValuedField.fieldQuotientBandEquiv`,
    `Papers.arxiv_2609_00820.ValuedField.fieldQuotientBandEquiv_mk`.
-/

public section

namespace Papers.arxiv_2609_00820

namespace ValuedField

open MonoidWithZeroHom MonoidWithZeroHom.ValueGroup₀
open scoped Band Valued

universe u v

/-! ### Section 1: Canonical Value Group and Principal Unit Filtration -/

section ValueGroup

/-- Additive value group $\Gamma = v(K^\times)$ of a valued field `(K, v)`, realized as
`Additive (OrderDual hv.v.ValueGroup₀ˣ)` reversing the multiplicative valuation order. -/
@[expose] def AddValueGroup (K : Type u) [Field K] {Γ₀ : Type v}
    [LinearOrderedCommGroupWithZero Γ₀] [hv : Valued K Γ₀] : Type v :=
  Additive (OrderDual hv.v.ValueGroup₀ˣ)

section AddValueGroupInstances
variable {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued K Γ₀]

/-- Additive abelian group structure on `ValuedField.AddValueGroup K`. -/
instance instAddCommGroupAddValueGroup : AddCommGroup (AddValueGroup K) :=
  inferInstanceAs (AddCommGroup (Additive (OrderDual hv.v.ValueGroup₀ˣ)))
/-- Linear order on `ValuedField.AddValueGroup K`. -/
instance instLinearOrderAddValueGroup : LinearOrder (AddValueGroup K) :=
  inferInstanceAs (LinearOrder (Additive (OrderDual hv.v.ValueGroup₀ˣ)))
/-- Ordered additive monoid structure on `ValuedField.AddValueGroup K`. -/
instance instIsOrderedAddMonoidAddValueGroup : IsOrderedAddMonoid (AddValueGroup K) :=
  inferInstanceAs (IsOrderedAddMonoid (Additive (OrderDual hv.v.ValueGroup₀ˣ)))
/-- Zero is the default element of `ValuedField.AddValueGroup K`. -/
instance instInhabitedAddValueGroup : Inhabited (AddValueGroup K) := ⟨0⟩

end AddValueGroupInstances

namespace AddValueGroup
variable {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued K Γ₀]

/-- Convert a multiplicative value-group unit `u : hv.v.ValueGroup₀ˣ` into `AddValueGroup K`. -/
@[expose] def ofUnit (u : hv.v.ValueGroup₀ˣ) : AddValueGroup K :=
  Additive.ofMul (OrderDual.toDual u)

/-- Extract the underlying multiplicative value-group unit from `γ : AddValueGroup K`. -/
@[expose] def toUnit (γ : AddValueGroup K) : hv.v.ValueGroup₀ˣ :=
  OrderDual.ofDual (Additive.toMul γ)

lemma ofUnit_def (u : hv.v.ValueGroup₀ˣ) :
    ofUnit (K := K) u = Additive.ofMul (OrderDual.toDual u) := by rfl
lemma toUnit_def (γ : AddValueGroup K) :
    γ.toUnit = OrderDual.ofDual (Additive.toMul γ) := by rfl
@[simp, grind =] lemma toUnit_ofUnit (u : hv.v.ValueGroup₀ˣ) :
    (ofUnit (K := K) u).toUnit = u := by rfl
@[simp, grind =] lemma ofUnit_toUnit (γ : AddValueGroup K) : ofUnit γ.toUnit = γ := by rfl

/-- Two elements of `ValuedField.AddValueGroup K` are equal if their multiplicative units agree. -/
@[ext] theorem ext {γ₁ γ₂ : AddValueGroup K} (h : γ₁.toUnit = γ₂.toUnit) : γ₁ = γ₂ := h
lemma toUnit_injective : Function.Injective (toUnit (K := K)) := fun _ _ h ↦ h
@[simp, grind =] lemma toUnit_inj {γ₁ γ₂ : AddValueGroup K} :
    γ₁.toUnit = γ₂.toUnit ↔ γ₁ = γ₂ := Iff.rfl
@[simp, grind =] lemma toUnit_zero : (0 : AddValueGroup K).toUnit = 1 := by rfl
@[simp, grind =] lemma ofUnit_one : ofUnit (K := K) 1 = 0 := by rfl
@[simp, grind =] lemma toUnit_add (γ₁ γ₂ : AddValueGroup K) :
    (γ₁ + γ₂).toUnit = γ₁.toUnit * γ₂.toUnit := by rfl
@[simp, grind =] lemma ofUnit_mul (u₁ u₂ : hv.v.ValueGroup₀ˣ) :
    ofUnit (K := K) (u₁ * u₂) = ofUnit u₁ + ofUnit u₂ := by rfl
@[simp, grind =] lemma toUnit_neg (γ : AddValueGroup K) : (-γ).toUnit = γ.toUnit⁻¹ := by rfl
@[simp, grind =] lemma ofUnit_inv (u : hv.v.ValueGroup₀ˣ) :
    ofUnit (K := K) u⁻¹ = -ofUnit u := by rfl

/-- Order reversal between `ValuedField.AddValueGroup K` and `hv.v.ValueGroup₀`. -/
@[grind =] theorem le_iff_val_toUnit_le {γ₁ γ₂ : AddValueGroup K} :
    γ₁ ≤ γ₂ ↔ (γ₂.toUnit : hv.v.ValueGroup₀) ≤ (γ₁.toUnit : hv.v.ValueGroup₀) := by
  change γ₂.toUnit ≤ γ₁.toUnit ↔ (γ₂.toUnit : hv.v.ValueGroup₀) ≤ (γ₁.toUnit : hv.v.ValueGroup₀)
  exact Units.val_le_val.symm

/-- Strict order reversal between `ValuedField.AddValueGroup K` and `hv.v.ValueGroup₀`. -/
@[grind =] theorem lt_iff_val_toUnit_lt {γ₁ γ₂ : AddValueGroup K} :
    γ₁ < γ₂ ↔ (γ₂.toUnit : hv.v.ValueGroup₀) < (γ₁.toUnit : hv.v.ValueGroup₀) := by
  change γ₂.toUnit < γ₁.toUnit ↔ (γ₂.toUnit : hv.v.ValueGroup₀) < (γ₁.toUnit : hv.v.ValueGroup₀)
  exact Units.val_lt_val.symm

/-- `0 ≤ γ` in `AddValueGroup K` iff `(γ.toUnit : hv.v.ValueGroup₀) ≤ 1`. -/
theorem nonneg_iff_val_toUnit_le_one {γ : AddValueGroup K} :
    0 ≤ γ ↔ (γ.toUnit : hv.v.ValueGroup₀) ≤ 1 := le_iff_val_toUnit_le

end AddValueGroup

/-- Nonnegative cone $\Gamma_{\ge 0} = \{\gamma \in \Gamma \mid 0 \le \gamma\}$ of the additive
value group of a valued field `(K, v)`. -/
@[expose] def NonnegValueGroup (K : Type u) [Field K] {Γ₀ : Type v}
    [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀] : Type v :=
  {γ : AddValueGroup K // 0 ≤ γ}

section NonnegValueGroupInstances
variable {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]

/-- Linear order on `ValuedField.NonnegValueGroup K`. -/
instance instLinearOrderNonnegValueGroup : LinearOrder (NonnegValueGroup K) :=
  inferInstanceAs (LinearOrder {γ : AddValueGroup K // 0 ≤ γ})
/-- Bottom element `⊥ = ⟨0, le_rfl⟩` on `ValuedField.NonnegValueGroup K`. -/
instance instOrderBotNonnegValueGroup : OrderBot (NonnegValueGroup K) where
  bot := ⟨0, le_rfl⟩
  bot_le γ := γ.2
/-- Default element `⊥` on `ValuedField.NonnegValueGroup K`. -/
instance instInhabitedNonnegValueGroup : Inhabited (NonnegValueGroup K) := ⟨⊥⟩
/-- Directedness of `(· ≤ ·)` on `ValuedField.NonnegValueGroup K`. -/
instance instIsDirectedLeNonnegValueGroup : IsDirected (NonnegValueGroup K) (· ≤ ·) :=
  inferInstance

end NonnegValueGroupInstances

namespace NonnegValueGroup
variable {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀]
  [hv : Valued K Γ₀]

/-- Underlying element of `AddValueGroup K` associated with `γ : NonnegValueGroup K`. -/
@[expose] def val (γ : NonnegValueGroup K) : AddValueGroup K := γ.1
lemma val_def (γ : NonnegValueGroup K) : γ.val = γ.1 := by rfl
theorem val_nonneg (γ : NonnegValueGroup K) : 0 ≤ γ.val := γ.2
lemma val_injective : Function.Injective (val (K := K)) := Subtype.val_injective
@[simp, grind =] lemma val_inj {γ₁ γ₂ : NonnegValueGroup K} : γ₁.val = γ₂.val ↔ γ₁ = γ₂ :=
  val_injective.eq_iff
@[simp, grind =] lemma val_bot : (⊥ : NonnegValueGroup K).val = 0 := by rfl

/-- Underlying multiplicative value-group unit `γ.toUnit : hv.v.ValueGroup₀ˣ`. -/
@[expose] def toUnit (γ : NonnegValueGroup K) : hv.v.ValueGroup₀ˣ := γ.1.toUnit
lemma toUnit_def (γ : NonnegValueGroup K) : γ.toUnit = γ.1.toUnit := by rfl

/-- Construct an element of `NonnegValueGroup K` from `u : hv.v.ValueGroup₀ˣ` with `u ≤ 1`. -/
@[expose] def ofUnit (u : hv.v.ValueGroup₀ˣ) (hu : (u : hv.v.ValueGroup₀) ≤ 1) :
    NonnegValueGroup K :=
  ⟨AddValueGroup.ofUnit u, AddValueGroup.nonneg_iff_val_toUnit_le_one.mpr hu⟩
lemma ofUnit_def (u : hv.v.ValueGroup₀ˣ) (hu : (u : hv.v.ValueGroup₀) ≤ 1) :
    ofUnit (K := K) u hu =
      ⟨AddValueGroup.ofUnit u, AddValueGroup.nonneg_iff_val_toUnit_le_one.mpr hu⟩ := by rfl
@[simp, grind =] lemma toUnit_ofUnit (u : hv.v.ValueGroup₀ˣ)
    (hu : (u : hv.v.ValueGroup₀) ≤ 1) : (ofUnit (K := K) u hu).toUnit = u := by rfl

theorem val_toUnit_le_one (γ : NonnegValueGroup K) : (γ.toUnit : hv.v.ValueGroup₀) ≤ 1 :=
  AddValueGroup.nonneg_iff_val_toUnit_le_one.mp γ.2
theorem val_toUnit_pos (γ : NonnegValueGroup K) : 0 < (γ.toUnit : hv.v.ValueGroup₀) :=
  Units.zero_lt γ.toUnit
theorem val_toUnit_ne_zero (γ : NonnegValueGroup K) : (γ.toUnit : hv.v.ValueGroup₀) ≠ 0 :=
  Units.ne_zero γ.toUnit

/-- Two elements of `NonnegValueGroup K` are equal if their multiplicative units agree. -/
@[ext] theorem ext {γ₁ γ₂ : NonnegValueGroup K} (h : γ₁.toUnit = γ₂.toUnit) : γ₁ = γ₂ :=
  Subtype.ext (AddValueGroup.ext h)
lemma toUnit_injective : Function.Injective (toUnit (K := K)) := fun _ _ h ↦ ext h
@[simp, grind =] lemma toUnit_inj {γ₁ γ₂ : NonnegValueGroup K} :
    γ₁.toUnit = γ₂.toUnit ↔ γ₁ = γ₂ := toUnit_injective.eq_iff
@[simp, grind =] lemma bot_toUnit : (⊥ : NonnegValueGroup K).toUnit = 1 := by rfl
@[simp, grind =] lemma ofUnit_toUnit (γ : NonnegValueGroup K)
    (h : (γ.toUnit : hv.v.ValueGroup₀) ≤ 1 := γ.val_toUnit_le_one) : ofUnit γ.toUnit h = γ :=
  ext rfl

/-- Order characterization on `NonnegValueGroup K` via multiplicative units. -/
@[grind =] theorem le_iff_val_toUnit_le {γ₁ γ₂ : NonnegValueGroup K} :
    γ₁ ≤ γ₂ ↔ (γ₂.toUnit : hv.v.ValueGroup₀) ≤ (γ₁.toUnit : hv.v.ValueGroup₀) :=
  AddValueGroup.le_iff_val_toUnit_le

/-- Strict order characterization on `NonnegValueGroup K` via multiplicative units. -/
@[grind =] theorem lt_iff_val_toUnit_lt {γ₁ γ₂ : NonnegValueGroup K} :
    γ₁ < γ₂ ↔ (γ₂.toUnit : hv.v.ValueGroup₀) < (γ₁.toUnit : hv.v.ValueGroup₀) :=
  AddValueGroup.lt_iff_val_toUnit_lt

end NonnegValueGroup

end ValueGroup

/-! #### Principal Unit Subgroups and Field Band Filtration -/

section UnitFiltration
variable (K : Type u) [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀] [hv : Valued K Γ₀]

/-- If `hv.v.restrict (x - 1) < 1`, then `hv.v.restrict x = 1`. -/
theorem restrict_eq_one_of_sub_one_lt_one {x : K} (hx : hv.v.restrict (x - 1) < 1) :
    hv.v.restrict x = 1 := by
  have h1 : hv.v.restrict (1 : K) = 1 := map_one hv.v.restrict
  calc
    hv.v.restrict x = hv.v.restrict (x - 1 + 1) := by rw [sub_add_cancel]
    _ = hv.v.restrict (1 : K) := hv.v.restrict.map_add_eq_of_lt_right (h1.symm ▸ hx)
    _ = 1 := h1

/-- Principal unit subgroup $U_v^\gamma = \{u \in K^\times \mid v(u - 1) > \gamma\}$ of a valued
field `(K, v)` at level `γ : ValuedField.NonnegValueGroup K`. -/
def unitSubgroup (γ : NonnegValueGroup K) : Subgroup Kˣ where
  carrier := {u : Kˣ | hv.v.restrict ((u : K) - 1) < (γ.toUnit : hv.v.ValueGroup₀)}
  one_mem' := by
    change hv.v.restrict (((1 : Kˣ) : K) - 1) < (γ.toUnit : hv.v.ValueGroup₀)
    rw [Units.val_one, sub_self, map_zero]
    exact γ.val_toUnit_pos
  mul_mem' {u w} hu hw := by
    change hv.v.restrict (((u * w : Kˣ) : K) - 1) < (γ.toUnit : hv.v.ValueGroup₀)
    have hw1 : hv.v.restrict (w : K) = 1 :=
      restrict_eq_one_of_sub_one_lt_one K (lt_of_lt_of_le hw γ.val_toUnit_le_one)
    have hdecomp : ((u * w : Kˣ) : K) - 1 = ((u : K) - 1) * (w : K) + ((w : K) - 1) := by
      rw [Units.val_mul]; ring
    rw [hdecomp]
    refine hv.v.restrict.map_add_lt ?_ hw
    rw [map_mul, hw1, mul_one]
    exact hu
  inv_mem' {u} hu := by
    change hv.v.restrict (((u⁻¹ : Kˣ) : K) - 1) < (γ.toUnit : hv.v.ValueGroup₀)
    have hu1 : hv.v.restrict (u : K) = 1 :=
      restrict_eq_one_of_sub_one_lt_one K (lt_of_lt_of_le hu γ.val_toUnit_le_one)
    have hinv1 : hv.v.restrict ((u⁻¹ : Kˣ) : K) = 1 := by
      rw [Units.val_inv_eq_inv_val, map_inv₀, hu1, inv_one]
    have hdecomp : ((u⁻¹ : Kˣ) : K) - 1 = -(((u : K) - 1) * ((u⁻¹ : Kˣ) : K)) := by
      calc
        ((u⁻¹ : Kˣ) : K) - 1 = ((u⁻¹ : Kˣ) : K) - (u : K) * ((u⁻¹ : Kˣ) : K) := by
          rw [Units.mul_inv]
        _ = -(((u : K) - 1) * ((u⁻¹ : Kˣ) : K)) := by ring
    rw [hdecomp, Valuation.map_neg, map_mul, hinv1, mul_one]
    exact hu

section UnitSubgroupAPI
variable {K}

@[simp, grind =] lemma mem_unitSubgroup_iff {γ : NonnegValueGroup K} {u : Kˣ} :
    u ∈ unitSubgroup K γ ↔ hv.v.restrict ((u : K) - 1) < (γ.toUnit : hv.v.ValueGroup₀) :=
  Iff.rfl

/-- Characterization of `ValuedField.unitSubgroup K γ` in the ambient codomain `Γ₀`. -/
theorem mem_unitSubgroup_iff_v_lt {γ : NonnegValueGroup K} {u : Kˣ} :
    u ∈ unitSubgroup K γ ↔
      hv.v ((u : K) - 1) < ValueGroup₀.embedding (γ.toUnit : hv.v.ValueGroup₀) := by
  rw [mem_unitSubgroup_iff, hv.v.restrict_lt_iff_lt_embedding]

/-- Every principal unit `u ∈ ValuedField.unitSubgroup K γ` has restricted valuation `1`. -/
theorem restrict_eq_one_of_mem_unitSubgroup {γ : NonnegValueGroup K} {u : Kˣ}
    (hu : u ∈ unitSubgroup K γ) : hv.v.restrict (u : K) = 1 :=
  restrict_eq_one_of_sub_one_lt_one K (lt_of_lt_of_le hu γ.val_toUnit_le_one)

/-- Every principal unit `u ∈ ValuedField.unitSubgroup K γ` has valuation `1` in `Γ₀`. -/
theorem v_eq_one_of_mem_unitSubgroup {γ : NonnegValueGroup K} {u : Kˣ}
    (hu : u ∈ unitSubgroup K γ) : hv.v (u : K) = 1 :=
  hv.v.restrict_eq_one_iff.mp (restrict_eq_one_of_mem_unitSubgroup hu)

/-- Every principal unit `u ∈ ValuedField.unitSubgroup K γ` lies in `𝒪[K]`. -/
theorem coe_mem_integer_of_mem_unitSubgroup {γ : NonnegValueGroup K} {u : Kˣ}
    (hu : u ∈ unitSubgroup K γ) : (u : K) ∈ 𝒪[K] :=
  le_of_eq (v_eq_one_of_mem_unitSubgroup hu)

end UnitSubgroupAPI

/-- The principal unit subgroups `ValuedField.unitSubgroup K` form an antitone family. -/
theorem antitone_unitSubgroup : Antitone (unitSubgroup K) :=
  fun _ _ hγ _ hu ↦ lt_of_lt_of_le hu (NonnegValueGroup.le_iff_val_toUnit_le.mp hγ)

/-- Canonical principal-unit filtration $\mathcal{U}_v = (U_v^\gamma)_{\gamma \in \Gamma_{\ge 0}}$
on the field band `K`. -/
@[expose] def bandFiltration : BandFiltration K (NonnegValueGroup K) where
  subgroup := unitSubgroup K
  antitone' := antitone_unitSubgroup K

lemma bandFiltration_def : bandFiltration K = ⟨unitSubgroup K, antitone_unitSubgroup K⟩ := by rfl
theorem bandFiltration_apply (γ : NonnegValueGroup K) :
    bandFiltration K γ = unitSubgroup K γ := by rfl

end UnitFiltration

/-! #### Value-Group and Filtration Transport to `UniformSpace.Completion K` -/

section CompletionFiltration
variable (K : Type u) [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀] [hv : Valued K Γ₀]

/-- `Valued.valueGroup₀_equiv_extensionValuation` commutes with `ValueGroup₀.embedding`. -/
theorem embedding_valueGroup₀_equiv_extensionValuation (a : hv.v.ValueGroup₀) :
    ValueGroup₀.embedding (Valued.valueGroup₀_equiv_extensionValuation (hv := hv) a) =
      ValueGroup₀.embedding a := by
  let x : K := (ValueGroup₀.restrict₀_surjective (hv.v : K →*₀ Γ₀) a).choose
  have hx : ValueGroup₀.restrict₀ (hv.v : K →*₀ Γ₀) x = a :=
    (ValueGroup₀.restrict₀_surjective (hv.v : K →*₀ Γ₀) a).choose_spec
  change ValueGroup₀.embedding (hv.extensionValuation.restrict (x : UniformSpace.Completion K)) =
    ValueGroup₀.embedding a
  rw [Valuation.embedding_restrict, Valued.extensionValuation_apply_coe, ← hx,
    ValueGroup₀.embedding_restrict₀]
  rfl

/-- Order-preserving multiplicative isomorphism identifying `hv.v.ValueGroup₀` with the restricted
value group of `UniformSpace.Completion K`. -/
noncomputable def valueGroup₀CompletionOrderMonoidIso :
    hv.v.ValueGroup₀ ≃*o (Valued.valuedCompletion (K := K)).v.ValueGroup₀ :=
  { Valued.valueGroup₀_equiv_extensionValuation (hv := hv) with
    map_le_map_iff' {a b} := by
      change Valued.valueGroup₀_equiv_extensionValuation (hv := hv) a ≤
          Valued.valueGroup₀_equiv_extensionValuation (hv := hv) b ↔ a ≤ b
      rw [← ValueGroup₀.embedding_strictMono.le_iff_le,
        embedding_valueGroup₀_equiv_extensionValuation K a,
        embedding_valueGroup₀_equiv_extensionValuation K b,
        ValueGroup₀.embedding_strictMono.le_iff_le] }

@[grind =] lemma valueGroup₀CompletionOrderMonoidIso_apply (a : hv.v.ValueGroup₀) :
    valueGroup₀CompletionOrderMonoidIso K a =
      Valued.valueGroup₀_equiv_extensionValuation (hv := hv) a := by rfl

/-- On `UniformSpace.Completion K`, `(Valued.v).restrict` coincides with `Valued.extension`
composed with `ValuedField.valueGroup₀CompletionOrderMonoidIso K`. -/
theorem restrict_completion_eq (y : UniformSpace.Completion K) :
    (Valued.v : Valuation (UniformSpace.Completion K) Γ₀).restrict y =
      valueGroup₀CompletionOrderMonoidIso K (Valued.extension y) := by
  apply ValueGroup₀.embedding_injective
  rw [Valuation.embedding_restrict, valueGroup₀CompletionOrderMonoidIso_apply,
    embedding_valueGroup₀_equiv_extensionValuation]
  rfl

/-- Compatibility of `valueGroup₀CompletionOrderMonoidIso K` with restricted valuations along
`K → UniformSpace.Completion K`. -/
@[simp] theorem valueGroup₀CompletionOrderMonoidIso_restrict (x : K) :
    valueGroup₀CompletionOrderMonoidIso K (hv.v.restrict x) =
      (Valued.v : Valuation (UniformSpace.Completion K) Γ₀).restrict
        (x : UniformSpace.Completion K) := by
  rw [restrict_completion_eq, Valued.extension_extends]

theorem extension_mul (x y : UniformSpace.Completion K) :
    Valued.extension (x * y) = Valued.extension x * Valued.extension y := by
  apply EquivLike.injective (valueGroup₀CompletionOrderMonoidIso K)
  rw [map_mul, ← restrict_completion_eq, ← restrict_completion_eq, ← restrict_completion_eq,
    map_mul]
theorem extension_neg (x : UniformSpace.Completion K) :
    Valued.extension (-x) = Valued.extension x := by
  apply EquivLike.injective (valueGroup₀CompletionOrderMonoidIso K)
  rw [← restrict_completion_eq, ← restrict_completion_eq, Valuation.map_neg]
theorem extension_inv (x : UniformSpace.Completion K) :
    Valued.extension x⁻¹ = (Valued.extension x)⁻¹ := by
  apply EquivLike.injective (valueGroup₀CompletionOrderMonoidIso K)
  rw [map_inv₀, ← restrict_completion_eq, ← restrict_completion_eq, map_inv₀]

/-- Ordered additive group isomorphism identifying `AddValueGroup K` with
`AddValueGroup (UniformSpace.Completion K)`. -/
noncomputable def addValueGroupCompletionOrderAddIso :
    AddValueGroup K ≃+o AddValueGroup (UniformSpace.Completion K) where
  toFun γ :=
    AddValueGroup.ofUnit
      (Units.mapEquiv (valueGroup₀CompletionOrderMonoidIso K).toMulEquiv γ.toUnit)
  invFun γ :=
    AddValueGroup.ofUnit
      ((Units.mapEquiv (valueGroup₀CompletionOrderMonoidIso K).toMulEquiv).symm γ.toUnit)
  left_inv γ := by
    simp only [AddValueGroup.toUnit_ofUnit, MulEquiv.symm_apply_apply, AddValueGroup.ofUnit_toUnit]
  right_inv γ := by
    simp only [AddValueGroup.toUnit_ofUnit, MulEquiv.apply_symm_apply, AddValueGroup.ofUnit_toUnit]
  map_add' γ₁ γ₂ := by apply AddValueGroup.ext; simp [map_mul]
  map_le_map_iff' {γ₁ γ₂} := by
    rw [AddValueGroup.le_iff_val_toUnit_le, AddValueGroup.le_iff_val_toUnit_le]
    simp only [AddValueGroup.toUnit_ofUnit]
    change valueGroup₀CompletionOrderMonoidIso K (γ₂.toUnit : hv.v.ValueGroup₀) ≤
        valueGroup₀CompletionOrderMonoidIso K (γ₁.toUnit : hv.v.ValueGroup₀) ↔ _
    exact map_le_map_iff (valueGroup₀CompletionOrderMonoidIso K)

@[simp, grind =] lemma toUnit_addValueGroupCompletionOrderAddIso (γ : AddValueGroup K) :
    (addValueGroupCompletionOrderAddIso K γ).toUnit =
      Units.mapEquiv (valueGroup₀CompletionOrderMonoidIso K).toMulEquiv γ.toUnit := by rfl

/-- Order isomorphism identifying `NonnegValueGroup K` with
`NonnegValueGroup (UniformSpace.Completion K)`. -/
noncomputable def nonnegValueGroupCompletionOrderIso :
    NonnegValueGroup K ≃o NonnegValueGroup (UniformSpace.Completion K) where
  toFun γ :=
    ⟨addValueGroupCompletionOrderAddIso K γ.1, by
      rw [← map_zero (addValueGroupCompletionOrderAddIso K)]
      exact (map_le_map_iff (addValueGroupCompletionOrderAddIso K)).mpr γ.2⟩
  invFun γ :=
    ⟨(addValueGroupCompletionOrderAddIso K).symm γ.1, by
      rw [← map_zero (addValueGroupCompletionOrderAddIso K).symm]
      exact (map_le_map_iff (addValueGroupCompletionOrderAddIso K).symm).mpr γ.2⟩
  left_inv γ := Subtype.ext ((addValueGroupCompletionOrderAddIso K).symm_apply_apply γ.1)
  right_inv γ := Subtype.ext ((addValueGroupCompletionOrderAddIso K).apply_symm_apply γ.1)
  map_rel_iff' {γ₁ γ₂} :=
    map_le_map_iff (addValueGroupCompletionOrderAddIso K) (a := γ₁.1) (b := γ₂.1)

@[simp, grind =] lemma toUnit_nonnegValueGroupCompletionOrderIso (γ : NonnegValueGroup K) :
    (nonnegValueGroupCompletionOrderIso K γ).toUnit =
      Units.mapEquiv (valueGroup₀CompletionOrderMonoidIso K).toMulEquiv γ.toUnit := by rfl
@[grind =] lemma val_toUnit_nonnegValueGroupCompletionOrderIso (γ : NonnegValueGroup K) :
    ((nonnegValueGroupCompletionOrderIso K γ).toUnit :
        (Valued.valuedCompletion (K := K)).v.ValueGroup₀) =
      valueGroup₀CompletionOrderMonoidIso K (γ.toUnit : hv.v.ValueGroup₀) := by rfl
lemma nonnegValueGroupCompletionOrderIso_bot :
    nonnegValueGroupCompletionOrderIso K ⊥ = ⊥ := map_bot (nonnegValueGroupCompletionOrderIso K)

/-- Principal unit subgroup $U_{\widehat{v}}^\gamma \le (\widehat{K})^\times$ indexed by
`γ : ValuedField.NonnegValueGroup K`. -/
@[expose] noncomputable def completionUnitSubgroup (γ : NonnegValueGroup K) :
    Subgroup (UniformSpace.Completion K)ˣ :=
  unitSubgroup (UniformSpace.Completion K) (nonnegValueGroupCompletionOrderIso K γ)

theorem completionUnitSubgroup_eq (γ : NonnegValueGroup K) :
    completionUnitSubgroup K γ =
      unitSubgroup (UniformSpace.Completion K) (nonnegValueGroupCompletionOrderIso K γ) := by rfl

section CompletionUnitSubgroupAPI
variable {K}

/-- Membership in `ValuedField.completionUnitSubgroup K γ` via `Valued.extension`. -/
@[simp, grind =] theorem mem_completionUnitSubgroup_iff {γ : NonnegValueGroup K}
    {u : (UniformSpace.Completion K)ˣ} :
    u ∈ completionUnitSubgroup K γ ↔
      Valued.extension ((u : UniformSpace.Completion K) - 1) <
        (γ.toUnit : hv.v.ValueGroup₀) := by
  rw [completionUnitSubgroup_eq, mem_unitSubgroup_iff, restrict_completion_eq,
    val_toUnit_nonnegValueGroupCompletionOrderIso]
  exact map_lt_map_iff (valueGroup₀CompletionOrderMonoidIso K)

/-- Membership in `ValuedField.completionUnitSubgroup K γ` via `Valued.v`. -/
theorem mem_completionUnitSubgroup_iff_v_lt {γ : NonnegValueGroup K}
    {u : (UniformSpace.Completion K)ˣ} :
    u ∈ completionUnitSubgroup K γ ↔
      Valued.v ((u : UniformSpace.Completion K) - 1) <
        ValueGroup₀.embedding (γ.toUnit : hv.v.ValueGroup₀) := by
  rw [mem_completionUnitSubgroup_iff, ← ValueGroup₀.embedding_strictMono.lt_iff_lt]; rfl

/-- Every `u ∈ ValuedField.completionUnitSubgroup K γ` has `Valued.extension u = 1`. -/
theorem extension_eq_one_of_mem_completionUnitSubgroup {γ : NonnegValueGroup K}
    {u : (UniformSpace.Completion K)ˣ} (hu : u ∈ completionUnitSubgroup K γ) :
    Valued.extension (u : UniformSpace.Completion K) = 1 := by
  apply EquivLike.injective (valueGroup₀CompletionOrderMonoidIso K)
  rw [map_one, ← restrict_completion_eq]
  exact restrict_eq_one_of_mem_unitSubgroup hu

/-- Pullback identity $K^\times \cap U_{\widehat{v}}^\gamma = U_v^\gamma$. -/
@[grind =] theorem unitsMap_coe_mem_completionUnitSubgroup_iff {γ : NonnegValueGroup K}
    {u : Kˣ} :
    Units.map (UniformSpace.Completion.coeRingHom : K →+* UniformSpace.Completion K).toMonoidHom
        u ∈ completionUnitSubgroup K γ ↔ u ∈ unitSubgroup K γ := by
  rw [mem_completionUnitSubgroup_iff, mem_unitSubgroup_iff]
  have hsub :
      ((Units.map
          (UniformSpace.Completion.coeRingHom : K →+* UniformSpace.Completion K).toMonoidHom u :
          (UniformSpace.Completion K)ˣ) : UniformSpace.Completion K) - 1 =
        (((u : K) - 1 : K) : UniformSpace.Completion K) := by
    change ((u : K) : UniformSpace.Completion K) - 1 = ↑((u : K) - 1)
    rw [UniformSpace.Completion.coe_sub, UniformSpace.Completion.coe_one]
  rw [hsub, Valued.extension_extends]

end CompletionUnitSubgroupAPI

/-- Antitonicity of `ValuedField.completionUnitSubgroup K`. -/
theorem antitone_completionUnitSubgroup : Antitone (completionUnitSubgroup K) :=
  fun _ _ hγ ↦ antitone_unitSubgroup (UniformSpace.Completion K)
    ((nonnegValueGroupCompletionOrderIso K).monotone hγ)

/-- Principal-unit filtration $(U_{\widehat{v}}^\gamma)_{\gamma \in \Gamma_{\ge 0}}$ on
`UniformSpace.Completion K` indexed by `ValuedField.NonnegValueGroup K`. -/
@[expose] noncomputable def completionBandFiltration :
    BandFiltration (UniformSpace.Completion K) (NonnegValueGroup K) :=
  (bandFiltration (UniformSpace.Completion K)).comap
    ⟨nonnegValueGroupCompletionOrderIso K, (nonnegValueGroupCompletionOrderIso K).monotone⟩

lemma completionBandFiltration_def :
    completionBandFiltration K =
      (bandFiltration (UniformSpace.Completion K)).comap
        ⟨nonnegValueGroupCompletionOrderIso K, (nonnegValueGroupCompletionOrderIso K).monotone⟩ :=
  by rfl
theorem completionBandFiltration_apply (γ : NonnegValueGroup K) :
    completionBandFiltration K γ = completionUnitSubgroup K γ := by rfl

/-- Canonical reindexing band isomorphism between the Krasner completions of
`completionBandFiltration K` and `bandFiltration (UniformSpace.Completion K)`. -/
noncomputable def completionBandFiltrationKrasnerEquiv :
    (completionBandFiltration K).KrasnerCompletion ≃ᵇ
      (bandFiltration (UniformSpace.Completion K)).KrasnerCompletion :=
  (bandFiltration (UniformSpace.Completion K)).reindexOrderIsoEquiv
    (nonnegValueGroupCompletionOrderIso K)

lemma completionBandFiltrationKrasnerEquiv_def :
    completionBandFiltrationKrasnerEquiv K =
      (bandFiltration (UniformSpace.Completion K)).reindexOrderIsoEquiv
        (nonnegValueGroupCompletionOrderIso K) := by rfl

@[simp, grind =] lemma completionBandFiltrationKrasnerEquiv_symm_apply
    (y : (bandFiltration (UniformSpace.Completion K)).KrasnerCompletion)
    (γ : NonnegValueGroup K) :
    (completionBandFiltrationKrasnerEquiv K).symm y γ =
      y (nonnegValueGroupCompletionOrderIso K γ) := by
  rw [completionBandFiltrationKrasnerEquiv_def]
  exact BandFiltration.reindexOrderIsoEquiv_symm_apply _ _ y γ

end CompletionFiltration

/-! ### Section 2: Comparison of $K / U_v^\gamma$ with Krasner's Quotient Hyperfield -/

section FieldQuotientComparison
variable (K : Type u) [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]

/-- Canonical band isomorphism identifying $K / U_v^\gamma$ with the band associated with
Krasner's quotient hyperfield `KrasnerQuotient (ValuedField.unitSubgroup K γ)`. -/
noncomputable def fieldQuotientBandEquiv (γ : NonnegValueGroup K) :
    QuotientBand K (bandFiltration K γ) ≃ᵇ
      HyperringBand (KrasnerQuotient (unitSubgroup K γ)) :=
  Band.quotientBandEquivKrasnerQuotient (unitSubgroup K γ)

lemma fieldQuotientBandEquiv_def (γ : NonnegValueGroup K) :
    fieldQuotientBandEquiv K γ = Band.quotientBandEquivKrasnerQuotient (unitSubgroup K γ) := by rfl
@[simp, grind =] theorem fieldQuotientBandEquiv_mk (γ : NonnegValueGroup K) (x : K) :
    fieldQuotientBandEquiv K γ (QuotientBand.mk (bandFiltration K γ) x) =
      HyperringBand.of (KrasnerQuotient.mk (unitSubgroup K γ) x) :=
  Band.quotientBandEquivKrasnerQuotient_mk (unitSubgroup K γ) x
@[simp, grind =] theorem fieldQuotientBandEquiv_symm_of_mk (γ : NonnegValueGroup K) (x : K) :
    (fieldQuotientBandEquiv K γ).symm
        (HyperringBand.of (KrasnerQuotient.mk (unitSubgroup K γ) x)) =
      QuotientBand.mk (bandFiltration K γ) x :=
  Band.quotientBandEquivKrasnerQuotient_symm_of_mk (unitSubgroup K γ) x

/-- Canonical band isomorphism identifying the completion quotient band
`QuotientBand (UniformSpace.Completion K) (completionBandFiltration K γ)` with the band of
`KrasnerQuotient (completionUnitSubgroup K γ)`. -/
noncomputable def completionFieldQuotientBandEquiv (γ : NonnegValueGroup K) :
    QuotientBand (UniformSpace.Completion K) (completionBandFiltration K γ) ≃ᵇ
      HyperringBand (KrasnerQuotient (completionUnitSubgroup K γ)) :=
  Band.quotientBandEquivKrasnerQuotient (completionUnitSubgroup K γ)

lemma completionFieldQuotientBandEquiv_def (γ : NonnegValueGroup K) :
    completionFieldQuotientBandEquiv K γ =
      Band.quotientBandEquivKrasnerQuotient (completionUnitSubgroup K γ) := by rfl
@[simp, grind =] theorem completionFieldQuotientBandEquiv_mk (γ : NonnegValueGroup K)
    (x : UniformSpace.Completion K) :
    completionFieldQuotientBandEquiv K γ (QuotientBand.mk (completionBandFiltration K γ) x) =
      HyperringBand.of (KrasnerQuotient.mk (completionUnitSubgroup K γ) x) :=
  Band.quotientBandEquivKrasnerQuotient_mk (completionUnitSubgroup K γ) x
@[simp, grind =] theorem completionFieldQuotientBandEquiv_symm_of_mk (γ : NonnegValueGroup K)
    (x : UniformSpace.Completion K) :
    (completionFieldQuotientBandEquiv K γ).symm
        (HyperringBand.of (KrasnerQuotient.mk (completionUnitSubgroup K γ) x)) =
      QuotientBand.mk (completionBandFiltration K γ) x :=
  Band.quotientBandEquivKrasnerQuotient_symm_of_mk (completionUnitSubgroup K γ) x

end FieldQuotientComparison

/-! ### Section 3: Ultrametric Null-Relation Criterion -/

section UltrametricNullCriterion

/-- Ultrametric finite-sum strict upper bound for any valuation `v : Valuation R Γ₀`. -/
theorem valuation_sum_lt {R Γ₀ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation R Γ₀) {ι : Type*} (s : Finset ι) {f : ι → R} {g : Γ₀} (hg : 0 < g)
    (hf : ∀ i ∈ s, v (f i) < g) : v (∑ i ∈ s, f i) < g := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hg
  | @insert j t hjt ih =>
      rw [Finset.sum_insert hjt]
      exact v.map_add_lt (hf j (Finset.mem_insert_self j t))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- An order isomorphism commutes with `Finset.sup'`. -/
theorem orderIso_map_finset_sup' {F α β ι : Type*} [LinearOrder α] [SemilatticeSup β]
    [EquivLike F α β] [OrderIsoClass F α β] (e : F) {s : Finset ι} (hs : s.Nonempty)
    (f : ι → α) :
    e (s.sup' hs f) = s.sup' hs (fun i ↦ e (f i)) := by
  refine le_antisymm ?_
    (Finset.sup'_le hs _ fun i hi ↦ (map_le_map_iff e).mpr (Finset.le_sup' f hi))
  obtain ⟨j, hj, hj_eq⟩ := Finset.exists_mem_eq_sup' hs f
  exact hj_eq ▸ Finset.le_sup' (fun i ↦ e (f i)) hj

variable {K : Type u} [Field K] {Γ₀ : Type v} [LinearOrderedCommGroupWithZero Γ₀] [hv : Valued K Γ₀]

/-- `Finset`-indexed ultrametric characterization of finite formal null sums in
`QuotientBand K (ValuedField.bandFiltration K γ)`. -/
theorem finset_sum_of_mk_bandFiltration_mem_nullIdeal_iff {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {a : ι → K} (ha : ∀ i ∈ s, a i ≠ 0) (γ : NonnegValueGroup K) :
    (∑ i ∈ s, PointedFormalSum.of (QuotientBand.mk (bandFiltration K γ) (a i))) ∈
        Band.nullIdeal (QuotientBand K (bandFiltration K γ)) ↔
      hv.v.restrict (∑ i ∈ s, a i) <
        (s.sup' hs fun i ↦ hv.v.restrict (a i)) * (γ.toUnit : hv.v.ValueGroup₀) := by
  rw [QuotientBand.finset_sum_of_mk_mem_nullIdeal_iff]
  simp_rw [Band.sum_of_mem_nullIdeal_ofCommRing_iff, bandFiltration_apply]
  let M : hv.v.ValueGroup₀ := s.sup' hs fun i ↦ hv.v.restrict (a i)
  let c : hv.v.ValueGroup₀ := (γ.toUnit : hv.v.ValueGroup₀)
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, hzero⟩
    have hrewrite : ∑ i ∈ s, a i = -(∑ i ∈ s, a i * ((u i : K) - 1)) := by
      have hterm : ∀ i, a i * ((u i : K) - 1) = a i * (u i : K) - a i := fun i ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, hzero, zero_sub, neg_neg]
    obtain ⟨i₀, hi₀⟩ := hs
    have hM_pos : 0 < M :=
      lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff hv.v.restrict).mpr (ha i₀ hi₀)))
        (Finset.le_sup' (fun i ↦ hv.v.restrict (a i)) hi₀)
    rw [hrewrite, Valuation.map_neg]
    refine valuation_sum_lt hv.v.restrict s (mul_pos hM_pos γ.val_toUnit_pos) fun i hi ↦ ?_
    have hai_pos : 0 < hv.v.restrict (a i) :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff hv.v.restrict).mpr (ha i hi))
    calc
      hv.v.restrict (a i * ((u i : K) - 1))
          = hv.v.restrict (a i) * hv.v.restrict ((u i : K) - 1) := map_mul _ _ _
      _ < hv.v.restrict (a i) * c := mul_lt_mul_of_pos_left (hu i) hai_pos
      _ ≤ M * c := mul_le_mul_left (Finset.le_sup' (fun k ↦ hv.v.restrict (a k)) hi) c
  · intro hlt
    classical
    let S : K := ∑ i ∈ s, a i
    obtain ⟨j, hj, hjM⟩ := Finset.exists_mem_eq_sup' hs fun i ↦ hv.v.restrict (a i)
    have haj : a j ≠ 0 := ha j hj
    have hM_eq : hv.v.restrict (a j) = M := hjM.symm
    have hM_pos : 0 < M :=
      hM_eq ▸ zero_lt_iff.mpr ((Valuation.ne_zero_iff hv.v.restrict).mpr haj)
    have hquot_lt : hv.v.restrict ((a j)⁻¹ * S) < c := by
      rw [map_mul, map_inv₀, hM_eq]
      calc
        M⁻¹ * hv.v.restrict S < M⁻¹ * (M * c) :=
          mul_lt_mul_of_pos_left hlt (inv_pos.mpr hM_pos)
        _ = c := inv_mul_cancel_left₀ hM_pos.ne' c
    have h1_ne : 1 - (a j)⁻¹ * S ≠ 0 := by
      intro h0
      have hlt1 : hv.v.restrict ((a j)⁻¹ * S) < 1 := lt_of_lt_of_le hquot_lt γ.val_toUnit_le_one
      rw [(sub_eq_zero.mp h0).symm, map_one] at hlt1
      exact lt_irrefl 1 hlt1
    let wj : Kˣ := Units.mk0 (1 - (a j)⁻¹ * S) h1_ne
    have hwj_mem : wj ∈ unitSubgroup K γ := by
      rw [mem_unitSubgroup_iff]
      have hsub : (wj : K) - 1 = -((a j)⁻¹ * S) := by
        change (1 - (a j)⁻¹ * S) - 1 = -((a j)⁻¹ * S); ring
      rw [hsub, Valuation.map_neg]; exact hquot_lt
    let u : ι → Kˣ := fun i ↦ if i = j then wj else 1
    refine ⟨u, fun i ↦ by
      dsimp only [u]; split_ifs; exacts [hwj_mem, (unitSubgroup K γ).one_mem], ?_⟩
    have hterm : ∀ i, a i * (u i : K) = a i - if i = j then S else 0 := fun i ↦ by
      dsimp only [u]; split_ifs with hij
      · subst hij; change a i * (1 - (a i)⁻¹ * S) = a i - S
        rw [mul_sub, mul_one, ← mul_assoc, mul_inv_cancel₀ haj, one_mul]
      · simp
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq' s j (fun _ ↦ S),
      ite_eq_left_iff.mpr fun h ↦ (h hj).elim]
    exact sub_self S

/-- `Band.IsNullFamily` form of `finset_sum_of_mk_bandFiltration_mem_nullIdeal_iff`. -/
theorem isNullFamily_mk_bandFiltration_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {a : ι → K} (ha : ∀ i ∈ s, a i ≠ 0) (γ : NonnegValueGroup K) :
    Band.IsNullFamily s (fun i ↦ QuotientBand.mk (bandFiltration K γ) (a i)) ↔
      hv.v.restrict (∑ i ∈ s, a i) <
        (s.sup' hs fun i ↦ hv.v.restrict (a i)) * (γ.toUnit : hv.v.ValueGroup₀) := by
  rw [← Band.sum_of_mem_nullIdeal_iff]
  exact finset_sum_of_mk_bandFiltration_mem_nullIdeal_iff hs ha γ

/-- `Fin r`-indexed ultrametric characterization of finite formal null sums in
`QuotientBand K (ValuedField.bandFiltration K γ)`. -/
theorem sum_of_mk_bandFiltration_mem_nullIdeal_iff {r : ℕ} (hr : 1 ≤ r) {a : Fin r → K}
    (ha : ∀ i, a i ≠ 0) (γ : NonnegValueGroup K) :
    (∑ i, PointedFormalSum.of (QuotientBand.mk (bandFiltration K γ) (a i))) ∈
        Band.nullIdeal (QuotientBand K (bandFiltration K γ)) ↔
      hv.v.restrict (∑ i, a i) <
        (Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun i ↦ hv.v.restrict (a i)) *
          (γ.toUnit : hv.v.ValueGroup₀) :=
  finset_sum_of_mk_bandFiltration_mem_nullIdeal_iff ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    (fun i _ ↦ ha i) γ

/-- Completion-indexed ultrametric characterization of finite formal null sums in
`QuotientBand (UniformSpace.Completion K) (ValuedField.completionBandFiltration K γ)`. -/
theorem finset_sum_of_mk_completionBandFiltration_mem_nullIdeal_iff {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {a : ι → UniformSpace.Completion K} (ha : ∀ i ∈ s, a i ≠ 0)
    (γ : NonnegValueGroup K) :
    (∑ i ∈ s, PointedFormalSum.of (QuotientBand.mk (completionBandFiltration K γ) (a i))) ∈
        Band.nullIdeal
          (QuotientBand (UniformSpace.Completion K) (completionBandFiltration K γ)) ↔
      Valued.extension (∑ i ∈ s, a i) <
        (s.sup' hs fun i ↦ Valued.extension (a i)) * (γ.toUnit : hv.v.ValueGroup₀) := by
  let γ' : NonnegValueGroup (UniformSpace.Completion K) :=
    nonnegValueGroupCompletionOrderIso K γ
  change (∑ i ∈ s, PointedFormalSum.of
      (QuotientBand.mk (bandFiltration (UniformSpace.Completion K) γ') (a i))) ∈
      Band.nullIdeal
        (QuotientBand (UniformSpace.Completion K)
          (bandFiltration (UniformSpace.Completion K) γ')) ↔ _
  rw [finset_sum_of_mk_bandFiltration_mem_nullIdeal_iff hs ha γ']
  let e := valueGroup₀CompletionOrderMonoidIso K
  have hsum : (Valued.v : Valuation (UniformSpace.Completion K) Γ₀).restrict (∑ i ∈ s, a i) =
      e (Valued.extension (∑ i ∈ s, a i)) := restrict_completion_eq K (∑ i ∈ s, a i)
  have hsup :
      (s.sup' hs fun i ↦ (Valued.v : Valuation (UniformSpace.Completion K) Γ₀).restrict (a i)) =
        e (s.sup' hs fun i ↦ Valued.extension (a i)) := by
    rw [orderIso_map_finset_sup' e hs]
    exact Finset.sup'_congr hs rfl fun i _ ↦ restrict_completion_eq K (a i)
  have hunit :
      (γ'.toUnit : (Valued.valuedCompletion (K := K)).v.ValueGroup₀) =
        e (γ.toUnit : hv.v.ValueGroup₀) := val_toUnit_nonnegValueGroupCompletionOrderIso K γ
  rw [hsum, hsup, hunit, ← map_mul e]
  exact map_lt_map_iff e

end UltrametricNullCriterion

end ValuedField

end Papers.arxiv_2609_00820

end
